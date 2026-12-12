#!/usr/bin/env python3
"""Pin TransGrp package inputs and audit an existing full-coverage receipt.

This performs file-integrity and index/manifest binding checks only. It
does not rerun GAP, block selection, normal enumeration, or the catalog
classification. Compressed files receive both storage and payload hashes.
"""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import argparse
import gzip
import json
import re

EXPECTED = {6: 16, 8: 50, 9: 34, 12: 301, 16: 1954, 18: 983, 24: 25000}


def digest(data):
    return sha256(data).hexdigest()


def text_payload(path):
    raw = path.read_bytes()
    return gzip.decompress(raw) if path.suffix == ".gz" else raw


def group_reference_degrees(payload):
    # In these immutable data files the group assignments consist of
    # literal permutation cycles, names, and [degree,index,generator]
    # references. Remove quoted names and comments before recognizing
    # numeric references; metadata arrays outside TRANSGRP are ignored.
    text = payload.decode("utf-8")
    text = re.sub(r'"(?:\\.|[^"\\])*"', '""', text)
    text = re.sub(r"#[^\n]*", "", text)
    degrees = set()
    for match in re.finditer(r"TRANSGRP\[\d+\](?:\{\[[^\]]*\]\})?\s*:=\s*(.*?);",
                             text, re.S):
        for ref in re.finditer(r"\[\s*(\d+)\s*,\s*(\d+)(?:\s*,\s*\d+)?\s*\]",
                               match.group(1)):
            degrees.add(int(ref.group(1)))
    return degrees


ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", required=True, type=Path)
    parser.add_argument("--coverage-receipt", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    package = args.package.resolve(strict=True)
    coverage_path = args.coverage_receipt.resolve(strict=True)
    coverage = json.loads(coverage_path.read_text())
    assert coverage["status"] == "PASS" and coverage["full_catalog_coverage"] is True
    assert coverage["verified_rows"] == coverage["expected_full_rows"] == sum(EXPECTED.values())
    assert coverage["canonical_legacy_selection_changes"] == []

    here = coverage_path.parent
    for name, expected in coverage["verifier_sha256"].items():
        assert digest((here / name).read_bytes()) == expected, f"verifier changed: {name}"
    selected_path = ROOT / coverage["selected_manifest"]["path"]
    selected_raw = selected_path.read_bytes()
    assert digest(selected_raw) == coverage["selected_manifest"]["sha256"]
    selected = json.loads(selected_raw)
    assert selected["full_catalog"] is True
    selected_rows = {(r["degree"], r["index"]): r for r in selected["actions"]}
    assert len(selected_rows) == len(selected["actions"]) == coverage["selected_actions"] == 1136

    seen, selected_seen, reasons, per_degree = set(), set(), Counter(), Counter()
    input_bytes = 0
    for entry in coverage["catalog_inputs"]:
        path = ROOT / entry["path"]
        raw = path.read_bytes()
        input_bytes += len(raw)
        assert digest(raw) == entry["sha256"], f"catalog chunk changed: {path}"
        lines = raw.splitlines()
        header = json.loads(lines[0])
        assert header == entry["header"]
        k, first, last = header["degree"], header["first"], header["last"]
        assert header["catalog_size"] == EXPECTED[k]
        assert len(lines) == last - first + 3
        for index, line in zip(range(first, last + 1), lines[1:-1]):
            row = json.loads(line)
            key = k, index
            assert row["kind"] == "group" and (row["degree"], row["index"]) == key
            assert key not in seen
            seen.add(key)
            reasons[row["reason"]] += 1
            per_degree[k] += 1
            assert row["reported_selected"] == row["legacy_selected"]
            if row["reported_selected"]:
                target = selected_rows[key]
                assert target["canonical_block"] == row["canonical_block"]
                gens = [list(g) for g in dict.fromkeys(tuple(g) for g in row["generators"])]
                assert target["generators"] == gens
                assert target["key"] == [row["reported_key"][0][0],
                                          row["reported_key"][0][1],
                                          row["reported_key"][1]]
                selected_seen.add(key)
        trailer = json.loads(lines[-1])
        assert trailer["kind"] == "trailer" and trailer["rows"] == last - first + 1
        assert trailer["selection_changes"] == 0
    expected = {(k, i) for k, count in EXPECTED.items() for i in range(1, count + 1)}
    assert seen == expected
    assert selected_seen == set(selected_rows)
    assert dict(reasons) == coverage["reasons"]
    assert dict(per_degree) == {int(k): v for k, v in coverage["rows_by_degree"].items()}

    package_info = (package / "PackageInfo.g").read_text()
    version = re.search(r'\bVersion\s*:=\s*"([^"]+)"', package_info).group(1)
    date = re.search(r'\bDate\s*:=\s*"([^"]+)"', package_info).group(1)
    assert {r["header"]["transgrp_version"] for r in coverage["catalog_inputs"]} == {version}
    fixed = ["PackageInfo.g", "init.g", "read.g", "lib/trans.gd",
             "lib/trans.gi", "lib/trans.grp", "README.md", "LICENSE", "doc/transgrp.tex"]
    paths = {package / relative for relative in fixed}
    degree_files, dependency_degrees, processed = {}, set(EXPECTED), set()
    while dependency_degrees - processed:
        degree = min(dependency_degrees - processed)
        processed.add(degree)
        matches = sorted(p for p in (package / "data").iterdir()
                         if re.fullmatch(r"trans" + str(degree) + r"[a-z]*\.grp(?:\.gz)?", p.name))
        if not matches:
            assert degree <= 7, f"missing nonembedded degree data: {degree}"
            degree_files[str(degree)] = {"embedded_in": "lib/trans.grp", "files": []}
        else:
            degree_files[str(degree)] = {"files": [str(p.relative_to(package)) for p in matches]}
            paths.update(matches)
            refs = set()
            for path in matches:
                refs.update(group_reference_degrees(text_payload(path)))
            degree_files[str(degree)]["referenced_degrees"] = sorted(refs)
            dependency_degrees.update(refs)
    for degree in (16, 18, 24):
        assert len(degree_files[str(degree)]["files"]) == 1 + (EXPECTED[degree] + 299) // 300

    files = []
    for path in sorted(paths):
        raw = path.read_bytes()
        payload = gzip.decompress(raw) if path.suffix == ".gz" else raw
        files.append({"path": str(path.relative_to(package)), "bytes": len(raw),
                      "sha256": digest(raw), "payload_bytes": len(payload),
                      "payload_sha256": digest(payload), "gzip": path.suffix == ".gz"})
    selected_by_degree = Counter(k for k, _ in selected_rows)
    selected_by_key = Counter(tuple(row["key"]) for row in selected_rows.values())
    manifest = {
        "schema": "degree24-transgrp-package-pin-v1", "status": "PASS",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "package_path_supplied": str(args.package), "package_path_resolved": str(package),
        "package": "TransGrp", "version": version, "release_date": date,
        "classification_degrees": sorted(EXPECTED), "catalog_sizes": EXPECTED,
        "data_dependency_degrees": sorted(dependency_degrees), "degree_data": degree_files,
        "file_count": len(files), "total_storage_bytes": sum(x["bytes"] for x in files),
        "total_payload_bytes": sum(x["payload_bytes"] for x in files), "files": files,
        "coverage_audit": {
            "receipt": str(coverage_path.relative_to(ROOT)), "receipt_sha256": digest(coverage_path.read_bytes()),
            "catalog_chunks": len(coverage["catalog_inputs"]), "catalog_bytes": input_bytes,
            "catalog_rows": len(seen), "selected_actions": len(selected_rows),
            "selected_by_degree": dict(selected_by_degree),
            "selected_by_key": {",".join(map(str, k)): v for k, v in sorted(selected_by_key.items())},
            "canonical_legacy_selection_changes": [],
            "selected_manifest": str(selected_path.relative_to(ROOT)), "selected_manifest_sha256": digest(selected_raw),
            "checks": ["all existing catalog/verifier hashes match",
                       "all seven complete index ranges, with no duplicate or missing row",
                       "all selected manifest generators and keys bound to catalog rows",
                       "all canonical and legacy target decisions agree"],
            "not_rerun": "group-theoretic catalog-selection verification"},
        "trust_boundary": {
            "retained_input": "classification completeness and representative/index binding of the pinned TransGrp catalog",
            "independently_checked_elsewhere": "block selection, local target type, two-group exclusions, group/module/chain witnesses",
            "not_claimed": "a new proof of the transitive-group classification, or historical proof that package files were immutable before this pin"},
        "official_documentation": "https://docs.gap-system.org/pkg/transgrp/htm/CHAP001.htm",
        "pin_script_sha256": digest(Path(__file__).read_bytes()),
    }
    args.output.write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"PASS: pinned TransGrp {version}, {len(files)} files; audited {len(seen)} rows / {len(selected_rows)} targets")
    print("data dependency degrees:", sorted(dependency_degrees))
    print(args.output)


if __name__ == "__main__":
    main()
