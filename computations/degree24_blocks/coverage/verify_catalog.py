#!/usr/bin/env python3
"""Independently verify the complete catalog index scan and the block selection.

The transgrp classification and the binding of supplied generators to
catalog indices remain explicit trusted inputs. All block selection,
two-group exclusions, and local target recognitions are recomputed from
the supplied permutations. A selected pilot never reports full coverage.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

from perm_verify import (PermGroup, bounded_closure, check_perm, compose,
                         conjugate, identity, minimal_blocks, block_system,
                         block_stabilizer_local_generators, power,
                         transitive_is_two_group)

EXPECTED = {6: 16, 8: 50, 9: 34, 12: 301, 16: 1954, 18: 983, 24: 25000}
TARGETS = {(2, 1, 4), (3, 2, 2), (3, 2, 3), (3, 2, 6),
           (4, 4, 2), (4, 5, 2), (4, 5, 3), (4, 5, 4),
           (4, 5, 6), (9, 26, 2)}
CANDIDATE_PAIRS = {(u, ell) for u, _, ell in TARGETS}


def affine_nine_frame(generators, elements):
    """Find and verify a regular normal C3^2 inside an order-432 group."""
    ident = identity(9)
    for candidate in sorted(elements):
        if candidate == ident or any(candidate[i] == i for i in range(9)):
            continue
        if power(candidate, 3) != ident:
            continue
        normal_gens = [candidate]
        subgroup = bounded_closure(normal_gens, 9, 9)
        while subgroup is not None:
            extra = next((conjugate(h, g) for h in subgroup for g in generators
                          if conjugate(h, g) not in subgroup), None)
            if extra is None:
                break
            normal_gens.append(extra)
            subgroup = bounded_closure(normal_gens, 9, 9)
        if subgroup is None or len(subgroup) != 9:
            continue
        if any(power(g, 3) != ident for g in subgroup):
            continue
        if len({g[0] for g in subgroup}) != 9:
            continue
        a = min(subgroup - {ident})
        line = {ident, a, power(a, 2)}
        b = min(subgroup - line)
        if compose(a, b) != compose(b, a):
            continue
        frame = tuple(compose(power(a, x), power(b, y))[0]
                      for y in range(3) for x in range(3))
        if len(set(frame)) != 9:
            continue
        position = {point: i for i, point in enumerate(frame)}
        for g in generators:
            image = [position[g[x]] for x in frame]
            offset = (image[0] % 3, image[0] // 3)
            col1 = ((image[1] % 3 - offset[0]) % 3,
                    (image[1] // 3 - offset[1]) % 3)
            col2 = ((image[3] % 3 - offset[0]) % 3,
                    (image[3] // 3 - offset[1]) % 3)
            if (col1[0] * col2[1] - col1[1] * col2[0]) % 3 == 0:
                raise AssertionError("singular affine coordinate map")
            for y in range(3):
                for x in range(3):
                    expected = ((offset[0] + x * col1[0] + y * col2[0]) % 3
                                + 3 * ((offset[1] + x * col1[1] + y * col2[1]) % 3))
                    if image[x + 3 * y] != expected:
                        raise AssertionError("normal translation coordinates not affine")
        return frame
    return None


def local_key(generators, degree, block):
    u, ell = len(block), degree // len(block)
    if (u, ell) not in CANDIDATE_PAIRS:
        return (u, 0, ell), None
    local = block_stabilizer_local_generators(generators, degree, block)
    group = PermGroup(local, u)
    order = group.order
    tid = 0
    details = {"degree": u, "order": order,
               "generators": [list(g) for g in local]}
    if u == 2 and order == 2:
        tid = 1
    elif u == 3:
        tid = {3: 1, 6: 2}.get(order, 0)
    elif u == 4:
        if order == 4:
            tid = 2 if all(power(g, 2) == identity(4) for g in local) else 1
        else:
            tid = {8: 3, 12: 4, 24: 5}.get(order, 0)
    elif u == 9 and order == 432:
        elements = bounded_closure(local, 9, 432)
        if elements is None or len(elements) != 432:
            raise AssertionError("local closure and Schreier order disagree")
        frame = affine_nine_frame(local, elements)
        if frame is not None:
            tid = 26
            details["affine_coordinate_frame"] = list(frame)
    return (u, tid, ell), details


def verify_row(row):
    degree = row["degree"]
    generators = tuple(dict.fromkeys(check_perm(g, degree) for g in row["generators"]))
    # This test uses transitivity and invariant binary block systems, not
    # the producer's reported group order or its 2-group flag.
    blocks = minimal_blocks(generators, degree)
    two = transitive_is_two_group(generators, degree)
    if two != row["reported_two_group"]:
        raise ValueError("incorrect two-group exclusion")
    if two:
        reason, selected, key, details = "two_group", False, None, None
        canonical = None
    elif not blocks:
        reason, selected, key, details = "primitive", False, None, None
        canonical = None
    else:
        canonical = blocks[0]
        if list(canonical) != row["canonical_block"]:
            raise ValueError("selected block is not globally least-size lexicographic")
        key, details = local_key(generators, degree, canonical)
        selected = key in TARGETS
        reason = "selected" if selected else "local_outside_menu"
        reported = row["reported_key"]
        if (reported[0][0], reported[1]) != (key[0], key[2]):
            raise ValueError("incorrect local degree or block count")
        if selected and reported != [[key[0], key[1]], key[2]]:
            raise ValueError("incorrect selected local-action identification")
        legacy = tuple(row["legacy_block"])
        if legacy not in blocks:
            raise ValueError("legacy selected block is not globally minimal")
        legacy_key, _ = local_key(generators, degree, legacy)
        if (legacy_key in TARGETS) != row["legacy_selected"]:
            raise ValueError("incorrect legacy target decision")
    if selected != row["reported_selected"] or reason != row["reason"]:
        raise ValueError("incorrect selection or exclusion reason")
    if canonical is None and row["canonical_block"] is not None:
        raise ValueError("excluded primitive/two-group row has an unexpected block")
    if canonical is None and (row["legacy_block"] is not None or row["legacy_selected"]):
        raise ValueError("excluded primitive/two-group row has inconsistent legacy data")
    if row["reported_primitive"] != (reason == "primitive"):
        raise ValueError("incorrect primitive flag")
    if not selected:
        return {"degree": degree, "index": row["index"], "reason": reason}
    return {"degree": degree, "index": row["index"], "reason": reason,
            "generators": [list(g) for g in generators],
            "canonical_block": list(canonical),
            "block_system": [list(b) for b in block_system(generators, degree, canonical)],
            "key": list(key), "local_action": details,
            "reported_order_unverified_here": row["reported_order"],
            "legacy_selected": row["legacy_selected"]}


ROOT = Path(__file__).resolve().parents[1]


def relative(path):
    """Record a path inside this directory relative to it, and any other path in full."""
    path = path.resolve()
    return str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("inputs", nargs="+", type=Path)
    parser.add_argument("--allow-partial", action="store_true",
                        help="selected pilot only; never reports full coverage")
    parser.add_argument("--receipt", required=True, type=Path)
    parser.add_argument("--selected", required=True, type=Path)
    args = parser.parse_args()
    seen, selected, files = {}, [], []
    reasons, per_degree, changed = Counter(), Counter(), []
    versions = set()
    for path in args.inputs:
        with path.open() as handle:
            header = json.loads(next(handle))
            if header.get("kind") != "header" or header.get("schema") != "degree24-catalog-v1":
                raise ValueError("invalid catalog header")
            degree = header["degree"]
            if header["catalog_size"] != EXPECTED.get(degree):
                raise ValueError("unexpected pinned catalog size")
            first, last = header["first"], header["last"]
            if not 1 <= first <= last <= EXPECTED[degree]:
                raise ValueError("invalid catalog range")
            versions.add(header["transgrp_version"])
            local_selected = local_legacy = local_changed = 0
            for index in range(first, last + 1):
                row = json.loads(next(handle))
                if row.get("kind") != "group" or (row["degree"], row["index"]) != (degree, index):
                    raise ValueError("catalog row absent, out of order, or misindexed")
                if (degree, index) in seen:
                    raise ValueError("duplicate catalog index")
                result = verify_row(row)
                seen[degree, index] = path.name
                reasons[result["reason"]] += 1
                per_degree[degree] += 1
                if result["reason"] == "selected":
                    selected.append(result)
                    local_selected += 1
                local_legacy += bool(row["legacy_selected"])
                if row["legacy_selected"] != row["reported_selected"]:
                    changed.append([degree, index])
                    local_changed += 1
            trailer = json.loads(next(handle))
            expected_trailer = {"kind": "trailer", "rows": last - first + 1,
                                "selected": local_selected, "legacy_selected": local_legacy,
                                "selection_changes": local_changed}
            if trailer != expected_trailer:
                raise ValueError("catalog trailer does not match independently verified rows")
            if handle.read().strip():
                raise ValueError("unexpected data after catalog trailer")
        files.append({"path": relative(path), "sha256": sha256(path.read_bytes()).hexdigest(),
                      "header": header})
    if len(versions) != 1:
        raise ValueError("catalog chunks use different transgrp versions")
    expected_indices = {(k, i) for k, count in EXPECTED.items() for i in range(1, count + 1)}
    full = set(seen) == expected_indices
    if not full and not args.allow_partial:
        raise ValueError("incomplete catalog; use --allow-partial only for an explicit pilot")
    selected.sort(key=lambda r: (r["degree"], r["index"]))
    manifest = {"schema": "degree24-selected-actions-v1", "full_catalog": full,
                "selection": "least-size-lexicographic-block-containing-0",
                "actions": selected}
    args.selected.write_text(json.dumps(manifest, indent=2) + "\n")
    here = Path(__file__).resolve().parent
    receipt = {"status": "PASS", "full_catalog_coverage": full,
               "verified_rows": len(seen), "expected_full_rows": len(expected_indices),
               "rows_by_degree": dict(per_degree), "reasons": dict(reasons),
               "selected_actions": len(selected), "canonical_legacy_selection_changes": changed,
               "catalog_inputs": files,
               "selected_manifest": {"path": relative(args.selected),
                                     "sha256": sha256(args.selected.read_bytes()).hexdigest()},
               "verifier_sha256": {name: sha256((here / name).read_bytes()).hexdigest()
                                   for name in ("verify_catalog.py", "perm_verify.py")},
               "trust_boundary": ["transgrp classification completeness at the pinned degrees",
                                  "binding of exported input generators to catalog indices"],
               "not_certified": ["chain costs", "residual normal quotient completeness",
                                 "reported ambient group orders"]}
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"PASS: {len(seen)} catalog rows, {len(selected)} selected; full catalog={full}")
    print(args.receipt)


if __name__ == "__main__":
    main()
