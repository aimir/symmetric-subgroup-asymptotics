#!/usr/bin/env python3
"""Checks the chains for small blocks in degree at most 24: catalogue coverage, actual groups, all normal quotients."""
import argparse,hashlib,json,subprocess,sys,tempfile,time
from fractions import Fraction
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT/'coverage'),str(ROOT/'chains')]
from perm_verify import PermGroup
from verify_prefix import verify_prefix,perms
from verify_residual import verify_residual

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    start=time.monotonic()
    p=argparse.ArgumentParser();p.add_argument('--receipt',required=True,type=Path)
    a=p.parse_args()
    manifest_path=ROOT/'coverage/selected_actions.json'
    coverage_path=ROOT/'coverage/full_coverage_receipt.json'
    coverage=json.loads(coverage_path.read_text());manifest=json.loads(manifest_path.read_text())
    assert coverage['status']=='PASS' and coverage['full_catalog_coverage']
    assert manifest['full_catalog'] and digest(manifest_path)==coverage['selected_manifest']['sha256']
    catalog_files=[ROOT/x['path'] for x in coverage['catalog_inputs']]
    for info,path in zip(coverage['catalog_inputs'],catalog_files):assert digest(path)==info['sha256']
    # Re-establish coverage rather than accepting a PASS flag as a proof premise.
    with tempfile.TemporaryDirectory(prefix='degree24-coverage-') as directory:
        selected=Path(directory)/'selected.json';receipt=Path(directory)/'receipt.json'
        subprocess.run([sys.executable,str(ROOT/'coverage/verify_catalog.py'),
                        *map(str,catalog_files),'--receipt',str(receipt),'--selected',str(selected)],check=True)
        assert json.loads(selected.read_text())==manifest
    expected={(x['degree'],x['index']):x for x in manifest['actions']}
    candidates={};pending=set();inputs={}
    for path in sorted((ROOT/'chains/chunks').glob('*.jsonl')):
        inputs[str(path.relative_to(ROOT))]=digest(path)
        for line in path.read_text().splitlines():
            row=json.loads(line);key=(row['degree'],row['index'])
            assert key in expected and key not in candidates and key not in pending
            if row['format']=='degree24-universal-residual-v1':pending.add(key)
            else:
                assert row['format']=='degree24-universal-prefix-v1';candidates[key]=row
    assert set(candidates)|pending==set(expected)
    for path in sorted((ROOT/'chains/enhanced').glob('*.jsonl')):
        inputs[str(path.relative_to(ROOT))]=digest(path)
        for line in path.read_text().splitlines():
            row=json.loads(line);key=(row['degree'],row['index'])
            assert key in pending
            if row['format']=='degree24-universal-prefix-v1':candidates[key]=row;pending.remove(key)
            else:assert row['format']=='degree24-universal-residual-v1'
    residuals={}
    for path in sorted((ROOT/'chains/residuals').glob('*.json')):
        row=json.loads(path.read_text());key=(row['degree'],row['index'])
        assert key in pending and key not in residuals
        residuals[key]=row;inputs[str(path.relative_to(ROOT))]=digest(path)
    assert set(residuals)==pending, f'unresolved actions: {sorted(pending-set(residuals))}'
    results=[];exceptions=[];total_normal=0
    for key,source in sorted(expected.items()):
        row=candidates.get(key,residuals.get(key));k=key[0]
        U=PermGroup(source['generators'],k)
        assert U.equal_group(PermGroup(perms(row['generators'],k),k)), 'certificate not bound to catalog action'
        if key in candidates:
            result=verify_prefix(row)
        else:
            result=verify_residual(row);total_normal+=result['normal_quotients']
            for check in result['checks']:
                if 'kind' in check:exceptions.append([k,key[1],check['kernel_order'],check['kind']])
        results.append(result)
    assert sorted(exceptions)==sorted([[6,9,1,1],[6,10,1,1],[9,18,1,2],[9,22,1,2],[9,24,1,2],[9,24,3,2]])
    sources=[Path(__file__),ROOT/'coverage/verify_catalog.py',ROOT/'coverage/perm_verify.py',
        ROOT/'module/verify_module.py',ROOT/'chains/verify_prefix.py',ROOT/'chains/verify_residual.py',ROOT/'chains/small_normals.py']
    receipt={'status':'PASS_SELECTED_MINIMAL_BLOCK_SCOPE','selected_actions':len(expected),
       'catalog_rows':coverage['verified_rows'],'universal_prefix_actions':len(candidates),
       'explicit_normal_actions':len(residuals),'explicit_normal_quotients':total_normal,
       'cyclic_dual_exceptions':sorted(exceptions),'results':results,
       'all_normal_quotients_covered':True,'floating_point_costs':False,
       'MeatAxe_verdicts_trusted':False,'GAP_group_algorithms_trusted_by_consumer':False,
       'external_input':'Pinned TransGrp catalogue classification and representative-index data.',
       'selected_manifest_sha256':digest(manifest_path),'coverage_receipt_sha256':digest(coverage_path),
       'package_manifest_sha256':digest(ROOT/'coverage/package_manifest.json'),
       'certificate_sha256':inputs,'source_sha256':{str(f.relative_to(ROOT)):digest(f) for f in sources},
       'elapsed_seconds':time.monotonic()-start}
    a.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k not in ('results','certificate_sha256','source_sha256')},indent=2))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use Python -O for exact checks')
    main()
