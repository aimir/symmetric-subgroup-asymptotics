#!/usr/bin/env python3
"""Independent exhaustive normal coverage for the small residual actions."""
import argparse,hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'chains'),str(ROOT/'coverage')]
from small_normals import SmallPermutationGroup,verify_cyclic_dual
from perm_verify import PermGroup
from verify_prefix import verify_prefix,perms

def verify_residual(c):
    assert c['format']=='degree24-residual-action-v1'
    k=c['degree'];gens=perms(c['generators'],k)
    table=SmallPermutationGroup(gens,k,ordercap=2000)
    assert table.order==c['order']
    U=PermGroup(gens,k);assert U.order==table.order
    normals=set(table.normal_subgroups());seen=set();checks=[]
    for row in c['rows']:
        assert row['degree']==k and row['index']==c['index']
        if row['format']=='degree24-normal-prefix-v1':
            assert PermGroup(perms(row['generators'],k),k).equal_group(U)
            kernel=table.subgroup_mask(perms(row['start_kernel_generators'],k))
            result=verify_prefix(row)
        elif row['format']=='degree24-cyclic-dual-v1':
            assert PermGroup(row['ambient_generators'],k).equal_group(U)
            assert row['degree_budget']==k
            kernel=table.subgroup_mask(row['kernel_generators'])
            result=verify_cyclic_dual(row)
        else:raise ValueError('unknown residual row format')
        assert kernel in normals and kernel not in seen
        seen.add(kernel);result['kernel_order']=kernel.bit_count()
        result['kernel_signature']=table.signature(kernel);checks.append(result)
    assert seen==normals, 'not all original normal quotients are certified'
    return {'status':'PASS_ALL_NORMAL_QUOTIENTS','degree':k,'index':c['index'],
            'order':U.order,'normal_quotients':len(normals),'checks':checks}

def main():
    p=argparse.ArgumentParser();p.add_argument('certificate',type=Path);p.add_argument('--receipt',type=Path,required=True)
    a=p.parse_args();r=verify_residual(json.loads(a.certificate.read_text()))
    r['certificate_sha256']=hashlib.sha256(a.certificate.read_bytes()).hexdigest()
    files=[Path(__file__),ROOT/'chains/small_normals.py',ROOT/'chains/verify_prefix.py',ROOT/'module/verify_module.py',ROOT/'coverage/perm_verify.py']
    r['sources_sha256']={str(f.relative_to(ROOT)):hashlib.sha256(f.read_bytes()).hexdigest() for f in files}
    a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:r[k] for k in ('status','degree','index','order','normal_quotients')},indent=2))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use Python -O for exact checks')
    main()
