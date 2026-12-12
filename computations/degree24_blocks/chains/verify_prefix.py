#!/usr/bin/env python3
"""Independent exact group/layer binding for universal prefix certificates."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'coverage'),str(ROOT/'module')]
from perm_verify import PermGroup,compose,inverse,power,conjugate,commutator,identity,verify_quotient_action
from verify_module import verify_module,require

def perms(rows,degree):
    return [tuple(x-1 for x in row) for row in rows]

def verify_prefix(c):
    require(c.get('format') in ('degree24-universal-prefix-v1','degree24-normal-prefix-v1'),'unknown prefix format')
    universal=c['format']=='degree24-universal-prefix-v1'
    k=c['degree'];rawgens=perms(c['generators'],k)
    U=PermGroup(rawgens,k)
    require(U.order==c['order'],'group order mismatch')
    previous=PermGroup([] if universal else perms(c['start_kernel_generators'],k),k)
    require(U.is_normal_subgroup(previous),'starting kernel not normal')
    total=Fraction(0);modules=[]
    cache={}
    def group(rows):
        gs=tuple(perms(rows,k))
        if gs not in cache:cache[gs]=PermGroup(gs,k)
        return cache[gs]
    for row in c['layers']:
        A=group(row['lower_generators']);B=group(row['upper_generators'])
        require(A.equal_group(previous),'discontinuous chain')
        require(A.order==row['lower_order'] and B.order==row['upper_order'],'layer order mismatch')
        require(U.is_normal_subgroup(A) and U.is_normal_subgroup(B),'layer not U-normal')
        require(B.contains_group(A),'reversed layer')
        module=row['module'];p=module['p'];basis=perms(row['basis_representatives'],k);d=len(basis)
        require(B.order==A.order*p**d,'incorrect elementary quotient order')
        require(all(B.contains(b) for b in basis),'basis outside upper group')
        require(PermGroup(list(A.generators)+basis,k).equal_group(B),'basis fails to span quotient')
        require(all(A.contains(power(b,p)) for b in basis),'wrong exponent')
        require(all(A.contains(commutator(b,z)) for b in basis for z in basis),'noncommuting quotient basis')
        result=verify_module(module)
        require(result['dimension']==d and result['generator_count']==len(rawgens),'module dimensions/order mismatch')
        for g,mat in zip(rawgens,module['matrices']):
            for b,coeffs in zip(basis,mat):
                representative=identity(k)
                for z,e in zip(basis,coeffs):representative=compose(representative,power(z,e))
                require(A.contains(compose(conjugate(b,g),inverse(representative))),
                        'matrix does not describe actual conjugation on the group layer')
        total+=p*Fraction(*result['mu_all' if universal else 'mu']);modules.append(result);previous=B
    terminal=c['terminal'];v=terminal['degree'];K=group(terminal['kernel_generators'])
    require(previous.contains_group(K),'terminal kernel not inside chain endpoint')
    rawimages=perms(terminal['images'],v)
    require(len(rawimages)==len(rawgens),'terminal image count')
    image_map={}
    for g,h in zip(rawgens,rawimages):
        require(g not in image_map or image_map[g]==h,'inconsistent duplicate images')
        image_map[g]=h
        if g==identity(k):require(h==identity(v),'identity has nontrivial image')
    hom=verify_quotient_action(U,K,[image_map[g] for g in U.generators],v)
    total+=v
    require(total==Fraction(*c['cost']),'incorrect rational prefix total')
    require(total<k-(k%2),'prefix is not strictly below physical budget')
    return {'degree':k,'index':c['index'],'order':U.order,'cost':[total.numerator,total.denominator],
            'margin':[ (k-k%2-total).numerator,(k-k%2-total).denominator],
            'layers':len(modules),'module_dimensions':[x['dimension'] for x in modules],
            'terminal_degree':v,'status':'PASS_ALL_NORMAL_QUOTIENTS' if universal else 'PASS_SELECTED_NORMAL_QUOTIENT'}

def main():
    p=argparse.ArgumentParser();p.add_argument('certificate',type=Path);p.add_argument('--receipt',type=Path,required=True)
    a=p.parse_args();rows=[];residual=[]
    for line in a.certificate.read_text().splitlines():
        c=json.loads(line)
        if c.get('format')=='degree24-universal-residual-v1':
            residual.append([c['degree'],c['index']]);continue
        rows.append(verify_prefix(c))
    receipt={'status':'PASS_FOR_CERTIFIED_ROWS','universal_rows':rows,'uncertified_residual_actions':residual,
      'certificate_sha256':hashlib.sha256(a.certificate.read_bytes()).hexdigest(),
      'sources_sha256':{str(f.relative_to(ROOT)):hashlib.sha256(f.read_bytes()).hexdigest() for f in
        [Path(__file__),ROOT/'coverage/perm_verify.py',ROOT/'module/verify_module.py']},
      'coverage_scope':'Action completeness and catalog-generator binding are checked separately.'}
    a.receipt.parent.mkdir(parents=True,exist_ok=True);a.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'status':receipt['status'],'verified':len(rows),'residuals':residual,'rows':rows},indent=2))

if __name__=='__main__':main()
