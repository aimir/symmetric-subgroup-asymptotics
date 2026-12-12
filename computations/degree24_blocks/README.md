# Small blocks in degree at most 24

The check: let $U$ be a transitive group, not a 2-group, with local action
$L$ on $\ell$ blocks, where $(L,\ell)$ is one of
$(C_2,4)$, $(S_3,2)$, $(S_3,3)$, $(S_3,6)$, $(A_4,2)$, $(S_4,2)$,
$(S_4,3)$, $(S_4,4)$, $(S_4,6)$, $(\mathrm{AGL}_2(3),2)$. For every normal
subgroup $N$ of $U$, either $U/N$ has a chain of cost less than
$\bar k=2\lfloor k/2\rfloor$, or the lemma on cyclic duals applies with
exponent less than $\bar k/8$. The block system is the one selected below,
not every block system with a listed local action.

## Checking

`verify.py` uses only the Python standard library and does not call GAP.
From the repository root, with Python 3 without `-O`:

```sh
python3 -I computations/degree24_blocks/verify.py --receipt /external/output/receipt.json
```

It takes about 80 seconds and does the following.

- It scans all 28,338 transitive groups of degrees 6, 8, 9, 12, 16, 18 and
  24 in the exported catalogue `coverage/chunks/`, and selects 1,136
  actions. On each imprimitive representative it selects the
  lexicographically first block of minimum size, among the proper blocks
  with more than one point that contain the first point.
- It checks a chain certificate for every normal quotient of every selected
  action: uniform certificates for 1,129 actions (`chains/chunks/` and
  `chains/enhanced/`), and all 61 normal quotients of the other seven one
  by one (`chains/residuals/`). The smallest margin is 1/2, and exactly six
  quotients use the lemma on cyclic duals.

The trust boundary is the TransGrp 3.6.5 classification and its
representatives: `coverage/package_manifest.json` pins the package files.
The checker verifies the group, module and chain witnesses itself, without
accepting verdicts from GAP or the MeatAxe.

## Producing

The producers write into this directory, so run them in a copy of it, from
inside the copy. The GAP steps go through `run_capped.py`, which caps the
GAP workspace at 2 GiB, applies a wall timeout and records a receipt under
`runs/`; set `GAP` to the GAP executable. The committed certificates were
produced with GAP 4.13.1 and TransGrp 3.6.5, and the whole run takes about
five minutes.

```sh
cp -R computations/degree24_blocks /external/scratch/degree24_blocks
cd /external/scratch/degree24_blocks
export GAP=/path/to/gap
# the exported catalogue and the selected actions:
python3 coverage/export_catalog_chunks.py
python3 coverage/verify_catalog.py coverage/chunks/*.jsonl \
  --receipt coverage/full_coverage_receipt.json --selected coverage/selected_actions.json
python3 run_capped.py package_path coverage/package_path.g
python3 coverage/pin_package.py --package /path/to/gap/pkg/transgrp \
  --coverage-receipt coverage/full_coverage_receipt.json --output coverage/package_manifest.json
# the chain certificates:
python3 chains/export_prefix_chunks.py
python3 run_capped.py --timeout 120 enhanced chains/export_enhanced.g
python3 run_capped.py --timeout 120 residuals chains/export_residuals.g
python3 run_capped.py --timeout 120 residual_6_9 chains/export_residual_6_9.g
```

GAP's choices depend on what ran earlier in the same session, so the action
6T9 has its own producer, as when the committed certificates were made.
Run this way, the producers reproduce the committed catalogue, selected
actions and certificates exactly. The coverage receipt and the package pin
also record paths and times, so those two files differ.
