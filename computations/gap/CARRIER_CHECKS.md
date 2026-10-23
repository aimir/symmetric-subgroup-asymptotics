# Checks for the exceptional actions

The data are described in
[carrier_transitions.md](../../certificates/schema/carrier_transitions.md). Run
these commands from the repository root. The Python program uses only the
standard library; the group checks need GAP, and `--gap-command 'sage --gap'`
works when GAP comes with SageMath. The GAP wrapper has a default timeout of two
hours; `--timeout` sets another number of seconds.

The rational checks of the reduction and of the two quadratic certificates:

```sh
python3 computations/python/verify_carrier_transitions.py
```

The maps from the masters, the normalizers, the rows of all normal subgroups,
and the completeness of the lists:

```sh
python3 computations/gap/run_carrier_checks.py
```

The seven maps and the normalizers only:

```sh
python3 computations/gap/run_carrier_checks.py --maps-only
```

The full run checks all 14,008 normal subgroups. It builds the groups from the
permutations and checks completeness by closure under central extensions of
order two, without a library or `NormalSubgroups`. The run with `--maps-only`
does not check the lists of normal subgroups.

To produce and then check a new list of normal subgroups:

```sh
python3 computations/gap/run_carrier_checks.py --produce --normals /tmp/carrier_normals.jsonl.gz
python3 computations/gap/run_carrier_checks.py --normals /tmp/carrier_normals.jsonl.gz
```

The producer uses `NormalSubgroups`; only the second command, which checks the
closure, accepts the result. The rational and group checks verify different
things, and both are needed.
