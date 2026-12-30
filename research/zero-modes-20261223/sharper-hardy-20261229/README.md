# Sharper Hardy / reduced scalar certificate reproducibility

[Research note](../SHARPER_HARDY_AND_REDUCED_TRIAL_2026_12_29.md). Evidence A+C. No Lean run or source contraction.

Run from repository root:
```sh
D=research/computational/python-first-20261124/bfss-physical-implication/local-exact
OLD=research/zero-modes-20261223/scalar-family-20261229
W=research/zero-modes-20261223/sharper-hardy-20261229
git cat-file blob b9b8192055c70f0d001d7982669b9823c55562ed >/tmp/sharper-gamma.lean
PYTHONPATH=research/multiplets-20261227/checks python "$W/factor_check.py" /tmp/sharper-gamma.lean >/tmp/factor_check.json
cmp /tmp/factor_check.json "$W/factor_check.json"
python "$W/scalar_bound.py" >/tmp/scalar_bound.json
cmp /tmp/scalar_bound.json "$W/scalar_bound.json"
for n in 14 16; do
  python "$OLD/verify_five.py" "$D" "$W/trial$n.json" /tmp/trial${n}_five.json
  python "$OLD/verify_mixture.py" "$D" "$W/trial$n.json" /tmp/trial${n}_seven.json
  cmp /tmp/trial${n}_five.json "$W/trial${n}_five.json"
  cmp /tmp/trial${n}_seven.json "$W/trial${n}_seven.json"
  python "$W/certificate_scope.py" "$D/reconstruction_13fit_2hold.json" "$D/../LITERAL_FIXED52_TRIAL_001.json" "$W/trial$n.json" >/tmp/trial${n}_scope.json
  cmp /tmp/trial${n}_scope.json "$W/trial${n}_scope.json"
done
```

Optional bounded optimization (NumPy/SciPy; last-coefficient and support variations can depend on LAPACK and ties; frozen rational outputs authoritative):
```sh
OPENBLAS_NUM_THREADS=1 python "$W/reduced_scan.py" "$D" "$OLD/parity_refine.py" /tmp/reduced_scan.json
python "$W/select_trial.py" "$W/reduced_scan.json" /tmp/trial
cmp /tmp/trial14.json "$W/trial14.json"
cmp /tmp/trial16.json "$W/trial16.json"
```
Checked in Python 3, NumPy 2.3.5 and SciPy 1.17.0. The fixed verification donor checks all three data source blobs and the MGF source pin; no optimizer needed. The 45-point matrix check is a coefficient identity check for homogeneous quadratics; not a random-point test. Methods and limits are in the note. Counts are archive coefficient/record counts, not native cost. No qualification.
