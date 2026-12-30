# Scalar-family and angular-cutoff computational checkpoint

See [research note](../SCALAR_FAMILY_ANGULAR_HARDY_2026_12_29.md) for mathematical derivations and evidence limits. This is research A+C, not a native coefficient proof, not a qualification.

Run from the repository root (Python 3; standard library for fixed checks, NumPy/SciPy for proposal searches):
```sh
DATA=research/computational/python-first-20261124/bfss-physical-implication/local-exact
W=research/zero-modes-20261223/scalar-family-20261229
python "$W/verify_five.py" "$DATA" "$W/mixture16.json" /tmp/five_check.json
python "$W/verify_mixture.py" "$DATA" "$W/mixture16.json" /tmp/mixture16_check.json
cmp /tmp/five_check.json "$W/five_check.json"
cmp /tmp/mixture16_check.json "$W/mixture16_check.json"
python "$W/row_rank.py" "$DATA/../LITERAL_FIXED52_TRIAL_001.json" > /tmp/row_rank.json
cmp /tmp/row_rank.json "$W/row_rank.json"
python "$W/angular_bound.py"
```
The five-family check reads the reconstruction record containing all seven families but its arithmetic requests only the five scalar families. This is not a new source reconstruction. Both checks replay the same exact displayed ratio; the parity-sign control is retained. In the angular check, rational computations certify only the scalar bound after the stated analytical reduction. The script selects the minimum stored *exact* ratio, not the float.

For optional searches set OPENBLAS_NUM_THREADS=1. Each script uses arguments DATA, output JSON path, except mixture_scan additional max degree and optional secondary widths:
```sh
python "$W/radial_scan.py" "$DATA" /tmp/radial_scan.json
python "$W/shared_profile_scan.py" "$DATA" /tmp/shared_profile_scan.json
python "$W/enrichment_scan.py" "$DATA" /tmp/enrichment_scan.json
python "$W/enrichment_extended.py" "$DATA" /tmp/enrichment_extended.json
python "$W/parity_enrichment.py" "$DATA" /tmp/parity_enrichment.json
python "$W/parity_refine.py" "$DATA" /tmp/parity_refine.json
python "$W/mixture_scan.py" "$DATA" /tmp/mixture16.json 16
python "$W/mixture_scan.py" "$DATA" /tmp/mixture16b.json 16 37/10 37/10
```
The archived degree-14 mixture proposal used cap=17 (rather than 19), with starts (0,0,0), (0.1,0.1,0), (−0.1,−0.1,0). `mixture_scan.json` holds its frozen vectors and `mixture_check.json` the exact seven-family verification. Replay it by changing the cap and start list in a scratch copy of mixture_scan.py, or simply verify the frozen candidate. BLAS differences can change the rationalized proposals; exact checks of frozen candidates do not require an eigensolver. Survey includes unsuccessful trials. Radial scan ratios are floating estimates, with exact trace-cancellation checks only. All other final rational candidates were evaluated exactly, not all candidates are individually certified independently.

The shared-profile code reads the already existing width/extract donors; copies included solely to keep the replay self-contained (same source). The MGF engine validates its three frozen input blob hashes. No new native source computation, no archived binary dependencies needed for these scripts.
