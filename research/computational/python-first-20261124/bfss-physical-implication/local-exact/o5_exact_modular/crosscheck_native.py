"""Exact comparison of the modular certificates' core Gram with the independent Python-integer native
outputs (../o5_mass_native_check/out_<fixture>.json): string equality of exact rationals."""
import json, sys
for fx in sys.argv[1:]:
    a = json.load(open(f"mass_exact_certificates/mass_exact_{fx}.json"))["core_gram"]
    b = json.load(open(f"../o5_mass_native_check/out_{fx}.json"))["core_gram"]
    print(fx, "entries", len(a), len(b), "identical:", a == b)
