"""Compare an exact-modular checker output with the independent Python-integer native output (same checker)."""
import json, sys
a, b = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
sa, sb = a.get("summary", {}), b.get("summary", {})
skip = {"seconds", "core_supports"}
diff = {k: (sa.get(k), sb.get(k)) for k in set(sa) | set(sb) if k not in skip and sa.get(k) != sb.get(k)}
print("summary differences (excluding timing):", diff)
print("pairs identical:", a.get("pairs") == b.get("pairs"), len(a.get("pairs", [])))
for k in ("core_gram",):
    if k in a and k in b: print(k, "identical:", a[k] == b[k])
