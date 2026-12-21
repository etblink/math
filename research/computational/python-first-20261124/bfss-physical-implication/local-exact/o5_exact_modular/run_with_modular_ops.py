"""Run an unchanged native O5 checker with ops replaced by ops_modular (exact multi-prime CRT). Writes the
checker's own outputs plus OUT.modular_stats.json (primes, modulus and bound bits, script blobs).
Usage: python3 -I run_with_modular_ops.py CHECKER.py [checker args...]"""
import os, sys, json, hashlib, runpy
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import importlib
ops_modular = importlib.import_module(os.environ.get("O5_OPS_BACKEND", "ops_c"))
sys.modules["ops"] = ops_modular
checker = os.path.abspath(sys.argv[1]); sys.argv = [checker] + sys.argv[2:]
def blob(p):
    raw = open(p, "rb").read(); return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
runpy.run_path(checker, run_name="__main__")
stats = dict(ops_modular.STATS); stats["checker"] = os.path.basename(checker); stats["checker_blob"] = blob(checker)
stats["ops_backend_blob"] = blob(os.path.join(here, ops_modular.__name__ + ".py")); stats["c_source_blob"] = blob(os.path.join(here, "o5fock.c")); stats["modular_blob"] = blob(os.path.join(here, "modular.py"))
stats["argv"] = sys.argv[1:]; stats["perturbed_seed"] = bool(os.environ.get("O5_PERTURB_SEED"))
out = [a for a in sys.argv[1:] if a.endswith(".json")]
json.dump(stats, open((out[-1] if out else "run") + ".modular_stats.json", "w"), indent=1)
print("MODULAR_STATS", json.dumps(stats))
