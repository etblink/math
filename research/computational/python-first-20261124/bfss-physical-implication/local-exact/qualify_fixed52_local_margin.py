"""FIXED52 BV qualifier: strict CI build and replay of the local-margin closure (owner option B).

Modes
  preflight OUT  pins every module source of the closure of BFSSFixed52TrialMargin by Git blob,
                 scans the sources for sorry/admit/native_decide/axiom/implemented_by/extern,
                 verifies the November 28 archive, and regenerates the generated data modules
                 (TrialRows, MomentTable, RequestValues*) byte for byte from the committed inputs.
  build OUT      compiles the 83 modules in dependency order with the strict CI flags
                 (-DElab.async=false -DautoImplicit=false -DwarningAsError=true) against the
                 pinned Lean 4.34.1 / Mathlib d13f23b7, replays each with stock leanchecker,
                 requires every `#print axioms` root to use only propext, Classical.choice and
                 Quot.sound, and requires the named key roots. Writes bv-summary.json.
Each mode ends with one marker line: BFSS_FIXED52_BV_<MODE>_PASS.

What a GREEN run qualifies: `trial_local_margin` and its closure, i.e. the margin for the
audit-assembled double Gaussian-orientation integrals of the frozen rows. It does NOT qualify
their identification with BT's literal integrals (ledger obligations O1-O5).
"""
import hashlib, json, os, re, subprocess, sys, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
L = ROOT / "research/computational/python-first-20261124/bfss-physical-implication/local-exact"
ARCHIVE = ROOT / "research/computational/python-first-20261124/original-archives/BFSS_fixed52_complete_computational_certificate_2026-11-28.zip"
ARCHIVE_SHA256 = "049469a0b3fe72849708a001906412efdc8ed965958e4f2302804408eecf2608"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = "-DElab.async=false -DautoImplicit=false -DwarningAsError=true"

# Dependency order (each module imports only Mathlib and earlier modules) with source blob pins.
MODULES = [
    ('BFSSFixed52ScalarMargin', 'f334657404b35f5dc419dbaec6fb4082655c4a0c'),
    ('BFSSFixed52OrientationMoment', '13060f80c757fcd42a262a39efbd2ccff82e58a2'),
    ('BFSSFixed52SphereLaw', 'b87503a17897f52936cfb6cac5021a071ea3c99d'),
    ('BFSSFixed52GaussianVolume', 'cdd20630b4691635af97f21cc83158bbde08c2a1'),
    ('BFSSFixed52WeightedMoments', 'ff71758e8cb2abef6139b1101a597981e0e3fc1b'),
    ('BFSSFixed52Stein', 'a28ca718bcc4ba7377db6b6af2321eb060fa6517'),
    ('BFSSFixed52CorrelatedStein', '1d932b436ee2b53ad4c45c0f1c751e102becfd46'),
    ('BFSSFixed52CovarianceMoments', '6d8c251fc8f681d35236468d5f7855a8b65b4068'),
    ('BFSSFixed52MomentUniqueness', '44bac92481d8d028120b81508a4c741aa5ebfcf4'),
    ('BFSSFixed52GramRecursion', '80d349df49476ae4d8f93c3834188447671ef962'),
    ('BFSSFixed52HaffIdentity', '610802a239f7cf789405733453fb42762741c312'),
    ('BFSSFixed52HaffPowerSum', '9b67ab6e76ec8c739edf7b88f3236f59df3043cc'),
    ('BFSSFixed52PairInverse', '3a65526e2ca433390703a6efc28a4e9cc7b3c0bd'),
    ('BFSSFixed52OrientationSum', 'b69d8b27cf5039f58b8d03a51c4b053b3b5ab174'),
    ('BFSSFixed52MomentChecker', 'a78c092c21b2c13aa77d538d74cd774c87b9f9f5'),
    ('BFSSFixed52OrientationBridge', '1550e272645f07cc572bd2a9683e674f050dc865'),
    ('BFSSFixed52MomentTable', '62e6c2524204fecdf3dd2d5814a97108a4db1f38'),
    ('BFSSFixed52GramInvariants', '2b9cf43e4fbbe686e055a5f08415b21bf50a39d2'),
    ('BFSSFixed52RequestIntegral', '5616ea1da9d650033b4e089cd0b8ac894e26ad32'),
    ('BFSSFixed52RequestCert', '9be5ed163bc8932085ffd265a6756182348203e2'),
    ('BFSSFixed52Assembly', '322be060c55442e5bf880f9a0b9f31932c8a13be'),
    ('BFSSFixed52TrialRows', '9affc5bc8856e63a7c57879f5c7b9c6526cb839f'),
    ('BFSSFixed52TrialAssembly', 'cc9d0f8d4151e40f58b3c1a7557a081d2a40db25'),
    ('BFSSFixed52RequestValues00', '202b8591a50aab15c20a30d8f41bc68f9d9ff291'),
    ('BFSSFixed52RequestValues01', '39c51d7970ccb8f32030cabfcdde07e40da72103'),
    ('BFSSFixed52RequestValues02', 'fa303946a0a03cc9114d8d616dc68683dfb7edda'),
    ('BFSSFixed52RequestValues03', 'e5e3eef13db5f4d1f86f5acd6475e277e72370aa'),
    ('BFSSFixed52RequestValues04', '8223e924df887ae0266975342f0cc17846e3c7fc'),
    ('BFSSFixed52RequestValues05', 'a703eaed5a0f4dfd5caa73b5be1a3959af27dfdc'),
    ('BFSSFixed52RequestValues06', 'b3d6a26a0e4d2b75001e78ec0dbf312dd08a867f'),
    ('BFSSFixed52RequestValues07', '4ffdbe3f01a8aca5cfd6e60baa242c109e28083b'),
    ('BFSSFixed52RequestValues08', '5a5b5d6abf11244c9f674b3616b740ab48231644'),
    ('BFSSFixed52RequestValues09', 'b39acad2a483f7680c4e1e38bdb98d2717793b43'),
    ('BFSSFixed52RequestValues10', '42746534e36847c67d9d6380ccef4df35063963c'),
    ('BFSSFixed52RequestValues11', '1f47605f5e2121b0d7914c1ce5f6c78be18ed3ea'),
    ('BFSSFixed52RequestValues12', '0fc4c923ac6d74640016661f3152c101acb17c2c'),
    ('BFSSFixed52RequestValues13', '3a838eeb5cd37fbc990ff6cb2413cb36c2214469'),
    ('BFSSFixed52RequestValues14', 'b72ea52e10ef1d2e5f3ece8fba968e90c5c5f602'),
    ('BFSSFixed52RequestValues15', 'd990a7e9684122d44cdc9bb98feef5a8cd406bae'),
    ('BFSSFixed52RequestValues16', 'a6639ee6bdb4d5bdebdf6f01d7bce669b85bf1ce'),
    ('BFSSFixed52RequestValues17', '1b340b3eadfa71a2b5fb977625a1a75acbc017c1'),
    ('BFSSFixed52RequestValues18', 'f76abc0e8d8f59551da3ebcfc14978c860f33e54'),
    ('BFSSFixed52RequestValues19', 'f5cb192b1effbed8c19f080db34a241106a14db5'),
    ('BFSSFixed52RequestValues20', 'd25b85f877a949c911ec0ead6ce64b5116099506'),
    ('BFSSFixed52RequestValues21', 'bc3ba787615ce0dddbf73bd3369388a30ea1c4a7'),
    ('BFSSFixed52RequestValues22', '0b545d17a591f157280075a384570cbb67804f6d'),
    ('BFSSFixed52RequestValues23', '7bc920445237f211868136c8b3a0900e86a99b45'),
    ('BFSSFixed52RequestValues24', '7f8e1ab7e24c79f957052b888d7d587cb740e6ff'),
    ('BFSSFixed52RequestValues25', '3f688ae6842647cd8c6eeafd1d5985bd2047b908'),
    ('BFSSFixed52RequestValues26', 'ffd8982f84cbe859285dd0f825b316b94ede895b'),
    ('BFSSFixed52RequestValues27', '2fd41c800ea853d4d5b0bdd569b26ad6dfdba76c'),
    ('BFSSFixed52RequestValues28', '2fd630570d7c575d01b0b3f87fe45230b6c22c9c'),
    ('BFSSFixed52RequestValues29', 'fb20346f81c266f0d3cd001f93bfac3156507cde'),
    ('BFSSFixed52RequestValues30', 'a7bf50c00ecb976c31806723ba67a51c78b9ed0b'),
    ('BFSSFixed52RequestValues31', '11e2b9b1ad8e278ecd863caa50348bf2c741f931'),
    ('BFSSFixed52RequestValues32', 'b0c7f3df1ba993883668ad8b8294881312dc8402'),
    ('BFSSFixed52RequestValues', '495e2ccad167316b0b1b117bb83d939666d6b09c'),
    ('BFSSFixed52TrialContribs', '2044e44df0d724ea61133a7b4694301473bca210'),
    ('BFSSFixed52AssemblyHint', '48dcec2453b854c2981cb50a9ea183dd0a863f8c'),
    ('BFSSFixed52TrialSums00', 'da1c08b78a6ef738f1a93824af9ece11c7a404b4'),
    ('BFSSFixed52TrialSums01', '6ab8eef23699522fefc1be5faa39cb5d2a756879'),
    ('BFSSFixed52TrialSums02', '313308976c4f1e50044b6882f9df599caaadeabc'),
    ('BFSSFixed52TrialSums03', '3dc23c8ed3f2d164a86771dc7444edcae9b3be22'),
    ('BFSSFixed52TrialSums04', '950767ff6a8845f78d11a68dfc5b0920b71fc1bc'),
    ('BFSSFixed52TrialSums05', '27b950c259c23ef37cec0d769386b6e387518b37'),
    ('BFSSFixed52TrialSums06', '41ed2a3835689881883e5781729c893839e9bc65'),
    ('BFSSFixed52TrialSums07', '108313aaad388944131e30f1c37f378d7541dd90'),
    ('BFSSFixed52TrialSums08', 'ab40bc2e21f97efd9ff69ae4ba09f4d7f548ea95'),
    ('BFSSFixed52TrialSums09', 'eb358ffae94dd30fdd05eb43966af196acad1d1e'),
    ('BFSSFixed52TrialSums10', '4d37b7cbb67c27390107500f8b50e9475151c336'),
    ('BFSSFixed52TrialSums11', '181456efd9f3df71aba869eb69c3d235fb3597c2'),
    ('BFSSFixed52TrialSums12', '7d06073f692c72a3681a6d0f43292c533d692d2c'),
    ('BFSSFixed52TrialSums13', '491b951b73eb07f14c2648642c0ca8130eaa4a70'),
    ('BFSSFixed52TrialSums14', '4f15c0abeecfd2da91741294b29fb5fedb2e5836'),
    ('BFSSFixed52TrialSums15', '0841dce0b1a573d5375df14125d921b442bff165'),
    ('BFSSFixed52TrialSums16', 'cadf34633a6cf2702c88cb2083a84430af17c06c'),
    ('BFSSFixed52TrialSums17', '8484d54d8a197634af906de3488bb76cd781c026'),
    ('BFSSFixed52TrialSums18', '900fb6d97b5264b02441ee765d1c2b486699d6c2'),
    ('BFSSFixed52TrialSums19', '480a92e0acea2e62e224d797635d92acea8bfb82'),
    ('BFSSFixed52TrialSums20', '2a861cf6e129377a8fae2cbb16eed16c338de3ef'),
    ('BFSSFixed52TrialSums21', '6d3d49a96fcb44a0f1b5b8c8e7f9192c60510971'),
    ('BFSSFixed52TrialSums22', '66995219a17b0238904241d1781fb988210003fd'),
    ('BFSSFixed52TrialMargin', '99749db50a0ad25b41b985ccd3a81a15da38d8da')]

GENERATORS = {
    'gen_fixed52_trial_rows.py': '0d16b9cd9e4417f522b2c9e27704f0c8a291065d',
    'gen_fixed52_moment_table.py': 'b5544332b2f0a497a6c0552078fc173f02c87977',
    'gen_fixed52_request_values.py': '3486661527b82bf1b9a06ffa2cbb1d59594dace1',
    'explore_haff_power_sum_relations.py': '5f0f051b5ffe2e75a4ccb4ac6857935faa9dc1e3',
    'explore_haff_invariant_recursion.py': 'b8c0f482902d2e8ee00b5cd5c8bff175b6e618b8',
    'explore_o9_orientation_chain.py': '14ee8df3e0de49b8c8d30f063beb401198b4c40c',
    'audit_mgf_integral.py': '33ad0c17c119cc5ff61d15b29ff503a47da35541'}

KEY_ROOTS = {
    "BFSSFixed52SphereLaw": ["FCP.BFSSFixed52SphereLaw.sphere_rational_replay"],
    "BFSSFixed52MomentUniqueness": ["FCP.BFSSFixed52MomentUniqueness.IsMomentFunctional.unique",
                                    "FCP.BFSSFixed52MomentUniqueness.exists_moment",
                                    "FCP.BFSSFixed52MomentUniqueness.gaussian_polynomial_integral"],
    "BFSSFixed52HaffIdentity": ["FCP.BFSSFixed52HaffIdentity.haff"],
    "BFSSFixed52MomentChecker": ["FCP.BFSSFixed52MomentChecker.checkAll_sound"],
    "BFSSFixed52MomentTable": ["FCP.BFSSFixed52MomentChecker.table_ok",
                               "FCP.BFSSFixed52MomentChecker.table_moments"],
    "BFSSFixed52OrientationBridge": ["FCP.BFSSFixed52OrientationBridge.kind_integral"],
    "BFSSFixed52RequestIntegral": ["FCP.BFSSFixed52RequestIntegral.request_integral"],
    "BFSSFixed52RequestValues": ["FCP.BFSSFixed52RequestValues.trial_requests"],
    "BFSSFixed52AssemblyHint": ["FCP.BFSSFixed52AssemblyHint.assembled_eqH"],
    "BFSSFixed52TrialMargin": ["FCP.BFSSFixed52TrialMargin.massLoc_eq",
                               "FCP.BFSSFixed52TrialMargin.HLoc_eq",
                               "FCP.BFSSFixed52TrialMargin.auxLoc_eq",
                               "FCP.BFSSFixed52TrialMargin.rational_margin",
                               "FCP.BFSSFixed52TrialMargin.trial_local_margin"],
}

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*axiom\s", re.M)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def preflight(out):
    names = [m for m, _ in MODULES]
    assert len(names) == len(set(names)) == 83
    for m, pin in MODULES:
        data = (L / f"{m}.lean").read_bytes()
        assert blob(data) == pin, (m, blob(data))
        text = data.decode()
        assert not FORBIDDEN.search(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)), m
        for imp in re.findall(r"^import (\S+)", text, re.M):
            if imp.startswith("BFSSFixed52"):
                assert imp in names[:names.index(m)], (m, imp)
            else:
                assert imp.startswith("Mathlib"), (m, imp)
    for g, pin in GENERATORS.items():
        assert blob((L / g).read_bytes()) == pin, g
    assert hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() == ARCHIVE_SHA256
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        for gen, arg in (("gen_fixed52_trial_rows.py", tmp / "BFSSFixed52TrialRows.lean"),
                         ("gen_fixed52_moment_table.py", tmp / "BFSSFixed52MomentTable.lean"),
                         ("gen_fixed52_request_values.py", tmp)):
            subprocess.run([sys.executable, "-I", str(L / gen), str(arg)], check=True, cwd=tmp, env=env,
                           stdout=subprocess.DEVNULL)
        regenerated = sorted(p.name for p in tmp.glob("*.lean"))
        for name in regenerated:
            assert (tmp / name).read_bytes() == (L / name).read_bytes(), name
        print(f"regenerated byte-identical: {len(regenerated)} modules")
    (out / "bv-pins.json").write_text(json.dumps({"modules": MODULES, "generators": GENERATORS}, indent=1))
    print("BFSS_FIXED52_BV_PREFLIGHT_PASS")


def build(out):
    obj = out / "olean"
    logs = out / "logs"
    obj.mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    summary = {"modules": {}, "roots": {}}
    lean_dir = ROOT / "lean"
    for m, pin in MODULES:
        assert blob((L / f"{m}.lean").read_bytes()) == pin, m
        start = time.time()
        cmd = (f'LEAN_PATH="$LEAN_PATH:{obj}" lean -R "{L}" {FLAGS} -o "{obj}/{m}.olean" "{L}/{m}.lean"')
        c = subprocess.run(["lake", "env", "bash", "-c", cmd], cwd=lean_dir, capture_output=True, text=True,
                           timeout=3600)
        (logs / f"{m}.compile.log").write_text(c.stdout + c.stderr)
        assert c.returncode == 0 and (obj / f"{m}.olean").is_file(), (m, (c.stdout + c.stderr)[-3000:])
        r = subprocess.run(["lake", "env", "bash", "-c", f'LEAN_PATH="$LEAN_PATH:{obj}" leanchecker -v "{m}"'],
                           cwd=lean_dir, capture_output=True, text=True, timeout=3600)
        (logs / f"{m}.replay.log").write_text(r.stdout + r.stderr)
        assert r.returncode == 0 and f"replaying {m}" in r.stdout + r.stderr, (m, (r.stdout + r.stderr)[-3000:])
        text = (c.stdout + c.stderr).replace("\n", " ")
        roots = {n: [x.strip() for x in a.split(",") if x.strip()]
                 for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
        roots.update({n: [] for n in re.findall(r"'([^']+)' does not depend on any axioms", text)})
        for n, ax in roots.items():
            assert set(ax) <= STANDARD, (m, n, ax)
        for n in KEY_ROOTS.get(m, []):
            assert n in roots, (m, n)
        summary["roots"].update(roots)
        olean = (obj / f"{m}.olean").read_bytes()
        summary["modules"][m] = {"source_blob": pin, "olean_sha256": hashlib.sha256(olean).hexdigest(),
                                 "wall_seconds": round(time.time() - start)}
        print(f"MODULE {m} PASS secs={summary['modules'][m]['wall_seconds']} roots={len(roots)}", flush=True)
    summary["key_roots"] = KEY_ROOTS
    (out / "bv-summary.json").write_text(json.dumps(summary, indent=1))
    print("BFSS_FIXED52_BV_BUILD_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    {"preflight": preflight, "build": build}[mode](out)
