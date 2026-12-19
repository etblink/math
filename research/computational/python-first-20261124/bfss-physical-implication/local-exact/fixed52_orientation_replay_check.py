"""Check the proved orientation formula on the exact archived MGF replay terms."""

import hashlib
import io
import json
import math
import sys
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile


PINS = {
    "LITERAL_FIXED52_TRIAL_001.json": "1737fd8df46d561530ccc7b8cd3d7f3bc223148d",
    "replay/audit_mgf_integral.py": "33ad0c17c119cc5ff61d15b29ff503a47da35541",
    "replay/audit_mgf_integral.json": "46998a342121a658140b3131621ed99dabcf6c33",
    "replay/reconstruction_13fit_2hold.json": "aef623abeed41d60c3c5ce1462c26a4582364964",
    "replay/reconstructed_grouped_integral.json": "9c2fb0559bd8d38b1165adfad469c8791aa43a34",
}


def blob(data):
    return hashlib.sha1(f"blob {len(data)}".encode() + b"\0" + data).hexdigest()


def replay(archive_path):
    counts = Counter()
    index_ranges = {}
    orientation_results = 0

    def checked_term(w1, w2, a, b, c, gamma, d, p, r, L, coef, q):
        assert b > 0 and b <= a and b <= c and gamma == (a + c) / 2
        assert d - p == gamma * b > 0 and p >= 0
        n = 3 + L - r
        assert 0 <= r <= 3 + L and r + n + 1 == 4 + L
        assert 0 <= q <= L
        counts[f"{w1},{w2}"] += 1
        for key, value in (("r", r), ("L", L), ("n", n), ("q", q)):
            prior = index_ranges.setdefault(key, [value, value])
            prior[:] = [min(prior[0], value), max(prior[1], value)]
        endpoint = gamma * b
        finite_sum = sum(
            Fraction(math.comb(n, j)) * p**j / ((2 * (r + j) + 1) * endpoint**(r + j))
            for j in range(n + 1)
        )
        # Divide out the common positive Gaussian scale, as in the reference receipt.
        return coef * finite_sum / (gamma**5 * d**(n + 1)) / gamma**q

    def checked_result(original, checked):
        nonlocal orientation_results
        assert original == checked
        orientation_results += 1
        return original

    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    with TemporaryDirectory(prefix="fixed52-orientation-") as scratch, ZipFile(archive_path) as archive:
        root = Path(scratch)
        assert len(set(archive.namelist())) == len(archive.namelist())
        for name, pin in PINS.items():
            data = archive.read(name)
            assert blob(data) == pin, name
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        program = root / "replay/audit_mgf_integral.py"
        source = program.read_text()
        loop = " result=F(0)\n for (r0,),coef in P.items():\n"
        tail = " return result/g**(5+i+l+n)\n"
        assert source.count(loop) == source.count(tail) == 1
        instrumented = source.replace(
            loop,
            " result=F(0);checked=F(0)\n for (r0,),coef in P.items():\n"
            "  checked+=checked_term(w1,w2,a,b,c,g,D0,hk,r0,L0,coef,i+l+n)\n",
        ).replace(tail, " return checked_result(result/g**(5+i+l+n),checked)\n")
        with redirect_stdout(io.StringIO()):
            exec(compile(instrumented, str(program), "exec"), {
                "__file__": str(program), "__name__": "__main__",
                "checked_term": checked_term, "checked_result": checked_result,
            })
        data = (root / "replay/audit_mgf_integral.json").read_bytes()
        assert blob(data) == PINS["replay/audit_mgf_integral.json"]
        archived = json.loads(data)

    return {
        "scope": "Exact term-domain and evaluation comparison for the Lean orientation formula against the pinned MGF replay.",
        "source_pins": PINS,
        "orientation_cache_entries_checked": orientation_results,
        "numerator_terms_checked": sum(counts.values()),
        "terms_by_ordered_width_pair": counts,
        "index_ranges": index_ranges,
        "section_pairs": archived["section_pairs"],
        "moment_cache_entries": archived["moment_cache"],
        "width_blocks_exact": archived["checks"]["width_blocks_exact"],
        "totals_exact": archived["checks"]["totals_exact"],
        "archived_receipt_replay_sha256": hashlib.sha256(data).hexdigest(),
    }


if __name__ == "__main__":
    print(json.dumps(replay(Path(sys.argv[1])), indent=2))
