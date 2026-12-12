"""Finite replay of sparse color-sector reconstruction and signed exchange.

Run from the repository root with Python 3.10+ and Node. Uses the existing AO
generator in a temporary directory. No Lean qualification is inferred.
"""
from collections import Counter, defaultdict
from hashlib import sha1
import json
from math import gcd
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory


SEED = Path("lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52SeedData.lean")
GENERATOR = Path(__file__).with_name("generate_fixed52_color_template_library.mjs")
SECOND = sum(1 << (3 * j + 1) for j in range(8))


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def check_blob(path, expected):
    data = path.read_bytes()
    actual = sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    require(actual == expected, f"source drift in {path}")
    return data


def load_seed():
    data = check_blob(SEED, "ea83d318f36e1a2f169169dffc7b5a6efcebda46")
    blocks = re.findall(rb'"([0-9a-f]+)"', data)
    require(len(blocks) == 256, "seed block count")
    records = {}
    for high, block in enumerate(blocks):
        require(len(block) % 6 == 0, "truncated seed block")
        last = -1
        for word in re.findall(rb"......", block):
            low = int(word[:4], 16)
            value = int(word[4:], 16) - 128
            require(last < low and value != 0, "unordered or empty record")
            records[(high << 16) | low] = value
            last = low
    require(len(records) == 19136, "support")
    require(sum(v * v for v in records.values()) == 8072064, "seed norm")
    return records


def load_templates():
    check_blob(GENERATOR, "ea9de1498cbb9c7bba706ea967e7873281b73c32")
    with TemporaryDirectory() as tmp:
        run(["node", GENERATOR, SEED, tmp], check=True)
        entries = json.loads((Path(tmp) / "manifest.json").read_text())["entries"]
    vectors = {(e["k"], tuple(e["v"])) for e in entries}
    require(len(vectors) == len(entries) == 171, "catalog")
    for k, vector in vectors:
        require(len(vector) == 1 << k, "width")
        for u in range(1 << k):
            total = sum((-1 if u & (1 << j) else 1) * vector[u ^ (1 << j)]
                        for j in range(k))
            require(total == 0, "template residual")
    return vectors


def exchange(mask):
    """Swap the second and third modes of each triplet in exterior order."""
    changed = (mask ^ (mask >> 1)) & SECOND
    target = mask ^ changed ^ (changed << 1)
    sign = (-1) ** (mask & (mask >> 1) & SECOND).bit_count()
    return target, sign


def residual(seed, a, b):
    # Forward form of AP. Read the q bit and the spectator at the OUTPUT mask.
    values = defaultdict(int)
    for source, value in seed.items():
        for j in range(8):
            p, q = 3 * j + a, 3 * j + b
            if ((source >> p) ^ (source >> q)) & 1:
                dest = source ^ (1 << p) ^ (1 << q)
                parity = (dest >> q) & 1
                if q == p + 2:
                    parity ^= (dest >> (p + 1)) & 1
                values[dest] += 2 * (-1) ** parity * value
    return dict(values)


def reconstruct_01(seed, templates):
    # In plane 01 the spectator twist is identically one. Group by a mask
    # with both active bits cleared and an ordered tuple of active positions.
    sectors = defaultdict(dict)
    for mask, value in seed.items():
        active = tuple(p for p in range(0, 24, 3) if (mask >> p) & 3 in (1, 2))
        base = mask & ~sum(3 << p for p in active)
        u = sum(((mask >> (p + 1)) & 1) << i for i, p in enumerate(active))
        group = sectors[base, active]
        require(u not in group, "coordinate collision")
        group[u] = value

    recovered = Counter()
    used = set()
    coordinates = 0
    for (base, active), sparse in sectors.items():
        width = len(active)
        scale = gcd(*sparse.values()) * (1 if sparse[min(sparse)] > 0 else -1)
        vector = tuple(sparse.get(u, 0) // scale for u in range(1 << width))
        require((width, vector) in templates, "unknown template")
        used.add((width, vector))
        coordinates += len(vector)
        for u, v in enumerate(vector):
            if v:
                dest = base | sum(1 << (p + ((u >> i) & 1)) for i, p in enumerate(active))
                recovered[dest, scale * v] += 1
    require(recovered == Counter(seed.items()), "sparse reconstruction")
    require(used == templates, "unused template")
    require((len(sectors), coordinates) == (2392, 39856), "sector count")
    return {"sectors": len(sectors), "coordinates": coordinates, "templates": len(used),
            "nonzero_records": recovered.total(), "zero_slots": coordinates - recovered.total()}


def main():
    seed = load_seed()
    stats = reconstruct_01(seed, load_templates())
    fixed = unsigned_failures = 0
    for m, value in seed.items():
        target, sign = exchange(m)
        require(exchange(target) == (m, sign), "exchange involution")
        require(seed.get(target) == sign * value, "signed exchange")
        fixed += target == m
        unsigned_failures += seed[target] != value
    require((fixed, unsigned_failures) == (48, 7600), "exchange controls")

    # A nonzero probe distinguishes the sign rule even when the seed residuals vanish.
    for j in range(8):
        for bits in range(8):
            m = bits << (3 * j)
            target, sign = exchange(m)
            lhs = residual({target: sign}, 0, 2)
            rhs = {}
            for out, v in residual({m: 1}, 0, 1).items():
                dest, factor = exchange(out)
                rhs[dest] = factor * v
            require(lhs == rhs, "exchange of one-site delta residuals")
    counts = {}
    for a, b in [(0, 1), (0, 2), (1, 2)]:
        outputs = residual(seed, a, b)
        require(len(outputs) == 19904 and not any(outputs.values()), "full residual")
        counts[f"{a}{b}"] = len(outputs)
    damaged = seed.copy()
    del damaged[next(m for m in seed if exchange(m)[0] != m and (m & 3) in (1, 2))]
    require(any(residual(damaged, 0, 1).values()), "missing record control")
    print(json.dumps({"status": "SURVIVED_FINITE_TESTS", "plane_01": stats,
                      "exchange_fixed": fixed, "exchange_pairs": (len(seed) - fixed) // 2,
                      "unsigned_mismatches": unsigned_failures, "triplet_tests": 64,
                      "missing_record_detected": True, "destinations_all_zero": counts}, indent=2))


if __name__ == "__main__":
    main()
