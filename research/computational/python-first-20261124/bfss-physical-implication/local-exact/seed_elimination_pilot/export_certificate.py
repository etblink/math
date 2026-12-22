"""Export a kernel-checkable elimination certificate for FIXED52 seed uniqueness (evidence C, exact mod p).

Generators: exactly the set Lean uses for the seed's qualified invariance:
  the 8 star-plane bilinears Gamma_i Gamma_8 (Lean planeK, AJ annihilation) and the colour bilinears
  for c = 1, 2 (Lean sourceFiberFermionColorGenerator, BE frozenFiber_two_generators_zero).
Torus weights use planes 01, 34, 56, 78 and colour 0; each is a commutator of two generators above, so it
annihilates any vector those generators annihilate.

Steps:
 (1) rebuild the F_p equation system of ../o5_singlet_reduction/uniqueness_star_planes_fp.py with that set;
 (2) decompose unknowns into connected components of the row graph (blocks that decouple exactly);
 (3) run union-find elimination recording FACTS: sparse linear forms f with f.c = 0 for every solution c,
     each certified as f = alpha*row + sum_i mu_i * f_i (earlier facts), checked by exact sparse arithmetic;
 (4) check the certificate with an independent Python checker identical in logic to the Lean checker.
Usage: export_certificate.py OUT_DIR [block_rank]   (block_rank 0 = smallest non-trivial block, -1 = largest)"""
import os, sys, json, itertools, time
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); osr = os.path.join(here, '..', 'o5_singlet_reduction')
OUT = sys.argv[1]; os.makedirs(OUT, exist_ok=True)
src = open(os.path.join(osr, 'uniqueness_star_planes_fp.py')).read()
old = 'gens = [terms_fp(spin_gen(p, 8)) for p in range(8)] + [terms_fp(col_gen(a)) for a in range(3)]'
assert old in src
src = src.replace(old, 'gens = [terms_fp(spin_gen(p, 8)) for p in range(8)] + [terms_fp(col_gen(a)) for a in (1, 2)]')
src = src[:src.index('parent = list(range(n))')]
ns = {'__file__': os.path.join(osr, 'uniqueness_star_planes_fp.py'), '__name__': 'ex'}
t0 = time.time(); exec(compile(src, 'uniq_setup', 'exec'), ns); print('system built', round(time.time() - t0), 's', flush=True)
P_, rows, n, zero = ns['P_'], ns['rows'], ns['n'], ns['zero']
inv = lambda a: pow(a, P_ - 2, P_)
# --- full elimination (unrestricted), recording facts
def eliminate(row_ids):
    parent = {}; ratio = {}; dead = {}; facts = []; rel = {}   # rel[u] = fact index of (c_u - ratio[u] c_parent[u]); dead fact index
    def F(u): return parent.get(u, u)
    def find(u):
        # returns root; compresses path with derived facts
        chain = []
        while F(u) != u: chain.append(u); u = F(u)
        root = u
        for x in reversed(chain[:-1] if chain else []):
            pass
        # compress from the top of the chain downward: x -> parent(x) -> ... -> root
        for x in reversed(chain):
            px = parent[x]
            if px != root:
                # c_x - r_x c_px = 0 and c_px - r_px c_root = 0  =>  c_x - r_x r_px c_root = 0
                r = ratio[x] * ratio[px] % P_
                vec = {x: 1, root: (-r) % P_}
                facts.append({'alpha': 0, 'row': None, 'uses': [[rel[x], 1], [rel[px], ratio[x]]], 'fact': vec})
                parent[x] = root; ratio[x] = r; rel[x] = len(facts) - 1
        return root
    used = 0; changed = True; rounds = 0
    while changed:
        changed = False; rounds += 1
        for ri in row_ids:
            r = rows[ri]; groups = {}; uses = []
            for j, v in r:
                g = find(j)
                if j != g:
                    uses.append([rel[j], (-v) % P_])                  # subtract v * (c_j - ratio_j c_g)
                    coef = v * ratio[j] % P_
                else:
                    coef = v
                if g in dead:
                    uses.append([dead[g], (-coef) % P_]); continue    # subtract coef * (c_g)
                groups[g] = (groups.get(g, 0) + coef) % P_
            live = {g: a for g, a in groups.items() if a}
            if len(live) == 1:
                (g, a), = live.items()
                al = inv(a); facts.append({'alpha': al, 'row': ri, 'uses': [[i, m * al % P_] for i, m in uses], 'fact': {g: 1}})
                dead[g] = len(facts) - 1; changed = True; used += 1
            elif len(live) == 2:
                (g1, a1), (g2, a2) = live.items()
                al = inv(a2); rr = (-a1) * al % P_
                facts.append({'alpha': al, 'row': ri, 'uses': [[i, m * al % P_] for i, m in uses], 'fact': {g2: 1, g1: (-rr) % P_}})
                parent[g2] = g1; ratio[g2] = rr; rel[g2] = len(facts) - 1; changed = True; used += 1
    return facts, parent, dead, rounds, used
# --- independent checker (same logic as the Lean checker)
def check(facts):
    for t, s in enumerate(facts):
        acc = {}
        if s['row'] is not None:
            for j, v in rows[s['row']]: acc[j] = (acc.get(j, 0) + s['alpha'] * v) % P_
        for i, m in s['uses']:
            assert i < t
            for j, v in facts[i]['fact'].items(): acc[j] = (acc.get(j, 0) + m * v) % P_
        for j, v in s['fact'].items(): acc[j] = (acc.get(j, 0) - v) % P_
        if any(acc.values()): return False, t
    return True, None
# --- blocks: connected components of unknowns through rows
par = list(range(n))
def fd(u):
    while par[u] != u: par[u] = par[par[u]]; u = par[u]
    return u
for r in rows:
    a = fd(r[0][0])
    for j, _ in r[1:]:
        b = fd(j)
        if a != b: par[b] = a
comp = {}
for u in range(n): comp.setdefault(fd(u), []).append(u)
rows_of = {}
for i, r in enumerate(rows): rows_of.setdefault(fd(r[0][0]), []).append(i)
blocks = sorted(((len(us), len(rows_of.get(c, [])), c) for c, us in comp.items()))
parity = {c: sorted({int(bin(int(zero[u])).count('1') % 2) for u in us}) for c, us in comp.items()}
print('blocks', len(blocks), 'sizes (unknowns, rows) smallest', blocks[:5], 'largest', blocks[-3:], flush=True)
# full-system result with this generator set
t1 = time.time(); facts_all, parent_all, dead_all, rounds_all, used_all = eliminate(range(len(rows)))
roots = {u for u in range(n) if parent_all.get(u, u) == u}; free = [g for g in roots if g not in dead_all]
ok_all, bad = check(facts_all)
summary = {'generators': '8 star planes (i,8) + colour c = 1, 2 (exactly the Lean qualified-annihilation set)',
           'prime': P_, 'zero_weight_states': n, 'equations': len(rows), 'blocks': len(blocks),
           'block_sizes_unknowns_rows': [[a, b2] for a, b2, _ in blocks],
           'block_parities': [parity[c] for _, _, c in blocks],
           'full_elimination': {'rounds': rounds_all, 'row_steps': used_all, 'facts': len(facts_all),
               'fact_terms': sum(len(f['fact']) for f in facts_all), 'use_terms': sum(len(f['uses']) for f in facts_all),
               'free_root_groups': len(free), 'python_checker_ok': ok_all, 'seconds': round(time.time() - t1)}}
print(json.dumps(summary['full_elimination']), flush=True)
# pilot block
rank = int(sys.argv[2]) if len(sys.argv) > 2 else 0
nontriv = [x for x in blocks if x[1] > 0]
bu, br, bc = nontriv[rank]
fb, pb, db, rb, ub = eliminate(rows_of[bc])
rootsb = {u for u in comp[bc] if pb.get(u, u) == u}; freeb = [g for g in rootsb if g not in db]
okb, _ = check(fb)
summary['pilot_block'] = {'rank': rank, 'unknowns': bu, 'rows': br, 'parity': parity[bc], 'facts': len(fb),
                          'row_facts': sum(1 for f in fb if f['row'] is not None), 'free_root_groups': len(freeb),
                          'python_checker_ok': okb, 'max_uses': max(len(f['uses']) for f in fb),
                          'max_row_len': max(len(rows[i]) for i in rows_of[bc])}
# relabel for export: rows used, unknown indices local to the block
used_rows = sorted({f['row'] for f in fb if f['row'] is not None}); rmap = {r: k for k, r in enumerate(used_rows)}
umap = {u: k for k, u in enumerate(sorted(comp[bc]))}
cert = {'prime': P_, 'unknowns': bu, 'rows': [[[umap[j], v] for j, v in rows[r]] for r in used_rows],
        'steps': [{'alpha': f['alpha'], 'row': (rmap[f['row']] if f['row'] is not None else None), 'uses': f['uses'],
                   'fact': sorted([[umap[j], v] for j, v in f['fact'].items()])} for f in fb],
        'zero_masks': [int(zero[u]) for u in sorted(comp[bc])], 'free_root_groups': len(freeb)}
json.dump(cert, open(os.path.join(OUT, 'pilot_certificate.json'), 'w'))
json.dump(summary, open(os.path.join(here, 'export_summary.json'), 'w'), indent=1)
print(json.dumps(summary['pilot_block']), flush=True)
