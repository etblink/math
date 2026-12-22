import pickle, sys, time, os
S = pickle.load(open('/tmp/natall/native_system.pkl', 'rb'))
P = S['P']; n = len(S['Z']); keys = S['keys']; rows = S['rows_p']
excl = set(os.environ.get('EXCL', '').split(',')) - {''}
sel = [i for i, k in enumerate(keys) if k[0] not in excl]
print('rows kept', len(sel), 'of', len(rows), 'excluded', sorted(excl), flush=True)
inv = lambda a: pow(a, P - 2, P)
parent = list(range(n)); ratio = [1] * n; dead = [False] * n; size = [1] * n
def find(j):
    r = 1
    while parent[j] != j: r = r * ratio[j] % P; j = parent[j]
    return j, r
used = set(); changed = True; rounds = 0; steps = 0; t0 = time.time()
while changed:
    changed = False; rounds += 1
    for ri in sel:
        if ri in used: continue
        order = []; A = {}
        for j, a in rows[ri]:
            g, r = find(j)
            if dead[g]: continue
            if g not in A: A[g] = 0; order.append(g)
            A[g] = (A[g] + a * r) % P
        live = [g for g in order if A[g]]
        if len(live) == 1:
            dead[live[0]] = True; used.add(ri); changed = True; steps += 1
        elif len(live) == 2:
            g1, g2 = live
            if size[g1] >= size[g2]: parent[g2] = g1; ratio[g2] = (-A[g1]) * inv(A[g2]) % P; size[g1] += size[g2]
            else: parent[g1] = g2; ratio[g1] = (-A[g2]) * inv(A[g1]) % P; size[g2] += size[g1]
            used.add(ri); changed = True; steps += 1
roots = {find(j)[0] for j in range(n)}; live = [g for g in roots if not dead[g]]
import collections
print('steps', steps, 'rounds', rounds, 'live roots', len(live), 'secs', round(time.time() - t0),
      sorted(collections.Counter(keys[r][0] for r in used).items()), flush=True)
