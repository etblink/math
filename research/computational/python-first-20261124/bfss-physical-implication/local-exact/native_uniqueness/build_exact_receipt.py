"""Assemble native_uniqueness_exact_receipt.json from the run logs of 2026-12-22 (paths as used in that run)."""
import json, hashlib, os, glob, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); NB = '/tmp/nb'
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
load = lambda p: json.load(open(p)) if os.path.exists(p) else []
runs = {k: load(f'{NB}/{f}') for k, f in [('bracket_and_early', 'runs.json'), ('data_modules', 'runs_data.json'),
        ('kernel_probes', 'runs_probe.json'), ('semantic_modules', 'runs_sem.json'), ('exact_segments', 'runs_exact.json'),
        ('replay_semantic_and_segments_0_116', 'runs_replay.json'), ('replay_117_212', 'runs_replayA.json'),
        ('replay_213_308_and_final', 'runs_replayB.json'), ('replay_reruns', 'runs_replayC.json')]}
for k in runs:
    for r in runs[k]: r.pop('tail', None)
seg = [r for r in runs['exact_segments'] if r['label'].startswith('ExactSeg') and r['exit'] == 0]
segmap = {r['label']: r for r in seg}
replays = {}
for k in runs:
    if k.startswith('replay'):
        for r in runs[k]:
            if r['exit'] == 0: replays[r['label'][7:]] = r
mods = ['NativeBracket', 'NativePackedEquations', 'NativePhase', 'NativeCompute', 'NativeInZData', 'NativeExactChecker',
        'NativeGenerators', 'NativeTermData', 'NativeTermLink', 'NativeInZSpec', 'NativeSupport', 'NativeHintData',
        'NativeCompleteDefs'] + [f'NativeCompleteBuckets{k}' for k in range(8)] + [f'NativeCompleteChk{k}' for k in range(8)] + \
       ['NativeComplete', 'NativeUniqueness', 'NativeUniquenessFinal']
src = {m: sha(f'{HERE}/{m}.lean') for m in mods}
olean = {m: sha(f'{NB}/{m}.olean') for m in mods + ['NativeCertData', 'ExactLine']}
gen = {m: sha(f'{NB}/{m}.lean') for m in ['NativeCertData', 'ExactLine']}
seghash = hashlib.sha256(''.join(sha(f'{NB}/ExactSeg{k}.lean') for k in range(309)).encode()).hexdigest()
allm = mods + ['NativeCertData', 'ExactLine'] + [f'ExactSeg{k}' for k in range(309)]
rec = {
 'schema': 'fixed52-native-seed-uniqueness-exact-v1', 'date': '2026-12-22 Pacific',
 'evidence': 'L (strict local elaboration with kernel decide; stock leanchecker replay of every listed module); not staged, not qualified',
 'final_theorems': {'FCP.NativeUniquenessFinal.native_invariant_pair': ['propext', 'Classical.choice', 'Quot.sound'],
                    'FCP.NativeUniquenessFinal.native_invariant_line': ['propext', 'Classical.choice', 'Quot.sound'],
                    'FCP.NativeUniquenessFinal.native_seed_characterization': ['propext', 'Classical.choice', 'Quot.sound'],
                    'FCP.ExactLine.all_checks': ['propext', 'Quot.sound'],
                    'FCP.NativeBracket.bivectorK_bracket': ['propext', 'Classical.choice', 'Quot.sound']},
 'qualified_inputs_used_as_hypotheses_or_imports': {'LB1C1 covariance (import)': 43901524171, 'AJ star annihilation (hypothesis content)': 48645709860,
                    'BE R3 colour chain (hypothesis content)': 49907672429},
 'certificate': {'exact_cert_json_sha256': '1d4b64444bc54e6c36a6f366ec1612299df442dc5a70dcfccb4d5ecd9c4886a3',
                 'gz_path': 'certificates/native_exact_certificate.json.gz', 'gz_sha256': sha(f'{HERE}/certificates/native_exact_certificate.json.gz'),
                 'note': 'flip fields in the JSON predate the Lean group-order correction; emit_lean.py recomputes them',
                 'unknowns': 79712, 'steps': 79711, 'root_unknown': 52678, 'root_state': 10802545, 'ratio_height_max': 26,
                 'denominators': [1, 2, 3, 6], 'colour0_used': False, 'max_kept_terms': 28},
 'generated_modules_sha256': {**gen, 'ExactSeg0..308 (concatenated sha256 of sources)': seghash},
 'sources_sha256': src, 'olean_sha256': olean,
 'segments': {'count': len(seg), 'sizes': '10 x 500 + 299 x 250 records', 'seconds_total': round(sum(r['seconds'] for r in seg), 1),
              'peak_rss_mb_max': max(r['peak_rss_mb'] for r in seg)},
 'replay': {'modules': len(allm), 'passed': sum(1 for m in allm if m in replays), 'missing': [m for m in allm if m not in replays],
            'seconds_total': round(sum(replays[m]['seconds'] for m in allm if m in replays), 1),
            'peak_rss_mb_max': max(replays[m]['peak_rss_mb'] for m in allm if m in replays)},
 'runs': runs}
json.dump(rec, open(f'{HERE}/native_uniqueness_exact_receipt.json', 'w'), indent=1)
print(json.dumps({k: rec[k] for k in ('segments', 'replay')}, indent=1))
