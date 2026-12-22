"""Precision budget for certified enclosures of the FIXED52 margin (evidence C on frozen values, A for the
bound algebra). For each sufficient statement S with slack f = 1 - c*q: the symmetric relative error d on
(M, E) must satisfy d < f/(2-f); energy-only d < f/(1-f). With signed cancellation, per-term relative
precision must be d/kappa, kappa = sum|terms|/|total| (family_breakdown.json)."""
import json, math
from pathlib import Path
from fractions import Fraction as F
here = Path(__file__).resolve().parent
T = json.loads((here.parent / 'audit_mgf_integral.json').read_text())['totals']
M, H, A = F(T['mass']), F(T['H']), F(T['aux'])
kap = json.loads((here / 'family_breakdown.json').read_text())['cancellation']
CH = (36 + 8 * math.sqrt(14)) / 25
stmts = {
    'BU/BW quarter margin, 66/25': (66 / 25, float((A + H / 16) / M), 'H'),
    'quarter margin, exact C_H': (CH, float((A + H / 16) / M), 'H'),
    'A-only (eps -> 0), 66/25': (66 / 25, float(A / M), 'aux'),
    'A-only (eps -> 0), exact C_H': (CH, float(A / M), 'aux'),
}
out = {'C_H': CH, 'statements': {}}
for name, (c, q, ek) in stmts.items():
    f = 1 - c * q; ds = f / (2 - f); de = f / (1 - f)
    k = kap['aux']  # energy cancellation is dominated by aux; H has kappa of the same order
    out['statements'][name] = {
        'q': q, 'slack_f': f, 'symmetric_rel_error_max': ds, 'energy_only_rel_error_max': de,
        'per_family_rel_precision': ds / k['kappa_families'],
        'per_section_pair_rel_precision': ds / k['kappa_section_pairs'],
        'per_row_rel_precision': ds / k['kappa_rows'],
        'bits_per_row': -math.log2(ds / k['kappa_rows']),
        'mass_per_row_rel_precision': ds / kap['mass']['kappa_rows']}
(here / 'precision_budget.json').write_text(json.dumps(out, indent=1) + '\n')
for n, v in out['statements'].items():
    print(f"{n:32s} f={v['slack_f']:.6f} d_sym<{v['symmetric_rel_error_max']:.6f} fam {v['per_family_rel_precision']:.2e} pair {v['per_section_pair_rel_precision']:.2e} row {v['per_row_rel_precision']:.2e} ({v['bits_per_row']:.1f} bits)")
