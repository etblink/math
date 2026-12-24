#!/usr/bin/env python3
"""Fail if the live navigation has gone stale. Working tree only, standard library only, a few seconds.

Checks: relative links in the live files; size budget of the entry page; every GREEN receipt from the network baseline's date onward is
either in the network or on the current-state page; no contract says "not dispatched" beside its own GREEN receipt.
Usage: check_navigation.py
"""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
LIVE = ["AGENTS.md", "README.md", "BFSS_ACTIVE_ROADMAP.md", "research/README.md", "research/CURRENT_STATE.md", "research/foundations/README.md",
        "research/maintenance/README.md", "research/maintenance/rska-pilot/NETWORK_GUIDE_2026_12_05.md",
        *(str(p.relative_to(ROOT)) for p in (ROOT / "research/maintenance/housekeeping-20261223").glob("*.md"))]
BUDGET = {"research/CURRENT_STATE.md": 6000}
errors = []
for f in LIVE:
    text = (ROOT / f).read_text()
    for link in re.findall(r"\]\(([^)\s]+)\)", text):
        if not re.match(r"https?:|#|mailto:", link) and not (ROOT / f).parent.joinpath(link.split("#")[0]).exists():
            errors.append(f"{f}: broken link {link}")
for f, n in BUDGET.items():
    size = len((ROOT / f).read_bytes())
    if size > n:
        errors.append(f"{f}: {size} bytes, budget {n}. Move history to a dated record.")
v7 = json.loads((ROOT / "research/maintenance/rska-pilot/network-v7.json").read_text())
known = set(v7["pins"])
state = (ROOT / "research/CURRENT_STATE.md").read_text()
since = "2026_12_11"
receipts = [p for p in subprocess.check_output(["git", "ls-files", "research"], cwd=ROOT, text=True).split("\n")
            if re.search(r"_GREEN_.*?(\d{4}_\d\d_\d\d)\.md$", p) and re.search(r"(\d{4}_\d\d_\d\d)\.md$", p).group(1) > since]
for p in receipts:
    if p not in known and Path(p).name not in state and "CUSTODY" not in p:
        errors.append(f"{p}: GREEN receipt in neither network-v7.json nor CURRENT_STATE.md")
for p in (ROOT / "research").rglob("*CONTRACT*.md"):
    gate = p.name.split("_CONTRACT")[0]
    if "not dispatched" in p.read_text()[:600].lower() and list(p.parent.glob(f"{gate}_GREEN*.md")):
        errors.append(f"{p.relative_to(ROOT)}: says not dispatched, but a GREEN receipt exists")
print("\n".join(errors) or f"navigation OK: {len(LIVE)} live files, {len(receipts)} GREEN receipts after {since}")
sys.exit(bool(errors))
