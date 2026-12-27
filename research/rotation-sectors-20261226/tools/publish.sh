# usage: pub.sh "message" ; commits, regenerates network, checks, commits, pushes
set -e
cd /home/claude/repos/math
H=research/maintenance/housekeeping-20261223; G=research/maintenance/rska-pilot/NETWORK_GUIDE_2026_12_05.md
ci(){ git add -A; test "$(git diff --cached | grep -acE 'gh[sp]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9]{10,}|C:.User[s]')" = 0; git -c user.name="Evan Kotler" -c user.email="etblink@users.noreply.github.com" commit -qm "$1

Drafted by Claude (Opus 5.6) acting as Project Lead."; }
OLD=$(grep -oE 'needs `[0-9a-f]{40}' $G | head -1 | cut -c8-)
ci "$1"; C=$(git rev-parse HEAD)
python3 $H/tools/build_network_v7.py $H/data $C | tail -1
sed -i "s/$OLD/$C/g; s/\`${OLD:0:9}\`/\`${C:0:9}\`/g" $G
node research/maintenance/rska-pilot/network.mjs check > /tmp/net.json; grep -E '"result"|"records"' /tmp/net.json; grep -q '"result": "PASS"' /tmp/net.json
python3 $H/tools/check_navigation.py > /tmp/nav.txt || { cat /tmp/nav.txt; exit 1; }; tail -1 /tmp/nav.txt
ci "Regenerate network V7"
git fetch -q origin main; test -z "$(git log --oneline HEAD..origin/main)"
git push -q origin HEAD:main; git fetch -q; git rev-parse HEAD origin/main; git status --short | head
