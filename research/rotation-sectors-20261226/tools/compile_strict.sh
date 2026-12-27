#!/bin/bash
# strict compile against the clean rebuild (/tmp/q1/out), not the older workspace files
f=$1; d=$(dirname $(realpath $f)); T=~/.elan/toolchains/leanprover--lean4---v4.34.1/bin
LP=$(sed "s,/home/claude/repos/math/lean/.lake/build/lib/lean,/tmp/rwe/oai," /tmp/nuo/lean_path.txt)
env LEAN_PATH="$LP:/tmp/q1/out:/tmp/nsq/by/bu" $T/lean -R $d -M 9000 -DElab.async=false -DautoImplicit=false -DwarningAsError=true -o /tmp/q1/out/$(basename $f .lean).olean $f
