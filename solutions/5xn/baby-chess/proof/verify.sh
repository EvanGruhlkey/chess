#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
lean -o Game.olean -c Game.c ./Game.lean
lean -o Check.olean -c Check.c ./Check.lean
lean -o Data.olean ./Data.lean
lean -o Rank.olean ./Rank.lean
lean -o Bits.olean ./Bits.lean
lean -o King.olean ./King.lean
# The shared library is generated solely from the two Lean sources.
# It accelerates Lean's native_decide. No handwritten C or C++ is used.
leanc -O3 -DLEAN_EXPORTING -shared -o libFast.so Game.c Check.c
mkdir -p logs
printf '%s\n' CertBc CertQc CertCapture CertA3 CertNc CertCycle CertPush CertStrategy CertCase7 CertKnight CertBishop CertPawn CertQueen CertParent CertWhite CertSix |
 xargs -P "${JOBS:-4}" -I '{}' bash -c 'set -e; echo "Checking $1"; time lean --load-dynlib=./libFast.so -o "$1.olean" "./$1.lean" >"logs/$1.log" 2>&1; cat "logs/$1.log"' _ '{}'
lean --load-dynlib=./libFast.so -o Finish.olean ./Finish.lean
