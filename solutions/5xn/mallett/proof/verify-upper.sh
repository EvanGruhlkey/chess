#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
bash prepare.sh upper
lean --version
lean -o Game.olean -c Game.c ./Game.lean
lean -o Defense.olean -c Defense.c ./Defense.lean
leanc -O3 -DLEAN_EXPORTING -shared -o libDefense.so Game.c Defense.c
for m in Base Ranking Final Theorem Examples; do
  lean --load-dynlib=./libDefense.so -o "$m.olean" "./$m.lean"
done
