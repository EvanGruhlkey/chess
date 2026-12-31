#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
lean -o Game.olean -c Game.c ./Game.lean
lean -o Defense.olean -c Defense.c ./Defense.lean
leanc -O3 -DLEAN_EXPORTING -shared -o libDefense.so Game.c Defense.c
for m in Fast End Replay; do
  lean -o "$m.olean" -c "$m.c" "./$m.lean"
  leanc -O3 -DLEAN_EXPORTING -shared -o "lib$m.so" "$m.c"
done
check_lean_module() {
  echo "Checking $1"
  lean --load-dynlib=./libDefense.so --load-dynlib=./libFast.so --load-dynlib=./libEnd.so --load-dynlib=./libReplay.so -o "$1.olean" "./$1.lean"
}
for m in Base Depth13 Join ReplaySound; do check_lean_module "$m"; done
