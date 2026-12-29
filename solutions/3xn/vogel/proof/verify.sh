#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
for module in Game Check; do
  lean -o "$module.olean" -c "$module.c" "./$module.lean"
done
# Only Lean-generated code. No external search engine or move generator.
leanc -O3 -DLEAN_EXPORTING -shared -o libVogel.so Game.c Check.c
for module in White Black Result Play Examples; do
  echo "Checking $module"
  lean --load-dynlib=./libVogel.so -o "$module.olean" "./$module.lean"
done
