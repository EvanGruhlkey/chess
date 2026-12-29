#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
lean -o Core.olean Core.lean
lean -o Sound.olean Sound.lean
lean -o Data.olean Data.lean
for i in 0 1 2 3 4 5; do
  echo "Checking Part$i"
  lean -o Part$i.olean Part$i.lean
done
lean Result.lean
