#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
bash prepare.sh
bash base.sh
verify_module() {
  echo "Checking $1"
  lean -j1 --load-dynlib=./libDefense.so --load-dynlib=./libFast.so --load-dynlib=./libEnd.so --load-dynlib=./libReplay.so -o "$1.olean" "./$1.lean"
}
for m in Ranking Final Theorem Examples; do verify_module "$m"; done
export -f verify_module
workers=${JOBS:-1}
[[ "$workers" =~ ^[1-9][0-9]*$ ]] || exit 2
awk '$2 == 0 { print toupper(substr($1,1,1)) substr($1,2) }' all.plan |
  xargs -P "$workers" -n1 bash -euc 'verify_module "$1"' _
while read -r name move count; do
  if [[ "$move" != 0 ]]; then verify_module "${name^}"; fi
done < all.plan
verify_module Remaining15
verify_module Exact
