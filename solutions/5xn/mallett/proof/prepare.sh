#!/usr/bin/env bash
# Expand untrusted hints. All chess claims are checked separately by Lean.
set -euo pipefail
cd "$(dirname "$0")"
workers=${JOBS:-1}
[[ "$workers" =~ ^[1-9][0-9]*$ ]] || { echo "JOBS must be a positive integer" >&2; exit 2; }

gzip -dc strategy.hex.gz > strategy.hex.tmp
grep '  strategy.hex$' inputs.sha256 | sed 's/strategy.hex$/strategy.hex.tmp/' | sha256sum -c --quiet -
mv strategy.hex.tmp strategy.hex
if [[ ${1:-} == upper ]]; then exit 0; fi

mkdir -p moves
cc -std=gnu11 -O3 unpack.c -o unpack
cc -std=c11 -O2 expand.c -o expand
unpack_one() {
  local file=$1
  if [[ -f "$file" ]] && echo "$2  $file" | sha256sum -c --quiet - 2>/dev/null; then return 0; fi
  local name=${file#moves/}
  xz -dc "tables/${name%.dat}.xz" | ./expand | ./unpack > "$file.tmp"
  echo "$2  $file.tmp" | sha256sum -c --quiet -
  mv "$file.tmp" "$file"
}
export -f unpack_one
awk '$2 ~ /^moves\// {print $2, $1}' inputs.sha256 |
  xargs -P "$workers" -n2 bash -euo pipefail -c 'unpack_one "$1" "$2"' _
sha256sum -c --quiet inputs.sha256
