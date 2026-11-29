#!/usr/bin/env bash
set -euo pipefail
: "${OMA_FC:?Set OMA_FC to an absolute path to a private writable cached checkout at the specified pin}"
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$tmp" init -q
git -C "$tmp" fetch --depth=1 https://github.com/lefttosolve2/open-math-agents.git de9ab84f406e3e67a09e32382a45e45c96001694
git -C "$tmp" checkout -q --detach FETCH_HEAD
cd "$tmp"
mkdir -p statements proofs
curl -fsSL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/6274e22206314de6fee0da2defbd577ad9d9a0e7/statements/oeis-a365593.lean -o statements/oeis-a365593.lean
test "$(git hash-object statements/oeis-a365593.lean)" = 5dbf5725561c12c907abbf2ae0459298ab67179d
cp "$here/oeis-a365593.lean" proofs/
bash tools/check.sh proofs/oeis-a365593.lean
