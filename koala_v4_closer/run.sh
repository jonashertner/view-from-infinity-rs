#!/bin/sh
set -eu
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

TMP_OUT=$(mktemp)
trap 'rm -f "$TMP_OUT"' EXIT

{
  python3 audit_hygiene.py
  python3 unified_tree.py
  python3 cano_and_tails.py
} > "$TMP_OUT"

diff -u verification.txt "$TMP_OUT"
echo "EXACT_DIFF_ZERO"
