#!/bin/sh
# Lean 4.35.0 proof that eight voters do not force the paradox. Needs lake on PATH, python3, xz and about 21 GB of memory.
# "damaged" as argument also runs the check on a table with one winner changed, which must be rejected.
set -e
cd "$(dirname "$0")/lean"
mkdir -p ../build; xz -dc ../data/rule_n8.txt.xz > ../build/rule_n8.txt
echo "7c7aabed40f6fcb35324cafc23e32cd78812f041f57e477fd28ef8b50a6a1d87  ../build/rule_n8.txt" | sha256sum -c
python3 -I -c '
import sys
e=open("even.txt","w"); o=open("odd.txt","w")
for l in open("../build/rule_n8.txt"):
    a=l.split(); (o if int(a[0])%2 else e).write(a[10])'
rm -rf .lake/build   # Table8.lean embeds even.txt and odd.txt; start clean so that a changed table is never missed
lake build NoShow8Final
if [ "$1" = damaged ]; then lake build trial; out=$(.lake/build/bin/trial damaged); echo "damaged table: $out"
  [ "$out" = "check false" ] || { echo "SABOTAGE TEST FAILED"; exit 1; }; fi
lean ../third_party/NoShow9.lean
