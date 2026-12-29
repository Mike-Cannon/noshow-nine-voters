#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
mkdir -p build
xz -dc data/rule_n8.txt.xz > build/independent.txt
echo '7c7aabed40f6fcb35324cafc23e32cd78812f041f57e477fd28ef8b50a6a1d87  build/independent.txt' | sha256sum -c
g++ -O3 -std=c++17 independent/independent.cpp -o build/exact
build/exact < build/independent.txt
echo '== damaged rules for the exact-size checker'
python3 check/mutate.py build/independent.txt build
# must_fail NAME TEXT: the checker must abort on build/NAME.txt with the assertion TEXT.
must_fail() {
  if build/exact < "build/$1.txt" > "build/exact_$1.log" 2>&1; then echo "SABOTAGE TEST FAILED: $1 accepted"; exit 1; fi
  grep -Fq -- "$2" "build/exact_$1.log" || { echo "SABOTAGE TEST FAILED: $1, wrong reason"; exit 1; }
  echo "rejected as expected: $1: $2"
}
must_fail bad_condorcet 'a==w'
must_fail bad_open 'rank[y]<=rank[old]'
g++ -O3 -std=c++17 -fopenmp independent/four.cpp -o build/four
build/four
python3 -B independent/negative.py
python3 -B independent/appendix.py
python3 -B independent/forest.py
echo 'INDEPENDENT CHECKS PASSED'

