#!/bin/sh
# Finds a rule again and verifies it. usage: CADICAL=/path/to/cadical sh run_search.sh N
# N = 5..8 finds a rule; N = 9 reports that no margin-based rule exists.
# The archived rule came from CaDiCaL 2.1.2 with default options. Another version may find a different, equally valid rule.
set -e; unset PYTHONOPTIMIZE
case "${1:-}" in 5|6|7|8|9) ;; *) echo "choose 5 through 9"; exit 2;; esac
cd "$(dirname "$0")"; mkdir -p build; g++ -O3 -fopenmp -o build/ns search/ns.cpp
rm -f build/n$1.cnf build/found_n$1.txt; build/ns $1 build/n$1.cnf; if [ ! -f build/n$1.cnf ]; then [ "$1" = 9 ] && exit 0; exit 1; fi
S="${CADICAL:-cadical}"; echo "CaDiCaL $("$S" --version)"
code=0; "$S" build/n$1.cnf > build/n$1.log || code=$?
grep '^s ' build/n$1.log; [ $code -eq 10 ] || { echo "no rule found (solver exit $code)"; exit 1; }
python3 search/extract.py build/n$1.cnf build/n$1.log build/found_n$1.txt
g++ -O3 -fopenmp -o build/verify check/verify.cpp; build/verify $1 build/found_n$1.txt
sha256sum build/found_n$1.txt
if [ $1 = 8 ]; then
  xz -dc data/rule_n8.txt.xz > build/rule_n8.txt
  code=0; cmp -s build/rule_n8.txt build/found_n8.txt || code=$?
  case $code in
    0) echo "identical to the archived rule";;
    1) echo "a different rule from the archived one; it passed the check above";;
    *) echo "could not compare with the archived rule"; exit 1;;
  esac
fi
