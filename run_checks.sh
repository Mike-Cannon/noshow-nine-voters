#!/bin/sh
# Verifies everything except the search and the Lean proof. Needs g++ with OpenMP, Python 3 with numpy, xz, about 6 GB of memory.
# Stops with a nonzero exit status at the first failure; the last line is printed only if every check passed.
set -e; unset PYTHONOPTIMIZE
cd "$(dirname "$0")"; mkdir -p build
xz -dc data/rule_n8.txt.xz > build/rule_n8.txt
echo "7c7aabed40f6fcb35324cafc23e32cd78812f041f57e477fd28ef8b50a6a1d87  build/rule_n8.txt" | sha256sum -c
g++ -O3 -fopenmp -o build/verify check/verify.cpp
printf '%s\n' '-1 -1 -1 -1 -1 -1 -1 -1 -1 -1 4' > build/one.txt
build/verify 1 build/one.txt
echo "== exhaustive check"; build/verify 8 build/rule_n8.txt
echo "== second exhaustive checker (adapted from Sunil)"
python3 third_party/to_npz.py build/rule_n8.txt third_party/rule_n8.npz
python3 third_party/verify_rule.py 8

# must_fail NAME STATUS LINE COMMAND...: the command must exit with STATUS and print exactly LINE.
must_fail() {
  name=$1; want=$2; text=$3; shift 3; got=0
  "$@" > "build/$name.log" 2>&1 || got=$?
  if [ "$got" -ne "$want" ] || ! grep -Fxq -- "$text" "build/$name.log"; then
    echo "SABOTAGE TEST FAILED: $name (exit $got, expected $want and '$text')"; exit 1; fi
  echo "rejected as expected: $name: $text"
}
printf '%s\n' '-2147483648 0 0 0 0 0 0 0 0 0 0' > build/invalid.txt
must_fail invalid 2 "INVALID INPUT line 1: margin out of range" build/verify 2 build/invalid.txt
must_fail invalid_size 2 "usage: verify N rule.txt (1 <= N <= 8)" build/verify 9 build/invalid.txt
echo "== sabotage of the rule"
python3 check/mutate.py build/rule_n8.txt build
must_fail bad_open 1 "missing 0 | Condorcet violations 0 | participation violations 1080" build/verify 8 build/bad_open.txt
must_fail bad_condorcet 1 "missing 0 | Condorcet violations 120 | participation violations 600" build/verify 8 build/bad_condorcet.txt
must_fail bad_delete 1 "missing 120 | Condorcet violations 0 | participation violations 1920" build/verify 8 build/bad_delete.txt
must_fail bad_parity 2 "INVALID INPUT line 5001: mixed parity" build/verify 8 build/bad_parity.txt
must_fail bad_winner 2 "INVALID INPUT line 5001: winner out of range" build/verify 8 build/bad_winner.txt

echo "== certificates"
python3 check/cert9.py data/sunil_labelled_9.tsv
python3 check/lottery.py sunil data/sunil_labelled_9.tsv
python3 check/lottery.py eckersley data/eckersley_profiles.tsv
python3 check/lemma6.py data/eckersley_lotteries.tsv
echo "== sabotage of the certificates"
python3 check/mutate_cert.py data build
must_fail cert9 1 "nine-voter certificate: not settled by propagation" python3 check/cert9.py build/bad_sunil.tsv
must_fail lottery5 1 "CERTIFICATE FAILED: a listed prefix does not match its ballot" python3 check/lottery.py sunil build/bad_sunil.tsv
must_fail lottery6_prefix 1 "CERTIFICATE FAILED: a listed prefix does not match its ballot" python3 check/lottery.py eckersley build/bad_eckersley.tsv
must_fail lottery6_extra 1 "CERTIFICATE FAILED: expected 22 profiles of 8 voters" python3 check/lottery.py eckersley build/bad_eckersley_extra.tsv
must_fail lottery6_sum 1 "CERTIFICATE FAILED: not the stated inequality" python3 check/lottery.py eckersley build/bad_eckersley_sum.tsv
must_fail lemma6_loss 1 "LEMMA 6 CHECK FAILED: loss too large" python3 check/lemma6.py build/bad_lotteries_loss.tsv
must_fail lemma6_table 1 "LEMMA 6 CHECK FAILED: two lotteries for one tournament" python3 check/lemma6.py build/bad_lotteries.tsv

echo "== six candidates, four voters"
g++ -O3 -fopenmp -o build/six4 check/six4.cpp; build/six4
must_fail six4_control 1 "SIX-CANDIDATE CHECK FAILED" build/six4 control

echo "== sampled ballots"; python3 check/ballots.py build/rule_n8.txt 1
echo ALL CHECKS PASSED
