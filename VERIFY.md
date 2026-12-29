# Eight-voter rule for five candidates: data and checks

`sh run_checks.sh` runs every check except the search and the Lean proof: a few minutes and 6 GB of memory. It needs g++ with OpenMP, Python 3 with numpy, and xz. It stops at the first failure, and prints `ALL CHECKS PASSED` as its last line only if everything passed. That includes damaged copies of the rule and of each certificate, which must be rejected with exactly the expected message.

`CADICAL=/path/to/cadical sh run_search.sh 8` finds a rule again and verifies it (about two minutes). CaDiCaL 2.1.2 with default options gives the identical file; another version may give a different valid rule. With 9 it reports that no margin-based rule exists.

`sh run_lean.sh` builds the Lean proof (Lean 4.35.0, about 21 GB of memory, two to three minutes on 16 cores). `lean/NoShow8Final.lean` states the theorem: a Condorcet extension with participation exists for eight named voters, and it depends only on the majority margins. It does not state that this rule equals the formula below; the two exhaustive checkers cover that. The table check uses `native_decide`, so the theorem trusts the Lean compiler and runtime as well as the kernel; the printed axiom list shows this. `sh run_lean.sh damaged` also runs the check on a table with one winner changed, and fails unless that table is rejected.

## The rule

`data/rule_n8.txt.xz` has 1,924,233 lines. Each has ten margins, in the order ab, ac, ad, ae, bc, bd, be, cd, ce, de, then a winner. Candidates a-e are 0-4.

- The margin M[x][y] is the number of voters preferring x to y, minus the number preferring y to x.
- For a permutation p of 0-4, relabel by C[p(x)][p(y)] = M[x][y].
- Take permutations in lexicographic order of (p(0), ..., p(4)). Use the first p for which C is a listed line with winner w.
- The rule elects the x with p(x) = w.

Example where the order of permutations matters: the margins `8 0 -6 -8 -8 -8 -8 -8 -6 0` give p = (1, 2, 3, 4, 0) and the listed line `8 8 6 0 8 0 -6 -8 -8 -8` with winner 0, so the rule elects candidate 4 (e).

SHA-256: compressed `399c39b2e5673197db82ffb7e3786bb2df688888b061a3a32b58a4dc282afa2f`, unpacked `7c7aabed40f6fcb35324cafc23e32cd78812f041f57e477fd28ef8b50a6a1d87`.

## Files

| File | Purpose |
|---|---|
| `check/verify.cpp` | Exhaustive check without symmetry reduction; rejects malformed input |
| `third_party/verify_rule.py` | Sunil's checker, adapted: 64-bit integers, up to 8 voters |
| `check/mutate.py`, `check/mutate_cert.py` | Damaged copies that must be rejected |
| `check/ballots.py` | Sampled check on ballots, electorates of 1 to 8; fixed sample |
| `check/cert9.py` | Sunil's nine-voter certificate, for single-winner and set-valued rules |
| `check/lottery.py` | Lottery certificates: 8d + 29e >= 1, and Eckersley's 6d + 21e >= 1 |
| `check/lemma6.py` | Complete check of Eckersley's Lemma 6 |
| `check/six4.cpp` | Six candidates: a rule exists for up to four voters |
| `lean/` | Lean proof; `NoShow8.lean` has the definitions and the proof, `Table8.lean` the check |
| `search/` | Search program and conversion of the solver output |

`data/sunil_labelled_9.tsv` and `third_party/verify_rule.py` come from [Sunil's repository](https://github.com/jessesuniljs1-collab/noshow-five-alternatives) (MIT), as do the model definitions in `lean/NoShow8.lean`. The three `eckersley_*.tsv` files transcribe Tables 1 and 2 and Appendix B of [Eckersley's paper](https://doi.org/10.5281/zenodo.25571469) (CC BY 4.0).

Tested with g++ 13.3.0, Python 3.12.3, numpy 2.5.5, CaDiCaL 2.1.2 and Lean 4.35.0.
