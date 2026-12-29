# Reproducing the results

Use a freshly extracted directory, a 64-bit Linux system, a C++17 compiler with OpenMP, Python 3 with NumPy, xz, sha256sum and a POSIX shell. Use Lean 4.35.0 with Lake for the formal proofs. Allow about 12 GB of RAM for the independent check, 26 GB for Lean, and several GB of temporary storage. Use the scripts sequentially. Run `sha256sum -c MANIFEST.sha256` before building. The compilation scripts write local files, and the Lean script clears the local Lake build cache.

## Commands and expected results

1. `sh run_checks.sh` verifies the table by two methods and runs the certificates, six-candidate enumerations, deliberate failures and ballot sample. Expect `ALL CHECKS PASSED`. The C++ verifier accepts a matching rule and size from 1 through 8. The Python CLI accepts 5 through 8 and includes all smaller sizes in each run.
2. `sh run_independent.sh` builds the exact-size C++ checker, runs it on the rule and on two damaged copies that it must reject, and builds a second four-voter checker. It also checks the manuscript appendix, the 30-profile tree in Section 4, the example for Black's rule in Section 5 and a damaged Python rule. Expect `INDEPENDENT CHECKS PASSED`. Leave Python and C++ assertions enabled. The reported ValueError for the altered winner is intentional.
3. `sh run_lean.sh damaged` builds the eight-voter proof, requires `damaged table: check false`, then checks Sunil's original nine-voter proof. Only the eight-voter result uses native evaluation. The source is from [Sunil's repository](https://github.com/jessesuniljs1-collab/noshow-five-alternatives/blob/main/lean/NoShow9.lean) with SHA-256 `d8ccf3b78b4cfa12973ce301d485d49948ff4121480b2ed8306186e852a1dcc0`. Upstream pins Lean 4.36.0. Both files passed with 4.35.0 here.
4. `sh run_boundary.sh` after step 3 inserts the certificate and proof from Sunil's file into [the common model](lean/Threshold.lean.in). Inspect `build/Threshold.lean`. The command must exit successfully and print the axioms of `Boundary.exact_threshold`. These are propext, Classical.choice, Quot.sound and the native decision axiom for the eight-voter table.
5. `sh run_controls.sh` after step 3 tests two targeted changes to a one-voter state. Expect two PASS lines.
6. Optional PDF text comparison requires PyMuPDF. Run `python3 -B independent/compare_pdf.py` on the distributed PDF. It checks all certificate entries. The standalone TeX source builds with pdfLaTeX from the paper directory. Run it at least twice to resolve cross-references.

## Optional discovery replay

```sh
CADICAL=/path/to/cadical sh run_search.sh 8
sh run_search.sh 9
```

CaDiCaL 2.1.2 with default options reproduces the rule byte for byte. Other versions may yield another valid rule. At nine the search stops at propagation and reports impossibility for margin rules. The 28-profile proof establishes unrestricted impossibility.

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
| `third_party/verify_rule.py` | Sunil's checker, adapted: 64-bit integers, up to 8 voters and stronger validation |
| `check/mutate.py`, `check/mutate_cert.py` | Damaged copies that must be rejected |
| `check/ballots.py` | Sampled check on ballots, electorates of 1 to 8; fixed sample |
| `check/cert9.py` | Sunil's nine-voter certificate, for single-winner and set-valued rules |
| `check/lottery.py` | Lottery certificates: 8d + 29e >= 1, and Eckersley's 6d + 21e >= 1 |
| `check/lemma6.py` | Complete check of Eckersley's Lemma 6 |
| `check/six4.cpp` | Six candidates: a rule exists for up to four voters |
| `lean/` | Lean proof; `NoShow8.lean` has the definitions and the proof, `Table8.lean` the check |
| `search/` | Search program and conversion of the solver output |

`data/sunil_labelled_9.tsv` and `third_party/verify_rule.py` come from [Sunil's repository](https://github.com/jessesuniljs1-collab/noshow-five-alternatives) (MIT), as do the unchanged file `third_party/NoShow9.lean` and the model definitions in `lean/NoShow8.lean`. The three `eckersley_*.tsv` files transcribe Tables 1 and 2 and Appendix B of [Eckersley's paper](https://doi.org/10.5281/zenodo.25571469) (CC BY 4.0).

Tested with g++ 13.3.0, Python 3.12.3, numpy 2.5.5, CaDiCaL 2.1.2 and Lean 4.35.0.

## Independent materials

- `independent/independent.cpp` checks exact-size states using supporter counts. `independent/four.cpp` subtracts votes from aggregate counts for the six-candidate result.
- `data/sunil_additions.tsv` lists source, destination, voter, prefix length and prefix in one-based notation, transcribed from the paper's Appendix A. The weighted sum doubles the 20 to 22 addition and the Condorcet term at 20.
- `independent/appendix.py` reads the TeX and cross-checks both five-alternative TSVs. `independent/negative.py` validates the rule ranges and performs the Python negative control.
- `independent/forest.py` builds the 30-profile tree from the two five-alternative TSVs. It checks that the 37 conditions cannot all be met and that they can be after any one is dropped. It also checks the four-voter example for Black's rule.
- The [review record](REVIEW.md) explains what the checks establish. The [execution record](runs/status.txt) lists the rerun jobs. The logs reflect verified program versions. The release also includes a PDF and source comparison made during final packaging.
