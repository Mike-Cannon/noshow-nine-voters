# Revision record

## Version 1.1.2

The published article of Brandt, Matthäus and Saile (2022) was compared with the authors' online copy, which version 1.1.1 had relied on. Its Table 2 gives the same sizes for Black's rule and the no-show paradox. The paper now cites that table and says that its own four-voter example is smaller than the entry there. The mathematics, rule and programs are unchanged. All scripts were run again on this version.

## Version 1.1.1

GPT Astra 6.3, Claude Fable 5.2 and Gemini Neon reviewed version 1.1.0 and a draft of version 1.1.1. They reported no error in the main theorems or computations. The rule, its data file and the theorem for single winners are unchanged. The revision corrects credit and scope.

* **Lottery bound.** The theorem is now stated for five alternatives. The paper says that Eckersley's bound is stronger for six or more, and gives a second derivation from Eckersley's Corollary 9. [forest.py](independent/forest.py) checks that derivation.
* **Lottery and set-valued thresholds.** The paper now cites Proposition 1 and Theorem 9 of Brandt, Geist and Peters and says that only the eight-voter half is new.
* **Black's rule.** The rule for three voters is named. That part is not claimed as new. The paper cites Brandt, Matthäus and Saile (2022) and describes how their five-voter examples differ from its own four-voter example.
* **Cloning argument removed.** Version 1.1.0 extended the lottery bound to more alternatives by cloning. That argument is no longer needed.
* **Negative controls.** The exact-size C++ checker is now also run on two damaged rules, which it must reject.
* **Smaller corrections.** The participation failure is defined for a pool of one voter. The README no longer says that programs compare the Lean rule with the distributed file. Sunil's first public version is cited. The [search record](PRIOR-ART.md) has been extended.

Claude Opus 5.6 also wrote a new checker for the eight-voter rule and repeated the six-alternative enumeration. Both agreed with the archived programs. That code is kept in the author's research archive and is not part of this package.

## Version 1.1.0

This record covers AI referee reports on version 1.0.0, followed by new computations and a manuscript revision. The reviewers were Claude Fable 5.2 and Gemini Carbon. They did not execute the archived verification jobs. The results below come from separate runs. The author has not personally verified the proofs or programs. Independent human replication and conventional peer review remain outstanding.

### Mathematical scope

* **One threshold statement.** Section 3 states the exact theorem. [Boundary.exact_threshold](lean/Threshold.lean.in) uses a common feasibility predicate, imports the eight-voter result and checks Sunil's certificate again with the same ranking type. Its restriction proof adds a permanently abstaining voter. The final axiom list retains the eight-voter native computation. The proof concerns existence. It does not assert that the Lean witness equals the text file.
* **Unrestricted impossibility.** Section 4 derives the deterministic impossibility by assigning probability one to the elected candidate. This covers rules using voter identities. The search at nine establishes only a restricted result. The unmodified [upstream proof](third_party/NoShow9.lean) was also run separately.
* **Ties.** Section 5 explains why testing every tied Borda winner justifies relabelling even when the implemented tie-break uses fixed candidate names. The zero margin table has a two-voter realization. The empty electorate serves only to initialize reachability.
* **Six-alternative bounds.** Section 5 supplies the hypotheses and proof of the mixing argument. At a mixed edge one compares the two lotteries at the strict-winner endpoint before applying participation. This bounds the directed loss. The quantitative failure in the abstract is a worst-case probability.
* **Order of elimination.** Sunil's propagation order empties domain 12. Testing entire winner sets instead finds an incompatible pair of domains on the edge from 2 to 12. Neither order nor the first empty domain is essential. The single-sided propagation tests are inconclusive for their respective general problems.

### Reproducibility

* Three complete verifiers check the explicit rule. The separately written C++ program was developed after reading the earlier code. It enumerates exact sizes using fixed-radix pairwise support counts. [Results](runs/independent.txt) agree with the adapted Python verifier. The lower comparison count for the first C++ checker reflects merging repeated states.
* A [second four-voter checker](independent/four.cpp) independently subtracts ballots from aggregate counts. Both programs found 62,467,440 normalized cases, none empty. The enumeration is a covering family and may include isomorphic cases.
* The nine-voter additions are explicit [data](data/sunil_additions.tsv). The [appendix check](independent/appendix.py) compares both TSVs with the TeX, recomputes winners, additions and coefficients, and tests singletons and all nonempty sets. The optional [PDF check](independent/compare_pdf.py) compares the rendered certificate with those source cells.
* The main C++ verifier checks its arguments, handles a one-voter input and validates integer ranges before taking absolute values. Its supported domain is 1 through 8 with a matching rule file. The primary Python checker uses explicit exceptions even with optimization. The converter confirms every key and winner. Lottery inputs have explicit mode, index, multiplicity and proper-prefix checks. The four-voter checker no longer needs the nonstandard umbrella header or the trailing-zero builtin.
* The release exercises incorrect winners, missing rows, malformed integers, bad size and parity, damaged certificates, an inverted scoring rule, an incorrect Python archive and Lean mutations. See [check logs](runs/checks.txt), [Lean log](runs/lean.txt) and [targeted Lean controls](runs/controls.txt). Rejection of these cases does not establish safety on arbitrary hostile files.
* The original Python checker already included the script-relative path. Version 1.1.0 documents the actual validation changes. [Search evidence](PRIOR-ART.md) covers the priority question separately from correctness. The paper describes known work as of its search date and makes no absolute priority guarantee.

### Scope of verification

The finite calculations are reproducible without a solver. Search replay requires CaDiCaL for eight voters. Proofs of secondary statements use mathematics and explicit enumerations. The Lean theorem formalizes the deterministic threshold only. No human or institutional endorsement is implied.
