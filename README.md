# The no-show paradox with five alternatives needs nine voters

Mike Cannon · Version 1.0.0 · 29 December 2026 · [PDF](paper/noshow-five-alternatives-nine.pdf) · [TeX](paper/noshow-five-alternatives-nine.tex) · [How to verify](VERIFY.md)

The full paper follows. Below it are [how the results were found](#how-the-results-were-found) and [how to check them](#check-the-results).

## Abstract

A Condorcet extension elects the Condorcet winner whenever there is one. Participation requires that no voter gets a better outcome by abstaining. Let $`n^*(m)`$ be the least number of potential voters for which no single-winner Condorcet extension on $`m`$ alternatives satisfies participation. Brandt, Geist and Peters proved $`n^*(4)=12`$, and Sunil proved $`7\le n^*(5)\le 9`$. We give a rule for five alternatives and up to eight voters, found with a SAT solver and checked exhaustively. The existence of such a rule is also proved in Lean, using compiled evaluation for the exhaustive step. Hence $`n^*(5)=9`$. The same threshold holds for lottery-valued rules under strong stochastic-dominance participation, and for set-valued rules that satisfy both optimistic and pessimistic participation. We also give a quantitative form of the nine-voter impossibility. Applied to random five-element subsets, the rule also determines a constant left open by Eckersley for six alternatives and eight voters: under exact participation, the least possible probability of failing to elect a Condorcet winner is $`1/6`$. Finally, we show that $`n^*(6)\ge5`$.

## 1. Introduction

Moulin \[4\] proved that every Condorcet extension suffers from the no-show paradox once there are four alternatives and 25 potential voters: at some profile, a voter would do better by staying away. Brandt, Geist and Peters \[1\] found the exact number for four alternatives, which is twelve. Their method was to encode the problem for a SAT solver. With five alternatives the number of possible ballots stopped them.

Two recent preprints consider more alternatives. Sunil \[5\] proved that nine voters suffice for the paradox with five alternatives and that six do not, and asked for the exact value. Eckersley \[3\] proved that eight voters suffice with six alternatives, and studied how far Condorcet consistency and participation must fail for lottery-valued rules. We settle the case of five alternatives. We searched arXiv, Zenodo, Hexagon, GitHub and Semantic Scholar through 29 December 2026, screened the titles of all 79 works that OpenAlex lists as citing \[1\], and found no earlier rule for seven or eight voters. We could not search Google Scholar. The search for earlier versions of the results in Sections 4 and 5 was less extensive.

**Theorem 1.** For five alternatives there is a Condorcet extension that satisfies participation for every electorate of at most eight voters. It is anonymous and depends only on the majority margins.

With Sunil’s upper bound this gives $`n^*(5)=9`$, both for all rules and for rules that depend only on the margins. Table 1 shows what is now known. An impossibility for $`m`$ alternatives extends to $`m+1`$ by Lemma 1 of \[1\], so $`n^*`$ never increases from $`m=4`$ on. It falls strictly from four to five alternatives and again from five to six.

| Alternatives | $`n^*(m)`$ | Source                                     |
|:-------------|:-----------|:-------------------------------------------|
| 4            | 12         | \[1\]                                      |
| 5            | 9          | $`\le 9`$: \[5\]; $`\ge 9`$: Theorem 1     |
| 6            | 5 to 8     | $`\le 8`$: \[3\]; $`\ge 5`$: Proposition 8 |
| 7 or more    | 4 to 8     | $`\le 8`$: \[3\]; $`\ge 4`$: Proposition 8 |

*Table 1. Potential voters needed for the no-show paradox.*

## 2. Model

Let $`A`$ be a set of $`m`$ alternatives and let $`N`$ be a pool of $`n`$ potential voters. A profile $`P`$ assigns a strict ranking of $`A`$ to each voter in a nonempty set of participants. A voting rule $`f`$ assigns one alternative to each profile. The margin $`M_P(x,y)`$ is the number of participants who prefer $`x`$ to $`y`$ minus the number who prefer $`y`$ to $`x`$. A Condorcet winner $`c`$ has $`M_P(c,y)>0`$ for every $`y\ne c`$. The rule is a Condorcet extension if it elects the Condorcet winner whenever there is one. It satisfies participation if, whenever a voter with ranking $`r`$ joins a profile $`Q`$ to give $`P`$, the alternative $`f(P)`$ is $`f(Q)`$ or is ranked above $`f(Q)`$ by $`r`$.

A lottery-valued rule assigns a probability distribution $`p_P`$ on $`A`$ to each profile. Following \[3\], we measure its two failures by
``` math
\delta=\max_{P}\,\bigl(1-p_P(c_P)\bigr),\qquad
\varepsilon=\max\Bigl(0,\;\max_{Q\to P,\;k}\,\bigl(p_Q(B_k)-p_P(B_k)\bigr)\Bigr).
```
The first maximum is over profiles with a Condorcet winner $`c_P`$. The second is over additions of one voter, where $`B_k`$ is the set of the $`k`$ alternatives that voter ranks highest and $`1\le k<m`$. The condition $`\varepsilon=0`$ is strong SD-participation in the sense of \[1\]. A lottery-valued Condorcet extension is a rule with $`\delta=0`$. A single-winner rule satisfies participation exactly when $`\varepsilon=0`$. We call a pair $`(\delta,\varepsilon)`$ attainable if some rule has failures at most $`\delta`$ and at most $`\varepsilon`$.

## 3. A rule for eight voters

**The rule.** Number the alternatives $`0,\ldots,4`$. A permutation $`\sigma`$ acts on a margin table $`M`$ by
``` math
(\sigma M)(\sigma(x),\sigma(y))=M(x,y).
```
List the margins of the pairs $`(0,1),(0,2),\ldots,(3,4)`$ in lexicographic order as $`M_0,\ldots,M_9`$, and give the table the code $`\sum_t (M_t+10)\,21^t`$. In each orbit under relabelling, the canonical table is the one with the least code. The data file lists the 1,924,233 canonical tables that arise from one to eight ballots, each with a winner $`g(C)`$. For a table $`M`$ with canonical form $`C`$, let $`\sigma`$ be the permutation with $`\sigma M=C`$ for which $`(\sigma(0),\ldots,\sigma(4))`$ is lexicographically least. The rule elects
``` math
f(M)=\sigma^{-1}\bigl(g(C)\bigr).
```
This is the form of rule Sunil used for six voters \[5, Section 4\]. A margin-based single-winner rule cannot commute with every relabelling, since the zero table is fixed by all of them. The choice of $`\sigma`$ settles such cases, and the order matters. For the margins $`(8,0,-6,-8,-8,-8,-8,-8,-6,0)`$, two permutations lead to $`C=(8,8,6,0,8,0,-6,-8,-8,-8)`$, where $`g(C)=0`$. The rule uses $`(1,2,3,4,0)`$ and elects alternative 4. The other, $`(3,2,1,0,4)`$, would elect alternative 3.

*Proof of Theorem 1.* The rule depends only on margins, so the axioms can be checked on margin tables. If a table arises from $`k`$ ballots, it also arises from $`k+2`$, by adding a ranking and its reverse. It is therefore enough to visit each table once, at the least number of ballots that produces it. Starting from the empty table and adding ballots one at a time gives 229,463,449 tables that arise from at most eight ballots. The zero table is included, since two opposite ballots produce it. The rule is defined on all of them and elects the Condorcet winner on each of the 141,126,180 tables that have one. The tables that arise from at most seven ballots number 69,109,081. For each of these and each of the 120 rankings, the program compares the winners before and after that ballot is added. None of the 8,293,089,720 comparisons violates participation. $`\square`$

**How far the proof relies on computation.** The search program is not part of the proof: the listed rule and one correct check are enough. We made three exhaustive checks. The first program makes no use of symmetry when it enumerates tables and additions. The second is Sunil’s published checker for the six-voter rule, which predates the rule given here. We changed it only by widening its integers to 64 bits and allowing eight voters. It treats each number of voters separately, and so counts 247,872,536 pairs of a table and a size, and 8,751,110,280 additions. Both report no violations. Five deliberately damaged copies of the rule are all rejected by the first checker.

The third check is in Lean 4. There we proved that any table passing a certain test gives a Condorcet extension with participation that depends only on the margins, for eight named voters. The model is the one in Sunil’s Lean proof of the upper bound. This argument is checked by the Lean kernel. The test itself visits about seven billion array entries, so it runs as compiled code through `native_decide`, and the final theorem also trusts the Lean compiler and runtime. The theorem says that a rule exists. It does not state that this rule is the one given by the formula above, which is what the first two checks cover. We did not rerun Sunil’s Lean proof, but we confirmed the contradiction in that certificate with our own program.

**The search.** We reimplemented the method of Sunil \[5, Section 4\], which was applied there to six voters. Each canonical table starts with the set of alternatives that could win there: the Condorcet winner if there is one, and otherwise all five. An alternative is removed when some added ballot leaves no compatible winner on the other side. If a relabelling fixes the table, its set is also reduced to the largest subset that the relabelling preserves.

These deductions are valid for every margin-based rule $`f`$. Relabelling turns a valid rule into a valid rule. For a canonical table $`C`$, let $`X_C`$ be the set of winners at $`C`$ of all 120 relabelled versions of $`f`$. A relabelling that fixes $`C`$ maps $`X_C`$ to itself, and participation for all the versions shows that no element of $`X_C`$ is ever removed. For eight voters the deductions leave one possible winner on 1,357,256 of the canonical tables. The remaining choices, restricted to rules of the form above, give a satisfiability problem with 8,756,584 two-literal participation clauses, in addition to the clauses that describe the sets. CaDiCaL 2.1.2 \[2\] solves it in about six seconds. With nine voters the deductions remove every alternative at some table. This confirms independently that no margin-based rule exists for nine voters.

## 4. Lotteries and set-valued rules with five alternatives

Sunil’s proof uses 28 profiles on nine named voters. Weighting its steps gives a bound for lotteries, in the manner of Eckersley’s Theorem 1.

**Theorem 2.** For at least nine potential voters and at least five alternatives, every lottery-valued rule satisfies
``` math
8\delta+29\varepsilon\ge 1 .
```

*Proof.* Take five alternatives and nine voters first. Appendix A lists the 28 profiles, seven of which have a Condorcet winner, and 28 additions of one voter, each with a prefix $`B`$ of the joining ballot. For an addition $`s\to b`$ we have $`p_s(B)-p_b(B)\le\varepsilon`$. For a Condorcet winner $`c`$ at profile $`i`$ we have $`1-p_i(c)\le\delta`$. Add these inequalities, counting the addition $`20\to 22`$ and the Condorcet condition at profile 20 twice. The right side is $`8\delta+29\varepsilon`$. The left side is $`8+\sum_{i,a}h_{ia}\,p_i(a)`$ for integers $`h_{ia}`$. Since each $`p_i`$ is a probability distribution, this is at least $`8+\sum_i\min_a h_{ia}`$. The minima are given in the appendix and sum to $`-7`$.

Further voters may abstain. For further alternatives, replace one of the five, $`x`$, by a block that starts with $`x`$ and has the same order in every ballot, as in \[3, Theorem 1\]. Define a lottery on the five alternatives by giving $`x`$ the total probability of the block. Every prefix used contains all of the block or none of it, so its probability is unchanged. A Condorcet winner of the five-alternative profile is still one after the replacement, because $`x`$ is ranked first within the block by everyone. Its probability in the new lottery is at least its original probability, so the inequalities with $`\delta`$ still hold. $`\square`$

**Corollary 3.** With five alternatives, nine is also the least number of potential voters for which no lottery-valued Condorcet extension satisfies strong SD-participation.

*Proof.* Theorem 2 excludes $`\delta=\varepsilon=0`$ for nine voters. The rule of Theorem 1, read as a lottery-valued rule, has $`\delta=\varepsilon=0`$ for eight. $`\square`$

This answers the probabilistic part of a question of Sunil \[5\], who asked for the five-alternative analogues of the thresholds in \[1\] for set-valued and probabilistic rules.

A set-valued rule $`F`$ assigns a nonempty set of alternatives to each profile. It is a Condorcet extension if $`F(P)=\{c\}`$ whenever $`c`$ is the Condorcet winner. Following \[1\], it satisfies optimistic participation if the joining voter’s best alternative in $`F(P)`$ is at least as good for that voter as the best in $`F(Q)`$, and pessimistic participation if the same holds for the worst alternatives.

**Corollary 4.** With five alternatives, nine is the least number of potential voters for which no set-valued Condorcet extension satisfies both optimistic and pessimistic participation.

*Proof.* For each profile $`P`$ in Appendix A, keep a set $`D(P)`$ that contains $`F(P)`$, starting from the Condorcet winner or from all five alternatives. Suppose a voter joins $`Q`$ to give $`P`$. If the voter ranks $`x\in D(Q)`$ above everything in $`D(P)`$, then optimistic participation excludes $`x`$ from $`F(Q)`$. If the voter ranks $`y\in D(P)`$ below everything in $`D(Q)`$, then pessimistic participation excludes $`y`$ from $`F(P)`$. These are the two deletions in Sunil’s proof, and there they empty the set of profile 12. Conversely, the rule of Theorem 1, read as a set-valued rule with one winner, satisfies both conditions for eight voters. $`\square`$

The argument is the one behind Theorem 8 of \[1\], where the corresponding threshold for four alternatives is twelve. For the two conditions taken separately, the rule of Theorem 1 shows that each threshold for five alternatives is at least nine. Theorems 6 and 7 of \[1\] hold for four or more alternatives and show that it is at most 17 for optimistic and at most 14 for pessimistic participation. On these 28 profiles, neither kind of deletion alone gives a contradiction.

For four alternatives the thresholds for single-winner and lottery-valued rules also agree: both are twelve \[1\]. We do not claim that $`8\delta+29\varepsilon\ge1`$ is the best bound of its kind.

## 5. Six alternatives

**Proposition 5.** Let $`m\ge 5`$. For at most eight voters and $`m`$ alternatives there is a lottery-valued rule with $`\varepsilon=0`$ and $`\delta\le 1-5/m`$.

*Proof.* For each five-element subset $`S`$ of $`A`$, fix a numbering of $`S`$ and apply the rule of Theorem 1 to the ballots restricted to $`S`$. Choose $`S`$ uniformly at random. For each $`S`$, an added voter gets an outcome at least as good as before, so the probability of every prefix of that voter’s ranking does not fall. This is preserved by averaging. A Condorcet winner of the full profile wins on every $`S`$ that contains it, and a random $`S`$ contains it with probability $`5/m`$. $`\square`$

The construction is Eckersley’s, who used the four-alternative rule of \[1\] and obtained $`\delta\le 1/3`$ for six alternatives and at most eleven voters.

**Corollary 6.** For six alternatives and eight potential voters, the least $`\delta`$ among rules with $`\varepsilon=0`$ is $`1/6`$.

*Proof.* Eckersley’s Theorem 1 states that $`6\delta+21\varepsilon\ge 1`$ for at least eight voters and at least six alternatives, so $`\varepsilon=0`$ forces $`\delta\ge 1/6`$. Proposition 5 with $`m=6`$ attains it. $`\square`$

Eckersley left this value between $`1/6`$ and $`1/3`$. We recomputed the certificate behind that theorem from its printed tables. The next statement also relies on Eckersley’s Lemmas 5 and 6. For Lemma 5 we rely on the short written proof given there. We confirmed Lemma 6 by a separate computation over all 32,768 labelled tournaments and all 14,348,907 patterns of margin signs for an even number of voters. Each pattern is checked with a voter joining and with a voter leaving, which gives 28,697,814 transitions.

**Corollary 7.** For six alternatives and at most eight potential voters, all nonnegative pairs with $`12\delta+17\varepsilon\ge 2`$ are attainable. In particular, for eight voters the least $`\varepsilon`$ among lottery-valued Condorcet extensions lies between $`1/21`$ and $`2/17`$.

*Proof.* Lemma 5 of \[3\] combines a rule with $`\varepsilon=0`$ and $`\delta\le\alpha`$ with an auxiliary Condorcet extension whose $`\varepsilon`$ is at most $`\beta`$, and attains all pairs with $`\delta+(1+\alpha/\beta)\varepsilon\ge\alpha`$. The auxiliary rule must also cause no loss at any addition where either profile has a Condorcet winner. Lemma 6 there supplies such a rule with $`\beta=2/5`$. Proposition 5 allows $`\alpha=1/6`$ in place of $`1/3`$. Multiplying by 12 gives the claim. The lower bound is Eckersley’s Theorem 1 with $`\delta=0`$. $`\square`$

The previous upper bound was $`2/11`$ \[3, Theorem 7\]. That result covers up to eleven voters, whereas ours stops at eight.

The results so far concern lotteries. For single-winner rules with six alternatives, we have the following lower bound.

**Proposition 8.** For every number of alternatives, some Condorcet extension satisfies participation for at most three voters. For six alternatives, some Condorcet extension does so for at most four voters. Hence $`n^*(m)\ge4`$ for all $`m`$, and $`n^*(6)\ge5`$.

*Proof.* For at most three voters, elect the Condorcet winner if there is one, and otherwise the Borda winner, with ties broken by a fixed order of the alternatives. With one or two voters, a Condorcet winner is ranked first by everyone and is the only Borda winner, so the rule is Borda’s rule there. Borda’s rule with a fixed tie-break satisfies participation: a voter who joins adds more to the score of $`x`$ than to that of $`y`$ whenever that voter prefers $`x`$ to $`y`$. The only other case is a third voter who joins and creates a Condorcet winner $`c`$. Suppose that voter prefers the old winner $`y`$ to $`c`$. Since $`c`$ beats $`y`$, the other two voters both prefer $`c`$ to $`y`$. Then $`c`$ had a higher Borda score than $`y`$ before, a contradiction.

Now let $`P`$ be a profile with four voters and six alternatives. Call an alternative acceptable at $`P`$ if every voter $`i`$ likes it at least as much as each possible winner without $`i`$. The possible winners are the Condorcet winner of the other three voters if there is one, and otherwise all their tied Borda winners. A Condorcet winner at $`P`$ beats each alternative by at least three votes to one. It is therefore still the Condorcet winner when any one voter leaves, and so it is acceptable. We elect it whenever there is one. At every other profile we elect some acceptable alternative, if one exists. Whether one exists does not depend on the names of the voters or the alternatives. We may therefore fix one ballot and take the other three in any order, which leaves $`\binom{722}{3}=62{,}467{,}440`$ profiles. A computation shows that each of them has an acceptable alternative. $`\square`$

## 6. Open questions

The exact value of $`n^*(6)`$ is not known to us. It is between five and eight. Eckersley asks whether seven voters already suffice. The number of margin tables makes the search used here impractical for six alternatives without a further reduction. We also do not know whether $`n^*(m)`$ keeps falling, or where it settles. For set-valued rules with five alternatives, we do not settle the thresholds for optimistic participation alone or for pessimistic participation alone. Finally, our rule is a table. A short description of some rule for eight voters, or a proof that explains why nine is the threshold, would say more than the table does.

## Data, code and use of AI

The package at <https://github.com/Mike-Cannon/noshow-nine-voters> contains the rule, the two exhaustive checkers, the search program, the certificate checks, the four-voter computation for Proposition 8 and the Lean proof. One command runs everything except the search and Lean, in a few minutes with 6 GB of memory. The Lean proof has its own command and needs 21 GB. The unpacked rule file has SHA-256 `7c7aabed40f6fcb35324cafc23e32cd78812f041f57e477fd28ef8b50a6a1d87` We used g++ 13.3.0, Python 3.12.3, numpy 2.5.5, CaDiCaL 2.1.2 and Lean 4.35.0.

Generative AI was used throughout. Claude (Anthropic) wrote the search and checking programs and the Lean proof, ran the computations and drafted the text. A review by three AI models, from OpenAI, Google and Anthropic, suggested the lottery certificate of Theorem 2, Corollary 4, the application to Eckersley’s problem and Proposition 8. The author set the direction of the work and takes responsibility for the paper. No person, including the author, has checked the proofs or the programs. Sunil’s checker was written by OpenAI’s Codex \[5\].

## References

\[1\] F. Brandt, C. Geist and D. Peters. Optimal bounds for the no-show paradox via SAT solving. *Mathematical Social Sciences* 90:18–27, 2017. [doi:10.1016/j.mathsocsci.2016.09.003](https://doi.org/10.1016/j.mathsocsci.2016.09.003). arXiv:1602.08063.

\[2\] A. Biere, T. Faller, K. Fazekas, M. Fleury, N. Froleyks and F. Pollitt. CaDiCaL 2.0. In *Computer Aided Verification*, pages 133–152, 2024. [doi:10.1007/978-3-031-65627-9_7](https://doi.org/10.1007/978-3-031-65627-9_7).

\[3\] H. Eckersley. The no-show paradox with eight voters. Preprint, 23 December 2026. [doi:10.5281/zenodo.25571469](https://doi.org/10.5281/zenodo.25571469).

\[4\] H. Moulin. Condorcet’s principle implies the no show paradox. *Journal of Economic Theory* 45(1):53–64, 1988. [doi:10.1016/0022-0531(88)90253-0](https://doi.org/10.1016/0022-0531(88)90253-0).

\[5\] J. Sunil. The no-show paradox with five alternatives: nine voters suffice, six do not. Preprint, version 1.2, 11 December 2026. [doi:10.5281/zenodo.25088400](https://doi.org/10.5281/zenodo.25088400).

## A. Certificate for Theorem 2

The profiles are those of Sunil \[5\]. Rankings are written best first, a dash marks an abstaining voter, and the last column gives the Condorcet winner.

|     | $`v_1`$ | $`v_2`$ | $`v_3`$ | $`v_4`$ | $`v_5`$ | $`v_6`$ | $`v_7`$ | $`v_8`$ | $`v_9`$ |     |
|----:|:-------:|:-------:|:-------:|:-------:|:-------:|:-------:|:-------:|:-------:|:-------:|:---:|
|   1 |    –    | `bdcae` |    –    | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|   2 |    –    | `bdcae` | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` | `dcbea` |  –  |
|   3 |    –    | `ceadb` | `ceabd` | `ceabd` | `abdce` | `aecbd` | `edcab` | `eabdc` | `dcbea` |  –  |
|   4 | `abced` |    –    | `abdec` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|   5 | `abced` |    –    | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|   6 | `abced` | `bdace` | `abdec` |    –    | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  a  |
|   7 | `abced` | `bdace` | `abdec` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|   8 | `abced` | `bdcae` |    –    | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|   9 | `abced` | `bdcae` | `badec` |    –    | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  a  |
|  10 | `abced` | `bdcae` | `badec` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|  11 | `abced` | `bdcae` | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|  12 | `abced` | `bdcae` | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` | `dcbea` |  –  |
|  13 | `abced` | `eacdb` |    –    | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|  14 | `abced` | `eacdb` | `abdec` | `ceabd` | `abdce` |    –    | `edcab` | `eabdc` |    –    |  e  |
|  15 | `abced` | `eacdb` | `abdec` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|  16 | `abced` | `eacdb` | `ceabd` | `ceabd` |    –    | `bdcea` | `edcab` | `eabdc` |    –    |  c  |
|  17 | `abced` | `eacdb` | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|  18 | `aebcd` | `ceadb` | `ceabd` | `ceabd` | `abdce` | `aecbd` | `edcab` | `eabdc` | `dcbea` |  c  |
|  19 | `dceba` |    –    | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` | `dcbea` |  –  |
|  20 | `dceba` | `bdcae` |    –    |    –    | `abdce` | `bdcea` | `edcab` | `eabdc` | `dcbea` |  b  |
|  21 | `dceba` | `bdcae` |    –    | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` |    –    |  –  |
|  22 | `dceba` | `bdcae` |    –    | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` | `dcbea` |  –  |
|  23 | `dceba` | `bdcae` | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` | `dcbea` |  –  |
|  24 | `dceba` | `ceadb` | `ceabd` | `ceabd` | `abdce` |    –    | `edcab` | `eabdc` | `dcbea` |  –  |
|  25 | `dceba` | `ceadb` | `ceabd` | `ceabd` | `abdce` | `aecbd` | `edcab` | `eabdc` | `dcbea` |  –  |
|  26 | `dceba` | `ceadb` | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` |    –    | `dcbea` |  –  |
|  27 | `dceba` | `ceadb` | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` | `cdeab` | `dcbea` |  d  |
|  28 | `dceba` | `ceadb` | `ceabd` | `ceabd` | `abdce` | `bdcea` | `edcab` | `eabdc` | `dcbea` |  –  |

Each addition below leads from profile $`s`$ to profile $`b`$ when voter $`v`$ joins, and uses the prefix $`B`$. The addition $`20\to22`$ is counted twice, as is the Condorcet condition at profile 20.

| $`s`$ | $`b`$ | $`v`$ | $`B`$ | $`s`$ | $`b`$ | $`v`$ | $`B`$ | $`s`$ | $`b`$ | $`v`$ | $`B`$ | $`s`$ | $`b`$ | $`v`$ | $`B`$ |
|---:|---:|---:|:---|---:|---:|---:|:---|---:|---:|---:|:---|---:|---:|---:|:---|
| 1 | 8 | 1 | `abce` | 4 | 15 | 2 | `eac` | 11 | 12 | 9 | `dc` | 20 | 22 | 4 | `ceab` |
| 1 | 21 | 1 | `d` | 5 | 11 | 2 | `bdc` | 13 | 15 | 3 | `abd` | 21 | 22 | 9 | `d` |
| 2 | 12 | 1 | `ab` | 5 | 17 | 2 | `ea` | 13 | 17 | 3 | `ce` | 22 | 23 | 3 | `ceab` |
| 2 | 23 | 1 | `dce` | 6 | 7 | 4 | `cea` | 14 | 15 | 6 | `bdce` | 24 | 25 | 6 | `ae` |
| 3 | 18 | 1 | `aeb` | 8 | 10 | 3 | `b` | 16 | 17 | 5 | `abdc` | 24 | 28 | 6 | `bdc` |
| 3 | 25 | 1 | `dc` | 8 | 11 | 3 | `cea` | 19 | 23 | 2 | `bd` | 26 | 27 | 8 | `c` |
| 4 | 7 | 2 | `bd` | 9 | 10 | 4 | `cea` | 19 | 28 | 2 | `cea` | 26 | 28 | 8 | `eabd` |

To form $`h_{ia}`$, start from zero. For each addition, add one at profile $`s`$ and subtract one at profile $`b`$ for every alternative in $`B`$. Then subtract one for the Condorcet winner of each of the seven profiles that have one. Apply the doubled terms twice. The nonzero row minima are $`+1`$ at profiles 1, 2, 3, 4, 5, 13, 19, 24, 26; $`-1`$ at profiles 7, 10, 11, 12, 18, 22, 25, 27; $`-2`$ at profiles 15, 17, 23, 28. Their sum is $`-7`$.

## How the results were found

The project started from Sunil's preprint, which left 7, 8 and 9 as possible values for five alternatives. I asked for an open problem in game theory outside my earlier projects, decided to go ahead with this one, and asked for the Lean proof and for the AI reviews. Claude (Anthropic) proposed the problem, wrote the programs, the Lean proof and the text, and ran the computations. I have not checked the proofs or the programs myself.

| Result | Found by | Record | Checked by |
|---|---|---|---|
| Eight-voter rule (Theorem 1) | [search/ns.cpp](search/ns.cpp) and CaDiCaL | [runs/search.txt](runs/search.txt) | [check/verify.cpp](check/verify.cpp), [third_party/verify_rule.py](third_party/verify_rule.py), [lean/](lean) |
| Lottery bound (Theorem 2) | Weights on Sunil's 28 profiles, suggested in an AI review | [data/sunil_labelled_9.tsv](data/sunil_labelled_9.tsv) | [check/lottery.py](check/lottery.py) |
| Set-valued rules (Corollary 4) | Suggested in an AI review | Same 28 profiles | [check/cert9.py](check/cert9.py) |
| Six alternatives, lotteries (Corollaries 6 and 7) | Eckersley's construction with the new rule, suggested in an AI review | [data/](data) | [check/lottery.py](check/lottery.py), [check/lemma6.py](check/lemma6.py) |
| Four voters, six alternatives (Proposition 8) | Suggested in an AI review | [runs/checks.txt](runs/checks.txt) | [check/six4.cpp](check/six4.cpp) |

The search for the eight-voter rule takes about two minutes, including its verification. Checking a given rule needs no solver.

## Check the results

```sh
sh run_checks.sh
sh run_lean.sh damaged
CADICAL=/path/to/cadical sh run_search.sh 8
CADICAL=/path/to/cadical sh run_search.sh 9
```

| Command | Expected result | Needs | Recorded run |
|---|---|---|---|
| `run_checks.sh` | Last line `ALL CHECKS PASSED` | g++ with OpenMP, Python 3 with numpy, xz, 6 GB | [runs/checks.txt](runs/checks.txt) |
| `run_lean.sh damaged` | The proof builds, and a damaged table gives `check false` | Lean 4.35.0, Python 3, xz, 21 GB | [runs/lean.txt](runs/lean.txt) |
| `run_search.sh 8` | `identical to the archived rule` with CaDiCaL 2.1.2 | g++, Python 3 with numpy, xz, CaDiCaL | [runs/search.txt](runs/search.txt) |
| `run_search.sh 9` | `NO margin-based rule exists` | g++ | [runs/search.txt](runs/search.txt) |

[VERIFY.md](VERIFY.md) describes the rule file and each program.

## Licenses

The paper is under [CC BY 4.0](LICENSE-MANUSCRIPT). The code and the rule file are under the [MIT License](LICENSE-CODE). Material from Jesse Sunil's repository is MIT-licensed, see [third_party/LICENSE-sunil](third_party/LICENSE-sunil). The `data/eckersley_*.tsv` files transcribe tables from [Eckersley's preprint](https://doi.org/10.5281/zenodo.25571469) (CC BY 4.0).
