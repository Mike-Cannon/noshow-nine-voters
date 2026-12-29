# The no-show paradox with five alternatives needs nine voters

Mike Cannon · Preprint, version 1.1.2 · 29 December 2026 · [doi:10.5281/zenodo.25765011](https://doi.org/10.5281/zenodo.25765011)

[PDF](paper/noshow-five-alternatives-nine.pdf) · [TeX](paper/noshow-five-alternatives-nine.tex) · [How to verify](VERIFY.md) · [Revision record](REVIEW.md) · [Literature search](PRIOR-ART.md)

The full paper follows. Below it are [how the results were found](#how-the-results-were-found) and [how to check them](#check-the-results). The paper has not been refereed, and no person, including the author, has checked the proofs or programs.

## Abstract

How many potential voters force a conflict between electing every strict Condorcet winner and ensuring that no voter benefits from abstaining? With five alternatives, Sunil proved impossibility for nine voters and constructed a rule for up to six. We close the gap by constructing a single-winner rule for up to eight voters. Three exhaustive programs check the rule. A Lean proof of existence uses compiled evaluation for its finite check. Thus the exact threshold is nine. The rule also settles the threshold at nine for lotteries under strong stochastic-dominance participation and for winner sets under joint optimistic and pessimistic participation. There, impossibility at nine follows from Sunil’s proof and results of Brandt, Geist and Peters. For lotteries over five alternatives we also derive a quantitative impossibility bound. With six alternatives and eight voters, the least worst-case probability of missing a Condorcet winner under exact participation is $`1/6`$. For six alternatives the single-winner threshold lies between five and eight.

## 1. Introduction

Moulin \[6\] proved that every Condorcet extension suffers from the no-show paradox once there are four alternatives and 25 potential voters: at some profile, a voter would do better by staying away. Brandt, Geist and Peters \[1\] found the exact number for four alternatives, which is twelve. Their method was to encode the problem for a SAT solver. With five alternatives the number of possible ballots stopped them.

Two recent preprints consider more alternatives. Sunil \[7\] proved that nine voters suffice for the paradox with five alternatives and that six do not, and asked for the exact value. Eckersley \[5\] proved that eight voters suffice with six alternatives, and studied how far Condorcet consistency and participation must fail for lottery-valued rules. We construct a five-alternative rule for up to eight voters. The supplementary search record lists the literature and repositories checked on 29 December 2026. We found no earlier construction for seven or eight voters. Both preprints are recent and may be incompletely indexed, and unpublished work would not appear in such a search. Sections 4 and 5 state which parts of the secondary results follow from earlier work.

Let $`n^*(m)`$ denote the least pool size for which no single-winner rule on $`m`$ alternatives meets both requirements. We set $`n^*(m)=\infty`$ when no such pool exists.

**Theorem 1**. *For five alternatives there is a Condorcet extension that satisfies participation for all nonempty profiles from a pool of eight voters. It is anonymous and depends only on the majority margins.*

Together with Sunil’s upper bound, also derived below from Theorem 2, this gives $`n^*(5)=9`$, both for all rules and for rules that depend only on the margins. Table 1 shows what is now known. An impossibility for $`m`$ alternatives extends to $`m+1`$ by placing the extra alternative last on every ballot. A single ballot elects its top choice, and participation prevents each successive voter from changing the outcome to the common last choice. Thus any rule for the larger set would restrict to a rule on the original alternatives \[1, Lemma 1\]. Consequently $`n^*`$ never increases from $`m=4`$ on. It falls strictly from four to five alternatives and again from five to six.

| Alternatives | $`n^*(m)`$ | Source |
|:---|:---|:---|
| 4 | 12 | \[1\] |
| 5 | 9 | $`\le 9`$: \[7\]; $`\ge 9`$: Theorem 1 |
| 6 | 5 to 8 | $`\le 8`$: \[5\]; $`\ge 5`$: Proposition 8 |
| 7 or more | 4 to 8 | $`\le 8`$: \[5\]; $`\ge 4`$: Black’s rule, see Proposition 8 |

*Table 1. Potential voters needed for the no-show paradox.*

## 2. Model

Let $`A`$ be a set of $`m`$ alternatives and let $`N`$ be a pool of $`n`$ potential voters. A profile $`P`$ assigns a strict ranking of $`A`$ to each voter in a nonempty subset of $`N`$. The others abstain. A rule may use voter identities. An anonymous rule is invariant under renaming voters. A voting rule $`f`$ assigns one alternative to each profile. The margin $`M_P(x,y)`$ is the number of participants who prefer $`x`$ to $`y`$ minus the number who prefer $`y`$ to $`x`$. A Condorcet winner $`c`$ has $`M_P(c,y)>0`$ for every $`y\ne c`$. The rule is a Condorcet extension if it elects the Condorcet winner whenever there is one. It satisfies participation if, whenever a voter with ranking $`r`$ joins a profile $`Q`$ to give $`P`$, the alternative $`f(P)`$ is $`f(Q)`$ or is ranked above $`f(Q)`$ by $`r`$.

A lottery-valued rule assigns a probability distribution $`p_P`$ on $`A`$ to each profile. Following \[5\], we measure its two failures by
``` math
\delta=\max_{P}\,\bigl(1-p_P(c_P)\bigr),\qquad
\varepsilon=\max\bigl(\{0\}\cup\{\,p_Q(B_k)-p_P(B_k)\;:\;Q\to P,\ 1\le k<m\,\}\bigr).
```
The first maximum is over profiles with a Condorcet winner $`c_P`$. In the second, $`Q\to P`$ ranges over additions of one voter to a nonempty profile, and $`B_k`$ is the set of the $`k`$ alternatives that voter ranks highest. The condition $`\varepsilon=0`$ is strong SD-participation in the sense of \[1\]. A lottery-valued Condorcet extension is a rule with $`\delta=0`$. A single-winner rule satisfies participation exactly when $`\varepsilon=0`$. We call a pair $`(\delta,\varepsilon)`$ attainable if some rule has failures at most $`\delta`$ and at most $`\varepsilon`$.

## 3. A rule for eight voters

**The rule.**

Number the alternatives $`0,\ldots,4`$. A permutation $`\sigma`$ acts on a margin table $`M`$ by
``` math
(\sigma M)(\sigma(x),\sigma(y))=M(x,y).
```
List the margins of the pairs $`(0,1),(0,2),\ldots,(3,4)`$ in lexicographic order as $`M_0,\ldots,M_9`$, and give the table the code $`\sum_t (M_t+10)\,21^t`$. In each orbit under relabelling, the canonical table is the one with the least code. The data file lists the 1,924,233 canonical tables that arise from one to eight ballots, each with a winner $`g(C)`$. For a table $`M`$ with canonical form $`C`$, let $`\sigma`$ be the permutation with $`\sigma M=C`$ for which $`(\sigma(0),\ldots,\sigma(4))`$ is lexicographically least. The rule elects
``` math
f(M)=\sigma^{-1}\bigl(g(C)\bigr).
```
This is the form of rule Sunil used for six voters \[7, Section 4\]. A margin-based single-winner rule cannot commute with every relabelling, since the zero table is fixed by all of them. The choice of $`\sigma`$ settles such cases, and the order matters. For the margins $`(8,0,-6,-8,-8,-8,-8,-8,-6,0)`$, two permutations lead to $`C=(8,8,6,0,8,0,-6,-8,-8,-8)`$, where $`g(C)=0`$. The rule uses $`(1,2,3,4,0)`$ and elects alternative 4. The other, $`(3,2,1,0,4)`$, would elect alternative 3.

*Proof of Theorem 1.* The rule depends only on margins, so the axioms can be checked on margin tables. If a table arises from $`k`$ ballots, it also arises from $`k+2`$, by adding a ranking and its reverse. It is therefore enough to visit each table once, at the least number of ballots that produces it. The empty electorate is only a starting point for the enumeration. We impose no participation condition from zero to one voter. Adding ballots one at a time gives 229,463,449 tables that arise from at most eight ballots. The zero table is included, since two opposite ballots produce it. The rule is defined on all of them and elects the Condorcet winner on each of the 141,126,180 tables that have one. The tables that arise from at most seven ballots number 69,109,081. Every such table has a nonempty realization with room for one more voter, including the zero table at size two. Adding a given ranking changes the margins by the same vector at every realization. For each of these tables and each of the 120 rankings, the program compares the winners before and after that ballot is added. None of the 8,293,089,720 comparisons violates participation. ◻

**Independent checks.**

The proof uses the rule and exhaustive verification. It does not depend on completeness of the SAT search. We checked the same rule with three implementations. The first visits each labelled margin table at its minimum size. The other two count a table separately at each possible size. Their larger totals count repeated states, not additional voting requirements.

| Implementation             |      States |     Additions | Violations |
|:---------------------------|------------:|--------------:|-----------:|
| C++ by minimum size        | 229,463,449 | 8,293,089,720 |          0 |
| Python by exact size       | 247,872,536 | 8,751,110,280 |          0 |
| Separate C++ by exact size | 247,872,536 | 8,751,110,280 |          0 |

We adapted Sunil’s Python checker for larger integers and electorates and strengthened input validation. The converter compares every encoded key and winner with the text file. The separate C++ implementation was written after inspection of the original code. It takes the first canonicalizing permutation in ascending order. At size $`k`$ it stores each pair’s support count as a base-nine digit. Adding a ballot increments selected digits without carries since $`k\le8`$. For margin $`M=2s-k`$, the digit $`s+\lfloor(8-k)/2\rfloor`$ depends only on $`M`$ and its parity. Thus every occurrence of a table uses the same winner. The program checks all nonempty additions and verifies that the final two sizes cover all stored tables. Deliberate changes to winners were detected by each implementation.

**Formal verification.**

In Lean 4, the kernel checks the implication from a successful table test to existence of a margin-based rule satisfying both axioms for eight named voters. The test starts at all single ballots and checks closure under additions through size eight. The final theorem evaluates the test by `native_decide`, so it also trusts the Lean compiler and runtime. It does not assert equality with the text file. The three checks above verify the explicit rule. The Lean test rejected a damaged table.

We also rebuilt Sunil’s nine-voter proof from the unchanged source with Lean 4.35.0. It uses the same strict rankings, majority test and nonempty participation condition, with a pool of nine instead of eight. Its printed axiom list contains only `propext`, `Classical.choice` and `Quot.sound`. We then checked a single theorem, `Boundary.exact_threshold`, for every pool size $`n`$. In a common model, $`\mathrm{Feasible}(n)`$ means that some single-winner rule satisfies both axioms. The statement is
``` math
\forall n\in\mathbb N,\qquad \mathrm{Feasible}(n)\ \longleftrightarrow\ n<9.
```
The eight-voter result supplies the positive case. We recheck Sunil’s certificate and proof in the common model at nine. Restricting a rule to one fewer voter by making the extra voter abstain preserves both axioms. Iteration gives the equivalence. The combined theorem inherits the compiled check at eight.

**The search.**

We reimplemented the method of Sunil \[7, Section 4\], which was applied there to six voters. Each canonical table starts with the set of alternatives that could win there: the Condorcet winner if there is one, and otherwise all five. An alternative is removed when some added ballot leaves no compatible winner on the other side. If a relabelling fixes the table, its set is also reduced to the largest subset that the relabelling preserves.

These deductions are valid for every margin-based rule $`f`$. Relabelling turns a valid rule into a valid rule. For a canonical table $`C`$, let $`X_C`$ be the set of winners at $`C`$ of all 120 relabelled versions of $`f`$. A relabelling that fixes $`C`$ maps $`X_C`$ to itself, and participation for all the versions shows that no element of $`X_C`$ is ever removed. For eight voters the deductions leave one possible winner on 1,357,256 of the canonical tables. The remaining choices, restricted to rules of the form above, give a satisfiability problem with 8,756,584 two-literal participation clauses, in addition to the clauses that describe the sets. CaDiCaL 2.1.2 \[4\] solves it in about six seconds. With nine voters the deductions remove every alternative at some table. This confirms independently that no margin-based rule exists for nine voters.

## 4. Lotteries and set-valued rules with five alternatives

Sunil’s proof uses 28 profiles on nine named voters. Weighting its steps gives a bound for lotteries, by the method of Eckersley’s Theorem 1.

**Theorem 2**. *For five alternatives and at least nine potential voters, every lottery-valued rule satisfies*
``` math
8\delta+29\varepsilon\ge 1 .
```

*Proof.* Take nine voters first. Appendix A lists the 28 profiles, seven of which have a Condorcet winner, and 28 additions of one voter, each with a prefix $`B`$ of the joining ballot. For an addition $`s\to b`$ we have $`p_s(B)-p_b(B)\le\varepsilon`$. For a Condorcet winner $`c`$ at profile $`i`$ we have $`1-p_i(c)\le\delta`$. Add these inequalities, counting the addition $`20\to 22`$ and the Condorcet condition at profile 20 twice. The right side is $`8\delta+29\varepsilon`$. The left side is $`8+\sum_{i,a}h_{ia}\,p_i(a)`$ for integers $`h_{ia}`$. Since each $`p_i`$ is a probability distribution, this is at least $`8+\sum_i\min_a h_{ia}`$. The minima are given in the appendix and sum to $`-7`$. The left side is therefore at least $`8-7=1`$.

Further voters may abstain. ◻

**Relation to Eckersley’s results.**

For six or more alternatives, Eckersley’s bound $`6\delta+21\varepsilon\ge1`$ is stronger and already holds for eight voters \[5, Theorem 1\]. Theorem 2 is of interest only for five alternatives. There it can also be derived from \[5, Corollary 9\]. That result concerns conditions on single winners that cannot all be met. If the additions among them form a forest, then for every lottery-valued rule the failures of the conditions sum to at least one.

The 28 additions in Appendix A form a connected graph on the 28 profiles with exactly one cycle. To remove it, let profiles 29 and 30 be profiles 20 and 22 with the entries of voters 3 and 9 exchanged. Replace the addition $`21\to22`$ by $`21\to30`$, in which voter 3 joins with `dcbea`, and include $`29\to30`$, in which voter 4 joins with `ceabd`. The result is a tree with 30 profiles and 29 additions. Eight of the profiles have a Condorcet winner. No choice of single winners meets all 37 conditions, so Corollary 9 gives $`8\delta+29\varepsilon\ge1`$, now with every condition used once. If any one condition is dropped, the others can be met. By the second part of the corollary, no stronger linear bound follows from these 37 conditions alone. This does not show that the bound is best possible for all profiles. A program in the archive checks the tree and the 37 deletions.

**The single-winner threshold.**

A deterministic rule gives a point mass at each winner. If joining never worsens the outcome, membership of the old winner in a prefix implies membership of the new winner in that prefix. Thus participation gives $`\varepsilon=0`$, and Condorcet consistency gives $`\delta=0`$, contradicting Theorem 2 for nine voters. This argument allows the rule to depend on voter identities. Together with Theorem 1 it proves $`n^*(5)=9`$.

**Corollary 3**. *With five alternatives, nine is also the least number of potential voters for which no lottery-valued Condorcet extension satisfies strong SD-participation.*

*Proof.* Theorem 2 excludes $`\delta=\varepsilon=0`$ for nine voters. The rule of Theorem 1, read as a lottery-valued rule, has $`\delta=\varepsilon=0`$ for eight. ◻

Sunil \[7\] asked for the five-alternative analogues of the thresholds in \[1\] for set-valued and probabilistic rules. The corollary answers the probabilistic part. Its impossibility half does not need Theorem 2. By \[1, Proposition 1\], the supports of the lotteries chosen by a rule with strong SD-participation satisfy the two set-valued conditions defined next. The impossibility then follows from that for set-valued rules, as Theorem 9 of \[1\] follows from their Theorem 8.

A set-valued rule $`F`$ assigns a nonempty set of alternatives to each profile. It is a Condorcet extension if $`F(P)=\{c\}`$ whenever $`c`$ is the Condorcet winner. Following \[1\], it satisfies optimistic participation if the joining voter’s best alternative in $`F(P)`$ is at least as good for that voter as the best in $`F(Q)`$, and pessimistic participation if the same holds for the worst alternatives.

**Corollary 4**. *With five alternatives, nine is the least number of potential voters for which no set-valued Condorcet extension satisfies both optimistic and pessimistic participation.*

*Proof.* For each profile $`P`$ in Appendix A, keep a set $`D(P)`$ that contains $`F(P)`$, starting from the Condorcet winner or from all five alternatives. Suppose a voter joins $`Q`$ to give $`P`$. If the voter ranks $`x\in D(Q)`$ above everything in $`D(P)`$, then optimistic participation excludes $`x`$ from $`F(Q)`$. If the voter ranks $`y\in D(P)`$ below everything in $`D(Q)`$, then pessimistic participation excludes $`y`$ from $`F(P)`$. These are the two deletions in Sunil’s proof, and in the order used there they empty the set at profile 12. The first empty set can depend on the deletion order. A separate program starts with all nonempty subsets at each unforced profile and removes any set lacking a compatible set across a listed addition. No feasible global assignment could lose a set this way. In the program’s order the addition $`2\to12`$ has no compatible pair remaining. Conversely, the rule of Theorem 1, read as a set-valued rule with one winner, satisfies both conditions for eight voters. ◻

The impossibility half is Sunil’s proof read through the argument behind Theorem 8 of \[1\], where the corresponding threshold for four alternatives is twelve. In both corollaries the new part is the rule for eight voters, which shows that nine is the least number. For the two conditions taken separately, the rule of Theorem 1 shows that each threshold for five alternatives is at least nine. Theorems 6 and 7 of \[1\] hold for four or more alternatives and show that it is at most 17 for optimistic and at most 14 for pessimistic participation. On these 28 profiles, neither kind of deletion alone gives a contradiction.

For four alternatives the thresholds for single-winner and lottery-valued rules also agree: both are twelve \[1\]. We do not claim that $`8\delta+29\varepsilon\ge1`$ is the best bound of its kind.

## 5. Six alternatives

**Proposition 5**. *Let $`m\ge 5`$. For at most eight voters and $`m`$ alternatives there is a lottery-valued rule with $`\varepsilon=0`$ and $`\delta\le 1-5/m`$.*

*Proof.* For each five-element subset $`S`$ of $`A`$, fix a numbering of $`S`$ and apply the rule of Theorem 1 to the ballots restricted to $`S`$. Choose $`S`$ uniformly at random. For each $`S`$, an added voter gets an outcome at least as good as before, so the probability of every prefix of that voter’s ranking does not fall. This is preserved by averaging. A Condorcet winner of the full profile wins on every $`S`$ that contains it, and a random $`S`$ contains it with probability $`5/m`$. ◻

The construction is Eckersley’s, who used the four-alternative rule of \[1\] and obtained $`\delta\le 1/3`$ for six alternatives and at most eleven voters.

**Corollary 6**. *For six alternatives and eight potential voters, the least $`\delta`$ among rules with $`\varepsilon=0`$ is $`1/6`$.*

*Proof.* Eckersley’s Theorem 1 states that $`6\delta+21\varepsilon\ge 1`$ for at least eight voters and at least six alternatives, so $`\varepsilon=0`$ forces $`\delta\ge 1/6`$. Proposition 5 with $`m=6`$ attains it. ◻

Eckersley left this value between $`1/6`$ and $`1/3`$. We recomputed the certificate behind that theorem from its printed tables. The next statement also relies on Eckersley’s Lemmas 5 and 6. We give the mixing argument below to make the use of Lemma 5 explicit. We confirmed Lemma 6 by a separate computation over all 32,768 labelled tournaments and all 14,348,907 patterns of margin signs for an even number of voters. Each pattern is checked with a voter joining and with a voter leaving, which gives 28,697,814 transitions.

**Corollary 7**. *For six alternatives and at most eight potential voters, all nonnegative pairs with $`12\delta+17\varepsilon\ge 2`$ are attainable. In particular, for eight voters the least $`\varepsilon`$ among lottery-valued Condorcet extensions lies between $`1/21`$ and $`2/17`$.*

*Proof.* We spell out the construction of Eckersley \[5, Lemma 5\]. Let $`q`$ have zero participation loss and Condorcet failure at most $`\alpha=1/6`$ as in Proposition 5. By Lemma 6 of \[5\], $`h`$ elects each strict Condorcet winner with certainty, has prefix loss at most $`\beta=2/5`$, and has no positive prefix loss on an addition where either endpoint has a strict winner.

If $`\delta\ge\alpha`$, use $`q`$. Otherwise put $`\lambda=1-\delta/\alpha`$ and $`t=\lambda\alpha/(\alpha+\beta)`$. Mix $`h`$ with $`q`$, giving $`h`$ weight $`\lambda`$ at profiles with a strict winner and weight $`t`$ elsewhere. The failure probability is at most $`(1-\lambda)\alpha=\delta`$. When neither endpoint has a strict winner, the loss is at most $`t\beta`$. When both do, there is no positive loss.

If exactly one endpoint has a strict winner, compare the two lotteries by splitting their weights into $`1-\lambda`$, $`t`$ and $`\lambda-t`$. The first two parts compare $`q`$ with itself and $`h`$ with itself, respectively, and contribute no positive loss. In the remaining part, replace the point mass at the strict winner by $`q`$ at that same profile. This changes any prefix probability by at most $`\alpha`$. The resulting comparison uses $`q`$ at both endpoints, so the original loss is at most $`(\lambda-t)\alpha`$ on this part after weighting. This bounds the directed loss even if participation produces a large gain.

The overall bound is
``` math
t\beta=(\lambda-t)\alpha=\frac{\alpha-\delta}{1+\alpha/\beta}
 =\frac{2-12\delta}{17}.
```
Thus $`12\delta+17\varepsilon\ge2`$ suffices. At $`\delta=0`$, Eckersley’s Theorem 1 gives the lower bound $`1/21`$. ◻

The previous upper bound was $`2/11`$ \[5, Theorem 7\]. That result covers up to eleven voters, whereas ours stops at eight.

The results so far concern lotteries. For single-winner rules we have the following lower bounds. The first uses Black’s rule \[2\], which elects the Condorcet winner if there is one and otherwise the Borda winner. We do not claim the first part as new, and include a short proof that covers ties and every number of alternatives. Brandt, Matthäus and Saile \[3\] computed small examples of voting paradoxes for common rules, on profiles with a unique winner. For Black’s rule and the no-show paradox, their Table 2 lists five voters and five alternatives as the size with the fewest voters. In their examples for this rule (Section 4.7), the winner with the joining voter present is a Condorcet winner. That stronger form cannot occur with four voters.

**Proposition 8**. *For every number of alternatives, Black’s rule with a fixed tie-break satisfies participation for at most three voters. For six alternatives, some Condorcet extension satisfies participation for at most four voters. Hence $`n^*(m)\ge4`$ for all $`m`$, and $`n^*(6)\ge5`$.*

Black’s rule itself does not give the second part. Three voters with ballots `bcade`, `bcade` and `cadeb` elect the Condorcet winner $`b`$. When a fourth voter joins with `abcde`, there is no Condorcet winner. The Borda scores of $`a,\ldots,e`$ are $`11,11,12,5,1`$, so $`c`$ is elected, although the new voter prefers $`b`$. Both profiles have a unique winner, so for the ordinary paradox this example is smaller than the entry in \[3\]. The second profile has no Condorcet winner, so it is not an example of the stronger form. Placing a sixth alternative last on every ballot preserves the example. The proof therefore chooses winners differently at four voters.

*Proof.* For at most three voters, use Black’s rule with ties broken by a fixed order of the alternatives. With one or two voters, a Condorcet winner is ranked first by everyone and is the only Borda winner, so the rule is Borda’s rule there. Borda’s rule with a fixed tie-break satisfies participation: a voter who joins adds more to the score of $`x`$ than to that of $`y`$ whenever that voter prefers $`x`$ to $`y`$. The only other case is a third voter who joins and creates a Condorcet winner $`c`$. Suppose that voter prefers the old winner $`y`$ to $`c`$. Since $`c`$ beats $`y`$, the other two voters both prefer $`c`$ to $`y`$. Then $`c`$ had a higher Borda score than $`y`$ before, a contradiction.

Now let $`P`$ be a profile with four voters and six alternatives. Call an alternative acceptable at $`P`$ if every voter $`i`$ likes it at least as much as each possible winner without $`i`$. The possible winners are the Condorcet winner of the other three voters if there is one, and otherwise all their tied Borda winners. A Condorcet winner at $`P`$ beats each alternative by at least three votes to one. It is therefore still the Condorcet winner when any one voter leaves, and so it is acceptable. We elect it whenever there is one. At every other profile we elect some acceptable alternative, if one exists. The actual winner under the fixed tie-break belongs to the tested set after each deletion. Hence acceptability implies participation from three voters to four. Testing all tied winners makes this predicate invariant under candidate relabelling even though the tie-break itself is not. Whether one exists does not depend on the names of the voters or the alternatives. We may therefore fix one ballot and take the other three in any order, which leaves $`\binom{722}{3}=62{,}467{,}440`$ profiles. Two programs found an acceptable alternative in every case. One caches the sets of possible winners for triples of ballots. The other subtracts each ballot from the four-voter support counts and rank sums. Both found 14,524,512 cases with a strict winner, always acceptable. ◻

## 6. Open questions

The exact value of $`n^*(6)`$ is not known to us. It is between five and eight. Eckersley asks whether seven voters already suffice. The number of margin tables makes the search used here impractical for six alternatives without a further reduction. We also do not know whether $`n^*(m)`$ keeps falling, or where it settles. For set-valued rules with five alternatives, we do not settle the thresholds for optimistic participation alone or for pessimistic participation alone. Finally, our rule is a table. A short description of some rule for eight voters, or a proof that explains why nine is the threshold, would say more than the table does.

## Reproduction and authorship

The accompanying archive (version 1.1.2) contains the rule, source code, Lean proofs, certificate tables, verification instructions, run logs and dated prior-art search. The SHA-256 digest of the uncompressed rule is

`7c7aabed40f6fcb35324cafc23e32cd78812f041f57e477fd28ef8b50a6a1d87`

**How to reproduce the result.**

From the archive root run the following scripts in order. Only the last two are search runs. The fourth uses the Lean build from the third.

| Command                  | Evidence produced                           |
|:-------------------------|:--------------------------------------------|
| `sh run_checks.sh`       | Two exhaustive checks and certificate tests |
| `sh run_independent.sh`  | Exact-size, appendix and tree checks        |
| `sh run_lean.sh damaged` | Both formal proofs and a negative control   |
| `sh run_boundary.sh`     | The exact threshold in one model            |
| `sh run_search.sh 8`     | A newly constructed and verified rule       |
| `sh run_search.sh 9`     | Impossibility restricted to margin rules    |

We used g++ 13.3.0, Python 3.12.3, NumPy 2.5.5, CaDiCaL 2.1.2 and Lean 4.35.0. The search reproduced the rule byte for byte. A separate program parsed the source of Appendix A directly, checked all additions and strict winners, and recovered the coefficient minima. We also compared each profile, winner and addition in the PDF with the corresponding source entry.

**Authorship and AI assistance.**

The author chose the research direction and takes responsibility for the manuscript. Claude (Anthropic) developed the original programs and eight-voter Lean proof, ran the computations and drafted the paper. AI reviews involving OpenAI, Google and Anthropic suggested the lottery and set-valued arguments and the six-alternative results. Sunil credits OpenAI’s Codex with the checker adapted here \[7\]. Codex wrote the additional checks, reran the computations and revised the text after further critiques by Claude Fable 5.2 and Gemini Carbon. GPT Astra 6.3, Claude Fable 5.2 and Gemini Neon reviewed version 1.1.0 and the drafts of versions 1.1.1 and 1.1.2. They pointed out the derivation from Eckersley’s Corollary 9 and the links to Black’s rule and to Proposition 1 of \[1\]. Claude Opus 5.6 checked these points, searched the literature again and revised the text. Independence here refers to separate implementations. These checks do not constitute human peer review. No person, including the author, has checked the proofs or programs.

## References

\[1\] F. Brandt, C. Geist and D. Peters. Optimal bounds for the no-show paradox via SAT solving. *Mathematical Social Sciences* 90:18–27, 2017. [doi:10.1016/j.mathsocsci.2016.09.003](https://doi.org/10.1016/j.mathsocsci.2016.09.003). arXiv:1602.08063.

\[2\] D. Black. *The Theory of Committees and Elections*. Cambridge University Press, 1958.

\[3\] F. Brandt, M. Matthäus and C. Saile. Minimal voting paradoxes. *Journal of Theoretical Politics* 34(4):527–551, 2022. [doi:10.1177/09516298221122104](https://doi.org/10.1177/09516298221122104).

\[4\] A. Biere, T. Faller, K. Fazekas, M. Fleury, N. Froleyks and F. Pollitt. CaDiCaL 2.0. In *Computer Aided Verification*, pages 133–152, 2024. [doi:10.1007/978-3-031-65627-9_7](https://doi.org/10.1007/978-3-031-65627-9_7).

\[5\] H. Eckersley. The no-show paradox with eight voters. Preprint, 23 December 2026. [doi:10.5281/zenodo.25571469](https://doi.org/10.5281/zenodo.25571469).

\[6\] H. Moulin. Condorcet’s principle implies the no show paradox. *Journal of Economic Theory* 45(1):53–64, 1988. [doi:10.1016/0022-0531(88)90253-0](https://doi.org/10.1016/0022-0531(88)90253-0).

\[7\] J. Sunil. The no-show paradox with five alternatives: nine voters suffice, six do not. Preprint, version 1.2, 11 December 2026. [doi:10.5281/zenodo.25088400](https://doi.org/10.5281/zenodo.25088400). First public version 5 December 2026, [doi:10.5281/zenodo.24874488](https://doi.org/10.5281/zenodo.24874488).

## A. Certificate for Theorem 2

The profiles are those of Sunil \[7\]. Rankings are written best first, a dash marks an abstaining voter, and the last column gives the Condorcet winner.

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

The project started from Sunil's preprint, which left 7, 8 and 9 as possible values for five alternatives. I asked for an open problem in game theory outside my earlier projects, decided to go ahead with this one, and asked for the Lean proof and for the AI reviews. Claude (Anthropic) proposed the problem, wrote the original programs, the eight-voter Lean proof and the first text, and ran the computations. Codex (OpenAI) added independent programs and the combined Lean theorem. I have not checked the proofs or the programs myself.

| Result | Found by | Record | Checked by |
|---|---|---|---|
| Eight-voter rule (Theorem 1) | [search/ns.cpp](search/ns.cpp) and CaDiCaL, by Sunil's method | [runs/search.txt](runs/search.txt) | [check/verify.cpp](check/verify.cpp), [third_party/verify_rule.py](third_party/verify_rule.py), [independent/independent.cpp](independent/independent.cpp) |
| Existence for eight voters, in Lean | A test of a table, run as compiled code | [runs/lean.txt](runs/lean.txt) | [lean/NoShow8.lean](lean/NoShow8.lean), [lean/Table8.lean](lean/Table8.lean) |
| Exact threshold in one model | Both bounds combined; the nine-voter proof is Sunil's | [runs/threshold.txt](runs/threshold.txt) | [lean/Threshold.lean.in](lean/Threshold.lean.in) |
| Lottery bound (Theorem 2) | Weights on Sunil's 28 profiles, suggested in an AI review. It also follows from Eckersley's Corollary 9 | [data/sunil_additions.tsv](data/sunil_additions.tsv) | [check/lottery.py](check/lottery.py), [independent/forest.py](independent/forest.py) |
| Set-valued rules (Corollary 4) | Suggested in an AI review; the nine-voter half is from earlier work | [data/sunil_labelled_9.tsv](data/sunil_labelled_9.tsv) | [check/cert9.py](check/cert9.py) |
| Six alternatives, lotteries (Corollaries 6 and 7) | Eckersley's construction with the new rule, suggested in an AI review | [data/](data) | [check/lottery.py](check/lottery.py), [check/lemma6.py](check/lemma6.py) |
| Four voters, six alternatives (Proposition 8) | Suggested in an AI review | [runs/checks.txt](runs/checks.txt) | [check/six4.cpp](check/six4.cpp), [independent/four.cpp](independent/four.cpp) |

## Check the results

Use 64-bit Linux and run the scripts in this order from the repository root. [VERIFY.md](VERIFY.md) lists the dependencies and describes the rule file and each program.

```sh
sha256sum -c MANIFEST.sha256
sh run_checks.sh
sh run_independent.sh
sh run_lean.sh damaged
sh run_boundary.sh
sh run_controls.sh
CADICAL=/path/to/cadical sh run_search.sh 8
sh run_search.sh 9
```

| Command | Expected result | Recorded run |
|---|---|---|
| `run_checks.sh` | `ALL CHECKS PASSED` | [runs/checks.txt](runs/checks.txt) |
| `run_independent.sh` | `INDEPENDENT CHECKS PASSED`, about 12 GB of memory | [runs/independent.txt](runs/independent.txt) |
| `run_lean.sh damaged` | Both proofs build, and a damaged table gives `check false`; about 26 GB | [runs/lean.txt](runs/lean.txt) |
| `run_boundary.sh` | The combined theorem builds and its axioms are printed | [runs/threshold.txt](runs/threshold.txt) |
| `run_controls.sh` | Two `PASS` lines | [runs/controls.txt](runs/controls.txt) |
| `run_search.sh 8` | The archived rule, byte for byte, with CaDiCaL 2.1.2 | [runs/search.txt](runs/search.txt) |
| `run_search.sh 9` | No margin-based rule exists | [runs/search.txt](runs/search.txt) |

The files here match the [release ZIP](https://github.com/Mike-Cannon/noshow-nine-voters/releases/tag/v1.1.2) and the [Zenodo record](https://doi.org/10.5281/zenodo.25765011), except for this README, the citation file with the DOI, and `MANIFEST.sha256`, which here leaves out those two files. The first commit is version 1.0.0. Its credit and scope statements were corrected in later versions, so please cite version 1.1.2.

## Licenses

The paper and documentation are under [CC BY 4.0](LICENSE-MANUSCRIPT). The code and the rule file are under the [MIT License](LICENSE-CODE). Material from Jesse Sunil's repository is MIT-licensed, see [third_party/LICENSE-sunil](third_party/LICENSE-sunil). The `data/eckersley_*.tsv` files transcribe tables from [Eckersley's preprint](https://doi.org/10.5281/zenodo.25571469) (CC BY 4.0).
