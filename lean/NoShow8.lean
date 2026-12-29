import Table8

/-!
# Five alternatives and eight named voters: the paradox can be avoided

Core Lean 4 only (no Mathlib). Part 1 repeats, for eight voters, the definitions in Jesse Sunil's `NoShow9.lean`
(github.com/jessesuniljs1-collab/noshow-five-alternatives, MIT licence), so the two theorems use the same model.

`exists_rule_of_check` is an ordinary proof: a table that passes `check` gives a Condorcet extension that satisfies
participation, and that depends only on the majority margins. `no_paradox_eight_voters` in `NoShow8Final.lean` applies it
to our table. There the check runs as compiled code (`native_decide`), so that step trusts the Lean compiler and runtime
as well as the kernel.
-/

namespace NoShow

/-! ## Part 1: definitions -/

/-- The five alternatives `a b c d e` are `0 1 2 3 4`. -/
abbrev Alt := Fin 5

/-- A strict ranking of the five alternatives, best first. -/
structure Ranking where
  order : List Alt
  nodup : order.Nodup
  len : order.length = 5
deriving DecidableEq

/-- `r.Prefers a b`: the ballot `r` ranks `a` strictly above `b`. -/
def Ranking.Prefers (r : Ranking) (a b : Alt) : Prop := pos r.order a < pos r.order b

instance (r : Ranking) (a b : Alt) : Decidable (r.Prefers a b) :=
  inferInstanceAs (Decidable (pos r.order a < pos r.order b))

/-- The pool of eight named voters. -/
abbrev Voter := Fin 8

/-- A labelled profile: each voter in the pool abstains (`none`) or casts a ranking. -/
abbrev Profile := Voter → Option Ranking

def voters : List Voter := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Number of voters who take part. -/
def size (P : Profile) : Nat := (voters.filter fun v => (P v).isSome).length

/-- Number of participating voters who rank `a` above `b`. -/
def support (P : Profile) (a b : Alt) : Nat :=
  (voters.filter fun v => match P v with
    | some r => decide (r.Prefers a b)
    | none => false).length

/-- `c` beats every other alternative by a strict majority of the participating voters. -/
def StrictCondorcetWinner (P : Profile) (c : Alt) : Prop :=
  ∀ b : Alt, b ≠ c → 2 * support P c b > size P

/-- Condorcet extension: a strict Condorcet winner always wins. -/
def CondorcetConsistent (f : Profile → Alt) : Prop :=
  ∀ P c, StrictCondorcetWinner P c → f P = c

/-- Participation: when voter `k` with ballot `r` joins a nonempty electorate `P` (giving `Q`), the voter never
ranks the old winner `f P` strictly above the new winner `f Q`. -/
def Participation (f : Profile → Alt) : Prop :=
  ∀ (P Q : Profile) (k : Voter) (r : Ranking),
    (∃ v, P v ≠ none) → P k = none → Q k = some r → (∀ v, v ≠ k → Q v = P v) →
    ¬ r.Prefers (f P) (f Q)

/-- Majority margin: voters who rank `a` above `b`, minus voters who rank `b` above `a`. -/
def margin (P : Profile) (a b : Alt) : Int := (support P a b : Int) - (support P b a : Int)

/-- The rule uses nothing but the majority margins. In particular, it ignores who casts which ballot. -/
def MarginBased (f : Profile → Alt) : Prop :=
  ∀ P Q, (∀ a b, margin P a b = margin Q a b) → f P = f Q

/-! ## Part 2: from the check to its consequences -/

theorem allBelow_spec {f : Nat → Bool} : ∀ {n : Nat}, allBelow f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    unfold allBelow at h
    split at h
    · rename_i hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · exact allBelow_spec h i h1
      · exact h1 ▸ hn
    · contradiction

theorem check_spec {T : ByteArray × ByteArray} (h : check T = true) :
    startOK T = true ∧ ∀ p, p < 2 → ∀ i, i < N → stateOK T p i = true := by
  unfold check at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, fun p hp i hi => ?_⟩
  have h2 := List.all_eq_true.mp h.2
  have hi' : i < 3486784401 := hi
  have hc : 2 * (i / chunk) + p < 1458 := by unfold chunk; omega
  have h3 := h2 _ (List.mem_map.mpr ⟨2 * (i / chunk) + p, List.mem_range.mpr hc, rfl⟩)
  have h4 : allBelow (fun i' => stateOK T ((2 * (i / chunk) + p) % 2) (chunk * ((2 * (i / chunk) + p) / 2) + i')) chunk
      = true := h3
  have h5 := allBelow_spec h4 (i % chunk) (Nat.mod_lt _ (by decide))
  have e1 : (2 * (i / chunk) + p) % 2 = p := by omega
  have e2 : (2 * (i / chunk) + p) / 2 = i / chunk := by omega
  have h6 : stateOK T ((2 * (i / chunk) + p) % 2) (chunk * ((2 * (i / chunk) + p) / 2) + i % chunk) = true := h5
  rw [e1, e2, Nat.div_add_mod] at h6
  exact h6

/-! ## Part 3: ballots and their numbers -/

theorem mem_orders (r : Ranking) : r.order ∈ orders := by
  have key : ∀ a b c d e : Alt, [a, b, c, d, e].Nodup → [a, b, c, d, e] ∈ orders := by decide +kernel
  obtain ⟨o, nd, len⟩ := r
  match o, nd, len with
  | [a, b, c, d, e], nd, _ => exact key a b c d e nd

theorem ballot_index (r : Ranking) : ∃ j, j < 120 ∧ deltas.getD j 0 = delta r.order ∧
    ∀ x : Alt, posTab.getD (5 * j + x.val) 0 = pos r.order x := by
  have key : ∀ j : Fin 120, deltas.getD j.val 0 = delta (orders.getD j.val []) ∧
      ∀ x : Alt, posTab.getD (5 * j.val + x.val) 0 = pos (orders.getD j.val []) x := by decide +kernel
  have hl : orders.length = 120 := by decide +kernel
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem (mem_orders r)
  have hj' : j < 120 := hl ▸ hj
  have e' : orders.getD j [] = r.order := by rw [← e]; simp [List.getD, hj]
  have := key ⟨j, hj'⟩
  simp only [e'] at this
  exact ⟨j, hj', this.1, this.2⟩

theorem pos_ne (r : Ranking) {a b : Alt} (h : a ≠ b) : pos r.order a ≠ pos r.order b := by
  have key : ∀ o ∈ orders, ∀ a b : Alt, a ≠ b → pos o a ≠ pos o b := by decide +kernel
  exact key _ (mem_orders r) a b h

/-! ## Part 4: counting voters -/

def sumV (g : Voter → Nat) : Nat := g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7

theorem filter_sum (q : Voter → Bool) : (voters.filter q).length = sumV fun v => if q v then 1 else 0 := by
  have : ∀ l : List Voter, (l.filter q).length = (l.map fun v => if q v then 1 else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih => by_cases h : q v = true <;> simp [h, ih, Nat.add_comm]
  rw [this]
  simp only [voters, List.map, List.sum_cons, List.sum_nil, sumV]
  omega

def part (P : Profile) (v : Voter) : Nat := if (P v).isSome then 1 else 0
def pref (P : Profile) (a b : Alt) (v : Voter) : Nat :=
  match P v with
  | some r => above r.order a b
  | none => 0

theorem size_eq (P : Profile) : size P = sumV (part P) := filter_sum _

theorem support_eq (P : Profile) (a b : Alt) : support P a b = sumV (pref P a b) := by
  unfold support
  rw [filter_sum]
  congr 1
  funext v
  unfold pref above
  cases P v with
  | none => rfl
  | some r => by_cases h : pos r.order a < pos r.order b <;> simp [Ranking.Prefers, h]

theorem sumV_step {g g' : Voter → Nat} (k : Voter) (d : Nat) (h : ∀ v, v ≠ k → g' v = g v) (hk : g' k = g k + d) :
    sumV g' = sumV g + d := by
  have h' : ∀ v, g' v = g v + if v = k then d else 0 := by
    intro v
    by_cases e : v = k
    · subst e; simp [hk]
    · simp [e, h v e]
  unfold sumV
  simp only [h']
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp <;> omega

theorem size_le (P : Profile) : size P ≤ 8 := by
  have : ∀ v, part P v ≤ 1 := fun v => by unfold part; split <;> omega
  rw [size_eq]; unfold sumV
  have := this 0; have := ‹∀ v, part P v ≤ 1› 1; have := ‹∀ v, part P v ≤ 1› 2; have := ‹∀ v, part P v ≤ 1› 3
  have := ‹∀ v, part P v ≤ 1› 4; have := ‹∀ v, part P v ≤ 1› 5; have := ‹∀ v, part P v ≤ 1› 6
  have := ‹∀ v, part P v ≤ 1› 7
  omega

theorem support_add (P : Profile) {a b : Alt} (h : a ≠ b) : support P a b + support P b a = size P := by
  have : ∀ v, part P v = pref P a b v + pref P b a v := by
    intro v
    unfold part pref above
    cases P v with
    | none => rfl
    | some r => have := pos_ne r h; simp only [Option.isSome_some, ite_true]; split <;> split <;> omega
  rw [support_eq, support_eq, size_eq]; unfold sumV; simp only [this]; omega

/-- `Q` is `P` with voter `k` added, voting `r`. -/
structure Adds (P Q : Profile) (k : Voter) (r : Ranking) : Prop where
  out : P k = none
  into : Q k = some r
  same : ∀ v, v ≠ k → Q v = P v

theorem Adds.size {P Q k r} (h : Adds P Q k r) : size Q = NoShow.size P + 1 := by
  rw [size_eq, size_eq]
  exact sumV_step k 1 (fun v hv => by unfold part; rw [h.same v hv]) (by unfold part; rw [h.out, h.into]; rfl)

theorem Adds.support {P Q k r} (h : Adds P Q k r) (a b : Alt) :
    support Q a b = NoShow.support P a b + above r.order a b := by
  rw [support_eq, support_eq]
  exact sumV_step k _ (fun v hv => by unfold pref; rw [h.same v hv])
    (by unfold pref; rw [h.out, h.into]; exact (Nat.zero_add _).symm)

theorem exists_remove {Q : Profile} (h : 0 < size Q) : ∃ P k r, Adds P Q k r := by
  unfold size at h
  obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos h
  have hs := (List.mem_filter.mp hk).2
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨fun v => if v = k then none else Q v, k, r, by simp, hr, fun v hv => by simp [hv]⟩

/-! ## Part 5: states -/

def half (P : Profile) : Nat := (8 - size P) / 2

def idx (P : Profile) : Nat :=
  enc (support P 0 1 + half P) (support P 0 2 + half P) (support P 0 3 + half P) (support P 0 4 + half P)
    (support P 1 2 + half P) (support P 1 3 + half P) (support P 1 4 + half P)
    (support P 2 3 + half P) (support P 2 4 + half P) (support P 3 4 + half P)

theorem digit_lt (P : Profile) {a b : Alt} (h : a ≠ b) : support P a b + half P < 9 := by
  have := support_add P h; have := size_le P; unfold half; omega

/-! Arithmetic of the index, stated for arbitrary digits. -/

theorem digit_step {d x B : Nat} (hd : d < 9) (hx : x < B) : d + 9 * x < 9 * B := by omega

theorem enc_lt {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Nat} (h0 : s0 < 9) (h1 : s1 < 9) (h2 : s2 < 9) (h3 : s3 < 9) (h4 : s4 < 9) (h5 : s5 < 9) (h6 : s6 < 9) (h7 : s7 < 9) (h8 : s8 < 9) (h9 : s9 < 9) :
    enc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 < N := by
  have e : N = 9 * (9 * (9 * (9 * (9 * (9 * (9 * (9 * (9 * 9)))))))) := by decide
  rw [e]
  exact digit_step h0 (digit_step h1 (digit_step h2 (digit_step h3 (digit_step h4 (digit_step h5
    (digit_step h6 (digit_step h7 (digit_step h8 h9))))))))

theorem enc_even (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h : Nat) :
    enc (s0 + (h + 1)) (s1 + (h + 1)) (s2 + (h + 1)) (s3 + (h + 1)) (s4 + (h + 1)) (s5 + (h + 1)) (s6 + (h + 1)) (s7 + (h + 1)) (s8 + (h + 1)) (s9 + (h + 1)) + enc t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 - H =
      enc (s0 + t0 + h) (s1 + t1 + h) (s2 + t2 + h) (s3 + t3 + h) (s4 + t4 + h) (s5 + t5 + h) (s6 + t6 + h) (s7 + t7 + h) (s8 + t8 + h) (s9 + t9 + h) := by unfold enc H; omega

theorem enc_odd (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h : Nat) :
    enc (s0 + h) (s1 + h) (s2 + h) (s3 + h) (s4 + h) (s5 + h) (s6 + h) (s7 + h) (s8 + h) (s9 + h) + enc t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 =
      enc (s0 + t0 + h) (s1 + t1 + h) (s2 + t2 + h) (s3 + t3 + h) (s4 + t4 + h) (s5 + t5 + h) (s6 + t6 + h) (s7 + t7 + h) (s8 + t8 + h) (s9 + t9 + h) := by unfold enc; omega

theorem enc_first (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat) :
    enc t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 + 3 * H = enc (0 + t0 + 3) (0 + t1 + 3) (0 + t2 + 3) (0 + t3 + 3) (0 + t4 + 3) (0 + t5 + 3) (0 + t6 + 3) (0 + t7 + 3) (0 + t8 + 3) (0 + t9 + 3) := by unfold enc H; omega

theorem idx_lt (P : Profile) : idx P < N := by
  have h1 := digit_lt P (a := 0) (b := 1) (by decide); have h2 := digit_lt P (a := 0) (b := 2) (by decide)
  have h3 := digit_lt P (a := 0) (b := 3) (by decide); have h4 := digit_lt P (a := 0) (b := 4) (by decide)
  have h5 := digit_lt P (a := 1) (b := 2) (by decide); have h6 := digit_lt P (a := 1) (b := 3) (by decide)
  have h7 := digit_lt P (a := 1) (b := 4) (by decide); have h8 := digit_lt P (a := 2) (b := 3) (by decide)
  have h9 := digit_lt P (a := 2) (b := 4) (by decide); have h10 := digit_lt P (a := 3) (b := 4) (by decide)
  exact enc_lt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem idx_succ {P Q k r} (h : Adds P Q k r) {j : Nat} (hj : deltas.getD j 0 = delta r.order) :
    succ (size P % 2) (idx P) j = idx Q := by
  have hs := h.size
  have h8 := size_le Q
  unfold succ
  rw [hj]
  unfold idx delta
  simp only [h.support]
  have e : (size P % 2 = 0 ∧ half P = half Q + 1) ∨ (size P % 2 = 1 ∧ half P = half Q) := by unfold half; omega
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [ite_eq_left e1, e2]; apply enc_even
  · rw [ite_eq_right (by omega), e2]; apply enc_odd

section
variable {T : ByteArray × ByteArray}

theorem state_info (hT : check T = true) (P : Profile) (hl : lev (rd T (size P % 2) (idx P)) ≤ size P) :
    condOK (size P % 2) (idx P) (win (rd T (size P % 2) (idx P))) = true ∧
    (size P ≤ 7 → ∀ j, j < 120 → joinOK T (size P % 2) (idx P) (lev (rd T (size P % 2) (idx P)))
      (win (rd T (size P % 2) (idx P))) j = true) := by
  have h := (check_spec hT).2 (size P % 2) (Nat.mod_lt _ (by decide)) (idx P) (idx_lt P)
  have h8 := size_le P
  unfold stateOK at h
  simp only [ite_eq_left (Nat.le_trans hl h8), Bool.and_eq_true] at h
  refine ⟨h.1, fun h7 => ?_⟩
  have h2 := h.2
  rw [ite_eq_left (Nat.le_trans hl h7)] at h2
  exact allBelow_spec h2

/-- Every nonempty profile leads to a state recorded with at most that many voters. -/
theorem reach (hT : check T = true) : ∀ n, ∀ P : Profile, size P = n + 1 →
    lev (rd T (size P % 2) (idx P)) ≤ size P := by
  intro n
  induction n with
  | zero =>
    intro Q hQ
    obtain ⟨P, k, r, h⟩ := exists_remove (Q := Q) (by omega)
    obtain ⟨j, hj, hd, _⟩ := ballot_index r
    have h0 : size P = 0 := by have := h.size; omega
    have hs := allBelow_spec (check_spec hT).1 j hj
    have hs' := of_decide_eq_true hs
    have e : deltas.getD j 0 + 3 * H = idx Q := by
      have z : ∀ a b : Alt, a ≠ b → support P a b = 0 := fun a b hab => by have := support_add P hab; omega
      have hh : half Q = 3 := by unfold half; rw [hQ]
      rw [hd]; unfold idx delta
      simp only [h.support, hh, z 0 1 (by decide), z 0 2 (by decide), z 0 3 (by decide), z 0 4 (by decide),
        z 1 2 (by decide), z 1 3 (by decide), z 1 4 (by decide), z 2 3 (by decide), z 2 4 (by decide),
        z 3 4 (by decide)]
      apply enc_first
    rw [e] at hs'
    rw [hQ]; exact hs'
  | succ n ih =>
    intro Q hQ
    obtain ⟨P, k, r, h⟩ := exists_remove (Q := Q) (by omega)
    obtain ⟨j, hj, hd, _⟩ := ballot_index r
    have hP : size P = n + 1 := by have := h.size; omega
    have hl := ih P hP
    have h8 := size_le Q
    have hJ := (state_info hT P hl).2 (by omega) j hj
    unfold joinOK at hJ
    rw [idx_succ h hd] at hJ
    have hp : 1 - size P % 2 = size Q % 2 := by rw [h.size]; omega
    rw [hp] at hJ
    have := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hJ).1
    have := h.size
    omega

theorem exists_other : ∀ c : Alt, ∃ b, b ≠ c := by decide
theorem mem_voters : ∀ v : Voter, v ∈ voters := by decide

def ruleOf (T : ByteArray × ByteArray) (P : Profile) : Alt :=
  ⟨win (rd T (size P % 2) (idx P)) % 5, Nat.mod_lt _ (by decide)⟩

theorem win_lt (hT : check T = true) (P : Profile) (h : 0 < size P) : win (rd T (size P % 2) (idx P)) < 5 := by
  have hc := (state_info hT P (reach hT (size P - 1) P (by omega))).1
  unfold condOK at hc
  simp only [Bool.and_eq_true] at hc
  exact of_decide_eq_true hc.1.1.1.1.1

theorem rule_condorcet (hT : check T = true) : CondorcetConsistent (ruleOf T) := by
  intro P c hc
  have h0 : 0 < size P := by
    rcases Nat.eq_zero_or_pos (size P) with h | h
    · exfalso
      obtain ⟨b, hb⟩ := exists_other c
      have := hc b hb; have := support_add P (Ne.symm hb); omega
    · exact h
  have hw := win_lt hT P h0
  have hk := (state_info hT P (reach hT (size P - 1) P (by omega))).1
  apply Fin.ext
  show win _ % 5 = c.val
  rw [Nat.mod_eq_of_lt hw]
  generalize win (rd T (size P % 2) (idx P)) = w at hk hw
  have h8 := size_le P
  have H2 : ∀ b, b ≠ c → 2 * (support P c b + half P) > 8 - size P % 2 := by
    intro b hb; have := hc b hb; unfold half; omega
  have H1 : ∀ b, b ≠ c → 2 * (support P b c + half P) < 8 - size P % 2 := by
    intro b hb; have := hc b hb; have := support_add P hb; unfold half; omega
  have h1 := digit_lt P (a := 0) (b := 1) (by decide); have h2 := digit_lt P (a := 0) (b := 2) (by decide)
  have h3 := digit_lt P (a := 0) (b := 3) (by decide); have h4 := digit_lt P (a := 0) (b := 4) (by decide)
  have h5 := digit_lt P (a := 1) (b := 2) (by decide); have h6 := digit_lt P (a := 1) (b := 3) (by decide)
  have h7 := digit_lt P (a := 1) (b := 4) (by decide); have h9 := digit_lt P (a := 2) (b := 3) (by decide)
  have h10 := digit_lt P (a := 2) (b := 4) (by decide)
  have dm : ∀ a b : Nat, a < 9 → (a + 9 * b) % 9 = a := fun a b h => by omega
  have dd : ∀ a b : Nat, a < 9 → (a + 9 * b) / 9 = b := fun a b h => by omega
  have h11 := Nat.mod_eq_of_lt (digit_lt P (a := 3) (b := 4) (by decide))
  unfold condOK idx enc at hk
  simp only [dm _ _ h1, dd _ _ h1, dm _ _ h2, dd _ _ h2, dm _ _ h3, dd _ _ h3, dm _ _ h4, dd _ _ h4, dm _ _ h5,
    dd _ _ h5, dm _ _ h6, dd _ _ h6, dm _ _ h7, dd _ _ h7, dm _ _ h9, dd _ _ h9, dm _ _ h10, dd _ _ h10, h11,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨_, k0⟩, k1⟩, k2⟩, k3⟩, k4⟩ := hk
  match c with
  | 0 => show w = 0; simpa [H2 1 (by decide), H2 2 (by decide), H2 3 (by decide), H2 4 (by decide)] using k0
  | 1 => show w = 1; simpa [H1 0 (by decide), H2 2 (by decide), H2 3 (by decide), H2 4 (by decide)] using k1
  | 2 => show w = 2; simpa [H1 0 (by decide), H1 1 (by decide), H2 3 (by decide), H2 4 (by decide)] using k2
  | 3 => show w = 3; simpa [H1 0 (by decide), H1 1 (by decide), H1 2 (by decide), H2 4 (by decide)] using k3
  | 4 => show w = 4; simpa [H1 0 (by decide), H1 1 (by decide), H1 2 (by decide), H1 3 (by decide)] using k4

theorem rule_margin : MarginBased (ruleOf T) := by
  intro P Q h
  have key : ∀ a b : Alt, a ≠ b → size P % 2 = size Q % 2 ∧ support P a b + half P = support Q a b + half Q := by
    intro a b hab
    have h1 := h a b; have h2 := support_add P hab; have h3 := support_add Q hab
    have h4 := size_le P; have h5 := size_le Q
    unfold margin at h1; unfold half; omega
  have hi : idx P = idx Q := by
    unfold idx
    rw [(key 0 1 (by decide)).2, (key 0 2 (by decide)).2, (key 0 3 (by decide)).2, (key 0 4 (by decide)).2,
      (key 1 2 (by decide)).2, (key 1 3 (by decide)).2, (key 1 4 (by decide)).2, (key 2 3 (by decide)).2,
      (key 2 4 (by decide)).2, (key 3 4 (by decide)).2]
  unfold ruleOf
  simp only [hi, (key 0 1 (by decide)).1]

theorem rule_participation (hT : check T = true) : Participation (ruleOf T) := by
  intro P Q k r ⟨v, hv⟩ hP hQ hs hpref
  have h : Adds P Q k r := ⟨hP, hQ, hs⟩
  have h0 : 0 < size P := by
    unfold size
    apply List.length_pos_of_mem (a := v)
    refine List.mem_filter.mpr ⟨mem_voters v, by cases e : P v with | none => exact absurd e hv | some _ => rfl⟩
  have h8 := size_le Q
  have hz := h.size
  obtain ⟨j, hj, hd, hp⟩ := ballot_index r
  have hJ := (state_info hT P (reach hT (size P - 1) P (by omega))).2 (by omega) j hj
  unfold joinOK at hJ
  rw [idx_succ h hd] at hJ
  have hpq : 1 - size P % 2 = size Q % 2 := by omega
  rw [hpq] at hJ
  have hle := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hJ).2
  have eP := hp (ruleOf T P)
  have eQ := hp (ruleOf T Q)
  have wP : (ruleOf T P).val = win (rd T (size P % 2) (idx P)) := Nat.mod_eq_of_lt (win_lt hT P h0)
  have wQ : (ruleOf T Q).val = win (rd T (size Q % 2) (idx Q)) := Nat.mod_eq_of_lt (win_lt hT Q (by omega))
  rw [wP] at eP
  rw [wQ] at eQ
  unfold Ranking.Prefers at hpref
  omega

end

/-! ## Part 6: the theorems -/

/-- A table that passes the check gives a rule without the paradox, for any pool of eight voters. -/
theorem exists_rule_of_check {T : ByteArray × ByteArray} (hT : check T = true) :
    ∃ f : Profile → Alt, CondorcetConsistent f ∧ Participation f ∧ MarginBased f :=
  ⟨ruleOf T, rule_condorcet hT, rule_participation hT, rule_margin⟩

end NoShow
