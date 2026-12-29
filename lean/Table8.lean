/-!
# The rule table and the exhaustive check, as compiled programs

`build` expands the table into two byte arrays, one for an even and one for an odd number of voters.
Nothing is proved about `build`, and nothing needs to be: `check` tests its output, and
`NoShow8.lean` proves that a passed check gives the theorem.

A state with `k` voters has ten digits, one for each pair `x < y`: the number of voters preferring `x` to `y`,
plus `(8 - k) / 2`. They are the base-9 digits of an index below `9 ^ 10`. The byte there is `16 * winner + level`,
where `level` is the least number of voters seen there (15 if none).
-/

namespace NoShow

/-- The 120 rankings, best first, in lexicographic order. -/
def orders : List (List (Fin 5)) :=
  let A : List (Fin 5) := [0, 1, 2, 3, 4]
  A.flatMap fun a => (A.filter (· ≠ a)).flatMap fun b => (A.filter fun x => x ≠ a ∧ x ≠ b).flatMap fun c =>
    (A.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c).flatMap fun d =>
      (A.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d).map fun e => [a, b, c, d, e]

/-- Position of `a` in a ballot listed best first (`0` = top). -/
def pos : List (Fin 5) → Fin 5 → Nat
  | [], _ => 0
  | x :: xs, a => if x = a then 0 else pos xs a + 1

/-- 1 if the ballot ranks `a` above `b`, else 0. -/
def above (o : List (Fin 5)) (a b : Fin 5) : Nat := if pos o a < pos o b then 1 else 0

/-- Index of ten digits. -/
def enc (d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 : Nat) : Nat :=
  d01 + 9 * (d02 + 9 * (d03 + 9 * (d04 + 9 * (d12 + 9 * (d13 + 9 * (d14 + 9 * (d23 + 9 * (d24 + 9 * d34))))))))

/-- What a ballot adds to the index. -/
def delta (o : List (Fin 5)) : Nat :=
  enc (above o 0 1) (above o 0 2) (above o 0 3) (above o 0 4) (above o 1 2) (above o 1 3) (above o 1 4)
    (above o 2 3) (above o 2 4) (above o 3 4)

def N : Nat := 3486784401   -- 9 ^ 10
def H : Nat := 435848050    -- index with every digit 1

def deltas : Array Nat := (orders.map delta).toArray
def posTab : Array Nat := (orders.flatMap fun o => [pos o 0, pos o 1, pos o 2, pos o 3, pos o 4]).toArray

/-! ## Building the arrays (unverified) -/

def fill (n : Nat) : ByteArray := Id.run do
  let mut a := ByteArray.emptyWithCapacity n
  for _ in [0:n] do a := a.push 0xff
  return a

/-- One round: every state whose level is `n` marks its 120 successors in the other array. -/
def spread (src dst : ByteArray) (n : UInt8) (even : Bool) (ds : Array USize) : ByteArray := Id.run do
  let mut dst := dst
  let h : USize := if even then H.toUSize else 0
  for i in [0:N] do
    let i := i.toUSize
    if (src.get! i.toNat) &&& 15 == n then
      for d in ds do
        let j := (i + d - h).toNat
        if (dst.get! j) &&& 15 > n + 1 then dst := dst.set! j (0xf0 ||| (n + 1))
  return dst

/-- Read winners in increasing order of index; each one is copied to all relabellings of its state. -/
def winners (a : ByteArray) (data : ByteArray) (top : Nat) : ByteArray := Id.run do
  let mut a := a
  let mut next := 0
  let pairs : Array (Nat × Nat) := #[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
  let perms : Array (Array Nat) := (orders.map fun o => (o.map Fin.val).toArray).toArray
  for i in [0:N] do
    let z := a.get! i
    if z &&& 15 != 15 && z >>> 4 == 15 then
      let w := (data.get! next).toNat - 48
      next := next + 1
      let mut c : Array Nat := Array.replicate 25 0
      let mut q := i
      for (x, y) in pairs do
        let d := q % 9; q := q / 9
        c := (c.set! (5 * x + y) d).set! (5 * y + x) (top - d)
      for r in [0:120] do
        let p := perms[119 - r]!
        let mut j := 0
        for t in [0:10] do
          let (x, y) := pairs[9 - t]!
          j := 9 * j + c[5 * p[x]! + p[y]!]!
        a := a.set! j (((p.idxOf w).toUInt8 <<< 4) ||| (a.get! j &&& 15))
  return a

def build (even odd : String) : ByteArray × ByteArray := Id.run do
  let ds := deltas.map Nat.toUSize
  let mut e := fill N
  let mut o := fill N
  for d in deltas do o := o.set! (d + 3 * H) 0xf1
  for n in [1, 3, 5] do
    e := spread o e n.toUInt8 false ds
    o := spread e o (n + 1).toUInt8 true ds
  e := spread o e 7 false ds
  return (winners e even.toUTF8 8, winners o odd.toUTF8 7)

/-! ## The check -/

/-- The byte at index `i`, for parity `p` of the number of voters. -/
def rd (T : ByteArray × ByteArray) (p i : Nat) : Nat := if p = 0 then (T.1.get! i).toNat else (T.2.get! i).toNat

def lev (z : Nat) : Nat := z % 16
def win (z : Nat) : Nat := z / 16

@[specialize] def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => if f n then allBelow f n else false

/-- A strict Condorcet winner at this state is the listed winner. -/
def condOK (p i w : Nat) : Bool :=
  let t := 8 - p
  let i1 := i / 9; let i2 := i1 / 9; let i3 := i2 / 9; let i4 := i3 / 9; let i5 := i4 / 9
  let i6 := i5 / 9; let i7 := i6 / 9; let i8 := i7 / 9; let i9 := i8 / 9
  let d01 := 2 * (i % 9); let d02 := 2 * (i1 % 9); let d03 := 2 * (i2 % 9); let d04 := 2 * (i3 % 9)
  let d12 := 2 * (i4 % 9); let d13 := 2 * (i5 % 9); let d14 := 2 * (i6 % 9)
  let d23 := 2 * (i7 % 9); let d24 := 2 * (i8 % 9); let d34 := 2 * (i9 % 9)
  decide (w < 5) &&
  (!(decide (t < d01) && decide (t < d02) && decide (t < d03) && decide (t < d04)) || w == 0) &&
  (!(decide (d01 < t) && decide (t < d12) && decide (t < d13) && decide (t < d14)) || w == 1) &&
  (!(decide (d02 < t) && decide (d12 < t) && decide (t < d23) && decide (t < d24)) || w == 2) &&
  (!(decide (d03 < t) && decide (d13 < t) && decide (d23 < t) && decide (t < d34)) || w == 3) &&
  (!(decide (d04 < t) && decide (d14 < t) && decide (d24 < t) && decide (d34 < t)) || w == 4)

/-- Index reached from `i` when ballot `j` joins. -/
def succ (p i j : Nat) : Nat := if p = 0 then i + deltas.getD j 0 - H else i + deltas.getD j 0

/-- Ballot `j` joining state `i` leads to a state seen no later, with a winner it likes at least as much. -/
def joinOK (T : ByteArray × ByteArray) (p i n w j : Nat) : Bool :=
  let z := rd T (1 - p) (succ p i j)
  decide (lev z ≤ n + 1) && decide (posTab.getD (5 * j + win z) 0 ≤ posTab.getD (5 * j + w) 0)

def stateOK (T : ByteArray × ByteArray) (p i : Nat) : Bool :=
  let z := rd T p i
  if lev z ≤ 8 then
    condOK p i (win z) && (if lev z ≤ 7 then allBelow (joinOK T p i (lev z) (win z)) 120 else true)
  else true

def startOK (T : ByteArray × ByteArray) : Bool :=
  allBelow (fun j => decide (lev (rd T 1 (deltas.getD j 0 + 3 * H)) ≤ 1)) 120

def chunk : Nat := 4782969   -- 9 ^ 7; 729 chunks make N

def check (T : ByteArray × ByteArray) : Bool :=
  startOK T &&
  (((List.range 1458).map fun c =>
    Task.spawn fun _ => allBelow (fun i => stateOK T (c % 2) (chunk * (c / 2) + i)) chunk).all fun t => t.get)

/-- One winner per listed class, for even (`even.txt`) and odd (`odd.txt`) numbers of voters; `run_lean.sh` writes both files. -/
def dataEven : String := include_str "even.txt"
def dataOdd : String := include_str "odd.txt"

end NoShow
