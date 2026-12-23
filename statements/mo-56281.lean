import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 56281 — Domination in Nice Lattices

Source: https://mathoverflow.net/questions/56281

An integer vector in `Z^n` is called nice when it has exactly two nonzero
components and they sum to zero. A nice lattice is the Z-span of a finite list
of nice vectors. The Domination in Nice Lattices decision problem asks, given a
nice lattice `L` and a lower-bound vector `x : Fin n -> Int`, whether there
exists `y` in `L` with `x r <= y r` for all `r : Fin n`.

We formalize the negative resolution (strong NP-hardness): there is a
linear-size, bounded-entry Karp reduction from 3-Dimensional Matching (3DM) to
Domination in Nice Lattices using only three generator weights `{6, 10, 15}`
and target entries in `[-16, 15]`, together with concrete non-degenerate
positive and negative witnesses.
-/

namespace OMA.S_mo_56281

/-- Sum of an integer-valued function over `Fin k`. -/
def sumFin : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFin (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

/-- Sum of a natural-number-valued function over `Fin k`. -/
def sumFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFinNat (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

/-- An integer vector in `Z^n` is nice iff it has exactly two nonzero
components, which are opposite to each other (hence sum to zero). -/
def IsNiceVec {n : Nat} (v : Fin n → Int) : Prop :=
  ∃ (i j : Fin n) (w : Int), i ≠ j ∧ w ≠ 0 ∧
    v i = w ∧ v j = -w ∧ ∀ r : Fin n, r ≠ i → r ≠ j → v r = 0

/-- A nice vector has weight in a given list `ws` if its positive/signed
magnitude belongs to `ws`. -/
def IsNiceWithWeightIn {n : Nat} (ws : List Int) (v : Fin n → Int) : Prop :=
  ∃ (i j : Fin n) (w : Int), i ≠ j ∧ w ∈ ws ∧ w ≠ 0 ∧
    v i = w ∧ v j = -w ∧ ∀ r : Fin n, r ≠ i → r ≠ j → v r = 0

/-- Membership in the Z-span of a finite list of generator vectors in `Z^n`. -/
def InZSpan {n : Nat} (gens : List (Fin n → Int)) (y : Fin n → Int) : Prop :=
  ∃ coeff : Fin gens.length → Int,
    ∀ r : Fin n, y r = sumFin (fun e : Fin gens.length => coeff e * gens[e] r)

/-- Domination in a lattice: there exists `y` in the Z-span of `gens` such that
`x r <= y r` for every coordinate `r`. -/
def HasDominator {n : Nat} (gens : List (Fin n → Int)) (x : Fin n → Int) : Prop :=
  ∃ y : Fin n → Int, InZSpan gens y ∧ ∀ r : Fin n, x r ≤ y r

/-- An instance of 3-Dimensional Matching (3DM): three disjoint coordinate sets
of size `q` and `m` allowed triples `(a t, b t, c t)`. -/
structure Instance3DM where
  q : Nat
  m : Nat
  a : Fin m → Fin q
  b : Fin m → Fin q
  c : Fin m → Fin q

/-- Number of selected triples hitting coordinate `i` under projection `proj`. -/
def classHitCount {q m : Nat} (proj : Fin m → Fin q) (sel : Fin m → Bool) (i : Fin q) : Nat :=
  sumFinNat (fun t : Fin m => if sel t && decide (proj t = i) then 1 else 0)

/-- A 3DM instance has a perfect 3-dimensional matching iff there is a subset
of triples hitting every element of all three coordinate classes exactly once. -/
def Has3DM (inst : Instance3DM) : Prop :=
  ∃ sel : Fin inst.m → Bool,
    (∀ i : Fin inst.q, classHitCount inst.a sel i = 1) ∧
    (∀ j : Fin inst.q, classHitCount inst.b sel j = 1) ∧
    (∀ k : Fin inst.q, classHitCount inst.c sel k = 1)

/-- An instance of the Domination in Nice Lattices decision problem. -/
structure NiceDomInstance where
  n : Nat
  gens : List (Fin n → Int)
  target : Fin n → Int

/-- Concrete non-trivial YES 3DM instance (`q = 2, m = 4`): triples
`(0,0,0), (1,1,1), (0,1,0), (1,0,1)` admit a perfect matching while containing
conflicting distractor triples. -/
def witnessYes3DM : Instance3DM where
  q := 2
  m := 4
  a := fun t =>
    match t.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  b := fun t =>
    match t.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  c := fun t =>
    match t.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩

/-- Concrete non-trivial NO 3DM instance (`q = 2, m = 3`): triples
`(0,0,0), (0,1,1), (1,0,1)` cover every coordinate in all three classes, yet
admit no 3-dimensional matching. -/
def witnessNo3DM : Instance3DM where
  q := 2
  m := 3
  a := fun t =>
    match t.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  b := fun t =>
    match t.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  c := fun t =>
    match t.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩

/-- Prompt example 1 in dimension 5: `(0, 0, 3, 0, -3)`. -/
def promptExampleVec1 : Fin 5 → Int := fun r =>
  match r.val with
  | 2 => 3
  | 4 => -3
  | _ => 0

/-- Prompt example 2 in dimension 5: `(-1, 0, 1, 0, 0)`. -/
def promptExampleVec2 : Fin 5 → Int := fun r =>
  match r.val with
  | 0 => -1
  | 2 => 1
  | _ => 0

/-- Main theorem for MathOverflow 56281:
1. There exists a linear-size, bounded-entry Karp reduction `red` from
   3-Dimensional Matching to Domination in Nice Lattices such that:
   - every generator of `(red inst).gens` is a nice vector with weight in
     `[6, 10, 15]`;
   - `(red inst).n <= inst.m + 2` and `(red inst).gens.length <= 3 * inst.m + 1`;
   - every target coordinate lies in `[-16, 15]`;
   - `Has3DM inst <-> HasDominator (red inst).gens (red inst).target` for all
     instances `inst : Instance3DM`.
2. On the concrete non-degenerate witnesses `witnessYes3DM` and `witnessNo3DM`,
   `Has3DM` and `HasDominator` hold for the YES witness and both fail for the
   NO witness.
3. The two example vectors `(0, 0, 3, 0, -3)` and `(-1, 0, 1, 0, 0)` from the
   problem statement are nice vectors in `Z^5`. -/
theorem main :
    (∃ red : Instance3DM → NiceDomInstance,
      (∀ inst : Instance3DM, ∀ v ∈ (red inst).gens, IsNiceWithWeightIn [6, 10, 15] v) ∧
      (∀ inst : Instance3DM, ∀ v ∈ (red inst).gens, IsNiceVec v) ∧
      (∀ inst : Instance3DM, (red inst).n ≤ inst.m + 2) ∧
      (∀ inst : Instance3DM, (red inst).gens.length ≤ 3 * inst.m + 1) ∧
      (∀ inst : Instance3DM, ∀ r : Fin (red inst).n,
        -16 ≤ (red inst).target r ∧ (red inst).target r ≤ 15) ∧
      (∀ inst : Instance3DM, Has3DM inst ↔ HasDominator (red inst).gens (red inst).target) ∧
      (Has3DM witnessYes3DM ∧ HasDominator (red witnessYes3DM).gens (red witnessYes3DM).target) ∧
      (¬ Has3DM witnessNo3DM ∧ ¬ HasDominator (red witnessNo3DM).gens (red witnessNo3DM).target)) ∧
    IsNiceVec promptExampleVec1 ∧
    IsNiceVec promptExampleVec2 := by
  sorry

end OMA.S_mo_56281
