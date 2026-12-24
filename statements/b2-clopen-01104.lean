import Mathlib

/-!
# Rolling-die Hamiltonian cycle on a fully labelled rectangle: NP-complete?

Source: https://topp.openproblem.net/p68
Reference: L. Uljaj (2026); M. De Biasi (2012); Buchin–Buchin–Demaine–Demaine–El-Khechen–Fekete–
Sandor–Schulz (2007).
Credit: @sbkoth

Open problem (TOPP Problem 68, closed-cycle fully labelled variant): given an `a × b` grid board
whose every cell is labelled with a face in `{1, …, 6}`, decide whether a standard six-sided die
can be rolled along a Hamiltonian cycle visiting every cell exactly once and returning to its
starting cell, showing each cell's label on top upon arrival. Is this decision problem
NP-complete?

Conventions:
* Die faces are indexed by `Fin 6` (corresponding to labels `1..6`), so opposite faces sum to
  `5` (`opp f := 5 - f`).
* `IsValidDie` is the orbit of the standard right-handed orientation `⟨top := 0, north := 1,
  east := 2⟩` under the four edge rolls `N, S, E, W`, i.e., the exact 24 proper rotations of a
  standard die.
* A closed roll cycle (`HasRollCycle a b L`) has `0 < a`, `0 < b`, `2 ≤ a * b`, a bijection
  `cells : Fin (a * b) → Fin a × Fin b`, a valid initial die orientation `d₀`, and a sequence
  of `a * b` rolls `dirs : Fin (a * b) → Dir` moving consecutively between adjacent cells
  (wrapping back to `cells 0` at step `a * b`) such that upon every arrival (including the
  return to `cells 0`), the top face equals the cell label. (Returning to `cells 0` only
  requires matching the top face, not the full 3D orientation.)
* Complexity uses Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack
  alphabets, self-delimiting encodings `encNat`/`encPair`/`encBoard`, and Karp polynomial-time
  many-one reductions (`PolyTimeReducible`).
* `main` states that `RollCycleLang` is NP-complete. (A proof of either `main` or its
  negation resolves the problem.)
-/

namespace OMA.S_b2_clopen_01104

/-- Cardinal roll directions on the grid. -/
inductive Dir : Type
  | N | S | E | W
  deriving DecidableEq, Repr

/-- Opposite face on a standard die (faces indexed `0..5`, so opposite faces sum to `5`). -/
def opp (f : Fin 6) : Fin 6 := ⟨5 - f.val, by omega⟩

/-- Orientation of a standard die determined by its top, north, and east faces. -/
structure Die : Type where
  top : Fin 6
  north : Fin 6
  east : Fin 6
  deriving DecidableEq, Repr

/-- Result of rolling a die one cell over the edge in direction `dir`. -/
def roll (d : Die) : Dir → Die
  | .N => ⟨opp d.north, d.top, d.east⟩
  | .S => ⟨d.north, opp d.top, d.east⟩
  | .E => ⟨opp d.east, d.north, d.top⟩
  | .W => ⟨d.east, d.north, opp d.top⟩

/-- Valid right-handed orientations of a standard die: the orbit of `⟨0, 1, 2⟩` under edge
rolls (the 24 proper cube rotations). -/
inductive IsValidDie : Die → Prop
  | init : IsValidDie ⟨0, 1, 2⟩
  | step {d : Die} (dir : Dir) : IsValidDie d → IsValidDie (roll d dir)

/-- Position reached from `(r, c)` by stepping one cell in direction `dir`. -/
def stepCell (r c : ℕ) : Dir → ℤ × ℤ
  | .N => ((r : ℤ) - 1, c)
  | .S => ((r : ℤ) + 1, c)
  | .E => (r, (c : ℤ) + 1)
  | .W => (r, (c : ℤ) - 1)

/-- Cell `q` is reached from cell `p` by rolling in direction `dir`. -/
def Adjacent {a b : ℕ} (p q : Fin a × Fin b) (dir : Dir) : Prop :=
  stepCell p.1.val p.2.val dir = ((q.1.val : ℤ), (q.2.val : ℤ))

/-- Die orientation after executing the first `t` rolls of `dirs` starting from `d₀`. -/
def dieAfter {m : ℕ} (d₀ : Die) (dirs : Fin m → Dir) : ∀ t : ℕ, t ≤ m → Die
  | 0, _ => d₀
  | t + 1, ht => roll (dieAfter d₀ dirs t (by omega)) (dirs ⟨t, by omega⟩)

/-- An `a × b` fully labelled board admits a rolling-die Hamiltonian cycle matching every cell
label on top upon arrival (including the return to the starting cell). -/
def HasRollCycle (a b : ℕ) (L : Fin a × Fin b → Fin 6) : Prop :=
  ∃ (ha : 0 < a) (hb : 0 < b) (h2 : 2 ≤ a * b)
    (cells : Fin (a * b) → Fin a × Fin b)
    (d₀ : Die)
    (dirs : Fin (a * b) → Dir),
    Function.Bijective cells ∧
    IsValidDie d₀ ∧
    d₀.top = L (cells ⟨0, by omega⟩) ∧
    (∀ i : Fin (a * b),
      Adjacent (cells i) (cells ⟨(i.val + 1) % (a * b), Nat.mod_lt _ (by omega)⟩) (dirs i)) ∧
    ∀ t : ℕ, (ht : t ≤ a * b) →
      (dieAfter d₀ dirs t ht).top = L (cells ⟨t % (a * b), Nat.mod_lt _ (by omega)⟩)

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting encoding of a pair `(x, w)` of bit strings. -/
def encodePair (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ w

/-- Self-delimiting bit encoding of a fully labelled `a × b` board. -/
def encBoard (a b : ℕ) (L : Fin a × Fin b → Fin 6) : List Bool :=
  encNat a ++ encNat b ++
    (List.ofFn (fun r : Fin a =>
      (List.ofFn (fun c : Fin b => encNat (L (r, c)).val)).flatten)).flatten

/-- Decision language of fully labelled rectangular boards admitting a rolling-die Hamiltonian
cycle. -/
def RollCycleLang (s : List Bool) : Prop :=
  ∃ (a b : ℕ) (L : Fin a × Fin b → Fin 6), s = encBoard a b L ∧ HasRollCycle a b L

/-- `f : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Language `L ⊆ {0, 1}*` belongs to `NP`. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ),
    PolyTimeBool V ∧
    ∀ x : List Bool, L x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (encodePair x w) = true

/-- `L` is NP-complete under deterministic polynomial-time many-one (Karp) reductions. -/
def IsNPComplete (L : List Bool → Prop) : Prop :=
  InNP L ∧
  ∀ L' : List Bool → Prop, InNP L' →
    ∃ g : List Bool → List Bool, PolyTime g ∧ ∀ x : List Bool, L' x ↔ L (g x)

/-- Is the fully labelled rolling-die Hamiltonian cycle problem on rectangular boards
NP-complete? (A proof of either this statement or its negation resolves the problem.) -/
theorem main : IsNPComplete RollCycleLang := by
  sorry

end OMA.S_b2_clopen_01104
