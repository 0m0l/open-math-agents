import Mathlib

/-!
# Fast sampling of matroids

Source: https://mathoverflow.net/questions/384681
Question by Tobias Windisch (CC BY-SA). Credit: @sturdy4days

We give a mixing guarantee for all ranks on a labelled n-element ground set.
The question specifies no comparison class, cost model or proposed optimum,
so we prove an explicit upper bound on the achievable mixing time.

One step draws an independent uniform proposal. If it is accepted we move
to its reconstructed matroid, and on rejection we keep the previous state.
We read the independent proposals newest first in sampleTape. Mixing gives
the exact total variation after every number of steps from every initial
matroid. Every labelled matroid of the given rank has exactly one accepted
word, so stopping on the first acceptance gives an exact uniform sample.

At rank r ≥ 2 the proposal uses one symbol per (r−1)-set. Fixing the
smallest r−2 elements, two remaining elements complete a basis precisely
when their rows are nonempty and distinct. This allows reconstruction
without a separate bit for every r-set.
-/

namespace OMA.S_mo_384681

noncomputable section
open Finset
open scoped Classical

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

/-- The nonempty, equicardinal basis-family presentation of a labelled matroid. -/
def Valid {n : ℕ} (r : ℕ) (B : Family n) : Prop :=
  B.Nonempty ∧ (∀ b ∈ B, b.card = r) ∧
  ∀ b ∈ B, ∀ c ∈ B, ∀ x ∈ b \ c, ∃ y ∈ c \ b, insert y (b.erase x) ∈ B

def row {n : ℕ} (B : Family n) (A : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun z => insert z (insert x A) ∈ B

abbrev State (n r : ℕ) := {B : Family n // Valid r B}

abbrev Slot (n k : ℕ) :=
  ↥(powersetCard (k+1) (univ : Finset (Fin n)))

def Word (n : ℕ) : ℕ → Type
  | 0 => Unit
  | 1 => Fin n → Bool
  | k+2 => Slot n k → Option (Fin n)

instance (n : ℕ) : (r : ℕ) → Fintype (Word n r)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype (Fin n → Bool))
  | k+2 => inferInstanceAs (Fintype (Slot n k → Option (Fin n)))

def volume (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2^n
  | k+2 => (n+1)^(n.choose (k+1))

/-- Zero (none) for an empty row, otherwise the least index carrying that row. -/
def label {n : ℕ} (B : Family n) (A : Finset (Fin n)) (x : Fin n) : Option (Fin n) :=
  if (row B A x).Nonempty then
    some ((univ.filter fun y => row B A y = row B A x).min'
      ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
  else none

def writeSlot {n k : ℕ} (B : Family n) (s : Slot n k) : Option (Fin n) :=
  let S := s.val
  if h : S.Nonempty then
    let x := S.max' h
    label B (S.erase x) x
  else none

def encode {n : ℕ} (B : Family n) : (r : ℕ) → Word n r
  | 0 => ()
  | 1 => fun i => decide ({i} ∈ B)
  | _+2 => writeSlot B

/-- A set of size k+2 can be tested using just the slots omitting
its largest and its second largest elements. -/
def passes {n k : ℕ} (w : Slot n k → Option (Fin n)) (b : Finset (Fin n)) : Prop :=
  ∃ (A : Finset (Fin n)) (x y : Fin n) (s t : Slot n k),
    A.card = k ∧ (∀ a ∈ A, a < x) ∧ x < y ∧ b = insert y (insert x A) ∧
    s.val = insert x A ∧ t.val = insert y A ∧
    w s ≠ none ∧ w t ≠ none ∧ w s ≠ w t

def readWord (n : ℕ) : (r : ℕ) → Word n r → Family n
  | 0, _ => {∅}
  | 1, w => (univ.filter fun i => w i).image fun i => {i}
  | k+2, w => (powersetCard (k+2) univ).filter (passes w)

/-- Accept only valid basis families whose canonical encoding is the proposed word. -/
def decode (n r : ℕ) (w : Word n r) : Option (State n r) :=
  let B := readWord n r w
  if h : Valid r B ∧ encode B r = w then some ⟨B, h.1⟩ else none

/-- Inspect a finite tape of proposals, falling back to the initial state. -/
def sampleTape {X Y : Type} (D : Y → Option X) (x : X) : (t : ℕ) → (Fin t → Y) → X
  | 0, _ => x
  | t+1, v => (D (v 0)).getD (sampleTape D x t (Fin.tail v))

def finiteProb {α : Type} [Fintype α] (P : α → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card α

def sampleProb {X Y : Type} [Fintype Y] (D : Y → Option X) (x : X) (t : ℕ)
    (s : Finset X) : ℝ :=
  finiteProb (fun v => sampleTape D x t v ∈ s)

/-- Exact event probabilities and total variation after a finite number of proposals. -/
def Mixing {X Y : Type} [Fintype X] [Fintype Y] (D : Y → Option X) : Prop :=
  ∀ x : X,
    let q := 1 - (Fintype.card X : ℝ) / Fintype.card Y
    finiteProb (fun z => D z = none) = q ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ t : ℕ,
      (∀ s : Finset X, sampleProb D x t s =
        (1 - q^t) * ((s.card : ℝ) / Fintype.card X) + q^t * (if x ∈ s then 1 else 0)) ∧
      IsGreatest (Set.range (fun s : Finset X =>
        |sampleProb D x t s - (s.card : ℝ) / Fintype.card X|))
        (q^t * (1 - 1 / (Fintype.card X : ℝ)))

theorem main : ∀ n r : ℕ, r ≤ n →
    (∀ B : Family n, Valid r B ↔ ∃! M : Matroid (Fin n),
      M.E = Set.univ ∧ M.eRank = r ∧
      ∀ b : Finset (Fin n), M.IsBase (b : Set (Fin n)) ↔ b ∈ B) ∧
    Nonempty (State n r) ∧
    Fintype.card (Word n r) = volume n r ∧
    (∀ B : State n r, readWord n r (encode B.val r) = B.val) ∧
    (∀ B : State n r, ∃! w : Word n r, decode n r w = some B) ∧
    Mixing (decode n r) := by
  sorry

end
end OMA.S_mo_384681
