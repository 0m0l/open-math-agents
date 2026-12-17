import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic

/-!
# A236397: Weight of the largest-weight sunflower-free set of width n.

Source: https://oeis.org/A236397
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a236397

abbrev F2Vec (n : ℕ) := Fin n → ZMod 2
abbrev F3Vec (n : ℕ) := Fin n → ZMod 3

/-- Weight of a binary vector: `2` to the number of zero coordinates. -/
def weight {n : ℕ} (x : F2Vec n) : ℕ :=
  2 ^ (Finset.univ.filter (fun i => x i = 0)).card

/-- Peebles's sunflower-free condition: every nonconstant triple has a
coordinate containing exactly two ones. -/
def IsSunflowerFree {n : ℕ} (S : Finset (F2Vec n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (x = y ∧ y = z) →
    ∃ i : Fin n,
      (x i = 1 ∧ y i = 1 ∧ z i = 0) ∨
      (x i = 1 ∧ y i = 0 ∧ z i = 1) ∨
      (x i = 0 ∧ y i = 1 ∧ z i = 1)

/-- Maximum total weight of a sunflower-free subset of `F₂^n`. -/
noncomputable def maxSunflowerWeight (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (F2Vec n)).powerset.filter IsSunflowerFree).sup
    (fun S => S.sum weight)

/-- A cap set is a subset of `F₃^n` with no nonconstant triple summing to zero. -/
def IsCapSet {n : ℕ} (S : Finset (F3Vec n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (x = y ∧ y = z) → x + y + z ≠ 0

/-- Maximum cardinality of a cap set in `F₃^n` (A090245). -/
noncomputable def maxCapSetSize (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (F3Vec n)).powerset.filter IsCapSet).sup Finset.card

theorem main :
    ∀ n : ℕ, Even n → maxSunflowerWeight (n + 1) = 2 * maxCapSetSize n := by
  sorry

end OMA.S_oeis_a236397

