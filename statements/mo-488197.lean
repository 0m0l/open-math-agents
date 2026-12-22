import Mathlib

/-!
# Interchanging limits
Source: https://mathoverflow.net/questions/488197

Both proposed existence statements are false. Any family Y of binary sequences
whose evaluation is double-limit continuous is countable. In particular,
there is no nonempty perfect such Y in the product topology. The definition
requires equality only when both orders of iterated real limits exist, as
clarified in the comments. The real-valued evaluation sends the two Boolean
values to 0 and 1. The supplied answer treats nonempty perfect sets and gives
a proof for Statement 2 only.
-/

namespace OMA.S_mo_488197

open Filter
open scoped Topology

/-- The real-valued encoding of binary entries. -/
def realBit (b : Bool) : ℝ := if b then 1 else 0

/-- Evaluation on the family commutes with double limits whenever both exist. -/
def DLC (Y : Set (ℕ → Bool)) : Prop :=
  ∀ (x : ℕ → ℕ) (y : ℕ → Y) (r s : ℕ → ℝ) (a b : ℝ),
    (∀ m, Tendsto (fun n => realBit ((y n).1 (x m))) atTop (𝓝 (r m))) →
    (∀ n, Tendsto (fun m => realBit ((y n).1 (x m))) atTop (𝓝 (s n))) →
    Tendsto r atTop (𝓝 a) → Tendsto s atTop (𝓝 b) → a = b

theorem main :
    (∀ Y : Set (ℕ → Bool), DLC Y → Y.Countable) ∧
    ¬ ∃ Y : Set (ℕ → Bool), Y.Nonempty ∧ Perfect Y ∧ DLC Y := by
  sorry

end OMA.S_mo_488197
