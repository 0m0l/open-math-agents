import Mathlib

/-!
# Relations between two rational shears

Source: https://lefttosolve.com/cs/p/shear-relation-all-rationals (J. L. Brenner, A. Charnow; V. Jandhyala, 2026)
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_shear_relation_all_rationals

/-- `A = (1 l; 0 1)`. -/
def A (l : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, l; 0, 1]
/-- `B = (1 0; l 1)`. -/
def B (l : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; l, 1]

/-- The matrix of a word in `A` and `B` (positive powers only): `true` stands for `A`, `false` for `B`. -/
def word (l : ℚ) (w : List Bool) : Matrix (Fin 2) (Fin 2) ℚ :=
  (w.map fun c => if c then A l else B l).prod

/-- For every rational `l` with `0 < l < 1`, two different words in `A` and `B` give the same matrix. -/
theorem main : ∀ l : ℚ, 0 < l → l < 1 → ∃ w w' : List Bool, w ≠ w' ∧ word l w = word l w' := by
  sorry

end OMA.S_shear_relation_all_rationals
