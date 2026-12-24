import Mathlib

/-!
# Subgroup membership in SL(3, Z)

Source: https://arxiv.org/abs/2309.10943
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_subgroup_membership_sl3z

/-- The `3 × 3` integer matrix with rows `(a, b, c), (d, e, f), (g, h, i)`, read from a 9-tuple. -/
def toMat (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![x.1, x.2.1, x.2.2.1; x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1;
    x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2]

/-- Subgroup membership in `SL(3, ℤ)`: all the matrices `A₁, …, A_k` of the list and `B` have
determinant 1, and `B` is a product of the `Aᵢ` and their inverses (in `SL(3, ℤ)`, the subgroup they
generate; the empty product is the identity). -/
def Member (x : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) : Prop :=
  ∃ hA : ∀ a ∈ x.1, (toMat a).det = 1, ∃ hB : (toMat x.2).det = 1,
    (⟨toMat x.2, hB⟩ : Matrix.SpecialLinearGroup (Fin 3) ℤ) ∈
      Subgroup.closure ({g | ∃ a, ∃ h : a ∈ x.1, g = ⟨toMat a, hA a h⟩} :
        Set (Matrix.SpecialLinearGroup (Fin 3) ℤ))

/-- Some algorithm decides, given finitely many `3 × 3` integer matrices of determinant 1 and one more
such matrix `B`, whether `B` is a product of them and their inverses. Inputs with a determinant other
than 1 are rejected, which is decidable. -/
theorem main : ComputablePred Member := by
  sorry

end OMA.S_subgroup_membership_sl3z
