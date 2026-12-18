import Mathlib

/-!
# Obstructions to Fredholm theory over ultrametric Banach rings

Source: https://mathoverflow.net/questions/287850 (GRH)
Credit: @samuelkahessay

The question asks for the obstruction to extending the field theory in
general. Two conclusions already fail for one-term nuclear maps on the
complete locally convex product R^ℕ (seminorms given by the maxima of
finitely many coordinate norms). The operator T factors through one copy
of R by coordinate evaluation followed by multiplication by a fixed vector.

Over the Banach ring of convergent p-adic sequences, I − T can be injective
with nonclosed range. Even over the Noetherian Banach ring ℤ_p, injectivity
need not imply surjectivity. These obstructions concern the classical
Fredholm conclusions, leaving room for modified theories over rings.
-/

namespace OMA.S_mo_287850

noncomputable def rankOne {R : Type*} [NormedCommRing R] (a : R) :
    (ℕ → R) →L[R] (ℕ → R) :=
  (ContinuousLinearMap.proj (R := R) (φ := fun _ : ℕ => R) 0).smulRight
    (Pi.single 0 (1 - a))

noncomputable def defect {R : Type*} [NormedCommRing R] (a : R) :
    (ℕ → R) →L[R] (ℕ → R) :=
  ContinuousLinearMap.id R (ℕ → R) - rankOne a

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∃ a : C(OnePoint ℕ, ℚ_[p]),
      Function.Injective (defect a) ∧
      ¬ IsClosed (Set.range (defect a))) ∧
    (∃ a : ℤ_[p],
      Function.Injective (defect a) ∧
      ¬ Function.Surjective (defect a)) := by
  sorry

end OMA.S_mo_287850
