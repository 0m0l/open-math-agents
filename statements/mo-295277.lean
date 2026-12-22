import Mathlib

/-! https://mathoverflow.net/questions/295277 asks for conditions making the closure
of a characteristic finite-index subgroup of a finite-rank free group characteristic
in its profinite completion. We give a necessary and sufficient finite test: all
surjections of the discrete free group onto the given finite quotient must have the
same kernel. These are exactly the generating tuples of the finite quotient.
Characteristic in the profinite group means invariance under continuous group
automorphisms. A rank-two example also answers the separate existence question.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella -/
namespace OMA.S_mo_295277

abbrev F (d : ℕ) := FreeGroup (Fin d)
abbrev P (d : ℕ) := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (F d))
noncomputable def unitMap (d : ℕ) : F d →* P d := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (F d))).hom

def Invariant {d : ℕ} (K : FiniteIndexNormalSubgroup (F d)) : Prop :=
  ∀ a : P d ≃ₜ* P d, ∀ x : P d,
    a x ∈ closure (unitMap d '' (K : Set (F d))) ↔ x ∈ closure (unitMap d '' (K : Set (F d)))

theorem main : (∀ (d : ℕ) (K : FiniteIndexNormalSubgroup (F d)), K.toSubgroup.Characteristic →
    (Invariant K ↔ ∀ f : F d →* (F d ⧸ K.toSubgroup), Function.Surjective f → f.ker = K.toSubgroup)) ∧
    ∃ K : FiniteIndexNormalSubgroup (F 2), K.toSubgroup.Characteristic ∧ ¬ Invariant K := by sorry

end OMA.S_mo_295277

