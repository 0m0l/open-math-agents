import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# The measure class step in Thurston's Theorem 8.1
Source: https://mathoverflow.net/questions/233533, question (2).
See Thurston, Minimal stretch maps between hyperbolic surfaces,
§§6–8, https://arxiv.org/abs/math/9801039 and the quotient-rule
argument at https://mathoverflow.net/a/425666.

Use train-track coordinates on the near subspace, where variations
are two-sided. V is the space of signed branch weights, S records
switch imbalances. A transverse measure is represented by its
intersection covector on the branches. Moving a switch changes the
incident lengths with opposite signs on the two sides, i.e. adds
a switch coboundary ψ ∘ S. Thus we want equality of covectors
modulo these coboundaries, not equality of chosen branch lengths.

For each balanced weight v the curves g v and h v are the two
length functions on the same variation through λ with velocity v.
Their values at zero are A and B. The derivative hypotheses are
exactly Theorem 7.1 on these variations, with G,H the intersection
covectors of the horocyclic foliations. Use the ratio order in the
question. We deduce both the intersection identity and an actual
switch correction relating the two representatives. We do not
assume a vanishing derivative on one-sided cones.
-/

namespace OMA.S_mo_233533

theorem main : ∀ {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (S : V →ₗ[ℝ] W)
    (G H : V →ₗ[ℝ] ℝ) (A B : ℝ) (g h : V → ℝ → ℝ), 0 < B →
    (∀ v ∈ LinearMap.ker S, g v 0 = A ∧ h v 0 = B ∧
      HasDerivAt (g v) (G v) 0 ∧ HasDerivAt (h v) (H v) 0 ∧
      IsLocalMax (g v / h v) 0) →
    (∀ v ∈ LinearMap.ker S, G v = (A / B) * H v) ∧
    ∃ ψ : W →ₗ[ℝ] ℝ, G - (A / B) • H = ψ.comp S := by
  sorry

end OMA.S_mo_233533
