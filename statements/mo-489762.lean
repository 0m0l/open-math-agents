import Mathlib

/-!
# Continuous families of gauge transformations extend

Source: https://mathoverflow.net/questions/489762 (the independent question in the
postscript, in the continuous category explicitly welcomed in the author's comment).
Credit: @kent234535

Here gauge transformations are represented by conjugation-equivariant maps on the
principal bundle. The conclusion is equality on the entire preimage of the closure
of U, as in the original extension problem. We use the compact Hausdorff property of
the base of a compact manifold, so the statement also applies to non-manifold bases.
-/

namespace OMA.S_mo_489762

open Set
open scoped unitInterval

/-- A topological principal bundle, with its right action written as a left action
of the opposite group. The local charts act by right multiplication on the fibers. -/
structure IsPrincipalBundle {M P G : Type*} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace G] [Group G] [MulAction Gᵐᵒᵖ P] (π : P → M) : Prop where
  continuous_proj : Continuous π
  continuous_action : Continuous (fun pk : P × G => MulOpposite.op pk.2 • pk.1)
  proj_action : ∀ (p : P) (k : G), π (MulOpposite.op k • p) = π p
  local_chart : ∀ x : M, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
    ∃ e : (π ⁻¹' O : Set P) ≃ₜ (O × G),
      (∀ p, (e p).1.val = π p.val) ∧
      ∀ (p : (π ⁻¹' O : Set P)) (k : G),
        (e ⟨MulOpposite.op k • p.val, by
          change π (MulOpposite.op k • p.val) ∈ O
          rw [proj_action]
          exact p.property⟩).2 =
          (e p).2 * k

/-- The equivariance condition for the map p ↦ a(p) defining a gauge transformation. -/
def IsGauge {P G : Type*} [Group G] [MulAction Gᵐᵒᵖ P] (a : P → G) : Prop :=
  ∀ (p : P) (k : G), a (MulOpposite.op k • p) = k⁻¹ * a p * k

theorem main : ∀ {M P G : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [TopologicalSpace P] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MulAction Gᵐᵒᵖ P] (π : P → M) (bundle : IsPrincipalBundle (G := G) π)
    (U W : Set M) (_hU : IsOpen U) (hW : IsOpen W) (hVW : closure U ⊆ W)
    (g : C(I × (π ⁻¹' W : Set P), G))
    (hg : ∀ (t : I) (p : (π ⁻¹' W : Set P)) (k : G),
      g (t, ⟨MulOpposite.op k • p.val, by
        change π (MulOpposite.op k • p.val) ∈ W
        rw [bundle.proj_action]
        exact p.property⟩) =
        k⁻¹ * g (t, p) * k)
    (hExt : ∀ t : I, ∃ a : C(P, G), IsGauge a ∧
      ∀ (p : P) (hp : π p ∈ closure U), a p = g (t, ⟨p, hVW hp⟩)),
    ∃ a : C(I × P, G), (∀ t : I, IsGauge fun p => a (t, p)) ∧
      ∀ (t : I) (p : P) (hp : π p ∈ closure U), a (t, p) = g (t, ⟨p, hVW hp⟩) := by
  sorry

end OMA.S_mo_489762
