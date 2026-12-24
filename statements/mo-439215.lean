import Mathlib

/-! Do Weyl groups generate the exceptional Lie groups as sequences of reflexions in the Weyl chambers?
https://mathoverflow.net/questions/439215 -/

namespace OMA.S_mo_439215

/-- Products of root reflections from a finite spanning root system cannot exhaust
any infinite Lie group. The non-generation holds even for an arbitrary assignment
of the resulting mirror transformations to group elements. -/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
      (R : Set V) (s : R → (V ≃ₗ[ℝ] V)),
      R.Finite → Submodule.span ℝ R = ⊤ →
      (∀ a : R, (s a : V → V) '' R = R) →
      (∀ a : R, (s a : V → V) a = -a) →
      (∀ a : R, LinearMap.range ((s a).toLinearMap - LinearMap.id) ≤
        Submodule.span ℝ ({(a : V)} : Set V)) →
      ∀ (G : Type) [Group G] [Infinite G],
        ¬ ∃ f : Subgroup.closure (Set.range s) → G, Function.Surjective f := by
  sorry

end OMA.S_mo_439215
