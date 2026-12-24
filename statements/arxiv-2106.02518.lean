import Mathlib

/-!
# Invertibility and nilpotence along a short exact sequence

Pierre Descombes, *Cohomological DT invariants from localization*, §3.1,
the short exact sequence criterion following (3.1).
https://arxiv.org/abs/2106.02518

The three spaces are the underlying vector spaces of the finite-dimensional
representations. Each selected central cycle gives three commuting endomorphisms.
Invertibility on the invertible set and nilpotence on the nilpotent set hold in
the middle exactly when the same conditions hold at both ends.
-/

namespace OMA.S_arxiv_2106_02518

def Satisfies {J V : Type*} [AddCommGroup V] [Module ℂ V]
    (I N : Set J) (T : J → Module.End ℂ V) : Prop :=
  (∀ j ∈ I, Function.Bijective (T j)) ∧ (∀ j ∈ N, IsNilpotent (T j))

theorem main :
    ∀ {J V₁ V V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (i : V₁ →ₗ[ℂ] V) (q : V →ₗ[ℂ] V₂)
    (hi : Function.Injective i) (hq : Function.Surjective q) (he : Function.Exact i q)
    (I N : Set J) (_ : Disjoint I N)
    (A : J → Module.End ℂ V₁) (B : J → Module.End ℂ V) (C : J → Module.End ℂ V₂)
    (hA : ∀ j, (B j).comp i = i.comp (A j))
    (hC : ∀ j, (C j).comp q = q.comp (B j)),
    Satisfies I N B ↔ Satisfies I N A ∧ Satisfies I N C := by
  sorry

end OMA.S_arxiv_2106_02518
