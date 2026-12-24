import Mathlib

/-!
Source: https://mathoverflow.net/questions/331917
Credit: @Kay0k1

Finite quotient Artin case over any field: every representation embeds equivariantly into vector-valued regular functions by its orbit map. For finite-dimensional coefficients this models copies of degree-zero cohomology of a finite Galois cover; no geometric comparison or general p-adic characterization.
-/

namespace OMA.S_mo_331917

theorem main :
  ∀ (G V K : Type) [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)), ∃ F : V →ₗ[K] (G → V), Function.Injective F ∧
      ∀ g v h, F (ρ g v) h = F v (h*g) := by
  sorry

end OMA.S_mo_331917
