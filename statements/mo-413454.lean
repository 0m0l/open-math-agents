import Mathlib

namespace OMA.S_mo_413454

/-- At each fiber of a vector bundle `E`, a point of the dual projective bundle `ℙ(E*)`
corresponds to a nonzero linear functional `φ : V →ₗ[K] K` up to scaling, with tautological
line `L = K ∙ φ ⊆ Module.Dual K V` and tautological hyperplane `S = LinearMap.ker φ ⊆ V`.
Demailly's quotient line `(π* E / S)_φ = V / ker φ` is canonically linearly isomorphic to
the tautological line bundle `𝒪(1)_φ = Dual K L`. -/
theorem main :
    ∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V]
      (φ : Module.Dual K V), φ ≠ 0 →
      Nonempty ((V ⧸ LinearMap.ker φ) ≃ₗ[K]
        Module.Dual K (Submodule.span K ({φ} : Set (Module.Dual K V)))) := by
  sorry

end OMA.S_mo_413454
