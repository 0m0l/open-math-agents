import Mathlib

/-!
# Fundamental group of the complement of some quadric cones

Source: https://mathoverflow.net/questions/393036

Consider the domain `Ω = ℂ⁴ \ {z₀ (z₁² + z₂² + z₃²) = 0}` and the map
`F : Ω → ℂℙ¹`, `F(z₀, z₁, z₂, z₃) = [z₀² : z₁² + z₂² + z₃²]`.
For distinct positive real numbers `a₁, …, aₖ ∈ ℝ_{> 0}`, let
`U = ℂℙ¹ \ {[1 : 0], [0 : 1], [1 : a₁], …, [1 : aₖ]}` and `X = F⁻¹(U) ⊆ ℂ⁴`.
We formalize the main claim of the question: `π₁(X) ≅ ℤ × F_{k+1}`.
-/

namespace OMA.S_mo_393036

/-- The ambient domain `Ω = ℂ⁴ \ {z₀ (z₁² + z₂² + z₃²) = 0}`. -/
def quadricOmega : Set (Fin 4 → ℂ) :=
  { z : Fin 4 → ℂ | z 0 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) ≠ 0 }

/-- The map `F : Ω → ℂℙ¹` given by `F(z₀, z₁, z₂, z₃) = [z₀² : z₁² + z₂² + z₃²]`. -/
noncomputable def quadricMap (z : quadricOmega) : Projectivization ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ ![z.1 0 ^ 2, z.1 1 ^ 2 + z.1 2 ^ 2 + z.1 3 ^ 2] (by
    intro h
    have h0 : z.1 0 ^ 2 = 0 := congrFun h 0
    have hz0 : z.1 0 = 0 := by simpa using h0
    exact z.2 (by simp [hz0]))

/-- The punctured projective line `U = ℂℙ¹ \ {[1 : 0], [0 : 1], [1 : a₁], …, [1 : aₖ]}`. -/
noncomputable def puncturedCP1 {k : ℕ} (a : Fin k → ℝ) : Set (Projectivization ℂ (Fin 2 → ℂ)) :=
  ({ Projectivization.mk ℂ ![(1 : ℂ), 0] (by intro h; exact one_ne_zero (congrFun h 0)),
     Projectivization.mk ℂ ![(0 : ℂ), 1] (by intro h; exact one_ne_zero (congrFun h 1)) } ∪
   Set.range fun i : Fin k =>
     Projectivization.mk ℂ ![(1 : ℂ), (a i : ℂ)] (by intro h; exact one_ne_zero (congrFun h 0)))ᶜ

/-- The space `X = F⁻¹(U) ⊆ ℂ⁴` endowed with the subspace topology from `ℂ⁴`. -/
def quadricDomain {k : ℕ} (a : Fin k → ℝ) : Set (Fin 4 → ℂ) :=
  { z : Fin 4 → ℂ | ∃ hz : z ∈ quadricOmega, quadricMap ⟨z, hz⟩ ∈ puncturedCP1 a }

/-- For any `k` distinct positive real numbers `a₁, …, aₖ` and any basepoint `x₀ ∈ X`,
the fundamental group `π₁(X, x₀)` is isomorphic to `ℤ × F_{k+1}`. -/
theorem main :
    ∀ (k : ℕ) (a : Fin k → ℝ),
      (∀ i : Fin k, 0 < a i) →
      Function.Injective a →
      ∀ x₀ : quadricDomain a,
        Nonempty (FundamentalGroup (quadricDomain a) x₀ ≃*
          Multiplicative ℤ × FreeGroup (Fin (k + 1))) := by
  sorry

end OMA.S_mo_393036
