import OMAStatements.S_arxiv_1912_03534

namespace OMA.R_arxiv_1912_03534_R1

open MeasureTheory Filter Topology UnitAddTorus
open OMA.S_arxiv_1912_03534 (sphericalPartialSum)

-- Credit: @bigdegenenergy

/-- Absolutely summable coefficients give uniform convergence to a continuous representative. -/
def H1 : Prop :=
  ∀ (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))),
    Summable (fun n : Fin N → ℤ => ‖mFourierCoeff f n‖) →
    ∃ g : UnitAddTorus (Fin N) → ℂ,
      Continuous g ∧ g =ᵐ[(volume : Measure (UnitAddTorus (Fin N)))] f ∧
        TendstoUniformly (sphericalPartialSum N f) g atTop

/-- The complementary class, with no absolute summability of the coefficients. -/
def H2 : Prop :=
  ∀ (N : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin N)))),
    ¬ Summable (fun n : Fin N → ℤ => ‖mFourierCoeff f n‖) →
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin N))),
      Tendsto (fun lam : ℝ => sphericalPartialSum N f lam x) atTop (𝓝 (f x))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1912_03534.main := by
  intro h₁ h₂ N f
  by_cases h : Summable (fun n : Fin N → ℤ => ‖mFourierCoeff f n‖)
  · obtain ⟨g, _, hg, hu⟩ := h₁ N f h
    filter_upwards [hg] with x hx
    rw [← hx]
    exact hu.tendsto_at x
  · exact h₂ N f h

end OMA.R_arxiv_1912_03534_R1
