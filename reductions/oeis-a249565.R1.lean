import OMAStatements.S_oeis_a249565

/-!
# Reduction of OEIS A249565

Splits the conjectured asymptotic scaling law for self-avoiding walks on the truncated square tiling into:

1. `H1`: existence of the positive connective constant `μ` as the `n`-th root limit of `a n`.
2. `H2`: the Nienhuis `γ = 43/32` (`11/32`) power-law correction for any such positive connective constant `μ`.
-/

namespace OMA.R_oeis_a249565_R1

open OMA.S_oeis_a249565

/-- Existence of a positive connective constant `μ` as the `n`-th root limit of `a n`. -/
def H1 : Prop :=
  ∃ μ : ℝ, 0 < μ ∧
    Filter.Tendsto (fun n : ℕ => Real.rpow (a n : ℝ) (1 / (n : ℝ))) Filter.atTop (nhds μ)

/-- Nienhuis critical exponent `11/32` scaling law for the connective constant `μ`. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ →
    Filter.Tendsto (fun n : ℕ => Real.rpow (a n : ℝ) (1 / (n : ℝ))) Filter.atTop (nhds μ) →
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (μ ^ n * Real.rpow (n : ℝ) (11 / 32)))
        Filter.atTop (nhds c)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249565.main := by
  intro ⟨μ, hμ, hlim⟩ h2
  have ⟨c, hc, hscale⟩ := h2 μ hμ hlim
  exact ⟨μ, c, hμ, hc, hlim, hscale⟩

end OMA.R_oeis_a249565_R1
