import OMAReductions.R_riemannZeta_simple_prop_lt_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Reduction R1 of `riemannZeta.simple_prop_lt.R1.H1.R1.H2`

Eliminates the Fourier cosine integral `K x = ∫_{-1/2}^{1/2} cos(√2 t) cos(2π x t) dt` from
the three-point simple-zero transfer hypothesis `H2`:
* `H1`: exact closed-form evaluation of the normalized Montgomery–Taylor kernel
  `K x / K 0 = (sinc(π x - (√2)⁻¹) + sinc(π x + (√2)⁻¹)) / (2 sinc((√2)⁻¹))` for all `x : ℝ`;
* `H2`: the resulting integral-free three-point simple-zero transfer hypothesis formulated
  directly in terms of `Real.sinc`.
-/

namespace OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H2_R1

open ZetaZeros

/-- Exact closed-form `Real.sinc` evaluation of the normalized Montgomery–Taylor cosine kernel
`K x / K 0`. -/
def H1 : Prop :=
  let K (x : ℝ) := ∫ t in (-(1 : ℝ) / 2)..(1 / 2),
    Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)
  ∀ x : ℝ,
    K x / K 0 =
      (Real.sinc (Real.pi * x - (Real.sqrt 2)⁻¹) +
        Real.sinc (Real.pi * x + (Real.sqrt 2)⁻¹)) /
        (2 * Real.sinc (Real.sqrt 2)⁻¹)

/-- Integral-free three-point simple-zero transfer hypothesis stated directly with the closed-form
`Real.sinc` weight `w x`. -/
def H2 : Prop :=
  let w (x : ℝ) :=
    ((Real.sinc (Real.pi * x - (Real.sqrt 2)⁻¹) +
      Real.sinc (Real.pi * x + (Real.sqrt 2)⁻¹)) /
      (2 * Real.sinc (Real.sqrt 2)⁻¹)) ^ 2
  let H : ℝ := 3 / 2 - (Real.sqrt 2)⁻¹ *
    (Real.cos (Real.sqrt 2)⁻¹ / Real.sin (Real.sqrt 2)⁻¹)
  ∀ c : ℝ, 0 < c → c * 743 ≤ 1 →
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      c ≤ (x + y) / 3000 + w x + w y + 2 * w (x + y)) →
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((H - 2 * 744 / (3000 * 745)) / (1 - c * 743 / 745) - ε) *
        (N riemannZeta T (2 * T) : ℝ) ≤ Ns riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1.H2 := by
  intro hker hcount c hc hc743 hgap
  refine hcount c hc hc743 (fun x y hx hy => ?_)
  have hxy := hgap x y hx hy
  have hx' := hker x
  have hy' := hker y
  have hxy' := hker (x + y)
  dsimp only at hx' hy' hxy' hxy ⊢
  rw [hx', hy', hxy'] at hxy
  exact hxy

end OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H2_R1
