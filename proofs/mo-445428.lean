import OMAStatements.S_mo_445428
import Mathlib

/-!
Write `ζ(1-s) = Λ(1-s)/Γℝ(1-s)` and `ζ(s) = Λ(s)/Γℝ(s)` (valid since `s ≠ 0` and `1-s ≠ 0`),
use `Λ(1-s) = Λ(s)`, `Γℝ(z) = π^(-z/2) Γ(z/2)` and `Γ(z/2+1) = (z/2) Γ(z/2)`.
Both sides become `-2 π^(s/2) π^((1-s)/2) Λ(s) Γ(s/2)⁻¹ Γ((1-s)/2)⁻¹`, using only
`s s⁻¹ = 1` and `(1-s)(1-s)⁻¹ = 1` (the Gamma values may be zero, so we never divide by them).
-/

theorem OMA.solution : type_of% @OMA.S_mo_445428.main := by
  intro s hs0 hs1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have ha : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hb : (1 - s) / 2 ≠ 0 := div_ne_zero h1s two_ne_zero
  simp only [OMA.S_mo_445428.V, OMA.S_mo_445428.Bplus]
  rw [sub_sub_cancel, riemannZeta_def_of_ne_zero h1s, riemannZeta_def_of_ne_zero hs0,
    completedRiemannZeta_one_sub, Complex.Gammaℝ_def, Complex.Gammaℝ_def,
    Complex.Gamma_add_one _ ha, Complex.Gamma_add_one _ hb, neg_div, neg_div,
    Complex.cpow_neg, Complex.cpow_neg]
  generalize Complex.Gamma (s / 2) = A
  generalize Complex.Gamma ((1 - s) / 2) = B
  generalize (Real.pi : ℂ) ^ (s / 2) = p
  generalize (Real.pi : ℂ) ^ ((1 - s) / 2) = q
  generalize completedRiemannZeta s = L
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  linear_combination (-2 * p * q * L * A⁻¹ * B⁻¹) * (mul_inv_cancel₀ hs0) -
    (-2 * p * q * L * A⁻¹ * B⁻¹) * (mul_inv_cancel₀ h1s)
