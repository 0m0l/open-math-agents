import OMAStatements.S_mo_478904

open Complex ModularForm ModularGroup UpperHalfPlane
open scoped MatrixGroups

namespace OMA.S_mo_478904

private def fixingMatrix : SL(2, ℤ) :=
  ⟨!![1, -1; 2, -1], by norm_num [Matrix.det_fin_two]⟩

private lemma E₆_eq_zero_of_fixed_point (z : ℍ) (g : SL(2, ℤ))
    (hfix : g • z = z) (hdenom : denom (g : GL (Fin 2) ℝ) z = Complex.I) :
    E₆ z = 0 := by
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn'' E₆ hg z
  change E₆ (g • z) = denom (g : GL (Fin 2) ℝ) z ^ (6 : ℤ) * E₆ z at h
  have hweight : Complex.I ^ (6 : ℤ) = -1 := by
    rw [zpow_ofNat, show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [hfix, hdenom, hweight, neg_one_mul] at h
  linear_combination h / 2

private lemma E₆_tau : E₆ tau = 0 := by
  have hdenom : denom (fixingMatrix : GL (Fin 2) ℝ) tau = Complex.I := by
    change ((((2 : ℤ) : ℝ) : ℂ) * ((1 + Complex.I) / 2) + (((-1 : ℤ) : ℝ) : ℂ)) =
      Complex.I
    push_cast
    ring
  refine E₆_eq_zero_of_fixed_point tau fixingMatrix ?_ hdenom
  apply UpperHalfPlane.ext
  rw [sl_moeb, coe_smul_of_det_pos (by simp), hdenom]
  change (((((1 : ℤ) : ℝ) : ℂ) * ((1 + Complex.I) / 2) + (((-1 : ℤ) : ℝ) : ℂ))) /
    Complex.I = (1 + Complex.I) / 2
  push_cast
  rw [div_eq_iff Complex.I_ne_zero]
  linear_combination -Complex.I_sq / 2

private lemma j₁A_eq_of_E₆_eq_zero (z : ℍ) (hzero : E₆ z = 0) : j₁A z = 1728 := by
  have h := discriminant_eq_E₄_cube_sub_E₆_sq z
  rw [hzero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  rw [j₁A, div_pow, ← pow_mul, show 8 * 3 = (24 : ℕ) by decide]
  change E₄ z ^ 3 / discriminant z = 1728
  rw [div_eq_iff (discriminant_ne_zero z)]
  linear_combination -1728 * h

private lemma alpha₁_eq_half {z : ℍ} (hj : j₁A z = 1728) : alpha₁ z = 1 / 2 := by
  unfold alpha₁
  rw [hj, div_self (by norm_num : (1728 : ℂ) ≠ 0), sub_self,
    Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0), sub_zero]

private lemma F_half_nonzero : F (1 / 2) ≠ 0 := by
  let p := ordinaryHypergeometricSeries ℂ (1 / 6 : ℝ) (5 / 6 : ℝ) (1 : ℝ)
  have hradius : p.radius = 1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    constructor
    · linarith
    constructor <;> linarith
  let t (n : ℕ) : ℝ :=
    ordinaryHypergeometricCoefficient (1 / 6 : ℝ) (5 / 6 : ℝ) (1 : ℝ) n * (1 / 2) ^ n
  have hterm (n : ℕ) : p n (fun _ => (1 / 2 : ℂ)) = (t n : ℂ) := by
    rw [ordinaryHypergeometricSeries_apply_eq, Complex.real_smul]
    change _ = ((ordinaryHypergeometricCoefficient (1 / 6 : ℝ) (5 / 6 : ℝ) (1 : ℝ) n *
      (1 / 2 : ℝ) ^ n : ℝ) : ℂ)
    push_cast
    rfl
  have hconv : (1 / 2 : ℂ) ∈ Metric.eball 0 p.radius := by
    rw [hradius, ← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
    norm_num
  have hs := p.summable hconv
  simp_rw [hterm] at hs
  have hsreal : Summable t := Complex.summable_ofReal.mp hs
  have hpositive (n : ℕ) : 0 < t n := by
    have ha := ascPochhammer_pos n (1 / 6 : ℝ) (by norm_num)
    have hb := ascPochhammer_pos n (5 / 6 : ℝ) (by norm_num)
    have hc := ascPochhammer_pos n (1 : ℝ) (by norm_num)
    have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    dsimp [t, ordinaryHypergeometricCoefficient]
    positivity
  have hsum : F (1 / 2) = ((∑' n, t n : ℝ) : ℂ) := by
    change (∑' n, p n (fun _ => (1 / 2 : ℂ))) = _
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [hsum]
  exact Complex.ofReal_ne_zero.mpr (hsreal.tsum_pos (fun n => (hpositive n).le) 0 (hpositive 0)).ne'

private lemma squared_ratio_of_j₁A_eq (z : ℍ) (hj : j₁A z = 1728) :
    (F (1 - alpha₁ z) / F (alpha₁ z)) ^ 2 = 1 := by
  rw [alpha₁_eq_half hj, show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num,
    div_self F_half_nonzero, one_pow]

end OMA.S_mo_478904

open OMA.S_mo_478904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478904.main) := by
  intro h
  change (F (1 - alpha₁ tau) / F (alpha₁ tau)) ^ 2 = -((tau : ℂ) ^ 2) at h
  rw [squared_ratio_of_j₁A_eq tau (j₁A_eq_of_E₆_eq_zero tau E₆_tau)] at h
  have hrhs : -((tau : ℂ) ^ 2) = -Complex.I / 2 := by
    change -(((1 + Complex.I) / 2 : ℂ) ^ 2) = -Complex.I / 2
    linear_combination -Complex.I_sq / 4
  rw [hrhs] at h
  have him := congrArg Complex.im h
  norm_num [Complex.div_im, Complex.normSq_apply] at him
