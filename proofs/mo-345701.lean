import OMAStatements.S_mo_345701
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_345701

private lemma norm_sq_identity (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    intro w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq, hsq, hsq, hsq]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - star a * z ≠ 0 := by
  intro h
  have h1 : star a * z = 1 := sub_eq_zero.mp h |>.symm
  have hnorm : ‖star a * z‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, norm_star] at hnorm
  have hlt : ‖a‖ * ‖z‖ < 1 := by
    nlinarith [norm_nonneg a, norm_nonneg z]
  linarith

private lemma mobius_lt_one {a z : ℂ} (θ : ℝ) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖mobius a θ z‖ < 1 := by
  unfold mobius
  have hden : 1 - star a * z ≠ 0 := denom_ne_zero ha (le_of_lt hz)
  have hden_pos : 0 < ‖1 - star a * z‖ := norm_pos_iff.mpr hden
  rw [norm_div, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, div_lt_one hden_pos]
  have hid := norm_sq_identity a z
  have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hprod : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := mul_pos (by linarith) (by linarith)
  have hsq_lt : ‖z - a‖ ^ 2 < ‖1 - star a * z‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (z - a)]

private lemma mobius_eq_one {a z : ℂ} (θ : ℝ) (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖mobius a θ z‖ = 1 := by
  unfold mobius
  have hden : 1 - star a * z ≠ 0 := denom_ne_zero ha (le_of_eq hz)
  have hden_pos : 0 < ‖1 - star a * z‖ := norm_pos_iff.mpr hden
  rw [norm_div, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, div_eq_one_iff_eq (ne_of_gt hden_pos)]
  have hid := norm_sq_identity a z
  rw [hz] at hid
  have hsq_eq : ‖z - a‖ ^ 2 = ‖1 - star a * z‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

private lemma exp_neg_I_mul (θ : ℝ) :
    Complex.exp (Complex.I * (-θ : ℝ)) = (Complex.exp (Complex.I * θ))⁻¹ := by
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

private lemma star_exp_I_mul (θ : ℝ) :
    star (Complex.exp (Complex.I * θ)) = (Complex.exp (Complex.I * θ))⁻¹ := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_neg]
  congr 1
  ring

private lemma mobius_left_inv {a z : ℂ} (θ : ℝ) (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    mobius (-Complex.exp (Complex.I * θ) * a) (-θ) (mobius a θ z) = z := by
  set u := Complex.exp (Complex.I * θ)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = u⁻¹ := exp_neg_I_mul θ
  have hstaru : star u = u⁻¹ := star_exp_I_mul θ
  have ha' : ‖-u * a‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact ha
  have hden1 : 1 - star a * z ≠ 0 := denom_ne_zero ha hz
  have hmz : ‖mobius a θ z‖ ≤ 1 := by
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact le_of_lt (mobius_lt_one θ ha hlt)
    · exact le_of_eq (mobius_eq_one θ ha heq)
  have hden2 : 1 - star (-u * a) * mobius a θ z ≠ 0 := denom_ne_zero ha' hmz
  unfold mobius at hden2 ⊢
  rw [hinv]
  have hstar_ua : star (-u * a) = -u⁻¹ * star a := by
    rw [star_mul, star_neg, hstaru]
    ring
  rw [hstar_ua] at hden2 ⊢
  change u⁻¹ * (u * (z - a) / (1 - star a * z) - -u * a) /
    (1 - -u⁻¹ * star a * (u * (z - a) / (1 - star a * z))) = z
  have hden2' : 1 - -u⁻¹ * star a * (u * (z - a) / (1 - star a * z)) ≠ 0 := hden2
  have hden1' : 1 - z * star a ≠ 0 := by rwa [mul_comm]
  rw [div_eq_iff hden2']
  field_simp [hu, hden1, hden1']
  ring

private lemma mobius_right_inv {a w : ℂ} (θ : ℝ) (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    mobius a θ (mobius (-Complex.exp (Complex.I * θ) * a) (-θ) w) = w := by
  set u := Complex.exp (Complex.I * θ)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have ha' : ‖-u * a‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact ha
  have h1 := mobius_left_inv (a := -u * a) (z := w) (-θ) ha' hw
  have hparam : -Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * (-u * a) = a := by
    rw [exp_neg_I_mul θ]
    change -u⁻¹ * (-u * a) = a
    field_simp [hu]
  rw [hparam, neg_neg] at h1
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_345701.main := by
  refine ⟨norm_sq_identity, ?_⟩
  intro a θ ha
  set u := Complex.exp (Complex.I * θ)
  have ha' : ‖-u * a‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact ha
  constructor
  · refine ⟨fun z hz => mobius_lt_one θ ha hz, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ h
      have h1 := mobius_left_inv θ ha (le_of_lt hz₁)
      have h2 := mobius_left_inv θ ha (le_of_lt hz₂)
      rw [← h1, ← h2, h]
    · intro w hw
      refine ⟨mobius (-u * a) (-θ) w, mobius_lt_one (-θ) ha' hw, ?_⟩
      exact mobius_right_inv θ ha (le_of_lt hw)
  · refine ⟨fun z hz => mobius_eq_one θ ha hz, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ h
      have h1 := mobius_left_inv θ ha (le_of_eq hz₁)
      have h2 := mobius_left_inv θ ha (le_of_eq hz₂)
      rw [← h1, ← h2, h]
    · intro w hw
      refine ⟨mobius (-u * a) (-θ) w, mobius_eq_one (-θ) ha' hw, ?_⟩
      exact mobius_right_inv θ ha (le_of_eq hw)
