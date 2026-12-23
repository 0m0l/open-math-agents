import OMAStatements.S_mo_236354
import Mathlib

namespace W269S

open Complex

lemma int_cos_sq (k : ℕ) (hk : 1 ≤ k) :
    ∫ x in (0:ℝ)..Real.pi, Real.cos ((k:ℝ) * x) ^ 2 = Real.pi / 2 := by
  have hk0 : (k:ℝ) ≠ 0 := by have : (1:ℝ) ≤ k := by exact_mod_cast hk
                             linarith
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hk0, integral_cos_sq]
  simp [Real.sin_nat_mul_pi]
  field_simp

lemma int_sin_sq (k : ℕ) (hk : 1 ≤ k) :
    ∫ x in (0:ℝ)..Real.pi, Real.sin ((k:ℝ) * x) ^ 2 = Real.pi / 2 := by
  have hk0 : (k:ℝ) ≠ 0 := by have : (1:ℝ) ≤ k := by exact_mod_cast hk
                             linarith
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hk0, integral_sin_sq]
  simp [Real.sin_nat_mul_pi]
  field_simp

noncomputable def U (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  (p.2 : ℂ) * Complex.exp (((k:ℝ) ^ 2 * p.2 : ℝ) * I) * ((Real.sin ((k:ℝ) * p.1) : ℝ) : ℂ)

noncomputable def F (k : ℕ) (p : ℝ × ℝ) : ℂ :=
  I * Complex.exp (((k:ℝ) ^ 2 * p.2 : ℝ) * I) * ((Real.sin ((k:ℝ) * p.1) : ℝ) : ℂ)

lemma U_smooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (U k) := by
  have hof : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold U; fun_prop

lemma F_smooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (F k) := by
  have hof : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold F; fun_prop

lemma ux_eq (k : ℕ) (x t : ℝ) : OMA.S_mo_236354.ux (U k) x t =
    (t : ℂ) * Complex.exp (((k:ℝ) ^ 2 * t : ℝ) * I) * (((k:ℝ) * Real.cos ((k:ℝ) * x) : ℝ) : ℂ) := by
  unfold OMA.S_mo_236354.ux U
  apply HasDerivAt.deriv
  try dsimp only
  apply HasDerivAt.const_mul
  have := ((Real.hasDerivAt_sin ((k:ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (k:ℝ))).ofReal_comp
  refine this.congr_deriv ?_
  push_cast; ring

lemma uxx_eq (k : ℕ) (x t : ℝ) : OMA.S_mo_236354.uxx (U k) x t =
    (t : ℂ) * Complex.exp (((k:ℝ) ^ 2 * t : ℝ) * I) *
      ((-((k:ℝ) ^ 2 * Real.sin ((k:ℝ) * x)) : ℝ) : ℂ) := by
  unfold OMA.S_mo_236354.uxx
  simp only [ux_eq]
  apply HasDerivAt.deriv
  try dsimp only
  apply HasDerivAt.const_mul
  have := (((Real.hasDerivAt_cos ((k:ℝ) * x)).comp x
    ((hasDerivAt_id x).const_mul (k:ℝ))).const_mul (k:ℝ)).ofReal_comp
  refine this.congr_deriv ?_
  push_cast; ring

lemma ut_eq (k : ℕ) (x t : ℝ) : OMA.S_mo_236354.ut (U k) x t =
    (Complex.exp (((k:ℝ) ^ 2 * t : ℝ) * I) +
      (t : ℂ) * (((k:ℝ) ^ 2 : ℝ) * I * Complex.exp (((k:ℝ) ^ 2 * t : ℝ) * I))) *
      ((Real.sin ((k:ℝ) * x) : ℝ) : ℂ) := by
  unfold OMA.S_mo_236354.ut U
  apply HasDerivAt.deriv
  try dsimp only
  apply HasDerivAt.mul_const
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 := (((hasDerivAt_id t).const_mul ((k:ℝ) ^ 2)).ofReal_comp.mul_const I).cexp
  refine (h1.mul h2).congr_deriv ?_
  simp only [id]; push_cast; ring

lemma eqn (k : ℕ) (x t : ℝ) :
    I * OMA.S_mo_236354.ut (U k) x t - OMA.S_mo_236354.uxx (U k) x t = F k (x, t) := by
  rw [ut_eq, uxx_eq]; unfold F; push_cast
  ring_nf; rw [I_sq]; ring

lemma nux (k : ℕ) (x t : ℝ) :
    ‖OMA.S_mo_236354.ux (U k) x t‖ ^ 2 = t ^ 2 * (k:ℝ) ^ 2 * Real.cos ((k:ℝ) * x) ^ 2 := by
  rw [ux_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  simp only [mul_pow, sq_abs, mul_one]
  ring

lemma nF (k : ℕ) (x t : ℝ) : ‖F k (x, t)‖ ^ 2 = Real.sin ((k:ℝ) * x) ^ 2 := by
  unfold F
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs]
  simp [sq_abs]

lemma hA (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_mo_236354.spaceTimeL2 Real.pi 1 (fun p => OMA.S_mo_236354.ux (U k) p.1 p.2) =
      Real.sqrt ((k:ℝ) ^ 2 * Real.pi / 6) := by
  unfold OMA.S_mo_236354.spaceTimeL2
  congr 1
  simp only [nux]
  simp_rw [intervalIntegral.integral_const_mul, int_cos_sq k hk]
  simp_rw [intervalIntegral.integral_mul_const]
  simp
  ring

lemma hB (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_mo_236354.spaceTimeL2 Real.pi 1 (F k) = Real.sqrt (Real.pi / 2) := by
  unfold OMA.S_mo_236354.spaceTimeL2
  congr 1
  simp only [nF]
  simp_rw [int_sin_sq k hk]
  simp

end W269S

open W269S in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236354.main) := by
  intro h
  obtain ⟨C, hC⟩ := h Real.pi 1 Real.pi_pos one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |C| + 1)
  have hk1 : 1 ≤ k := by
    have : (1:ℝ) < k := by linarith [abs_nonneg C]
    exact_mod_cast this.le
  have := hC (U k) (F k) (U_smooth k) (F_smooth k) (fun x _ t _ => eqn k x t)
    (fun t _ => ⟨by simp [U], by simp [U, Real.sin_nat_mul_pi]⟩) (fun x _ => by simp [U])
  rw [hA k hk1, hB k hk1] at this
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hk2 : (2 * |C| + 1) ^ 2 < (k:ℝ) ^ 2 := by
    have : 0 ≤ 2 * |C| + 1 := by positivity
    nlinarith
  have hC2 : C ^ 2 = |C| ^ 2 := (sq_abs C).symm
  nlinarith [Real.pi_pos, abs_nonneg C]
