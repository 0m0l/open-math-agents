import OMAStatements.S_mo_393297
import Mathlib

-- Credit: @pankajarm

namespace OMA.W5_393297
open OMA.S_mo_393297 MeasureTheory Set

noncomputable def g (s : ℝ) : ℝ := expNegInvGlue s * expNegInvGlue (3 - s)

lemma g_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
  (expNegInvGlue.contDiff).mul ((expNegInvGlue.contDiff).comp (contDiff_const.sub contDiff_id))

lemma g_diff : Differentiable ℝ g := g_cd.differentiable (by simp)

lemma g_cont : Continuous g := g_diff.continuous

lemma g_zero_left {s : ℝ} (h : s ≤ 0) : g s = 0 := by
  simp [g, expNegInvGlue.zero_of_nonpos h]

lemma g_zero_right {s : ℝ} (h : 3 ≤ s) : g s = 0 := by
  simp [g, expNegInvGlue.zero_of_nonpos (show 3 - s ≤ 0 by linarith)]

lemma g_pos {s : ℝ} (h0 : 0 < s) (h3 : s < 3) : 0 < g s :=
  mul_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos (by linarith))

noncomputable def I : ℝ := ∫ t in (0 : ℝ)..3, (g t) ^ 2

lemma sqint (a b : ℝ) : IntervalIntegrable (fun t => (g t) ^ 2) volume a b :=
  (g_cont.pow 2).intervalIntegrable _ _

lemma I_pos : 0 < I :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (sqint 0 3)
    (fun x hx => pow_pos (g_pos hx.1 hx.2) 2) (by norm_num)

lemma zero_part (a b : ℝ) (h : ∀ t ∈ uIcc a b, g t = 0) :
    ∫ t in a..b, (g t) ^ 2 = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht; simp [h t ht]

lemma int04 : ∫ t in (0 : ℝ)..4, (g t) ^ 2 = I := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (sqint 0 3) (sqint 3 4),
    zero_part 3 4, add_zero]; rfl
  intro t ht; rw [uIcc_of_le (by norm_num)] at ht; exact g_zero_right ht.1

lemma intm13 : ∫ t in (0 : ℝ)..4, (g (t - 1)) ^ 2 = I := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => (g t) ^ 2)]
  norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (sqint (-1) 0) (sqint 0 3),
    zero_part (-1) 0, zero_add]; rfl
  intro t ht; rw [uIcc_of_le (by norm_num)] at ht; exact g_zero_left ht.2

theorem sol : ∃ (y v : ℝ → ℝ → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => y p.1 p.2) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => v p.1 p.2) ∧
      (∀ t ∈ Ioo (0 : ℝ) 4, ∀ x ∈ Ioo (0 : ℝ) 1,
        deriv (fun s => y s x) t + deriv (y t) x = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 4, y t 0 = 2 * v t 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, y 0 x = 0) ∧
      ∀ M > 0, (1 / 2 : ℝ) * (timeLInfSpaceL2 v + M * boundaryL2 v) <
        timeLInfSpaceL2 y + M * boundaryL2 y := by
  let y : ℝ → ℝ → ℝ := fun t x => g (t - x)
  let v : ℝ → ℝ → ℝ := fun t x => (1 / 2) * g (t - (1 - x))
  have hsp : spaceL2 v = (1 / 2 : ℝ) • spaceL2 y := by
    funext t
    simp only [spaceL2, Pi.smul_apply, smul_eq_mul, v, y]
    have : ∫ x in (0 : ℝ)..1, ((1 / 2) * g (t - (1 - x))) ^ 2
        = (1 / 4) * ∫ x in (0 : ℝ)..1, (g (t - x)) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      have h2 := intervalIntegral.integral_comp_sub_left
        (a := (0 : ℝ)) (b := 1) (fun x => (1 / 4) * (g (t - x)) ^ 2) 1
      simp only [sub_zero, sub_self] at h2
      rw [← h2]
      congr 1; funext x; ring
    rw [this, Real.sqrt_mul (by norm_num)]
    congr 1
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hA : timeLInfSpaceL2 v = (1 / 2) * timeLInfSpaceL2 y := by
    simp only [timeLInfSpaceL2, hsp, eLpNormEssSup_const_smul, ENNReal.toReal_mul]
    congr 1
    simp
  have hBy : boundaryL2 y = Real.sqrt I := by
    simp only [boundaryL2, y]; rw [intm13]
  have hBv : boundaryL2 v = (1 / 2) * Real.sqrt I := by
    simp only [boundaryL2, v]
    have : ∫ t in (0 : ℝ)..4, ((1 / 2) * g (t - (1 - 1))) ^ 2
        = (1 / 2) ^ 2 * ∫ t in (0 : ℝ)..4, (g t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; simp; ring
    rw [this, int04, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨y, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact g_cd.comp (contDiff_fst.sub contDiff_snd)
  · exact contDiff_const.mul (g_cd.comp (contDiff_fst.sub (contDiff_const.sub contDiff_snd)))
  · intro t _ x _
    have h1 : HasDerivAt (fun s => y s x) (deriv g (t - x)) t :=
      (g_diff (t - x)).hasDerivAt.comp_sub_const t x
    have h2 : HasDerivAt (y t) (-deriv g (t - x)) x :=
      (g_diff (t - x)).hasDerivAt.comp_const_sub t x
    rw [h1.deriv, h2.deriv]; ring
  · intro t _; simp [y, v]
  · intro x hx; show g (0 - x) = 0; exact g_zero_left (by linarith [hx.1])
  · intro M hM
    rw [hA, hBy, hBv]
    have hAy : 0 ≤ timeLInfSpaceL2 y := ENNReal.toReal_nonneg
    have hs : 0 < M * Real.sqrt I := mul_pos hM (Real.sqrt_pos.mpr I_pos)
    nlinarith

end OMA.W5_393297

theorem OMA.solution : type_of% @OMA.S_mo_393297.main := OMA.W5_393297.sol
