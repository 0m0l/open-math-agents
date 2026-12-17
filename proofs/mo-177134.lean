import OMAStatements.S_mo_177134
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w5D
open OMA.S_mo_177134 Filter Topology MeasureTheory Real

theorem p_eq (t : ℝ) : p t = (1 + exp (-t))⁻¹ := rfl

theorem p_pos (t : ℝ) : 0 < p t := by rw [p_eq]; positivity

theorem p_lt_one (t : ℝ) : p t < 1 := by
  rw [p_eq]; apply inv_lt_one_of_one_lt₀; have := exp_pos (-t); linarith

theorem p_le_exp (t : ℝ) : p t ≤ exp t := by
  rw [p_eq]
  have h := exp_pos (-t)
  rw [inv_le_comm₀ (by positivity) (exp_pos t), ← exp_neg]
  linarith

theorem one_sub_p_le (t : ℝ) : 1 - p t ≤ exp (-t) := by
  have h := exp_pos (-t)
  have : 1 - p t = exp (-t) * p t := by
    rw [p_eq]; field_simp; ring
  rw [this]
  have := p_lt_one t
  nlinarith

theorem p_deriv (t : ℝ) : HasDerivAt p (p t * (1 - p t)) t := by
  have h1 : HasDerivAt (fun x => 1 + exp (-x)) (exp (-t) * (-1)) t :=
    ((hasDerivAt_neg t).exp).const_add 1
  have hne : 1 + exp (-t) ≠ 0 := by positivity
  have h2 := h1.inv hne
  have e : p t * (1 - p t) = -(exp (-t) * (-1)) / (1 + exp (-t)) ^ 2 := by
    rw [p_eq]; field_simp; ring
  rw [e]
  exact h2

theorem p_cont : Continuous p := continuous_iff_continuousAt.2 fun t => (p_deriv t).continuousAt

theorem bracket_eq (q z : ℝ) : bracket q z = z ^ 2 * (z - q) := by unfold bracket; ring

theorem exp_abs_bound (u : ℝ) : exp (-|u|) ≤ 2 * (1 + u ^ 2)⁻¹ := by
  have h := quadratic_le_exp_of_nonneg (abs_nonneg u)
  have h2 : |u| ^ 2 = u ^ 2 := sq_abs u
  have h3 : 1 + u ^ 2 ≤ 2 * exp |u| := by nlinarith [abs_nonneg u]
  rw [exp_neg]
  have hp : 0 < exp |u| := exp_pos _
  have hq : 0 < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp hq]
  linarith

theorem bnd1 (s u : ℝ) : |p u ^ 2 * (p u - p (u - s))| ≤ (exp s + 1) * exp (-|u|) := by
  have z0 := p_pos u
  have z1 := p_lt_one u
  have q0 := p_pos (u - s)
  have q1 := p_lt_one (u - s)
  have es := exp_pos s
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  rcases le_total u 0 with hu | hu
  · rw [abs_of_nonpos hu, neg_neg]
    have a1 : |p u - p (u - s)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have a2 : p u ^ 2 * |p u - p (u - s)| ≤ p u ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) a1
    have a3 := p_le_exp u
    have a4 : 0 < exp u := exp_pos u
    nlinarith
  · rw [abs_of_nonneg hu]
    have b1 := one_sub_p_le u
    have b2 := one_sub_p_le (u - s)
    have b3 : exp (-(u - s)) = exp s * exp (-u) := by rw [← exp_add]; ring_nf
    have a1 : |p u - p (u - s)| ≤ (1 - p (u - s)) + (1 - p u) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have a2 : p u ^ 2 * |p u - p (u - s)| ≤ |p u - p (u - s)| :=
      mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)
    nlinarith

theorem bnd2 (s u : ℝ) (hs : s < 1) :
    |p u ^ 2 * (p (u - s) * (1 - p (u - s)))| ≤ (exp 1 + 1) * exp (-|u|) := by
  have z0 := p_pos u
  have z1 := p_lt_one u
  have q0 := p_pos (u - s)
  have q1 := p_lt_one (u - s)
  have e1 := exp_pos 1
  have hnn : 0 ≤ p u ^ 2 * (p (u - s) * (1 - p (u - s))) := by
    apply mul_nonneg (sq_nonneg _); apply mul_nonneg q0.le; linarith
  rw [abs_of_nonneg hnn]
  have c1 : p (u - s) * (1 - p (u - s)) ≤ 1 - p (u - s) := by nlinarith
  have c2 : p u ^ 2 ≤ p u := by nlinarith
  rcases le_total u 0 with hu | hu
  · rw [abs_of_nonpos hu, neg_neg]
    have a3 := p_le_exp u
    have a4 : 0 < exp u := exp_pos u
    have : p u ^ 2 * (p (u - s) * (1 - p (u - s))) ≤ p u ^ 2 := by
      apply mul_le_of_le_one_right (sq_nonneg _); nlinarith
    nlinarith
  · rw [abs_of_nonneg hu]
    have b2 := one_sub_p_le (u - s)
    have b3 : exp (-(u - s)) = exp s * exp (-u) := by rw [← exp_add]; ring_nf
    have b4 : exp s ≤ exp 1 := exp_le_exp.mpr hs.le
    have b5 := exp_pos (-u)
    have : p u ^ 2 * (p (u - s) * (1 - p (u - s))) ≤ 1 - p (u - s) := by
      calc _ ≤ 1 * (p (u - s) * (1 - p (u - s))) := by
            apply mul_le_mul_of_nonneg_right (by nlinarith); nlinarith
        _ ≤ _ := by linarith
    nlinarith

/-- integrand -/
noncomputable def F (s u : ℝ) : ℝ := bracket (p (u - s)) (p u)

noncomputable def G (u : ℝ) : ℝ := 2 * (1 + u ^ 2)⁻¹

theorem G_int : Integrable G := integrable_inv_one_add_sq.const_mul 2

theorem F_cont (s : ℝ) : Continuous (F s) := by
  have := p_cont
  unfold F bracket
  fun_prop

theorem F_int (s : ℝ) : Integrable (F s) := by
  refine Integrable.mono' (G_int.const_mul (exp s + 1)) (F_cont s).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, F, bracket_eq]
  have := bnd1 s u
  have := exp_abs_bound u
  have : 0 ≤ exp s + 1 := by positivity
  change _ ≤ (exp s + 1) * (2 * (1 + u ^ 2)⁻¹)
  nlinarith

noncomputable def F' (s u : ℝ) : ℝ := p u ^ 2 * (p (u - s) * (1 - p (u - s)))

theorem F_diff (s u : ℝ) : HasDerivAt (fun x => F x u) (F' s u) s := by
  have h1 : HasDerivAt (fun x => p (u - x)) (p (u - s) * (1 - p (u - s)) * (-1)) s :=
    (p_deriv (u - s)).comp s ((hasDerivAt_id s).const_sub u)
  have h2 := (h1.const_sub (p u)).const_mul (p u ^ 2)
  have e : (fun x => F x u) = fun x => p u ^ 2 * (p u - p (u - x)) := by
    funext x; rw [F, bracket_eq]
  rw [e]
  refine h2.congr_deriv ?_
  simp only [F']; ring

theorem F'_cont (s : ℝ) : Continuous (F' s) := by
  have := p_cont
  unfold F'
  fun_prop

theorem M_deriv : HasDerivAt (fun s => ∫ u, F s u) (1 / 3) 0 := by
  have hs : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F)
    (bound := fun u => (exp 1 + 1) * G u) hs
    (Eventually.of_forall fun x => (F_cont x).aestronglyMeasurable) (F_int 0)
    (F' := F') (F'_cont 0).aestronglyMeasurable
    (ae_of_all _ fun u x hx => by
      rw [Real.norm_eq_abs, F']
      have := bnd2 x u hx.2
      have := exp_abs_bound u
      have : 0 ≤ exp 1 + 1 := by positivity
      change _ ≤ (exp 1 + 1) * (2 * (1 + u ^ 2)⁻¹)
      nlinarith)
    (G_int.const_mul _) (ae_of_all _ fun u x _ => F_diff x u)
  obtain ⟨hint, hd⟩ := key
  have hval : ∫ u, F' 0 u = 1 / 3 := by
    have hderiv : ∀ x, HasDerivAt (fun u => p u ^ 3 / 3) (F' 0 x) x := by
      intro x
      have := ((p_deriv x).pow 3).div_const 3
      refine this.congr_deriv ?_
      simp only [F', sub_zero]; push_cast; ring
    have htop : Tendsto p atTop (𝓝 1) := by
      have h := (tendsto_exp_neg_atTop_nhds_zero.const_add 1).inv₀ (by norm_num)
      rw [add_zero, inv_one] at h
      exact h
    have hbot : Tendsto p atBot (𝓝 0) := by
      have h1 : Tendsto (fun x => exp (-x)) atBot atTop :=
        tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
      have h2 : Tendsto (fun x => 1 + exp (-x)) atBot atTop :=
        tendsto_atTop_add_const_left _ 1 h1
      exact tendsto_inv_atTop_zero.comp h2
    have r := integral_of_hasDerivAt_of_tendsto hderiv hint
      (by simpa using (hbot.pow 3).div_const 3) (by simpa using (htop.pow 3).div_const 3)
    rw [r]; norm_num
  rw [hval] at hd
  exact hd

theorem window (s : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in (-R-s)..(R-s), shifted s t) atTop (𝓝 (∫ u, F s u)) := by
  have e : ∀ R : ℝ, ∫ t in (-R-s)..(R-s), shifted s t = ∫ u in (-R)..R, F s u := by
    intro R
    have e1 : (fun t => shifted s t) = fun t => F s (t + s) := by
      funext t; simp only [shifted, F, add_sub_cancel_right]
    rw [e1, intervalIntegral.integral_comp_add_right (fun u => F s u), sub_add_cancel,
      sub_add_cancel]
  simp_rw [e]
  exact intervalIntegral_tendsto_integral (F_int s) tendsto_neg_atTop_atBot tendsto_id

theorem part_ham (e q z : ℝ) : ham e q z = 0 ↔ z = q ∨ z = 0 ∨ z = 1 + e := by
  unfold ham
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; linarith
      · right; left; exact h
    · right; right; linarith
  · rintro (h | h | h) <;> subst h <;> ring

theorem sol : type_of% @OMA.S_mo_177134.main := by
  refine ⟨?_, p_deriv, part_ham, ?_, ?_, ?_, ⟨fun s => ∫ u, F s u, ?_, M_deriv, window⟩⟩
  · intro a b hab
    rw [p_eq, p_eq]
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    have := exp_lt_exp.mpr (neg_lt_neg hab)
    linarith
  · intro e z hz
    apply strictMono_of_hasDerivAt_pos (fun x => (hz x).2.2)
    intro x
    have := (hz x).1
    have := (hz x).2.1
    apply mul_pos <;> linarith
  · intro e q z
    constructor
    · have h := (((hasDerivAt_id q).const_sub z).mul_const z).mul_const (1 + e - z)
      exact h.congr_deriv (by ring)
    · have h := (((hasDerivAt_id z).sub_const q).mul (hasDerivAt_id z)).mul
        ((hasDerivAt_id z).const_sub (1 + e))
      exact h.congr_deriv (by simp only [Pi.mul_apply, id]; ring)
  · intro t; simp only [shifted, add_zero, bracket_eq]; ring
  · simp only [F, sub_zero, bracket_eq, sub_self, mul_zero, integral_zero]

end OMA.X210w5D

theorem OMA.solution : type_of% @OMA.S_mo_177134.main := OMA.X210w5D.sol
