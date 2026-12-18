import OMAStatements.S_mo_283079

open OMA.S_mo_283079 Real MeasureTheory Set Filter
open scoped Topology

namespace OMA.P_mo_283079

lemma E_le (t : ℝ) (e : ℤ) : E t ≤ (t - 2 * π * e)^2 := by
  unfold E
  exact ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩ e

lemma E_nonneg (t : ℝ) : 0 ≤ E t := le_ciInf (fun i => sq_nonneg _)

lemma E_cont : Continuous E := by
  let s : Set ℝ := range (fun e : ℤ => 2 * π * (e : ℝ))
  have hs : s.Nonempty := ⟨_, 0, rfl⟩
  have he : ∀ t, E t = (Metric.infDist t s)^2 := by
    intro t
    apply le_antisymm
    · have h : ∀ y ∈ s, √(E t) ≤ dist t y := by
        rintro y ⟨i, rfl⟩
        rw [Real.dist_eq]
        have h₁ := E_le t i
        have h₂ := Real.sq_sqrt (E_nonneg t)
        have H : (√(E t))^2 ≤ (t - 2 * π * (i : ℝ))^2 := by rwa [h₂]
        simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using (sq_le_sq.mp H)
      have H := (Metric.le_infDist hs).2 h
      nlinarith [Real.sq_sqrt (E_nonneg t), Real.sqrt_nonneg (E t),
        Metric.infDist_nonneg (x := t) (s := s)]
    · apply le_ciInf
      intro i
      have H := Metric.infDist_le_dist_of_mem (x := t) (s := s) (y := 2 * π * (i : ℝ)) ⟨i, rfl⟩
      rw [Real.dist_eq] at H
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (Metric.infDist_nonneg (x := t) (s := s))] using H)
  rw [show E = fun t => (Metric.infDist t s)^2 from funext he]
  exact (Metric.continuous_infDist_pt (s := s)).pow 2

lemma E_period (t : ℝ) : E (t + 2 * π) = E t := by
  apply le_antisymm
  · apply le_ciInf
    intro i
    calc
      E (t + 2 * π) ≤ (t + 2 * π - 2 * π * ((i + 1 : ℤ) : ℝ))^2 := E_le _ _
      _ = _ := by push_cast; ring
  · apply le_ciInf
    intro i
    calc
      E t ≤ (t - 2 * π * ((i - 1 : ℤ) : ℝ))^2 := E_le _ _
      _ = _ := by push_cast; ring

lemma E_center (t : ℝ) (ht : |t| ≤ π) : E t = t^2 := by
  apply le_antisymm
  · simpa using E_le t 0
  · apply le_ciInf
    intro e
    rcases abs_le.mp ht with ⟨hl, hu⟩
    by_cases hz : e = 0
    · simp [hz]
    · apply sq_le_sq.mpr
      rcases (show e ≤ -1 ∨ 1 ≤ e by omega) with h | h
      · have h' : (e : ℝ) ≤ -1 := by exact_mod_cast h
        have H := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * π by positivity)
        exact ht.trans (by linarith [le_abs_self (t - 2 * π * (e : ℝ))])
      · have h' : (1 : ℝ) ≤ e := by exact_mod_cast h
        have H := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * π by positivity)
        exact ht.trans (by linarith [neg_le_abs (t - 2 * π * (e : ℝ))])

lemma instant (N : ℕ) (hN : 2 ≤ N) (μ g : ℝ) (hμ : 0 < μ) :
    IntegrableOn (density N μ g) (Ioc 0 1) ∧
    ¬ IntegrableOn (density N μ g) (Ioi 1) ∧
    ∫ ρ in Ioc 0 (1 / Lam N μ g), density N μ g ρ = Lam N μ g ^ 4 / (b1 N - 4) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : 5 < b1 N := by unfold b1; linarith
  let L := Lam N μ g
  have hL : 0 < L := by unfold L Lam; positivity
  have HE : (-(8 * π^2) / (b1 N * g^2)) * b1 N = -(8 * π^2) / g^2 := by
    by_cases hg : g = 0
    · simp [hg]
    · field_simp [ne_of_gt (show 0 < b1 N by linarith)]
  have hD : ∀ x : ℝ, 0 < x → density N μ g x = L ^ b1 N * x ^ (b1 N - 5) := by
    intro x hx
    unfold density L Lam
    rw [Real.mul_rpow hμ.le hx.le, Real.mul_rpow hμ.le (Real.exp_pos _).le,
      ← Real.exp_mul, HE, Real.rpow_sub hx, Real.rpow_ofNat]
    ring
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (b1 N - 5)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have H : IntegrableOn (fun x : ℝ => L ^ b1 N * x ^ (b1 N - 5)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).const_mul (L ^ b1 N)
    exact H.congr_fun (fun x hx => (hD x hx.1).symm) measurableSet_Ioc
  · intro h
    have h' := h.congr_fun (fun x hx => hD x (zero_lt_one.trans hx)) measurableSet_Ioi
    have h'' := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hL _).ne')
      (fun x : ℝ => x ^ (b1 N - 5))).mp h'
    have := (integrableOn_Ioi_rpow_iff zero_lt_one).mp h''
    linarith
  · change (∫ x in Ioc 0 (1 / L), density N μ g x) = _
    rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx => hD x hx.1), integral_const_mul,
      ← intervalIntegral.integral_of_le (show 0 ≤ 1 / L by positivity),
      integral_rpow (Or.inl (show -1 < b1 N - 5 by linarith))]
    rw [show b1 N - 5 + 1 = b1 N - 4 by ring, Real.zero_rpow (by linarith), sub_zero,
      Real.div_rpow zero_le_one hL.le, Real.one_rpow,
      ← mul_div_assoc, ← mul_div_assoc, mul_one, ← Real.rpow_sub hL]
    rw [show b1 N - (b1 N - 4) = 4 by ring, Real.rpow_ofNat]

end OMA.P_mo_283079
open OMA.P_mo_283079

theorem OMA.solution : type_of% @OMA.S_mo_283079.main := by
  refine ⟨instant, E_cont, E_period, E_center, ?_, ?_, ?_, ?_⟩
  · apply (hasDerivAt_pow 2 (0 : ℝ)).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -π < 0 by linarith [Real.pi_pos]) Real.pi_pos] with x hx
    exact E_center x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
  · intro h
    have hl : HasDerivWithinAt E (2 * π) (Icc 0 π) π := by
      have hp : HasDerivAt (fun x : ℝ => x^2) (2 * π) π := by
        simpa using hasDerivAt_pow 2 π
      apply hp.hasDerivWithinAt.congr_of_mem
      · intro x hx
        exact E_center x (abs_le.mpr ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
      · exact ⟨Real.pi_pos.le, le_rfl⟩
    have hr : HasDerivWithinAt E (-2 * π) (Icc π (2 * π)) π := by
      have hp : HasDerivAt (fun x : ℝ => (x - 2 * π)^2) (-2 * π) π := by
        have hd : HasDerivAt (fun x : ℝ => x - 2 * π) 1 π :=
          (hasDerivAt_id π).sub_const _
        have H : (2 : ℝ) * (π - 2 * π) ^ (2 - 1 : ℕ) * 1 = -2 * π := by norm_num; ring
        rw [← H]
        exact hd.fun_pow 2
      apply hp.hasDerivWithinAt.congr_of_mem
      · intro x hx
        have H := E_period (x - 2 * π)
        rw [sub_add_cancel] at H
        rw [H, E_center _ (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩)]
      · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have h₁ := hl.derivWithin ((uniqueDiffOn_Icc Real.pi_pos) π (by simp [Real.pi_pos.le]))
    have h₂ := hr.derivWithin ((uniqueDiffOn_Icc (show π < 2 * π by linarith [Real.pi_pos])) π (by simp; linarith [Real.pi_pos]))
    rw [h.derivWithin ((uniqueDiffOn_Icc Real.pi_pos) π (by simp [Real.pi_pos.le]))] at h₁
    rw [h.derivWithin ((uniqueDiffOn_Icc (show π < 2 * π by linarith [Real.pi_pos])) π (by simp; linarith [Real.pi_pos]))] at h₂
    linarith [Real.pi_pos]
  · intro t ht e
    rw [E_center t ht.le, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · have H : (e : ℝ) = 0 := by nlinarith [Real.pi_pos]
        exact_mod_cast H
      · rcases abs_lt.mp ht with ⟨hl, hu⟩
        have H : π * (e : ℝ) = t := by linarith
        have h' : (-1 : ℝ) < e ∧ (e : ℝ) < 1 := by constructor <;> nlinarith [mul_pos Real.pi_pos (show 0 < π by positivity)]
        have h'' : -1 < e ∧ e < 1 := by exact_mod_cast h'
        omega
    · rintro rfl; simp
  · intro e
    rw [E_center π (by rw [abs_of_pos Real.pi_pos]), sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left
        have H : (e : ℝ) = 0 := by nlinarith [Real.pi_pos]
        exact_mod_cast H
      · right
        have H : (e : ℝ) = 1 := by nlinarith [Real.pi_pos]
        exact_mod_cast H
    · rintro (rfl | rfl)
      · simp
      · right; push_cast; ring
