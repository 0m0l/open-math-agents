import OMAStatements.S_mo_327572
import Mathlib

namespace H327572

open Nat Filter Topology

noncomputable def a (n : ℕ) : ℂ := (Ring.choose (-1 / 2 : ℂ) n) ^ 2

theorem choose_rec (r : ℂ) (n : ℕ) :
    Ring.choose r (n + 1) * ((n : ℂ) + 1) = Ring.choose r n * (r - n) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X]
  simp only [smul_eq_mul, Polynomial.smeval_natCast, npow_one, npow_zero]
  rw [Nat.factorial_succ]
  push_cast
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  simp

theorem a_rec (n : ℕ) : 4 * ((n : ℂ) + 1) ^ 2 * a (n + 1) = (2 * n + 1) ^ 2 * a n := by
  unfold a
  have h := choose_rec (-1 / 2 : ℂ) n
  have : (Ring.choose (-1 / 2 : ℂ) (n + 1) * ((n : ℂ) + 1)) ^ 2 =
      (Ring.choose (-1 / 2 : ℂ) n * (-1 / 2 - n)) ^ 2 := by rw [h]
  linear_combination 4 * this

theorem norm_choose_le (n : ℕ) : ‖Ring.choose (-1 / 2 : ℂ) n‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := choose_rec (-1 / 2 : ℂ) n
    have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e : Ring.choose (-1 / 2 : ℂ) (n + 1) =
        Ring.choose (-1 / 2 : ℂ) n * (-1 / 2 - n) / ((n : ℂ) + 1) := by
      rw [← h]; field_simp
    rw [e, norm_div, norm_mul]
    have hn1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hn2 : ‖(-1 / 2 - (n : ℂ))‖ = (n : ℝ) + 1 / 2 := by
      have : (-1 / 2 - (n : ℂ)) = ((-(n + 1 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    rw [hn1, hn2, div_le_one (by positivity)]
    have : ‖Ring.choose (-1 / 2 : ℂ) n‖ * ((n : ℝ) + 1 / 2) ≤ 1 * ((n : ℝ) + 1 / 2) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    linarith

theorem norm_a_le (n : ℕ) : ‖a n‖ ≤ 1 := by
  unfold a
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_choose_le n)

noncomputable def ps : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a

theorem omega_eq : OMA.S_mo_327572.Omega1 = ps.sum := by
  funext z
  unfold OMA.S_mo_327572.Omega1 FormalMultilinearSeries.sum ps
  congr 1
  funext n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rfl

theorem radius_pos : 0 < ps.radius := by
  have h : ((1 / 2 : NNReal) : ENNReal) ≤ ps.radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ 1
    intro n
    unfold ps
    rw [FormalMultilinearSeries.ofScalars_norm]
    have h1 := norm_a_le n
    have h2 : ((1 / 2 : NNReal) : ℝ) ^ n ≤ 1 := by
      apply pow_le_one₀ (by positivity); norm_num
    have h3 : (0:ℝ) ≤ ((1 / 2 : NNReal) : ℝ) ^ n := by positivity
    nlinarith [norm_nonneg (a n)]
  refine lt_of_lt_of_le ?_ h
  norm_num

theorem hasFPS : HasFPowerSeriesOnBall OMA.S_mo_327572.Omega1 ps 0 ps.radius := by
  rw [omega_eq]; exact ps.hasFPowerSeriesOnBall radius_pos

theorem iter_omega (k : ℕ) : iteratedDeriv k OMA.S_mo_327572.Omega1 0 = k ! * a k := by
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hasFPS.factorial_smul (1 : ℂ) k]
  unfold ps
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]

theorem analytic_omega : AnalyticAt ℂ OMA.S_mo_327572.Omega1 0 := hasFPS.analyticAt

noncomputable def Eop (F : ℂ → ℂ) : ℂ → ℂ := fun z =>
  4 * z * (1 - z) * deriv (deriv F) z + 4 * (1 - 2 * z) * deriv F z - F z

theorem iter_zmul (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    iteratedDeriv k (fun z => z * g z) 0 = k * iteratedDeriv (k - 1) g 0 := by
  have hid : ContDiffAt ℂ k (fun z : ℂ => z) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul hid hg.contDiffAt]
  simp only [iteratedDeriv_fun_id_zero]
  rcases k with _ | k
  · simp
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h

theorem iter_E (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (k : ℕ) :
    iteratedDeriv k (Eop F) 0 =
      4 * ((k : ℂ) + 1) * iteratedDeriv (k + 1) F 0 - (2 * k + 1) ^ 2 * iteratedDeriv k F 0 := by
  have h1 := hF.deriv
  have h2 := h1.deriv
  have hz2 : AnalyticAt ℂ (fun z => z * deriv (deriv F) z) 0 := analyticAt_id.mul h2
  have hzz2 : AnalyticAt ℂ (fun z => z * (z * deriv (deriv F) z)) 0 := analyticAt_id.mul hz2
  have hz1 : AnalyticAt ℂ (fun z => z * deriv F z) 0 := analyticAt_id.mul h1
  have e : Eop F = fun z => ((4 * (z * deriv (deriv F) z) - 4 * (z * (z * deriv (deriv F) z))) +
      (4 * deriv F z - 8 * (z * deriv F z))) - F z := by
    funext z; unfold Eop; ring
  rw [e]
  have A1 : AnalyticAt ℂ (fun z => 4 * (z * deriv (deriv F) z)) 0 := analyticAt_const.mul hz2
  have A2 : AnalyticAt ℂ (fun z => 4 * (z * (z * deriv (deriv F) z))) 0 :=
    analyticAt_const.mul hzz2
  have A3 : AnalyticAt ℂ (fun z => 4 * deriv F z) 0 := analyticAt_const.mul h1
  have A4 : AnalyticAt ℂ (fun z => 8 * (z * deriv F z)) 0 := analyticAt_const.mul hz1
  have B1 : AnalyticAt ℂ
      (fun z => 4 * (z * deriv (deriv F) z) - 4 * (z * (z * deriv (deriv F) z))) 0 := A1.sub A2
  have B2 : AnalyticAt ℂ (fun z => 4 * deriv F z - 8 * (z * deriv F z)) 0 := A3.sub A4
  have B3 : AnalyticAt ℂ (fun z => (4 * (z * deriv (deriv F) z) - 4 * (z * (z * deriv (deriv F) z)))
      + (4 * deriv F z - 8 * (z * deriv F z))) 0 := B1.add B2
  rw [iteratedDeriv_fun_sub B3.contDiffAt hF.contDiffAt,
    iteratedDeriv_fun_add B1.contDiffAt B2.contDiffAt,
    iteratedDeriv_fun_sub A1.contDiffAt A2.contDiffAt,
    iteratedDeriv_fun_sub A3.contDiffAt A4.contDiffAt,
    iteratedDeriv_const_mul _ hz2.contDiffAt, iteratedDeriv_const_mul _ hzz2.contDiffAt,
    iteratedDeriv_const_mul _ h1.contDiffAt, iteratedDeriv_const_mul _ hz1.contDiffAt,
    iter_zmul _ h2, iter_zmul _ hz2, iter_zmul _ h1]
  rcases k with _ | _ | k
  · simp [iteratedDeriv_succ']
  · simp only [iter_zmul _ h2, iteratedDeriv_succ']
    simp
    ring
  · rw [iter_zmul _ h2]
    have e1 : k + 2 - 1 - 1 = k := by omega
    have e2 : k + 2 - 1 = k + 1 := by omega
    rw [e1, e2]
    have r1 : iteratedDeriv k (deriv (deriv F)) 0 = iteratedDeriv (k + 2) F 0 := by
      simp only [iteratedDeriv_succ']
    have r2 : iteratedDeriv (k + 1) (deriv (deriv F)) 0 = iteratedDeriv (k + 3) F 0 := by
      simp only [iteratedDeriv_succ']
    have r3 : iteratedDeriv (k + 2) (deriv F) 0 = iteratedDeriv (k + 3) F 0 := by
      simp only [iteratedDeriv_succ']
    have r4 : iteratedDeriv (k + 1) (deriv F) 0 = iteratedDeriv (k + 2) F 0 := by
      simp only [iteratedDeriv_succ']
    rw [r1, r2, r3, r4]
    push_cast
    ring

theorem zero_of_iter (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h : ∀ k, iteratedDeriv k H 0 = 0) :
    ∀ᶠ z in 𝓝 0, H z = 0 := by
  obtain ⟨r, hr, hA⟩ := hH.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz hA.differentiableOn]
  simp [h]

theorem iter_eq_of_E (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (hE : ∀ᶠ z in 𝓝 0, Eop F z = 0)
    (k : ℕ) : 4 * ((k : ℂ) + 1) * iteratedDeriv (k + 1) F 0 =
      (2 * k + 1) ^ 2 * iteratedDeriv k F 0 := by
  have h0 : iteratedDeriv k (Eop F) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq k (f := Eop F) (g := fun _ => (0:ℂ)) hE]
    simp
  rw [iter_E F hF k] at h0
  linear_combination h0

theorem E_omega : ∀ᶠ z in 𝓝 0, Eop OMA.S_mo_327572.Omega1 z = 0 := by
  have hA : AnalyticAt ℂ (Eop OMA.S_mo_327572.Omega1) 0 := by
    have h1 := analytic_omega.deriv
    have h2 := h1.deriv
    unfold Eop
    exact ((((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub analyticAt_id)).mul
      h2).add ((analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).mul
      h1)).sub analytic_omega
  apply zero_of_iter _ hA
  intro k
  rw [iter_E _ analytic_omega k, iter_omega, iter_omega]
  have := a_rec k
  rw [Nat.factorial_succ]
  push_cast
  linear_combination (k ! : ℂ) * this

theorem main_proof :
    (AnalyticAt ℂ OMA.S_mo_327572.Omega1 0 ∧ OMA.S_mo_327572.Omega1 0 = 1 ∧
      ∀ᶠ z in nhds (0 : ℂ),
        4 * z * (1 - z) * deriv (deriv OMA.S_mo_327572.Omega1) z +
          4 * (1 - 2 * z) * deriv OMA.S_mo_327572.Omega1 z - OMA.S_mo_327572.Omega1 z = 0) ∧
    ∀ G : ℂ → ℂ, AnalyticAt ℂ G 0 → G 0 = 1 →
      (∀ᶠ z in nhds (0 : ℂ),
        4 * z * (1 - z) * deriv (deriv G) z + 4 * (1 - 2 * z) * deriv G z - G z = 0) →
      ∀ᶠ z in nhds (0 : ℂ), G z = OMA.S_mo_327572.Omega1 z := by
  have hO0 : OMA.S_mo_327572.Omega1 0 = 1 := by
    have := iter_omega 0
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at this
    rw [this]; simp [a]
  refine ⟨⟨analytic_omega, hO0, E_omega⟩, ?_⟩
  intro G hG hG0 hGE
  have hGE' : ∀ᶠ z in 𝓝 0, Eop G z = 0 := hGE
  have hk : ∀ k, iteratedDeriv k G 0 = iteratedDeriv k OMA.S_mo_327572.Omega1 0 := by
    intro k
    induction k with
    | zero => simp [hG0, hO0]
    | succ k ih =>
      have a1 := iter_eq_of_E G hG hGE' k
      have a2 := iter_eq_of_E _ analytic_omega E_omega k
      have hne : 4 * ((k : ℂ) + 1) ≠ 0 := by
        have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        exact mul_ne_zero (by norm_num) this
      apply mul_left_cancel₀ hne
      rw [a1, a2, ih]
  have hD := zero_of_iter (fun z => G z - OMA.S_mo_327572.Omega1 z) (hG.sub analytic_omega)
    (fun k => by
      rw [iteratedDeriv_fun_sub hG.contDiffAt analytic_omega.contDiffAt, hk k, sub_self])
  filter_upwards [hD] with z hz
  exact sub_eq_zero.mp hz

end H327572

theorem OMA.solution : type_of% @OMA.S_mo_327572.main := H327572.main_proof
