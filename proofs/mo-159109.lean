import OMAStatements.S_mo_159109
import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace OMA.P_mo_159109

open OMA.S_mo_159109

private noncomputable def posSq (x : ℝ) : ℝ := (max x 0)^2

private noncomputable def drive (y t : ℝ) : ℝ := y^2 * (1 - Real.exp (-3*t))

private noncomputable def yflow (y t : ℝ) : ℝ := y * Real.exp (-t)

/-- Positive x trajectories can reach the vertical axis in finite time.
The negative half-line evolves by exponential scaling. -/
private noncomputable def xflow (x y t : ℝ) : ℝ :=
  Real.exp t ^ 2 * (posSq (Real.sqrt x - drive y t) + min x 0)

private noncomputable def flow (z : State 2) (t : ℝ) : State 2 :=
  ![xflow (z 0) (z 1) t, yflow (z 1) t]

private noncomputable def field (z : State 2) : State 2 :=
  ![2 * z 0 - 6 * z 1 ^ 2 * Real.sqrt (z 0), -z 1]

private theorem drive_nonneg (y : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ drive y t :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

private theorem restart_coordinates (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (xflow x y t) = Real.exp t * max (Real.sqrt x - drive y t) 0 ∧
    min (xflow x y t) 0 = Real.exp t ^ 2 * min x 0 := by
  by_cases hx : 0 ≤ x
  · have hh : 0 ≤ max (Real.sqrt x - drive y t) 0 := le_max_right _ _
    have hp : 0 ≤ Real.exp t ^ 2 * (max (Real.sqrt x - drive y t) 0)^2 := by positivity
    simp [xflow, posSq, min_eq_right hx, Real.sqrt_mul (sq_nonneg (Real.exp t)),
      Real.sqrt_sq (Real.exp_pos t).le, Real.sqrt_sq hh, min_eq_right hp]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hh : Real.sqrt x - drive y t ≤ 0 := by rw [Real.sqrt_eq_zero_of_nonpos hx']; linarith [drive_nonneg y ht]
    have hp : Real.exp t ^ 2 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx'
    simp [xflow, posSq, max_eq_right hh, min_eq_left hx', min_eq_left hp,
      Real.sqrt_eq_zero_of_nonpos hp]

private theorem drive_add (y s t : ℝ) :
    Real.exp s * (drive y (s+t) - drive y s) = drive (yflow y s) t := by
  have he : Real.exp s * Real.exp (-3*s) = Real.exp (-s)^2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [drive, drive, drive, yflow, show -3*(s+t) = -3*s + -3*t by ring,
    Real.exp_add, mul_pow, ← he]
  ring

private theorem clamp_sub (a b : ℝ) (hb : 0 ≤ b) :
    max (max a 0 - b) 0 = max (a - b) 0 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
  · have ha' : a ≤ 0 := le_of_not_ge ha
    rw [max_eq_right ha', max_eq_right (by linarith : 0 - b ≤ 0),
      max_eq_right (by linarith : a - b ≤ 0)]

private theorem xflow_add (x y : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    xflow (xflow x y s) (yflow y s) t = xflow x y (s+t) := by
  obtain ⟨hroot, hmin⟩ := restart_coordinates x y hs
  have he := (Real.exp_pos s).le
  change Real.exp t ^ 2 * ((max (Real.sqrt (xflow x y s) - drive (yflow y s) t) 0)^2 +
      min (xflow x y s) 0) =
    Real.exp (s+t)^2 * ((max (Real.sqrt x - drive y (s+t)) 0)^2 + min x 0)
  rw [hroot, hmin, mul_max_of_nonneg _ _ he, mul_zero,
    clamp_sub _ _ (drive_nonneg _ ht)]
  have ha : Real.exp s * (Real.sqrt x - drive y s) - drive (yflow y s) t =
      Real.exp s * (Real.sqrt x - drive y (s+t)) := by
    rw [← drive_add]
    ring
  rw [ha, show max (Real.exp s * (Real.sqrt x - drive y (s+t))) 0 =
      Real.exp s * max (Real.sqrt x - drive y (s+t)) 0 by
    rw [mul_max_of_nonneg _ _ he, mul_zero], Real.exp_add]
  ring

private theorem flow_zero (z : State 2) : flow z 0 = z := by
  funext i
  fin_cases i
  · simp [flow, xflow, drive, posSq, Real.sqrt_nonneg, Real.sq_sqrt', max_add_min]
  · simp [flow, yflow]

private theorem flow_add (z : State 2) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow (flow z s) t = flow z (s+t) := by
  funext i
  fin_cases i
  · simpa [flow] using xflow_add (z 0) (z 1) hs ht
  · change yflow (yflow (z 1) s) t = yflow (z 1) (s+t)
    unfold yflow
    rw [show -(s+t) = -s + -t by ring, Real.exp_add]
    ring

private theorem flow_continuous : Continuous (Function.uncurry flow) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z : State 2 × ℝ => xflow (z.1 0) (z.1 1) z.2)
    unfold xflow posSq drive
    fun_prop
  · change Continuous (fun z : State 2 × ℝ => yflow (z.1 1) z.2)
    unfold yflow
    fun_prop

private theorem hasDerivAt_posSq (x : ℝ) :
    HasDerivAt posSq (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [posSq, max_eq_right hy.le]
  · simp only [max_self, mul_zero]
    apply HasDerivAt.of_isLittleO
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with y hy
    simp only [Metric.mem_ball, dist_zero_right] at hy
    simp only [posSq, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max y 0))]
    have h₁ : max y 0 ≤ |y| := max_le (le_abs_self y) (abs_nonneg y)
    have h₂ : max y 0 ≤ c := h₁.trans (by simpa [Real.norm_eq_abs] using hy.le)
    calc
      max y 0 ^ 2 = max y 0 * max y 0 := sq _
      _ ≤ c * |y| := mul_le_mul h₂ h₁ (le_max_right _ _) hc.le
  · rw [max_eq_left hx.le]
    have hp : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    apply hp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [posSq, max_eq_left hy.le]

private theorem hasDerivAt_drive (y t : ℝ) :
    HasDerivAt (drive y) (3 * y^2 * Real.exp (-3*t)) t := by
  have hi : HasDerivAt (fun v : ℝ => -3*v) (-3) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-3)
  have he := (Real.hasDerivAt_exp (-3*t)).comp t hi
  exact (((hasDerivAt_const t (1 : ℝ)).sub he).const_mul (y^2)).congr_deriv (by ring)

private theorem hasDerivAt_yflow (y t : ℝ) :
    HasDerivAt (yflow y) (-yflow y t) t := by
  have he := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' t)
  exact (he.const_mul y).congr_deriv (by unfold yflow; ring)

private theorem hasDerivAt_xflow (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (xflow x y)
      (2 * xflow x y t - 6 * yflow y t ^ 2 * Real.sqrt (xflow x y t)) t := by
  have harg := (hasDerivAt_const t (Real.sqrt x)).sub (hasDerivAt_drive y t)
  have hpos := (hasDerivAt_posSq (Real.sqrt x - drive y t)).comp t harg
  have he : Real.exp t ^ 2 * Real.exp (-3*t) = Real.exp (-t)^2 * Real.exp t := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  refine (((Real.hasDerivAt_exp t).fun_pow 2).mul (hpos.add_const (min x 0))).congr_deriv ?_
  rw [(restart_coordinates x y ht).1]
  simp only [xflow, yflow, Function.comp_apply, Pi.sub_apply, Nat.reduceSub, pow_one]
  calc
    _ = 2 * (Real.exp t ^ 2 * (posSq (Real.sqrt x - drive y t) + min x 0)) -
        6 * y^2 * (Real.exp t ^ 2 * Real.exp (-3*t)) * max (Real.sqrt x - drive y t) 0 := by ring
    _ = _ := by rw [he]; ring

private theorem flow_derivative (z : State 2) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (flow z) (field (flow z t)) (Set.Ici 0) t := by
  apply HasDerivAt.hasDerivWithinAt
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [flow, field] using hasDerivAt_xflow (z 0) (z 1) ht
  · simpa [flow, field] using hasDerivAt_yflow (z 1) t

open Asymptotics in
private theorem hasFDerivAt_correction :
    HasFDerivAt (𝕜 := ℝ) (fun z : State 2 => z 1 ^ 2 * Real.sqrt (z 0)) 0 0 := by
  have hy : HasFDerivAt (𝕜 := ℝ) (fun z : State 2 => z 1 ^ 2) 0 0 := by
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) (f := (0 : State 2)) 1).pow 2
  have hy' : (fun z : State 2 => z 1 ^ 2) =o[𝓝 (0 : State 2)] (fun z => z) := by
    simpa using hy.isLittleO
  have hc : Continuous (fun z : State 2 => Real.sqrt (z 0)) := by fun_prop
  have hb : (fun z : State 2 => Real.sqrt (z 0)) =O[𝓝 (0 : State 2)] (fun _ => (1 : ℝ)) :=
    hc.continuousAt.tendsto.isBigO_one ℝ
  apply HasFDerivAt.of_isLittleO
  have ho : (fun z : State 2 => z 1 ^ 2 * Real.sqrt (z 0)) =o[𝓝 (0 : State 2)]
      (fun z => ‖z‖) := by
    simpa using hy'.norm_right.mul_isBigO hb
  simpa using ho.of_norm_right

private theorem unstable : IsUnstableEquilibrium field 0 := by
  let pr (i : Fin 2) : State 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let D : State 2 →L[ℝ] State 2 := ContinuousLinearMap.pi ![(2 : ℝ) • pr 0, -pr 1]
  refine ⟨by ext i; fin_cases i <;> simp [field], D, 2, 0, ![1, 0], 0, ?_, by norm_num, ?_, ?_, ?_⟩
  · apply hasFDerivAt_pi''
    intro i
    fin_cases i
    · have h := (((hasFDerivAt_apply (𝕜 := ℝ) (f := (0 : State 2)) 0).const_mul 2).sub
          (hasFDerivAt_correction.const_mul 6)).congr_of_eventuallyEq
          (f₁ := fun z : State 2 => 2 * z 0 - 6 * z 1 ^ 2 * Real.sqrt (z 0))
          (Eventually.of_forall fun z => by simp only [Pi.sub_apply, mul_assoc])
      simpa [field, D, pr, ContinuousLinearMap.comp_apply] using h
    · have h := (hasFDerivAt_apply (𝕜 := ℝ) (f := (0 : State 2)) 1).neg.congr_of_eventuallyEq
          (f₁ := fun z : State 2 => -z 1) (Eventually.of_forall fun _ => rfl)
      simpa [field, D, pr, ContinuousLinearMap.comp_apply] using h
  · left
    intro he
    have h := congrFun he 0
    norm_num at h
  · ext i
    fin_cases i <;> norm_num [D, pr, ContinuousLinearMap.pi_apply]
  · simp

/-- The eighth power bounds the mixed term in the derivative of the Lyapunov function. -/
private theorem lyapunov :
    ∃ V : State 2 → ℝ, ∀ z : State 2,
      ∃ dV : State 2 →L[ℝ] ℝ, HasFDerivAt V dV z ∧ (field z ≠ 0 → dV (field z) < 0) := by
  refine ⟨fun z => -(z 0 ^ 2) + 11 * z 1 ^ 8 + z 1 ^ 2, fun z => ?_⟩
  have h₀ := hasFDerivAt_apply (𝕜 := ℝ) (f := z) 0
  have h₁ := hasFDerivAt_apply (𝕜 := ℝ) (f := z) 1
  have hV := (((h₀.pow 2).neg).add ((h₁.pow 8).const_mul 11)).add (h₁.pow 2)
  refine ⟨_, hV, fun hn => ?_⟩
  have hz : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! hu
    apply hn
    ext i
    fin_cases i <;> simp [field, hu.1, hu.2]
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    field, Matrix.cons_val_zero, Matrix.cons_val_one]
  set x := z 0
  set y := z 1
  have hsum : 0 < x^2 + y^2 := by
    rcases hz with h | h
    · linarith [sq_pos_of_ne_zero h, sq_nonneg y]
    · linarith [sq_nonneg x, sq_pos_of_ne_zero h]
  by_cases hx : 0 ≤ x
  · have hu := Real.sq_sqrt hx
    have hp : 0 ≤ (Real.sqrt x - 3 * y^2)^2 *
        ((Real.sqrt x)^2 + 2 * y^2 * Real.sqrt x + 3 * (y^2)^2) := by positivity
    have hv : 3 * x^2 - 12 * y^2 * x * Real.sqrt x + 81 * y^8 =
        3 * ((Real.sqrt x - 3 * y^2)^2 *
          ((Real.sqrt x)^2 + 2 * y^2 * Real.sqrt x + 3 * (y^2)^2)) := by
      nth_rw 1 2 [← hu]
      ring
    nlinarith only [hsum, hp, hv, pow_nonneg (sq_nonneg y) 4]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
    nlinarith only [hsum, pow_nonneg (sq_nonneg y) 4]

private theorem tends_to_equilibrium (z : State 2) (hx : 0 < z 0)
    (hxy : Real.sqrt (z 0) < z 1 ^ 2) : Tendsto (flow z) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-3*t)) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => 3*t) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hd : Tendsto (drive (z 1)) atTop (𝓝 (z 1 ^ 2)) := by
    change Tendsto (fun t : ℝ => z 1 ^ 2 * (1 - Real.exp (-3*t))) atTop (𝓝 (z 1 ^ 2))
    simpa only [sub_zero, mul_one] using (tendsto_const_nhds (x := z 1 ^ 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub he)
  have hz : ∀ᶠ t in (atTop : Filter ℝ), flow z t 0 = 0 := by
    filter_upwards [hd.eventually_const_lt hxy] with t ht
    simp [flow, xflow, posSq, min_eq_right hx.le, max_eq_right (sub_nonpos.mpr ht.le)]
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · change Tendsto (fun t => flow z t 0) atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with t ht
    exact ht.symm
  · simpa [flow, yflow] using (tendsto_const_nhds (x := z 1)).mul Real.tendsto_exp_neg_atTop_nhds_zero

private theorem basin_positive :
    0 < volume {z : State 2 | ∃ p : State 2, IsUnstableEquilibrium field p ∧
      IsOmegaLimitPoint (flow z) p} := by
  let U : Set (State 2) := {z | 0 < z 0 ∧ Real.sqrt (z 0) < z 1 ^ 2}
  have ho : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (continuous_apply 0)
    · change IsOpen {z : State 2 | Real.sqrt (z 0) < z 1 ^ 2}
      exact isOpen_lt (Real.continuous_sqrt.comp (continuous_apply 0)) ((continuous_apply 1).pow 2)
  have hne : U.Nonempty := ⟨![1, 2], by norm_num [U]⟩
  refine (ho.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro z ⟨hx, hxy⟩
  refine ⟨0, unstable, ?_⟩
  intro T ε hε
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp (tends_to_equilibrium z hx hxy) ε hε
  exact ⟨max (max 0 T) B, le_max_left _ _, hB _ (le_max_right _ _)⟩

end OMA.P_mo_159109

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159109.main) := by
  intro h
  open OMA.P_mo_159109 in
  exact (ne_of_gt basin_positive)
    (h 2 field flow flow_continuous.continuousOn flow_zero flow_add flow_derivative lyapunov)
