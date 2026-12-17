import OMAStatements.S_mo_477526
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory

namespace OMA.S_mo_477526

noncomputable section

private theorem linear_deriv (a t : ℝ) : HasDerivAt (fun z => a * z) a t := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a

theorem sinLike_deriv (d t : ℝ) : HasDerivAt (sinLike d) (cosLike d t) t := by
  by_cases hd : 0 < d
  · have hh := (((Real.hasDerivAt_sinh (Real.sqrt d * t)).comp t
      (linear_deriv (Real.sqrt d) t)).div_const (Real.sqrt d))
    have hne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hval : Real.cosh (Real.sqrt d * t) * Real.sqrt d / Real.sqrt d =
        Real.cosh (Real.sqrt d * t) := mul_div_cancel_right₀ _ hne
    simpa only [sinLike, cosLike, if_pos hd, hval, Function.comp_def] using hh
  · by_cases hz : d = 0
    · simpa only [sinLike, cosLike, if_neg hd, if_pos hz] using hasDerivAt_id t
    · have hh := (((Real.hasDerivAt_sin (Real.sqrt (-d) * t)).comp t
        (linear_deriv (Real.sqrt (-d)) t)).div_const (Real.sqrt (-d)))
      have hne : Real.sqrt (-d) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne (le_of_not_gt hd) hz])).ne'
      have hval : Real.cos (Real.sqrt (-d) * t) * Real.sqrt (-d) / Real.sqrt (-d) =
          Real.cos (Real.sqrt (-d) * t) := mul_div_cancel_right₀ _ hne
      simpa only [sinLike, cosLike, if_neg hd, if_neg hz, hval, Function.comp_def] using hh

theorem cosLike_deriv (d t : ℝ) : HasDerivAt (cosLike d) (d * sinLike d t) t := by
  by_cases hd : 0 < d
  · have hh := (Real.hasDerivAt_cosh (Real.sqrt d * t)).comp t (linear_deriv (Real.sqrt d) t)
    have hne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
    have hval : Real.sinh (Real.sqrt d * t) * Real.sqrt d =
        d * (Real.sinh (Real.sqrt d * t) / Real.sqrt d) := by
      calc
        _ = (Real.sqrt d ^ 2) * (Real.sinh (Real.sqrt d * t) / Real.sqrt d) := by
          field_simp [hne]
        _ = _ := by rw [hs]
    simpa only [sinLike, cosLike, if_pos hd, hval, Function.comp_def] using hh
  · by_cases hz : d = 0
    · subst d
      simpa [sinLike, cosLike] using hasDerivAt_const t (1 : ℝ)
    · have hh := (Real.hasDerivAt_cos (Real.sqrt (-d) * t)).comp t
        (linear_deriv (Real.sqrt (-d)) t)
      have hdneg : d < 0 := lt_of_le_of_ne (le_of_not_gt hd) hz
      have hne : Real.sqrt (-d) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hdneg)).ne'
      have hs : Real.sqrt (-d) ^ 2 = -d := Real.sq_sqrt (neg_nonneg.mpr hdneg.le)
      have hval : -(Real.sin (Real.sqrt (-d) * t)) * Real.sqrt (-d) =
          d * (Real.sin (Real.sqrt (-d) * t) / Real.sqrt (-d)) := by
        calc
          _ = -(Real.sqrt (-d) ^ 2) * (Real.sin (Real.sqrt (-d) * t) / Real.sqrt (-d)) := by
            field_simp [hne]
          _ = _ := by rw [hs, neg_neg]
      simpa only [sinLike, cosLike, if_neg hd, if_neg hz, hval, Function.comp_def] using hh

@[simp] theorem sinLike_zero (d : ℝ) : sinLike d 0 = 0 := by
  unfold sinLike
  split
  · simp
  · split <;> simp

@[simp] theorem cosLike_zero (d : ℝ) : cosLike d 0 = 1 := by
  unfold cosLike
  split
  · simp
  · split <;> simp

theorem damping_deriv (q t : ℝ) : HasDerivAt (damping q) ((-q / 2) * damping q t) t := by
  have h := (Real.hasDerivAt_exp ((-q / 2) * t)).comp t (linear_deriv (-q / 2) t)
  exact h.congr_deriv (by unfold damping; ring)

theorem impulse_deriv (β q t : ℝ) : HasDerivAt (impulse β q) (impulseSlope β q t) t := by
  have h := (damping_deriv q t).mul (sinLike_deriv (discriminant β q) t)
  exact h.congr_deriv (by unfold impulseSlope; ring)

theorem impulseSlope_deriv (β q t : ℝ) :
    HasDerivAt (impulseSlope β q) (-q * impulseSlope β q t - β * impulse β q t) t := by
  have h := (damping_deriv q t).mul ((cosLike_deriv (discriminant β q) t).sub
    ((sinLike_deriv (discriminant β q) t).const_mul (q / 2)))
  exact h.congr_deriv (by simp only [impulseSlope, impulse, discriminant, Pi.sub_apply]; ring)

private theorem primitive_deriv {f : ℝ → ℝ} (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem impulseIntegral_deriv (β q t : ℝ) :
    HasDerivAt (impulseIntegral β q) (impulse β q t) t :=
  primitive_deriv (continuous_iff_continuousAt.mpr fun s => (impulse_deriv β q s).continuousAt) t

theorem impulse_balance (β q t : ℝ) :
    impulseSlope β q t + q * impulse β q t + β * impulseIntegral β q t = 1 := by
  let f := fun s => impulseSlope β q s + q * impulse β q s + β * impulseIntegral β q s
  have hder (s : ℝ) : HasDerivAt f 0 s := by
    have h := ((impulseSlope_deriv β q s).add ((impulse_deriv β q s).const_mul q)).add
      ((impulseIntegral_deriv β q s).const_mul β)
    exact h.congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) t 0
  simpa [f, impulseSlope, impulse, impulseIntegral, damping] using hc

theorem rateLoading_deriv (β q t : ℝ) :
    HasDerivAt (rateLoading β q) (riskLoading β q t - 1) t := by
  have h := (impulse_deriv β q t).neg.sub ((impulseIntegral_deriv β q t).const_mul q)
  exact h.congr_deriv (by unfold riskLoading; linarith [impulse_balance β q t])

theorem riskLoading_deriv (β q t : ℝ) :
    HasDerivAt (riskLoading β q) (-β * rateLoading β q t - q * riskLoading β q t) t := by
  have h := (impulseIntegral_deriv β q t).const_mul β
  exact h.congr_deriv (by unfold rateLoading riskLoading; ring)

theorem levelSlope_continuous (α β q ρ : ℝ) : Continuous (levelSlope α β q ρ) := by
  have hx : Continuous (rateLoading β q) :=
    continuous_iff_continuousAt.mpr fun s => (rateLoading_deriv β q s).continuousAt
  have hy : Continuous (riskLoading β q) :=
    continuous_iff_continuousAt.mpr fun s => (riskLoading_deriv β q s).continuousAt
  unfold levelSlope
  fun_prop

theorem level_deriv (α β q ρ τ : ℝ) : HasDerivAt (level α β q ρ) (levelSlope α β q ρ τ) τ := by
  have h := levelSlope_continuous α β q ρ
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 τ)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem price_x (α β q ρ T x y t : ℝ) : HasDerivAt (fun a => price α β q ρ T a y t)
    (rateLoading β q (T - t) * price α β q ρ T x y t) x := by
  let τ := T - t
  have hLog : HasDerivAt (fun a => level α β q ρ τ + a * rateLoading β q τ + y * riskLoading β q τ)
      (rateLoading β q τ) x := by
    have h := ((hasDerivAt_const x (level α β q ρ τ)).add
      ((hasDerivAt_id x).mul_const (rateLoading β q τ))).add
      (hasDerivAt_const x (y * riskLoading β q τ))
    exact h.congr_deriv (by ring)
  have h := (Real.hasDerivAt_exp _).comp x hLog
  simpa only [price, τ, Function.comp_def, mul_comm] using h

theorem price_y (α β q ρ T x y t : ℝ) : HasDerivAt (fun a => price α β q ρ T x a t)
    (riskLoading β q (T - t) * price α β q ρ T x y t) y := by
  let τ := T - t
  have hLog : HasDerivAt (fun a => level α β q ρ τ + x * rateLoading β q τ + a * riskLoading β q τ)
      (riskLoading β q τ) y := by
    have h := (hasDerivAt_const y (level α β q ρ τ + x * rateLoading β q τ)).add
      ((hasDerivAt_id y).mul_const (riskLoading β q τ))
    exact h.congr_deriv (by ring)
  have h := (Real.hasDerivAt_exp _).comp y hLog
  simpa only [price, τ, Function.comp_def, mul_comm] using h

theorem price_time (α β q ρ T x y t : ℝ) : HasDerivAt (fun s => price α β q ρ T x y s)
    (-(levelSlope α β q ρ (T - t) + x * (riskLoading β q (T - t) - 1) +
        y * (-β * rateLoading β q (T - t) - q * riskLoading β q (T - t))) *
      price α β q ρ T x y t) t := by
  let τ := T - t
  have hLog : HasDerivAt (fun s => level α β q ρ s + x * rateLoading β q s + y * riskLoading β q s)
      (levelSlope α β q ρ τ + x * (riskLoading β q τ - 1) +
        y * (-β * rateLoading β q τ - q * riskLoading β q τ)) τ :=
    ((level_deriv α β q ρ τ).add ((rateLoading_deriv β q τ).const_mul x)).add
      ((riskLoading_deriv β q τ).const_mul y)
  have hτ : HasDerivAt (fun s => T - s) (-1) t := by
    exact ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have h := (Real.hasDerivAt_exp _).comp t (hLog.comp t hτ)
  exact h.congr_deriv (by dsimp [price, τ]; ring)

theorem price_xx (α β q ρ T x y t : ℝ) :
    deriv (fun a => deriv (fun b => price α β q ρ T b y t) a) x =
      (rateLoading β q (T - t)) ^ 2 * price α β q ρ T x y t := by
  have hFun : (fun a => deriv (fun b => price α β q ρ T b y t) a) =
      (fun a => rateLoading β q (T - t) * price α β q ρ T a y t) := by
    funext a
    exact (price_x α β q ρ T a y t).deriv
  rw [hFun, ((price_x α β q ρ T x y t).const_mul (rateLoading β q (T - t))).deriv]
  ring

theorem price_xy (α β q ρ T x y t : ℝ) :
    deriv (fun a => deriv (fun b => price α β q ρ T a b t) y) x =
      rateLoading β q (T - t) * riskLoading β q (T - t) * price α β q ρ T x y t := by
  have hFun : (fun a => deriv (fun b => price α β q ρ T a b t) y) =
      (fun a => riskLoading β q (T - t) * price α β q ρ T a y t) := by
    funext a
    exact (price_y α β q ρ T a y t).deriv
  rw [hFun, ((price_x α β q ρ T x y t).const_mul (riskLoading β q (T - t))).deriv]
  ring

theorem price_yy (α β q ρ T x y t : ℝ) :
    deriv (fun a => deriv (fun b => price α β q ρ T x b t) a) y =
      (riskLoading β q (T - t)) ^ 2 * price α β q ρ T x y t := by
  have hFun : (fun a => deriv (fun b => price α β q ρ T x b t) a) =
      (fun a => riskLoading β q (T - t) * price α β q ρ T x a t) := by
    funext a
    exact (price_y α β q ρ T x a t).deriv
  rw [hFun, ((price_y α β q ρ T x y t).const_mul (riskLoading β q (T - t))).deriv]
  ring

theorem terminal_price (α β q ρ T x y : ℝ) : price α β q ρ T x y T = 1 := by
  simp [price, level, rateLoading, riskLoading, impulse, impulseIntegral]

theorem price_solves_pde (α β q ρ T x y t : ℝ) :
    pdeResidual α β q ρ (price α β q ρ T) x y t = 0 := by
  unfold pdeResidual
  rw [(price_time α β q ρ T x y t).deriv, price_xx, price_xy, price_yy,
    (price_x α β q ρ T x y t).deriv, (price_y α β q ρ T x y t).deriv]
  unfold levelSlope
  ring

end

end OMA.S_mo_477526

open OMA.S_mo_477526 in
theorem OMA.solution : type_of% @OMA.S_mo_477526.main := by
  intro α β q ρ T
  exact ⟨terminal_price α β q ρ T, fun x y t => Real.exp_pos _, price_solves_pde α β q ρ T⟩
