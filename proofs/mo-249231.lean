import OMAStatements.S_mo_249231

open OMA.S_mo_249231
open MeasureTheory Set Metric Real

namespace OMA.P_mo_249231

lemma ball_eq (n : ℕ) (r : ℝ) (hr : 0 < r) :
    {z : EuclideanSpace ℂ (Fin n) | ‖z‖ < 1 ∧ bergDist n z 0 < r} =
      ball 0 (tanh r) := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  have hc := cosh_pos r
  have hq := cosh_sq_sub_sinh_sq r
  have ht : 0 < tanh r := by rw [tanh_eq_sinh_div_cosh]; positivity
  have he : 1 - tanh r ^ 2 = (cosh r)⁻¹ ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith
  ext z
  simp only [mem_setOf_eq, mem_ball, dist_zero_right]
  constructor
  · rintro ⟨hz, hd⟩
    have hz0 := norm_nonneg z
    have hp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
    have hsp : 0 < sqrt (1 - ‖z‖ ^ 2) := sqrt_pos.2 hp
    have hsq := sq_sqrt hp.le
    simp [bergDist] at hd
    rw [← arcosh_cosh hr.le, arcosh_lt_arcosh (by positivity) hc] at hd
    have h' : (cosh r)⁻¹ < sqrt (1 - ‖z‖ ^ 2) := by
      exact (inv_lt_comm₀ hsp hc).mp hd
    have hsq' := (sq_lt_sq₀ (inv_pos.mpr hc).le hsp.le).2 h'
    apply (sq_lt_sq₀ hz0 ht.le).1
    linarith
  · intro hz
    have hz1 := hz.trans (tanh_lt_one r)
    refine ⟨hz1, ?_⟩
    have hp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hsp : 0 < sqrt (1 - ‖z‖ ^ 2) := sqrt_pos.2 hp
    have hsq := sq_sqrt hp.le
    have h' : (cosh r)⁻¹ < sqrt (1 - ‖z‖ ^ 2) := by
      by_contra! h
      nlinarith [norm_nonneg z, inv_pos.mpr hc,
        sq_nonneg ((cosh r)⁻¹ - sqrt (1 - ‖z‖ ^ 2))]
    simp [bergDist]
    rw [← arcosh_cosh hr.le, arcosh_lt_arcosh (by positivity) hc]
    exact (inv_lt_comm₀ hsp hc).mpr h'

lemma radial (k : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∫ x in Ioo (0 : ℝ) t, x ^ (2*k+1) / (1-x^2)^(k+2)) =
      (t^2/(1-t^2))^(k+1) / (2*(k+1) : ℝ) := by
  have hn (x : ℝ) (hx : x ∈ uIcc 0 t) : 1-x^2 ≠ 0 := by
    rw [uIcc_of_le ht.le] at hx
    have := hx.1
    have := hx.2
    nlinarith
  have hd (x : ℝ) (hx : x ∈ uIcc 0 t) :
      HasDerivAt (fun y : ℝ => (y^2/(1-y^2))^(k+1) / (2*(k+1) : ℝ))
        (x ^ (2*k+1) / (1-x^2)^(k+2)) x := by
    have h1 := (hasDerivAt_id' x).fun_pow 2
    have h2 := (hasDerivAt_const x (1 : ℝ)).sub h1
    have h3 := (h1.div h2 (hn x hx)).fun_pow (k+1)
    convert h3.div_const (2*(k+1) : ℝ) using 1 <;> try rfl
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.cast_ofNat,
      Pi.div_apply, Pi.sub_apply, pow_one, id_eq, mul_one, zero_sub, div_pow, ← pow_mul]
    simp only [pow_succ x (2*k), pow_succ (1-x^2) (k+1), pow_succ (1-x^2) k]
    field_simp [hn x hx, show (k:ℝ)+1 ≠ 0 by positivity]
    <;> ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · apply ContinuousOn.intervalIntegrable
    exact (continuous_id.pow _).continuousOn.div
      ((continuous_const.sub (continuous_id.pow 2)).pow _).continuousOn
      (fun x hx => pow_ne_zero _ (hn x hx))

lemma volume_formula (k : ℕ) (r : ℝ) (hr : 0 < r) :
    bergVol (k+1) r =
      (volume : Measure (EuclideanSpace ℂ (Fin (k+1)))).real (ball 0 1) *
        sinh r ^ (2*(k+1)) := by
  let E := EuclideanSpace ℂ (Fin (k+1))
  let t := tanh r
  have ht : 0 < t := by
    dsimp [t]; rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr hr) (cosh_pos r)
  have ht1 : t < 1 := tanh_lt_one r
  have hf : Module.finrank ℝ E = 2*(k+1) := by
    simp [E, finrank_real_of_complex, finrank_euclideanSpace]
  have he : t^2 / (1-t^2) = sinh r ^ 2 := by
    dsimp [t]
    rw [tanh_eq_sinh_div_cosh]
    have hc := cosh_pos r
    have hh := cosh_sq_sub_sinh_sq r
    have h : 1 - (sinh r / cosh r)^2 = 1 / cosh r ^ 2 := by
      field_simp; nlinarith
    rw [h]; field_simp
  unfold bergVol
  rw [ball_eq _ _ hr]
  change (∫ z in ball (0 : E) t, (1 - ‖z‖ ^ 2) ^ (-(((k+1 : ℕ) : ℤ) + 1))) = _
  rw [← integral_indicator measurableSet_ball]
  have hfun : (fun z : E => (ball (0:E) t).indicator
      (fun z => (1- ‖z‖^2)^(-(((k+1 : ℕ):ℤ)+1))) z) =
      fun z : E => (Iio t).indicator (fun x : ℝ => (1-x^2)^(-(((k+1 : ℕ):ℤ)+1))) ‖z‖ := by
    funext z
    simp [indicator]
  rw [hfun, integral_fun_norm_addHaar, hf]
  simp only [smul_eq_mul, nsmul_eq_mul]
  have hsub : 2*(k+1)-1 = 2*k+1 := by omega
  rw [hsub]
  have hi : (∫ y in Ioi (0:ℝ), y^(2*k+1) *
        (Iio t).indicator (fun x : ℝ => (1-x^2)^(-(((k+1 : ℕ):ℤ)+1))) y) =
      ∫ y in Ioo (0:ℝ) t, y^(2*k+1)/(1-y^2)^(k+2) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with y
    have hz : (((k+1 : ℕ):ℤ)+1) = ((k+2 : ℕ):ℤ) := by push_cast; ring
    simp only [hz, zpow_neg, zpow_natCast]
    by_cases h0 : 0 < y <;> by_cases h1 : y < t <;>
      simp [indicator, h0, h1, div_eq_mul_inv]
  rw [hi, radial k t ht ht1, he, ← pow_mul]
  push_cast
  field_simp
  <;> ring

lemma rate {a b K : ℝ} (hK : 0 < K)
    (h : ∀ r : ℝ, 1 ≤ r → exp (a*r) ≤ K * exp (b*r)) : a ≤ b := by
  by_contra! hab
  let r := max 1 ((|log K|+1)/(a-b))
  have hr : 1 ≤ r := le_max_left _ _
  have h' := Real.log_le_log (exp_pos _) (h r hr)
  rw [log_exp, log_mul hK.ne' (exp_pos _).ne', log_exp] at h'
  have hh : |log K|+1 ≤ r*(a-b) := (div_le_iff₀ (sub_pos.mpr hab)).mp (le_max_right _ _)
  nlinarith [le_abs_self (log K)]

end OMA.P_mo_249231

open OMA.P_mo_249231

theorem OMA.solution : type_of% @OMA.S_mo_249231.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let V := (volume : Measure (EuclideanSpace ℂ (Fin (k+1)))).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let A := V * (1/4 : ℝ)^(2*(k+1))
  have hA : 0 < A := by dsimp [A]; positivity
  let C := max 1 (max V A⁻¹)
  have hC : 1 ≤ C := le_max_left _ _
  have hCV : V ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCA : C⁻¹ ≤ A := by
    apply (inv_le_comm₀ (by positivity : 0 < C) hA).2
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hb (r : ℝ) (hr : 1 ≤ r) :
      C⁻¹ * exp (2*(↑k+1)*r) ≤ bergVol (k+1) r ∧
      bergVol (k+1) r ≤ C * exp (2*(↑k+1)*r) := by
    rw [volume_formula k r (by linarith)]
    change _ ≤ V * _ ∧ V * _ ≤ _
    have h1 : exp r / 4 ≤ sinh r := by
      rw [sinh_eq]
      have h2 : 2 ≤ exp r := by
        calc
          2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
          _ ≤ exp r := exp_le_exp.mpr hr
      have h3 : exp (-r) ≤ 1 := by rw [exp_le_one_iff]; linarith
      linarith
    have h2 : sinh r ≤ exp r := by rw [sinh_eq]; linarith [exp_pos r, exp_pos (-r)]
    have hp : exp r ^ (2*(k+1)) = exp (2*(↑k+1)*r) := by
      rw [← Real.rpow_natCast, ← Real.exp_mul]; push_cast; ring_nf
    have hlow := pow_le_pow_left₀ (by positivity : 0 ≤ exp r / 4) h1 (2*(k+1))
    have hupp := pow_le_pow_left₀ (le_of_lt (sinh_pos_iff.mpr (by linarith : 0 < r))) h2 (2*(k+1))
    rw [show exp r / 4 = (1/4 : ℝ)*exp r by ring, mul_pow, hp] at hlow
    rw [hp] at hupp
    constructor
    · calc
        _ ≤ A * exp (2*(↑k+1)*r) := by gcongr
        _ ≤ V * sinh r ^ (2*(k+1)) := by dsimp [A]; rw [mul_assoc]; gcongr
    · calc
        _ ≤ V * exp (2*(↑k+1)*r) := by gcongr
        _ ≤ _ := by gcongr
  constructor
  · exact ⟨C, hC, by simpa using hb⟩
  · rintro l hl ⟨D, hD, hD'⟩
    have hDp : 0 < D := by linarith
    have hCp : 0 < C := by linarith
    have hr1 : 2*(↑k+1) ≤ log l := rate (by positivity : 0 < C*D) (by
      intro r hr
      have hh := (hb r hr).1.trans (hD' r hr).2
      rw [Real.rpow_def_of_pos hl] at hh
      calc
        exp (2*(↑k+1)*r) = C*(C⁻¹ * exp (2*(↑k+1)*r)) := by field_simp
        _ ≤ C*(D*exp (log l*r)) := by gcongr
        _ = _ := by ring)
    have hr2 : log l ≤ 2*(↑k+1) := rate (by positivity : 0 < D*C) (by
      intro r hr
      have hh := (hD' r hr).1.trans (hb r hr).2
      rw [Real.rpow_def_of_pos hl] at hh
      calc
        exp (log l*r) = D*(D⁻¹*exp (log l*r)) := by field_simp
        _ ≤ D*(C*exp (2*(↑k+1)*r)) := by gcongr
        _ = _ := by ring)
    rw [← exp_log hl, le_antisymm hr2 hr1]
    congr 1
    push_cast
    ring
