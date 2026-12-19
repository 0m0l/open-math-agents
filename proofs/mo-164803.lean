import OMAStatements.S_mo_164803
import Mathlib

open Filter Asymptotics MeasureTheory OMA.S_mo_164803

theorem OMA.L164803.D_ge (x t : ℝ) (ht : 3 ≤ t) (htx : t ≤ x) :
    1 ≤ 1 + Real.log x - Real.log t := by
  have := Real.log_le_log (by linarith) htx
  linarith

theorem OMA.L164803.cont (x : ℝ) (hx : 3 ≤ x) (f : ℝ → ℝ)
    (hf : ∀ t, 3 ≤ t → t ≤ x → ContinuousAt f t) : IntervalIntegrable f volume 3 x := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  exact (hf t ht.1 ht.2).continuousWithinAt

theorem OMA.L164803.ca (x t : ℝ) (ht : 3 ≤ t) (htx : t ≤ x) :
    ContinuousAt (fun t => 1 / (t * (1 + Real.log x - Real.log t))) t := by
  have h0 : t ≠ 0 := by linarith
  have hD := OMA.L164803.D_ge x t ht htx
  apply ContinuousAt.div continuousAt_const
  · exact continuousAt_id.mul (continuousAt_const.sub (Real.continuousAt_log h0))
  · exact mul_ne_zero h0 (by linarith)

theorem OMA.L164803.diff (x : ℝ) (hx : 3 ≤ x) :
    I (fun t => Real.log t + 1 + 1 / t) x - claimed 1 1 x =
      ∫ t in (3 : ℝ)..x, (1 / t) * (1 / (t * (1 + Real.log x - Real.log t))) := by
  unfold I claimed
  have i1 : IntervalIntegrable (fun t : ℝ => 1 / t) volume 3 x :=
    OMA.L164803.cont x hx _ fun t ht _ => continuousAt_const.div continuousAt_id (show t ≠ 0 by linarith)
  have i2 : IntervalIntegrable (fun t => 1 / (t * (1 + Real.log x - Real.log t))) volume 3 x :=
    OMA.L164803.cont x hx _ fun t ht htx => OMA.L164803.ca x t ht htx
  have i3 : IntervalIntegrable (fun t => (1 / t) * (1 / (t * (1 + Real.log x - Real.log t))))
      volume 3 x :=
    OMA.L164803.cont x hx _ fun t ht htx =>
      (continuousAt_const.div continuousAt_id (show t ≠ 0 by linarith)).mul (OMA.L164803.ca x t ht htx)
  have hcongr : ∫ t in (3 : ℝ)..x, (Real.log t + 1 + 1 / t) / (t * (1 + Real.log x - Real.log t)) =
      ∫ t in (3 : ℝ)..x, (-(1 / t) + (Real.log x + 2) * (1 / (t * (1 + Real.log x - Real.log t))) +
        (1 / t) * (1 / (t * (1 + Real.log x - Real.log t)))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hD := OMA.L164803.D_ge x t ht.1 ht.2
    have hD0 : 1 + Real.log x - Real.log t ≠ 0 := by linarith
    simp only
    field_simp
    ring
  rw [hcongr]
  rw [intervalIntegral.integral_add
    (f := fun t => -(1 / t) + (Real.log x + 2) * (1 / (t * (1 + Real.log x - Real.log t))))
    (g := fun t => (1 / t) * (1 / (t * (1 + Real.log x - Real.log t)))) (i1.neg.add (i2.const_mul _)) i3]
  rw [intervalIntegral.integral_add (f := fun t => -(1 / t))
    (g := fun t => (Real.log x + 2) * (1 / (t * (1 + Real.log x - Real.log t)))) i1.neg (i2.const_mul _)]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  ring

theorem OMA.L164803.lower (x : ℝ) (hx : 4 ≤ x) :
    1 / (16 * (1 + Real.log x)) ≤
      ∫ t in (3 : ℝ)..x, (1 / t) * (1 / (t * (1 + Real.log x - Real.log t))) := by
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have g_nn : ∀ t, 3 ≤ t → t ≤ x → 0 ≤ (1 / t) * (1 / (t * (1 + Real.log x - Real.log t))) := by
    intro t ht htx
    have hD := OMA.L164803.D_ge x t ht htx
    have : 0 < t := by linarith
    positivity
  have int_on : ∀ a b, 3 ≤ a → a ≤ b → b ≤ x →
      IntervalIntegrable (fun t => (1 / t) * (1 / (t * (1 + Real.log x - Real.log t)))) volume a b := by
    intro a b ha hab hbx
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact ((continuousAt_const.div continuousAt_id (show t ≠ 0 by linarith [ht.1])).mul
      (OMA.L164803.ca x t (by linarith [ht.1]) (by linarith [ht.2]))).continuousWithinAt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 4) (int_on 3 4 le_rfl (by norm_num) hx)
    (int_on 4 x (by norm_num) hx le_rfl)]
  have h2 : 0 ≤ ∫ t in (4 : ℝ)..x, (1 / t) * (1 / (t * (1 + Real.log x - Real.log t))) :=
    intervalIntegral.integral_nonneg hx fun t ht => g_nn t (by linarith [ht.1]) ht.2
  have h1 : ∫ t in (3 : ℝ)..4, (1 / (16 * (1 + Real.log x)) : ℝ) ≤
      ∫ t in (3 : ℝ)..4, (1 / t) * (1 / (t * (1 + Real.log x - Real.log t))) := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (int_on 3 4 le_rfl (by norm_num) hx)
    intro t ht
    have hD := OMA.L164803.D_ge x t ht.1 (by linarith [ht.2])
    have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    have ht0 : 0 < t := by linarith [ht.1]
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : t * t ≤ 16 := by nlinarith [ht.2]
    nlinarith [mul_le_mul this (show 1 + Real.log x - Real.log t ≤ 1 + Real.log x by linarith)
      (by linarith) (by norm_num)]
  rw [intervalIntegral.integral_const] at h1
  simp only [smul_eq_mul] at h1
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro h
  have hO := h 1 1 one_pos one_pos (fun t => Real.log t + 1 + 1 / t)
    (fun x hx => OMA.L164803.cont x hx _ fun t ht _ =>
      ((Real.continuousAt_log (show t ≠ 0 by linarith)).add continuousAt_const).add
        (continuousAt_const.div continuousAt_id (show t ≠ 0 by linarith)))
    ⟨1, fun t ht => by
      have e : Real.log t + 1 + 1 / t - (1 * Real.log t + 1) = 1 / t := by ring
      rw [e, abs_of_pos (by positivity), one_mul]
      have := Real.rpow_le_rpow_of_exponent_le ht (show (-1 : ℝ) ≤ -(1 / 4) by norm_num)
      rwa [Real.rpow_neg_one, ← one_div] at this⟩
  obtain ⟨c, hc⟩ := hO.bound
  have hk : (0 : ℝ) < |c| + 1 := by positivity
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show (0 : ℝ) < 1 / (64 * (|c| + 1)) by positivity)
  have htend : Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hev := htend.eventually_ge_atTop (64 * (|c| + 1))
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ :=
    (hc.and (hlo.and (hev.and (eventually_ge_atTop (4 : ℝ))))).exists
  have hlow := OMA.L164803.lower x hx4
  rw [← OMA.L164803.diff x (by linarith)] at hlow
  have hy : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hneg : x ^ (-(1 / 4 : ℝ)) = 1 / x ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_neg (by linarith)]
    exact (one_div _).symm
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs] at hx1 hx2
  rw [hneg, abs_of_pos (show (0 : ℝ) < 1 / x ^ (1 / 4 : ℝ) by positivity)] at hx1
  rw [abs_of_nonneg hL, abs_of_pos hy] at hx2
  set y := x ^ (1 / 4 : ℝ)
  set f := I (fun t => Real.log t + 1 + 1 / t) x - claimed 1 1 x
  set L := Real.log x
  have hf : 1 / (16 * (1 + L)) ≤ c * (1 / y) := hlow.trans ((le_abs_self f).trans hx1)
  have hcy : c * (1 / y) = c / y := by ring
  rw [hcy, div_le_div_iff₀ (by positivity) hy] at hf
  have h1 : L ≤ y / (64 * (|c| + 1)) := by
    have := hx2
    rw [div_mul_eq_mul_div, one_mul] at this
    exact this
  have h2 : 1 ≤ y / (64 * (|c| + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : 1 + L ≤ y / (32 * (|c| + 1)) := by
    have : y / (32 * (|c| + 1)) = 2 * (y / (64 * (|c| + 1))) := by field_simp; ring
    linarith
  have h4 : c * (16 * (1 + L)) ≤ (|c| + 1) * (16 * (y / (32 * (|c| + 1)))) := by
    apply mul_le_mul (by linarith [le_abs_self c]) (by linarith) (by positivity) (by positivity)
  have h5 : (|c| + 1) * (16 * (y / (32 * (|c| + 1)))) = y / 2 := by field_simp; ring
  nlinarith
