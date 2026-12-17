import OMAStatements.S_mo_195585

open OMA.S_mo_195585
open MeasureTheory Set intervalIntegral

private noncomputable def g (c x : ℝ) : ℝ := (1 - Real.exp (c*x)) / x

private noncomputable def term (c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -(c^(n+1)) / ((n+1).factorial : ℝ) * x^n

private noncomputable def major (c : ℝ) (n : ℕ) : ℝ :=
  |c|^(n+1) / ((n+1).factorial : ℝ)

private lemma major_sum (c : ℝ) : Summable (major c) := by
  exact (summable_nat_add_iff (f := fun n : ℕ => |c|^n / (n.factorial : ℝ)) 1).2
    (NormedSpace.expSeries_div_hasSum_exp |c|).summable

private lemma term_le (c : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ‖term c n x‖ ≤ major c n := by
  simp only [term, major, Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg hx]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx hx')

private lemma term_hasSum (c x : ℝ) (hx : x ≠ 0) :
    HasSum (fun n => term c n x) (g c x) := by
  have h := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp (c*x))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, ← Real.exp_eq_exp_ℝ] at h
  have h' := h.neg.div_const x
  have he : (fun n => term c n x) = (fun n : ℕ => -((c*x)^(n+1) / ((n+1).factorial : ℝ)) / x) := by
    funext n
    simp only [term, mul_pow, pow_succ x]
    field_simp
  rw [he]
  simpa only [g, neg_sub] using h'

private lemma bound_g (c : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ‖g c x‖ ≤ ∑' n, major c n := by
  have h := term_hasSum c x hx.ne'
  rw [← h.tsum_eq]
  exact (norm_tsum_le_tsum_norm h.summable.norm).trans
    (h.summable.norm.tsum_le_tsum (fun n => term_le c n hx.le hx') (major_sum c))

private lemma integrable_g (c b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    IntervalIntegrable (g c) volume 0 b := by
  apply (intervalIntegrable_const (c := ∑' n, major c n)).mono_fun'
  · have hm : Measurable (g c) := by
      unfold g
      fun_prop
    exact hm.aestronglyMeasurable
  · change ∀ᵐ x ∂volume.restrict (uIoc 0 b), ‖g c x‖ ≤ ∑' n, major c n
    rw [ae_restrict_iff' measurableSet_uIoc]
    apply ae_of_all
    intro x hx
    rw [uIoc_of_le hb] at hx
    exact bound_g c hx.1 (hx.2.trans hb')

private lemma integral_g (c b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (∫ x in (0:ℝ)..b, g c x) = Ein (-c*b) := by
  have h : HasSum (fun n => ∫ x in (0:ℝ)..b, term c n x) (∫ x in (0:ℝ)..b, g c x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => major c n)
    · intro n
      unfold term
      fun_prop
    · intro n
      apply ae_of_all
      intro x hx
      rw [uIoc_of_le hb] at hx
      exact term_le c n hx.1.le (hx.2.trans hb')
    · exact ae_of_all _ fun x _ => major_sum c
    · exact intervalIntegrable_const
    · apply ae_of_all
      intro x hx
      rw [uIoc_of_le hb] at hx
      exact term_hasSum c x hx.1.ne'
  rw [← h.tsum_eq, Ein]
  apply tsum_congr
  intro n
  rw [show (fun x => term c n x) = fun x => (-(c^(n+1)) / ((n+1).factorial : ℝ)) * x^n by rfl,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_add, Nat.cast_one]
  rw [show -c*b = (-1 : ℝ)*(c*b) by ring, mul_pow, mul_pow, pow_succ (-1 : ℝ)]
  have hn : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  have he : (-1 : ℝ)^n * ((-1 : ℝ)^n * -1 * (c^(n+1)*b^(n+1))) =
    -(c^(n+1)*b^(n+1)) := by
    calc
      _ = ((-1 : ℝ)^n * (-1 : ℝ)^n) * (-(c^(n+1)*b^(n+1))) := by ring
      _ = _ := by rw [hn, one_mul]
  rw [he]
  have hf : ((n+1).factorial : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp

private noncomputable def F (a x : ℝ) : ℝ :=
  Ein (-Real.log a * x) + a * Ein (Real.log a * x)

private noncomputable def G (a x : ℝ) : ℝ :=
  g (Real.log a) x + a * g (-Real.log a) x

private lemma G_int (a b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    IntervalIntegrable (G a) volume 0 b :=
  (integrable_g _ _ hb hb').add ((integrable_g _ _ hb hb').const_mul a)

private lemma G_integral (a b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (∫ x in (0:ℝ)..b, G a x) = F a b := by
  unfold G F
  rw [integral_add (integrable_g _ _ hb hb') ((integrable_g _ _ hb hb').const_mul a),
    intervalIntegral.integral_const_mul, integral_g _ _ hb hb', integral_g _ _ hb hb', neg_neg]

private lemma G_eq (a x : ℝ) (ha : 0 < a) :
    G a x = (1+a-a^x-a^(1-x))/x := by
  unfold G g
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]
  have he : Real.exp (Real.log a * (1-x)) = a * Real.exp (-Real.log a * x) := by
    rw [show Real.log a * (1-x) = Real.log a + -Real.log a*x by ring,
      Real.exp_add, Real.exp_log ha]
  rw [he]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_195585.main := by
  intro a δ ha hd hd'
  have h01 := G_int a 1 (by norm_num) le_rfl
  have hd1 : IntervalIntegrable (G a) volume δ 1 := by
    apply h01.mono_set
    rw [uIcc_of_le hd'.le, uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact Icc_subset_Icc_left hd.le
  have h0d := G_int a δ hd.le hd'.le
  have h0r := G_int a (1-δ) (by linarith) (by linarith)
  have hr : IntervalIntegrable (fun x => G a (1-x)) volume δ 1 := by
    convert (h0r.comp_sub_left 1).symm using 1 <;> ring
  have heq : (∫ x in δ..1, (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x))) =
      ∫ x in δ..1, G a x + G a (1-x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1:ℝ)] with x hx hx'
    rw [uIoc_of_le hd'.le] at hx'
    have hx0 : x ≠ 0 := (hd.trans hx'.1).ne'
    have hx1 : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hp : a^x * a^(1-x) = a := by
      rw [← Real.rpow_add ha, show x+(1-x)=1 by ring, Real.rpow_one]
    rw [G_eq _ _ ha, G_eq _ _ ha, show 1-(1-x)=x by ring]
    field_simp
    nlinarith [hp]
  rw [heq, integral_add hd1 hr, integral_comp_sub_left, sub_self,
    G_integral _ _ (by linarith) (by linarith)]
  have h := integral_add_adjacent_intervals h0d hd1
  rw [G_integral _ _ hd.le hd'.le, G_integral _ _ (by norm_num) le_rfl] at h
  change _ = F a 1 - F a δ + F a (1-δ)
  linarith
