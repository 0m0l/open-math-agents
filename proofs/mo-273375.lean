import OMAStatements.S_mo_273375

open MeasureTheory Set
open OMA.S_mo_273375

/-- A positive lower bound gives a summable geometric majorant on the interval. -/
private lemma geometricIntegral {a : ℝ → ℝ} {w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1)
    (ha : Measurable a) (hb : ∀ x ∈ Ioc (0 : ℝ) 1, w ≤ a x ∧ a x ≤ 1) :
    HasSum (fun k : ℕ ↦ ∫ x in (0 : ℝ)..1, (1 - a x) ^ k)
      (∫ x in (0 : ℝ)..1, (a x)⁻¹) := by
  have hsum := hasSum_geometric_of_lt_one (sub_nonneg.mpr hw₁) (by linarith : 1 - w < 1)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ (1 - w) ^ k)
  · intro k
    exact (measurable_const.sub ha |>.pow_const k).aestronglyMeasurable
  · intro k
    refine ae_of_all _ fun x hx ↦ ?_
    have h := hb x (by simpa only [uIoc_of_le zero_le_one] using hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h.2) _)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h.2) (sub_le_sub_left h.1 _) _
  · exact ae_of_all _ fun _ _ ↦ hsum.summable
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun x hx ↦ ?_
    have h := hb x (by simpa only [uIoc_of_le zero_le_one] using hx)
    simpa only [sub_sub_cancel] using
      hasSum_geometric_of_lt_one (sub_nonneg.mpr h.2) (by linarith [hw.trans_le h.1])

/-- The binomial expansion expresses each integrated geometric term in moments. -/
private lemma momentSeries {z : ℝ → ℝ} {c w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1)
    (hz : Measurable z) (hi : ∀ j : ℕ, IntervalIntegrable (fun x ↦ z x ^ j) volume 0 1)
    (hb : ∀ x ∈ Ioc (0 : ℝ) 1, w ≤ c * z x ∧ c * z x ≤ 1) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * k.choose j * c ^ j * (∫ x in (0 : ℝ)..1, z x ^ j))
      (∫ x in (0 : ℝ)..1, (c * z x)⁻¹) := by
  convert geometricIntegral (a := fun x ↦ c * z x) hw hw₁ (measurable_const.mul hz) hb using 1
  funext k
  calc
    _ = ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * k.choose j * c ^ j) * z x ^ j := by
      rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hi j).const_mul _)]
      simp only [intervalIntegral.integral_const_mul]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      change (∑ j ∈ Finset.range (k + 1), _) = (1 - c * z x) ^ k
      rw [show 1 - c * z x = (-1 : ℝ) * (c * z x) + 1 by ring, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      simp only [one_pow, mul_one, mul_pow]
      ring

private lemma integrableMoments {z : ℝ → ℝ} {B : ℝ} (hz : Measurable z)
    (hb : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ z x ∧ z x ≤ B) (j : ℕ) :
    IntervalIntegrable (fun x ↦ z x ^ j) volume 0 1 := by
  refine (intervalIntegrable_const (c := B ^ j)).mono_fun' (hz.pow_const j).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := uIoc (0 : ℝ) 1) measurableSet_uIoc]
    with x hx
  have h := hb x (by simpa only [uIoc_of_le zero_le_one] using hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1 _)]
  exact pow_le_pow_left₀ h.1 h.2 _

theorem OMA.solution : type_of% @OMA.S_mo_273375.main := by
  intro n
  let w : ℝ := (2 / Real.pi) ^ (2 * n)
  let t (x : ℝ) := Real.pi * x / 2
  let p (x : ℝ) := (Real.sin (t x) / t x) ^ (2 * n)
  have hc : (2 : ℝ) / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 Real.two_le_pi
  have hw : 0 < w := by dsimp [w]; positivity
  have hw₁ : w ≤ 1 := pow_le_one₀ (by positivity) hc
  have hm : Measurable p := by dsimp [p, t]; fun_prop
  have hp (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : w ≤ p x ∧ p x ≤ 1 := by
    have ht : 0 < t x := by dsimp [t]; exact div_pos (mul_pos Real.pi_pos hx.1) zero_lt_two
    have ht₁ : t x ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le)
        zero_le_two
    have hl := (le_div_iff₀ ht).2 (Real.mul_le_sin ht.le ht₁)
    have hu := (div_le_one ht).2 (Real.sin_le ht.le)
    have hq : 0 ≤ (2 : ℝ) / Real.pi := by positivity
    exact ⟨pow_le_pow_left₀ hq hl _, pow_le_one₀ (hq.trans hl) hu⟩
  have momentNeg (j : ℕ) : f (-(n : ℤ) * j) = ∫ x in (0 : ℝ)..1, p x ^ j := by
    unfold f
    apply intervalIntegral.integral_congr
    intro x _
    change (t x / Real.sin (t x)) ^ (2 * (-(n : ℤ) * j)) = p x ^ j
    rw [show 2 * (-(n : ℤ) * (j : ℤ)) = -((2 * n * j : ℕ) : ℤ) by push_cast; ring]
    rw [zpow_neg, zpow_natCast, ← inv_pow, pow_mul]
    simp only [p, t, inv_div]
  have momentPos (j : ℕ) : f ((n : ℤ) * j) = ∫ x in (0 : ℝ)..1, (p x)⁻¹ ^ j := by
    unfold f
    apply intervalIntegral.integral_congr
    intro x _
    change (t x / Real.sin (t x)) ^ (2 * ((n : ℤ) * j)) = (p x)⁻¹ ^ j
    rw [show 2 * ((n : ℤ) * (j : ℤ)) = ((2 * n * j : ℕ) : ℤ) by push_cast; ring]
    rw [zpow_natCast, pow_mul]
    simp only [p, t, ← inv_pow, inv_div]
  have targetPos : f n = ∫ x in (0 : ℝ)..1, (p x)⁻¹ := by simpa using momentPos 1
  have targetNeg : f (-(n : ℤ)) = ∫ x in (0 : ℝ)..1, p x := by simpa using momentNeg 1
  have hi := integrableMoments hm (fun x hx ↦ ⟨hw.le.trans (hp x hx).1, (hp x hx).2⟩)
  have hiInv := integrableMoments hm.inv (fun x hx ↦
    ⟨inv_nonneg.mpr (hw.le.trans (hp x hx).1), inv_anti₀ hw (hp x hx).1⟩)
  have hb (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      w ≤ w * (p x)⁻¹ ∧ w * (p x)⁻¹ ≤ 1 := by
    have h := hp x hx
    have hpos := hw.trans_le h.1
    exact ⟨by simpa using mul_le_mul_of_nonneg_left ((one_le_inv₀ hpos).2 h.2) hw.le,
      (mul_inv_le_iff₀ hpos).2 (by simpa using h.1)⟩
  constructor
  · have hs := momentSeries (c := 1) hw hw₁ hm hi (fun x hx ↦ by simpa using hp x hx)
    simpa only [one_pow, mul_one, one_mul, ← momentNeg, ← targetPos] using hs
  · have hs := (momentSeries (z := fun x ↦ (p x)⁻¹) hw hw₁ hm.inv hiInv hb).mul_left w
    have hvalue : w * (∫ x in (0 : ℝ)..1, (w * (p x)⁻¹)⁻¹) = f (-(n : ℤ)) := by
      rw [targetNeg, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      change w * (w * (p x)⁻¹)⁻¹ = p x
      rw [mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel₀ hw.ne', mul_one]
    simpa only [← momentPos, hvalue] using hs
