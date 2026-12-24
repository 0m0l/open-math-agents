import OMAStatements.S_mo_333226

open OMA.S_mo_333226

open Filter Topology

namespace OMA.P_mo_333226

lemma summ (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n => a n * x ^ n * f (x ^ n)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Summable.of_norm_bounded ((hs x hx).mul_right C) (fun n => ?_)
  have h1 : x ^ n ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hx.1 n, pow_le_one₀ hx.1 hx.2.le⟩
  have := hC _ h1
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (ha n), Real.norm_of_nonneg (pow_nonneg hx.1 n)]
  exact mul_le_mul_of_nonneg_left this (mul_nonneg (ha n) (pow_nonneg hx.1 n))

lemma diffb (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (f h : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (η : ℝ)
    (hfh : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - h t| ≤ η) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |∑' n, a n * x ^ n * f (x ^ n) - ∑' n, a n * x ^ n * h (x ^ n)| ≤ η * ∑' n, a n * x ^ n := by
  have sf := summ a ha hs f hf x hx
  have sh := summ a ha hs h hh x hx
  rw [← sf.tsum_sub sh, abs_le]
  have pt : ∀ n, -(η * (a n * x ^ n)) ≤ a n * x ^ n * f (x ^ n) - a n * x ^ n * h (x ^ n) ∧
      a n * x ^ n * f (x ^ n) - a n * x ^ n * h (x ^ n) ≤ η * (a n * x ^ n) := by
    intro n
    have h1 : x ^ n ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hx.1 n, pow_le_one₀ hx.1 hx.2.le⟩
    have hd := abs_le.mp (hfh _ h1)
    have hw : 0 ≤ a n * x ^ n := mul_nonneg (ha n) (pow_nonneg hx.1 n)
    constructor
    · nlinarith [mul_nonneg hw (by linarith [hd.1] : 0 ≤ f (x ^ n) - h (x ^ n) + η)]
    · nlinarith [mul_nonneg hw (by linarith [hd.2] : 0 ≤ η - (f (x ^ n) - h (x ^ n)))]
  constructor
  · have := Summable.tsum_le_tsum (fun n => (pt n).1) ((hs x hx).mul_left η).neg (sf.sub sh)
    rw [tsum_neg, tsum_mul_left] at this
    exact this
  · have := Summable.tsum_le_tsum (fun n => (pt n).2) (sf.sub sh) ((hs x hx).mul_left η)
    rw [tsum_mul_left] at this
    exact this

lemma mono (a : ℕ → ℝ) (L : ℝ)
    (hA : Filter.Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds L)) (k : ℕ) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i * (x ^ i) ^ k)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (L * ∫ t in (0 : ℝ)..1, t ^ k)) := by
  have hI : ∫ t in (0 : ℝ)..1, t ^ k = 1 / ((k : ℝ) + 1) := by
    rw [integral_pow]; simp
  rw [hI]
  have hy : Tendsto (fun x : ℝ => x ^ (k + 1)) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 1 (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]; constructor
    · have : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝 1) (𝓝 1) := by
        simpa using (continuous_pow (k + 1)).tendsto (1 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      exact pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero k)
  have h1 := hA.comp hy
  set G : ℝ → ℝ := fun x => ∑ i ∈ Finset.range (k + 1), x ^ i with hGdef
  have hG : Tendsto G (nhdsWithin 1 (Set.Iio 1)) (𝓝 ((k : ℝ) + 1)) := by
    have hc : Continuous G := by fun_prop
    have h := hc.tendsto 1
    have hG1 : G 1 = (k : ℝ) + 1 := by simp [G]
    rw [hG1] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 := (hG.inv₀ (by positivity)).mul h1
  rw [show L * (1 / ((k : ℝ) + 1)) = ((k : ℝ) + 1)⁻¹ * L by ring]
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  show (G x)⁻¹ * ((1 - x ^ (k + 1)) * ∑' i, a i * (x ^ (k + 1)) ^ i)
    = (1 - x) * ∑' i, a i * x ^ i * (x ^ i) ^ k
  have hGx : 0 < G x := by
    simp only [G]
    rw [Finset.sum_range_succ', pow_zero]
    have : 0 ≤ ∑ i ∈ Finset.range k, x ^ (i + 1) :=
      Finset.sum_nonneg (fun i _ => pow_nonneg hx.1.le _)
    linarith
  have hgeom : (1 - x ^ (k + 1)) = G x * (1 - x) := by
    have := geom_sum_mul x (k + 1)
    simp only [G]
    linarith
  have ht : ∀ i, a i * (x ^ (k + 1)) ^ i = a i * x ^ i * (x ^ i) ^ k := fun i => by ring
  rw [hgeom, tsum_congr ht]
  field_simp

lemma polyT (a : ℕ → ℝ) (L : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (hA : Filter.Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds L)) (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i))
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (L * ∫ t in (0 : ℝ)..1, p.eval t)) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    have hev : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1),
        (1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i) + (1 - x) * ∑' i, a i * x ^ i * q.eval (x ^ i)
        = (1 - x) * ∑' i, a i * x ^ i * (p + q).eval (x ^ i) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      simp only [Polynomial.eval_add, mul_add]
      rw [(summ a ha hs _ p.continuous.continuousOn x hx').tsum_add
        (summ a ha hs _ q.continuous.continuousOn x hx')]
      ring
    have hint : ∫ t in (0 : ℝ)..1, (p + q).eval t
        = (∫ t in (0 : ℝ)..1, p.eval t) + ∫ t in (0 : ℝ)..1, q.eval t := by
      simp only [Polynomial.eval_add]
      exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _)
    rw [hint, mul_add]
    exact (hp.add hq).congr' hev
  · intro n c
    have hm := (mono a L hA n).const_mul c
    simp only [Polynomial.eval_monomial]
    rw [intervalIntegral.integral_const_mul]
    convert hm using 1
    · funext x
      rw [mul_left_comm c, ← tsum_mul_left (a := c)]
      congr 1
      exact tsum_congr fun i => by ring
    · ring_nf

end OMA.P_mo_333226

open OMA.P_mo_333226 in
theorem OMA.solution : type_of% @OMA.S_mo_333226.main := by
  intro a L g ha hs hA hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL : 0 ≤ |L| := abs_nonneg L
  set η := ε / (2 * |L| + 3) with hηdef
  have hη : 0 < η := div_pos hε (by linarith)
  have hηε : η * (2 * |L| + 2) < ε := by
    rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg η hη
  have hP := polyT a L ha hs hA p
  have e1 := (Metric.tendsto_nhds.mp hP) η hη
  have e2 := (Metric.tendsto_nhds.mp hA) 1 one_pos
  have e3 : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), x ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have hgi : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    hg.intervalIntegrable_of_Icc zero_le_one
  have hpi : IntervalIntegrable (fun t => p.eval t) MeasureTheory.volume 0 1 :=
    p.continuous.intervalIntegrable _ _
  have hint : |(∫ t in (0 : ℝ)..1, p.eval t) - ∫ t in (0 : ℝ)..1, g t| ≤ η := by
    rw [← intervalIntegral.integral_sub hpi hgi]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := η) (f := fun t => p.eval t - g t) (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact (hp t (Set.Ioc_subset_Icc_self ht)).le)
    simpa using this
  filter_upwards [e1, e2, e3] with x h1 h2 h3
  have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨h3.1.le, h3.2⟩
  rw [Real.dist_eq] at h1 h2 ⊢
  have hd := diffb a ha hs g (fun t => p.eval t) hg p.continuous.continuousOn η
    (fun t ht => by rw [abs_sub_comm]; exact (hp t ht).le) x hx'
  have h1x : 0 < 1 - x := by linarith [h3.2]
  have hA1 : (1 - x) * ∑' i, a i * x ^ i < |L| + 1 := by
    have := (abs_lt.mp h2).2
    linarith [le_abs_self L]
  have hb1 : |(1 - x) * ∑' n, a n * x ^ n * g (x ^ n) - (1 - x) * ∑' n, a n * x ^ n * p.eval (x ^ n)|
      ≤ η * (|L| + 1) := by
    rw [← mul_sub, abs_mul, abs_of_pos h1x]
    calc (1 - x) * |∑' n, a n * x ^ n * g (x ^ n) - ∑' n, a n * x ^ n * p.eval (x ^ n)|
        ≤ (1 - x) * (η * ∑' n, a n * x ^ n) := mul_le_mul_of_nonneg_left hd h1x.le
      _ = η * ((1 - x) * ∑' n, a n * x ^ n) := by ring
      _ ≤ η * (|L| + 1) := mul_le_mul_of_nonneg_left hA1.le hη.le
  have hb3 : |L * (∫ t in (0 : ℝ)..1, p.eval t) - L * ∫ t in (0 : ℝ)..1, g t| ≤ |L| * η := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hint hL
  calc |(1 - x) * ∑' i, a i * x ^ i * g (x ^ i) - L * ∫ t in (0 : ℝ)..1, g t|
      ≤ |(1 - x) * ∑' n, a n * x ^ n * g (x ^ n) - (1 - x) * ∑' n, a n * x ^ n * p.eval (x ^ n)|
        + |(1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i) - L * ∫ t in (0 : ℝ)..1, p.eval t|
        + |L * (∫ t in (0 : ℝ)..1, p.eval t) - L * ∫ t in (0 : ℝ)..1, g t| := by
        have := abs_sub_le ((1 - x) * ∑' n, a n * x ^ n * g (x ^ n))
          ((1 - x) * ∑' n, a n * x ^ n * p.eval (x ^ n)) (L * ∫ t in (0 : ℝ)..1, g t)
        have := abs_sub_le ((1 - x) * ∑' n, a n * x ^ n * p.eval (x ^ n))
          (L * ∫ t in (0 : ℝ)..1, p.eval t) (L * ∫ t in (0 : ℝ)..1, g t)
        linarith
    _ < η * (|L| + 1) + η + |L| * η := by linarith
    _ = η * (2 * |L| + 2) := by ring
    _ < ε := hηε
