import OMAStatements.S_arxiv_2004_04538

open Filter Set
open scoped Topology ENNReal

namespace OMA.Disproof_arxiv_2004_04538

open OMA.S_arxiv_2004_04538

private noncomputable def pt (a b : ℝ) : Point 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma pt_apply_0 (a b : ℝ) : pt a b 0 = a := rfl
private lemma pt_apply_1 (a b : ℝ) : pt a b 1 = b := rfl

private lemma pt_sub (a b c d : ℝ) : pt a b - pt c d = pt (a - c) (b - d) := by
  ext i
  fin_cases i <;> simp [pt]

private lemma norm_pt (a b : ℝ) : ‖pt a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, pt, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_pt (a b : ℝ) : ‖pt a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_pt, Real.sq_sqrt (by positivity)]

private noncomputable def cex : Fin 4 → Point 2
  | 0 => pt 0 0
  | 1 => pt (-25) 0
  | 2 => pt 17 144
  | 3 => pt 17 (-144)

private lemma cex_injective : Function.Injective cex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       have h0 := congrArg (fun v => v 0) h
       have h1 := congrArg (fun v => v 1) h
       simp [cex, pt] at h0 h1
       try norm_num at h0 h1)

private lemma y_mem_sphere : pt 1 0 ∈ Metric.sphere (0 : Point 2) 1 := by
  simp [norm_pt]

private lemma ray_pt (a b c d : ℝ) (r : ℝ) (hr : 0 ≤ r) (hsq : (c - a) ^ 2 + (d - b) ^ 2 = r ^ 2) :
    ray (pt a b) (pt c d) = pt ((c - a) / r) ((d - b) / r) := by
  rw [ray, pt_sub, norm_pt, hsq, Real.sqrt_sq hr]
  ext i
  fin_cases i <;> simp [pt, div_eq_inv_mul]

private lemma weight_cex_0 : weight cex (pt 1 0) 0 = 262144 / 21025 := by
  rw [weight]
  have h1 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  rw [h1]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
  simp only [cex]
  rw [ray_pt 0 0 (-25) 0 25 (by norm_num) (by norm_num)]
  rw [ray_pt 0 0 17 144 145 (by norm_num) (by norm_num)]
  rw [ray_pt 0 0 17 (-144) 145 (by norm_num) (by norm_num)]
  simp only [pt_sub, norm_sq_pt]
  norm_num

private lemma weight_cex_1 : weight cex (pt 1 0) 1 = 0 := by
  rw [weight]
  have hmem : (0 : Fin 4) ∈ Finset.univ.erase (1 : Fin 4) := by decide
  rw [← Finset.mul_prod_erase _ _ hmem]
  simp only [cex]
  rw [ray_pt (-25) 0 0 0 25 (by norm_num) (by norm_num)]
  simp only [pt_sub, norm_sq_pt]
  norm_num

private lemma weight_cex_2 : weight cex (pt 1 0) 2 = 41472 / 3625 := by
  rw [weight]
  have h1 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  rw [h1]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
  simp only [cex]
  rw [ray_pt 17 144 0 0 145 (by norm_num) (by norm_num)]
  rw [ray_pt 17 144 (-25) 0 150 (by norm_num) (by norm_num)]
  rw [ray_pt 17 144 17 (-144) 288 (by norm_num) (by norm_num)]
  simp only [pt_sub, norm_sq_pt]
  norm_num

private lemma weight_cex_3 : weight cex (pt 1 0) 3 = 41472 / 3625 := by
  rw [weight]
  have h1 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  rw [h1]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
  simp only [cex]
  rw [ray_pt 17 (-144) 0 0 145 (by norm_num) (by norm_num)]
  rw [ray_pt 17 (-144) (-25) 0 150 (by norm_num) (by norm_num)]
  rw [ray_pt 17 (-144) 17 144 288 (by norm_num) (by norm_num)]
  simp only [pt_sub, norm_sq_pt]
  norm_num

private lemma ball_subset_hull :
    Metric.ball (0 : Point 2) 1 ⊆ convexHull ℝ (Set.range cex) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz0 : |z 0| < 1 := lt_of_le_of_lt (PiLp.norm_apply_le z 0) hz
  have hz1 : |z 1| < 1 := lt_of_le_of_lt (PiLp.norm_apply_le z 1) hz
  have h0_lo : -1 < z 0 := (abs_lt.mp hz0).1
  have h0_hi : z 0 < 1 := (abs_lt.mp hz0).2
  have h1_lo : -1 < z 1 := (abs_lt.mp hz1).1
  have h1_hi : z 1 < 1 := (abs_lt.mp hz1).2
  let t : Fin 4 → ℝ := fun i => match i with
    | 0 => 0
    | 1 => (17 - z 0) / 42
    | 2 => (z 0 + 25) / 84 + z 1 / 288
    | 3 => (z 0 + 25) / 84 - z 1 / 288
  have ht_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ t i := by
    intro i _
    fin_cases i <;> dsimp [t] <;> linarith
  have ht_sum : ∑ i : Fin 4, t i = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [t]
    ring
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 4)), cex i ∈ convexHull ℝ (Set.range cex) := by
    intro i _
    exact subset_convexHull ℝ (Set.range cex) ⟨i, rfl⟩
  have hcomb : ∑ i : Fin 4, t i • cex i ∈ convexHull ℝ (Set.range cex) :=
    (convex_convexHull ℝ (Set.range cex)).sum_mem ht_nonneg ht_sum hmem
  convert hcomb using 1
  ext k
  fin_cases k
  · simp [Fin.sum_univ_four, t, cex, pt]
    ring
  · simp [Fin.sum_univ_four, t, cex, pt]
    ring

private lemma approx_tendsto_zero :
    Tendsto (fun m : ℕ => approximation cex m (pt 1 0)) atTop (𝓝 0) := by
  let w0 : ℝ := 262144 / 21025
  let w2 : ℝ := 41472 / 3625
  have hw0_pos : 0 < w0 := by norm_num [w0]
  have hw2_nonneg : 0 ≤ w2 := by norm_num [w2]
  have hratio : w2 / w0 < 1 := by norm_num [w0, w2]
  have hratio_nonneg : 0 ≤ w2 / w0 := div_nonneg hw2_nonneg hw0_pos.le
  have ht_pow : Tendsto (fun m : ℕ => (w2 / w0) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio
  have hnorm : ∀ m : ℕ, 1 ≤ m → ‖approximation cex m (pt 1 0)‖ ≤ 34 * (w2 / w0) ^ m := by
    intro m hm
    rw [approximation, Fin.sum_univ_four, Fin.sum_univ_four]
    rw [weight_cex_0, weight_cex_1, weight_cex_2, weight_cex_3]
    have hz0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    change ‖(w0 ^ m + (0 : ℝ) ^ m + w2 ^ m + w2 ^ m)⁻¹ •
      (w0 ^ m • cex 0 + (0 : ℝ) ^ m • cex 1 + w2 ^ m • cex 2 + w2 ^ m • cex 3)‖ ≤ _
    rw [hz0, add_zero, zero_smul, add_zero]
    have hsum_pos : 0 < w0 ^ m + w2 ^ m + w2 ^ m := by positivity
    have hpt : w0 ^ m • cex 0 + w2 ^ m • cex 2 + w2 ^ m • cex 3 =
        (w2 ^ m * 34) • pt 1 0 := by
      ext k
      fin_cases k <;> (simp [cex, pt]; try ring)
    rw [hpt, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpt_norm : ‖pt 1 0‖ = 1 := by simp [norm_pt]
    rw [hpt_norm, mul_one, inv_mul_eq_div]
    have hw0m_pos : 0 < w0 ^ m := pow_pos hw0_pos m
    rw [div_pow w2 w0 m, mul_div_assoc', div_le_div_iff₀ hsum_pos hw0m_pos]
    nlinarith [pow_nonneg hw2_nonneg m]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨1, hnorm⟩) ?_
  simpa using ht_pow.const_mul 34

end OMA.Disproof_arxiv_2004_04538

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_04538.main) := by
  intro hmain
  have h := hmain 4 2 (by norm_num) (by norm_num)
    OMA.Disproof_arxiv_2004_04538.cex
    OMA.Disproof_arxiv_2004_04538.cex_injective
  have h1 : ∀ᶠ m in Filter.atTop,
      Metric.hausdorffEDist
        (OMA.S_arxiv_2004_04538.approximation OMA.Disproof_arxiv_2004_04538.cex m ''
          Metric.sphere 0 1)
        (frontier (convexHull ℝ (Set.range OMA.Disproof_arxiv_2004_04538.cex))) < (1 / 2 : ℝ≥0∞) :=
    h (Iio_mem_nhds (by norm_num))
  have h2 : ∀ᶠ m in Filter.atTop,
      dist (OMA.S_arxiv_2004_04538.approximation OMA.Disproof_arxiv_2004_04538.cex m
        (OMA.Disproof_arxiv_2004_04538.pt 1 0)) 0 < 1 / 2 := by
    have ht := OMA.Disproof_arxiv_2004_04538.approx_tendsto_zero
    rw [Metric.tendsto_atTop] at ht
    exact eventually_atTop.mpr (ht (1 / 2) (by norm_num))
  obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
  have hball_int : Metric.ball (0 : OMA.S_arxiv_2004_04538.Point 2) 1 ⊆
      interior (convexHull ℝ (Set.range OMA.Disproof_arxiv_2004_04538.cex)) :=
    interior_maximal OMA.Disproof_arxiv_2004_04538.ball_subset_hull Metric.isOpen_ball
  have hinf : (1 / 2 : ℝ≥0∞) ≤ Metric.infEDist
      (OMA.S_arxiv_2004_04538.approximation OMA.Disproof_arxiv_2004_04538.cex m
        (OMA.Disproof_arxiv_2004_04538.pt 1 0))
      (frontier (convexHull ℝ (Set.range OMA.Disproof_arxiv_2004_04538.cex))) := by
    rw [Metric.le_infEDist]
    intro z hz
    have hz_not_ball : z ∉ Metric.ball (0 : OMA.S_arxiv_2004_04538.Point 2) 1 :=
      fun hzb => hz.2 (hball_int hzb)
    rw [Metric.mem_ball, not_lt] at hz_not_ball
    have htri : (1 : ℝ) ≤ dist (OMA.S_arxiv_2004_04538.approximation
        OMA.Disproof_arxiv_2004_04538.cex m (OMA.Disproof_arxiv_2004_04538.pt 1 0)) z +
        dist (OMA.S_arxiv_2004_04538.approximation OMA.Disproof_arxiv_2004_04538.cex m
          (OMA.Disproof_arxiv_2004_04538.pt 1 0)) 0 :=
      hz_not_ball.trans (dist_triangle_left _ _ _)
    have hdist : 1 / 2 ≤ dist (OMA.S_arxiv_2004_04538.approximation
        OMA.Disproof_arxiv_2004_04538.cex m (OMA.Disproof_arxiv_2004_04538.pt 1 0)) z := by
      linarith
    rw [edist_dist]
    have h_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h_eq]
    exact ENNReal.ofReal_le_ofReal hdist
  have hhd : (1 / 2 : ℝ≥0∞) ≤ Metric.hausdorffEDist
      (OMA.S_arxiv_2004_04538.approximation OMA.Disproof_arxiv_2004_04538.cex m ''
        Metric.sphere 0 1)
      (frontier (convexHull ℝ (Set.range OMA.Disproof_arxiv_2004_04538.cex))) := by
    refine le_trans hinf ?_
    exact Metric.infEDist_le_hausdorffEDist_of_mem
      ⟨OMA.Disproof_arxiv_2004_04538.pt 1 0,
        OMA.Disproof_arxiv_2004_04538.y_mem_sphere, rfl⟩
  exact absurd (lt_of_le_of_lt hhd hm1) (lt_irrefl _)
