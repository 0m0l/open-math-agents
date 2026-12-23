import OMAStatements.S_mo_269677
open OMA.S_mo_269677
theorem OMA.solution : type_of% @OMA.S_mo_269677.main := by
  have D (a b c e : ℝ) : dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, e] = √((a - c) ^ 2 + (b - e) ^ 2) := by
    simp [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  have E (f : ℝ → ℝ) (x y : ℝ) : kantorovichDist f x y = √((x - y) ^ 2 + (|f x| - |f y|) ^ 2) := by
    have S (g : EuclideanSpace ℝ (Fin 2) → ℝ) (a b : ℝ) : g !₂[a, b] + g !₂[a, -b] = g !₂[a, |b|] + g !₂[a, -|b|] := by
      rcases le_total 0 b with hb | hb <;> simp [abs_of_nonneg, abs_of_nonpos, hb, add_comm]
    refine IsGreatest.csSup_eq ⟨⟨fun u => dist (!₂[u 0, |u 1|] : EuclideanSpace ℝ (Fin 2)) !₂[y, |f y|], (LipschitzWith.dist_left _).comp (LipschitzWith.of_dist_le_mul (K := 1) fun u v => ?_) |>.weaken (by simp), ?_⟩, ?_⟩
    · simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, NNReal.coe_one, one_mul]
      refine Real.sqrt_le_sqrt ?_
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (u 1) (v 1)) 2
      rw [sq_abs, sq_abs] at this
      simp; linarith
    · simp [D]; exact (abs_of_nonneg (Real.sqrt_nonneg _)).symm
    · rintro _ ⟨g, hg, rfl⟩
      rw [S g x, S g y]
      have h1 := hg.dist_le_mul !₂[x, |f x|] !₂[y, |f y|]
      have h2 := hg.dist_le_mul !₂[x, -|f x|] !₂[y, -|f y|]
      simp only [D, Real.dist_eq, NNReal.coe_one, one_mul, show -|f x| - -|f y| = -(|f x| - |f y|) by ring, neg_sq] at h1 h2
      rw [abs_le] at *
      constructor <;> linarith
  have K (f : ℝ → ℝ) (x y L : ℝ) (hL : 1 ≤ L) : kantorovichDist f x y ≤ L * |x - y| ↔ |(|f x| - |f y|)| ≤ √(L ^ 2 - 1) * |x - y| := by
    rw [E, Real.sqrt_le_left (by positivity), ← Real.sqrt_sq_eq_abs (x - y), ← Real.sqrt_mul (by nlinarith), Real.le_sqrt (abs_nonneg _) (mul_nonneg (by nlinarith) (sq_nonneg _)), sq_abs, mul_pow, Real.sq_sqrt (sq_nonneg _)]
    constructor <;> intro <;> nlinarith
  have K1 (f : ℝ → ℝ) (x y : ℝ) : kantorovichDist f x y ≤ |x - y| ↔ |f x| = |f y| := by
    simpa [sub_eq_zero] using K f x y 1 le_rfl
  refine ⟨E, fun f A _ => forall₂_congr fun x _ => forall₂_congr fun y _ => K1 f x y, fun f => ⟨fun ⟨A, hA, hv, hl⟩ => ?_, fun ⟨c, hc⟩ => ⟨{x ∈ Set.Icc 0 1 | |f x| = c}, fun x hx => hx.1, MeasureTheory.measure_mono_null (fun x hx => by simp_all) hc, fun x hx y hy => (K1 f x y).2 (hx.2.trans hy.2.symm)⟩⟩, K, fun ⟨A, L, _, hv, hl⟩ => ?_⟩
  · obtain ⟨x, hx⟩ : A.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by simp [h] at hv
    exact ⟨|f x|, MeasureTheory.measure_mono_null (fun z (hz : z ∈ {z ∈ Set.Icc (0:ℝ) 1 | |f z| ≠ |f x|}) => Set.mem_sdiff_of_mem hz.1 fun hzA => hz.2 ((K1 f z x).1 (hl z hzA x hx))) hv⟩
  · have ex (a b : ℝ) (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) : ∃ x ∈ A, a < x ∧ x < b := by
      by_contra hn; push Not at hn
      have := MeasureTheory.measure_mono_null (show Set.Ioo a b ⊆ Set.Icc 0 1 \ A from fun z hz => Set.mem_sdiff_of_mem ⟨by linarith [hz.1], by linarith [hz.2]⟩ fun hzA => (hn z hzA hz.1).not_gt hz.2) hv
      simp [Real.volume_Ioo] at this; linarith
    have hε : 0 < 1 / (4 * (|L| + 1)) := by positivity
    have hε' : 1 / (4 * (|L| + 1)) ≤ 1 / 4 := by gcongr; linarith [abs_nonneg L]
    obtain ⟨x, hx, hx1, hx2⟩ := ex (1 / 2 - 1 / (4 * (|L| + 1))) (1 / 2) (by linarith) (by linarith) (by norm_num)
    obtain ⟨y, hy, hy1, hy2⟩ := ex (1 / 2) (1 / 2 + 1 / (4 * (|L| + 1))) (by norm_num) (by linarith) (by linarith)
    have := hl x hx y hy
    rw [E, Set.indicator_of_notMem (by simp; intro; linarith), Set.indicator_of_mem (by constructor <;> linarith)] at this
    have h4 : 4 * (|L| + 1) * (1 / (4 * (|L| + 1))) = 1 := by field_simp
    have : L * |x - y| ≤ |L| * (2 * (1 / (4 * (|L| + 1)))) := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; nlinarith [le_abs_self L, abs_nonneg L]
    have : 1 ≤ √((x - y) ^ 2 + (|(0:ℝ)| - |(1:ℝ)|) ^ 2) := Real.le_sqrt' one_pos |>.2 (by norm_num; positivity)
    nlinarith [abs_nonneg L]
