import OMAStatements.S_mo_383289

open Set MeasureTheory Metric OMA.S_mo_383289

theorem OMA.solution : type_of% @OMA.S_mo_383289.main := by
  intro d n _ _ Ω _ μ _ X b hX hb p hp hr t ht
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (sub_le_self _ hp.1)
  set r := Real.sqrt (1 - t ^ 2)
  have hrp : 0 < r := Real.sqrt_pos.2 (by nlinarith [ht.1])
  let B (a : ℝ) := closedBall (EuclideanSpace.single (0 : Fin d) a) r
  let A (i : Fin n) := X i ⁻¹' {x : E d | t < |x 0|}
  have hB (a : ℝ) : volume.real (B a) = r ^ d * volume.real (closedBall (0 : E d) 1) := by
    simp [B, Measure.real, EuclideanSpace.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hrp.le]
  have hA (i : Fin n) : μ.real (A i) ≤ 2 * r ^ d := by
    rw [hX i _ (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) 0).abs).measurableSet]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    have sub : {x : E d | t < |x 0|} ∩ closedBall 0 1 ⊆ B t ∪ B (-t) := by
      rintro x ⟨hx, hb⟩
      have hcap (a : ℝ) (ha : a ^ 2 = t ^ 2) (hax : t ^ 2 ≤ a * x 0) : x ∈ B a := by
        rw [mem_closedBall, dist_eq_norm]
        refine Real.le_sqrt_of_sq_le ?_
        rw [norm_sub_sq_real, EuclideanSpace.inner_single_right]
        simp [EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
        have : ‖x‖ ≤ 1 := by simpa using hb
        nlinarith [norm_nonneg x]
      rcases lt_abs.1 (show t < |x 0| from hx) with h | h
      · exact Or.inl (hcap t rfl (by nlinarith [ht.1]))
      · exact Or.inr (hcap (-t) (by ring) (by nlinarith [ht.1]))
    refine (measureReal_mono sub (measure_union_ne_top measure_closedBall_lt_top.ne
      measure_closedBall_lt_top.ne)).trans ((measureReal_union_le _ _).trans ?_)
    rw [hB, hB]; linarith
  have inc : {w | t < |b w|} ⊆ {w | Disjoint (convexHull ℝ (range (X · w))) {z | z 0 = b w}} ∪ ⋃ i, A i := by
    intro w hw
    by_contra h
    simp only [mem_union, mem_iUnion, not_or, not_exists, not_disjoint_iff, mem_ofPred_eq, A,
      mem_preimage, not_lt] at h
    obtain ⟨⟨z, hz, hzb⟩, hA⟩ := h
    have hzt : |z 0| ≤ t := convexHull_min (t := {y : E d | |y 0| ≤ t})
      (by rintro _ ⟨i, rfl⟩; exact hA i)
      (fun x hx y hy a c ha hc hac => show |a * x 0 + c * y 0| ≤ t from
        (abs_add_le _ _).trans <| by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
          nlinarith [show |x 0| ≤ t from hx, show |y 0| ≤ t from hy]) hz
    exact not_lt_of_ge (hzb ▸ hzt) hw
  have H := (measureReal_mono inc (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  rw [hb _ ⟨ht.1.le, ht1.le⟩] at H
  have K := (measureReal_iUnion_fintype_le A).trans (Finset.sum_le_sum fun i _ => hA i)
  simp at K
  exact (div_le_iff₀ (by positivity)).2 (by linarith)
