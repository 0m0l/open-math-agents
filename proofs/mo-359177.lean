import OMAStatements.S_mo_359177

open OMA.S_mo_359177 NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_359177.main := by
  have sd {A : Type} [MetricSpace A] (x y : WithLp 1 (ℝ × A)) :
      dist x y = |x.fst - y.fst| + dist x.snd y.snd := by
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]; simp [Real.dist_eq]
  refine ⟨⟨WithLp 1 (ℝ × ℤ), inferInstance, inferInstance, ?_, ?_⟩,
    ⟨ℝ≥0, inferInstance, inferInstance, ?_, ?_⟩⟩
  · intro x y r _ h
    let t := r - dist x y
    have ht : 0 < t := sub_pos.2 h
    have he := sd x y
    by_cases hxy : x.fst ≤ y.fst
    · let z : WithLp 1 (ℝ × ℤ) := WithLp.toLp 1 (y.fst + t, y.snd)
      have hyz : dist y z = t := by
        rw [sd]; change |y.fst - (y.fst + t)| + dist y.snd y.snd = t
        rw [dist_self, add_zero, abs_of_nonpos (by linarith)]; ring
      have hxz : dist x z = r := by
        rw [sd]; change |x.fst - (y.fst + t)| + dist x.snd y.snd = r
        rw [abs_of_nonpos (by linarith)]
        rw [abs_of_nonpos (sub_nonpos.2 hxy)] at he; dsimp [t]; linarith
      exact ⟨z, by rw [hyz, hxz]; exact add_sub_cancel _ _, hxz⟩
    · let z : WithLp 1 (ℝ × ℤ) := WithLp.toLp 1 (y.fst - t, y.snd)
      have hyz : dist y z = t := by
        rw [sd]; change |y.fst - (y.fst - t)| + dist y.snd y.snd = t
        rw [dist_self, add_zero, abs_of_nonneg (by linarith)]; ring
      have hxz : dist x z = r := by
        rw [sd]; change |x.fst - (y.fst - t)| + dist x.snd y.snd = r
        rw [abs_of_nonneg (by linarith)]
        rw [abs_of_nonneg (by linarith : 0 ≤ x.fst - y.fst)] at he; dsimp [t]; linarith
      exact ⟨z, by rw [hyz, hxz]; exact add_sub_cancel _ _, hxz⟩
  · intro h
    let x : WithLp 1 (ℝ × ℤ) := WithLp.toLp 1 (0, 0)
    let y : WithLp 1 (ℝ × ℤ) := WithLp.toLp 1 (0, 1)
    obtain ⟨z, hzx, hzy, hz⟩ := h x y (fun he => by have := congrArg (·.snd) he; norm_num [x, y] at this)
    simp [sd, Int.dist_eq, x, y, abs_neg] at hz
    by_cases hs : z.snd ≤ 0
    · have hr : (z.snd : ℝ) ≤ 0 := by exact_mod_cast hs
      rw [abs_of_nonpos hr, abs_of_nonpos (by linarith : (z.snd : ℝ) - 1 ≤ 0)] at hz
      have ha : |z.fst| = 0 := by linarith [abs_nonneg z.fst]
      have hb : (z.snd : ℝ) = 0 := by linarith [abs_nonneg z.fst]
      exact hzx (WithLp.ofLp_injective 1 (Prod.ext (abs_eq_zero.1 ha) (by exact_mod_cast hb)))
    · have hr : (1 : ℝ) ≤ z.snd := by exact_mod_cast (by omega : 1 ≤ z.snd)
      rw [abs_of_nonneg (by linarith : 0 ≤ (z.snd : ℝ)), abs_of_nonneg (sub_nonneg.2 hr)] at hz
      have ha : |z.fst| = 0 := by linarith [abs_nonneg z.fst]
      have hb : (z.snd : ℝ) = 1 := by linarith [abs_nonneg z.fst]
      exact hzy (WithLp.ofLp_injective 1 (Prod.ext (abs_eq_zero.1 ha) (by exact_mod_cast hb)))
  · intro x y hxy
    let z : ℝ≥0 := (x + y) / 2
    have hz : (z : ℝ) = ((x : ℝ) + y) / 2 := by simp [z]
    have hc : (x : ℝ) ≠ y := fun h => hxy (Subtype.ext h)
    refine ⟨z, fun h => hc (by have := congrArg NNReal.toReal h; linarith),
      fun h => hc (by have := congrArg NNReal.toReal h; linarith), ?_⟩
    change |(x : ℝ) - z| + |(z : ℝ) - y| = |(x : ℝ) - y|
    rcases le_total (x : ℝ) y with h | h
    · rw [abs_of_nonpos (by linarith : (x : ℝ) - z ≤ 0), abs_of_nonpos (by linarith : (z : ℝ) - y ≤ 0),
        abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ (x : ℝ) - z), abs_of_nonneg (by linarith : 0 ≤ (z : ℝ) - y),
        abs_of_nonneg (sub_nonneg.2 h)]; ring
  · intro h
    have h10 : dist (1 : ℝ≥0) 0 = 1 := by change |(1 : ℝ) - 0| = 1; norm_num
    obtain ⟨z, hz1, hz2⟩ := h 1 0 2 (by norm_num) (by rw [h10]; norm_num)
    rw [h10, hz2] at hz1
    change 1 + |(0 : ℝ) - z| = 2 at hz1
    change |(1 : ℝ) - z| = 2 at hz2
    rw [zero_sub, abs_neg, abs_of_nonneg (NNReal.coe_nonneg z)] at hz1
    rw [show (z : ℝ) = 1 by linarith, sub_self, abs_zero] at hz2
    norm_num at hz2
