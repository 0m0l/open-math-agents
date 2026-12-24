import OMAReductions.R_mo_257697_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_257697

private lemma extend_from_small_distances {V W : Type} [MetricSpace V] [MetricSpace W]
    (f : V → W) (C δ : ℝ) (hδ : 0 < δ)
    (hm : ∀ x y : V, ∃ z : V, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2)
    (hl : ∀ x y : V, dist x y < δ → dist (f x) (f y) ≤ C * dist x y) :
    ∀ x y : V, dist (f x) (f y) ≤ C * dist x y := by
  have step (k : ℕ) : ∀ x y : V, dist x y < δ * 2 ^ k →
      dist (f x) (f y) ≤ C * dist x y := by
    induction k with
    | zero => simpa using hl
    | succ k ih =>
      intro x y hxy
      obtain ⟨z, hxz, hzy⟩ := hm x y
      rw [pow_succ, ← mul_assoc] at hxy
      have hh : dist x y / 2 < δ * 2 ^ k := (div_lt_iff₀ (by norm_num)).2 hxy
      calc
        dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
        _ ≤ C * dist x z + C * dist z y := add_le_add
          (ih x z (hxz ▸ hh)) (ih z y (hzy ▸ hh))
        _ = C * dist x y := by rw [hxz, hzy]; ring
  intro x y
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist x y / δ) (show (1 : ℝ) < 2 by norm_num)
  exact step k x y (by simpa only [mul_comm] using (div_lt_iff₀ hδ).1 hk)

private lemma scaled_chart_norm {n : ℕ} {g h : Coefficients n} {p v : Point n}
    {c : ℝ} (hc : 0 ≤ c) (heq : h p = c • g p) :
    normAt h p v = Real.sqrt c * normAt g p v := by
  unfold normAt
  rw [heq, ← Real.sqrt_mul hc]
  congr 1
  simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc]

-- Compare in a common chart, then pass from the local estimate to all pairs
-- by repeated subdivision at exact midpoints of the initial metric.
theorem OMA.solution : OMA.R_mo_257697_R1.H1 := by
  classical
  intro n X _ A T g hA hT hscale Y _ _ hY t ht
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
  obtain ⟨hm, F, hF⟩ := hY 0 h0
  obtain ⟨_, G, hG⟩ := hY t ht
  let c : ℝ := 1 - t / T
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_iff₀ hT).2 (by simpa using ht.2.le))
  let f : Y 0 → Y t := fun x => G (F.symm x)
  have local_comparison (a : X) : ∃ U : Set (Y 0), IsOpen U ∧ F a ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ 4 * Real.sqrt c * dist x y := by
    have ha : a ∈ (A a).source := hA.1 a
    obtain ⟨U, hU, haU, _, hUcmp⟩ := hF a a ha 1 zero_lt_one
    obtain ⟨V, hV, haV, _, hVcmp⟩ := hG a a ha 1 zero_lt_one
    refine ⟨F.symm ⁻¹' (U ∩ V), (hU.inter hV).preimage F.symm.continuous, ?_, ?_⟩
    · change F.symm (F a) ∈ U ∩ V
      rw [F.symm_apply_apply]
      exact ⟨haU, haV⟩
    · intro x hx y hy
      change F.symm x ∈ U ∩ V at hx
      change F.symm y ∈ U ∩ V at hy
      have hbase := (hUcmp (F.symm x) hx.1 (F.symm y) hy.1).2
      have htime := (hVcmp (F.symm x) hx.2 (F.symm y) hy.2).1
      rw [F.apply_symm_apply, F.apply_symm_apply] at hbase
      have hnorm := scaled_chart_norm (v := A a (F.symm x) - A a (F.symm y)) hc
        (hscale t ht a (A a a) ((A a).map_source ha))
      rw [hnorm] at htime
      calc
        dist (f x) (f y) ≤ (1 + 1) * (Real.sqrt c *
            normAt (g 0 a) (A a a) (A a (F.symm x) - A a (F.symm y))) := htime
        _ ≤ (1 + 1) * (Real.sqrt c * ((1 + 1) * dist x y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg c))
            (by norm_num)
        _ = 4 * Real.sqrt c * dist x y := by ring
  choose U hU hmem hcmp using local_comparison
  have hcover : (Set.univ : Set (Y 0)) ⊆ ⋃ a, U a := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨F.symm x, by simpa only [F.apply_symm_apply] using hmem (F.symm x)⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  have hglobal := extend_from_small_distances f (4 * Real.sqrt c) δ hδ hm (by
    intro x y hxy
    obtain ⟨a, ha⟩ := hball x (Set.mem_univ x)
    exact hcmp a x (ha (Metric.mem_ball_self hδ)) y (ha (by simpa [dist_comm] using hxy)))
  refine Metric.diam_le_of_forall_dist_le
    (by positivity : 0 ≤ 4 * Real.sqrt c * Metric.diam (Set.univ : Set (Y 0))) ?_
  intro x _ y _
  let u := F (G.symm x)
  let v := F (G.symm y)
  have hu : f u = x := by simp [f, u]
  have hv : f v = y := by simp [f, v]
  calc
    dist x y = dist (f u) (f v) := by rw [hu, hv]
    _ ≤ 4 * Real.sqrt c * dist u v := hglobal u v
    _ ≤ 4 * Real.sqrt c * Metric.diam (Set.univ : Set (Y 0)) :=
      mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ u) (Set.mem_univ v))
        (by positivity)
