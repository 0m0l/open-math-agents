import OMAStatements.S_mo_46922


/-!
A bounded square-integrable normal velocity on a line whose perturbed graphs
have infinite one-dimensional Hausdorff measure for every nonzero parameter.
-/

namespace SquareIntegrableNormalGraph

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable def left (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

def cell (n : ℕ) : Set ℝ := Ico (left n) (2 * left n)

theorem left_pos (n : ℕ) : 0 < left n := by unfold left; positivity

theorem two_left_le {m n : ℕ} (hmn : m < n) : 2 * left n ≤ left m := by
  have h := pow_le_pow_of_le_one (show 0 ≤ (1 : ℝ) / 2 by norm_num)
    (show (1 : ℝ) / 2 ≤ 1 by norm_num) (show m + 1 ≤ n by omega)
  unfold left
  rw [pow_succ]
  linarith

theorem cell_disjoint : Pairwise (Disjoint on cell) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro x hm hn
  change left m ≤ x ∧ x < 2 * left m at hm
  change left n ≤ x ∧ x < 2 * left n at hn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (not_lt_of_ge (two_left_le h)) (hm.1.trans_lt hn.2)
  · exact (not_lt_of_ge (two_left_le h)) (hn.1.trans_lt hm.2)

noncomputable def slope (n : ℕ) (x : ℝ) : ℝ := (x - left n) / left n

noncomputable def velocity (x : ℝ) : ℝ :=
  ∑' n : ℕ, (cell n).indicator (slope n) x

theorem velocity_on_cell {n : ℕ} {x : ℝ} (hx : x ∈ cell n) :
    velocity x = slope n x := by
  unfold velocity
  rw [tsum_eq_single n, indicator_of_mem hx]
  intro m hm
  exact indicator_of_notMem (fun hx' => Set.disjoint_left.mp (cell_disjoint hm) hx' hx) _

theorem velocity_outside {x : ℝ} (hx : x ∉ ⋃ n, cell n) : velocity x = 0 := by
  unfold velocity
  have h (n : ℕ) : x ∉ cell n := fun h => hx (mem_iUnion_of_mem n h)
  simp [indicator_of_notMem (h _)]

theorem measurable_velocity : Measurable velocity := by
  unfold velocity
  apply Measurable.tsum
  intro n
  exact ((measurable_id.sub measurable_const).div_const _).indicator measurableSet_Ico

theorem velocity_bounded (x : ℝ) : 0 ≤ velocity x ∧ velocity x ≤ 1 := by
  by_cases hx : x ∈ ⋃ n, cell n
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    rw [velocity_on_cell hn]
    change left n ≤ x ∧ x < 2 * left n at hn
    unfold slope
    exact ⟨div_nonneg (sub_nonneg.mpr hn.1) (left_pos n).le,
      (div_le_iff₀ (left_pos n)).2 (by linarith [hn.2])⟩
  · simp [velocity_outside hx]

theorem cell_subset (n : ℕ) : cell n ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  change left n ≤ x ∧ x < 2 * left n at hx
  have h := pow_le_one₀ (show 0 ≤ (1 : ℝ) / 2 by norm_num)
    (show (1 : ℝ) / 2 ≤ 1 by norm_num) (n := n)
  have hb : 2 * left n ≤ 1 := by unfold left; rw [pow_succ]; linarith
  exact ⟨(left_pos n).le.trans hx.1, hx.2.le.trans hb⟩

theorem velocity_square_integrable : Integrable (fun x => velocity x ^ 2) := by
  have hs : support (fun x => velocity x ^ 2) ⊆ Icc (0 : ℝ) 1 := by
    intro x h
    by_contra hn
    have hv : x ∉ ⋃ n, cell n := by
      intro hi
      obtain ⟨n, hy⟩ := mem_iUnion.mp hi
      exact hn (cell_subset n hy)
    exact h (by simp [velocity_outside hv])
  apply (integrableOn_iff_integrable_of_support_subset hs).1
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  apply hi.mono' (measurable_velocity.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (velocity_bounded x).1 (velocity_bounded x).2

noncomputable def teeth (s : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  segment ℝ (left n, 0) (3 * left n / 2, s / 2)

theorem tooth_mem_graph {s : ℝ} {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ teeth s n) :
    p.1 ∈ cell n ∧ p.2 = s * velocity p.1 := by
  unfold teeth at hp
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have hcoord (i : ℕ) : 0 < left i := left_pos _
  have ht1 : left n ≤ (1 - t) * left n + t * (3 * left n / 2) := by
    nlinarith [mul_nonneg ht.1 (hcoord n).le]
  have ht2 : (1 - t) * left n + t * (3 * left n / 2) < 2 * left n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (hcoord n).le, hcoord n]
  have hp1 : (AffineMap.lineMap (k := ℝ) (left n, (0 : ℝ)) (3 * left n / 2, s / 2) t).1 ∈ cell n := by
    simpa [AffineMap.lineMap_apply_module] using (show (1 - t) * left n +
      t * (3 * left n / 2) ∈ cell n from ⟨ht1, ht2⟩)
  refine ⟨hp1, ?_⟩
  rw [velocity_on_cell hp1]
  simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, slope]
  field_simp [(left_pos n).ne']
  ring

theorem hausdorffMeasure_normalGraph_eq_top {s : ℝ} (hs : s ≠ 0) :
    μH[1] {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = s * velocity p.1} = ⊤ := by
  have hd : Pairwise (Disjoint on teeth s) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro p hm hn
    exact Set.disjoint_left.mp (cell_disjoint hmn) (tooth_mem_graph hm).1 (tooth_mem_graph hn).1
  have hM (n : ℕ) : MeasurableSet (teeth s n) := by
    rw [teeth, segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).measurableSet
  have lower (n : ℕ) : edist (0 : ℝ) (s / 2) ≤ μH[1] (teeth s n) := by
    rw [teeth, hausdorffMeasure_segment, Prod.edist_eq]
    exact le_max_right _ _
  have hpos : edist (0 : ℝ) (s / 2) ≠ 0 :=
    mt edist_eq_zero.mp (Ne.symm (div_ne_zero hs two_ne_zero))
  have hTop : μH[1] (⋃ n, teeth s n) = ⊤ := by
    rw [measure_iUnion hd hM]
    exact top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hpos).symm.trans_le
      (ENNReal.tsum_le_tsum lower))
  apply top_unique
  rw [← hTop]
  apply measure_mono
  intro p hp
  obtain ⟨n, hn⟩ := mem_iUnion.mp hp
  exact ⟨cell_subset n (tooth_mem_graph hn).1, (tooth_mem_graph hn).2⟩

theorem hausdorffMeasure_euclidean_normalGraph_eq_top {s : ℝ} (hs : s ≠ 0) :
    μH[1] {p : WithLp 2 (ℝ × ℝ) | p.fst ∈ Icc (0 : ℝ) 1 ∧ p.snd = s * velocity p.fst} = ⊤ := by
  let graph : Set (WithLp 2 (ℝ × ℝ)) :=
    {p | p.fst ∈ Icc (0 : ℝ) 1 ∧ p.snd = s * velocity p.fst}
  have himage : WithLp.ofLp '' graph =
      {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = s * velocity p.1} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨WithLp.toLp 2 p, hp, WithLp.ofLp_toLp _ _⟩
  have hlip := WithLp.prod_lipschitzWith_ofLp 2 ℝ ℝ
  have h := hlip.hausdorffMeasure_image_le (show (0 : ℝ) ≤ 1 by norm_num) graph
  rw [himage, hausdorffMeasure_normalGraph_eq_top hs] at h
  simpa [graph] using h

theorem hausdorffMeasure_euclidean_flatGraph_ne_top :
    μH[1] {p : WithLp 2 (ℝ × ℝ) | p.fst ∈ Icc (0 : ℝ) 1 ∧ p.snd = 0} ≠ ⊤ := by
  let a : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 0)
  let b : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have he : {p : WithLp 2 (ℝ × ℝ) | p.fst ∈ Icc (0 : ℝ) 1 ∧ p.snd = 0} = segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    ext p
    have hline (x : ℝ) : AffineMap.lineMap (k := ℝ) a b x = WithLp.toLp 2 (x, 0) := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [AffineMap.lineMap_apply_module, a, b]
    constructor
    · rintro ⟨hp, hz⟩
      refine ⟨p.fst, hp, ?_⟩
      rw [hline]
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl hz.symm
    · rintro ⟨x, hx, rfl⟩
      simpa [hline] using hx
  rw [he, hausdorffMeasure_segment]
  exact edist_ne_top _ _

open scoped Interval

/-- The tangential divergence of a smooth compactly supported test on the flat line integrates to zero. -/
theorem flat_first_variation {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Ioo (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, deriv g x) = 0 := by
  have hgAC : AbsolutelyContinuousOnInterval g 0 1 :=
    hg.contDiffOn.absolutelyContinuousOnInterval
  have ha : g 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).1)
  have hb : g 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).2)
  rw [hgAC.integral_deriv_eq_sub, ha, hb, sub_self]

open scoped InnerProductSpace

/-- When mean curvature is square-integrable, its pairing gives a continuous
linear extension of the weak first variation to all square-integrable directions. -/
theorem weak_normalVariation_extension {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H : Lp E 2 μ) :
    ∃ L : Lp E 2 μ →L[ℝ] ℝ, ∀ v, L v = -(∫ x, ⟪H x, v x⟫_ℝ ∂μ) := by
  refine ⟨-(innerSL ℝ H), ?_⟩
  intro v
  simp [L2.inner_def]

end SquareIntegrableNormalGraph


open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_46922.main := by
  constructor
  · intro X E _ μ _ _ H
    exact SquareIntegrableNormalGraph.weak_normalVariation_extension H
  · refine ⟨fun g hg hs => SquareIntegrableNormalGraph.flat_first_variation hg hs,
      SquareIntegrableNormalGraph.velocity, SquareIntegrableNormalGraph.measurable_velocity,
      (MeasureTheory.memLp_two_iff_integrable_sq
        SquareIntegrableNormalGraph.measurable_velocity.aestronglyMeasurable).2
        SquareIntegrableNormalGraph.velocity_square_integrable, ?_, ?_⟩
    · simpa only [OMA.S_mo_46922.graph, zero_mul] using
        SquareIntegrableNormalGraph.hausdorffMeasure_euclidean_flatGraph_ne_top
    · intro s hs
      exact SquareIntegrableNormalGraph.hausdorffMeasure_euclidean_normalGraph_eq_top hs
