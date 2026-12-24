import OMAReductions.R_opg_linear_hypergraphs_with_dimension_3_R2

-- Step opg-linear-hypergraphs-with-dimension-3.R2.H2: hypothesis H2 of reduction opg-linear-hypergraphs-with-dimension-3.R2
-- Credit: @survexman
-- H2 := ∀ (I : Type) [Finite I] (A : I → Set Plane) (p : I → Plane),     (∀ i, isTriangleOrSegment (A i)) →     (∀ i, p i ∈ A i) →     ∃ B : I ↪ Set Plane, ∀ i, isTriangleOrSegment (B i) ∧ B i ⊆ A i ∧ p i ∈ B i

open OMA.S_opg_linear_hypergraphs_with_dimension_3 in
theorem OMA.solution : OMA.R_opg_linear_hypergraphs_with_dimension_3_R2.H2 := by
  unfold OMA.R_opg_linear_hypergraphs_with_dimension_3_R2.H2
  have key : ∀ (A : Set Plane) (p : Plane), isTriangleOrSegment A → p ∈ A →
      Convex ℝ A ∧ ∃ q ∈ A, q ≠ p := by
    intro A p hA hp
    rcases hA with ⟨a, b, hab, rfl⟩ | ⟨v, hv, rfl⟩
    · refine ⟨convex_segment a b, ?_⟩
      by_cases h : a = p
      · exact ⟨b, right_mem_segment ℝ a b, fun hb => hab (h.trans hb.symm)⟩
      · exact ⟨a, left_mem_segment ℝ a b, h⟩
    · refine ⟨convex_convexHull ℝ _, ?_⟩
      have h01 : v 0 ≠ v 1 := fun h => absurd (hv.injective h) (by decide)
      by_cases h : v 0 = p
      · exact ⟨v 1, subset_convexHull ℝ _ ⟨1, rfl⟩, fun h1 => h01 (h.trans h1.symm)⟩
      · exact ⟨v 0, subset_convexHull ℝ _ ⟨0, rfl⟩, h⟩
  have diam_seg : ∀ a b : Plane, Metric.diam (segment ℝ a b) = dist a b := by
    intro a b
    rw [← convexHull_pair, convexHull_diam, Metric.diam_pair]
  intro I _ A p hA hp
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨⟨fun i => (hI.false i).elim, fun i => (hI.false i).elim⟩,
      fun i => (hI.false i).elim⟩
  choose hconv q hqA hqp using fun i => key (A i) (p i) (hA i) (hp i)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨i0, hi0⟩ := Finite.exists_min (fun i => ‖q i - p i‖)
  have hnorm : ∀ i, 0 < ‖q i - p i‖ := fun i => norm_pos_iff.mpr (sub_ne_zero.mpr (hqp i))
  set δ := ‖q i0 - p i0‖ with hδ
  have hδpos : 0 < δ := hnorm i0
  have hden : ∀ i, (0:ℝ) < ((e i : ℕ) : ℝ) + 1 := fun i => by positivity
  let c : I → ℝ := fun i => δ / (((e i : ℕ) : ℝ) + 1) / ‖q i - p i‖
  let r : I → Plane := fun i => p i + c i • (q i - p i)
  have hc0 : ∀ i, 0 < c i := fun i => by
    have := hnorm i; have := hden i
    dsimp only [c]; positivity
  have hc1 : ∀ i, c i ≤ 1 := fun i => by
    dsimp only [c]
    rw [div_le_one (hnorm i)]
    calc δ / (((e i : ℕ) : ℝ) + 1) ≤ δ :=
          div_le_self hδpos.le (by have : (0:ℝ) ≤ ((e i : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
      _ ≤ ‖q i - p i‖ := hi0 i
  have hdist : ∀ i, dist (p i) (r i) = δ / (((e i : ℕ) : ℝ) + 1) := fun i => by
    dsimp only [r]
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 i)]
    dsimp only [c]
    field_simp [(hnorm i).ne']
  refine ⟨⟨fun i => segment ℝ (p i) (r i), ?_⟩, ?_⟩
  · intro i j hij
    have h := congrArg Metric.diam hij
    simp only [diam_seg, hdist] at h
    have h3 := (div_eq_div_iff (hden i).ne' (hden j).ne').mp h
    have h4 : ((e j : ℕ) : ℝ) + 1 = ((e i : ℕ) : ℝ) + 1 := mul_left_cancel₀ hδpos.ne' h3
    have h5 : (e i : ℕ) = (e j : ℕ) := by exact_mod_cast (by linarith : ((e i : ℕ) : ℝ) = ((e j : ℕ) : ℝ))
    exact e.injective (Fin.ext h5)
  · intro i
    refine ⟨Or.inl ⟨p i, r i, ?_, rfl⟩, ?_, left_mem_segment ℝ _ _⟩
    · intro h
      have h1 := hdist i
      rw [← h, dist_self] at h1
      have : 0 < δ / (((e i : ℕ) : ℝ) + 1) := div_pos hδpos (hden i)
      linarith
    · have hr : r i ∈ segment ℝ (p i) (q i) := by
        rw [segment_eq_image']
        exact ⟨c i, ⟨(hc0 i).le, hc1 i⟩, rfl⟩
      exact (hconv i).segment_subset (hp i) ((hconv i).segment_subset (hp i) (hqA i) hr)
