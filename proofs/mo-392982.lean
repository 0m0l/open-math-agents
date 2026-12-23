import OMAStatements.S_mo_392982

open OMA.S_mo_392982

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_392982.main := by
  intro d μ _ S hS ε r p hε hr hεr hp hint hle hcap
  set f := distortion S hS with hf
  have hnn : ∀ x, 0 ≤ f x := by
    intro x
    simp only [hf, distortion]
    apply Finset.le_min'
    intro z hz
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
    positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hA : r ^ 2 * μ.real {x | r ^ 2 ≤ f x} ≤ ∫ x, f x ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn) hint _
  have hA' : μ.real {x | r ^ 2 ≤ f x} ≤ ε / r ^ 2 := by
    rw [le_div_iff₀ hr2]; nlinarith
  have hsub : {x | f x < r ^ 2} ⊆ ⋃ y ∈ S, {x | dist x y ≤ r} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have hmem := Finset.min'_mem (S.image (fun y => dist x y ^ 2)) (hS.image _)
    obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hmem
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨y, hy, ?_⟩
    have h1 : dist x y ^ 2 < r ^ 2 := by
      rw [hyeq]; simpa [hf, distortion] using hx
    have h2 := dist_nonneg (x := x) (y := y)
    nlinarith
  have hB : μ.real {x | f x < r ^ 2} ≤ (S.card : ℝ) * p := by
    calc μ.real {x | f x < r ^ 2} ≤ μ.real (⋃ y ∈ S, {x | dist x y ≤ r}) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ y ∈ S, μ.real {x | dist x y ≤ r} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ y ∈ S, p := Finset.sum_le_sum hcap
      _ = (S.card : ℝ) * p := by simp
  have hU : (1 : ℝ) ≤ μ.real {x | r ^ 2 ≤ f x} + μ.real {x | f x < r ^ 2} := by
    calc (1 : ℝ) = μ.real Set.univ := by simp
      _ ≤ μ.real ({x | r ^ 2 ≤ f x} ∪ {x | f x < r ^ 2}) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro x _
          simp only [Set.mem_union, Set.mem_setOf_eq]
          exact le_or_gt _ _
      _ ≤ _ := measureReal_union_le _ _
  rw [div_le_iff₀ hp]
  linarith
