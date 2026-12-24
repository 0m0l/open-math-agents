import OMAStatements.S_mo_392982
import Mathlib

open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_392982.main := by
  intro d μ _ S hS ε r p hε hr hεr hp hint hle hball
  set D := OMA.S_mo_392982.distortion S hS with hD
  have hmem : ∀ x, ∃ y ∈ S, dist x y ^ 2 = D x := by
    intro x
    have := Finset.min'_mem (S.image (fun y => dist x y ^ 2)) (hS.image _)
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp this
    exact ⟨y, hy, e⟩
  have hnn : ∀ x, 0 ≤ D x := by
    intro x; obtain ⟨y, -, e⟩ := hmem x; rw [← e]; positivity
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn) hint (r ^ 2)
  have h1 : μ.real {x | r ^ 2 ≤ D x} ≤ ε / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsub : {x | D x < r ^ 2} ⊆ ⋃ y ∈ S, {x | dist x y ≤ r} := by
    intro x hx
    obtain ⟨y, hy, e⟩ := hmem x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨y, hy, ?_⟩
    have : dist x y ^ 2 < r ^ 2 := by rw [e]; exact hx
    nlinarith [dist_nonneg (x := x) (y := y)]
  have h2 : μ.real {x | D x < r ^ 2} ≤ S.card * p := by
    calc μ.real {x | D x < r ^ 2} ≤ μ.real (⋃ y ∈ S, {x | dist x y ≤ r}) := measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ y ∈ S, μ.real {x | dist x y ≤ r} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ y ∈ S, p := Finset.sum_le_sum hball
      _ = S.card * p := by simp
  have h3 : (1 : ℝ) ≤ μ.real {x | r ^ 2 ≤ D x} + μ.real {x | D x < r ^ 2} := by
    have : μ.real (Set.univ) ≤ μ.real ({x | r ^ 2 ≤ D x} ∪ {x | D x < r ^ 2}) := by
      refine measureReal_mono (fun x _ => ?_) (measure_ne_top μ _)
      rcases le_or_gt (r ^ 2) (D x) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [probReal_univ] at this
    exact this.trans (measureReal_union_le _ _)
  rw [div_le_iff₀ hp]
  linarith
