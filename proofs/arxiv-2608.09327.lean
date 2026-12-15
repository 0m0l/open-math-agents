import OMAStatements.S_arxiv_2608_09327
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  have hc : ConcaveOn ℝ Set.univ (OMA.S_arxiv_2608_09327.margin (d := d)) := by
    have h1 : ConcaveOn ℝ Set.univ
        (fun U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => U.2) :=
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin (d + 1))) ℝ).concaveOn convex_univ
    have h2 : ConvexOn ℝ Set.univ
        (fun U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => ‖U.1‖) :=
      (convexOn_norm convex_univ).comp_linearMap (LinearMap.fst ℝ _ ℝ)
    exact h1.sub h2
  refine ⟨hc, ?_, ?_⟩
  · have e : OMA.S_arxiv_2608_09327.admissible d =
        {U | 0 < U.1 0} ∩ {U | 0 < OMA.S_arxiv_2608_09327.margin U} := rfl
    rw [e]
    refine (isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)
    · fun_prop
    · unfold OMA.S_arxiv_2608_09327.margin; fun_prop
  · have e : OMA.S_arxiv_2608_09327.admissible d =
        {U | 0 < U.1 0} ∩ {U | U ∈ Set.univ ∧ 0 < OMA.S_arxiv_2608_09327.margin U} := by
      ext U; simp [OMA.S_arxiv_2608_09327.admissible]
    rw [e]
    refine Convex.inter ?_ (hc.convex_gt 0)
    have hl : IsLinearMap ℝ (fun U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => U.1 0) :=
      ⟨fun x y => by simp, fun c x => by simp⟩
    exact convex_halfSpace_gt hl 0
