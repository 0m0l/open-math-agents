import OMAStatements.S_arxiv_2401_11015

open OMA.S_arxiv_2401_11015

namespace OMA.P_arxiv_2401_11015

private noncomputable def f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) :=
  fun x => if ‖x‖ ≤ 2 then 0 else EuclideanSpace.single 0 1

private lemma f_eq_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 2) : f x = 0 :=
  if_pos hx

private lemma f_analytic :
    AnalyticOnNhd ℝ f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  intro x hx
  have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  refine (analyticAt_const (v := (0 : EuclideanSpace ℝ (Fin 3)))).congr ?_
  have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 2 ∈ nhds x := by
    refine Metric.isOpen_ball.mem_nhds ?_
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  filter_upwards [hmem] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact (f_eq_zero (le_of_lt hy)).symm

private lemma f_milnor : IsMilnorRadius f 1 := by
  refine ⟨?_, ?_⟩
  · intro x hx hfx
    exact absurd (f_eq_zero (by linarith)) hfx
  · intro x hx _ hxcl
    have hsub :
        {y : EuclideanSpace ℝ (Fin 4) |
          f y ≠ 0 ∧ ¬ Function.Surjective (fderiv ℝ (fun z => (f z, Radial z)) y)} ⊆
        {y : EuclideanSpace ℝ (Fin 4) | (2 : ℝ) ≤ ‖y‖} := by
      intro y hy
      exact le_of_not_gt fun hlt => hy.1 (f_eq_zero (le_of_lt hlt))
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 4) | (2 : ℝ) ≤ ‖y‖} :=
      isClosed_le continuous_const continuous_norm
    have hx2 : (2 : ℝ) ≤ ‖x‖ := closure_minimal hsub hclosed hxcl
    linarith

private lemma hasPlanners_of_isEmpty {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X → Y) (hX : IsEmpty X) : HasPlanners g 2 := by
  refine ⟨fun _ => Set.univ, fun _ => isOpen_univ, ?_, ?_⟩
  · exact Set.iUnion_const Set.univ
  · intro i
    refine ⟨fun q _ => q.val.1, ?_, fun _ => rfl, fun q => hX.elim q.val.1⟩
    exact continuous_fst.subtype_val.fst

end OMA.P_arxiv_2401_11015

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_11015.main) := by
  intro hmain
  have h4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h2le : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by omega
  have hodd : Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [h3]
    exact ⟨1, rfl⟩
  have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by omega
  have hf0 : OMA.P_arxiv_2401_11015.f 0 = 0 :=
    OMA.P_arxiv_2401_11015.f_eq_zero (by norm_num)
  have hfne : ∃ x : EuclideanSpace ℝ (Fin 4), OMA.P_arxiv_2401_11015.f x ≠ 0 := by
    refine ⟨EuclideanSpace.single 0 3, ?_⟩
    unfold OMA.P_arxiv_2401_11015.f
    have hnorm : ‖EuclideanSpace.single (0 : Fin 4) (3 : ℝ)‖ = 3 := by
      simp
    rw [if_neg (by linarith)]
    intro hzero
    have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 0 := by
      rw [hzero, norm_zero]
    simp at h1
  have hex : ∃ x : EuclideanSpace ℝ (Fin 4), ‖x‖ = 1 ∧ OMA.P_arxiv_2401_11015.f x = 0 := by
    refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · simp
    · apply OMA.P_arxiv_2401_11015.f_eq_zero
      simp
  obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
    hmain (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3))
      h2le hodd hlt
      OMA.P_arxiv_2401_11015.f hf0 hfne
      1 zero_lt_one OMA.P_arxiv_2401_11015.f_analytic OMA.P_arxiv_2401_11015.f_milnor
      1 zero_lt_one le_rfl hex
  have hnot2 : ¬ HasPlanners (TubeMap OMA.P_arxiv_2401_11015.f 1 η₀) 2 :=
    (hη₀ η₀ hη₀_pos le_rfl).2
  have hempty : IsEmpty (Tube OMA.P_arxiv_2401_11015.f 1 η₀) := by
    refine ⟨fun x => ?_⟩
    have hfx : OMA.P_arxiv_2401_11015.f x.val = 0 :=
      OMA.P_arxiv_2401_11015.f_eq_zero (by linarith [x.property.1])
    have hnorm : ‖OMA.P_arxiv_2401_11015.f x.val‖ = 0 := by rw [hfx, norm_zero]
    linarith [x.property.2]
  exact hnot2 (OMA.P_arxiv_2401_11015.hasPlanners_of_isEmpty _ hempty)
