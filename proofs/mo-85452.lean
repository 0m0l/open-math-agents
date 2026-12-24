import OMAStatements.S_mo_85452

open OMA.S_mo_85452
open MeasureTheory

namespace OMA.P_mo_85452

lemma rhs_dense (d : ℕ) : Dense (RightHandSides d) := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε ↦ ?_
  obtain ⟨g, hgc, hg, hcont, hmem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤) hε.ne'
  refine ⟨hmem.toLp g, ⟨g, hgc, hcont, hmem.coeFn_toLp⟩, ?_⟩
  rwa [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]

lemma shift_bijective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : E →ₗ.[ℂ] E) (hL : IsSelfAdjoint L) :
    ∃ F : L.graph →L[ℂ] E, (∀ w, F w = w.val.2 - Complex.I • w.val.1) ∧
      AntilipschitzWith 1 F ∧ Function.Surjective F := by
  let F : L.graph →L[ℂ] E :=
    (ContinuousLinearMap.snd ℂ E E - Complex.I • ContinuousLinearMap.fst ℂ E E).comp
      L.graph.subtypeL
  have hF (w : L.graph) : F w = w.val.2 - Complex.I • w.val.1 := rfl
  have heq : L.graph = L.graph.adjoint := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hL.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hL]
  have him (x y : E) (h : (x,y) ∈ L.graph) : (inner ℂ y x).im = 0 := by
    have h' := h
    rw [heq, Submodule.mem_adjoint_iff] at h'
    have H : inner ℂ y x = inner ℂ x y := sub_eq_zero.mp (h' x y h)
    exact Complex.conj_eq_iff_im.mp ((inner_conj_symm x y).trans H.symm)
  have hb (w : L.graph) : ‖w‖ ≤ ‖F w‖ := by
    have H := him w.val.1 w.val.2 w.property
    have hsq : ‖F w‖ ^ 2 = ‖w.val.2‖ ^ 2 + ‖w.val.1‖ ^ 2 := by
      rw [hF, norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I, one_mul]
      change ‖w.val.2‖ ^ 2 - 2 * (Complex.I * inner ℂ w.val.2 w.val.1).re +
        ‖w.val.1‖ ^ 2 = _
      rw [Complex.I_mul_re, H]
      ring
    change max ‖w.val.1‖ ‖w.val.2‖ ≤ ‖F w‖
    apply max_le
    · nlinarith [norm_nonneg (F w), norm_nonneg w.val.1, sq_nonneg ‖w.val.2‖]
    · nlinarith [norm_nonneg (F w), norm_nonneg w.val.2, sq_nonneg ‖w.val.1‖]
  have ha : AntilipschitzWith 1 F := AntilipschitzWith.of_le_mul_dist fun x y => by
    simpa only [dist_eq_norm, map_sub, NNReal.coe_one, one_mul] using hb (x-y)
  letI : CompleteSpace L.graph := hL.isClosed.completeSpace_coe
  have hclosed : IsClosed (F.toLinearMap.range : Set E) := ha.isClosed_range F.uniformContinuous
  letI : CompleteSpace F.toLinearMap.range := hclosed.completeSpace_coe
  have htop : F.toLinearMap.range = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply le_antisymm
    · intro y hy
      have hgraph : (y, -Complex.I • y) ∈ L.graph := by
        rw [heq, Submodule.mem_adjoint_iff]
        intro a b hab
        have H := hy (F ⟨(a,b), hab⟩) (LinearMap.mem_range_self _ _)
        rw [hF, inner_sub_left, inner_smul_left] at H
        simpa [inner_smul_right, Complex.conj_I] using H
      have H := him y (-Complex.I • y) hgraph
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K] at H
      have H' : ‖y‖ ^ 2 = 0 := by
        simpa [Complex.mul_im, ← Complex.ofReal_pow] using H
      simpa using H'
    · exact bot_le
  refine ⟨F, hF, ha, ?_⟩
  intro y
  have hy : y ∈ F.toLinearMap.range := by rw [htop]; trivial
  exact hy

end OMA.P_mo_85452

open OMA.P_mo_85452

theorem OMA.solution : type_of% @OMA.S_mo_85452.main := by
  intro d a L _ _ _ hL
  obtain ⟨F, hF, ha, hs⟩ := shift_bijective L hL
  have he : ∀ w, F w = shiftedGraph L w := hF
  constructor
  · rw [Metric.dense_iff]
    intro w ε hε
    obtain ⟨g, hg, hgr⟩ := Metric.dense_iff.mp (rhs_dense d) (F w) ε hε
    obtain ⟨v, hv⟩ := hs g
    refine ⟨v, ?_, ?_⟩
    · apply lt_of_le_of_lt (show dist v w ≤ dist (F v) (F w) by simpa using ha.le_mul_dist v w)
      rw [hv]
      exact hg
    · change shiftedGraph L v ∈ RightHandSides d
      rw [← he, hv]
      exact hgr
  · intro g _
    obtain ⟨w, hw⟩ := hs g
    refine ⟨w, (he w).symm.trans hw, ?_⟩
    intro v hv
    exact ha.injective ((he v).trans (hv.trans hw.symm))
