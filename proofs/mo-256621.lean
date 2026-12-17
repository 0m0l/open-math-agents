import OMAStatements.S_mo_256621
import Mathlib

theorem fdc256621 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ.[ℝ] E) : f.IsClosable ∧ f.closure = f := by
  have hc : f.IsClosed := Submodule.closed_of_finiteDimensional f.graph
  refine ⟨hc.isClosable, ?_⟩
  rw [LinearPMap.closure_def hc.isClosable]
  apply LinearPMap.eq_of_eq_graph
  rw [← hc.isClosable.choose_spec]
  exact hc.submodule_topologicalClosure_eq

theorem OMA.solution : type_of% @OMA.S_mo_256621.main := by
  let L : ℝ →ₗ[ℝ] OMA.S_mo_256621.Target :=
    (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ ℝ ℝ
  let T : ℝ →L[ℝ] OMA.S_mo_256621.Target := LinearMap.toContinuousLinearMap L
  have hT : ∀ x : ℝ, T x = WithLp.toLp 2 (x, 0) := fun x => rfl
  have hTT : T.adjoint.comp T = ContinuousLinearMap.id ℝ ℝ := by
    ext1
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hT, hT]
    simp [WithLp.prod_inner_apply]
  refine ⟨T, ?_, hTT, ?_, ?_⟩
  · intro a b h
    rw [hT, hT] at h
    have := congrArg (fun v => (WithLp.ofLp v).1) h
    simpa using this
  · obtain ⟨h1, h2⟩ := fdc256621 ((T.adjoint.comp T).toLinearMap.toPMap ⊤)
    refine ⟨h1, ?_⟩
    rw [h2, hTT]
    rw [LinearPMap.isSelfAdjoint_def]
    rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense,
      ContinuousLinearMap.adjoint_id]
    simp
  · rintro ⟨h1, h2⟩
    rw [(fdc256621 _).2] at h2
    have hd := h2.dense_domain
    have hcl : IsClosed (LinearMap.range T.toLinearMap : Set OMA.S_mo_256621.Target) :=
      Submodule.closed_of_finiteDimensional _
    have huniv : (LinearMap.range T.toLinearMap : Set OMA.S_mo_256621.Target) = Set.univ := by
      rw [← hcl.closure_eq]
      exact hd.closure_eq
    have hm : WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) ∈
        (LinearMap.range T.toLinearMap : Set OMA.S_mo_256621.Target) := by
      rw [huniv]; trivial
    obtain ⟨x, hx⟩ := hm
    have hx' : T x = WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := hx
    rw [hT] at hx'
    have := congrArg (fun v => (WithLp.ofLp v).2) hx'
    simp at this
