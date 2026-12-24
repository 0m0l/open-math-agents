import OMAStatements.S_mo_240159
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_240159.main := by
  intro E F _ _ _ _ _ _ f D P _ f0 df closed unique
  have ran : IsClosed (D.range : Set F) := by
    refine Submodule.isClosed_mono_of_finiteDimensional_quotient closed ?_
    rintro y ⟨x, rfl⟩
    exact ⟨P x, rfl⟩
  letI : CompleteSpace D.range := ran.isComplete.completeSpace_coe
  letI : CompleteSpace D.ker := D.isComplete_ker.completeSpace_coe
  have sur : D.range = ⊤ := by
    apply D.range.orthogonal_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro y hy
    exact unique y (fun x => (D.range.mem_orthogonal y).mp hy (D x) ⟨x, rfl⟩)
  have hc : D.ker.ClosedComplemented :=
    ⟨D.ker.orthogonalProjectionOnto, fun v =>
      D.ker.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
  let e := df.implicitToOpenPartialHomeomorphOfComplemented f D sur hc
  have fst (x : E) : (e x).1 = f x := rfl
  let V := {z : D.ker | ((0 : F),z) ∈ e.target}
  have openV : IsOpen V := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have zeroV : (0 : D.ker) ∈ V := by
    change ((0 : F), (0 : D.ker)) ∈ e.target
    simpa only [f0] using df.mem_implicitToOpenPartialHomeomorphOfComplemented_target sur hc
  refine ⟨sur, e.source, V, e.open_source,
    df.mem_implicitToOpenPartialHomeomorphOfComplemented_source sur hc, openV, zeroV, ?_⟩
  let A := {x : E // x ∈ e.source ∧ f x = 0}
  have eq (x : A) : ((0 : F), (e x.val).2) = e x.val :=
    Prod.ext ((fst x.val).trans x.property.2).symm rfl
  let toV : A → ↥V := fun x => ⟨(e x.val).2, by
    change ((0 : F), (e x.val).2) ∈ e.target
    rw [eq]
    exact e.map_source x.property.1⟩
  let toA : ↥V → A := fun z => ⟨e.symm (0,z.val), e.map_target z.property, by
    rw [← fst, e.right_inv z.property]⟩
  have l : Function.LeftInverse toA toV := by
    intro x
    apply Subtype.ext
    change e.symm (0,(e x.val).2) = x.val
    rw [eq, e.left_inv x.property.1]
  have r : Function.RightInverse toA toV := by
    intro z
    apply Subtype.ext
    change (e (e.symm (0,z.val))).2 = z.val
    rw [e.right_inv z.property]
  have c : Continuous toV :=
    (e.continuousOn.comp_continuous continuous_subtype_val
      (fun x : A => x.property.1)).snd.subtype_mk _
  have d : Continuous toA :=
    (e.continuousOn_symm.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun z : ↥V => z.property)).subtype_mk _
  exact ⟨⟨⟨toV,toA,l,r⟩,c,d⟩⟩
