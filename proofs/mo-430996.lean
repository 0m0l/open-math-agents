import OMAStatements.S_mo_430996
open OMA.S_mo_430996 InnerProductSpace
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_430996.main := by
  intro V E L S Y ι _ _ _ _ _ _ _ _ _ g m trace smooth b d t inj graph ct dense cb chain
  have full : Dense (xt g m : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    let K := (xt g m).topologicalClosure
    haveI : IsClosed (K : Set E) := (xt g m).isClosed_topologicalClosure
    haveI : CompleteSpace K := this.completeSpace_coe
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro u hu
    let p := (toDual ℝ V).symm ((innerSL ℝ u).comp g)
    have rep (q : V) : ⟪p, q⟫ = ⟪u, g q⟫ := toDual_symm_apply
    have member : u - g p ∈ xt g m := by
      refine ⟨m p, fun q => ?_⟩
      rw [inner_sub_left, ← rep q, graph, add_sub_cancel_right]
    have ortho := (K.mem_orthogonal' u).mp hu (u - g p)
      ((xt g m).le_topologicalClosure member)
    rw [inner_sub_right] at ortho
    have id := rep p
    rw [graph] at id
    have nonneg := real_inner_self_nonneg (x := u - g p)
    rw [real_inner_sub_sub_self] at nonneg
    have hm : ⟪m p, m p⟫ = 0 :=
      le_antisymm (by linarith) real_inner_self_nonneg
    have hp : p = 0 := inj ((inner_self_eq_zero.mp hm).trans (map_zero m).symm)
    rw [hp, map_zero, inner_zero_right, sub_zero] at ortho
    exact inner_self_eq_zero.mp ortho
  refine ⟨?_, full, ?_⟩
  · intro p w hw i
    have he : (fun q => t i (g q)) = (fun q => b i (trace q)) :=
      Continuous.ext_on dense ((t i).continuous.comp g.continuous) ((cb i).comp ct)
        (fun q hq => chain q hq i)
    exact (hw i).symm.trans (congrFun he p)
  · intro F G same
    have he := Continuous.ext_on full F.continuous G.continuous (fun u hu => same u hu)
    exact DFunLike.ext _ _ (congrFun he)
