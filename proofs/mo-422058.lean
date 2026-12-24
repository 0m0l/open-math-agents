import OMAStatements.S_mo_422058

open OMA.S_mo_422058

theorem OMA.solution : type_of% @OMA.S_mo_422058.main := by
  intro X Y tx lc ty a H A hc hs
  let ev : C(A,Y) := ⟨fun f => f.val a, (continuous_eval_const a).comp continuous_subtype_val⟩
  let inc : C(Y,A) := ⟨fun y => ⟨ContinuousMap.const X y, hc y⟩, by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst⟩
  let F : unitInterval × A → A :=
    fun p => ⟨p.2.val.comp (H.curry p.1), hs _ p.2.property p.1⟩
  have cont : Continuous F := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (unitInterval × A) × X => p.1.2.val (H (p.1.1,p.2)))
    exact continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have left : (inc.comp ev).Homotopic (ContinuousMap.id A) := by
    refine ⟨{ toFun := F, continuous_toFun := cont, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro f
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      change f.val (H (0,x)) = f.val a
      exact congrArg (fun z => f.val z) (H.map_zero_left x)
    · intro f
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      change f.val (H (1,x)) = f.val x
      exact congrArg (fun z => f.val z) (H.map_one_left x)
  have right : (ev.comp inc).Homotopic (ContinuousMap.id Y) := by
    exact ContinuousMap.Homotopic.refl _
  exact ⟨⟨ev, inc, left, right⟩, fun _ => rfl, fun _ => rfl⟩
