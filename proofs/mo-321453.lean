import OMAStatements.S_mo_321453

open OMA.S_mo_321453 Bundle

namespace OMA.X_mo_321453

lemma joint {B F E : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace E]
    {proj : E → B} (ei ej : Trivialization F proj) (U : Set B)
    (hi : U ⊆ ei.baseSet) (hj : U ⊆ ej.baseSet) :
    Continuous (fun p : U × F => ei.coordChange ej p.1.val p.2) := by
  refine continuous_snd.comp (ej.toOpenPartialHomeomorph.continuousOn.comp_continuous
    (ei.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous ?_ ?_) ?_)
  · fun_prop
  · intro x
    exact ei.mem_target.2 (hi x.1.property)
  · intro x
    rw [ej.mem_source, ei.proj_symm_apply' (hi x.1.property)]
    exact hj x.1.property

end OMA.X_mo_321453

open OMA.X_mo_321453

theorem OMA.solution : type_of% @OMA.S_mo_321453.main := by
  constructor
  · intro B F E _ _ _ proj _ ei ej
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact joint ej ei (ei.baseSet ∩ ej.baseSet) (fun _ hx => hx.2) (fun _ hx => hx.1)
  · intro B F E _ _ _ proj _ ei ej ek
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (ei.baseSet ∩ ej.baseSet ∩ ek.baseSet : Set B) × F =>
      ej.coordChange ek p.1.val (ei.coordChange ej p.1.val p.2))
    have he : (fun p : (ei.baseSet ∩ ej.baseSet ∩ ek.baseSet : Set B) × F =>
        ej.coordChange ek p.1.val (ei.coordChange ej p.1.val p.2)) =
        fun p => ei.coordChange ek p.1.val p.2 := by
      funext p
      exact ei.coordChange_coordChange ej ek p.1.property.1.1 p.1.property.1.2 p.2
    rw [he]
    exact joint ei ek (ei.baseSet ∩ ej.baseSet ∩ ek.baseSet)
      (fun _ hx => hx.1.1) (fun _ hx => hx.2)
