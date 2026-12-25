import OMAStatements.S_mo_422058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422058.main := by
  intro X Y _ _ _ a H A hc hA
  let F : C(A, Y) := ⟨fun f => f.val a, (continuous_eval_const a).comp continuous_subtype_val⟩
  let G : C(Y, A) := ⟨fun y => ⟨ContinuousMap.const X y, hc y⟩,
    Continuous.subtype_mk ContinuousMap.continuous_const' _⟩
  let K : ContinuousMap.Homotopy (G.comp F) (ContinuousMap.id A) :=
    { toFun := fun p => ⟨p.2.val.comp (H.curry p.1), hA _ p.2.property p.1⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp continuous_snd).compCM
          (H.curry.continuous.comp continuous_fst)
      map_zero_left := by
        intro f
        apply Subtype.ext
        ext x
        change f.val (H (0, x)) = f.val a
        rw [H.apply_zero]
        rfl
      map_one_left := by
        intro f
        apply Subtype.ext
        ext x
        change f.val (H (1, x)) = f.val x
        rw [H.apply_one]
        rfl }
  have hR : F.comp G = ContinuousMap.id Y := by
    ext y
    rfl
  exact ⟨⟨F, G, ⟨K⟩, hR ▸ ContinuousMap.Homotopic.refl _⟩, fun _ => rfl, fun _ => rfl⟩
