import OMAStatements.S_mo_420306
import Mathlib

open CategoryTheory OMA.S_mo_420306 in
theorem OMA.solution : type_of% @OMA.S_mo_420306.main := by
  intro X Y _ _ f e he
  have hmem : ∀ y : Y, f (e.symm (y, origin)) = origin := by
    intro y
    rw [← he, Homeomorph.apply_symm_apply]
  let r : C(X, {x : X // f x = origin}) :=
    ⟨fun x => ⟨e.symm ((e x).1, origin), hmem _⟩, by fun_prop⟩
  have hr : ∀ x : {x : X // f x = origin}, r x.val = x := by
    intro x
    apply Subtype.ext
    show e.symm ((e x.val).1, origin) = x.val
    have : ((e x.val).1, origin) = e x.val := by
      ext
      · rfl
      · rw [he]; exact congrArg Subtype.val x.2.symm
    rw [this, Homeomorph.symm_apply_apply]
  refine ⟨r, hr, fun H => ?_⟩
  let incl : C({x : X // f x = origin}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : TopCat.ofHom incl ≫ TopCat.ofHom r = 𝟙 (TopCat.of {x : X // f x = origin}) := by
    ext x
    exact congrArg Subtype.val (hr x)
  intro a b hab
  have := congrArg (H.map (TopCat.ofHom incl).op) hab
  simp only [specialisation] at this
  rw [← types_comp_apply (H.map _) (H.map _), ← types_comp_apply (H.map _) (H.map _),
    ← H.map_comp, ← op_comp, hcomp, op_id, H.map_id] at this
  exact this
