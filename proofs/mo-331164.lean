import OMAStatements.S_mo_331164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331164.main := by
  intro V _ D br hbr hB hdR x y z F
  have hbr' : br = fun x y => D x y - D y x := funext fun x => funext fun y => hbr x y
  subst hbr'
  refine Prod.ext ?_ ?_
  · have h := hB x y z
    simp only [OMA.S_mo_331164.barD, OMA.S_mo_331164.R, OMA.S_mo_331164.comm, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, map_sub,
      Prod.fst_sub, Prod.snd_sub] at h ⊢
    linear_combination (norm := module) h
  · ext w
    have h := congrArg (fun f => f w) (hdR x y z)
    simp only [OMA.S_mo_331164.barD, OMA.S_mo_331164.dR, OMA.S_mo_331164.R, OMA.S_mo_331164.comm, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
      AddMonoidHom.comp_apply, map_sub, map_add, Prod.fst_sub, Prod.snd_sub,
      AddMonoidHom.zero_apply] at h ⊢
    linear_combination (norm := module) -h
