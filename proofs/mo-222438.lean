import OMAStatements.S_mo_222438

open OMA.S_mo_222438

namespace OMA.P_mo_222438

def bAll : Dif Bool where
  plot := fun _ => True
  const := fun _ _ => trivial
  comp := fun _ _ => trivial
  local' := fun _ => trivial

def bCont : Dif Bool where
  plot := fun p => Continuous p
  const := fun _ _ => continuous_const
  comp := fun hp hg => hp.comp hg.continuous
  local' := by
    intro n p h
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨q, hq, he⟩ := h x
    exact hq.continuousAt.congr he.symm

theorem not_cont : ¬ Continuous (fun x : E 1 => if x 0 = 0 then true else false) := by
  intro hc
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace (E 1)) hc
    (x := 0) (y := EuclideanSpace.single 0 1)
  simp at h

end OMA.P_mo_222438

open OMA.P_mo_222438 in
theorem OMA.solution : type_of% @OMA.S_mo_222438.main := by
  rintro ⟨Ω, O, t, h⟩
  have hAB : Smooth bCont bAll id := by
    intro n p _
    trivial
  obtain ⟨c, _, hspec⟩ := h Bool Bool bCont bAll id hAB Function.injective_id
  have hAA : Smooth bCont bCont id := by
    intro n p hp
    exact hp
  have hBB : Smooth bAll bAll id := by
    intro n p _
    trivial
  have h1 := (hspec Bool bCont id hAB).1 ⟨id, hAA, rfl⟩
  obtain ⟨g, hg, hgid⟩ := (hspec Bool bAll id hBB).2 h1
  have hgid' : g = id := hgid
  subst hgid'
  exact not_cont (hg (n := 1) (fun x : E 1 => if x 0 = 0 then true else false) trivial)
