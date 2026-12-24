-- Credit: @zhibuzhibu
import OMAStatements.S_mo_284862

theorem OMA.solution : type_of% @OMA.S_mo_284862.main := by
  intro k _ _ _ X G _ htrans
  apply Set.ext
  intro p
  constructor
  · intro hp
    obtain ⟨q, hq⟩ := exists_ne p
    obtain ⟨g, hg⟩ := htrans p q
    exact hq (hg.symm.trans (hp g.val))
  · intro hp
    exact False.elim hp
