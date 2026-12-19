import OMAStatements.S_mo_431986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431986.main := by
  intro E F _ _ _ _ f U c h1 h2 h3 h4 h5 x hx
  exact Complex.norm_eqOn_of_isPreconnected_of_isMaxOn h1 h2 h3 h4 h5 hx
