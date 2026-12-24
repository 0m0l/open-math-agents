import OMAStatements.S_mo_339510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339510.main := by
  intro X _ μ φ f herg hmeas hinv
  exact herg.ae_eq_const_of_ae_eq_comp hmeas (funext (hinv 1))
