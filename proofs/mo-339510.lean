import OMAStatements.S_mo_339510
import Mathlib.Dynamics.Ergodic.Function

theorem OMA.solution : type_of% @OMA.S_mo_339510.main := by
  intro X _ μ φ f hφ hf hinv
  exact hφ.toPreErgodic.ae_eq_const_of_ae_eq_comp hf (funext (hinv 1))
