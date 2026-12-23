import OMAStatements.S_mo_457613
import Mathlib

open OMA.S_mo_457613

theorem OMA.solution : type_of% @OMA.S_mo_457613.main := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  have g0 : ∀ n, gamma 0 n = 1 := fun n => by induction n <;> simp_all [gamma]
  induction n with
  | zero => norm_num [gamma]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [gamma, Finset.sum_range_succ, g0, h1, h2, h3, h4, h5, h6, h7] <;> ring
