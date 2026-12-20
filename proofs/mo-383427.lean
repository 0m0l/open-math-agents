import OMAStatements.S_mo_383427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  have he := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have ht := (((hasDerivAt_const t (1+x)).mul he).sub_const 1)
  have hu := he.mul ((hf _).comp t ht)
  have ha := (hasDerivAt_id x).const_add 1
  have hx := (ha.mul_const (Real.exp (-t))).sub_const 1
  have hv := ha.mul ((hasDerivAt_const x (Real.exp (-t))).mul ((hf _).comp x hx))
  refine ⟨_, _, hu, hv, ?_⟩
  dsimp
  ring
