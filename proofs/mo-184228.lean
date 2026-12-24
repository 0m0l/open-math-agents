import OMAStatements.S_mo_184228
import Mathlib

namespace OMA.HeatProof
open OMA.S_mo_184228
lemma formula (t x y : ℝ) (ht : 0 < t) :
    cost t x y = (x-y)^2 + t * Real.log (2*Real.pi*t) := by
  have hp : 0 < 2 * Real.pi * t := by positivity
  unfold cost heat
  rw [Real.log_div (ne_of_gt (Real.exp_pos _))
    (ne_of_gt (Real.sqrt_pos.2 hp)), Real.log_exp, Real.log_sqrt hp.le]
  field_simp
  <;> ring
end OMA.HeatProof

theorem OMA.solution : type_of% @OMA.S_mo_184228.main := by
  constructor
  · exact OMA.HeatProof.formula
  · intro t ht C
    let a := t * Real.log (2 * Real.pi * t) + C
    refine ⟨0, a + 1, 2 * (a + 1), ?_⟩
    rw [OMA.HeatProof.formula t _ _ ht, OMA.HeatProof.formula t _ _ ht,
      OMA.HeatProof.formula t _ _ ht]
    have h := sq_nonneg (a + 3 / 4)
    dsimp [a] at *
    nlinarith
