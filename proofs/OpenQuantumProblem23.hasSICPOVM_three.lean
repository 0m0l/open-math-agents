import FormalConjectures.OpenQuantumProblems.«23»

/-! Construct the qutrit SIC witness directly, using polynomial normalization of the
explicit Hesse coordinates. Original existence proof: @jlgmaarav; prior revisions:
@MMexicann and @jacklarmer. Coordinate proof: @HudZah, @joshuadc11 and its
subsequent shorter version in hesseFamily_pairwise. Adapted by @chimestone. -/

open OpenQuantumProblem23

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_three := by
  refine ⟨hesseFamily, hesseFamily_normalized, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [overlapSq, hesseFamily, vec3, Fin.sum_univ_three] <;>
    simp [Complex.normSq_apply, ω, sicOverlapSq, pow_two] <;>
    ring_nf <;> norm_num [hesseS, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast]
