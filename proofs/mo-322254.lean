import OMAStatements.S_mo_322254

open OMA.S_mo_322254

-- Spike f = 2^k at 0 on V (2k): simp evaluates all sums once x+y=0 is rewritten as -x=y, so the cube sum collapses by Finset.sum_ite_eq.
theorem OMA.solution : type_of% @OMA.S_mo_322254.main := fun ε hε => by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε two_inv_lt_one
  refine ⟨2*k, fun x => if x = 0 then 2^k else 0, fun _ => by positivity, by simp [moment, ← pow_mul, mul_comm], ?_, fun p hp => by simpa [correlation, apply_ite ((↑) : ℝ → ℂ), hp, pow_mul', sq] using hk⟩
  simp [cube, add_eq_zero_iff_neg_eq]
  ring_nf
  simp
