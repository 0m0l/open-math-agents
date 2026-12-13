import OMAStatements.S_mo_35387

open ZMod

theorem OMA.solution : type_of% @OMA.S_mo_35387.main := by
  intro N _ ι signal a b k
  have star_char (t : ZMod N) : star (stdAddChar (-(t * k))) = stdAddChar (t * k) := by
    simpa only [neg_neg, starRingEnd_apply] using
      (AddChar.map_neg_eq_conj stdAddChar (-(t * k))).symm
  simp only [dft_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul,
    star_char]
  conv_rhs => rw [Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun lag => ?_
  change stdAddChar (-(lag * k)) * (signal (t + lag) a * star (signal t b)) =
    (stdAddChar (-((t + lag) * k)) * signal (t + lag) a) *
      (star (signal t b) * stdAddChar (t * k))
  have phase : -(lag * k) = -((t + lag) * k) + t * k := by ring
  rw [phase, AddChar.map_add_eq_mul]
  ac_rfl
