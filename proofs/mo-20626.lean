import OMAStatements.S_mo_20626

open OMA.S_mo_20626

namespace OMA.P_mo_20626

lemma parity (x : SignedIdx 1) : x.1 % 2 = 1 := by
  have h := x.2
  simp only [Finset.mem_erase, Finset.mem_Icc] at h
  norm_num at h
  omega

lemma stat_zero (w : SignedPerm 1) : Ltilde 1 w = 0 := by
  classical
  unfold Ltilde
  have he : (Finset.univ : Finset (SignedIdx 1 × SignedIdx 1)).filter
      (fun xy => xy.1.1 < xy.2.1 ∧ (w.1 xy.2).1 < (w.1 xy.1).1 ∧
        xy.1.1 % 2 ≠ xy.2.1 % 2) = ∅ := by
    apply Finset.filter_false_of_mem
    intro xy _
    simp [parity]
  rw [he]
  rfl

lemma denom_one : alphaDenom 1 ({0} : Finset (Fin 1)) = 1 := by
  simp [alphaDenom, ufact]

lemma numerator_one : ufact 1 = 1 - Polynomial.X := by
  simp [ufact, uline]

end OMA.P_mo_20626

open OMA.P_mo_20626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_20626.main) := by
  classical
  intro h
  have hh := h 1 (by decide) {0} (by simp)
  rw [denom_one, numerator_one, one_mul] at hh
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) hh
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, stat_zero, pow_zero] at hc
  norm_num [Polynomial.coeff_one] at hc
