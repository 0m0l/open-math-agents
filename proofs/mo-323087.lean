import OMAStatements.S_mo_323087

open OMA.S_mo_323087

theorem OMA.solution : type_of% @OMA.S_mo_323087.main := by
  intro σ _ I hI p hp
  have h := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I
  rw [hI.radical] at h
  rw [← h]
  exact MvPolynomial.mem_vanishingIdeal_iff.mpr hp
