import OMAStatements.S_mo_268524

open OMA.S_mo_268524

namespace OMA_Helpers

lemma section_nonneg {d : Bidegree} (h : hasSection d) : 0 ≤ d := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  rw [← hw hm, Finsupp.weight_apply, Finsupp.sum]
  apply Finset.sum_nonneg
  intro i _
  apply nsmul_nonneg
  cases i <;> simp only [weight] <;> decide

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_268524.main := by
  refine ⟨(1, 0), (0, 1), ?_, ?_⟩
  · intro D hD n hn h
    have hs := section_nonneg h
    rcases hD with hA | hB
    · have ha := (section_nonneg hA).2
      have hb := (nsmul_nonneg_iff hn.ne').mp hs.2
      simp [two_smul] at ha hb
      omega
    · have ha := (section_nonneg hB).1
      have hb := (nsmul_nonneg_iff hn.ne').mp hs.1
      simp [two_smul] at ha hb
      omega
  · intro h
    have hd : subDet (1, 0) (0, 1) (1, 0) := by
      left
      rw [sub_self]
      exact ⟨1, one_ne_zero, MvPolynomial.isWeightedHomogeneous_one ℂ weight⟩
    exact (by decide : ¬ (2 * degree (1, 0) < degree ((1, 0) + (0, 1)))) (h _ hd)
