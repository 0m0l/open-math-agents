import OMAStatements.S_mo_282378

open OMA.S_mo_282378

theorem OMA.solution : type_of% @OMA.S_mo_282378.main := by
  intro A _ _ _ D hgen
  set r : ℤ := (D.deg : ℤ) - D.codim + 1 with hr
  have hF : ∀ q, ∃ f : A, f ≠ 0 ∧ ∀ p : Ideal A, p.IsPrime → f ∉ p →
      (D.vanish q r p ↔ D.vanish q r ⊥) := fun q => D.baseChangeOpen q r
  choose F hF using hF
  refine ⟨∏ q ∈ Finset.Icc 1 D.N, F q, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun q _ => (hF q).1)
  · intro m hm hf
    have hmprime : m.IsPrime := hm.isPrime
    rw [D.reg_le_iff]
    intro q hq1 hqN
    have hFq : F q ∉ m := by
      intro hmem
      apply hf
      have hdvd : F q ∣ ∏ x ∈ Finset.Icc 1 D.N, F x :=
        Finset.dvd_prod_of_mem F (Finset.mem_Icc.mpr ⟨hq1, hqN⟩)
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]
      exact Ideal.mul_mem_right c m hmem
    have hgenv : D.vanish q r ⊥ := (D.reg_le_iff ⊥ r).mp hgen q hq1 hqN
    exact ((hF q).2 m hmprime hFq).mpr hgenv
