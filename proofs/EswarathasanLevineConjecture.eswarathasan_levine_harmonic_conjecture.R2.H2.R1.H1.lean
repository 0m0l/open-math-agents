import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1

/-!
Proof of `EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R2.H2.R1.H1`.
-/

theorem OMA.solution : OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1.H1 := by
  intro h p hp hp_case
  have hp5 : 5 ≤ p := by omega
  have h2 : p % 2 ≠ 0 := by
    intro hdiv
    have hEq := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hdiv)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro hdiv
    have hEq := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hdiv)
    omega
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases h p hp hp6 hp_case with ⟨k, _, hk⟩
  exact ⟨k, fun n hn hbound => hk n (Finset.mem_Ico.mpr hbound) hn.2⟩
