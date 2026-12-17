import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1

open EswarathasanLevineConjecture

theorem OMA.solution :
    OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1.H1 := by
  intro hcore p hp hrange
  have hp5 : 5 ≤ p := by omega
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ (2 ∣ p) := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    have h3 : ¬ (3 ∣ p) := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      omega
    omega
  obtain ⟨k, _, hk⟩ := hcore p hp hmod6 hrange
  refine ⟨k, fun n hn hbounds => ?_⟩
  have hmem : n ∈ Finset.Ico (p ^ k) (p ^ (k + 1)) := Finset.mem_Ico.mpr hbounds
  exact hk n hmem hn.2
