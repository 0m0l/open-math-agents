import OMAReductions.R_mo_513120_R3
import Mathlib

open OMA.S_mo_513120

-- Use the game rule of R1 in its pointwise form.
private theorem rule (n : ℕ) (hn : 2 ≤ n) :
    losing n = true ↔ ∀ p ∈ n.primeFactors, losing (n-p) = false := by
  rw [losing, dif_pos hn]
  simp [Nat.mem_primeFactors]

theorem OMA.solution : OMA.R_mo_513120_R3.H1 := by
  intro n he hc hl p hp h7
  obtain ⟨pp,dp,hn⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)
  have two : 2 ≤ n := le_trans (by omega : 2 ≤ p) (Nat.le_of_dvd (by omega) dp)
  have big : 2*p < n := by
    have dvd : 2*p ∣ n :=
      ((Nat.coprime_primes Nat.prime_two pp).mpr (by omega)).mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp he) dp
    have le := Nat.le_of_dvd (by omega : 0 < n) dvd
    apply lt_of_le_of_ne le
    intro e
    have sub : n.primeFactors.erase 2 ⊆ {p} := by
      intro r hr
      have hm := Finset.mem_of_mem_erase hr
      have rp := Nat.prime_of_mem_primeFactors hm
      have dr : r ∣ 2*p := e.symm ▸ Nat.dvd_of_mem_primeFactors hm
      rcases rp.dvd_mul.mp dr with d|d
      · exact (Finset.ne_of_mem_erase hr ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)).elim
      · exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp pp).mp d)
    have := Finset.card_le_card sub
    simp only [Finset.card_singleton] at this
    omega
  have win := (rule n two).mp hl p (Finset.mem_of_mem_erase hp)
  have ex : ∃ s ∈ (n-p).primeFactors, losing (n-p-s) = true := by
    by_contra! contra
    have lose := (rule (n-p) (by omega)).mpr fun s hs => by
      simpa using contra s hs
    simp [win] at lose
  obtain ⟨s,hs,ls⟩ := ex
  obtain ⟨sp,ds,_⟩ := Nat.mem_primeFactors.mp hs
  have sl : s < n-p := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) ds)
    intro eq
    have d : p ∣ s := eq.symm ▸ Nat.dvd_sub dp (dvd_refl _)
    have := (Nat.prime_dvd_prime_iff_eq pp sp).mp d
    omega
  have ne : s ≠ 2 := by
    rintro rfl
    have := even_iff_two_dvd.mp he
    have := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    omega
  exact ⟨s,n-p-s,sp,ne,Nat.dvd_sub ds (dvd_refl _),by omega,by omega,ls⟩
