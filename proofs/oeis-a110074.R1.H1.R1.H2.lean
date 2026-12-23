import OMAReductions.R_oeis_a110074_R1_H1_R1

-- The equality gives exactly two factors of 2 in φ(v). With three or
-- more distinct odd prime factors the totient would be divisible by 8.
open OMA.R_oeis_a110074_R1_H1_R1 (odd_of_dvd)

theorem OMA.solution : OMA.R_oeis_a110074_R1_H1_R1.H2 := by
  intro v hv h6 hsq hnp hmod heq
  exfalso
  have large (p : ℕ) (hp : p.Prime) (hd : p ∣ v) : 5 ≤ p := by
    have hodd := odd_of_dvd h6 hp hd
    have hne : p ≠ 3 := by
      intro e
      subst p
      have hh : 3 ∣ Nat.gcd 6 v := Nat.dvd_gcd (by decide) hd
      rw [h6] at hh
      omega
    have := hp.two_le
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
  have pl := large p hp hd
  have po := odd_of_dvd h6 hp hd
  obtain ⟨w, hw⟩ := hd
  have hw1 : w ≠ 1 := by
    rintro rfl
    rw [mul_one] at hw
    exact hnp (hw.symm ▸ hp)
  obtain ⟨q,hq,hdq⟩ := Nat.exists_prime_and_dvd hw1
  have hqv : q ∣ v := by rw [hw]; exact dvd_mul_of_dvd_right hdq p
  have ql := large q hq hqv
  have qo := odd_of_dvd h6 hq hqv
  obtain ⟨t, rfl⟩ := hdq
  rw [hw] at hsq heq
  obtain ⟨hpqt, _, hqt⟩ := Nat.squarefree_mul_iff.mp hsq
  rw [Nat.totient_mul hpqt, Nat.totient_mul (Nat.coprime_of_squarefree_mul hqt),
      Nat.totient_prime hp, Nat.totient_prime hq] at heq
  have ht : t = 1 := by
    by_contra ht1
    have htd : t ∣ v := by
      rw [hw]
      exact dvd_mul_of_dvd_right (dvd_mul_left t q) p
    have ht2 : ¬ 2 ∣ t := by
      intro h
      have := h.trans htd
      omega
    have hgt : 2 < t := by omega
    obtain ⟨a, ha⟩ : 2 ∣ p - 1 := by omega
    obtain ⟨b, hb⟩ : 2 ∣ q - 1 := by omega
    obtain ⟨c, hc⟩ := Nat.totient_even hgt
    have h8 : 8 ∣ (p - 1) * ((q - 1) * t.totient) := by
      rw [ha, hb, hc]
      exact ⟨a*b*c, by ring⟩
    omega
  rw [ht, Nat.totient_one, mul_one, mul_one] at heq
  obtain ⟨a, ha⟩ : ∃ a : ℕ, p = a+5 := ⟨p-5, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, q = b+5 := ⟨q-5, by omega⟩
  rw [ha, hb, show a+5-1 = a+4 by omega, show b+5-1 = b+4 by omega] at heq
  nlinarith
