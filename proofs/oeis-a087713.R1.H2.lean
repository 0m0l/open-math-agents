import OMAReductions.R_oeis_a087713_R1

namespace A8A087713

open OMA.S_oeis_a087713

lemma small_factor (f x q : ℕ) (hf : f.Prime) (hfx : f ∣ x) (hx0 : 0 < x) (hxe : 2 ∣ x)
    (hxq : x < 2 * q) (hq : 3 ≤ q) : f < q := by
  by_cases h2 : f = 2
  · omega
  · have hcop : Nat.Coprime 2 f := (Nat.coprime_primes Nat.prime_two hf).mpr (Ne.symm h2)
    have h2f : 2 * f ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hxe hfx
    have := Nat.le_of_dvd hx0 h2f
    omega

lemma term_lt (r q : ℕ) (hr : r.Prime) (hq : 5 ≤ q) (hrq : r + 1 < 2 * q) :
    termAtPrime r < q := by
  unfold termAtPrime
  rw [Finset.sup_lt_iff (show (⊥ : ℕ) < q from (show 0 < q by omega))]
  intro f hf
  rw [Nat.mem_primeFactors] at hf
  obtain ⟨hfp, hfd, hne⟩ := hf
  rcases hr.eq_two_or_odd with h2 | hodd
  · subst h2
    have h3 : f ∣ 3 := by simpa using hfd
    have := Nat.le_of_dvd (by norm_num) h3
    simp only [id]
    omega
  · have h3 := hr.two_le
    simp only [id]
    rcases (Nat.Prime.dvd_mul hfp).mp hfd with h | h
    · exact small_factor f (r - 1) q hfp h (by omega) (by omega) (by omega) (by omega)
    · exact small_factor f (r + 1) q hfp h (by omega) (by omega) (by omega) (by omega)

lemma term_eq (p q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p = 2 * q - 1 ∨ p = 2 * q + 1) : termAtPrime p = q := by
  unfold termAtPrime
  have hne : (p - 1) * (p + 1) ≠ 0 := by
    apply Nat.mul_ne_zero <;> omega
  apply le_antisymm
  · apply Finset.sup_le
    intro f hf
    rw [Nat.mem_primeFactors] at hf
    obtain ⟨hfp, hfd, _⟩ := hf
    simp only [id]
    have hqf : f ∣ 2 * q → f ≤ q := by
      intro h
      rcases (Nat.Prime.dvd_mul hfp).mp h with h' | h'
      · have := Nat.le_of_dvd (by norm_num) h'
        omega
      · exact Nat.le_of_dvd hq.pos h'
    rcases hp with rfl | rfl
    · rcases (Nat.Prime.dvd_mul hfp).mp hfd with h | h
      · exact (small_factor f (2 * q - 1 - 1) q hfp h (by omega)
          ⟨q - 1, by omega⟩ (by omega) (by omega)).le
      · apply hqf
        rwa [show 2 * q - 1 + 1 = 2 * q by omega] at h
    · rcases (Nat.Prime.dvd_mul hfp).mp hfd with h | h
      · apply hqf
        rwa [show 2 * q + 1 - 1 = 2 * q by omega] at h
      · have hodd := hq.eq_two_or_odd.resolve_left (by omega)
        have h2 : f ∣ 2 * (q + 1) := by
          rwa [show 2 * q + 1 + 1 = 2 * (q + 1) by ring] at h
        rcases (Nat.Prime.dvd_mul hfp).mp h2 with h' | h'
        · have := Nat.le_of_dvd (by norm_num) h'
          omega
        · exact (small_factor f (q + 1) q hfp h' (by omega) ⟨(q + 1) / 2, by omega⟩
            (by omega) (by omega)).le
  · have hmem : q ∈ ((p - 1) * (p + 1)).primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨hq, ?_, hne⟩
      rcases hp with rfl | rfl
      · apply Dvd.dvd.mul_left
        exact ⟨2, by omega⟩
      · apply Dvd.dvd.mul_right
        exact ⟨2, by omega⟩
    exact Finset.le_sup (f := id) hmem

end A8A087713

open OMA.S_oeis_a087713 A8A087713

theorem OMA.solution : OMA.R_oeis_a087713_R1.H2 := by
  intro q hq2 hq hor
  by_cases hq3 : q = 3
  · subst hq3
    refine ⟨2, Nat.prime_two, OMA.R_oeis_a087713_R1.term_two, ?_⟩
    intro r hr hrp
    exact absurd hrp (by interval_cases r <;> norm_num)
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    have hodd := hq.eq_two_or_odd.resolve_left hq2
    rcases (show q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with h | h | h
    · exact absurd h hq3
    · omega
    · exact h
  by_cases hm : (2 * q - 1).Prime
  · refine ⟨2 * q - 1, hm, term_eq _ q hq hq5 (Or.inl rfl), ?_⟩
    intro r hr hrp
    have hro : r = 2 ∨ r % 2 = 1 := hrp.eq_two_or_odd
    apply term_lt r q hrp hq5
    omega
  · have hp : (2 * q + 1).Prime := hor.resolve_left hm
    refine ⟨2 * q + 1, hp, term_eq _ q hq hq5 (Or.inr rfl), ?_⟩
    intro r hr hrp
    have hro : r = 2 ∨ r % 2 = 1 := hrp.eq_two_or_odd
    have hr1 : r ≠ 2 * q - 1 := by
      rintro rfl
      exact hm hrp
    apply term_lt r q hrp hq5
    omega
