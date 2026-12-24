import OMAReductions.R_oeis_a302174_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a302174_R1_H2_R1_H3_R1.H1 := by
  intro k u v t hk hu hv hc _ he
  -- The bases have matching parity, and coprimality rules out two even bases.
  have htwo : (2 * t)^2 = 4 * t^2 := by ring
  have hpar : Odd u ↔ Odd v := by
    rw [← Nat.odd_pow_iff (n := u) (show k ≠ 0 by omega),
      ← Nat.odd_pow_iff (n := v) (show k ≠ 0 by omega),
      ← Nat.even_add', he, htwo, Nat.even_iff]
    omega
  have hou : Odd u := by
    by_contra h
    have h' := mt hpar.mpr h
    rw [Nat.odd_iff] at h h'
    have hg := Nat.dvd_gcd (show 2 ∣ u by omega) (show 2 ∣ v by omega)
    rw [hc.gcd_eq_one] at hg
    omega
  have hov := hpar.mp hou
  -- For even k both terms are odd squares, hence each is 1 modulo 4.
  have hodd : ¬ 2 ∣ k := by
    rintro ⟨j, hj⟩
    have hs (a : ℕ) (ha : Odd a) : a ^ k % 4 = 1 := by
      rw [hj, mul_comm 2, pow_mul, Nat.pow_mod]
      have h := Nat.odd_iff.mp (show Odd (a ^ j) from ha.pow)
      have hl := Nat.mod_lt (a ^ j) (by decide : 0 < 4)
      interval_cases h' : a ^ j % 4 <;> norm_num <;> omega
    have hs₁ := hs u hou
    have hs₂ := hs v hov
    omega
  -- Retain 9 if possible. Otherwise remove at most one factor of 3.
  obtain ⟨p, hp, hpo, hpd⟩ : ∃ p : ℕ, (p = 9 ∨ (p.Prime ∧ 5 ≤ p)) ∧ Odd p ∧ p ∣ k := by
    by_cases h9 : 9 ∣ k
    · exact ⟨9, Or.inl rfl, by decide, h9⟩
    obtain ⟨q, hq, hq3, hqk⟩ : ∃ q : ℕ, 1 < q ∧ ¬ 3 ∣ q ∧ q ∣ k := by
      by_cases h3 : 3 ∣ k
      · exact ⟨k / 3, by omega, by omega, 3, by omega⟩
      · exact ⟨k, by omega, h3, dvd_refl _⟩
    have hprime := Nat.minFac_prime (show q ≠ 1 by omega)
    have hd := Nat.minFac_dvd q
    have hd' := hd.trans hqk
    have h2 : q.minFac ≠ 2 := by rintro h; exact hodd (h ▸ hd')
    have h3 : q.minFac ≠ 3 := by rintro h; exact hq3 (h ▸ hd)
    have ho := hprime.eq_two_or_odd'.resolve_left h2
    have hl := hprime.two_le
    refine ⟨q.minFac, Or.inr ⟨hprime, ?_⟩, ho, hd'⟩
    rw [Nat.odd_iff] at ho
    omega
  obtain ⟨j, hj⟩ := hpd
  have hj' : 0 < j := Nat.pos_of_mul_pos_left (show 0 < p * j by omega)
  refine ⟨p, u ^ j, v ^ j, hp, hpo, pow_pos hu _, pow_pos hv _, hou.pow, hov.pow, ?_, ?_⟩
  · rwa [Nat.coprime_pow_left_iff hj', Nat.coprime_pow_right_iff hj']
  · rw [← pow_mul, ← pow_mul, mul_comm j, ← hj]
    exact he
