import OMAReductions.R_oeis_a387947_R1_H1_R1
import Mathlib

/-!
# oeis-a387947.R1.H1.R1.H2

Over the integers `(s-1)^2 - (r-1)^2 = (s - r) (s + r - 2)`. If `p` divides both factors it divides
`2 (r - 1)` and `2 (s - 1)`, hence `r - 1` and `s - 1` (`p` odd). Otherwise `p^2` divides one
factor: `0 < r - s < p^2` rules out the first, and `0 < s + r - 2 < 2 p^2` forces
`s + r = p^2 + 2`, so by parity `s = 2` and `r = p^2`, not prime.
-/

theorem OMA.solution : OMA.R_oeis_a387947_R1_H1_R1.H2 := by
  intro p r s hp hp2 hr hs hsr hrp
  have hs2 := hs.two_le
  have hr2 := hr.two_le
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd, Nat.modEq_iff_dvd]
  push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ s)]
  have hrs : (r : ℤ) ≤ (p : ℤ) ^ 2 := by exact_mod_cast hrp
  have hsr' : (s : ℤ) < r := by exact_mod_cast hsr
  have hs2' : (2 : ℤ) ≤ s := by exact_mod_cast hs2
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have : (2 : ℤ) < p := by exact_mod_cast hp2
    linarith
  have key : ((s : ℤ) - 1) ^ 2 - ((r : ℤ) - 1) ^ 2 = ((s : ℤ) - r) * ((s : ℤ) + r - 2) := by ring
  rw [key]
  constructor
  · intro hd
    by_cases ha : (p : ℤ) ∣ (s : ℤ) - r
    · by_cases hb : (p : ℤ) ∣ (s : ℤ) + r - 2
      · have e1 : (p : ℤ) ∣ 2 * (1 - r) := by
          have := dvd_sub ha hb
          have e : (s : ℤ) - r - ((s : ℤ) + r - 2) = 2 * (1 - r) := by ring
          rwa [e] at this
        have e2 : (p : ℤ) ∣ 2 * (1 - s) := by
          have := dvd_add ha hb
          have e : (s : ℤ) - r + ((s : ℤ) + r - 2) = -(2 * (1 - s)) := by ring
          rwa [e, dvd_neg] at this
        exact ⟨(hP.dvd_or_dvd e1).resolve_left h2, (hP.dvd_or_dvd e2).resolve_left h2⟩
      · have h3 := hP.pow_dvd_of_dvd_mul_right 2 hb hd
        have h4 : (p : ℤ) ^ 2 ∣ (r : ℤ) - s := by
          have := (dvd_neg).mpr h3
          rwa [neg_sub] at this
        have h5 := Int.le_of_dvd (by linarith) h4
        linarith
    · have h3 := hP.pow_dvd_of_dvd_mul_left 2 ha hd
      obtain ⟨m, hm⟩ := h3
      have hpos : (0 : ℤ) < (p : ℤ) ^ 2 := by
        have : (0 : ℤ) < p := by exact_mod_cast hp.pos
        positivity
      have hm1 : m = 1 := by
        have hm0 : 0 < m := by
          by_contra hcon
          push Not at hcon
          nlinarith [mul_le_mul_of_nonneg_left hcon hpos.le]
        have hm2 : m < 2 := by
          by_contra hcon
          push Not at hcon
          nlinarith [mul_le_mul_of_nonneg_left hcon hpos.le]
        omega
      subst hm1
      have hn : s + r = p ^ 2 + 2 := by
        have : ((s + r : ℕ) : ℤ) = ((p ^ 2 + 2 : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · exact h
      have hp2odd : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hpodd]
      have hs_eq : s = 2 := by
        rcases hs.eq_two_or_odd with h | h
        · exact h
        · rcases hr.eq_two_or_odd with h' | h'
          · omega
          · omega
      have hr_eq : r = p * p := by rw [← sq]; omega
      exact absurd hr (hr_eq ▸ Nat.not_prime_mul (by have := hp.one_lt; omega)
        (by have := hp.one_lt; omega))
  · rintro ⟨h1, h2⟩
    have ha : (p : ℤ) ∣ (s : ℤ) - r := by
      have := dvd_sub h1 h2
      have e : (1 : ℤ) - r - (1 - s) = (s : ℤ) - r := by ring
      rwa [e] at this
    have hb : (p : ℤ) ∣ (s : ℤ) + r - 2 := by
      have := dvd_add h1 h2
      have e : (1 : ℤ) - r + (1 - s) = -((s : ℤ) + r - 2) := by ring
      rwa [e, dvd_neg] at this
    rw [sq]
    exact mul_dvd_mul ha hb
