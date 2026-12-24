import OMAReductions.R_Erdos430_erdos_430_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos430_erdos_430_R1_H1_R1.H2 := by
  have key : ∀ n p r : ℕ, 0 < n → Even n → p.Prime → r.Prime → 3 ≤ p → 3 ≤ r →
      n < 2 * (p * p) → p ∣ n → r ∣ n → r ≠ p → r < p := by
    intro n p r hn0 hn hp hr hp3 hr3 hlt hpn hrn hne
    obtain ⟨k, rfl⟩ := hpn
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    have hk : Even k := by
      rcases Nat.even_mul.1 hn with h | h
      · exact absurd h (Nat.not_even_iff_odd.2 hpodd)
      · exact h
    obtain ⟨j, hj⟩ := hk
    have hrk : r ∣ k := by
      rcases (Nat.Prime.dvd_mul hr).1 hrn with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).1 h) hne
      · exact h
    have hrj : r ∣ j := by
      have : r ∣ 2 * j := by rw [show 2 * j = k by omega]; exact hrk
      rcases (Nat.Prime.dvd_mul hr).1 this with h | h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · exact h
    have hjlt : j < p := by nlinarith
    have hjpos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at hj; subst hj; simp at hn0
      · exact h
    exact lt_of_le_of_lt (Nat.le_of_dvd hjpos hrj) hjlt
  intro n p r hn he hp hr hp3 hr3 hnp hnr hpn hrn
  by_contra hne
  have h1 := key n p r hn he hp hr hp3 hr3 hnp hpn hrn (fun h => hne h.symm)
  have h2 := key n r p hn he hr hp hr3 hp3 hnr hrn hpn hne
  omega
