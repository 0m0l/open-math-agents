import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H1_R1
import Mathlib

/- KNOWN. A special case of Bang–Zsigmondy, proved directly.
For x = 3t + 2 the factor x² - x + 1 is 3 times 3t(t+1) + 1.
The latter is odd and coprime to x + 1 = 3(t+1). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H1_R1.H1 := by
  intro j hj
  let x := (2 : ℕ) ^ (3 ^ (j - 1))
  have hx : 8 ≤ x := by
    have he : 3 ^ 1 ≤ (3 : ℕ) ^ (j - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hd : 3 ∣ x + 1 := by
    have ho : Odd ((3 : ℕ) ^ (j - 1)) := (by decide : Odd (3 : ℕ)).pow
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2 : ℕ) 1 ho
  obtain ⟨t, ht⟩ : ∃ t : ℕ, x = 3 * t + 2 := ⟨x / 3, by omega⟩
  let k := 3 * (t * (t + 1)) + 1
  have hk : 1 < k := by
    have : 0 < t := by omega
    unfold k
    have : 0 < 3 * (t * (t + 1)) := by positivity
    omega
  obtain ⟨q, hq, hdiv⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hnew : ¬ q ∣ x + 1 := by
    intro h
    have hmul : q ∣ 3 * (t * (t + 1)) := by
      rw [show 3 * (t * (t + 1)) = t * (x + 1) by rw [ht]; ring]
      exact dvd_mul_of_dvd_right h _
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hmul).mpr hdiv)
  have hodd : Odd k := by
    have he : Even (t * (t + 1)) := by
      rcases Nat.even_or_odd t with h | h
      · exact h.mul_right _
      · exact (h.add_one).mul_left _
    exact (he.mul_left 3).add_one
  have hgt : 3 < q := by
    have h2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨u, hu⟩ := hodd
      omega
    have h3 : q ≠ 3 := by rintro rfl; exact hnew hd
    have := hq.two_le
    omega
  refine ⟨q, hq, hgt, ?_, hnew⟩
  have he : (3 : ℕ) ^ j = 3 ^ (j - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
  rw [he, pow_mul]
  change q ∣ x ^ 3 + 1
  rw [show x ^ 3 + 1 = (x + 1) * 3 * k by unfold k; rw [ht]; ring]
  exact dvd_mul_of_dvd_right hdiv _
