import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Prove there are no non-prime, non-square prime powers in (1000^2, 1000^2 + 1000].
-/

namespace OMA.P_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1

private lemma no_odd_prime_pow (p k : ℕ) (hp : p.Prime) (hk_ge : 3 ≤ k) (hk_odd : ¬ 2 ∣ k)
    (hlo : 1000000 < p ^ k) (hhi : p ^ k ≤ 1001000) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hk_lt : k < 20 := by
    by_contra hge
    have : 2 ^ 20 ≤ p ^ k := by
      calc 2 ^ 20 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ p ^ k := Nat.pow_le_pow_left hp2 k
    norm_num at this
    omega
  interval_cases k
  · have h1 : 100 < p := by by_contra h; push Not at h; have : p ^ 3 ≤ 100 ^ 3 := Nat.pow_le_pow_left h 3; norm_num at this; omega
    have h2 : p < 101 := by by_contra h; push Not at h; have : 101 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left h 3; norm_num at this; omega
    omega
  · exact hk_odd (by norm_num)
  · have h1 : 15 < p := by by_contra h; push Not at h; have : p ^ 5 ≤ 15 ^ 5 := Nat.pow_le_pow_left h 5; norm_num at this; omega
    have h2 : p < 16 := by by_contra h; push Not at h; have : 16 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left h 5; norm_num at this; omega
    omega
  · exact hk_odd (by norm_num)
  · have h1 : 7 < p := by by_contra h; push Not at h; have : p ^ 7 ≤ 7 ^ 7 := Nat.pow_le_pow_left h 7; norm_num at this; omega
    have h2 : p < 8 := by by_contra h; push Not at h; have : 8 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left h 7; norm_num at this; omega
    omega
  · exact hk_odd (by norm_num)
  · have h1 : 4 < p := by by_contra h; push Not at h; have : p ^ 9 ≤ 4 ^ 9 := Nat.pow_le_pow_left h 9; norm_num at this; omega
    have h2 : p < 5 := by by_contra h; push Not at h; have : 5 ^ 9 ≤ p ^ 9 := Nat.pow_le_pow_left h 9; norm_num at this; omega
    omega
  · exact hk_odd (by norm_num)
  · have h1 : 3 < p := by by_contra h; push Not at h; have : p ^ 11 ≤ 3 ^ 11 := Nat.pow_le_pow_left h 11; norm_num at this; omega
    have h2 : p < 4 := by by_contra h; push Not at h; have : 4 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left h 11; norm_num at this; omega
    omega
  · exact hk_odd (by norm_num)
  · have h1 : 2 < p := by by_contra h; push Not at h; have : p ^ 13 ≤ 2 ^ 13 := Nat.pow_le_pow_left h 13; norm_num at this; omega
    have h2 : p < 3 := by by_contra h; push Not at h; have : 3 ^ 13 ≤ p ^ 13 := Nat.pow_le_pow_left h 13; norm_num at this; omega
    omega
  · exact hk_odd (by norm_num)
  · have h1 : 2 < p := by by_contra h; push Not at h; have : p ^ 15 ≤ 2 ^ 15 := Nat.pow_le_pow_left h 15; norm_num at this; omega
    have h2 : p < 3 := by by_contra h; push Not at h; have : 3 ^ 15 ≤ p ^ 15 := Nat.pow_le_pow_left h 15; norm_num at this; omega
    omega
  · exact hk_odd (by norm_num)
  · have h1 : 2 < p := by by_contra h; push Not at h; have : p ^ 17 ≤ 2 ^ 17 := Nat.pow_le_pow_left h 17; norm_num at this; omega
    have h2 : p < 3 := by by_contra h; push Not at h; have : 3 ^ 17 ≤ p ^ 17 := Nat.pow_le_pow_left h 17; norm_num at this; omega
    omega
  · exact hk_odd (by norm_num)
  · have h1 : 2 < p := by by_contra h; push Not at h; have : p ^ 19 ≤ 2 ^ 19 := Nat.pow_le_pow_left h 19; norm_num at this; omega
    have h2 : p < 3 := by by_contra h; push Not at h; have : 3 ^ 19 ≤ p ^ 19 := Nat.pow_le_pow_left h 19; norm_num at this; omega
    omega

end OMA.P_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hpp hnp hns
  exfalso
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, hk_pos, rfl⟩ := hpp
  have hk_ne1 : k ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
  have hk_odd : ¬ 2 ∣ k := by
    intro ⟨m, hm⟩
    exact hns ⟨p ^ m, by rw [hm, mul_comm, pow_mul, sq]⟩
  have hk_ge : 3 ≤ k := by omega
  exact no_odd_prime_pow p k hp hk_ge hk_odd (by norm_num at hlo; exact hlo) (by norm_num at hhi; exact hhi)
