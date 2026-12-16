import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2.R2.H2.R1
-- Credit: @survexman
-- The set is empty. Write q = (1 + 2 ^ a) / 3, a prime of T. If a = 5 mod 6 then q = 2 mod 3.
-- If a = 1 mod 6 then 1 + q = 4 * r with r = 2 mod 3, r odd and 5 not dividing r; every prime
-- factor of r lies in T, hence is 1 mod 3, so r = 1 mod 3, a contradiction.

namespace OMA.S179Erdos1052H1

lemma prod_mod3 (l : List ℕ) (h : ∀ x ∈ l, x % 3 = 1) : l.prod % 3 = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, Nat.mul_mod, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

lemma cycle (k : ℕ) : 64 ^ (k + 1) % 180 = 64 ∨ 64 ^ (k + 1) % 180 = 136 := by
  induction k with
  | zero => left; norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

lemma pow9 (k : ℕ) : 64 ^ k % 9 = 1 := by
  rw [Nat.pow_mod]; norm_num

end OMA.S179Erdos1052H1

open OMA.S179Erdos1052H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  refine Set.finite_empty.subset ?_
  rintro a ⟨ha5, hodd, h3, hq, T, hT1, hT2, hT3⟩
  exfalso
  obtain ⟨b, rfl⟩ := hodd
  have hm6 : b % 3 = 0 ∨ b % 3 = 2 := by omega
  rcases hm6 with hb | hb
  · -- a = 6k + 1
    obtain ⟨k, hk⟩ : ∃ k, b = 3 * (k + 1) := ⟨b / 3 - 1, by omega⟩
    subst hk
    have hpow : 2 ^ (2 * (3 * (k + 1)) + 1) = 64 ^ (k + 1) * 2 := by
      rw [pow_succ, pow_mul, pow_mul]; norm_num
    rw [hpow] at hq hT1
    set q := (1 + 64 ^ (k + 1) * 2) / 3 with hqdef
    have hqd : q ∣ 1 + 64 ^ (k + 1) * 2 := ⟨3, by rcases cycle k with h | h <;> omega⟩
    have hqT : q ∈ T := hT1 q hq (by rcases cycle k with h | h <;> omega)
      (by rcases cycle k with h | h <;> omega) hqd
    set r := (1 + q) / 4 with hrdef
    have hr0 : r ≠ 0 := by rcases cycle k with h | h <;> omega
    have hr3 : r % 3 = 2 := by rcases cycle k with h | h <;> omega
    have hr2 : r % 2 = 1 := by rcases cycle k with h | h <;> omega
    have hr5 : r % 5 ≠ 0 := by rcases cycle k with h | h <;> omega
    have hrd : r ∣ 1 + q := ⟨4, by rcases cycle k with h | h <;> omega⟩
    have hall : ∀ s ∈ r.primeFactorsList, s % 3 = 1 := by
      intro s hs
      have sp := Nat.prime_of_mem_primeFactorsList hs
      have sd := Nat.dvd_of_mem_primeFactorsList hs
      have s2 : s ≠ 2 := by
        rintro rfl; omega
      have s5 : s ≠ 5 := by
        rintro rfl; omega
      have s3 : s ≠ 3 := by
        rintro rfl; omega
      have hs3 := hT3 s (hT2 q hqT s sp s2 s5 (sd.trans hrd))
      rcases Nat.lt_or_ge s 3 with hlt | hge
      · have := sp.two_le; omega
      · have h3s : ¬ 3 ∣ s := by
          intro h
          rcases sp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
        omega
    have := prod_mod3 _ hall
    rw [Nat.prod_primeFactorsList hr0] at this
    omega
  · -- a = 6k + 5
    obtain ⟨k, hk⟩ : ∃ k, b = 3 * k + 2 := ⟨b / 3, by omega⟩
    subst hk
    have hpow : 2 ^ (2 * (3 * k + 2) + 1) = 64 ^ k * 32 := by
      rw [show 2 * (3 * k + 2) + 1 = 6 * k + 5 by ring, pow_add, pow_mul]; norm_num
    rw [hpow] at hq hT1
    have h9 := pow9 k
    have hqd : (1 + 64 ^ k * 32) / 3 ∣ 1 + 64 ^ k * 32 := ⟨3, by omega⟩
    have hqT := hT1 _ hq (by omega) (by omega) hqd
    have := hT3 _ hqT
    omega
