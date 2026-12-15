import OMAReductions.R_Erdos137_erdos_137_R1_H2_R2

-- Step Erdos137.erdos_137.R1.H2.R2.H2: hypothesis H2 of reduction Erdos137.erdos_137.R1.H2.R2
-- Credit: @poyih
-- H2 := ∀ e a b : ℕ, (2 ^ (e + 2) * a ^ 2 * b ^ 3).Powerful

/-! `Nat.Powerful = Nat.Full 2`, i.e. `∀ p ∈ n.primeFactors, p ^ 2 ∣ n`. A prime factor `p` of
`2 ^ (e + 2) * a ^ 2 * b ^ 3` divides `2 ^ (e + 2)` (so `p = 2` and `2 ^ 2 ∣ 2 ^ (e + 2)`), or `a ^ 2`
(so `p ∣ a` and `p ^ 2 ∣ a ^ 2`), or `b ^ 3` (so `p ∣ b` and `p ^ 2 ∣ b ^ 3`). -/

theorem OMA.solution : OMA.R_Erdos137_erdos_137_R1_H2_R2.H2 := by
  intro e a b
  show ∀ p ∈ (2 ^ (e + 2) * a ^ 2 * b ^ 3).primeFactors, p ^ 2 ∣ 2 ^ (e + 2) * a ^ 2 * b ^ 3
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ 2 ^ (e + 2) * a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h12 | hb
  · rcases (Nat.Prime.dvd_mul hpp).mp h12 with h2 | ha
    · have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (Nat.Prime.dvd_of_dvd_pow hpp h2)
      subst hp2
      have h4 : 2 ^ 2 ∣ 2 ^ (e + 2) := pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4 _) _
    · have hpa : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd (Nat.Prime.dvd_of_dvd_pow hpp ha) 2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa _) _
  · have hpb : p ^ 2 ∣ b ^ 3 :=
      pow_dvd_pow_of_dvd_of_le (Nat.Prime.dvd_of_dvd_pow hpp hb) (by norm_num)
    exact dvd_mul_of_dvd_right hpb _
