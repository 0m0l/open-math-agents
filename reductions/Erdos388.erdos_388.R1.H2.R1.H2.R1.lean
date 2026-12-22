import OMAReductions.R_Erdos388_erdos_388_R1_H2_R1

namespace OMA.R_Erdos388_erdos_388_R1_H2_R1_H2_R1

/-- A factorial dividing a nonzero binomial coefficient has logarithmically small index. -/
def H1 : Prop :=
  ∀ n r d : ℕ, r ≤ n → d.factorial ∣ n.choose r → d / 2 ≤ Nat.log 2 n

/-- It remains to bound the lower length in the logarithmic gap regime.
The normalized upper binomial coefficient contains the entire factorial of the gap. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ a k b r : ℕ, 3 < k → 3 < r → a + k ≤ b →
    (k - r) / 2 ≤ Nat.log 2 (b + r) →
    (k - r).factorial ∣ (b + r).choose r →
    k.factorial * (a + k).choose k = r.factorial * (b + r).choose r → k ≤ K

theorem evenFactors (t : ℕ) : 2 ^ t ∣ (2 * t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.mul_succ 2 t, Nat.factorial_succ, Nat.factorial_succ]
    have h := Nat.mul_dvd_mul (show 2 ∣ 2 * t + 2 by omega) ih
    rw [Nat.mul_comm (2 ^ t)]
    exact h.trans (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _))

theorem factorialBound : H1 := by
  intro n r d hr hd
  have h : 2 ^ (d / 2) ∣ n.choose r :=
    (evenFactors _).trans ((Nat.factorial_dvd_factorial (by omega : 2 * (d / 2) ≤ d)).trans hd)
  exact ((Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.choose_pos hr).ne').mp h).trans Nat.factorization_choose_le_log

private theorem block (a k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (a + i) = k.factorial * (a + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.ascFactorial_succ,
      Nat.mul_comm, show a + (k + 1) = a + 1 + k by omega]

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨K, ?_⟩
  intro a k b r hk hr hab he
  rw [block, block] at he
  have hd : (k - r).factorial ∣ (b + r).choose r := by
    by_cases h : r ≤ k
    · apply Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos r)
      rw [← he]
      exact (Nat.factorial_mul_factorial_dvd_factorial h).trans (dvd_mul_right _ _)
    · simp [Nat.sub_eq_zero_of_le (by omega : k ≤ r)]
  exact hK a k b r hk hr hab (h1 _ _ _ (by omega) hd) hd he

end OMA.R_Erdos388_erdos_388_R1_H2_R1_H2_R1
