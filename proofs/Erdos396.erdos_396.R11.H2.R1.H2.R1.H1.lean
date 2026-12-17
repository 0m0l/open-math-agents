import OMAReductions.R_Erdos396_erdos_396_R11_H2_R1_H2_R1

-- Earlier proof by @parton69.

/-! Strip the low digits with `Nat.digits_base_pow_mul`, then use the cubic
bound to show that at most the units digit of the cofactor contributes. -/

private def high (p n : ℕ) : ℕ := ((p.digits n).filter fun d => p / 2 < d).length

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R1.H1 := by
  intro p n e q i hp he hq hi hn
  change high p n = high p q ∧ (2 * n < p ^ 3 → (e ≤ high p q ↔ _))
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hn, pow_succ', mul_assoc, add_comm, high,
      Nat.digits_add p (by omega) i _ (by omega) (Or.inr (by positivity)),
      Nat.digits_base_pow_mul (by omega) hq]
    simp [high, not_lt.mpr hi]
  · intro hcube
    have hpq : p * q ≤ n := (Nat.mul_le_mul_right q (le_self_pow (by omega) he.ne')).trans
      (hn ▸ Nat.le_add_right _ _)
    have hsmall : q / p ≤ p / 2 := by
      have hprod : p ^ 2 * (2 * (q / p)) < p ^ 2 * p := by
        calc
          _ = 2 * (p * (p * (q / p))) := by ring
          _ ≤ 2 * (p * q) := by gcongr; exact Nat.mul_div_le _ _
          _ ≤ 2 * n := by gcongr
          _ < _ := by rwa [← pow_succ]
      have := Nat.lt_of_mul_lt_mul_left hprod
      omega
    have htail : high p (q / p) = 0 := by
      rcases eq_or_ne (q / p) 0 with hz | hz
      · simp [high, hz]
      rw [high, Nat.digits_of_lt _ _ hz (by omega)]
      simp [not_lt.mpr hsmall]
    unfold high at htail ⊢
    rw [Nat.digits_def' (by omega) hq]
    by_cases h : p / 2 < q % p <;> simp [h, htail] <;> omega
