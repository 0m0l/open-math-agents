import OMAReductions.R_oeis_a124129_R1

-- Reduction oeis-a124129.R1.H2.R1 of step oeis-a124129.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a124129_R1_H2_R1

/-- Compare the positions of consecutive primes across the cut at `n^2 + n`. -/
def H1 : Prop :=
  ∀ n p q : ℕ, 32 ≤ p → p.Prime → p % 4 = 3 → q.Prime →
    n ^ 2 < p → p ≤ n ^ 2 + n → n ^ 2 + n < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    q - (n ^ 2 + n) ≤ p - n ^ 2

/-- Compare the positions of consecutive primes across the cut at `(n + 1)^2`. -/
def H2 : Prop :=
  ∀ n p q : ℕ, 32 ≤ p → p.Prime → p % 4 = 3 → q.Prime →
    n ^ 2 + n < p → p ≤ (n + 1) ^ 2 → (n + 1) ^ 2 < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    q - (n + 1) ^ 2 < p - (n ^ 2 + n)

theorem main : H1 → H2 → OMA.R_oeis_a124129_R1.H2 := by
  intro hmid hsq p hp hm he
  by_cases hsmall : p < 32
  · have hfinite : ∀ a : Fin 32, Nat.Prime a.val → a.val % 4 = 3 →
        a.val ∉ ([3, 7, 23, 31] : List ℕ) → a.val = 11 ∨ a.val = 19 := by
      decide
    rcases hfinite ⟨p, hsmall⟩ hp hm he with rfl | rfl
    · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  have hp32 : 32 ≤ p := Nat.le_of_not_gt hsmall
  have hex : ∃ q : ℕ, p < q ∧ q.Prime :=
    Nat.exists_infinite_primes (p + 1)
  let q := Nat.find hex
  obtain ⟨hpq, hq⟩ : p < q ∧ q.Prime := Nat.find_spec hex
  have hconsec (r : ℕ) (hpr : p < r) (hrq : r < q) : ¬ r.Prime :=
    fun hr => Nat.find_min hex hrq ⟨hpr, hr⟩
  let n := (p - 1).sqrt
  have hlo' : n ^ 2 ≤ p - 1 := Nat.sqrt_le' _
  have hhi' : p - 1 < (n + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hlo : n ^ 2 < p := by omega
  have hhi : p ≤ (n + 1) ^ 2 := by omega
  have hwidth : (n + 1) ^ 2 = n ^ 2 + n + (n + 1) := by ring
  have hgap : q - p ≤ n := by
    by_cases hpMid : p ≤ n ^ 2 + n
    · by_cases hqMid : q ≤ n ^ 2 + n
      · omega
      · have hoff := hmid n p q hp32 hp hm hq hlo hpMid (by omega) hconsec
        omega
    · by_cases hqSq : q ≤ (n + 1) ^ 2
      · omega
      · have hoff := hsq n p q hp32 hp hm hq (by omega) hhi (by omega) hconsec
        omega
  exact ⟨q, hq, hpq, (Nat.pow_le_pow_left hgap 2).trans_lt hlo⟩

end OMA.R_oeis_a124129_R1_H2_R1
