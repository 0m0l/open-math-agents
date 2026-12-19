import OMAReductions.R_oeis_a083557_R1_H2_R1

/-! After a prime first step from an odd start m, the next value
is the largest prime factor of 9*m+8. Any factor q at least m
has cofactor at most 9. Oddness and the residue modulo three leave
only cofactors 1, 5 and 7. -/
namespace OMA.R_oeis_a083557_R1_H2_R1_H1_R1

open OMA.S_oeis_a083557

private def Descends (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < orbit m n ∧ orbit m n < m

private theorem second_iterate {m : ℕ} (prime : (3*m+2).Prime) :
    orbit m 2 = gpf (9*m+8) := by
  have first : gpf (3*m+2) = 3*m+2 := by
    simp [gpf, prime.primeFactors]
  change gpf (3 * gpf (3*m+2) + 2) = _
  rw [first, show 3*(3*m+2)+2 = 9*m+8 by omega]

private theorem prime_factor_positive {N : ℕ} (size : 2 ≤ N) :
    0 < gpf N := by
  have hp := Nat.minFac_prime (show N ≠ 1 by omega)
  have hm : N.minFac ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd N, by omega⟩
  exact hp.pos.trans_le (Finset.le_sup (f := id) hm)

private theorem possible_cofactors {m q k : ℕ} (big : 10000 ≤ m)
    (odd : m % 2 = 1) (large : m ≤ q) (eq : 9*m+8 = q*k) :
    k = 1 ∨ k = 5 ∨ k = 7 := by
  have bound : k < 10 := by
    by_contra! h
    have hm := Nat.mul_le_mul_right 10 large
    have hq := Nat.mul_le_mul_left q h
    omega
  interval_cases k <;> omega

def H1 : Prop := ∀ m : ℕ, 10000 ≤ m → m % 2 = 1 →
  (3*m+2).Prime → (9*m+8).Prime → Descends m

def H2 : Prop := ∀ m q : ℕ, 10000 ≤ m → m % 2 = 1 →
  (3*m+2).Prime → q.Prime → m ≤ q →
  (9*m+8 = q*5 ∨ 9*m+8 = q*7) → Descends m

theorem main : H1 → H2 → OMA.R_oeis_a083557_R1_H2_R1.H1 := by
  intro h₁ h₂ m big odd prime
  by_cases desc : gpf (9*m+8) < m
  · refine ⟨2, ?_, ?_⟩
    · rw [second_iterate prime]
      exact prime_factor_positive (by omega)
    · rwa [second_iterate prime]
  · have le : m ≤ (9*m+8).primeFactors.sup id := by
      exact Nat.le_of_not_gt desc
    obtain ⟨q, hq, large⟩ := (Finset.le_sup_iff (s := (9*m+8).primeFactors)
      (f := id) (show ⊥ < m by exact (show 0 < m by omega))).mp le
    obtain ⟨qp, div, _⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨k, eq⟩ := div
    rcases possible_cofactors big odd large eq with rfl | rfl | rfl
    · exact h₁ m big odd prime (by simpa [eq] using qp)
    · exact h₂ m q big odd prime qp large (Or.inl eq)
    · exact h₂ m q big odd prime qp large (Or.inr eq)

end OMA.R_oeis_a083557_R1_H2_R1_H1_R1
