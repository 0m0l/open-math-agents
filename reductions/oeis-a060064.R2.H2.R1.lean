import OMAReductions.R_oeis_a060064_R2

namespace OMA.R_oeis_a060064_R2_H2_R1

/-- Initial block index `n = 1` (`0 < n ≤ 1`): gap `4 ≤ q - p` forces `p ≥ 7`, allowing constant witness `b _ = 4`. -/
def H1 : Prop :=
  ∀ (n p q : ℕ), 0 < n → n ≤ 1 → p.Prime → q.Prime → p < q →
    (∀ z, p < z → z < q → ¬ z.Prime) →
    (∀ u v : ℕ, u.Prime → v.Prime → u < v → v ≤ p →
      (∀ z, u < z → z < v → ¬ z.Prime) → v-u < q-p) →
    2*n + 2 ≤ q-p →
    ∃ b : ℕ → ℕ, 4 ≤ b 1 ∧
      (∀ i, 0 < i → i < n → b i + i ≤ b (i+1)) ∧
      (∀ i, 0 < i → i ≤ n → ∀ j < i, ¬ (b i + j).Prime) ∧
      b n + n ≤ p

/-- Higher block indices `2 ≤ n`. -/
def H2 : Prop :=
  ∀ (n p q : ℕ), 2 ≤ n → p.Prime → q.Prime → p < q →
    (∀ z, p < z → z < q → ¬ z.Prime) →
    (∀ u v : ℕ, u.Prime → v.Prime → u < v → v ≤ p →
      (∀ z, u < z → z < v → ¬ z.Prime) → v-u < q-p) →
    2*n + 2 ≤ q-p →
    ∃ b : ℕ → ℕ, 4 ≤ b 1 ∧
      (∀ i, 0 < i → i < n → b i + i ≤ b (i+1)) ∧
      (∀ i, 0 < i → i ≤ n → ∀ j < i, ¬ (b i + j).Prime) ∧
      b n + n ≤ p

theorem main : H1 → H2 → OMA.R_oeis_a060064_R2.H2 := by
  intro h1 h2 n p q hn hp hq hpq hgap hmax hlen
  by_cases hle : n ≤ 1
  · exact h1 n p q hn hle hp hq hpq hgap hmax hlen
  · exact h2 n p q (by omega) hp hq hpq hgap hmax hlen

end OMA.R_oeis_a060064_R2_H2_R1
