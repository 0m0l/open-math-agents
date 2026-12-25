import OMAReductions.R_oeis_a392241_R1

namespace OMA.R_oeis_a392241_R1_H2_R1

open OMA.S_oeis_a392241

/-- Non-decreasing block-length regime `j - i ≤ l - k`: strict monotonicity of `w` forces `b w i j < b w k l`. -/
def H1 : Prop :=
  let b (w : ℕ → ℕ+) (i j : ℕ) : ℕ+ := ∏ t ∈ Finset.Ico i j, w t
  let canon (w : ℕ → ℕ+) : Prop :=
    w 0 = 2 ∧
    (∀ n : Fin 999999999, w n < w (n.val+1)) ∧
    (∀ k ≤ 999999999, (w k : ℕ) ≠ 16 ∧ (w k : ℕ) ≠ 352 ∧ (w k : ℕ) ≠ 715) ∧
    (∀ i j k : ℕ, i+2 ≤ j → j ≤ k → k ≤ 999999999 → b w i j ≠ w k) ∧
    (∀ n : Fin 999999999, ∀ x : Fin (w (n.val+1) : ℕ), (w n : ℕ) < x.val →
      x.val = 16 ∨ x.val = 352 ∨ x.val = 715 ∨
      ∃ i j : ℕ, i+2 ≤ j ∧ j ≤ n.val+1 ∧ (b w i j : ℕ) = x.val)
  ∀ w : ℕ → ℕ+, canon w → ∀ i j k l : ℕ,
    i+2 ≤ j → j ≤ k → k+2 ≤ l → l ≤ 1000000000 → j - i ≤ l - k → b w i j ≠ b w k l

/-- Strictly shorter later-block regime `l - k < j - i`. -/
def H2 : Prop :=
  let b (w : ℕ → ℕ+) (i j : ℕ) : ℕ+ := ∏ t ∈ Finset.Ico i j, w t
  let canon (w : ℕ → ℕ+) : Prop :=
    w 0 = 2 ∧
    (∀ n : Fin 999999999, w n < w (n.val+1)) ∧
    (∀ k ≤ 999999999, (w k : ℕ) ≠ 16 ∧ (w k : ℕ) ≠ 352 ∧ (w k : ℕ) ≠ 715) ∧
    (∀ i j k : ℕ, i+2 ≤ j → j ≤ k → k ≤ 999999999 → b w i j ≠ w k) ∧
    (∀ n : Fin 999999999, ∀ x : Fin (w (n.val+1) : ℕ), (w n : ℕ) < x.val →
      x.val = 16 ∨ x.val = 352 ∨ x.val = 715 ∨
      ∃ i j : ℕ, i+2 ≤ j ∧ j ≤ n.val+1 ∧ (b w i j : ℕ) = x.val)
  ∀ w : ℕ → ℕ+, canon w → ∀ i j k l : ℕ,
    i+2 ≤ j → j ≤ k → k+2 ≤ l → l ≤ 1000000000 → l - k < j - i → b w i j ≠ b w k l

theorem main : H1 → H2 → OMA.R_oeis_a392241_R1.H2 := by
  intro h1 h2 w hcanon i j k l hij hjk hkl hl
  by_cases hlen : j - i ≤ l - k
  · exact h1 w hcanon i j k l hij hjk hkl hl hlen
  · exact h2 w hcanon i j k l hij hjk hkl hl (by omega)

end OMA.R_oeis_a392241_R1_H2_R1
