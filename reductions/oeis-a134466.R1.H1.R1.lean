import OMAReductions.R_oeis_a134466_R1

-- Reduction oeis-a134466.R1.H1.R1 of step oeis-a134466.R1.H1
-- Credit: @mrcoven94

namespace OMA.R_oeis_a134466_R1_H1_R1

open OMA.S_oeis_a134466 (a)

/-- In this band, the least optimal word cannot start with more than k + 1 zeros. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 2 ^ k + k ≤ n → n < 2 ^ (k + 1) + (k + 1) →
    2 ^ (n - (k + 2)) ≤ a n

/-- In this band, an optimal word can start with at least k + 1 zeros. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 2 ^ k + k ≤ n → n < 2 ^ (k + 1) + (k + 1) →
    a n < 2 ^ (n - (k + 1))

private theorem band (n : ℕ) :
    ∃ k : ℕ, 2 ^ k + k ≤ n + 1 ∧ n + 1 < 2 ^ (k + 1) + (k + 1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨k, hlo, hhi⟩ := ih
    by_cases h : n + 2 < 2 ^ (k + 1) + (k + 1)
    · exact ⟨k, by omega, h⟩
    · refine ⟨k + 1, by omega, ?_⟩
      rw [pow_succ (2 : ℕ) (k + 1)]
      omega

theorem main : H1 → H2 → OMA.R_oeis_a134466_R1.H1 := by
  intro lower upper n hn he
  by_cases htwo : n = 2
  · subst n
    exact False.elim ((by decide : a 2 ≠ a (2 - 1)) he)
  obtain ⟨k, hlo, hhi⟩ := band (n - 1)
  have hn' : n - 1 + 1 = n := by omega
  rw [hn'] at hlo hhi
  by_cases hstart : n = 2 ^ k + k
  · have hk : 1 ≤ k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      subst k
      norm_num at hstart
      omega
    exact ⟨k, hk, hstart⟩
  · have ha := lower n k hn hlo hhi
    have hb := upper (n - 1) k (by omega) (by omega) (by omega)
    have hexp : n - 1 - (k + 1) = n - (k + 2) := by omega
    rw [hexp, ← he] at hb
    exact False.elim (not_lt_of_ge ha hb)

end OMA.R_oeis_a134466_R1_H1_R1
