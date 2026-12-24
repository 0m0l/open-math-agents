import OMAReductions.R_oeis_a349576_R2

namespace OMA.R_oeis_a349576_R2_H2_R1

open OMA.S_oeis_a349576

/-- Minimal period `p = 3` cannot occur with `gcd > 1` infinitely often. -/
def H1 : Prop :=
  ¬ ∃ N : ℕ,
    (∀ n, N ≤ n → a (n + 3) = a n) ∧
    (∀ M, ∃ n, M ≤ n ∧ 1 < (pair n).2.gcd (pair n).1)

/-- Larger multiple-of-3 periods (`6 ≤ p`) cannot occur with `gcd > 1` infinitely often. -/
def H2 : Prop :=
  ¬ ∃ N p : ℕ, 6 ≤ p ∧ 3 ∣ p ∧
    (∀ n, N ≤ n → a (n + p) = a n) ∧
    (∀ M, ∃ n, M ≤ n ∧ 1 < (pair n).2.gcd (pair n).1)

theorem main : H1 → H2 → OMA.R_oeis_a349576_R2.H2 := by
  intro h1 h2 ⟨N, p, hp, h3, hper, hinf⟩
  by_cases hp3 : p = 3
  · subst hp3
    exact h1 ⟨N, hper, hinf⟩
  · have hp6 : 6 ≤ p := by
      obtain ⟨k, rfl⟩ := h3
      omega
    exact h2 ⟨N, p, hp6, ⟨p / 3, by obtain ⟨k, rfl⟩ := h3; omega⟩, hper, hinf⟩

end OMA.R_oeis_a349576_R2_H2_R1
