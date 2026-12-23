import OMAStatements.S_oeis_a260888

-- Reduction oeis-a260888.R1 of A260888: a pi(pn) - b pi(qn) = c, Sun's conjecture
-- Credit: @vmancier
namespace OMA.R_oeis_a260888_R1

def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → ∀ c : ℤ, 0 ≤ c → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (a : ℤ) * Nat.primeCounting (p * n) - b * Nat.primeCounting (q * n) = c

def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → ∀ c : ℤ, c < 0 → ∀ n : ℕ, 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (a : ℤ) * Nat.primeCounting (p * n) - b * Nat.primeCounting (q * n) = c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260888.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨p, q, hp, hq, h⟩ := h2 3 4 (by norm_num) (by norm_num) (by norm_num) (-2) (by norm_num) n hn
    refine ⟨p, q, hp, hq, ?_⟩
    push_cast at h
    omega
  · intro a b ha hb hab c n hn
    by_cases hc : 0 ≤ c
    · exact h1 a b ha hb hab c hc n hn
    · exact h2 a b ha hb hab c (by omega) n hn

end OMA.R_oeis_a260888_R1
