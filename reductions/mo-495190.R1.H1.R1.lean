import OMAReductions.R_mo_495190_R1

-- Reduction mo-495190.R1.H1.R1 of step mo-495190.R1.H1
-- Credit: @EN1AK

namespace OMA.R_mo_495190_R1_H1_R1

/-- The prime-modulus case, with the original mixed-totient hypothesis preserved. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    (¬ ∃ t : ℕ, p.totient = 2 ^ (t + 1)) →
      ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p.totient

/-- The square-modulus case supplies a bounded prime primitive root. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    ∃ q : ℕ, q.Prime ∧ q < p ^ 2 ∧ orderOf (q : ZMod (p ^ 2)) = (p ^ 2).totient

/-- A primitive root modulo the square of an odd prime lifts to every higher power. -/
def H3 : Prop :=
  ∀ p q k : ℕ, p.Prime → Odd p → 2 ≤ k →
    orderOf (q : ZMod (p ^ 2)) = (p ^ 2).totient →
      orderOf (q : ZMod (p ^ k)) = (p ^ k).totient

theorem main : H1 → H2 → H3 → OMA.R_mo_495190_R1.H1 := by
  intro h1 h2 h3 p k hp hodd hk hnot
  by_cases hk1 : k = 1
  · subst k
    rw [pow_one]
    exact h1 p hp hodd (by simpa using hnot)
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨q, hq, hqlt, ho⟩ := h2 p hp hodd
    exact ⟨q, hq, lt_of_lt_of_le hqlt (pow_le_pow_right₀ hp.one_lt.le hk2),
      h3 p q k hp hodd hk2 ho⟩

end OMA.R_mo_495190_R1_H1_R1
