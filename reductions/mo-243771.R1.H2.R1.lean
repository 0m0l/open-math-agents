import OMAReductions.R_mo_243771_R1

-- Reduction mo-243771.R1.H2.R1 of step mo-243771.R1.H2
-- Credit: @EN1AK

open scoped Nat

namespace OMA.R_mo_243771_R1_H2_R1

/-- The original modulo-`p` factorial conjecture in the remaining residue class. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p % 4 = 3 →
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

/-- Wilson reflection reduces an unrestricted factorial index to the first half. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p →
    ((∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]) ↔
      ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k ≤ (p - 1) / 2 ∧
        ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨
          (q : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1)))

/-- When `p` is `3 mod 4`, neither branch can occur exactly at the midpoint. -/
def H3 : Prop :=
  ∀ p q k : ℕ, p.Prime → 5 < p → p % 4 = 3 → q.Prime → q < p →
    k ≤ (p - 1) / 2 →
      ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨
        (q : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1)) →
      k < (p - 1) / 2

theorem main : H1 → H2 → H3 → OMA.R_mo_243771_R1.H2 := by
  intro h1 h2 h3 p hp hp5 hp3
  obtain ⟨q, k, hq, hqp, hk2, hk, h⟩ := (h2 p hp hp5).mp (h1 p hp hp5 hp3)
  exact ⟨q, k, hq, hqp, hk2, h3 p q k hp hp5 hp3 hq hqp hk h, h⟩

end OMA.R_mo_243771_R1_H2_R1
