import OMAStatements.S_oeis_a116086

-- Credit: @TheBeems
-- Eventual Legendre is motivated by desk note #848413.
namespace OMA.R_oeis_a116086_R1

open OMA.S_oeis_a116086

-- The ordinary square gaps only.
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, A ≤ a ^ 2 →
    ∃ p : ℕ, p.Prime ∧ a ^ 2 < p ∧ p < (a + 1) ^ 2

-- Two-sided prime approximation restricted to nonsquare perfect powers.
def H2 : Prop :=
  ∃ B : ℕ, ∀ y : ℕ, B ≤ y → IsPerfectPower y → (¬ ∃ a : ℕ, y = a ^ 2) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < y ∧ y < q ∧
      y < p + (Nat.log 2 y + 1) ^ 2 ∧ q < y + (Nat.log 2 y + 1) ^ 2

-- A purely Diophantine separation estimate, with the same radius.
def H3 : Prop :=
  ∃ C : ℕ, ∀ y : ℕ, C ≤ y → IsPerfectPower y → (¬ ∃ a : ℕ, y = a ^ 2) →
    ∀ z : ℕ, IsPerfectPower z → z ≠ y →
      z + (Nat.log 2 y + 1) ^ 2 ≤ y ∨ y + (Nat.log 2 y + 1) ^ 2 ≤ z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a116086.main := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ ⟨C, hc⟩
  refine (Set.finite_Iio (A + B + C)).subset ?_
  intro n hn
  change n < A + B + C
  by_contra hlarge
  rcases hn with ⟨hnp, m, hnm, hmp, _, hgap⟩
  by_cases sn : ∃ a : ℕ, n = a ^ 2
  · by_cases sm : ∃ b : ℕ, m = b ^ 2
    · obtain ⟨a, rfl⟩ := sn
      obtain ⟨b, rfl⟩ := sm
      have hab : a < b := by
        by_contra h
        exact (not_le_of_gt hnm) (Nat.pow_le_pow_left (le_of_not_gt h) 2)
      obtain ⟨p, hp, hl, hu⟩ := ha a (by omega)
      exact hgap p hl (lt_of_lt_of_le hu (Nat.pow_le_pow_left (show a + 1 ≤ b by omega) 2)) hp
    · obtain ⟨p, q, hp, _, hpm, _, hr, _⟩ := hb m (by omega) hmp sm
      have hs := hc m (by omega) hmp sm n hnp (ne_of_lt hnm)
      exact hgap p (by omega) hpm hp
  · obtain ⟨p, q, _, hq, _, hnq, _, hr⟩ := hb n (by omega) hnp sn
    have hs := hc n (by omega) hnp sn m hmp (ne_of_gt hnm)
    exact hgap q hnq (by omega) hq

end OMA.R_oeis_a116086_R1
