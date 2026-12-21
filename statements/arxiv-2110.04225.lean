import Mathlib.Data.Int.Basic

namespace OMA.S_arxiv_2110_04225

-- Ben Aribi and Gosselet, Theorem 4.8 (admissible colorings).
-- Each integer variable represents twice its color in the paper.
def IsColor (r x : ℤ) : Prop := 0 ≤ x ∧ x ≤ r - 2

def Admissible (r x y z : ℤ) : Prop :=
  z ≤ x + y ∧ x ≤ y + z ∧ y ≤ z + x ∧
  (x + y + z) % 2 = 0 ∧ x + y + z ≤ 2 * (r - 2)

-- Conditions 5a–5d and 6a–6d, applied to each successive pair.
def ColorBounds (r a b x y : ℤ) : Prop :=
  (b ≤ 2 * y ∧ 2 * y ≤ 2 * (r - 2) - b) ∧
  (a - x ≤ y ∧ y ≤ 2 * (r - 2) - a - x) ∧
  (x - a ≤ y ∧ y ≤ a + x) ∧
  (x - b ≤ y ∧ y ≤ b + x)

theorem main :
    ∀ (r : ℤ), 3 ≤ r → ∀ (g : ℕ), 2 ≤ g →
    ∀ (a b : ℤ) (c : ℕ → ℤ), IsColor r a → IsColor r b →
    (∀ i ≤ g, IsColor r (c i)) →
    ((Admissible r a b b ∧
      Admissible r a (c g) (c 0) ∧
      Admissible r b (c g) (c g) ∧
      Admissible r b (c g) (c 0) ∧
      (∀ i < g, Admissible r a (c i) (c (i + 1))) ∧
      (∀ i < g, Admissible r b (c i) (c i)) ∧
      (∀ i < g, Admissible r b (c i) (c (i + 1)))) ↔
    (a % 2 = 0 ∧ b % 2 = 0 ∧
      ((∀ i ≤ g, c i % 2 = 0) ∨ (∀ i ≤ g, c i % 2 = 1)) ∧
      (a ≤ 2 * b ∧ 2 * b ≤ 2 * (r - 2) - a) ∧
      (∀ i < g, ColorBounds r a b (c i) (c (i + 1))) ∧
      ColorBounds r a b (c g) (c 0))) := by
  sorry

end OMA.S_arxiv_2110_04225
