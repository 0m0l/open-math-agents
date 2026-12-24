import Mathlib

namespace OMA.S_oeis_a388851

def contains (c : ℕ) : Prop :=
  ∃ a b z : ℕ, 0 < a ∧ a < b ∧ b < c ∧ a.factorial * b.factorial * c.factorial = z ^ 2

/-- A055204, equivalently the least factor that makes the factorial a square. -/
noncomputable def kernelFactor (a : ℕ) : ℕ :=
  sInf {m | 0 < m ∧ ∃ z : ℕ, a.factorial * m = z ^ 2}

theorem main :
    (∀ a n : ℕ, 0 < a → a + 1 < kernelFactor a * n ^ 2 →
      contains (kernelFactor a * n ^ 2)) ∧
    (∀ a u v x y : ℕ, 0 < a → a.factorial = u * v → u * x ^ 2 = v * y ^ 2 + 1 →
      a + 1 < v * y ^ 2 → contains (v * y ^ 2 + 1)) := by
  sorry

end OMA.S_oeis_a388851
