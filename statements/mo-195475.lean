import Mathlib

/-!
# Best approximation vectors in a coordinate hyperplane
Source: https://mathoverflow.net/questions/195475

Can the best approximation vectors of a linear form all lie in the last-coordinate
hyperplane even when its coefficients together with one are rationally independent?
Yes, in dimension three. This answers the question about possibility under irrationality.
The further question about a nonsingular vector is left open: the example here is
singular (two coefficients are Liouville-type lacunary sums), so it says nothing there. The post's example uses
a rationally dependent coefficient tuple.

The norm comparison uses the sum of coordinate squares, equivalent to comparing
Euclidean lengths. Distance to the nearest integer is the infimum of the absolute
distances to all integers. A vector is best if no nonzero integer vector of at most
its length gives a strictly smaller error, so the definition includes ties.
-/

namespace OMA.S_mo_195475

def sqLength {n : ℕ} (u : Fin n → ℤ) : ℝ :=
  ∑ i, (u i : ℝ) ^ 2

noncomputable def integerDistance (x : ℝ) : ℝ := ⨅ z : ℤ, |x - (z : ℝ)|

def best {n : ℕ} (m : Fin n → ℝ) (u : Fin n → ℤ) : Prop :=
  u ≠ 0 ∧ ∀ v : Fin n → ℤ, v ≠ 0 → sqLength v ≤ sqLength u →
    integerDistance (∑ i, m i * (u i : ℝ)) ≤ integerDistance (∑ i, m i * (v i : ℝ))

theorem main :
    ∃ n : ℕ, ∃ m : Fin (n + 1) → ℝ,
      LinearIndependent ℚ (Fin.cons (1 : ℝ) m) ∧
      ∀ u : Fin (n + 1) → ℤ, best m u → u (Fin.last n) = 0 := by
  sorry

end OMA.S_mo_195475
