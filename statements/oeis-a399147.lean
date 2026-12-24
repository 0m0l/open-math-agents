import Mathlib

/-!
# Proper crossings of aligned regular polygons (OEIS A399147)

Eddie Lin Rui's conjectures concern regular polygons on a common circle. We take
the unit circle and put the midpoint of each polygon's closing side on the
positive horizontal axis. Only the relative interiors of sides count.

Source: https://oeis.org/A399147
Credit: @olenzma
-/

namespace OMA.S_oeis_a399147

/-- Vertex j of the m-gon, extended periodically so side m-1 joins back to vertex 0. -/
noncomputable def vertex (m j : ℕ) : ℝ × ℝ :=
  let θ := (2 * (j : ℝ) + 1) * Real.pi / m
  (Real.cos θ, Real.sin θ)

/-- Orders of the polygons between 3 and n that contain p in an open side. -/
def incidentOrders (n : ℕ) (p : ℝ × ℝ) : Set ℕ :=
  {m | 3 ≤ m ∧ m ≤ n ∧ ∃ i : Fin m,
    p ∈ openSegment ℝ (vertex m i.val) (vertex m (i.val + 1))}

/-- The set counts each crossing point once, regardless of how many polygons meet there. -/
def crossingPoints (n : ℕ) : Set (ℝ × ℝ) :=
  {p | 2 ≤ (incidentOrders n p).encard}

def conjecturedCount (n : ℕ) : ℕ :=
  2 * ∑ k ∈ Finset.Icc 3 n, ∑ m ∈ Finset.Ico 3 k,
    (m - if m.factorization 2 = k.factorization 2 then m.gcd k else 0)

/-- No three distinct polygons have a common proper crossing, and the distinct
crossing points obey the conjectured counting formula. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ p : ℝ × ℝ, (incidentOrders n p).encard ≤ 2) ∧
    (crossingPoints n).encard = (conjecturedCount n : ℕ∞) := by
  sorry

end OMA.S_oeis_a399147
