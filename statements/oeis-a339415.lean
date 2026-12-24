import Mathlib

namespace OMA.S_oeis_a339415

/-- The pair defining a row of A339415. A098058 starts with 2, which
the table omits: row n uses A098058(n+1). -/
def RowPair (p q : ℕ) : Prop :=
  2 < p ∧ p.Prime ∧ q.Prime ∧ p < q ∧
    (¬ ∃ t, t.Prime ∧ p < t ∧ t < q) ∧ ¬ 4 ∣ q - p

/-- The possible summands s, choosing one of each symmetric pair. -/
noncomputable def row (p q : ℕ) : List ℕ :=
  let r := (p + q) / 2
  (((Finset.range (r / 2 + 1)).filter fun s => s.Prime ∧ (r - s).Prime).toList.map
    (fun s : ℕ => (q - p) * Int.natAbs ((p : ℤ) + q - 4 * (s : ℤ)) / 4)).mergeSort

/-- The half-sum of the bounding primes is even and at least 4.
Goldbach's conjecture then supplies a pair of summands and hence a row entry. -/
theorem main :
    (∀ m : ℕ, 2 ≤ m → ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s + t = 2 * m) →
    ∀ p q : ℕ, RowPair p q →
      Even ((p + q) / 2) ∧ 4 ≤ (p + q) / 2 ∧ row p q ≠ [] := by
  sorry

end OMA.S_oeis_a339415
