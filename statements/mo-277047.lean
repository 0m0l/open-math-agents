import Mathlib
/-! # Generating function of prime power partitions
Source: https://mathoverflow.net/questions/277047

Two-sided coefficient estimates from boxes of monomials of the truncated Euler product.
The non-unit part sizes are indexed by `i : Fin (Nat.log p n)` and have size
`p^(i+1)`. Their multiplicities determine the partition: the unspent degree
is filled uniquely with ones. Removing the zero vector excludes the all-ones partition.
-/
namespace OMA.S_mo_277047

def wt (p : ℕ) {l : ℕ} (a : Fin l → ℕ) : ℕ := ∑ i, a i * p^(i.val+1)

def vectors (p n : ℕ) := (Finset.univ : Finset (Fin (Nat.log p n) → Fin (n+1))).filter
  (fun a => wt p (fun i => (a i).val) ≤ n)

def r (p n : ℕ) := ((vectors p n).erase 0).card

theorem main : ∀ (p n : ℕ), p.Prime → ∀ m ≤ Nat.log p n,
    (∏ i : Fin m, (n / m / p^(i.val+1) + 1)) ≤ r p n + 1 ∧
    r p n + 1 ≤ ∏ i : Fin (Nat.log p n), (n / p^(i.val+1) + 1) := by sorry
end OMA.S_mo_277047
