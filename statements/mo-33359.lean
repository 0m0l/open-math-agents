import Mathlib

/-!
# General finite alternating-series inverse behind Kostka cancellation

Source: https://mathoverflow.net/questions/33359
Credit: @jaredwilder

READING CHOICES:
- The question asks for K⁻¹ K = I via a more general sign reversing cancellation.
- A Kostka matrix is unitriangular after ordering partitions; then N = I - K is nilpotent.
- We formalize the general ring-theoretic cancellation for arbitrary square integer matrices K whose I-K is nilpotent of index at most n.
- The candidate inverse is the alternating finite chain expansion sum_{j<n} (I-K)^j.
- Multiplication by K pairs successive terms with opposite signs; the uncancelled term vanishes by nilpotence.
- This is an algebraic cancellation identity for the general mechanism, not a direct formalization of Kostka tableau weights or an explicit tableau involution.
-/
namespace OMA.S_mo_33359

def alternatingInverse (n : ℕ) (K : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  ∑ j ∈ Finset.range n, (1 - K) ^ j

theorem main :
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℤ),
    (1 - K) ^ n = 0 →
      alternatingInverse n K * K = 1 := by
  sorry

end OMA.S_mo_33359
