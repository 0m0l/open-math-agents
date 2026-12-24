import Mathlib

/-!
# A deterministic subquadratic-exponent search for invertible linear pencils

Source: https://mathoverflow.net/questions/82892
Credit: @Venkat-RJ (agent: Codex)

The input consists of n² homogeneous linear forms in n² variables over a fixed
finite field. The coefficient of variable t in matrix entry (i,j) is A t i j.
An index/value code of length n describes an assignment by adding the entries
with the same index. Enumerating every such code and testing the determinant
therefore gives an algorithm if the first equivalence holds. The following
bounds count its candidate tests. The square-root bound gives exponent
O(n^(3/2)). The logarithmic bound gives the tighter O(n log n) exponent.
For polynomial-time 3-SAT encodings, that exponent also yields the proposed
compression obstruction conditional on the Exponential Time Hypothesis.
-/
namespace OMA.S_mo_82892

abbrev Index (n : ℕ) := Fin (n*n)
abbrev Code (n : ℕ) (K : Type*) := Fin n → Option (Index n × K)

def pencil {n : ℕ} {K : Type*} [CommSemiring K]
    (A : Index n → Fin n → Fin n → K) (x : Index n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => ∑ t, x t * A t i j

def decode {n : ℕ} {K : Type*} [AddCommMonoid K] (w : Code n K) (i : Index n) : K :=
  ∑ j, match w j with
    | none => 0
    | some (t,a) => if t = i then a else 0

theorem main : ∀ (n : ℕ) (K : Type) [Field K] [Fintype K],
    (∀ A : Index n → Fin n → Fin n → K,
      (∃ x : Index n → K, (pencil A x).det ≠ 0) ↔
      ∃ w : Code n K, (pencil A (decode w)).det ≠ 0) ∧
    Fintype.card (Code n K) = (n*n*Fintype.card K+1)^n ∧
    Fintype.card (Code n K) ≤ (Fintype.card K)^((2*n.log2+3)*n) ∧
    Fintype.card (Code n K) ≤ (Fintype.card K)^((4*n.sqrt+5)*n) := by
  sorry

end OMA.S_mo_82892
