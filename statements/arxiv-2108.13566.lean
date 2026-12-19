import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators

namespace OMA.S_arxiv_2108_13566

/-- The free group on the n cut positions for ordered partitions of n + 1. -/
abbrev Cuts (n : ℕ) := Fin n → ℤ

abbrev CutChains (n : ℕ) := ExteriorAlgebra ℤ (Cuts n)

def cutWeight (n : ℕ) : Module.Dual ℤ (Cuts n) :=
  ∑ i : Fin n, LinearMap.proj i

/-- On the wedge of the selected cuts in increasing order, right contraction
removes each cut with sign equal to minus one to the number of cuts after it.
This is the Type III differential of the single-partition hypercube. For the
constant domain, the minus sign in (4.8) cancels the extra minus in §4.1. -/
def coarsen (n : ℕ) : CutChains n →ₗ[ℤ] CutChains n :=
  (CliffordAlgebra.contractRight (Q := (0 : QuadraticForm ℤ (Cuts n)))).flip (cutWeight n)

def chainDegree (n k : ℕ) : Submodule ℤ (CutChains n) :=
  ExteriorAlgebra.exteriorPower ℤ k (Cuts n)

/-- Manolescu and Sarkar, Proposition 4.8(a), hypercube factor
CDP_*(c_xId, N) in the constant-domain summand. Here N = n + 1 ≥ 2,
and the chain grading is shifted down by one from the partition length. -/
theorem main : ∀ n : ℕ, 0 < n →
    (∀ x, coarsen n (coarsen n x) = 0) ∧
    (∀ k x, x ∈ chainDegree n (k + 1) → coarsen n x ∈ chainDegree n k) ∧
    (∀ k x, x ∈ chainDegree n k → coarsen n x = 0 →
      ∃ y ∈ chainDegree n (k + 1), coarsen n y = x) := by
  sorry

end OMA.S_arxiv_2108_13566
