import OMAStatements.S_oeis_a320722
import Mathlib

/-!
# Five exponent bounds for base-15 multiplicative persistence

For persistence at least three, a first digit product cannot be divisible
by 15. Its prime factors are at most 13, with at least one of 3 and 5
absent. Thus two boxes of five bounded exponents suffice. H1 gives the
exact correspondence at every such depth and a quantitative bound on
each truncation. H2 asks for one uniform exponent cutoff at depth nine.

Source: https://oeis.org/A320722. The smooth-number correspondence at
depth ten was suggested by @perturbedmuffin in desk note #535791.
-/

namespace OMA.R_oeis_a320722_R1
open OMA.S_oeis_a320722

/-- Exact shift and cardinality bound for each exponent cutoff. -/
def H1 : Prop := ∀ j : ℕ, 2 ≤ j →
  let S := {m : ℕ | (∀ p : ℕ, p.Prime → p ∣ m → p < 15) ∧ pers m = j}
  Set.BijOn dp {n : ℕ | IsReduced n ∧ pers n = j+1} S ∧
  ∀ B : ℕ, let T := {m ∈ S | ∀ p : ℕ, m.factorization p ≤ B}
           T.Finite ∧ T.ncard ≤ 2 * (B+1)^5

/-- A common exponent cutoff for smooth numbers of persistence nine. -/
def H2 : Prop := ∃ B : ℕ, ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → p < 15) →
  pers m = 9 → ∀ p : ℕ, m.factorization p ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a320722.main := by
  rintro shift ⟨B,hB⟩
  obtain ⟨bij,box⟩ := shift 9 (by decide)
  refine Set.Finite.of_injOn ?_ bij.injOn (box B).1
  intro n hn
  have h := bij.mapsTo hn
  exact ⟨h,hB _ h.1 h.2⟩

end OMA.R_oeis_a320722_R1
