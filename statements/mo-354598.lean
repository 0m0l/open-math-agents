import Mathlib

/-!
# Cubic extensions of number fields and their local nature
Source: https://mathoverflow.net/questions/354598

The asker asks whether a nonzero element of square norm in a cubic number field
extension must have even normalized valuations at all places over a finite
place, including when there are two or three such places. Both splitting types
admit counterexamples over the rational numbers.

At 2 the first cubic has exactly one p-adic root, so separability and degree
three give one linear factor and one irreducible quadratic factor. At 31 the
second cubic has three distinct p-adic roots. In both examples, the nonzero
element is a rational integer times the adjoined root, and the statement gives
its square norm and its valuation at a degree-one local factor. The p-adic root
at such a factor is the image of the adjoined root in the local completion.
The supplied question page contains no answer.
-/

namespace OMA.S_mo_354598

open Polynomial

noncomputable def cubic (R : Type*) [CommRing R] (a b c : R) : R[X] :=
  X ^ 3 - C a * X ^ 2 + C b * X - C c

noncomputable def F : ℚ[X] := cubic ℚ 3 0 6
noncomputable def G : ℚ[X] := cubic ℚ 12 48 62

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem main :
    (Irreducible F ∧ Squarefree F ∧ F.natDegree = 3 ∧
      let α : AdjoinRoot F := 6 * AdjoinRoot.root F
      α ≠ 0 ∧ Algebra.norm ℚ α = (36 : ℚ) ^ 2 ∧
        ∃ r : ℚ_[2], (∀ x : ℚ_[2], aeval x F = 0 ↔ x = r) ∧
          Padic.valuation (6 * r) = 1) ∧
    (Irreducible G ∧ Squarefree G ∧ G.natDegree = 3 ∧
      let α : AdjoinRoot G := 62 * AdjoinRoot.root G
      α ≠ 0 ∧ Algebra.norm ℚ α = (3844 : ℚ) ^ 2 ∧
        ∃ r : Fin 3 → ℚ_[31], Function.Injective r ∧
          (∀ i, aeval (r i) G = 0) ∧ Padic.valuation (62 * r 1) = 1) := by
  sorry

end OMA.S_mo_354598
