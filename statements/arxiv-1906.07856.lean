import Mathlib

/-!
# Cancellation of the apparent pole in the toric edge term

Yalong Cao, Martijn Kool and Sergej Monavari,
*K-theoretic DT/PT correspondence for toric Calabi-Yau 4-folds*,
the edge Laurent-polynomial assertion of Lemma 1.7, equation (18).
https://arxiv.org/abs/1906.07856

The edge numerator for a leg is divisible by its apparent denominator in
the Laurent polynomial ring on the four torus characters. The three
transverse characters are shifted by the integer normal-bundle weights.
The box set records the transverse plane partition, and permuting the four
characters gives the other leg directions.
-/

namespace OMA.S_arxiv_1906_07856

abbrev Laurent := AddMonoidAlgebra ℚ (Fin 4 → ℤ)

noncomputable def character (i : Fin 4) : Laurentˣ :=
  (AddMonoidAlgebra.of ℚ (Fin 4 → ℤ)).toHomUnits
    (Multiplicative.ofAdd (Pi.single i 1))

open scoped BigOperators

def boxCharacter {R : Type*} [CommRing R]
    (boxes : Finset (Fin 3 → ℕ)) (u : Fin 3 → Rˣ) : R :=
  ∑ p ∈ boxes, ∏ j, (↑(u j) : R) ^ p j

def edgeFunction {R : Type*} [CommRing R]
    (boxes : Finset (Fin 3 → ℕ)) (u : Fin 3 → Rˣ) : R :=
  -boxCharacter boxes u +
    (1 - (↑((u 0)⁻¹) : R)) * (1 - ↑((u 1)⁻¹)) *
      boxCharacter boxes u * boxCharacter boxes (fun j => (u j)⁻¹)

theorem main : ∀ (boxes : Finset (Fin 3 → ℕ)) (m : Fin 3 → ℤ) (leg : Equiv.Perm (Fin 4)),
    let t := character (leg 0)
    let u : Fin 3 → Laurentˣ := fun j => character (leg j.succ)
    (1 - (↑(t⁻¹) : Laurent)) ∣
      (↑(t⁻¹) : Laurent) * edgeFunction boxes u -
        edgeFunction boxes (fun j => u j * t ^ (-m j)) := by
  sorry

end OMA.S_arxiv_1906_07856
