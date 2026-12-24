import Mathlib

namespace OMA.S_mo_518394_two_summing

open scoped ENNReal NNReal

universe u v

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Blocks are indexed from zero. `HasSum` uses the net of finite subsums.
The last condition is contractivity under complex block multipliers of modulus at most one. -/
def IsOneUnconditionalFDD (F : ℕ → Submodule ℂ X) : Prop :=
  (∀ n, FiniteDimensional ℂ (F n)) ∧
  (∀ x : X, ∃! f : ℕ → X, (∀ n, f n ∈ F n) ∧ HasSum f x) ∧
  (∀ (s : Finset ℕ) (f : ℕ → X) (a : ℕ → ℂ),
    (∀ n ∈ s, f n ∈ F n) → (∀ n ∈ s, ‖a n‖ ≤ 1) →
    ‖∑ n ∈ s, a n • f n‖ ≤ ‖∑ n ∈ s, f n‖)

/-- A bounded operator carrying each domain block into the corresponding target block. -/
def IsBlockDiagonal (F : ℕ → Submodule ℂ X) (G : ℕ → Submodule ℂ Y)
    (T : X →L[ℂ] Y) : Prop :=
  ∀ n, ∀ x ∈ F n, T x ∈ G n

/-- The strong ℓ₂ norm of a finite family. -/
noncomputable def familyL2 {E : Type*} [NormedAddCommGroup E] {m : ℕ}
    (x : Fin m → E) : ℝ :=
  Real.sqrt (∑ i, ‖x i‖ ^ 2)

/-- The weak ℓ₂ norm, given by the supremum over the closed dual unit ball.
This supremum is bounded above by `familyL2 x`. -/
noncomputable def weakL2 {m : ℕ} (x : Fin m → X) : ℝ :=
  ⨆ φ : {φ : X →L[ℂ] ℂ // ‖φ‖ ≤ 1}, familyL2 (fun i => φ.val (x i))

/-- The absolutely 2-summing norm, defined as the infimum of all finite admissible
bounds. The empty infimum is infinity, so finiteness expresses absolute 2-summability. -/
noncomputable def piTwo (T : X →L[ℂ] Y) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : ∀ (m : ℕ) (x : Fin m → X),
    familyL2 (fun i => T (x i)) ≤ (c : ℝ) * weakL2 x), (c : ℝ≥0∞)

/-- The closed complex linear span of the chosen vectors. -/
def diagonal (z : ℕ → X) : Submodule ℂ X :=
  (Submodule.span ℂ (Set.range z)).topologicalClosure

/-- The supremum of the absolutely 2-summing norms of all diagonal restrictions. -/
noncomputable def diagonalBound (F : ℕ → Submodule ℂ X) (T : X →L[ℂ] Y) : ℝ≥0∞ :=
  ⨆ (z : ℕ → X) (_ : ∀ n, z n ∈ F n ∧ z n ≠ 0), piTwo (T.domRestrict (diagonal z))

/-
Informal proof for C = 2.

First take xᵢ = ∑ₙ xᵢₙ supported on a common finite set of blocks, and write
w for the weak ℓ₂ norm of (xᵢ). Let Aₙ : ℂᵐ → Fₙ send eᵢ to xᵢₙ. Decompose
the orthogonal projection onto (ker Aₙ)ᗮ as Pₙ¹ + Pₙ² using orthogonal
rank-one projections, padding with zero projections when the rank is below two.
Put vᵢₙʳ = Aₙ Pₙʳ eᵢ and vᵢʳ = ∑ₙ vᵢₙʳ. Then xᵢ = vᵢ¹ + vᵢ².
For each r all the vᵢʳ belong to one diagonal, since Aₙ Pₙʳ has rank at most
one. Choose any nonzero vector in each unused block.

Fix r. Use all N sign patterns ε on the finite block set and form the family
yᵢ,ε = N^(-1/2) ∑ₙ εₙ vᵢₙʳ in that diagonal. Extend any functional in its
dual unit ball to φ in the dual unit ball of X by Hahn–Banach. Then

  ∑ᵢ,ε |φ(yᵢ,ε)|² = ∑ₙ,ᵢ |φ(vᵢₙʳ)|² ≤ ∑ₙ,ᵢ |φ(xᵢₙ)|²
    = average_ε ∑ᵢ |φ(∑ₙ εₙ xᵢₙ)|² ≤ w².

The middle inequality uses ‖φ Aₙ Pₙʳ‖ ≤ ‖φ Aₙ‖ on Euclidean space.
The last one follows since block sign changes act isometrically on X.
Block diagonality and sign invariance in Y give
∑ᵢ ‖T vᵢʳ‖² = ∑ᵢ,ε ‖T yᵢ,ε‖² ≤ D² w².
The ℓ₂ triangle inequality now gives the bound 2 D w. Finite block sums
are dense, and both family norms are continuous for fixed m, so the bound
passes to arbitrary finite families.
-/

theorem main :
    ∃ C : ℝ≥0, ∀ (X : Type u) (Y : Type v)
      [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
      (F : ℕ → Submodule ℂ X) (G : ℕ → Submodule ℂ Y) (T : X →L[ℂ] Y),
      IsOneUnconditionalFDD F → IsOneUnconditionalFDD G →
      (∀ n, Module.finrank ℂ (F n) = 2) → IsBlockDiagonal F G T →
      let D := diagonalBound F T
      D < ⊤ → piTwo T < ⊤ ∧ piTwo T ≤ (C : ℝ≥0∞) * D := by sorry

end OMA.S_mo_518394_two_summing
