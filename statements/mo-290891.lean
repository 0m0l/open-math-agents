import Mathlib

/-!
# Metric connection on ℝ⁴ that is locally Kähler but not globally Kähler

Source: https://mathoverflow.net/questions/290891
Credit: @bufoproover

Construct the example mentioned by Robert Bryant: a metric connection on ℝ⁴
that is locally Kähler but not globally Kähler. The connection is the
Levi-Civita connection of a smooth positive-definite Riemannian metric g on
all of ℝ⁴. Every point must have an open neighborhood carrying a smooth
endomorphism field J with J² = −Id, orthogonal for g and parallel for this
connection. The local fields need not agree on overlaps, and there must be no
such field on all of ℝ⁴.

Coordinates and matrix indices range over Fin 4, numbered 0 through 3.
Smoothness is taken entrywise. The connection matrix Γᵢ has row k, column j
equal to the k-th coefficient of ∇_{∂ᵢ} ∂ⱼ. Parallelism is the equation
∂ᵢJ + ΓᵢJ − JΓᵢ = 0 for every coordinate direction. A local field is
represented by a function on ℝ⁴ whose values outside its open neighborhood
are unconstrained; its derivatives are taken within that neighborhood.
-/

namespace OMA.S_mo_290891

open scoped ContDiff Matrix

abbrev R4 := Fin 4 → ℝ

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

noncomputable def coordDerivative (U : Set R4) (A : R4 → Mat4)
    (x : R4) (i : Fin 4) : Mat4 :=
  Matrix.of fun j k =>
    (fderivWithin ℝ (fun y => A y j k) U x) (Pi.single i (1 : ℝ))

noncomputable def leviCivitaMatrix (g : R4 → Mat4) (x : R4) (i : Fin 4) : Mat4 :=
  let d := fun l => coordDerivative Set.univ g x l
  (g x)⁻¹ * Matrix.of (fun k j => (d i j k + d j i k - d k i j) / 2)

def HasParallelComplexStructure (g : R4 → Mat4) (U : Set R4) : Prop :=
  ∃ J : R4 → Mat4,
    (∀ j k : Fin 4, ContDiffOn ℝ ∞ (fun x => J x j k) U) ∧
    ∀ x ∈ U,
      J x * J x = -(1 : Mat4) ∧
      (J x).transpose * g x * J x = g x ∧
      ∀ i : Fin 4,
        coordDerivative U J x i + leviCivitaMatrix g x i * J x -
          J x * leviCivitaMatrix g x i = 0

theorem main :
    ∃ g : R4 → Mat4,
      (∀ j k : Fin 4, ContDiff ℝ ∞ (fun x => g x j k)) ∧
      (∀ x : R4, (g x).PosDef) ∧
      (∀ x : R4, ∃ U : Set R4, IsOpen U ∧ x ∈ U ∧ HasParallelComplexStructure g U) ∧
      ¬ HasParallelComplexStructure g Set.univ := by
  sorry

end OMA.S_mo_290891
