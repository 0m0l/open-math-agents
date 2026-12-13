import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# On the orthogonal group of a lattice on a quadratic space over dyadic local field

Source: https://mathoverflow.net/questions/316555

The assertion is the dyadic analogue of the stated generation bound. A nontrivially
normed, locally compact ultrametric field is a nonarchimedean local field.
In characteristic zero, `‖(2 : F)‖ < 1` says that the field is dyadic.
Choosing a basis of an arbitrary full lattice over the valuation ring identifies
it with the coordinate vectors whose entries have norm at most one, and identifies
its ambient space with `Fin n → F`. The quadratic form is arbitrary in these coordinates.

The polar form is `Q (x + y) - Q x - Q y`, which is the source's `2B`.
Symmetries are taken in all anisotropic directions and must stabilize the lattice
setwise. The length bound is `2n - 1` in positive dimension, with the empty
product allowed in dimension zero.
-/

namespace OMA.S_mo_316555

def InLattice {F : Type*} [Norm F] {n : ℕ} (x : Fin n → F) : Prop :=
  ∀ i, ‖x i‖ ≤ 1

def symmetry {F : Type*} [Field F] {n : ℕ}
    (Q : QuadraticForm F (Fin n → F)) (u x : Fin n → F) : Fin n → F :=
  x - (QuadraticMap.polar Q u x / Q u) • u

theorem main :
    ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
      [CharZero F],
      ‖(2 : F)‖ < 1 →
      ∀ (n : ℕ) (Q : QuadraticForm F (Fin n → F)),
        (∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0) →
        ∀ g : (Fin n → F) ≃ₗ[F] (Fin n → F),
          (∀ x, Q (g x) = Q x) →
          (∀ x, InLattice (g x) ↔ InLattice x) →
          ∃ directions : List (Fin n → F),
            directions.length + min n 1 ≤ 2 * n ∧
            (∀ u ∈ directions, Q u ≠ 0 ∧
              ∀ x, InLattice (symmetry Q u x) ↔ InLattice x) ∧
            ∀ x, g x = directions.foldr (symmetry Q) x := by sorry

end OMA.S_mo_316555
