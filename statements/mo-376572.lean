import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.EReal.Basic

/-!
# Intersections of compact leaves with the unit section

Source: Ali Taghavi, https://mathoverflow.net/questions/376572 (CC BY-SA).
Credit: @NotAnonymous33

Use local signed intersection, ordering the units first. Along the units
the source projection splits the tangent space as TM ⊕ TF, with TF the
leaf tangents via the target projection. Indeed in a plaque chart an arrow
is given by its source and the change of leaf coordinates. Consequently
the normal bundle of the units restricted to a leaf L is TL. This local
calculation needs no assumption of a globally Hausdorff arrow manifold.

Push L a short distance along a Morse gradient in that normal direction,
using the short leafwise exponential with the source fixed. Compactness
allows a uniformly small push. The intersections are precisely the critical
points. Use Morse coordinates and a metric Euclidean there, with the Morse
function normalized to half a signed sum of squares. The two tangent
frames together have block matrix [I A; 0 εS], where S is diagonal with
one minus per descending direction. This computes the local sign even
without global orientations, using the same leaf orientation twice.
Reduction modulo two gives the unoriented count. A raw unsigned number
of intersection points after arbitrary transverse perturbation is not
an invariant. The Morse count is χ(L) by the Morse cell decomposition.

The noncommutative interpretation requires extra data. Take each compact
leaf with its Morse grading. The finite even-to-odd matrix D may be the
folded Morse differential plus its adjoint. Its kernel and adjoint kernel
give projections in finite matrix corners of the compact operators on
stabilized L²(L). Their rank difference is the integer coordinate of the
index class in K₀ of that algebra. Equivalently this is the leaf Euler
index. We prove the equality for every matrix, including all the choices
of Morse differential, and then for the supremum over any family of leaves.
The extended supremum convention assigns bottom to an empty family.

There is no recovery from the abstract foliation C*-algebra alone. For the
one-leaf foliations of the sphere and torus the holonomy groupoids are the
pair groupoids. We use the classical pair-groupoid identification of both
full and reduced algebras with compact operators on L² of the leaf. Those
Hilbert spaces are unitarily isomorphic by separability and infinite
dimension. We check the restriction of unitary conjugation to compact
operators and the different intersection numbers. Use height on the
sphere, and the sum of two circle heights on the torus. The latter also
computes the unique compact leaf of the Reeb foliation on S³. We give
an independent disjoint perturbation there by a short translation, whose
arrows have unequal source and target so cannot be units.
-/

namespace OMA.S_mo_376572
open Matrix Module
noncomputable section

structure Charts (n k : ℕ) where
  count : ℕ
  descending : Fin count → Fin k → Bool
  base : Fin count → Matrix (Fin n) (Fin k) ℝ

variable {n k : ℕ}

def morseIndex (C : Charts n k) (p : Fin C.count) :=
  (Finset.univ.filter (fun i => C.descending p i = true)).card

def jac (C : Charts n k) (ε : ℝ) (p : Fin C.count) : ℝ :=
  (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (C.base p) 0
    (Matrix.diagonal (fun i => ε * (if C.descending p i then -1 else 1)))).det

def intersection (C : Charts n k) (ε : ℝ) : ℤ :=
  ∑ p, if 0 < jac C ε p then 1 else if jac C ε p < 0 then -1 else 0

abbrev Pos (C : Charts n k) := {p : Fin C.count // Even (morseIndex C p)}
abbrev Neg (C : Charts n k) := {p : Fin C.count // ¬ Even (morseIndex C p)}
abbrev Fold (C : Charts n k) := Matrix (Neg C) (Pos C) ℂ

def eulerIndex (C : Charts n k) (D : Fold C) : ℤ :=
  (finrank ℂ (LinearMap.ker D.mulVecLin) : ℤ) -
    (finrank ℂ (LinearMap.ker D.conjTranspose.mulVecLin) : ℤ)

def sphere : Charts 2 2 := ⟨2, fun p _ => decide (p.val = 1), fun _ => 0⟩

def torus (n : ℕ) : Charts n 2 :=
  ⟨4, fun p i => if i.val = 0 then decide (p.val ≥ 2) else decide (p.val % 2 = 1),
    fun _ => 0⟩

abbrev T := AddCircle (1:ℝ)
def shift (t : ℝ) (p : T × T) : T × T := (p.1 + (t : T), p.2)

theorem main :
    (∀ {n k : ℕ} (C : Charts n k) (ε : ℝ), 0 < ε →
      (∀ p, jac C ε p ≠ 0) ∧
      (∀ D : Fold C, intersection C ε = eulerIndex C D) ∧
      intersection C ε % 2 = (C.count : ℤ) % 2) ∧
    (∀ {n k : ℕ} (I : Type) (C : I → Charts n k) (D : ∀ i, Fold (C i))
        (ε : I → ℝ), (∀ i, 0 < ε i) →
      (⨆ i, ((intersection (C i) (ε i) : ℝ) : EReal)) =
        ⨆ i, ((eulerIndex (C i) (D i) : ℝ) : EReal)) ∧
    (∀ {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (U : H ≃ₗᵢ[ℂ] K), U.conjStarAlgEquiv '' {A : H →L[ℂ] H | IsCompactOperator A} =
        {B : K →L[ℂ] K | IsCompactOperator B}) ∧
    (∀ ε : ℝ, 0 < ε → intersection sphere ε = 2 ∧
      intersection (torus 2) ε = 0 ∧ intersection (torus 3) ε = 0) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ p : T × T, shift ε p ≠ p) := by
  sorry

end
end OMA.S_mo_376572
