import Mathlib

/-!
# Cellular chains with local coefficients

Source: https://mathoverflow.net/questions/349494

Let a finite regular CW complex (including a finite simplicial complex) carry a locally
constant sheaf of free rank-one modules over a commutative Noetherian ring. Can one use
sections over each open-cell stratum as chains, and use the canonical isomorphisms for
incident cells in the ordinary cellular boundary, without choosing a reference point
in each cell?

We use the face-poset model of the local system from the answer. The order is face ≤ cell.
The degree pieces of the finite poset index the strata. The usual oriented cellular
incidence numbers are the signed incidence data. Their integral two-step cancellation
is the ordinary constant-coefficient cellular boundary identity. The sheaf in this model
assigns to each open cell its module of sections and to each face inclusion a coherent
restriction isomorphism from the face to the cell. Its inverse is the cosheaf extension
map. A stratum is the disjoint union of its open cells, so its module of sections is the
product of their section modules. The boundary uses the inverse restriction maps with
the ordinary incidence signs.

The resulting boundary squares to zero. For any choice of reference points, evaluation
identifies this construction with the usual boundary on point fibers. The transport
from the chosen point in a cell to that in a face is evaluation at the second point
of the unique section over the closed cell with the given value at the first point.
In the face-poset model the closed-cell section module identifies with the open-cell
one, and evaluation of a closed-cell section at a face first restricts to that face.

For the postscript, orient the edge indexed by i : ℤ from i to i + 1.
With constant coefficients, the product chain group has all constant edge functions
as cycles. Among finitely supported chains the only cycle is zero.
-/

namespace OMA.S_mo_349494

open scoped BigOperators
open Classical
noncomputable section

abbrev Cells {C : Type} (dim : C → ℕ) (n : ℕ) := {c : C // dim c = n}

/-- Face order, grading, and the ordinary oriented cellular incidence data. -/
structure CellularIncidence (C : Type) [Fintype C] [PartialOrder C] where
  dim : C → ℕ
  dim_lt : ∀ {t s}, t < s → dim t < dim s
  sign : ∀ n, Cells dim (n + 1) → Cells dim n → ℤ
  nonface : ∀ n s t, ¬ t.val ≤ s.val → sign n s t = 0
  face_sign : ∀ n s t, t.val ≤ s.val → sign n s t = 1 ∨ sign n s t = -1
  cancellation : ∀ n (s : Cells dim (n + 2)) (t : Cells dim n),
    ∑ u : Cells dim (n + 1), sign n u t * sign (n + 1) s u = 0

/-- Section modules and restriction isomorphisms of the cellular local system. -/
structure LocalCoefficients (R C : Type) [CommRing R] [PartialOrder C] where
  sections : C → ModuleCat R
  rank_one : ∀ c, Nonempty (sections c ≃ₗ[R] R)
  restriction : ∀ {t s : C}, t ≤ s → sections t ≃ₗ[R] sections s
  restriction_refl : ∀ c, restriction (le_refl c) = LinearEquiv.refl R (sections c)
  restriction_trans : ∀ {t u s : C} (h : t ≤ u) (k : u ≤ s),
    (restriction h).trans (restriction k) = restriction (h.trans k)

variable {R C : Type} [CommRing R] [Fintype C] [PartialOrder C]

/-- Evaluation in each open cell, included to compare with the reference-point construction. -/
structure PointFibers (L : LocalCoefficients R C) where
  points : C → Type
  nonempty : ∀ c, Nonempty (points c)
  fiber : ∀ c, points c → ModuleCat R
  eval : ∀ c (p : points c), L.sections c ≃ₗ[R] fiber c p

abbrev StratumSections (K : CellularIncidence C) (L : LocalCoefficients R C) (n : ℕ) :=
  (c : Cells K.dim n) → L.sections c.val

/-- Evaluation of a section of the closed cell at a point of an incident face. -/
def closedEval {L : LocalCoefficients R C} (P : PointFibers L) {t s : C}
    (h : t ≤ s) (p : P.points t) : L.sections s ≃ₗ[R] P.fiber t p :=
  (L.restriction h).symm.trans (P.eval t p)

/-- Cosheaf extension from a cell to a face, with zero used off the face relation. -/
def sectionTransfer (L : LocalCoefficients R C) (s t : C) :
    L.sections s →ₗ[R] L.sections t :=
  if h : t ≤ s then (L.restriction h).symm.toLinearMap else 0

/-- Point-to-point transport inside the closed cell, with zero off the face relation. -/
def pointTransfer {L : LocalCoefficients R C} (P : PointFibers L)
    (p : ∀ c, P.points c) (s t : C) : P.fiber s (p s) →ₗ[R] P.fiber t (p t) :=
  if h : t ≤ s then
    ((closedEval P (le_refl s) (p s)).symm.trans (closedEval P h (p t))).toLinearMap
  else 0

/-- The signed sum of transfer maps over cells in the next degree. -/
def cellularBoundary (K : CellularIncidence C) (M : C → ModuleCat R)
    (transfer : ∀ s t, M s →ₗ[R] M t) (n : ℕ) :
    ((s : Cells K.dim (n + 1)) → M s.val) →ₗ[R] ((t : Cells K.dim n) → M t.val) :=
  LinearMap.pi fun t => ∑ s : Cells K.dim (n + 1),
    K.sign n s t • (transfer s.val t.val).comp (LinearMap.proj s)

abbrev sectionBoundary (K : CellularIncidence C) (L : LocalCoefficients R C) (n : ℕ) :
    StratumSections K L (n + 1) →ₗ[R] StratumSections K L n :=
  cellularBoundary K L.sections (sectionTransfer L) n

abbrev pointBoundary (K : CellularIncidence C) {L : LocalCoefficients R C}
    (P : PointFibers L) (p : ∀ c, P.points c) (n : ℕ) :=
  cellularBoundary K (fun c => P.fiber c (p c)) (pointTransfer P p) n

/-- Evaluation on the stratum is the product of the cellwise evaluations. -/
def stratumEval (K : CellularIncidence C) {L : LocalCoefficients R C}
    (P : PointFibers L) (p : ∀ c, P.points c) (n : ℕ) :
    StratumSections K L n ≃ₗ[R] ((c : Cells K.dim n) → P.fiber c.val (p c.val)) where
  toFun x c := P.eval c.val (p c.val) (x c)
  invFun x c := (P.eval c.val (p c.val)).symm (x c)
  left_inv x := funext fun c => (P.eval c.val (p c.val)).symm_apply_apply (x c)
  right_inv x := funext fun c => (P.eval c.val (p c.val)).apply_symm_apply (x c)
  map_add' x y := funext fun c => (P.eval c.val (p c.val)).map_add (x c) (y c)
  map_smul' r x := funext fun c => (P.eval c.val (p c.val)).map_smul r (x c)

/-- The boundary on the product of edge modules on the integer cellulation of the line. -/
def lineBoundary (f : ℤ → R) (i : ℤ) : R := f (i - 1) - f i

theorem main :
    ∀ [IsNoetherianRing R] (K : CellularIncidence C) (L : LocalCoefficients R C),
    (∀ n, (sectionBoundary K L n).comp (sectionBoundary K L (n + 1)) = 0) ∧
    (∀ (P : PointFibers L) (p : ∀ c, P.points c) (n : ℕ),
      (stratumEval K P p n).toLinearMap.comp (sectionBoundary K L n) =
        (pointBoundary K P p n).comp (stratumEval K P p (n + 1)).toLinearMap) ∧
    (∀ f : ℤ → R, (∀ i, lineBoundary f i = 0) ↔ ∃ a : R, ∀ i, f i = a) ∧
    (∀ f : ℤ → R, (Function.support f).Finite → (∀ i, lineBoundary f i = 0) → f = 0) := by
  sorry

end
end OMA.S_mo_349494
