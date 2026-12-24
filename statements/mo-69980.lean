import Mathlib

namespace OMA.S_mo_69980
open scoped ContDiff
namespace BalancedSurgery

-- Complex dimension r + 1. We use real forms of degree 2r.
abbrev Model (r : ℕ) := Fin (r + 1) → ℂ
abbrev Form (r : ℕ) := Model r [⋀^Fin (r * 2)]→L[ℝ] ℝ

variable {r : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An indexed holomorphic atlas. -/
structure Atlas (r : ℕ) (X : Type) [TopologicalSpace X] where
  Idx : Type
  c : Idx → OpenPartialHomeomorph X (Model r)
  cover : ∀ x, ∃ i, x ∈ (c i).source
  holo : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
    DifferentiableAt ℂ (fun z => c j ((c i).symm z)) (c i x)

/-- Evaluate in the complex orientation, interleaving v and Jv. -/
noncomputable def frame (v : Fin r → Model r) (a : Fin (r * 2)) : Model r :=
  let b : Fin r × Fin 2 := finProdFinEquiv.symm a
  if b.2 = 0 then v b.1 else Complex.I • v b.1

/-- Rotation invariance singles out bidegree (r,r). -/
def Positive (w : Form r) : Prop :=
  (∀ u : ℂ, ‖u‖ = 1 → ∀ v : Fin (r * 2) → Model r, w (fun a => u • v a) = w v) ∧
  ∀ v : Fin r → Model r, LinearIndependent ℂ v → 0 < w (frame v)

/-- Balanced in the closed strictly positive (n-1,n-1) form characterization.
The last equality is the tensor transformation law on overlaps. -/
def Balanced (A : Atlas r X) : Prop :=
  ∃ w : A.Idx → Model r → Form r,
    (∀ i z, z ∈ (A.c i).target →
      ContDiffAt ℝ ∞ (w i) z ∧ extDeriv (w i) z = 0 ∧ Positive (w i z)) ∧
    ∀ i j x, x ∈ (A.c i).source → x ∈ (A.c j).source →
      ∀ v : Fin (r * 2) → Model r, w i (A.c i x) v =
        w j (A.c j x) (fun a =>
          fderiv ℝ (fun z => A.c j ((A.c i).symm z)) (A.c i x) (v a))

/-- Cut out the core of the second piece and reinsert it with a twist at
one of its two ends. The two open embeddings present Y as the gluing:
their sources cover X, their images cover Y, and 'seam' specifies ALL
cross-identifications in either order. In particular each core survives
one-to-one, and on the moving end the old identification never survives.

The atlas is adapted to the pieces. The old atlas is closed under a free
holomorphic involution, written in paired charts with identical coordinates.
No invariance of a metric or form is required. -/
structure Twist (A : Atlas r X) (B : Atlas r Y) where
  g : X ≃ₜ X
  invol : Function.Involutive g
  free : ∀ x, g x ≠ x
  mate : A.Idx → A.Idx
  sameRange : ∀ i, (A.c (mate i)).target = (A.c i).target
  paired : ∀ i z, z ∈ (A.c i).target →
    (A.c (mate i)).symm z = g ((A.c i).symm z)
  piece : Bool → OpenPartialHomeomorph X Y
  connected : ∀ b, IsConnected (piece b).source
  core : ∀ b, (interior ((piece b).source \ (piece (!b)).source)).Nonempty
  before : ∀ x, ∃ b, x ∈ (piece b).source
  after : ∀ y, ∃ b, y ∈ (piece b).target
  fixedEnd : Set X
  movingEnd : Set X
  openFixed : IsOpen fixedEnd
  openMoving : IsOpen movingEnd
  hasFixed : fixedEnd.Nonempty
  hasMoving : movingEnd.Nonempty
  separate : Disjoint fixedEnd movingEnd
  overlap : (piece false).source ∩ (piece true).source = fixedEnd ∪ movingEnd
  stable : Set.MapsTo g movingEnd movingEnd
  seam : ∀ b d, b ≠ d → ∀ x ∈ (piece b).source, ∀ t ∈ (piece d).source,
    piece b x = piece d t ↔ (x ∈ fixedEnd ∧ t = x) ∨ (x ∈ movingEnd ∧ t = g x)
  side : B.Idx → Bool
  old : B.Idx → A.Idx
  inside : ∀ i, (A.c (old i)).source ⊆ (piece (side i)).source
  range_eq : ∀ i, (A.c (old i)).target = (B.c i).target
  insertChart : ∀ i z, z ∈ (B.c i).target →
    piece (side i) ((A.c (old i)).symm z) = (B.c i).symm z

end BalancedSurgery
open BalancedSurgery

/-- A sufficient condition for preserving balance under two-ended regluing.
For instance on a product of elliptic curves cut the real circle of the first
factor into overlapping arcs. Twist one overlap by a half-period translation
on the second factor combined with inversion on the third. This introduces
inversion monodromy on the third lattice, changing the abelian fundamental
group to a nonabelian one. -/
theorem main : ∀ {r : ℕ} {M N : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    (A : Atlas r M) (B : Atlas r N), Nonempty (Twist A B) →
    Balanced A → Balanced B := by sorry

end OMA.S_mo_69980
