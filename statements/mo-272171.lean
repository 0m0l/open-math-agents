import Mathlib

/-!
# A hyperkähler manifold with a cotangent bundle as its mirror

Source: https://mathoverflow.net/questions/272171

Does there exist a hyperkähler manifold whose mirror, with no Landau–Ginzburg
superpotential, is the total space of the tangent or cotangent bundle of some
Riemannian manifold?

We construct the cotangent example from the comments, in the semi-flat SYZ
sense of geometric mirror symmetry (fiberwise duality over the same integral
affine base, with the Euclidean Hessian metric). See Section 1.2 of
https://arxiv.org/abs/1808.07305 for the dual-lattice construction.

We use flat affine quotient presentations. For the square lattice L in
V = ℝ², the base of SYZ is V, the original manifold is V × (V/L),
and the mirror is V × (V/Lᵛ). The local lifts of the quotient charts differ
by translations. Constant tensors in these coordinates therefore specify
parallel tensors on the quotient. The Riemannian manifold X is the flat
torus V/L. We use the Euclidean pairing to identify its covectors with V.
The cotangent chart gluing is (θ,p) ↦ (θ + ℓ,p), since the derivative of a
translation is the identity. Thus its total space is (V/L) × V with
the canonical form dθ ∧ dp in local lifts. The identification of the mirror
with this cotangent bundle is induced by (b,θ) ↦ (θ,−b).
-/

namespace OMA.S_mo_272171

abbrev Plane := ℝ × ℝ
abbrev Cover := Plane × Plane

def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

def metric (u v : Cover) : ℝ := dot u.1 v.1 + dot u.2 v.2

/-- The standard symplectic form in position and momentum coordinates. -/
def omega (u v : Cover) : ℝ := dot u.1 v.2 - dot u.2 v.1

/-- The holomorphic volume form for the complex coordinates b + iθ. -/
def volume (u v : Cover) : ℂ :=
  let z₁ : Cover → ℂ := fun w => (w.1.1 : ℂ) + Complex.I * (w.2.1 : ℂ)
  let z₂ : Cover → ℂ := fun w => (w.1.2 : ℂ) + Complex.I * (w.2.2 : ℂ)
  z₁ u * z₂ v - z₁ v * z₂ u

def squareLattice : AddSubgroup Plane :=
  (AddSubgroup.zmultiples (1 : ℝ)).prod (AddSubgroup.zmultiples (1 : ℝ))

/-- The periods in the dual vector space are precisely the integral pairings. -/
def dualLattice (L : AddSubgroup Plane) : AddSubgroup Plane where
  carrier := {v | ∀ u ∈ L, ∃ k : ℤ, dot u v = (k : ℝ)}
  zero_mem' := by
    intro u hu
    exact ⟨0, by simp [dot]⟩
  add_mem' := by
    intro a b ha hb u hu
    obtain ⟨m, hm⟩ := ha u hu
    obtain ⟨n, hn⟩ := hb u hu
    refine ⟨m + n, ?_⟩
    rw [Int.cast_add, ← hm, ← hn]
    simp only [dot, Prod.fst_add, Prod.snd_add]
    ring
  neg_mem' := by
    intro a ha u hu
    obtain ⟨m, hm⟩ := ha u hu
    refine ⟨-m, ?_⟩
    simp [dot, ← hm, add_comm]

abbrev Torus (L : AddSubgroup Plane) := Plane ⧸ L

def q (L : AddSubgroup Plane) : Plane → Torus L := QuotientAddGroup.mk

abbrev FibredSpace (L : AddSubgroup Plane) := Plane × Torus L

def fibredChart (L : AddSubgroup Plane) (v : Cover) : FibredSpace L :=
  (v.1, q L v.2)

/-- The cotangent bundle in the flat atlas of the translation quotient. -/
abbrev CotangentTotal (L : AddSubgroup Plane) := Torus L × Plane

def cotangentChart (L : AddSubgroup Plane) (v : Cover) : CotangentTotal L :=
  (q L v.1, v.2)

/-- Flat hyperkähler data in the Euclidean charts of the original quotient.
The Kähler structure used in the fibration has form ω = g(I·,·). -/
def FlatHyperkahler (I J K : Cover →ₗ[ℝ] Cover) : Prop :=
  (∀ v : Cover, v ≠ 0 → 0 < metric v v) ∧
  (∀ v, I (I v) = -v ∧ J (J v) = -v ∧ K (K v) = -v) ∧
  (∀ v, K v = I (J v) ∧ J (I v) = -K v) ∧
  (∀ u v, metric (I u) (I v) = metric u v ∧
          metric (J u) (J v) = metric u v ∧
          metric (K u) (K v) = metric u v) ∧
  (∀ u v, metric (I u) v = omega u v)

/-- Conditions in the flat presentation of the special Lagrangian fibers.
The phase is π for the chosen order of coordinates on the fiber. -/
def SpecialFibers : Prop :=
  ∀ u v : Plane,
    omega (0, u) (0, v) = 0 ∧
    (volume (0, u) (0, v)).im = 0 ∧
    (volume (0, u) (0, v)).re = -(u.1 * v.2 - v.1 * u.2)

/-- The positive-dimensional square-torus example, presented in flat
charts on the original manifold, its dual fibration, and the cotangent
bundle. The lift of the mirror identification is a symplectic linear
equivalence, hence gives a smooth symplectic identification in those charts. -/
theorem main :
    let L := squareLattice
    let Ldual := dualLattice L
    Ldual = L ∧
    IsLocalHomeomorph (q L) ∧
    IsLocalHomeomorph (fibredChart L) ∧
    IsLocalHomeomorph (fibredChart Ldual) ∧
    IsLocalHomeomorph (cotangentChart L) ∧
    (∀ ℓ a : Plane,
      HasFDerivAt (fun θ : Plane => θ + ℓ) (ContinuousLinearMap.id ℝ Plane) a) ∧
    (∃ I J K : Cover →ₗ[ℝ] Cover, FlatHyperkahler I J K) ∧
    SpecialFibers ∧
    ∃ (e : FibredSpace Ldual ≃ₜ CotangentTotal L) (s : Cover ≃ₗ[ℝ] Cover),
      (∀ v, e (fibredChart Ldual v) = cotangentChart L (s v)) ∧
      (∀ u v, omega (s u) (s v) = omega u v) := by
  sorry

end OMA.S_mo_272171
