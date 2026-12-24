import Mathlib

/-!
# A smooth member of high gonality

Source: https://mathoverflow.net/questions/114132 (Tong)
Credit: @Cameron-Lyons (Codex)

We take the surface question over C, with the usual complete surface
convention implicit in the self-intersection. The last sentence about
possible higher-dimensional analogues does not specify an invariant.

Coordinate dictionary for the statement:

* Take three sections of the globally generated line bundle L without
  a common zero, and include their map to P² in the embedding, using
  the graph in P^(n-1) × P². Such a triple exists: the complete system
  has surface image by L² > 0, and a general center of codimension
  three misses that image. Conversely the second projection of the
  displayed surface gives a globally generated L by pulling back O(1).
  Surjectivity is exactly the positive-square test: intersect with
  two general lines. No finiteness hypothesis on this projection.

* The equations are on the two-block affine cone, with both origins
  omitted. Take a finite set of bihomogeneous ideal generators and
  let K contain their coefficients. A finitely generated extension of
  Q suffices, so allowing every countable coefficient field imposes no
  restriction. Irreducibility is the product test. The tangent space has
  dimension four, with two dimensions accounting for the scalings.
  Conversely surjectivity forces dimension at least four on the cone,
  so these tests also suffice for a smooth irreducible surface.

* All sections of mL are allowed. They are locally holomorphic functions
  on the cone transforming with weights (0,m), equivalently holomorphic
  sections on the projective surface, algebraic by GAGA. The local
  extensions to ambient space exist by smoothness. At a zero, the
  differential kills both radial directions. 'smoothCurve' tests that
  the differential on the surface is nonzero at every zero.

  A nonempty smooth divisor of this class is automatically irreducible.
  Indeed if A+B = mL with A,B nonzero and disjoint then A² = m L.A ≥ 0
  and B² = m L.B ≥ 0 by nefness. One square is positive, contradicting
  the Hodge index theorem for the other (which has positive degree
  against an ample class). Distinct components of a smooth divisor
  would be disjoint. These are geometric identifications of the input
  and output of the coordinate theorem.

* A map to P¹ has values in C with a point at infinity. We use finite
  fibers on projective points and the local description of a finite
  map of Riemann surfaces. Away from a finite set the e inverse germs
  are the entire fiber. At a branch value choose a parameter at each
  point upstairs writing the target parameter as s^r. Taking N divisible
  by all the r and s = ζ w^(N/r) for each r-th root of unity gives all
  e germs in 'unfolds'. Use the reciprocal chart at infinity.

  Conversely a map passing the tests has closed graph: along a sequence
  of values approaching a given value use the indicated parametrization,
  choosing small roots and a subsequence on one of finitely many sheets.
  This gives continuity by compactness. Over ordinary values the inverse
  germs are injective, hence local biholomorphisms. Continuity removes
  the remaining finitely many singularities, and the degree is e by
  the fiber count. Thus the test excludes exactly low-degree pencils.

The proof gives m = d+2, including m = 3 when d = 1. The plane with
L a line gives the sharp threshold, by projection from a point of any
smooth plane curve of degree at least two (a line itself has degree-one
gonality).
-/

namespace OMA.S_mo_114132
noncomputable section
open Set Filter Topology
open scoped Classical

abbrev Three := Fin 3 → ℂ
abbrev Index (n : ℕ) := Fin n ⊕ Fin 3
abbrev Ambient (n : ℕ) := Index n → ℂ
abbrev Equations (n : ℕ) (K : Type) [Field K] := Set (MvPolynomial (Index n) K)

def xyz {n : ℕ} (x : Ambient n) : Three := x ∘ Sum.inr

def rescale {n : ℕ} (c r : ℂ) (x : Ambient n) : Ambient n :=
  Sum.elim (fun i => c * x (.inl i)) (fun j => r * x (.inr j))

def samePoint {n : ℕ} (x y : Ambient n) : Prop :=
  ∃ c r : ℂ, c ≠ 0 ∧ r ≠ 0 ∧ y = rescale c r x

namespace Equations
open MvPolynomial
variable {n : ℕ} {K : Type} [Field K] [Algebra K ℂ] (S : Equations n K)

def cone : Set (Ambient n) :=
  {x | (∃ i, x (.inl i) ≠ 0) ∧ (∃ i, x (.inr i) ≠ 0) ∧ ∀ F ∈ S, aeval x F = 0}

def tangent (x : Ambient n) : Submodule ℂ (Ambient n) where
  carrier := {v | ∀ F ∈ S, (∑ i, aeval x (pderiv i F) * v i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw F hF
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hv F hF,hw F hF,add_zero]
  smul_mem' := by
    intro c v hv F hF
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,hv F hF,mul_zero]

/-- The graph of a net with two-dimensional image. Projective points
are represented by two nonzero coordinate blocks on the affine cone. -/
def surface : Prop :=
  S.Finite ∧
  (∀ F ∈ S, ∃ b d : ℕ, ∀ (x : Ambient n) (c r : ℂ),
    aeval (rescale c r x) F = c^b * r^d * aeval x F) ∧
  (∀ f g : MvPolynomial (Index n) ℂ, (∀ x ∈ S.cone, eval x (f*g) = 0) →
    (∀ x ∈ S.cone, eval x f = 0) ∨ (∀ x ∈ S.cone, eval x g = 0)) ∧
  (∀ x ∈ S.cone, Module.finrank ℂ (S.tangent x) = 4) ∧
  ∀ z : Three, z ≠ 0 → ∃ x ∈ S.cone, xyz x = z

/-- Sections of mL in homogeneous coordinates on the graph. -/
def sectionOf (m : ℕ) (G : Ambient n → ℂ) : Prop :=
  (∀ x ∈ S.cone, ∀ c r : ℂ, c ≠ 0 → r ≠ 0 → G (rescale c r x) = r^m * G x) ∧
  ∀ x ∈ S.cone, ∃ g : Ambient n → ℂ, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[S.cone] x] G

def zeros (G : Ambient n → ℂ) : Set (Ambient n) := {x ∈ S.cone | G x = 0}

/-- Smoothness as a divisor, tested by a nonzero derivative along the surface. -/
def smoothCurve (G : Ambient n → ℂ) : Prop :=
  (S.zeros G).Nonempty ∧ ∀ x ∈ S.zeros G, ∃ g : Ambient n → ℂ,
    AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[S.cone] x] G ∧
    ∃ v ∈ S.tangent x, deriv (fun t : ℂ => g (x + t • v)) 0 ≠ 0

end Equations

/-- Finite target coordinates are "some t", infinity is "none". -/
structure Pencil (n : ℕ) where
  value : Ambient n → Option ℂ
  bad : Finset ℂ

abbrev Sheets (n e : ℕ) := Fin e → ℂ → Ambient n

namespace Pencil
variable {n e : ℕ} (P : Pencil n) (Y : Set (Ambient n))

/-- An unordered list of all distinct points of an ordinary fiber. -/
def fiber (t : ℂ) (B : Fin e → Ambient n) : Prop :=
  (∀ i, B i ∈ Y ∧ P.value (B i) = some t) ∧
  (∀ i j, samePoint (B i) (B j) → i = j) ∧
  ∀ x ∈ Y, P.value x = some t → ∃ i, samePoint x (B i)

def germs (Y : Set (Ambient n)) (F : Sheets n e) (c : ℂ) : Prop :=
  (∀ i j, AnalyticAt ℂ (fun w => F i w j) c) ∧
  ∀ᶠ w in 𝓝 c, ∀ i, F i w ∈ Y

/-- Simultaneous local parametrization of all sheets after a power
substitution at a possibly ramified value, including infinity. -/
def unfolds (e : ℕ) (t : Option ℂ) (b : ℕ → ℂ → ℂ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ F : Sheets n e, germs Y F 0 ∧
    (∀ i, P.value (F i 0) = t) ∧
    ∀ᶠ w in 𝓝[≠] (0:ℂ), b N w ∉ P.bad ∧ P.fiber Y (b N w) (fun i => F i w)

/-- Coordinate description of a degree-e pencil on the projective curve.
The ordinary inverse branches may be independently relabeled on each disk. -/
structure hasDegree (e : ℕ) : Prop where
  invariant : ∀ x ∈ Y, ∀ y ∈ Y, samePoint x y → P.value x = P.value y
  finite : ∀ t, ∃ A : Finset (Ambient n), ∀ x ∈ Y, P.value x = t → ∃ y ∈ A, samePoint x y
  ordinary : ∀ c ∉ P.bad, ∃ F : Sheets n e, germs Y F c ∧
    ∀ᶠ w in 𝓝 c, P.fiber Y w (fun i => F i w)
  branch : ∀ c ∈ P.bad, P.unfolds Y e (some c) (fun N w => c + w^N)
  infinity : P.unfolds Y e none (fun N w => (w^N)⁻¹)

end Pencil

def gonalityAbove {n : ℕ} (Y : Set (Ambient n)) (d : ℕ) : Prop :=
  ∀ e, 0 < e → e ≤ d → ∀ P : Pencil n, ¬ P.hasDegree Y e

theorem main :
    ∀ (K : Type) [Field K] [Countable K] [Algebra K ℂ] (n : ℕ) (S : Equations n K),
    S.surface → ∀ d : ℕ, 0 < d →
    ∃ m : ℕ, 0 < m ∧ ∃ G : Ambient n → ℂ,
      S.sectionOf m G ∧ S.smoothCurve G ∧ gonalityAbove (S.zeros G) d := by
  sorry

end
end OMA.S_mo_114132
