import Mathlib

/-!
Source: https://mathoverflow.net/questions/402945
Credit: @sturdy4days

MathOverflow 402945 asks whether the subgroup of the Tate–Shafarevich group
annihilated by 2 has even dimension over the field with two elements. The group
is described by continuous Galois cocycles modulo coboundaries. See §X.4 of
Silverman, The Arithmetic of Elliptic Curves, for the global and local groups.
This is ShaT₂(ℚ) of Mazur and Rubin, arXiv:0904.3709.
-/

namespace OMA.S_mo_402945

open WeierstrassCurve.Affine
open scoped Classical

abbrev Galois := Field.absoluteGaloisGroup ℚ

abbrev GeometricPoints (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K] :=
  (E.baseChange (AlgebraicClosure K)).toAffine.Point

/-- A continuous cocycle must be locally constant because the geometric points
carry their discrete topology in Galois cohomology. -/
def isCocycle (E : WeierstrassCurve ℚ)
    (c : Galois → GeometricPoints E ℚ) : Prop :=
  IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + Point.map (W' := E.toAffine) g.toAlgHom (c h)

def isCoboundary (E : WeierstrassCurve ℚ)
    (c : Galois → GeometricPoints E ℚ) : Prop :=
  ∃ P, ∀ g, c g = Point.map (W' := E.toAffine) g.toAlgHom P - P

/-- Embed the global geometric points in the local geometric points. For a
local automorphism, its restriction to the embedded algebraic closure of ℚ is
the unique global automorphism satisfying the compatibility equation below. -/
def locallyTrivial (E : WeierstrassCurve ℚ)
    (c : Galois → GeometricPoints E ℚ)
    (K : Type) [Field K] [CharZero K] : Prop :=
  ∃ (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (P : GeometricPoints E K),
    ∀ (g : Field.absoluteGaloisGroup K) (h : Galois), (∀ x, g.toAlgHom (i x) = i (h.toAlgHom x)) →
      Point.map (W' := E.toAffine) i (c h) =
        Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) P - P

/-- A representative of a locally trivial class killed by 2. -/
def inShaTwo (E : WeierstrassCurve ℚ)
    (c : Galois → GeometricPoints E ℚ) : Prop :=
  isCocycle E c ∧ locallyTrivial E c ℝ ∧
    (∀ (p : ℕ) [Fact p.Prime], locallyTrivial E c (Padic p)) ∧
    isCoboundary E (fun g ↦ c g + c g)

/-- An even-sized basis of Sha(E/ℚ)[2], written as cocycle representatives.
Each locally trivial class killed by 2 has a unique subset of the basis whose
sum differs from it by a global coboundary. -/
theorem main : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ (t : ℕ)
    (b : Fin (2 * t) → Galois → GeometricPoints E ℚ),
    (∀ j, inShaTwo E (b j)) ∧ ∀ c, inShaTwo E c →
      ∃! S : Finset (Fin (2 * t)), isCoboundary E (fun g ↦ c g - ∑ j ∈ S, b j g) := by
  sorry

end OMA.S_mo_402945
