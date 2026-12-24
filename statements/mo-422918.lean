import Mathlib

/-!
# Blowing up a nonreduced conic fiber

Source: https://mathoverflow.net/questions/422918

Let a conic bundle with smooth total space over a surface have a double line
as fiber at a point. The exceptional divisor of the blow-up of this fiber
is the product of the double line and the projective line of base directions.
Its singular locus over the exceptional divisor is the graph, on the reduced
line, given by the pencil of binary quadratics obtained from the two base
derivatives of the conic equation. It projects with degree two to the line of
directions, with two distinct points in a general fiber outside characteristic
two. For the affine blow-up of `(x²,y)` in affine three-space, the singular line
instead projects to the single direction `[0:1]` in the basis `(x²,y)`.

Coordinate formulation over an algebraically closed field:
choose base coordinates `u,v` centered at the point and fiber coordinates
`[x:Y:Z]` with double line `x² = 0`. Locally the equation is
`x² + u A + v B = 0`. Here the reductions of `A,B` at `x=u=v=0` are binary
quadratics in `Y,Z`. Smoothness along the double line says they have no
common projective zero. In the direction chart `[1:d]`, substitute `u=r`,
`v=r*d`. The blow-up chart has equation `x²+r(A+d*B)=0` after substitution.
The other chart uses `[d:1]`. These are the pullback charts of the base
blow-up because the conic bundle is flat. Dehomogenize the line in both ways.
The polynomials `H,J` below allow all remaining terms divisible by `x,r`.
Singularity means the vanishing of the equation and its four partial derivatives.

Each direction gives a nonzero binary quadratic that splits into two nonzero
linear factors, so each fiber has degree two including multiplicity. In
characteristic different from two the directions with repeated factors form a
finite set. The two affine charts for the blow-up of `(x²,y)` have equations
`x²-d*y=0` and `y-d*x²=0`. The ideal identity in the statement accounts for
the local double-line model at every point: whichever base derivative is a
unit lets one replace the other base generator by `x²`. The eliminated coordinate has unit derivative, so the remaining coordinates
give an étale chart by the Jacobian criterion. The local choice need not
preserve the projection to directions in the original base.
-/

namespace OMA.S_mo_422918

structure Binary (K : Type*) where
  a : K
  b : K
  c : K

def Binary.val {K : Type*} [CommRing K] (q : Binary K) (Y Z : K) : K :=
  q.a * Y ^ 2 + q.b * Y * Z + q.c * Z ^ 2

def Binary.pencil {K : Type*} [CommRing K] (A B : Binary K) (s t : K) : Binary K :=
  ⟨s * A.a + t * B.a, s * A.b + t * B.b, s * A.c + t * B.c⟩

def Binary.disc {K : Type*} [CommRing K] (q : Binary K) : K :=
  q.b ^ 2 - 4 * q.a * q.c

def Binary.Nonzero {K : Type*} [Zero K] (q : Binary K) : Prop :=
  q.a ≠ 0 ∨ q.b ≠ 0 ∨ q.c ≠ 0

def NoCommonZero {K : Type*} [CommRing K] (A B : Binary K) : Prop :=
  ∀ Y Z, (Y ≠ 0 ∨ Z ≠ 0) → A.val Y Z ≠ 0 ∨ B.val Y Z ≠ 0

def Repeated {K : Type*} [CommRing K] (q : Binary K) : Prop :=
  ∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) ∧
    (∀ Y Z, q.val Y Z = (a * Y + b * Z) * (c * Y + d * Z)) ∧ a * d = b * c

abbrev Poly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 4) K

def singular {K : Type*} [Field K] (f : Poly K) (p : Fin 4 → K) : Prop :=
  MvPolynomial.eval p f = 0 ∧ ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0

open MvPolynomial

noncomputable def binaryChart {K : Type*} [CommRing K] (q : Binary K)
    (swapLine : Bool) : Poly K :=
  let Y := if swapLine then 1 else X 1
  let Z := if swapLine then X 1 else 1
  (⟨C q.a, C q.b, C q.c⟩ : Binary (Poly K)).val Y Z

noncomputable def conicChart {K : Type*} [CommRing K] (A B : Binary K)
    (swapLine swapDir : Bool) (H J : Poly K) : Poly K :=
  let P := if swapDir then B else A
  let Q := if swapDir then A else B
  X 0 ^ 2 + X 2 * (binaryChart P swapLine + X 3 * binaryChart Q swapLine + X 0 * H + X 2 * J)

noncomputable def affineChart {K : Type*} [CommRing K] (overY : Bool) : Poly K :=
  if overY then (X 0 : Poly K) ^ 2 - X 3 * X 2 else (X 2 : Poly K) - X 3 * X 0 ^ 2

theorem main :
    (∀ {K : Type} [Field K] (A B : Binary K) (swapLine swapDir : Bool)
      (H J : Poly K) (z d : K),
      let Y := if swapLine then 1 else z
      let Z := if swapLine then z else 1
      let s := if swapDir then d else 1
      let t := if swapDir then 1 else d
      singular (conicChart A B swapLine swapDir H J) ![0, z, 0, d] ↔
        (A.pencil B s t).val Y Z = 0) ∧
    (∀ {K : Type} [Field K] [IsAlgClosed K] (A B : Binary K), NoCommonZero A B →
      (∀ Y Z, (Y ≠ 0 ∨ Z ≠ 0) → ∃ s t, (s ≠ 0 ∨ t ≠ 0) ∧
        (∀ u v, (A.pencil B u v).val Y Z = 0 ↔ u * t = v * s)) ∧
      (∀ s t, (s ≠ 0 ∨ t ≠ 0) →
        ∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) ∧
          ∀ Y Z, (A.pencil B s t).val Y Z = (a * Y + b * Z) * (c * Y + d * Z)) ∧
      ((2 : K) ≠ 0 → Set.Finite {p : Option K |
        Repeated (match p with
          | none => A.pencil B 0 1
          | some d => A.pencil B 1 d)})) ∧
    (∀ {K : Type} [Field K] (p : Fin 4 → K),
      ¬singular (affineChart false) p ∧
        (singular (affineChart true) p ↔ p 0 = 0 ∧ p 2 = 0 ∧ p 3 = 0)) ∧
    (∀ {R : Type} [CommRing R] (x u v A B : R), x ^ 2 + u * A + v * B = 0 →
      (IsUnit B → Ideal.span ({u, v} : Set R) = Ideal.span ({u, x ^ 2} : Set R)) ∧
      (IsUnit A → Ideal.span ({u, v} : Set R) = Ideal.span ({v, x ^ 2} : Set R))) := by
  sorry

end OMA.S_mo_422918
