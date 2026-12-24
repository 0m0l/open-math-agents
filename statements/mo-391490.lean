import Mathlib.Algebra.CharP.Frobenius
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# Isogenous abelian schemes over a smooth variety over a finite field

Source: https://mathoverflow.net/questions/391490

Question: Let $S$ be a smooth variety over a finite field. Let $X$ and $Y$ be isogenous
abelian schemes over $S$. Must $X$ and $Y$ be either isomorphic or constant as abelian
schemes over $S$?

Answer: No. This file states the counterexample family across every prime $p$:
taking $S = \operatorname{Spec} \mathbb{F}_p[j, (j(j - 1728))^{-1}]$, the smooth affine
curve $\mathbb{A}^1_{\mathbb{F}_p} \setminus \{0, 1728\}$, we construct an elliptic curve
$E$ over $S$ with $j$-invariant $j$ and its Frobenius twist $E'$ with $j$-invariant $j^p$.
The relative Frobenius map $(x, y) \mapsto (x^p, y^p)$ gives a functorial isogeny
$E \to E'$ (injective group homomorphism on $K$-points for every $R$-algebra field $K$,
surjective on algebraically closed fields). Even after any injective base change
$f : R \to S'$, $E$ and $E'$ are not isomorphic via any admissible change of variables,
and neither is isomorphic to a base change of an elliptic curve defined over $\mathbb{F}_p$.
-/

open scoped Polynomial

namespace OMA.S_mo_391490

/-- The coordinate ring `𝔽_p[j, (j(j - 1728))⁻¹]` of `𝔸¹_{𝔽_p} \ {0, 1728}`. -/
abbrev BaseRing (p : ℕ) [Fact p.Prime] :=
  Localization.Away (Polynomial.X * (Polynomial.X - 1728) : (ZMod p)[X])

/-- The coordinate `j` in `BaseRing p`. -/
noncomputable def jParam (p : ℕ) [Fact p.Prime] : BaseRing p :=
  algebraMap (ZMod p)[X] (BaseRing p) Polynomial.X

/-- The Frobenius twist of a Weierstrass curve obtained by raising every coefficient
to the `p`-th power. In characteristic `p`, this equals `E.map (frobenius R p)`. -/
def frobTwist {R : Type*} [CommRing R] (p : ℕ) (E : WeierstrassCurve R) : WeierstrassCurve R :=
  ⟨E.a₁ ^ p, E.a₂ ^ p, E.a₃ ^ p, E.a₄ ^ p, E.a₆ ^ p⟩

/-- Two Weierstrass curves over `R` are isomorphic if they are related by an admissible
linear change of variables. -/
def IsEllipticCurveIsom {R : Type*} [CommRing R] (E₁ E₂ : WeierstrassCurve R) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange R, C • E₁ = E₂

/-- A Weierstrass curve over `R` is constant after a base change `f : R →+* S` if its
base change to `S` is isomorphic to the base change of an elliptic curve over `k`. -/
def IsConstantAfter {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
    (f : R →+* S) (E : WeierstrassCurve R) : Prop :=
  ∃ (E₀ : WeierstrassCurve k) (_ : E₀.IsElliptic),
    IsEllipticCurveIsom (E.map f) (E₀.map (f.comp (algebraMap k R)))

/-- Counterexample to the question: for every prime `p`, over the smooth affine curve
`S = Spec 𝔽_p[j, (j(j - 1728))⁻¹]`, there exist elliptic curves `E` and `E'` such that `E'`
is the Frobenius twist of `E`, relative Frobenius induces an injective group homomorphism
on `K`-points for every `R`-algebra field `K` (surjective when `K` is algebraically closed),
and after any injective base change `f : R →+* S`, `E` and `E'` are not isomorphic and
neither is constant. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      Algebra.Smooth (ZMod p) (BaseRing p) ∧
      ∃ (E E' : WeierstrassCurve (BaseRing p)) (_ : E.IsElliptic) (_ : E'.IsElliptic),
        E.j = jParam p ∧
        E'.j = jParam p ^ p ∧
        E' = frobTwist p E ∧
        (∀ (K : Type) [Field K] [DecidableEq K] [Algebra (BaseRing p) K],
          ∃ (φ : (E.map (algebraMap (BaseRing p) K)).toAffine.Point →+
                 (E'.map (algebraMap (BaseRing p) K)).toAffine.Point),
            Function.Injective φ ∧
            (∀ (x y : K) (h : (E.map (algebraMap (BaseRing p) K)).toAffine.Nonsingular x y),
              ∃ h', φ (WeierstrassCurve.Affine.Point.some x y h) =
                    WeierstrassCurve.Affine.Point.some (x ^ p) (y ^ p) h') ∧
            (IsAlgClosed K → Function.Surjective φ)) ∧
        (∀ (S : Type) [CommRing S] (f : BaseRing p →+* S),
          Function.Injective f →
            ¬ IsEllipticCurveIsom (E.map f) (E'.map f) ∧
            ¬ IsConstantAfter (k := ZMod p) f E ∧
            ¬ IsConstantAfter (k := ZMod p) f E') := by
  sorry

end OMA.S_mo_391490
