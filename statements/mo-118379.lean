import Mathlib

/-!
# The Riemann hypothesis for varieties with and without lifts

Source: https://mathoverflow.net/questions/118379, asked by Masse.
Credit: @evnsnclr
-/

namespace OMA.S_mo_118379

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

universe u

abbrev SchemeOver (k : Type u) [Field k] := Over (Spec (CommRingCat.of k))

def IsVariety {k : Type u} [Field k] (X : SchemeOver k) : Prop :=
  AlgebraicGeometry.IsIntegral X.left ∧ IsSeparated X.hom ∧
    QuasiCompact X.hom ∧ LocallyOfFiniteType X.hom

def IsLiftable {k : Type u} [Field k] (X : SchemeOver k) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : NumberField K)
    (reduction : 𝓞 K →+* k) (_ : Function.Surjective reduction)
    (M : Scheme.{u}) (π : M ⟶ Spec (CommRingCat.of (𝓞 K))),
    Flat π ∧ IsSeparated π ∧ QuasiCompact π ∧ LocallyOfFiniteType π ∧
    AlgebraicGeometry.IsIntegral
      (pullback π (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))) ∧
    Nonempty (Over.mk (pullback.snd π (Spec.map (CommRingCat.ofHom reduction))) ≅ X)

abbrev RationalPoints {k L : Type u} [Field k] [Field L] [Algebra k L] (X : SchemeOver k) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L))) ⟶ X

/-- The reciprocal root has a weight between zero and twice the dimension. -/
def HasWeilWeight (q : ℕ) (dimension : WithBot ℕ∞) (α : ℂ) : Prop :=
  IsIntegral ℤ α ∧ ∃ w : ℕ, (w : WithBot ℕ∞) ≤ 2 * dimension ∧
    ∀ β : ℂ, Polynomial.aeval β (minpoly ℚ α) = 0 → ‖β‖ ^ 2 = (q : ℝ) ^ w

/-- The zeta-function Riemann hypothesis, expressed by the power sums of its reciprocal
poles and zeros, with multiplicity. -/
def ZetaRH {k : Type u} [Field k] [Finite k] (X : SchemeOver k) : Prop :=
  ∃ poles zeros : Multiset ℂ,
    (∀ α ∈ poles + zeros, HasWeilWeight (Nat.card k) (topologicalKrullDim X.left) α) ∧
    ∀ (L : Type u) [Field L] [Finite L] [Algebra k L],
      let n := Module.finrank k L
      (Nat.card (RationalPoints (L := L) X) : ℂ) =
        (poles.map (fun α => α ^ n)).sum - (zeros.map (fun α => α ^ n)).sum

/--
Masse asks whether RH for liftable varieties implies RH for all varieties over a finite field.
https://mathoverflow.net/questions/118379

The question says all varieties and its tags include zeta-functions. Here a variety is an
integral separated scheme of finite type over its field, allowing singular and nonproper
varieties. RH is the zeta-function statement for arbitrary varieties. The reciprocal zeros
and poles are Weil numbers of weights from zero through twice the dimension. The power-sum
identity is the coefficient identity obtained by taking the formal logarithm of the zeta
function. A field extension of degree n has q^n elements, so all positive degrees occur.
Both sides of the implication range over varieties over finite fields, as in the final question.

The question specifies reduction of a variety over a number field with respect to some model
at a maximal ideal. A model here is flat, separated and of finite type, with an integral
generic fiber. The reduction map identifies the residue field with k, and the isomorphism of
special fibers is over k.

The affine comment motivates cutting into locally closed liftable pieces. The introduction
of Scholl's paper, cited in the other comment, uses birational hypersurface models.
https://arxiv.org/html/0912.2073

A separating transcendence basis and a primitive element give a dense open presented by
a monic polynomial over a localization of a polynomial ring, with further localization
in the resulting hypersurface. The model comes from lifting the coefficients and the
inverted elements. The residue field k is obtained from the cyclotomic field of order
q - 1, using a generator of the multiplicative group of k. Point counts add across the
pieces, so the signed power sums add with weights inherited from the pieces.

Controls: over F₂ in degrees 1 through 4, direct point counts for the affine line and the
projective line were compared with the power sums for reciprocal poles {2} and {1, 2},
respectively. The punctured affine line was compared with pole {2} and zero {1}.
For the projective elliptic curve with affine equation y² + y = x³, the counts were
compared with poles {1, 2} and zeros {i√2, -i√2} of weight one.
-/
theorem main :
    (∀ (k : Type u) [Field k] [Finite k] (X : SchemeOver k),
      IsVariety X → IsLiftable X → ZetaRH X) →
    ∀ (k : Type u) [Field k] [Finite k] (X : SchemeOver k), IsVariety X → ZetaRH X := by
  sorry

end OMA.S_mo_118379
