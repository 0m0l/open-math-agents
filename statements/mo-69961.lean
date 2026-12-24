import Mathlib

/-!
# Varieties locally isomorphic to opens of affine space: a local coordinate criterion

Source: https://mathoverflow.net/questions/69961
Question (quoted): "What about the varieties that can be described in this way? At least for the complete ones, is there a characterization or a classification?"

Proved here: let k be a field, X a scheme over k, n a natural number and P = k[T₁,…,Tₙ].
(1) A point x of X lies in an open subscheme that is k-isomorphic to an open subscheme of
Spec P exactly when x lies in an affine open Spec B of X, where B is a P-algebra of finite
type compatible with the k-structure, B embeds as a P-algebra into Frac(P), and the prime
of x is an isolated point of its fiber over Spec P. (2) Consequently every point of X has
such a chart iff every point has such coordinates. (3) For any P-algebra B of finite type
that embeds into Frac(P), and any prime q of B isolated in its fiber, there is r ∈ P not
vanishing at q with P[1/r] → B[1/r] bijective.

Relation to the question: this is a pointwise reformulation of the chart condition in the
question (birational, quasi-finite coordinates), obtained from Zariski's main theorem and
the normality of P. It is a standard local criterion, it is no easier to check than the
definition, and it is not the characterization or classification the post asks for.
Nothing here is specific to complete varieties.

Not settled here: which (complete) varieties admit such an atlas. A comment on the post
notes that every such variety is rational, that every smooth complete rational curve or
surface qualifies, and that (as of 2011) the question was open already for rational
threefolds, e.g. the blow-up of P³ along a curve. Such varieties are now called uniformly
rational (Gromov); later work settled some cases, but whether every smooth projective
rational variety is uniformly rational remains open. No claim is made that smooth
rational varieties satisfy the criterion.

Modelling choices: `hasChart` says some open subscheme containing x is isomorphic, over k,
to an open subscheme of Spec P; transition maps are then automatic. X is an arbitrary
k-scheme rather than a variety, and k need not be algebraically closed. `hasCoordinates`
asks for an affine open immersion Spec B → X hitting x, compatible with the maps to Spec k
through Spec P, with B of finite type over P and P-embedded in `FractionRing P`. `isolated`
says the point q is open in its fiber, with the subspace topology, over its image in
Spec P. `principalConclusion` is the ring-level statement (3).

Credit: @mjkang-estrella
-/

open AlgebraicGeometry CategoryTheory

noncomputable section
namespace OMA.S_mo_69961

universe u

abbrev baseMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

def isolated (P : Type u) [CommRing P] {B : Type u} [CommRing B] [Algebra P B]
    (q : PrimeSpectrum B) : Prop :=
  IsOpen (X := PrimeSpectrum.comap (algebraMap P B) ⁻¹' {q.comap (algebraMap P B)})
    {⟨q,rfl⟩}

variable {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of k))

def hasChart (P : Type u) [CommRing P] [Algebra k P] (x : X) : Prop :=
  ∃ (U : Scheme.{u}) (a : U ⟶ X) (b : U ⟶ Spec (CommRingCat.of P)),
    IsOpenImmersion a ∧ IsOpenImmersion b ∧ a ≫ π = b ≫ baseMap k P ∧
    x ∈ Set.range a

def hasCoordinates (P : Type u) [CommRing P] [IsDomain P] [Algebra k P] (x : X) : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra P B)
    (a : Spec (CommRingCat.of B) ⟶ X) (q : PrimeSpectrum B),
    IsOpenImmersion a ∧ a q = x ∧ a ≫ π = baseMap P B ≫ baseMap k P ∧
    Algebra.FiniteType P B ∧
    (∃ h : B →ₐ[P] FractionRing P, Function.Injective h) ∧ isolated P q

def principalConclusion (P : Type u) [CommRing P] [IsDomain P] : Prop :=
  ∀ {B : Type u} [CommRing B] [Algebra P B] [Algebra.FiniteType P B]
    (h : B →ₐ[P] FractionRing P), Function.Injective h →
    ∀ q : PrimeSpectrum B, isolated P q →
      ∃ r : P, algebraMap P B r ∉ q.asIdeal ∧
        Function.Bijective (Localization.awayMap (algebraMap P B) r)

theorem main : ∀ {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of k))
    (n : ℕ),
    let P := MvPolynomial (Fin n) k
    ((∀ x : X, hasChart π P x) ↔ ∀ x : X, hasCoordinates π P x) ∧
    (∀ x : X, hasChart π P x ↔ hasCoordinates π P x) ∧ principalConclusion P := by
  sorry

end OMA.S_mo_69961
