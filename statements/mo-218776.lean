import Mathlib

/-!
# Moving lemma on Abelian varieties

Source: https://mathoverflow.net/questions/218776 (user39380)
Credit: @Cameron-Lyons (Codex)

Two translates suffice, in all codimensions, integrally. Use the same
formula that Vesselin Dimitrov gave for divisors in comment 539211 on
the question, but choose a torsion parameter. Here translations push
forward, so replace a by -a if using pullback. The full output is
2 tr(a)Z - tr(2a)Z, with each translate individually meeting Y properly.
Negative coefficients are needed in general. For Y=Z the origin on
a positive dimensional A, an effective replacement would be a point
of degree one with Albanese image zero, hence the origin again.

Geometric interface. Take X to be the abelian variety over an
algebraically closed field, G its group of geometric points with the
Zariski topology, and T the translation isomorphisms. All cycles below
have integer coefficients, indexed by the scheme points, i.e. by their
irreducible closures. The definition of rational equivalence follows
@evnsnclr's statements/mo-107271.lean (local lengths of principal
divisors followed by closed direct images). The meet test on each pair
of components is the standard intersection dimension bound. Empty
intersections have dimension bottom.

The theorem applies more generally to any action with the indicated
properties. On an abelian variety they are standard geometric inputs:
* G is irreducible, doubling is continuous and all positive multiplication
  maps are surjective. Torsion is dense, even using only orders prime to
  the characteristic. The open set generalPosition is Kleiman's proper
  intersection conclusion in the question. Equivalently apply the fiber
  dimension theorem to (y,z) ↦ y-z for each pair of components.
* bloch is the cyclic instance of S. Bloch's nilpotence theorem, see
  https://reza-akhtar.github.io/research/final/torsion.pdf#page=18 ,
  Theorem 4.1. The degree-zero ideal of CH₀(A) has Pontryagin power
  dim(A)+1 equal to zero. Put r+1 = max(1,dim A). Acting on a cycle W
  by the (r+2)nd power of [b]-[0] gives exactly the expression in bloch:
  external product with W followed by addition takes [b] to translation
  by b, respects rational equivalence and turns convolution into
  composition. No assertion about a low power for torsion is assumed.

Choose torsion a testing both a and 2a. The finite version uses an odd
n-torsion grid S and any set B covering the failures in it. It suffices
that fewer than half the grid points are excluded. This always works
for large odd n prime to the characteristic. Indeed enclose the bad
locus in a proper closed subset of total degree D for a symmetric very
ample class H. Each irreducible component V of dimension e meets the
grid in at most deg(V) n^(2e) points: cut V by pullbacks of e general
hyperplanes through 0 under [n], a finite map with [n]*H numerically
n²H. Thus n² > 2D suffices. Alternatively enumerate the grids until
the two dimension checks pass. In dimension zero just take a = 0.

We prove the group-ring divisibility certificate independently of all
geometric inputs, then its action on actual cycles, both search rules
and the general formula for integral combinations of torsion translates.
-/

namespace OMA.S_mo_218776
noncomputable section
open AlgebraicGeometry CategoryTheory Set
open scoped Classical

/-- A point stands for the integral subvariety of which it is the generic point. -/
abbrev Cycle (X : Scheme) := X →₀ ℤ

/-- Local multiplicities for the numerator and denominator at a point of height one. -/
def len {R : Type*} [CommRing R] (t : R) : ℤ :=
  (Module.length R (R ⧸ Ideal.span {t})).toNat

/-- As in @evnsnclr's MO 107271, with all dimensions of cycles together. -/
def principal (W : Scheme) [IsIntegral W] (D : Cycle W) : Prop :=
  ∃ f : W.functionField, f ≠ 0 ∧ ∀ p : W,
    if ringKrullDim (W.presheaf.stalk p) = 1 then
      ∃ a b : W.presheaf.stalk p, a ≠ 0 ∧ b ≠ 0 ∧
        algebraMap (W.presheaf.stalk p) W.functionField a =
          f * algebraMap (W.presheaf.stalk p) W.functionField b ∧
        D p = len a - len b
    else D p = 0

def relations (X : Scheme) : AddSubgroup (Cycle X) :=
  AddSubgroup.closure {C | ∃ (W : Scheme) (_ : IsIntegral W) (i : W ⟶ X)
    (_ : IsClosedImmersion i) (D : Cycle W), principal W D ∧ C = D.mapDomain i}

variable {G : Type} [AddCommGroup G] {X : Scheme}

def meet (Y Z : Cycle X) : Prop :=
  ∀ y ∈ Y.support, ∀ z ∈ Z.support,
    let B := closure ({y} : Set X)
    let C := closure ({z} : Set X)
    topologicalKrullDim ↥(B ∩ C) + topologicalKrullDim X ≤
      topologicalKrullDim B + topologicalKrullDim C

def tr (T : G → (X ≅ X)) (a : G) : Module.End ℤ (Cycle X) :=
  Finsupp.lmapDomain ℤ ℤ (T a).hom

/-- Pointwise action laws for the given translation isomorphisms. -/
def acts (T : G → (X ≅ X)) : Prop :=
  (∀ p : X, (T 0).hom p = p) ∧
  ∀ a b : G, ∀ p : X, (T (a+b)).hom p = (T a).hom ((T b).hom p)

def move (T : G → (X ≅ X)) (a : G) (Z : Cycle X) : Cycle X :=
  2 • tr T a Z - tr T (a+a) Z

def torsionPoints (G : Type) [AddCommGroup G] : Set G :=
  {a | ∃ n : ℕ, n ≠ 0 ∧ n • a = 0}

def roots (G : Type) [AddCommGroup G] : Prop :=
  ∀ m : ℕ, m ≠ 0 → Function.Surjective (fun b : G => m • b)

/-- The cyclic case of Bloch nilpotence acting on cycles by Pontryagin product.
For positive-dimensional A take r+1 = dim A. -/
def bloch (T : G → (X ≅ X)) (r : ℕ) : Prop :=
  ∀ b : G, ∀ W : Cycle X, ((tr T b - 1)^(r+2)) W ∈ relations X

/-- The dense-open part of Kleiman's lemma, separately for each input pair. -/
def generalPosition [TopologicalSpace G] (T : G → (X ≅ X)) (Y Z : Cycle X) : Prop :=
  ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U, meet Y (tr T a Z)

def works (T : G → (X ≅ X)) (Y Z : Cycle X) (a : G) : Prop :=
  meet Y (tr T a Z) ∧ meet Y (tr T (a+a) Z) ∧ meet Y (move T a Z) ∧
  move T a Z - Z ∈ relations X

/-- The integral group-ring symbol of translation. -/
def point (a : G) : AddMonoidAlgebra ℤ G :=
  AddMonoidAlgebra.of ℤ G (Multiplicative.ofAdd a)

theorem main :
    (∀ (R : Type) [CommRing R] (x : R) (n r : ℕ), x^(n^(r+1)) = 1 →
      (x-1)^(r+2) ∣ (x^(n^r)-1)^2) ∧
    (∀ (G : Type) [AddCommGroup G] (a b : G) (n r : ℕ), n • a = 0 → (n^r) • b = a →
      (point b - 1)^(r+2) ∣ (point a - 1)^2) ∧
    (∀ (G : Type) [AddCommGroup G] (X : Scheme.{0}) (T : G → (X ≅ X)) (r : ℕ),
      acts T → roots G → bloch T r →
      (∀ Z : Cycle X, ∀ a ∈ torsionPoints G, move T a Z - Z ∈ relations X) ∧
      (∀ (Y Z : Cycle X) (n : ℕ), Odd n → ∀ S B : Finset G,
        (∀ a, a ∈ S ↔ n • a = 0) → (∀ a ∈ S, a ∉ B → meet Y (tr T a Z)) →
        2*B.card < S.card → ∃ a ∈ S, works T Y Z a) ∧
      (∀ [TopologicalSpace G] [PreirreducibleSpace G], Dense (torsionPoints G) →
        Continuous (fun a : G => a+a) → ∀ Y Z : Cycle X, generalPosition T Y Z →
          ∃ a ∈ torsionPoints G, works T Y Z a) ∧
      (∀ (Z : Cycle X) (S : Finset (AddCommGroup.torsion G))
        (w : AddCommGroup.torsion G → ℤ), (∑ a ∈ S, w a) = 1 →
        (∑ a ∈ S, w a • a) = 0 → (∑ a ∈ S, w a • tr T (a:G) Z) - Z ∈ relations X)) := by
  sorry

end
end OMA.S_mo_218776
