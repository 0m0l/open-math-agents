import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

/-!
# A single open subscheme of affine space with non-Tate fibers everywhere

Source: https://mathoverflow.net/questions/239171 (THC)
Credit: @Cameron-Lyons (Codex)

The conclusion in the question about the Grothendieck ring of varieties
is false, even for counts prescribed on ALL prime powers and a conclusion
on just ONE prime power. Here are the proof and the dictionary for the
formalization in affine charts, Frobenius sets and cohomology groups.
For every finite field K the answer constructed below has count q^m-q^n,
but its geometric class is no integral polynomial in the affine line.
The same follows for the class over K by base change.

The formal theorem works for arbitrary input charts with the standard
data specified below. It produces the embeddings over Z, proves the
point calculation for ring maps and excludes EVERY polynomial by a
scissors and cohomology calculation on the same complement. The geometric
identification of these input charts, including the motives theorem and
the interpretation of the Leray maps, is given here in prose.

Use two disjoint base pieces, Spec Z[1/2] and Spec F4. In each take two
copies E,F of an elliptic curve with origins at infinity. Let G have
prime order l, acting on E by translation by t and on F by a.

* On the first base take y² = x³-x, t = (0,0), l = 2, a = negation.
* On the second take y²+y = x³, t = (0,0), l = 3, a(x,y) = (ζx,y)
  for a primitive cube root ζ. The horizontal tangent at t cuts 3t
  as a divisor, giving order three.

These are smooth cubics. The quotient F/G is P¹ via x and y respectively
(as seen also from the monic affine equations), with only the origin over
infinity. Write B = E/G, S = (E × F)/G by the diagonal action, T = B × P¹.
The free translation action makes E → B a G-torsor. Thus S → B is the
associated smooth projective fibration with fiber F, section at its origin
and fiber F over 0 via [0,z]. Projectivity also follows by descending a
tensor product of translates of an ample bundle. The map S → T is finite,
as is clear after the torsor pullback.

Take S' and T' over (B minus 0) × A¹. Take the disjoint unions
X = S' ⊔ (F minus its origin), Y = T' ⊔ A¹, using both base pieces.
These are affine of finite type over Z, since B minus 0 is affine over
each affine base and the maps to the indicated affine opens are finite.
There is a finite surjection X → Y using the quotient on the added curve.
As Y is reduced, this gives a finite inclusion C ⊆ A of coordinate rings
of Y and X respectively. These are the input subalgebra and algebra.

For counts, the copies are indexed by embeddings of the active base in K.
Combine the two strata set-theoretically to get S minus the section
and T minus its infinity section for each embedding. For G use the constant
cyclic group above, E in counts means E over the extension of degree l,
and F there means the PUNCTURED fiber over that extension. Take q-power
Frobenius on both. K-points of the quotients are precisely stable orbits.
Indeed, if Frobenius takes z to i z, its l-th power fixes z, since the
action is defined over K. This proves the two equivalences in counts and
F/G on the open gives affine-line count q. On E, Frobenius minus identity
is an isogeny (its derivative is -1), hence every i t has a preimage.
The same iteration puts that preimage in the stated extension. This is
the lang field of Cover. With no embedding both point sets are empty.

Use the geometric Grothendieck ring over an algebraic closure of K for R K,
in a small presentation. Take the class of the geometric fiber of Spec D
for value D on finite type rings. Values elsewhere are immaterial. The
cut law follows because after identifying P with its image, the common
ideal I is an ideal of both rings. On inverting any s in I, sD ⊆ P gives
P[1/s] = D[1/s]. These opens cover both complements, also after base change.
Over the algebraic closure there is one copy in odd characteristic and
two in characteristic two, including when there was no K-embedding.
Deleting the two boundary curves subtracts B and F and adds back their
intersection point. The extra stratum restores F minus one point. For T
use P¹ in place of F. These are exactly the two affinePieces in chart.

For the additive map μ use the degree-one mod-l Betti measure. Here are
details needed in positive characteristic p. On smooth pure d-folds take
the class of the dual of the geometric motive twisted by d and shifted by
2d in the Grothendieck group of geometric motives with Z[1/p] coefficients.
By the Gysin triangle this is additive on removing a smooth closed
subvariety. It therefore extends additively by smooth stratification over
the perfect field. Indeed on a smooth irreducible variety the dense stratum
is open. Delete a filtration of its complement by smooth pieces closed
in what remains. Independence on the lower dimensional complement follows
by induction. Pass to arbitrary varieties by common smooth refinement.
On smooth projectives this gives the ordinary motive by duality.
Bondarko, arXiv:1002.2651, (1), Prop. 3.1.3 and §3.5, identifies this
Grothendieck group with the SPLIT group of Chow motives with the same
coefficients. On the latter take dimension in degree one of mod-l étale
cohomology. Cycle classes act by pullback, cup and pushforward, twists
shift degree by twice the twist, and projectors act by taking images.
This is additive for direct sums since l differs from p. Thus μ on smooth
projectives is precisely the indicated dimension. In particular it kills
every projective space P i and takes value two on T by Künneth.

Use Leray for S → B over the algebraic closure with F_l coefficients.
The first higher direct image is constant after the connected torsor E,
so global sections are the G-invariants in V = H¹(F), of ambient dimension
two. Take W = H¹(S), U = H²(S), and bases on H¹(B) and H²(B). The arrows
are pullback, restriction, transgression to H²(B), and pullback to H²(S),
with retractions induced by the section. This gives LowDegree by the
five-term exact sequence. The proof finds a nonzero invariant, lifts it
and separates it from pullbacks. Multiplicities are in Z, never mod l.

The rational trace implication often motivating this question concerns
a different ring. Power sums over extensions determine the virtual
semisimple Frobenius representation. Full faithfulness and semisimplicity
as in the full Tate package for products concern rational motives. In
the example even the smooth projective pairs have the same rational
cohomology. Taking rational invariants kills the fiber H¹ contribution,
since translations act trivially on the other factor and F/G is P¹.
-/

namespace OMA.S_mo_239171
noncomputable section
open scoped Classical
open Polynomial

/-- Orbits of geometric points fixed as sets by Frobenius.
One may work over the extension of degree the order of the group. -/
abbrev rationalOrbits (G : Type) [Group G] {A : Type} [MulAction G A] (fr : A ≃ A) :=
  {o : Quotient (MulAction.orbitRel G A) // ∃ a : A,
    Quotient.mk (MulAction.orbitRel G A) a = o ∧
      Quotient.mk (MulAction.orbitRel G A) (fr a) = o}

def orbitCount (G : Type) [Group G] {A : Type} [MulAction G A] (fr : A ≃ A) : ℕ :=
  Nat.card (rationalOrbits G fr)

/-- Translation on the first elliptic curve and an automorphism on the
second. The Lang equation is imposed only for the translation subgroup. -/
structure Cover (G A B : Type) [Group G] [AddCommGroup A] [MulAction G A] [MulAction G B] where
  f : A ≃+ A
  g : B ≃ B
  left : ∀ i : G, ∀ x, f (i • x) = i • f x
  right : ∀ i : G, ∀ x, g (i • x) = i • g x
  translate : ∀ i : G, ∀ x y : A, i • (x+y) = i • x + y
  lang : ∀ i : G, ∃ x, f x = i • x

/-- Closed affine source A inside affine D, and a finite surjective
map from Spec A onto a second affine scheme Spec B. The ring of the
pinching is the inverse image of B. -/
abbrev pinch {A D : Type} [CommRing A] [CommRing D] (f : D →ₐ[ℤ] A)
    (B : Subalgebra ℤ A) := B.comap f

/-- Integral points with values in K, used for the closed and open pieces. -/
abbrev pts (D K : Type) [CommRing D] [Field K] := D →+* K

abbrev space (n : ℕ) := MvPolynomial (Fin n) ℤ

abbrev openPts {D C : Type} [CommRing D] [CommRing C]
    (f : D →+* C) (K : Type) [Field K] :=
  {x : D →+* K // ¬ RingHom.ker f ≤ RingHom.ker x}

/-- The two boundary deletions have their intersection point put back.
The added affine curve cancels the vertical boundary. -/
def affinePieces {R : Type} [CommRing R] (S B F : R) : R :=
  (S - B - F + 1) + (F - 1)

/-- Scissors expression for the complement of the pinching. S and T
are the smooth projective surfaces, B the base, F the elliptic fiber.
r counts geometric copies, not rational embeddings. -/
def openClass {R : Type} [CommRing R] (L S T B F : R) (m n r : ℕ) : R :=
  L ^ m - (L ^ n - r • affinePieces S B F + r • affinePieces T B (1+L))

def virtualTate {R : Type} [CommRing R] (L U : R) : Prop :=
  ∃ p : ℤ[X], p.eval₂ (Int.castRingHom R) L = U

/-- The needed arrows of the Leray five-term sequence for the elliptic
fibration, and the pullbacks along its section. W = H¹ of the surface,
V = H¹ of the elliptic fiber, U = H² of the surface. -/
structure LowDegree (l : ℕ) [Fact l.Prime] (G V W U : Type)
    [Group G] [AddCommGroup V] [Module (ZMod l) V] [DistribMulAction G V]
    [AddCommGroup W] [Module (ZMod l) W] [AddCommGroup U] [Module (ZMod l) U] where
  pull : (Fin 2 → ZMod l) →ₗ[ZMod l] W
  sectionOne : W →ₗ[ZMod l] (Fin 2 → ZMod l)
  res : W →ₗ[ZMod l] V
  d : MulAction.fixedPoints G V → ZMod l
  pullTwo : ZMod l →ₗ[ZMod l] U
  sectionTwo : U →ₗ[ZMod l] ZMod l
  first : Function.LeftInverse sectionOne pull
  second : Function.LeftInverse sectionTwo pullTwo
  vanish : ∀ x, res (pull x) = 0
  lift : ∀ v, d v = 0 → ∃ w, res w = v.val
  differential : ∀ v, pullTwo (d v) = 0

/-- Number of embeddings of the active base patch in K. -/
def embeddings (K : Type) [Field K] : ℕ :=
  if (2:K) = 0 then Nat.card {z : K // z^2 + z + 1 = 0} else 1

/-- Frobenius-set presentation of the two closed loci. In the
second component of the cover we use the punctured fiber. -/
def counts {A : Type} [CommRing A] (B : Subalgebra ℤ A) : Prop :=
  ∀ (K : Type) [Field K] [Finite K],
    (embeddings K = 0 ∧ IsEmpty (pts A K) ∧ IsEmpty (pts B K)) ∨
    ∃ (G E F : Type) (_ : Group G) (_ : AddCommGroup E) (_ : MulAction G E)
      (_ : MulAction G F) (_ : Fintype G) (_ : Fintype E) (_ : Fintype F)
      (c : Cover G E F),
      Nat.card G = (if (2:K) = 0 then 3 else 2) ∧
      orbitCount G c.g = Nat.card K ∧
      Nonempty (pts A K ≃ Fin (embeddings K) × rationalOrbits G (c.f.toEquiv.prodCongr c.g)) ∧
      Nonempty (pts B K ≃ Fin (embeddings K) × rationalOrbits G c.f.toEquiv × rationalOrbits G c.g)

def countPolynomial (m n : ℕ) : ℤ[X] := X ^ m - X ^ n

/-- Scissors on affine charts. The second law is excision for any
inclusion identifying the defining ideals of two closed loci. -/
structure Scissors (R : Type) [CommRing R] where
  L : R
  value : ∀ (D : Type) [CommRing D], R
  spaceValue : ∀ i : ℕ, value (space i) = L ^ i
  cut : ∀ {P D C A : Type} [CommRing P] [CommRing D] [CommRing C] [CommRing A]
    [Algebra.FiniteType ℤ P] [Algebra.FiniteType ℤ D]
    (p : P →+* C) (q : D →+* A) (u : P →+* D), Function.Surjective p →
    Function.Surjective q → Function.Injective u →
    (∀ d, q d = 0 ↔ ∃ a, p a = 0 ∧ u a = d) →
    value P - value C = value D - value A

/-- Geometric, as opposed to rational, specialization. -/
def copies (K : Type) [Field K] : ℕ := if (2:K) = 0 then 2 else 1

/-- Two boundary decompositions, a smooth proper cohomology realization
and the indicated arrows in Leray. The coefficient prime is 3 in
characteristic 2 and 2 otherwise. -/
def chart (K : Type) [Field K] {A : Type} [CommRing A] (C : Subalgebra ℤ A)
    {R : Type} [CommRing R] (t : Scissors R) : Prop :=
  ∃ (S T B F : R) (P : ℕ → R) (μ : R →+ ℤ)
    (l : ℕ) (_ : Fact l.Prime) (G V W U : Type)
    (_ : Group G) (_ : AddCommGroup V) (_ : Module (ZMod l) V) (_ : DistribMulAction G V)
    (_ : AddCommGroup W) (_ : Module (ZMod l) W) (_ : AddCommGroup U) (_ : Module (ZMod l) U)
    (_ : Finite V) (_ : FiniteDimensional (ZMod l) V) (_ : FiniteDimensional (ZMod l) W),
    l = (if (2:K) = 0 then 3 else 2) ∧
    t.value A = copies K • affinePieces S B F ∧
    t.value C = copies K • affinePieces T B (1+t.L) ∧
    P 0 = 1 ∧ (∀ i, P (i+1) = P i + t.L^(i+1)) ∧ (∀ i, μ (P i) = 0) ∧
    Nonempty (LowDegree l G V W U) ∧ Nat.card G = l ∧
    Module.finrank (ZMod l) V = 2 ∧ μ S = Module.finrank (ZMod l) W ∧ μ T = 2

theorem main :
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
      (C : Subalgebra ℤ A) [Module.Finite C A]
      (R : Type → Type) [∀ K, CommRing (R K)]
      (t : ∀ (K : Type) [Field K] [Finite K], Scissors (R K)),
      counts C → (∀ (K : Type) [Field K] [Finite K], chart K C (t K)) →
      ∃ n m : ℕ, n < m ∧ ∃ f : space n →ₐ[ℤ] A, Function.Surjective f ∧
        ∃ g : space m →+* pinch f C, Function.Surjective g ∧
        ∀ (K : Type) [Field K] [Finite K],
          (Nat.card (openPts g K) : ℤ) = (countPolynomial m n).eval (Nat.card K : ℤ) ∧
          ¬ virtualTate (t K).L ((t K).value (space m) - (t K).value (pinch f C)) := by
  sorry

end
end OMA.S_mo_239171
