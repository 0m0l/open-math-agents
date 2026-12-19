import Mathlib

/-!
# Conics and Hermitian curves over $\mathbb{F}_{q^2}$ (final question: is the intersection size constant on each orbit)

Source: https://mathoverflow.net/questions/500876
Credit: @isaiahadams7

The post asks:
'Let $\mathcal{H} \subset \mathbb{P}^2(\mathbb{F}_{q^2})$ be the Hermitian curve, defined (up to projective
equivalence) by $$ X^{q+1} + Y^{q+1} + Z^{q+1} = 0. $$ Its automorphism group is $\mathrm{PGU}(3,q)$, a subgroup of
$\mathrm{PGL}(3,q^2)$. Nondegenerate conics in $\mathbb{P}^2(\mathbb{F}_{q^2})$ correspond to nonsingular quadratic
forms, and $\mathrm{PGL}(3,q^2)$ acts transitively on them. However, under the smaller group $\mathrm{PGU}(3,q)$, they
split into several orbits. Is it possible to classify these $\mathrm{PGU}(3,q)$-orbits and relate each orbit to the
number of $\mathbb{F}_{q^2}$-rational intersection points with $\mathcal{H}$? In particular: Do certain orbits force
the intersection size $|\mathcal{C} \cap \mathcal{H}|$ to be a fixed value, such as $q+1$? Has this relative orbit
problem—i.e., orbit decomposition under a subgroup and its geometric consequences—been systematically studied in the
literature? I am especially interested in whether the intersection size is constant on each
$\mathrm{PGU}(3,q)$-orbit of conics.'

`main` states: over any finite field `K` with `q ^ 2` elements, if two nondegenerate conics lie in the same
`PGU(3,q)`-orbit, then they have the same number of `K`-rational intersection points with the Hermitian curve.
NOT covered: the classification of the orbits, whether some orbit has intersection size `q + 1`, and the literature
request.

Reading choices:
* The field `F_{q^2}` is any finite field `K : Type` with `Fintype.card K = q ^ 2` (all such fields are isomorphic;
  `q` is then automatically a prime power).
* The projective plane is Mathlib's `Projectivization K (Fin 3 → K)`; its points are exactly the `K`-rational points.
* A conic is given by a quadratic form `Q : QuadraticForm K (Fin 3 → K)`, as in the post; its point set is the set of
  projective points on which `Q` vanishes. Nondegenerate (nonsingular) is Mathlib's `QuadraticMap.Nondegenerate`,
  the characteristic-free notion (trivial radical and polar radical of rank at most 1), which also covers even `q`.
* Vanishing of a homogeneous form at a projective point is tested on Mathlib's chosen representative `P.rep`; this
  does not depend on the representative because both forms are homogeneous.
* `GU(3,q)` is the group of 3 by 3 matrices `g` over `K` preserving the Hermitian form
  `h(v, w) = ∑ i, v i * w i ^ q` whose associated curve is the one in the post, that is `gᵀ * g^(q) = 1` where
  `g^(q)` raises each entry to the power `q`. `PGU(3,q)` is its image in `PGL(3,q^2)`, so two conics `Q`, `Q'`
  are in the same `PGU(3,q)`-orbit when some unitary `g` carries the conic of `Q` onto the conic of `Q'` as forms up
  to a nonzero scalar: `Q' (g v) = c * Q v` for all `v`.
* The intersection size is `Set.ncard` of the intersection of the two point sets (a finite set).
* The answer is read as yes: `main` is the claim that the intersection size is constant on each orbit.

Disclosure: no answers or comments on the page as of the dump. The claim is immediate from the fact that
`PGU(3,q)` preserves the Hermitian curve.
-/

open Matrix

namespace OMA.S_mo_500876

/-- The Hermitian curve `X^(q+1) + Y^(q+1) + Z^(q+1) = 0` as a set of points of the projective plane over `K`. -/
def hermitianCurve (q : ℕ) (K : Type*) [Field K] : Set (Projectivization K (Fin 3 → K)) :=
  {P | ∑ i, P.rep i ^ (q + 1) = 0}

/-- The point set of the conic `Q = 0` in the projective plane over `K`. -/
def conicPoints {K : Type*} [Field K] (Q : QuadraticForm K (Fin 3 → K)) :
    Set (Projectivization K (Fin 3 → K)) :=
  {P | Q P.rep = 0}

/-- `g` is unitary: it preserves the Hermitian form `h(v, w) = ∑ i, v i * w i ^ q`, that is, the transpose of `g`
times the entrywise `q`-th power of `g` is the identity. -/
def IsUnitary {K : Type*} [Field K] (q : ℕ) (g : Matrix (Fin 3) (Fin 3) K) : Prop :=
  gᵀ * g.map (· ^ q) = 1

/-- The conics of `Q` and `Q'` are in the same `PGU(3,q)`-orbit: some unitary `g` satisfies `Q' (g v) = c * Q v`
for a nonzero scalar `c` and all `v`, so that `g` maps the conic `Q = 0` onto the conic `Q' = 0`. -/
def SameOrbit {K : Type*} [Field K] (q : ℕ) (Q Q' : QuadraticForm K (Fin 3 → K)) : Prop :=
  ∃ g : Matrix (Fin 3) (Fin 3) K, IsUnitary q g ∧ ∃ c : K, c ≠ 0 ∧ ∀ v : Fin 3 → K, Q' (g *ᵥ v) = c * Q v

/-- Over a field `K` with `q ^ 2` elements, two nondegenerate conics in the same `PGU(3,q)`-orbit meet the Hermitian
curve in the same number of `K`-rational points. -/
theorem main : ∀ (q : ℕ) (K : Type) [Field K] [Fintype K], Fintype.card K = q ^ 2 →
    ∀ Q Q' : QuadraticForm K (Fin 3 → K), Q.Nondegenerate → Q'.Nondegenerate →
    SameOrbit q Q Q' →
    (conicPoints Q ∩ hermitianCurve q K).ncard = (conicPoints Q' ∩ hermitianCurve q K).ncard := by
  sorry

end OMA.S_mo_500876
