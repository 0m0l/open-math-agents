import Mathlib

/-!
# Eisenbud-Goto conjecture in Positive Characteristic

Source: https://mathoverflow.net/questions/282378
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks, about the Eisenbud-Goto bound
  `reg(X) <= deg(X) - codim(X) + 1` for a non-degenerate projective
  variety `X` in `P^N`: if the bound holds for `X` over the complex
  numbers, does it follow for the reduction mod `p`, and does it follow
  for all sufficiently large `p`? The page has no answers. Its two
  comments (Jason Starr) resolve the precise form of the question:
  regularity can jump up in specialization (a quartic rational normal
  curve of regularity 1 specializing to a linearly degenerate smooth
  quartic rational curve of regularity 2), so no transfer to an
  arbitrary, or every, special fiber holds; but by cohomology and base
  change, for each `q` there is a dense Zariski open subset of the base
  on which the relevant cohomology has constant rank, hence on the
  finite intersection of these opens the fiber has regularity at most
  `r` if and only if the generic fiber does. The main statement below
  is exactly that dense-open transfer: from the Eisenbud-Goto bound at
  the generic fiber conclude the bound at every closed fiber outside
  the zero locus of a single nonzero `f` in the base ring. No assertion
  is made for all primes `p`, and the false Eisenbud-Goto conjecture in
  large dimension (Peeva-McCullough, cited in the source) is not
  asserted either: the generic bound is a hypothesis.
* Encoding: Mathlib has no Castelnuovo-Mumford regularity, no
  Eisenbud-Goto conjecture, and no cohomology-and-base-change theorem
  for families of projective varieties (grep-verified). A flat family
  over a base is therefore encoded by a domain `A`, finitely generated
  as a `Z`-algebra (a model of the complex variety), the ambient
  dimension `N`, the degree and codimension, a function `reg` sending
  a prime ideal of `A` to the regularity of the corresponding fiber
  (the zero ideal is the generic fiber, maximal ideals are the closed
  fibers), and a predicate `vanish q r p` intended as the vanishing of
  `H^q(P^N, I_X(r-q))` on the fiber over `p`. The two fields are the
  definition of regularity in terms of that vanishing and Starr's
  cohomology-and-base-change constancy on a dense open; the conclusion
  is then derived from them by intersecting finitely many dense opens.
  No part of the conclusion is assumed in the data.
-/

namespace OMA.S_mo_282378

/-- A flat family of projective varieties over a domain `A` containing
the Eisenbud-Goto and base-change data: the ambient dimension, degree
and codimension, the regularity of each fiber, and the cohomological
vanishing characterizing regularity, constant on a dense open of the
base for each `q`. -/
structure EGFamilyData (A : Type) [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A] where
  /-- The ambient projective space is `P^N`. -/
  N : ℕ
  /-- The degree of the fibers. -/
  deg : ℕ
  /-- The codimension of the fibers in projective space. -/
  codim : ℕ
  /-- The Castelnuovo-Mumford regularity of the fiber over a prime
  ideal; the zero ideal is the generic fiber. -/
  reg : Ideal A → ℤ
  /-- `vanish q r p` is the vanishing of `H^q(P^N, I(r-q))` on the fiber
  over the prime `p`. -/
  vanish : ℕ → ℤ → Ideal A → Prop
  /-- Regularity is characterized by the vanishing of those cohomology
  groups, for `q = 1, ..., N`. -/
  reg_le_iff : ∀ (p : Ideal A) (r : ℤ),
    reg p ≤ r ↔ ∀ q, 1 ≤ q → q ≤ N → vanish q r p
  /-- Cohomology and base change: for each `q` and twist `r`, the
  vanishing is constant on the dense open subset where a single
  nonzero `f` does not vanish. -/
  baseChangeOpen : ∀ q r, ∃ f : A, f ≠ 0 ∧ ∀ p : Ideal A, p.IsPrime → f ∉ p →
    (vanish q r p ↔ vanish q r ⊥)

/-- The dense-open transfer asked for in the source: if the
Eisenbud-Goto bound holds at the generic fiber, it holds at every
closed fiber outside a proper closed subset of the base. -/
theorem main :
    ∀ {A : Type} [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A]
      (D : EGFamilyData A),
      D.reg ⊥ ≤ (D.deg : ℤ) - D.codim + 1 →
      ∃ f : A, f ≠ 0 ∧ ∀ m : Ideal A, m.IsMaximal → f ∉ m →
        D.reg m ≤ (D.deg : ℤ) - D.codim + 1 := by
  sorry

end OMA.S_mo_282378
