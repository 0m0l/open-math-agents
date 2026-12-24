import Mathlib

/-!
# Norm of sections on a T-invariant subspace of a homogenous space over Q_p: the degenerate case forced by "free action on a projective variety"
Source: https://mathoverflow.net/questions/433094

Question (quoted): "But is it true that
$$ \lvert f \rvert_m= \sup_{\lambda \in X^*(T)} \vert f_\lambda \rvert_m $$
holds?"

Proved here: Let k be an infinite field, ι a finite index type, and S a type with an
action of the torus points (ι → kˣ). Suppose S carries homogeneous coordinates
v : S → (D → k), nonzero and determining the point up to a nonzero scalar, such that
(a) for every torus element a, the pairs of coordinate vectors of (x, a • x) are exactly
the common zeros of some set of polynomials (`graphEquations`), and (b) for every point x
and every coordinate direction j, the orbit t ↦ axis j t • x is represented, for all but
finitely many t, by a fixed tuple of polynomials in t (`orbitTuples`). Then (1) if S is
nonempty, some point of S is fixed by every torus element; (2) if moreover every
stabilizer is trivial, then S nonempty forces ι to be empty; and in that case (or when A
has at most one element), for any additive monoid A, any family of "evaluations"
ev y : A → L y into normed types, any f in A and any finitely supported family
g : (ι →₀ ℤ) →₀ A with sum f, the real number ⨆ y, ‖ev y f‖ equals
⨆ χ, ⨆ y, ‖ev y (g χ)‖ (Lean's `iSup` on ℝ, which is 0 for an unbounded or empty family).

Relation to the question: This does NOT answer the substantive question. It only treats
the loophole in the literal hypotheses: a split torus acting on a nonempty projective
variety has a fixed point (an abstracted Borel/torus fixed-point theorem, part (1)), so a
free G-action on all of X forces T to have rank zero, there is only the zero weight, and
the equality holds trivially. The title ("homogenous space") suggests the intended setting
is a homogeneous space such as G/P, where the action is not free, and that case is not
touched. Part (2)'s norm statement is trivial once ι is empty.

Not settled here: whether the affinoid sup norm |f|_m equals the supremum of the norms of
the T-weight components of f for an actual T-action with nontrivial weights (e.g. on a
projective homogeneous space, or for actions free only on an open subset or on U).

Modelling choices:
- Points of X are modelled by an abstract type S of geometric points over an infinite
  field k (intended: an algebraic closure of Q_p); T(k) is modelled as ι → kˣ, with
  character lattice ι →₀ ℤ.
- `represents`, `graphEquations` and `orbitTuples` are home-made stand-ins for a projective
  embedding: closedness of the graph of each translation in a product of projective
  spaces, and rationality of orbit maps from the punctured line. That these hold for a
  projective variety with an algebraic torus action is argued only in prose, not
  formalized.
- Freeness is modelled as trivial stabilizers of the torus points on S (the restriction
  of a free G-action to T).
- O_X(U), U_m and the sup norm |·|_m are replaced by an arbitrary additive monoid A, an
  arbitrary index type Y with normed targets L y, arbitrary maps ev, and `sectionNorm`
  = ⨆ y, ‖ev y f‖; the weight decomposition is replaced by any finitely supported family
  g over ι →₀ ℤ summing to f. Nothing links A, ev or g to S or to the torus action
  beyond the shared index ι.

Credit: @mjkang-estrella
-/

open Filter
noncomputable section
namespace OMA.S_mo_433094

variable {k : Type*} [Field k] {ι D S : Type*}

def represents (v : S → D → k) (x : S) (p : D → k) : Prop :=
  ∃ b : k, b ≠ 0 ∧ p = b • v x

def graphEquations [MulAction (ι → kˣ) S] (v : S → D → k) : Prop :=
  ∀ a : ι → kˣ, ∃ equations : Set (MvPolynomial (D ⊕ D) k),
    ∀ p q : D → k, p ≠ 0 → q ≠ 0 →
      ((∃ x, represents v x p ∧ represents v (a • x) q) ↔
        ∀ f ∈ equations, MvPolynomial.eval (Sum.elim p q) f = 0)

def axis [DecidableEq ι] (j : ι) (t : kˣ) : ι → kˣ :=
  fun i => if j = i then t else 1

def atParam (P : D → Polynomial k) (s : k) : D → k :=
  fun i => (P i).eval s

def orbitTuples [DecidableEq ι] [MulAction (ι → kˣ) S] (v : S → D → k) : Prop :=
  ∀ (x : S) (j : ι), ∃ P : D → Polynomial k, ∀ᶠ t : kˣ in cofinite,
    represents v (axis j t • x) (atParam P (t : k))

def sectionNorm {A Y : Type*} {L : Y → Type*} [∀ y, Norm (L y)]
    (ev : ∀ y, A → L y) (f : A) : ℝ :=
  ⨆ y, ‖ev y f‖

theorem main : ∀ [Infinite k] [Fintype ι] [DecidableEq ι] [MulAction (ι → kˣ) S]
    (v : S → D → k) (hv : ∀ x, v x ≠ 0)
    (hinj : ∀ x y p, represents v x p → represents v y p → x = y)
    (hg : graphEquations (ι := ι) v) (ho : orbitTuples (ι := ι) v)
    {A Y : Type*} [AddCommMonoid A] {L : Y → Type*} [∀ y, Norm (L y)]
    (ev : ∀ y, A → L y),
    (Nonempty S → ∃ x : S, ∀ a : ι → kˣ, a • x = x) ∧
    ((∀ (a : ι → kˣ) (x : S), a • x = x → a = 1) →
      (Nonempty S → IsEmpty ι) ∧
      (Nonempty S ∨ Subsingleton A → ∀ (f : A) (g : (ι →₀ ℤ) →₀ A), f = g.sum (fun _ z => z) →
        sectionNorm ev f = ⨆ χ, sectionNorm ev (g χ))) := by
  sorry

end OMA.S_mo_433094
