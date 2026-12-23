import Mathlib

namespace OMA.S_mo_360355

open Set

abbrev Coordinates (n : ℕ) := Fin (n + 1) → ℂ

abbrev ProjectiveSpace (n : ℕ) := Projectivization ℂ (Coordinates n)

/-- The complex topology obtained by quotienting the nonzero coordinate vectors by scaling. -/
noncomputable instance (n : ℕ) : TopologicalSpace (ProjectiveSpace n) :=
  TopologicalSpace.coinduced
    (Projectivization.mk' ℂ : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n)
    inferInstance

abbrev CoordinatePolynomial (n : ℕ) := MvPolynomial (Fin (n + 1)) ℂ

def IsProjectiveAlgebraic {n : ℕ} (X : Set (ProjectiveSpace n)) : Prop :=
  ∃ S : Set (CoordinatePolynomial n),
    (∀ p ∈ S, ∃ k : ℕ, p.IsHomogeneous k) ∧
    ∀ (v : Coordinates n) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ X ↔ ∀ p ∈ S, MvPolynomial.eval v p = 0

def IsIrreducibleAlgebraic {n : ℕ} (X : Set (ProjectiveSpace n)) : Prop :=
  IsProjectiveAlgebraic X ∧ X.Nonempty ∧
    ∀ A B : Set (ProjectiveSpace n),
      IsProjectiveAlgebraic A → IsProjectiveAlgebraic B →
      X ⊆ A ∪ B → X ⊆ A ∨ X ⊆ B

noncomputable def algebraicDimension {n : ℕ} (X : Set (ProjectiveSpace n)) : WithBot ℕ∞ :=
  Order.krullDim {Y : Set (ProjectiveSpace n) // Y ⊆ X ∧ IsIrreducibleAlgebraic Y}

def IsEndomorphismOfDegree {n : ℕ} (f : ProjectiveSpace n → ProjectiveSpace n) (d : ℕ) : Prop :=
  ∃ F : Fin (n + 1) → CoordinatePolynomial n,
    (∀ i, (F i).IsHomogeneous d) ∧
    ∀ (v : Coordinates n) (hv : v ≠ 0),
      ∃ hw : (fun i => MvPolynomial.eval v (F i)) ≠ 0,
        f (Projectivization.mk ℂ v hv) =
          Projectivization.mk ℂ (fun i => MvPolynomial.eval v (F i)) hw

def CoveringDeletions {n : ℕ} {X : Set (ProjectiveSpace n)} (g : X → X) :
    Set (Set (ProjectiveSpace n)) :=
  {V | V ⊆ X ∧ IsProjectiveAlgebraic V ∧
    IsCoveringMap ((Subtype.val ⁻¹' V)ᶜ.restrictPreimage g)}

/--
Curiosity, Critical points of polarized endomorphisms of algebraic varieties.
https://mathoverflow.net/questions/360355

Part 1 asks whether the least algebraic set of target values whose removal makes
the restriction to an invariant irreducible algebraic set a covering has
codimension one in that set. The corresponding preimage is removed from the
source.

The opening sentence specifies a holomorphic endomorphism of degree at least
two. We require `1 ≤ n` because the unique self-map of the projective point
has reduced coordinate presentation `[1]`, of degree zero. We use the common
homogeneous coordinate degree, as in the motivation's
coordinate power map, and require the coordinate polynomials to have no common
projective zero. In part 1, the covering on the two complements uses their
complex subspace topologies. The equality of images makes this restriction
surjective. The phrase minimum with respect to inclusion is expressed by
`IsLeast`, with the set denoted by V taken as given. Codimension one means
that the Krull dimension of V is one less than that of X, as measured by
chains of irreducible algebraic subsets. The empty set has
dimension minus infinity. Part 1 allows an empty least deletion, and the
edit acknowledges the invariant elliptic curve from Kaufmann's comment.
https://mathoverflow.net/questions/360355#comment908327_360355

Not stated here: Part 2 asks for a covering after deleting a set of codimension
at least two, and part 3 asks for an everywhere local biholomorphism. These
are separate existence questions.

Controls: Checked two distinct roots with nonzero derivative for five nonzero
sample values of the square map on the projective line. The origin in each
of its two standard charts has zero derivative, giving the two expected
branch values. Kaufmann's invariant elliptic curve gives an empty least
deletion. For the singular Kummer surface, enumerated multiplication-by-three
fibers on torsion coordinates modulo sign. All sixteen singular fibers had
41 points, compared with 81 in the sampled regular fiber, as predicted by
the 81 preimages on the abelian surface and the involution on the fibers.
See https://arxiv.org/abs/1307.5718 and https://arxiv.org/abs/1010.2715
for the Kummer construction and extension of polarized maps to projective space.
-/
theorem main :
    ∀ {n d : ℕ}, 1 ≤ n → 2 ≤ d → ∀ (f : ProjectiveSpace n → ProjectiveSpace n),
      IsEndomorphismOfDegree f d → ∀ (X : Set (ProjectiveSpace n)),
      IsIrreducibleAlgebraic X → ∀ (hinv : f '' X = X) (V : Set (ProjectiveSpace n)),
      IsLeast
        (CoveringDeletions
          (fun x : X => ⟨f x, by simpa only [hinv] using mem_image_of_mem f x.property⟩)) V →
      algebraicDimension V + 1 = algebraicDimension X := by
  sorry

end OMA.S_mo_360355
