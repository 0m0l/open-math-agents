import Mathlib

/-!
# Cameron–Praeger conjecture on block-transitive 6-designs

Source: https://arxiv.org/abs/0904.3239 (Conjecture 1, in Section 3.2; definitions in Section 2)

M. Huber, On the Cameron–Praeger Conjecture (J. Combin. Theory Ser. A 117 (2010)), restates the
conjecture of P. J. Cameron and C. E. Praeger (1993, Conj. 1.2 of Block-transitive t-designs II:
large t, the paper Huber cites for it) with these definitions. For positive integers t ≤ k ≤ v
and λ, a t-(v, k, λ) design is a finite incidence structure D = (X, B, I), where X is a set of v
points and B a set of blocks, such that each block is incident with k points and each t-subset
of X is incident with λ blocks.
Automorphisms of D are pairs of permutations of X and of B which preserve incidence; a group
G ≤ Aut(D) is block-transitive if it acts transitively on the blocks, and D is called
block-transitive if it has a block-transitive group of automorphisms. A Steiner t-design (λ = 1)
with t < k < v is called non-trivial.

  Conjecture 1 (Cameron and Praeger 1993). There are no non-trivial block-transitive 6-designs.

The problem page states it precisely: let v, k, λ be positive integers with 6 < k < v, and let X
be a set of v points. Let B be a nonempty proper subset of the set of all k-element subsets of X;
its members are the blocks. Suppose every six-element subset of X is contained in exactly λ
blocks. Then the group of permutations of X that preserve B is not transitive on the blocks;
equivalently, there are blocks B₁, B₂ ∈ B such that no permutation preserving B maps B₁ onto B₂.

Conventions:
- The points are X = Fin v: any set of v points can be relabelled to Fin v, and every notion
  below is invariant under relabelling. v, k, λ are natural numbers, with 0 < λ and 6 < k < v as
  hypotheses (so v ≥ 8; 0 < λ in fact already follows from the other hypotheses, as a block
  contains a 6-subset).
- Designs are simple, as on the problem page and in the recent work on the conjecture (for example
  arXiv:2612.19881): the block set B is a Finset of k-subsets, so no block is repeated. Nothing is
  lost: if a design with repeated blocks has a block-transitive group, every block occurs equally
  often, and the distinct blocks form a simple block-transitive 6-design (a multiple of the
  complete design being trivial).
- Non-trivial means 6 < k < v and B is a nonempty proper subset of the k-subsets:
  B ≠ Finset.powersetCard k Finset.univ (the complete design, which every permutation preserves,
  so it is block-transitive) and B.Nonempty (on an empty block set transitivity would be vacuous).
  The source defines non-triviality only for Steiner designs (t < k < v); for λ = 1 the two extra
  conditions hold automatically, and for general λ this is the problem page's convention. A
  nonempty, non-complete simple 6-design has k ≤ v - 7 automatically (if v - k ≤ 6, every
  (v - k)-set is the complement of the same number of blocks, so B is empty or complete), so this
  agrees with the range 7 ≤ k ≤ v - 7 used in the recent work.
- An automorphism is a permutation σ : Equiv.Perm (Fin v) of the points with
  B.image (Finset.image σ) = B. For simple designs these are exactly the source's automorphisms
  (the permutation of the blocks is the induced one). The design is block-transitive when every
  block is carried onto every other block by such a σ, i.e. the full automorphism group is
  transitive on B; this is equivalent to the existence of some block-transitive group G ≤ Aut(D).
- Polarity: the conjecture asserts non-existence, so main states that no such design is
  block-transitive.

Credit: @cenyejinxi
-/

namespace OMA.S_cameron_praeger_block_transitive_six_designs

/-- `B` is a simple `t`-`(v, k, λ)` design on the points `X` (with `v` the number of points):
every block is a `k`-subset of `X`, and every `t`-subset of `X` lies in exactly `lam` blocks. -/
def IsDesign {X : Type*} [DecidableEq X] (t k lam : ℕ) (B : Finset (Finset X)) : Prop :=
  (∀ b ∈ B, b.card = k) ∧ ∀ S : Finset X, S.card = t → (B.filter fun b => S ⊆ b).card = lam

/-- The permutation `σ` of the points is an automorphism of the block set `B`: it maps `B`
onto `B`. -/
def IsAutomorphism {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (B : Finset (Finset X)) :
    Prop :=
  B.image (fun b => b.image σ) = B

/-- The group of permutations of the points that preserve `B` is transitive on the blocks:
every block is mapped onto every other block by some permutation preserving `B`. -/
def IsBlockTransitive {X : Type*} [DecidableEq X] (B : Finset (Finset X)) : Prop :=
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ σ : Equiv.Perm X, IsAutomorphism σ B ∧ b₁.image σ = b₂

/-- The Cameron–Praeger conjecture: there is no non-trivial block-transitive 6-design. -/
theorem main :
    ∀ (v k lam : ℕ) (B : Finset (Finset (Fin v))),
      0 < lam → 6 < k → k < v → IsDesign 6 k lam B → B.Nonempty →
        B ≠ Finset.powersetCard k Finset.univ → ¬ IsBlockTransitive B := by
  sorry

end OMA.S_cameron_praeger_block_transitive_six_designs
