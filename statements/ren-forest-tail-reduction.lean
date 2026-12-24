import Mathlib

/-!
# Ren’s tail-reduction conjecture for forest Stanley–Wilf limits

Source: https://arxiv.org/pdf/2310.02499#page=13 (Conjecture 4.6 in Section 4.1 of M. Ren,
Stanley-Wilf limits for patterns in rooted labeled forests, arXiv:2310.02499v1)

Definitions of the source (Sections 2 and 3). A rooted labeled forest on [n] = {1, ..., n} is an
unordered (non-planar) forest on n vertices, each vertex carrying a different label in [n], in which
every connected component has a distinguished root; it may be empty. A pattern is a permutation
π = π(1)⋯π(k) of [k]. An instance of π in a forest F is a sequence of vertices v_1, ..., v_k such
that v_i is an ancestor of v_(i+1) for all 1 ≤ i < k and the labels of v_1, ..., v_k are in the same
relative order as π (Definition 2.2). F avoids a set S of patterns if it contains an instance of no
π in S (Definition 2.3). f_n(S) is the number of rooted forests on [n] avoiding S, and
L_S = lim_(n → ∞) f_n(S)^(1/n) / n is the forest Stanley-Wilf limit of S (Section 3.2). A set S of
patterns is covered if it contains two patterns π = π(1)⋯π(k) and σ = σ(1)⋯σ(ℓ) with π(1) = 1 and
σ(1) = ℓ (Definition 3.1). The source proves that L_S exists when S is not covered (Theorem 1.2)
and for a few covered sets (Propositions 3.9 and 3.14); for covered S in general the existence of
L_S is open (Conjecture 1.1).

Conjecture 4.6. Define the reduction π̂ of a pattern π = π(1)⋯π(k) to be the pattern of length
k - 1 in the same relative order as π(2)⋯π(k). Let S = {π_1, ..., π_m} be a covered set of
patterns, and let S_i = S \ {π_i} ∪ {π̂_i}. Then L_S = max_(1 ≤ i ≤ m) L_(S_i).

Conventions:
- A rooted forest on [n] is encoded by its parent map p : Fin n → Option (Fin n), where none marks
  a root, with no cycles: from every vertex, passing repeatedly to the parent reaches a root
  (IsRootedForest). These maps are in bijection with the unordered rooted labeled forests on [n]
  (there are (n + 1)^(n - 1) of them, by Cayley). Vertex i of Fin n carries the label i + 1, so the
  order of Fin n is the order of the labels.
- u is an ancestor of v (IsAncestor) when u is the parent of the parent of ... of v, at least one
  step: Relation.TransGen of the relation a is the parent of b. An instance of a pattern is a map v
  from its positions to vertices such that each earlier vertex is an ancestor of each later one
  (equivalent to the source condition on consecutive vertices, by transitivity) and v i < v j holds
  exactly when the i-th entry of the pattern is less than the j-th (ContainsPattern). The vertices
  of an instance have distinct labels, so taking ancestors strict loses nothing.
- A pattern is a list of natural numbers. A pattern of S must be a permutation of [1, ..., k] with
  k ≥ 1 (IsPattern, using List.range' 1 k = [1, ..., k]). Covered reads π(1) = 1 as π.head? = some 1
  and σ(1) = ℓ as σ.head? = some σ.length (IsCovered). The pattern 1 is not excluded (the source
  ignores it since only the empty forest avoids it; for such S both sides of the conjecture are 0).
- ContainsPattern depends only on the relative order of the entries of the list, so the reduction π̂
  is represented by the tail π(2)⋯π(k) itself, which is contained in exactly the same forests as its
  standardization; S_i is insert π_i.tail (S.erase π_i) (reductionSet). A list of length 0 (the
  reduction of the pattern 1) is contained in every forest.
- f_n(S) (forestCount) is the cardinality, Nat.card, of the finite set of parent maps on Fin n that
  are rooted forests avoiding every pattern of S; n ranges over ℕ, including n = 0 (the empty forest),
  which plays no role in a limit. The sequence f_n(S)^(1/n) / n (growthSeq) is computed in ℝ with
  rpow on a nonnegative base, so it is the usual n-th root for n ≥ 1, and the limit is along
  Filter.atTop on ℕ.
- The source writes L_S for a limit that is not known to exist when S is covered. The equation
  L_S = max_i L_(S_i) is stated as: the limit L_S exists, every L_(S_i) exists and is at most L_S,
  and some L_(S_i) equals L_S. No limit value is used without its existence being part of the claim.

Credit: @cenyejinxi
-/

namespace OMA.S_ren_forest_tail_reduction

open Filter Topology

/-- The parent map `p` (with `none` for a root) has no cycles: from every vertex, passing
repeatedly to the parent reaches `none`. Such maps are exactly the rooted forests on `Fin n`. -/
def IsRootedForest {n : ℕ} (p : Fin n → Option (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ m : ℕ, (fun o : Option (Fin n) => o.bind p)^[m] (some v) = none

/-- `u` is a proper ancestor of `v` in the forest with parent map `p`. -/
def IsAncestor {n : ℕ} (p : Fin n → Option (Fin n)) (u v : Fin n) : Prop :=
  Relation.TransGen (fun a b : Fin n => p b = some a) u v

/-- The forest with parent map `p` contains the pattern `π`: there are vertices `v 0, v 1, ...`,
each an ancestor of the later ones, whose labels are in the same relative order as `π`. -/
def ContainsPattern {n : ℕ} (p : Fin n → Option (Fin n)) (π : List ℕ) : Prop :=
  ∃ v : Fin π.length → Fin n,
    (∀ i j : Fin π.length, i < j → IsAncestor p (v i) (v j)) ∧
    ∀ i j : Fin π.length, v i < v j ↔ π[i] < π[j]

/-- `f_n(S)`: the number of rooted forests on `n` labelled vertices avoiding every pattern of `S`. -/
noncomputable def forestCount (S : Finset (List ℕ)) (n : ℕ) : ℕ :=
  Nat.card {p : Fin n → Option (Fin n) // IsRootedForest p ∧ ∀ π ∈ S, ¬ ContainsPattern p π}

/-- The sequence `f_n(S)^(1/n) / n`, whose limit is the forest Stanley-Wilf limit `L_S`. -/
noncomputable def growthSeq (S : Finset (List ℕ)) (n : ℕ) : ℝ :=
  ((forestCount S n : ℝ) ^ ((1 : ℝ) / n)) / n

/-- A pattern: a permutation `π(1)⋯π(k)` of `[1, ..., k]`, with `k ≥ 1`. -/
def IsPattern (π : List ℕ) : Prop :=
  π ≠ [] ∧ π.Perm (List.range' 1 π.length)

/-- `S` is covered: some pattern of `S` begins with `1` and some pattern `σ` of `S` begins with
its length `ℓ` (its largest entry). -/
def IsCovered (S : Finset (List ℕ)) : Prop :=
  (∃ π ∈ S, π.head? = some 1) ∧ ∃ σ ∈ S, σ.head? = some σ.length

/-- `S_π = S \ {π} ∪ {π̂}`, the reduction `π̂` being represented by the tail of `π`. -/
def reductionSet (S : Finset (List ℕ)) (π : List ℕ) : Finset (List ℕ) :=
  insert π.tail (S.erase π)

theorem main :
    ∀ S : Finset (List ℕ), (∀ π ∈ S, IsPattern π) → IsCovered S →
      ∃ L : ℝ, Tendsto (growthSeq S) atTop (𝓝 L) ∧
        (∀ π ∈ S, ∃ L' : ℝ, Tendsto (growthSeq (reductionSet S π)) atTop (𝓝 L') ∧ L' ≤ L) ∧
        ∃ π ∈ S, Tendsto (growthSeq (reductionSet S π)) atTop (𝓝 L) := by
  sorry

end OMA.S_ren_forest_tail_reduction
