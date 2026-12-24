import Mathlib

/-!
# Small values of the group-theoretical Gauss function

Source: https://arxiv.org/abs/2611.36760 (Conjecture 7.1, in Section 7, Open problems; v1, the only revision)

For a finite group `G`, following Fasolă and Tărnăuceanu, the paper defines
`S(G) = ∑_{H ≤ G} |Aut(H)|` and `f(G) = S(G) / |G|`,
where `H` runs over all subgroups of `G` (the trivial subgroup and `G` itself included) and
`Aut(H)` is the automorphism group of `H`, the group of all bijective multiplication-preserving
maps `H → H`. Let `Im(f) = {f(G) : G is a finite group} ⊆ ℝ`.

Conjecture 7.1. `Im(f) ∩ [1, 7/2) = {1, 2, 3} ∪ {3 - 2^(-k) : k ≥ 1}`.
In particular, `3` is the smallest accumulation point of `Im(f)`.

Every value on the right is known to occur (`1` for cyclic groups, `2` for `S₃`, `3 = f(D₁₀)`,
and `f(ℤ_{2^k} × ℤ₂) = 3 - 2^(-k)`, Corollary 3.2), so the open content is that no finite group
has a value in `[1, 7/2)` outside this set.

Conventions:
- `S G` is the sum, over all `H : Subgroup G`, of `Nat.card (MulAut H)`, where `MulAut H` is
  Mathlib's group `H ≃* H` of multiplicative automorphisms of the subgroup `H` viewed as a group.
  For finite `G` the type `Subgroup G` is finite, so this is an ordinary finite sum.
- `f G = S G / |G|` is computed in `ℝ`; `|G| ≥ 1`, so no division by zero occurs.
- `I` is the source's `Im(f)`: the set of values `f G` over all finite groups `G : Type`. Every
  finite group is isomorphic to one in `Type` and `f` is invariant under isomorphism, so this is
  the set of values over all finite groups.
- `k` ranges over natural numbers with `1 ≤ k` (the integers `k ≥ 1` of the source), and
  `2^(-k)` is written `1 / 2 ^ k`.
- `[1, 7/2)` is `Set.Ico 1 (7 / 2)` in `ℝ`: `1` included, `7/2` excluded.
- Accumulation points are taken in `ℝ` with its usual topology: Mathlib's `derivedSet I` is the
  set of `x` such that every neighbourhood of `x` contains a point of `I` other than `x`
  (`AccPt x (𝓟 I)`). Being the smallest accumulation point is `IsLeast (derivedSet I) 3`.
- `main` is the conjunction of the two sentences of the conjecture. The second (the in-particular
  clause) follows from the first together with `f(G) ≥ 1` for every finite group
  (Fasolă and Tărnăuceanu), so the conjunction has the same truth value as the first sentence.

Not stated here: the separate Problems that follow the conjecture in Section 7 (determine all
finite groups with `f(G) < 3`; is `Im(f)` closed; determine its derived set and the
Cantor-Bendixson rank of its closure).

Credit: @cenyejinxi
-/

namespace OMA.S_gauss_group_values_below_seven_halves

/-- `S(G) = ∑_{H ≤ G} |Aut(H)|`: the sum, over all subgroups `H` of `G` (the trivial subgroup
and `G` itself included), of the order of the automorphism group of `H`. -/
noncomputable def S (G : Type*) [Group G] [Fintype G] : ℕ :=
  ∑ H : Subgroup G, Nat.card (MulAut H)

/-- The group-theoretical Gauss function `f(G) = S(G) / |G|`, as a real number. -/
noncomputable def f (G : Type*) [Group G] [Fintype G] : ℝ :=
  (S G : ℝ) / Nat.card G

/-- `I = Im(f) = {f(G) : G is a finite group} ⊆ ℝ`. -/
def I : Set ℝ :=
  {x | ∃ (G : Type) (_ : Group G) (_ : Fintype G), f G = x}

theorem main :
    I ∩ Set.Ico 1 (7 / 2) = {1, 2, 3} ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k} ∧
      IsLeast (derivedSet I) 3 := by
  sorry

end OMA.S_gauss_group_values_below_seven_halves
