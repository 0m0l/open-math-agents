import Mathlib

/-!
# Doubly transitive subgroups containing an n-cycle: a normalizer-preserved orbit

Source: https://mathoverflow.net/questions/165204 (Michael Zieve, 2014-05-05)
Credit: @tempico

The source claim, in the source's own words: let `G` be a doubly transitive
subgroup of the symmetric group `S_n` which contains an `n`-cycle, let
`G_{12}` be the subgroup of `G` consisting of all elements fixing the
points `1` and `2`, and let `N` be the normalizer of `G` in `S_n`, with
`N_{12}` the corresponding pointwise stabilizer of `1` and `2` inside
`N`. Then `G_{12}` has an orbit on the remaining points `{3, 4, …, n}`
which is preserved by `N_{12}` (that is, mapped to itself by every
element of `N_{12}`). Zieve proves the claim from the classification of
doubly transitive groups containing an `n`-cycle (a consequence of CFSG)
and asks for a short conceptual proof using only double transitivity;
the claim itself, which is what is pinned here, is a theorem.

`main` below pins that claim as stated: for every doubly transitive
`G ≤ S_{m+3}` containing an `(m+3)`-cycle, some orbit of the two-point
stabilizer on the remaining points is invariant under every element of
the normalizer that fixes the two distinguished points.

Translation notes, stated so a reviewer can check faithfulness against
the source:

* Relabeling: the source's `{1, …, n}` is rendered by `Fin (m + 3)`; the
  source's degree `n` is `m + 3`. The two points the source calls `1` and
  `2` are rendered by the points `0` and `1` of `Fin (m + 3)` (labels are
  arbitrary; the claim is about two distinguished points and the rest).
  The source's remaining set `{3, 4, …, n}` is the set of points `x` with
  `2 ≤ x` (it is automatically invariant under every element fixing `0`
  and `1`, since such a permutation is a bijection).
* Degree `n ≥ 3`: the source asks for an orbit on the set `{3, …, n}`,
  which is nonempty exactly when `n ≥ 3`. At `n = 2` the group `S_2` is
  doubly transitive and contains a 2-cycle, but `{3, …, n}` is empty and
  no orbit on it exists, so the claim as literally written starts at
  `n = 3`; `m` ranges over all naturals, so `m + 3` ranges over exactly
  the `n ≥ 3`. (The claim is true at `n = 3`: then `G = S_3`, the
  two-point stabilizer is trivial and the orbit of the single remaining
  point is preserved.)
* Doubly transitive: the natural action of `G` on the `n` points is
  2-transitive — every ordered pair of distinct points can be carried to
  every other ordered pair of distinct points by an element of `G`
  (`DoublyTransitive`).
* An `n`-cycle: a permutation that is a single cycle and has no fixed
  points; on `n` points such a cycle necessarily visits all `n` of them,
  so its cycle length is `n` (`IsNCycle`). Mathlib's `Equiv.Perm.IsCycle`
  supplies the single-cycle condition.
* `G_{12}` and `N_{12}` are rendered by the sets of permutations making
  them up (`Stab01`, `Norm01`); only the action of these sets on points
  enters the statement, and `N` is Mathlib's `Subgroup.normalizer` of
  `G` inside the ambient symmetric group `Equiv.Perm (Fin (m + 3))`.
* Preserved: the orbit is mapped to itself, as a set of points, by every
  element of `N_{12}` (setwise invariance; each element is a bijection,
  so mapping the orbit into itself is equality).
-/

namespace OMA.S_mo_165204

/-- `DoublyTransitive G`: the natural action of the subgroup `G` on
`Fin n` (through permutation of the points) is doubly transitive: any
ordered pair of distinct points can be carried to any other ordered pair
of distinct points by an element of `G`. -/
def DoublyTransitive {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → c ≠ d → ∃ g ∈ G, g a = c ∧ g b = d

/-- `IsNCycle g`: `g` is an `n`-cycle of `Fin n` — a single cycle
(`Equiv.Perm.IsCycle`) with no fixed points, so it visits all `n`
points. -/
def IsNCycle {n : ℕ} (g : Equiv.Perm (Fin n)) : Prop :=
  Equiv.Perm.IsCycle g ∧ ∀ x : Fin n, g x ≠ x

/-- `Stab01 G`: the elements of `G` fixing the two distinguished points
`0` and `1` — the source's subgroup `G_{12}` (as a set of permutations;
only its action matters here). -/
def Stab01 {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (Equiv.Perm (Fin n)) :=
  {g | g ∈ G ∧ g 0 = 0 ∧ g 1 = 1}

/-- `Norm01 G`: the elements of the normalizer `Subgroup.normalizer (G : Set _)`
of `G` in the ambient symmetric group that fix the two distinguished
points `0` and `1` — the source's `N_{12}`. -/
def Norm01 {n : ℕ} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) :
    Set (Equiv.Perm (Fin n)) :=
  {ν | ν ∈ Subgroup.normalizer (G : Set (Equiv.Perm (Fin n))) ∧ ν 0 = 0 ∧ ν 1 = 1}

/-- `orbitOf S x`: the orbit of the point `x` under the set `S` of
permutations: the set of points reachable from `x` by applying elements
of `S`. -/
def orbitOf {n : ℕ} (S : Set (Equiv.Perm (Fin n))) (x : Fin n) : Set (Fin n) :=
  {y | ∃ g ∈ S, g x = y}

/-- **An orbit of the two-point stabilizer preserved by the normalizer
(source: MathOverflow 165204).** For every doubly transitive subgroup
`G` of the symmetric group on `Fin (m + 3)` (the source's degree
`n = m + 3 ≥ 3`) that contains an `n`-cycle, the stabilizer of the two
distinguished points `0` and `1` in `G` has an orbit on the remaining
points — the orbit of some point `x` with `2 ≤ x` — which is preserved
by the normalizer of `G`: every element of `Subgroup.normalizer G` that
fixes `0` and `1` maps that orbit to itself. -/
theorem main :
    ∀ (m : ℕ) (G : Subgroup (Equiv.Perm (Fin (m + 3)))),
      DoublyTransitive G → (∃ g ∈ G, IsNCycle g) →
      ∃ x : Fin (m + 3), 2 ≤ x ∧
        ∀ ν ∈ Norm01 G, ν '' orbitOf (Stab01 G) x = orbitOf (Stab01 G) x := by
  sorry

end OMA.S_mo_165204
