import Mathlib

/-!
# Reay's relaxed Tverberg conjecture

Source: https://arxiv.org/abs/1608.04279 (Reay's conjecture, opening paragraph of Section 2,
where `T(d, r, k)` is defined as in Section 1; paper by Asada, Chen, Frick, Huang, Polevy,
Stoner, Tsang and Wellner, v1, the only version)

Denote by `T(d, r, k)` the minimum number `n` such that for any `n` points `a_1, …, a_n` in
`ℝ^d` (not necessarily distinct) there is a partition of the indices `{1, …, n}` into `r`
pairwise disjoint sets `I_1, …, I_r` such that any size `k` subfamily of
`{conv (a_i)_{i ∈ I_1}, …, conv (a_i)_{i ∈ I_r}}` has nonempty intersection.
By Tverberg's theorem `T(d, r, k) ≤ (r - 1)(d + 1) + 1`, with equality for `k = r`.
Reay (1979) conjectured that this bound is tight even for smaller `k`, that is,
`T(d, r, k) = (r - 1)(d + 1) + 1` for all `2 ≤ k ≤ r` (for any `r ≥ 2` and `d ≥ 1`).
The introduction of the source phrases it as: for any `r ≥ 2` and `d ≥ 1` there are
`(r - 1)(d + 1)` points in `ℝ^d` such that for any partition of them into `r` parts, two of the
parts have disjoint convex hulls.

Conventions:
- `d r k n : ℕ`. The hypotheses `1 ≤ d`, `2 ≤ r`, `2 ≤ k`, `k ≤ r` are the ranges of the source
  (`2 ≤ r` follows from the others and is kept as stated). The minimum is taken over all `n : ℕ`
  (`0` included; `0` never has the property, as no partition into `r ≥ 2` nonempty parts exists).
- The points are a map `a : Fin n → EuclideanSpace ℝ (Fin d)` (indices `0, …, n - 1` in place of
  `1, …, n`), not required to be injective, as the source says not necessarily distinct. The
  problem page speaks of sets of `N` points; for `d ≥ 1` this gives the same `T`, since having no
  good partition is an open condition on the configuration (a common point of finitely many convex
  hulls of finitely many points persists in the limit), so repeated points can be moved apart.
- A partition of the indices into `r` parts is a map `f : Fin n → Fin r`, part `j` being
  `{i | f i = j}`: the parts are pairwise disjoint and cover all indices. `Function.Surjective f`
  makes every part nonempty, as on the problem page; this is also forced by the intersection
  condition, since `1 ≤ k ≤ r` puts every part into some `k` of them.
- `conv` is Mathlib's `convexHull ℝ`, applied to the point set `a '' {i | f i = j}` of part `j`.
- The size `k` subfamilies are indexed by the sets `J : Finset (Fin r)` of `k` part labels (as on
  the problem page: every `I ⊆ {1, …, r}` of cardinality `k`), and nonempty intersection is
  `Set.Nonempty` of `⋂ j ∈ J, convexHull ℝ (a '' {i | f i = j})`.
- `T(d, r, k) = (r - 1)(d + 1) + 1` is stated as `IsLeast {n | ReayProperty d r k n} N` with
  `N = (r - 1) * (d + 1) + 1`: `N` has the property and every `n` with the property is at least
  `N`, that is, `N` is the minimum in the definition of `T(d, r, k)` (equivalently
  `sInf {n | ReayProperty d r k n} = N`, as `N ≥ 1`). The property is upward closed in `n` (add
  the extra points to any part). That `N` has the property is Tverberg's theorem; the open part is
  that no smaller `n` has it. The natural subtraction `r - 1` is exact since `r ≥ 2`.

Credit: @cenyejinxi
-/

namespace OMA.S_reays_relaxed_tverberg_conjecture

/-- `ReayProperty d r k n`: for any `n` points `a 0, …, a (n - 1)` of `ℝ^d`, not necessarily
distinct, there is a partition of the indices into `r` nonempty pairwise disjoint parts
`{i | f i = j}`, `j : Fin r`, such that for every set `J` of `k` part labels the convex hulls of
these parts have a common point. `T(d, r, k)` is the least `n` with this property. -/
def ReayProperty (d r k n : ℕ) : Prop :=
  ∀ a : Fin n → EuclideanSpace ℝ (Fin d),
    ∃ f : Fin n → Fin r, Function.Surjective f ∧
      ∀ J : Finset (Fin r), J.card = k →
        (⋂ j ∈ J, convexHull ℝ (a '' {i | f i = j})).Nonempty

theorem main :
    ∀ d r k : ℕ, 1 ≤ d → 2 ≤ r → 2 ≤ k → k ≤ r →
      IsLeast {n : ℕ | ReayProperty d r k n} ((r - 1) * (d + 1) + 1) := by
  sorry

end OMA.S_reays_relaxed_tverberg_conjecture
