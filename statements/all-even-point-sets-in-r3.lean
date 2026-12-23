import Mathlib

/-!
# Every finite nonempty set in ℝ³ has an odd plane direction (no all-even set in ℝ³)

Source: https://arxiv.org/abs/2610.38864 (Conjecture 1.2, the weak conjecture, in v1, the only
revision; it conjectures a positive answer to Question 1.1 there, posed by Juan Benigno
Seoane-Sepúlveda)

The source's definitions: a direction in `ℝ^d` is an element `ℓ` of the real projective space
`ℙ(ℝ^d)`, the set of one-dimensional linear subspaces; `ℓ = span(u)` is the direction determined by
`u ∈ ℝ^d \ {0}`. For a nonempty finite set of points `S ⊂ ℝ^d` and a direction `ℓ`, choose an
arbitrary `u ∈ ℝ^d \ {0}` with `ℓ = span(u)` and define `m_S(ℓ) = |{⟨p, u⟩ | p ∈ S}|`. This is a
well-defined positive integer, since replacing `u` by a nonzero multiple does not change the number
of distinct values (the source also writes `m_S(u)`); geometrically it is the number of affine
hyperplanes perpendicular to `ℓ` that meet `S`. `S` is all-even if `m_S(ℓ)` is even for all
`ℓ ∈ ℙ(ℝ^d)`. For `d = 3`, a direction `ℓ` with `m_S(ℓ)` odd is an odd plane direction for `S`.

Question 1.1 (Seoane-Sepúlveda): is it true that every finite nonempty set `S ⊂ ℝ³` has an odd
plane direction? The authors conjecture that the answer is positive:

Conjecture 1.2 (weak conjecture): there exists no all-even set in `ℝ³`: for every finite nonempty
set `S ⊂ ℝ³` there exists a direction `ℓ ∈ ℙ(ℝ³)` with `m_S(ℓ)` odd.

Conventions:
- Polarity: `main` is the positive answer the authors conjecture, i.e. Conjecture 1.2 in its
  second form (every finite nonempty `S` has an odd plane direction), which is the same as saying
  that no all-even set exists in `ℝ³`.
- `ℝ³` is `EuclideanSpace ℝ (Fin 3)` and `⟨p, u⟩` is its standard inner product `inner ℝ p u`
  (the dot product `∑ i, p i * u i`).
- A finite nonempty set is a `Finset` `S` with `S.Nonempty`. Nonemptiness is the source's
  hypothesis and is needed: the empty set has `m(u) = 0` for every `u`, so it would be all-even.
- A direction `ℓ` is represented by a nonzero vector `u` spanning it. As the source notes, the
  count only depends on `span(u)`, so an existing `u ≠ 0` with odd count is the same as an existing
  `ℓ ∈ ℙ(ℝ³)` with `m_S(ℓ)` odd.
- `m_S(u)` is the cardinality of the `Finset` image of `S` under `p ↦ ⟨p, u⟩`, i.e. the number of
  distinct values; odd is Mathlib's `Odd` on `ℕ`.

Not stated here: the same question in other dimensions (the answer is no in `ℝ²`), the paper's
strong Conjecture 2.1 on odd line directions (disproved in https://arxiv.org/abs/2612.11566,
which says the question stated here remains open), and its Conjecture 9.1 and Problem 9.2 on
planar sets.

Credit: @cenyejinxi
-/

namespace OMA.S_all_even_point_sets_in_r3

theorem main :
    ∀ S : Finset (EuclideanSpace ℝ (Fin 3)), S.Nonempty →
      ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧ Odd (S.image fun p => inner ℝ p u).card := by
  sorry

end OMA.S_all_even_point_sets_in_r3
