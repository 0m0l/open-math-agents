import FormalConjectures.GreensOpenProblems.«72»

/-!
# No-three-in-line, eventual attainment: an integer determinant form

The upstream predicate `AllowedSet 3 N s` speaks of collinearity over the reals of the image
of each three-element subset. For lattice points this is the vanishing of an integer
`2 x 2` determinant, which is the form used in every search for such placements.

* `H1` (the open core): for all large `N` there are `2 * N` points of the `N x N` grid such
  that the determinant of any three distinct points is nonzero. Only integers appear.
* `H2` (the bridge): three lattice points whose real images are collinear have vanishing
  integer determinant.

`main` turns a placement of `H1` into an `AllowedSet` through `H2` and concludes with the
pigeonhole upper bound `allowedSetSize_le`.
-/

namespace OMA.R_Green72_green_72_variants_eventually_R2

open Green72

/-- For all large `N` the grid has `2 * N` points with all three-point determinants nonzero. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ N ≥ M, ∃ s : Finset (ℕ × ℕ), (∀ i ∈ s, i.1 < N ∧ i.2 < N) ∧ s.card = 2 * N ∧
    ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
      ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((c.1 : ℤ) - a.1) * ((b.2 : ℤ) - a.2)

/-- Real collinearity of three lattice points forces the integer determinant to vanish. -/
def H2 : Prop :=
  ∀ a b c : ℕ × ℕ,
    Collinear ℝ ({((a.1 : ℝ), (a.2 : ℝ)), ((b.1 : ℝ), (b.2 : ℝ)), ((c.1 : ℝ), (c.2 : ℝ))} :
      Set (ℝ × ℝ)) →
    ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) = ((c.1 : ℤ) - a.1) * ((b.2 : ℤ) - a.2)

theorem main : H1 → H2 → type_of% @Green72.green_72.variants.eventually := by
  rintro ⟨M, hM⟩ hdet
  refine Filter.eventually_atTop.mpr ⟨M, fun N hN => ?_⟩
  obtain ⟨s, hbd, hcard, hs⟩ := hM N hN
  have hallowed : AllowedSet 3 N s := by
    refine ⟨hbd, fun t hts htc hcol => ?_⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htc
    have hset : ({r | ∃ i ∈ ({a, b, c} : Finset (ℕ × ℕ)), r = ((i.1 : ℝ), (i.2 : ℝ))} : Set (ℝ × ℝ)) =
        {((a.1 : ℝ), (a.2 : ℝ)), ((b.1 : ℝ), (b.2 : ℝ)), ((c.1 : ℝ), (c.2 : ℝ))} := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_setOf_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi | hi | hi, rfl⟩ <;> simp [hi]
      · rintro (h | h | h)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr (Or.inl rfl), h⟩
        · exact ⟨c, Or.inr (Or.inr rfl), h⟩
    rw [hset] at hcol
    exact hs a (hts (by simp)) b (hts (by simp)) c (hts (by simp)) hab hac hbc (hdet a b c hcol)
  have hbdd : BddAbove {r | ∃ t : Finset (ℕ × ℕ), r = t.card ∧ AllowedSet 3 N t} := by
    refine ⟨N * N, ?_⟩
    rintro r ⟨t, rfl, ht⟩
    have hsub : t ⊆ Finset.range N ×ˢ Finset.range N := fun i hi =>
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (ht.is_bounded i hi).1,
        Finset.mem_range.mpr (ht.is_bounded i hi).2⟩
    simpa using Finset.card_le_card hsub
  have hle : s.card ≤ AllowedSetSize 3 N := le_csSup hbdd ⟨s, rfl, hallowed⟩
  have hup : AllowedSetSize 3 N ≤ (3 - 1) * N := allowedSetSize_le
  change AllowedSetSize 3 N = (3 - 1) * N
  omega

end OMA.R_Green72_green_72_variants_eventually_R2
