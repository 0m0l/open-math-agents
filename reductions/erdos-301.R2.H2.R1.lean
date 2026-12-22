import OMAReductions.R_erdos_301_R2

-- Reduction erdos-301.R2.H2.R1 of step erdos-301.R2.H2
-- Credit: @green1052

/-!
# Step R2.H2: the lower half and the upper half of `f(N) / N → 1 / 2`

`OMA.R_erdos_301_R2.H2` is the integer core of Erdős 301 for the largest size `f N` of a set
`A ⊆ {1, …, N}` without a unit-fraction solution: for every `m ≥ 1` there is `N₀` such that for
all `N ≥ N₀` (with `N ≥ 1`) both `m * N ≤ 2 * m * f N + N` and `2 * m * f N ≤ m * N + N`, that is
`|f N / N - 1 / 2| ≤ 1 / (2 * m)`. It is a conjunction of two one-sided bounds, so it splits into

* `H1`: the lower half `m * N ≤ 2 * m * f N + N`, that is `f N ≥ (1 / 2 - 1 / (2 * m)) * N`
  eventually. Known: the block `(N / 2, N]` has no solution and shows `f N ≥ N / 2` (recorded in
  the statement file).
* `H2`: the upper half `2 * m * f N ≤ m * N + N`, that is `f N ≤ (1 / 2 + 1 / (2 * m)) * N`
  eventually. This is the open part of the problem.

`main` takes the larger of the two cutoffs.
-/

namespace OMA.R_erdos_301_R2_H2_R1

open OMA.S_erdos_301

/-- The known lower half: eventually `m * N ≤ 2 * m * f N + N`, for every `m ≥ 1`. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N ∧ m * N ≤ 2 * m * f N + N

/-- The open upper half: eventually `2 * m * f N ≤ m * N + N`, for every `m ≥ 1`. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N ∧ 2 * m * f N ≤ m * N + N

theorem main : H1 → H2 → OMA.R_erdos_301_R2.H2 := by
  intro h1 h2 m hm
  obtain ⟨N₁, hl⟩ := h1 m hm
  obtain ⟨N₂, hu⟩ := h2 m hm
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  obtain ⟨hpos, hlow⟩ := hl N (le_trans (le_max_left _ _) hN)
  exact ⟨hpos, hlow, (hu N (le_trans (le_max_right _ _) hN)).2⟩

end OMA.R_erdos_301_R2_H2_R1
