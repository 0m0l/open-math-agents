import OMAStatements.S_oeis_a332887
import Mathlib.Order.Interval.Finset.Basic

/-!
# A332887 via finite divisor counts and a tail estimate

The finite count uses only partition numbers with indices less than B.
A separate estimate bounds the number of indices with a divisor coming
from index B or later. A positive proportion at each finite count
survives once the tail is small enough.

Source: https://oeis.org/A332887
Credit: @Alienchisel
-/

namespace OMA.R_oeis_a332887_R1

open OMA.S_oeis_a332887

/-- Each exact finite count has a positive lower proportion uniformly over
all sufficiently large divisor cutoffs. -/
def H1 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧ ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    X ≤ c * ((Finset.range X).filter fun n =>
      2 ≤ n ∧ ((partitionNumber n).properDivisors.filter fun d =>
        1 < d ∧ ∃ j < B, partitionNumber j = d).card = k).card

/-- The upper proportion of indices with any proper divisor from beyond
the cutoff tends to zero as the cutoff increases. -/
def H2 : Prop := by
  classical
  exact ∀ c : ℕ, 0 < c → ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (2 * c) * ((Finset.range X).filter fun n =>
      ∃ j : ℕ, B ≤ j ∧ 1 < partitionNumber j ∧
        partitionNumber j < partitionNumber n ∧ partitionNumber j ∣ partitionNumber n).card ≤ X

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332887.main := by
  classical
  intro h₁ h₂ k
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨c, hc, B₁, hg⟩ := h₁ k
  obtain ⟨B₂, hb⟩ := h₂ c hc
  let B := max B₁ B₂
  obtain ⟨X₁, hg⟩ := hg B (Nat.le_max_left _ _)
  obtain ⟨X₂, hb⟩ := hb B (Nat.le_max_right _ _)
  let X := max X₁ X₂ + 2 * (c * (M + 1)) + 1
  let good := (Finset.range X).filter fun n =>
    2 ≤ n ∧ ((partitionNumber n).properDivisors.filter fun d =>
      1 < d ∧ ∃ j < B, partitionNumber j = d).card = k
  let bad := (Finset.range X).filter fun n =>
    ∃ j : ℕ, B ≤ j ∧ 1 < partitionNumber j ∧
      partitionNumber j < partitionNumber n ∧ partitionNumber j ∣ partitionNumber n
  have hXX : max X₁ X₂ ≤ X := by dsimp [X]; omega
  have hX₁ : X₁ ≤ X := (Nat.le_max_left X₁ X₂).trans hXX
  have hX₂ : X₂ ≤ X := (Nat.le_max_right X₁ X₂).trans hXX
  have hgood : X ≤ c * good.card := hg X hX₁
  have hbad : 2 * (c * bad.card) ≤ X := by
    simpa only [Nat.mul_assoc] using hb X hX₂
  have hlarge : 2 * (c * (M + 1)) < X := by dsimp [X]; omega
  have hex : ∃ n ∈ good, n ∉ bad ∧ M < n := by
    by_contra! h
    have hsub : good ⊆ Finset.range (M + 1) ∪ bad := by
      intro n hn
      by_cases hnb : n ∈ bad
      · exact Finset.mem_union_right _ hnb
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by
          have hle := h n hn hnb
          omega))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at hcard
    have hmul := Nat.mul_le_mul_left c hcard
    rw [Nat.mul_add] at hmul
    omega
  obtain ⟨n, hng, hnb, hM⟩ := hex
  obtain ⟨hnrange, htwo, hcut⟩ := Finset.mem_filter.mp hng
  have hs :
      ((partitionNumber n).properDivisors.filter fun d =>
        1 < d ∧ ∃ j, partitionNumber j = d) =
      ((partitionNumber n).properDivisors.filter fun d =>
        1 < d ∧ ∃ j < B, partitionNumber j = d) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors]
    constructor
    · rintro ⟨⟨hdvd, hdlt⟩, hdgt, j, rfl⟩
      have hj : j < B := by
        by_contra! hge
        exact hnb (Finset.mem_filter.mpr ⟨hnrange, j, hge, hdgt, hdlt, hdvd⟩)
      exact ⟨⟨hdvd, hdlt⟩, hdgt, j, hj, rfl⟩
    · rintro ⟨hd, hgt, j, _, hj⟩
      exact ⟨hd, hgt, j, hj⟩
  refine ⟨n, ⟨htwo, ?_⟩, hM⟩
  unfold partitionDivisorCount
  rw [hs]
  exact hcut

end OMA.R_oeis_a332887_R1

