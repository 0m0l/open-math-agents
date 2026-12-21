import FormalConjectures.ErdosProblems.«349»

/-!
# Odd floors from an imbalance between two intervals

For an even integer part, multiplication by 3/2 sends the fractional part into
the upper half precisely from the middle third. Counting visits therefore
bounds the excess of upper-half visits by the number of odd floors plus one
boundary term. A positive excess in frequency along a subsequence suffices.
-/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R2

open Finset

/-- Finite orbit estimate, uniform in the starting value and prefix length. -/
def H1 : Prop :=
  ∀ (x : ℝ) (N : ℕ),
    let a := fun n : ℕ => x * (3 / 2 : ℝ) ^ n
    let f := fun n => Int.fract (a n)
    (∑ n ∈ range N, if 1 / 2 ≤ f n then 1 else 0) ≤
      (∑ n ∈ range N, if 1 / 3 ≤ f n ∧ f n < 2 / 3 then 1 else 0) +
      ((range N).filter fun n => Odd ⌊a n⌋).card + 1

/-- Along arbitrarily long prefixes, the upper half beats the middle third by
at least a fixed positive fraction of the prefix length. -/
def H2 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N > M,
    let f := fun n : ℕ => Int.fract ((3 / 2 : ℝ) ^ n)
    N + d * (∑ n ∈ range N, if 1 / 3 ≤ f n ∧ f n < 2 / 3 then 1 else 0) ≤
      d * (∑ n ∈ range N, if 1 / 2 ≤ f n then 1 else 0)

theorem main : H1 → H2 → type_of% @Erdos349.erdos_349.variants.floor_3_halves_odd := by
  intro bound gap
  obtain ⟨d, _, h⟩ := gap
  intro finite
  obtain ⟨N, hN, hgap⟩ := h (d * (finite.toFinset.card + 1))
  have hcard : ((range N).filter fun n => Odd ⌊(3 / 2 : ℝ) ^ n⌋).card ≤
      finite.toFinset.card := by
    apply card_le_card
    intro n hn
    exact finite.mem_toFinset.mpr (mem_filter.mp hn).2
  have hb := bound 1 N
  simp only [one_mul] at hb
  have hle := hgap.trans (Nat.mul_le_mul_left d hb)
  rw [add_assoc, Nat.mul_add, add_comm] at hle
  have hsmall := Nat.mul_le_mul_left d (Nat.add_le_add_right hcard 1)
  exact (not_le_of_gt hN) ((Nat.le_of_add_le_add_left hle).trans hsmall)

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R2
