import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R2

-- Step Erdos349.erdos_349.variants.floor_3_halves_odd.R2.H1: hypothesis H1 of reduction Erdos349.erdos_349.variants.floor_3_halves_odd.R2
-- Credit: @chenyangsu

namespace OMA.P_Erdos349_R2_H1

open Finset

private lemma fract_three_halves_of_even_floor (y : ℝ) (he : Even ⌊y⌋)
    (hge : (1 / 2 : ℝ) ≤ Int.fract (y * (3 / 2 : ℝ))) :
    (1 / 3 : ℝ) ≤ Int.fract y ∧ Int.fract y < 2 / 3 := by
  rcases he with ⟨k, hk⟩
  have hf0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hf1 : Int.fract y < 1 := Int.fract_lt_one y
  have hy : y = (2 : ℝ) * (k : ℝ) + Int.fract y := by
    have hfl := Int.floor_add_fract y
    rw [hk] at hfl
    push_cast at hfl
    linarith
  have hmul : y * (3 / 2 : ℝ) = ((3 * k : ℤ) : ℝ) + (3 / 2 : ℝ) * Int.fract y := by
    push_cast
    linarith
  have hfr : Int.fract (y * (3 / 2 : ℝ)) = Int.fract ((3 / 2 : ℝ) * Int.fract y) := by
    rw [hmul, add_comm, Int.fract_add_intCast]
  rw [hfr] at hge
  by_cases hlt1 : (3 / 2 : ℝ) * Int.fract y < 1
  · have hfeq : Int.fract ((3 / 2 : ℝ) * Int.fract y) = (3 / 2 : ℝ) * Int.fract y :=
      Int.fract_eq_self.mpr ⟨by linarith, hlt1⟩
    rw [hfeq] at hge
    constructor <;> linarith
  · push Not at hlt1
    have hfeq : Int.fract ((3 / 2 : ℝ) * Int.fract y) = (3 / 2 : ℝ) * Int.fract y - 1 := by
      have hsub : Int.fract ((3 / 2 : ℝ) * Int.fract y - (1 : ℤ)) =
          Int.fract ((3 / 2 : ℝ) * Int.fract y) := Int.fract_sub_intCast _ 1
      rw [← hsub, Int.cast_one]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfeq] at hge
    linarith

private lemma step_bound (x : ℝ) (n : ℕ) :
    (if (1 / 2 : ℝ) ≤ Int.fract (x * (3 / 2 : ℝ) ^ (n + 1)) then 1 else 0) ≤
      (if (1 / 3 : ℝ) ≤ Int.fract (x * (3 / 2 : ℝ) ^ n) ∧ Int.fract (x * (3 / 2 : ℝ) ^ n) < 2 / 3
        then 1 else 0) +
      (if Odd ⌊x * (3 / 2 : ℝ) ^ n⌋ then 1 else 0) := by
  by_cases h1 : (1 / 2 : ℝ) ≤ Int.fract (x * (3 / 2 : ℝ) ^ (n + 1))
  · by_cases h2 : (1 / 3 : ℝ) ≤ Int.fract (x * (3 / 2 : ℝ) ^ n) ∧
        Int.fract (x * (3 / 2 : ℝ) ^ n) < 2 / 3
    · rw [if_pos h1, if_pos h2]
      omega
    · by_cases h3 : Odd ⌊x * (3 / 2 : ℝ) ^ n⌋
      · rw [if_pos h1, if_neg h2, if_pos h3]
      · exfalso
        have he : Even ⌊x * (3 / 2 : ℝ) ^ n⌋ := Int.not_odd_iff_even.mp h3
        have hpow : x * (3 / 2 : ℝ) ^ (n + 1) = (x * (3 / 2 : ℝ) ^ n) * (3 / 2 : ℝ) := by
          rw [pow_succ]; ring
        rw [hpow] at h1
        exact h2 (fract_three_halves_of_even_floor _ he h1)
  · rw [if_neg h1]
    omega

end OMA.P_Erdos349_R2_H1

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R2.H1 := by
  intro x N
  dsimp only
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : (if (1 / 2 : ℝ) ≤ Int.fract (x * (3 / 2 : ℝ) ^ 0) then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have hsum :
        (∑ n ∈ Finset.range m,
          if (1 / 2 : ℝ) ≤ Int.fract (x * (3 / 2 : ℝ) ^ (n + 1)) then 1 else 0) ≤
        (∑ n ∈ Finset.range m,
          if (1 / 3 : ℝ) ≤ Int.fract (x * (3 / 2 : ℝ) ^ n) ∧
            Int.fract (x * (3 / 2 : ℝ) ^ n) < 2 / 3 then 1 else 0) +
        (∑ n ∈ Finset.range m, if Odd ⌊x * (3 / 2 : ℝ) ^ n⌋ then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ => OMA.P_Erdos349_R2_H1.step_bound x n
    have hmid :
        (∑ n ∈ Finset.range m,
          if (1 / 3 : ℝ) ≤ Int.fract (x * (3 / 2 : ℝ) ^ n) ∧
            Int.fract (x * (3 / 2 : ℝ) ^ n) < 2 / 3 then 1 else 0) ≤
        (∑ n ∈ Finset.range (m + 1),
          if (1 / 3 : ℝ) ≤ Int.fract (x * (3 / 2 : ℝ) ^ n) ∧
            Int.fract (x * (3 / 2 : ℝ) ^ n) < 2 / 3 then 1 else 0) := by
      rw [Finset.sum_range_succ]; omega
    have hodd :
        (∑ n ∈ Finset.range m, if Odd ⌊x * (3 / 2 : ℝ) ^ n⌋ then 1 else 0) ≤
        ((Finset.range (m + 1)).filter fun n => Odd ⌊x * (3 / 2 : ℝ) ^ n⌋).card := by
      rw [Finset.card_filter, Finset.sum_range_succ]
      omega
    omega
