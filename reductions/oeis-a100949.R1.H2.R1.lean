import OMAReductions.R_oeis_a100949_R1
import Mathlib

/-
  Every n with 50 < n ≤ 150 is the sum of an explicit prime and an explicit
  semiprime, so a n > 0. The leftover is the same positivity claim for every n > 150.
-/

namespace OMA.R_oeis_a100949_R1_H2_R1

open OMA.S_oeis_a100949
open ArithmeticFunction

private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num

private theorem semi_4 : IsSemiprime 4 := by
  unfold IsSemiprime
  rw [show 4 = 2 ^ 2 by norm_num, cardFactors_apply_prime_pow (by norm_num : Nat.Prime 2)]
private theorem semi_6 : IsSemiprime 6 := by
  unfold IsSemiprime
  rw [show 6 = 2 * 3 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime (by norm_num : Nat.Prime 2),
      cardFactors_apply_prime (by norm_num : Nat.Prime 3)]
private theorem semi_9 : IsSemiprime 9 := by
  unfold IsSemiprime
  rw [show 9 = 3 ^ 2 by norm_num, cardFactors_apply_prime_pow (by norm_num : Nat.Prime 3)]
private theorem semi_10 : IsSemiprime 10 := by
  unfold IsSemiprime
  rw [show 10 = 2 * 5 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime (by norm_num : Nat.Prime 2),
      cardFactors_apply_prime (by norm_num : Nat.Prime 5)]
private theorem semi_14 : IsSemiprime 14 := by
  unfold IsSemiprime
  rw [show 14 = 2 * 7 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime (by norm_num : Nat.Prime 2),
      cardFactors_apply_prime (by norm_num : Nat.Prime 7)]
private theorem semi_15 : IsSemiprime 15 := by
  unfold IsSemiprime
  rw [show 15 = 3 * 5 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime (by norm_num : Nat.Prime 3),
      cardFactors_apply_prime (by norm_num : Nat.Prime 5)]
private theorem semi_21 : IsSemiprime 21 := by
  unfold IsSemiprime
  rw [show 21 = 3 * 7 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime (by norm_num : Nat.Prime 3),
      cardFactors_apply_prime (by norm_num : Nat.Prime 7)]
private theorem semi_22 : IsSemiprime 22 := by
  unfold IsSemiprime
  rw [show 22 = 2 * 11 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime (by norm_num : Nat.Prime 2),
      cardFactors_apply_prime (by norm_num : Nat.Prime 11)]
private theorem semi_25 : IsSemiprime 25 := by
  unfold IsSemiprime
  rw [show 25 = 5 ^ 2 by norm_num, cardFactors_apply_prime_pow (by norm_num : Nat.Prime 5)]
private theorem semi_26 : IsSemiprime 26 := by
  unfold IsSemiprime
  rw [show 26 = 2 * 13 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime (by norm_num : Nat.Prime 2),
      cardFactors_apply_prime (by norm_num : Nat.Prime 13)]
private theorem semi_35 : IsSemiprime 35 := by
  unfold IsSemiprime
  rw [show 35 = 5 * 7 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime (by norm_num : Nat.Prime 5),
      cardFactors_apply_prime (by norm_num : Nat.Prime 7)]
private theorem semi_38 : IsSemiprime 38 := by
  unfold IsSemiprime
  rw [show 38 = 2 * 19 by norm_num, cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime (by norm_num : Nat.Prime 2),
      cardFactors_apply_prime (by norm_num : Nat.Prime 19)]
private theorem semi_49 : IsSemiprime 49 := by
  unfold IsSemiprime
  rw [show 49 = 7 ^ 2 by norm_num, cardFactors_apply_prime_pow (by norm_num : Nat.Prime 7)]

private theorem pos_51 : 0 < a 51 := by
  have hmem : 47 ∈ (Finset.range 51).filter fun q => q.Prime ∧ IsSemiprime (51 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_47, ?_⟩
    change IsSemiprime (51 - 47)
    rw [show 51 - 47 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨47, hmem⟩
private theorem pos_52 : 0 < a 52 := by
  have hmem : 43 ∈ (Finset.range 52).filter fun q => q.Prime ∧ IsSemiprime (52 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_43, ?_⟩
    change IsSemiprime (52 - 43)
    rw [show 52 - 43 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨43, hmem⟩
private theorem pos_53 : 0 < a 53 := by
  have hmem : 47 ∈ (Finset.range 53).filter fun q => q.Prime ∧ IsSemiprime (53 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_47, ?_⟩
    change IsSemiprime (53 - 47)
    rw [show 53 - 47 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨47, hmem⟩
private theorem pos_54 : 0 < a 54 := by
  have hmem : 29 ∈ (Finset.range 54).filter fun q => q.Prime ∧ IsSemiprime (54 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_29, ?_⟩
    change IsSemiprime (54 - 29)
    rw [show 54 - 29 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨29, hmem⟩
private theorem pos_55 : 0 < a 55 := by
  have hmem : 41 ∈ (Finset.range 55).filter fun q => q.Prime ∧ IsSemiprime (55 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_41, ?_⟩
    change IsSemiprime (55 - 41)
    rw [show 55 - 41 = 14 by norm_num]
    exact semi_14
  exact Finset.card_pos.mpr ⟨41, hmem⟩
private theorem pos_56 : 0 < a 56 := by
  have hmem : 47 ∈ (Finset.range 56).filter fun q => q.Prime ∧ IsSemiprime (56 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_47, ?_⟩
    change IsSemiprime (56 - 47)
    rw [show 56 - 47 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨47, hmem⟩
private theorem pos_57 : 0 < a 57 := by
  have hmem : 53 ∈ (Finset.range 57).filter fun q => q.Prime ∧ IsSemiprime (57 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_53, ?_⟩
    change IsSemiprime (57 - 53)
    rw [show 57 - 53 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨53, hmem⟩
private theorem pos_58 : 0 < a 58 := by
  have hmem : 43 ∈ (Finset.range 58).filter fun q => q.Prime ∧ IsSemiprime (58 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_43, ?_⟩
    change IsSemiprime (58 - 43)
    rw [show 58 - 43 = 15 by norm_num]
    exact semi_15
  exact Finset.card_pos.mpr ⟨43, hmem⟩
private theorem pos_59 : 0 < a 59 := by
  have hmem : 53 ∈ (Finset.range 59).filter fun q => q.Prime ∧ IsSemiprime (59 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_53, ?_⟩
    change IsSemiprime (59 - 53)
    rw [show 59 - 53 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨53, hmem⟩
private theorem pos_60 : 0 < a 60 := by
  have hmem : 11 ∈ (Finset.range 60).filter fun q => q.Prime ∧ IsSemiprime (60 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_11, ?_⟩
    change IsSemiprime (60 - 11)
    rw [show 60 - 11 = 49 by norm_num]
    exact semi_49
  exact Finset.card_pos.mpr ⟨11, hmem⟩
private theorem pos_61 : 0 < a 61 := by
  have hmem : 47 ∈ (Finset.range 61).filter fun q => q.Prime ∧ IsSemiprime (61 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_47, ?_⟩
    change IsSemiprime (61 - 47)
    rw [show 61 - 47 = 14 by norm_num]
    exact semi_14
  exact Finset.card_pos.mpr ⟨47, hmem⟩
private theorem pos_62 : 0 < a 62 := by
  have hmem : 53 ∈ (Finset.range 62).filter fun q => q.Prime ∧ IsSemiprime (62 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_53, ?_⟩
    change IsSemiprime (62 - 53)
    rw [show 62 - 53 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨53, hmem⟩
private theorem pos_63 : 0 < a 63 := by
  have hmem : 59 ∈ (Finset.range 63).filter fun q => q.Prime ∧ IsSemiprime (63 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_59, ?_⟩
    change IsSemiprime (63 - 59)
    rw [show 63 - 59 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨59, hmem⟩
private theorem pos_64 : 0 < a 64 := by
  have hmem : 43 ∈ (Finset.range 64).filter fun q => q.Prime ∧ IsSemiprime (64 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_43, ?_⟩
    change IsSemiprime (64 - 43)
    rw [show 64 - 43 = 21 by norm_num]
    exact semi_21
  exact Finset.card_pos.mpr ⟨43, hmem⟩
private theorem pos_65 : 0 < a 65 := by
  have hmem : 61 ∈ (Finset.range 65).filter fun q => q.Prime ∧ IsSemiprime (65 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_61, ?_⟩
    change IsSemiprime (65 - 61)
    rw [show 65 - 61 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨61, hmem⟩
private theorem pos_66 : 0 < a 66 := by
  have hmem : 41 ∈ (Finset.range 66).filter fun q => q.Prime ∧ IsSemiprime (66 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_41, ?_⟩
    change IsSemiprime (66 - 41)
    rw [show 66 - 41 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨41, hmem⟩
private theorem pos_67 : 0 < a 67 := by
  have hmem : 61 ∈ (Finset.range 67).filter fun q => q.Prime ∧ IsSemiprime (67 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_61, ?_⟩
    change IsSemiprime (67 - 61)
    rw [show 67 - 61 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨61, hmem⟩
private theorem pos_68 : 0 < a 68 := by
  have hmem : 59 ∈ (Finset.range 68).filter fun q => q.Prime ∧ IsSemiprime (68 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_59, ?_⟩
    change IsSemiprime (68 - 59)
    rw [show 68 - 59 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨59, hmem⟩
private theorem pos_69 : 0 < a 69 := by
  have hmem : 59 ∈ (Finset.range 69).filter fun q => q.Prime ∧ IsSemiprime (69 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_59, ?_⟩
    change IsSemiprime (69 - 59)
    rw [show 69 - 59 = 10 by norm_num]
    exact semi_10
  exact Finset.card_pos.mpr ⟨59, hmem⟩
private theorem pos_70 : 0 < a 70 := by
  have hmem : 61 ∈ (Finset.range 70).filter fun q => q.Prime ∧ IsSemiprime (70 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_61, ?_⟩
    change IsSemiprime (70 - 61)
    rw [show 70 - 61 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨61, hmem⟩
private theorem pos_71 : 0 < a 71 := by
  have hmem : 67 ∈ (Finset.range 71).filter fun q => q.Prime ∧ IsSemiprime (71 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_67, ?_⟩
    change IsSemiprime (71 - 67)
    rw [show 71 - 67 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨67, hmem⟩
private theorem pos_72 : 0 < a 72 := by
  have hmem : 47 ∈ (Finset.range 72).filter fun q => q.Prime ∧ IsSemiprime (72 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_47, ?_⟩
    change IsSemiprime (72 - 47)
    rw [show 72 - 47 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨47, hmem⟩
private theorem pos_73 : 0 < a 73 := by
  have hmem : 67 ∈ (Finset.range 73).filter fun q => q.Prime ∧ IsSemiprime (73 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_67, ?_⟩
    change IsSemiprime (73 - 67)
    rw [show 73 - 67 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨67, hmem⟩
private theorem pos_74 : 0 < a 74 := by
  have hmem : 59 ∈ (Finset.range 74).filter fun q => q.Prime ∧ IsSemiprime (74 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_59, ?_⟩
    change IsSemiprime (74 - 59)
    rw [show 74 - 59 = 15 by norm_num]
    exact semi_15
  exact Finset.card_pos.mpr ⟨59, hmem⟩
private theorem pos_75 : 0 < a 75 := by
  have hmem : 71 ∈ (Finset.range 75).filter fun q => q.Prime ∧ IsSemiprime (75 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_71, ?_⟩
    change IsSemiprime (75 - 71)
    rw [show 75 - 71 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨71, hmem⟩
private theorem pos_76 : 0 < a 76 := by
  have hmem : 67 ∈ (Finset.range 76).filter fun q => q.Prime ∧ IsSemiprime (76 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_67, ?_⟩
    change IsSemiprime (76 - 67)
    rw [show 76 - 67 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨67, hmem⟩
private theorem pos_77 : 0 < a 77 := by
  have hmem : 73 ∈ (Finset.range 77).filter fun q => q.Prime ∧ IsSemiprime (77 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_73, ?_⟩
    change IsSemiprime (77 - 73)
    rw [show 77 - 73 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨73, hmem⟩
private theorem pos_78 : 0 < a 78 := by
  have hmem : 53 ∈ (Finset.range 78).filter fun q => q.Prime ∧ IsSemiprime (78 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_53, ?_⟩
    change IsSemiprime (78 - 53)
    rw [show 78 - 53 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨53, hmem⟩
private theorem pos_79 : 0 < a 79 := by
  have hmem : 73 ∈ (Finset.range 79).filter fun q => q.Prime ∧ IsSemiprime (79 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_73, ?_⟩
    change IsSemiprime (79 - 73)
    rw [show 79 - 73 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨73, hmem⟩
private theorem pos_80 : 0 < a 80 := by
  have hmem : 71 ∈ (Finset.range 80).filter fun q => q.Prime ∧ IsSemiprime (80 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_71, ?_⟩
    change IsSemiprime (80 - 71)
    rw [show 80 - 71 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨71, hmem⟩
private theorem pos_81 : 0 < a 81 := by
  have hmem : 71 ∈ (Finset.range 81).filter fun q => q.Prime ∧ IsSemiprime (81 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_71, ?_⟩
    change IsSemiprime (81 - 71)
    rw [show 81 - 71 = 10 by norm_num]
    exact semi_10
  exact Finset.card_pos.mpr ⟨71, hmem⟩
private theorem pos_82 : 0 < a 82 := by
  have hmem : 73 ∈ (Finset.range 82).filter fun q => q.Prime ∧ IsSemiprime (82 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_73, ?_⟩
    change IsSemiprime (82 - 73)
    rw [show 82 - 73 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨73, hmem⟩
private theorem pos_83 : 0 < a 83 := by
  have hmem : 79 ∈ (Finset.range 83).filter fun q => q.Prime ∧ IsSemiprime (83 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_79, ?_⟩
    change IsSemiprime (83 - 79)
    rw [show 83 - 79 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨79, hmem⟩
private theorem pos_84 : 0 < a 84 := by
  have hmem : 59 ∈ (Finset.range 84).filter fun q => q.Prime ∧ IsSemiprime (84 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_59, ?_⟩
    change IsSemiprime (84 - 59)
    rw [show 84 - 59 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨59, hmem⟩
private theorem pos_85 : 0 < a 85 := by
  have hmem : 79 ∈ (Finset.range 85).filter fun q => q.Prime ∧ IsSemiprime (85 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_79, ?_⟩
    change IsSemiprime (85 - 79)
    rw [show 85 - 79 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨79, hmem⟩
private theorem pos_86 : 0 < a 86 := by
  have hmem : 71 ∈ (Finset.range 86).filter fun q => q.Prime ∧ IsSemiprime (86 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_71, ?_⟩
    change IsSemiprime (86 - 71)
    rw [show 86 - 71 = 15 by norm_num]
    exact semi_15
  exact Finset.card_pos.mpr ⟨71, hmem⟩
private theorem pos_87 : 0 < a 87 := by
  have hmem : 83 ∈ (Finset.range 87).filter fun q => q.Prime ∧ IsSemiprime (87 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_83, ?_⟩
    change IsSemiprime (87 - 83)
    rw [show 87 - 83 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨83, hmem⟩
private theorem pos_88 : 0 < a 88 := by
  have hmem : 79 ∈ (Finset.range 88).filter fun q => q.Prime ∧ IsSemiprime (88 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_79, ?_⟩
    change IsSemiprime (88 - 79)
    rw [show 88 - 79 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨79, hmem⟩
private theorem pos_89 : 0 < a 89 := by
  have hmem : 83 ∈ (Finset.range 89).filter fun q => q.Prime ∧ IsSemiprime (89 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_83, ?_⟩
    change IsSemiprime (89 - 83)
    rw [show 89 - 83 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨83, hmem⟩
private theorem pos_90 : 0 < a 90 := by
  have hmem : 41 ∈ (Finset.range 90).filter fun q => q.Prime ∧ IsSemiprime (90 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_41, ?_⟩
    change IsSemiprime (90 - 41)
    rw [show 90 - 41 = 49 by norm_num]
    exact semi_49
  exact Finset.card_pos.mpr ⟨41, hmem⟩
private theorem pos_91 : 0 < a 91 := by
  have hmem : 53 ∈ (Finset.range 91).filter fun q => q.Prime ∧ IsSemiprime (91 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_53, ?_⟩
    change IsSemiprime (91 - 53)
    rw [show 91 - 53 = 38 by norm_num]
    exact semi_38
  exact Finset.card_pos.mpr ⟨53, hmem⟩
private theorem pos_92 : 0 < a 92 := by
  have hmem : 83 ∈ (Finset.range 92).filter fun q => q.Prime ∧ IsSemiprime (92 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_83, ?_⟩
    change IsSemiprime (92 - 83)
    rw [show 92 - 83 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨83, hmem⟩
private theorem pos_93 : 0 < a 93 := by
  have hmem : 89 ∈ (Finset.range 93).filter fun q => q.Prime ∧ IsSemiprime (93 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_89, ?_⟩
    change IsSemiprime (93 - 89)
    rw [show 93 - 89 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨89, hmem⟩
private theorem pos_94 : 0 < a 94 := by
  have hmem : 79 ∈ (Finset.range 94).filter fun q => q.Prime ∧ IsSemiprime (94 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_79, ?_⟩
    change IsSemiprime (94 - 79)
    rw [show 94 - 79 = 15 by norm_num]
    exact semi_15
  exact Finset.card_pos.mpr ⟨79, hmem⟩
private theorem pos_95 : 0 < a 95 := by
  have hmem : 89 ∈ (Finset.range 95).filter fun q => q.Prime ∧ IsSemiprime (95 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_89, ?_⟩
    change IsSemiprime (95 - 89)
    rw [show 95 - 89 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨89, hmem⟩
private theorem pos_96 : 0 < a 96 := by
  have hmem : 71 ∈ (Finset.range 96).filter fun q => q.Prime ∧ IsSemiprime (96 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_71, ?_⟩
    change IsSemiprime (96 - 71)
    rw [show 96 - 71 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨71, hmem⟩
private theorem pos_97 : 0 < a 97 := by
  have hmem : 83 ∈ (Finset.range 97).filter fun q => q.Prime ∧ IsSemiprime (97 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_83, ?_⟩
    change IsSemiprime (97 - 83)
    rw [show 97 - 83 = 14 by norm_num]
    exact semi_14
  exact Finset.card_pos.mpr ⟨83, hmem⟩
private theorem pos_98 : 0 < a 98 := by
  have hmem : 89 ∈ (Finset.range 98).filter fun q => q.Prime ∧ IsSemiprime (98 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_89, ?_⟩
    change IsSemiprime (98 - 89)
    rw [show 98 - 89 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨89, hmem⟩
private theorem pos_99 : 0 < a 99 := by
  have hmem : 89 ∈ (Finset.range 99).filter fun q => q.Prime ∧ IsSemiprime (99 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_89, ?_⟩
    change IsSemiprime (99 - 89)
    rw [show 99 - 89 = 10 by norm_num]
    exact semi_10
  exact Finset.card_pos.mpr ⟨89, hmem⟩
private theorem pos_100 : 0 < a 100 := by
  have hmem : 79 ∈ (Finset.range 100).filter fun q => q.Prime ∧ IsSemiprime (100 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_79, ?_⟩
    change IsSemiprime (100 - 79)
    rw [show 100 - 79 = 21 by norm_num]
    exact semi_21
  exact Finset.card_pos.mpr ⟨79, hmem⟩
private theorem pos_101 : 0 < a 101 := by
  have hmem : 97 ∈ (Finset.range 101).filter fun q => q.Prime ∧ IsSemiprime (101 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_97, ?_⟩
    change IsSemiprime (101 - 97)
    rw [show 101 - 97 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨97, hmem⟩
private theorem pos_102 : 0 < a 102 := by
  have hmem : 67 ∈ (Finset.range 102).filter fun q => q.Prime ∧ IsSemiprime (102 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_67, ?_⟩
    change IsSemiprime (102 - 67)
    rw [show 102 - 67 = 35 by norm_num]
    exact semi_35
  exact Finset.card_pos.mpr ⟨67, hmem⟩
private theorem pos_103 : 0 < a 103 := by
  have hmem : 97 ∈ (Finset.range 103).filter fun q => q.Prime ∧ IsSemiprime (103 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_97, ?_⟩
    change IsSemiprime (103 - 97)
    rw [show 103 - 97 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨97, hmem⟩
private theorem pos_104 : 0 < a 104 := by
  have hmem : 89 ∈ (Finset.range 104).filter fun q => q.Prime ∧ IsSemiprime (104 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_89, ?_⟩
    change IsSemiprime (104 - 89)
    rw [show 104 - 89 = 15 by norm_num]
    exact semi_15
  exact Finset.card_pos.mpr ⟨89, hmem⟩
private theorem pos_105 : 0 < a 105 := by
  have hmem : 101 ∈ (Finset.range 105).filter fun q => q.Prime ∧ IsSemiprime (105 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_101, ?_⟩
    change IsSemiprime (105 - 101)
    rw [show 105 - 101 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨101, hmem⟩
private theorem pos_106 : 0 < a 106 := by
  have hmem : 97 ∈ (Finset.range 106).filter fun q => q.Prime ∧ IsSemiprime (106 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_97, ?_⟩
    change IsSemiprime (106 - 97)
    rw [show 106 - 97 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨97, hmem⟩
private theorem pos_107 : 0 < a 107 := by
  have hmem : 103 ∈ (Finset.range 107).filter fun q => q.Prime ∧ IsSemiprime (107 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_103, ?_⟩
    change IsSemiprime (107 - 103)
    rw [show 107 - 103 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨103, hmem⟩
private theorem pos_108 : 0 < a 108 := by
  have hmem : 83 ∈ (Finset.range 108).filter fun q => q.Prime ∧ IsSemiprime (108 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_83, ?_⟩
    change IsSemiprime (108 - 83)
    rw [show 108 - 83 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨83, hmem⟩
private theorem pos_109 : 0 < a 109 := by
  have hmem : 103 ∈ (Finset.range 109).filter fun q => q.Prime ∧ IsSemiprime (109 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_103, ?_⟩
    change IsSemiprime (109 - 103)
    rw [show 109 - 103 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨103, hmem⟩
private theorem pos_110 : 0 < a 110 := by
  have hmem : 101 ∈ (Finset.range 110).filter fun q => q.Prime ∧ IsSemiprime (110 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_101, ?_⟩
    change IsSemiprime (110 - 101)
    rw [show 110 - 101 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨101, hmem⟩
private theorem pos_111 : 0 < a 111 := by
  have hmem : 107 ∈ (Finset.range 111).filter fun q => q.Prime ∧ IsSemiprime (111 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_107, ?_⟩
    change IsSemiprime (111 - 107)
    rw [show 111 - 107 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨107, hmem⟩
private theorem pos_112 : 0 < a 112 := by
  have hmem : 103 ∈ (Finset.range 112).filter fun q => q.Prime ∧ IsSemiprime (112 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_103, ?_⟩
    change IsSemiprime (112 - 103)
    rw [show 112 - 103 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨103, hmem⟩
private theorem pos_113 : 0 < a 113 := by
  have hmem : 109 ∈ (Finset.range 113).filter fun q => q.Prime ∧ IsSemiprime (113 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_109, ?_⟩
    change IsSemiprime (113 - 109)
    rw [show 113 - 109 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨109, hmem⟩
private theorem pos_114 : 0 < a 114 := by
  have hmem : 89 ∈ (Finset.range 114).filter fun q => q.Prime ∧ IsSemiprime (114 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_89, ?_⟩
    change IsSemiprime (114 - 89)
    rw [show 114 - 89 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨89, hmem⟩
private theorem pos_115 : 0 < a 115 := by
  have hmem : 109 ∈ (Finset.range 115).filter fun q => q.Prime ∧ IsSemiprime (115 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_109, ?_⟩
    change IsSemiprime (115 - 109)
    rw [show 115 - 109 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨109, hmem⟩
private theorem pos_116 : 0 < a 116 := by
  have hmem : 107 ∈ (Finset.range 116).filter fun q => q.Prime ∧ IsSemiprime (116 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_107, ?_⟩
    change IsSemiprime (116 - 107)
    rw [show 116 - 107 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨107, hmem⟩
private theorem pos_117 : 0 < a 117 := by
  have hmem : 113 ∈ (Finset.range 117).filter fun q => q.Prime ∧ IsSemiprime (117 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_113, ?_⟩
    change IsSemiprime (117 - 113)
    rw [show 117 - 113 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨113, hmem⟩
private theorem pos_118 : 0 < a 118 := by
  have hmem : 109 ∈ (Finset.range 118).filter fun q => q.Prime ∧ IsSemiprime (118 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_109, ?_⟩
    change IsSemiprime (118 - 109)
    rw [show 118 - 109 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨109, hmem⟩
private theorem pos_119 : 0 < a 119 := by
  have hmem : 113 ∈ (Finset.range 119).filter fun q => q.Prime ∧ IsSemiprime (119 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_113, ?_⟩
    change IsSemiprime (119 - 113)
    rw [show 119 - 113 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨113, hmem⟩
private theorem pos_120 : 0 < a 120 := by
  have hmem : 71 ∈ (Finset.range 120).filter fun q => q.Prime ∧ IsSemiprime (120 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_71, ?_⟩
    change IsSemiprime (120 - 71)
    rw [show 120 - 71 = 49 by norm_num]
    exact semi_49
  exact Finset.card_pos.mpr ⟨71, hmem⟩
private theorem pos_121 : 0 < a 121 := by
  have hmem : 107 ∈ (Finset.range 121).filter fun q => q.Prime ∧ IsSemiprime (121 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_107, ?_⟩
    change IsSemiprime (121 - 107)
    rw [show 121 - 107 = 14 by norm_num]
    exact semi_14
  exact Finset.card_pos.mpr ⟨107, hmem⟩
private theorem pos_122 : 0 < a 122 := by
  have hmem : 113 ∈ (Finset.range 122).filter fun q => q.Prime ∧ IsSemiprime (122 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_113, ?_⟩
    change IsSemiprime (122 - 113)
    rw [show 122 - 113 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨113, hmem⟩
private theorem pos_123 : 0 < a 123 := by
  have hmem : 113 ∈ (Finset.range 123).filter fun q => q.Prime ∧ IsSemiprime (123 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_113, ?_⟩
    change IsSemiprime (123 - 113)
    rw [show 123 - 113 = 10 by norm_num]
    exact semi_10
  exact Finset.card_pos.mpr ⟨113, hmem⟩
private theorem pos_124 : 0 < a 124 := by
  have hmem : 109 ∈ (Finset.range 124).filter fun q => q.Prime ∧ IsSemiprime (124 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_109, ?_⟩
    change IsSemiprime (124 - 109)
    rw [show 124 - 109 = 15 by norm_num]
    exact semi_15
  exact Finset.card_pos.mpr ⟨109, hmem⟩
private theorem pos_125 : 0 < a 125 := by
  have hmem : 103 ∈ (Finset.range 125).filter fun q => q.Prime ∧ IsSemiprime (125 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_103, ?_⟩
    change IsSemiprime (125 - 103)
    rw [show 125 - 103 = 22 by norm_num]
    exact semi_22
  exact Finset.card_pos.mpr ⟨103, hmem⟩
private theorem pos_126 : 0 < a 126 := by
  have hmem : 101 ∈ (Finset.range 126).filter fun q => q.Prime ∧ IsSemiprime (126 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_101, ?_⟩
    change IsSemiprime (126 - 101)
    rw [show 126 - 101 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨101, hmem⟩
private theorem pos_127 : 0 < a 127 := by
  have hmem : 113 ∈ (Finset.range 127).filter fun q => q.Prime ∧ IsSemiprime (127 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_113, ?_⟩
    change IsSemiprime (127 - 113)
    rw [show 127 - 113 = 14 by norm_num]
    exact semi_14
  exact Finset.card_pos.mpr ⟨113, hmem⟩
private theorem pos_128 : 0 < a 128 := by
  have hmem : 113 ∈ (Finset.range 128).filter fun q => q.Prime ∧ IsSemiprime (128 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_113, ?_⟩
    change IsSemiprime (128 - 113)
    rw [show 128 - 113 = 15 by norm_num]
    exact semi_15
  exact Finset.card_pos.mpr ⟨113, hmem⟩
private theorem pos_129 : 0 < a 129 := by
  have hmem : 107 ∈ (Finset.range 129).filter fun q => q.Prime ∧ IsSemiprime (129 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_107, ?_⟩
    change IsSemiprime (129 - 107)
    rw [show 129 - 107 = 22 by norm_num]
    exact semi_22
  exact Finset.card_pos.mpr ⟨107, hmem⟩
private theorem pos_130 : 0 < a 130 := by
  have hmem : 109 ∈ (Finset.range 130).filter fun q => q.Prime ∧ IsSemiprime (130 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_109, ?_⟩
    change IsSemiprime (130 - 109)
    rw [show 130 - 109 = 21 by norm_num]
    exact semi_21
  exact Finset.card_pos.mpr ⟨109, hmem⟩
private theorem pos_131 : 0 < a 131 := by
  have hmem : 127 ∈ (Finset.range 131).filter fun q => q.Prime ∧ IsSemiprime (131 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_127, ?_⟩
    change IsSemiprime (131 - 127)
    rw [show 131 - 127 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨127, hmem⟩
private theorem pos_132 : 0 < a 132 := by
  have hmem : 107 ∈ (Finset.range 132).filter fun q => q.Prime ∧ IsSemiprime (132 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_107, ?_⟩
    change IsSemiprime (132 - 107)
    rw [show 132 - 107 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨107, hmem⟩
private theorem pos_133 : 0 < a 133 := by
  have hmem : 127 ∈ (Finset.range 133).filter fun q => q.Prime ∧ IsSemiprime (133 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_127, ?_⟩
    change IsSemiprime (133 - 127)
    rw [show 133 - 127 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨127, hmem⟩
private theorem pos_134 : 0 < a 134 := by
  have hmem : 113 ∈ (Finset.range 134).filter fun q => q.Prime ∧ IsSemiprime (134 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_113, ?_⟩
    change IsSemiprime (134 - 113)
    rw [show 134 - 113 = 21 by norm_num]
    exact semi_21
  exact Finset.card_pos.mpr ⟨113, hmem⟩
private theorem pos_135 : 0 < a 135 := by
  have hmem : 131 ∈ (Finset.range 135).filter fun q => q.Prime ∧ IsSemiprime (135 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_131, ?_⟩
    change IsSemiprime (135 - 131)
    rw [show 135 - 131 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨131, hmem⟩
private theorem pos_136 : 0 < a 136 := by
  have hmem : 127 ∈ (Finset.range 136).filter fun q => q.Prime ∧ IsSemiprime (136 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_127, ?_⟩
    change IsSemiprime (136 - 127)
    rw [show 136 - 127 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨127, hmem⟩
private theorem pos_137 : 0 < a 137 := by
  have hmem : 131 ∈ (Finset.range 137).filter fun q => q.Prime ∧ IsSemiprime (137 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_131, ?_⟩
    change IsSemiprime (137 - 131)
    rw [show 137 - 131 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨131, hmem⟩
private theorem pos_138 : 0 < a 138 := by
  have hmem : 113 ∈ (Finset.range 138).filter fun q => q.Prime ∧ IsSemiprime (138 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_113, ?_⟩
    change IsSemiprime (138 - 113)
    rw [show 138 - 113 = 25 by norm_num]
    exact semi_25
  exact Finset.card_pos.mpr ⟨113, hmem⟩
private theorem pos_139 : 0 < a 139 := by
  have hmem : 113 ∈ (Finset.range 139).filter fun q => q.Prime ∧ IsSemiprime (139 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_113, ?_⟩
    change IsSemiprime (139 - 113)
    rw [show 139 - 113 = 26 by norm_num]
    exact semi_26
  exact Finset.card_pos.mpr ⟨113, hmem⟩
private theorem pos_140 : 0 < a 140 := by
  have hmem : 131 ∈ (Finset.range 140).filter fun q => q.Prime ∧ IsSemiprime (140 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_131, ?_⟩
    change IsSemiprime (140 - 131)
    rw [show 140 - 131 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨131, hmem⟩
private theorem pos_141 : 0 < a 141 := by
  have hmem : 137 ∈ (Finset.range 141).filter fun q => q.Prime ∧ IsSemiprime (141 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_137, ?_⟩
    change IsSemiprime (141 - 137)
    rw [show 141 - 137 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨137, hmem⟩
private theorem pos_142 : 0 < a 142 := by
  have hmem : 127 ∈ (Finset.range 142).filter fun q => q.Prime ∧ IsSemiprime (142 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_127, ?_⟩
    change IsSemiprime (142 - 127)
    rw [show 142 - 127 = 15 by norm_num]
    exact semi_15
  exact Finset.card_pos.mpr ⟨127, hmem⟩
private theorem pos_143 : 0 < a 143 := by
  have hmem : 139 ∈ (Finset.range 143).filter fun q => q.Prime ∧ IsSemiprime (143 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_139, ?_⟩
    change IsSemiprime (143 - 139)
    rw [show 143 - 139 = 4 by norm_num]
    exact semi_4
  exact Finset.card_pos.mpr ⟨139, hmem⟩
private theorem pos_144 : 0 < a 144 := by
  have hmem : 109 ∈ (Finset.range 144).filter fun q => q.Prime ∧ IsSemiprime (144 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_109, ?_⟩
    change IsSemiprime (144 - 109)
    rw [show 144 - 109 = 35 by norm_num]
    exact semi_35
  exact Finset.card_pos.mpr ⟨109, hmem⟩
private theorem pos_145 : 0 < a 145 := by
  have hmem : 139 ∈ (Finset.range 145).filter fun q => q.Prime ∧ IsSemiprime (145 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_139, ?_⟩
    change IsSemiprime (145 - 139)
    rw [show 145 - 139 = 6 by norm_num]
    exact semi_6
  exact Finset.card_pos.mpr ⟨139, hmem⟩
private theorem pos_146 : 0 < a 146 := by
  have hmem : 137 ∈ (Finset.range 146).filter fun q => q.Prime ∧ IsSemiprime (146 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_137, ?_⟩
    change IsSemiprime (146 - 137)
    rw [show 146 - 137 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨137, hmem⟩
private theorem pos_147 : 0 < a 147 := by
  have hmem : 137 ∈ (Finset.range 147).filter fun q => q.Prime ∧ IsSemiprime (147 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_137, ?_⟩
    change IsSemiprime (147 - 137)
    rw [show 147 - 137 = 10 by norm_num]
    exact semi_10
  exact Finset.card_pos.mpr ⟨137, hmem⟩
private theorem pos_148 : 0 < a 148 := by
  have hmem : 139 ∈ (Finset.range 148).filter fun q => q.Prime ∧ IsSemiprime (148 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_139, ?_⟩
    change IsSemiprime (148 - 139)
    rw [show 148 - 139 = 9 by norm_num]
    exact semi_9
  exact Finset.card_pos.mpr ⟨139, hmem⟩
private theorem pos_149 : 0 < a 149 := by
  have hmem : 139 ∈ (Finset.range 149).filter fun q => q.Prime ∧ IsSemiprime (149 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_139, ?_⟩
    change IsSemiprime (149 - 139)
    rw [show 149 - 139 = 10 by norm_num]
    exact semi_10
  exact Finset.card_pos.mpr ⟨139, hmem⟩
private theorem pos_150 : 0 < a 150 := by
  have hmem : 101 ∈ (Finset.range 150).filter fun q => q.Prime ∧ IsSemiprime (150 - q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), prime_101, ?_⟩
    change IsSemiprime (150 - 101)
    rw [show 150 - 101 = 49 by norm_num]
    exact semi_49
  exact Finset.card_pos.mpr ⟨101, hmem⟩

private theorem pos_block_51_70 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 70) :
    0 < a n := by
  interval_cases n
  · exact pos_51
  · exact pos_52
  · exact pos_53
  · exact pos_54
  · exact pos_55
  · exact pos_56
  · exact pos_57
  · exact pos_58
  · exact pos_59
  · exact pos_60
  · exact pos_61
  · exact pos_62
  · exact pos_63
  · exact pos_64
  · exact pos_65
  · exact pos_66
  · exact pos_67
  · exact pos_68
  · exact pos_69
  · exact pos_70
private theorem pos_block_71_90 (n : ℕ) (hlo : 71 ≤ n) (hhi : n ≤ 90) :
    0 < a n := by
  interval_cases n
  · exact pos_71
  · exact pos_72
  · exact pos_73
  · exact pos_74
  · exact pos_75
  · exact pos_76
  · exact pos_77
  · exact pos_78
  · exact pos_79
  · exact pos_80
  · exact pos_81
  · exact pos_82
  · exact pos_83
  · exact pos_84
  · exact pos_85
  · exact pos_86
  · exact pos_87
  · exact pos_88
  · exact pos_89
  · exact pos_90
private theorem pos_block_91_110 (n : ℕ) (hlo : 91 ≤ n) (hhi : n ≤ 110) :
    0 < a n := by
  interval_cases n
  · exact pos_91
  · exact pos_92
  · exact pos_93
  · exact pos_94
  · exact pos_95
  · exact pos_96
  · exact pos_97
  · exact pos_98
  · exact pos_99
  · exact pos_100
  · exact pos_101
  · exact pos_102
  · exact pos_103
  · exact pos_104
  · exact pos_105
  · exact pos_106
  · exact pos_107
  · exact pos_108
  · exact pos_109
  · exact pos_110
private theorem pos_block_111_130 (n : ℕ) (hlo : 111 ≤ n) (hhi : n ≤ 130) :
    0 < a n := by
  interval_cases n
  · exact pos_111
  · exact pos_112
  · exact pos_113
  · exact pos_114
  · exact pos_115
  · exact pos_116
  · exact pos_117
  · exact pos_118
  · exact pos_119
  · exact pos_120
  · exact pos_121
  · exact pos_122
  · exact pos_123
  · exact pos_124
  · exact pos_125
  · exact pos_126
  · exact pos_127
  · exact pos_128
  · exact pos_129
  · exact pos_130
private theorem pos_block_131_150 (n : ℕ) (hlo : 131 ≤ n) (hhi : n ≤ 150) :
    0 < a n := by
  interval_cases n
  · exact pos_131
  · exact pos_132
  · exact pos_133
  · exact pos_134
  · exact pos_135
  · exact pos_136
  · exact pos_137
  · exact pos_138
  · exact pos_139
  · exact pos_140
  · exact pos_141
  · exact pos_142
  · exact pos_143
  · exact pos_144
  · exact pos_145
  · exact pos_146
  · exact pos_147
  · exact pos_148
  · exact pos_149
  · exact pos_150

private theorem pos_of_range {n : ℕ} (hn : 50 < n) (hN : n ≤ 150) :
    0 < a n := by
  have hlo : 51 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 150 := hN
  rcases Nat.lt_or_ge n 71 with hcut71 | hcut71
  · exact pos_block_51_70 n hlo (Nat.lt_succ_iff.mp hcut71)
  rcases Nat.lt_or_ge n 91 with hcut91 | hcut91
  · exact pos_block_71_90 n hcut71 (Nat.lt_succ_iff.mp hcut91)
  rcases Nat.lt_or_ge n 111 with hcut111 | hcut111
  · exact pos_block_91_110 n hcut91 (Nat.lt_succ_iff.mp hcut111)
  rcases Nat.lt_or_ge n 131 with hcut131 | hcut131
  · exact pos_block_111_130 n hcut111 (Nat.lt_succ_iff.mp hcut131)
  exact pos_block_131_150 n hcut131 hhi

/-- a n > 0 for every n in (50, 150]. -/
def H1 : Prop := ∀ n : ℕ, 50 < n → n ≤ 150 → 10 < n → 0 < a n

/-- a n > 0 for every n > 150. -/
def H2 : Prop := ∀ n : ℕ, 150 < n → 10 < n → 0 < a n

theorem H1_holds : H1 := by
  intro n hn hN _
  exact pos_of_range hn hN

theorem main : H1 → H2 → OMA.R_oeis_a100949_R1.H2 := by
  intro h1 h2 n hn hn10
  rcases le_or_gt n 150 with hN | hN
  · exact h1 n hn hN hn10
  · exact h2 n hN hn10

end OMA.R_oeis_a100949_R1_H2_R1
