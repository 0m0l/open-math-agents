import OMAReductions.R_oeis_a116943_R1
import Mathlib

/-
  For every n with 48 < n ≤ 100, the base-5 expansion of 2^n has at least one digit 4
  or a non-final digit 3, so a n > 0. The leftover is the same claim for every n > 100.
-/

namespace OMA.R_oeis_a116943_R1_H2_R1

open OMA.S_oeis_a116943

private theorem pos_49 : 0 < a 49 := by
  unfold a
  decide
private theorem pos_50 : 0 < a 50 := by
  unfold a
  decide
private theorem pos_51 : 0 < a 51 := by
  unfold a
  decide
private theorem pos_52 : 0 < a 52 := by
  unfold a
  decide
private theorem pos_53 : 0 < a 53 := by
  unfold a
  decide
private theorem pos_54 : 0 < a 54 := by
  unfold a
  decide
private theorem pos_55 : 0 < a 55 := by
  unfold a
  decide
private theorem pos_56 : 0 < a 56 := by
  unfold a
  decide
private theorem pos_57 : 0 < a 57 := by
  unfold a
  decide
private theorem pos_58 : 0 < a 58 := by
  unfold a
  decide
private theorem pos_59 : 0 < a 59 := by
  unfold a
  decide
private theorem pos_60 : 0 < a 60 := by
  unfold a
  decide
private theorem pos_61 : 0 < a 61 := by
  unfold a
  decide
private theorem pos_62 : 0 < a 62 := by
  unfold a
  decide
private theorem pos_63 : 0 < a 63 := by
  unfold a
  decide
private theorem pos_64 : 0 < a 64 := by
  unfold a
  decide
private theorem pos_65 : 0 < a 65 := by
  unfold a
  decide
private theorem pos_66 : 0 < a 66 := by
  unfold a
  decide
private theorem pos_67 : 0 < a 67 := by
  unfold a
  decide
private theorem pos_68 : 0 < a 68 := by
  unfold a
  decide
private theorem pos_69 : 0 < a 69 := by
  unfold a
  decide
private theorem pos_70 : 0 < a 70 := by
  unfold a
  decide
private theorem pos_71 : 0 < a 71 := by
  unfold a
  decide
private theorem pos_72 : 0 < a 72 := by
  unfold a
  decide
private theorem pos_73 : 0 < a 73 := by
  unfold a
  decide
private theorem pos_74 : 0 < a 74 := by
  unfold a
  decide
private theorem pos_75 : 0 < a 75 := by
  unfold a
  decide
private theorem pos_76 : 0 < a 76 := by
  unfold a
  decide
private theorem pos_77 : 0 < a 77 := by
  unfold a
  decide
private theorem pos_78 : 0 < a 78 := by
  unfold a
  decide
private theorem pos_79 : 0 < a 79 := by
  unfold a
  decide
private theorem pos_80 : 0 < a 80 := by
  unfold a
  decide
private theorem pos_81 : 0 < a 81 := by
  unfold a
  decide
private theorem pos_82 : 0 < a 82 := by
  unfold a
  decide
private theorem pos_83 : 0 < a 83 := by
  unfold a
  decide
private theorem pos_84 : 0 < a 84 := by
  unfold a
  decide
private theorem pos_85 : 0 < a 85 := by
  unfold a
  decide
private theorem pos_86 : 0 < a 86 := by
  unfold a
  decide
private theorem pos_87 : 0 < a 87 := by
  unfold a
  decide
private theorem pos_88 : 0 < a 88 := by
  unfold a
  decide
private theorem pos_89 : 0 < a 89 := by
  unfold a
  decide
private theorem pos_90 : 0 < a 90 := by
  unfold a
  decide
private theorem pos_91 : 0 < a 91 := by
  unfold a
  decide
private theorem pos_92 : 0 < a 92 := by
  unfold a
  decide
private theorem pos_93 : 0 < a 93 := by
  unfold a
  decide
private theorem pos_94 : 0 < a 94 := by
  unfold a
  decide
private theorem pos_95 : 0 < a 95 := by
  unfold a
  decide
private theorem pos_96 : 0 < a 96 := by
  unfold a
  decide
private theorem pos_97 : 0 < a 97 := by
  unfold a
  decide
private theorem pos_98 : 0 < a 98 := by
  unfold a
  decide
private theorem pos_99 : 0 < a 99 := by
  unfold a
  decide
private theorem pos_100 : 0 < a 100 := by
  unfold a
  decide

private theorem pos_block_49_68 (n : ℕ) (hlo : 49 ≤ n) (hhi : n ≤ 68) :
    0 < a n := by
  interval_cases n
  · exact pos_49
  · exact pos_50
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
private theorem pos_block_69_88 (n : ℕ) (hlo : 69 ≤ n) (hhi : n ≤ 88) :
    0 < a n := by
  interval_cases n
  · exact pos_69
  · exact pos_70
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
private theorem pos_block_89_100 (n : ℕ) (hlo : 89 ≤ n) (hhi : n ≤ 100) :
    0 < a n := by
  interval_cases n
  · exact pos_89
  · exact pos_90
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

private theorem pos_of_range {n : ℕ} (hn : 48 < n) (hN : n ≤ 100) :
    0 < a n := by
  have hlo : 49 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 100 := hN
  rcases Nat.lt_or_ge n 69 with hcut69 | hcut69
  · exact pos_block_49_68 n hlo (Nat.lt_succ_iff.mp hcut69)
  rcases Nat.lt_or_ge n 89 with hcut89 | hcut89
  · exact pos_block_69_88 n hcut69 (Nat.lt_succ_iff.mp hcut89)
  exact pos_block_89_100 n hcut89 hhi

/-- a n > 0 for every n in (48, 100]. -/
def H1 : Prop := ∀ n : ℕ, 48 < n → n ≤ 100 → 9 ≤ n → 0 < a n

/-- a n > 0 for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 9 ≤ n → 0 < a n

theorem H1_holds : H1 := by
  intro n hn hN _
  exact pos_of_range hn hN

theorem main : H1 → H2 → OMA.R_oeis_a116943_R1.H2 := by
  intro h1 h2 n hn hn9
  rcases le_or_gt n 100 with hN | hN
  · exact h1 n hn hN hn9
  · exact h2 n hN hn9

end OMA.R_oeis_a116943_R1_H2_R1
