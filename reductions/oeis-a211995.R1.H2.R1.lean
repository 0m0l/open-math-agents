import OMAReductions.R_oeis_a211995_R1
import Mathlib

/-
  For every n with 42 < n ≤ 80, floor(7^n / 2^n) is not divisible by 2^n, so a n > 0.
  The leftover is the same claim for every n > 80.
-/

namespace OMA.R_oeis_a211995_R1_H2_R1

open OMA.S_oeis_a211995

private theorem pos_43 : 0 < a 43 := by
  unfold a
  decide
private theorem pos_44 : 0 < a 44 := by
  unfold a
  decide
private theorem pos_45 : 0 < a 45 := by
  unfold a
  decide
private theorem pos_46 : 0 < a 46 := by
  unfold a
  decide
private theorem pos_47 : 0 < a 47 := by
  unfold a
  decide
private theorem pos_48 : 0 < a 48 := by
  unfold a
  decide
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

private theorem pos_block_43_62 (n : ℕ) (hlo : 43 ≤ n) (hhi : n ≤ 62) :
    0 < a n := by
  interval_cases n
  · exact pos_43
  · exact pos_44
  · exact pos_45
  · exact pos_46
  · exact pos_47
  · exact pos_48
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
private theorem pos_block_63_80 (n : ℕ) (hlo : 63 ≤ n) (hhi : n ≤ 80) :
    0 < a n := by
  interval_cases n
  · exact pos_63
  · exact pos_64
  · exact pos_65
  · exact pos_66
  · exact pos_67
  · exact pos_68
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

private theorem pos_of_range {n : ℕ} (hn : 42 < n) (hN : n ≤ 80) :
    0 < a n := by
  have hlo : 43 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 80 := hN
  rcases Nat.lt_or_ge n 63 with hcut63 | hcut63
  · exact pos_block_43_62 n hlo (Nat.lt_succ_iff.mp hcut63)
  exact pos_block_63_80 n hcut63 hhi

/-- a n > 0 for every n in (42, 80]. -/
def H1 : Prop := ∀ n : ℕ, 42 < n → n ≤ 80 → 2 < n → 0 < a n

/-- a n > 0 for every n > 80. -/
def H2 : Prop := ∀ n : ℕ, 80 < n → 2 < n → 0 < a n

theorem H1_holds : H1 := by
  intro n hn hN _
  exact pos_of_range hn hN

theorem main : H1 → H2 → OMA.R_oeis_a211995_R1.H2 := by
  intro h1 h2 n hn hn2
  rcases le_or_gt n 80 with hN | hN
  · exact h1 n hn hN hn2
  · exact h2 n hN hn2

end OMA.R_oeis_a211995_R1_H2_R1
