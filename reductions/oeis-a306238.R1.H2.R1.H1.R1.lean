import OMAReductions.R_oeis_a306238_R1_H2_R1
import Mathlib

/-
  For every 13 ≤ n ≤ 80 there is an explicit j ≤ 3n such that n! / j is odd.
  The leftover claim is the same existence statement for every n > 80.
-/

namespace OMA.R_oeis_a306238_R1_H2_R1_H1_R1

private theorem odd_quot_13 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 13 ∧ Odd (Nat.factorial 13 / j) :=
  ⟨17, by decide, by decide, by decide⟩
private theorem odd_quot_14 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 14 ∧ Odd (Nat.factorial 14 / j) :=
  ⟨19, by decide, by decide, by decide⟩
private theorem odd_quot_15 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 15 ∧ Odd (Nat.factorial 15 / j) :=
  ⟨17, by decide, by decide, by decide⟩
private theorem odd_quot_16 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 16 ∧ Odd (Nat.factorial 16 / j) :=
  ⟨19, by decide, by decide, by decide⟩
private theorem odd_quot_17 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 17 ∧ Odd (Nat.factorial 17 / j) :=
  ⟨19, by decide, by decide, by decide⟩
private theorem odd_quot_18 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 18 ∧ Odd (Nat.factorial 18 / j) :=
  ⟨31, by decide, by decide, by decide⟩
private theorem odd_quot_19 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 19 ∧ Odd (Nat.factorial 19 / j) :=
  ⟨41, by decide, by decide, by decide⟩
private theorem odd_quot_20 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 20 ∧ Odd (Nat.factorial 20 / j) :=
  ⟨23, by decide, by decide, by decide⟩
private theorem odd_quot_21 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 21 ∧ Odd (Nat.factorial 21 / j) :=
  ⟨23, by decide, by decide, by decide⟩
private theorem odd_quot_22 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 22 ∧ Odd (Nat.factorial 22 / j) :=
  ⟨31, by decide, by decide, by decide⟩
private theorem odd_quot_23 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 23 ∧ Odd (Nat.factorial 23 / j) :=
  ⟨31, by decide, by decide, by decide⟩
private theorem odd_quot_24 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 24 ∧ Odd (Nat.factorial 24 / j) :=
  ⟨37, by decide, by decide, by decide⟩
private theorem odd_quot_25 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 25 ∧ Odd (Nat.factorial 25 / j) :=
  ⟨29, by decide, by decide, by decide⟩
private theorem odd_quot_26 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 26 ∧ Odd (Nat.factorial 26 / j) :=
  ⟨31, by decide, by decide, by decide⟩
private theorem odd_quot_27 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 27 ∧ Odd (Nat.factorial 27 / j) :=
  ⟨29, by decide, by decide, by decide⟩
private theorem odd_quot_28 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 28 ∧ Odd (Nat.factorial 28 / j) :=
  ⟨31, by decide, by decide, by decide⟩
private theorem odd_quot_29 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 29 ∧ Odd (Nat.factorial 29 / j) :=
  ⟨31, by decide, by decide, by decide⟩
private theorem odd_quot_30 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 30 ∧ Odd (Nat.factorial 30 / j) :=
  ⟨37, by decide, by decide, by decide⟩
private theorem odd_quot_31 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 31 ∧ Odd (Nat.factorial 31 / j) :=
  ⟨37, by decide, by decide, by decide⟩
private theorem odd_quot_32 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 32 ∧ Odd (Nat.factorial 32 / j) :=
  ⟨53, by decide, by decide, by decide⟩
private theorem odd_quot_33 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 33 ∧ Odd (Nat.factorial 33 / j) :=
  ⟨37, by decide, by decide, by decide⟩
private theorem odd_quot_34 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 34 ∧ Odd (Nat.factorial 34 / j) :=
  ⟨53, by decide, by decide, by decide⟩
private theorem odd_quot_35 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 35 ∧ Odd (Nat.factorial 35 / j) :=
  ⟨37, by decide, by decide, by decide⟩
private theorem odd_quot_36 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 36 ∧ Odd (Nat.factorial 36 / j) :=
  ⟨41, by decide, by decide, by decide⟩
private theorem odd_quot_37 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 37 ∧ Odd (Nat.factorial 37 / j) :=
  ⟨41, by decide, by decide, by decide⟩
private theorem odd_quot_38 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 38 ∧ Odd (Nat.factorial 38 / j) :=
  ⟨61, by decide, by decide, by decide⟩
private theorem odd_quot_39 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 39 ∧ Odd (Nat.factorial 39 / j) :=
  ⟨41, by decide, by decide, by decide⟩
private theorem odd_quot_40 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 40 ∧ Odd (Nat.factorial 40 / j) :=
  ⟨43, by decide, by decide, by decide⟩
private theorem odd_quot_41 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 41 ∧ Odd (Nat.factorial 41 / j) :=
  ⟨43, by decide, by decide, by decide⟩
private theorem odd_quot_42 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 42 ∧ Odd (Nat.factorial 42 / j) :=
  ⟨47, by decide, by decide, by decide⟩
private theorem odd_quot_43 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 43 ∧ Odd (Nat.factorial 43 / j) :=
  ⟨61, by decide, by decide, by decide⟩
private theorem odd_quot_44 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 44 ∧ Odd (Nat.factorial 44 / j) :=
  ⟨47, by decide, by decide, by decide⟩
private theorem odd_quot_45 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 45 ∧ Odd (Nat.factorial 45 / j) :=
  ⟨47, by decide, by decide, by decide⟩
private theorem odd_quot_46 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 46 ∧ Odd (Nat.factorial 46 / j) :=
  ⟨53, by decide, by decide, by decide⟩
private theorem odd_quot_47 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 47 ∧ Odd (Nat.factorial 47 / j) :=
  ⟨53, by decide, by decide, by decide⟩
private theorem odd_quot_48 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 48 ∧ Odd (Nat.factorial 48 / j) :=
  ⟨53, by decide, by decide, by decide⟩
private theorem odd_quot_49 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 49 ∧ Odd (Nat.factorial 49 / j) :=
  ⟨53, by decide, by decide, by decide⟩
private theorem odd_quot_50 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 50 ∧ Odd (Nat.factorial 50 / j) :=
  ⟨59, by decide, by decide, by decide⟩
private theorem odd_quot_51 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 51 ∧ Odd (Nat.factorial 51 / j) :=
  ⟨53, by decide, by decide, by decide⟩
private theorem odd_quot_52 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 52 ∧ Odd (Nat.factorial 52 / j) :=
  ⟨61, by decide, by decide, by decide⟩
private theorem odd_quot_53 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 53 ∧ Odd (Nat.factorial 53 / j) :=
  ⟨61, by decide, by decide, by decide⟩
private theorem odd_quot_54 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 54 ∧ Odd (Nat.factorial 54 / j) :=
  ⟨59, by decide, by decide, by decide⟩
private theorem odd_quot_55 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 55 ∧ Odd (Nat.factorial 55 / j) :=
  ⟨67, by decide, by decide, by decide⟩
private theorem odd_quot_56 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 56 ∧ Odd (Nat.factorial 56 / j) :=
  ⟨59, by decide, by decide, by decide⟩
private theorem odd_quot_57 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 57 ∧ Odd (Nat.factorial 57 / j) :=
  ⟨59, by decide, by decide, by decide⟩
private theorem odd_quot_58 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 58 ∧ Odd (Nat.factorial 58 / j) :=
  ⟨83, by decide, by decide, by decide⟩
private theorem odd_quot_59 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 59 ∧ Odd (Nat.factorial 59 / j) :=
  ⟨61, by decide, by decide, by decide⟩
private theorem odd_quot_60 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 60 ∧ Odd (Nat.factorial 60 / j) :=
  ⟨73, by decide, by decide, by decide⟩
private theorem odd_quot_61 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 61 ∧ Odd (Nat.factorial 61 / j) :=
  ⟨67, by decide, by decide, by decide⟩
private theorem odd_quot_62 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 62 ∧ Odd (Nat.factorial 62 / j) :=
  ⟨67, by decide, by decide, by decide⟩
private theorem odd_quot_63 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 63 ∧ Odd (Nat.factorial 63 / j) :=
  ⟨89, by decide, by decide, by decide⟩
private theorem odd_quot_64 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 64 ∧ Odd (Nat.factorial 64 / j) :=
  ⟨67, by decide, by decide, by decide⟩
private theorem odd_quot_65 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 65 ∧ Odd (Nat.factorial 65 / j) :=
  ⟨67, by decide, by decide, by decide⟩
private theorem odd_quot_66 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 66 ∧ Odd (Nat.factorial 66 / j) :=
  ⟨83, by decide, by decide, by decide⟩
private theorem odd_quot_67 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 67 ∧ Odd (Nat.factorial 67 / j) :=
  ⟨79, by decide, by decide, by decide⟩
private theorem odd_quot_68 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 68 ∧ Odd (Nat.factorial 68 / j) :=
  ⟨71, by decide, by decide, by decide⟩
private theorem odd_quot_69 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 69 ∧ Odd (Nat.factorial 69 / j) :=
  ⟨71, by decide, by decide, by decide⟩
private theorem odd_quot_70 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 70 ∧ Odd (Nat.factorial 70 / j) :=
  ⟨83, by decide, by decide, by decide⟩
private theorem odd_quot_71 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 71 ∧ Odd (Nat.factorial 71 / j) :=
  ⟨73, by decide, by decide, by decide⟩
private theorem odd_quot_72 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 72 ∧ Odd (Nat.factorial 72 / j) :=
  ⟨79, by decide, by decide, by decide⟩
private theorem odd_quot_73 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 73 ∧ Odd (Nat.factorial 73 / j) :=
  ⟨79, by decide, by decide, by decide⟩
private theorem odd_quot_74 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 74 ∧ Odd (Nat.factorial 74 / j) :=
  ⟨79, by decide, by decide, by decide⟩
private theorem odd_quot_75 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 75 ∧ Odd (Nat.factorial 75 / j) :=
  ⟨89, by decide, by decide, by decide⟩
private theorem odd_quot_76 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 76 ∧ Odd (Nat.factorial 76 / j) :=
  ⟨79, by decide, by decide, by decide⟩
private theorem odd_quot_77 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 77 ∧ Odd (Nat.factorial 77 / j) :=
  ⟨79, by decide, by decide, by decide⟩
private theorem odd_quot_78 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 78 ∧ Odd (Nat.factorial 78 / j) :=
  ⟨89, by decide, by decide, by decide⟩
private theorem odd_quot_79 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 79 ∧ Odd (Nat.factorial 79 / j) :=
  ⟨89, by decide, by decide, by decide⟩
private theorem odd_quot_80 : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * 80 ∧ Odd (Nat.factorial 80 / j) :=
  ⟨83, by decide, by decide, by decide⟩

private theorem odd_quot_upto_80 {n : ℕ} (h13 : 13 ≤ n) (h80 : n ≤ 80) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * n ∧ Odd (Nat.factorial n / j) := by
  interval_cases n
  · exact odd_quot_13
  · exact odd_quot_14
  · exact odd_quot_15
  · exact odd_quot_16
  · exact odd_quot_17
  · exact odd_quot_18
  · exact odd_quot_19
  · exact odd_quot_20
  · exact odd_quot_21
  · exact odd_quot_22
  · exact odd_quot_23
  · exact odd_quot_24
  · exact odd_quot_25
  · exact odd_quot_26
  · exact odd_quot_27
  · exact odd_quot_28
  · exact odd_quot_29
  · exact odd_quot_30
  · exact odd_quot_31
  · exact odd_quot_32
  · exact odd_quot_33
  · exact odd_quot_34
  · exact odd_quot_35
  · exact odd_quot_36
  · exact odd_quot_37
  · exact odd_quot_38
  · exact odd_quot_39
  · exact odd_quot_40
  · exact odd_quot_41
  · exact odd_quot_42
  · exact odd_quot_43
  · exact odd_quot_44
  · exact odd_quot_45
  · exact odd_quot_46
  · exact odd_quot_47
  · exact odd_quot_48
  · exact odd_quot_49
  · exact odd_quot_50
  · exact odd_quot_51
  · exact odd_quot_52
  · exact odd_quot_53
  · exact odd_quot_54
  · exact odd_quot_55
  · exact odd_quot_56
  · exact odd_quot_57
  · exact odd_quot_58
  · exact odd_quot_59
  · exact odd_quot_60
  · exact odd_quot_61
  · exact odd_quot_62
  · exact odd_quot_63
  · exact odd_quot_64
  · exact odd_quot_65
  · exact odd_quot_66
  · exact odd_quot_67
  · exact odd_quot_68
  · exact odd_quot_69
  · exact odd_quot_70
  · exact odd_quot_71
  · exact odd_quot_72
  · exact odd_quot_73
  · exact odd_quot_74
  · exact odd_quot_75
  · exact odd_quot_76
  · exact odd_quot_77
  · exact odd_quot_78
  · exact odd_quot_79
  · exact odd_quot_80

/-- Every n with 13 ≤ n ≤ 80 has an odd factorial quotient at most 3n. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 80 → ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * n ∧ Odd (Nat.factorial n / j)

/-- Every n > 80 has an odd factorial quotient at most 3n. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 < n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * n ∧ Odd (Nat.factorial n / j)

theorem H1_holds : H1 := by
  intro n h13 h80
  exact odd_quot_upto_80 h13 h80

theorem main : H1 → H2 → OMA.R_oeis_a306238_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  rcases le_or_gt n 80 with h80 | h80
  · exact h1 n hn h80
  · exact h2 n h80

end OMA.R_oeis_a306238_R1_H2_R1_H1_R1
