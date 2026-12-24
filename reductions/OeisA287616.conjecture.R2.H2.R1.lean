import OMAReductions.R_OeisA287616_conjecture_R2
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H2 of OeisA287616.conjecture.R2; values in the family 2k^2 + heptagonal are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_OeisA287616_conjecture_R2_H2_R1

open OeisA287616

private theorem exists_0 (hf : ¬ (∃ k z : ℕ, 0 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 0 :=
  absurd ⟨0, 0, by decide⟩ hf
private theorem exists_1 (hf : ¬ (∃ k z : ℕ, 1 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 1 :=
  ⟨1, 0, 0, by decide⟩
private theorem exists_2 (hf : ¬ (∃ k z : ℕ, 2 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 2 :=
  absurd ⟨1, 0, by decide⟩ hf
private theorem exists_3 (hf : ¬ (∃ k z : ℕ, 3 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 3 :=
  absurd ⟨0, 1, by decide⟩ hf
private theorem exists_4 (hf : ¬ (∃ k z : ℕ, 4 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 4 :=
  ⟨1, 0, 1, by decide⟩
private theorem exists_5 (hf : ¬ (∃ k z : ℕ, 5 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 5 :=
  absurd ⟨1, 1, by decide⟩ hf
private theorem exists_6 (hf : ¬ (∃ k z : ℕ, 6 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 6 :=
  ⟨1, 1, 1, by decide⟩
private theorem exists_7 (hf : ¬ (∃ k z : ℕ, 7 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 7 :=
  ⟨0, 2, 0, by decide⟩
private theorem exists_8 (hf : ¬ (∃ k z : ℕ, 8 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 8 :=
  absurd ⟨2, 0, by decide⟩ hf
private theorem exists_9 (hf : ¬ (∃ k z : ℕ, 9 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 9 :=
  ⟨3, 0, 1, by decide⟩
private theorem exists_10 (hf : ¬ (∃ k z : ℕ, 10 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 10 :=
  ⟨0, 2, 1, by decide⟩
private theorem exists_11 (hf : ¬ (∃ k z : ℕ, 11 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 11 :=
  absurd ⟨0, 2, by decide⟩ hf
private theorem exists_12 (hf : ¬ (∃ k z : ℕ, 12 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 12 :=
  ⟨1, 0, 2, by decide⟩
private theorem exists_13 (hf : ¬ (∃ k z : ℕ, 13 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 13 :=
  absurd ⟨1, 2, by decide⟩ hf
private theorem exists_14 (hf : ¬ (∃ k z : ℕ, 14 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 14 :=
  ⟨1, 1, 2, by decide⟩
private theorem exists_15 (hf : ¬ (∃ k z : ℕ, 15 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 15 :=
  ⟨0, 3, 0, by decide⟩
private theorem exists_16 (hf : ¬ (∃ k z : ℕ, 16 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 16 :=
  ⟨1, 3, 0, by decide⟩
private theorem exists_17 (hf : ¬ (∃ k z : ℕ, 17 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 17 :=
  ⟨3, 0, 2, by decide⟩
private theorem exists_18 (hf : ¬ (∃ k z : ℕ, 18 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 18 :=
  absurd ⟨3, 0, by decide⟩ hf
private theorem exists_19 (hf : ¬ (∃ k z : ℕ, 19 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 19 :=
  absurd ⟨2, 2, by decide⟩ hf
private theorem exists_20 (hf : ¬ (∃ k z : ℕ, 20 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 20 :=
  ⟨4, 2, 1, by decide⟩
private theorem exists_21 (hf : ¬ (∃ k z : ℕ, 21 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 21 :=
  absurd ⟨3, 1, by decide⟩ hf
private theorem exists_22 (hf : ¬ (∃ k z : ℕ, 22 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 22 :=
  ⟨5, 2, 0, by decide⟩
private theorem exists_23 (hf : ¬ (∃ k z : ℕ, 23 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 23 :=
  ⟨4, 1, 2, by decide⟩
private theorem exists_24 (hf : ¬ (∃ k z : ℕ, 24 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 24 :=
  absurd ⟨0, 3, by decide⟩ hf
private theorem exists_25 (hf : ¬ (∃ k z : ℕ, 25 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 25 :=
  ⟨1, 0, 3, by decide⟩
private theorem exists_26 (hf : ¬ (∃ k z : ℕ, 26 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 26 :=
  absurd ⟨1, 3, by decide⟩ hf
private theorem exists_27 (hf : ¬ (∃ k z : ℕ, 27 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 27 :=
  ⟨1, 1, 3, by decide⟩
private theorem exists_28 (hf : ¬ (∃ k z : ℕ, 28 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 28 :=
  ⟨4, 2, 2, by decide⟩
private theorem exists_29 (hf : ¬ (∃ k z : ℕ, 29 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 29 :=
  absurd ⟨3, 2, by decide⟩ hf
private theorem exists_30 (hf : ¬ (∃ k z : ℕ, 30 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 30 :=
  ⟨1, 4, 1, by decide⟩
private theorem exists_31 (hf : ¬ (∃ k z : ℕ, 31 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 31 :=
  ⟨0, 2, 3, by decide⟩
private theorem exists_32 (hf : ¬ (∃ k z : ℕ, 32 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 32 :=
  absurd ⟨2, 3, by decide⟩ hf
private theorem exists_33 (hf : ¬ (∃ k z : ℕ, 33 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 33 :=
  ⟨5, 2, 2, by decide⟩
private theorem exists_34 (hf : ¬ (∃ k z : ℕ, 34 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 34 :=
  ⟨2, 2, 3, by decide⟩
private theorem exists_35 (hf : ¬ (∃ k z : ℕ, 35 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 35 :=
  absurd ⟨4, 1, by decide⟩ hf
private theorem exists_36 (hf : ¬ (∃ k z : ℕ, 36 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 36 :=
  ⟨4, 1, 3, by decide⟩
private theorem exists_37 (hf : ¬ (∃ k z : ℕ, 37 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 37 :=
  ⟨0, 4, 2, by decide⟩
private theorem exists_38 (hf : ¬ (∃ k z : ℕ, 38 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 38 :=
  ⟨1, 4, 2, by decide⟩
private theorem exists_39 (hf : ¬ (∃ k z : ℕ, 39 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 39 :=
  ⟨0, 3, 3, by decide⟩
private theorem exists_40 (hf : ¬ (∃ k z : ℕ, 40 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 40 :=
  ⟨0, 5, 0, by decide⟩
private theorem exists_41 (hf : ¬ (∃ k z : ℕ, 41 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 41 :=
  ⟨1, 5, 0, by decide⟩
private theorem exists_42 (hf : ¬ (∃ k z : ℕ, 42 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 42 :=
  absurd ⟨0, 4, by decide⟩ hf
private theorem exists_43 (hf : ¬ (∃ k z : ℕ, 43 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 43 :=
  absurd ⟨4, 2, by decide⟩ hf
private theorem exists_44 (hf : ¬ (∃ k z : ℕ, 44 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 44 :=
  absurd ⟨1, 4, by decide⟩ hf
private theorem exists_45 (hf : ¬ (∃ k z : ℕ, 45 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 45 :=
  ⟨1, 1, 4, by decide⟩
private theorem exists_46 (hf : ¬ (∃ k z : ℕ, 46 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 46 :=
  ⟨2, 5, 1, by decide⟩
private theorem exists_47 (hf : ¬ (∃ k z : ℕ, 47 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 47 :=
  ⟨2, 1, 4, by decide⟩
private theorem exists_48 (hf : ¬ (∃ k z : ℕ, 48 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 48 :=
  ⟨3, 0, 4, by decide⟩
private theorem exists_49 (hf : ¬ (∃ k z : ℕ, 49 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 49 :=
  ⟨0, 2, 4, by decide⟩
private theorem exists_50 (hf : ¬ (∃ k z : ℕ, 50 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 50 :=
  absurd ⟨2, 4, by decide⟩ hf
private theorem exists_51 (hf : ¬ (∃ k z : ℕ, 51 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 51 :=
  ⟨0, 5, 2, by decide⟩
private theorem exists_52 (hf : ¬ (∃ k z : ℕ, 52 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 52 :=
  ⟨1, 5, 2, by decide⟩
private theorem exists_53 (hf : ¬ (∃ k z : ℕ, 53 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 53 :=
  absurd ⟨5, 1, by decide⟩ hf
private theorem exists_54 (hf : ¬ (∃ k z : ℕ, 54 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 54 :=
  ⟨2, 5, 2, by decide⟩
private theorem exists_55 (hf : ¬ (∃ k z : ℕ, 55 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 55 :=
  ⟨3, 2, 4, by decide⟩
private theorem exists_56 (hf : ¬ (∃ k z : ℕ, 56 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 56 :=
  absurd ⟨4, 3, by decide⟩ hf
private theorem exists_57 (hf : ¬ (∃ k z : ℕ, 57 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 57 :=
  ⟨0, 3, 4, by decide⟩
private theorem exists_58 (hf : ¬ (∃ k z : ℕ, 58 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 58 :=
  ⟨1, 3, 4, by decide⟩
private theorem exists_59 (hf : ¬ (∃ k z : ℕ, 59 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 59 :=
  ⟨4, 2, 4, by decide⟩
private theorem exists_60 (hf : ¬ (∃ k z : ℕ, 60 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 60 :=
  absurd ⟨3, 4, by decide⟩ hf
private theorem exists_61 (hf : ¬ (∃ k z : ℕ, 61 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 61 :=
  absurd ⟨5, 2, by decide⟩ hf
private theorem exists_62 (hf : ¬ (∃ k z : ℕ, 62 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 62 :=
  ⟨8, 1, 3, by decide⟩
private theorem exists_63 (hf : ¬ (∃ k z : ℕ, 63 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 63 :=
  ⟨2, 6, 1, by decide⟩
private theorem exists_64 (hf : ¬ (∃ k z : ℕ, 64 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 64 :=
  ⟨0, 5, 3, by decide⟩
private theorem exists_65 (hf : ¬ (∃ k z : ℕ, 65 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 65 :=
  absurd ⟨0, 5, by decide⟩ hf
private theorem exists_66 (hf : ¬ (∃ k z : ℕ, 66 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 66 :=
  ⟨1, 0, 5, by decide⟩
private theorem exists_67 (hf : ¬ (∃ k z : ℕ, 67 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 67 :=
  absurd ⟨1, 5, by decide⟩ hf
private theorem exists_68 (hf : ¬ (∃ k z : ℕ, 68 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 68 :=
  ⟨0, 4, 4, by decide⟩
private theorem exists_69 (hf : ¬ (∃ k z : ℕ, 69 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 69 :=
  ⟨1, 4, 4, by decide⟩
private theorem exists_70 (hf : ¬ (∃ k z : ℕ, 70 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 70 :=
  ⟨2, 1, 5, by decide⟩
private theorem exists_71 (hf : ¬ (∃ k z : ℕ, 71 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 71 :=
  ⟨2, 4, 4, by decide⟩
private theorem exists_72 (hf : ¬ (∃ k z : ℕ, 72 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 72 :=
  absurd ⟨6, 0, by decide⟩ hf
private theorem exists_73 (hf : ¬ (∃ k z : ℕ, 73 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 73 :=
  absurd ⟨2, 5, by decide⟩ hf
private theorem exists_74 (hf : ¬ (∃ k z : ℕ, 74 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 74 :=
  absurd ⟨4, 4, by decide⟩ hf
private theorem exists_75 (hf : ¬ (∃ k z : ℕ, 75 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 75 :=
  absurd ⟨6, 1, by decide⟩ hf
private theorem exists_76 (hf : ¬ (∃ k z : ℕ, 76 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 76 :=
  ⟨8, 5, 0, by decide⟩
private theorem exists_77 (hf : ¬ (∃ k z : ℕ, 77 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 77 :=
  ⟨0, 7, 0, by decide⟩
private theorem exists_78 (hf : ¬ (∃ k z : ℕ, 78 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 78 :=
  ⟨1, 7, 0, by decide⟩
private theorem exists_79 (hf : ¬ (∃ k z : ℕ, 79 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 79 :=
  ⟨5, 5, 3, by decide⟩
private theorem exists_80 (hf : ¬ (∃ k z : ℕ, 80 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 80 :=
  ⟨0, 3, 5, by decide⟩
private theorem exists_81 (hf : ¬ (∃ k z : ℕ, 81 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 81 :=
  ⟨0, 6, 3, by decide⟩
private theorem exists_82 (hf : ¬ (∃ k z : ℕ, 82 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 82 :=
  ⟨0, 5, 4, by decide⟩
private theorem exists_83 (hf : ¬ (∃ k z : ℕ, 83 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 83 :=
  absurd ⟨3, 5, by decide⟩ hf
private theorem exists_84 (hf : ¬ (∃ k z : ℕ, 84 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 84 :=
  ⟨2, 6, 3, by decide⟩
private theorem exists_85 (hf : ¬ (∃ k z : ℕ, 85 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 85 :=
  ⟨2, 5, 4, by decide⟩
private theorem exists_86 (hf : ¬ (∃ k z : ℕ, 86 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 86 :=
  ⟨3, 3, 5, by decide⟩
private theorem exists_87 (hf : ¬ (∃ k z : ℕ, 87 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 87 :=
  ⟨3, 6, 3, by decide⟩
private theorem exists_88 (hf : ¬ (∃ k z : ℕ, 88 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 88 :=
  ⟨0, 7, 2, by decide⟩
private theorem exists_89 (hf : ¬ (∃ k z : ℕ, 89 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 89 :=
  ⟨1, 7, 2, by decide⟩
private theorem exists_90 (hf : ¬ (∃ k z : ℕ, 90 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 90 :=
  ⟨4, 3, 5, by decide⟩
private theorem exists_91 (hf : ¬ (∃ k z : ℕ, 91 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 91 :=
  ⟨0, 4, 5, by decide⟩
private theorem exists_92 (hf : ¬ (∃ k z : ℕ, 92 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 92 :=
  absurd ⟨5, 4, by decide⟩ hf
private theorem exists_93 (hf : ¬ (∃ k z : ℕ, 93 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 93 :=
  absurd ⟨0, 6, by decide⟩ hf
private theorem exists_94 (hf : ¬ (∃ k z : ℕ, 94 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 94 :=
  ⟨1, 0, 6, by decide⟩
private theorem exists_95 (hf : ¬ (∃ k z : ℕ, 95 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 95 :=
  absurd ⟨1, 6, by decide⟩ hf
private theorem exists_96 (hf : ¬ (∃ k z : ℕ, 96 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 96 :=
  absurd ⟨6, 3, by decide⟩ hf
private theorem exists_97 (hf : ¬ (∃ k z : ℕ, 97 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 97 :=
  absurd ⟨4, 5, by decide⟩ hf
private theorem exists_98 (hf : ¬ (∃ k z : ℕ, 98 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 98 :=
  absurd ⟨7, 0, by decide⟩ hf
private theorem exists_99 (hf : ¬ (∃ k z : ℕ, 99 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 99 :=
  ⟨0, 6, 4, by decide⟩
private theorem exists_100 (hf : ¬ (∃ k z : ℕ, 100 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 100 :=
  ⟨0, 2, 6, by decide⟩
private theorem exists_101 (hf : ¬ (∃ k z : ℕ, 101 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 101 :=
  absurd ⟨2, 6, by decide⟩ hf
private theorem exists_102 (hf : ¬ (∃ k z : ℕ, 102 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 102 :=
  ⟨1, 7, 3, by decide⟩
private theorem exists_103 (hf : ¬ (∃ k z : ℕ, 103 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 103 :=
  ⟨0, 8, 1, by decide⟩
private theorem exists_104 (hf : ¬ (∃ k z : ℕ, 104 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 104 :=
  ⟨1, 8, 1, by decide⟩
private theorem exists_105 (hf : ¬ (∃ k z : ℕ, 105 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 105 :=
  ⟨0, 5, 5, by decide⟩
private theorem exists_106 (hf : ¬ (∃ k z : ℕ, 106 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 106 :=
  ⟨1, 5, 5, by decide⟩
private theorem exists_107 (hf : ¬ (∃ k z : ℕ, 107 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 107 :=
  ⟨3, 7, 3, by decide⟩
private theorem exists_108 (hf : ¬ (∃ k z : ℕ, 108 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 108 :=
  ⟨0, 3, 6, by decide⟩
private theorem exists_109 (hf : ¬ (∃ k z : ℕ, 109 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 109 :=
  absurd ⟨7, 2, by decide⟩ hf
private theorem exists_110 (hf : ¬ (∃ k z : ℕ, 110 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 110 :=
  ⟨4, 2, 6, by decide⟩
private theorem exists_111 (hf : ¬ (∃ k z : ℕ, 111 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 111 :=
  absurd ⟨3, 6, by decide⟩ hf
private theorem exists_112 (hf : ¬ (∃ k z : ℕ, 112 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 112 :=
  ⟨1, 8, 2, by decide⟩
private theorem exists_113 (hf : ¬ (∃ k z : ℕ, 113 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 113 :=
  ⟨4, 8, 1, by decide⟩
private theorem exists_114 (hf : ¬ (∃ k z : ℕ, 114 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 114 :=
  absurd ⟨6, 4, by decide⟩ hf
private theorem exists_115 (hf : ¬ (∃ k z : ℕ, 115 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 115 :=
  absurd ⟨5, 5, by decide⟩ hf
private theorem exists_116 (hf : ¬ (∃ k z : ℕ, 116 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 116 :=
  ⟨5, 7, 3, by decide⟩
private theorem exists_117 (hf : ¬ (∃ k z : ℕ, 117 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 117 :=
  ⟨3, 8, 2, by decide⟩
private theorem exists_118 (hf : ¬ (∃ k z : ℕ, 118 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 118 :=
  ⟨4, 3, 6, by decide⟩
private theorem exists_119 (hf : ¬ (∃ k z : ℕ, 119 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 119 :=
  ⟨0, 4, 6, by decide⟩
private theorem exists_120 (hf : ¬ (∃ k z : ℕ, 120 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 120 :=
  ⟨1, 4, 6, by decide⟩
private theorem exists_121 (hf : ¬ (∃ k z : ℕ, 121 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 121 :=
  ⟨4, 8, 2, by decide⟩
private theorem exists_122 (hf : ¬ (∃ k z : ℕ, 122 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 122 :=
  absurd ⟨7, 3, by decide⟩ hf
private theorem exists_123 (hf : ¬ (∃ k z : ℕ, 123 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 123 :=
  ⟨1, 6, 5, by decide⟩
private theorem exists_124 (hf : ¬ (∃ k z : ℕ, 124 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 124 :=
  ⟨0, 8, 3, by decide⟩
private theorem exists_125 (hf : ¬ (∃ k z : ℕ, 125 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 125 :=
  absurd ⟨4, 6, by decide⟩ hf
private theorem exists_126 (hf : ¬ (∃ k z : ℕ, 126 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 126 :=
  absurd ⟨0, 7, by decide⟩ hf
private theorem exists_127 (hf : ¬ (∃ k z : ℕ, 127 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 127 :=
  ⟨1, 0, 7, by decide⟩
private theorem exists_128 (hf : ¬ (∃ k z : ℕ, 128 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 128 :=
  absurd ⟨1, 7, by decide⟩ hf
private theorem exists_129 (hf : ¬ (∃ k z : ℕ, 129 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 129 :=
  ⟨0, 9, 1, by decide⟩
private theorem exists_130 (hf : ¬ (∃ k z : ℕ, 130 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 130 :=
  ⟨1, 9, 1, by decide⟩
private theorem exists_131 (hf : ¬ (∃ k z : ℕ, 131 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 131 :=
  absurd ⟨8, 1, by decide⟩ hf
private theorem exists_132 (hf : ¬ (∃ k z : ℕ, 132 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 132 :=
  ⟨2, 9, 1, by decide⟩
private theorem exists_133 (hf : ¬ (∃ k z : ℕ, 133 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 133 :=
  ⟨0, 2, 7, by decide⟩
private theorem exists_134 (hf : ¬ (∃ k z : ℕ, 134 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 134 :=
  absurd ⟨2, 7, by decide⟩ hf
private theorem exists_135 (hf : ¬ (∃ k z : ℕ, 135 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 135 :=
  ⟨3, 9, 1, by decide⟩
private theorem exists_136 (hf : ¬ (∃ k z : ℕ, 136 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 136 :=
  ⟨2, 2, 7, by decide⟩
private theorem exists_137 (hf : ¬ (∃ k z : ℕ, 137 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 137 :=
  absurd ⟨6, 5, by decide⟩ hf
private theorem exists_138 (hf : ¬ (∃ k z : ℕ, 138 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 138 :=
  ⟨1, 9, 2, by decide⟩
private theorem exists_139 (hf : ¬ (∃ k z : ℕ, 139 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 139 :=
  absurd ⟨8, 2, by decide⟩ hf
private theorem exists_140 (hf : ¬ (∃ k z : ℕ, 140 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 140 :=
  absurd ⟨7, 4, by decide⟩ hf
private theorem exists_141 (hf : ¬ (∃ k z : ℕ, 141 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 141 :=
  ⟨0, 3, 7, by decide⟩
private theorem exists_142 (hf : ¬ (∃ k z : ℕ, 142 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 142 :=
  ⟨0, 7, 5, by decide⟩
private theorem exists_143 (hf : ¬ (∃ k z : ℕ, 143 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 143 :=
  absurd ⟨5, 6, by decide⟩ hf
private theorem exists_144 (hf : ¬ (∃ k z : ℕ, 144 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 144 :=
  absurd ⟨3, 7, by decide⟩ hf
private theorem exists_145 (hf : ¬ (∃ k z : ℕ, 145 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 145 :=
  ⟨2, 7, 5, by decide⟩
private theorem exists_146 (hf : ¬ (∃ k z : ℕ, 146 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 146 :=
  ⟨9, 7, 3, by decide⟩
private theorem exists_147 (hf : ¬ (∃ k z : ℕ, 147 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 147 :=
  ⟨3, 3, 7, by decide⟩
private theorem exists_148 (hf : ¬ (∃ k z : ℕ, 148 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 148 :=
  ⟨3, 7, 5, by decide⟩
private theorem exists_149 (hf : ¬ (∃ k z : ℕ, 149 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 149 :=
  ⟨6, 1, 7, by decide⟩
private theorem exists_150 (hf : ¬ (∃ k z : ℕ, 150 = 2 * k ^ 2 + z * (5 * z + 1) / 2)) : OeisA287616.A 150 :=
  ⟨0, 6, 6, by decide⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hf : ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2)) :
    OeisA287616.A n := by
  interval_cases n
  · exact exists_0 hf
  · exact exists_1 hf
  · exact exists_2 hf
  · exact exists_3 hf
  · exact exists_4 hf
  · exact exists_5 hf
  · exact exists_6 hf
  · exact exists_7 hf
  · exact exists_8 hf
  · exact exists_9 hf
  · exact exists_10 hf
  · exact exists_11 hf
  · exact exists_12 hf
  · exact exists_13 hf
  · exact exists_14 hf
  · exact exists_15 hf
  · exact exists_16 hf
  · exact exists_17 hf
  · exact exists_18 hf
  · exact exists_19 hf
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hf : ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2)) :
    OeisA287616.A n := by
  interval_cases n
  · exact exists_20 hf
  · exact exists_21 hf
  · exact exists_22 hf
  · exact exists_23 hf
  · exact exists_24 hf
  · exact exists_25 hf
  · exact exists_26 hf
  · exact exists_27 hf
  · exact exists_28 hf
  · exact exists_29 hf
  · exact exists_30 hf
  · exact exists_31 hf
  · exact exists_32 hf
  · exact exists_33 hf
  · exact exists_34 hf
  · exact exists_35 hf
  · exact exists_36 hf
  · exact exists_37 hf
  · exact exists_38 hf
  · exact exists_39 hf
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hf : ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2)) :
    OeisA287616.A n := by
  interval_cases n
  · exact exists_40 hf
  · exact exists_41 hf
  · exact exists_42 hf
  · exact exists_43 hf
  · exact exists_44 hf
  · exact exists_45 hf
  · exact exists_46 hf
  · exact exists_47 hf
  · exact exists_48 hf
  · exact exists_49 hf
  · exact exists_50 hf
  · exact exists_51 hf
  · exact exists_52 hf
  · exact exists_53 hf
  · exact exists_54 hf
  · exact exists_55 hf
  · exact exists_56 hf
  · exact exists_57 hf
  · exact exists_58 hf
  · exact exists_59 hf
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hf : ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2)) :
    OeisA287616.A n := by
  interval_cases n
  · exact exists_60 hf
  · exact exists_61 hf
  · exact exists_62 hf
  · exact exists_63 hf
  · exact exists_64 hf
  · exact exists_65 hf
  · exact exists_66 hf
  · exact exists_67 hf
  · exact exists_68 hf
  · exact exists_69 hf
  · exact exists_70 hf
  · exact exists_71 hf
  · exact exists_72 hf
  · exact exists_73 hf
  · exact exists_74 hf
  · exact exists_75 hf
  · exact exists_76 hf
  · exact exists_77 hf
  · exact exists_78 hf
  · exact exists_79 hf
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hf : ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2)) :
    OeisA287616.A n := by
  interval_cases n
  · exact exists_80 hf
  · exact exists_81 hf
  · exact exists_82 hf
  · exact exists_83 hf
  · exact exists_84 hf
  · exact exists_85 hf
  · exact exists_86 hf
  · exact exists_87 hf
  · exact exists_88 hf
  · exact exists_89 hf
  · exact exists_90 hf
  · exact exists_91 hf
  · exact exists_92 hf
  · exact exists_93 hf
  · exact exists_94 hf
  · exact exists_95 hf
  · exact exists_96 hf
  · exact exists_97 hf
  · exact exists_98 hf
  · exact exists_99 hf
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hf : ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2)) :
    OeisA287616.A n := by
  interval_cases n
  · exact exists_100 hf
  · exact exists_101 hf
  · exact exists_102 hf
  · exact exists_103 hf
  · exact exists_104 hf
  · exact exists_105 hf
  · exact exists_106 hf
  · exact exists_107 hf
  · exact exists_108 hf
  · exact exists_109 hf
  · exact exists_110 hf
  · exact exists_111 hf
  · exact exists_112 hf
  · exact exists_113 hf
  · exact exists_114 hf
  · exact exists_115 hf
  · exact exists_116 hf
  · exact exists_117 hf
  · exact exists_118 hf
  · exact exists_119 hf
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hf : ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2)) :
    OeisA287616.A n := by
  interval_cases n
  · exact exists_120 hf
  · exact exists_121 hf
  · exact exists_122 hf
  · exact exists_123 hf
  · exact exists_124 hf
  · exact exists_125 hf
  · exact exists_126 hf
  · exact exists_127 hf
  · exact exists_128 hf
  · exact exists_129 hf
  · exact exists_130 hf
  · exact exists_131 hf
  · exact exists_132 hf
  · exact exists_133 hf
  · exact exists_134 hf
  · exact exists_135 hf
  · exact exists_136 hf
  · exact exists_137 hf
  · exact exists_138 hf
  · exact exists_139 hf
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hf : ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2)) :
    OeisA287616.A n := by
  interval_cases n
  · exact exists_140 hf
  · exact exists_141 hf
  · exact exists_142 hf
  · exact exists_143 hf
  · exact exists_144 hf
  · exact exists_145 hf
  · exact exists_146 hf
  · exact exists_147 hf
  · exact exists_148 hf
  · exact exists_149 hf
  · exact exists_150 hf

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hf : ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2)) :
    OeisA287616.A n := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hf
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hf
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hf
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hf
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hf
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hf
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hf
  exact exists_block_140_150 n h140 hN hf

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2) → OeisA287616.A n

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → ¬ (∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2) → OeisA287616.A n

theorem H1_holds : H1 := by
  intro n hN hf
  exact exists_of_range n (Nat.zero_le n) hN hf

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R2.H2 := by
  intro h1 h2 n hf
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hf
  · exact h1 n h hf

end OMA.R_OeisA287616_conjecture_R2_H2_R1
