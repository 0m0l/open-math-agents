import OMAReductions.R_OeisA103151_conjecture_R1_H1_R2
import Mathlib

/-
  Every k with 25 ≤ k ≤ 175 satisfies OeisA103151 H2.
  The leftover is every k > 175.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H1_R2_H2_R1

private theorem exists_25 : ∃ i j : ℕ, (i + j = 25 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 25 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 23, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_26 : ∃ i j : ℕ, (i + j = 26 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 26 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 25, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_27 : ∃ i j : ℕ, (i + j = 27 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 27 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 25, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_28 : ∃ i j : ℕ, (i + j = 28 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 28 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 27, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_29 : ∃ i j : ℕ, (i + j = 29 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 29 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 27, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_30 : ∃ i j : ℕ, (i + j = 30 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 30 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 27, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_31 : ∃ i j : ℕ, (i + j = 31 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 31 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 30, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_32 : ∃ i j : ℕ, (i + j = 32 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 32 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 31, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_33 : ∃ i j : ℕ, (i + j = 33 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 33 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 31, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_34 : ∃ i j : ℕ, (i + j = 34 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 34 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 31, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_35 : ∃ i j : ℕ, (i + j = 35 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 35 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 30, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_36 : ∃ i j : ℕ, (i + j = 36 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 36 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 31, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_37 : ∃ i j : ℕ, (i + j = 37 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 37 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 36, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_38 : ∃ i j : ℕ, (i + j = 38 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 38 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 36, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_39 : ∃ i j : ℕ, (i + j = 39 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 39 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 38, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_40 : ∃ i j : ℕ, (i + j = 40 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 40 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 38, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_41 : ∃ i j : ℕ, (i + j = 41 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 41 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 40, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_42 : ∃ i j : ℕ, (i + j = 42 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 42 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 41, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_43 : ∃ i j : ℕ, (i + j = 43 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 43 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 41, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_44 : ∃ i j : ℕ, (i + j = 44 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 44 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 43, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_45 : ∃ i j : ℕ, (i + j = 45 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 45 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 43, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_46 : ∃ i j : ℕ, (i + j = 46 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 46 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 45, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_47 : ∃ i j : ℕ, (i + j = 47 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 47 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 45, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_48 : ∃ i j : ℕ, (i + j = 48 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 48 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 47, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_49 : ∃ i j : ℕ, (i + j = 49 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 49 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 47, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_50 : ∃ i j : ℕ, (i + j = 50 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 50 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 47, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_51 : ∃ i j : ℕ, (i + j = 51 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 51 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 50, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_52 : ∃ i j : ℕ, (i + j = 52 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 52 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 51, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_53 : ∃ i j : ℕ, (i + j = 53 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 53 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 52, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_54 : ∃ i j : ℕ, (i + j = 54 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 54 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 53, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_55 : ∃ i j : ℕ, (i + j = 55 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 55 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 53, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_56 : ∃ i j : ℕ, (i + j = 56 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 56 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 53, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_57 : ∃ i j : ℕ, (i + j = 57 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 57 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 52, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_58 : ∃ i j : ℕ, (i + j = 58 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 58 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 57, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_59 : ∃ i j : ℕ, (i + j = 59 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 59 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 57, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_60 : ∃ i j : ℕ, (i + j = 60 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 60 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 57, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_61 : ∃ i j : ℕ, (i + j = 61 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 61 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 60, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_62 : ∃ i j : ℕ, (i + j = 62 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 62 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 61, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_63 : ∃ i j : ℕ, (i + j = 63 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 63 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 62, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_64 : ∃ i j : ℕ, (i + j = 64 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 64 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 62, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_65 : ∃ i j : ℕ, (i + j = 65 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 65 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 62, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_66 : ∃ i j : ℕ, (i + j = 66 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 66 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 65, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_67 : ∃ i j : ℕ, (i + j = 67 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 67 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 65, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_68 : ∃ i j : ℕ, (i + j = 68 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 68 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 67, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_69 : ∃ i j : ℕ, (i + j = 69 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 69 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 68, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_70 : ∃ i j : ℕ, (i + j = 70 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 70 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 68, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_71 : ∃ i j : ℕ, (i + j = 71 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 71 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 68, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_72 : ∃ i j : ℕ, (i + j = 72 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 72 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 71, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_73 : ∃ i j : ℕ, (i + j = 73 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 73 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 71, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_74 : ∃ i j : ℕ, (i + j = 74 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 74 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 73, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_75 : ∃ i j : ℕ, (i + j = 75 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 75 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 73, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_76 : ∃ i j : ℕ, (i + j = 76 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 76 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 75, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_77 : ∃ i j : ℕ, (i + j = 77 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 77 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 76, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_78 : ∃ i j : ℕ, (i + j = 78 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 78 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 76, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_79 : ∃ i j : ℕ, (i + j = 79 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 79 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 76, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_80 : ∃ i j : ℕ, (i + j = 80 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 80 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 75, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_81 : ∃ i j : ℕ, (i + j = 81 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 81 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 80, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_82 : ∃ i j : ℕ, (i + j = 82 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 82 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 80, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_83 : ∃ i j : ℕ, (i + j = 83 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 83 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 82, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_84 : ∃ i j : ℕ, (i + j = 84 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 84 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 82, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_85 : ∃ i j : ℕ, (i + j = 85 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 85 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 82, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_86 : ∃ i j : ℕ, (i + j = 86 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 86 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨6, 80, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_87 : ∃ i j : ℕ, (i + j = 87 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 87 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 86, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_88 : ∃ i j : ℕ, (i + j = 88 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 88 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 87, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_89 : ∃ i j : ℕ, (i + j = 89 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 89 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 88, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_90 : ∃ i j : ℕ, (i + j = 90 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 90 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 88, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_91 : ∃ i j : ℕ, (i + j = 91 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 91 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 90, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_92 : ∃ i j : ℕ, (i + j = 92 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 92 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 90, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_93 : ∃ i j : ℕ, (i + j = 93 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 93 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 90, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_94 : ∃ i j : ℕ, (i + j = 94 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 94 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 93, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_95 : ∃ i j : ℕ, (i + j = 95 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 95 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 93, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_96 : ∃ i j : ℕ, (i + j = 96 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 96 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 93, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_97 : ∃ i j : ℕ, (i + j = 97 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 97 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨7, 90, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_98 : ∃ i j : ℕ, (i + j = 98 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 98 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 97, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_99 : ∃ i j : ℕ, (i + j = 99 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 99 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 97, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_100 : ∃ i j : ℕ, (i + j = 100 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 100 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 97, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_101 : ∃ i j : ℕ, (i + j = 101 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 101 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨11, 90, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_102 : ∃ i j : ℕ, (i + j = 102 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 102 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 97, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_103 : ∃ i j : ℕ, (i + j = 103 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 103 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 102, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_104 : ∃ i j : ℕ, (i + j = 104 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 104 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 102, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_105 : ∃ i j : ℕ, (i + j = 105 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 105 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 102, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_106 : ∃ i j : ℕ, (i + j = 106 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 106 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨13, 93, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_107 : ∃ i j : ℕ, (i + j = 107 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 107 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 106, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_108 : ∃ i j : ℕ, (i + j = 108 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 108 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 107, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_109 : ∃ i j : ℕ, (i + j = 109 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 109 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 108, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_110 : ∃ i j : ℕ, (i + j = 110 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 110 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 108, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_111 : ∃ i j : ℕ, (i + j = 111 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 111 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 110, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_112 : ∃ i j : ℕ, (i + j = 112 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 112 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 110, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_113 : ∃ i j : ℕ, (i + j = 113 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 113 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 110, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_114 : ∃ i j : ℕ, (i + j = 114 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 114 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨6, 108, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_115 : ∃ i j : ℕ, (i + j = 115 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 115 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 110, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_116 : ∃ i j : ℕ, (i + j = 116 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 116 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨6, 110, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_117 : ∃ i j : ℕ, (i + j = 117 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 117 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 116, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_118 : ∃ i j : ℕ, (i + j = 118 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 118 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 116, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_119 : ∃ i j : ℕ, (i + j = 119 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 119 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 118, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_120 : ∃ i j : ℕ, (i + j = 120 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 120 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 118, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_121 : ∃ i j : ℕ, (i + j = 121 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 121 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 120, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_122 : ∃ i j : ℕ, (i + j = 122 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 122 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 121, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_123 : ∃ i j : ℕ, (i + j = 123 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 123 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 122, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_124 : ∃ i j : ℕ, (i + j = 124 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 124 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 123, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_125 : ∃ i j : ℕ, (i + j = 125 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 125 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 123, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_126 : ∃ i j : ℕ, (i + j = 126 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 126 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 123, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_127 : ∃ i j : ℕ, (i + j = 127 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 127 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 122, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_128 : ∃ i j : ℕ, (i + j = 128 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 128 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 127, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_129 : ∃ i j : ℕ, (i + j = 129 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 129 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 128, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_130 : ∃ i j : ℕ, (i + j = 130 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 130 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 128, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_131 : ∃ i j : ℕ, (i + j = 131 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 131 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 130, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_132 : ∃ i j : ℕ, (i + j = 132 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 132 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 131, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_133 : ∃ i j : ℕ, (i + j = 133 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 133 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 131, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_134 : ∃ i j : ℕ, (i + j = 134 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 134 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 131, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_135 : ∃ i j : ℕ, (i + j = 135 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 135 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 130, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_136 : ∃ i j : ℕ, (i + j = 136 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 136 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 135, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_137 : ∃ i j : ℕ, (i + j = 137 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 137 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 135, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_138 : ∃ i j : ℕ, (i + j = 138 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 138 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 135, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_139 : ∃ i j : ℕ, (i + j = 139 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 139 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 138, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_140 : ∃ i j : ℕ, (i + j = 140 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 140 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 138, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_141 : ∃ i j : ℕ, (i + j = 141 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 141 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 138, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_142 : ∃ i j : ℕ, (i + j = 142 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 142 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 141, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_143 : ∃ i j : ℕ, (i + j = 143 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 143 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 141, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_144 : ∃ i j : ℕ, (i + j = 144 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 144 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 143, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_145 : ∃ i j : ℕ, (i + j = 145 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 145 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 143, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_146 : ∃ i j : ℕ, (i + j = 146 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 146 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 145, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_147 : ∃ i j : ℕ, (i + j = 147 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 147 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 146, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_148 : ∃ i j : ℕ, (i + j = 148 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 148 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 146, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_149 : ∃ i j : ℕ, (i + j = 149 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 149 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 148, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_150 : ∃ i j : ℕ, (i + j = 150 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 150 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 148, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_151 : ∃ i j : ℕ, (i + j = 151 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 151 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 148, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_152 : ∃ i j : ℕ, (i + j = 152 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 152 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨6, 146, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_153 : ∃ i j : ℕ, (i + j = 153 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 153 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 152, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_154 : ∃ i j : ℕ, (i + j = 154 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 154 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 152, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_155 : ∃ i j : ℕ, (i + j = 155 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 155 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 152, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_156 : ∃ i j : ℕ, (i + j = 156 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 156 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 155, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_157 : ∃ i j : ℕ, (i + j = 157 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 157 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 156, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_158 : ∃ i j : ℕ, (i + j = 158 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 158 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 156, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_159 : ∃ i j : ℕ, (i + j = 159 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 159 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 156, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_160 : ∃ i j : ℕ, (i + j = 160 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 160 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 155, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_161 : ∃ i j : ℕ, (i + j = 161 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 161 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 156, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_162 : ∃ i j : ℕ, (i + j = 162 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 162 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨6, 156, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_163 : ∃ i j : ℕ, (i + j = 163 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 163 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 162, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_164 : ∃ i j : ℕ, (i + j = 164 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 164 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 162, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_165 : ∃ i j : ℕ, (i + j = 165 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 165 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 162, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_166 : ∃ i j : ℕ, (i + j = 166 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 166 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 165, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_167 : ∃ i j : ℕ, (i + j = 167 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 167 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 166, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_168 : ∃ i j : ℕ, (i + j = 168 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 168 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 167, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_169 : ∃ i j : ℕ, (i + j = 169 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 169 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 167, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_170 : ∃ i j : ℕ, (i + j = 170 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 170 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨3, 167, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_171 : ∃ i j : ℕ, (i + j = 171 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 171 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 166, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_172 : ∃ i j : ℕ, (i + j = 172 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 172 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨5, 167, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_173 : ∃ i j : ℕ, (i + j = 173 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 173 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨6, 167, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_174 : ∃ i j : ℕ, (i + j = 174 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 174 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨1, 173, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_175 : ∃ i j : ℕ, (i + j = 175 ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = 175 ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) :=
  ⟨2, 173, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_block_25_44 (k : ℕ) (hlo : 25 ≤ k) (hhi : k ≤ 44) :
    ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) := by
  interval_cases k
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
private theorem exists_block_45_64 (k : ℕ) (hlo : 45 ≤ k) (hhi : k ≤ 64) :
    ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) := by
  interval_cases k
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
private theorem exists_block_65_84 (k : ℕ) (hlo : 65 ≤ k) (hhi : k ≤ 84) :
    ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) := by
  interval_cases k
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
private theorem exists_block_85_104 (k : ℕ) (hlo : 85 ≤ k) (hhi : k ≤ 104) :
    ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) := by
  interval_cases k
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
private theorem exists_block_105_124 (k : ℕ) (hlo : 105 ≤ k) (hhi : k ≤ 124) :
    ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) := by
  interval_cases k
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
private theorem exists_block_125_144 (k : ℕ) (hlo : 125 ≤ k) (hhi : k ≤ 144) :
    ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) := by
  interval_cases k
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
private theorem exists_block_145_164 (k : ℕ) (hlo : 145 ≤ k) (hhi : k ≤ 164) :
    ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) := by
  interval_cases k
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
private theorem exists_block_165_175 (k : ℕ) (hlo : 165 ≤ k) (hhi : k ≤ 175) :
    ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) := by
  interval_cases k
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175

private theorem exists_of_range (k : ℕ) (hn : 24 < k) (hN : k ≤ 175) :
    ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime) := by
  rcases Nat.lt_or_ge k 45 with h45 | h45
  · exact exists_block_25_44 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h45)
  rcases Nat.lt_or_ge k 65 with h65 | h65
  · exact exists_block_45_64 k h45 (Nat.lt_succ_iff.mp h65)
  rcases Nat.lt_or_ge k 85 with h85 | h85
  · exact exists_block_65_84 k h65 (Nat.lt_succ_iff.mp h85)
  rcases Nat.lt_or_ge k 105 with h105 | h105
  · exact exists_block_85_104 k h85 (Nat.lt_succ_iff.mp h105)
  rcases Nat.lt_or_ge k 125 with h125 | h125
  · exact exists_block_105_124 k h105 (Nat.lt_succ_iff.mp h125)
  rcases Nat.lt_or_ge k 145 with h145 | h145
  · exact exists_block_125_144 k h125 (Nat.lt_succ_iff.mp h145)
  rcases Nat.lt_or_ge k 165 with h165 | h165
  · exact exists_block_145_164 k h145 (Nat.lt_succ_iff.mp h165)
  exact exists_block_165_175 k h165 hN

def H1 : Prop :=
  ∀ k : ℕ, 101 ≤ 4 * k + 3 → k ≤ 175 → ¬ (4 * k + 3).Prime → ¬ (∃ r : ℕ, r ≤ 97 ∧ r.Prime ∧ r ≠ 2 ∧ ((3 * (4 * k + 3) - 2 * r).Prime ∨ ((3 * (4 * k + 3) - r) / 2).Prime)) → ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime)

def H2 : Prop :=
  ∀ k : ℕ, 175 < k → ¬ (4 * k + 3).Prime → ¬ (∃ r : ℕ, r ≤ 97 ∧ r.Prime ∧ r ≠ 2 ∧ ((3 * (4 * k + 3) - 2 * r).Prime ∨ ((3 * (4 * k + 3) - r) / 2).Prime)) → ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime)

theorem H1_holds : H1 := by
  intro k hk hN _ _
  exact exists_of_range k (by omega) hN

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 k hk hnp hns
  rcases Nat.lt_or_ge 175 k with h | h
  · exact h2 k h hnp hns
  · exact h1 k hk h hnp hns

end OMA.R_OeisA103151_conjecture_R1_H1_R2_H2_R1
