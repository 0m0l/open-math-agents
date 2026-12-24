import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R2
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H2 of OeisA160324.conjecture2.R1.H1.R2.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_OeisA160324_conjecture2_R1_H1_R2_H2_R1

open OeisA160324

private theorem exists_0 : ∃ w : Fin 3 → ℕ, 0 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 0, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_1 : ∃ w : Fin 3 → ℕ, 1 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 0, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_2 : ∃ w : Fin 3 → ℕ, 2 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 1, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_3 : ∃ w : Fin 3 → ℕ, 3 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 1, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_4 : ∃ w : Fin 3 → ℕ, 4 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 0, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_5 : ∃ w : Fin 3 → ℕ, 5 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 2, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_6 : ∃ w : Fin 3 → ℕ, 6 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 0, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_7 : ∃ w : Fin 3 → ℕ, 7 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 1, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_8 : ∃ w : Fin 3 → ℕ, 8 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 1, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_9 : ∃ w : Fin 3 → ℕ, 9 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 2, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_10 : ∃ w : Fin 3 → ℕ, 10 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 0, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_11 : ∃ w : Fin 3 → ℕ, 11 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 2, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_12 : ∃ w : Fin 3 → ℕ, 12 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 3, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_13 : ∃ w : Fin 3 → ℕ, 13 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 3, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_14 : ∃ w : Fin 3 → ℕ, 14 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 3, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_15 : ∃ w : Fin 3 → ℕ, 15 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 0, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_16 : ∃ w : Fin 3 → ℕ, 16 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 1, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_17 : ∃ w : Fin 3 → ℕ, 17 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 1, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_18 : ∃ w : Fin 3 → ℕ, 18 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 3, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_19 : ∃ w : Fin 3 → ℕ, 19 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 3, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_20 : ∃ w : Fin 3 → ℕ, 20 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 2, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_21 : ∃ w : Fin 3 → ℕ, 21 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 2, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_22 : ∃ w : Fin 3 → ℕ, 22 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 4, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_23 : ∃ w : Fin 3 → ℕ, 23 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 4, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_24 : ∃ w : Fin 3 → ℕ, 24 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 4, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_25 : ∃ w : Fin 3 → ℕ, 25 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![3, 1, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_26 : ∃ w : Fin 3 → ℕ, 26 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 4, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_27 : ∃ w : Fin 3 → ℕ, 27 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 3, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_28 : ∃ w : Fin 3 → ℕ, 28 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 0, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_29 : ∃ w : Fin 3 → ℕ, 29 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 1, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_30 : ∃ w : Fin 3 → ℕ, 30 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 1, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_31 : ∃ w : Fin 3 → ℕ, 31 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 3, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_32 : ∃ w : Fin 3 → ℕ, 32 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 0, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_33 : ∃ w : Fin 3 → ℕ, 33 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 2, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_34 : ∃ w : Fin 3 → ℕ, 34 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 2, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_35 : ∃ w : Fin 3 → ℕ, 35 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 5, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_36 : ∃ w : Fin 3 → ℕ, 36 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 5, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_37 : ∃ w : Fin 3 → ℕ, 37 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 4, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_38 : ∃ w : Fin 3 → ℕ, 38 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 4, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_39 : ∃ w : Fin 3 → ℕ, 39 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 5, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_40 : ∃ w : Fin 3 → ℕ, 40 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 3, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_41 : ∃ w : Fin 3 → ℕ, 41 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 5, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_42 : ∃ w : Fin 3 → ℕ, 42 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 5, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_43 : ∃ w : Fin 3 → ℕ, 43 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![4, 3, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_44 : ∃ w : Fin 3 → ℕ, 44 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 3, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_45 : ∃ w : Fin 3 → ℕ, 45 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 0, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_46 : ∃ w : Fin 3 → ℕ, 46 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 1, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_47 : ∃ w : Fin 3 → ℕ, 47 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 1, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_48 : ∃ w : Fin 3 → ℕ, 48 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![5, 4, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_49 : ∃ w : Fin 3 → ℕ, 49 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 0, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_50 : ∃ w : Fin 3 → ℕ, 50 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 2, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_51 : ∃ w : Fin 3 → ℕ, 51 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 6, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_52 : ∃ w : Fin 3 → ℕ, 52 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 6, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_53 : ∃ w : Fin 3 → ℕ, 53 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 6, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_54 : ∃ w : Fin 3 → ℕ, 54 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 2, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_55 : ∃ w : Fin 3 → ℕ, 55 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 6, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_56 : ∃ w : Fin 3 → ℕ, 56 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 6, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_57 : ∃ w : Fin 3 → ℕ, 57 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 3, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_58 : ∃ w : Fin 3 → ℕ, 58 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 3, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_59 : ∃ w : Fin 3 → ℕ, 59 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![3, 2, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_60 : ∃ w : Fin 3 → ℕ, 60 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![3, 6, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_61 : ∃ w : Fin 3 → ℕ, 61 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 3, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_62 : ∃ w : Fin 3 → ℕ, 62 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![4, 1, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_63 : ∃ w : Fin 3 → ℕ, 63 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 5, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_64 : ∃ w : Fin 3 → ℕ, 64 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 5, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_65 : ∃ w : Fin 3 → ℕ, 65 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![5, 3, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_66 : ∃ w : Fin 3 → ℕ, 66 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 0, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_67 : ∃ w : Fin 3 → ℕ, 67 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 1, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_68 : ∃ w : Fin 3 → ℕ, 68 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 1, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_69 : ∃ w : Fin 3 → ℕ, 69 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![6, 2, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_70 : ∃ w : Fin 3 → ℕ, 70 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 7, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_71 : ∃ w : Fin 3 → ℕ, 71 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 2, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_72 : ∃ w : Fin 3 → ℕ, 72 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 2, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_73 : ∃ w : Fin 3 → ℕ, 73 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![4, 3, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_74 : ∃ w : Fin 3 → ℕ, 74 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 7, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_75 : ∃ w : Fin 3 → ℕ, 75 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 2, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_76 : ∃ w : Fin 3 → ℕ, 76 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 7, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_77 : ∃ w : Fin 3 → ℕ, 77 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 7, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_78 : ∃ w : Fin 3 → ℕ, 78 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 3, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_79 : ∃ w : Fin 3 → ℕ, 79 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 6, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_80 : ∃ w : Fin 3 → ℕ, 80 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 5, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_81 : ∃ w : Fin 3 → ℕ, 81 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 5, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_82 : ∃ w : Fin 3 → ℕ, 82 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 3, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_83 : ∃ w : Fin 3 → ℕ, 83 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 6, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_84 : ∃ w : Fin 3 → ℕ, 84 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 5, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_85 : ∃ w : Fin 3 → ℕ, 85 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 7, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_86 : ∃ w : Fin 3 → ℕ, 86 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 7, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_87 : ∃ w : Fin 3 → ℕ, 87 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![3, 3, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_88 : ∃ w : Fin 3 → ℕ, 88 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 4, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_89 : ∃ w : Fin 3 → ℕ, 89 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 4, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_90 : ∃ w : Fin 3 → ℕ, 90 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![7, 5, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_91 : ∃ w : Fin 3 → ℕ, 91 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 0, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_92 : ∃ w : Fin 3 → ℕ, 92 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 1, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_93 : ∃ w : Fin 3 → ℕ, 93 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 8, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_94 : ∃ w : Fin 3 → ℕ, 94 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 8, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_95 : ∃ w : Fin 3 → ℕ, 95 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 0, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_96 : ∃ w : Fin 3 → ℕ, 96 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 2, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_97 : ∃ w : Fin 3 → ℕ, 97 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 2, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_98 : ∃ w : Fin 3 → ℕ, 98 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 7, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_99 : ∃ w : Fin 3 → ℕ, 99 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 7, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_100 : ∃ w : Fin 3 → ℕ, 100 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 2, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_101 : ∃ w : Fin 3 → ℕ, 101 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 5, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_102 : ∃ w : Fin 3 → ℕ, 102 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 5, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_103 : ∃ w : Fin 3 → ℕ, 103 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 3, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_104 : ∃ w : Fin 3 → ℕ, 104 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 3, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_105 : ∃ w : Fin 3 → ℕ, 105 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 5, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_106 : ∃ w : Fin 3 → ℕ, 106 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![6, 7, 0], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_107 : ∃ w : Fin 3 → ℕ, 107 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 8, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_108 : ∃ w : Fin 3 → ℕ, 108 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 8, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_109 : ∃ w : Fin 3 → ℕ, 109 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![4, 8, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_110 : ∃ w : Fin 3 → ℕ, 110 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![3, 5, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_111 : ∃ w : Fin 3 → ℕ, 111 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 8, 3], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_112 : ∃ w : Fin 3 → ℕ, 112 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![3, 3, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_113 : ∃ w : Fin 3 → ℕ, 113 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 4, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_114 : ∃ w : Fin 3 → ℕ, 114 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 4, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_115 : ∃ w : Fin 3 → ℕ, 115 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 7, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_116 : ∃ w : Fin 3 → ℕ, 116 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 7, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_117 : ∃ w : Fin 3 → ℕ, 117 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 6, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_118 : ∃ w : Fin 3 → ℕ, 118 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 9, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_119 : ∃ w : Fin 3 → ℕ, 119 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 9, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_120 : ∃ w : Fin 3 → ℕ, 120 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 0, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_121 : ∃ w : Fin 3 → ℕ, 121 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 1, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_122 : ∃ w : Fin 3 → ℕ, 122 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 1, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_123 : ∃ w : Fin 3 → ℕ, 123 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 9, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_124 : ∃ w : Fin 3 → ℕ, 124 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 9, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_125 : ∃ w : Fin 3 → ℕ, 125 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 2, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_126 : ∃ w : Fin 3 → ℕ, 126 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 5, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_127 : ∃ w : Fin 3 → ℕ, 127 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 5, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_128 : ∃ w : Fin 3 → ℕ, 128 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![5, 3, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_129 : ∃ w : Fin 3 → ℕ, 129 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 2, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_130 : ∃ w : Fin 3 → ℕ, 130 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 5, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_131 : ∃ w : Fin 3 → ℕ, 131 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![4, 7, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_132 : ∃ w : Fin 3 → ℕ, 132 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 3, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_133 : ∃ w : Fin 3 → ℕ, 133 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 3, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_134 : ∃ w : Fin 3 → ℕ, 134 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![3, 2, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_135 : ∃ w : Fin 3 → ℕ, 135 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![3, 5, 7], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_136 : ∃ w : Fin 3 → ℕ, 136 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 7, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_137 : ∃ w : Fin 3 → ℕ, 137 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 8, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_138 : ∃ w : Fin 3 → ℕ, 138 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 8, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_139 : ∃ w : Fin 3 → ℕ, 139 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![4, 9, 2], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_140 : ∃ w : Fin 3 → ℕ, 140 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 7, 6], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_141 : ∃ w : Fin 3 → ℕ, 141 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 8, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_142 : ∃ w : Fin 3 → ℕ, 142 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 4, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_143 : ∃ w : Fin 3 → ℕ, 143 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 4, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_144 : ∃ w : Fin 3 → ℕ, 144 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![8, 5, 5], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_145 : ∃ w : Fin 3 → ℕ, 145 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 9, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_146 : ∃ w : Fin 3 → ℕ, 146 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![0, 10, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_147 : ∃ w : Fin 3 → ℕ, 147 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![1, 10, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_148 : ∃ w : Fin 3 → ℕ, 148 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![4, 3, 8], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_149 : ∃ w : Fin 3 → ℕ, 149 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 9, 4], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_150 : ∃ w : Fin 3 → ℕ, 150 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) :=
  ⟨![2, 10, 1], by simp [Fin.sum_univ_three, polygonalNumber]⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (h82 : n % 8281 ≠ 1380) (h28 : n % 28561 ≠ 4760) :
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  interval_cases n
  · exact exists_0
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (h82 : n % 8281 ≠ 1380) (h28 : n % 28561 ≠ 4760) :
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  interval_cases n
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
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
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (h82 : n % 8281 ≠ 1380) (h28 : n % 28561 ≠ 4760) :
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  interval_cases n
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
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
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (h82 : n % 8281 ≠ 1380) (h28 : n % 28561 ≠ 4760) :
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  interval_cases n
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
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
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (h82 : n % 8281 ≠ 1380) (h28 : n % 28561 ≠ 4760) :
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  interval_cases n
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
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
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (h82 : n % 8281 ≠ 1380) (h28 : n % 28561 ≠ 4760) :
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  interval_cases n
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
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
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (h82 : n % 8281 ≠ 1380) (h28 : n % 28561 ≠ 4760) :
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  interval_cases n
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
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
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (h82 : n % 8281 ≠ 1380) (h28 : n % 28561 ≠ 4760) :
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  interval_cases n
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (h82 : n % 8281 ≠ 1380) (h28 : n % 28561 ≠ 4760) :
    ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) h82 h28
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) h82 h28
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) h82 h28
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) h82 h28
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) h82 h28
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) h82 h28
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) h82 h28
  exact exists_block_140_150 n h140 hN h82 h28

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → n % 8281 ≠ 1380 → n % 28561 ≠ 4760 → ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n % 8281 ≠ 1380 → n % 28561 ≠ 4760 → ∃ w : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i)

theorem H1_holds : H1 := by
  intro n hN h82 h28
  exact exists_of_range n (Nat.zero_le n) hN h82 h28

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture2_R1_H1_R2.H2 := by
  intro h1 h2 n h82 h28
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h h82 h28
  · exact h1 n h h82 h28

end OMA.R_OeisA160324_conjecture2_R1_H1_R2_H2_R1
