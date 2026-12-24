import OMAReductions.R_OeisA105020_conjecture_R1_H1_R1
import Mathlib

/-
  Every m with 0 < m ≤ 200 has primes p ≤ q with p + q = 4*m.
  The leftover is every m > 200.
-/

namespace OMA.R_OeisA105020_conjecture_R1_H1_R1_H1_R1

private theorem exists_1 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 1 :=
  ⟨2, 2, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_2 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 2 :=
  ⟨3, 5, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_3 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 3 :=
  ⟨5, 7, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_4 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 4 :=
  ⟨3, 13, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_5 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 5 :=
  ⟨3, 17, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_6 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 6 :=
  ⟨5, 19, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_7 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 7 :=
  ⟨5, 23, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_8 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 8 :=
  ⟨3, 29, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_9 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 9 :=
  ⟨5, 31, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_10 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 10 :=
  ⟨3, 37, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_11 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 11 :=
  ⟨3, 41, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_12 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 12 :=
  ⟨5, 43, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_13 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 13 :=
  ⟨5, 47, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_14 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 14 :=
  ⟨3, 53, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_15 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 15 :=
  ⟨7, 53, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_16 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 16 :=
  ⟨3, 61, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_17 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 17 :=
  ⟨7, 61, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_18 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 18 :=
  ⟨5, 67, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_19 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 19 :=
  ⟨3, 73, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_20 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 20 :=
  ⟨7, 73, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_21 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 21 :=
  ⟨5, 79, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_22 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 22 :=
  ⟨5, 83, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_23 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 23 :=
  ⟨3, 89, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_24 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 24 :=
  ⟨7, 89, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_25 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 25 :=
  ⟨3, 97, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_26 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 26 :=
  ⟨3, 101, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_27 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 27 :=
  ⟨5, 103, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_28 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 28 :=
  ⟨3, 109, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_29 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 29 :=
  ⟨3, 113, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_30 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 30 :=
  ⟨7, 113, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_31 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 31 :=
  ⟨11, 113, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_32 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 32 :=
  ⟨19, 109, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_33 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 33 :=
  ⟨5, 127, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_34 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 34 :=
  ⟨5, 131, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_35 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 35 :=
  ⟨3, 137, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_36 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 36 :=
  ⟨5, 139, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_37 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 37 :=
  ⟨11, 137, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_38 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 38 :=
  ⟨3, 149, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_39 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 39 :=
  ⟨5, 151, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_40 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 40 :=
  ⟨3, 157, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_41 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 41 :=
  ⟨7, 157, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_42 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 42 :=
  ⟨5, 163, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_43 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 43 :=
  ⟨5, 167, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_44 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 44 :=
  ⟨3, 173, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_45 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 45 :=
  ⟨7, 173, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_46 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 46 :=
  ⟨3, 181, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_47 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 47 :=
  ⟨7, 181, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_48 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 48 :=
  ⟨11, 181, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_49 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 49 :=
  ⟨3, 193, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_50 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 50 :=
  ⟨3, 197, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_51 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 51 :=
  ⟨5, 199, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_52 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 52 :=
  ⟨11, 197, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_53 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 53 :=
  ⟨13, 199, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_54 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 54 :=
  ⟨5, 211, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_55 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 55 :=
  ⟨23, 197, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_56 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 56 :=
  ⟨13, 211, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_57 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 57 :=
  ⟨5, 223, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_58 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 58 :=
  ⟨3, 229, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_59 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 59 :=
  ⟨3, 233, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_60 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 60 :=
  ⟨7, 233, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_61 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 61 :=
  ⟨3, 241, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_62 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 62 :=
  ⟨7, 241, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_63 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 63 :=
  ⟨11, 241, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_64 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 64 :=
  ⟨5, 251, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_65 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 65 :=
  ⟨3, 257, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_66 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 66 :=
  ⟨7, 257, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_67 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 67 :=
  ⟨5, 263, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_68 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 68 :=
  ⟨3, 269, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_69 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 69 :=
  ⟨5, 271, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_70 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 70 :=
  ⟨3, 277, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_71 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 71 :=
  ⟨3, 281, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_72 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 72 :=
  ⟨5, 283, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_73 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 73 :=
  ⟨11, 281, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_74 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 74 :=
  ⟨3, 293, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_75 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 75 :=
  ⟨7, 293, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_76 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 76 :=
  ⟨11, 293, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_77 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 77 :=
  ⟨31, 277, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_78 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 78 :=
  ⟨5, 307, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_79 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 79 :=
  ⟨3, 313, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_80 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 80 :=
  ⟨3, 317, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_81 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 81 :=
  ⟨7, 317, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_82 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 82 :=
  ⟨11, 317, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_83 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 83 :=
  ⟨19, 313, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_84 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 84 :=
  ⟨5, 331, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_85 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 85 :=
  ⟨3, 337, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_86 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 86 :=
  ⟨7, 337, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_87 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 87 :=
  ⟨11, 337, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_88 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 88 :=
  ⟨3, 349, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_89 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 89 :=
  ⟨3, 353, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_90 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 90 :=
  ⟨7, 353, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_91 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 91 :=
  ⟨5, 359, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_92 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 92 :=
  ⟨19, 349, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_93 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 93 :=
  ⟨5, 367, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_94 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 94 :=
  ⟨3, 373, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_95 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 95 :=
  ⟨7, 373, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_96 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 96 :=
  ⟨5, 379, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_97 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 97 :=
  ⟨5, 383, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_98 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 98 :=
  ⟨3, 389, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_99 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 99 :=
  ⟨7, 389, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_100 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 100 :=
  ⟨3, 397, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_101 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 101 :=
  ⟨3, 401, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_102 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 102 :=
  ⟨7, 401, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_103 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 103 :=
  ⟨3, 409, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_104 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 104 :=
  ⟨7, 409, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_105 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 105 :=
  ⟨11, 409, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_106 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 106 :=
  ⟨3, 421, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_107 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 107 :=
  ⟨7, 421, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_108 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 108 :=
  ⟨11, 421, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_109 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 109 :=
  ⟨3, 433, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_110 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 110 :=
  ⟨7, 433, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_111 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 111 :=
  ⟨5, 439, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_112 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 112 :=
  ⟨5, 443, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_113 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 113 :=
  ⟨3, 449, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_114 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 114 :=
  ⟨7, 449, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_115 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 115 :=
  ⟨3, 457, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_116 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 116 :=
  ⟨3, 461, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_117 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 117 :=
  ⟨5, 463, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_118 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 118 :=
  ⟨5, 467, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_119 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 119 :=
  ⟨13, 463, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_120 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 120 :=
  ⟨13, 467, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_121 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 121 :=
  ⟨5, 479, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_122 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 122 :=
  ⟨31, 457, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_123 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 123 :=
  ⟨5, 487, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_124 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 124 :=
  ⟨5, 491, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_125 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 125 :=
  ⟨13, 487, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_126 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 126 :=
  ⟨5, 499, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_127 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 127 :=
  ⟨5, 503, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_128 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 128 :=
  ⟨3, 509, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_129 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 129 :=
  ⟨7, 509, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_130 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 130 :=
  ⟨11, 509, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_131 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 131 :=
  ⟨3, 521, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_132 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 132 :=
  ⟨5, 523, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_133 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 133 :=
  ⟨11, 521, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_134 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 134 :=
  ⟨13, 523, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_135 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 135 :=
  ⟨17, 523, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_136 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 136 :=
  ⟨3, 541, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_137 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 137 :=
  ⟨7, 541, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_138 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 138 :=
  ⟨5, 547, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_139 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 139 :=
  ⟨47, 509, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_140 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 140 :=
  ⟨3, 557, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_141 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 141 :=
  ⟨7, 557, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_142 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 142 :=
  ⟨5, 563, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_143 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 143 :=
  ⟨3, 569, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_144 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 144 :=
  ⟨5, 571, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_145 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 145 :=
  ⟨3, 577, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_146 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 146 :=
  ⟨7, 577, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_147 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 147 :=
  ⟨11, 577, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_148 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 148 :=
  ⟨5, 587, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_149 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 149 :=
  ⟨3, 593, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_150 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 150 :=
  ⟨7, 593, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_151 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 151 :=
  ⟨3, 601, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_152 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 152 :=
  ⟨7, 601, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_153 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 153 :=
  ⟨5, 607, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_154 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 154 :=
  ⟨3, 613, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_155 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 155 :=
  ⟨3, 617, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_156 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 156 :=
  ⟨5, 619, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_157 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 157 :=
  ⟨11, 617, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_158 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 158 :=
  ⟨13, 619, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_159 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 159 :=
  ⟨5, 631, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_160 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 160 :=
  ⟨23, 617, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_161 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 161 :=
  ⟨3, 641, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_162 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 162 :=
  ⟨5, 643, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_163 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 163 :=
  ⟨5, 647, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_164 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 164 :=
  ⟨3, 653, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_165 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 165 :=
  ⟨7, 653, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_166 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 166 :=
  ⟨3, 661, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_167 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 167 :=
  ⟨7, 661, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_168 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 168 :=
  ⟨11, 661, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_169 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 169 :=
  ⟨3, 673, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_170 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 170 :=
  ⟨3, 677, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_171 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 171 :=
  ⟨7, 677, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_172 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 172 :=
  ⟨5, 683, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_173 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 173 :=
  ⟨19, 673, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_174 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 174 :=
  ⟨5, 691, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_175 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 175 :=
  ⟨17, 683, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_176 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 176 :=
  ⟨3, 701, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_177 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 177 :=
  ⟨7, 701, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_178 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 178 :=
  ⟨3, 709, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_179 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 179 :=
  ⟨7, 709, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_180 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 180 :=
  ⟨11, 709, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_181 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 181 :=
  ⟨5, 719, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_182 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 182 :=
  ⟨19, 709, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_183 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 183 :=
  ⟨5, 727, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_184 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 184 :=
  ⟨3, 733, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_185 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 185 :=
  ⟨7, 733, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_186 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 186 :=
  ⟨5, 739, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_187 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 187 :=
  ⟨5, 743, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_188 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 188 :=
  ⟨13, 739, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_189 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 189 :=
  ⟨5, 751, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_190 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 190 :=
  ⟨3, 757, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_191 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 191 :=
  ⟨3, 761, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_192 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 192 :=
  ⟨7, 761, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_193 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 193 :=
  ⟨3, 769, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_194 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 194 :=
  ⟨3, 773, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_195 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 195 :=
  ⟨7, 773, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_196 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 196 :=
  ⟨11, 773, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_197 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 197 :=
  ⟨19, 769, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_198 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 198 :=
  ⟨5, 787, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_199 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 199 :=
  ⟨23, 773, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_200 : ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * 200 :=
  ⟨3, 797, by norm_num, by norm_num, Or.inl (by norm_num), by norm_num⟩
private theorem exists_block_1_20 (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ 20) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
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
  · exact exists_20
private theorem exists_block_21_40 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 40) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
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
  · exact exists_40
private theorem exists_block_41_60 (m : ℕ) (hlo : 41 ≤ m) (hhi : m ≤ 60) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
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
  · exact exists_60
private theorem exists_block_61_80 (m : ℕ) (hlo : 61 ≤ m) (hhi : m ≤ 80) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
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
  · exact exists_80
private theorem exists_block_81_100 (m : ℕ) (hlo : 81 ≤ m) (hhi : m ≤ 100) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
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
  · exact exists_100
private theorem exists_block_101_120 (m : ℕ) (hlo : 101 ≤ m) (hhi : m ≤ 120) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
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
  · exact exists_120
private theorem exists_block_121_140 (m : ℕ) (hlo : 121 ≤ m) (hhi : m ≤ 140) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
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
  · exact exists_140
private theorem exists_block_141_160 (m : ℕ) (hlo : 141 ≤ m) (hhi : m ≤ 160) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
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
private theorem exists_block_161_180 (m : ℕ) (hlo : 161 ≤ m) (hhi : m ≤ 180) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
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
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
private theorem exists_block_181_200 (m : ℕ) (hlo : 181 ≤ m) (hhi : m ≤ 200) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  interval_cases m
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200

private theorem exists_of_range (m : ℕ) (hn : 0 < m) (hN : m ≤ 200) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m := by
  rcases Nat.lt_or_ge m 21 with h21 | h21
  · exact exists_block_1_20 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge m 41 with h41 | h41
  · exact exists_block_21_40 m h21 (Nat.lt_succ_iff.mp h41)
  rcases Nat.lt_or_ge m 61 with h61 | h61
  · exact exists_block_41_60 m h41 (Nat.lt_succ_iff.mp h61)
  rcases Nat.lt_or_ge m 81 with h81 | h81
  · exact exists_block_61_80 m h61 (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge m 101 with h101 | h101
  · exact exists_block_81_100 m h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge m 121 with h121 | h121
  · exact exists_block_101_120 m h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge m 141 with h141 | h141
  · exact exists_block_121_140 m h121 (Nat.lt_succ_iff.mp h141)
  rcases Nat.lt_or_ge m 161 with h161 | h161
  · exact exists_block_141_160 m h141 (Nat.lt_succ_iff.mp h161)
  rcases Nat.lt_or_ge m 181 with h181 | h181
  · exact exists_block_161_180 m h161 (Nat.lt_succ_iff.mp h181)
  exact exists_block_181_200 m h181 hN

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 200 → ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m

def H2 : Prop :=
  ∀ m : ℕ, 200 < m → ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ (q.Prime ∨ q.IsSemiprime) ∧ p + q = 4 * m

theorem H1_holds : H1 := by
  intro m hm hN
  exact exists_of_range m hm hN

theorem main : H1 → H2 → OMA.R_OeisA105020_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 200 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_OeisA105020_conjecture_R1_H1_R1_H1_R1
