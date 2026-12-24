import OMAReductions.R_oeis_a273875_R1_H2_R1_H1_R1
import Mathlib

/-
  Explicit witnesses for 64 < m ≤ 240 of H1 of oeis-a273875.R1.H2.R1.H1.R1; cases excluded by side hypotheses are discharged by contradiction.
  The leftover is the same statement for m > 240.
-/

namespace OMA.R_oeis_a273875_R1_H2_R1_H1_R1_H1_R1

private theorem exists_65 (hp1 : ¬ 4 ∣ 65) (hp2 : 3 ∣ 65) (hp3 : ¬ 9 ∣ 65) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (65 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_66 (hp1 : ¬ 4 ∣ 66) (hp2 : 3 ∣ 66) (hp3 : ¬ 9 ∣ 66) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (66 : ℤ) :=
  by exact ⟨0, 7, 4, 1, 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_67 (hp1 : ¬ 4 ∣ 67) (hp2 : 3 ∣ 67) (hp3 : ¬ 9 ∣ 67) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (67 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_68 (hp1 : ¬ 4 ∣ 68) (hp2 : 3 ∣ 68) (hp3 : ¬ 9 ∣ 68) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (68 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_69 (hp1 : ¬ 4 ∣ 69) (hp2 : 3 ∣ 69) (hp3 : ¬ 9 ∣ 69) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (69 : ℤ) :=
  by exact ⟨1, 2, 0, 8, 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_70 (hp1 : ¬ 4 ∣ 70) (hp2 : 3 ∣ 70) (hp3 : ¬ 9 ∣ 70) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (70 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_71 (hp1 : ¬ 4 ∣ 71) (hp2 : 3 ∣ 71) (hp3 : ¬ 9 ∣ 71) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (71 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_72 (hp1 : ¬ 4 ∣ 72) (hp2 : 3 ∣ 72) (hp3 : ¬ 9 ∣ 72) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (72 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_73 (hp1 : ¬ 4 ∣ 73) (hp2 : 3 ∣ 73) (hp3 : ¬ 9 ∣ 73) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (73 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_74 (hp1 : ¬ 4 ∣ 74) (hp2 : 3 ∣ 74) (hp3 : ¬ 9 ∣ 74) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (74 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_75 (hp1 : ¬ 4 ∣ 75) (hp2 : 3 ∣ 75) (hp3 : ¬ 9 ∣ 75) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (75 : ℤ) :=
  by exact ⟨0, 5, 7, (-1 : ℤ), 1, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_76 (hp1 : ¬ 4 ∣ 76) (hp2 : 3 ∣ 76) (hp3 : ¬ 9 ∣ 76) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (76 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_77 (hp1 : ¬ 4 ∣ 77) (hp2 : 3 ∣ 77) (hp3 : ¬ 9 ∣ 77) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (77 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_78 (hp1 : ¬ 4 ∣ 78) (hp2 : 3 ∣ 78) (hp3 : ¬ 9 ∣ 78) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (78 : ℤ) :=
  by exact ⟨0, 7, (-5 : ℤ), 2, 1, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_79 (hp1 : ¬ 4 ∣ 79) (hp2 : 3 ∣ 79) (hp3 : ¬ 9 ∣ 79) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (79 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_80 (hp1 : ¬ 4 ∣ 80) (hp2 : 3 ∣ 80) (hp3 : ¬ 9 ∣ 80) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (80 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_81 (hp1 : ¬ 4 ∣ 81) (hp2 : 3 ∣ 81) (hp3 : ¬ 9 ∣ 81) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (81 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_82 (hp1 : ¬ 4 ∣ 82) (hp2 : 3 ∣ 82) (hp3 : ¬ 9 ∣ 82) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (82 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_83 (hp1 : ¬ 4 ∣ 83) (hp2 : 3 ∣ 83) (hp3 : ¬ 9 ∣ 83) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (83 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_84 (hp1 : ¬ 4 ∣ 84) (hp2 : 3 ∣ 84) (hp3 : ¬ 9 ∣ 84) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (84 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_85 (hp1 : ¬ 4 ∣ 85) (hp2 : 3 ∣ 85) (hp3 : ¬ 9 ∣ 85) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (85 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_86 (hp1 : ¬ 4 ∣ 86) (hp2 : 3 ∣ 86) (hp3 : ¬ 9 ∣ 86) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (86 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_87 (hp1 : ¬ 4 ∣ 87) (hp2 : 3 ∣ 87) (hp3 : ¬ 9 ∣ 87) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (87 : ℤ) :=
  by exact ⟨3, 7, (-5 : ℤ), 2, 1, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_88 (hp1 : ¬ 4 ∣ 88) (hp2 : 3 ∣ 88) (hp3 : ¬ 9 ∣ 88) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (88 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_89 (hp1 : ¬ 4 ∣ 89) (hp2 : 3 ∣ 89) (hp3 : ¬ 9 ∣ 89) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (89 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_90 (hp1 : ¬ 4 ∣ 90) (hp2 : 3 ∣ 90) (hp3 : ¬ 9 ∣ 90) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (90 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_91 (hp1 : ¬ 4 ∣ 91) (hp2 : 3 ∣ 91) (hp3 : ¬ 9 ∣ 91) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (91 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_92 (hp1 : ¬ 4 ∣ 92) (hp2 : 3 ∣ 92) (hp3 : ¬ 9 ∣ 92) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (92 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_93 (hp1 : ¬ 4 ∣ 93) (hp2 : 3 ∣ 93) (hp3 : ¬ 9 ∣ 93) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (93 : ℤ) :=
  by exact ⟨4, 2, (-8 : ℤ), (-3 : ℤ), 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_94 (hp1 : ¬ 4 ∣ 94) (hp2 : 3 ∣ 94) (hp3 : ¬ 9 ∣ 94) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (94 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_95 (hp1 : ¬ 4 ∣ 95) (hp2 : 3 ∣ 95) (hp3 : ¬ 9 ∣ 95) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (95 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_96 (hp1 : ¬ 4 ∣ 96) (hp2 : 3 ∣ 96) (hp3 : ¬ 9 ∣ 96) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (96 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_97 (hp1 : ¬ 4 ∣ 97) (hp2 : 3 ∣ 97) (hp3 : ¬ 9 ∣ 97) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (97 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_98 (hp1 : ¬ 4 ∣ 98) (hp2 : 3 ∣ 98) (hp3 : ¬ 9 ∣ 98) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (98 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_99 (hp1 : ¬ 4 ∣ 99) (hp2 : 3 ∣ 99) (hp3 : ¬ 9 ∣ 99) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (99 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_100 (hp1 : ¬ 4 ∣ 100) (hp2 : 3 ∣ 100) (hp3 : ¬ 9 ∣ 100) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (100 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_101 (hp1 : ¬ 4 ∣ 101) (hp2 : 3 ∣ 101) (hp3 : ¬ 9 ∣ 101) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (101 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_102 (hp1 : ¬ 4 ∣ 102) (hp2 : 3 ∣ 102) (hp3 : ¬ 9 ∣ 102) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (102 : ℤ) :=
  by exact ⟨1, 1, (-8 : ℤ), (-6 : ℤ), 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_103 (hp1 : ¬ 4 ∣ 103) (hp2 : 3 ∣ 103) (hp3 : ¬ 9 ∣ 103) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (103 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_104 (hp1 : ¬ 4 ∣ 104) (hp2 : 3 ∣ 104) (hp3 : ¬ 9 ∣ 104) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (104 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_105 (hp1 : ¬ 4 ∣ 105) (hp2 : 3 ∣ 105) (hp3 : ¬ 9 ∣ 105) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (105 : ℤ) :=
  by exact ⟨0, 10, 2, 1, 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_106 (hp1 : ¬ 4 ∣ 106) (hp2 : 3 ∣ 106) (hp3 : ¬ 9 ∣ 106) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (106 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_107 (hp1 : ¬ 4 ∣ 107) (hp2 : 3 ∣ 107) (hp3 : ¬ 9 ∣ 107) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (107 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_108 (hp1 : ¬ 4 ∣ 108) (hp2 : 3 ∣ 108) (hp3 : ¬ 9 ∣ 108) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (108 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_109 (hp1 : ¬ 4 ∣ 109) (hp2 : 3 ∣ 109) (hp3 : ¬ 9 ∣ 109) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (109 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_110 (hp1 : ¬ 4 ∣ 110) (hp2 : 3 ∣ 110) (hp3 : ¬ 9 ∣ 110) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (110 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_111 (hp1 : ¬ 4 ∣ 111) (hp2 : 3 ∣ 111) (hp3 : ¬ 9 ∣ 111) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (111 : ℤ) :=
  by exact ⟨1, 2, (-5 : ℤ), (-9 : ℤ), 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_112 (hp1 : ¬ 4 ∣ 112) (hp2 : 3 ∣ 112) (hp3 : ¬ 9 ∣ 112) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (112 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_113 (hp1 : ¬ 4 ∣ 113) (hp2 : 3 ∣ 113) (hp3 : ¬ 9 ∣ 113) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (113 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_114 (hp1 : ¬ 4 ∣ 114) (hp2 : 3 ∣ 114) (hp3 : ¬ 9 ∣ 114) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (114 : ℤ) :=
  by exact ⟨2, 2, (-5 : ℤ), (-9 : ℤ), 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_115 (hp1 : ¬ 4 ∣ 115) (hp2 : 3 ∣ 115) (hp3 : ¬ 9 ∣ 115) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (115 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_116 (hp1 : ¬ 4 ∣ 116) (hp2 : 3 ∣ 116) (hp3 : ¬ 9 ∣ 116) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (116 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_117 (hp1 : ¬ 4 ∣ 117) (hp2 : 3 ∣ 117) (hp3 : ¬ 9 ∣ 117) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (117 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_118 (hp1 : ¬ 4 ∣ 118) (hp2 : 3 ∣ 118) (hp3 : ¬ 9 ∣ 118) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (118 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_119 (hp1 : ¬ 4 ∣ 119) (hp2 : 3 ∣ 119) (hp3 : ¬ 9 ∣ 119) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (119 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_120 (hp1 : ¬ 4 ∣ 120) (hp2 : 3 ∣ 120) (hp3 : ¬ 9 ∣ 120) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (120 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_121 (hp1 : ¬ 4 ∣ 121) (hp2 : 3 ∣ 121) (hp3 : ¬ 9 ∣ 121) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (121 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_122 (hp1 : ¬ 4 ∣ 122) (hp2 : 3 ∣ 122) (hp3 : ¬ 9 ∣ 122) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (122 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_123 (hp1 : ¬ 4 ∣ 123) (hp2 : 3 ∣ 123) (hp3 : ¬ 9 ∣ 123) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (123 : ℤ) :=
  by exact ⟨5, 3, (-5 : ℤ), 8, 1, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_124 (hp1 : ¬ 4 ∣ 124) (hp2 : 3 ∣ 124) (hp3 : ¬ 9 ∣ 124) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (124 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_125 (hp1 : ¬ 4 ∣ 125) (hp2 : 3 ∣ 125) (hp3 : ¬ 9 ∣ 125) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (125 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_126 (hp1 : ¬ 4 ∣ 126) (hp2 : 3 ∣ 126) (hp3 : ¬ 9 ∣ 126) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (126 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_127 (hp1 : ¬ 4 ∣ 127) (hp2 : 3 ∣ 127) (hp3 : ¬ 9 ∣ 127) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (127 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_128 (hp1 : ¬ 4 ∣ 128) (hp2 : 3 ∣ 128) (hp3 : ¬ 9 ∣ 128) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (128 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_129 (hp1 : ¬ 4 ∣ 129) (hp2 : 3 ∣ 129) (hp3 : ¬ 9 ∣ 129) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (129 : ℤ) :=
  by exact ⟨1, 8, 8, 0, 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_130 (hp1 : ¬ 4 ∣ 130) (hp2 : 3 ∣ 130) (hp3 : ¬ 9 ∣ 130) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (130 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_131 (hp1 : ¬ 4 ∣ 131) (hp2 : 3 ∣ 131) (hp3 : ¬ 9 ∣ 131) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (131 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_132 (hp1 : ¬ 4 ∣ 132) (hp2 : 3 ∣ 132) (hp3 : ¬ 9 ∣ 132) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (132 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_133 (hp1 : ¬ 4 ∣ 133) (hp2 : 3 ∣ 133) (hp3 : ¬ 9 ∣ 133) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (133 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_134 (hp1 : ¬ 4 ∣ 134) (hp2 : 3 ∣ 134) (hp3 : ¬ 9 ∣ 134) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (134 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_135 (hp1 : ¬ 4 ∣ 135) (hp2 : 3 ∣ 135) (hp3 : ¬ 9 ∣ 135) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (135 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_136 (hp1 : ¬ 4 ∣ 136) (hp2 : 3 ∣ 136) (hp3 : ¬ 9 ∣ 136) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (136 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_137 (hp1 : ¬ 4 ∣ 137) (hp2 : 3 ∣ 137) (hp3 : ¬ 9 ∣ 137) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (137 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_138 (hp1 : ¬ 4 ∣ 138) (hp2 : 3 ∣ 138) (hp3 : ¬ 9 ∣ 138) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (138 : ℤ) :=
  by exact ⟨1, 3, (-8 : ℤ), (-8 : ℤ), 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_139 (hp1 : ¬ 4 ∣ 139) (hp2 : 3 ∣ 139) (hp3 : ¬ 9 ∣ 139) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (139 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_140 (hp1 : ¬ 4 ∣ 140) (hp2 : 3 ∣ 140) (hp3 : ¬ 9 ∣ 140) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (140 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_141 (hp1 : ¬ 4 ∣ 141) (hp2 : 3 ∣ 141) (hp3 : ¬ 9 ∣ 141) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (141 : ℤ) :=
  by exact ⟨2, 3, (-8 : ℤ), (-8 : ℤ), 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_142 (hp1 : ¬ 4 ∣ 142) (hp2 : 3 ∣ 142) (hp3 : ¬ 9 ∣ 142) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (142 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_143 (hp1 : ¬ 4 ∣ 143) (hp2 : 3 ∣ 143) (hp3 : ¬ 9 ∣ 143) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (143 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_144 (hp1 : ¬ 4 ∣ 144) (hp2 : 3 ∣ 144) (hp3 : ¬ 9 ∣ 144) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (144 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_145 (hp1 : ¬ 4 ∣ 145) (hp2 : 3 ∣ 145) (hp3 : ¬ 9 ∣ 145) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (145 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_146 (hp1 : ¬ 4 ∣ 146) (hp2 : 3 ∣ 146) (hp3 : ¬ 9 ∣ 146) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (146 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_147 (hp1 : ¬ 4 ∣ 147) (hp2 : 3 ∣ 147) (hp3 : ¬ 9 ∣ 147) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (147 : ℤ) :=
  by exact ⟨0, 7, 7, 7, 7, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_148 (hp1 : ¬ 4 ∣ 148) (hp2 : 3 ∣ 148) (hp3 : ¬ 9 ∣ 148) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (148 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_149 (hp1 : ¬ 4 ∣ 149) (hp2 : 3 ∣ 149) (hp3 : ¬ 9 ∣ 149) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (149 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_150 (hp1 : ¬ 4 ∣ 150) (hp2 : 3 ∣ 150) (hp3 : ¬ 9 ∣ 150) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (150 : ℤ) :=
  by exact ⟨1, 6, (-8 : ℤ), 7, 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_151 (hp1 : ¬ 4 ∣ 151) (hp2 : 3 ∣ 151) (hp3 : ¬ 9 ∣ 151) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (151 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_152 (hp1 : ¬ 4 ∣ 152) (hp2 : 3 ∣ 152) (hp3 : ¬ 9 ∣ 152) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (152 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_153 (hp1 : ¬ 4 ∣ 153) (hp2 : 3 ∣ 153) (hp3 : ¬ 9 ∣ 153) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (153 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_154 (hp1 : ¬ 4 ∣ 154) (hp2 : 3 ∣ 154) (hp3 : ¬ 9 ∣ 154) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (154 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_155 (hp1 : ¬ 4 ∣ 155) (hp2 : 3 ∣ 155) (hp3 : ¬ 9 ∣ 155) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (155 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_156 (hp1 : ¬ 4 ∣ 156) (hp2 : 3 ∣ 156) (hp3 : ¬ 9 ∣ 156) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (156 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_157 (hp1 : ¬ 4 ∣ 157) (hp2 : 3 ∣ 157) (hp3 : ¬ 9 ∣ 157) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (157 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_158 (hp1 : ¬ 4 ∣ 158) (hp2 : 3 ∣ 158) (hp3 : ¬ 9 ∣ 158) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (158 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_159 (hp1 : ¬ 4 ∣ 159) (hp2 : 3 ∣ 159) (hp3 : ¬ 9 ∣ 159) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (159 : ℤ) :=
  by exact ⟨1, 10, (-7 : ℤ), 3, 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_160 (hp1 : ¬ 4 ∣ 160) (hp2 : 3 ∣ 160) (hp3 : ¬ 9 ∣ 160) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (160 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_161 (hp1 : ¬ 4 ∣ 161) (hp2 : 3 ∣ 161) (hp3 : ¬ 9 ∣ 161) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (161 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_162 (hp1 : ¬ 4 ∣ 162) (hp2 : 3 ∣ 162) (hp3 : ¬ 9 ∣ 162) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (162 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_163 (hp1 : ¬ 4 ∣ 163) (hp2 : 3 ∣ 163) (hp3 : ¬ 9 ∣ 163) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (163 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_164 (hp1 : ¬ 4 ∣ 164) (hp2 : 3 ∣ 164) (hp3 : ¬ 9 ∣ 164) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (164 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_165 (hp1 : ¬ 4 ∣ 165) (hp2 : 3 ∣ 165) (hp3 : ¬ 9 ∣ 165) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (165 : ℤ) :=
  by exact ⟨2, 4, 12, (-1 : ℤ), 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_166 (hp1 : ¬ 4 ∣ 166) (hp2 : 3 ∣ 166) (hp3 : ¬ 9 ∣ 166) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (166 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_167 (hp1 : ¬ 4 ∣ 167) (hp2 : 3 ∣ 167) (hp3 : ¬ 9 ∣ 167) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (167 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_168 (hp1 : ¬ 4 ∣ 168) (hp2 : 3 ∣ 168) (hp3 : ¬ 9 ∣ 168) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (168 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_169 (hp1 : ¬ 4 ∣ 169) (hp2 : 3 ∣ 169) (hp3 : ¬ 9 ∣ 169) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (169 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_170 (hp1 : ¬ 4 ∣ 170) (hp2 : 3 ∣ 170) (hp3 : ¬ 9 ∣ 170) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (170 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_171 (hp1 : ¬ 4 ∣ 171) (hp2 : 3 ∣ 171) (hp3 : ¬ 9 ∣ 171) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (171 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_172 (hp1 : ¬ 4 ∣ 172) (hp2 : 3 ∣ 172) (hp3 : ¬ 9 ∣ 172) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (172 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_173 (hp1 : ¬ 4 ∣ 173) (hp2 : 3 ∣ 173) (hp3 : ¬ 9 ∣ 173) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (173 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_174 (hp1 : ¬ 4 ∣ 174) (hp2 : 3 ∣ 174) (hp3 : ¬ 9 ∣ 174) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (174 : ℤ) :=
  by exact ⟨4, 10, (-7 : ℤ), 3, 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_175 (hp1 : ¬ 4 ∣ 175) (hp2 : 3 ∣ 175) (hp3 : ¬ 9 ∣ 175) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (175 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_176 (hp1 : ¬ 4 ∣ 176) (hp2 : 3 ∣ 176) (hp3 : ¬ 9 ∣ 176) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (176 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_177 (hp1 : ¬ 4 ∣ 177) (hp2 : 3 ∣ 177) (hp3 : ¬ 9 ∣ 177) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (177 : ℤ) :=
  by exact ⟨3, 2, (-8 : ℤ), (-10 : ℤ), 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_178 (hp1 : ¬ 4 ∣ 178) (hp2 : 3 ∣ 178) (hp3 : ¬ 9 ∣ 178) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (178 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_179 (hp1 : ¬ 4 ∣ 179) (hp2 : 3 ∣ 179) (hp3 : ¬ 9 ∣ 179) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (179 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_180 (hp1 : ¬ 4 ∣ 180) (hp2 : 3 ∣ 180) (hp3 : ¬ 9 ∣ 180) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (180 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_181 (hp1 : ¬ 4 ∣ 181) (hp2 : 3 ∣ 181) (hp3 : ¬ 9 ∣ 181) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (181 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_182 (hp1 : ¬ 4 ∣ 182) (hp2 : 3 ∣ 182) (hp3 : ¬ 9 ∣ 182) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (182 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_183 (hp1 : ¬ 4 ∣ 183) (hp2 : 3 ∣ 183) (hp3 : ¬ 9 ∣ 183) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (183 : ℤ) :=
  by exact ⟨2, 3, (-7 : ℤ), (-11 : ℤ), 1, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_184 (hp1 : ¬ 4 ∣ 184) (hp2 : 3 ∣ 184) (hp3 : ¬ 9 ∣ 184) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (184 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_185 (hp1 : ¬ 4 ∣ 185) (hp2 : 3 ∣ 185) (hp3 : ¬ 9 ∣ 185) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (185 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_186 (hp1 : ¬ 4 ∣ 186) (hp2 : 3 ∣ 186) (hp3 : ¬ 9 ∣ 186) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (186 : ℤ) :=
  by exact ⟨5, 4, 12, (-1 : ℤ), 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_187 (hp1 : ¬ 4 ∣ 187) (hp2 : 3 ∣ 187) (hp3 : ¬ 9 ∣ 187) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (187 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_188 (hp1 : ¬ 4 ∣ 188) (hp2 : 3 ∣ 188) (hp3 : ¬ 9 ∣ 188) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (188 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_189 (hp1 : ¬ 4 ∣ 189) (hp2 : 3 ∣ 189) (hp3 : ¬ 9 ∣ 189) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (189 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_190 (hp1 : ¬ 4 ∣ 190) (hp2 : 3 ∣ 190) (hp3 : ¬ 9 ∣ 190) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (190 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_191 (hp1 : ¬ 4 ∣ 191) (hp2 : 3 ∣ 191) (hp3 : ¬ 9 ∣ 191) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (191 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_192 (hp1 : ¬ 4 ∣ 192) (hp2 : 3 ∣ 192) (hp3 : ¬ 9 ∣ 192) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (192 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_193 (hp1 : ¬ 4 ∣ 193) (hp2 : 3 ∣ 193) (hp3 : ¬ 9 ∣ 193) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (193 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_194 (hp1 : ¬ 4 ∣ 194) (hp2 : 3 ∣ 194) (hp3 : ¬ 9 ∣ 194) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (194 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_195 (hp1 : ¬ 4 ∣ 195) (hp2 : 3 ∣ 195) (hp3 : ¬ 9 ∣ 195) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (195 : ℤ) :=
  by exact ⟨4, 3, (-7 : ℤ), (-11 : ℤ), 1, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_196 (hp1 : ¬ 4 ∣ 196) (hp2 : 3 ∣ 196) (hp3 : ¬ 9 ∣ 196) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (196 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_197 (hp1 : ¬ 4 ∣ 197) (hp2 : 3 ∣ 197) (hp3 : ¬ 9 ∣ 197) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (197 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_198 (hp1 : ¬ 4 ∣ 198) (hp2 : 3 ∣ 198) (hp3 : ¬ 9 ∣ 198) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (198 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_199 (hp1 : ¬ 4 ∣ 199) (hp2 : 3 ∣ 199) (hp3 : ¬ 9 ∣ 199) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (199 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_200 (hp1 : ¬ 4 ∣ 200) (hp2 : 3 ∣ 200) (hp3 : ¬ 9 ∣ 200) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (200 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_201 (hp1 : ¬ 4 ∣ 201) (hp2 : 3 ∣ 201) (hp3 : ¬ 9 ∣ 201) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (201 : ℤ) :=
  by exact ⟨0, 2, 14, 1, 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_202 (hp1 : ¬ 4 ∣ 202) (hp2 : 3 ∣ 202) (hp3 : ¬ 9 ∣ 202) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (202 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_203 (hp1 : ¬ 4 ∣ 203) (hp2 : 3 ∣ 203) (hp3 : ¬ 9 ∣ 203) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (203 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_204 (hp1 : ¬ 4 ∣ 204) (hp2 : 3 ∣ 204) (hp3 : ¬ 9 ∣ 204) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (204 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_205 (hp1 : ¬ 4 ∣ 205) (hp2 : 3 ∣ 205) (hp3 : ¬ 9 ∣ 205) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (205 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_206 (hp1 : ¬ 4 ∣ 206) (hp2 : 3 ∣ 206) (hp3 : ¬ 9 ∣ 206) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (206 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_207 (hp1 : ¬ 4 ∣ 207) (hp2 : 3 ∣ 207) (hp3 : ¬ 9 ∣ 207) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (207 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_208 (hp1 : ¬ 4 ∣ 208) (hp2 : 3 ∣ 208) (hp3 : ¬ 9 ∣ 208) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (208 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_209 (hp1 : ¬ 4 ∣ 209) (hp2 : 3 ∣ 209) (hp3 : ¬ 9 ∣ 209) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (209 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_210 (hp1 : ¬ 4 ∣ 210) (hp2 : 3 ∣ 210) (hp3 : ¬ 9 ∣ 210) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (210 : ℤ) :=
  by exact ⟨1, 4, (-12 : ℤ), (-7 : ℤ), 2, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_211 (hp1 : ¬ 4 ∣ 211) (hp2 : 3 ∣ 211) (hp3 : ¬ 9 ∣ 211) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (211 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_212 (hp1 : ¬ 4 ∣ 212) (hp2 : 3 ∣ 212) (hp3 : ¬ 9 ∣ 212) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (212 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_213 (hp1 : ¬ 4 ∣ 213) (hp2 : 3 ∣ 213) (hp3 : ¬ 9 ∣ 213) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (213 : ℤ) :=
  by exact ⟨0, 7, (-8 : ℤ), 10, 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_214 (hp1 : ¬ 4 ∣ 214) (hp2 : 3 ∣ 214) (hp3 : ¬ 9 ∣ 214) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (214 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_215 (hp1 : ¬ 4 ∣ 215) (hp2 : 3 ∣ 215) (hp3 : ¬ 9 ∣ 215) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (215 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_216 (hp1 : ¬ 4 ∣ 216) (hp2 : 3 ∣ 216) (hp3 : ¬ 9 ∣ 216) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (216 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_217 (hp1 : ¬ 4 ∣ 217) (hp2 : 3 ∣ 217) (hp3 : ¬ 9 ∣ 217) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (217 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_218 (hp1 : ¬ 4 ∣ 218) (hp2 : 3 ∣ 218) (hp3 : ¬ 9 ∣ 218) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (218 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_219 (hp1 : ¬ 4 ∣ 219) (hp2 : 3 ∣ 219) (hp3 : ¬ 9 ∣ 219) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (219 : ℤ) :=
  by exact ⟨1, 11, 4, 9, 8, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_220 (hp1 : ¬ 4 ∣ 220) (hp2 : 3 ∣ 220) (hp3 : ¬ 9 ∣ 220) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (220 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_221 (hp1 : ¬ 4 ∣ 221) (hp2 : 3 ∣ 221) (hp3 : ¬ 9 ∣ 221) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (221 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_222 (hp1 : ¬ 4 ∣ 222) (hp2 : 3 ∣ 222) (hp3 : ¬ 9 ∣ 222) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (222 : ℤ) :=
  by exact ⟨0, 2, (-7 : ℤ), (-13 : ℤ), 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_223 (hp1 : ¬ 4 ∣ 223) (hp2 : 3 ∣ 223) (hp3 : ¬ 9 ∣ 223) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (223 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_224 (hp1 : ¬ 4 ∣ 224) (hp2 : 3 ∣ 224) (hp3 : ¬ 9 ∣ 224) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (224 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_225 (hp1 : ¬ 4 ∣ 225) (hp2 : 3 ∣ 225) (hp3 : ¬ 9 ∣ 225) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (225 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_226 (hp1 : ¬ 4 ∣ 226) (hp2 : 3 ∣ 226) (hp3 : ¬ 9 ∣ 226) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (226 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_227 (hp1 : ¬ 4 ∣ 227) (hp2 : 3 ∣ 227) (hp3 : ¬ 9 ∣ 227) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (227 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_228 (hp1 : ¬ 4 ∣ 228) (hp2 : 3 ∣ 228) (hp3 : ¬ 9 ∣ 228) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (228 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_229 (hp1 : ¬ 4 ∣ 229) (hp2 : 3 ∣ 229) (hp3 : ¬ 9 ∣ 229) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (229 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_230 (hp1 : ¬ 4 ∣ 230) (hp2 : 3 ∣ 230) (hp3 : ¬ 9 ∣ 230) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (230 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_231 (hp1 : ¬ 4 ∣ 231) (hp2 : 3 ∣ 231) (hp3 : ¬ 9 ∣ 231) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (231 : ℤ) :=
  by exact ⟨1, 10, (-9 : ℤ), 7, 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_232 (hp1 : ¬ 4 ∣ 232) (hp2 : 3 ∣ 232) (hp3 : ¬ 9 ∣ 232) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (232 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_233 (hp1 : ¬ 4 ∣ 233) (hp2 : 3 ∣ 233) (hp3 : ¬ 9 ∣ 233) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (233 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_234 (hp1 : ¬ 4 ∣ 234) (hp2 : 3 ∣ 234) (hp3 : ¬ 9 ∣ 234) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (234 : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_235 (hp1 : ¬ 4 ∣ 235) (hp2 : 3 ∣ 235) (hp3 : ¬ 9 ∣ 235) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (235 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_236 (hp1 : ¬ 4 ∣ 236) (hp2 : 3 ∣ 236) (hp3 : ¬ 9 ∣ 236) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (236 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_237 (hp1 : ¬ 4 ∣ 237) (hp2 : 3 ∣ 237) (hp3 : ¬ 9 ∣ 237) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (237 : ℤ) :=
  by exact ⟨0, 4, (-5 : ℤ), 14, 4, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_238 (hp1 : ¬ 4 ∣ 238) (hp2 : 3 ∣ 238) (hp3 : ¬ 9 ∣ 238) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (238 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_239 (hp1 : ¬ 4 ∣ 239) (hp2 : 3 ∣ 239) (hp3 : ¬ 9 ∣ 239) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (239 : ℤ) :=
  by have _ := hp1; have _ := hp3; exact absurd hp2 (by decide)
private theorem exists_240 (hp1 : ¬ 4 ∣ 240) (hp2 : 3 ∣ 240) (hp3 : ¬ 9 ∣ 240) : ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (240 : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd (by decide) hp1
private theorem exists_block_65_84 (m : ℕ) (hlo : 65 ≤ m) (hhi : m ≤ 84) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  interval_cases m
  · exact exists_65 hp1 hp2 hp3
  · exact exists_66 hp1 hp2 hp3
  · exact exists_67 hp1 hp2 hp3
  · exact exists_68 hp1 hp2 hp3
  · exact exists_69 hp1 hp2 hp3
  · exact exists_70 hp1 hp2 hp3
  · exact exists_71 hp1 hp2 hp3
  · exact exists_72 hp1 hp2 hp3
  · exact exists_73 hp1 hp2 hp3
  · exact exists_74 hp1 hp2 hp3
  · exact exists_75 hp1 hp2 hp3
  · exact exists_76 hp1 hp2 hp3
  · exact exists_77 hp1 hp2 hp3
  · exact exists_78 hp1 hp2 hp3
  · exact exists_79 hp1 hp2 hp3
  · exact exists_80 hp1 hp2 hp3
  · exact exists_81 hp1 hp2 hp3
  · exact exists_82 hp1 hp2 hp3
  · exact exists_83 hp1 hp2 hp3
  · exact exists_84 hp1 hp2 hp3
private theorem exists_block_85_104 (m : ℕ) (hlo : 85 ≤ m) (hhi : m ≤ 104) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  interval_cases m
  · exact exists_85 hp1 hp2 hp3
  · exact exists_86 hp1 hp2 hp3
  · exact exists_87 hp1 hp2 hp3
  · exact exists_88 hp1 hp2 hp3
  · exact exists_89 hp1 hp2 hp3
  · exact exists_90 hp1 hp2 hp3
  · exact exists_91 hp1 hp2 hp3
  · exact exists_92 hp1 hp2 hp3
  · exact exists_93 hp1 hp2 hp3
  · exact exists_94 hp1 hp2 hp3
  · exact exists_95 hp1 hp2 hp3
  · exact exists_96 hp1 hp2 hp3
  · exact exists_97 hp1 hp2 hp3
  · exact exists_98 hp1 hp2 hp3
  · exact exists_99 hp1 hp2 hp3
  · exact exists_100 hp1 hp2 hp3
  · exact exists_101 hp1 hp2 hp3
  · exact exists_102 hp1 hp2 hp3
  · exact exists_103 hp1 hp2 hp3
  · exact exists_104 hp1 hp2 hp3
private theorem exists_block_105_124 (m : ℕ) (hlo : 105 ≤ m) (hhi : m ≤ 124) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  interval_cases m
  · exact exists_105 hp1 hp2 hp3
  · exact exists_106 hp1 hp2 hp3
  · exact exists_107 hp1 hp2 hp3
  · exact exists_108 hp1 hp2 hp3
  · exact exists_109 hp1 hp2 hp3
  · exact exists_110 hp1 hp2 hp3
  · exact exists_111 hp1 hp2 hp3
  · exact exists_112 hp1 hp2 hp3
  · exact exists_113 hp1 hp2 hp3
  · exact exists_114 hp1 hp2 hp3
  · exact exists_115 hp1 hp2 hp3
  · exact exists_116 hp1 hp2 hp3
  · exact exists_117 hp1 hp2 hp3
  · exact exists_118 hp1 hp2 hp3
  · exact exists_119 hp1 hp2 hp3
  · exact exists_120 hp1 hp2 hp3
  · exact exists_121 hp1 hp2 hp3
  · exact exists_122 hp1 hp2 hp3
  · exact exists_123 hp1 hp2 hp3
  · exact exists_124 hp1 hp2 hp3
private theorem exists_block_125_144 (m : ℕ) (hlo : 125 ≤ m) (hhi : m ≤ 144) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  interval_cases m
  · exact exists_125 hp1 hp2 hp3
  · exact exists_126 hp1 hp2 hp3
  · exact exists_127 hp1 hp2 hp3
  · exact exists_128 hp1 hp2 hp3
  · exact exists_129 hp1 hp2 hp3
  · exact exists_130 hp1 hp2 hp3
  · exact exists_131 hp1 hp2 hp3
  · exact exists_132 hp1 hp2 hp3
  · exact exists_133 hp1 hp2 hp3
  · exact exists_134 hp1 hp2 hp3
  · exact exists_135 hp1 hp2 hp3
  · exact exists_136 hp1 hp2 hp3
  · exact exists_137 hp1 hp2 hp3
  · exact exists_138 hp1 hp2 hp3
  · exact exists_139 hp1 hp2 hp3
  · exact exists_140 hp1 hp2 hp3
  · exact exists_141 hp1 hp2 hp3
  · exact exists_142 hp1 hp2 hp3
  · exact exists_143 hp1 hp2 hp3
  · exact exists_144 hp1 hp2 hp3
private theorem exists_block_145_164 (m : ℕ) (hlo : 145 ≤ m) (hhi : m ≤ 164) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  interval_cases m
  · exact exists_145 hp1 hp2 hp3
  · exact exists_146 hp1 hp2 hp3
  · exact exists_147 hp1 hp2 hp3
  · exact exists_148 hp1 hp2 hp3
  · exact exists_149 hp1 hp2 hp3
  · exact exists_150 hp1 hp2 hp3
  · exact exists_151 hp1 hp2 hp3
  · exact exists_152 hp1 hp2 hp3
  · exact exists_153 hp1 hp2 hp3
  · exact exists_154 hp1 hp2 hp3
  · exact exists_155 hp1 hp2 hp3
  · exact exists_156 hp1 hp2 hp3
  · exact exists_157 hp1 hp2 hp3
  · exact exists_158 hp1 hp2 hp3
  · exact exists_159 hp1 hp2 hp3
  · exact exists_160 hp1 hp2 hp3
  · exact exists_161 hp1 hp2 hp3
  · exact exists_162 hp1 hp2 hp3
  · exact exists_163 hp1 hp2 hp3
  · exact exists_164 hp1 hp2 hp3
private theorem exists_block_165_184 (m : ℕ) (hlo : 165 ≤ m) (hhi : m ≤ 184) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  interval_cases m
  · exact exists_165 hp1 hp2 hp3
  · exact exists_166 hp1 hp2 hp3
  · exact exists_167 hp1 hp2 hp3
  · exact exists_168 hp1 hp2 hp3
  · exact exists_169 hp1 hp2 hp3
  · exact exists_170 hp1 hp2 hp3
  · exact exists_171 hp1 hp2 hp3
  · exact exists_172 hp1 hp2 hp3
  · exact exists_173 hp1 hp2 hp3
  · exact exists_174 hp1 hp2 hp3
  · exact exists_175 hp1 hp2 hp3
  · exact exists_176 hp1 hp2 hp3
  · exact exists_177 hp1 hp2 hp3
  · exact exists_178 hp1 hp2 hp3
  · exact exists_179 hp1 hp2 hp3
  · exact exists_180 hp1 hp2 hp3
  · exact exists_181 hp1 hp2 hp3
  · exact exists_182 hp1 hp2 hp3
  · exact exists_183 hp1 hp2 hp3
  · exact exists_184 hp1 hp2 hp3
private theorem exists_block_185_204 (m : ℕ) (hlo : 185 ≤ m) (hhi : m ≤ 204) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  interval_cases m
  · exact exists_185 hp1 hp2 hp3
  · exact exists_186 hp1 hp2 hp3
  · exact exists_187 hp1 hp2 hp3
  · exact exists_188 hp1 hp2 hp3
  · exact exists_189 hp1 hp2 hp3
  · exact exists_190 hp1 hp2 hp3
  · exact exists_191 hp1 hp2 hp3
  · exact exists_192 hp1 hp2 hp3
  · exact exists_193 hp1 hp2 hp3
  · exact exists_194 hp1 hp2 hp3
  · exact exists_195 hp1 hp2 hp3
  · exact exists_196 hp1 hp2 hp3
  · exact exists_197 hp1 hp2 hp3
  · exact exists_198 hp1 hp2 hp3
  · exact exists_199 hp1 hp2 hp3
  · exact exists_200 hp1 hp2 hp3
  · exact exists_201 hp1 hp2 hp3
  · exact exists_202 hp1 hp2 hp3
  · exact exists_203 hp1 hp2 hp3
  · exact exists_204 hp1 hp2 hp3
private theorem exists_block_205_224 (m : ℕ) (hlo : 205 ≤ m) (hhi : m ≤ 224) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  interval_cases m
  · exact exists_205 hp1 hp2 hp3
  · exact exists_206 hp1 hp2 hp3
  · exact exists_207 hp1 hp2 hp3
  · exact exists_208 hp1 hp2 hp3
  · exact exists_209 hp1 hp2 hp3
  · exact exists_210 hp1 hp2 hp3
  · exact exists_211 hp1 hp2 hp3
  · exact exists_212 hp1 hp2 hp3
  · exact exists_213 hp1 hp2 hp3
  · exact exists_214 hp1 hp2 hp3
  · exact exists_215 hp1 hp2 hp3
  · exact exists_216 hp1 hp2 hp3
  · exact exists_217 hp1 hp2 hp3
  · exact exists_218 hp1 hp2 hp3
  · exact exists_219 hp1 hp2 hp3
  · exact exists_220 hp1 hp2 hp3
  · exact exists_221 hp1 hp2 hp3
  · exact exists_222 hp1 hp2 hp3
  · exact exists_223 hp1 hp2 hp3
  · exact exists_224 hp1 hp2 hp3
private theorem exists_block_225_240 (m : ℕ) (hlo : 225 ≤ m) (hhi : m ≤ 240) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  interval_cases m
  · exact exists_225 hp1 hp2 hp3
  · exact exists_226 hp1 hp2 hp3
  · exact exists_227 hp1 hp2 hp3
  · exact exists_228 hp1 hp2 hp3
  · exact exists_229 hp1 hp2 hp3
  · exact exists_230 hp1 hp2 hp3
  · exact exists_231 hp1 hp2 hp3
  · exact exists_232 hp1 hp2 hp3
  · exact exists_233 hp1 hp2 hp3
  · exact exists_234 hp1 hp2 hp3
  · exact exists_235 hp1 hp2 hp3
  · exact exists_236 hp1 hp2 hp3
  · exact exists_237 hp1 hp2 hp3
  · exact exists_238 hp1 hp2 hp3
  · exact exists_239 hp1 hp2 hp3
  · exact exists_240 hp1 hp2 hp3

private theorem exists_of_range (m : ℕ) (hn : 64 < m) (hN : m ≤ 240) (hp1 : ¬ 4 ∣ m) (hp2 : 3 ∣ m) (hp3 : ¬ 9 ∣ m) :
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  rcases Nat.lt_or_ge m 85 with h85 | h85
  · exact exists_block_65_84 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h85) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 105 with h105 | h105
  · exact exists_block_85_104 m h85 (Nat.lt_succ_iff.mp h105) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 125 with h125 | h125
  · exact exists_block_105_124 m h105 (Nat.lt_succ_iff.mp h125) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 145 with h145 | h145
  · exact exists_block_125_144 m h125 (Nat.lt_succ_iff.mp h145) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 165 with h165 | h165
  · exact exists_block_145_164 m h145 (Nat.lt_succ_iff.mp h165) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 185 with h185 | h185
  · exact exists_block_165_184 m h165 (Nat.lt_succ_iff.mp h185) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 205 with h205 | h205
  · exact exists_block_185_204 m h185 (Nat.lt_succ_iff.mp h205) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 225 with h225 | h225
  · exact exists_block_205_224 m h205 (Nat.lt_succ_iff.mp h225) hp1 hp2 hp3
  exact exists_block_225_240 m h225 hN hp1 hp2 hp3

def H1 : Prop :=
  ∀ m : ℕ, 64 < m → m ≤ 240 → ¬ 4 ∣ m → 3 ∣ m → ¬ 9 ∣ m → ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ)

def H2 : Prop :=
  ∀ m : ℕ, 240 < m → ¬ 4 ∣ m → 3 ∣ m → ¬ 9 ∣ m → ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧ x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ)

theorem H1_holds : H1 := by
  intro m hn hN hp1 hp2 hp3
  exact exists_of_range m hn hN hp1 hp2 hp3

theorem main : H1 → H2 → OMA.R_oeis_a273875_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hn hp1 hp2 hp3
  rcases Nat.lt_or_ge 240 m with h | h
  · exact h2 m h hp1 hp2 hp3
  · exact h1 m hn h hp1 hp2 hp3

end OMA.R_oeis_a273875_R1_H2_R1_H1_R1_H1_R1
