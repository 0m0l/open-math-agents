import OMAReductions.R_oeis_a303363_R1
import Mathlib

/-
  Every n with 41 < n ≤ 130 is an explicit sum of two triangular numbers and two
  powers of two (the first exponent even), so a n > 0. The leftover is the same
  positivity claim for every n > 130.
-/

namespace OMA.R_oeis_a303363_R1_H2_R1

open OMA.S_oeis_a303363

private theorem mem_range_sqrt {k t : ℕ} (h : t * t ≤ k) :
    t ∈ Finset.range (k.sqrt + 1) := by
  rw [Finset.mem_range]
  have : t ≤ k.sqrt := Nat.le_sqrt.mpr h
  omega

private theorem mem_range_log {n t : ℕ} (_hn : 0 < n) (h : 2 ^ t ≤ n) :
    t ∈ Finset.range (Nat.log 2 n + 1) := by
  rw [Finset.mem_range]
  have : t ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h
  omega

private theorem pos_of_wit (n x y c d : ℕ)
    (hx : x * x ≤ 2 * n) (hy : y * y ≤ 2 * n)
    (hc : 2 ^ c ≤ n) (hd : 2 ^ d ≤ n)
    (hxy : x ≤ y) (hcd : c ≤ d) (he : 2 ∣ c)
    (heq : x * (x + 1) / 2 + y * (y + 1) / 2 + 2 ^ c + 2 ^ d = n)
    (hn : 0 < n) : 0 < a n := by
  have hmem :
      ⟨x, y, c, d⟩ ∈
        (Finset.range ((2 * n).sqrt + 1) ×ˢ Finset.range ((2 * n).sqrt + 1) ×ˢ
          Finset.range (Nat.log 2 n + 1) ×ˢ Finset.range (Nat.log 2 n + 1)).filter
          fun ⟨x, y, c, d⟩ =>
            x ≤ y ∧ c ≤ d ∧ 2 ∣ c ∧
              x * (x + 1) / 2 + y * (y + 1) / 2 + 2 ^ c + 2 ^ d = n := by
    refine Finset.mem_filter.mpr ⟨?_, hxy, hcd, he, heq⟩
    refine Finset.mem_product.mpr ⟨mem_range_sqrt hx, ?_⟩
    refine Finset.mem_product.mpr ⟨mem_range_sqrt hy, ?_⟩
    exact Finset.mem_product.mpr ⟨mem_range_log hn hc, mem_range_log hn hd⟩
  exact Finset.card_pos.mpr ⟨_, hmem⟩

private theorem pos_42 : 0 < a 42 :=
  pos_of_wit 42 2 8 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_43 : 0 < a 43 :=
  pos_of_wit 43 4 7 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_44 : 0 < a 44 :=
  pos_of_wit 44 6 6 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_45 : 0 < a 45 :=
  pos_of_wit 45 5 7 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_46 : 0 < a 46 :=
  pos_of_wit 46 5 7 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_47 : 0 < a 47 :=
  pos_of_wit 47 0 9 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_48 : 0 < a 48 :=
  pos_of_wit 48 4 8 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_49 : 0 < a 49 :=
  pos_of_wit 49 4 8 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_50 : 0 < a 50 :=
  pos_of_wit 50 2 9 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_51 : 0 < a 51 :=
  pos_of_wit 51 6 7 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_52 : 0 < a 52 :=
  pos_of_wit 52 6 7 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_53 : 0 < a 53 :=
  pos_of_wit 53 5 8 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_54 : 0 < a 54 :=
  pos_of_wit 54 5 8 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_55 : 0 < a 55 :=
  pos_of_wit 55 4 8 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_56 : 0 < a 56 :=
  pos_of_wit 56 5 8 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_57 : 0 < a 57 :=
  pos_of_wit 57 4 9 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_58 : 0 < a 58 :=
  pos_of_wit 58 7 7 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_59 : 0 < a 59 :=
  pos_of_wit 59 6 8 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_60 : 0 < a 60 :=
  pos_of_wit 60 2 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_61 : 0 < a 61 :=
  pos_of_wit 61 2 10 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_62 : 0 < a 62 :=
  pos_of_wit 62 5 9 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_63 : 0 < a 63 :=
  pos_of_wit 63 3 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_64 : 0 < a 64 :=
  pos_of_wit 64 3 10 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_65 : 0 < a 65 :=
  pos_of_wit 65 5 9 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_66 : 0 < a 66 :=
  pos_of_wit 66 7 8 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_67 : 0 < a 67 :=
  pos_of_wit 67 4 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_68 : 0 < a 68 :=
  pos_of_wit 68 6 9 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_69 : 0 < a 69 :=
  pos_of_wit 69 1 11 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_70 : 0 < a 70 :=
  pos_of_wit 70 1 11 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_71 : 0 < a 71 :=
  pos_of_wit 71 2 11 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_72 : 0 < a 72 :=
  pos_of_wit 72 5 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_73 : 0 < a 73 :=
  pos_of_wit 73 5 10 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_74 : 0 < a 74 :=
  pos_of_wit 74 8 8 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_75 : 0 < a 75 :=
  pos_of_wit 75 7 9 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_76 : 0 < a 76 :=
  pos_of_wit 76 7 9 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_77 : 0 < a 77 :=
  pos_of_wit 77 8 8 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_78 : 0 < a 78 :=
  pos_of_wit 78 6 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_79 : 0 < a 79 :=
  pos_of_wit 79 6 10 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_80 : 0 < a 80 :=
  pos_of_wit 80 0 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_81 : 0 < a 81 :=
  pos_of_wit 81 1 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_82 : 0 < a 82 :=
  pos_of_wit 82 1 12 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_83 : 0 < a 83 :=
  pos_of_wit 83 8 9 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_84 : 0 < a 84 :=
  pos_of_wit 84 8 9 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_85 : 0 < a 85 :=
  pos_of_wit 85 7 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_86 : 0 < a 86 :=
  pos_of_wit 86 3 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_87 : 0 < a 87 :=
  pos_of_wit 87 3 12 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_88 : 0 < a 88 :=
  pos_of_wit 88 7 10 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_89 : 0 < a 89 :=
  pos_of_wit 89 6 11 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_90 : 0 < a 90 :=
  pos_of_wit 90 4 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_91 : 0 < a 91 :=
  pos_of_wit 91 4 12 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_92 : 0 < a 92 :=
  pos_of_wit 92 9 9 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_93 : 0 < a 93 :=
  pos_of_wit 93 8 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_94 : 0 < a 94 :=
  pos_of_wit 94 1 13 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_95 : 0 < a 95 :=
  pos_of_wit 95 5 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_96 : 0 < a 96 :=
  pos_of_wit 96 7 11 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_97 : 0 < a 97 :=
  pos_of_wit 97 7 11 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_98 : 0 < a 98 :=
  pos_of_wit 98 5 12 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_99 : 0 < a 99 :=
  pos_of_wit 99 3 13 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_100 : 0 < a 100 :=
  pos_of_wit 100 3 13 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_101 : 0 < a 101 :=
  pos_of_wit 101 6 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_102 : 0 < a 102 :=
  pos_of_wit 102 9 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_103 : 0 < a 103 :=
  pos_of_wit 103 4 13 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_104 : 0 < a 104 :=
  pos_of_wit 104 8 11 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_105 : 0 < a 105 :=
  pos_of_wit 105 8 11 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_106 : 0 < a 106 :=
  pos_of_wit 106 4 13 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_107 : 0 < a 107 :=
  pos_of_wit 107 0 14 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_108 : 0 < a 108 :=
  pos_of_wit 108 7 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_109 : 0 < a 109 :=
  pos_of_wit 109 7 12 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_110 : 0 < a 110 :=
  pos_of_wit 110 2 14 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_111 : 0 < a 111 :=
  pos_of_wit 111 2 14 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_112 : 0 < a 112 :=
  pos_of_wit 112 10 10 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_113 : 0 < a 113 :=
  pos_of_wit 113 9 11 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_114 : 0 < a 114 :=
  pos_of_wit 114 6 13 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_115 : 0 < a 115 :=
  pos_of_wit 115 6 13 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_116 : 0 < a 116 :=
  pos_of_wit 116 8 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_117 : 0 < a 117 :=
  pos_of_wit 117 4 14 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_118 : 0 < a 118 :=
  pos_of_wit 118 4 14 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_119 : 0 < a 119 :=
  pos_of_wit 119 8 12 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_120 : 0 < a 120 :=
  pos_of_wit 120 4 14 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_121 : 0 < a 121 :=
  pos_of_wit 121 7 13 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_122 : 0 < a 122 :=
  pos_of_wit 122 5 14 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_123 : 0 < a 123 :=
  pos_of_wit 123 10 11 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_124 : 0 < a 124 :=
  pos_of_wit 124 10 11 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_125 : 0 < a 125 :=
  pos_of_wit 125 9 12 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_126 : 0 < a 126 :=
  pos_of_wit 126 9 12 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_127 : 0 < a 127 :=
  pos_of_wit 127 10 10 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_128 : 0 < a 128 :=
  pos_of_wit 128 6 14 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_129 : 0 < a 129 :=
  pos_of_wit 129 8 13 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem pos_130 : 0 < a 130 :=
  pos_of_wit 130 8 13 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pos_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) :
    0 < a n := by
  interval_cases n
  · exact pos_42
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
private theorem pos_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) :
    0 < a n := by
  interval_cases n
  · exact pos_62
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
  · exact pos_81
private theorem pos_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) :
    0 < a n := by
  interval_cases n
  · exact pos_82
  · exact pos_83
  · exact pos_84
  · exact pos_85
  · exact pos_86
  · exact pos_87
  · exact pos_88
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
  · exact pos_101
private theorem pos_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) :
    0 < a n := by
  interval_cases n
  · exact pos_102
  · exact pos_103
  · exact pos_104
  · exact pos_105
  · exact pos_106
  · exact pos_107
  · exact pos_108
  · exact pos_109
  · exact pos_110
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
private theorem pos_block_122_130 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 130) :
    0 < a n := by
  interval_cases n
  · exact pos_122
  · exact pos_123
  · exact pos_124
  · exact pos_125
  · exact pos_126
  · exact pos_127
  · exact pos_128
  · exact pos_129
  · exact pos_130

private theorem pos_of_range {n : ℕ} (hn : 41 < n) (hN : n ≤ 130) :
    0 < a n := by
  have hlo : 42 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 130 := hN
  rcases Nat.lt_or_ge n 62 with hcut62 | hcut62
  · exact pos_block_42_61 n hlo (Nat.lt_succ_iff.mp hcut62)
  rcases Nat.lt_or_ge n 82 with hcut82 | hcut82
  · exact pos_block_62_81 n hcut62 (Nat.lt_succ_iff.mp hcut82)
  rcases Nat.lt_or_ge n 102 with hcut102 | hcut102
  · exact pos_block_82_101 n hcut82 (Nat.lt_succ_iff.mp hcut102)
  rcases Nat.lt_or_ge n 122 with hcut122 | hcut122
  · exact pos_block_102_121 n hcut102 (Nat.lt_succ_iff.mp hcut122)
  exact pos_block_122_130 n hcut122 hhi

/-- a n > 0 for every n in (41, 130]. -/
def H1 : Prop := ∀ n : ℕ, 41 < n → n ≤ 130 → 1 < n → 0 < a n

/-- a n > 0 for every n > 130. -/
def H2 : Prop := ∀ n : ℕ, 130 < n → 1 < n → 0 < a n

theorem H1_holds : H1 := by
  intro n hn hN _
  exact pos_of_range hn hN

theorem main : H1 → H2 → OMA.R_oeis_a303363_R1.H2 := by
  intro h1 h2 n hn hn1
  rcases le_or_gt n 130 with hN | hN
  · exact h1 n hn hN hn1
  · exact h2 n hN hn1

end OMA.R_oeis_a303363_R1_H2_R1
