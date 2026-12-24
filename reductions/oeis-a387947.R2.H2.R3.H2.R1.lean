import OMAReductions.R_oeis_a387947_R2_H2_R3
import Mathlib

/-
  Every m with 51 ≤ m ≤ 200: if m is even there are primes 2 < s < r ≤ 2m with m ∣ r + s - 2.
  The leftover is every m > 200.
-/

namespace OMA.R_oeis_a387947_R2_H2_R3_H2_R1

private theorem exists_51 (he : Even 51) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 51 ∧ 51 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_52 (he : Even 52) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 52 ∧ 52 ∣ r + s - 2 :=
  ⟨31, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (he : Even 53) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 53 ∧ 53 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_54 (he : Even 54) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 54 ∧ 54 ∣ r + s - 2 :=
  ⟨37, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (he : Even 55) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 55 ∧ 55 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_56 (he : Even 56) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 56 ∧ 56 ∣ r + s - 2 :=
  ⟨41, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (he : Even 57) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 57 ∧ 57 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_58 (he : Even 58) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 58 ∧ 58 ∣ r + s - 2 :=
  ⟨31, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (he : Even 59) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 59 ∧ 59 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_60 (he : Even 60) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 60 ∧ 60 ∣ r + s - 2 :=
  ⟨43, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (he : Even 61) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 61 ∧ 61 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_62 (he : Even 62) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 62 ∧ 62 ∣ r + s - 2 :=
  ⟨41, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (he : Even 63) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 63 ∧ 63 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_64 (he : Even 64) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 64 ∧ 64 ∣ r + s - 2 :=
  ⟨37, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (he : Even 65) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 65 ∧ 65 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_66 (he : Even 66) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 66 ∧ 66 ∣ r + s - 2 :=
  ⟨37, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (he : Even 67) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 67 ∧ 67 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_68 (he : Even 68) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 68 ∧ 68 ∣ r + s - 2 :=
  ⟨41, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (he : Even 69) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 69 ∧ 69 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_70 (he : Even 70) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 70 ∧ 70 ∣ r + s - 2 :=
  ⟨41, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (he : Even 71) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 71 ∧ 71 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_72 (he : Even 72) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 72 ∧ 72 ∣ r + s - 2 :=
  ⟨43, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (he : Even 73) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 73 ∧ 73 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_74 (he : Even 74) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 74 ∧ 74 ∣ r + s - 2 :=
  ⟨47, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (he : Even 75) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 75 ∧ 75 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_76 (he : Even 76) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 76 ∧ 76 ∣ r + s - 2 :=
  ⟨41, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (he : Even 77) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 77 ∧ 77 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_78 (he : Even 78) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 78 ∧ 78 ∣ r + s - 2 :=
  ⟨43, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (he : Even 79) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 79 ∧ 79 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_80 (he : Even 80) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 80 ∧ 80 ∣ r + s - 2 :=
  ⟨53, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (he : Even 81) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 81 ∧ 81 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_82 (he : Even 82) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 82 ∧ 82 ∣ r + s - 2 :=
  ⟨43, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : Even 83) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 83 ∧ 83 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_84 (he : Even 84) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 84 ∧ 84 ∣ r + s - 2 :=
  ⟨67, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : Even 85) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 85 ∧ 85 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_86 (he : Even 86) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 86 ∧ 86 ∣ r + s - 2 :=
  ⟨47, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (he : Even 87) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 87 ∧ 87 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_88 (he : Even 88) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 88 ∧ 88 ∣ r + s - 2 :=
  ⟨47, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : Even 89) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 89 ∧ 89 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_90 (he : Even 90) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 90 ∧ 90 ∣ r + s - 2 :=
  ⟨61, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (he : Even 91) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 91 ∧ 91 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_92 (he : Even 92) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 92 ∧ 92 ∣ r + s - 2 :=
  ⟨53, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : Even 93) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 93 ∧ 93 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_94 (he : Even 94) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 94 ∧ 94 ∣ r + s - 2 :=
  ⟨53, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : Even 95) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 95 ∧ 95 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_96 (he : Even 96) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 96 ∧ 96 ∣ r + s - 2 :=
  ⟨61, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (he : Even 97) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 97 ∧ 97 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_98 (he : Even 98) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 98 ∧ 98 ∣ r + s - 2 :=
  ⟨53, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (he : Even 99) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 99 ∧ 99 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_100 (he : Even 100) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 100 ∧ 100 ∣ r + s - 2 :=
  ⟨59, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : Even 101) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 101 ∧ 101 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_102 (he : Even 102) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 102 ∧ 102 ∣ r + s - 2 :=
  ⟨61, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (he : Even 103) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 103 ∧ 103 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_104 (he : Even 104) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 104 ∧ 104 ∣ r + s - 2 :=
  ⟨59, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : Even 105) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 105 ∧ 105 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_106 (he : Even 106) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 106 ∧ 106 ∣ r + s - 2 :=
  ⟨61, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : Even 107) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 107 ∧ 107 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_108 (he : Even 108) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 108 ∧ 108 ∣ r + s - 2 :=
  ⟨67, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : Even 109) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 109 ∧ 109 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_110 (he : Even 110) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 110 ∧ 110 ∣ r + s - 2 :=
  ⟨59, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : Even 111) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 111 ∧ 111 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_112 (he : Even 112) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 112 ∧ 112 ∣ r + s - 2 :=
  ⟨61, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : Even 113) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 113 ∧ 113 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_114 (he : Even 114) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 114 ∧ 114 ∣ r + s - 2 :=
  ⟨73, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (he : Even 115) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 115 ∧ 115 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_116 (he : Even 116) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 116 ∧ 116 ∣ r + s - 2 :=
  ⟨71, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (he : Even 117) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 117 ∧ 117 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_118 (he : Even 118) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 118 ∧ 118 ∣ r + s - 2 :=
  ⟨61, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : Even 119) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 119 ∧ 119 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_120 (he : Even 120) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 120 ∧ 120 ∣ r + s - 2 :=
  ⟨79, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (he : Even 121) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 121 ∧ 121 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_122 (he : Even 122) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 122 ∧ 122 ∣ r + s - 2 :=
  ⟨71, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (he : Even 123) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 123 ∧ 123 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_124 (he : Even 124) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 124 ∧ 124 ∣ r + s - 2 :=
  ⟨67, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (he : Even 125) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 125 ∧ 125 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_126 (he : Even 126) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 126 ∧ 126 ∣ r + s - 2 :=
  ⟨67, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (he : Even 127) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 127 ∧ 127 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_128 (he : Even 128) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 128 ∧ 128 ∣ r + s - 2 :=
  ⟨71, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (he : Even 129) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 129 ∧ 129 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_130 (he : Even 130) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 130 ∧ 130 ∣ r + s - 2 :=
  ⟨71, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (he : Even 131) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 131 ∧ 131 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_132 (he : Even 132) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 132 ∧ 132 ∣ r + s - 2 :=
  ⟨73, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (he : Even 133) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 133 ∧ 133 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_134 (he : Even 134) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 134 ∧ 134 ∣ r + s - 2 :=
  ⟨83, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (he : Even 135) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 135 ∧ 135 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_136 (he : Even 136) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 136 ∧ 136 ∣ r + s - 2 :=
  ⟨71, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (he : Even 137) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 137 ∧ 137 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_138 (he : Even 138) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 138 ∧ 138 ∣ r + s - 2 :=
  ⟨73, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (he : Even 139) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 139 ∧ 139 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_140 (he : Even 140) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 140 ∧ 140 ∣ r + s - 2 :=
  ⟨83, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (he : Even 141) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 141 ∧ 141 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_142 (he : Even 142) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 142 ∧ 142 ∣ r + s - 2 :=
  ⟨73, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (he : Even 143) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 143 ∧ 143 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_144 (he : Even 144) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 144 ∧ 144 ∣ r + s - 2 :=
  ⟨79, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (he : Even 145) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 145 ∧ 145 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_146 (he : Even 146) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 146 ∧ 146 ∣ r + s - 2 :=
  ⟨89, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (he : Even 147) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 147 ∧ 147 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_148 (he : Even 148) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 148 ∧ 148 ∣ r + s - 2 :=
  ⟨79, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (he : Even 149) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 149 ∧ 149 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_150 (he : Even 150) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 150 ∧ 150 ∣ r + s - 2 :=
  ⟨79, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (he : Even 151) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 151 ∧ 151 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_152 (he : Even 152) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 152 ∧ 152 ∣ r + s - 2 :=
  ⟨83, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (he : Even 153) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 153 ∧ 153 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_154 (he : Even 154) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 154 ∧ 154 ∣ r + s - 2 :=
  ⟨83, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (he : Even 155) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 155 ∧ 155 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_156 (he : Even 156) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 156 ∧ 156 ∣ r + s - 2 :=
  ⟨97, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (he : Even 157) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 157 ∧ 157 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_158 (he : Even 158) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 158 ∧ 158 ∣ r + s - 2 :=
  ⟨89, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (he : Even 159) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 159 ∧ 159 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_160 (he : Even 160) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 160 ∧ 160 ∣ r + s - 2 :=
  ⟨83, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (he : Even 161) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 161 ∧ 161 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_162 (he : Even 162) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 162 ∧ 162 ∣ r + s - 2 :=
  ⟨97, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (he : Even 163) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 163 ∧ 163 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_164 (he : Even 164) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 164 ∧ 164 ∣ r + s - 2 :=
  ⟨107, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (he : Even 165) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 165 ∧ 165 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_166 (he : Even 166) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 166 ∧ 166 ∣ r + s - 2 :=
  ⟨89, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (he : Even 167) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 167 ∧ 167 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_168 (he : Even 168) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 168 ∧ 168 ∣ r + s - 2 :=
  ⟨97, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (he : Even 169) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 169 ∧ 169 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_170 (he : Even 170) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 170 ∧ 170 ∣ r + s - 2 :=
  ⟨89, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (he : Even 171) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 171 ∧ 171 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_172 (he : Even 172) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 172 ∧ 172 ∣ r + s - 2 :=
  ⟨101, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (he : Even 173) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 173 ∧ 173 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_174 (he : Even 174) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 174 ∧ 174 ∣ r + s - 2 :=
  ⟨97, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (he : Even 175) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 175 ∧ 175 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_176 (he : Even 176) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 176 ∧ 176 ∣ r + s - 2 :=
  ⟨107, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (he : Even 177) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 177 ∧ 177 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_178 (he : Even 178) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 178 ∧ 178 ∣ r + s - 2 :=
  ⟨97, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (he : Even 179) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 179 ∧ 179 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_180 (he : Even 180) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 180 ∧ 180 ∣ r + s - 2 :=
  ⟨103, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (he : Even 181) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 181 ∧ 181 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_182 (he : Even 182) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 182 ∧ 182 ∣ r + s - 2 :=
  ⟨101, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (he : Even 183) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 183 ∧ 183 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_184 (he : Even 184) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 184 ∧ 184 ∣ r + s - 2 :=
  ⟨97, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (he : Even 185) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 185 ∧ 185 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_186 (he : Even 186) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 186 ∧ 186 ∣ r + s - 2 :=
  ⟨109, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (he : Even 187) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 187 ∧ 187 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_188 (he : Even 188) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 188 ∧ 188 ∣ r + s - 2 :=
  ⟨101, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (he : Even 189) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 189 ∧ 189 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_190 (he : Even 190) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 190 ∧ 190 ∣ r + s - 2 :=
  ⟨103, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (he : Even 191) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 191 ∧ 191 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_192 (he : Even 192) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 192 ∧ 192 ∣ r + s - 2 :=
  ⟨127, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (he : Even 193) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 193 ∧ 193 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_194 (he : Even 194) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 194 ∧ 194 ∣ r + s - 2 :=
  ⟨107, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (he : Even 195) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 195 ∧ 195 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_196 (he : Even 196) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 196 ∧ 196 ∣ r + s - 2 :=
  ⟨101, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (he : Even 197) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 197 ∧ 197 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_198 (he : Even 198) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 198 ∧ 198 ∣ r + s - 2 :=
  ⟨103, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (he : Even 199) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 199 ∧ 199 ∣ r + s - 2 :=
  absurd he (by decide)
private theorem exists_200 (he : Even 200) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * 200 ∧ 200 ∣ r + s - 2 :=
  ⟨113, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_51_70 (m : ℕ) (hlo : 51 ≤ m) (hhi : m ≤ 70) (he : Even m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2 := by
  interval_cases m
  · exact exists_51 he
  · exact exists_52 he
  · exact exists_53 he
  · exact exists_54 he
  · exact exists_55 he
  · exact exists_56 he
  · exact exists_57 he
  · exact exists_58 he
  · exact exists_59 he
  · exact exists_60 he
  · exact exists_61 he
  · exact exists_62 he
  · exact exists_63 he
  · exact exists_64 he
  · exact exists_65 he
  · exact exists_66 he
  · exact exists_67 he
  · exact exists_68 he
  · exact exists_69 he
  · exact exists_70 he
private theorem exists_block_71_90 (m : ℕ) (hlo : 71 ≤ m) (hhi : m ≤ 90) (he : Even m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2 := by
  interval_cases m
  · exact exists_71 he
  · exact exists_72 he
  · exact exists_73 he
  · exact exists_74 he
  · exact exists_75 he
  · exact exists_76 he
  · exact exists_77 he
  · exact exists_78 he
  · exact exists_79 he
  · exact exists_80 he
  · exact exists_81 he
  · exact exists_82 he
  · exact exists_83 he
  · exact exists_84 he
  · exact exists_85 he
  · exact exists_86 he
  · exact exists_87 he
  · exact exists_88 he
  · exact exists_89 he
  · exact exists_90 he
private theorem exists_block_91_110 (m : ℕ) (hlo : 91 ≤ m) (hhi : m ≤ 110) (he : Even m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2 := by
  interval_cases m
  · exact exists_91 he
  · exact exists_92 he
  · exact exists_93 he
  · exact exists_94 he
  · exact exists_95 he
  · exact exists_96 he
  · exact exists_97 he
  · exact exists_98 he
  · exact exists_99 he
  · exact exists_100 he
  · exact exists_101 he
  · exact exists_102 he
  · exact exists_103 he
  · exact exists_104 he
  · exact exists_105 he
  · exact exists_106 he
  · exact exists_107 he
  · exact exists_108 he
  · exact exists_109 he
  · exact exists_110 he
private theorem exists_block_111_130 (m : ℕ) (hlo : 111 ≤ m) (hhi : m ≤ 130) (he : Even m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2 := by
  interval_cases m
  · exact exists_111 he
  · exact exists_112 he
  · exact exists_113 he
  · exact exists_114 he
  · exact exists_115 he
  · exact exists_116 he
  · exact exists_117 he
  · exact exists_118 he
  · exact exists_119 he
  · exact exists_120 he
  · exact exists_121 he
  · exact exists_122 he
  · exact exists_123 he
  · exact exists_124 he
  · exact exists_125 he
  · exact exists_126 he
  · exact exists_127 he
  · exact exists_128 he
  · exact exists_129 he
  · exact exists_130 he
private theorem exists_block_131_150 (m : ℕ) (hlo : 131 ≤ m) (hhi : m ≤ 150) (he : Even m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2 := by
  interval_cases m
  · exact exists_131 he
  · exact exists_132 he
  · exact exists_133 he
  · exact exists_134 he
  · exact exists_135 he
  · exact exists_136 he
  · exact exists_137 he
  · exact exists_138 he
  · exact exists_139 he
  · exact exists_140 he
  · exact exists_141 he
  · exact exists_142 he
  · exact exists_143 he
  · exact exists_144 he
  · exact exists_145 he
  · exact exists_146 he
  · exact exists_147 he
  · exact exists_148 he
  · exact exists_149 he
  · exact exists_150 he
private theorem exists_block_151_170 (m : ℕ) (hlo : 151 ≤ m) (hhi : m ≤ 170) (he : Even m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2 := by
  interval_cases m
  · exact exists_151 he
  · exact exists_152 he
  · exact exists_153 he
  · exact exists_154 he
  · exact exists_155 he
  · exact exists_156 he
  · exact exists_157 he
  · exact exists_158 he
  · exact exists_159 he
  · exact exists_160 he
  · exact exists_161 he
  · exact exists_162 he
  · exact exists_163 he
  · exact exists_164 he
  · exact exists_165 he
  · exact exists_166 he
  · exact exists_167 he
  · exact exists_168 he
  · exact exists_169 he
  · exact exists_170 he
private theorem exists_block_171_190 (m : ℕ) (hlo : 171 ≤ m) (hhi : m ≤ 190) (he : Even m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2 := by
  interval_cases m
  · exact exists_171 he
  · exact exists_172 he
  · exact exists_173 he
  · exact exists_174 he
  · exact exists_175 he
  · exact exists_176 he
  · exact exists_177 he
  · exact exists_178 he
  · exact exists_179 he
  · exact exists_180 he
  · exact exists_181 he
  · exact exists_182 he
  · exact exists_183 he
  · exact exists_184 he
  · exact exists_185 he
  · exact exists_186 he
  · exact exists_187 he
  · exact exists_188 he
  · exact exists_189 he
  · exact exists_190 he
private theorem exists_block_191_200 (m : ℕ) (hlo : 191 ≤ m) (hhi : m ≤ 200) (he : Even m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2 := by
  interval_cases m
  · exact exists_191 he
  · exact exists_192 he
  · exact exists_193 he
  · exact exists_194 he
  · exact exists_195 he
  · exact exists_196 he
  · exact exists_197 he
  · exact exists_198 he
  · exact exists_199 he
  · exact exists_200 he

private theorem exists_of_range (m : ℕ) (hn : 50 < m) (hN : m ≤ 200) (he : Even m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2 := by
  rcases Nat.lt_or_ge m 71 with h71 | h71
  · exact exists_block_51_70 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h71) he
  rcases Nat.lt_or_ge m 91 with h91 | h91
  · exact exists_block_71_90 m h71 (Nat.lt_succ_iff.mp h91) he
  rcases Nat.lt_or_ge m 111 with h111 | h111
  · exact exists_block_91_110 m h91 (Nat.lt_succ_iff.mp h111) he
  rcases Nat.lt_or_ge m 131 with h131 | h131
  · exact exists_block_111_130 m h111 (Nat.lt_succ_iff.mp h131) he
  rcases Nat.lt_or_ge m 151 with h151 | h151
  · exact exists_block_131_150 m h131 (Nat.lt_succ_iff.mp h151) he
  rcases Nat.lt_or_ge m 171 with h171 | h171
  · exact exists_block_151_170 m h151 (Nat.lt_succ_iff.mp h171) he
  rcases Nat.lt_or_ge m 191 with h191 | h191
  · exact exists_block_171_190 m h171 (Nat.lt_succ_iff.mp h191) he
  exact exists_block_191_200 m h191 hN he

def H1 : Prop :=
  ∀ m : ℕ, 50 < m → m ≤ 200 → Even m → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2

def H2 : Prop :=
  ∀ m : ℕ, 200 < m → Even m → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ 2 * m ∧ m ∣ r + s - 2

theorem H1_holds : H1 := by
  intro m hn hN he
  exact exists_of_range m hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2_H2_R3.H2 := by
  intro h1 h2 m hl he
  rcases Nat.lt_or_ge 200 m with h | h
  · exact h2 m h he
  · exact h1 m hl h he

end OMA.R_oeis_a387947_R2_H2_R3_H2_R1
