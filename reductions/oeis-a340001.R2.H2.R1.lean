import OMAReductions.R_oeis_a340001_R2
import Mathlib

/-
  Explicit prime-residual witnesses for odd n with 41 ≤ n ≤ 400 of H2 of oeis-a340001.R2.
  The leftover is the same statement for 400 < n < 10^27.
-/

namespace OMA.R_oeis_a340001_R2_H2_R1

private theorem exists_41 (ho : Odd 41) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 41 ∧ 8 ≤ 41 - q ∧ 41 - q ≤ 4 * 10 ^ 18 ∧ 41 - q < q :=
  ⟨31, by norm_num, ⟨15, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (ho : Odd 42) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 42 ∧ 8 ≤ 42 - q ∧ 42 - q ≤ 4 * 10 ^ 18 ∧ 42 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_43 (ho : Odd 43) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 43 ∧ 8 ≤ 43 - q ∧ 43 - q ≤ 4 * 10 ^ 18 ∧ 43 - q < q :=
  ⟨31, by norm_num, ⟨15, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (ho : Odd 44) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 44 ∧ 8 ≤ 44 - q ∧ 44 - q ≤ 4 * 10 ^ 18 ∧ 44 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_45 (ho : Odd 45) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 45 ∧ 8 ≤ 45 - q ∧ 45 - q ≤ 4 * 10 ^ 18 ∧ 45 - q < q :=
  ⟨37, by norm_num, ⟨18, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 46 ∧ 8 ≤ 46 - q ∧ 46 - q ≤ 4 * 10 ^ 18 ∧ 46 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_47 (ho : Odd 47) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 47 ∧ 8 ≤ 47 - q ∧ 47 - q ≤ 4 * 10 ^ 18 ∧ 47 - q < q :=
  ⟨37, by norm_num, ⟨18, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (ho : Odd 48) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 48 ∧ 8 ≤ 48 - q ∧ 48 - q ≤ 4 * 10 ^ 18 ∧ 48 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_49 (ho : Odd 49) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 49 ∧ 8 ≤ 49 - q ∧ 49 - q ≤ 4 * 10 ^ 18 ∧ 49 - q < q :=
  ⟨41, by norm_num, ⟨20, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 50 ∧ 8 ≤ 50 - q ∧ 50 - q ≤ 4 * 10 ^ 18 ∧ 50 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_51 (ho : Odd 51) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 51 ∧ 8 ≤ 51 - q ∧ 51 - q ≤ 4 * 10 ^ 18 ∧ 51 - q < q :=
  ⟨43, by norm_num, ⟨21, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : Odd 52) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 52 ∧ 8 ≤ 52 - q ∧ 52 - q ≤ 4 * 10 ^ 18 ∧ 52 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_53 (ho : Odd 53) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 53 ∧ 8 ≤ 53 - q ∧ 53 - q ≤ 4 * 10 ^ 18 ∧ 53 - q < q :=
  ⟨43, by norm_num, ⟨21, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (ho : Odd 54) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 54 ∧ 8 ≤ 54 - q ∧ 54 - q ≤ 4 * 10 ^ 18 ∧ 54 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_55 (ho : Odd 55) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 55 ∧ 8 ≤ 55 - q ∧ 55 - q ≤ 4 * 10 ^ 18 ∧ 55 - q < q :=
  ⟨47, by norm_num, ⟨23, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 56 ∧ 8 ≤ 56 - q ∧ 56 - q ≤ 4 * 10 ^ 18 ∧ 56 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_57 (ho : Odd 57) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 57 ∧ 8 ≤ 57 - q ∧ 57 - q ≤ 4 * 10 ^ 18 ∧ 57 - q < q :=
  ⟨47, by norm_num, ⟨23, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 58 ∧ 8 ≤ 58 - q ∧ 58 - q ≤ 4 * 10 ^ 18 ∧ 58 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_59 (ho : Odd 59) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 59 ∧ 8 ≤ 59 - q ∧ 59 - q ≤ 4 * 10 ^ 18 ∧ 59 - q < q :=
  ⟨47, by norm_num, ⟨23, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (ho : Odd 60) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 60 ∧ 8 ≤ 60 - q ∧ 60 - q ≤ 4 * 10 ^ 18 ∧ 60 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_61 (ho : Odd 61) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 61 ∧ 8 ≤ 61 - q ∧ 61 - q ≤ 4 * 10 ^ 18 ∧ 61 - q < q :=
  ⟨53, by norm_num, ⟨26, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (ho : Odd 62) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 62 ∧ 8 ≤ 62 - q ∧ 62 - q ≤ 4 * 10 ^ 18 ∧ 62 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_63 (ho : Odd 63) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 63 ∧ 8 ≤ 63 - q ∧ 63 - q ≤ 4 * 10 ^ 18 ∧ 63 - q < q :=
  ⟨53, by norm_num, ⟨26, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 64 ∧ 8 ≤ 64 - q ∧ 64 - q ≤ 4 * 10 ^ 18 ∧ 64 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_65 (ho : Odd 65) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 65 ∧ 8 ≤ 65 - q ∧ 65 - q ≤ 4 * 10 ^ 18 ∧ 65 - q < q :=
  ⟨53, by norm_num, ⟨26, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 66 ∧ 8 ≤ 66 - q ∧ 66 - q ≤ 4 * 10 ^ 18 ∧ 66 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_67 (ho : Odd 67) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 67 ∧ 8 ≤ 67 - q ∧ 67 - q ≤ 4 * 10 ^ 18 ∧ 67 - q < q :=
  ⟨59, by norm_num, ⟨29, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (ho : Odd 68) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 68 ∧ 8 ≤ 68 - q ∧ 68 - q ≤ 4 * 10 ^ 18 ∧ 68 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_69 (ho : Odd 69) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 69 ∧ 8 ≤ 69 - q ∧ 69 - q ≤ 4 * 10 ^ 18 ∧ 69 - q < q :=
  ⟨61, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 70 ∧ 8 ≤ 70 - q ∧ 70 - q ≤ 4 * 10 ^ 18 ∧ 70 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_71 (ho : Odd 71) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 71 ∧ 8 ≤ 71 - q ∧ 71 - q ≤ 4 * 10 ^ 18 ∧ 71 - q < q :=
  ⟨61, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (ho : Odd 72) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 72 ∧ 8 ≤ 72 - q ∧ 72 - q ≤ 4 * 10 ^ 18 ∧ 72 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_73 (ho : Odd 73) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 73 ∧ 8 ≤ 73 - q ∧ 73 - q ≤ 4 * 10 ^ 18 ∧ 73 - q < q :=
  ⟨61, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (ho : Odd 74) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 74 ∧ 8 ≤ 74 - q ∧ 74 - q ≤ 4 * 10 ^ 18 ∧ 74 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_75 (ho : Odd 75) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 75 ∧ 8 ≤ 75 - q ∧ 75 - q ≤ 4 * 10 ^ 18 ∧ 75 - q < q :=
  ⟨67, by norm_num, ⟨33, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 76 ∧ 8 ≤ 76 - q ∧ 76 - q ≤ 4 * 10 ^ 18 ∧ 76 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_77 (ho : Odd 77) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 77 ∧ 8 ≤ 77 - q ∧ 77 - q ≤ 4 * 10 ^ 18 ∧ 77 - q < q :=
  ⟨67, by norm_num, ⟨33, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 78 ∧ 8 ≤ 78 - q ∧ 78 - q ≤ 4 * 10 ^ 18 ∧ 78 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_79 (ho : Odd 79) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 79 ∧ 8 ≤ 79 - q ∧ 79 - q ≤ 4 * 10 ^ 18 ∧ 79 - q < q :=
  ⟨71, by norm_num, ⟨35, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (ho : Odd 80) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 80 ∧ 8 ≤ 80 - q ∧ 80 - q ≤ 4 * 10 ^ 18 ∧ 80 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_81 (ho : Odd 81) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 81 ∧ 8 ≤ 81 - q ∧ 81 - q ≤ 4 * 10 ^ 18 ∧ 81 - q < q :=
  ⟨73, by norm_num, ⟨36, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 82 ∧ 8 ≤ 82 - q ∧ 82 - q ≤ 4 * 10 ^ 18 ∧ 82 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_83 (ho : Odd 83) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 83 ∧ 8 ≤ 83 - q ∧ 83 - q ≤ 4 * 10 ^ 18 ∧ 83 - q < q :=
  ⟨73, by norm_num, ⟨36, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (ho : Odd 84) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 84 ∧ 8 ≤ 84 - q ∧ 84 - q ≤ 4 * 10 ^ 18 ∧ 84 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_85 (ho : Odd 85) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 85 ∧ 8 ≤ 85 - q ∧ 85 - q ≤ 4 * 10 ^ 18 ∧ 85 - q < q :=
  ⟨73, by norm_num, ⟨36, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 86 ∧ 8 ≤ 86 - q ∧ 86 - q ≤ 4 * 10 ^ 18 ∧ 86 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_87 (ho : Odd 87) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 87 ∧ 8 ≤ 87 - q ∧ 87 - q ≤ 4 * 10 ^ 18 ∧ 87 - q < q :=
  ⟨79, by norm_num, ⟨39, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 88 ∧ 8 ≤ 88 - q ∧ 88 - q ≤ 4 * 10 ^ 18 ∧ 88 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_89 (ho : Odd 89) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 89 ∧ 8 ≤ 89 - q ∧ 89 - q ≤ 4 * 10 ^ 18 ∧ 89 - q < q :=
  ⟨79, by norm_num, ⟨39, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (ho : Odd 90) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 90 ∧ 8 ≤ 90 - q ∧ 90 - q ≤ 4 * 10 ^ 18 ∧ 90 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_91 (ho : Odd 91) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 91 ∧ 8 ≤ 91 - q ∧ 91 - q ≤ 4 * 10 ^ 18 ∧ 91 - q < q :=
  ⟨83, by norm_num, ⟨41, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 92 ∧ 8 ≤ 92 - q ∧ 92 - q ≤ 4 * 10 ^ 18 ∧ 92 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_93 (ho : Odd 93) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 93 ∧ 8 ≤ 93 - q ∧ 93 - q ≤ 4 * 10 ^ 18 ∧ 93 - q < q :=
  ⟨83, by norm_num, ⟨41, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 94 ∧ 8 ≤ 94 - q ∧ 94 - q ≤ 4 * 10 ^ 18 ∧ 94 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_95 (ho : Odd 95) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 95 ∧ 8 ≤ 95 - q ∧ 95 - q ≤ 4 * 10 ^ 18 ∧ 95 - q < q :=
  ⟨83, by norm_num, ⟨41, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 96 ∧ 8 ≤ 96 - q ∧ 96 - q ≤ 4 * 10 ^ 18 ∧ 96 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_97 (ho : Odd 97) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 97 ∧ 8 ≤ 97 - q ∧ 97 - q ≤ 4 * 10 ^ 18 ∧ 97 - q < q :=
  ⟨89, by norm_num, ⟨44, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (ho : Odd 98) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 98 ∧ 8 ≤ 98 - q ∧ 98 - q ≤ 4 * 10 ^ 18 ∧ 98 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_99 (ho : Odd 99) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 99 ∧ 8 ≤ 99 - q ∧ 99 - q ≤ 4 * 10 ^ 18 ∧ 99 - q < q :=
  ⟨89, by norm_num, ⟨44, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 100 ∧ 8 ≤ 100 - q ∧ 100 - q ≤ 4 * 10 ^ 18 ∧ 100 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_101 (ho : Odd 101) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 101 ∧ 8 ≤ 101 - q ∧ 101 - q ≤ 4 * 10 ^ 18 ∧ 101 - q < q :=
  ⟨89, by norm_num, ⟨44, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (ho : Odd 102) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 102 ∧ 8 ≤ 102 - q ∧ 102 - q ≤ 4 * 10 ^ 18 ∧ 102 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_103 (ho : Odd 103) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 103 ∧ 8 ≤ 103 - q ∧ 103 - q ≤ 4 * 10 ^ 18 ∧ 103 - q < q :=
  ⟨89, by norm_num, ⟨44, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (ho : Odd 104) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 104 ∧ 8 ≤ 104 - q ∧ 104 - q ≤ 4 * 10 ^ 18 ∧ 104 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_105 (ho : Odd 105) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 105 ∧ 8 ≤ 105 - q ∧ 105 - q ≤ 4 * 10 ^ 18 ∧ 105 - q < q :=
  ⟨97, by norm_num, ⟨48, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 106 ∧ 8 ≤ 106 - q ∧ 106 - q ≤ 4 * 10 ^ 18 ∧ 106 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_107 (ho : Odd 107) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 107 ∧ 8 ≤ 107 - q ∧ 107 - q ≤ 4 * 10 ^ 18 ∧ 107 - q < q :=
  ⟨97, by norm_num, ⟨48, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (ho : Odd 108) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 108 ∧ 8 ≤ 108 - q ∧ 108 - q ≤ 4 * 10 ^ 18 ∧ 108 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_109 (ho : Odd 109) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 109 ∧ 8 ≤ 109 - q ∧ 109 - q ≤ 4 * 10 ^ 18 ∧ 109 - q < q :=
  ⟨101, by norm_num, ⟨50, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (ho : Odd 110) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 110 ∧ 8 ≤ 110 - q ∧ 110 - q ≤ 4 * 10 ^ 18 ∧ 110 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_111 (ho : Odd 111) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 111 ∧ 8 ≤ 111 - q ∧ 111 - q ≤ 4 * 10 ^ 18 ∧ 111 - q < q :=
  ⟨103, by norm_num, ⟨51, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 112 ∧ 8 ≤ 112 - q ∧ 112 - q ≤ 4 * 10 ^ 18 ∧ 112 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_113 (ho : Odd 113) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 113 ∧ 8 ≤ 113 - q ∧ 113 - q ≤ 4 * 10 ^ 18 ∧ 113 - q < q :=
  ⟨103, by norm_num, ⟨51, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (ho : Odd 114) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 114 ∧ 8 ≤ 114 - q ∧ 114 - q ≤ 4 * 10 ^ 18 ∧ 114 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_115 (ho : Odd 115) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 115 ∧ 8 ≤ 115 - q ∧ 115 - q ≤ 4 * 10 ^ 18 ∧ 115 - q < q :=
  ⟨107, by norm_num, ⟨53, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 116 ∧ 8 ≤ 116 - q ∧ 116 - q ≤ 4 * 10 ^ 18 ∧ 116 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_117 (ho : Odd 117) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 117 ∧ 8 ≤ 117 - q ∧ 117 - q ≤ 4 * 10 ^ 18 ∧ 117 - q < q :=
  ⟨109, by norm_num, ⟨54, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 118 ∧ 8 ≤ 118 - q ∧ 118 - q ≤ 4 * 10 ^ 18 ∧ 118 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_119 (ho : Odd 119) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 119 ∧ 8 ≤ 119 - q ∧ 119 - q ≤ 4 * 10 ^ 18 ∧ 119 - q < q :=
  ⟨109, by norm_num, ⟨54, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 120 ∧ 8 ≤ 120 - q ∧ 120 - q ≤ 4 * 10 ^ 18 ∧ 120 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_121 (ho : Odd 121) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 121 ∧ 8 ≤ 121 - q ∧ 121 - q ≤ 4 * 10 ^ 18 ∧ 121 - q < q :=
  ⟨113, by norm_num, ⟨56, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 122 ∧ 8 ≤ 122 - q ∧ 122 - q ≤ 4 * 10 ^ 18 ∧ 122 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_123 (ho : Odd 123) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 123 ∧ 8 ≤ 123 - q ∧ 123 - q ≤ 4 * 10 ^ 18 ∧ 123 - q < q :=
  ⟨113, by norm_num, ⟨56, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 124 ∧ 8 ≤ 124 - q ∧ 124 - q ≤ 4 * 10 ^ 18 ∧ 124 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_125 (ho : Odd 125) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 125 ∧ 8 ≤ 125 - q ∧ 125 - q ≤ 4 * 10 ^ 18 ∧ 125 - q < q :=
  ⟨113, by norm_num, ⟨56, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 126 ∧ 8 ≤ 126 - q ∧ 126 - q ≤ 4 * 10 ^ 18 ∧ 126 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_127 (ho : Odd 127) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 127 ∧ 8 ≤ 127 - q ∧ 127 - q ≤ 4 * 10 ^ 18 ∧ 127 - q < q :=
  ⟨113, by norm_num, ⟨56, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (ho : Odd 128) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 128 ∧ 8 ≤ 128 - q ∧ 128 - q ≤ 4 * 10 ^ 18 ∧ 128 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_129 (ho : Odd 129) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 129 ∧ 8 ≤ 129 - q ∧ 129 - q ≤ 4 * 10 ^ 18 ∧ 129 - q < q :=
  ⟨113, by norm_num, ⟨56, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 130 ∧ 8 ≤ 130 - q ∧ 130 - q ≤ 4 * 10 ^ 18 ∧ 130 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_131 (ho : Odd 131) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 131 ∧ 8 ≤ 131 - q ∧ 131 - q ≤ 4 * 10 ^ 18 ∧ 131 - q < q :=
  ⟨113, by norm_num, ⟨56, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (ho : Odd 132) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 132 ∧ 8 ≤ 132 - q ∧ 132 - q ≤ 4 * 10 ^ 18 ∧ 132 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_133 (ho : Odd 133) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 133 ∧ 8 ≤ 133 - q ∧ 133 - q ≤ 4 * 10 ^ 18 ∧ 133 - q < q :=
  ⟨113, by norm_num, ⟨56, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 134 ∧ 8 ≤ 134 - q ∧ 134 - q ≤ 4 * 10 ^ 18 ∧ 134 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_135 (ho : Odd 135) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 135 ∧ 8 ≤ 135 - q ∧ 135 - q ≤ 4 * 10 ^ 18 ∧ 135 - q < q :=
  ⟨127, by norm_num, ⟨63, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 136 ∧ 8 ≤ 136 - q ∧ 136 - q ≤ 4 * 10 ^ 18 ∧ 136 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_137 (ho : Odd 137) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 137 ∧ 8 ≤ 137 - q ∧ 137 - q ≤ 4 * 10 ^ 18 ∧ 137 - q < q :=
  ⟨127, by norm_num, ⟨63, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (ho : Odd 138) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 138 ∧ 8 ≤ 138 - q ∧ 138 - q ≤ 4 * 10 ^ 18 ∧ 138 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_139 (ho : Odd 139) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 139 ∧ 8 ≤ 139 - q ∧ 139 - q ≤ 4 * 10 ^ 18 ∧ 139 - q < q :=
  ⟨131, by norm_num, ⟨65, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (ho : Odd 140) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 140 ∧ 8 ≤ 140 - q ∧ 140 - q ≤ 4 * 10 ^ 18 ∧ 140 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_141 (ho : Odd 141) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 141 ∧ 8 ≤ 141 - q ∧ 141 - q ≤ 4 * 10 ^ 18 ∧ 141 - q < q :=
  ⟨131, by norm_num, ⟨65, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 142 ∧ 8 ≤ 142 - q ∧ 142 - q ≤ 4 * 10 ^ 18 ∧ 142 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_143 (ho : Odd 143) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 143 ∧ 8 ≤ 143 - q ∧ 143 - q ≤ 4 * 10 ^ 18 ∧ 143 - q < q :=
  ⟨131, by norm_num, ⟨65, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 144 ∧ 8 ≤ 144 - q ∧ 144 - q ≤ 4 * 10 ^ 18 ∧ 144 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_145 (ho : Odd 145) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 145 ∧ 8 ≤ 145 - q ∧ 145 - q ≤ 4 * 10 ^ 18 ∧ 145 - q < q :=
  ⟨137, by norm_num, ⟨68, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 146 ∧ 8 ≤ 146 - q ∧ 146 - q ≤ 4 * 10 ^ 18 ∧ 146 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_147 (ho : Odd 147) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 147 ∧ 8 ≤ 147 - q ∧ 147 - q ≤ 4 * 10 ^ 18 ∧ 147 - q < q :=
  ⟨139, by norm_num, ⟨69, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 148 ∧ 8 ≤ 148 - q ∧ 148 - q ≤ 4 * 10 ^ 18 ∧ 148 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_149 (ho : Odd 149) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 149 ∧ 8 ≤ 149 - q ∧ 149 - q ≤ 4 * 10 ^ 18 ∧ 149 - q < q :=
  ⟨139, by norm_num, ⟨69, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (ho : Odd 150) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 150 ∧ 8 ≤ 150 - q ∧ 150 - q ≤ 4 * 10 ^ 18 ∧ 150 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_151 (ho : Odd 151) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 151 ∧ 8 ≤ 151 - q ∧ 151 - q ≤ 4 * 10 ^ 18 ∧ 151 - q < q :=
  ⟨139, by norm_num, ⟨69, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (ho : Odd 152) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 152 ∧ 8 ≤ 152 - q ∧ 152 - q ≤ 4 * 10 ^ 18 ∧ 152 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_153 (ho : Odd 153) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 153 ∧ 8 ≤ 153 - q ∧ 153 - q ≤ 4 * 10 ^ 18 ∧ 153 - q < q :=
  ⟨139, by norm_num, ⟨69, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (ho : Odd 154) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 154 ∧ 8 ≤ 154 - q ∧ 154 - q ≤ 4 * 10 ^ 18 ∧ 154 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_155 (ho : Odd 155) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 155 ∧ 8 ≤ 155 - q ∧ 155 - q ≤ 4 * 10 ^ 18 ∧ 155 - q < q :=
  ⟨139, by norm_num, ⟨69, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (ho : Odd 156) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 156 ∧ 8 ≤ 156 - q ∧ 156 - q ≤ 4 * 10 ^ 18 ∧ 156 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_157 (ho : Odd 157) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 157 ∧ 8 ≤ 157 - q ∧ 157 - q ≤ 4 * 10 ^ 18 ∧ 157 - q < q :=
  ⟨149, by norm_num, ⟨74, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (ho : Odd 158) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 158 ∧ 8 ≤ 158 - q ∧ 158 - q ≤ 4 * 10 ^ 18 ∧ 158 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_159 (ho : Odd 159) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 159 ∧ 8 ≤ 159 - q ∧ 159 - q ≤ 4 * 10 ^ 18 ∧ 159 - q < q :=
  ⟨151, by norm_num, ⟨75, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (ho : Odd 160) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 160 ∧ 8 ≤ 160 - q ∧ 160 - q ≤ 4 * 10 ^ 18 ∧ 160 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_161 (ho : Odd 161) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 161 ∧ 8 ≤ 161 - q ∧ 161 - q ≤ 4 * 10 ^ 18 ∧ 161 - q < q :=
  ⟨151, by norm_num, ⟨75, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (ho : Odd 162) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 162 ∧ 8 ≤ 162 - q ∧ 162 - q ≤ 4 * 10 ^ 18 ∧ 162 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_163 (ho : Odd 163) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 163 ∧ 8 ≤ 163 - q ∧ 163 - q ≤ 4 * 10 ^ 18 ∧ 163 - q < q :=
  ⟨151, by norm_num, ⟨75, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (ho : Odd 164) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 164 ∧ 8 ≤ 164 - q ∧ 164 - q ≤ 4 * 10 ^ 18 ∧ 164 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_165 (ho : Odd 165) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 165 ∧ 8 ≤ 165 - q ∧ 165 - q ≤ 4 * 10 ^ 18 ∧ 165 - q < q :=
  ⟨157, by norm_num, ⟨78, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (ho : Odd 166) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 166 ∧ 8 ≤ 166 - q ∧ 166 - q ≤ 4 * 10 ^ 18 ∧ 166 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_167 (ho : Odd 167) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 167 ∧ 8 ≤ 167 - q ∧ 167 - q ≤ 4 * 10 ^ 18 ∧ 167 - q < q :=
  ⟨157, by norm_num, ⟨78, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (ho : Odd 168) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 168 ∧ 8 ≤ 168 - q ∧ 168 - q ≤ 4 * 10 ^ 18 ∧ 168 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_169 (ho : Odd 169) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 169 ∧ 8 ≤ 169 - q ∧ 169 - q ≤ 4 * 10 ^ 18 ∧ 169 - q < q :=
  ⟨157, by norm_num, ⟨78, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (ho : Odd 170) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 170 ∧ 8 ≤ 170 - q ∧ 170 - q ≤ 4 * 10 ^ 18 ∧ 170 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_171 (ho : Odd 171) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 171 ∧ 8 ≤ 171 - q ∧ 171 - q ≤ 4 * 10 ^ 18 ∧ 171 - q < q :=
  ⟨163, by norm_num, ⟨81, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (ho : Odd 172) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 172 ∧ 8 ≤ 172 - q ∧ 172 - q ≤ 4 * 10 ^ 18 ∧ 172 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_173 (ho : Odd 173) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 173 ∧ 8 ≤ 173 - q ∧ 173 - q ≤ 4 * 10 ^ 18 ∧ 173 - q < q :=
  ⟨163, by norm_num, ⟨81, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (ho : Odd 174) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 174 ∧ 8 ≤ 174 - q ∧ 174 - q ≤ 4 * 10 ^ 18 ∧ 174 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_175 (ho : Odd 175) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 175 ∧ 8 ≤ 175 - q ∧ 175 - q ≤ 4 * 10 ^ 18 ∧ 175 - q < q :=
  ⟨167, by norm_num, ⟨83, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (ho : Odd 176) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 176 ∧ 8 ≤ 176 - q ∧ 176 - q ≤ 4 * 10 ^ 18 ∧ 176 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_177 (ho : Odd 177) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 177 ∧ 8 ≤ 177 - q ∧ 177 - q ≤ 4 * 10 ^ 18 ∧ 177 - q < q :=
  ⟨167, by norm_num, ⟨83, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (ho : Odd 178) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 178 ∧ 8 ≤ 178 - q ∧ 178 - q ≤ 4 * 10 ^ 18 ∧ 178 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_179 (ho : Odd 179) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 179 ∧ 8 ≤ 179 - q ∧ 179 - q ≤ 4 * 10 ^ 18 ∧ 179 - q < q :=
  ⟨167, by norm_num, ⟨83, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (ho : Odd 180) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 180 ∧ 8 ≤ 180 - q ∧ 180 - q ≤ 4 * 10 ^ 18 ∧ 180 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_181 (ho : Odd 181) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 181 ∧ 8 ≤ 181 - q ∧ 181 - q ≤ 4 * 10 ^ 18 ∧ 181 - q < q :=
  ⟨173, by norm_num, ⟨86, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (ho : Odd 182) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 182 ∧ 8 ≤ 182 - q ∧ 182 - q ≤ 4 * 10 ^ 18 ∧ 182 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_183 (ho : Odd 183) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 183 ∧ 8 ≤ 183 - q ∧ 183 - q ≤ 4 * 10 ^ 18 ∧ 183 - q < q :=
  ⟨173, by norm_num, ⟨86, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (ho : Odd 184) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 184 ∧ 8 ≤ 184 - q ∧ 184 - q ≤ 4 * 10 ^ 18 ∧ 184 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_185 (ho : Odd 185) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 185 ∧ 8 ≤ 185 - q ∧ 185 - q ≤ 4 * 10 ^ 18 ∧ 185 - q < q :=
  ⟨173, by norm_num, ⟨86, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (ho : Odd 186) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 186 ∧ 8 ≤ 186 - q ∧ 186 - q ≤ 4 * 10 ^ 18 ∧ 186 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_187 (ho : Odd 187) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 187 ∧ 8 ≤ 187 - q ∧ 187 - q ≤ 4 * 10 ^ 18 ∧ 187 - q < q :=
  ⟨179, by norm_num, ⟨89, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (ho : Odd 188) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 188 ∧ 8 ≤ 188 - q ∧ 188 - q ≤ 4 * 10 ^ 18 ∧ 188 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_189 (ho : Odd 189) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 189 ∧ 8 ≤ 189 - q ∧ 189 - q ≤ 4 * 10 ^ 18 ∧ 189 - q < q :=
  ⟨181, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (ho : Odd 190) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 190 ∧ 8 ≤ 190 - q ∧ 190 - q ≤ 4 * 10 ^ 18 ∧ 190 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_191 (ho : Odd 191) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 191 ∧ 8 ≤ 191 - q ∧ 191 - q ≤ 4 * 10 ^ 18 ∧ 191 - q < q :=
  ⟨181, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (ho : Odd 192) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 192 ∧ 8 ≤ 192 - q ∧ 192 - q ≤ 4 * 10 ^ 18 ∧ 192 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_193 (ho : Odd 193) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 193 ∧ 8 ≤ 193 - q ∧ 193 - q ≤ 4 * 10 ^ 18 ∧ 193 - q < q :=
  ⟨181, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (ho : Odd 194) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 194 ∧ 8 ≤ 194 - q ∧ 194 - q ≤ 4 * 10 ^ 18 ∧ 194 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_195 (ho : Odd 195) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 195 ∧ 8 ≤ 195 - q ∧ 195 - q ≤ 4 * 10 ^ 18 ∧ 195 - q < q :=
  ⟨181, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (ho : Odd 196) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 196 ∧ 8 ≤ 196 - q ∧ 196 - q ≤ 4 * 10 ^ 18 ∧ 196 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_197 (ho : Odd 197) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 197 ∧ 8 ≤ 197 - q ∧ 197 - q ≤ 4 * 10 ^ 18 ∧ 197 - q < q :=
  ⟨181, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (ho : Odd 198) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 198 ∧ 8 ≤ 198 - q ∧ 198 - q ≤ 4 * 10 ^ 18 ∧ 198 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_199 (ho : Odd 199) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 199 ∧ 8 ≤ 199 - q ∧ 199 - q ≤ 4 * 10 ^ 18 ∧ 199 - q < q :=
  ⟨191, by norm_num, ⟨95, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (ho : Odd 200) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 200 ∧ 8 ≤ 200 - q ∧ 200 - q ≤ 4 * 10 ^ 18 ∧ 200 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_201 (ho : Odd 201) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 201 ∧ 8 ≤ 201 - q ∧ 201 - q ≤ 4 * 10 ^ 18 ∧ 201 - q < q :=
  ⟨193, by norm_num, ⟨96, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 (ho : Odd 202) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 202 ∧ 8 ≤ 202 - q ∧ 202 - q ≤ 4 * 10 ^ 18 ∧ 202 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_203 (ho : Odd 203) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 203 ∧ 8 ≤ 203 - q ∧ 203 - q ≤ 4 * 10 ^ 18 ∧ 203 - q < q :=
  ⟨193, by norm_num, ⟨96, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (ho : Odd 204) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 204 ∧ 8 ≤ 204 - q ∧ 204 - q ≤ 4 * 10 ^ 18 ∧ 204 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_205 (ho : Odd 205) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 205 ∧ 8 ≤ 205 - q ∧ 205 - q ≤ 4 * 10 ^ 18 ∧ 205 - q < q :=
  ⟨197, by norm_num, ⟨98, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 (ho : Odd 206) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 206 ∧ 8 ≤ 206 - q ∧ 206 - q ≤ 4 * 10 ^ 18 ∧ 206 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_207 (ho : Odd 207) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 207 ∧ 8 ≤ 207 - q ∧ 207 - q ≤ 4 * 10 ^ 18 ∧ 207 - q < q :=
  ⟨199, by norm_num, ⟨99, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (ho : Odd 208) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 208 ∧ 8 ≤ 208 - q ∧ 208 - q ≤ 4 * 10 ^ 18 ∧ 208 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_209 (ho : Odd 209) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 209 ∧ 8 ≤ 209 - q ∧ 209 - q ≤ 4 * 10 ^ 18 ∧ 209 - q < q :=
  ⟨199, by norm_num, ⟨99, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (ho : Odd 210) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 210 ∧ 8 ≤ 210 - q ∧ 210 - q ≤ 4 * 10 ^ 18 ∧ 210 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_211 (ho : Odd 211) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 211 ∧ 8 ≤ 211 - q ∧ 211 - q ≤ 4 * 10 ^ 18 ∧ 211 - q < q :=
  ⟨199, by norm_num, ⟨99, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (ho : Odd 212) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 212 ∧ 8 ≤ 212 - q ∧ 212 - q ≤ 4 * 10 ^ 18 ∧ 212 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_213 (ho : Odd 213) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 213 ∧ 8 ≤ 213 - q ∧ 213 - q ≤ 4 * 10 ^ 18 ∧ 213 - q < q :=
  ⟨199, by norm_num, ⟨99, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (ho : Odd 214) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 214 ∧ 8 ≤ 214 - q ∧ 214 - q ≤ 4 * 10 ^ 18 ∧ 214 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_215 (ho : Odd 215) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 215 ∧ 8 ≤ 215 - q ∧ 215 - q ≤ 4 * 10 ^ 18 ∧ 215 - q < q :=
  ⟨199, by norm_num, ⟨99, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (ho : Odd 216) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 216 ∧ 8 ≤ 216 - q ∧ 216 - q ≤ 4 * 10 ^ 18 ∧ 216 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_217 (ho : Odd 217) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 217 ∧ 8 ≤ 217 - q ∧ 217 - q ≤ 4 * 10 ^ 18 ∧ 217 - q < q :=
  ⟨199, by norm_num, ⟨99, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (ho : Odd 218) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 218 ∧ 8 ≤ 218 - q ∧ 218 - q ≤ 4 * 10 ^ 18 ∧ 218 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_219 (ho : Odd 219) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 219 ∧ 8 ≤ 219 - q ∧ 219 - q ≤ 4 * 10 ^ 18 ∧ 219 - q < q :=
  ⟨211, by norm_num, ⟨105, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (ho : Odd 220) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 220 ∧ 8 ≤ 220 - q ∧ 220 - q ≤ 4 * 10 ^ 18 ∧ 220 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_221 (ho : Odd 221) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 221 ∧ 8 ≤ 221 - q ∧ 221 - q ≤ 4 * 10 ^ 18 ∧ 221 - q < q :=
  ⟨211, by norm_num, ⟨105, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (ho : Odd 222) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 222 ∧ 8 ≤ 222 - q ∧ 222 - q ≤ 4 * 10 ^ 18 ∧ 222 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_223 (ho : Odd 223) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 223 ∧ 8 ≤ 223 - q ∧ 223 - q ≤ 4 * 10 ^ 18 ∧ 223 - q < q :=
  ⟨211, by norm_num, ⟨105, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (ho : Odd 224) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 224 ∧ 8 ≤ 224 - q ∧ 224 - q ≤ 4 * 10 ^ 18 ∧ 224 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_225 (ho : Odd 225) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 225 ∧ 8 ≤ 225 - q ∧ 225 - q ≤ 4 * 10 ^ 18 ∧ 225 - q < q :=
  ⟨211, by norm_num, ⟨105, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 (ho : Odd 226) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 226 ∧ 8 ≤ 226 - q ∧ 226 - q ≤ 4 * 10 ^ 18 ∧ 226 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_227 (ho : Odd 227) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 227 ∧ 8 ≤ 227 - q ∧ 227 - q ≤ 4 * 10 ^ 18 ∧ 227 - q < q :=
  ⟨211, by norm_num, ⟨105, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (ho : Odd 228) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 228 ∧ 8 ≤ 228 - q ∧ 228 - q ≤ 4 * 10 ^ 18 ∧ 228 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_229 (ho : Odd 229) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 229 ∧ 8 ≤ 229 - q ∧ 229 - q ≤ 4 * 10 ^ 18 ∧ 229 - q < q :=
  ⟨211, by norm_num, ⟨105, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (ho : Odd 230) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 230 ∧ 8 ≤ 230 - q ∧ 230 - q ≤ 4 * 10 ^ 18 ∧ 230 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_231 (ho : Odd 231) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 231 ∧ 8 ≤ 231 - q ∧ 231 - q ≤ 4 * 10 ^ 18 ∧ 231 - q < q :=
  ⟨223, by norm_num, ⟨111, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (ho : Odd 232) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 232 ∧ 8 ≤ 232 - q ∧ 232 - q ≤ 4 * 10 ^ 18 ∧ 232 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_233 (ho : Odd 233) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 233 ∧ 8 ≤ 233 - q ∧ 233 - q ≤ 4 * 10 ^ 18 ∧ 233 - q < q :=
  ⟨223, by norm_num, ⟨111, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (ho : Odd 234) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 234 ∧ 8 ≤ 234 - q ∧ 234 - q ≤ 4 * 10 ^ 18 ∧ 234 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_235 (ho : Odd 235) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 235 ∧ 8 ≤ 235 - q ∧ 235 - q ≤ 4 * 10 ^ 18 ∧ 235 - q < q :=
  ⟨227, by norm_num, ⟨113, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (ho : Odd 236) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 236 ∧ 8 ≤ 236 - q ∧ 236 - q ≤ 4 * 10 ^ 18 ∧ 236 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_237 (ho : Odd 237) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 237 ∧ 8 ≤ 237 - q ∧ 237 - q ≤ 4 * 10 ^ 18 ∧ 237 - q < q :=
  ⟨229, by norm_num, ⟨114, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 (ho : Odd 238) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 238 ∧ 8 ≤ 238 - q ∧ 238 - q ≤ 4 * 10 ^ 18 ∧ 238 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_239 (ho : Odd 239) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 239 ∧ 8 ≤ 239 - q ∧ 239 - q ≤ 4 * 10 ^ 18 ∧ 239 - q < q :=
  ⟨229, by norm_num, ⟨114, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (ho : Odd 240) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 240 ∧ 8 ≤ 240 - q ∧ 240 - q ≤ 4 * 10 ^ 18 ∧ 240 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_241 (ho : Odd 241) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 241 ∧ 8 ≤ 241 - q ∧ 241 - q ≤ 4 * 10 ^ 18 ∧ 241 - q < q :=
  ⟨233, by norm_num, ⟨116, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (ho : Odd 242) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 242 ∧ 8 ≤ 242 - q ∧ 242 - q ≤ 4 * 10 ^ 18 ∧ 242 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_243 (ho : Odd 243) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 243 ∧ 8 ≤ 243 - q ∧ 243 - q ≤ 4 * 10 ^ 18 ∧ 243 - q < q :=
  ⟨233, by norm_num, ⟨116, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (ho : Odd 244) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 244 ∧ 8 ≤ 244 - q ∧ 244 - q ≤ 4 * 10 ^ 18 ∧ 244 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_245 (ho : Odd 245) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 245 ∧ 8 ≤ 245 - q ∧ 245 - q ≤ 4 * 10 ^ 18 ∧ 245 - q < q :=
  ⟨233, by norm_num, ⟨116, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (ho : Odd 246) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 246 ∧ 8 ≤ 246 - q ∧ 246 - q ≤ 4 * 10 ^ 18 ∧ 246 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_247 (ho : Odd 247) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 247 ∧ 8 ≤ 247 - q ∧ 247 - q ≤ 4 * 10 ^ 18 ∧ 247 - q < q :=
  ⟨239, by norm_num, ⟨119, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (ho : Odd 248) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 248 ∧ 8 ≤ 248 - q ∧ 248 - q ≤ 4 * 10 ^ 18 ∧ 248 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_249 (ho : Odd 249) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 249 ∧ 8 ≤ 249 - q ∧ 249 - q ≤ 4 * 10 ^ 18 ∧ 249 - q < q :=
  ⟨241, by norm_num, ⟨120, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (ho : Odd 250) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 250 ∧ 8 ≤ 250 - q ∧ 250 - q ≤ 4 * 10 ^ 18 ∧ 250 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_251 (ho : Odd 251) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 251 ∧ 8 ≤ 251 - q ∧ 251 - q ≤ 4 * 10 ^ 18 ∧ 251 - q < q :=
  ⟨241, by norm_num, ⟨120, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (ho : Odd 252) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 252 ∧ 8 ≤ 252 - q ∧ 252 - q ≤ 4 * 10 ^ 18 ∧ 252 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_253 (ho : Odd 253) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 253 ∧ 8 ≤ 253 - q ∧ 253 - q ≤ 4 * 10 ^ 18 ∧ 253 - q < q :=
  ⟨241, by norm_num, ⟨120, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (ho : Odd 254) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 254 ∧ 8 ≤ 254 - q ∧ 254 - q ≤ 4 * 10 ^ 18 ∧ 254 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_255 (ho : Odd 255) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 255 ∧ 8 ≤ 255 - q ∧ 255 - q ≤ 4 * 10 ^ 18 ∧ 255 - q < q :=
  ⟨241, by norm_num, ⟨120, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (ho : Odd 256) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 256 ∧ 8 ≤ 256 - q ∧ 256 - q ≤ 4 * 10 ^ 18 ∧ 256 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_257 (ho : Odd 257) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 257 ∧ 8 ≤ 257 - q ∧ 257 - q ≤ 4 * 10 ^ 18 ∧ 257 - q < q :=
  ⟨241, by norm_num, ⟨120, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (ho : Odd 258) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 258 ∧ 8 ≤ 258 - q ∧ 258 - q ≤ 4 * 10 ^ 18 ∧ 258 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_259 (ho : Odd 259) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 259 ∧ 8 ≤ 259 - q ∧ 259 - q ≤ 4 * 10 ^ 18 ∧ 259 - q < q :=
  ⟨251, by norm_num, ⟨125, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (ho : Odd 260) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 260 ∧ 8 ≤ 260 - q ∧ 260 - q ≤ 4 * 10 ^ 18 ∧ 260 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_261 (ho : Odd 261) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 261 ∧ 8 ≤ 261 - q ∧ 261 - q ≤ 4 * 10 ^ 18 ∧ 261 - q < q :=
  ⟨251, by norm_num, ⟨125, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 (ho : Odd 262) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 262 ∧ 8 ≤ 262 - q ∧ 262 - q ≤ 4 * 10 ^ 18 ∧ 262 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_263 (ho : Odd 263) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 263 ∧ 8 ≤ 263 - q ∧ 263 - q ≤ 4 * 10 ^ 18 ∧ 263 - q < q :=
  ⟨251, by norm_num, ⟨125, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (ho : Odd 264) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 264 ∧ 8 ≤ 264 - q ∧ 264 - q ≤ 4 * 10 ^ 18 ∧ 264 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_265 (ho : Odd 265) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 265 ∧ 8 ≤ 265 - q ∧ 265 - q ≤ 4 * 10 ^ 18 ∧ 265 - q < q :=
  ⟨257, by norm_num, ⟨128, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 (ho : Odd 266) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 266 ∧ 8 ≤ 266 - q ∧ 266 - q ≤ 4 * 10 ^ 18 ∧ 266 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_267 (ho : Odd 267) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 267 ∧ 8 ≤ 267 - q ∧ 267 - q ≤ 4 * 10 ^ 18 ∧ 267 - q < q :=
  ⟨257, by norm_num, ⟨128, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (ho : Odd 268) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 268 ∧ 8 ≤ 268 - q ∧ 268 - q ≤ 4 * 10 ^ 18 ∧ 268 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_269 (ho : Odd 269) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 269 ∧ 8 ≤ 269 - q ∧ 269 - q ≤ 4 * 10 ^ 18 ∧ 269 - q < q :=
  ⟨257, by norm_num, ⟨128, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (ho : Odd 270) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 270 ∧ 8 ≤ 270 - q ∧ 270 - q ≤ 4 * 10 ^ 18 ∧ 270 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_271 (ho : Odd 271) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 271 ∧ 8 ≤ 271 - q ∧ 271 - q ≤ 4 * 10 ^ 18 ∧ 271 - q < q :=
  ⟨263, by norm_num, ⟨131, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (ho : Odd 272) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 272 ∧ 8 ≤ 272 - q ∧ 272 - q ≤ 4 * 10 ^ 18 ∧ 272 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_273 (ho : Odd 273) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 273 ∧ 8 ≤ 273 - q ∧ 273 - q ≤ 4 * 10 ^ 18 ∧ 273 - q < q :=
  ⟨263, by norm_num, ⟨131, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (ho : Odd 274) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 274 ∧ 8 ≤ 274 - q ∧ 274 - q ≤ 4 * 10 ^ 18 ∧ 274 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_275 (ho : Odd 275) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 275 ∧ 8 ≤ 275 - q ∧ 275 - q ≤ 4 * 10 ^ 18 ∧ 275 - q < q :=
  ⟨263, by norm_num, ⟨131, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (ho : Odd 276) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 276 ∧ 8 ≤ 276 - q ∧ 276 - q ≤ 4 * 10 ^ 18 ∧ 276 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_277 (ho : Odd 277) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 277 ∧ 8 ≤ 277 - q ∧ 277 - q ≤ 4 * 10 ^ 18 ∧ 277 - q < q :=
  ⟨269, by norm_num, ⟨134, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (ho : Odd 278) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 278 ∧ 8 ≤ 278 - q ∧ 278 - q ≤ 4 * 10 ^ 18 ∧ 278 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_279 (ho : Odd 279) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 279 ∧ 8 ≤ 279 - q ∧ 279 - q ≤ 4 * 10 ^ 18 ∧ 279 - q < q :=
  ⟨271, by norm_num, ⟨135, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (ho : Odd 280) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 280 ∧ 8 ≤ 280 - q ∧ 280 - q ≤ 4 * 10 ^ 18 ∧ 280 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_281 (ho : Odd 281) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 281 ∧ 8 ≤ 281 - q ∧ 281 - q ≤ 4 * 10 ^ 18 ∧ 281 - q < q :=
  ⟨271, by norm_num, ⟨135, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (ho : Odd 282) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 282 ∧ 8 ≤ 282 - q ∧ 282 - q ≤ 4 * 10 ^ 18 ∧ 282 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_283 (ho : Odd 283) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 283 ∧ 8 ≤ 283 - q ∧ 283 - q ≤ 4 * 10 ^ 18 ∧ 283 - q < q :=
  ⟨271, by norm_num, ⟨135, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (ho : Odd 284) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 284 ∧ 8 ≤ 284 - q ∧ 284 - q ≤ 4 * 10 ^ 18 ∧ 284 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_285 (ho : Odd 285) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 285 ∧ 8 ≤ 285 - q ∧ 285 - q ≤ 4 * 10 ^ 18 ∧ 285 - q < q :=
  ⟨277, by norm_num, ⟨138, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (ho : Odd 286) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 286 ∧ 8 ≤ 286 - q ∧ 286 - q ≤ 4 * 10 ^ 18 ∧ 286 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_287 (ho : Odd 287) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 287 ∧ 8 ≤ 287 - q ∧ 287 - q ≤ 4 * 10 ^ 18 ∧ 287 - q < q :=
  ⟨277, by norm_num, ⟨138, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (ho : Odd 288) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 288 ∧ 8 ≤ 288 - q ∧ 288 - q ≤ 4 * 10 ^ 18 ∧ 288 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_289 (ho : Odd 289) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 289 ∧ 8 ≤ 289 - q ∧ 289 - q ≤ 4 * 10 ^ 18 ∧ 289 - q < q :=
  ⟨281, by norm_num, ⟨140, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 (ho : Odd 290) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 290 ∧ 8 ≤ 290 - q ∧ 290 - q ≤ 4 * 10 ^ 18 ∧ 290 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_291 (ho : Odd 291) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 291 ∧ 8 ≤ 291 - q ∧ 291 - q ≤ 4 * 10 ^ 18 ∧ 291 - q < q :=
  ⟨283, by norm_num, ⟨141, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (ho : Odd 292) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 292 ∧ 8 ≤ 292 - q ∧ 292 - q ≤ 4 * 10 ^ 18 ∧ 292 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_293 (ho : Odd 293) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 293 ∧ 8 ≤ 293 - q ∧ 293 - q ≤ 4 * 10 ^ 18 ∧ 293 - q < q :=
  ⟨283, by norm_num, ⟨141, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (ho : Odd 294) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 294 ∧ 8 ≤ 294 - q ∧ 294 - q ≤ 4 * 10 ^ 18 ∧ 294 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_295 (ho : Odd 295) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 295 ∧ 8 ≤ 295 - q ∧ 295 - q ≤ 4 * 10 ^ 18 ∧ 295 - q < q :=
  ⟨283, by norm_num, ⟨141, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (ho : Odd 296) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 296 ∧ 8 ≤ 296 - q ∧ 296 - q ≤ 4 * 10 ^ 18 ∧ 296 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_297 (ho : Odd 297) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 297 ∧ 8 ≤ 297 - q ∧ 297 - q ≤ 4 * 10 ^ 18 ∧ 297 - q < q :=
  ⟨283, by norm_num, ⟨141, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (ho : Odd 298) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 298 ∧ 8 ≤ 298 - q ∧ 298 - q ≤ 4 * 10 ^ 18 ∧ 298 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_299 (ho : Odd 299) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 299 ∧ 8 ≤ 299 - q ∧ 299 - q ≤ 4 * 10 ^ 18 ∧ 299 - q < q :=
  ⟨283, by norm_num, ⟨141, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (ho : Odd 300) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 300 ∧ 8 ≤ 300 - q ∧ 300 - q ≤ 4 * 10 ^ 18 ∧ 300 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_301 (ho : Odd 301) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 301 ∧ 8 ≤ 301 - q ∧ 301 - q ≤ 4 * 10 ^ 18 ∧ 301 - q < q :=
  ⟨293, by norm_num, ⟨146, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (ho : Odd 302) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 302 ∧ 8 ≤ 302 - q ∧ 302 - q ≤ 4 * 10 ^ 18 ∧ 302 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_303 (ho : Odd 303) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 303 ∧ 8 ≤ 303 - q ∧ 303 - q ≤ 4 * 10 ^ 18 ∧ 303 - q < q :=
  ⟨293, by norm_num, ⟨146, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (ho : Odd 304) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 304 ∧ 8 ≤ 304 - q ∧ 304 - q ≤ 4 * 10 ^ 18 ∧ 304 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_305 (ho : Odd 305) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 305 ∧ 8 ≤ 305 - q ∧ 305 - q ≤ 4 * 10 ^ 18 ∧ 305 - q < q :=
  ⟨293, by norm_num, ⟨146, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (ho : Odd 306) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 306 ∧ 8 ≤ 306 - q ∧ 306 - q ≤ 4 * 10 ^ 18 ∧ 306 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_307 (ho : Odd 307) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 307 ∧ 8 ≤ 307 - q ∧ 307 - q ≤ 4 * 10 ^ 18 ∧ 307 - q < q :=
  ⟨293, by norm_num, ⟨146, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (ho : Odd 308) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 308 ∧ 8 ≤ 308 - q ∧ 308 - q ≤ 4 * 10 ^ 18 ∧ 308 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_309 (ho : Odd 309) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 309 ∧ 8 ≤ 309 - q ∧ 309 - q ≤ 4 * 10 ^ 18 ∧ 309 - q < q :=
  ⟨293, by norm_num, ⟨146, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (ho : Odd 310) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 310 ∧ 8 ≤ 310 - q ∧ 310 - q ≤ 4 * 10 ^ 18 ∧ 310 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_311 (ho : Odd 311) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 311 ∧ 8 ≤ 311 - q ∧ 311 - q ≤ 4 * 10 ^ 18 ∧ 311 - q < q :=
  ⟨293, by norm_num, ⟨146, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (ho : Odd 312) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 312 ∧ 8 ≤ 312 - q ∧ 312 - q ≤ 4 * 10 ^ 18 ∧ 312 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_313 (ho : Odd 313) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 313 ∧ 8 ≤ 313 - q ∧ 313 - q ≤ 4 * 10 ^ 18 ∧ 313 - q < q :=
  ⟨293, by norm_num, ⟨146, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (ho : Odd 314) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 314 ∧ 8 ≤ 314 - q ∧ 314 - q ≤ 4 * 10 ^ 18 ∧ 314 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_315 (ho : Odd 315) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 315 ∧ 8 ≤ 315 - q ∧ 315 - q ≤ 4 * 10 ^ 18 ∧ 315 - q < q :=
  ⟨307, by norm_num, ⟨153, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (ho : Odd 316) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 316 ∧ 8 ≤ 316 - q ∧ 316 - q ≤ 4 * 10 ^ 18 ∧ 316 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_317 (ho : Odd 317) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 317 ∧ 8 ≤ 317 - q ∧ 317 - q ≤ 4 * 10 ^ 18 ∧ 317 - q < q :=
  ⟨307, by norm_num, ⟨153, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (ho : Odd 318) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 318 ∧ 8 ≤ 318 - q ∧ 318 - q ≤ 4 * 10 ^ 18 ∧ 318 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_319 (ho : Odd 319) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 319 ∧ 8 ≤ 319 - q ∧ 319 - q ≤ 4 * 10 ^ 18 ∧ 319 - q < q :=
  ⟨311, by norm_num, ⟨155, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (ho : Odd 320) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 320 ∧ 8 ≤ 320 - q ∧ 320 - q ≤ 4 * 10 ^ 18 ∧ 320 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_321 (ho : Odd 321) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 321 ∧ 8 ≤ 321 - q ∧ 321 - q ≤ 4 * 10 ^ 18 ∧ 321 - q < q :=
  ⟨313, by norm_num, ⟨156, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (ho : Odd 322) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 322 ∧ 8 ≤ 322 - q ∧ 322 - q ≤ 4 * 10 ^ 18 ∧ 322 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_323 (ho : Odd 323) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 323 ∧ 8 ≤ 323 - q ∧ 323 - q ≤ 4 * 10 ^ 18 ∧ 323 - q < q :=
  ⟨313, by norm_num, ⟨156, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (ho : Odd 324) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 324 ∧ 8 ≤ 324 - q ∧ 324 - q ≤ 4 * 10 ^ 18 ∧ 324 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_325 (ho : Odd 325) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 325 ∧ 8 ≤ 325 - q ∧ 325 - q ≤ 4 * 10 ^ 18 ∧ 325 - q < q :=
  ⟨317, by norm_num, ⟨158, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (ho : Odd 326) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 326 ∧ 8 ≤ 326 - q ∧ 326 - q ≤ 4 * 10 ^ 18 ∧ 326 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_327 (ho : Odd 327) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 327 ∧ 8 ≤ 327 - q ∧ 327 - q ≤ 4 * 10 ^ 18 ∧ 327 - q < q :=
  ⟨317, by norm_num, ⟨158, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (ho : Odd 328) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 328 ∧ 8 ≤ 328 - q ∧ 328 - q ≤ 4 * 10 ^ 18 ∧ 328 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_329 (ho : Odd 329) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 329 ∧ 8 ≤ 329 - q ∧ 329 - q ≤ 4 * 10 ^ 18 ∧ 329 - q < q :=
  ⟨317, by norm_num, ⟨158, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (ho : Odd 330) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 330 ∧ 8 ≤ 330 - q ∧ 330 - q ≤ 4 * 10 ^ 18 ∧ 330 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_331 (ho : Odd 331) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 331 ∧ 8 ≤ 331 - q ∧ 331 - q ≤ 4 * 10 ^ 18 ∧ 331 - q < q :=
  ⟨317, by norm_num, ⟨158, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (ho : Odd 332) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 332 ∧ 8 ≤ 332 - q ∧ 332 - q ≤ 4 * 10 ^ 18 ∧ 332 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_333 (ho : Odd 333) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 333 ∧ 8 ≤ 333 - q ∧ 333 - q ≤ 4 * 10 ^ 18 ∧ 333 - q < q :=
  ⟨317, by norm_num, ⟨158, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (ho : Odd 334) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 334 ∧ 8 ≤ 334 - q ∧ 334 - q ≤ 4 * 10 ^ 18 ∧ 334 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_335 (ho : Odd 335) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 335 ∧ 8 ≤ 335 - q ∧ 335 - q ≤ 4 * 10 ^ 18 ∧ 335 - q < q :=
  ⟨317, by norm_num, ⟨158, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (ho : Odd 336) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 336 ∧ 8 ≤ 336 - q ∧ 336 - q ≤ 4 * 10 ^ 18 ∧ 336 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_337 (ho : Odd 337) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 337 ∧ 8 ≤ 337 - q ∧ 337 - q ≤ 4 * 10 ^ 18 ∧ 337 - q < q :=
  ⟨317, by norm_num, ⟨158, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (ho : Odd 338) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 338 ∧ 8 ≤ 338 - q ∧ 338 - q ≤ 4 * 10 ^ 18 ∧ 338 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_339 (ho : Odd 339) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 339 ∧ 8 ≤ 339 - q ∧ 339 - q ≤ 4 * 10 ^ 18 ∧ 339 - q < q :=
  ⟨331, by norm_num, ⟨165, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (ho : Odd 340) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 340 ∧ 8 ≤ 340 - q ∧ 340 - q ≤ 4 * 10 ^ 18 ∧ 340 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_341 (ho : Odd 341) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 341 ∧ 8 ≤ 341 - q ∧ 341 - q ≤ 4 * 10 ^ 18 ∧ 341 - q < q :=
  ⟨331, by norm_num, ⟨165, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (ho : Odd 342) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 342 ∧ 8 ≤ 342 - q ∧ 342 - q ≤ 4 * 10 ^ 18 ∧ 342 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_343 (ho : Odd 343) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 343 ∧ 8 ≤ 343 - q ∧ 343 - q ≤ 4 * 10 ^ 18 ∧ 343 - q < q :=
  ⟨331, by norm_num, ⟨165, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (ho : Odd 344) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 344 ∧ 8 ≤ 344 - q ∧ 344 - q ≤ 4 * 10 ^ 18 ∧ 344 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_345 (ho : Odd 345) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 345 ∧ 8 ≤ 345 - q ∧ 345 - q ≤ 4 * 10 ^ 18 ∧ 345 - q < q :=
  ⟨337, by norm_num, ⟨168, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (ho : Odd 346) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 346 ∧ 8 ≤ 346 - q ∧ 346 - q ≤ 4 * 10 ^ 18 ∧ 346 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_347 (ho : Odd 347) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 347 ∧ 8 ≤ 347 - q ∧ 347 - q ≤ 4 * 10 ^ 18 ∧ 347 - q < q :=
  ⟨337, by norm_num, ⟨168, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (ho : Odd 348) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 348 ∧ 8 ≤ 348 - q ∧ 348 - q ≤ 4 * 10 ^ 18 ∧ 348 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_349 (ho : Odd 349) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 349 ∧ 8 ≤ 349 - q ∧ 349 - q ≤ 4 * 10 ^ 18 ∧ 349 - q < q :=
  ⟨337, by norm_num, ⟨168, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (ho : Odd 350) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 350 ∧ 8 ≤ 350 - q ∧ 350 - q ≤ 4 * 10 ^ 18 ∧ 350 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_351 (ho : Odd 351) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 351 ∧ 8 ≤ 351 - q ∧ 351 - q ≤ 4 * 10 ^ 18 ∧ 351 - q < q :=
  ⟨337, by norm_num, ⟨168, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (ho : Odd 352) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 352 ∧ 8 ≤ 352 - q ∧ 352 - q ≤ 4 * 10 ^ 18 ∧ 352 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_353 (ho : Odd 353) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 353 ∧ 8 ≤ 353 - q ∧ 353 - q ≤ 4 * 10 ^ 18 ∧ 353 - q < q :=
  ⟨337, by norm_num, ⟨168, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (ho : Odd 354) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 354 ∧ 8 ≤ 354 - q ∧ 354 - q ≤ 4 * 10 ^ 18 ∧ 354 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_355 (ho : Odd 355) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 355 ∧ 8 ≤ 355 - q ∧ 355 - q ≤ 4 * 10 ^ 18 ∧ 355 - q < q :=
  ⟨347, by norm_num, ⟨173, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (ho : Odd 356) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 356 ∧ 8 ≤ 356 - q ∧ 356 - q ≤ 4 * 10 ^ 18 ∧ 356 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_357 (ho : Odd 357) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 357 ∧ 8 ≤ 357 - q ∧ 357 - q ≤ 4 * 10 ^ 18 ∧ 357 - q < q :=
  ⟨349, by norm_num, ⟨174, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (ho : Odd 358) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 358 ∧ 8 ≤ 358 - q ∧ 358 - q ≤ 4 * 10 ^ 18 ∧ 358 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_359 (ho : Odd 359) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 359 ∧ 8 ≤ 359 - q ∧ 359 - q ≤ 4 * 10 ^ 18 ∧ 359 - q < q :=
  ⟨349, by norm_num, ⟨174, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (ho : Odd 360) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 360 ∧ 8 ≤ 360 - q ∧ 360 - q ≤ 4 * 10 ^ 18 ∧ 360 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_361 (ho : Odd 361) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 361 ∧ 8 ≤ 361 - q ∧ 361 - q ≤ 4 * 10 ^ 18 ∧ 361 - q < q :=
  ⟨353, by norm_num, ⟨176, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (ho : Odd 362) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 362 ∧ 8 ≤ 362 - q ∧ 362 - q ≤ 4 * 10 ^ 18 ∧ 362 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_363 (ho : Odd 363) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 363 ∧ 8 ≤ 363 - q ∧ 363 - q ≤ 4 * 10 ^ 18 ∧ 363 - q < q :=
  ⟨353, by norm_num, ⟨176, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (ho : Odd 364) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 364 ∧ 8 ≤ 364 - q ∧ 364 - q ≤ 4 * 10 ^ 18 ∧ 364 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_365 (ho : Odd 365) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 365 ∧ 8 ≤ 365 - q ∧ 365 - q ≤ 4 * 10 ^ 18 ∧ 365 - q < q :=
  ⟨353, by norm_num, ⟨176, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (ho : Odd 366) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 366 ∧ 8 ≤ 366 - q ∧ 366 - q ≤ 4 * 10 ^ 18 ∧ 366 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_367 (ho : Odd 367) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 367 ∧ 8 ≤ 367 - q ∧ 367 - q ≤ 4 * 10 ^ 18 ∧ 367 - q < q :=
  ⟨359, by norm_num, ⟨179, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (ho : Odd 368) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 368 ∧ 8 ≤ 368 - q ∧ 368 - q ≤ 4 * 10 ^ 18 ∧ 368 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_369 (ho : Odd 369) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 369 ∧ 8 ≤ 369 - q ∧ 369 - q ≤ 4 * 10 ^ 18 ∧ 369 - q < q :=
  ⟨359, by norm_num, ⟨179, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (ho : Odd 370) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 370 ∧ 8 ≤ 370 - q ∧ 370 - q ≤ 4 * 10 ^ 18 ∧ 370 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_371 (ho : Odd 371) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 371 ∧ 8 ≤ 371 - q ∧ 371 - q ≤ 4 * 10 ^ 18 ∧ 371 - q < q :=
  ⟨359, by norm_num, ⟨179, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (ho : Odd 372) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 372 ∧ 8 ≤ 372 - q ∧ 372 - q ≤ 4 * 10 ^ 18 ∧ 372 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_373 (ho : Odd 373) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 373 ∧ 8 ≤ 373 - q ∧ 373 - q ≤ 4 * 10 ^ 18 ∧ 373 - q < q :=
  ⟨359, by norm_num, ⟨179, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (ho : Odd 374) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 374 ∧ 8 ≤ 374 - q ∧ 374 - q ≤ 4 * 10 ^ 18 ∧ 374 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_375 (ho : Odd 375) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 375 ∧ 8 ≤ 375 - q ∧ 375 - q ≤ 4 * 10 ^ 18 ∧ 375 - q < q :=
  ⟨367, by norm_num, ⟨183, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (ho : Odd 376) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 376 ∧ 8 ≤ 376 - q ∧ 376 - q ≤ 4 * 10 ^ 18 ∧ 376 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_377 (ho : Odd 377) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 377 ∧ 8 ≤ 377 - q ∧ 377 - q ≤ 4 * 10 ^ 18 ∧ 377 - q < q :=
  ⟨367, by norm_num, ⟨183, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (ho : Odd 378) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 378 ∧ 8 ≤ 378 - q ∧ 378 - q ≤ 4 * 10 ^ 18 ∧ 378 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_379 (ho : Odd 379) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 379 ∧ 8 ≤ 379 - q ∧ 379 - q ≤ 4 * 10 ^ 18 ∧ 379 - q < q :=
  ⟨367, by norm_num, ⟨183, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (ho : Odd 380) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 380 ∧ 8 ≤ 380 - q ∧ 380 - q ≤ 4 * 10 ^ 18 ∧ 380 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_381 (ho : Odd 381) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 381 ∧ 8 ≤ 381 - q ∧ 381 - q ≤ 4 * 10 ^ 18 ∧ 381 - q < q :=
  ⟨373, by norm_num, ⟨186, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (ho : Odd 382) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 382 ∧ 8 ≤ 382 - q ∧ 382 - q ≤ 4 * 10 ^ 18 ∧ 382 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_383 (ho : Odd 383) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 383 ∧ 8 ≤ 383 - q ∧ 383 - q ≤ 4 * 10 ^ 18 ∧ 383 - q < q :=
  ⟨373, by norm_num, ⟨186, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (ho : Odd 384) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 384 ∧ 8 ≤ 384 - q ∧ 384 - q ≤ 4 * 10 ^ 18 ∧ 384 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_385 (ho : Odd 385) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 385 ∧ 8 ≤ 385 - q ∧ 385 - q ≤ 4 * 10 ^ 18 ∧ 385 - q < q :=
  ⟨373, by norm_num, ⟨186, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (ho : Odd 386) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 386 ∧ 8 ≤ 386 - q ∧ 386 - q ≤ 4 * 10 ^ 18 ∧ 386 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_387 (ho : Odd 387) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 387 ∧ 8 ≤ 387 - q ∧ 387 - q ≤ 4 * 10 ^ 18 ∧ 387 - q < q :=
  ⟨379, by norm_num, ⟨189, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (ho : Odd 388) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 388 ∧ 8 ≤ 388 - q ∧ 388 - q ≤ 4 * 10 ^ 18 ∧ 388 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_389 (ho : Odd 389) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 389 ∧ 8 ≤ 389 - q ∧ 389 - q ≤ 4 * 10 ^ 18 ∧ 389 - q < q :=
  ⟨379, by norm_num, ⟨189, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (ho : Odd 390) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 390 ∧ 8 ≤ 390 - q ∧ 390 - q ≤ 4 * 10 ^ 18 ∧ 390 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_391 (ho : Odd 391) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 391 ∧ 8 ≤ 391 - q ∧ 391 - q ≤ 4 * 10 ^ 18 ∧ 391 - q < q :=
  ⟨383, by norm_num, ⟨191, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (ho : Odd 392) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 392 ∧ 8 ≤ 392 - q ∧ 392 - q ≤ 4 * 10 ^ 18 ∧ 392 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_393 (ho : Odd 393) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 393 ∧ 8 ≤ 393 - q ∧ 393 - q ≤ 4 * 10 ^ 18 ∧ 393 - q < q :=
  ⟨383, by norm_num, ⟨191, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (ho : Odd 394) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 394 ∧ 8 ≤ 394 - q ∧ 394 - q ≤ 4 * 10 ^ 18 ∧ 394 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_395 (ho : Odd 395) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 395 ∧ 8 ≤ 395 - q ∧ 395 - q ≤ 4 * 10 ^ 18 ∧ 395 - q < q :=
  ⟨383, by norm_num, ⟨191, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (ho : Odd 396) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 396 ∧ 8 ≤ 396 - q ∧ 396 - q ≤ 4 * 10 ^ 18 ∧ 396 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_397 (ho : Odd 397) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 397 ∧ 8 ≤ 397 - q ∧ 397 - q ≤ 4 * 10 ^ 18 ∧ 397 - q < q :=
  ⟨389, by norm_num, ⟨194, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (ho : Odd 398) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 398 ∧ 8 ≤ 398 - q ∧ 398 - q ≤ 4 * 10 ^ 18 ∧ 398 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_399 (ho : Odd 399) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 399 ∧ 8 ≤ 399 - q ∧ 399 - q ≤ 4 * 10 ^ 18 ∧ 399 - q < q :=
  ⟨389, by norm_num, ⟨194, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (ho : Odd 400) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ 400 ∧ 8 ≤ 400 - q ∧ 400 - q ≤ 4 * 10 ^ 18 ∧ 400 - q < q :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_41 ho
  · exact exists_42 ho
  · exact exists_43 ho
  · exact exists_44 ho
  · exact exists_45 ho
  · exact exists_46 ho
  · exact exists_47 ho
  · exact exists_48 ho
  · exact exists_49 ho
  · exact exists_50 ho
  · exact exists_51 ho
  · exact exists_52 ho
  · exact exists_53 ho
  · exact exists_54 ho
  · exact exists_55 ho
  · exact exists_56 ho
  · exact exists_57 ho
  · exact exists_58 ho
  · exact exists_59 ho
  · exact exists_60 ho
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_61 ho
  · exact exists_62 ho
  · exact exists_63 ho
  · exact exists_64 ho
  · exact exists_65 ho
  · exact exists_66 ho
  · exact exists_67 ho
  · exact exists_68 ho
  · exact exists_69 ho
  · exact exists_70 ho
  · exact exists_71 ho
  · exact exists_72 ho
  · exact exists_73 ho
  · exact exists_74 ho
  · exact exists_75 ho
  · exact exists_76 ho
  · exact exists_77 ho
  · exact exists_78 ho
  · exact exists_79 ho
  · exact exists_80 ho
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_81 ho
  · exact exists_82 ho
  · exact exists_83 ho
  · exact exists_84 ho
  · exact exists_85 ho
  · exact exists_86 ho
  · exact exists_87 ho
  · exact exists_88 ho
  · exact exists_89 ho
  · exact exists_90 ho
  · exact exists_91 ho
  · exact exists_92 ho
  · exact exists_93 ho
  · exact exists_94 ho
  · exact exists_95 ho
  · exact exists_96 ho
  · exact exists_97 ho
  · exact exists_98 ho
  · exact exists_99 ho
  · exact exists_100 ho
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_101 ho
  · exact exists_102 ho
  · exact exists_103 ho
  · exact exists_104 ho
  · exact exists_105 ho
  · exact exists_106 ho
  · exact exists_107 ho
  · exact exists_108 ho
  · exact exists_109 ho
  · exact exists_110 ho
  · exact exists_111 ho
  · exact exists_112 ho
  · exact exists_113 ho
  · exact exists_114 ho
  · exact exists_115 ho
  · exact exists_116 ho
  · exact exists_117 ho
  · exact exists_118 ho
  · exact exists_119 ho
  · exact exists_120 ho
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_121 ho
  · exact exists_122 ho
  · exact exists_123 ho
  · exact exists_124 ho
  · exact exists_125 ho
  · exact exists_126 ho
  · exact exists_127 ho
  · exact exists_128 ho
  · exact exists_129 ho
  · exact exists_130 ho
  · exact exists_131 ho
  · exact exists_132 ho
  · exact exists_133 ho
  · exact exists_134 ho
  · exact exists_135 ho
  · exact exists_136 ho
  · exact exists_137 ho
  · exact exists_138 ho
  · exact exists_139 ho
  · exact exists_140 ho
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_141 ho
  · exact exists_142 ho
  · exact exists_143 ho
  · exact exists_144 ho
  · exact exists_145 ho
  · exact exists_146 ho
  · exact exists_147 ho
  · exact exists_148 ho
  · exact exists_149 ho
  · exact exists_150 ho
  · exact exists_151 ho
  · exact exists_152 ho
  · exact exists_153 ho
  · exact exists_154 ho
  · exact exists_155 ho
  · exact exists_156 ho
  · exact exists_157 ho
  · exact exists_158 ho
  · exact exists_159 ho
  · exact exists_160 ho
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_161 ho
  · exact exists_162 ho
  · exact exists_163 ho
  · exact exists_164 ho
  · exact exists_165 ho
  · exact exists_166 ho
  · exact exists_167 ho
  · exact exists_168 ho
  · exact exists_169 ho
  · exact exists_170 ho
  · exact exists_171 ho
  · exact exists_172 ho
  · exact exists_173 ho
  · exact exists_174 ho
  · exact exists_175 ho
  · exact exists_176 ho
  · exact exists_177 ho
  · exact exists_178 ho
  · exact exists_179 ho
  · exact exists_180 ho
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_181 ho
  · exact exists_182 ho
  · exact exists_183 ho
  · exact exists_184 ho
  · exact exists_185 ho
  · exact exists_186 ho
  · exact exists_187 ho
  · exact exists_188 ho
  · exact exists_189 ho
  · exact exists_190 ho
  · exact exists_191 ho
  · exact exists_192 ho
  · exact exists_193 ho
  · exact exists_194 ho
  · exact exists_195 ho
  · exact exists_196 ho
  · exact exists_197 ho
  · exact exists_198 ho
  · exact exists_199 ho
  · exact exists_200 ho
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_201 ho
  · exact exists_202 ho
  · exact exists_203 ho
  · exact exists_204 ho
  · exact exists_205 ho
  · exact exists_206 ho
  · exact exists_207 ho
  · exact exists_208 ho
  · exact exists_209 ho
  · exact exists_210 ho
  · exact exists_211 ho
  · exact exists_212 ho
  · exact exists_213 ho
  · exact exists_214 ho
  · exact exists_215 ho
  · exact exists_216 ho
  · exact exists_217 ho
  · exact exists_218 ho
  · exact exists_219 ho
  · exact exists_220 ho
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_221 ho
  · exact exists_222 ho
  · exact exists_223 ho
  · exact exists_224 ho
  · exact exists_225 ho
  · exact exists_226 ho
  · exact exists_227 ho
  · exact exists_228 ho
  · exact exists_229 ho
  · exact exists_230 ho
  · exact exists_231 ho
  · exact exists_232 ho
  · exact exists_233 ho
  · exact exists_234 ho
  · exact exists_235 ho
  · exact exists_236 ho
  · exact exists_237 ho
  · exact exists_238 ho
  · exact exists_239 ho
  · exact exists_240 ho
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_241 ho
  · exact exists_242 ho
  · exact exists_243 ho
  · exact exists_244 ho
  · exact exists_245 ho
  · exact exists_246 ho
  · exact exists_247 ho
  · exact exists_248 ho
  · exact exists_249 ho
  · exact exists_250 ho
  · exact exists_251 ho
  · exact exists_252 ho
  · exact exists_253 ho
  · exact exists_254 ho
  · exact exists_255 ho
  · exact exists_256 ho
  · exact exists_257 ho
  · exact exists_258 ho
  · exact exists_259 ho
  · exact exists_260 ho
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_261 ho
  · exact exists_262 ho
  · exact exists_263 ho
  · exact exists_264 ho
  · exact exists_265 ho
  · exact exists_266 ho
  · exact exists_267 ho
  · exact exists_268 ho
  · exact exists_269 ho
  · exact exists_270 ho
  · exact exists_271 ho
  · exact exists_272 ho
  · exact exists_273 ho
  · exact exists_274 ho
  · exact exists_275 ho
  · exact exists_276 ho
  · exact exists_277 ho
  · exact exists_278 ho
  · exact exists_279 ho
  · exact exists_280 ho
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_281 ho
  · exact exists_282 ho
  · exact exists_283 ho
  · exact exists_284 ho
  · exact exists_285 ho
  · exact exists_286 ho
  · exact exists_287 ho
  · exact exists_288 ho
  · exact exists_289 ho
  · exact exists_290 ho
  · exact exists_291 ho
  · exact exists_292 ho
  · exact exists_293 ho
  · exact exists_294 ho
  · exact exists_295 ho
  · exact exists_296 ho
  · exact exists_297 ho
  · exact exists_298 ho
  · exact exists_299 ho
  · exact exists_300 ho
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_301 ho
  · exact exists_302 ho
  · exact exists_303 ho
  · exact exists_304 ho
  · exact exists_305 ho
  · exact exists_306 ho
  · exact exists_307 ho
  · exact exists_308 ho
  · exact exists_309 ho
  · exact exists_310 ho
  · exact exists_311 ho
  · exact exists_312 ho
  · exact exists_313 ho
  · exact exists_314 ho
  · exact exists_315 ho
  · exact exists_316 ho
  · exact exists_317 ho
  · exact exists_318 ho
  · exact exists_319 ho
  · exact exists_320 ho
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_321 ho
  · exact exists_322 ho
  · exact exists_323 ho
  · exact exists_324 ho
  · exact exists_325 ho
  · exact exists_326 ho
  · exact exists_327 ho
  · exact exists_328 ho
  · exact exists_329 ho
  · exact exists_330 ho
  · exact exists_331 ho
  · exact exists_332 ho
  · exact exists_333 ho
  · exact exists_334 ho
  · exact exists_335 ho
  · exact exists_336 ho
  · exact exists_337 ho
  · exact exists_338 ho
  · exact exists_339 ho
  · exact exists_340 ho
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_341 ho
  · exact exists_342 ho
  · exact exists_343 ho
  · exact exists_344 ho
  · exact exists_345 ho
  · exact exists_346 ho
  · exact exists_347 ho
  · exact exists_348 ho
  · exact exists_349 ho
  · exact exists_350 ho
  · exact exists_351 ho
  · exact exists_352 ho
  · exact exists_353 ho
  · exact exists_354 ho
  · exact exists_355 ho
  · exact exists_356 ho
  · exact exists_357 ho
  · exact exists_358 ho
  · exact exists_359 ho
  · exact exists_360 ho
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_361 ho
  · exact exists_362 ho
  · exact exists_363 ho
  · exact exists_364 ho
  · exact exists_365 ho
  · exact exists_366 ho
  · exact exists_367 ho
  · exact exists_368 ho
  · exact exists_369 ho
  · exact exists_370 ho
  · exact exists_371 ho
  · exact exists_372 ho
  · exact exists_373 ho
  · exact exists_374 ho
  · exact exists_375 ho
  · exact exists_376 ho
  · exact exists_377 ho
  · exact exists_378 ho
  · exact exists_379 ho
  · exact exists_380 ho
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  interval_cases n
  · exact exists_381 ho
  · exact exists_382 ho
  · exact exists_383 ho
  · exact exists_384 ho
  · exact exists_385 ho
  · exact exists_386 ho
  · exact exists_387 ho
  · exact exists_388 ho
  · exact exists_389 ho
  · exact exists_390 ho
  · exact exists_391 ho
  · exact exists_392 ho
  · exact exists_393 ho
  · exact exists_394 ho
  · exact exists_395 ho
  · exact exists_396 ho
  · exact exists_397 ho
  · exact exists_398 ho
  · exact exists_399 ho
  · exact exists_400 ho

private theorem exists_of_range (n : ℕ) (hlo : 41 ≤ n) (hN : n ≤ 400) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q := by
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n hlo (Nat.lt_succ_iff.mp h61) ho
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) ho
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) ho
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) ho
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) ho
  rcases Nat.lt_or_ge n 161 with h161 | h161
  · exact exists_block_141_160 n h141 (Nat.lt_succ_iff.mp h161) ho
  rcases Nat.lt_or_ge n 181 with h181 | h181
  · exact exists_block_161_180 n h161 (Nat.lt_succ_iff.mp h181) ho
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact exists_block_181_200 n h181 (Nat.lt_succ_iff.mp h201) ho
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n h201 (Nat.lt_succ_iff.mp h221) ho
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241) ho
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261) ho
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281) ho
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact exists_block_281_300 n h281 (Nat.lt_succ_iff.mp h301) ho
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n h301 (Nat.lt_succ_iff.mp h321) ho
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) ho
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) ho
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) ho
  exact exists_block_381_400 n h381 hN ho

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 41 ≤ n → n ≤ 400 → ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 400 < n → n < 10 ^ 27 → ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n - q ∧ n - q ≤ 4 * 10 ^ 18 ∧ n - q < q

theorem H1_holds : H1 := by
  intro n ho hlo hhi
  exact exists_of_range n hlo hhi ho

theorem main : H1 → H2 → OMA.R_oeis_a340001_R2.H2 := by
  intro h1 h2 n ho hlo hhi
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n ho h hhi
  · exact h1 n ho hlo h

end OMA.R_oeis_a340001_R2_H2_R1
