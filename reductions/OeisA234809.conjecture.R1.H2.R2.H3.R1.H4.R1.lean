import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1
import Mathlib

/-
  Every odd n with 16000 < n ≤ 16400 satisfies the A234809 witness property.
  The leftover is every odd n > 16400.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1_H4_R1

private theorem exists_16001 (_ : Odd 16001) : ∃ d : ℕ, 2 * d < 16001 ∧ (16001 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16002 (ho : Odd 16002) : ∃ d : ℕ, 2 * d < 16002 ∧ (16002 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16003 (_ : Odd 16003) : ∃ d : ℕ, 2 * d < 16003 ∧ (16003 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16004 (ho : Odd 16004) : ∃ d : ℕ, 2 * d < 16004 ∧ (16004 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16005 (_ : Odd 16005) : ∃ d : ℕ, 2 * d < 16005 ∧ (16005 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16006 (ho : Odd 16006) : ∃ d : ℕ, 2 * d < 16006 ∧ (16006 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16007 (_ : Odd 16007) : ∃ d : ℕ, 2 * d < 16007 ∧ (16007 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16008 (ho : Odd 16008) : ∃ d : ℕ, 2 * d < 16008 ∧ (16008 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16009 (_ : Odd 16009) : ∃ d : ℕ, 2 * d < 16009 ∧ (16009 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16010 (ho : Odd 16010) : ∃ d : ℕ, 2 * d < 16010 ∧ (16010 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16011 (_ : Odd 16011) : ∃ d : ℕ, 2 * d < 16011 ∧ (16011 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16012 (ho : Odd 16012) : ∃ d : ℕ, 2 * d < 16012 ∧ (16012 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16013 (_ : Odd 16013) : ∃ d : ℕ, 2 * d < 16013 ∧ (16013 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16014 (ho : Odd 16014) : ∃ d : ℕ, 2 * d < 16014 ∧ (16014 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16015 (_ : Odd 16015) : ∃ d : ℕ, 2 * d < 16015 ∧ (16015 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16016 (ho : Odd 16016) : ∃ d : ℕ, 2 * d < 16016 ∧ (16016 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16017 (_ : Odd 16017) : ∃ d : ℕ, 2 * d < 16017 ∧ (16017 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16018 (ho : Odd 16018) : ∃ d : ℕ, 2 * d < 16018 ∧ (16018 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16019 (_ : Odd 16019) : ∃ d : ℕ, 2 * d < 16019 ∧ (16019 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16020 (ho : Odd 16020) : ∃ d : ℕ, 2 * d < 16020 ∧ (16020 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16021 (_ : Odd 16021) : ∃ d : ℕ, 2 * d < 16021 ∧ (16021 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16022 (ho : Odd 16022) : ∃ d : ℕ, 2 * d < 16022 ∧ (16022 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16023 (_ : Odd 16023) : ∃ d : ℕ, 2 * d < 16023 ∧ (16023 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨200, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16024 (ho : Odd 16024) : ∃ d : ℕ, 2 * d < 16024 ∧ (16024 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16025 (_ : Odd 16025) : ∃ d : ℕ, 2 * d < 16025 ∧ (16025 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16026 (ho : Odd 16026) : ∃ d : ℕ, 2 * d < 16026 ∧ (16026 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16027 (_ : Odd 16027) : ∃ d : ℕ, 2 * d < 16027 ∧ (16027 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16028 (ho : Odd 16028) : ∃ d : ℕ, 2 * d < 16028 ∧ (16028 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16029 (_ : Odd 16029) : ∃ d : ℕ, 2 * d < 16029 ∧ (16029 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16030 (ho : Odd 16030) : ∃ d : ℕ, 2 * d < 16030 ∧ (16030 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16031 (_ : Odd 16031) : ∃ d : ℕ, 2 * d < 16031 ∧ (16031 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16032 (ho : Odd 16032) : ∃ d : ℕ, 2 * d < 16032 ∧ (16032 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16033 (_ : Odd 16033) : ∃ d : ℕ, 2 * d < 16033 ∧ (16033 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16034 (ho : Odd 16034) : ∃ d : ℕ, 2 * d < 16034 ∧ (16034 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16035 (_ : Odd 16035) : ∃ d : ℕ, 2 * d < 16035 ∧ (16035 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16036 (ho : Odd 16036) : ∃ d : ℕ, 2 * d < 16036 ∧ (16036 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16037 (_ : Odd 16037) : ∃ d : ℕ, 2 * d < 16037 ∧ (16037 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16038 (ho : Odd 16038) : ∃ d : ℕ, 2 * d < 16038 ∧ (16038 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16039 (_ : Odd 16039) : ∃ d : ℕ, 2 * d < 16039 ∧ (16039 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16040 (ho : Odd 16040) : ∃ d : ℕ, 2 * d < 16040 ∧ (16040 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16041 (_ : Odd 16041) : ∃ d : ℕ, 2 * d < 16041 ∧ (16041 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16042 (ho : Odd 16042) : ∃ d : ℕ, 2 * d < 16042 ∧ (16042 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16043 (_ : Odd 16043) : ∃ d : ℕ, 2 * d < 16043 ∧ (16043 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨270, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16044 (ho : Odd 16044) : ∃ d : ℕ, 2 * d < 16044 ∧ (16044 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16045 (_ : Odd 16045) : ∃ d : ℕ, 2 * d < 16045 ∧ (16045 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16046 (ho : Odd 16046) : ∃ d : ℕ, 2 * d < 16046 ∧ (16046 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16047 (_ : Odd 16047) : ∃ d : ℕ, 2 * d < 16047 ∧ (16047 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16048 (ho : Odd 16048) : ∃ d : ℕ, 2 * d < 16048 ∧ (16048 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16049 (_ : Odd 16049) : ∃ d : ℕ, 2 * d < 16049 ∧ (16049 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16050 (ho : Odd 16050) : ∃ d : ℕ, 2 * d < 16050 ∧ (16050 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16051 (_ : Odd 16051) : ∃ d : ℕ, 2 * d < 16051 ∧ (16051 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16052 (ho : Odd 16052) : ∃ d : ℕ, 2 * d < 16052 ∧ (16052 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16053 (_ : Odd 16053) : ∃ d : ℕ, 2 * d < 16053 ∧ (16053 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16054 (ho : Odd 16054) : ∃ d : ℕ, 2 * d < 16054 ∧ (16054 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16055 (_ : Odd 16055) : ∃ d : ℕ, 2 * d < 16055 ∧ (16055 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16056 (ho : Odd 16056) : ∃ d : ℕ, 2 * d < 16056 ∧ (16056 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16057 (_ : Odd 16057) : ∃ d : ℕ, 2 * d < 16057 ∧ (16057 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16058 (ho : Odd 16058) : ∃ d : ℕ, 2 * d < 16058 ∧ (16058 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16059 (_ : Odd 16059) : ∃ d : ℕ, 2 * d < 16059 ∧ (16059 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16060 (ho : Odd 16060) : ∃ d : ℕ, 2 * d < 16060 ∧ (16060 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16061 (_ : Odd 16061) : ∃ d : ℕ, 2 * d < 16061 ∧ (16061 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16062 (ho : Odd 16062) : ∃ d : ℕ, 2 * d < 16062 ∧ (16062 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16063 (_ : Odd 16063) : ∃ d : ℕ, 2 * d < 16063 ∧ (16063 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16064 (ho : Odd 16064) : ∃ d : ℕ, 2 * d < 16064 ∧ (16064 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16065 (_ : Odd 16065) : ∃ d : ℕ, 2 * d < 16065 ∧ (16065 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16066 (ho : Odd 16066) : ∃ d : ℕ, 2 * d < 16066 ∧ (16066 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16067 (_ : Odd 16067) : ∃ d : ℕ, 2 * d < 16067 ∧ (16067 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16068 (ho : Odd 16068) : ∃ d : ℕ, 2 * d < 16068 ∧ (16068 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16069 (_ : Odd 16069) : ∃ d : ℕ, 2 * d < 16069 ∧ (16069 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16070 (ho : Odd 16070) : ∃ d : ℕ, 2 * d < 16070 ∧ (16070 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16071 (_ : Odd 16071) : ∃ d : ℕ, 2 * d < 16071 ∧ (16071 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16072 (ho : Odd 16072) : ∃ d : ℕ, 2 * d < 16072 ∧ (16072 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16073 (_ : Odd 16073) : ∃ d : ℕ, 2 * d < 16073 ∧ (16073 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16074 (ho : Odd 16074) : ∃ d : ℕ, 2 * d < 16074 ∧ (16074 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16075 (_ : Odd 16075) : ∃ d : ℕ, 2 * d < 16075 ∧ (16075 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16076 (ho : Odd 16076) : ∃ d : ℕ, 2 * d < 16076 ∧ (16076 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16077 (_ : Odd 16077) : ∃ d : ℕ, 2 * d < 16077 ∧ (16077 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16078 (ho : Odd 16078) : ∃ d : ℕ, 2 * d < 16078 ∧ (16078 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16079 (_ : Odd 16079) : ∃ d : ℕ, 2 * d < 16079 ∧ (16079 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16080 (ho : Odd 16080) : ∃ d : ℕ, 2 * d < 16080 ∧ (16080 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16081 (_ : Odd 16081) : ∃ d : ℕ, 2 * d < 16081 ∧ (16081 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16082 (ho : Odd 16082) : ∃ d : ℕ, 2 * d < 16082 ∧ (16082 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16083 (_ : Odd 16083) : ∃ d : ℕ, 2 * d < 16083 ∧ (16083 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16084 (ho : Odd 16084) : ∃ d : ℕ, 2 * d < 16084 ∧ (16084 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16085 (_ : Odd 16085) : ∃ d : ℕ, 2 * d < 16085 ∧ (16085 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16086 (ho : Odd 16086) : ∃ d : ℕ, 2 * d < 16086 ∧ (16086 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16087 (_ : Odd 16087) : ∃ d : ℕ, 2 * d < 16087 ∧ (16087 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16088 (ho : Odd 16088) : ∃ d : ℕ, 2 * d < 16088 ∧ (16088 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16089 (_ : Odd 16089) : ∃ d : ℕ, 2 * d < 16089 ∧ (16089 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16090 (ho : Odd 16090) : ∃ d : ℕ, 2 * d < 16090 ∧ (16090 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16091 (_ : Odd 16091) : ∃ d : ℕ, 2 * d < 16091 ∧ (16091 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16092 (ho : Odd 16092) : ∃ d : ℕ, 2 * d < 16092 ∧ (16092 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16093 (_ : Odd 16093) : ∃ d : ℕ, 2 * d < 16093 ∧ (16093 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16094 (ho : Odd 16094) : ∃ d : ℕ, 2 * d < 16094 ∧ (16094 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16095 (_ : Odd 16095) : ∃ d : ℕ, 2 * d < 16095 ∧ (16095 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16096 (ho : Odd 16096) : ∃ d : ℕ, 2 * d < 16096 ∧ (16096 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16097 (_ : Odd 16097) : ∃ d : ℕ, 2 * d < 16097 ∧ (16097 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16098 (ho : Odd 16098) : ∃ d : ℕ, 2 * d < 16098 ∧ (16098 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16099 (_ : Odd 16099) : ∃ d : ℕ, 2 * d < 16099 ∧ (16099 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16100 (ho : Odd 16100) : ∃ d : ℕ, 2 * d < 16100 ∧ (16100 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16101 (_ : Odd 16101) : ∃ d : ℕ, 2 * d < 16101 ∧ (16101 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16102 (ho : Odd 16102) : ∃ d : ℕ, 2 * d < 16102 ∧ (16102 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16103 (_ : Odd 16103) : ∃ d : ℕ, 2 * d < 16103 ∧ (16103 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16104 (ho : Odd 16104) : ∃ d : ℕ, 2 * d < 16104 ∧ (16104 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16105 (_ : Odd 16105) : ∃ d : ℕ, 2 * d < 16105 ∧ (16105 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16106 (ho : Odd 16106) : ∃ d : ℕ, 2 * d < 16106 ∧ (16106 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16107 (_ : Odd 16107) : ∃ d : ℕ, 2 * d < 16107 ∧ (16107 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16108 (ho : Odd 16108) : ∃ d : ℕ, 2 * d < 16108 ∧ (16108 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16109 (_ : Odd 16109) : ∃ d : ℕ, 2 * d < 16109 ∧ (16109 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16110 (ho : Odd 16110) : ∃ d : ℕ, 2 * d < 16110 ∧ (16110 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16111 (_ : Odd 16111) : ∃ d : ℕ, 2 * d < 16111 ∧ (16111 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16112 (ho : Odd 16112) : ∃ d : ℕ, 2 * d < 16112 ∧ (16112 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16113 (_ : Odd 16113) : ∃ d : ℕ, 2 * d < 16113 ∧ (16113 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16114 (ho : Odd 16114) : ∃ d : ℕ, 2 * d < 16114 ∧ (16114 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16115 (_ : Odd 16115) : ∃ d : ℕ, 2 * d < 16115 ∧ (16115 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16116 (ho : Odd 16116) : ∃ d : ℕ, 2 * d < 16116 ∧ (16116 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16117 (_ : Odd 16117) : ∃ d : ℕ, 2 * d < 16117 ∧ (16117 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16118 (ho : Odd 16118) : ∃ d : ℕ, 2 * d < 16118 ∧ (16118 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16119 (_ : Odd 16119) : ∃ d : ℕ, 2 * d < 16119 ∧ (16119 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16120 (ho : Odd 16120) : ∃ d : ℕ, 2 * d < 16120 ∧ (16120 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16121 (_ : Odd 16121) : ∃ d : ℕ, 2 * d < 16121 ∧ (16121 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16122 (ho : Odd 16122) : ∃ d : ℕ, 2 * d < 16122 ∧ (16122 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16123 (_ : Odd 16123) : ∃ d : ℕ, 2 * d < 16123 ∧ (16123 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16124 (ho : Odd 16124) : ∃ d : ℕ, 2 * d < 16124 ∧ (16124 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16125 (_ : Odd 16125) : ∃ d : ℕ, 2 * d < 16125 ∧ (16125 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16126 (ho : Odd 16126) : ∃ d : ℕ, 2 * d < 16126 ∧ (16126 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16127 (_ : Odd 16127) : ∃ d : ℕ, 2 * d < 16127 ∧ (16127 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16128 (ho : Odd 16128) : ∃ d : ℕ, 2 * d < 16128 ∧ (16128 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16129 (_ : Odd 16129) : ∃ d : ℕ, 2 * d < 16129 ∧ (16129 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16130 (ho : Odd 16130) : ∃ d : ℕ, 2 * d < 16130 ∧ (16130 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16131 (_ : Odd 16131) : ∃ d : ℕ, 2 * d < 16131 ∧ (16131 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16132 (ho : Odd 16132) : ∃ d : ℕ, 2 * d < 16132 ∧ (16132 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16133 (_ : Odd 16133) : ∃ d : ℕ, 2 * d < 16133 ∧ (16133 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16134 (ho : Odd 16134) : ∃ d : ℕ, 2 * d < 16134 ∧ (16134 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16135 (_ : Odd 16135) : ∃ d : ℕ, 2 * d < 16135 ∧ (16135 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16136 (ho : Odd 16136) : ∃ d : ℕ, 2 * d < 16136 ∧ (16136 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16137 (_ : Odd 16137) : ∃ d : ℕ, 2 * d < 16137 ∧ (16137 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16138 (ho : Odd 16138) : ∃ d : ℕ, 2 * d < 16138 ∧ (16138 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16139 (_ : Odd 16139) : ∃ d : ℕ, 2 * d < 16139 ∧ (16139 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16140 (ho : Odd 16140) : ∃ d : ℕ, 2 * d < 16140 ∧ (16140 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16141 (_ : Odd 16141) : ∃ d : ℕ, 2 * d < 16141 ∧ (16141 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16142 (ho : Odd 16142) : ∃ d : ℕ, 2 * d < 16142 ∧ (16142 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16143 (_ : Odd 16143) : ∃ d : ℕ, 2 * d < 16143 ∧ (16143 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16144 (ho : Odd 16144) : ∃ d : ℕ, 2 * d < 16144 ∧ (16144 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16145 (_ : Odd 16145) : ∃ d : ℕ, 2 * d < 16145 ∧ (16145 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16146 (ho : Odd 16146) : ∃ d : ℕ, 2 * d < 16146 ∧ (16146 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16147 (_ : Odd 16147) : ∃ d : ℕ, 2 * d < 16147 ∧ (16147 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16148 (ho : Odd 16148) : ∃ d : ℕ, 2 * d < 16148 ∧ (16148 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16149 (_ : Odd 16149) : ∃ d : ℕ, 2 * d < 16149 ∧ (16149 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16150 (ho : Odd 16150) : ∃ d : ℕ, 2 * d < 16150 ∧ (16150 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16151 (_ : Odd 16151) : ∃ d : ℕ, 2 * d < 16151 ∧ (16151 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16152 (ho : Odd 16152) : ∃ d : ℕ, 2 * d < 16152 ∧ (16152 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16153 (_ : Odd 16153) : ∃ d : ℕ, 2 * d < 16153 ∧ (16153 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16154 (ho : Odd 16154) : ∃ d : ℕ, 2 * d < 16154 ∧ (16154 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16155 (_ : Odd 16155) : ∃ d : ℕ, 2 * d < 16155 ∧ (16155 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16156 (ho : Odd 16156) : ∃ d : ℕ, 2 * d < 16156 ∧ (16156 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16157 (_ : Odd 16157) : ∃ d : ℕ, 2 * d < 16157 ∧ (16157 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16158 (ho : Odd 16158) : ∃ d : ℕ, 2 * d < 16158 ∧ (16158 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16159 (_ : Odd 16159) : ∃ d : ℕ, 2 * d < 16159 ∧ (16159 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16160 (ho : Odd 16160) : ∃ d : ℕ, 2 * d < 16160 ∧ (16160 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16161 (_ : Odd 16161) : ∃ d : ℕ, 2 * d < 16161 ∧ (16161 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16162 (ho : Odd 16162) : ∃ d : ℕ, 2 * d < 16162 ∧ (16162 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16163 (_ : Odd 16163) : ∃ d : ℕ, 2 * d < 16163 ∧ (16163 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16164 (ho : Odd 16164) : ∃ d : ℕ, 2 * d < 16164 ∧ (16164 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16165 (_ : Odd 16165) : ∃ d : ℕ, 2 * d < 16165 ∧ (16165 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16166 (ho : Odd 16166) : ∃ d : ℕ, 2 * d < 16166 ∧ (16166 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16167 (_ : Odd 16167) : ∃ d : ℕ, 2 * d < 16167 ∧ (16167 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16168 (ho : Odd 16168) : ∃ d : ℕ, 2 * d < 16168 ∧ (16168 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16169 (_ : Odd 16169) : ∃ d : ℕ, 2 * d < 16169 ∧ (16169 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16170 (ho : Odd 16170) : ∃ d : ℕ, 2 * d < 16170 ∧ (16170 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16171 (_ : Odd 16171) : ∃ d : ℕ, 2 * d < 16171 ∧ (16171 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16172 (ho : Odd 16172) : ∃ d : ℕ, 2 * d < 16172 ∧ (16172 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16173 (_ : Odd 16173) : ∃ d : ℕ, 2 * d < 16173 ∧ (16173 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16174 (ho : Odd 16174) : ∃ d : ℕ, 2 * d < 16174 ∧ (16174 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16175 (_ : Odd 16175) : ∃ d : ℕ, 2 * d < 16175 ∧ (16175 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16176 (ho : Odd 16176) : ∃ d : ℕ, 2 * d < 16176 ∧ (16176 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16177 (_ : Odd 16177) : ∃ d : ℕ, 2 * d < 16177 ∧ (16177 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16178 (ho : Odd 16178) : ∃ d : ℕ, 2 * d < 16178 ∧ (16178 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16179 (_ : Odd 16179) : ∃ d : ℕ, 2 * d < 16179 ∧ (16179 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16180 (ho : Odd 16180) : ∃ d : ℕ, 2 * d < 16180 ∧ (16180 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16181 (_ : Odd 16181) : ∃ d : ℕ, 2 * d < 16181 ∧ (16181 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16182 (ho : Odd 16182) : ∃ d : ℕ, 2 * d < 16182 ∧ (16182 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16183 (_ : Odd 16183) : ∃ d : ℕ, 2 * d < 16183 ∧ (16183 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16184 (ho : Odd 16184) : ∃ d : ℕ, 2 * d < 16184 ∧ (16184 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16185 (_ : Odd 16185) : ∃ d : ℕ, 2 * d < 16185 ∧ (16185 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16186 (ho : Odd 16186) : ∃ d : ℕ, 2 * d < 16186 ∧ (16186 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16187 (_ : Odd 16187) : ∃ d : ℕ, 2 * d < 16187 ∧ (16187 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16188 (ho : Odd 16188) : ∃ d : ℕ, 2 * d < 16188 ∧ (16188 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16189 (_ : Odd 16189) : ∃ d : ℕ, 2 * d < 16189 ∧ (16189 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16190 (ho : Odd 16190) : ∃ d : ℕ, 2 * d < 16190 ∧ (16190 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16191 (_ : Odd 16191) : ∃ d : ℕ, 2 * d < 16191 ∧ (16191 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16192 (ho : Odd 16192) : ∃ d : ℕ, 2 * d < 16192 ∧ (16192 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16193 (_ : Odd 16193) : ∃ d : ℕ, 2 * d < 16193 ∧ (16193 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16194 (ho : Odd 16194) : ∃ d : ℕ, 2 * d < 16194 ∧ (16194 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16195 (_ : Odd 16195) : ∃ d : ℕ, 2 * d < 16195 ∧ (16195 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16196 (ho : Odd 16196) : ∃ d : ℕ, 2 * d < 16196 ∧ (16196 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16197 (_ : Odd 16197) : ∃ d : ℕ, 2 * d < 16197 ∧ (16197 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16198 (ho : Odd 16198) : ∃ d : ℕ, 2 * d < 16198 ∧ (16198 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16199 (_ : Odd 16199) : ∃ d : ℕ, 2 * d < 16199 ∧ (16199 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16200 (ho : Odd 16200) : ∃ d : ℕ, 2 * d < 16200 ∧ (16200 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16201 (_ : Odd 16201) : ∃ d : ℕ, 2 * d < 16201 ∧ (16201 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16202 (ho : Odd 16202) : ∃ d : ℕ, 2 * d < 16202 ∧ (16202 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16203 (_ : Odd 16203) : ∃ d : ℕ, 2 * d < 16203 ∧ (16203 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16204 (ho : Odd 16204) : ∃ d : ℕ, 2 * d < 16204 ∧ (16204 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16205 (_ : Odd 16205) : ∃ d : ℕ, 2 * d < 16205 ∧ (16205 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16206 (ho : Odd 16206) : ∃ d : ℕ, 2 * d < 16206 ∧ (16206 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16207 (_ : Odd 16207) : ∃ d : ℕ, 2 * d < 16207 ∧ (16207 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16208 (ho : Odd 16208) : ∃ d : ℕ, 2 * d < 16208 ∧ (16208 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16209 (_ : Odd 16209) : ∃ d : ℕ, 2 * d < 16209 ∧ (16209 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16210 (ho : Odd 16210) : ∃ d : ℕ, 2 * d < 16210 ∧ (16210 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16211 (_ : Odd 16211) : ∃ d : ℕ, 2 * d < 16211 ∧ (16211 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16212 (ho : Odd 16212) : ∃ d : ℕ, 2 * d < 16212 ∧ (16212 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16213 (_ : Odd 16213) : ∃ d : ℕ, 2 * d < 16213 ∧ (16213 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16214 (ho : Odd 16214) : ∃ d : ℕ, 2 * d < 16214 ∧ (16214 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16215 (_ : Odd 16215) : ∃ d : ℕ, 2 * d < 16215 ∧ (16215 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16216 (ho : Odd 16216) : ∃ d : ℕ, 2 * d < 16216 ∧ (16216 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16217 (_ : Odd 16217) : ∃ d : ℕ, 2 * d < 16217 ∧ (16217 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16218 (ho : Odd 16218) : ∃ d : ℕ, 2 * d < 16218 ∧ (16218 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16219 (_ : Odd 16219) : ∃ d : ℕ, 2 * d < 16219 ∧ (16219 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16220 (ho : Odd 16220) : ∃ d : ℕ, 2 * d < 16220 ∧ (16220 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16221 (_ : Odd 16221) : ∃ d : ℕ, 2 * d < 16221 ∧ (16221 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨158, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16222 (ho : Odd 16222) : ∃ d : ℕ, 2 * d < 16222 ∧ (16222 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16223 (_ : Odd 16223) : ∃ d : ℕ, 2 * d < 16223 ∧ (16223 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16224 (ho : Odd 16224) : ∃ d : ℕ, 2 * d < 16224 ∧ (16224 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16225 (_ : Odd 16225) : ∃ d : ℕ, 2 * d < 16225 ∧ (16225 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16226 (ho : Odd 16226) : ∃ d : ℕ, 2 * d < 16226 ∧ (16226 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16227 (_ : Odd 16227) : ∃ d : ℕ, 2 * d < 16227 ∧ (16227 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16228 (ho : Odd 16228) : ∃ d : ℕ, 2 * d < 16228 ∧ (16228 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16229 (_ : Odd 16229) : ∃ d : ℕ, 2 * d < 16229 ∧ (16229 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16230 (ho : Odd 16230) : ∃ d : ℕ, 2 * d < 16230 ∧ (16230 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16231 (_ : Odd 16231) : ∃ d : ℕ, 2 * d < 16231 ∧ (16231 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16232 (ho : Odd 16232) : ∃ d : ℕ, 2 * d < 16232 ∧ (16232 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16233 (_ : Odd 16233) : ∃ d : ℕ, 2 * d < 16233 ∧ (16233 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16234 (ho : Odd 16234) : ∃ d : ℕ, 2 * d < 16234 ∧ (16234 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16235 (_ : Odd 16235) : ∃ d : ℕ, 2 * d < 16235 ∧ (16235 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16236 (ho : Odd 16236) : ∃ d : ℕ, 2 * d < 16236 ∧ (16236 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16237 (_ : Odd 16237) : ∃ d : ℕ, 2 * d < 16237 ∧ (16237 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16238 (ho : Odd 16238) : ∃ d : ℕ, 2 * d < 16238 ∧ (16238 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16239 (_ : Odd 16239) : ∃ d : ℕ, 2 * d < 16239 ∧ (16239 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16240 (ho : Odd 16240) : ∃ d : ℕ, 2 * d < 16240 ∧ (16240 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16241 (_ : Odd 16241) : ∃ d : ℕ, 2 * d < 16241 ∧ (16241 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16242 (ho : Odd 16242) : ∃ d : ℕ, 2 * d < 16242 ∧ (16242 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16243 (_ : Odd 16243) : ∃ d : ℕ, 2 * d < 16243 ∧ (16243 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16244 (ho : Odd 16244) : ∃ d : ℕ, 2 * d < 16244 ∧ (16244 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16245 (_ : Odd 16245) : ∃ d : ℕ, 2 * d < 16245 ∧ (16245 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16246 (ho : Odd 16246) : ∃ d : ℕ, 2 * d < 16246 ∧ (16246 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16247 (_ : Odd 16247) : ∃ d : ℕ, 2 * d < 16247 ∧ (16247 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16248 (ho : Odd 16248) : ∃ d : ℕ, 2 * d < 16248 ∧ (16248 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16249 (_ : Odd 16249) : ∃ d : ℕ, 2 * d < 16249 ∧ (16249 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16250 (ho : Odd 16250) : ∃ d : ℕ, 2 * d < 16250 ∧ (16250 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16251 (_ : Odd 16251) : ∃ d : ℕ, 2 * d < 16251 ∧ (16251 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16252 (ho : Odd 16252) : ∃ d : ℕ, 2 * d < 16252 ∧ (16252 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16253 (_ : Odd 16253) : ∃ d : ℕ, 2 * d < 16253 ∧ (16253 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16254 (ho : Odd 16254) : ∃ d : ℕ, 2 * d < 16254 ∧ (16254 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16255 (_ : Odd 16255) : ∃ d : ℕ, 2 * d < 16255 ∧ (16255 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16256 (ho : Odd 16256) : ∃ d : ℕ, 2 * d < 16256 ∧ (16256 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16257 (_ : Odd 16257) : ∃ d : ℕ, 2 * d < 16257 ∧ (16257 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16258 (ho : Odd 16258) : ∃ d : ℕ, 2 * d < 16258 ∧ (16258 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16259 (_ : Odd 16259) : ∃ d : ℕ, 2 * d < 16259 ∧ (16259 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16260 (ho : Odd 16260) : ∃ d : ℕ, 2 * d < 16260 ∧ (16260 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16261 (_ : Odd 16261) : ∃ d : ℕ, 2 * d < 16261 ∧ (16261 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16262 (ho : Odd 16262) : ∃ d : ℕ, 2 * d < 16262 ∧ (16262 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16263 (_ : Odd 16263) : ∃ d : ℕ, 2 * d < 16263 ∧ (16263 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16264 (ho : Odd 16264) : ∃ d : ℕ, 2 * d < 16264 ∧ (16264 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16265 (_ : Odd 16265) : ∃ d : ℕ, 2 * d < 16265 ∧ (16265 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16266 (ho : Odd 16266) : ∃ d : ℕ, 2 * d < 16266 ∧ (16266 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16267 (_ : Odd 16267) : ∃ d : ℕ, 2 * d < 16267 ∧ (16267 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16268 (ho : Odd 16268) : ∃ d : ℕ, 2 * d < 16268 ∧ (16268 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16269 (_ : Odd 16269) : ∃ d : ℕ, 2 * d < 16269 ∧ (16269 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16270 (ho : Odd 16270) : ∃ d : ℕ, 2 * d < 16270 ∧ (16270 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16271 (_ : Odd 16271) : ∃ d : ℕ, 2 * d < 16271 ∧ (16271 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16272 (ho : Odd 16272) : ∃ d : ℕ, 2 * d < 16272 ∧ (16272 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16273 (_ : Odd 16273) : ∃ d : ℕ, 2 * d < 16273 ∧ (16273 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16274 (ho : Odd 16274) : ∃ d : ℕ, 2 * d < 16274 ∧ (16274 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16275 (_ : Odd 16275) : ∃ d : ℕ, 2 * d < 16275 ∧ (16275 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16276 (ho : Odd 16276) : ∃ d : ℕ, 2 * d < 16276 ∧ (16276 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16277 (_ : Odd 16277) : ∃ d : ℕ, 2 * d < 16277 ∧ (16277 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16278 (ho : Odd 16278) : ∃ d : ℕ, 2 * d < 16278 ∧ (16278 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16279 (_ : Odd 16279) : ∃ d : ℕ, 2 * d < 16279 ∧ (16279 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16280 (ho : Odd 16280) : ∃ d : ℕ, 2 * d < 16280 ∧ (16280 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16281 (_ : Odd 16281) : ∃ d : ℕ, 2 * d < 16281 ∧ (16281 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16282 (ho : Odd 16282) : ∃ d : ℕ, 2 * d < 16282 ∧ (16282 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16283 (_ : Odd 16283) : ∃ d : ℕ, 2 * d < 16283 ∧ (16283 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16284 (ho : Odd 16284) : ∃ d : ℕ, 2 * d < 16284 ∧ (16284 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16285 (_ : Odd 16285) : ∃ d : ℕ, 2 * d < 16285 ∧ (16285 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16286 (ho : Odd 16286) : ∃ d : ℕ, 2 * d < 16286 ∧ (16286 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16287 (_ : Odd 16287) : ∃ d : ℕ, 2 * d < 16287 ∧ (16287 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16288 (ho : Odd 16288) : ∃ d : ℕ, 2 * d < 16288 ∧ (16288 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16289 (_ : Odd 16289) : ∃ d : ℕ, 2 * d < 16289 ∧ (16289 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨198, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16290 (ho : Odd 16290) : ∃ d : ℕ, 2 * d < 16290 ∧ (16290 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16291 (_ : Odd 16291) : ∃ d : ℕ, 2 * d < 16291 ∧ (16291 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16292 (ho : Odd 16292) : ∃ d : ℕ, 2 * d < 16292 ∧ (16292 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16293 (_ : Odd 16293) : ∃ d : ℕ, 2 * d < 16293 ∧ (16293 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16294 (ho : Odd 16294) : ∃ d : ℕ, 2 * d < 16294 ∧ (16294 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16295 (_ : Odd 16295) : ∃ d : ℕ, 2 * d < 16295 ∧ (16295 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16296 (ho : Odd 16296) : ∃ d : ℕ, 2 * d < 16296 ∧ (16296 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16297 (_ : Odd 16297) : ∃ d : ℕ, 2 * d < 16297 ∧ (16297 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16298 (ho : Odd 16298) : ∃ d : ℕ, 2 * d < 16298 ∧ (16298 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16299 (_ : Odd 16299) : ∃ d : ℕ, 2 * d < 16299 ∧ (16299 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16300 (ho : Odd 16300) : ∃ d : ℕ, 2 * d < 16300 ∧ (16300 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16301 (_ : Odd 16301) : ∃ d : ℕ, 2 * d < 16301 ∧ (16301 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16302 (ho : Odd 16302) : ∃ d : ℕ, 2 * d < 16302 ∧ (16302 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16303 (_ : Odd 16303) : ∃ d : ℕ, 2 * d < 16303 ∧ (16303 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16304 (ho : Odd 16304) : ∃ d : ℕ, 2 * d < 16304 ∧ (16304 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16305 (_ : Odd 16305) : ∃ d : ℕ, 2 * d < 16305 ∧ (16305 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16306 (ho : Odd 16306) : ∃ d : ℕ, 2 * d < 16306 ∧ (16306 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16307 (_ : Odd 16307) : ∃ d : ℕ, 2 * d < 16307 ∧ (16307 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16308 (ho : Odd 16308) : ∃ d : ℕ, 2 * d < 16308 ∧ (16308 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16309 (_ : Odd 16309) : ∃ d : ℕ, 2 * d < 16309 ∧ (16309 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16310 (ho : Odd 16310) : ∃ d : ℕ, 2 * d < 16310 ∧ (16310 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16311 (_ : Odd 16311) : ∃ d : ℕ, 2 * d < 16311 ∧ (16311 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16312 (ho : Odd 16312) : ∃ d : ℕ, 2 * d < 16312 ∧ (16312 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16313 (_ : Odd 16313) : ∃ d : ℕ, 2 * d < 16313 ∧ (16313 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16314 (ho : Odd 16314) : ∃ d : ℕ, 2 * d < 16314 ∧ (16314 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16315 (_ : Odd 16315) : ∃ d : ℕ, 2 * d < 16315 ∧ (16315 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16316 (ho : Odd 16316) : ∃ d : ℕ, 2 * d < 16316 ∧ (16316 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16317 (_ : Odd 16317) : ∃ d : ℕ, 2 * d < 16317 ∧ (16317 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16318 (ho : Odd 16318) : ∃ d : ℕ, 2 * d < 16318 ∧ (16318 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16319 (_ : Odd 16319) : ∃ d : ℕ, 2 * d < 16319 ∧ (16319 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16320 (ho : Odd 16320) : ∃ d : ℕ, 2 * d < 16320 ∧ (16320 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16321 (_ : Odd 16321) : ∃ d : ℕ, 2 * d < 16321 ∧ (16321 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16322 (ho : Odd 16322) : ∃ d : ℕ, 2 * d < 16322 ∧ (16322 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16323 (_ : Odd 16323) : ∃ d : ℕ, 2 * d < 16323 ∧ (16323 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16324 (ho : Odd 16324) : ∃ d : ℕ, 2 * d < 16324 ∧ (16324 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16325 (_ : Odd 16325) : ∃ d : ℕ, 2 * d < 16325 ∧ (16325 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16326 (ho : Odd 16326) : ∃ d : ℕ, 2 * d < 16326 ∧ (16326 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16327 (_ : Odd 16327) : ∃ d : ℕ, 2 * d < 16327 ∧ (16327 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16328 (ho : Odd 16328) : ∃ d : ℕ, 2 * d < 16328 ∧ (16328 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16329 (_ : Odd 16329) : ∃ d : ℕ, 2 * d < 16329 ∧ (16329 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16330 (ho : Odd 16330) : ∃ d : ℕ, 2 * d < 16330 ∧ (16330 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16331 (_ : Odd 16331) : ∃ d : ℕ, 2 * d < 16331 ∧ (16331 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16332 (ho : Odd 16332) : ∃ d : ℕ, 2 * d < 16332 ∧ (16332 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16333 (_ : Odd 16333) : ∃ d : ℕ, 2 * d < 16333 ∧ (16333 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16334 (ho : Odd 16334) : ∃ d : ℕ, 2 * d < 16334 ∧ (16334 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16335 (_ : Odd 16335) : ∃ d : ℕ, 2 * d < 16335 ∧ (16335 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16336 (ho : Odd 16336) : ∃ d : ℕ, 2 * d < 16336 ∧ (16336 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16337 (_ : Odd 16337) : ∃ d : ℕ, 2 * d < 16337 ∧ (16337 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16338 (ho : Odd 16338) : ∃ d : ℕ, 2 * d < 16338 ∧ (16338 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16339 (_ : Odd 16339) : ∃ d : ℕ, 2 * d < 16339 ∧ (16339 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16340 (ho : Odd 16340) : ∃ d : ℕ, 2 * d < 16340 ∧ (16340 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16341 (_ : Odd 16341) : ∃ d : ℕ, 2 * d < 16341 ∧ (16341 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16342 (ho : Odd 16342) : ∃ d : ℕ, 2 * d < 16342 ∧ (16342 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16343 (_ : Odd 16343) : ∃ d : ℕ, 2 * d < 16343 ∧ (16343 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16344 (ho : Odd 16344) : ∃ d : ℕ, 2 * d < 16344 ∧ (16344 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16345 (_ : Odd 16345) : ∃ d : ℕ, 2 * d < 16345 ∧ (16345 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16346 (ho : Odd 16346) : ∃ d : ℕ, 2 * d < 16346 ∧ (16346 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16347 (_ : Odd 16347) : ∃ d : ℕ, 2 * d < 16347 ∧ (16347 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16348 (ho : Odd 16348) : ∃ d : ℕ, 2 * d < 16348 ∧ (16348 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16349 (_ : Odd 16349) : ∃ d : ℕ, 2 * d < 16349 ∧ (16349 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16350 (ho : Odd 16350) : ∃ d : ℕ, 2 * d < 16350 ∧ (16350 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16351 (_ : Odd 16351) : ∃ d : ℕ, 2 * d < 16351 ∧ (16351 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16352 (ho : Odd 16352) : ∃ d : ℕ, 2 * d < 16352 ∧ (16352 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16353 (_ : Odd 16353) : ∃ d : ℕ, 2 * d < 16353 ∧ (16353 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16354 (ho : Odd 16354) : ∃ d : ℕ, 2 * d < 16354 ∧ (16354 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16355 (_ : Odd 16355) : ∃ d : ℕ, 2 * d < 16355 ∧ (16355 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16356 (ho : Odd 16356) : ∃ d : ℕ, 2 * d < 16356 ∧ (16356 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16357 (_ : Odd 16357) : ∃ d : ℕ, 2 * d < 16357 ∧ (16357 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16358 (ho : Odd 16358) : ∃ d : ℕ, 2 * d < 16358 ∧ (16358 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16359 (_ : Odd 16359) : ∃ d : ℕ, 2 * d < 16359 ∧ (16359 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16360 (ho : Odd 16360) : ∃ d : ℕ, 2 * d < 16360 ∧ (16360 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16361 (_ : Odd 16361) : ∃ d : ℕ, 2 * d < 16361 ∧ (16361 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16362 (ho : Odd 16362) : ∃ d : ℕ, 2 * d < 16362 ∧ (16362 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16363 (_ : Odd 16363) : ∃ d : ℕ, 2 * d < 16363 ∧ (16363 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16364 (ho : Odd 16364) : ∃ d : ℕ, 2 * d < 16364 ∧ (16364 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16365 (_ : Odd 16365) : ∃ d : ℕ, 2 * d < 16365 ∧ (16365 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16366 (ho : Odd 16366) : ∃ d : ℕ, 2 * d < 16366 ∧ (16366 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16367 (_ : Odd 16367) : ∃ d : ℕ, 2 * d < 16367 ∧ (16367 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16368 (ho : Odd 16368) : ∃ d : ℕ, 2 * d < 16368 ∧ (16368 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16369 (_ : Odd 16369) : ∃ d : ℕ, 2 * d < 16369 ∧ (16369 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16370 (ho : Odd 16370) : ∃ d : ℕ, 2 * d < 16370 ∧ (16370 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16371 (_ : Odd 16371) : ∃ d : ℕ, 2 * d < 16371 ∧ (16371 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16372 (ho : Odd 16372) : ∃ d : ℕ, 2 * d < 16372 ∧ (16372 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16373 (_ : Odd 16373) : ∃ d : ℕ, 2 * d < 16373 ∧ (16373 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16374 (ho : Odd 16374) : ∃ d : ℕ, 2 * d < 16374 ∧ (16374 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16375 (_ : Odd 16375) : ∃ d : ℕ, 2 * d < 16375 ∧ (16375 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16376 (ho : Odd 16376) : ∃ d : ℕ, 2 * d < 16376 ∧ (16376 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16377 (_ : Odd 16377) : ∃ d : ℕ, 2 * d < 16377 ∧ (16377 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16378 (ho : Odd 16378) : ∃ d : ℕ, 2 * d < 16378 ∧ (16378 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16379 (_ : Odd 16379) : ∃ d : ℕ, 2 * d < 16379 ∧ (16379 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16380 (ho : Odd 16380) : ∃ d : ℕ, 2 * d < 16380 ∧ (16380 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16381 (_ : Odd 16381) : ∃ d : ℕ, 2 * d < 16381 ∧ (16381 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16382 (ho : Odd 16382) : ∃ d : ℕ, 2 * d < 16382 ∧ (16382 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16383 (_ : Odd 16383) : ∃ d : ℕ, 2 * d < 16383 ∧ (16383 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
private theorem exists_16384 (ho : Odd 16384) : ∃ d : ℕ, 2 * d < 16384 ∧ (16384 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16385 (_ : Odd 16385) : ∃ d : ℕ, 2 * d < 16385 ∧ (16385 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16386 (ho : Odd 16386) : ∃ d : ℕ, 2 * d < 16386 ∧ (16386 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16387 (_ : Odd 16387) : ∃ d : ℕ, 2 * d < 16387 ∧ (16387 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16388 (ho : Odd 16388) : ∃ d : ℕ, 2 * d < 16388 ∧ (16388 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16389 (_ : Odd 16389) : ∃ d : ℕ, 2 * d < 16389 ∧ (16389 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
private theorem exists_16390 (ho : Odd 16390) : ∃ d : ℕ, 2 * d < 16390 ∧ (16390 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16391 (_ : Odd 16391) : ∃ d : ℕ, 2 * d < 16391 ∧ (16391 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16392 (ho : Odd 16392) : ∃ d : ℕ, 2 * d < 16392 ∧ (16392 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16393 (_ : Odd 16393) : ∃ d : ℕ, 2 * d < 16393 ∧ (16393 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16394 (ho : Odd 16394) : ∃ d : ℕ, 2 * d < 16394 ∧ (16394 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16395 (_ : Odd 16395) : ∃ d : ℕ, 2 * d < 16395 ∧ (16395 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
private theorem exists_16396 (ho : Odd 16396) : ∃ d : ℕ, 2 * d < 16396 ∧ (16396 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16397 (_ : Odd 16397) : ∃ d : ℕ, 2 * d < 16397 ∧ (16397 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16398 (ho : Odd 16398) : ∃ d : ℕ, 2 * d < 16398 ∧ (16398 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_16399 (_ : Odd 16399) : ∃ d : ℕ, 2 * d < 16399 ∧ (16399 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) :=
  ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_16400 (ho : Odd 16400) : ∃ d : ℕ, 2 * d < 16400 ∧ (16400 - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases ho with ⟨k, hk⟩; omega
private theorem exists_block_16001_16020 (n : ℕ) (hlo : 16001 ≤ n) (hhi : n ≤ 16020) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16001 ho
  · exact exists_16002 ho
  · exact exists_16003 ho
  · exact exists_16004 ho
  · exact exists_16005 ho
  · exact exists_16006 ho
  · exact exists_16007 ho
  · exact exists_16008 ho
  · exact exists_16009 ho
  · exact exists_16010 ho
  · exact exists_16011 ho
  · exact exists_16012 ho
  · exact exists_16013 ho
  · exact exists_16014 ho
  · exact exists_16015 ho
  · exact exists_16016 ho
  · exact exists_16017 ho
  · exact exists_16018 ho
  · exact exists_16019 ho
  · exact exists_16020 ho
private theorem exists_block_16021_16040 (n : ℕ) (hlo : 16021 ≤ n) (hhi : n ≤ 16040) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16021 ho
  · exact exists_16022 ho
  · exact exists_16023 ho
  · exact exists_16024 ho
  · exact exists_16025 ho
  · exact exists_16026 ho
  · exact exists_16027 ho
  · exact exists_16028 ho
  · exact exists_16029 ho
  · exact exists_16030 ho
  · exact exists_16031 ho
  · exact exists_16032 ho
  · exact exists_16033 ho
  · exact exists_16034 ho
  · exact exists_16035 ho
  · exact exists_16036 ho
  · exact exists_16037 ho
  · exact exists_16038 ho
  · exact exists_16039 ho
  · exact exists_16040 ho
private theorem exists_block_16041_16060 (n : ℕ) (hlo : 16041 ≤ n) (hhi : n ≤ 16060) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16041 ho
  · exact exists_16042 ho
  · exact exists_16043 ho
  · exact exists_16044 ho
  · exact exists_16045 ho
  · exact exists_16046 ho
  · exact exists_16047 ho
  · exact exists_16048 ho
  · exact exists_16049 ho
  · exact exists_16050 ho
  · exact exists_16051 ho
  · exact exists_16052 ho
  · exact exists_16053 ho
  · exact exists_16054 ho
  · exact exists_16055 ho
  · exact exists_16056 ho
  · exact exists_16057 ho
  · exact exists_16058 ho
  · exact exists_16059 ho
  · exact exists_16060 ho
private theorem exists_block_16061_16080 (n : ℕ) (hlo : 16061 ≤ n) (hhi : n ≤ 16080) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16061 ho
  · exact exists_16062 ho
  · exact exists_16063 ho
  · exact exists_16064 ho
  · exact exists_16065 ho
  · exact exists_16066 ho
  · exact exists_16067 ho
  · exact exists_16068 ho
  · exact exists_16069 ho
  · exact exists_16070 ho
  · exact exists_16071 ho
  · exact exists_16072 ho
  · exact exists_16073 ho
  · exact exists_16074 ho
  · exact exists_16075 ho
  · exact exists_16076 ho
  · exact exists_16077 ho
  · exact exists_16078 ho
  · exact exists_16079 ho
  · exact exists_16080 ho
private theorem exists_block_16081_16100 (n : ℕ) (hlo : 16081 ≤ n) (hhi : n ≤ 16100) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16081 ho
  · exact exists_16082 ho
  · exact exists_16083 ho
  · exact exists_16084 ho
  · exact exists_16085 ho
  · exact exists_16086 ho
  · exact exists_16087 ho
  · exact exists_16088 ho
  · exact exists_16089 ho
  · exact exists_16090 ho
  · exact exists_16091 ho
  · exact exists_16092 ho
  · exact exists_16093 ho
  · exact exists_16094 ho
  · exact exists_16095 ho
  · exact exists_16096 ho
  · exact exists_16097 ho
  · exact exists_16098 ho
  · exact exists_16099 ho
  · exact exists_16100 ho
private theorem exists_block_16101_16120 (n : ℕ) (hlo : 16101 ≤ n) (hhi : n ≤ 16120) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16101 ho
  · exact exists_16102 ho
  · exact exists_16103 ho
  · exact exists_16104 ho
  · exact exists_16105 ho
  · exact exists_16106 ho
  · exact exists_16107 ho
  · exact exists_16108 ho
  · exact exists_16109 ho
  · exact exists_16110 ho
  · exact exists_16111 ho
  · exact exists_16112 ho
  · exact exists_16113 ho
  · exact exists_16114 ho
  · exact exists_16115 ho
  · exact exists_16116 ho
  · exact exists_16117 ho
  · exact exists_16118 ho
  · exact exists_16119 ho
  · exact exists_16120 ho
private theorem exists_block_16121_16140 (n : ℕ) (hlo : 16121 ≤ n) (hhi : n ≤ 16140) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16121 ho
  · exact exists_16122 ho
  · exact exists_16123 ho
  · exact exists_16124 ho
  · exact exists_16125 ho
  · exact exists_16126 ho
  · exact exists_16127 ho
  · exact exists_16128 ho
  · exact exists_16129 ho
  · exact exists_16130 ho
  · exact exists_16131 ho
  · exact exists_16132 ho
  · exact exists_16133 ho
  · exact exists_16134 ho
  · exact exists_16135 ho
  · exact exists_16136 ho
  · exact exists_16137 ho
  · exact exists_16138 ho
  · exact exists_16139 ho
  · exact exists_16140 ho
private theorem exists_block_16141_16160 (n : ℕ) (hlo : 16141 ≤ n) (hhi : n ≤ 16160) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16141 ho
  · exact exists_16142 ho
  · exact exists_16143 ho
  · exact exists_16144 ho
  · exact exists_16145 ho
  · exact exists_16146 ho
  · exact exists_16147 ho
  · exact exists_16148 ho
  · exact exists_16149 ho
  · exact exists_16150 ho
  · exact exists_16151 ho
  · exact exists_16152 ho
  · exact exists_16153 ho
  · exact exists_16154 ho
  · exact exists_16155 ho
  · exact exists_16156 ho
  · exact exists_16157 ho
  · exact exists_16158 ho
  · exact exists_16159 ho
  · exact exists_16160 ho
private theorem exists_block_16161_16180 (n : ℕ) (hlo : 16161 ≤ n) (hhi : n ≤ 16180) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16161 ho
  · exact exists_16162 ho
  · exact exists_16163 ho
  · exact exists_16164 ho
  · exact exists_16165 ho
  · exact exists_16166 ho
  · exact exists_16167 ho
  · exact exists_16168 ho
  · exact exists_16169 ho
  · exact exists_16170 ho
  · exact exists_16171 ho
  · exact exists_16172 ho
  · exact exists_16173 ho
  · exact exists_16174 ho
  · exact exists_16175 ho
  · exact exists_16176 ho
  · exact exists_16177 ho
  · exact exists_16178 ho
  · exact exists_16179 ho
  · exact exists_16180 ho
private theorem exists_block_16181_16200 (n : ℕ) (hlo : 16181 ≤ n) (hhi : n ≤ 16200) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16181 ho
  · exact exists_16182 ho
  · exact exists_16183 ho
  · exact exists_16184 ho
  · exact exists_16185 ho
  · exact exists_16186 ho
  · exact exists_16187 ho
  · exact exists_16188 ho
  · exact exists_16189 ho
  · exact exists_16190 ho
  · exact exists_16191 ho
  · exact exists_16192 ho
  · exact exists_16193 ho
  · exact exists_16194 ho
  · exact exists_16195 ho
  · exact exists_16196 ho
  · exact exists_16197 ho
  · exact exists_16198 ho
  · exact exists_16199 ho
  · exact exists_16200 ho
private theorem exists_block_16201_16220 (n : ℕ) (hlo : 16201 ≤ n) (hhi : n ≤ 16220) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16201 ho
  · exact exists_16202 ho
  · exact exists_16203 ho
  · exact exists_16204 ho
  · exact exists_16205 ho
  · exact exists_16206 ho
  · exact exists_16207 ho
  · exact exists_16208 ho
  · exact exists_16209 ho
  · exact exists_16210 ho
  · exact exists_16211 ho
  · exact exists_16212 ho
  · exact exists_16213 ho
  · exact exists_16214 ho
  · exact exists_16215 ho
  · exact exists_16216 ho
  · exact exists_16217 ho
  · exact exists_16218 ho
  · exact exists_16219 ho
  · exact exists_16220 ho
private theorem exists_block_16221_16240 (n : ℕ) (hlo : 16221 ≤ n) (hhi : n ≤ 16240) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16221 ho
  · exact exists_16222 ho
  · exact exists_16223 ho
  · exact exists_16224 ho
  · exact exists_16225 ho
  · exact exists_16226 ho
  · exact exists_16227 ho
  · exact exists_16228 ho
  · exact exists_16229 ho
  · exact exists_16230 ho
  · exact exists_16231 ho
  · exact exists_16232 ho
  · exact exists_16233 ho
  · exact exists_16234 ho
  · exact exists_16235 ho
  · exact exists_16236 ho
  · exact exists_16237 ho
  · exact exists_16238 ho
  · exact exists_16239 ho
  · exact exists_16240 ho
private theorem exists_block_16241_16260 (n : ℕ) (hlo : 16241 ≤ n) (hhi : n ≤ 16260) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16241 ho
  · exact exists_16242 ho
  · exact exists_16243 ho
  · exact exists_16244 ho
  · exact exists_16245 ho
  · exact exists_16246 ho
  · exact exists_16247 ho
  · exact exists_16248 ho
  · exact exists_16249 ho
  · exact exists_16250 ho
  · exact exists_16251 ho
  · exact exists_16252 ho
  · exact exists_16253 ho
  · exact exists_16254 ho
  · exact exists_16255 ho
  · exact exists_16256 ho
  · exact exists_16257 ho
  · exact exists_16258 ho
  · exact exists_16259 ho
  · exact exists_16260 ho
private theorem exists_block_16261_16280 (n : ℕ) (hlo : 16261 ≤ n) (hhi : n ≤ 16280) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16261 ho
  · exact exists_16262 ho
  · exact exists_16263 ho
  · exact exists_16264 ho
  · exact exists_16265 ho
  · exact exists_16266 ho
  · exact exists_16267 ho
  · exact exists_16268 ho
  · exact exists_16269 ho
  · exact exists_16270 ho
  · exact exists_16271 ho
  · exact exists_16272 ho
  · exact exists_16273 ho
  · exact exists_16274 ho
  · exact exists_16275 ho
  · exact exists_16276 ho
  · exact exists_16277 ho
  · exact exists_16278 ho
  · exact exists_16279 ho
  · exact exists_16280 ho
private theorem exists_block_16281_16300 (n : ℕ) (hlo : 16281 ≤ n) (hhi : n ≤ 16300) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16281 ho
  · exact exists_16282 ho
  · exact exists_16283 ho
  · exact exists_16284 ho
  · exact exists_16285 ho
  · exact exists_16286 ho
  · exact exists_16287 ho
  · exact exists_16288 ho
  · exact exists_16289 ho
  · exact exists_16290 ho
  · exact exists_16291 ho
  · exact exists_16292 ho
  · exact exists_16293 ho
  · exact exists_16294 ho
  · exact exists_16295 ho
  · exact exists_16296 ho
  · exact exists_16297 ho
  · exact exists_16298 ho
  · exact exists_16299 ho
  · exact exists_16300 ho
private theorem exists_block_16301_16320 (n : ℕ) (hlo : 16301 ≤ n) (hhi : n ≤ 16320) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16301 ho
  · exact exists_16302 ho
  · exact exists_16303 ho
  · exact exists_16304 ho
  · exact exists_16305 ho
  · exact exists_16306 ho
  · exact exists_16307 ho
  · exact exists_16308 ho
  · exact exists_16309 ho
  · exact exists_16310 ho
  · exact exists_16311 ho
  · exact exists_16312 ho
  · exact exists_16313 ho
  · exact exists_16314 ho
  · exact exists_16315 ho
  · exact exists_16316 ho
  · exact exists_16317 ho
  · exact exists_16318 ho
  · exact exists_16319 ho
  · exact exists_16320 ho
private theorem exists_block_16321_16340 (n : ℕ) (hlo : 16321 ≤ n) (hhi : n ≤ 16340) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16321 ho
  · exact exists_16322 ho
  · exact exists_16323 ho
  · exact exists_16324 ho
  · exact exists_16325 ho
  · exact exists_16326 ho
  · exact exists_16327 ho
  · exact exists_16328 ho
  · exact exists_16329 ho
  · exact exists_16330 ho
  · exact exists_16331 ho
  · exact exists_16332 ho
  · exact exists_16333 ho
  · exact exists_16334 ho
  · exact exists_16335 ho
  · exact exists_16336 ho
  · exact exists_16337 ho
  · exact exists_16338 ho
  · exact exists_16339 ho
  · exact exists_16340 ho
private theorem exists_block_16341_16360 (n : ℕ) (hlo : 16341 ≤ n) (hhi : n ≤ 16360) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16341 ho
  · exact exists_16342 ho
  · exact exists_16343 ho
  · exact exists_16344 ho
  · exact exists_16345 ho
  · exact exists_16346 ho
  · exact exists_16347 ho
  · exact exists_16348 ho
  · exact exists_16349 ho
  · exact exists_16350 ho
  · exact exists_16351 ho
  · exact exists_16352 ho
  · exact exists_16353 ho
  · exact exists_16354 ho
  · exact exists_16355 ho
  · exact exists_16356 ho
  · exact exists_16357 ho
  · exact exists_16358 ho
  · exact exists_16359 ho
  · exact exists_16360 ho
private theorem exists_block_16361_16380 (n : ℕ) (hlo : 16361 ≤ n) (hhi : n ≤ 16380) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16361 ho
  · exact exists_16362 ho
  · exact exists_16363 ho
  · exact exists_16364 ho
  · exact exists_16365 ho
  · exact exists_16366 ho
  · exact exists_16367 ho
  · exact exists_16368 ho
  · exact exists_16369 ho
  · exact exists_16370 ho
  · exact exists_16371 ho
  · exact exists_16372 ho
  · exact exists_16373 ho
  · exact exists_16374 ho
  · exact exists_16375 ho
  · exact exists_16376 ho
  · exact exists_16377 ho
  · exact exists_16378 ho
  · exact exists_16379 ho
  · exact exists_16380 ho
private theorem exists_block_16381_16400 (n : ℕ) (hlo : 16381 ≤ n) (hhi : n ≤ 16400) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  interval_cases n
  · exact exists_16381 ho
  · exact exists_16382 ho
  · exact exists_16383 ho
  · exact exists_16384 ho
  · exact exists_16385 ho
  · exact exists_16386 ho
  · exact exists_16387 ho
  · exact exists_16388 ho
  · exact exists_16389 ho
  · exact exists_16390 ho
  · exact exists_16391 ho
  · exact exists_16392 ho
  · exact exists_16393 ho
  · exact exists_16394 ho
  · exact exists_16395 ho
  · exact exists_16396 ho
  · exact exists_16397 ho
  · exact exists_16398 ho
  · exact exists_16399 ho
  · exact exists_16400 ho

private theorem exists_of_range (n : ℕ) (hn : 16000 < n) (hN : n ≤ 16400) (ho : Odd n) :
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  rcases Nat.lt_or_ge n 16021 with h16021 | h16021
  · exact exists_block_16001_16020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h16021) ho
  rcases Nat.lt_or_ge n 16041 with h16041 | h16041
  · exact exists_block_16021_16040 n h16021 (Nat.lt_succ_iff.mp h16041) ho
  rcases Nat.lt_or_ge n 16061 with h16061 | h16061
  · exact exists_block_16041_16060 n h16041 (Nat.lt_succ_iff.mp h16061) ho
  rcases Nat.lt_or_ge n 16081 with h16081 | h16081
  · exact exists_block_16061_16080 n h16061 (Nat.lt_succ_iff.mp h16081) ho
  rcases Nat.lt_or_ge n 16101 with h16101 | h16101
  · exact exists_block_16081_16100 n h16081 (Nat.lt_succ_iff.mp h16101) ho
  rcases Nat.lt_or_ge n 16121 with h16121 | h16121
  · exact exists_block_16101_16120 n h16101 (Nat.lt_succ_iff.mp h16121) ho
  rcases Nat.lt_or_ge n 16141 with h16141 | h16141
  · exact exists_block_16121_16140 n h16121 (Nat.lt_succ_iff.mp h16141) ho
  rcases Nat.lt_or_ge n 16161 with h16161 | h16161
  · exact exists_block_16141_16160 n h16141 (Nat.lt_succ_iff.mp h16161) ho
  rcases Nat.lt_or_ge n 16181 with h16181 | h16181
  · exact exists_block_16161_16180 n h16161 (Nat.lt_succ_iff.mp h16181) ho
  rcases Nat.lt_or_ge n 16201 with h16201 | h16201
  · exact exists_block_16181_16200 n h16181 (Nat.lt_succ_iff.mp h16201) ho
  rcases Nat.lt_or_ge n 16221 with h16221 | h16221
  · exact exists_block_16201_16220 n h16201 (Nat.lt_succ_iff.mp h16221) ho
  rcases Nat.lt_or_ge n 16241 with h16241 | h16241
  · exact exists_block_16221_16240 n h16221 (Nat.lt_succ_iff.mp h16241) ho
  rcases Nat.lt_or_ge n 16261 with h16261 | h16261
  · exact exists_block_16241_16260 n h16241 (Nat.lt_succ_iff.mp h16261) ho
  rcases Nat.lt_or_ge n 16281 with h16281 | h16281
  · exact exists_block_16261_16280 n h16261 (Nat.lt_succ_iff.mp h16281) ho
  rcases Nat.lt_or_ge n 16301 with h16301 | h16301
  · exact exists_block_16281_16300 n h16281 (Nat.lt_succ_iff.mp h16301) ho
  rcases Nat.lt_or_ge n 16321 with h16321 | h16321
  · exact exists_block_16301_16320 n h16301 (Nat.lt_succ_iff.mp h16321) ho
  rcases Nat.lt_or_ge n 16341 with h16341 | h16341
  · exact exists_block_16321_16340 n h16321 (Nat.lt_succ_iff.mp h16341) ho
  rcases Nat.lt_or_ge n 16361 with h16361 | h16361
  · exact exists_block_16341_16360 n h16341 (Nat.lt_succ_iff.mp h16361) ho
  rcases Nat.lt_or_ge n 16381 with h16381 | h16381
  · exact exists_block_16361_16380 n h16361 (Nat.lt_succ_iff.mp h16381) ho
  exact exists_block_16381_16400 n h16381 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 16000 < n → n ≤ 16400 → Odd n → ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime))

def H2 : Prop :=
  ∀ n : ℕ, 16400 < n → Odd n → ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime))

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1.H4 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 16400 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1_H4_R1
