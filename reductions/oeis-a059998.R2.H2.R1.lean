import OMAReductions.R_oeis_a059998_R2
import Mathlib

/-
  Every n with 18005 < n ≤ 18155 is a sum of three primes.
  The leftover is every n > 18155.
-/

namespace OMA.R_oeis_a059998_R2_H2_R1

private theorem exists_18006 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18006 :=
  ⟨2, 17, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18007 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18007 :=
  ⟨3, 17, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18008 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18008 :=
  ⟨2, 17, 17989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18009 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18009 :=
  ⟨3, 17, 17989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18010 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18010 :=
  ⟨2, 19, 17989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18011 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18011 :=
  ⟨3, 19, 17989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18012 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18012 :=
  ⟨2, 23, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18013 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18013 :=
  ⟨3, 23, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18014 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18014 :=
  ⟨2, 23, 17989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18015 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18015 :=
  ⟨3, 23, 17989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18016 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18016 :=
  ⟨2, 37, 17977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18017 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18017 :=
  ⟨2, 2, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18018 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18018 :=
  ⟨2, 3, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18019 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18019 :=
  ⟨3, 3, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18020 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18020 :=
  ⟨2, 5, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18021 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18021 :=
  ⟨3, 5, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18022 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18022 :=
  ⟨2, 7, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18023 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18023 :=
  ⟨3, 7, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18024 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18024 :=
  ⟨2, 41, 17981, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18025 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18025 :=
  ⟨3, 41, 17981, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18026 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18026 :=
  ⟨2, 11, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18027 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18027 :=
  ⟨3, 11, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18028 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18028 :=
  ⟨2, 13, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18029 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18029 :=
  ⟨3, 13, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18030 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18030 :=
  ⟨2, 41, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18031 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18031 :=
  ⟨3, 41, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18032 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18032 :=
  ⟨2, 17, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18033 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18033 :=
  ⟨3, 17, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18034 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18034 :=
  ⟨2, 19, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18035 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18035 :=
  ⟨3, 19, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18036 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18036 :=
  ⟨2, 47, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18037 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18037 :=
  ⟨3, 47, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18038 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18038 :=
  ⟨2, 23, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18039 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18039 :=
  ⟨3, 23, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18040 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18040 :=
  ⟨2, 61, 17977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18041 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18041 :=
  ⟨3, 61, 17977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18042 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18042 :=
  ⟨2, 53, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18043 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18043 :=
  ⟨3, 53, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18044 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18044 :=
  ⟨2, 29, 18013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18045 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18045 :=
  ⟨2, 2, 18041, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18046 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18046 :=
  ⟨2, 3, 18041, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18047 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18047 :=
  ⟨2, 2, 18043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18048 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18048 :=
  ⟨2, 3, 18043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18049 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18049 :=
  ⟨3, 3, 18043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18050 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18050 :=
  ⟨2, 5, 18043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18051 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18051 :=
  ⟨2, 2, 18047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18052 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18052 :=
  ⟨2, 3, 18047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18053 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18053 :=
  ⟨2, 2, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18054 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18054 :=
  ⟨2, 3, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18055 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18055 :=
  ⟨3, 3, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18056 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18056 :=
  ⟨2, 5, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18057 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18057 :=
  ⟨3, 5, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18058 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18058 :=
  ⟨2, 7, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18059 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18059 :=
  ⟨3, 7, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18060 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18060 :=
  ⟨2, 11, 18047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18061 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18061 :=
  ⟨3, 11, 18047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18062 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18062 :=
  ⟨2, 11, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18063 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18063 :=
  ⟨2, 2, 18059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18064 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18064 :=
  ⟨2, 3, 18059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18065 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18065 :=
  ⟨2, 2, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18066 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18066 :=
  ⟨2, 3, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18067 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18067 :=
  ⟨3, 3, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18068 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18068 :=
  ⟨2, 5, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18069 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18069 :=
  ⟨3, 5, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18070 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18070 :=
  ⟨2, 7, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18071 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18071 :=
  ⟨3, 7, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18072 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18072 :=
  ⟨2, 11, 18059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18073 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18073 :=
  ⟨3, 11, 18059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18074 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18074 :=
  ⟨2, 11, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18075 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18075 :=
  ⟨3, 11, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18076 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18076 :=
  ⟨2, 13, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18077 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18077 :=
  ⟨3, 13, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18078 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18078 :=
  ⟨2, 17, 18059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18079 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18079 :=
  ⟨3, 17, 18059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18080 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18080 :=
  ⟨2, 17, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18081 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18081 :=
  ⟨2, 2, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18082 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18082 :=
  ⟨2, 3, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18083 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18083 :=
  ⟨3, 3, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18084 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18084 :=
  ⟨2, 5, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18085 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18085 :=
  ⟨3, 5, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18086 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18086 :=
  ⟨2, 7, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18087 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18087 :=
  ⟨3, 7, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18088 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18088 :=
  ⟨2, 37, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18089 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18089 :=
  ⟨3, 37, 18049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18090 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18090 :=
  ⟨2, 11, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18091 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18091 :=
  ⟨3, 11, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18092 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18092 :=
  ⟨2, 13, 18077, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18093 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18093 :=
  ⟨2, 2, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18094 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18094 :=
  ⟨2, 3, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18095 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18095 :=
  ⟨3, 3, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18096 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18096 :=
  ⟨2, 5, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18097 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18097 :=
  ⟨3, 5, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18098 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18098 :=
  ⟨2, 7, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18099 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18099 :=
  ⟨3, 7, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18100 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18100 :=
  ⟨2, 37, 18061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18101 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18101 :=
  ⟨2, 2, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18102 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18102 :=
  ⟨2, 3, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18103 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18103 :=
  ⟨3, 3, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18104 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18104 :=
  ⟨2, 5, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18105 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18105 :=
  ⟨3, 5, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18106 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18106 :=
  ⟨2, 7, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18107 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18107 :=
  ⟨3, 7, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18108 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18108 :=
  ⟨2, 17, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18109 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18109 :=
  ⟨3, 17, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18110 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18110 :=
  ⟨2, 11, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18111 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18111 :=
  ⟨3, 11, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18112 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18112 :=
  ⟨2, 13, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18113 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18113 :=
  ⟨3, 13, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18114 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18114 :=
  ⟨2, 23, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18115 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18115 :=
  ⟨3, 23, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18116 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18116 :=
  ⟨2, 17, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18117 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18117 :=
  ⟨3, 17, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18118 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18118 :=
  ⟨2, 19, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18119 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18119 :=
  ⟨3, 19, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18120 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18120 :=
  ⟨2, 29, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18121 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18121 :=
  ⟨3, 29, 18089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18122 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18122 :=
  ⟨2, 23, 18097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18123 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18123 :=
  ⟨2, 2, 18119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18124 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18124 :=
  ⟨2, 3, 18119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18125 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18125 :=
  ⟨2, 2, 18121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18126 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18126 :=
  ⟨2, 3, 18121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18127 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18127 :=
  ⟨3, 3, 18121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18128 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18128 :=
  ⟨2, 5, 18121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18129 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18129 :=
  ⟨3, 5, 18121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18130 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18130 :=
  ⟨2, 7, 18121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18131 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18131 :=
  ⟨2, 2, 18127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18132 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18132 :=
  ⟨2, 3, 18127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18133 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18133 :=
  ⟨3, 3, 18127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18134 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18134 :=
  ⟨2, 5, 18127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18135 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18135 :=
  ⟨2, 2, 18131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18136 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18136 :=
  ⟨2, 3, 18131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18137 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18137 :=
  ⟨2, 2, 18133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18138 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18138 :=
  ⟨2, 3, 18133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18139 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18139 :=
  ⟨3, 3, 18133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18140 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18140 :=
  ⟨2, 5, 18133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18141 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18141 :=
  ⟨3, 5, 18133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18142 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18142 :=
  ⟨2, 7, 18133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18143 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18143 :=
  ⟨3, 7, 18133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18144 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18144 :=
  ⟨2, 11, 18131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18145 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18145 :=
  ⟨3, 11, 18131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18146 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18146 :=
  ⟨2, 11, 18133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18147 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18147 :=
  ⟨2, 2, 18143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18148 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18148 :=
  ⟨2, 3, 18143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18149 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18149 :=
  ⟨3, 3, 18143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18150 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18150 :=
  ⟨2, 5, 18143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18151 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18151 :=
  ⟨3, 5, 18143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18152 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18152 :=
  ⟨2, 7, 18143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18153 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18153 :=
  ⟨2, 2, 18149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18154 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18154 :=
  ⟨2, 3, 18149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18155 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 18155 :=
  ⟨3, 3, 18149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_18006_18025 (n : ℕ) (hlo : 18006 ≤ n) (hhi : n ≤ 18025) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_18006
  · exact exists_18007
  · exact exists_18008
  · exact exists_18009
  · exact exists_18010
  · exact exists_18011
  · exact exists_18012
  · exact exists_18013
  · exact exists_18014
  · exact exists_18015
  · exact exists_18016
  · exact exists_18017
  · exact exists_18018
  · exact exists_18019
  · exact exists_18020
  · exact exists_18021
  · exact exists_18022
  · exact exists_18023
  · exact exists_18024
  · exact exists_18025
private theorem exists_block_18026_18045 (n : ℕ) (hlo : 18026 ≤ n) (hhi : n ≤ 18045) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_18026
  · exact exists_18027
  · exact exists_18028
  · exact exists_18029
  · exact exists_18030
  · exact exists_18031
  · exact exists_18032
  · exact exists_18033
  · exact exists_18034
  · exact exists_18035
  · exact exists_18036
  · exact exists_18037
  · exact exists_18038
  · exact exists_18039
  · exact exists_18040
  · exact exists_18041
  · exact exists_18042
  · exact exists_18043
  · exact exists_18044
  · exact exists_18045
private theorem exists_block_18046_18065 (n : ℕ) (hlo : 18046 ≤ n) (hhi : n ≤ 18065) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_18046
  · exact exists_18047
  · exact exists_18048
  · exact exists_18049
  · exact exists_18050
  · exact exists_18051
  · exact exists_18052
  · exact exists_18053
  · exact exists_18054
  · exact exists_18055
  · exact exists_18056
  · exact exists_18057
  · exact exists_18058
  · exact exists_18059
  · exact exists_18060
  · exact exists_18061
  · exact exists_18062
  · exact exists_18063
  · exact exists_18064
  · exact exists_18065
private theorem exists_block_18066_18085 (n : ℕ) (hlo : 18066 ≤ n) (hhi : n ≤ 18085) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_18066
  · exact exists_18067
  · exact exists_18068
  · exact exists_18069
  · exact exists_18070
  · exact exists_18071
  · exact exists_18072
  · exact exists_18073
  · exact exists_18074
  · exact exists_18075
  · exact exists_18076
  · exact exists_18077
  · exact exists_18078
  · exact exists_18079
  · exact exists_18080
  · exact exists_18081
  · exact exists_18082
  · exact exists_18083
  · exact exists_18084
  · exact exists_18085
private theorem exists_block_18086_18105 (n : ℕ) (hlo : 18086 ≤ n) (hhi : n ≤ 18105) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_18086
  · exact exists_18087
  · exact exists_18088
  · exact exists_18089
  · exact exists_18090
  · exact exists_18091
  · exact exists_18092
  · exact exists_18093
  · exact exists_18094
  · exact exists_18095
  · exact exists_18096
  · exact exists_18097
  · exact exists_18098
  · exact exists_18099
  · exact exists_18100
  · exact exists_18101
  · exact exists_18102
  · exact exists_18103
  · exact exists_18104
  · exact exists_18105
private theorem exists_block_18106_18125 (n : ℕ) (hlo : 18106 ≤ n) (hhi : n ≤ 18125) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_18106
  · exact exists_18107
  · exact exists_18108
  · exact exists_18109
  · exact exists_18110
  · exact exists_18111
  · exact exists_18112
  · exact exists_18113
  · exact exists_18114
  · exact exists_18115
  · exact exists_18116
  · exact exists_18117
  · exact exists_18118
  · exact exists_18119
  · exact exists_18120
  · exact exists_18121
  · exact exists_18122
  · exact exists_18123
  · exact exists_18124
  · exact exists_18125
private theorem exists_block_18126_18145 (n : ℕ) (hlo : 18126 ≤ n) (hhi : n ≤ 18145) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_18126
  · exact exists_18127
  · exact exists_18128
  · exact exists_18129
  · exact exists_18130
  · exact exists_18131
  · exact exists_18132
  · exact exists_18133
  · exact exists_18134
  · exact exists_18135
  · exact exists_18136
  · exact exists_18137
  · exact exists_18138
  · exact exists_18139
  · exact exists_18140
  · exact exists_18141
  · exact exists_18142
  · exact exists_18143
  · exact exists_18144
  · exact exists_18145
private theorem exists_block_18146_18155 (n : ℕ) (hlo : 18146 ≤ n) (hhi : n ≤ 18155) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_18146
  · exact exists_18147
  · exact exists_18148
  · exact exists_18149
  · exact exists_18150
  · exact exists_18151
  · exact exists_18152
  · exact exists_18153
  · exact exists_18154
  · exact exists_18155

private theorem exists_of_range (n : ℕ) (hn : 18005 < n) (hN : n ≤ 18155) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  rcases Nat.lt_or_ge n 18026 with h18026 | h18026
  · exact exists_block_18006_18025 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h18026)
  rcases Nat.lt_or_ge n 18046 with h18046 | h18046
  · exact exists_block_18026_18045 n h18026 (Nat.lt_succ_iff.mp h18046)
  rcases Nat.lt_or_ge n 18066 with h18066 | h18066
  · exact exists_block_18046_18065 n h18046 (Nat.lt_succ_iff.mp h18066)
  rcases Nat.lt_or_ge n 18086 with h18086 | h18086
  · exact exists_block_18066_18085 n h18066 (Nat.lt_succ_iff.mp h18086)
  rcases Nat.lt_or_ge n 18106 with h18106 | h18106
  · exact exists_block_18086_18105 n h18086 (Nat.lt_succ_iff.mp h18106)
  rcases Nat.lt_or_ge n 18126 with h18126 | h18126
  · exact exists_block_18106_18125 n h18106 (Nat.lt_succ_iff.mp h18126)
  rcases Nat.lt_or_ge n 18146 with h18146 | h18146
  · exact exists_block_18126_18145 n h18126 (Nat.lt_succ_iff.mp h18146)
  exact exists_block_18146_18155 n h18146 hN

def H1 : Prop :=
  ∀ n : ℕ, 18005 < n → n ≤ 18155 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 18155 < n → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a059998_R2.H2 := by
  intro h1 h2 n h5 hn
  rcases Nat.lt_or_ge 18155 n with h | h
  · exact h2 n h h5
  · exact h1 n hn h

end OMA.R_oeis_a059998_R2_H2_R1
