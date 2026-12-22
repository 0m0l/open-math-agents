import OMAReductions.R_oeis_a047949_R2
import Mathlib

/-
  Every n with 20000 < n ≤ 20150 has m ≤ n with n - m and n + m prime.
  The leftover is every even n > 20150.
-/

namespace OMA.R_oeis_a047949_R2_H2_R1

private theorem exists_20001 : ∃ m : ℕ, m ≤ 20001 ∧ Nat.Prime (20001 - m) ∧ Nat.Prime (20001 + m) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20002 : ∃ m : ℕ, m ≤ 20002 ∧ Nat.Prime (20002 - m) ∧ Nat.Prime (20002 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20003 : ∃ m : ℕ, m ≤ 20003 ∧ Nat.Prime (20003 - m) ∧ Nat.Prime (20003 + m) :=
  ⟨114, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20004 : ∃ m : ℕ, m ≤ 20004 ∧ Nat.Prime (20004 - m) ∧ Nat.Prime (20004 + m) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20005 : ∃ m : ℕ, m ≤ 20005 ∧ Nat.Prime (20005 - m) ∧ Nat.Prime (20005 + m) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20006 : ∃ m : ℕ, m ≤ 20006 ∧ Nat.Prime (20006 - m) ∧ Nat.Prime (20006 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20007 : ∃ m : ℕ, m ≤ 20007 ∧ Nat.Prime (20007 - m) ∧ Nat.Prime (20007 + m) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20008 : ∃ m : ℕ, m ≤ 20008 ∧ Nat.Prime (20008 - m) ∧ Nat.Prime (20008 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20009 : ∃ m : ℕ, m ≤ 20009 ∧ Nat.Prime (20009 - m) ∧ Nat.Prime (20009 + m) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20010 : ∃ m : ℕ, m ≤ 20010 ∧ Nat.Prime (20010 - m) ∧ Nat.Prime (20010 + m) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20011 : ∃ m : ℕ, m ≤ 20011 ∧ Nat.Prime (20011 - m) ∧ Nat.Prime (20011 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20012 : ∃ m : ℕ, m ≤ 20012 ∧ Nat.Prime (20012 - m) ∧ Nat.Prime (20012 + m) :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20013 : ∃ m : ℕ, m ≤ 20013 ∧ Nat.Prime (20013 - m) ∧ Nat.Prime (20013 + m) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20014 : ∃ m : ℕ, m ≤ 20014 ∧ Nat.Prime (20014 - m) ∧ Nat.Prime (20014 + m) :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20015 : ∃ m : ℕ, m ≤ 20015 ∧ Nat.Prime (20015 - m) ∧ Nat.Prime (20015 + m) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20016 : ∃ m : ℕ, m ≤ 20016 ∧ Nat.Prime (20016 - m) ∧ Nat.Prime (20016 + m) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20017 : ∃ m : ℕ, m ≤ 20017 ∧ Nat.Prime (20017 - m) ∧ Nat.Prime (20017 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20018 : ∃ m : ℕ, m ≤ 20018 ∧ Nat.Prime (20018 - m) ∧ Nat.Prime (20018 + m) :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20019 : ∃ m : ℕ, m ≤ 20019 ∧ Nat.Prime (20019 - m) ∧ Nat.Prime (20019 + m) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20020 : ∃ m : ℕ, m ≤ 20020 ∧ Nat.Prime (20020 - m) ∧ Nat.Prime (20020 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20021 : ∃ m : ℕ, m ≤ 20021 ∧ Nat.Prime (20021 - m) ∧ Nat.Prime (20021 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20022 : ∃ m : ℕ, m ≤ 20022 ∧ Nat.Prime (20022 - m) ∧ Nat.Prime (20022 + m) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20023 : ∃ m : ℕ, m ≤ 20023 ∧ Nat.Prime (20023 - m) ∧ Nat.Prime (20023 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20024 : ∃ m : ℕ, m ≤ 20024 ∧ Nat.Prime (20024 - m) ∧ Nat.Prime (20024 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20025 : ∃ m : ℕ, m ≤ 20025 ∧ Nat.Prime (20025 - m) ∧ Nat.Prime (20025 + m) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20026 : ∃ m : ℕ, m ≤ 20026 ∧ Nat.Prime (20026 - m) ∧ Nat.Prime (20026 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20027 : ∃ m : ℕ, m ≤ 20027 ∧ Nat.Prime (20027 - m) ∧ Nat.Prime (20027 + m) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20028 : ∃ m : ℕ, m ≤ 20028 ∧ Nat.Prime (20028 - m) ∧ Nat.Prime (20028 + m) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20029 : ∃ m : ℕ, m ≤ 20029 ∧ Nat.Prime (20029 - m) ∧ Nat.Prime (20029 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20030 : ∃ m : ℕ, m ≤ 20030 ∧ Nat.Prime (20030 - m) ∧ Nat.Prime (20030 + m) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20031 : ∃ m : ℕ, m ≤ 20031 ∧ Nat.Prime (20031 - m) ∧ Nat.Prime (20031 + m) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20032 : ∃ m : ℕ, m ≤ 20032 ∧ Nat.Prime (20032 - m) ∧ Nat.Prime (20032 + m) :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20033 : ∃ m : ℕ, m ≤ 20033 ∧ Nat.Prime (20033 - m) ∧ Nat.Prime (20033 + m) :=
  ⟨84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20034 : ∃ m : ℕ, m ≤ 20034 ∧ Nat.Prime (20034 - m) ∧ Nat.Prime (20034 + m) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20035 : ∃ m : ℕ, m ≤ 20035 ∧ Nat.Prime (20035 - m) ∧ Nat.Prime (20035 + m) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20036 : ∃ m : ℕ, m ≤ 20036 ∧ Nat.Prime (20036 - m) ∧ Nat.Prime (20036 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20037 : ∃ m : ℕ, m ≤ 20037 ∧ Nat.Prime (20037 - m) ∧ Nat.Prime (20037 + m) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20038 : ∃ m : ℕ, m ≤ 20038 ∧ Nat.Prime (20038 - m) ∧ Nat.Prime (20038 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20039 : ∃ m : ℕ, m ≤ 20039 ∧ Nat.Prime (20039 - m) ∧ Nat.Prime (20039 + m) :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20040 : ∃ m : ℕ, m ≤ 20040 ∧ Nat.Prime (20040 - m) ∧ Nat.Prime (20040 + m) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20041 : ∃ m : ℕ, m ≤ 20041 ∧ Nat.Prime (20041 - m) ∧ Nat.Prime (20041 + m) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20042 : ∃ m : ℕ, m ≤ 20042 ∧ Nat.Prime (20042 - m) ∧ Nat.Prime (20042 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20043 : ∃ m : ℕ, m ≤ 20043 ∧ Nat.Prime (20043 - m) ∧ Nat.Prime (20043 + m) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20044 : ∃ m : ℕ, m ≤ 20044 ∧ Nat.Prime (20044 - m) ∧ Nat.Prime (20044 + m) :=
  ⟨117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20045 : ∃ m : ℕ, m ≤ 20045 ∧ Nat.Prime (20045 - m) ∧ Nat.Prime (20045 + m) :=
  ⟨72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20046 : ∃ m : ℕ, m ≤ 20046 ∧ Nat.Prime (20046 - m) ∧ Nat.Prime (20046 + m) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20047 : ∃ m : ℕ, m ≤ 20047 ∧ Nat.Prime (20047 - m) ∧ Nat.Prime (20047 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20048 : ∃ m : ℕ, m ≤ 20048 ∧ Nat.Prime (20048 - m) ∧ Nat.Prime (20048 + m) :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20049 : ∃ m : ℕ, m ≤ 20049 ∧ Nat.Prime (20049 - m) ∧ Nat.Prime (20049 + m) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20050 : ∃ m : ℕ, m ≤ 20050 ∧ Nat.Prime (20050 - m) ∧ Nat.Prime (20050 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20051 : ∃ m : ℕ, m ≤ 20051 ∧ Nat.Prime (20051 - m) ∧ Nat.Prime (20051 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20052 : ∃ m : ℕ, m ≤ 20052 ∧ Nat.Prime (20052 - m) ∧ Nat.Prime (20052 + m) :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20053 : ∃ m : ℕ, m ≤ 20053 ∧ Nat.Prime (20053 - m) ∧ Nat.Prime (20053 + m) :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20054 : ∃ m : ℕ, m ≤ 20054 ∧ Nat.Prime (20054 - m) ∧ Nat.Prime (20054 + m) :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20055 : ∃ m : ℕ, m ≤ 20055 ∧ Nat.Prime (20055 - m) ∧ Nat.Prime (20055 + m) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20056 : ∃ m : ℕ, m ≤ 20056 ∧ Nat.Prime (20056 - m) ∧ Nat.Prime (20056 + m) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20057 : ∃ m : ℕ, m ≤ 20057 ∧ Nat.Prime (20057 - m) ∧ Nat.Prime (20057 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20058 : ∃ m : ℕ, m ≤ 20058 ∧ Nat.Prime (20058 - m) ∧ Nat.Prime (20058 + m) :=
  ⟨65, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20059 : ∃ m : ℕ, m ≤ 20059 ∧ Nat.Prime (20059 - m) ∧ Nat.Prime (20059 + m) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20060 : ∃ m : ℕ, m ≤ 20060 ∧ Nat.Prime (20060 - m) ∧ Nat.Prime (20060 + m) :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20061 : ∃ m : ℕ, m ≤ 20061 ∧ Nat.Prime (20061 - m) ∧ Nat.Prime (20061 + m) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20062 : ∃ m : ℕ, m ≤ 20062 ∧ Nat.Prime (20062 - m) ∧ Nat.Prime (20062 + m) :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20063 : ∃ m : ℕ, m ≤ 20063 ∧ Nat.Prime (20063 - m) ∧ Nat.Prime (20063 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20064 : ∃ m : ℕ, m ≤ 20064 ∧ Nat.Prime (20064 - m) ∧ Nat.Prime (20064 + m) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20065 : ∃ m : ℕ, m ≤ 20065 ∧ Nat.Prime (20065 - m) ∧ Nat.Prime (20065 + m) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20066 : ∃ m : ℕ, m ≤ 20066 ∧ Nat.Prime (20066 - m) ∧ Nat.Prime (20066 + m) :=
  ⟨117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20067 : ∃ m : ℕ, m ≤ 20067 ∧ Nat.Prime (20067 - m) ∧ Nat.Prime (20067 + m) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20068 : ∃ m : ℕ, m ≤ 20068 ∧ Nat.Prime (20068 - m) ∧ Nat.Prime (20068 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20069 : ∃ m : ℕ, m ≤ 20069 ∧ Nat.Prime (20069 - m) ∧ Nat.Prime (20069 + m) :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20070 : ∃ m : ℕ, m ≤ 20070 ∧ Nat.Prime (20070 - m) ∧ Nat.Prime (20070 + m) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20071 : ∃ m : ℕ, m ≤ 20071 ∧ Nat.Prime (20071 - m) ∧ Nat.Prime (20071 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20072 : ∃ m : ℕ, m ≤ 20072 ∧ Nat.Prime (20072 - m) ∧ Nat.Prime (20072 + m) :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20073 : ∃ m : ℕ, m ≤ 20073 ∧ Nat.Prime (20073 - m) ∧ Nat.Prime (20073 + m) :=
  ⟨44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20074 : ∃ m : ℕ, m ≤ 20074 ∧ Nat.Prime (20074 - m) ∧ Nat.Prime (20074 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20075 : ∃ m : ℕ, m ≤ 20075 ∧ Nat.Prime (20075 - m) ∧ Nat.Prime (20075 + m) :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20076 : ∃ m : ℕ, m ≤ 20076 ∧ Nat.Prime (20076 - m) ∧ Nat.Prime (20076 + m) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20077 : ∃ m : ℕ, m ≤ 20077 ∧ Nat.Prime (20077 - m) ∧ Nat.Prime (20077 + m) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20078 : ∃ m : ℕ, m ≤ 20078 ∧ Nat.Prime (20078 - m) ∧ Nat.Prime (20078 + m) :=
  ⟨99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20079 : ∃ m : ℕ, m ≤ 20079 ∧ Nat.Prime (20079 - m) ∧ Nat.Prime (20079 + m) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20080 : ∃ m : ℕ, m ≤ 20080 ∧ Nat.Prime (20080 - m) ∧ Nat.Prime (20080 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20081 : ∃ m : ℕ, m ≤ 20081 ∧ Nat.Prime (20081 - m) ∧ Nat.Prime (20081 + m) :=
  ⟨102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20082 : ∃ m : ℕ, m ≤ 20082 ∧ Nat.Prime (20082 - m) ∧ Nat.Prime (20082 + m) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20083 : ∃ m : ℕ, m ≤ 20083 ∧ Nat.Prime (20083 - m) ∧ Nat.Prime (20083 + m) :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20084 : ∃ m : ℕ, m ≤ 20084 ∧ Nat.Prime (20084 - m) ∧ Nat.Prime (20084 + m) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20085 : ∃ m : ℕ, m ≤ 20085 ∧ Nat.Prime (20085 - m) ∧ Nat.Prime (20085 + m) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20086 : ∃ m : ℕ, m ≤ 20086 ∧ Nat.Prime (20086 - m) ∧ Nat.Prime (20086 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20087 : ∃ m : ℕ, m ≤ 20087 ∧ Nat.Prime (20087 - m) ∧ Nat.Prime (20087 + m) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20088 : ∃ m : ℕ, m ≤ 20088 ∧ Nat.Prime (20088 - m) ∧ Nat.Prime (20088 + m) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20089 : ∃ m : ℕ, m ≤ 20089 ∧ Nat.Prime (20089 - m) ∧ Nat.Prime (20089 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20090 : ∃ m : ℕ, m ≤ 20090 ∧ Nat.Prime (20090 - m) ∧ Nat.Prime (20090 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20091 : ∃ m : ℕ, m ≤ 20091 ∧ Nat.Prime (20091 - m) ∧ Nat.Prime (20091 + m) :=
  ⟨70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20092 : ∃ m : ℕ, m ≤ 20092 ∧ Nat.Prime (20092 - m) ∧ Nat.Prime (20092 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20093 : ∃ m : ℕ, m ≤ 20093 ∧ Nat.Prime (20093 - m) ∧ Nat.Prime (20093 + m) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20094 : ∃ m : ℕ, m ≤ 20094 ∧ Nat.Prime (20094 - m) ∧ Nat.Prime (20094 + m) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20095 : ∃ m : ℕ, m ≤ 20095 ∧ Nat.Prime (20095 - m) ∧ Nat.Prime (20095 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20096 : ∃ m : ℕ, m ≤ 20096 ∧ Nat.Prime (20096 - m) ∧ Nat.Prime (20096 + m) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20097 : ∃ m : ℕ, m ≤ 20097 ∧ Nat.Prime (20097 - m) ∧ Nat.Prime (20097 + m) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20098 : ∃ m : ℕ, m ≤ 20098 ∧ Nat.Prime (20098 - m) ∧ Nat.Prime (20098 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20099 : ∃ m : ℕ, m ≤ 20099 ∧ Nat.Prime (20099 - m) ∧ Nat.Prime (20099 + m) :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20100 : ∃ m : ℕ, m ≤ 20100 ∧ Nat.Prime (20100 - m) ∧ Nat.Prime (20100 + m) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20101 : ∃ m : ℕ, m ≤ 20101 ∧ Nat.Prime (20101 - m) ∧ Nat.Prime (20101 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20102 : ∃ m : ℕ, m ≤ 20102 ∧ Nat.Prime (20102 - m) ∧ Nat.Prime (20102 + m) :=
  ⟨81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20103 : ∃ m : ℕ, m ≤ 20103 ∧ Nat.Prime (20103 - m) ∧ Nat.Prime (20103 + m) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20104 : ∃ m : ℕ, m ≤ 20104 ∧ Nat.Prime (20104 - m) ∧ Nat.Prime (20104 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20105 : ∃ m : ℕ, m ≤ 20105 ∧ Nat.Prime (20105 - m) ∧ Nat.Prime (20105 + m) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20106 : ∃ m : ℕ, m ≤ 20106 ∧ Nat.Prime (20106 - m) ∧ Nat.Prime (20106 + m) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20107 : ∃ m : ℕ, m ≤ 20107 ∧ Nat.Prime (20107 - m) ∧ Nat.Prime (20107 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20108 : ∃ m : ℕ, m ≤ 20108 ∧ Nat.Prime (20108 - m) ∧ Nat.Prime (20108 + m) :=
  ⟨111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20109 : ∃ m : ℕ, m ≤ 20109 ∧ Nat.Prime (20109 - m) ∧ Nat.Prime (20109 + m) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20110 : ∃ m : ℕ, m ≤ 20110 ∧ Nat.Prime (20110 - m) ∧ Nat.Prime (20110 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20111 : ∃ m : ℕ, m ≤ 20111 ∧ Nat.Prime (20111 - m) ∧ Nat.Prime (20111 + m) :=
  ⟨90, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20112 : ∃ m : ℕ, m ≤ 20112 ∧ Nat.Prime (20112 - m) ∧ Nat.Prime (20112 + m) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20113 : ∃ m : ℕ, m ≤ 20113 ∧ Nat.Prime (20113 - m) ∧ Nat.Prime (20113 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20114 : ∃ m : ℕ, m ≤ 20114 ∧ Nat.Prime (20114 - m) ∧ Nat.Prime (20114 + m) :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20115 : ∃ m : ℕ, m ≤ 20115 ∧ Nat.Prime (20115 - m) ∧ Nat.Prime (20115 + m) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20116 : ∃ m : ℕ, m ≤ 20116 ∧ Nat.Prime (20116 - m) ∧ Nat.Prime (20116 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20117 : ∃ m : ℕ, m ≤ 20117 ∧ Nat.Prime (20117 - m) ∧ Nat.Prime (20117 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20118 : ∃ m : ℕ, m ≤ 20118 ∧ Nat.Prime (20118 - m) ∧ Nat.Prime (20118 + m) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20119 : ∃ m : ℕ, m ≤ 20119 ∧ Nat.Prime (20119 - m) ∧ Nat.Prime (20119 + m) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20120 : ∃ m : ℕ, m ≤ 20120 ∧ Nat.Prime (20120 - m) ∧ Nat.Prime (20120 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20121 : ∃ m : ℕ, m ≤ 20121 ∧ Nat.Prime (20121 - m) ∧ Nat.Prime (20121 + m) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20122 : ∃ m : ℕ, m ≤ 20122 ∧ Nat.Prime (20122 - m) ∧ Nat.Prime (20122 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20123 : ∃ m : ℕ, m ≤ 20123 ∧ Nat.Prime (20123 - m) ∧ Nat.Prime (20123 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20124 : ∃ m : ℕ, m ≤ 20124 ∧ Nat.Prime (20124 - m) ∧ Nat.Prime (20124 + m) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20125 : ∃ m : ℕ, m ≤ 20125 ∧ Nat.Prime (20125 - m) ∧ Nat.Prime (20125 + m) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20126 : ∃ m : ℕ, m ≤ 20126 ∧ Nat.Prime (20126 - m) ∧ Nat.Prime (20126 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20127 : ∃ m : ℕ, m ≤ 20127 ∧ Nat.Prime (20127 - m) ∧ Nat.Prime (20127 + m) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20128 : ∃ m : ℕ, m ≤ 20128 ∧ Nat.Prime (20128 - m) ∧ Nat.Prime (20128 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20129 : ∃ m : ℕ, m ≤ 20129 ∧ Nat.Prime (20129 - m) ∧ Nat.Prime (20129 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20130 : ∃ m : ℕ, m ≤ 20130 ∧ Nat.Prime (20130 - m) ∧ Nat.Prime (20130 + m) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20131 : ∃ m : ℕ, m ≤ 20131 ∧ Nat.Prime (20131 - m) ∧ Nat.Prime (20131 + m) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20132 : ∃ m : ℕ, m ≤ 20132 ∧ Nat.Prime (20132 - m) ∧ Nat.Prime (20132 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20133 : ∃ m : ℕ, m ≤ 20133 ∧ Nat.Prime (20133 - m) ∧ Nat.Prime (20133 + m) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20134 : ∃ m : ℕ, m ≤ 20134 ∧ Nat.Prime (20134 - m) ∧ Nat.Prime (20134 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20135 : ∃ m : ℕ, m ≤ 20135 ∧ Nat.Prime (20135 - m) ∧ Nat.Prime (20135 + m) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20136 : ∃ m : ℕ, m ≤ 20136 ∧ Nat.Prime (20136 - m) ∧ Nat.Prime (20136 + m) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20137 : ∃ m : ℕ, m ≤ 20137 ∧ Nat.Prime (20137 - m) ∧ Nat.Prime (20137 + m) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20138 : ∃ m : ℕ, m ≤ 20138 ∧ Nat.Prime (20138 - m) ∧ Nat.Prime (20138 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20139 : ∃ m : ℕ, m ≤ 20139 ∧ Nat.Prime (20139 - m) ∧ Nat.Prime (20139 + m) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20140 : ∃ m : ℕ, m ≤ 20140 ∧ Nat.Prime (20140 - m) ∧ Nat.Prime (20140 + m) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20141 : ∃ m : ℕ, m ≤ 20141 ∧ Nat.Prime (20141 - m) ∧ Nat.Prime (20141 + m) :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20142 : ∃ m : ℕ, m ≤ 20142 ∧ Nat.Prime (20142 - m) ∧ Nat.Prime (20142 + m) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20143 : ∃ m : ℕ, m ≤ 20143 ∧ Nat.Prime (20143 - m) ∧ Nat.Prime (20143 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20144 : ∃ m : ℕ, m ≤ 20144 ∧ Nat.Prime (20144 - m) ∧ Nat.Prime (20144 + m) :=
  ⟨153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20145 : ∃ m : ℕ, m ≤ 20145 ∧ Nat.Prime (20145 - m) ∧ Nat.Prime (20145 + m) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20146 : ∃ m : ℕ, m ≤ 20146 ∧ Nat.Prime (20146 - m) ∧ Nat.Prime (20146 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20147 : ∃ m : ℕ, m ≤ 20147 ∧ Nat.Prime (20147 - m) ∧ Nat.Prime (20147 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20148 : ∃ m : ℕ, m ≤ 20148 ∧ Nat.Prime (20148 - m) ∧ Nat.Prime (20148 + m) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20149 : ∃ m : ℕ, m ≤ 20149 ∧ Nat.Prime (20149 - m) ∧ Nat.Prime (20149 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20150 : ∃ m : ℕ, m ≤ 20150 ∧ Nat.Prime (20150 - m) ∧ Nat.Prime (20150 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_20001_20020 (n : ℕ) (hlo : 20001 ≤ n) (hhi : n ≤ 20020) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_20001
  · exact exists_20002
  · exact exists_20003
  · exact exists_20004
  · exact exists_20005
  · exact exists_20006
  · exact exists_20007
  · exact exists_20008
  · exact exists_20009
  · exact exists_20010
  · exact exists_20011
  · exact exists_20012
  · exact exists_20013
  · exact exists_20014
  · exact exists_20015
  · exact exists_20016
  · exact exists_20017
  · exact exists_20018
  · exact exists_20019
  · exact exists_20020
private theorem exists_block_20021_20040 (n : ℕ) (hlo : 20021 ≤ n) (hhi : n ≤ 20040) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_20021
  · exact exists_20022
  · exact exists_20023
  · exact exists_20024
  · exact exists_20025
  · exact exists_20026
  · exact exists_20027
  · exact exists_20028
  · exact exists_20029
  · exact exists_20030
  · exact exists_20031
  · exact exists_20032
  · exact exists_20033
  · exact exists_20034
  · exact exists_20035
  · exact exists_20036
  · exact exists_20037
  · exact exists_20038
  · exact exists_20039
  · exact exists_20040
private theorem exists_block_20041_20060 (n : ℕ) (hlo : 20041 ≤ n) (hhi : n ≤ 20060) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_20041
  · exact exists_20042
  · exact exists_20043
  · exact exists_20044
  · exact exists_20045
  · exact exists_20046
  · exact exists_20047
  · exact exists_20048
  · exact exists_20049
  · exact exists_20050
  · exact exists_20051
  · exact exists_20052
  · exact exists_20053
  · exact exists_20054
  · exact exists_20055
  · exact exists_20056
  · exact exists_20057
  · exact exists_20058
  · exact exists_20059
  · exact exists_20060
private theorem exists_block_20061_20080 (n : ℕ) (hlo : 20061 ≤ n) (hhi : n ≤ 20080) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_20061
  · exact exists_20062
  · exact exists_20063
  · exact exists_20064
  · exact exists_20065
  · exact exists_20066
  · exact exists_20067
  · exact exists_20068
  · exact exists_20069
  · exact exists_20070
  · exact exists_20071
  · exact exists_20072
  · exact exists_20073
  · exact exists_20074
  · exact exists_20075
  · exact exists_20076
  · exact exists_20077
  · exact exists_20078
  · exact exists_20079
  · exact exists_20080
private theorem exists_block_20081_20100 (n : ℕ) (hlo : 20081 ≤ n) (hhi : n ≤ 20100) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_20081
  · exact exists_20082
  · exact exists_20083
  · exact exists_20084
  · exact exists_20085
  · exact exists_20086
  · exact exists_20087
  · exact exists_20088
  · exact exists_20089
  · exact exists_20090
  · exact exists_20091
  · exact exists_20092
  · exact exists_20093
  · exact exists_20094
  · exact exists_20095
  · exact exists_20096
  · exact exists_20097
  · exact exists_20098
  · exact exists_20099
  · exact exists_20100
private theorem exists_block_20101_20120 (n : ℕ) (hlo : 20101 ≤ n) (hhi : n ≤ 20120) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_20101
  · exact exists_20102
  · exact exists_20103
  · exact exists_20104
  · exact exists_20105
  · exact exists_20106
  · exact exists_20107
  · exact exists_20108
  · exact exists_20109
  · exact exists_20110
  · exact exists_20111
  · exact exists_20112
  · exact exists_20113
  · exact exists_20114
  · exact exists_20115
  · exact exists_20116
  · exact exists_20117
  · exact exists_20118
  · exact exists_20119
  · exact exists_20120
private theorem exists_block_20121_20140 (n : ℕ) (hlo : 20121 ≤ n) (hhi : n ≤ 20140) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_20121
  · exact exists_20122
  · exact exists_20123
  · exact exists_20124
  · exact exists_20125
  · exact exists_20126
  · exact exists_20127
  · exact exists_20128
  · exact exists_20129
  · exact exists_20130
  · exact exists_20131
  · exact exists_20132
  · exact exists_20133
  · exact exists_20134
  · exact exists_20135
  · exact exists_20136
  · exact exists_20137
  · exact exists_20138
  · exact exists_20139
  · exact exists_20140
private theorem exists_block_20141_20150 (n : ℕ) (hlo : 20141 ≤ n) (hhi : n ≤ 20150) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_20141
  · exact exists_20142
  · exact exists_20143
  · exact exists_20144
  · exact exists_20145
  · exact exists_20146
  · exact exists_20147
  · exact exists_20148
  · exact exists_20149
  · exact exists_20150

private theorem exists_of_range (n : ℕ) (hn : 20000 < n) (hN : n ≤ 20150) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  rcases Nat.lt_or_ge n 20021 with h20021 | h20021
  · exact exists_block_20001_20020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h20021)
  rcases Nat.lt_or_ge n 20041 with h20041 | h20041
  · exact exists_block_20021_20040 n h20021 (Nat.lt_succ_iff.mp h20041)
  rcases Nat.lt_or_ge n 20061 with h20061 | h20061
  · exact exists_block_20041_20060 n h20041 (Nat.lt_succ_iff.mp h20061)
  rcases Nat.lt_or_ge n 20081 with h20081 | h20081
  · exact exists_block_20061_20080 n h20061 (Nat.lt_succ_iff.mp h20081)
  rcases Nat.lt_or_ge n 20101 with h20101 | h20101
  · exact exists_block_20081_20100 n h20081 (Nat.lt_succ_iff.mp h20101)
  rcases Nat.lt_or_ge n 20121 with h20121 | h20121
  · exact exists_block_20101_20120 n h20101 (Nat.lt_succ_iff.mp h20121)
  rcases Nat.lt_or_ge n 20141 with h20141 | h20141
  · exact exists_block_20121_20140 n h20121 (Nat.lt_succ_iff.mp h20141)
  exact exists_block_20141_20150 n h20141 hN

def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 20150 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

def H2 : Prop :=
  ∀ n : ℕ, 20150 < n → 2 ≤ n → Even n → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a047949_R2.H2 := by
  intro h1 h2 n h2n hn hp
  rcases Nat.lt_or_ge 20150 n with h | h
  · exact h2 n h h2n hp
  · exact h1 n hn h

end OMA.R_oeis_a047949_R2_H2_R1
