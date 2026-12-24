import OMAReductions.R_OeisA262781_conjecture_2_R2_H2_R1
import Mathlib

/-
  Every n with 5948 < n ≤ 6098 satisfies the leftover claim H1 of OeisA262781.conjecture_2.R2.H2.R1, by explicit witnesses.
  The leftover is every n > 6098.
-/

namespace OMA.R_OeisA262781_conjecture_2_R2_H2_R1_H1_R1

private theorem exists_5949 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5949 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 39, 67, by norm_num, by decide⟩
private theorem exists_5950 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5950 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 68, 66, by norm_num, by decide⟩
private theorem exists_5951 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5951 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 5, by norm_num, by decide⟩
private theorem exists_5952 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5952 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 76, 13, by norm_num, by decide⟩
private theorem exists_5953 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5953 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨17, by norm_num, 71, 40, by norm_num, by decide⟩
private theorem exists_5954 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5954 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 72, 48, by norm_num, by decide⟩
private theorem exists_5955 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5955 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 65, 72, by norm_num, by decide⟩
private theorem exists_5956 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5956 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 76, 20, by norm_num, by decide⟩
private theorem exists_5957 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5957 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 77, 4, by norm_num, by decide⟩
private theorem exists_5958 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5958 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 68, 37, by norm_num, by decide⟩
private theorem exists_5959 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5959 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 65, 72, by norm_num, by decide⟩
private theorem exists_5960 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5960 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨17, by norm_num, 66, 37, by norm_num, by decide⟩
private theorem exists_5961 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5961 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 77, 6, by norm_num, by decide⟩
private theorem exists_5962 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5962 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 68, 37, by norm_num, by decide⟩
private theorem exists_5963 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5963 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 8, by norm_num, by decide⟩
private theorem exists_5964 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5964 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 74, 27, by norm_num, by decide⟩
private theorem exists_5965 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5965 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨13, by norm_num, 71, 48, by norm_num, by decide⟩
private theorem exists_5966 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5966 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 48, 61, by norm_num, by decide⟩
private theorem exists_5967 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5967 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 77, 8, by norm_num, by decide⟩
private theorem exists_5968 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5968 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 74, 27, by norm_num, by decide⟩
private theorem exists_5969 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5969 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 75, 19, by norm_num, by decide⟩
private theorem exists_5970 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5970 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 76, 24, by norm_num, by decide⟩
private theorem exists_5971 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5971 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 10, by norm_num, by decide⟩
private theorem exists_5972 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5972 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 72, 48, by norm_num, by decide⟩
private theorem exists_5973 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5973 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 7, by norm_num, by decide⟩
private theorem exists_5974 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5974 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 76, 24, by norm_num, by decide⟩
private theorem exists_5975 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5975 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 77, 10, by norm_num, by decide⟩
private theorem exists_5976 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5976 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 68, 37, by norm_num, by decide⟩
private theorem exists_5977 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5977 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 77, 7, by norm_num, by decide⟩
private theorem exists_5978 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5978 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 74, 25, by norm_num, by decide⟩
private theorem exists_5979 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5979 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 12, by norm_num, by decide⟩
private theorem exists_5980 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5980 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨11, by norm_num, 30, 71, by norm_num, by decide⟩
private theorem exists_5981 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5981 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 77, 8, by norm_num, by decide⟩
private theorem exists_5982 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5982 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 74, 42, by norm_num, by decide⟩
private theorem exists_5983 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5983 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 77, 12, by norm_num, by decide⟩
private theorem exists_5984 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5984 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 74, 23, by norm_num, by decide⟩
private theorem exists_5985 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5985 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 9, by norm_num, by decide⟩
private theorem exists_5986 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5986 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 74, 42, by norm_num, by decide⟩
private theorem exists_5987 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5987 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 27, 73, by norm_num, by decide⟩
private theorem exists_5988 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5988 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 74, 23, by norm_num, by decide⟩
private theorem exists_5989 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5989 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 77, 9, by norm_num, by decide⟩
private theorem exists_5990 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5990 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 74, 32, by norm_num, by decide⟩
private theorem exists_5991 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5991 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 73, 33, by norm_num, by decide⟩
private theorem exists_5992 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5992 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨13, by norm_num, 70, 39, by norm_num, by decide⟩
private theorem exists_5993 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5993 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨11, by norm_num, 61, 47, by norm_num, by decide⟩
private theorem exists_5994 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5994 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 74, 32, by norm_num, by decide⟩
private theorem exists_5995 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5995 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 73, 33, by norm_num, by decide⟩
private theorem exists_5996 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5996 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 32, 71, by norm_num, by decide⟩
private theorem exists_5997 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5997 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 77, 12, by norm_num, by decide⟩
private theorem exists_5998 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5998 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 76, 22, by norm_num, by decide⟩
private theorem exists_5999 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 5999 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨19, by norm_num, 75, 8, by norm_num, by decide⟩
private theorem exists_6000 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6000 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 32, 71, by norm_num, by decide⟩
private theorem exists_6001 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6001 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨13, by norm_num, 75, 22, by norm_num, by decide⟩
private theorem exists_6002 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6002 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 76, 22, by norm_num, by decide⟩
private theorem exists_6003 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6003 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 71, 60, by norm_num, by decide⟩
private theorem exists_6004 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6004 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨7, by norm_num, 74, 27, by norm_num, by decide⟩
private theorem exists_6005 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6005 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 27, 73, by norm_num, by decide⟩
private theorem exists_6006 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6006 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨7, by norm_num, 48, 61, by norm_num, by decide⟩
private theorem exists_6007 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6007 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 57, 53, by norm_num, by decide⟩
private theorem exists_6008 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6008 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 62, 47, by norm_num, by decide⟩
private theorem exists_6009 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6009 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 73, 33, by norm_num, by decide⟩
private theorem exists_6010 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6010 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨7, by norm_num, 76, 24, by norm_num, by decide⟩
private theorem exists_6011 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6011 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 69, 52, by norm_num, by decide⟩
private theorem exists_6012 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6012 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 62, 47, by norm_num, by decide⟩
private theorem exists_6013 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6013 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨7, by norm_num, 77, 7, by norm_num, by decide⟩
private theorem exists_6014 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6014 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 32, 71, by norm_num, by decide⟩
private theorem exists_6015 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6015 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 14, by norm_num, by decide⟩
private theorem exists_6016 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6016 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 76, 22, by norm_num, by decide⟩
private theorem exists_6017 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6017 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨17, by norm_num, 75, 15, by norm_num, by decide⟩
private theorem exists_6018 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6018 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 76, 30, by norm_num, by decide⟩
private theorem exists_6019 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6019 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 63, 64, by norm_num, by decide⟩
private theorem exists_6020 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6020 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨17, by norm_num, 74, 17, by norm_num, by decide⟩
private theorem exists_6021 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6021 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 71, 60, by norm_num, by decide⟩
private theorem exists_6022 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6022 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 74, 34, by norm_num, by decide⟩
private theorem exists_6023 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6023 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 63, 57, by norm_num, by decide⟩
private theorem exists_6024 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6024 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 40, 67, by norm_num, by decide⟩
private theorem exists_6025 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6025 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 51, 59, by norm_num, by decide⟩
private theorem exists_6026 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6026 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 72, 35, by norm_num, by decide⟩
private theorem exists_6027 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6027 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 55, 75, by norm_num, by decide⟩
private theorem exists_6028 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6028 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 40, 67, by norm_num, by decide⟩
private theorem exists_6029 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6029 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 63, 49, by norm_num, by decide⟩
private theorem exists_6030 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6030 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 76, 21, by norm_num, by decide⟩
private theorem exists_6031 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6031 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 55, 75, by norm_num, by decide⟩
private theorem exists_6032 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6032 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨11, by norm_num, 50, 59, by norm_num, by decide⟩
private theorem exists_6033 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6033 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 65, 43, by norm_num, by decide⟩
private theorem exists_6034 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6034 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 76, 21, by norm_num, by decide⟩
private theorem exists_6035 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6035 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨23, by norm_num, 69, 48, by norm_num, by decide⟩
private theorem exists_6036 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6036 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 76, 30, by norm_num, by decide⟩
private theorem exists_6037 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6037 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 65, 43, by norm_num, by decide⟩
private theorem exists_6038 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6038 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 54, 65, by norm_num, by decide⟩
private theorem exists_6039 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6039 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 18, by norm_num, by decide⟩
private theorem exists_6040 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6040 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 74, 34, by norm_num, by decide⟩
private theorem exists_6041 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6041 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 11, by norm_num, by decide⟩
private theorem exists_6042 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6042 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 28, 73, by norm_num, by decide⟩
private theorem exists_6043 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6043 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 71, 50, by norm_num, by decide⟩
private theorem exists_6044 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6044 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 72, 35, by norm_num, by decide⟩
private theorem exists_6045 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6045 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 77, 11, by norm_num, by decide⟩
private theorem exists_6046 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6046 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 62, 55, by norm_num, by decide⟩
private theorem exists_6047 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6047 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 71, 50, by norm_num, by decide⟩
private theorem exists_6048 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6048 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 76, 21, by norm_num, by decide⟩
private theorem exists_6049 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6049 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨17, by norm_num, 76, 1, by norm_num, by decide⟩
private theorem exists_6050 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6050 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 76, 17, by norm_num, by decide⟩
private theorem exists_6051 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6051 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 15, by norm_num, by decide⟩
private theorem exists_6052 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6052 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨13, by norm_num, 76, 15, by norm_num, by decide⟩
private theorem exists_6053 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6053 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨11, by norm_num, 39, 67, by norm_num, by decide⟩
private theorem exists_6054 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6054 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 76, 17, by norm_num, by decide⟩
private theorem exists_6055 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6055 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 71, 46, by norm_num, by decide⟩
private theorem exists_6056 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6056 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 54, 65, by norm_num, by decide⟩
private theorem exists_6057 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6057 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 77, 18, by norm_num, by decide⟩
private theorem exists_6058 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6058 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨7, by norm_num, 76, 30, by norm_num, by decide⟩
private theorem exists_6059 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6059 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 16, by norm_num, by decide⟩
private theorem exists_6060 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6060 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 28, 73, by norm_num, by decide⟩
private theorem exists_6061 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6061 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 33, 71, by norm_num, by decide⟩
private theorem exists_6062 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6062 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨7, by norm_num, 74, 34, by norm_num, by decide⟩
private theorem exists_6063 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6063 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 49, 61, by norm_num, by decide⟩
private theorem exists_6064 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6064 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 62, 55, by norm_num, by decide⟩
private theorem exists_6065 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6065 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 33, 71, by norm_num, by decide⟩
private theorem exists_6066 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6066 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 72, 44, by norm_num, by decide⟩
private theorem exists_6067 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6067 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 49, 61, by norm_num, by decide⟩
private theorem exists_6068 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6068 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 76, 17, by norm_num, by decide⟩
private theorem exists_6069 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6069 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 77, 15, by norm_num, by decide⟩
private theorem exists_6070 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6070 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 72, 44, by norm_num, by decide⟩
private theorem exists_6071 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6071 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨11, by norm_num, 77, 8, by norm_num, by decide⟩
private theorem exists_6072 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6072 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨11, by norm_num, 74, 27, by norm_num, by decide⟩
private theorem exists_6073 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6073 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 71, 46, by norm_num, by decide⟩
private theorem exists_6074 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6074 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨11, by norm_num, 48, 61, by norm_num, by decide⟩
private theorem exists_6075 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6075 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨19, by norm_num, 75, 18, by norm_num, by decide⟩
private theorem exists_6076 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6076 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨29, by norm_num, 68, 40, by norm_num, by decide⟩
private theorem exists_6077 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6077 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 77, 16, by norm_num, by decide⟩
private theorem exists_6078 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6078 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨7, by norm_num, 54, 65, by norm_num, by decide⟩
private theorem exists_6079 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6079 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 33, 71, by norm_num, by decide⟩
private theorem exists_6080 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6080 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨17, by norm_num, 76, 8, by norm_num, by decide⟩
private theorem exists_6081 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6081 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 49, 61, by norm_num, by decide⟩
private theorem exists_6082 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6082 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨7, by norm_num, 28, 73, by norm_num, by decide⟩
private theorem exists_6083 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6083 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 69, 66, by norm_num, by decide⟩
private theorem exists_6084 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6084 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨5, by norm_num, 72, 44, by norm_num, by decide⟩
private theorem exists_6085 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6085 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨13, by norm_num, 53, 65, by norm_num, by decide⟩
private theorem exists_6086 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6086 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 66, 72, by norm_num, by decide⟩
private theorem exists_6087 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6087 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 78, 1, by norm_num, by decide⟩
private theorem exists_6088 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6088 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 78, 2, by norm_num, by decide⟩
private theorem exists_6089 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6089 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨17, by norm_num, 75, 24, by norm_num, by decide⟩
private theorem exists_6090 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6090 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 76, 26, by norm_num, by decide⟩
private theorem exists_6091 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6091 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 77, 20, by norm_num, by decide⟩
private theorem exists_6092 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6092 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 78, 3, by norm_num, by decide⟩
private theorem exists_6093 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6093 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨11, by norm_num, 77, 9, by norm_num, by decide⟩
private theorem exists_6094 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6094 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 78, 4, by norm_num, by decide⟩
private theorem exists_6095 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6095 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 69, 37, by norm_num, by decide⟩
private theorem exists_6096 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6096 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨3, by norm_num, 78, 3, by norm_num, by decide⟩
private theorem exists_6097 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6097 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨13, by norm_num, 77, 6, by norm_num, by decide⟩
private theorem exists_6098 :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ 6098 = p * (p - 1) + (x ^ 2 + z * z.totient) :=
  ⟨2, by norm_num, 78, 6, by norm_num, by decide⟩
private theorem exists_block_5949_5968 (n : ℕ) (hlo : 5949 ≤ n) (hhi : n ≤ 5968) :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient) := by
  interval_cases n
  · exact exists_5949
  · exact exists_5950
  · exact exists_5951
  · exact exists_5952
  · exact exists_5953
  · exact exists_5954
  · exact exists_5955
  · exact exists_5956
  · exact exists_5957
  · exact exists_5958
  · exact exists_5959
  · exact exists_5960
  · exact exists_5961
  · exact exists_5962
  · exact exists_5963
  · exact exists_5964
  · exact exists_5965
  · exact exists_5966
  · exact exists_5967
  · exact exists_5968
private theorem exists_block_5969_5988 (n : ℕ) (hlo : 5969 ≤ n) (hhi : n ≤ 5988) :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient) := by
  interval_cases n
  · exact exists_5969
  · exact exists_5970
  · exact exists_5971
  · exact exists_5972
  · exact exists_5973
  · exact exists_5974
  · exact exists_5975
  · exact exists_5976
  · exact exists_5977
  · exact exists_5978
  · exact exists_5979
  · exact exists_5980
  · exact exists_5981
  · exact exists_5982
  · exact exists_5983
  · exact exists_5984
  · exact exists_5985
  · exact exists_5986
  · exact exists_5987
  · exact exists_5988
private theorem exists_block_5989_6008 (n : ℕ) (hlo : 5989 ≤ n) (hhi : n ≤ 6008) :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient) := by
  interval_cases n
  · exact exists_5989
  · exact exists_5990
  · exact exists_5991
  · exact exists_5992
  · exact exists_5993
  · exact exists_5994
  · exact exists_5995
  · exact exists_5996
  · exact exists_5997
  · exact exists_5998
  · exact exists_5999
  · exact exists_6000
  · exact exists_6001
  · exact exists_6002
  · exact exists_6003
  · exact exists_6004
  · exact exists_6005
  · exact exists_6006
  · exact exists_6007
  · exact exists_6008
private theorem exists_block_6009_6028 (n : ℕ) (hlo : 6009 ≤ n) (hhi : n ≤ 6028) :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient) := by
  interval_cases n
  · exact exists_6009
  · exact exists_6010
  · exact exists_6011
  · exact exists_6012
  · exact exists_6013
  · exact exists_6014
  · exact exists_6015
  · exact exists_6016
  · exact exists_6017
  · exact exists_6018
  · exact exists_6019
  · exact exists_6020
  · exact exists_6021
  · exact exists_6022
  · exact exists_6023
  · exact exists_6024
  · exact exists_6025
  · exact exists_6026
  · exact exists_6027
  · exact exists_6028
private theorem exists_block_6029_6048 (n : ℕ) (hlo : 6029 ≤ n) (hhi : n ≤ 6048) :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient) := by
  interval_cases n
  · exact exists_6029
  · exact exists_6030
  · exact exists_6031
  · exact exists_6032
  · exact exists_6033
  · exact exists_6034
  · exact exists_6035
  · exact exists_6036
  · exact exists_6037
  · exact exists_6038
  · exact exists_6039
  · exact exists_6040
  · exact exists_6041
  · exact exists_6042
  · exact exists_6043
  · exact exists_6044
  · exact exists_6045
  · exact exists_6046
  · exact exists_6047
  · exact exists_6048
private theorem exists_block_6049_6068 (n : ℕ) (hlo : 6049 ≤ n) (hhi : n ≤ 6068) :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient) := by
  interval_cases n
  · exact exists_6049
  · exact exists_6050
  · exact exists_6051
  · exact exists_6052
  · exact exists_6053
  · exact exists_6054
  · exact exists_6055
  · exact exists_6056
  · exact exists_6057
  · exact exists_6058
  · exact exists_6059
  · exact exists_6060
  · exact exists_6061
  · exact exists_6062
  · exact exists_6063
  · exact exists_6064
  · exact exists_6065
  · exact exists_6066
  · exact exists_6067
  · exact exists_6068
private theorem exists_block_6069_6088 (n : ℕ) (hlo : 6069 ≤ n) (hhi : n ≤ 6088) :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient) := by
  interval_cases n
  · exact exists_6069
  · exact exists_6070
  · exact exists_6071
  · exact exists_6072
  · exact exists_6073
  · exact exists_6074
  · exact exists_6075
  · exact exists_6076
  · exact exists_6077
  · exact exists_6078
  · exact exists_6079
  · exact exists_6080
  · exact exists_6081
  · exact exists_6082
  · exact exists_6083
  · exact exists_6084
  · exact exists_6085
  · exact exists_6086
  · exact exists_6087
  · exact exists_6088
private theorem exists_block_6089_6098 (n : ℕ) (hlo : 6089 ≤ n) (hhi : n ≤ 6098) :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient) := by
  interval_cases n
  · exact exists_6089
  · exact exists_6090
  · exact exists_6091
  · exact exists_6092
  · exact exists_6093
  · exact exists_6094
  · exact exists_6095
  · exact exists_6096
  · exact exists_6097
  · exact exists_6098

private theorem exists_of_range (n : ℕ) (hn : 5948 < n) (hN : n ≤ 6098) :
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient) := by
  rcases Nat.lt_or_ge n 5969 with h5969 | h5969
  · exact exists_block_5949_5968 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5969)
  rcases Nat.lt_or_ge n 5989 with h5989 | h5989
  · exact exists_block_5969_5988 n h5969 (Nat.lt_succ_iff.mp h5989)
  rcases Nat.lt_or_ge n 6009 with h6009 | h6009
  · exact exists_block_5989_6008 n h5989 (Nat.lt_succ_iff.mp h6009)
  rcases Nat.lt_or_ge n 6029 with h6029 | h6029
  · exact exists_block_6009_6028 n h6009 (Nat.lt_succ_iff.mp h6029)
  rcases Nat.lt_or_ge n 6049 with h6049 | h6049
  · exact exists_block_6029_6048 n h6029 (Nat.lt_succ_iff.mp h6049)
  rcases Nat.lt_or_ge n 6069 with h6069 | h6069
  · exact exists_block_6049_6068 n h6049 (Nat.lt_succ_iff.mp h6069)
  rcases Nat.lt_or_ge n 6089 with h6089 | h6089
  · exact exists_block_6069_6088 n h6069 (Nat.lt_succ_iff.mp h6089)
  exact exists_block_6089_6098 n h6089 hN

def H1 : Prop :=
  ∀ n : ℕ, 5948 < n → n ≤ 6098 →
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)

def H2 : Prop :=
  ∀ n : ℕ, 6098 < n →
    ∃ p : ℕ, p.Prime ∧ ∃ x z : ℕ, 0 < z ∧ n = p * (p - 1) + (x ^ 2 + z * z.totient)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA262781_conjecture_2_R2_H2_R1.H1 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 6098 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_OeisA262781_conjecture_2_R2_H2_R1_H1_R1
