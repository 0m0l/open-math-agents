import OMAReductions.R_oeis_a240233_R2
import Mathlib

/-
  Every n with 6001 ≤ n ≤ 6150: some prime p has p + 6n and p + 12n prime.
  The leftover is every n > 6150.
-/

namespace OMA.R_oeis_a240233_R2_H2_R1

private theorem exists_6001 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6001) ∧ Nat.Prime (p + 12 * 6001) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6002 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6002) ∧ Nat.Prime (p + 12 * 6002) :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6003 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6003) ∧ Nat.Prime (p + 12 * 6003) :=
  ⟨191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6004 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6004) ∧ Nat.Prime (p + 12 * 6004) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6005 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6005) ∧ Nat.Prime (p + 12 * 6005) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6006 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6006) ∧ Nat.Prime (p + 12 * 6006) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6007 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6007) ∧ Nat.Prime (p + 12 * 6007) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6008 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6008) ∧ Nat.Prime (p + 12 * 6008) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6009 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6009) ∧ Nat.Prime (p + 12 * 6009) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6010 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6010) ∧ Nat.Prime (p + 12 * 6010) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6011 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6011) ∧ Nat.Prime (p + 12 * 6011) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6012 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6012) ∧ Nat.Prime (p + 12 * 6012) :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6013 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6013) ∧ Nat.Prime (p + 12 * 6013) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6014 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6014) ∧ Nat.Prime (p + 12 * 6014) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6015 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6015) ∧ Nat.Prime (p + 12 * 6015) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6016 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6016) ∧ Nat.Prime (p + 12 * 6016) :=
  ⟨277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6017 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6017) ∧ Nat.Prime (p + 12 * 6017) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6018 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6018) ∧ Nat.Prime (p + 12 * 6018) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6019 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6019) ∧ Nat.Prime (p + 12 * 6019) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6020 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6020) ∧ Nat.Prime (p + 12 * 6020) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6021 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6021) ∧ Nat.Prime (p + 12 * 6021) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6022 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6022) ∧ Nat.Prime (p + 12 * 6022) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6023 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6023) ∧ Nat.Prime (p + 12 * 6023) :=
  ⟨103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6024 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6024) ∧ Nat.Prime (p + 12 * 6024) :=
  ⟨383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6025 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6025) ∧ Nat.Prime (p + 12 * 6025) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6026 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6026) ∧ Nat.Prime (p + 12 * 6026) :=
  ⟨157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6027 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6027) ∧ Nat.Prime (p + 12 * 6027) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6028 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6028) ∧ Nat.Prime (p + 12 * 6028) :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6029 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6029) ∧ Nat.Prime (p + 12 * 6029) :=
  ⟨199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6030 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6030) ∧ Nat.Prime (p + 12 * 6030) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6031 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6031) ∧ Nat.Prime (p + 12 * 6031) :=
  ⟨271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6032 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6032) ∧ Nat.Prime (p + 12 * 6032) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6033 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6033) ∧ Nat.Prime (p + 12 * 6033) :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6034 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6034) ∧ Nat.Prime (p + 12 * 6034) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6035 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6035) ∧ Nat.Prime (p + 12 * 6035) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6036 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6036) ∧ Nat.Prime (p + 12 * 6036) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6037 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6037) ∧ Nat.Prime (p + 12 * 6037) :=
  ⟨229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6038 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6038) ∧ Nat.Prime (p + 12 * 6038) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6039 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6039) ∧ Nat.Prime (p + 12 * 6039) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6040 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6040) ∧ Nat.Prime (p + 12 * 6040) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6041 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6041) ∧ Nat.Prime (p + 12 * 6041) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6042 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6042) ∧ Nat.Prime (p + 12 * 6042) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6043 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6043) ∧ Nat.Prime (p + 12 * 6043) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6044 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6044) ∧ Nat.Prime (p + 12 * 6044) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6045 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6045) ∧ Nat.Prime (p + 12 * 6045) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6046 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6046) ∧ Nat.Prime (p + 12 * 6046) :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6047 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6047) ∧ Nat.Prime (p + 12 * 6047) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6048 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6048) ∧ Nat.Prime (p + 12 * 6048) :=
  ⟨163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6049 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6049) ∧ Nat.Prime (p + 12 * 6049) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6050 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6050) ∧ Nat.Prime (p + 12 * 6050) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6051 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6051) ∧ Nat.Prime (p + 12 * 6051) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6052 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6052) ∧ Nat.Prime (p + 12 * 6052) :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6053 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6053) ∧ Nat.Prime (p + 12 * 6053) :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6054 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6054) ∧ Nat.Prime (p + 12 * 6054) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6055 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6055) ∧ Nat.Prime (p + 12 * 6055) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6056 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6056) ∧ Nat.Prime (p + 12 * 6056) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6057 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6057) ∧ Nat.Prime (p + 12 * 6057) :=
  ⟨199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6058 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6058) ∧ Nat.Prime (p + 12 * 6058) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6059 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6059) ∧ Nat.Prime (p + 12 * 6059) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6060 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6060) ∧ Nat.Prime (p + 12 * 6060) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6061 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6061) ∧ Nat.Prime (p + 12 * 6061) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6062 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6062) ∧ Nat.Prime (p + 12 * 6062) :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6063 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6063) ∧ Nat.Prime (p + 12 * 6063) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6064 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6064) ∧ Nat.Prime (p + 12 * 6064) :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6065 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6065) ∧ Nat.Prime (p + 12 * 6065) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6066 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6066) ∧ Nat.Prime (p + 12 * 6066) :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6067 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6067) ∧ Nat.Prime (p + 12 * 6067) :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6068 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6068) ∧ Nat.Prime (p + 12 * 6068) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6069 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6069) ∧ Nat.Prime (p + 12 * 6069) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6070 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6070) ∧ Nat.Prime (p + 12 * 6070) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6071 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6071) ∧ Nat.Prime (p + 12 * 6071) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6072 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6072) ∧ Nat.Prime (p + 12 * 6072) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6073 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6073) ∧ Nat.Prime (p + 12 * 6073) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6074 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6074) ∧ Nat.Prime (p + 12 * 6074) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6075 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6075) ∧ Nat.Prime (p + 12 * 6075) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6076 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6076) ∧ Nat.Prime (p + 12 * 6076) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6077 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6077) ∧ Nat.Prime (p + 12 * 6077) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6078 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6078) ∧ Nat.Prime (p + 12 * 6078) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6079 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6079) ∧ Nat.Prime (p + 12 * 6079) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6080 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6080) ∧ Nat.Prime (p + 12 * 6080) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6081 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6081) ∧ Nat.Prime (p + 12 * 6081) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6082 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6082) ∧ Nat.Prime (p + 12 * 6082) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6083 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6083) ∧ Nat.Prime (p + 12 * 6083) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6084 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6084) ∧ Nat.Prime (p + 12 * 6084) :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6085 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6085) ∧ Nat.Prime (p + 12 * 6085) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6086 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6086) ∧ Nat.Prime (p + 12 * 6086) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6087 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6087) ∧ Nat.Prime (p + 12 * 6087) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6088 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6088) ∧ Nat.Prime (p + 12 * 6088) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6089 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6089) ∧ Nat.Prime (p + 12 * 6089) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6090 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6090) ∧ Nat.Prime (p + 12 * 6090) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6091 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6091) ∧ Nat.Prime (p + 12 * 6091) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6092 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6092) ∧ Nat.Prime (p + 12 * 6092) :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6093 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6093) ∧ Nat.Prime (p + 12 * 6093) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6094 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6094) ∧ Nat.Prime (p + 12 * 6094) :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6095 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6095) ∧ Nat.Prime (p + 12 * 6095) :=
  ⟨151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6096 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6096) ∧ Nat.Prime (p + 12 * 6096) :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6097 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6097) ∧ Nat.Prime (p + 12 * 6097) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6098 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6098) ∧ Nat.Prime (p + 12 * 6098) :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6099 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6099) ∧ Nat.Prime (p + 12 * 6099) :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6100 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6100) ∧ Nat.Prime (p + 12 * 6100) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6101 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6101) ∧ Nat.Prime (p + 12 * 6101) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6102 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6102) ∧ Nat.Prime (p + 12 * 6102) :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6103 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6103) ∧ Nat.Prime (p + 12 * 6103) :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6104 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6104) ∧ Nat.Prime (p + 12 * 6104) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6105 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6105) ∧ Nat.Prime (p + 12 * 6105) :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6106 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6106) ∧ Nat.Prime (p + 12 * 6106) :=
  ⟨211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6107 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6107) ∧ Nat.Prime (p + 12 * 6107) :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6108 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6108) ∧ Nat.Prime (p + 12 * 6108) :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6109 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6109) ∧ Nat.Prime (p + 12 * 6109) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6110 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6110) ∧ Nat.Prime (p + 12 * 6110) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6111 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6111) ∧ Nat.Prime (p + 12 * 6111) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6112 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6112) ∧ Nat.Prime (p + 12 * 6112) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6113 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6113) ∧ Nat.Prime (p + 12 * 6113) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6114 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6114) ∧ Nat.Prime (p + 12 * 6114) :=
  ⟨103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6115 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6115) ∧ Nat.Prime (p + 12 * 6115) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6116 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6116) ∧ Nat.Prime (p + 12 * 6116) :=
  ⟨137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6117 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6117) ∧ Nat.Prime (p + 12 * 6117) :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6118 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6118) ∧ Nat.Prime (p + 12 * 6118) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6119 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6119) ∧ Nat.Prime (p + 12 * 6119) :=
  ⟨593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6120 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6120) ∧ Nat.Prime (p + 12 * 6120) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6121 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6121) ∧ Nat.Prime (p + 12 * 6121) :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6122 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6122) ∧ Nat.Prime (p + 12 * 6122) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6123 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6123) ∧ Nat.Prime (p + 12 * 6123) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6124 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6124) ∧ Nat.Prime (p + 12 * 6124) :=
  ⟨269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6125 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6125) ∧ Nat.Prime (p + 12 * 6125) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6126 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6126) ∧ Nat.Prime (p + 12 * 6126) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6127 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6127) ∧ Nat.Prime (p + 12 * 6127) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6128 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6128) ∧ Nat.Prime (p + 12 * 6128) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6129 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6129) ∧ Nat.Prime (p + 12 * 6129) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6130 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6130) ∧ Nat.Prime (p + 12 * 6130) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6131 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6131) ∧ Nat.Prime (p + 12 * 6131) :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6132 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6132) ∧ Nat.Prime (p + 12 * 6132) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6133 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6133) ∧ Nat.Prime (p + 12 * 6133) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6134 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6134) ∧ Nat.Prime (p + 12 * 6134) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6135 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6135) ∧ Nat.Prime (p + 12 * 6135) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6136 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6136) ∧ Nat.Prime (p + 12 * 6136) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6137 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6137) ∧ Nat.Prime (p + 12 * 6137) :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6138 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6138) ∧ Nat.Prime (p + 12 * 6138) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6139 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6139) ∧ Nat.Prime (p + 12 * 6139) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6140 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6140) ∧ Nat.Prime (p + 12 * 6140) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6141 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6141) ∧ Nat.Prime (p + 12 * 6141) :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6142 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6142) ∧ Nat.Prime (p + 12 * 6142) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6143 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6143) ∧ Nat.Prime (p + 12 * 6143) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6144 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6144) ∧ Nat.Prime (p + 12 * 6144) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6145 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6145) ∧ Nat.Prime (p + 12 * 6145) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6146 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6146) ∧ Nat.Prime (p + 12 * 6146) :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6147 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6147) ∧ Nat.Prime (p + 12 * 6147) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6148 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6148) ∧ Nat.Prime (p + 12 * 6148) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6149 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6149) ∧ Nat.Prime (p + 12 * 6149) :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6150 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 6150) ∧ Nat.Prime (p + 12 * 6150) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_6001_6020 (n : ℕ) (hlo : 6001 ≤ n) (hhi : n ≤ 6020) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_6001
  · exact exists_6002
  · exact exists_6003
  · exact exists_6004
  · exact exists_6005
  · exact exists_6006
  · exact exists_6007
  · exact exists_6008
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
private theorem exists_block_6021_6040 (n : ℕ) (hlo : 6021 ≤ n) (hhi : n ≤ 6040) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_6021
  · exact exists_6022
  · exact exists_6023
  · exact exists_6024
  · exact exists_6025
  · exact exists_6026
  · exact exists_6027
  · exact exists_6028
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
private theorem exists_block_6041_6060 (n : ℕ) (hlo : 6041 ≤ n) (hhi : n ≤ 6060) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_6041
  · exact exists_6042
  · exact exists_6043
  · exact exists_6044
  · exact exists_6045
  · exact exists_6046
  · exact exists_6047
  · exact exists_6048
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
private theorem exists_block_6061_6080 (n : ℕ) (hlo : 6061 ≤ n) (hhi : n ≤ 6080) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_6061
  · exact exists_6062
  · exact exists_6063
  · exact exists_6064
  · exact exists_6065
  · exact exists_6066
  · exact exists_6067
  · exact exists_6068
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
private theorem exists_block_6081_6100 (n : ℕ) (hlo : 6081 ≤ n) (hhi : n ≤ 6100) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_6081
  · exact exists_6082
  · exact exists_6083
  · exact exists_6084
  · exact exists_6085
  · exact exists_6086
  · exact exists_6087
  · exact exists_6088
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
  · exact exists_6099
  · exact exists_6100
private theorem exists_block_6101_6120 (n : ℕ) (hlo : 6101 ≤ n) (hhi : n ≤ 6120) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_6101
  · exact exists_6102
  · exact exists_6103
  · exact exists_6104
  · exact exists_6105
  · exact exists_6106
  · exact exists_6107
  · exact exists_6108
  · exact exists_6109
  · exact exists_6110
  · exact exists_6111
  · exact exists_6112
  · exact exists_6113
  · exact exists_6114
  · exact exists_6115
  · exact exists_6116
  · exact exists_6117
  · exact exists_6118
  · exact exists_6119
  · exact exists_6120
private theorem exists_block_6121_6140 (n : ℕ) (hlo : 6121 ≤ n) (hhi : n ≤ 6140) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_6121
  · exact exists_6122
  · exact exists_6123
  · exact exists_6124
  · exact exists_6125
  · exact exists_6126
  · exact exists_6127
  · exact exists_6128
  · exact exists_6129
  · exact exists_6130
  · exact exists_6131
  · exact exists_6132
  · exact exists_6133
  · exact exists_6134
  · exact exists_6135
  · exact exists_6136
  · exact exists_6137
  · exact exists_6138
  · exact exists_6139
  · exact exists_6140
private theorem exists_block_6141_6150 (n : ℕ) (hlo : 6141 ≤ n) (hhi : n ≤ 6150) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_6141
  · exact exists_6142
  · exact exists_6143
  · exact exists_6144
  · exact exists_6145
  · exact exists_6146
  · exact exists_6147
  · exact exists_6148
  · exact exists_6149
  · exact exists_6150

private theorem exists_of_range (n : ℕ) (hn : 6000 < n) (hN : n ≤ 6150) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  rcases Nat.lt_or_ge n 6021 with h6021 | h6021
  · exact exists_block_6001_6020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h6021)
  rcases Nat.lt_or_ge n 6041 with h6041 | h6041
  · exact exists_block_6021_6040 n h6021 (Nat.lt_succ_iff.mp h6041)
  rcases Nat.lt_or_ge n 6061 with h6061 | h6061
  · exact exists_block_6041_6060 n h6041 (Nat.lt_succ_iff.mp h6061)
  rcases Nat.lt_or_ge n 6081 with h6081 | h6081
  · exact exists_block_6061_6080 n h6061 (Nat.lt_succ_iff.mp h6081)
  rcases Nat.lt_or_ge n 6101 with h6101 | h6101
  · exact exists_block_6081_6100 n h6081 (Nat.lt_succ_iff.mp h6101)
  rcases Nat.lt_or_ge n 6121 with h6121 | h6121
  · exact exists_block_6101_6120 n h6101 (Nat.lt_succ_iff.mp h6121)
  rcases Nat.lt_or_ge n 6141 with h6141 | h6141
  · exact exists_block_6121_6140 n h6121 (Nat.lt_succ_iff.mp h6141)
  exact exists_block_6141_6150 n h6141 hN

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 6150 → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

def H2 : Prop :=
  ∀ n : ℕ, 6150 < n → 0 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a240233_R2.H2 := by
  intro h1 h2 n h0 hl
  rcases Nat.lt_or_ge 6150 n with h | h
  · exact h2 n h h0
  · exact h1 n hl h

end OMA.R_oeis_a240233_R2_H2_R1
