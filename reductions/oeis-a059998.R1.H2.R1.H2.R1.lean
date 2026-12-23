import OMAReductions.R_oeis_a059998_R1_H2_R1
import Mathlib

/-
  Every n with 6000 < n ≤ 6150 is a sum of three primes.
  The leftover is every n > 6150.
-/

namespace OMA.R_oeis_a059998_R1_H2_R1_H2_R1

private theorem exists_6001 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6001 :=
  ⟨3, 11, 5987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6002 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6002 :=
  ⟨2, 13, 5987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6003 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6003 :=
  ⟨3, 13, 5987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6004 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6004 :=
  ⟨2, 79, 5923, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6005 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6005 :=
  ⟨3, 79, 5923, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6006 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6006 :=
  ⟨2, 17, 5987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6007 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6007 :=
  ⟨3, 17, 5987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6008 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6008 :=
  ⟨2, 19, 5987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6009 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6009 :=
  ⟨3, 19, 5987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6010 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6010 :=
  ⟨2, 127, 5881, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6011 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6011 :=
  ⟨2, 2, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6012 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6012 :=
  ⟨2, 3, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6013 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6013 :=
  ⟨3, 3, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6014 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6014 :=
  ⟨2, 5, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6015 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6015 :=
  ⟨2, 2, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6016 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6016 :=
  ⟨2, 3, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6017 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6017 :=
  ⟨3, 3, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6018 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6018 :=
  ⟨2, 5, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6019 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6019 :=
  ⟨3, 5, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6020 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6020 :=
  ⟨2, 7, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6021 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6021 :=
  ⟨3, 7, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6022 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6022 :=
  ⟨2, 13, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6023 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6023 :=
  ⟨3, 13, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6024 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6024 :=
  ⟨2, 11, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6025 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6025 :=
  ⟨3, 11, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6026 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6026 :=
  ⟨2, 13, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6027 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6027 :=
  ⟨3, 13, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6028 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6028 :=
  ⟨2, 19, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6029 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6029 :=
  ⟨3, 19, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6030 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6030 :=
  ⟨2, 17, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6031 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6031 :=
  ⟨3, 17, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6032 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6032 :=
  ⟨2, 19, 6011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6033 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6033 :=
  ⟨2, 2, 6029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6034 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6034 :=
  ⟨2, 3, 6029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6035 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6035 :=
  ⟨3, 3, 6029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6036 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6036 :=
  ⟨2, 5, 6029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6037 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6037 :=
  ⟨3, 5, 6029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6038 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6038 :=
  ⟨2, 7, 6029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6039 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6039 :=
  ⟨3, 7, 6029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6040 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6040 :=
  ⟨2, 31, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6041 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6041 :=
  ⟨2, 2, 6037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6042 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6042 :=
  ⟨2, 3, 6037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6043 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6043 :=
  ⟨3, 3, 6037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6044 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6044 :=
  ⟨2, 5, 6037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6045 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6045 :=
  ⟨3, 5, 6037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6046 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6046 :=
  ⟨2, 7, 6037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6047 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6047 :=
  ⟨2, 2, 6043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6048 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6048 :=
  ⟨2, 3, 6043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6049 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6049 :=
  ⟨3, 3, 6043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6050 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6050 :=
  ⟨2, 5, 6043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6051 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6051 :=
  ⟨2, 2, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6052 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6052 :=
  ⟨2, 3, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6053 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6053 :=
  ⟨3, 3, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6054 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6054 :=
  ⟨2, 5, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6055 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6055 :=
  ⟨3, 5, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6056 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6056 :=
  ⟨2, 7, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6057 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6057 :=
  ⟨2, 2, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6058 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6058 :=
  ⟨2, 3, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6059 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6059 :=
  ⟨3, 3, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6060 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6060 :=
  ⟨2, 5, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6061 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6061 :=
  ⟨3, 5, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6062 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6062 :=
  ⟨2, 7, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6063 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6063 :=
  ⟨3, 7, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6064 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6064 :=
  ⟨2, 19, 6043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6065 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6065 :=
  ⟨3, 19, 6043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6066 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6066 :=
  ⟨2, 11, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6067 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6067 :=
  ⟨3, 11, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6068 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6068 :=
  ⟨2, 13, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6069 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6069 :=
  ⟨3, 13, 6053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6070 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6070 :=
  ⟨2, 31, 6037, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6071 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6071 :=
  ⟨2, 2, 6067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6072 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6072 :=
  ⟨2, 3, 6067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6073 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6073 :=
  ⟨3, 3, 6067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6074 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6074 :=
  ⟨2, 5, 6067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6075 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6075 :=
  ⟨3, 5, 6067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6076 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6076 :=
  ⟨2, 7, 6067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6077 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6077 :=
  ⟨2, 2, 6073, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6078 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6078 :=
  ⟨2, 3, 6073, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6079 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6079 :=
  ⟨3, 3, 6073, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6080 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6080 :=
  ⟨2, 5, 6073, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6081 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6081 :=
  ⟨3, 5, 6073, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6082 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6082 :=
  ⟨2, 7, 6073, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6083 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6083 :=
  ⟨2, 2, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6084 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6084 :=
  ⟨2, 3, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6085 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6085 :=
  ⟨3, 3, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6086 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6086 :=
  ⟨2, 5, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6087 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6087 :=
  ⟨3, 5, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6088 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6088 :=
  ⟨2, 7, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6089 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6089 :=
  ⟨3, 7, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6090 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6090 :=
  ⟨2, 41, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6091 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6091 :=
  ⟨3, 41, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6092 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6092 :=
  ⟨2, 11, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6093 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6093 :=
  ⟨2, 2, 6089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6094 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6094 :=
  ⟨2, 3, 6089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6095 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6095 :=
  ⟨2, 2, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6096 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6096 :=
  ⟨2, 3, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6097 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6097 :=
  ⟨3, 3, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6098 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6098 :=
  ⟨2, 5, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6099 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6099 :=
  ⟨3, 5, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6100 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6100 :=
  ⟨2, 7, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6101 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6101 :=
  ⟨3, 7, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6102 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6102 :=
  ⟨2, 11, 6089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6103 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6103 :=
  ⟨3, 11, 6089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6104 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6104 :=
  ⟨2, 11, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6105 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6105 :=
  ⟨2, 2, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6106 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6106 :=
  ⟨2, 3, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6107 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6107 :=
  ⟨3, 3, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6108 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6108 :=
  ⟨2, 5, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6109 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6109 :=
  ⟨3, 5, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6110 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6110 :=
  ⟨2, 7, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6111 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6111 :=
  ⟨3, 7, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6112 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6112 :=
  ⟨2, 19, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6113 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6113 :=
  ⟨3, 19, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6114 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6114 :=
  ⟨2, 11, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6115 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6115 :=
  ⟨3, 11, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6116 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6116 :=
  ⟨2, 13, 6101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6117 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6117 :=
  ⟨2, 2, 6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6118 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6118 :=
  ⟨2, 3, 6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6119 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6119 :=
  ⟨3, 3, 6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6120 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6120 :=
  ⟨2, 5, 6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6121 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6121 :=
  ⟨3, 5, 6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6122 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6122 :=
  ⟨2, 7, 6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6123 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6123 :=
  ⟨3, 7, 6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6124 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6124 :=
  ⟨2, 31, 6091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6125 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6125 :=
  ⟨2, 2, 6121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6126 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6126 :=
  ⟨2, 3, 6121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6127 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6127 :=
  ⟨3, 3, 6121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6128 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6128 :=
  ⟨2, 5, 6121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6129 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6129 :=
  ⟨3, 5, 6121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6130 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6130 :=
  ⟨2, 7, 6121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6131 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6131 :=
  ⟨3, 7, 6121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6132 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6132 :=
  ⟨2, 17, 6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6133 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6133 :=
  ⟨3, 17, 6113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6134 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6134 :=
  ⟨2, 11, 6121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6135 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6135 :=
  ⟨2, 2, 6131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6136 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6136 :=
  ⟨2, 3, 6131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6137 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6137 :=
  ⟨2, 2, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6138 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6138 :=
  ⟨2, 3, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6139 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6139 :=
  ⟨3, 3, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6140 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6140 :=
  ⟨2, 5, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6141 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6141 :=
  ⟨3, 5, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6142 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6142 :=
  ⟨2, 7, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6143 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6143 :=
  ⟨3, 7, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6144 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6144 :=
  ⟨2, 11, 6131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6145 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6145 :=
  ⟨3, 11, 6131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6146 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6146 :=
  ⟨2, 11, 6133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6147 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6147 :=
  ⟨2, 2, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6148 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6148 :=
  ⟨2, 3, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6149 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6149 :=
  ⟨3, 3, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6150 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6150 :=
  ⟨2, 5, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_6001_6020 (n : ℕ) (hlo : 6001 ≤ n) (hhi : n ≤ 6020) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
  ∀ n : ℕ, 6000 < n → n ≤ 6150 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 6150 < n → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a059998_R1_H2_R1.H2 := by
  intro h1 h2 n h5 hn
  rcases Nat.lt_or_ge 6150 n with h | h
  · exact h2 n h h5
  · exact h1 n hn h

end OMA.R_oeis_a059998_R1_H2_R1_H2_R1
