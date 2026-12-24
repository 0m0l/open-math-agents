import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 9001 ≤ n ≤ 9150: if n is odd some prime p with 2p < n, 3p ≠ n has n - 2p prime.
  The leftover is every n > 9150.
-/

namespace OMA.R_oeis_a269329_R1_H2_R1_H2_R1_H4_R1

private theorem exists_9001 (ho : Odd 9001) : ∃ p : ℕ, 2*p<9001 ∧ 3*p≠9001 ∧ p.Prime ∧ (9001-2*p).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9002 (ho : Odd 9002) : ∃ p : ℕ, 2*p<9002 ∧ 3*p≠9002 ∧ p.Prime ∧ (9002-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9003 (ho : Odd 9003) : ∃ p : ℕ, 2*p<9003 ∧ 3*p≠9003 ∧ p.Prime ∧ (9003-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9004 (ho : Odd 9004) : ∃ p : ℕ, 2*p<9004 ∧ 3*p≠9004 ∧ p.Prime ∧ (9004-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9005 (ho : Odd 9005) : ∃ p : ℕ, 2*p<9005 ∧ 3*p≠9005 ∧ p.Prime ∧ (9005-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9006 (ho : Odd 9006) : ∃ p : ℕ, 2*p<9006 ∧ 3*p≠9006 ∧ p.Prime ∧ (9006-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9007 (ho : Odd 9007) : ∃ p : ℕ, 2*p<9007 ∧ 3*p≠9007 ∧ p.Prime ∧ (9007-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9008 (ho : Odd 9008) : ∃ p : ℕ, 2*p<9008 ∧ 3*p≠9008 ∧ p.Prime ∧ (9008-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9009 (ho : Odd 9009) : ∃ p : ℕ, 2*p<9009 ∧ 3*p≠9009 ∧ p.Prime ∧ (9009-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9010 (ho : Odd 9010) : ∃ p : ℕ, 2*p<9010 ∧ 3*p≠9010 ∧ p.Prime ∧ (9010-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9011 (ho : Odd 9011) : ∃ p : ℕ, 2*p<9011 ∧ 3*p≠9011 ∧ p.Prime ∧ (9011-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9012 (ho : Odd 9012) : ∃ p : ℕ, 2*p<9012 ∧ 3*p≠9012 ∧ p.Prime ∧ (9012-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9013 (ho : Odd 9013) : ∃ p : ℕ, 2*p<9013 ∧ 3*p≠9013 ∧ p.Prime ∧ (9013-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9014 (ho : Odd 9014) : ∃ p : ℕ, 2*p<9014 ∧ 3*p≠9014 ∧ p.Prime ∧ (9014-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9015 (ho : Odd 9015) : ∃ p : ℕ, 2*p<9015 ∧ 3*p≠9015 ∧ p.Prime ∧ (9015-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9016 (ho : Odd 9016) : ∃ p : ℕ, 2*p<9016 ∧ 3*p≠9016 ∧ p.Prime ∧ (9016-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9017 (ho : Odd 9017) : ∃ p : ℕ, 2*p<9017 ∧ 3*p≠9017 ∧ p.Prime ∧ (9017-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9018 (ho : Odd 9018) : ∃ p : ℕ, 2*p<9018 ∧ 3*p≠9018 ∧ p.Prime ∧ (9018-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9019 (ho : Odd 9019) : ∃ p : ℕ, 2*p<9019 ∧ 3*p≠9019 ∧ p.Prime ∧ (9019-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9020 (ho : Odd 9020) : ∃ p : ℕ, 2*p<9020 ∧ 3*p≠9020 ∧ p.Prime ∧ (9020-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9021 (ho : Odd 9021) : ∃ p : ℕ, 2*p<9021 ∧ 3*p≠9021 ∧ p.Prime ∧ (9021-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9022 (ho : Odd 9022) : ∃ p : ℕ, 2*p<9022 ∧ 3*p≠9022 ∧ p.Prime ∧ (9022-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9023 (ho : Odd 9023) : ∃ p : ℕ, 2*p<9023 ∧ 3*p≠9023 ∧ p.Prime ∧ (9023-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9024 (ho : Odd 9024) : ∃ p : ℕ, 2*p<9024 ∧ 3*p≠9024 ∧ p.Prime ∧ (9024-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9025 (ho : Odd 9025) : ∃ p : ℕ, 2*p<9025 ∧ 3*p≠9025 ∧ p.Prime ∧ (9025-2*p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9026 (ho : Odd 9026) : ∃ p : ℕ, 2*p<9026 ∧ 3*p≠9026 ∧ p.Prime ∧ (9026-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9027 (ho : Odd 9027) : ∃ p : ℕ, 2*p<9027 ∧ 3*p≠9027 ∧ p.Prime ∧ (9027-2*p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9028 (ho : Odd 9028) : ∃ p : ℕ, 2*p<9028 ∧ 3*p≠9028 ∧ p.Prime ∧ (9028-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9029 (ho : Odd 9029) : ∃ p : ℕ, 2*p<9029 ∧ 3*p≠9029 ∧ p.Prime ∧ (9029-2*p).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9030 (ho : Odd 9030) : ∃ p : ℕ, 2*p<9030 ∧ 3*p≠9030 ∧ p.Prime ∧ (9030-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9031 (ho : Odd 9031) : ∃ p : ℕ, 2*p<9031 ∧ 3*p≠9031 ∧ p.Prime ∧ (9031-2*p).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9032 (ho : Odd 9032) : ∃ p : ℕ, 2*p<9032 ∧ 3*p≠9032 ∧ p.Prime ∧ (9032-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9033 (ho : Odd 9033) : ∃ p : ℕ, 2*p<9033 ∧ 3*p≠9033 ∧ p.Prime ∧ (9033-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9034 (ho : Odd 9034) : ∃ p : ℕ, 2*p<9034 ∧ 3*p≠9034 ∧ p.Prime ∧ (9034-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9035 (ho : Odd 9035) : ∃ p : ℕ, 2*p<9035 ∧ 3*p≠9035 ∧ p.Prime ∧ (9035-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9036 (ho : Odd 9036) : ∃ p : ℕ, 2*p<9036 ∧ 3*p≠9036 ∧ p.Prime ∧ (9036-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9037 (ho : Odd 9037) : ∃ p : ℕ, 2*p<9037 ∧ 3*p≠9037 ∧ p.Prime ∧ (9037-2*p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9038 (ho : Odd 9038) : ∃ p : ℕ, 2*p<9038 ∧ 3*p≠9038 ∧ p.Prime ∧ (9038-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9039 (ho : Odd 9039) : ∃ p : ℕ, 2*p<9039 ∧ 3*p≠9039 ∧ p.Prime ∧ (9039-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9040 (ho : Odd 9040) : ∃ p : ℕ, 2*p<9040 ∧ 3*p≠9040 ∧ p.Prime ∧ (9040-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9041 (ho : Odd 9041) : ∃ p : ℕ, 2*p<9041 ∧ 3*p≠9041 ∧ p.Prime ∧ (9041-2*p).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9042 (ho : Odd 9042) : ∃ p : ℕ, 2*p<9042 ∧ 3*p≠9042 ∧ p.Prime ∧ (9042-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9043 (ho : Odd 9043) : ∃ p : ℕ, 2*p<9043 ∧ 3*p≠9043 ∧ p.Prime ∧ (9043-2*p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9044 (ho : Odd 9044) : ∃ p : ℕ, 2*p<9044 ∧ 3*p≠9044 ∧ p.Prime ∧ (9044-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9045 (ho : Odd 9045) : ∃ p : ℕ, 2*p<9045 ∧ 3*p≠9045 ∧ p.Prime ∧ (9045-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9046 (ho : Odd 9046) : ∃ p : ℕ, 2*p<9046 ∧ 3*p≠9046 ∧ p.Prime ∧ (9046-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9047 (ho : Odd 9047) : ∃ p : ℕ, 2*p<9047 ∧ 3*p≠9047 ∧ p.Prime ∧ (9047-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9048 (ho : Odd 9048) : ∃ p : ℕ, 2*p<9048 ∧ 3*p≠9048 ∧ p.Prime ∧ (9048-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9049 (ho : Odd 9049) : ∃ p : ℕ, 2*p<9049 ∧ 3*p≠9049 ∧ p.Prime ∧ (9049-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9050 (ho : Odd 9050) : ∃ p : ℕ, 2*p<9050 ∧ 3*p≠9050 ∧ p.Prime ∧ (9050-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9051 (ho : Odd 9051) : ∃ p : ℕ, 2*p<9051 ∧ 3*p≠9051 ∧ p.Prime ∧ (9051-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9052 (ho : Odd 9052) : ∃ p : ℕ, 2*p<9052 ∧ 3*p≠9052 ∧ p.Prime ∧ (9052-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9053 (ho : Odd 9053) : ∃ p : ℕ, 2*p<9053 ∧ 3*p≠9053 ∧ p.Prime ∧ (9053-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9054 (ho : Odd 9054) : ∃ p : ℕ, 2*p<9054 ∧ 3*p≠9054 ∧ p.Prime ∧ (9054-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9055 (ho : Odd 9055) : ∃ p : ℕ, 2*p<9055 ∧ 3*p≠9055 ∧ p.Prime ∧ (9055-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9056 (ho : Odd 9056) : ∃ p : ℕ, 2*p<9056 ∧ 3*p≠9056 ∧ p.Prime ∧ (9056-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9057 (ho : Odd 9057) : ∃ p : ℕ, 2*p<9057 ∧ 3*p≠9057 ∧ p.Prime ∧ (9057-2*p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9058 (ho : Odd 9058) : ∃ p : ℕ, 2*p<9058 ∧ 3*p≠9058 ∧ p.Prime ∧ (9058-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9059 (ho : Odd 9059) : ∃ p : ℕ, 2*p<9059 ∧ 3*p≠9059 ∧ p.Prime ∧ (9059-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9060 (ho : Odd 9060) : ∃ p : ℕ, 2*p<9060 ∧ 3*p≠9060 ∧ p.Prime ∧ (9060-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9061 (ho : Odd 9061) : ∃ p : ℕ, 2*p<9061 ∧ 3*p≠9061 ∧ p.Prime ∧ (9061-2*p).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9062 (ho : Odd 9062) : ∃ p : ℕ, 2*p<9062 ∧ 3*p≠9062 ∧ p.Prime ∧ (9062-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9063 (ho : Odd 9063) : ∃ p : ℕ, 2*p<9063 ∧ 3*p≠9063 ∧ p.Prime ∧ (9063-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9064 (ho : Odd 9064) : ∃ p : ℕ, 2*p<9064 ∧ 3*p≠9064 ∧ p.Prime ∧ (9064-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9065 (ho : Odd 9065) : ∃ p : ℕ, 2*p<9065 ∧ 3*p≠9065 ∧ p.Prime ∧ (9065-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9066 (ho : Odd 9066) : ∃ p : ℕ, 2*p<9066 ∧ 3*p≠9066 ∧ p.Prime ∧ (9066-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9067 (ho : Odd 9067) : ∃ p : ℕ, 2*p<9067 ∧ 3*p≠9067 ∧ p.Prime ∧ (9067-2*p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9068 (ho : Odd 9068) : ∃ p : ℕ, 2*p<9068 ∧ 3*p≠9068 ∧ p.Prime ∧ (9068-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9069 (ho : Odd 9069) : ∃ p : ℕ, 2*p<9069 ∧ 3*p≠9069 ∧ p.Prime ∧ (9069-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9070 (ho : Odd 9070) : ∃ p : ℕ, 2*p<9070 ∧ 3*p≠9070 ∧ p.Prime ∧ (9070-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9071 (ho : Odd 9071) : ∃ p : ℕ, 2*p<9071 ∧ 3*p≠9071 ∧ p.Prime ∧ (9071-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9072 (ho : Odd 9072) : ∃ p : ℕ, 2*p<9072 ∧ 3*p≠9072 ∧ p.Prime ∧ (9072-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9073 (ho : Odd 9073) : ∃ p : ℕ, 2*p<9073 ∧ 3*p≠9073 ∧ p.Prime ∧ (9073-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9074 (ho : Odd 9074) : ∃ p : ℕ, 2*p<9074 ∧ 3*p≠9074 ∧ p.Prime ∧ (9074-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9075 (ho : Odd 9075) : ∃ p : ℕ, 2*p<9075 ∧ 3*p≠9075 ∧ p.Prime ∧ (9075-2*p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9076 (ho : Odd 9076) : ∃ p : ℕ, 2*p<9076 ∧ 3*p≠9076 ∧ p.Prime ∧ (9076-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9077 (ho : Odd 9077) : ∃ p : ℕ, 2*p<9077 ∧ 3*p≠9077 ∧ p.Prime ∧ (9077-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9078 (ho : Odd 9078) : ∃ p : ℕ, 2*p<9078 ∧ 3*p≠9078 ∧ p.Prime ∧ (9078-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9079 (ho : Odd 9079) : ∃ p : ℕ, 2*p<9079 ∧ 3*p≠9079 ∧ p.Prime ∧ (9079-2*p).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9080 (ho : Odd 9080) : ∃ p : ℕ, 2*p<9080 ∧ 3*p≠9080 ∧ p.Prime ∧ (9080-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9081 (ho : Odd 9081) : ∃ p : ℕ, 2*p<9081 ∧ 3*p≠9081 ∧ p.Prime ∧ (9081-2*p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9082 (ho : Odd 9082) : ∃ p : ℕ, 2*p<9082 ∧ 3*p≠9082 ∧ p.Prime ∧ (9082-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9083 (ho : Odd 9083) : ∃ p : ℕ, 2*p<9083 ∧ 3*p≠9083 ∧ p.Prime ∧ (9083-2*p).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9084 (ho : Odd 9084) : ∃ p : ℕ, 2*p<9084 ∧ 3*p≠9084 ∧ p.Prime ∧ (9084-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9085 (ho : Odd 9085) : ∃ p : ℕ, 2*p<9085 ∧ 3*p≠9085 ∧ p.Prime ∧ (9085-2*p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9086 (ho : Odd 9086) : ∃ p : ℕ, 2*p<9086 ∧ 3*p≠9086 ∧ p.Prime ∧ (9086-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9087 (ho : Odd 9087) : ∃ p : ℕ, 2*p<9087 ∧ 3*p≠9087 ∧ p.Prime ∧ (9087-2*p).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9088 (ho : Odd 9088) : ∃ p : ℕ, 2*p<9088 ∧ 3*p≠9088 ∧ p.Prime ∧ (9088-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9089 (ho : Odd 9089) : ∃ p : ℕ, 2*p<9089 ∧ 3*p≠9089 ∧ p.Prime ∧ (9089-2*p).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9090 (ho : Odd 9090) : ∃ p : ℕ, 2*p<9090 ∧ 3*p≠9090 ∧ p.Prime ∧ (9090-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9091 (ho : Odd 9091) : ∃ p : ℕ, 2*p<9091 ∧ 3*p≠9091 ∧ p.Prime ∧ (9091-2*p).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9092 (ho : Odd 9092) : ∃ p : ℕ, 2*p<9092 ∧ 3*p≠9092 ∧ p.Prime ∧ (9092-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9093 (ho : Odd 9093) : ∃ p : ℕ, 2*p<9093 ∧ 3*p≠9093 ∧ p.Prime ∧ (9093-2*p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9094 (ho : Odd 9094) : ∃ p : ℕ, 2*p<9094 ∧ 3*p≠9094 ∧ p.Prime ∧ (9094-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9095 (ho : Odd 9095) : ∃ p : ℕ, 2*p<9095 ∧ 3*p≠9095 ∧ p.Prime ∧ (9095-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9096 (ho : Odd 9096) : ∃ p : ℕ, 2*p<9096 ∧ 3*p≠9096 ∧ p.Prime ∧ (9096-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9097 (ho : Odd 9097) : ∃ p : ℕ, 2*p<9097 ∧ 3*p≠9097 ∧ p.Prime ∧ (9097-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9098 (ho : Odd 9098) : ∃ p : ℕ, 2*p<9098 ∧ 3*p≠9098 ∧ p.Prime ∧ (9098-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9099 (ho : Odd 9099) : ∃ p : ℕ, 2*p<9099 ∧ 3*p≠9099 ∧ p.Prime ∧ (9099-2*p).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9100 (ho : Odd 9100) : ∃ p : ℕ, 2*p<9100 ∧ 3*p≠9100 ∧ p.Prime ∧ (9100-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9101 (ho : Odd 9101) : ∃ p : ℕ, 2*p<9101 ∧ 3*p≠9101 ∧ p.Prime ∧ (9101-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9102 (ho : Odd 9102) : ∃ p : ℕ, 2*p<9102 ∧ 3*p≠9102 ∧ p.Prime ∧ (9102-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9103 (ho : Odd 9103) : ∃ p : ℕ, 2*p<9103 ∧ 3*p≠9103 ∧ p.Prime ∧ (9103-2*p).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9104 (ho : Odd 9104) : ∃ p : ℕ, 2*p<9104 ∧ 3*p≠9104 ∧ p.Prime ∧ (9104-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9105 (ho : Odd 9105) : ∃ p : ℕ, 2*p<9105 ∧ 3*p≠9105 ∧ p.Prime ∧ (9105-2*p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9106 (ho : Odd 9106) : ∃ p : ℕ, 2*p<9106 ∧ 3*p≠9106 ∧ p.Prime ∧ (9106-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9107 (ho : Odd 9107) : ∃ p : ℕ, 2*p<9107 ∧ 3*p≠9107 ∧ p.Prime ∧ (9107-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9108 (ho : Odd 9108) : ∃ p : ℕ, 2*p<9108 ∧ 3*p≠9108 ∧ p.Prime ∧ (9108-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9109 (ho : Odd 9109) : ∃ p : ℕ, 2*p<9109 ∧ 3*p≠9109 ∧ p.Prime ∧ (9109-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9110 (ho : Odd 9110) : ∃ p : ℕ, 2*p<9110 ∧ 3*p≠9110 ∧ p.Prime ∧ (9110-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9111 (ho : Odd 9111) : ∃ p : ℕ, 2*p<9111 ∧ 3*p≠9111 ∧ p.Prime ∧ (9111-2*p).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9112 (ho : Odd 9112) : ∃ p : ℕ, 2*p<9112 ∧ 3*p≠9112 ∧ p.Prime ∧ (9112-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9113 (ho : Odd 9113) : ∃ p : ℕ, 2*p<9113 ∧ 3*p≠9113 ∧ p.Prime ∧ (9113-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9114 (ho : Odd 9114) : ∃ p : ℕ, 2*p<9114 ∧ 3*p≠9114 ∧ p.Prime ∧ (9114-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9115 (ho : Odd 9115) : ∃ p : ℕ, 2*p<9115 ∧ 3*p≠9115 ∧ p.Prime ∧ (9115-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9116 (ho : Odd 9116) : ∃ p : ℕ, 2*p<9116 ∧ 3*p≠9116 ∧ p.Prime ∧ (9116-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9117 (ho : Odd 9117) : ∃ p : ℕ, 2*p<9117 ∧ 3*p≠9117 ∧ p.Prime ∧ (9117-2*p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9118 (ho : Odd 9118) : ∃ p : ℕ, 2*p<9118 ∧ 3*p≠9118 ∧ p.Prime ∧ (9118-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9119 (ho : Odd 9119) : ∃ p : ℕ, 2*p<9119 ∧ 3*p≠9119 ∧ p.Prime ∧ (9119-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9120 (ho : Odd 9120) : ∃ p : ℕ, 2*p<9120 ∧ 3*p≠9120 ∧ p.Prime ∧ (9120-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9121 (ho : Odd 9121) : ∃ p : ℕ, 2*p<9121 ∧ 3*p≠9121 ∧ p.Prime ∧ (9121-2*p).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9122 (ho : Odd 9122) : ∃ p : ℕ, 2*p<9122 ∧ 3*p≠9122 ∧ p.Prime ∧ (9122-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9123 (ho : Odd 9123) : ∃ p : ℕ, 2*p<9123 ∧ 3*p≠9123 ∧ p.Prime ∧ (9123-2*p).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9124 (ho : Odd 9124) : ∃ p : ℕ, 2*p<9124 ∧ 3*p≠9124 ∧ p.Prime ∧ (9124-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9125 (ho : Odd 9125) : ∃ p : ℕ, 2*p<9125 ∧ 3*p≠9125 ∧ p.Prime ∧ (9125-2*p).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9126 (ho : Odd 9126) : ∃ p : ℕ, 2*p<9126 ∧ 3*p≠9126 ∧ p.Prime ∧ (9126-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9127 (ho : Odd 9127) : ∃ p : ℕ, 2*p<9127 ∧ 3*p≠9127 ∧ p.Prime ∧ (9127-2*p).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9128 (ho : Odd 9128) : ∃ p : ℕ, 2*p<9128 ∧ 3*p≠9128 ∧ p.Prime ∧ (9128-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9129 (ho : Odd 9129) : ∃ p : ℕ, 2*p<9129 ∧ 3*p≠9129 ∧ p.Prime ∧ (9129-2*p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9130 (ho : Odd 9130) : ∃ p : ℕ, 2*p<9130 ∧ 3*p≠9130 ∧ p.Prime ∧ (9130-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9131 (ho : Odd 9131) : ∃ p : ℕ, 2*p<9131 ∧ 3*p≠9131 ∧ p.Prime ∧ (9131-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9132 (ho : Odd 9132) : ∃ p : ℕ, 2*p<9132 ∧ 3*p≠9132 ∧ p.Prime ∧ (9132-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9133 (ho : Odd 9133) : ∃ p : ℕ, 2*p<9133 ∧ 3*p≠9133 ∧ p.Prime ∧ (9133-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9134 (ho : Odd 9134) : ∃ p : ℕ, 2*p<9134 ∧ 3*p≠9134 ∧ p.Prime ∧ (9134-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9135 (ho : Odd 9135) : ∃ p : ℕ, 2*p<9135 ∧ 3*p≠9135 ∧ p.Prime ∧ (9135-2*p).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9136 (ho : Odd 9136) : ∃ p : ℕ, 2*p<9136 ∧ 3*p≠9136 ∧ p.Prime ∧ (9136-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9137 (ho : Odd 9137) : ∃ p : ℕ, 2*p<9137 ∧ 3*p≠9137 ∧ p.Prime ∧ (9137-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9138 (ho : Odd 9138) : ∃ p : ℕ, 2*p<9138 ∧ 3*p≠9138 ∧ p.Prime ∧ (9138-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9139 (ho : Odd 9139) : ∃ p : ℕ, 2*p<9139 ∧ 3*p≠9139 ∧ p.Prime ∧ (9139-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9140 (ho : Odd 9140) : ∃ p : ℕ, 2*p<9140 ∧ 3*p≠9140 ∧ p.Prime ∧ (9140-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9141 (ho : Odd 9141) : ∃ p : ℕ, 2*p<9141 ∧ 3*p≠9141 ∧ p.Prime ∧ (9141-2*p).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9142 (ho : Odd 9142) : ∃ p : ℕ, 2*p<9142 ∧ 3*p≠9142 ∧ p.Prime ∧ (9142-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9143 (ho : Odd 9143) : ∃ p : ℕ, 2*p<9143 ∧ 3*p≠9143 ∧ p.Prime ∧ (9143-2*p).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9144 (ho : Odd 9144) : ∃ p : ℕ, 2*p<9144 ∧ 3*p≠9144 ∧ p.Prime ∧ (9144-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9145 (ho : Odd 9145) : ∃ p : ℕ, 2*p<9145 ∧ 3*p≠9145 ∧ p.Prime ∧ (9145-2*p).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9146 (ho : Odd 9146) : ∃ p : ℕ, 2*p<9146 ∧ 3*p≠9146 ∧ p.Prime ∧ (9146-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9147 (ho : Odd 9147) : ∃ p : ℕ, 2*p<9147 ∧ 3*p≠9147 ∧ p.Prime ∧ (9147-2*p).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9148 (ho : Odd 9148) : ∃ p : ℕ, 2*p<9148 ∧ 3*p≠9148 ∧ p.Prime ∧ (9148-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_9149 (ho : Odd 9149) : ∃ p : ℕ, 2*p<9149 ∧ 3*p≠9149 ∧ p.Prime ∧ (9149-2*p).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9150 (ho : Odd 9150) : ∃ p : ℕ, 2*p<9150 ∧ 3*p≠9150 ∧ p.Prime ∧ (9150-2*p).Prime :=
  absurd ho (by decide)
private theorem exists_block_9001_9020 (n : ℕ) (hlo : 9001 ≤ n) (hhi : n ≤ 9020) (ho : Odd n) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  interval_cases n
  · exact exists_9001 ho
  · exact exists_9002 ho
  · exact exists_9003 ho
  · exact exists_9004 ho
  · exact exists_9005 ho
  · exact exists_9006 ho
  · exact exists_9007 ho
  · exact exists_9008 ho
  · exact exists_9009 ho
  · exact exists_9010 ho
  · exact exists_9011 ho
  · exact exists_9012 ho
  · exact exists_9013 ho
  · exact exists_9014 ho
  · exact exists_9015 ho
  · exact exists_9016 ho
  · exact exists_9017 ho
  · exact exists_9018 ho
  · exact exists_9019 ho
  · exact exists_9020 ho
private theorem exists_block_9021_9040 (n : ℕ) (hlo : 9021 ≤ n) (hhi : n ≤ 9040) (ho : Odd n) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  interval_cases n
  · exact exists_9021 ho
  · exact exists_9022 ho
  · exact exists_9023 ho
  · exact exists_9024 ho
  · exact exists_9025 ho
  · exact exists_9026 ho
  · exact exists_9027 ho
  · exact exists_9028 ho
  · exact exists_9029 ho
  · exact exists_9030 ho
  · exact exists_9031 ho
  · exact exists_9032 ho
  · exact exists_9033 ho
  · exact exists_9034 ho
  · exact exists_9035 ho
  · exact exists_9036 ho
  · exact exists_9037 ho
  · exact exists_9038 ho
  · exact exists_9039 ho
  · exact exists_9040 ho
private theorem exists_block_9041_9060 (n : ℕ) (hlo : 9041 ≤ n) (hhi : n ≤ 9060) (ho : Odd n) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  interval_cases n
  · exact exists_9041 ho
  · exact exists_9042 ho
  · exact exists_9043 ho
  · exact exists_9044 ho
  · exact exists_9045 ho
  · exact exists_9046 ho
  · exact exists_9047 ho
  · exact exists_9048 ho
  · exact exists_9049 ho
  · exact exists_9050 ho
  · exact exists_9051 ho
  · exact exists_9052 ho
  · exact exists_9053 ho
  · exact exists_9054 ho
  · exact exists_9055 ho
  · exact exists_9056 ho
  · exact exists_9057 ho
  · exact exists_9058 ho
  · exact exists_9059 ho
  · exact exists_9060 ho
private theorem exists_block_9061_9080 (n : ℕ) (hlo : 9061 ≤ n) (hhi : n ≤ 9080) (ho : Odd n) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  interval_cases n
  · exact exists_9061 ho
  · exact exists_9062 ho
  · exact exists_9063 ho
  · exact exists_9064 ho
  · exact exists_9065 ho
  · exact exists_9066 ho
  · exact exists_9067 ho
  · exact exists_9068 ho
  · exact exists_9069 ho
  · exact exists_9070 ho
  · exact exists_9071 ho
  · exact exists_9072 ho
  · exact exists_9073 ho
  · exact exists_9074 ho
  · exact exists_9075 ho
  · exact exists_9076 ho
  · exact exists_9077 ho
  · exact exists_9078 ho
  · exact exists_9079 ho
  · exact exists_9080 ho
private theorem exists_block_9081_9100 (n : ℕ) (hlo : 9081 ≤ n) (hhi : n ≤ 9100) (ho : Odd n) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  interval_cases n
  · exact exists_9081 ho
  · exact exists_9082 ho
  · exact exists_9083 ho
  · exact exists_9084 ho
  · exact exists_9085 ho
  · exact exists_9086 ho
  · exact exists_9087 ho
  · exact exists_9088 ho
  · exact exists_9089 ho
  · exact exists_9090 ho
  · exact exists_9091 ho
  · exact exists_9092 ho
  · exact exists_9093 ho
  · exact exists_9094 ho
  · exact exists_9095 ho
  · exact exists_9096 ho
  · exact exists_9097 ho
  · exact exists_9098 ho
  · exact exists_9099 ho
  · exact exists_9100 ho
private theorem exists_block_9101_9120 (n : ℕ) (hlo : 9101 ≤ n) (hhi : n ≤ 9120) (ho : Odd n) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  interval_cases n
  · exact exists_9101 ho
  · exact exists_9102 ho
  · exact exists_9103 ho
  · exact exists_9104 ho
  · exact exists_9105 ho
  · exact exists_9106 ho
  · exact exists_9107 ho
  · exact exists_9108 ho
  · exact exists_9109 ho
  · exact exists_9110 ho
  · exact exists_9111 ho
  · exact exists_9112 ho
  · exact exists_9113 ho
  · exact exists_9114 ho
  · exact exists_9115 ho
  · exact exists_9116 ho
  · exact exists_9117 ho
  · exact exists_9118 ho
  · exact exists_9119 ho
  · exact exists_9120 ho
private theorem exists_block_9121_9140 (n : ℕ) (hlo : 9121 ≤ n) (hhi : n ≤ 9140) (ho : Odd n) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  interval_cases n
  · exact exists_9121 ho
  · exact exists_9122 ho
  · exact exists_9123 ho
  · exact exists_9124 ho
  · exact exists_9125 ho
  · exact exists_9126 ho
  · exact exists_9127 ho
  · exact exists_9128 ho
  · exact exists_9129 ho
  · exact exists_9130 ho
  · exact exists_9131 ho
  · exact exists_9132 ho
  · exact exists_9133 ho
  · exact exists_9134 ho
  · exact exists_9135 ho
  · exact exists_9136 ho
  · exact exists_9137 ho
  · exact exists_9138 ho
  · exact exists_9139 ho
  · exact exists_9140 ho
private theorem exists_block_9141_9150 (n : ℕ) (hlo : 9141 ≤ n) (hhi : n ≤ 9150) (ho : Odd n) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  interval_cases n
  · exact exists_9141 ho
  · exact exists_9142 ho
  · exact exists_9143 ho
  · exact exists_9144 ho
  · exact exists_9145 ho
  · exact exists_9146 ho
  · exact exists_9147 ho
  · exact exists_9148 ho
  · exact exists_9149 ho
  · exact exists_9150 ho

private theorem exists_of_range (n : ℕ) (hn : 9000 < n) (hN : n ≤ 9150) (ho : Odd n) :
    ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime := by
  rcases Nat.lt_or_ge n 9021 with h9021 | h9021
  · exact exists_block_9001_9020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h9021) ho
  rcases Nat.lt_or_ge n 9041 with h9041 | h9041
  · exact exists_block_9021_9040 n h9021 (Nat.lt_succ_iff.mp h9041) ho
  rcases Nat.lt_or_ge n 9061 with h9061 | h9061
  · exact exists_block_9041_9060 n h9041 (Nat.lt_succ_iff.mp h9061) ho
  rcases Nat.lt_or_ge n 9081 with h9081 | h9081
  · exact exists_block_9061_9080 n h9061 (Nat.lt_succ_iff.mp h9081) ho
  rcases Nat.lt_or_ge n 9101 with h9101 | h9101
  · exact exists_block_9081_9100 n h9081 (Nat.lt_succ_iff.mp h9101) ho
  rcases Nat.lt_or_ge n 9121 with h9121 | h9121
  · exact exists_block_9101_9120 n h9101 (Nat.lt_succ_iff.mp h9121) ho
  rcases Nat.lt_or_ge n 9141 with h9141 | h9141
  · exact exists_block_9121_9140 n h9121 (Nat.lt_succ_iff.mp h9141) ho
  exact exists_block_9141_9150 n h9141 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 9000 < n → n ≤ 9150 → Odd n → ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime

def H2 : Prop :=
  ∀ n : ℕ, 9150 < n → Odd n → ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a269329_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n hl ho
  rcases Nat.lt_or_ge 9150 n with h | h
  · exact h2 n h ho
  · exact h1 n hl h ho

end OMA.R_oeis_a269329_R1_H2_R1_H2_R1_H4_R1
