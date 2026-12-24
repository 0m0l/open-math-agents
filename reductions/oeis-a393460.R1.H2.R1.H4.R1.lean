import OMAReductions.R_oeis_a393460_R1_H2_R1
import Mathlib

/-
  Every odd n with 9001 ≤ n ≤ 9300 satisfies oeis-a393460.
  The leftover is every odd n > 9300.
-/

namespace OMA.R_oeis_a393460_R1_H2_R1_H4_R1

private theorem exists_9001 (_ : Odd 9001) : ∃ p, OMA.S_oeis_a393460.IsWitness 9001 p := by
  refine ⟨1019, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9001 - 1019) = 2897 by decide]
  norm_num
private theorem exists_9002 (hodd : Odd 9002) : ∃ p, OMA.S_oeis_a393460.IsWitness 9002 p :=
  absurd hodd (by decide)
private theorem exists_9003 (_ : Odd 9003) : ∃ p, OMA.S_oeis_a393460.IsWitness 9003 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9003 - 2) = 1009 by decide]
  norm_num
private theorem exists_9004 (hodd : Odd 9004) : ∃ p, OMA.S_oeis_a393460.IsWitness 9004 p :=
  absurd hodd (by decide)
private theorem exists_9005 (_ : Odd 9005) : ∃ p, OMA.S_oeis_a393460.IsWitness 9005 p := by
  refine ⟨1009, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9005 - 1009) = 6997 by decide]
  norm_num
private theorem exists_9006 (hodd : Odd 9006) : ∃ p, OMA.S_oeis_a393460.IsWitness 9006 p :=
  absurd hodd (by decide)
private theorem exists_9007 (_ : Odd 9007) : ∃ p, OMA.S_oeis_a393460.IsWitness 9007 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9007 - 2) = 5009 by decide]
  norm_num
private theorem exists_9008 (hodd : Odd 9008) : ∃ p, OMA.S_oeis_a393460.IsWitness 9008 p :=
  absurd hodd (by decide)
private theorem exists_9009 (_ : Odd 9009) : ∃ p, OMA.S_oeis_a393460.IsWitness 9009 p := by
  refine ⟨1013, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9009 - 1013) = 6997 by decide]
  norm_num
private theorem exists_9010 (hodd : Odd 9010) : ∃ p, OMA.S_oeis_a393460.IsWitness 9010 p :=
  absurd hodd (by decide)
private theorem exists_9011 (_ : Odd 9011) : ∃ p, OMA.S_oeis_a393460.IsWitness 9011 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9011 - 3) = 8009 by decide]
  norm_num
private theorem exists_9012 (hodd : Odd 9012) : ∃ p, OMA.S_oeis_a393460.IsWitness 9012 p :=
  absurd hodd (by decide)
private theorem exists_9013 (_ : Odd 9013) : ∃ p, OMA.S_oeis_a393460.IsWitness 9013 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9013 - 2) = 1109 by decide]
  norm_num
private theorem exists_9014 (hodd : Odd 9014) : ∃ p, OMA.S_oeis_a393460.IsWitness 9014 p :=
  absurd hodd (by decide)
private theorem exists_9015 (_ : Odd 9015) : ∃ p, OMA.S_oeis_a393460.IsWitness 9015 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9015 - 2) = 3109 by decide]
  norm_num
private theorem exists_9016 (hodd : Odd 9016) : ∃ p, OMA.S_oeis_a393460.IsWitness 9016 p :=
  absurd hodd (by decide)
private theorem exists_9017 (_ : Odd 9017) : ∃ p, OMA.S_oeis_a393460.IsWitness 9017 p := by
  refine ⟨1021, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9017 - 1021) = 6997 by decide]
  norm_num
private theorem exists_9018 (hodd : Odd 9018) : ∃ p, OMA.S_oeis_a393460.IsWitness 9018 p :=
  absurd hodd (by decide)
private theorem exists_9019 (_ : Odd 9019) : ∃ p, OMA.S_oeis_a393460.IsWitness 9019 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9019 - 2) = 7109 by decide]
  norm_num
private theorem exists_9020 (hodd : Odd 9020) : ∃ p, OMA.S_oeis_a393460.IsWitness 9020 p :=
  absurd hodd (by decide)
private theorem exists_9021 (_ : Odd 9021) : ∃ p, OMA.S_oeis_a393460.IsWitness 9021 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9021 - 2) = 9109 by decide]
  norm_num
private theorem exists_9022 (hodd : Odd 9022) : ∃ p, OMA.S_oeis_a393460.IsWitness 9022 p :=
  absurd hodd (by decide)
private theorem exists_9023 (_ : Odd 9023) : ∃ p, OMA.S_oeis_a393460.IsWitness 9023 p := by
  refine ⟨1051, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9023 - 1051) = 2797 by decide]
  norm_num
private theorem exists_9024 (hodd : Odd 9024) : ∃ p, OMA.S_oeis_a393460.IsWitness 9024 p :=
  absurd hodd (by decide)
private theorem exists_9025 (_ : Odd 9025) : ∃ p, OMA.S_oeis_a393460.IsWitness 9025 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9025 - 2) = 3209 by decide]
  norm_num
private theorem exists_9026 (hodd : Odd 9026) : ∃ p, OMA.S_oeis_a393460.IsWitness 9026 p :=
  absurd hodd (by decide)
private theorem exists_9027 (_ : Odd 9027) : ∃ p, OMA.S_oeis_a393460.IsWitness 9027 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9027 - 2) = 5209 by decide]
  norm_num
private theorem exists_9028 (hodd : Odd 9028) : ∃ p, OMA.S_oeis_a393460.IsWitness 9028 p :=
  absurd hodd (by decide)
private theorem exists_9029 (_ : Odd 9029) : ∃ p, OMA.S_oeis_a393460.IsWitness 9029 p := by
  refine ⟨1033, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9029 - 1033) = 6997 by decide]
  norm_num
private theorem exists_9030 (hodd : Odd 9030) : ∃ p, OMA.S_oeis_a393460.IsWitness 9030 p :=
  absurd hodd (by decide)
private theorem exists_9031 (_ : Odd 9031) : ∃ p, OMA.S_oeis_a393460.IsWitness 9031 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9031 - 2) = 9209 by decide]
  norm_num
private theorem exists_9032 (hodd : Odd 9032) : ∃ p, OMA.S_oeis_a393460.IsWitness 9032 p :=
  absurd hodd (by decide)
private theorem exists_9033 (_ : Odd 9033) : ∃ p, OMA.S_oeis_a393460.IsWitness 9033 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9033 - 5) = 8209 by decide]
  norm_num
private theorem exists_9034 (hodd : Odd 9034) : ∃ p, OMA.S_oeis_a393460.IsWitness 9034 p :=
  absurd hodd (by decide)
private theorem exists_9035 (_ : Odd 9035) : ∃ p, OMA.S_oeis_a393460.IsWitness 9035 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9035 - 3) = 2309 by decide]
  norm_num
private theorem exists_9036 (hodd : Odd 9036) : ∃ p, OMA.S_oeis_a393460.IsWitness 9036 p :=
  absurd hodd (by decide)
private theorem exists_9037 (_ : Odd 9037) : ∃ p, OMA.S_oeis_a393460.IsWitness 9037 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9037 - 2) = 5309 by decide]
  norm_num
private theorem exists_9038 (hodd : Odd 9038) : ∃ p, OMA.S_oeis_a393460.IsWitness 9038 p :=
  absurd hodd (by decide)
private theorem exists_9039 (_ : Odd 9039) : ∃ p, OMA.S_oeis_a393460.IsWitness 9039 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9039 - 2) = 7309 by decide]
  norm_num
private theorem exists_9040 (hodd : Odd 9040) : ∃ p, OMA.S_oeis_a393460.IsWitness 9040 p :=
  absurd hodd (by decide)
private theorem exists_9041 (_ : Odd 9041) : ∃ p, OMA.S_oeis_a393460.IsWitness 9041 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9041 - 13) = 8209 by decide]
  norm_num
private theorem exists_9042 (hodd : Odd 9042) : ∃ p, OMA.S_oeis_a393460.IsWitness 9042 p :=
  absurd hodd (by decide)
private theorem exists_9043 (_ : Odd 9043) : ∃ p, OMA.S_oeis_a393460.IsWitness 9043 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9043 - 2) = 1409 by decide]
  norm_num
private theorem exists_9044 (hodd : Odd 9044) : ∃ p, OMA.S_oeis_a393460.IsWitness 9044 p :=
  absurd hodd (by decide)
private theorem exists_9045 (_ : Odd 9045) : ∃ p, OMA.S_oeis_a393460.IsWitness 9045 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9045 - 13) = 2309 by decide]
  norm_num
private theorem exists_9046 (hodd : Odd 9046) : ∃ p, OMA.S_oeis_a393460.IsWitness 9046 p :=
  absurd hodd (by decide)
private theorem exists_9047 (_ : Odd 9047) : ∃ p, OMA.S_oeis_a393460.IsWitness 9047 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9047 - 3) = 4409 by decide]
  norm_num
private theorem exists_9048 (hodd : Odd 9048) : ∃ p, OMA.S_oeis_a393460.IsWitness 9048 p :=
  absurd hodd (by decide)
private theorem exists_9049 (_ : Odd 9049) : ∃ p, OMA.S_oeis_a393460.IsWitness 9049 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9049 - 5) = 4409 by decide]
  norm_num
private theorem exists_9050 (hodd : Odd 9050) : ∃ p, OMA.S_oeis_a393460.IsWitness 9050 p :=
  absurd hodd (by decide)
private theorem exists_9051 (_ : Odd 9051) : ∃ p, OMA.S_oeis_a393460.IsWitness 9051 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9051 - 7) = 4409 by decide]
  norm_num
private theorem exists_9052 (hodd : Odd 9052) : ∃ p, OMA.S_oeis_a393460.IsWitness 9052 p :=
  absurd hodd (by decide)
private theorem exists_9053 (_ : Odd 9053) : ∃ p, OMA.S_oeis_a393460.IsWitness 9053 p := by
  refine ⟨1117, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9053 - 1117) = 6397 by decide]
  norm_num
private theorem exists_9054 (hodd : Odd 9054) : ∃ p, OMA.S_oeis_a393460.IsWitness 9054 p :=
  absurd hodd (by decide)
private theorem exists_9055 (_ : Odd 9055) : ∃ p, OMA.S_oeis_a393460.IsWitness 9055 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9055 - 11) = 4409 by decide]
  norm_num
private theorem exists_9056 (hodd : Odd 9056) : ∃ p, OMA.S_oeis_a393460.IsWitness 9056 p :=
  absurd hodd (by decide)
private theorem exists_9057 (_ : Odd 9057) : ∃ p, OMA.S_oeis_a393460.IsWitness 9057 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9057 - 13) = 4409 by decide]
  norm_num
private theorem exists_9058 (hodd : Odd 9058) : ∃ p, OMA.S_oeis_a393460.IsWitness 9058 p :=
  absurd hodd (by decide)
private theorem exists_9059 (_ : Odd 9059) : ∃ p, OMA.S_oeis_a393460.IsWitness 9059 p := by
  refine ⟨31, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9059 - 31) = 8209 by decide]
  norm_num
private theorem exists_9060 (hodd : Odd 9060) : ∃ p, OMA.S_oeis_a393460.IsWitness 9060 p :=
  absurd hodd (by decide)
private theorem exists_9061 (_ : Odd 9061) : ∃ p, OMA.S_oeis_a393460.IsWitness 9061 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9061 - 17) = 4409 by decide]
  norm_num
private theorem exists_9062 (hodd : Odd 9062) : ∃ p, OMA.S_oeis_a393460.IsWitness 9062 p :=
  absurd hodd (by decide)
private theorem exists_9063 (_ : Odd 9063) : ∃ p, OMA.S_oeis_a393460.IsWitness 9063 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9063 - 2) = 1609 by decide]
  norm_num
private theorem exists_9064 (hodd : Odd 9064) : ∃ p, OMA.S_oeis_a393460.IsWitness 9064 p :=
  absurd hodd (by decide)
private theorem exists_9065 (_ : Odd 9065) : ∃ p, OMA.S_oeis_a393460.IsWitness 9065 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9065 - 3) = 2609 by decide]
  norm_num
private theorem exists_9066 (hodd : Odd 9066) : ∃ p, OMA.S_oeis_a393460.IsWitness 9066 p :=
  absurd hodd (by decide)
private theorem exists_9067 (_ : Odd 9067) : ∃ p, OMA.S_oeis_a393460.IsWitness 9067 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9067 - 5) = 2609 by decide]
  norm_num
private theorem exists_9068 (hodd : Odd 9068) : ∃ p, OMA.S_oeis_a393460.IsWitness 9068 p :=
  absurd hodd (by decide)
private theorem exists_9069 (_ : Odd 9069) : ∃ p, OMA.S_oeis_a393460.IsWitness 9069 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9069 - 7) = 2609 by decide]
  norm_num
private theorem exists_9070 (hodd : Odd 9070) : ∃ p, OMA.S_oeis_a393460.IsWitness 9070 p :=
  absurd hodd (by decide)
private theorem exists_9071 (_ : Odd 9071) : ∃ p, OMA.S_oeis_a393460.IsWitness 9071 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9071 - 3) = 8609 by decide]
  norm_num
private theorem exists_9072 (hodd : Odd 9072) : ∃ p, OMA.S_oeis_a393460.IsWitness 9072 p :=
  absurd hodd (by decide)
private theorem exists_9073 (_ : Odd 9073) : ∃ p, OMA.S_oeis_a393460.IsWitness 9073 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9073 - 2) = 1709 by decide]
  norm_num
private theorem exists_9074 (hodd : Odd 9074) : ∃ p, OMA.S_oeis_a393460.IsWitness 9074 p :=
  absurd hodd (by decide)
private theorem exists_9075 (_ : Odd 9075) : ∃ p, OMA.S_oeis_a393460.IsWitness 9075 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9075 - 2) = 3709 by decide]
  norm_num
private theorem exists_9076 (hodd : Odd 9076) : ∃ p, OMA.S_oeis_a393460.IsWitness 9076 p :=
  absurd hodd (by decide)
private theorem exists_9077 (_ : Odd 9077) : ∃ p, OMA.S_oeis_a393460.IsWitness 9077 p := by
  refine ⟨1123, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9077 - 1123) = 4597 by decide]
  norm_num
private theorem exists_9078 (hodd : Odd 9078) : ∃ p, OMA.S_oeis_a393460.IsWitness 9078 p :=
  absurd hodd (by decide)
private theorem exists_9079 (_ : Odd 9079) : ∃ p, OMA.S_oeis_a393460.IsWitness 9079 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9079 - 3) = 6709 by decide]
  norm_num
private theorem exists_9080 (hodd : Odd 9080) : ∃ p, OMA.S_oeis_a393460.IsWitness 9080 p :=
  absurd hodd (by decide)
private theorem exists_9081 (_ : Odd 9081) : ∃ p, OMA.S_oeis_a393460.IsWitness 9081 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9081 - 5) = 6709 by decide]
  norm_num
private theorem exists_9082 (hodd : Odd 9082) : ∃ p, OMA.S_oeis_a393460.IsWitness 9082 p :=
  absurd hodd (by decide)
private theorem exists_9083 (_ : Odd 9083) : ∃ p, OMA.S_oeis_a393460.IsWitness 9083 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9083 - 7) = 6709 by decide]
  norm_num
private theorem exists_9084 (hodd : Odd 9084) : ∃ p, OMA.S_oeis_a393460.IsWitness 9084 p :=
  absurd hodd (by decide)
private theorem exists_9085 (_ : Odd 9085) : ∃ p, OMA.S_oeis_a393460.IsWitness 9085 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9085 - 17) = 8609 by decide]
  norm_num
private theorem exists_9086 (hodd : Odd 9086) : ∃ p, OMA.S_oeis_a393460.IsWitness 9086 p :=
  absurd hodd (by decide)
private theorem exists_9087 (_ : Odd 9087) : ∃ p, OMA.S_oeis_a393460.IsWitness 9087 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9087 - 11) = 6709 by decide]
  norm_num
private theorem exists_9088 (hodd : Odd 9088) : ∃ p, OMA.S_oeis_a393460.IsWitness 9088 p :=
  absurd hodd (by decide)
private theorem exists_9089 (_ : Odd 9089) : ∃ p, OMA.S_oeis_a393460.IsWitness 9089 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9089 - 13) = 6709 by decide]
  norm_num
private theorem exists_9090 (hodd : Odd 9090) : ∃ p, OMA.S_oeis_a393460.IsWitness 9090 p :=
  absurd hodd (by decide)
private theorem exists_9091 (_ : Odd 9091) : ∃ p, OMA.S_oeis_a393460.IsWitness 9091 p := by
  refine ⟨23, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9091 - 23) = 8609 by decide]
  norm_num
private theorem exists_9092 (hodd : Odd 9092) : ∃ p, OMA.S_oeis_a393460.IsWitness 9092 p :=
  absurd hodd (by decide)
private theorem exists_9093 (_ : Odd 9093) : ∃ p, OMA.S_oeis_a393460.IsWitness 9093 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9093 - 17) = 6709 by decide]
  norm_num
private theorem exists_9094 (hodd : Odd 9094) : ∃ p, OMA.S_oeis_a393460.IsWitness 9094 p :=
  absurd hodd (by decide)
private theorem exists_9095 (_ : Odd 9095) : ∃ p, OMA.S_oeis_a393460.IsWitness 9095 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9095 - 3) = 2909 by decide]
  norm_num
private theorem exists_9096 (hodd : Odd 9096) : ∃ p, OMA.S_oeis_a393460.IsWitness 9096 p :=
  absurd hodd (by decide)
private theorem exists_9097 (_ : Odd 9097) : ∃ p, OMA.S_oeis_a393460.IsWitness 9097 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9097 - 3) = 4909 by decide]
  norm_num
private theorem exists_9098 (hodd : Odd 9098) : ∃ p, OMA.S_oeis_a393460.IsWitness 9098 p :=
  absurd hodd (by decide)
private theorem exists_9099 (_ : Odd 9099) : ∃ p, OMA.S_oeis_a393460.IsWitness 9099 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9099 - 5) = 4909 by decide]
  norm_num
private theorem exists_9100 (hodd : Odd 9100) : ∃ p, OMA.S_oeis_a393460.IsWitness 9100 p :=
  absurd hodd (by decide)
private theorem exists_9101 (_ : Odd 9101) : ∃ p, OMA.S_oeis_a393460.IsWitness 9101 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9101 - 7) = 4909 by decide]
  norm_num
private theorem exists_9102 (hodd : Odd 9102) : ∃ p, OMA.S_oeis_a393460.IsWitness 9102 p :=
  absurd hodd (by decide)
private theorem exists_9103 (_ : Odd 9103) : ∃ p, OMA.S_oeis_a393460.IsWitness 9103 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9103 - 2) = 1019 by decide]
  norm_num
private theorem exists_9104 (hodd : Odd 9104) : ∃ p, OMA.S_oeis_a393460.IsWitness 9104 p :=
  absurd hodd (by decide)
private theorem exists_9105 (_ : Odd 9105) : ∃ p, OMA.S_oeis_a393460.IsWitness 9105 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9105 - 2) = 3019 by decide]
  norm_num
private theorem exists_9106 (hodd : Odd 9106) : ∃ p, OMA.S_oeis_a393460.IsWitness 9106 p :=
  absurd hodd (by decide)
private theorem exists_9107 (_ : Odd 9107) : ∃ p, OMA.S_oeis_a393460.IsWitness 9107 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9107 - 3) = 4019 by decide]
  norm_num
private theorem exists_9108 (hodd : Odd 9108) : ∃ p, OMA.S_oeis_a393460.IsWitness 9108 p :=
  absurd hodd (by decide)
private theorem exists_9109 (_ : Odd 9109) : ∃ p, OMA.S_oeis_a393460.IsWitness 9109 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9109 - 2) = 7019 by decide]
  norm_num
private theorem exists_9110 (hodd : Odd 9110) : ∃ p, OMA.S_oeis_a393460.IsWitness 9110 p :=
  absurd hodd (by decide)
private theorem exists_9111 (_ : Odd 9111) : ∃ p, OMA.S_oeis_a393460.IsWitness 9111 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9111 - 7) = 4019 by decide]
  norm_num
private theorem exists_9112 (hodd : Odd 9112) : ∃ p, OMA.S_oeis_a393460.IsWitness 9112 p :=
  absurd hodd (by decide)
private theorem exists_9113 (_ : Odd 9113) : ∃ p, OMA.S_oeis_a393460.IsWitness 9113 p := by
  refine ⟨19, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9113 - 19) = 4909 by decide]
  norm_num
private theorem exists_9114 (hodd : Odd 9114) : ∃ p, OMA.S_oeis_a393460.IsWitness 9114 p :=
  absurd hodd (by decide)
private theorem exists_9115 (_ : Odd 9115) : ∃ p, OMA.S_oeis_a393460.IsWitness 9115 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9115 - 2) = 3119 by decide]
  norm_num
private theorem exists_9116 (hodd : Odd 9116) : ∃ p, OMA.S_oeis_a393460.IsWitness 9116 p :=
  absurd hodd (by decide)
private theorem exists_9117 (_ : Odd 9117) : ∃ p, OMA.S_oeis_a393460.IsWitness 9117 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9117 - 2) = 5119 by decide]
  norm_num
private theorem exists_9118 (hodd : Odd 9118) : ∃ p, OMA.S_oeis_a393460.IsWitness 9118 p :=
  absurd hodd (by decide)
private theorem exists_9119 (_ : Odd 9119) : ∃ p, OMA.S_oeis_a393460.IsWitness 9119 p := by
  refine ⟨43, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9119 - 43) = 6709 by decide]
  norm_num
private theorem exists_9120 (hodd : Odd 9120) : ∃ p, OMA.S_oeis_a393460.IsWitness 9120 p :=
  absurd hodd (by decide)
private theorem exists_9121 (_ : Odd 9121) : ∃ p, OMA.S_oeis_a393460.IsWitness 9121 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9121 - 17) = 4019 by decide]
  norm_num
private theorem exists_9122 (hodd : Odd 9122) : ∃ p, OMA.S_oeis_a393460.IsWitness 9122 p :=
  absurd hodd (by decide)
private theorem exists_9123 (_ : Odd 9123) : ∃ p, OMA.S_oeis_a393460.IsWitness 9123 p := by
  refine ⟨19, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9123 - 19) = 4019 by decide]
  norm_num
private theorem exists_9124 (hodd : Odd 9124) : ∃ p, OMA.S_oeis_a393460.IsWitness 9124 p :=
  absurd hodd (by decide)
private theorem exists_9125 (_ : Odd 9125) : ∃ p, OMA.S_oeis_a393460.IsWitness 9125 p := by
  refine ⟨31, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9125 - 31) = 4909 by decide]
  norm_num
private theorem exists_9126 (hodd : Odd 9126) : ∃ p, OMA.S_oeis_a393460.IsWitness 9126 p :=
  absurd hodd (by decide)
private theorem exists_9127 (_ : Odd 9127) : ∃ p, OMA.S_oeis_a393460.IsWitness 9127 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9127 - 3) = 4219 by decide]
  norm_num
private theorem exists_9128 (hodd : Odd 9128) : ∃ p, OMA.S_oeis_a393460.IsWitness 9128 p :=
  absurd hodd (by decide)
private theorem exists_9129 (_ : Odd 9129) : ∃ p, OMA.S_oeis_a393460.IsWitness 9129 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9129 - 2) = 7219 by decide]
  norm_num
private theorem exists_9130 (hodd : Odd 9130) : ∃ p, OMA.S_oeis_a393460.IsWitness 9130 p :=
  absurd hodd (by decide)
private theorem exists_9131 (_ : Odd 9131) : ∃ p, OMA.S_oeis_a393460.IsWitness 9131 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9131 - 3) = 8219 by decide]
  norm_num
private theorem exists_9132 (hodd : Odd 9132) : ∃ p, OMA.S_oeis_a393460.IsWitness 9132 p :=
  absurd hodd (by decide)
private theorem exists_9133 (_ : Odd 9133) : ∃ p, OMA.S_oeis_a393460.IsWitness 9133 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9133 - 2) = 1319 by decide]
  norm_num
private theorem exists_9134 (hodd : Odd 9134) : ∃ p, OMA.S_oeis_a393460.IsWitness 9134 p :=
  absurd hodd (by decide)
private theorem exists_9135 (_ : Odd 9135) : ∃ p, OMA.S_oeis_a393460.IsWitness 9135 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9135 - 2) = 3319 by decide]
  norm_num
private theorem exists_9136 (hodd : Odd 9136) : ∃ p, OMA.S_oeis_a393460.IsWitness 9136 p :=
  absurd hodd (by decide)
private theorem exists_9137 (_ : Odd 9137) : ∃ p, OMA.S_oeis_a393460.IsWitness 9137 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9137 - 13) = 4219 by decide]
  norm_num
private theorem exists_9138 (hodd : Odd 9138) : ∃ p, OMA.S_oeis_a393460.IsWitness 9138 p :=
  absurd hodd (by decide)
private theorem exists_9139 (_ : Odd 9139) : ∃ p, OMA.S_oeis_a393460.IsWitness 9139 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9139 - 11) = 8219 by decide]
  norm_num
private theorem exists_9140 (hodd : Odd 9140) : ∃ p, OMA.S_oeis_a393460.IsWitness 9140 p :=
  absurd hodd (by decide)
private theorem exists_9141 (_ : Odd 9141) : ∃ p, OMA.S_oeis_a393460.IsWitness 9141 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9141 - 2) = 9319 by decide]
  norm_num
private theorem exists_9142 (hodd : Odd 9142) : ∃ p, OMA.S_oeis_a393460.IsWitness 9142 p :=
  absurd hodd (by decide)
private theorem exists_9143 (_ : Odd 9143) : ∃ p, OMA.S_oeis_a393460.IsWitness 9143 p := by
  refine ⟨19, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9143 - 19) = 4219 by decide]
  norm_num
private theorem exists_9144 (hodd : Odd 9144) : ∃ p, OMA.S_oeis_a393460.IsWitness 9144 p :=
  absurd hodd (by decide)
private theorem exists_9145 (_ : Odd 9145) : ∃ p, OMA.S_oeis_a393460.IsWitness 9145 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9145 - 17) = 8219 by decide]
  norm_num
private theorem exists_9146 (hodd : Odd 9146) : ∃ p, OMA.S_oeis_a393460.IsWitness 9146 p :=
  absurd hodd (by decide)
private theorem exists_9147 (_ : Odd 9147) : ∃ p, OMA.S_oeis_a393460.IsWitness 9147 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9147 - 2) = 5419 by decide]
  norm_num
private theorem exists_9148 (hodd : Odd 9148) : ∃ p, OMA.S_oeis_a393460.IsWitness 9148 p :=
  absurd hodd (by decide)
private theorem exists_9149 (_ : Odd 9149) : ∃ p, OMA.S_oeis_a393460.IsWitness 9149 p := by
  refine ⟨73, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9149 - 73) = 6709 by decide]
  norm_num
private theorem exists_9150 (hodd : Odd 9150) : ∃ p, OMA.S_oeis_a393460.IsWitness 9150 p :=
  absurd hodd (by decide)
private theorem exists_9151 (_ : Odd 9151) : ∃ p, OMA.S_oeis_a393460.IsWitness 9151 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9151 - 2) = 9419 by decide]
  norm_num
private theorem exists_9152 (hodd : Odd 9152) : ∃ p, OMA.S_oeis_a393460.IsWitness 9152 p :=
  absurd hodd (by decide)
private theorem exists_9153 (_ : Odd 9153) : ∃ p, OMA.S_oeis_a393460.IsWitness 9153 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9153 - 5) = 8419 by decide]
  norm_num
private theorem exists_9154 (hodd : Odd 9154) : ∃ p, OMA.S_oeis_a393460.IsWitness 9154 p :=
  absurd hodd (by decide)
private theorem exists_9155 (_ : Odd 9155) : ∃ p, OMA.S_oeis_a393460.IsWitness 9155 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9155 - 7) = 8419 by decide]
  norm_num
private theorem exists_9156 (hodd : Odd 9156) : ∃ p, OMA.S_oeis_a393460.IsWitness 9156 p :=
  absurd hodd (by decide)
private theorem exists_9157 (_ : Odd 9157) : ∃ p, OMA.S_oeis_a393460.IsWitness 9157 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9157 - 2) = 5519 by decide]
  norm_num
private theorem exists_9158 (hodd : Odd 9158) : ∃ p, OMA.S_oeis_a393460.IsWitness 9158 p :=
  absurd hodd (by decide)
private theorem exists_9159 (_ : Odd 9159) : ∃ p, OMA.S_oeis_a393460.IsWitness 9159 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9159 - 5) = 4519 by decide]
  norm_num
private theorem exists_9160 (hodd : Odd 9160) : ∃ p, OMA.S_oeis_a393460.IsWitness 9160 p :=
  absurd hodd (by decide)
private theorem exists_9161 (_ : Odd 9161) : ∃ p, OMA.S_oeis_a393460.IsWitness 9161 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9161 - 7) = 4519 by decide]
  norm_num
private theorem exists_9162 (hodd : Odd 9162) : ∃ p, OMA.S_oeis_a393460.IsWitness 9162 p :=
  absurd hodd (by decide)
private theorem exists_9163 (_ : Odd 9163) : ∃ p, OMA.S_oeis_a393460.IsWitness 9163 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9163 - 2) = 1619 by decide]
  norm_num
private theorem exists_9164 (hodd : Odd 9164) : ∃ p, OMA.S_oeis_a393460.IsWitness 9164 p :=
  absurd hodd (by decide)
private theorem exists_9165 (_ : Odd 9165) : ∃ p, OMA.S_oeis_a393460.IsWitness 9165 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9165 - 11) = 4519 by decide]
  norm_num
private theorem exists_9166 (hodd : Odd 9166) : ∃ p, OMA.S_oeis_a393460.IsWitness 9166 p :=
  absurd hodd (by decide)
private theorem exists_9167 (_ : Odd 9167) : ∃ p, OMA.S_oeis_a393460.IsWitness 9167 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9167 - 13) = 4519 by decide]
  norm_num
private theorem exists_9168 (hodd : Odd 9168) : ∃ p, OMA.S_oeis_a393460.IsWitness 9168 p :=
  absurd hodd (by decide)
private theorem exists_9169 (_ : Odd 9169) : ∃ p, OMA.S_oeis_a393460.IsWitness 9169 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9169 - 3) = 6619 by decide]
  norm_num
private theorem exists_9170 (hodd : Odd 9170) : ∃ p, OMA.S_oeis_a393460.IsWitness 9170 p :=
  absurd hodd (by decide)
private theorem exists_9171 (_ : Odd 9171) : ∃ p, OMA.S_oeis_a393460.IsWitness 9171 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9171 - 2) = 9619 by decide]
  norm_num
private theorem exists_9172 (hodd : Odd 9172) : ∃ p, OMA.S_oeis_a393460.IsWitness 9172 p :=
  absurd hodd (by decide)
private theorem exists_9173 (_ : Odd 9173) : ∃ p, OMA.S_oeis_a393460.IsWitness 9173 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9173 - 7) = 6619 by decide]
  norm_num
private theorem exists_9174 (hodd : Odd 9174) : ∃ p, OMA.S_oeis_a393460.IsWitness 9174 p :=
  absurd hodd (by decide)
private theorem exists_9175 (_ : Odd 9175) : ∃ p, OMA.S_oeis_a393460.IsWitness 9175 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9175 - 2) = 3719 by decide]
  norm_num
private theorem exists_9176 (hodd : Odd 9176) : ∃ p, OMA.S_oeis_a393460.IsWitness 9176 p :=
  absurd hodd (by decide)
private theorem exists_9177 (_ : Odd 9177) : ∃ p, OMA.S_oeis_a393460.IsWitness 9177 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9177 - 5) = 2719 by decide]
  norm_num
private theorem exists_9178 (hodd : Odd 9178) : ∃ p, OMA.S_oeis_a393460.IsWitness 9178 p :=
  absurd hodd (by decide)
private theorem exists_9179 (_ : Odd 9179) : ∃ p, OMA.S_oeis_a393460.IsWitness 9179 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9179 - 3) = 6719 by decide]
  norm_num
private theorem exists_9180 (hodd : Odd 9180) : ∃ p, OMA.S_oeis_a393460.IsWitness 9180 p :=
  absurd hodd (by decide)
private theorem exists_9181 (_ : Odd 9181) : ∃ p, OMA.S_oeis_a393460.IsWitness 9181 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9181 - 2) = 9719 by decide]
  norm_num
private theorem exists_9182 (hodd : Odd 9182) : ∃ p, OMA.S_oeis_a393460.IsWitness 9182 p :=
  absurd hodd (by decide)
private theorem exists_9183 (_ : Odd 9183) : ∃ p, OMA.S_oeis_a393460.IsWitness 9183 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9183 - 5) = 8719 by decide]
  norm_num
private theorem exists_9184 (hodd : Odd 9184) : ∃ p, OMA.S_oeis_a393460.IsWitness 9184 p :=
  absurd hodd (by decide)
private theorem exists_9185 (_ : Odd 9185) : ∃ p, OMA.S_oeis_a393460.IsWitness 9185 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9185 - 3) = 2819 by decide]
  norm_num
private theorem exists_9186 (hodd : Odd 9186) : ∃ p, OMA.S_oeis_a393460.IsWitness 9186 p :=
  absurd hodd (by decide)
private theorem exists_9187 (_ : Odd 9187) : ∃ p, OMA.S_oeis_a393460.IsWitness 9187 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9187 - 5) = 2819 by decide]
  norm_num
private theorem exists_9188 (hodd : Odd 9188) : ∃ p, OMA.S_oeis_a393460.IsWitness 9188 p :=
  absurd hodd (by decide)
private theorem exists_9189 (_ : Odd 9189) : ∃ p, OMA.S_oeis_a393460.IsWitness 9189 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9189 - 7) = 2819 by decide]
  norm_num
private theorem exists_9190 (hodd : Odd 9190) : ∃ p, OMA.S_oeis_a393460.IsWitness 9190 p :=
  absurd hodd (by decide)
private theorem exists_9191 (_ : Odd 9191) : ∃ p, OMA.S_oeis_a393460.IsWitness 9191 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9191 - 3) = 8819 by decide]
  norm_num
private theorem exists_9192 (hodd : Odd 9192) : ∃ p, OMA.S_oeis_a393460.IsWitness 9192 p :=
  absurd hodd (by decide)
private theorem exists_9193 (_ : Odd 9193) : ∃ p, OMA.S_oeis_a393460.IsWitness 9193 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9193 - 5) = 8819 by decide]
  norm_num
private theorem exists_9194 (hodd : Odd 9194) : ∃ p, OMA.S_oeis_a393460.IsWitness 9194 p :=
  absurd hodd (by decide)
private theorem exists_9195 (_ : Odd 9195) : ∃ p, OMA.S_oeis_a393460.IsWitness 9195 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9195 - 2) = 3919 by decide]
  norm_num
private theorem exists_9196 (hodd : Odd 9196) : ∃ p, OMA.S_oeis_a393460.IsWitness 9196 p :=
  absurd hodd (by decide)
private theorem exists_9197 (_ : Odd 9197) : ∃ p, OMA.S_oeis_a393460.IsWitness 9197 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9197 - 3) = 4919 by decide]
  norm_num
private theorem exists_9198 (hodd : Odd 9198) : ∃ p, OMA.S_oeis_a393460.IsWitness 9198 p :=
  absurd hodd (by decide)
private theorem exists_9199 (_ : Odd 9199) : ∃ p, OMA.S_oeis_a393460.IsWitness 9199 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9199 - 2) = 7919 by decide]
  norm_num
private theorem exists_9200 (hodd : Odd 9200) : ∃ p, OMA.S_oeis_a393460.IsWitness 9200 p :=
  absurd hodd (by decide)
private theorem exists_9201 (_ : Odd 9201) : ∃ p, OMA.S_oeis_a393460.IsWitness 9201 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9201 - 7) = 4919 by decide]
  norm_num
private theorem exists_9202 (hodd : Odd 9202) : ∃ p, OMA.S_oeis_a393460.IsWitness 9202 p :=
  absurd hodd (by decide)
private theorem exists_9203 (_ : Odd 9203) : ∃ p, OMA.S_oeis_a393460.IsWitness 9203 p := by
  refine ⟨31, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9203 - 31) = 2719 by decide]
  norm_num
private theorem exists_9204 (hodd : Odd 9204) : ∃ p, OMA.S_oeis_a393460.IsWitness 9204 p :=
  absurd hodd (by decide)
private theorem exists_9205 (_ : Odd 9205) : ∃ p, OMA.S_oeis_a393460.IsWitness 9205 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9205 - 3) = 2029 by decide]
  norm_num
private theorem exists_9206 (hodd : Odd 9206) : ∃ p, OMA.S_oeis_a393460.IsWitness 9206 p :=
  absurd hodd (by decide)
private theorem exists_9207 (_ : Odd 9207) : ∃ p, OMA.S_oeis_a393460.IsWitness 9207 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9207 - 5) = 2029 by decide]
  norm_num
private theorem exists_9208 (hodd : Odd 9208) : ∃ p, OMA.S_oeis_a393460.IsWitness 9208 p :=
  absurd hodd (by decide)
private theorem exists_9209 (_ : Odd 9209) : ∃ p, OMA.S_oeis_a393460.IsWitness 9209 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9209 - 3) = 6029 by decide]
  norm_num
private theorem exists_9210 (hodd : Odd 9210) : ∃ p, OMA.S_oeis_a393460.IsWitness 9210 p :=
  absurd hodd (by decide)
private theorem exists_9211 (_ : Odd 9211) : ∃ p, OMA.S_oeis_a393460.IsWitness 9211 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9211 - 2) = 9029 by decide]
  norm_num
private theorem exists_9212 (hodd : Odd 9212) : ∃ p, OMA.S_oeis_a393460.IsWitness 9212 p :=
  absurd hodd (by decide)
private theorem exists_9213 (_ : Odd 9213) : ∃ p, OMA.S_oeis_a393460.IsWitness 9213 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9213 - 2) = 1129 by decide]
  norm_num
private theorem exists_9214 (hodd : Odd 9214) : ∃ p, OMA.S_oeis_a393460.IsWitness 9214 p :=
  absurd hodd (by decide)
private theorem exists_9215 (_ : Odd 9215) : ∃ p, OMA.S_oeis_a393460.IsWitness 9215 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9215 - 3) = 2129 by decide]
  norm_num
private theorem exists_9216 (hodd : Odd 9216) : ∃ p, OMA.S_oeis_a393460.IsWitness 9216 p :=
  absurd hodd (by decide)
private theorem exists_9217 (_ : Odd 9217) : ∃ p, OMA.S_oeis_a393460.IsWitness 9217 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9217 - 3) = 4129 by decide]
  norm_num
private theorem exists_9218 (hodd : Odd 9218) : ∃ p, OMA.S_oeis_a393460.IsWitness 9218 p :=
  absurd hodd (by decide)
private theorem exists_9219 (_ : Odd 9219) : ∃ p, OMA.S_oeis_a393460.IsWitness 9219 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9219 - 2) = 7129 by decide]
  norm_num
private theorem exists_9220 (hodd : Odd 9220) : ∃ p, OMA.S_oeis_a393460.IsWitness 9220 p :=
  absurd hodd (by decide)
private theorem exists_9221 (_ : Odd 9221) : ∃ p, OMA.S_oeis_a393460.IsWitness 9221 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9221 - 7) = 4129 by decide]
  norm_num
private theorem exists_9222 (hodd : Odd 9222) : ∃ p, OMA.S_oeis_a393460.IsWitness 9222 p :=
  absurd hodd (by decide)
private theorem exists_9223 (_ : Odd 9223) : ∃ p, OMA.S_oeis_a393460.IsWitness 9223 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9223 - 2) = 1229 by decide]
  norm_num
private theorem exists_9224 (hodd : Odd 9224) : ∃ p, OMA.S_oeis_a393460.IsWitness 9224 p :=
  absurd hodd (by decide)
private theorem exists_9225 (_ : Odd 9225) : ∃ p, OMA.S_oeis_a393460.IsWitness 9225 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9225 - 2) = 3229 by decide]
  norm_num
private theorem exists_9226 (hodd : Odd 9226) : ∃ p, OMA.S_oeis_a393460.IsWitness 9226 p :=
  absurd hodd (by decide)
private theorem exists_9227 (_ : Odd 9227) : ∃ p, OMA.S_oeis_a393460.IsWitness 9227 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9227 - 3) = 4229 by decide]
  norm_num
private theorem exists_9228 (hodd : Odd 9228) : ∃ p, OMA.S_oeis_a393460.IsWitness 9228 p :=
  absurd hodd (by decide)
private theorem exists_9229 (_ : Odd 9229) : ∃ p, OMA.S_oeis_a393460.IsWitness 9229 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9229 - 2) = 7229 by decide]
  norm_num
private theorem exists_9230 (hodd : Odd 9230) : ∃ p, OMA.S_oeis_a393460.IsWitness 9230 p :=
  absurd hodd (by decide)
private theorem exists_9231 (_ : Odd 9231) : ∃ p, OMA.S_oeis_a393460.IsWitness 9231 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9231 - 5) = 6229 by decide]
  norm_num
private theorem exists_9232 (hodd : Odd 9232) : ∃ p, OMA.S_oeis_a393460.IsWitness 9232 p :=
  absurd hodd (by decide)
private theorem exists_9233 (_ : Odd 9233) : ∃ p, OMA.S_oeis_a393460.IsWitness 9233 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9233 - 7) = 6229 by decide]
  norm_num
private theorem exists_9234 (hodd : Odd 9234) : ∃ p, OMA.S_oeis_a393460.IsWitness 9234 p :=
  absurd hodd (by decide)
private theorem exists_9235 (_ : Odd 9235) : ∃ p, OMA.S_oeis_a393460.IsWitness 9235 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9235 - 2) = 3329 by decide]
  norm_num
private theorem exists_9236 (hodd : Odd 9236) : ∃ p, OMA.S_oeis_a393460.IsWitness 9236 p :=
  absurd hodd (by decide)
private theorem exists_9237 (_ : Odd 9237) : ∃ p, OMA.S_oeis_a393460.IsWitness 9237 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9237 - 11) = 6229 by decide]
  norm_num
private theorem exists_9238 (hodd : Odd 9238) : ∃ p, OMA.S_oeis_a393460.IsWitness 9238 p :=
  absurd hodd (by decide)
private theorem exists_9239 (_ : Odd 9239) : ∃ p, OMA.S_oeis_a393460.IsWitness 9239 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9239 - 3) = 6329 by decide]
  norm_num
private theorem exists_9240 (hodd : Odd 9240) : ∃ p, OMA.S_oeis_a393460.IsWitness 9240 p :=
  absurd hodd (by decide)
private theorem exists_9241 (_ : Odd 9241) : ∃ p, OMA.S_oeis_a393460.IsWitness 9241 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9241 - 3) = 8329 by decide]
  norm_num
private theorem exists_9242 (hodd : Odd 9242) : ∃ p, OMA.S_oeis_a393460.IsWitness 9242 p :=
  absurd hodd (by decide)
private theorem exists_9243 (_ : Odd 9243) : ∃ p, OMA.S_oeis_a393460.IsWitness 9243 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9243 - 2) = 1429 by decide]
  norm_num
private theorem exists_9244 (hodd : Odd 9244) : ∃ p, OMA.S_oeis_a393460.IsWitness 9244 p :=
  absurd hodd (by decide)
private theorem exists_9245 (_ : Odd 9245) : ∃ p, OMA.S_oeis_a393460.IsWitness 9245 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9245 - 7) = 8329 by decide]
  norm_num
private theorem exists_9246 (hodd : Odd 9246) : ∃ p, OMA.S_oeis_a393460.IsWitness 9246 p :=
  absurd hodd (by decide)
private theorem exists_9247 (_ : Odd 9247) : ∃ p, OMA.S_oeis_a393460.IsWitness 9247 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9247 - 11) = 6329 by decide]
  norm_num
private theorem exists_9248 (hodd : Odd 9248) : ∃ p, OMA.S_oeis_a393460.IsWitness 9248 p :=
  absurd hodd (by decide)
private theorem exists_9249 (_ : Odd 9249) : ∃ p, OMA.S_oeis_a393460.IsWitness 9249 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9249 - 11) = 8329 by decide]
  norm_num
private theorem exists_9250 (hodd : Odd 9250) : ∃ p, OMA.S_oeis_a393460.IsWitness 9250 p :=
  absurd hodd (by decide)
private theorem exists_9251 (_ : Odd 9251) : ∃ p, OMA.S_oeis_a393460.IsWitness 9251 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9251 - 3) = 8429 by decide]
  norm_num
private theorem exists_9252 (hodd : Odd 9252) : ∃ p, OMA.S_oeis_a393460.IsWitness 9252 p :=
  absurd hodd (by decide)
private theorem exists_9253 (_ : Odd 9253) : ∃ p, OMA.S_oeis_a393460.IsWitness 9253 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9253 - 5) = 8429 by decide]
  norm_num
private theorem exists_9254 (hodd : Odd 9254) : ∃ p, OMA.S_oeis_a393460.IsWitness 9254 p :=
  absurd hodd (by decide)
private theorem exists_9255 (_ : Odd 9255) : ∃ p, OMA.S_oeis_a393460.IsWitness 9255 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9255 - 2) = 3529 by decide]
  norm_num
private theorem exists_9256 (hodd : Odd 9256) : ∃ p, OMA.S_oeis_a393460.IsWitness 9256 p :=
  absurd hodd (by decide)
private theorem exists_9257 (_ : Odd 9257) : ∃ p, OMA.S_oeis_a393460.IsWitness 9257 p := by
  refine ⟨19, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9257 - 19) = 8329 by decide]
  norm_num
private theorem exists_9258 (hodd : Odd 9258) : ∃ p, OMA.S_oeis_a393460.IsWitness 9258 p :=
  absurd hodd (by decide)
private theorem exists_9259 (_ : Odd 9259) : ∃ p, OMA.S_oeis_a393460.IsWitness 9259 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9259 - 2) = 7529 by decide]
  norm_num
private theorem exists_9260 (hodd : Odd 9260) : ∃ p, OMA.S_oeis_a393460.IsWitness 9260 p :=
  absurd hodd (by decide)
private theorem exists_9261 (_ : Odd 9261) : ∃ p, OMA.S_oeis_a393460.IsWitness 9261 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9261 - 5) = 6529 by decide]
  norm_num
private theorem exists_9262 (hodd : Odd 9262) : ∃ p, OMA.S_oeis_a393460.IsWitness 9262 p :=
  absurd hodd (by decide)
private theorem exists_9263 (_ : Odd 9263) : ∃ p, OMA.S_oeis_a393460.IsWitness 9263 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9263 - 7) = 6529 by decide]
  norm_num
private theorem exists_9264 (hodd : Odd 9264) : ∃ p, OMA.S_oeis_a393460.IsWitness 9264 p :=
  absurd hodd (by decide)
private theorem exists_9265 (_ : Odd 9265) : ∃ p, OMA.S_oeis_a393460.IsWitness 9265 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9265 - 17) = 8429 by decide]
  norm_num
private theorem exists_9266 (hodd : Odd 9266) : ∃ p, OMA.S_oeis_a393460.IsWitness 9266 p :=
  absurd hodd (by decide)
private theorem exists_9267 (_ : Odd 9267) : ∃ p, OMA.S_oeis_a393460.IsWitness 9267 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9267 - 11) = 6529 by decide]
  norm_num
private theorem exists_9268 (hodd : Odd 9268) : ∃ p, OMA.S_oeis_a393460.IsWitness 9268 p :=
  absurd hodd (by decide)
private theorem exists_9269 (_ : Odd 9269) : ∃ p, OMA.S_oeis_a393460.IsWitness 9269 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9269 - 13) = 6529 by decide]
  norm_num
private theorem exists_9270 (hodd : Odd 9270) : ∃ p, OMA.S_oeis_a393460.IsWitness 9270 p :=
  absurd hodd (by decide)
private theorem exists_9271 (_ : Odd 9271) : ∃ p, OMA.S_oeis_a393460.IsWitness 9271 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9271 - 2) = 9629 by decide]
  norm_num
private theorem exists_9272 (hodd : Odd 9272) : ∃ p, OMA.S_oeis_a393460.IsWitness 9272 p :=
  absurd hodd (by decide)
private theorem exists_9273 (_ : Odd 9273) : ∃ p, OMA.S_oeis_a393460.IsWitness 9273 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9273 - 5) = 8629 by decide]
  norm_num
private theorem exists_9274 (hodd : Odd 9274) : ∃ p, OMA.S_oeis_a393460.IsWitness 9274 p :=
  absurd hodd (by decide)
private theorem exists_9275 (_ : Odd 9275) : ∃ p, OMA.S_oeis_a393460.IsWitness 9275 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9275 - 3) = 2729 by decide]
  norm_num
private theorem exists_9276 (hodd : Odd 9276) : ∃ p, OMA.S_oeis_a393460.IsWitness 9276 p :=
  absurd hodd (by decide)
private theorem exists_9277 (_ : Odd 9277) : ∃ p, OMA.S_oeis_a393460.IsWitness 9277 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9277 - 3) = 4729 by decide]
  norm_num
private theorem exists_9278 (hodd : Odd 9278) : ∃ p, OMA.S_oeis_a393460.IsWitness 9278 p :=
  absurd hodd (by decide)
private theorem exists_9279 (_ : Odd 9279) : ∃ p, OMA.S_oeis_a393460.IsWitness 9279 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9279 - 5) = 4729 by decide]
  norm_num
private theorem exists_9280 (hodd : Odd 9280) : ∃ p, OMA.S_oeis_a393460.IsWitness 9280 p :=
  absurd hodd (by decide)
private theorem exists_9281 (_ : Odd 9281) : ∃ p, OMA.S_oeis_a393460.IsWitness 9281 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9281 - 7) = 4729 by decide]
  norm_num
private theorem exists_9282 (hodd : Odd 9282) : ∃ p, OMA.S_oeis_a393460.IsWitness 9282 p :=
  absurd hodd (by decide)
private theorem exists_9283 (_ : Odd 9283) : ∃ p, OMA.S_oeis_a393460.IsWitness 9283 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9283 - 11) = 2729 by decide]
  norm_num
private theorem exists_9284 (hodd : Odd 9284) : ∃ p, OMA.S_oeis_a393460.IsWitness 9284 p :=
  absurd hodd (by decide)
private theorem exists_9285 (_ : Odd 9285) : ∃ p, OMA.S_oeis_a393460.IsWitness 9285 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9285 - 11) = 4729 by decide]
  norm_num
private theorem exists_9286 (hodd : Odd 9286) : ∃ p, OMA.S_oeis_a393460.IsWitness 9286 p :=
  absurd hodd (by decide)
private theorem exists_9287 (_ : Odd 9287) : ∃ p, OMA.S_oeis_a393460.IsWitness 9287 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9287 - 13) = 4729 by decide]
  norm_num
private theorem exists_9288 (hodd : Odd 9288) : ∃ p, OMA.S_oeis_a393460.IsWitness 9288 p :=
  absurd hodd (by decide)
private theorem exists_9289 (_ : Odd 9289) : ∃ p, OMA.S_oeis_a393460.IsWitness 9289 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9289 - 2) = 7829 by decide]
  norm_num
private theorem exists_9290 (hodd : Odd 9290) : ∃ p, OMA.S_oeis_a393460.IsWitness 9290 p :=
  absurd hodd (by decide)
private theorem exists_9291 (_ : Odd 9291) : ∃ p, OMA.S_oeis_a393460.IsWitness 9291 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9291 - 2) = 9829 by decide]
  norm_num
private theorem exists_9292 (hodd : Odd 9292) : ∃ p, OMA.S_oeis_a393460.IsWitness 9292 p :=
  absurd hodd (by decide)
private theorem exists_9293 (_ : Odd 9293) : ∃ p, OMA.S_oeis_a393460.IsWitness 9293 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9293 - 7) = 6829 by decide]
  norm_num
private theorem exists_9294 (hodd : Odd 9294) : ∃ p, OMA.S_oeis_a393460.IsWitness 9294 p :=
  absurd hodd (by decide)
private theorem exists_9295 (_ : Odd 9295) : ∃ p, OMA.S_oeis_a393460.IsWitness 9295 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9295 - 2) = 3929 by decide]
  norm_num
private theorem exists_9296 (hodd : Odd 9296) : ∃ p, OMA.S_oeis_a393460.IsWitness 9296 p :=
  absurd hodd (by decide)
private theorem exists_9297 (_ : Odd 9297) : ∃ p, OMA.S_oeis_a393460.IsWitness 9297 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9297 - 11) = 6829 by decide]
  norm_num
private theorem exists_9298 (hodd : Odd 9298) : ∃ p, OMA.S_oeis_a393460.IsWitness 9298 p :=
  absurd hodd (by decide)
private theorem exists_9299 (_ : Odd 9299) : ∃ p, OMA.S_oeis_a393460.IsWitness 9299 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9299 - 13) = 6829 by decide]
  norm_num
private theorem exists_9300 (hodd : Odd 9300) : ∃ p, OMA.S_oeis_a393460.IsWitness 9300 p :=
  absurd hodd (by decide)
private theorem exists_block_9001_9020 (n : ℕ) (hlo : 9001 ≤ n) (hhi : n ≤ 9020) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9001 hodd
  · exact exists_9002 hodd
  · exact exists_9003 hodd
  · exact exists_9004 hodd
  · exact exists_9005 hodd
  · exact exists_9006 hodd
  · exact exists_9007 hodd
  · exact exists_9008 hodd
  · exact exists_9009 hodd
  · exact exists_9010 hodd
  · exact exists_9011 hodd
  · exact exists_9012 hodd
  · exact exists_9013 hodd
  · exact exists_9014 hodd
  · exact exists_9015 hodd
  · exact exists_9016 hodd
  · exact exists_9017 hodd
  · exact exists_9018 hodd
  · exact exists_9019 hodd
  · exact exists_9020 hodd
private theorem exists_block_9021_9040 (n : ℕ) (hlo : 9021 ≤ n) (hhi : n ≤ 9040) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9021 hodd
  · exact exists_9022 hodd
  · exact exists_9023 hodd
  · exact exists_9024 hodd
  · exact exists_9025 hodd
  · exact exists_9026 hodd
  · exact exists_9027 hodd
  · exact exists_9028 hodd
  · exact exists_9029 hodd
  · exact exists_9030 hodd
  · exact exists_9031 hodd
  · exact exists_9032 hodd
  · exact exists_9033 hodd
  · exact exists_9034 hodd
  · exact exists_9035 hodd
  · exact exists_9036 hodd
  · exact exists_9037 hodd
  · exact exists_9038 hodd
  · exact exists_9039 hodd
  · exact exists_9040 hodd
private theorem exists_block_9041_9060 (n : ℕ) (hlo : 9041 ≤ n) (hhi : n ≤ 9060) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9041 hodd
  · exact exists_9042 hodd
  · exact exists_9043 hodd
  · exact exists_9044 hodd
  · exact exists_9045 hodd
  · exact exists_9046 hodd
  · exact exists_9047 hodd
  · exact exists_9048 hodd
  · exact exists_9049 hodd
  · exact exists_9050 hodd
  · exact exists_9051 hodd
  · exact exists_9052 hodd
  · exact exists_9053 hodd
  · exact exists_9054 hodd
  · exact exists_9055 hodd
  · exact exists_9056 hodd
  · exact exists_9057 hodd
  · exact exists_9058 hodd
  · exact exists_9059 hodd
  · exact exists_9060 hodd
private theorem exists_block_9061_9080 (n : ℕ) (hlo : 9061 ≤ n) (hhi : n ≤ 9080) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9061 hodd
  · exact exists_9062 hodd
  · exact exists_9063 hodd
  · exact exists_9064 hodd
  · exact exists_9065 hodd
  · exact exists_9066 hodd
  · exact exists_9067 hodd
  · exact exists_9068 hodd
  · exact exists_9069 hodd
  · exact exists_9070 hodd
  · exact exists_9071 hodd
  · exact exists_9072 hodd
  · exact exists_9073 hodd
  · exact exists_9074 hodd
  · exact exists_9075 hodd
  · exact exists_9076 hodd
  · exact exists_9077 hodd
  · exact exists_9078 hodd
  · exact exists_9079 hodd
  · exact exists_9080 hodd
private theorem exists_block_9081_9100 (n : ℕ) (hlo : 9081 ≤ n) (hhi : n ≤ 9100) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9081 hodd
  · exact exists_9082 hodd
  · exact exists_9083 hodd
  · exact exists_9084 hodd
  · exact exists_9085 hodd
  · exact exists_9086 hodd
  · exact exists_9087 hodd
  · exact exists_9088 hodd
  · exact exists_9089 hodd
  · exact exists_9090 hodd
  · exact exists_9091 hodd
  · exact exists_9092 hodd
  · exact exists_9093 hodd
  · exact exists_9094 hodd
  · exact exists_9095 hodd
  · exact exists_9096 hodd
  · exact exists_9097 hodd
  · exact exists_9098 hodd
  · exact exists_9099 hodd
  · exact exists_9100 hodd
private theorem exists_block_9101_9120 (n : ℕ) (hlo : 9101 ≤ n) (hhi : n ≤ 9120) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9101 hodd
  · exact exists_9102 hodd
  · exact exists_9103 hodd
  · exact exists_9104 hodd
  · exact exists_9105 hodd
  · exact exists_9106 hodd
  · exact exists_9107 hodd
  · exact exists_9108 hodd
  · exact exists_9109 hodd
  · exact exists_9110 hodd
  · exact exists_9111 hodd
  · exact exists_9112 hodd
  · exact exists_9113 hodd
  · exact exists_9114 hodd
  · exact exists_9115 hodd
  · exact exists_9116 hodd
  · exact exists_9117 hodd
  · exact exists_9118 hodd
  · exact exists_9119 hodd
  · exact exists_9120 hodd
private theorem exists_block_9121_9140 (n : ℕ) (hlo : 9121 ≤ n) (hhi : n ≤ 9140) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9121 hodd
  · exact exists_9122 hodd
  · exact exists_9123 hodd
  · exact exists_9124 hodd
  · exact exists_9125 hodd
  · exact exists_9126 hodd
  · exact exists_9127 hodd
  · exact exists_9128 hodd
  · exact exists_9129 hodd
  · exact exists_9130 hodd
  · exact exists_9131 hodd
  · exact exists_9132 hodd
  · exact exists_9133 hodd
  · exact exists_9134 hodd
  · exact exists_9135 hodd
  · exact exists_9136 hodd
  · exact exists_9137 hodd
  · exact exists_9138 hodd
  · exact exists_9139 hodd
  · exact exists_9140 hodd
private theorem exists_block_9141_9160 (n : ℕ) (hlo : 9141 ≤ n) (hhi : n ≤ 9160) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9141 hodd
  · exact exists_9142 hodd
  · exact exists_9143 hodd
  · exact exists_9144 hodd
  · exact exists_9145 hodd
  · exact exists_9146 hodd
  · exact exists_9147 hodd
  · exact exists_9148 hodd
  · exact exists_9149 hodd
  · exact exists_9150 hodd
  · exact exists_9151 hodd
  · exact exists_9152 hodd
  · exact exists_9153 hodd
  · exact exists_9154 hodd
  · exact exists_9155 hodd
  · exact exists_9156 hodd
  · exact exists_9157 hodd
  · exact exists_9158 hodd
  · exact exists_9159 hodd
  · exact exists_9160 hodd
private theorem exists_block_9161_9180 (n : ℕ) (hlo : 9161 ≤ n) (hhi : n ≤ 9180) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9161 hodd
  · exact exists_9162 hodd
  · exact exists_9163 hodd
  · exact exists_9164 hodd
  · exact exists_9165 hodd
  · exact exists_9166 hodd
  · exact exists_9167 hodd
  · exact exists_9168 hodd
  · exact exists_9169 hodd
  · exact exists_9170 hodd
  · exact exists_9171 hodd
  · exact exists_9172 hodd
  · exact exists_9173 hodd
  · exact exists_9174 hodd
  · exact exists_9175 hodd
  · exact exists_9176 hodd
  · exact exists_9177 hodd
  · exact exists_9178 hodd
  · exact exists_9179 hodd
  · exact exists_9180 hodd
private theorem exists_block_9181_9200 (n : ℕ) (hlo : 9181 ≤ n) (hhi : n ≤ 9200) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9181 hodd
  · exact exists_9182 hodd
  · exact exists_9183 hodd
  · exact exists_9184 hodd
  · exact exists_9185 hodd
  · exact exists_9186 hodd
  · exact exists_9187 hodd
  · exact exists_9188 hodd
  · exact exists_9189 hodd
  · exact exists_9190 hodd
  · exact exists_9191 hodd
  · exact exists_9192 hodd
  · exact exists_9193 hodd
  · exact exists_9194 hodd
  · exact exists_9195 hodd
  · exact exists_9196 hodd
  · exact exists_9197 hodd
  · exact exists_9198 hodd
  · exact exists_9199 hodd
  · exact exists_9200 hodd
private theorem exists_block_9201_9220 (n : ℕ) (hlo : 9201 ≤ n) (hhi : n ≤ 9220) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9201 hodd
  · exact exists_9202 hodd
  · exact exists_9203 hodd
  · exact exists_9204 hodd
  · exact exists_9205 hodd
  · exact exists_9206 hodd
  · exact exists_9207 hodd
  · exact exists_9208 hodd
  · exact exists_9209 hodd
  · exact exists_9210 hodd
  · exact exists_9211 hodd
  · exact exists_9212 hodd
  · exact exists_9213 hodd
  · exact exists_9214 hodd
  · exact exists_9215 hodd
  · exact exists_9216 hodd
  · exact exists_9217 hodd
  · exact exists_9218 hodd
  · exact exists_9219 hodd
  · exact exists_9220 hodd
private theorem exists_block_9221_9240 (n : ℕ) (hlo : 9221 ≤ n) (hhi : n ≤ 9240) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9221 hodd
  · exact exists_9222 hodd
  · exact exists_9223 hodd
  · exact exists_9224 hodd
  · exact exists_9225 hodd
  · exact exists_9226 hodd
  · exact exists_9227 hodd
  · exact exists_9228 hodd
  · exact exists_9229 hodd
  · exact exists_9230 hodd
  · exact exists_9231 hodd
  · exact exists_9232 hodd
  · exact exists_9233 hodd
  · exact exists_9234 hodd
  · exact exists_9235 hodd
  · exact exists_9236 hodd
  · exact exists_9237 hodd
  · exact exists_9238 hodd
  · exact exists_9239 hodd
  · exact exists_9240 hodd
private theorem exists_block_9241_9260 (n : ℕ) (hlo : 9241 ≤ n) (hhi : n ≤ 9260) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9241 hodd
  · exact exists_9242 hodd
  · exact exists_9243 hodd
  · exact exists_9244 hodd
  · exact exists_9245 hodd
  · exact exists_9246 hodd
  · exact exists_9247 hodd
  · exact exists_9248 hodd
  · exact exists_9249 hodd
  · exact exists_9250 hodd
  · exact exists_9251 hodd
  · exact exists_9252 hodd
  · exact exists_9253 hodd
  · exact exists_9254 hodd
  · exact exists_9255 hodd
  · exact exists_9256 hodd
  · exact exists_9257 hodd
  · exact exists_9258 hodd
  · exact exists_9259 hodd
  · exact exists_9260 hodd
private theorem exists_block_9261_9280 (n : ℕ) (hlo : 9261 ≤ n) (hhi : n ≤ 9280) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9261 hodd
  · exact exists_9262 hodd
  · exact exists_9263 hodd
  · exact exists_9264 hodd
  · exact exists_9265 hodd
  · exact exists_9266 hodd
  · exact exists_9267 hodd
  · exact exists_9268 hodd
  · exact exists_9269 hodd
  · exact exists_9270 hodd
  · exact exists_9271 hodd
  · exact exists_9272 hodd
  · exact exists_9273 hodd
  · exact exists_9274 hodd
  · exact exists_9275 hodd
  · exact exists_9276 hodd
  · exact exists_9277 hodd
  · exact exists_9278 hodd
  · exact exists_9279 hodd
  · exact exists_9280 hodd
private theorem exists_block_9281_9300 (n : ℕ) (hlo : 9281 ≤ n) (hhi : n ≤ 9300) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9281 hodd
  · exact exists_9282 hodd
  · exact exists_9283 hodd
  · exact exists_9284 hodd
  · exact exists_9285 hodd
  · exact exists_9286 hodd
  · exact exists_9287 hodd
  · exact exists_9288 hodd
  · exact exists_9289 hodd
  · exact exists_9290 hodd
  · exact exists_9291 hodd
  · exact exists_9292 hodd
  · exact exists_9293 hodd
  · exact exists_9294 hodd
  · exact exists_9295 hodd
  · exact exists_9296 hodd
  · exact exists_9297 hodd
  · exact exists_9298 hodd
  · exact exists_9299 hodd
  · exact exists_9300 hodd

private theorem exists_of_range (n : ℕ) (hn : 9000 < n) (hN : n ≤ 9300) (hodd : Odd n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  rcases Nat.lt_or_ge n 9021 with h9021 | h9021
  · exact exists_block_9001_9020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h9021) hodd
  rcases Nat.lt_or_ge n 9041 with h9041 | h9041
  · exact exists_block_9021_9040 n h9021 (Nat.lt_succ_iff.mp h9041) hodd
  rcases Nat.lt_or_ge n 9061 with h9061 | h9061
  · exact exists_block_9041_9060 n h9041 (Nat.lt_succ_iff.mp h9061) hodd
  rcases Nat.lt_or_ge n 9081 with h9081 | h9081
  · exact exists_block_9061_9080 n h9061 (Nat.lt_succ_iff.mp h9081) hodd
  rcases Nat.lt_or_ge n 9101 with h9101 | h9101
  · exact exists_block_9081_9100 n h9081 (Nat.lt_succ_iff.mp h9101) hodd
  rcases Nat.lt_or_ge n 9121 with h9121 | h9121
  · exact exists_block_9101_9120 n h9101 (Nat.lt_succ_iff.mp h9121) hodd
  rcases Nat.lt_or_ge n 9141 with h9141 | h9141
  · exact exists_block_9121_9140 n h9121 (Nat.lt_succ_iff.mp h9141) hodd
  rcases Nat.lt_or_ge n 9161 with h9161 | h9161
  · exact exists_block_9141_9160 n h9141 (Nat.lt_succ_iff.mp h9161) hodd
  rcases Nat.lt_or_ge n 9181 with h9181 | h9181
  · exact exists_block_9161_9180 n h9161 (Nat.lt_succ_iff.mp h9181) hodd
  rcases Nat.lt_or_ge n 9201 with h9201 | h9201
  · exact exists_block_9181_9200 n h9181 (Nat.lt_succ_iff.mp h9201) hodd
  rcases Nat.lt_or_ge n 9221 with h9221 | h9221
  · exact exists_block_9201_9220 n h9201 (Nat.lt_succ_iff.mp h9221) hodd
  rcases Nat.lt_or_ge n 9241 with h9241 | h9241
  · exact exists_block_9221_9240 n h9221 (Nat.lt_succ_iff.mp h9241) hodd
  rcases Nat.lt_or_ge n 9261 with h9261 | h9261
  · exact exists_block_9241_9260 n h9241 (Nat.lt_succ_iff.mp h9261) hodd
  rcases Nat.lt_or_ge n 9281 with h9281 | h9281
  · exact exists_block_9261_9280 n h9261 (Nat.lt_succ_iff.mp h9281) hodd
  exact exists_block_9281_9300 n h9281 hN hodd

def H1 : Prop :=
  ∀ n : ℕ, 9000 < n → n ≤ 9300 → Odd n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

def H2 : Prop :=
  ∀ n : ℕ, 9300 < n → Odd n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

theorem H1_holds : H1 := by
  intro n hn hN hodd
  exact exists_of_range n hn hN hodd

theorem main : H1 → H2 → OMA.R_oeis_a393460_R1_H2_R1.H4 := by
  intro h1 h2 n hn hodd
  rcases Nat.lt_or_ge 9300 n with h | h
  · exact h2 n h hodd
  · exact h1 n hn h hodd

end OMA.R_oeis_a393460_R1_H2_R1_H4_R1
