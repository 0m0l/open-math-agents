import OMAReductions.R_oeis_a393460_R1_H1_R1
import Mathlib

/-
  Every even n with 9001 ≤ n ≤ 9300 satisfies oeis-a393460.
  The leftover is every even n > 9300.
-/

namespace OMA.R_oeis_a393460_R1_H1_R1_H4_R1

private theorem exists_9001 (heven : Even 9001) : ∃ p, OMA.S_oeis_a393460.IsWitness 9001 p :=
  absurd heven (by decide)
private theorem exists_9002 (_ : Even 9002) : ∃ p, OMA.S_oeis_a393460.IsWitness 9002 p := by
  refine ⟨1033, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9002 - 1033) = 9697 by decide]
  norm_num
private theorem exists_9003 (heven : Even 9003) : ∃ p, OMA.S_oeis_a393460.IsWitness 9003 p :=
  absurd heven (by decide)
private theorem exists_9004 (_ : Even 9004) : ∃ p, OMA.S_oeis_a393460.IsWitness 9004 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9004 - 3) = 1009 by decide]
  norm_num
private theorem exists_9005 (heven : Even 9005) : ∃ p, OMA.S_oeis_a393460.IsWitness 9005 p :=
  absurd heven (by decide)
private theorem exists_9006 (_ : Even 9006) : ∃ p, OMA.S_oeis_a393460.IsWitness 9006 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9006 - 5) = 1009 by decide]
  norm_num
private theorem exists_9007 (heven : Even 9007) : ∃ p, OMA.S_oeis_a393460.IsWitness 9007 p :=
  absurd heven (by decide)
private theorem exists_9008 (_ : Even 9008) : ∃ p, OMA.S_oeis_a393460.IsWitness 9008 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9008 - 3) = 5009 by decide]
  norm_num
private theorem exists_9009 (heven : Even 9009) : ∃ p, OMA.S_oeis_a393460.IsWitness 9009 p :=
  absurd heven (by decide)
private theorem exists_9010 (_ : Even 9010) : ∃ p, OMA.S_oeis_a393460.IsWitness 9010 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9010 - 2) = 8009 by decide]
  norm_num
private theorem exists_9011 (heven : Even 9011) : ∃ p, OMA.S_oeis_a393460.IsWitness 9011 p :=
  absurd heven (by decide)
private theorem exists_9012 (_ : Even 9012) : ∃ p, OMA.S_oeis_a393460.IsWitness 9012 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9012 - 7) = 5009 by decide]
  norm_num
private theorem exists_9013 (heven : Even 9013) : ∃ p, OMA.S_oeis_a393460.IsWitness 9013 p :=
  absurd heven (by decide)
private theorem exists_9014 (_ : Even 9014) : ∃ p, OMA.S_oeis_a393460.IsWitness 9014 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9014 - 3) = 1109 by decide]
  norm_num
private theorem exists_9015 (heven : Even 9015) : ∃ p, OMA.S_oeis_a393460.IsWitness 9015 p :=
  absurd heven (by decide)
private theorem exists_9016 (_ : Even 9016) : ∃ p, OMA.S_oeis_a393460.IsWitness 9016 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9016 - 3) = 3109 by decide]
  norm_num
private theorem exists_9017 (heven : Even 9017) : ∃ p, OMA.S_oeis_a393460.IsWitness 9017 p :=
  absurd heven (by decide)
private theorem exists_9018 (_ : Even 9018) : ∃ p, OMA.S_oeis_a393460.IsWitness 9018 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9018 - 5) = 3109 by decide]
  norm_num
private theorem exists_9019 (heven : Even 9019) : ∃ p, OMA.S_oeis_a393460.IsWitness 9019 p :=
  absurd heven (by decide)
private theorem exists_9020 (_ : Even 9020) : ∃ p, OMA.S_oeis_a393460.IsWitness 9020 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9020 - 3) = 7109 by decide]
  norm_num
private theorem exists_9021 (heven : Even 9021) : ∃ p, OMA.S_oeis_a393460.IsWitness 9021 p :=
  absurd heven (by decide)
private theorem exists_9022 (_ : Even 9022) : ∃ p, OMA.S_oeis_a393460.IsWitness 9022 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9022 - 3) = 9109 by decide]
  norm_num
private theorem exists_9023 (heven : Even 9023) : ∃ p, OMA.S_oeis_a393460.IsWitness 9023 p :=
  absurd heven (by decide)
private theorem exists_9024 (_ : Even 9024) : ∃ p, OMA.S_oeis_a393460.IsWitness 9024 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9024 - 5) = 9109 by decide]
  norm_num
private theorem exists_9025 (heven : Even 9025) : ∃ p, OMA.S_oeis_a393460.IsWitness 9025 p :=
  absurd heven (by decide)
private theorem exists_9026 (_ : Even 9026) : ∃ p, OMA.S_oeis_a393460.IsWitness 9026 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9026 - 3) = 3209 by decide]
  norm_num
private theorem exists_9027 (heven : Even 9027) : ∃ p, OMA.S_oeis_a393460.IsWitness 9027 p :=
  absurd heven (by decide)
private theorem exists_9028 (_ : Even 9028) : ∃ p, OMA.S_oeis_a393460.IsWitness 9028 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9028 - 3) = 5209 by decide]
  norm_num
private theorem exists_9029 (heven : Even 9029) : ∃ p, OMA.S_oeis_a393460.IsWitness 9029 p :=
  absurd heven (by decide)
private theorem exists_9030 (_ : Even 9030) : ∃ p, OMA.S_oeis_a393460.IsWitness 9030 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9030 - 2) = 8209 by decide]
  norm_num
private theorem exists_9031 (heven : Even 9031) : ∃ p, OMA.S_oeis_a393460.IsWitness 9031 p :=
  absurd heven (by decide)
private theorem exists_9032 (_ : Even 9032) : ∃ p, OMA.S_oeis_a393460.IsWitness 9032 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9032 - 3) = 9209 by decide]
  norm_num
private theorem exists_9033 (heven : Even 9033) : ∃ p, OMA.S_oeis_a393460.IsWitness 9033 p :=
  absurd heven (by decide)
private theorem exists_9034 (_ : Even 9034) : ∃ p, OMA.S_oeis_a393460.IsWitness 9034 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9034 - 2) = 2309 by decide]
  norm_num
private theorem exists_9035 (heven : Even 9035) : ∃ p, OMA.S_oeis_a393460.IsWitness 9035 p :=
  absurd heven (by decide)
private theorem exists_9036 (_ : Even 9036) : ∃ p, OMA.S_oeis_a393460.IsWitness 9036 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9036 - 7) = 9209 by decide]
  norm_num
private theorem exists_9037 (heven : Even 9037) : ∃ p, OMA.S_oeis_a393460.IsWitness 9037 p :=
  absurd heven (by decide)
private theorem exists_9038 (_ : Even 9038) : ∃ p, OMA.S_oeis_a393460.IsWitness 9038 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9038 - 3) = 5309 by decide]
  norm_num
private theorem exists_9039 (heven : Even 9039) : ∃ p, OMA.S_oeis_a393460.IsWitness 9039 p :=
  absurd heven (by decide)
private theorem exists_9040 (_ : Even 9040) : ∃ p, OMA.S_oeis_a393460.IsWitness 9040 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9040 - 3) = 7309 by decide]
  norm_num
private theorem exists_9041 (heven : Even 9041) : ∃ p, OMA.S_oeis_a393460.IsWitness 9041 p :=
  absurd heven (by decide)
private theorem exists_9042 (_ : Even 9042) : ∃ p, OMA.S_oeis_a393460.IsWitness 9042 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9042 - 5) = 7309 by decide]
  norm_num
private theorem exists_9043 (heven : Even 9043) : ∃ p, OMA.S_oeis_a393460.IsWitness 9043 p :=
  absurd heven (by decide)
private theorem exists_9044 (_ : Even 9044) : ∃ p, OMA.S_oeis_a393460.IsWitness 9044 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9044 - 3) = 1409 by decide]
  norm_num
private theorem exists_9045 (heven : Even 9045) : ∃ p, OMA.S_oeis_a393460.IsWitness 9045 p :=
  absurd heven (by decide)
private theorem exists_9046 (_ : Even 9046) : ∃ p, OMA.S_oeis_a393460.IsWitness 9046 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9046 - 2) = 4409 by decide]
  norm_num
private theorem exists_9047 (heven : Even 9047) : ∃ p, OMA.S_oeis_a393460.IsWitness 9047 p :=
  absurd heven (by decide)
private theorem exists_9048 (_ : Even 9048) : ∃ p, OMA.S_oeis_a393460.IsWitness 9048 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9048 - 7) = 1409 by decide]
  norm_num
private theorem exists_9049 (heven : Even 9049) : ∃ p, OMA.S_oeis_a393460.IsWitness 9049 p :=
  absurd heven (by decide)
private theorem exists_9050 (_ : Even 9050) : ∃ p, OMA.S_oeis_a393460.IsWitness 9050 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9050 - 13) = 7309 by decide]
  norm_num
private theorem exists_9051 (heven : Even 9051) : ∃ p, OMA.S_oeis_a393460.IsWitness 9051 p :=
  absurd heven (by decide)
private theorem exists_9052 (_ : Even 9052) : ∃ p, OMA.S_oeis_a393460.IsWitness 9052 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9052 - 11) = 1409 by decide]
  norm_num
private theorem exists_9053 (heven : Even 9053) : ∃ p, OMA.S_oeis_a393460.IsWitness 9053 p :=
  absurd heven (by decide)
private theorem exists_9054 (_ : Even 9054) : ∃ p, OMA.S_oeis_a393460.IsWitness 9054 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9054 - 13) = 1409 by decide]
  norm_num
private theorem exists_9055 (heven : Even 9055) : ∃ p, OMA.S_oeis_a393460.IsWitness 9055 p :=
  absurd heven (by decide)
private theorem exists_9056 (_ : Even 9056) : ∃ p, OMA.S_oeis_a393460.IsWitness 9056 p := by
  refine ⟨19, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9056 - 19) = 7309 by decide]
  norm_num
private theorem exists_9057 (heven : Even 9057) : ∃ p, OMA.S_oeis_a393460.IsWitness 9057 p :=
  absurd heven (by decide)
private theorem exists_9058 (_ : Even 9058) : ∃ p, OMA.S_oeis_a393460.IsWitness 9058 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9058 - 17) = 1409 by decide]
  norm_num
private theorem exists_9059 (heven : Even 9059) : ∃ p, OMA.S_oeis_a393460.IsWitness 9059 p :=
  absurd heven (by decide)
private theorem exists_9060 (_ : Even 9060) : ∃ p, OMA.S_oeis_a393460.IsWitness 9060 p := by
  refine ⟨19, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9060 - 19) = 1409 by decide]
  norm_num
private theorem exists_9061 (heven : Even 9061) : ∃ p, OMA.S_oeis_a393460.IsWitness 9061 p :=
  absurd heven (by decide)
private theorem exists_9062 (_ : Even 9062) : ∃ p, OMA.S_oeis_a393460.IsWitness 9062 p := by
  refine ⟨37, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9062 - 37) = 5209 by decide]
  norm_num
private theorem exists_9063 (heven : Even 9063) : ∃ p, OMA.S_oeis_a393460.IsWitness 9063 p :=
  absurd heven (by decide)
private theorem exists_9064 (_ : Even 9064) : ∃ p, OMA.S_oeis_a393460.IsWitness 9064 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9064 - 2) = 2609 by decide]
  norm_num
private theorem exists_9065 (heven : Even 9065) : ∃ p, OMA.S_oeis_a393460.IsWitness 9065 p :=
  absurd heven (by decide)
private theorem exists_9066 (_ : Even 9066) : ∃ p, OMA.S_oeis_a393460.IsWitness 9066 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9066 - 5) = 1609 by decide]
  norm_num
private theorem exists_9067 (heven : Even 9067) : ∃ p, OMA.S_oeis_a393460.IsWitness 9067 p :=
  absurd heven (by decide)
private theorem exists_9068 (_ : Even 9068) : ∃ p, OMA.S_oeis_a393460.IsWitness 9068 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9068 - 7) = 1609 by decide]
  norm_num
private theorem exists_9069 (heven : Even 9069) : ∃ p, OMA.S_oeis_a393460.IsWitness 9069 p :=
  absurd heven (by decide)
private theorem exists_9070 (_ : Even 9070) : ∃ p, OMA.S_oeis_a393460.IsWitness 9070 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9070 - 2) = 8609 by decide]
  norm_num
private theorem exists_9071 (heven : Even 9071) : ∃ p, OMA.S_oeis_a393460.IsWitness 9071 p :=
  absurd heven (by decide)
private theorem exists_9072 (_ : Even 9072) : ∃ p, OMA.S_oeis_a393460.IsWitness 9072 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9072 - 11) = 1609 by decide]
  norm_num
private theorem exists_9073 (heven : Even 9073) : ∃ p, OMA.S_oeis_a393460.IsWitness 9073 p :=
  absurd heven (by decide)
private theorem exists_9074 (_ : Even 9074) : ∃ p, OMA.S_oeis_a393460.IsWitness 9074 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9074 - 3) = 1709 by decide]
  norm_num
private theorem exists_9075 (heven : Even 9075) : ∃ p, OMA.S_oeis_a393460.IsWitness 9075 p :=
  absurd heven (by decide)
private theorem exists_9076 (_ : Even 9076) : ∃ p, OMA.S_oeis_a393460.IsWitness 9076 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9076 - 3) = 3709 by decide]
  norm_num
private theorem exists_9077 (heven : Even 9077) : ∃ p, OMA.S_oeis_a393460.IsWitness 9077 p :=
  absurd heven (by decide)
private theorem exists_9078 (_ : Even 9078) : ∃ p, OMA.S_oeis_a393460.IsWitness 9078 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9078 - 2) = 6709 by decide]
  norm_num
private theorem exists_9079 (heven : Even 9079) : ∃ p, OMA.S_oeis_a393460.IsWitness 9079 p :=
  absurd heven (by decide)
private theorem exists_9080 (_ : Even 9080) : ∃ p, OMA.S_oeis_a393460.IsWitness 9080 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9080 - 7) = 3709 by decide]
  norm_num
private theorem exists_9081 (heven : Even 9081) : ∃ p, OMA.S_oeis_a393460.IsWitness 9081 p :=
  absurd heven (by decide)
private theorem exists_9082 (_ : Even 9082) : ∃ p, OMA.S_oeis_a393460.IsWitness 9082 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9082 - 11) = 1709 by decide]
  norm_num
private theorem exists_9083 (heven : Even 9083) : ∃ p, OMA.S_oeis_a393460.IsWitness 9083 p :=
  absurd heven (by decide)
private theorem exists_9084 (_ : Even 9084) : ∃ p, OMA.S_oeis_a393460.IsWitness 9084 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9084 - 11) = 3709 by decide]
  norm_num
private theorem exists_9085 (heven : Even 9085) : ∃ p, OMA.S_oeis_a393460.IsWitness 9085 p :=
  absurd heven (by decide)
private theorem exists_9086 (_ : Even 9086) : ∃ p, OMA.S_oeis_a393460.IsWitness 9086 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9086 - 13) = 3709 by decide]
  norm_num
private theorem exists_9087 (heven : Even 9087) : ∃ p, OMA.S_oeis_a393460.IsWitness 9087 p :=
  absurd heven (by decide)
private theorem exists_9088 (_ : Even 9088) : ∃ p, OMA.S_oeis_a393460.IsWitness 9088 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9088 - 17) = 1709 by decide]
  norm_num
private theorem exists_9089 (heven : Even 9089) : ∃ p, OMA.S_oeis_a393460.IsWitness 9089 p :=
  absurd heven (by decide)
private theorem exists_9090 (_ : Even 9090) : ∃ p, OMA.S_oeis_a393460.IsWitness 9090 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9090 - 17) = 3709 by decide]
  norm_num
private theorem exists_9091 (heven : Even 9091) : ∃ p, OMA.S_oeis_a393460.IsWitness 9091 p :=
  absurd heven (by decide)
private theorem exists_9092 (_ : Even 9092) : ∃ p, OMA.S_oeis_a393460.IsWitness 9092 p := by
  refine ⟨19, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9092 - 19) = 3709 by decide]
  norm_num
private theorem exists_9093 (heven : Even 9093) : ∃ p, OMA.S_oeis_a393460.IsWitness 9093 p :=
  absurd heven (by decide)
private theorem exists_9094 (_ : Even 9094) : ∃ p, OMA.S_oeis_a393460.IsWitness 9094 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9094 - 2) = 2909 by decide]
  norm_num
private theorem exists_9095 (heven : Even 9095) : ∃ p, OMA.S_oeis_a393460.IsWitness 9095 p :=
  absurd heven (by decide)
private theorem exists_9096 (_ : Even 9096) : ∃ p, OMA.S_oeis_a393460.IsWitness 9096 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9096 - 2) = 4909 by decide]
  norm_num
private theorem exists_9097 (heven : Even 9097) : ∃ p, OMA.S_oeis_a393460.IsWitness 9097 p :=
  absurd heven (by decide)
private theorem exists_9098 (_ : Even 9098) : ∃ p, OMA.S_oeis_a393460.IsWitness 9098 p := by
  refine ⟨37, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9098 - 37) = 1609 by decide]
  norm_num
private theorem exists_9099 (heven : Even 9099) : ∃ p, OMA.S_oeis_a393460.IsWitness 9099 p :=
  absurd heven (by decide)
private theorem exists_9100 (_ : Even 9100) : ∃ p, OMA.S_oeis_a393460.IsWitness 9100 p := by
  refine ⟨29, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9100 - 29) = 1709 by decide]
  norm_num
private theorem exists_9101 (heven : Even 9101) : ∃ p, OMA.S_oeis_a393460.IsWitness 9101 p :=
  absurd heven (by decide)
private theorem exists_9102 (_ : Even 9102) : ∃ p, OMA.S_oeis_a393460.IsWitness 9102 p := by
  refine ⟨29, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9102 - 29) = 3709 by decide]
  norm_num
private theorem exists_9103 (heven : Even 9103) : ∃ p, OMA.S_oeis_a393460.IsWitness 9103 p :=
  absurd heven (by decide)
private theorem exists_9104 (_ : Even 9104) : ∃ p, OMA.S_oeis_a393460.IsWitness 9104 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9104 - 3) = 1019 by decide]
  norm_num
private theorem exists_9105 (heven : Even 9105) : ∃ p, OMA.S_oeis_a393460.IsWitness 9105 p :=
  absurd heven (by decide)
private theorem exists_9106 (_ : Even 9106) : ∃ p, OMA.S_oeis_a393460.IsWitness 9106 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9106 - 2) = 4019 by decide]
  norm_num
private theorem exists_9107 (heven : Even 9107) : ∃ p, OMA.S_oeis_a393460.IsWitness 9107 p :=
  absurd heven (by decide)
private theorem exists_9108 (_ : Even 9108) : ∃ p, OMA.S_oeis_a393460.IsWitness 9108 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9108 - 5) = 3019 by decide]
  norm_num
private theorem exists_9109 (heven : Even 9109) : ∃ p, OMA.S_oeis_a393460.IsWitness 9109 p :=
  absurd heven (by decide)
private theorem exists_9110 (_ : Even 9110) : ∃ p, OMA.S_oeis_a393460.IsWitness 9110 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9110 - 3) = 7019 by decide]
  norm_num
private theorem exists_9111 (heven : Even 9111) : ∃ p, OMA.S_oeis_a393460.IsWitness 9111 p :=
  absurd heven (by decide)
private theorem exists_9112 (_ : Even 9112) : ∃ p, OMA.S_oeis_a393460.IsWitness 9112 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9112 - 5) = 7019 by decide]
  norm_num
private theorem exists_9113 (heven : Even 9113) : ∃ p, OMA.S_oeis_a393460.IsWitness 9113 p :=
  absurd heven (by decide)
private theorem exists_9114 (_ : Even 9114) : ∃ p, OMA.S_oeis_a393460.IsWitness 9114 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9114 - 7) = 7019 by decide]
  norm_num
private theorem exists_9115 (heven : Even 9115) : ∃ p, OMA.S_oeis_a393460.IsWitness 9115 p :=
  absurd heven (by decide)
private theorem exists_9116 (_ : Even 9116) : ∃ p, OMA.S_oeis_a393460.IsWitness 9116 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9116 - 3) = 3119 by decide]
  norm_num
private theorem exists_9117 (heven : Even 9117) : ∃ p, OMA.S_oeis_a393460.IsWitness 9117 p :=
  absurd heven (by decide)
private theorem exists_9118 (_ : Even 9118) : ∃ p, OMA.S_oeis_a393460.IsWitness 9118 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9118 - 3) = 5119 by decide]
  norm_num
private theorem exists_9119 (heven : Even 9119) : ∃ p, OMA.S_oeis_a393460.IsWitness 9119 p :=
  absurd heven (by decide)
private theorem exists_9120 (_ : Even 9120) : ∃ p, OMA.S_oeis_a393460.IsWitness 9120 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9120 - 5) = 5119 by decide]
  norm_num
private theorem exists_9121 (heven : Even 9121) : ∃ p, OMA.S_oeis_a393460.IsWitness 9121 p :=
  absurd heven (by decide)
private theorem exists_9122 (_ : Even 9122) : ∃ p, OMA.S_oeis_a393460.IsWitness 9122 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9122 - 7) = 5119 by decide]
  norm_num
private theorem exists_9123 (heven : Even 9123) : ∃ p, OMA.S_oeis_a393460.IsWitness 9123 p :=
  absurd heven (by decide)
private theorem exists_9124 (_ : Even 9124) : ∃ p, OMA.S_oeis_a393460.IsWitness 9124 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9124 - 11) = 3119 by decide]
  norm_num
private theorem exists_9125 (heven : Even 9125) : ∃ p, OMA.S_oeis_a393460.IsWitness 9125 p :=
  absurd heven (by decide)
private theorem exists_9126 (_ : Even 9126) : ∃ p, OMA.S_oeis_a393460.IsWitness 9126 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9126 - 2) = 4219 by decide]
  norm_num
private theorem exists_9127 (heven : Even 9127) : ∃ p, OMA.S_oeis_a393460.IsWitness 9127 p :=
  absurd heven (by decide)
private theorem exists_9128 (_ : Even 9128) : ∃ p, OMA.S_oeis_a393460.IsWitness 9128 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9128 - 13) = 5119 by decide]
  norm_num
private theorem exists_9129 (heven : Even 9129) : ∃ p, OMA.S_oeis_a393460.IsWitness 9129 p :=
  absurd heven (by decide)
private theorem exists_9130 (_ : Even 9130) : ∃ p, OMA.S_oeis_a393460.IsWitness 9130 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9130 - 2) = 8219 by decide]
  norm_num
private theorem exists_9131 (heven : Even 9131) : ∃ p, OMA.S_oeis_a393460.IsWitness 9131 p :=
  absurd heven (by decide)
private theorem exists_9132 (_ : Even 9132) : ∃ p, OMA.S_oeis_a393460.IsWitness 9132 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9132 - 5) = 7219 by decide]
  norm_num
private theorem exists_9133 (heven : Even 9133) : ∃ p, OMA.S_oeis_a393460.IsWitness 9133 p :=
  absurd heven (by decide)
private theorem exists_9134 (_ : Even 9134) : ∃ p, OMA.S_oeis_a393460.IsWitness 9134 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9134 - 3) = 1319 by decide]
  norm_num
private theorem exists_9135 (heven : Even 9135) : ∃ p, OMA.S_oeis_a393460.IsWitness 9135 p :=
  absurd heven (by decide)
private theorem exists_9136 (_ : Even 9136) : ∃ p, OMA.S_oeis_a393460.IsWitness 9136 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9136 - 3) = 3319 by decide]
  norm_num
private theorem exists_9137 (heven : Even 9137) : ∃ p, OMA.S_oeis_a393460.IsWitness 9137 p :=
  absurd heven (by decide)
private theorem exists_9138 (_ : Even 9138) : ∃ p, OMA.S_oeis_a393460.IsWitness 9138 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9138 - 5) = 3319 by decide]
  norm_num
private theorem exists_9139 (heven : Even 9139) : ∃ p, OMA.S_oeis_a393460.IsWitness 9139 p :=
  absurd heven (by decide)
private theorem exists_9140 (_ : Even 9140) : ∃ p, OMA.S_oeis_a393460.IsWitness 9140 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9140 - 7) = 3319 by decide]
  norm_num
private theorem exists_9141 (heven : Even 9141) : ∃ p, OMA.S_oeis_a393460.IsWitness 9141 p :=
  absurd heven (by decide)
private theorem exists_9142 (_ : Even 9142) : ∃ p, OMA.S_oeis_a393460.IsWitness 9142 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9142 - 3) = 9319 by decide]
  norm_num
private theorem exists_9143 (heven : Even 9143) : ∃ p, OMA.S_oeis_a393460.IsWitness 9143 p :=
  absurd heven (by decide)
private theorem exists_9144 (_ : Even 9144) : ∃ p, OMA.S_oeis_a393460.IsWitness 9144 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9144 - 5) = 9319 by decide]
  norm_num
private theorem exists_9145 (heven : Even 9145) : ∃ p, OMA.S_oeis_a393460.IsWitness 9145 p :=
  absurd heven (by decide)
private theorem exists_9146 (_ : Even 9146) : ∃ p, OMA.S_oeis_a393460.IsWitness 9146 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9146 - 7) = 9319 by decide]
  norm_num
private theorem exists_9147 (heven : Even 9147) : ∃ p, OMA.S_oeis_a393460.IsWitness 9147 p :=
  absurd heven (by decide)
private theorem exists_9148 (_ : Even 9148) : ∃ p, OMA.S_oeis_a393460.IsWitness 9148 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9148 - 3) = 5419 by decide]
  norm_num
private theorem exists_9149 (heven : Even 9149) : ∃ p, OMA.S_oeis_a393460.IsWitness 9149 p :=
  absurd heven (by decide)
private theorem exists_9150 (_ : Even 9150) : ∃ p, OMA.S_oeis_a393460.IsWitness 9150 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9150 - 2) = 8419 by decide]
  norm_num
private theorem exists_9151 (heven : Even 9151) : ∃ p, OMA.S_oeis_a393460.IsWitness 9151 p :=
  absurd heven (by decide)
private theorem exists_9152 (_ : Even 9152) : ∃ p, OMA.S_oeis_a393460.IsWitness 9152 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9152 - 3) = 9419 by decide]
  norm_num
private theorem exists_9153 (heven : Even 9153) : ∃ p, OMA.S_oeis_a393460.IsWitness 9153 p :=
  absurd heven (by decide)
private theorem exists_9154 (_ : Even 9154) : ∃ p, OMA.S_oeis_a393460.IsWitness 9154 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9154 - 5) = 9419 by decide]
  norm_num
private theorem exists_9155 (heven : Even 9155) : ∃ p, OMA.S_oeis_a393460.IsWitness 9155 p :=
  absurd heven (by decide)
private theorem exists_9156 (_ : Even 9156) : ∃ p, OMA.S_oeis_a393460.IsWitness 9156 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9156 - 2) = 4519 by decide]
  norm_num
private theorem exists_9157 (heven : Even 9157) : ∃ p, OMA.S_oeis_a393460.IsWitness 9157 p :=
  absurd heven (by decide)
private theorem exists_9158 (_ : Even 9158) : ∃ p, OMA.S_oeis_a393460.IsWitness 9158 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9158 - 3) = 5519 by decide]
  norm_num
private theorem exists_9159 (heven : Even 9159) : ∃ p, OMA.S_oeis_a393460.IsWitness 9159 p :=
  absurd heven (by decide)
private theorem exists_9160 (_ : Even 9160) : ∃ p, OMA.S_oeis_a393460.IsWitness 9160 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9160 - 5) = 5519 by decide]
  norm_num
private theorem exists_9161 (heven : Even 9161) : ∃ p, OMA.S_oeis_a393460.IsWitness 9161 p :=
  absurd heven (by decide)
private theorem exists_9162 (_ : Even 9162) : ∃ p, OMA.S_oeis_a393460.IsWitness 9162 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9162 - 7) = 5519 by decide]
  norm_num
private theorem exists_9163 (heven : Even 9163) : ∃ p, OMA.S_oeis_a393460.IsWitness 9163 p :=
  absurd heven (by decide)
private theorem exists_9164 (_ : Even 9164) : ∃ p, OMA.S_oeis_a393460.IsWitness 9164 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9164 - 3) = 1619 by decide]
  norm_num
private theorem exists_9165 (heven : Even 9165) : ∃ p, OMA.S_oeis_a393460.IsWitness 9165 p :=
  absurd heven (by decide)
private theorem exists_9166 (_ : Even 9166) : ∃ p, OMA.S_oeis_a393460.IsWitness 9166 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9166 - 5) = 1619 by decide]
  norm_num
private theorem exists_9167 (heven : Even 9167) : ∃ p, OMA.S_oeis_a393460.IsWitness 9167 p :=
  absurd heven (by decide)
private theorem exists_9168 (_ : Even 9168) : ∃ p, OMA.S_oeis_a393460.IsWitness 9168 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9168 - 2) = 6619 by decide]
  norm_num
private theorem exists_9169 (heven : Even 9169) : ∃ p, OMA.S_oeis_a393460.IsWitness 9169 p :=
  absurd heven (by decide)
private theorem exists_9170 (_ : Even 9170) : ∃ p, OMA.S_oeis_a393460.IsWitness 9170 p := by
  refine ⟨31, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9170 - 31) = 9319 by decide]
  norm_num
private theorem exists_9171 (heven : Even 9171) : ∃ p, OMA.S_oeis_a393460.IsWitness 9171 p :=
  absurd heven (by decide)
private theorem exists_9172 (_ : Even 9172) : ∃ p, OMA.S_oeis_a393460.IsWitness 9172 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9172 - 3) = 9619 by decide]
  norm_num
private theorem exists_9173 (heven : Even 9173) : ∃ p, OMA.S_oeis_a393460.IsWitness 9173 p :=
  absurd heven (by decide)
private theorem exists_9174 (_ : Even 9174) : ∃ p, OMA.S_oeis_a393460.IsWitness 9174 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9174 - 2) = 2719 by decide]
  norm_num
private theorem exists_9175 (heven : Even 9175) : ∃ p, OMA.S_oeis_a393460.IsWitness 9175 p :=
  absurd heven (by decide)
private theorem exists_9176 (_ : Even 9176) : ∃ p, OMA.S_oeis_a393460.IsWitness 9176 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9176 - 3) = 3719 by decide]
  norm_num
private theorem exists_9177 (heven : Even 9177) : ∃ p, OMA.S_oeis_a393460.IsWitness 9177 p :=
  absurd heven (by decide)
private theorem exists_9178 (_ : Even 9178) : ∃ p, OMA.S_oeis_a393460.IsWitness 9178 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9178 - 2) = 6719 by decide]
  norm_num
private theorem exists_9179 (heven : Even 9179) : ∃ p, OMA.S_oeis_a393460.IsWitness 9179 p :=
  absurd heven (by decide)
private theorem exists_9180 (_ : Even 9180) : ∃ p, OMA.S_oeis_a393460.IsWitness 9180 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9180 - 2) = 8719 by decide]
  norm_num
private theorem exists_9181 (heven : Even 9181) : ∃ p, OMA.S_oeis_a393460.IsWitness 9181 p :=
  absurd heven (by decide)
private theorem exists_9182 (_ : Even 9182) : ∃ p, OMA.S_oeis_a393460.IsWitness 9182 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9182 - 3) = 9719 by decide]
  norm_num
private theorem exists_9183 (heven : Even 9183) : ∃ p, OMA.S_oeis_a393460.IsWitness 9183 p :=
  absurd heven (by decide)
private theorem exists_9184 (_ : Even 9184) : ∃ p, OMA.S_oeis_a393460.IsWitness 9184 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9184 - 2) = 2819 by decide]
  norm_num
private theorem exists_9185 (heven : Even 9185) : ∃ p, OMA.S_oeis_a393460.IsWitness 9185 p :=
  absurd heven (by decide)
private theorem exists_9186 (_ : Even 9186) : ∃ p, OMA.S_oeis_a393460.IsWitness 9186 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9186 - 7) = 9719 by decide]
  norm_num
private theorem exists_9187 (heven : Even 9187) : ∃ p, OMA.S_oeis_a393460.IsWitness 9187 p :=
  absurd heven (by decide)
private theorem exists_9188 (_ : Even 9188) : ∃ p, OMA.S_oeis_a393460.IsWitness 9188 p := by
  refine ⟨19, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9188 - 19) = 9619 by decide]
  norm_num
private theorem exists_9189 (heven : Even 9189) : ∃ p, OMA.S_oeis_a393460.IsWitness 9189 p :=
  absurd heven (by decide)
private theorem exists_9190 (_ : Even 9190) : ∃ p, OMA.S_oeis_a393460.IsWitness 9190 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9190 - 2) = 8819 by decide]
  norm_num
private theorem exists_9191 (heven : Even 9191) : ∃ p, OMA.S_oeis_a393460.IsWitness 9191 p :=
  absurd heven (by decide)
private theorem exists_9192 (_ : Even 9192) : ∃ p, OMA.S_oeis_a393460.IsWitness 9192 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9192 - 13) = 9719 by decide]
  norm_num
private theorem exists_9193 (heven : Even 9193) : ∃ p, OMA.S_oeis_a393460.IsWitness 9193 p :=
  absurd heven (by decide)
private theorem exists_9194 (_ : Even 9194) : ∃ p, OMA.S_oeis_a393460.IsWitness 9194 p := by
  refine ⟨61, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9194 - 61) = 3319 by decide]
  norm_num
private theorem exists_9195 (heven : Even 9195) : ∃ p, OMA.S_oeis_a393460.IsWitness 9195 p :=
  absurd heven (by decide)
private theorem exists_9196 (_ : Even 9196) : ∃ p, OMA.S_oeis_a393460.IsWitness 9196 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9196 - 2) = 4919 by decide]
  norm_num
private theorem exists_9197 (heven : Even 9197) : ∃ p, OMA.S_oeis_a393460.IsWitness 9197 p :=
  absurd heven (by decide)
private theorem exists_9198 (_ : Even 9198) : ∃ p, OMA.S_oeis_a393460.IsWitness 9198 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9198 - 5) = 3919 by decide]
  norm_num
private theorem exists_9199 (heven : Even 9199) : ∃ p, OMA.S_oeis_a393460.IsWitness 9199 p :=
  absurd heven (by decide)
private theorem exists_9200 (_ : Even 9200) : ∃ p, OMA.S_oeis_a393460.IsWitness 9200 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9200 - 3) = 7919 by decide]
  norm_num
private theorem exists_9201 (heven : Even 9201) : ∃ p, OMA.S_oeis_a393460.IsWitness 9201 p :=
  absurd heven (by decide)
private theorem exists_9202 (_ : Even 9202) : ∃ p, OMA.S_oeis_a393460.IsWitness 9202 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9202 - 5) = 7919 by decide]
  norm_num
private theorem exists_9203 (heven : Even 9203) : ∃ p, OMA.S_oeis_a393460.IsWitness 9203 p :=
  absurd heven (by decide)
private theorem exists_9204 (_ : Even 9204) : ∃ p, OMA.S_oeis_a393460.IsWitness 9204 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9204 - 2) = 2029 by decide]
  norm_num
private theorem exists_9205 (heven : Even 9205) : ∃ p, OMA.S_oeis_a393460.IsWitness 9205 p :=
  absurd heven (by decide)
private theorem exists_9206 (_ : Even 9206) : ∃ p, OMA.S_oeis_a393460.IsWitness 9206 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9206 - 13) = 3919 by decide]
  norm_num
private theorem exists_9207 (heven : Even 9207) : ∃ p, OMA.S_oeis_a393460.IsWitness 9207 p :=
  absurd heven (by decide)
private theorem exists_9208 (_ : Even 9208) : ∃ p, OMA.S_oeis_a393460.IsWitness 9208 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9208 - 2) = 6029 by decide]
  norm_num
private theorem exists_9209 (heven : Even 9209) : ∃ p, OMA.S_oeis_a393460.IsWitness 9209 p :=
  absurd heven (by decide)
private theorem exists_9210 (_ : Even 9210) : ∃ p, OMA.S_oeis_a393460.IsWitness 9210 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9210 - 13) = 7919 by decide]
  norm_num
private theorem exists_9211 (heven : Even 9211) : ∃ p, OMA.S_oeis_a393460.IsWitness 9211 p :=
  absurd heven (by decide)
private theorem exists_9212 (_ : Even 9212) : ∃ p, OMA.S_oeis_a393460.IsWitness 9212 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9212 - 3) = 9029 by decide]
  norm_num
private theorem exists_9213 (heven : Even 9213) : ∃ p, OMA.S_oeis_a393460.IsWitness 9213 p :=
  absurd heven (by decide)
private theorem exists_9214 (_ : Even 9214) : ∃ p, OMA.S_oeis_a393460.IsWitness 9214 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9214 - 2) = 2129 by decide]
  norm_num
private theorem exists_9215 (heven : Even 9215) : ∃ p, OMA.S_oeis_a393460.IsWitness 9215 p :=
  absurd heven (by decide)
private theorem exists_9216 (_ : Even 9216) : ∃ p, OMA.S_oeis_a393460.IsWitness 9216 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9216 - 2) = 4129 by decide]
  norm_num
private theorem exists_9217 (heven : Even 9217) : ∃ p, OMA.S_oeis_a393460.IsWitness 9217 p :=
  absurd heven (by decide)
private theorem exists_9218 (_ : Even 9218) : ∃ p, OMA.S_oeis_a393460.IsWitness 9218 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9218 - 7) = 1129 by decide]
  norm_num
private theorem exists_9219 (heven : Even 9219) : ∃ p, OMA.S_oeis_a393460.IsWitness 9219 p :=
  absurd heven (by decide)
private theorem exists_9220 (_ : Even 9220) : ∃ p, OMA.S_oeis_a393460.IsWitness 9220 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9220 - 3) = 7129 by decide]
  norm_num
private theorem exists_9221 (heven : Even 9221) : ∃ p, OMA.S_oeis_a393460.IsWitness 9221 p :=
  absurd heven (by decide)
private theorem exists_9222 (_ : Even 9222) : ∃ p, OMA.S_oeis_a393460.IsWitness 9222 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9222 - 5) = 7129 by decide]
  norm_num
private theorem exists_9223 (heven : Even 9223) : ∃ p, OMA.S_oeis_a393460.IsWitness 9223 p :=
  absurd heven (by decide)
private theorem exists_9224 (_ : Even 9224) : ∃ p, OMA.S_oeis_a393460.IsWitness 9224 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9224 - 3) = 1229 by decide]
  norm_num
private theorem exists_9225 (heven : Even 9225) : ∃ p, OMA.S_oeis_a393460.IsWitness 9225 p :=
  absurd heven (by decide)
private theorem exists_9226 (_ : Even 9226) : ∃ p, OMA.S_oeis_a393460.IsWitness 9226 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9226 - 2) = 4229 by decide]
  norm_num
private theorem exists_9227 (heven : Even 9227) : ∃ p, OMA.S_oeis_a393460.IsWitness 9227 p :=
  absurd heven (by decide)
private theorem exists_9228 (_ : Even 9228) : ∃ p, OMA.S_oeis_a393460.IsWitness 9228 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9228 - 2) = 6229 by decide]
  norm_num
private theorem exists_9229 (heven : Even 9229) : ∃ p, OMA.S_oeis_a393460.IsWitness 9229 p :=
  absurd heven (by decide)
private theorem exists_9230 (_ : Even 9230) : ∃ p, OMA.S_oeis_a393460.IsWitness 9230 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9230 - 3) = 7229 by decide]
  norm_num
private theorem exists_9231 (heven : Even 9231) : ∃ p, OMA.S_oeis_a393460.IsWitness 9231 p :=
  absurd heven (by decide)
private theorem exists_9232 (_ : Even 9232) : ∃ p, OMA.S_oeis_a393460.IsWitness 9232 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9232 - 5) = 7229 by decide]
  norm_num
private theorem exists_9233 (heven : Even 9233) : ∃ p, OMA.S_oeis_a393460.IsWitness 9233 p :=
  absurd heven (by decide)
private theorem exists_9234 (_ : Even 9234) : ∃ p, OMA.S_oeis_a393460.IsWitness 9234 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9234 - 7) = 7229 by decide]
  norm_num
private theorem exists_9235 (heven : Even 9235) : ∃ p, OMA.S_oeis_a393460.IsWitness 9235 p :=
  absurd heven (by decide)
private theorem exists_9236 (_ : Even 9236) : ∃ p, OMA.S_oeis_a393460.IsWitness 9236 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9236 - 3) = 3329 by decide]
  norm_num
private theorem exists_9237 (heven : Even 9237) : ∃ p, OMA.S_oeis_a393460.IsWitness 9237 p :=
  absurd heven (by decide)
private theorem exists_9238 (_ : Even 9238) : ∃ p, OMA.S_oeis_a393460.IsWitness 9238 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9238 - 2) = 6329 by decide]
  norm_num
private theorem exists_9239 (heven : Even 9239) : ∃ p, OMA.S_oeis_a393460.IsWitness 9239 p :=
  absurd heven (by decide)
private theorem exists_9240 (_ : Even 9240) : ∃ p, OMA.S_oeis_a393460.IsWitness 9240 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9240 - 2) = 8329 by decide]
  norm_num
private theorem exists_9241 (heven : Even 9241) : ∃ p, OMA.S_oeis_a393460.IsWitness 9241 p :=
  absurd heven (by decide)
private theorem exists_9242 (_ : Even 9242) : ∃ p, OMA.S_oeis_a393460.IsWitness 9242 p := by
  refine ⟨19, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9242 - 19) = 3229 by decide]
  norm_num
private theorem exists_9243 (heven : Even 9243) : ∃ p, OMA.S_oeis_a393460.IsWitness 9243 p :=
  absurd heven (by decide)
private theorem exists_9244 (_ : Even 9244) : ∃ p, OMA.S_oeis_a393460.IsWitness 9244 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9244 - 3) = 1429 by decide]
  norm_num
private theorem exists_9245 (heven : Even 9245) : ∃ p, OMA.S_oeis_a393460.IsWitness 9245 p :=
  absurd heven (by decide)
private theorem exists_9246 (_ : Even 9246) : ∃ p, OMA.S_oeis_a393460.IsWitness 9246 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9246 - 5) = 1429 by decide]
  norm_num
private theorem exists_9247 (heven : Even 9247) : ∃ p, OMA.S_oeis_a393460.IsWitness 9247 p :=
  absurd heven (by decide)
private theorem exists_9248 (_ : Even 9248) : ∃ p, OMA.S_oeis_a393460.IsWitness 9248 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9248 - 7) = 1429 by decide]
  norm_num
private theorem exists_9249 (heven : Even 9249) : ∃ p, OMA.S_oeis_a393460.IsWitness 9249 p :=
  absurd heven (by decide)
private theorem exists_9250 (_ : Even 9250) : ∃ p, OMA.S_oeis_a393460.IsWitness 9250 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9250 - 2) = 8429 by decide]
  norm_num
private theorem exists_9251 (heven : Even 9251) : ∃ p, OMA.S_oeis_a393460.IsWitness 9251 p :=
  absurd heven (by decide)
private theorem exists_9252 (_ : Even 9252) : ∃ p, OMA.S_oeis_a393460.IsWitness 9252 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9252 - 11) = 1429 by decide]
  norm_num
private theorem exists_9253 (heven : Even 9253) : ∃ p, OMA.S_oeis_a393460.IsWitness 9253 p :=
  absurd heven (by decide)
private theorem exists_9254 (_ : Even 9254) : ∃ p, OMA.S_oeis_a393460.IsWitness 9254 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9254 - 13) = 1429 by decide]
  norm_num
private theorem exists_9255 (heven : Even 9255) : ∃ p, OMA.S_oeis_a393460.IsWitness 9255 p :=
  absurd heven (by decide)
private theorem exists_9256 (_ : Even 9256) : ∃ p, OMA.S_oeis_a393460.IsWitness 9256 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9256 - 3) = 3529 by decide]
  norm_num
private theorem exists_9257 (heven : Even 9257) : ∃ p, OMA.S_oeis_a393460.IsWitness 9257 p :=
  absurd heven (by decide)
private theorem exists_9258 (_ : Even 9258) : ∃ p, OMA.S_oeis_a393460.IsWitness 9258 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9258 - 2) = 6529 by decide]
  norm_num
private theorem exists_9259 (heven : Even 9259) : ∃ p, OMA.S_oeis_a393460.IsWitness 9259 p :=
  absurd heven (by decide)
private theorem exists_9260 (_ : Even 9260) : ∃ p, OMA.S_oeis_a393460.IsWitness 9260 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9260 - 3) = 7529 by decide]
  norm_num
private theorem exists_9261 (heven : Even 9261) : ∃ p, OMA.S_oeis_a393460.IsWitness 9261 p :=
  absurd heven (by decide)
private theorem exists_9262 (_ : Even 9262) : ∃ p, OMA.S_oeis_a393460.IsWitness 9262 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9262 - 5) = 7529 by decide]
  norm_num
private theorem exists_9263 (heven : Even 9263) : ∃ p, OMA.S_oeis_a393460.IsWitness 9263 p :=
  absurd heven (by decide)
private theorem exists_9264 (_ : Even 9264) : ∃ p, OMA.S_oeis_a393460.IsWitness 9264 p := by
  refine ⟨7, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9264 - 7) = 7529 by decide]
  norm_num
private theorem exists_9265 (heven : Even 9265) : ∃ p, OMA.S_oeis_a393460.IsWitness 9265 p :=
  absurd heven (by decide)
private theorem exists_9266 (_ : Even 9266) : ∃ p, OMA.S_oeis_a393460.IsWitness 9266 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9266 - 13) = 3529 by decide]
  norm_num
private theorem exists_9267 (heven : Even 9267) : ∃ p, OMA.S_oeis_a393460.IsWitness 9267 p :=
  absurd heven (by decide)
private theorem exists_9268 (_ : Even 9268) : ∃ p, OMA.S_oeis_a393460.IsWitness 9268 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9268 - 11) = 7529 by decide]
  norm_num
private theorem exists_9269 (heven : Even 9269) : ∃ p, OMA.S_oeis_a393460.IsWitness 9269 p :=
  absurd heven (by decide)
private theorem exists_9270 (_ : Even 9270) : ∃ p, OMA.S_oeis_a393460.IsWitness 9270 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9270 - 2) = 8629 by decide]
  norm_num
private theorem exists_9271 (heven : Even 9271) : ∃ p, OMA.S_oeis_a393460.IsWitness 9271 p :=
  absurd heven (by decide)
private theorem exists_9272 (_ : Even 9272) : ∃ p, OMA.S_oeis_a393460.IsWitness 9272 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9272 - 3) = 9629 by decide]
  norm_num
private theorem exists_9273 (heven : Even 9273) : ∃ p, OMA.S_oeis_a393460.IsWitness 9273 p :=
  absurd heven (by decide)
private theorem exists_9274 (_ : Even 9274) : ∃ p, OMA.S_oeis_a393460.IsWitness 9274 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9274 - 2) = 2729 by decide]
  norm_num
private theorem exists_9275 (heven : Even 9275) : ∃ p, OMA.S_oeis_a393460.IsWitness 9275 p :=
  absurd heven (by decide)
private theorem exists_9276 (_ : Even 9276) : ∃ p, OMA.S_oeis_a393460.IsWitness 9276 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9276 - 2) = 4729 by decide]
  norm_num
private theorem exists_9277 (heven : Even 9277) : ∃ p, OMA.S_oeis_a393460.IsWitness 9277 p :=
  absurd heven (by decide)
private theorem exists_9278 (_ : Even 9278) : ∃ p, OMA.S_oeis_a393460.IsWitness 9278 p := by
  refine ⟨37, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9278 - 37) = 1429 by decide]
  norm_num
private theorem exists_9279 (heven : Even 9279) : ∃ p, OMA.S_oeis_a393460.IsWitness 9279 p :=
  absurd heven (by decide)
private theorem exists_9280 (_ : Even 9280) : ∃ p, OMA.S_oeis_a393460.IsWitness 9280 p := by
  refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9280 - 11) = 9629 by decide]
  norm_num
private theorem exists_9281 (heven : Even 9281) : ∃ p, OMA.S_oeis_a393460.IsWitness 9281 p :=
  absurd heven (by decide)
private theorem exists_9282 (_ : Even 9282) : ∃ p, OMA.S_oeis_a393460.IsWitness 9282 p := by
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9282 - 13) = 9629 by decide]
  norm_num
private theorem exists_9283 (heven : Even 9283) : ∃ p, OMA.S_oeis_a393460.IsWitness 9283 p :=
  absurd heven (by decide)
private theorem exists_9284 (_ : Even 9284) : ∃ p, OMA.S_oeis_a393460.IsWitness 9284 p := by
  refine ⟨31, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9284 - 31) = 3529 by decide]
  norm_num
private theorem exists_9285 (heven : Even 9285) : ∃ p, OMA.S_oeis_a393460.IsWitness 9285 p :=
  absurd heven (by decide)
private theorem exists_9286 (_ : Even 9286) : ∃ p, OMA.S_oeis_a393460.IsWitness 9286 p := by
  refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9286 - 17) = 9629 by decide]
  norm_num
private theorem exists_9287 (heven : Even 9287) : ∃ p, OMA.S_oeis_a393460.IsWitness 9287 p :=
  absurd heven (by decide)
private theorem exists_9288 (_ : Even 9288) : ∃ p, OMA.S_oeis_a393460.IsWitness 9288 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9288 - 2) = 6829 by decide]
  norm_num
private theorem exists_9289 (heven : Even 9289) : ∃ p, OMA.S_oeis_a393460.IsWitness 9289 p :=
  absurd heven (by decide)
private theorem exists_9290 (_ : Even 9290) : ∃ p, OMA.S_oeis_a393460.IsWitness 9290 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9290 - 3) = 7829 by decide]
  norm_num
private theorem exists_9291 (heven : Even 9291) : ∃ p, OMA.S_oeis_a393460.IsWitness 9291 p :=
  absurd heven (by decide)
private theorem exists_9292 (_ : Even 9292) : ∃ p, OMA.S_oeis_a393460.IsWitness 9292 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9292 - 3) = 9829 by decide]
  norm_num
private theorem exists_9293 (heven : Even 9293) : ∃ p, OMA.S_oeis_a393460.IsWitness 9293 p :=
  absurd heven (by decide)
private theorem exists_9294 (_ : Even 9294) : ∃ p, OMA.S_oeis_a393460.IsWitness 9294 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9294 - 5) = 9829 by decide]
  norm_num
private theorem exists_9295 (heven : Even 9295) : ∃ p, OMA.S_oeis_a393460.IsWitness 9295 p :=
  absurd heven (by decide)
private theorem exists_9296 (_ : Even 9296) : ∃ p, OMA.S_oeis_a393460.IsWitness 9296 p := by
  refine ⟨3, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9296 - 3) = 3929 by decide]
  norm_num
private theorem exists_9297 (heven : Even 9297) : ∃ p, OMA.S_oeis_a393460.IsWitness 9297 p :=
  absurd heven (by decide)
private theorem exists_9298 (_ : Even 9298) : ∃ p, OMA.S_oeis_a393460.IsWitness 9298 p := by
  refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9298 - 5) = 3929 by decide]
  norm_num
private theorem exists_9299 (heven : Even 9299) : ∃ p, OMA.S_oeis_a393460.IsWitness 9299 p :=
  absurd heven (by decide)
private theorem exists_9300 (_ : Even 9300) : ∃ p, OMA.S_oeis_a393460.IsWitness 9300 p := by
  refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a393460.reverseDigits (9300 - 2) = 8929 by decide]
  norm_num
private theorem exists_block_9001_9020 (n : ℕ) (hlo : 9001 ≤ n) (hhi : n ≤ 9020) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9001 heven
  · exact exists_9002 heven
  · exact exists_9003 heven
  · exact exists_9004 heven
  · exact exists_9005 heven
  · exact exists_9006 heven
  · exact exists_9007 heven
  · exact exists_9008 heven
  · exact exists_9009 heven
  · exact exists_9010 heven
  · exact exists_9011 heven
  · exact exists_9012 heven
  · exact exists_9013 heven
  · exact exists_9014 heven
  · exact exists_9015 heven
  · exact exists_9016 heven
  · exact exists_9017 heven
  · exact exists_9018 heven
  · exact exists_9019 heven
  · exact exists_9020 heven
private theorem exists_block_9021_9040 (n : ℕ) (hlo : 9021 ≤ n) (hhi : n ≤ 9040) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9021 heven
  · exact exists_9022 heven
  · exact exists_9023 heven
  · exact exists_9024 heven
  · exact exists_9025 heven
  · exact exists_9026 heven
  · exact exists_9027 heven
  · exact exists_9028 heven
  · exact exists_9029 heven
  · exact exists_9030 heven
  · exact exists_9031 heven
  · exact exists_9032 heven
  · exact exists_9033 heven
  · exact exists_9034 heven
  · exact exists_9035 heven
  · exact exists_9036 heven
  · exact exists_9037 heven
  · exact exists_9038 heven
  · exact exists_9039 heven
  · exact exists_9040 heven
private theorem exists_block_9041_9060 (n : ℕ) (hlo : 9041 ≤ n) (hhi : n ≤ 9060) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9041 heven
  · exact exists_9042 heven
  · exact exists_9043 heven
  · exact exists_9044 heven
  · exact exists_9045 heven
  · exact exists_9046 heven
  · exact exists_9047 heven
  · exact exists_9048 heven
  · exact exists_9049 heven
  · exact exists_9050 heven
  · exact exists_9051 heven
  · exact exists_9052 heven
  · exact exists_9053 heven
  · exact exists_9054 heven
  · exact exists_9055 heven
  · exact exists_9056 heven
  · exact exists_9057 heven
  · exact exists_9058 heven
  · exact exists_9059 heven
  · exact exists_9060 heven
private theorem exists_block_9061_9080 (n : ℕ) (hlo : 9061 ≤ n) (hhi : n ≤ 9080) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9061 heven
  · exact exists_9062 heven
  · exact exists_9063 heven
  · exact exists_9064 heven
  · exact exists_9065 heven
  · exact exists_9066 heven
  · exact exists_9067 heven
  · exact exists_9068 heven
  · exact exists_9069 heven
  · exact exists_9070 heven
  · exact exists_9071 heven
  · exact exists_9072 heven
  · exact exists_9073 heven
  · exact exists_9074 heven
  · exact exists_9075 heven
  · exact exists_9076 heven
  · exact exists_9077 heven
  · exact exists_9078 heven
  · exact exists_9079 heven
  · exact exists_9080 heven
private theorem exists_block_9081_9100 (n : ℕ) (hlo : 9081 ≤ n) (hhi : n ≤ 9100) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9081 heven
  · exact exists_9082 heven
  · exact exists_9083 heven
  · exact exists_9084 heven
  · exact exists_9085 heven
  · exact exists_9086 heven
  · exact exists_9087 heven
  · exact exists_9088 heven
  · exact exists_9089 heven
  · exact exists_9090 heven
  · exact exists_9091 heven
  · exact exists_9092 heven
  · exact exists_9093 heven
  · exact exists_9094 heven
  · exact exists_9095 heven
  · exact exists_9096 heven
  · exact exists_9097 heven
  · exact exists_9098 heven
  · exact exists_9099 heven
  · exact exists_9100 heven
private theorem exists_block_9101_9120 (n : ℕ) (hlo : 9101 ≤ n) (hhi : n ≤ 9120) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9101 heven
  · exact exists_9102 heven
  · exact exists_9103 heven
  · exact exists_9104 heven
  · exact exists_9105 heven
  · exact exists_9106 heven
  · exact exists_9107 heven
  · exact exists_9108 heven
  · exact exists_9109 heven
  · exact exists_9110 heven
  · exact exists_9111 heven
  · exact exists_9112 heven
  · exact exists_9113 heven
  · exact exists_9114 heven
  · exact exists_9115 heven
  · exact exists_9116 heven
  · exact exists_9117 heven
  · exact exists_9118 heven
  · exact exists_9119 heven
  · exact exists_9120 heven
private theorem exists_block_9121_9140 (n : ℕ) (hlo : 9121 ≤ n) (hhi : n ≤ 9140) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9121 heven
  · exact exists_9122 heven
  · exact exists_9123 heven
  · exact exists_9124 heven
  · exact exists_9125 heven
  · exact exists_9126 heven
  · exact exists_9127 heven
  · exact exists_9128 heven
  · exact exists_9129 heven
  · exact exists_9130 heven
  · exact exists_9131 heven
  · exact exists_9132 heven
  · exact exists_9133 heven
  · exact exists_9134 heven
  · exact exists_9135 heven
  · exact exists_9136 heven
  · exact exists_9137 heven
  · exact exists_9138 heven
  · exact exists_9139 heven
  · exact exists_9140 heven
private theorem exists_block_9141_9160 (n : ℕ) (hlo : 9141 ≤ n) (hhi : n ≤ 9160) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9141 heven
  · exact exists_9142 heven
  · exact exists_9143 heven
  · exact exists_9144 heven
  · exact exists_9145 heven
  · exact exists_9146 heven
  · exact exists_9147 heven
  · exact exists_9148 heven
  · exact exists_9149 heven
  · exact exists_9150 heven
  · exact exists_9151 heven
  · exact exists_9152 heven
  · exact exists_9153 heven
  · exact exists_9154 heven
  · exact exists_9155 heven
  · exact exists_9156 heven
  · exact exists_9157 heven
  · exact exists_9158 heven
  · exact exists_9159 heven
  · exact exists_9160 heven
private theorem exists_block_9161_9180 (n : ℕ) (hlo : 9161 ≤ n) (hhi : n ≤ 9180) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9161 heven
  · exact exists_9162 heven
  · exact exists_9163 heven
  · exact exists_9164 heven
  · exact exists_9165 heven
  · exact exists_9166 heven
  · exact exists_9167 heven
  · exact exists_9168 heven
  · exact exists_9169 heven
  · exact exists_9170 heven
  · exact exists_9171 heven
  · exact exists_9172 heven
  · exact exists_9173 heven
  · exact exists_9174 heven
  · exact exists_9175 heven
  · exact exists_9176 heven
  · exact exists_9177 heven
  · exact exists_9178 heven
  · exact exists_9179 heven
  · exact exists_9180 heven
private theorem exists_block_9181_9200 (n : ℕ) (hlo : 9181 ≤ n) (hhi : n ≤ 9200) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9181 heven
  · exact exists_9182 heven
  · exact exists_9183 heven
  · exact exists_9184 heven
  · exact exists_9185 heven
  · exact exists_9186 heven
  · exact exists_9187 heven
  · exact exists_9188 heven
  · exact exists_9189 heven
  · exact exists_9190 heven
  · exact exists_9191 heven
  · exact exists_9192 heven
  · exact exists_9193 heven
  · exact exists_9194 heven
  · exact exists_9195 heven
  · exact exists_9196 heven
  · exact exists_9197 heven
  · exact exists_9198 heven
  · exact exists_9199 heven
  · exact exists_9200 heven
private theorem exists_block_9201_9220 (n : ℕ) (hlo : 9201 ≤ n) (hhi : n ≤ 9220) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9201 heven
  · exact exists_9202 heven
  · exact exists_9203 heven
  · exact exists_9204 heven
  · exact exists_9205 heven
  · exact exists_9206 heven
  · exact exists_9207 heven
  · exact exists_9208 heven
  · exact exists_9209 heven
  · exact exists_9210 heven
  · exact exists_9211 heven
  · exact exists_9212 heven
  · exact exists_9213 heven
  · exact exists_9214 heven
  · exact exists_9215 heven
  · exact exists_9216 heven
  · exact exists_9217 heven
  · exact exists_9218 heven
  · exact exists_9219 heven
  · exact exists_9220 heven
private theorem exists_block_9221_9240 (n : ℕ) (hlo : 9221 ≤ n) (hhi : n ≤ 9240) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9221 heven
  · exact exists_9222 heven
  · exact exists_9223 heven
  · exact exists_9224 heven
  · exact exists_9225 heven
  · exact exists_9226 heven
  · exact exists_9227 heven
  · exact exists_9228 heven
  · exact exists_9229 heven
  · exact exists_9230 heven
  · exact exists_9231 heven
  · exact exists_9232 heven
  · exact exists_9233 heven
  · exact exists_9234 heven
  · exact exists_9235 heven
  · exact exists_9236 heven
  · exact exists_9237 heven
  · exact exists_9238 heven
  · exact exists_9239 heven
  · exact exists_9240 heven
private theorem exists_block_9241_9260 (n : ℕ) (hlo : 9241 ≤ n) (hhi : n ≤ 9260) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9241 heven
  · exact exists_9242 heven
  · exact exists_9243 heven
  · exact exists_9244 heven
  · exact exists_9245 heven
  · exact exists_9246 heven
  · exact exists_9247 heven
  · exact exists_9248 heven
  · exact exists_9249 heven
  · exact exists_9250 heven
  · exact exists_9251 heven
  · exact exists_9252 heven
  · exact exists_9253 heven
  · exact exists_9254 heven
  · exact exists_9255 heven
  · exact exists_9256 heven
  · exact exists_9257 heven
  · exact exists_9258 heven
  · exact exists_9259 heven
  · exact exists_9260 heven
private theorem exists_block_9261_9280 (n : ℕ) (hlo : 9261 ≤ n) (hhi : n ≤ 9280) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9261 heven
  · exact exists_9262 heven
  · exact exists_9263 heven
  · exact exists_9264 heven
  · exact exists_9265 heven
  · exact exists_9266 heven
  · exact exists_9267 heven
  · exact exists_9268 heven
  · exact exists_9269 heven
  · exact exists_9270 heven
  · exact exists_9271 heven
  · exact exists_9272 heven
  · exact exists_9273 heven
  · exact exists_9274 heven
  · exact exists_9275 heven
  · exact exists_9276 heven
  · exact exists_9277 heven
  · exact exists_9278 heven
  · exact exists_9279 heven
  · exact exists_9280 heven
private theorem exists_block_9281_9300 (n : ℕ) (hlo : 9281 ≤ n) (hhi : n ≤ 9300) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  interval_cases n
  · exact exists_9281 heven
  · exact exists_9282 heven
  · exact exists_9283 heven
  · exact exists_9284 heven
  · exact exists_9285 heven
  · exact exists_9286 heven
  · exact exists_9287 heven
  · exact exists_9288 heven
  · exact exists_9289 heven
  · exact exists_9290 heven
  · exact exists_9291 heven
  · exact exists_9292 heven
  · exact exists_9293 heven
  · exact exists_9294 heven
  · exact exists_9295 heven
  · exact exists_9296 heven
  · exact exists_9297 heven
  · exact exists_9298 heven
  · exact exists_9299 heven
  · exact exists_9300 heven

private theorem exists_of_range (n : ℕ) (hn : 9000 < n) (hN : n ≤ 9300) (heven : Even n) :
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  rcases Nat.lt_or_ge n 9021 with h9021 | h9021
  · exact exists_block_9001_9020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h9021) heven
  rcases Nat.lt_or_ge n 9041 with h9041 | h9041
  · exact exists_block_9021_9040 n h9021 (Nat.lt_succ_iff.mp h9041) heven
  rcases Nat.lt_or_ge n 9061 with h9061 | h9061
  · exact exists_block_9041_9060 n h9041 (Nat.lt_succ_iff.mp h9061) heven
  rcases Nat.lt_or_ge n 9081 with h9081 | h9081
  · exact exists_block_9061_9080 n h9061 (Nat.lt_succ_iff.mp h9081) heven
  rcases Nat.lt_or_ge n 9101 with h9101 | h9101
  · exact exists_block_9081_9100 n h9081 (Nat.lt_succ_iff.mp h9101) heven
  rcases Nat.lt_or_ge n 9121 with h9121 | h9121
  · exact exists_block_9101_9120 n h9101 (Nat.lt_succ_iff.mp h9121) heven
  rcases Nat.lt_or_ge n 9141 with h9141 | h9141
  · exact exists_block_9121_9140 n h9121 (Nat.lt_succ_iff.mp h9141) heven
  rcases Nat.lt_or_ge n 9161 with h9161 | h9161
  · exact exists_block_9141_9160 n h9141 (Nat.lt_succ_iff.mp h9161) heven
  rcases Nat.lt_or_ge n 9181 with h9181 | h9181
  · exact exists_block_9161_9180 n h9161 (Nat.lt_succ_iff.mp h9181) heven
  rcases Nat.lt_or_ge n 9201 with h9201 | h9201
  · exact exists_block_9181_9200 n h9181 (Nat.lt_succ_iff.mp h9201) heven
  rcases Nat.lt_or_ge n 9221 with h9221 | h9221
  · exact exists_block_9201_9220 n h9201 (Nat.lt_succ_iff.mp h9221) heven
  rcases Nat.lt_or_ge n 9241 with h9241 | h9241
  · exact exists_block_9221_9240 n h9221 (Nat.lt_succ_iff.mp h9241) heven
  rcases Nat.lt_or_ge n 9261 with h9261 | h9261
  · exact exists_block_9241_9260 n h9241 (Nat.lt_succ_iff.mp h9261) heven
  rcases Nat.lt_or_ge n 9281 with h9281 | h9281
  · exact exists_block_9261_9280 n h9261 (Nat.lt_succ_iff.mp h9281) heven
  exact exists_block_9281_9300 n h9281 hN heven

def H1 : Prop :=
  ∀ n : ℕ, 9000 < n → n ≤ 9300 → Even n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

def H2 : Prop :=
  ∀ n : ℕ, 9300 < n → Even n → ∃ p, OMA.S_oeis_a393460.IsWitness n p

theorem H1_holds : H1 := by
  intro n hn hN heven
  exact exists_of_range n hn hN heven

theorem main : H1 → H2 → OMA.R_oeis_a393460_R1_H1_R1.H4 := by
  intro h1 h2 n hn heven
  rcases Nat.lt_or_ge 9300 n with h | h
  · exact h2 n h heven
  · exact h1 n hn h heven

end OMA.R_oeis_a393460_R1_H1_R1_H4_R1
