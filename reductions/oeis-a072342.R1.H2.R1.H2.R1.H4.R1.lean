import OMAReductions.R_oeis_a072342_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 9001 ≤ n ≤ 9150 satisfies oeis-a072342.
  The leftover is every n > 9150.
-/

namespace OMA.R_oeis_a072342_R1_H2_R1_H2_R1_H4_R1

private theorem exists_9001 : ∃ k : ℕ, k ≤ 9001 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9001 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9001 = 1009 by decide]
  norm_num
private theorem exists_9002 : ∃ k : ℕ, k ≤ 9002 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9002 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9002 = 2009 by decide]
  norm_num
private theorem exists_9003 : ∃ k : ℕ, k ≤ 9003 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9003 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9003 = 3009 by decide]
  norm_num
private theorem exists_9004 : ∃ k : ℕ, k ≤ 9004 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9004 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9004 = 4009 by decide]
  norm_num
private theorem exists_9005 : ∃ k : ℕ, k ≤ 9005 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9005 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9005 = 5009 by decide]
  norm_num
private theorem exists_9006 : ∃ k : ℕ, k ≤ 9006 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9006 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9006 = 6009 by decide]
  norm_num
private theorem exists_9007 : ∃ k : ℕ, k ≤ 9007 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9007 + 1) := by
  refine ⟨34, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9007 = 7009 by decide]
  norm_num
private theorem exists_9008 : ∃ k : ℕ, k ≤ 9008 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9008 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9008 = 8009 by decide]
  norm_num
private theorem exists_9009 : ∃ k : ℕ, k ≤ 9009 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9009 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9009 = 9009 by decide]
  norm_num
private theorem exists_9010 : ∃ k : ℕ, k ≤ 9010 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9010 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9010 = 109 by decide]
  norm_num
private theorem exists_9011 : ∃ k : ℕ, k ≤ 9011 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9011 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9011 = 1109 by decide]
  norm_num
private theorem exists_9012 : ∃ k : ℕ, k ≤ 9012 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9012 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9012 = 2109 by decide]
  norm_num
private theorem exists_9013 : ∃ k : ℕ, k ≤ 9013 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9013 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9013 = 3109 by decide]
  norm_num
private theorem exists_9014 : ∃ k : ℕ, k ≤ 9014 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9014 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9014 = 4109 by decide]
  norm_num
private theorem exists_9015 : ∃ k : ℕ, k ≤ 9015 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9015 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9015 = 5109 by decide]
  norm_num
private theorem exists_9016 : ∃ k : ℕ, k ≤ 9016 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9016 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9016 = 6109 by decide]
  norm_num
private theorem exists_9017 : ∃ k : ℕ, k ≤ 9017 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9017 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9017 = 7109 by decide]
  norm_num
private theorem exists_9018 : ∃ k : ℕ, k ≤ 9018 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9018 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9018 = 8109 by decide]
  norm_num
private theorem exists_9019 : ∃ k : ℕ, k ≤ 9019 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9019 + 1) := by
  refine ⟨28, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9019 = 9109 by decide]
  norm_num
private theorem exists_9020 : ∃ k : ℕ, k ≤ 9020 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9020 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9020 = 209 by decide]
  norm_num
private theorem exists_9021 : ∃ k : ℕ, k ≤ 9021 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9021 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9021 = 1209 by decide]
  norm_num
private theorem exists_9022 : ∃ k : ℕ, k ≤ 9022 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9022 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9022 = 2209 by decide]
  norm_num
private theorem exists_9023 : ∃ k : ℕ, k ≤ 9023 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9023 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9023 = 3209 by decide]
  norm_num
private theorem exists_9024 : ∃ k : ℕ, k ≤ 9024 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9024 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9024 = 4209 by decide]
  norm_num
private theorem exists_9025 : ∃ k : ℕ, k ≤ 9025 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9025 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9025 = 5209 by decide]
  norm_num
private theorem exists_9026 : ∃ k : ℕ, k ≤ 9026 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9026 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9026 = 6209 by decide]
  norm_num
private theorem exists_9027 : ∃ k : ℕ, k ≤ 9027 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9027 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9027 = 7209 by decide]
  norm_num
private theorem exists_9028 : ∃ k : ℕ, k ≤ 9028 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9028 + 1) := by
  refine ⟨30, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9028 = 8209 by decide]
  norm_num
private theorem exists_9029 : ∃ k : ℕ, k ≤ 9029 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9029 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9029 = 9209 by decide]
  norm_num
private theorem exists_9030 : ∃ k : ℕ, k ≤ 9030 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9030 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9030 = 309 by decide]
  norm_num
private theorem exists_9031 : ∃ k : ℕ, k ≤ 9031 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9031 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9031 = 1309 by decide]
  norm_num
private theorem exists_9032 : ∃ k : ℕ, k ≤ 9032 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9032 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9032 = 2309 by decide]
  norm_num
private theorem exists_9033 : ∃ k : ℕ, k ≤ 9033 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9033 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9033 = 3309 by decide]
  norm_num
private theorem exists_9034 : ∃ k : ℕ, k ≤ 9034 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9034 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9034 = 4309 by decide]
  norm_num
private theorem exists_9035 : ∃ k : ℕ, k ≤ 9035 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9035 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9035 = 5309 by decide]
  norm_num
private theorem exists_9036 : ∃ k : ℕ, k ≤ 9036 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9036 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9036 = 6309 by decide]
  norm_num
private theorem exists_9037 : ∃ k : ℕ, k ≤ 9037 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9037 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9037 = 7309 by decide]
  norm_num
private theorem exists_9038 : ∃ k : ℕ, k ≤ 9038 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9038 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9038 = 8309 by decide]
  norm_num
private theorem exists_9039 : ∃ k : ℕ, k ≤ 9039 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9039 + 1) := by
  refine ⟨32, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9039 = 9309 by decide]
  norm_num
private theorem exists_9040 : ∃ k : ℕ, k ≤ 9040 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9040 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9040 = 409 by decide]
  norm_num
private theorem exists_9041 : ∃ k : ℕ, k ≤ 9041 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9041 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9041 = 1409 by decide]
  norm_num
private theorem exists_9042 : ∃ k : ℕ, k ≤ 9042 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9042 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9042 = 2409 by decide]
  norm_num
private theorem exists_9043 : ∃ k : ℕ, k ≤ 9043 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9043 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9043 = 3409 by decide]
  norm_num
private theorem exists_9044 : ∃ k : ℕ, k ≤ 9044 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9044 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9044 = 4409 by decide]
  norm_num
private theorem exists_9045 : ∃ k : ℕ, k ≤ 9045 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9045 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9045 = 5409 by decide]
  norm_num
private theorem exists_9046 : ∃ k : ℕ, k ≤ 9046 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9046 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9046 = 6409 by decide]
  norm_num
private theorem exists_9047 : ∃ k : ℕ, k ≤ 9047 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9047 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9047 = 7409 by decide]
  norm_num
private theorem exists_9048 : ∃ k : ℕ, k ≤ 9048 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9048 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9048 = 8409 by decide]
  norm_num
private theorem exists_9049 : ∃ k : ℕ, k ≤ 9049 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9049 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9049 = 9409 by decide]
  norm_num
private theorem exists_9050 : ∃ k : ℕ, k ≤ 9050 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9050 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9050 = 509 by decide]
  norm_num
private theorem exists_9051 : ∃ k : ℕ, k ≤ 9051 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9051 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9051 = 1509 by decide]
  norm_num
private theorem exists_9052 : ∃ k : ℕ, k ≤ 9052 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9052 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9052 = 2509 by decide]
  norm_num
private theorem exists_9053 : ∃ k : ℕ, k ≤ 9053 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9053 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9053 = 3509 by decide]
  norm_num
private theorem exists_9054 : ∃ k : ℕ, k ≤ 9054 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9054 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9054 = 4509 by decide]
  norm_num
private theorem exists_9055 : ∃ k : ℕ, k ≤ 9055 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9055 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9055 = 5509 by decide]
  norm_num
private theorem exists_9056 : ∃ k : ℕ, k ≤ 9056 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9056 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9056 = 6509 by decide]
  norm_num
private theorem exists_9057 : ∃ k : ℕ, k ≤ 9057 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9057 + 1) := by
  refine ⟨38, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9057 = 7509 by decide]
  norm_num
private theorem exists_9058 : ∃ k : ℕ, k ≤ 9058 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9058 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9058 = 8509 by decide]
  norm_num
private theorem exists_9059 : ∃ k : ℕ, k ≤ 9059 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9059 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9059 = 9509 by decide]
  norm_num
private theorem exists_9060 : ∃ k : ℕ, k ≤ 9060 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9060 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9060 = 609 by decide]
  norm_num
private theorem exists_9061 : ∃ k : ℕ, k ≤ 9061 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9061 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9061 = 1609 by decide]
  norm_num
private theorem exists_9062 : ∃ k : ℕ, k ≤ 9062 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9062 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9062 = 2609 by decide]
  norm_num
private theorem exists_9063 : ∃ k : ℕ, k ≤ 9063 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9063 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9063 = 3609 by decide]
  norm_num
private theorem exists_9064 : ∃ k : ℕ, k ≤ 9064 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9064 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9064 = 4609 by decide]
  norm_num
private theorem exists_9065 : ∃ k : ℕ, k ≤ 9065 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9065 + 1) := by
  refine ⟨20, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9065 = 5609 by decide]
  norm_num
private theorem exists_9066 : ∃ k : ℕ, k ≤ 9066 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9066 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9066 = 6609 by decide]
  norm_num
private theorem exists_9067 : ∃ k : ℕ, k ≤ 9067 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9067 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9067 = 7609 by decide]
  norm_num
private theorem exists_9068 : ∃ k : ℕ, k ≤ 9068 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9068 + 1) := by
  refine ⟨20, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9068 = 8609 by decide]
  norm_num
private theorem exists_9069 : ∃ k : ℕ, k ≤ 9069 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9069 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9069 = 9609 by decide]
  norm_num
private theorem exists_9070 : ∃ k : ℕ, k ≤ 9070 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9070 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9070 = 709 by decide]
  norm_num
private theorem exists_9071 : ∃ k : ℕ, k ≤ 9071 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9071 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9071 = 1709 by decide]
  norm_num
private theorem exists_9072 : ∃ k : ℕ, k ≤ 9072 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9072 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9072 = 2709 by decide]
  norm_num
private theorem exists_9073 : ∃ k : ℕ, k ≤ 9073 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9073 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9073 = 3709 by decide]
  norm_num
private theorem exists_9074 : ∃ k : ℕ, k ≤ 9074 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9074 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9074 = 4709 by decide]
  norm_num
private theorem exists_9075 : ∃ k : ℕ, k ≤ 9075 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9075 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9075 = 5709 by decide]
  norm_num
private theorem exists_9076 : ∃ k : ℕ, k ≤ 9076 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9076 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9076 = 6709 by decide]
  norm_num
private theorem exists_9077 : ∃ k : ℕ, k ≤ 9077 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9077 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9077 = 7709 by decide]
  norm_num
private theorem exists_9078 : ∃ k : ℕ, k ≤ 9078 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9078 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9078 = 8709 by decide]
  norm_num
private theorem exists_9079 : ∃ k : ℕ, k ≤ 9079 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9079 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9079 = 9709 by decide]
  norm_num
private theorem exists_9080 : ∃ k : ℕ, k ≤ 9080 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9080 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9080 = 809 by decide]
  norm_num
private theorem exists_9081 : ∃ k : ℕ, k ≤ 9081 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9081 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9081 = 1809 by decide]
  norm_num
private theorem exists_9082 : ∃ k : ℕ, k ≤ 9082 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9082 + 1) := by
  refine ⟨28, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9082 = 2809 by decide]
  norm_num
private theorem exists_9083 : ∃ k : ℕ, k ≤ 9083 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9083 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9083 = 3809 by decide]
  norm_num
private theorem exists_9084 : ∃ k : ℕ, k ≤ 9084 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9084 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9084 = 4809 by decide]
  norm_num
private theorem exists_9085 : ∃ k : ℕ, k ≤ 9085 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9085 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9085 = 5809 by decide]
  norm_num
private theorem exists_9086 : ∃ k : ℕ, k ≤ 9086 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9086 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9086 = 6809 by decide]
  norm_num
private theorem exists_9087 : ∃ k : ℕ, k ≤ 9087 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9087 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9087 = 7809 by decide]
  norm_num
private theorem exists_9088 : ∃ k : ℕ, k ≤ 9088 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9088 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9088 = 8809 by decide]
  norm_num
private theorem exists_9089 : ∃ k : ℕ, k ≤ 9089 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9089 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9089 = 9809 by decide]
  norm_num
private theorem exists_9090 : ∃ k : ℕ, k ≤ 9090 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9090 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9090 = 909 by decide]
  norm_num
private theorem exists_9091 : ∃ k : ℕ, k ≤ 9091 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9091 + 1) := by
  refine ⟨22, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9091 = 1909 by decide]
  norm_num
private theorem exists_9092 : ∃ k : ℕ, k ≤ 9092 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9092 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9092 = 2909 by decide]
  norm_num
private theorem exists_9093 : ∃ k : ℕ, k ≤ 9093 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9093 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9093 = 3909 by decide]
  norm_num
private theorem exists_9094 : ∃ k : ℕ, k ≤ 9094 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9094 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9094 = 4909 by decide]
  norm_num
private theorem exists_9095 : ∃ k : ℕ, k ≤ 9095 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9095 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9095 = 5909 by decide]
  norm_num
private theorem exists_9096 : ∃ k : ℕ, k ≤ 9096 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9096 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9096 = 6909 by decide]
  norm_num
private theorem exists_9097 : ∃ k : ℕ, k ≤ 9097 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9097 + 1) := by
  refine ⟨24, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9097 = 7909 by decide]
  norm_num
private theorem exists_9098 : ∃ k : ℕ, k ≤ 9098 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9098 + 1) := by
  refine ⟨30, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9098 = 8909 by decide]
  norm_num
private theorem exists_9099 : ∃ k : ℕ, k ≤ 9099 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9099 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9099 = 9909 by decide]
  norm_num
private theorem exists_9100 : ∃ k : ℕ, k ≤ 9100 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9100 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9100 = 19 by decide]
  norm_num
private theorem exists_9101 : ∃ k : ℕ, k ≤ 9101 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9101 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9101 = 1019 by decide]
  norm_num
private theorem exists_9102 : ∃ k : ℕ, k ≤ 9102 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9102 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9102 = 2019 by decide]
  norm_num
private theorem exists_9103 : ∃ k : ℕ, k ≤ 9103 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9103 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9103 = 3019 by decide]
  norm_num
private theorem exists_9104 : ∃ k : ℕ, k ≤ 9104 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9104 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9104 = 4019 by decide]
  norm_num
private theorem exists_9105 : ∃ k : ℕ, k ≤ 9105 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9105 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9105 = 5019 by decide]
  norm_num
private theorem exists_9106 : ∃ k : ℕ, k ≤ 9106 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9106 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9106 = 6019 by decide]
  norm_num
private theorem exists_9107 : ∃ k : ℕ, k ≤ 9107 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9107 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9107 = 7019 by decide]
  norm_num
private theorem exists_9108 : ∃ k : ℕ, k ≤ 9108 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9108 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9108 = 8019 by decide]
  norm_num
private theorem exists_9109 : ∃ k : ℕ, k ≤ 9109 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9109 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9109 = 9019 by decide]
  norm_num
private theorem exists_9110 : ∃ k : ℕ, k ≤ 9110 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9110 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9110 = 119 by decide]
  norm_num
private theorem exists_9111 : ∃ k : ℕ, k ≤ 9111 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9111 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9111 = 1119 by decide]
  norm_num
private theorem exists_9112 : ∃ k : ℕ, k ≤ 9112 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9112 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9112 = 2119 by decide]
  norm_num
private theorem exists_9113 : ∃ k : ℕ, k ≤ 9113 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9113 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9113 = 3119 by decide]
  norm_num
private theorem exists_9114 : ∃ k : ℕ, k ≤ 9114 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9114 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9114 = 4119 by decide]
  norm_num
private theorem exists_9115 : ∃ k : ℕ, k ≤ 9115 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9115 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9115 = 5119 by decide]
  norm_num
private theorem exists_9116 : ∃ k : ℕ, k ≤ 9116 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9116 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9116 = 6119 by decide]
  norm_num
private theorem exists_9117 : ∃ k : ℕ, k ≤ 9117 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9117 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9117 = 7119 by decide]
  norm_num
private theorem exists_9118 : ∃ k : ℕ, k ≤ 9118 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9118 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9118 = 8119 by decide]
  norm_num
private theorem exists_9119 : ∃ k : ℕ, k ≤ 9119 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9119 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9119 = 9119 by decide]
  norm_num
private theorem exists_9120 : ∃ k : ℕ, k ≤ 9120 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9120 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9120 = 219 by decide]
  norm_num
private theorem exists_9121 : ∃ k : ℕ, k ≤ 9121 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9121 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9121 = 1219 by decide]
  norm_num
private theorem exists_9122 : ∃ k : ℕ, k ≤ 9122 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9122 + 1) := by
  refine ⟨20, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9122 = 2219 by decide]
  norm_num
private theorem exists_9123 : ∃ k : ℕ, k ≤ 9123 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9123 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9123 = 3219 by decide]
  norm_num
private theorem exists_9124 : ∃ k : ℕ, k ≤ 9124 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9124 + 1) := by
  refine ⟨40, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9124 = 4219 by decide]
  norm_num
private theorem exists_9125 : ∃ k : ℕ, k ≤ 9125 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9125 + 1) := by
  refine ⟨20, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9125 = 5219 by decide]
  norm_num
private theorem exists_9126 : ∃ k : ℕ, k ≤ 9126 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9126 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9126 = 6219 by decide]
  norm_num
private theorem exists_9127 : ∃ k : ℕ, k ≤ 9127 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9127 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9127 = 7219 by decide]
  norm_num
private theorem exists_9128 : ∃ k : ℕ, k ≤ 9128 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9128 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9128 = 8219 by decide]
  norm_num
private theorem exists_9129 : ∃ k : ℕ, k ≤ 9129 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9129 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9129 = 9219 by decide]
  norm_num
private theorem exists_9130 : ∃ k : ℕ, k ≤ 9130 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9130 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9130 = 319 by decide]
  norm_num
private theorem exists_9131 : ∃ k : ℕ, k ≤ 9131 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9131 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9131 = 1319 by decide]
  norm_num
private theorem exists_9132 : ∃ k : ℕ, k ≤ 9132 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9132 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9132 = 2319 by decide]
  norm_num
private theorem exists_9133 : ∃ k : ℕ, k ≤ 9133 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9133 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9133 = 3319 by decide]
  norm_num
private theorem exists_9134 : ∃ k : ℕ, k ≤ 9134 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9134 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9134 = 4319 by decide]
  norm_num
private theorem exists_9135 : ∃ k : ℕ, k ≤ 9135 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9135 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9135 = 5319 by decide]
  norm_num
private theorem exists_9136 : ∃ k : ℕ, k ≤ 9136 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9136 + 1) := by
  refine ⟨28, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9136 = 6319 by decide]
  norm_num
private theorem exists_9137 : ∃ k : ℕ, k ≤ 9137 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9137 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9137 = 7319 by decide]
  norm_num
private theorem exists_9138 : ∃ k : ℕ, k ≤ 9138 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9138 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9138 = 8319 by decide]
  norm_num
private theorem exists_9139 : ∃ k : ℕ, k ≤ 9139 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9139 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9139 = 9319 by decide]
  norm_num
private theorem exists_9140 : ∃ k : ℕ, k ≤ 9140 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9140 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9140 = 419 by decide]
  norm_num
private theorem exists_9141 : ∃ k : ℕ, k ≤ 9141 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9141 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9141 = 1419 by decide]
  norm_num
private theorem exists_9142 : ∃ k : ℕ, k ≤ 9142 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9142 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9142 = 2419 by decide]
  norm_num
private theorem exists_9143 : ∃ k : ℕ, k ≤ 9143 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9143 + 1) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9143 = 3419 by decide]
  norm_num
private theorem exists_9144 : ∃ k : ℕ, k ≤ 9144 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9144 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9144 = 4419 by decide]
  norm_num
private theorem exists_9145 : ∃ k : ℕ, k ≤ 9145 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9145 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9145 = 5419 by decide]
  norm_num
private theorem exists_9146 : ∃ k : ℕ, k ≤ 9146 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9146 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9146 = 6419 by decide]
  norm_num
private theorem exists_9147 : ∃ k : ℕ, k ≤ 9147 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9147 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9147 = 7419 by decide]
  norm_num
private theorem exists_9148 : ∃ k : ℕ, k ≤ 9148 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9148 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9148 = 8419 by decide]
  norm_num
private theorem exists_9149 : ∃ k : ℕ, k ≤ 9149 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9149 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9149 = 9419 by decide]
  norm_num
private theorem exists_9150 : ∃ k : ℕ, k ≤ 9150 ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits 9150 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  rw [show OMA.S_oeis_a072342.reverseDigits 9150 = 519 by decide]
  norm_num
private theorem exists_block_9001_9020 (n : ℕ) (hlo : 9001 ≤ n) (hhi : n ≤ 9020) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  interval_cases n
  · exact exists_9001
  · exact exists_9002
  · exact exists_9003
  · exact exists_9004
  · exact exists_9005
  · exact exists_9006
  · exact exists_9007
  · exact exists_9008
  · exact exists_9009
  · exact exists_9010
  · exact exists_9011
  · exact exists_9012
  · exact exists_9013
  · exact exists_9014
  · exact exists_9015
  · exact exists_9016
  · exact exists_9017
  · exact exists_9018
  · exact exists_9019
  · exact exists_9020
private theorem exists_block_9021_9040 (n : ℕ) (hlo : 9021 ≤ n) (hhi : n ≤ 9040) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  interval_cases n
  · exact exists_9021
  · exact exists_9022
  · exact exists_9023
  · exact exists_9024
  · exact exists_9025
  · exact exists_9026
  · exact exists_9027
  · exact exists_9028
  · exact exists_9029
  · exact exists_9030
  · exact exists_9031
  · exact exists_9032
  · exact exists_9033
  · exact exists_9034
  · exact exists_9035
  · exact exists_9036
  · exact exists_9037
  · exact exists_9038
  · exact exists_9039
  · exact exists_9040
private theorem exists_block_9041_9060 (n : ℕ) (hlo : 9041 ≤ n) (hhi : n ≤ 9060) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  interval_cases n
  · exact exists_9041
  · exact exists_9042
  · exact exists_9043
  · exact exists_9044
  · exact exists_9045
  · exact exists_9046
  · exact exists_9047
  · exact exists_9048
  · exact exists_9049
  · exact exists_9050
  · exact exists_9051
  · exact exists_9052
  · exact exists_9053
  · exact exists_9054
  · exact exists_9055
  · exact exists_9056
  · exact exists_9057
  · exact exists_9058
  · exact exists_9059
  · exact exists_9060
private theorem exists_block_9061_9080 (n : ℕ) (hlo : 9061 ≤ n) (hhi : n ≤ 9080) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  interval_cases n
  · exact exists_9061
  · exact exists_9062
  · exact exists_9063
  · exact exists_9064
  · exact exists_9065
  · exact exists_9066
  · exact exists_9067
  · exact exists_9068
  · exact exists_9069
  · exact exists_9070
  · exact exists_9071
  · exact exists_9072
  · exact exists_9073
  · exact exists_9074
  · exact exists_9075
  · exact exists_9076
  · exact exists_9077
  · exact exists_9078
  · exact exists_9079
  · exact exists_9080
private theorem exists_block_9081_9100 (n : ℕ) (hlo : 9081 ≤ n) (hhi : n ≤ 9100) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  interval_cases n
  · exact exists_9081
  · exact exists_9082
  · exact exists_9083
  · exact exists_9084
  · exact exists_9085
  · exact exists_9086
  · exact exists_9087
  · exact exists_9088
  · exact exists_9089
  · exact exists_9090
  · exact exists_9091
  · exact exists_9092
  · exact exists_9093
  · exact exists_9094
  · exact exists_9095
  · exact exists_9096
  · exact exists_9097
  · exact exists_9098
  · exact exists_9099
  · exact exists_9100
private theorem exists_block_9101_9120 (n : ℕ) (hlo : 9101 ≤ n) (hhi : n ≤ 9120) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  interval_cases n
  · exact exists_9101
  · exact exists_9102
  · exact exists_9103
  · exact exists_9104
  · exact exists_9105
  · exact exists_9106
  · exact exists_9107
  · exact exists_9108
  · exact exists_9109
  · exact exists_9110
  · exact exists_9111
  · exact exists_9112
  · exact exists_9113
  · exact exists_9114
  · exact exists_9115
  · exact exists_9116
  · exact exists_9117
  · exact exists_9118
  · exact exists_9119
  · exact exists_9120
private theorem exists_block_9121_9140 (n : ℕ) (hlo : 9121 ≤ n) (hhi : n ≤ 9140) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  interval_cases n
  · exact exists_9121
  · exact exists_9122
  · exact exists_9123
  · exact exists_9124
  · exact exists_9125
  · exact exists_9126
  · exact exists_9127
  · exact exists_9128
  · exact exists_9129
  · exact exists_9130
  · exact exists_9131
  · exact exists_9132
  · exact exists_9133
  · exact exists_9134
  · exact exists_9135
  · exact exists_9136
  · exact exists_9137
  · exact exists_9138
  · exact exists_9139
  · exact exists_9140
private theorem exists_block_9141_9150 (n : ℕ) (hlo : 9141 ≤ n) (hhi : n ≤ 9150) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  interval_cases n
  · exact exists_9141
  · exact exists_9142
  · exact exists_9143
  · exact exists_9144
  · exact exists_9145
  · exact exists_9146
  · exact exists_9147
  · exact exists_9148
  · exact exists_9149
  · exact exists_9150

private theorem exists_of_range (n : ℕ) (hn : 9000 < n) (hN : n ≤ 9150) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  rcases Nat.lt_or_ge n 9021 with h9021 | h9021
  · exact exists_block_9001_9020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h9021)
  rcases Nat.lt_or_ge n 9041 with h9041 | h9041
  · exact exists_block_9021_9040 n h9021 (Nat.lt_succ_iff.mp h9041)
  rcases Nat.lt_or_ge n 9061 with h9061 | h9061
  · exact exists_block_9041_9060 n h9041 (Nat.lt_succ_iff.mp h9061)
  rcases Nat.lt_or_ge n 9081 with h9081 | h9081
  · exact exists_block_9061_9080 n h9061 (Nat.lt_succ_iff.mp h9081)
  rcases Nat.lt_or_ge n 9101 with h9101 | h9101
  · exact exists_block_9081_9100 n h9081 (Nat.lt_succ_iff.mp h9101)
  rcases Nat.lt_or_ge n 9121 with h9121 | h9121
  · exact exists_block_9101_9120 n h9101 (Nat.lt_succ_iff.mp h9121)
  rcases Nat.lt_or_ge n 9141 with h9141 | h9141
  · exact exists_block_9121_9140 n h9121 (Nat.lt_succ_iff.mp h9141)
  exact exists_block_9141_9150 n h9141 hN

def H1 : Prop :=
  ∀ n : ℕ, 9000 < n → n ≤ 9150 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 9150 < n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a072342_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 9150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a072342_R1_H2_R1_H2_R1_H4_R1
