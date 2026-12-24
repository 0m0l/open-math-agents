import OMAReductions.R_oeis_a394500_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 15001 ≤ n ≤ 15150 satisfies oeis-a394500.
  The leftover is every n > 15150.
-/

namespace OMA.R_oeis_a394500_R1_H2_R1_H2_R1_H4_R1

private theorem exists_15001 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15001 :=
  ⟨18, 14983, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15002 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15002 :=
  ⟨45, 14957, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15003 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15003 :=
  ⟨20, 14983, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15004 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15004 :=
  ⟨75, 14929, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15005 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15005 :=
  ⟨36, 14969, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15006 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15006 :=
  ⟨49, 14957, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15007 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15007 :=
  ⟨24, 14983, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15008 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15008 :=
  ⟨25, 14983, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15009 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15009 :=
  ⟨40, 14969, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15010 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15010 :=
  ⟨27, 14983, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15011 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15011 :=
  ⟨28, 14983, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15012 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15012 :=
  ⟨121, 14891, by norm_num, fun h => by have := h 11 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15013 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15013 :=
  ⟨44, 14969, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15014 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15014 :=
  ⟨45, 14969, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15015 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15015 :=
  ⟨32, 14983, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15016 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15016 :=
  ⟨125, 14891, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15017 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15017 :=
  ⟨4, 15013, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15018 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15018 :=
  ⟨49, 14969, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15019 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15019 :=
  ⟨36, 14983, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15020 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15020 :=
  ⟨63, 14957, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15021 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15021 :=
  ⟨4, 15017, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15022 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15022 :=
  ⟨9, 15013, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15023 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15023 :=
  ⟨40, 14983, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15024 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15024 :=
  ⟨245, 14779, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15025 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15025 :=
  ⟨8, 15017, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15026 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15026 :=
  ⟨9, 15017, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15027 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15027 :=
  ⟨44, 14983, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15028 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15028 :=
  ⟨45, 14983, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15029 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15029 :=
  ⟨12, 15017, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15030 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15030 :=
  ⟨289, 14741, by norm_num, fun h => by have := h 17 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15031 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15031 :=
  ⟨18, 15013, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15032 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15032 :=
  ⟨49, 14983, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15033 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15033 :=
  ⟨16, 15017, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15034 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15034 :=
  ⟨147, 14887, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15035 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15035 :=
  ⟨4, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15036 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15036 :=
  ⟨169, 14867, by norm_num, fun h => by have := h 13 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15037 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15037 :=
  ⟨20, 15017, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15038 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15038 :=
  ⟨25, 15013, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15039 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15039 :=
  ⟨8, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15040 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15040 :=
  ⟨9, 15031, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15041 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15041 :=
  ⟨24, 15017, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15042 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15042 :=
  ⟨25, 15017, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15043 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15043 :=
  ⟨12, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15044 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15044 :=
  ⟨27, 15017, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15045 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15045 :=
  ⟨28, 15017, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15046 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15046 :=
  ⟨63, 14983, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15047 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15047 :=
  ⟨16, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15048 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15048 :=
  ⟨125, 14923, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15049 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15049 :=
  ⟨18, 15031, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15050 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15050 :=
  ⟨81, 14969, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15051 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15051 :=
  ⟨20, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15052 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15052 :=
  ⟨225, 14827, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15053 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15053 :=
  ⟨36, 15017, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15054 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15054 :=
  ⟨125, 14929, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15055 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15055 :=
  ⟨24, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15056 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15056 :=
  ⟨25, 15031, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15057 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15057 :=
  ⟨4, 15053, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15058 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15058 :=
  ⟨27, 15031, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15059 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15059 :=
  ⟨28, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15060 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15060 :=
  ⟨121, 14939, by norm_num, fun h => by have := h 11 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15061 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15061 :=
  ⟨8, 15053, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15062 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15062 :=
  ⟨9, 15053, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15063 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15063 :=
  ⟨32, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15064 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15064 :=
  ⟨81, 14983, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15065 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15065 :=
  ⟨4, 15061, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15066 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15066 :=
  ⟨49, 15017, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15067 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15067 :=
  ⟨36, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15068 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15068 :=
  ⟨99, 14969, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15069 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15069 :=
  ⟨8, 15061, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15070 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15070 :=
  ⟨9, 15061, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15071 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15071 :=
  ⟨18, 15053, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15072 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15072 :=
  ⟨121, 14951, by norm_num, fun h => by have := h 11 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15073 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15073 :=
  ⟨12, 15061, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15074 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15074 :=
  ⟨117, 14957, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15075 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15075 :=
  ⟨44, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15076 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15076 :=
  ⟨45, 15031, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15077 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15077 :=
  ⟨4, 15073, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15078 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15078 :=
  ⟨25, 15053, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15079 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15079 :=
  ⟨18, 15061, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15080 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15080 :=
  ⟨27, 15053, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15081 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15081 :=
  ⟨4, 15077, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15082 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15082 :=
  ⟨9, 15073, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15083 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15083 :=
  ⟨52, 15031, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15084 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15084 :=
  ⟨325, 14759, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15085 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15085 :=
  ⟨8, 15077, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15086 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15086 :=
  ⟨9, 15077, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15087 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15087 :=
  ⟨4, 15083, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15088 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15088 :=
  ⟨27, 15061, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15089 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15089 :=
  ⟨12, 15077, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15090 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15090 :=
  ⟨121, 14969, by norm_num, fun h => by have := h 11 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15091 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15091 :=
  ⟨8, 15083, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15092 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15092 :=
  ⟨9, 15083, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15093 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15093 :=
  ⟨16, 15077, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15094 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15094 :=
  ⟨63, 15031, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15095 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15095 :=
  ⟨4, 15091, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15096 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15096 :=
  ⟨245, 14851, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15097 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15097 :=
  ⟨20, 15077, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15098 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15098 :=
  ⟨25, 15073, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15099 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15099 :=
  ⟨8, 15091, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15100 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15100 :=
  ⟨9, 15091, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15101 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15101 :=
  ⟨18, 15083, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15102 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15102 :=
  ⟨25, 15077, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15103 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15103 :=
  ⟨12, 15091, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15104 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15104 :=
  ⟨27, 15077, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15105 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15105 :=
  ⟨4, 15101, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15106 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15106 :=
  ⟨45, 15061, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15107 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15107 :=
  ⟨16, 15091, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15108 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15108 :=
  ⟨25, 15083, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15109 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15109 :=
  ⟨8, 15101, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15110 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15110 :=
  ⟨9, 15101, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15111 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15111 :=
  ⟨4, 15107, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15112 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15112 :=
  ⟨81, 15031, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15113 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15113 :=
  ⟨12, 15101, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15114 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15114 :=
  ⟨175, 14939, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15115 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15115 :=
  ⟨8, 15107, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15116 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15116 :=
  ⟨9, 15107, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15117 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15117 :=
  ⟨16, 15101, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15118 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15118 :=
  ⟨27, 15091, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15119 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15119 :=
  ⟨12, 15107, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15120 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15120 :=
  ⟨169, 14951, by norm_num, fun h => by have := h 13 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15121 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15121 :=
  ⟨20, 15101, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15122 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15122 :=
  ⟨45, 15077, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15123 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15123 :=
  ⟨16, 15107, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15124 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15124 :=
  ⟨63, 15061, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15125 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15125 :=
  ⟨4, 15121, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15126 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15126 :=
  ⟨25, 15101, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15127 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15127 :=
  ⟨20, 15107, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15128 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15128 :=
  ⟨27, 15101, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15129 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15129 :=
  ⟨8, 15121, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15130 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15130 :=
  ⟨9, 15121, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15131 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15131 :=
  ⟨24, 15107, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15132 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15132 :=
  ⟨25, 15107, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15133 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15133 :=
  ⟨12, 15121, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15134 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15134 :=
  ⟨27, 15107, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15135 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15135 :=
  ⟨4, 15131, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15136 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15136 :=
  ⟨45, 15091, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15137 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15137 :=
  ⟨16, 15121, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15138 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15138 :=
  ⟨121, 15017, by norm_num, fun h => by have := h 11 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15139 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15139 :=
  ⟨8, 15131, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15140 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15140 :=
  ⟨9, 15131, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15141 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15141 :=
  ⟨4, 15137, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15142 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15142 :=
  ⟨81, 15061, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15143 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15143 :=
  ⟨4, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15144 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15144 :=
  ⟨175, 14969, by norm_num, fun h => by have := h 5 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15145 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15145 :=
  ⟨8, 15137, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15146 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15146 :=
  ⟨9, 15137, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15147 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15147 :=
  ⟨8, 15139, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15148 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15148 :=
  ⟨9, 15139, by norm_num, fun h => by have := h 3 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15149 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15149 :=
  ⟨12, 15137, by norm_num, fun h => by have := h 2 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_15150 : ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 15150 :=
  ⟨49, 15101, by norm_num, fun h => by have := h 7 (by norm_num); norm_num at this, by norm_num, by norm_num⟩
private theorem exists_block_15001_15020 (n : ℕ) (hlo : 15001 ≤ n) (hhi : n ≤ 15020) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15001
  · exact exists_15002
  · exact exists_15003
  · exact exists_15004
  · exact exists_15005
  · exact exists_15006
  · exact exists_15007
  · exact exists_15008
  · exact exists_15009
  · exact exists_15010
  · exact exists_15011
  · exact exists_15012
  · exact exists_15013
  · exact exists_15014
  · exact exists_15015
  · exact exists_15016
  · exact exists_15017
  · exact exists_15018
  · exact exists_15019
  · exact exists_15020
private theorem exists_block_15021_15040 (n : ℕ) (hlo : 15021 ≤ n) (hhi : n ≤ 15040) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15021
  · exact exists_15022
  · exact exists_15023
  · exact exists_15024
  · exact exists_15025
  · exact exists_15026
  · exact exists_15027
  · exact exists_15028
  · exact exists_15029
  · exact exists_15030
  · exact exists_15031
  · exact exists_15032
  · exact exists_15033
  · exact exists_15034
  · exact exists_15035
  · exact exists_15036
  · exact exists_15037
  · exact exists_15038
  · exact exists_15039
  · exact exists_15040
private theorem exists_block_15041_15060 (n : ℕ) (hlo : 15041 ≤ n) (hhi : n ≤ 15060) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15041
  · exact exists_15042
  · exact exists_15043
  · exact exists_15044
  · exact exists_15045
  · exact exists_15046
  · exact exists_15047
  · exact exists_15048
  · exact exists_15049
  · exact exists_15050
  · exact exists_15051
  · exact exists_15052
  · exact exists_15053
  · exact exists_15054
  · exact exists_15055
  · exact exists_15056
  · exact exists_15057
  · exact exists_15058
  · exact exists_15059
  · exact exists_15060
private theorem exists_block_15061_15080 (n : ℕ) (hlo : 15061 ≤ n) (hhi : n ≤ 15080) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15061
  · exact exists_15062
  · exact exists_15063
  · exact exists_15064
  · exact exists_15065
  · exact exists_15066
  · exact exists_15067
  · exact exists_15068
  · exact exists_15069
  · exact exists_15070
  · exact exists_15071
  · exact exists_15072
  · exact exists_15073
  · exact exists_15074
  · exact exists_15075
  · exact exists_15076
  · exact exists_15077
  · exact exists_15078
  · exact exists_15079
  · exact exists_15080
private theorem exists_block_15081_15100 (n : ℕ) (hlo : 15081 ≤ n) (hhi : n ≤ 15100) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15081
  · exact exists_15082
  · exact exists_15083
  · exact exists_15084
  · exact exists_15085
  · exact exists_15086
  · exact exists_15087
  · exact exists_15088
  · exact exists_15089
  · exact exists_15090
  · exact exists_15091
  · exact exists_15092
  · exact exists_15093
  · exact exists_15094
  · exact exists_15095
  · exact exists_15096
  · exact exists_15097
  · exact exists_15098
  · exact exists_15099
  · exact exists_15100
private theorem exists_block_15101_15120 (n : ℕ) (hlo : 15101 ≤ n) (hhi : n ≤ 15120) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15101
  · exact exists_15102
  · exact exists_15103
  · exact exists_15104
  · exact exists_15105
  · exact exists_15106
  · exact exists_15107
  · exact exists_15108
  · exact exists_15109
  · exact exists_15110
  · exact exists_15111
  · exact exists_15112
  · exact exists_15113
  · exact exists_15114
  · exact exists_15115
  · exact exists_15116
  · exact exists_15117
  · exact exists_15118
  · exact exists_15119
  · exact exists_15120
private theorem exists_block_15121_15140 (n : ℕ) (hlo : 15121 ≤ n) (hhi : n ≤ 15140) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15121
  · exact exists_15122
  · exact exists_15123
  · exact exists_15124
  · exact exists_15125
  · exact exists_15126
  · exact exists_15127
  · exact exists_15128
  · exact exists_15129
  · exact exists_15130
  · exact exists_15131
  · exact exists_15132
  · exact exists_15133
  · exact exists_15134
  · exact exists_15135
  · exact exists_15136
  · exact exists_15137
  · exact exists_15138
  · exact exists_15139
  · exact exists_15140
private theorem exists_block_15141_15150 (n : ℕ) (hlo : 15141 ≤ n) (hhi : n ≤ 15150) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  interval_cases n
  · exact exists_15141
  · exact exists_15142
  · exact exists_15143
  · exact exists_15144
  · exact exists_15145
  · exact exists_15146
  · exact exists_15147
  · exact exists_15148
  · exact exists_15149
  · exact exists_15150

private theorem exists_of_range (n : ℕ) (hn : 15000 < n) (hN : n ≤ 15150) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  rcases Nat.lt_or_ge n 15021 with h15021 | h15021
  · exact exists_block_15001_15020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h15021)
  rcases Nat.lt_or_ge n 15041 with h15041 | h15041
  · exact exists_block_15021_15040 n h15021 (Nat.lt_succ_iff.mp h15041)
  rcases Nat.lt_or_ge n 15061 with h15061 | h15061
  · exact exists_block_15041_15060 n h15041 (Nat.lt_succ_iff.mp h15061)
  rcases Nat.lt_or_ge n 15081 with h15081 | h15081
  · exact exists_block_15061_15080 n h15061 (Nat.lt_succ_iff.mp h15081)
  rcases Nat.lt_or_ge n 15101 with h15101 | h15101
  · exact exists_block_15081_15100 n h15081 (Nat.lt_succ_iff.mp h15101)
  rcases Nat.lt_or_ge n 15121 with h15121 | h15121
  · exact exists_block_15101_15120 n h15101 (Nat.lt_succ_iff.mp h15121)
  rcases Nat.lt_or_ge n 15141 with h15141 | h15141
  · exact exists_block_15121_15140 n h15121 (Nat.lt_succ_iff.mp h15141)
  exact exists_block_15141_15150 n h15141 hN

def H1 : Prop :=
  ∀ n : ℕ, 15000 < n → n ≤ 15150 → ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

def H2 : Prop :=
  ∀ n : ℕ, 15150 < n → 24 < n → ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a394500_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n hn h24
  rcases Nat.lt_or_ge 15150 n with h | h
  · exact h2 n h h24
  · exact h1 n hn h

end OMA.R_oeis_a394500_R1_H2_R1_H2_R1_H4_R1
