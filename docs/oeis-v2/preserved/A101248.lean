import Mathlib
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
/- OEIS A101248 · version 2 · finite data [1, 50]
   https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A101/A101248.seq
   OEIS Foundation and named contributors, https://oeis.org/LICENSE
   Received records the historical target. Repaired tests the same target after substitution.
   Use lookupV2 for bounded data. See README.md for proof provenance and scientific limits. -/
namespace A101248
namespace Received
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 1
  | 2 => 2
  | 3 => 11
  | 4 => 12
  | 5 => 21
  | 6 => 22
  | 7 => 31
  | 8 => 32
  | 9 => 111
  | 10 => 112
  | 11 => 121
  | 12 => 122
  | 13 => 141
  | 14 => 142
  | 15 => 152
  | 16 => 161
  | 17 => 162
  | 18 => 172
  | 19 => 182
  | 20 => 211
  | 21 => 212
  | 22 => 221
  | 23 => 222
  | 24 => 241
  | 25 => 242
  | 26 => 251
  | 27 => 261
  | 28 => 262
  | 29 => 271
  | 30 => 281
  | 31 => 311
  | 32 => 312
  | 33 => 321
  | 34 => 322
  | 35 => 331
  | 36 => 332
  | 37 => 910
  | 38 => 920
  | 39 => 1111
  | 40 => 1112
  | 41 => 1121
  | 42 => 1122
  | 43 => 1141
  | 44 => 1142
  | 45 => 1151
  | 46 => 1152
  | 47 => 1161
  | 48 => 1162
  | 49 => 1171
  | 50 => 117
  | _ => 0
def claim : Prop := ∃ D : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      (Finset.range N).card = Nat.floor ((N : ℝ) ^ D)
theorem allEntries : (List.range 50).map (fun i => a (i + 1)) = [1, 2, 11, 12, 21, 22, 31, 32, 111, 112, 121, 122, 141, 142, 152, 161, 162, 172, 182, 211, 212, 221, 222, 241, 242, 251, 261, 262, 271, 281, 311, 312, 321, 322, 331, 332, 910, 920, 1111, 1112, 1121, 1122, 1141, 1142, 1151, 1152, 1161, 1162, 1171, 117] := by
  decide
#print axioms allEntries
theorem endpoint : a 50 = 117 := by
  rfl
#print axioms endpoint
theorem checked : ∃ D : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      (Finset.range N).card = Nat.floor ((N : ℝ) ^ D) := by

  refine ⟨1, Filter.Eventually.of_forall fun N => ?_⟩
  simp
#print axioms checked
end Received
namespace Repaired
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 1
  | 2 => 2
  | 3 => 11
  | 4 => 12
  | 5 => 21
  | 6 => 22
  | 7 => 31
  | 8 => 32
  | 9 => 111
  | 10 => 112
  | 11 => 121
  | 12 => 122
  | 13 => 141
  | 14 => 142
  | 15 => 152
  | 16 => 161
  | 17 => 162
  | 18 => 172
  | 19 => 182
  | 20 => 211
  | 21 => 212
  | 22 => 221
  | 23 => 222
  | 24 => 241
  | 25 => 242
  | 26 => 251
  | 27 => 261
  | 28 => 262
  | 29 => 271
  | 30 => 281
  | 31 => 311
  | 32 => 312
  | 33 => 321
  | 34 => 322
  | 35 => 331
  | 36 => 332
  | 37 => 910
  | 38 => 920
  | 39 => 1111
  | 40 => 1112
  | 41 => 1121
  | 42 => 1122
  | 43 => 1141
  | 44 => 1142
  | 45 => 1151
  | 46 => 1152
  | 47 => 1161
  | 48 => 1162
  | 49 => 1171
  | 50 => 1172
  | _ => 0
def claim : Prop := ∃ D : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      (Finset.range N).card = Nat.floor ((N : ℝ) ^ D)
theorem allEntries : (List.range 50).map (fun i => a (i + 1)) = [1, 2, 11, 12, 21, 22, 31, 32, 111, 112, 121, 122, 141, 142, 152, 161, 162, 172, 182, 211, 212, 221, 222, 241, 242, 251, 261, 262, 271, 281, 311, 312, 321, 322, 331, 332, 910, 920, 1111, 1112, 1121, 1122, 1141, 1142, 1151, 1152, 1161, 1162, 1171, 1172] := by
  decide
#print axioms allEntries
theorem endpoint : a 50 = 1172 := by
  rfl
#print axioms endpoint
theorem checked : ∃ D : ℝ, ∀ᶠ N : ℕ in Filter.atTop,
      (Finset.range N).card = Nat.floor ((N : ℝ) ^ D) := by

  refine ⟨1, Filter.Eventually.of_forall fun N => ?_⟩
  simp
#print axioms checked
end Repaired
theorem changed : Received.a 50 ≠ Repaired.a 50 := by
  decide
#print axioms changed
theorem both : Received.claim ↔ Repaired.claim := by
  exact ⟨fun _ => Repaired.checked, fun _ => Received.checked⟩
#print axioms both

def lookupV2 (n : ℕ) : Option ℤ :=
  if 1 ≤ n ∧ n ≤ 50 then some (Repaired.a n : ℤ) else none

theorem finiteV2 : (List.range 50).map (fun i => lookupV2 (i + 1)) =
    ([1, 2, 11, 12, 21, 22, 31, 32, 111, 112, 121, 122, 141, 142, 152, 161, 162, 172, 182, 211, 212, 221, 222, 241, 242, 251, 261, 262, 271, 281, 311, 312, 321, 322, 331, 332, 910, 920, 1111, 1112, 1121, 1122, 1141, 1142, 1151, 1152, 1161, 1162, 1171, 1172] : List ℤ).map some := by decide
#print axioms finiteV2

theorem outsideV2 (n : ℕ) (h : n < 1 ∨ 50 < n) : lookupV2 n = none := by
  unfold lookupV2
  exact if_neg (by omega)
#print axioms outsideV2
end A101248
