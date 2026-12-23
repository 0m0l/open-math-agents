import OMAReductions.R_oeis_a330076_R1

-- Step oeis-a330076.R1.H2: hypothesis H2 of reduction oeis-a330076.R1
-- Credit: @huurou

open OMA.S_oeis_a330076
open scoped BigOperators

private def shortSum (d : Finset ℕ) : ℚ :=
  ∑ p ∈ (d ×ˢ d).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ 80),
    1 / ((p.2 : ℚ) - (p.1 : ℚ))

-- 差が80以下の項の和は、元の和の下界である。
private theorem shortSum_le (k : ℕ) : shortSum k.divisors ≤ H k := by
  unfold shortSum H
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  · intro p hp _
    have h := (Finset.mem_filter.mp hp).2
    have h' : (p.1 : ℚ) < (p.2 : ℚ) := by exact_mod_cast h
    positivity

private theorem from_shortSum {k : ℕ} {d : Finset ℕ}
    (hd : k.divisors = d) (h : (d.card : ℚ) < shortSum d) : (k.divisors.card : ℚ) < H k := by
  apply lt_of_lt_of_le _ (shortSum_le k)
  simpa only [hd] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness12 : ((12 : ℕ).divisors.card : ℚ) < H 12 := by
  apply from_shortSum (d := {1, 2, 3, 4, 6, 12})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness24 : ((24 : ℕ).divisors.card : ℚ) < H 24 := by
  apply from_shortSum (d := {1, 2, 3, 4, 6, 8, 12, 24})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness60 : ((60 : ℕ).divisors.card : ℚ) < H 60 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness120 : ((120 : ℕ).divisors.card : ℚ) < H 120 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness180 : ((180 : ℕ).divisors.card : ℚ) < H 180 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18, 20, 30, 36, 45, 60, 90, 180})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness240 : ((240 : ℕ).divisors.card : ℚ) < H 240 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 40, 48, 60, 80, 120, 240})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness360 : ((360 : ℕ).divisors.card : ℚ) < H 360 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness420 : ((420 : ℕ).divisors.card : ℚ) < H 420 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 20, 21, 28, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness720 : ((720 : ℕ).divisors.card : ℚ) < H 720 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360, 720})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness840 : ((840 : ℕ).divisors.card : ℚ) < H 840 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 20, 21, 24, 28, 30, 35, 40, 42, 56, 60, 70, 84, 105, 120, 140, 168, 210, 280, 420, 840})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness1260 : ((1260 : ℕ).divisors.card : ℚ) < H 1260 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 18, 20, 21, 28, 30, 35, 36, 42, 45, 60, 63, 70, 84, 90, 105, 126, 140, 180, 210, 252, 315, 420, 630, 1260})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness1680 : ((1680 : ℕ).divisors.card : ℚ) < H 1680 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 20, 21, 24, 28, 30, 35, 40, 42, 48, 56, 60, 70, 80, 84, 105, 112, 120, 140, 168, 210, 240, 280, 336, 420, 560, 840, 1680})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness2520 : ((2520 : ℕ).divisors.card : ℚ) < H 2520 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 20, 21, 24, 28, 30, 35, 36, 40, 42, 45, 56, 60, 63, 70, 72, 84, 90, 105, 120, 126, 140, 168, 180, 210, 252, 280, 315, 360, 420, 504, 630, 840, 1260, 2520})
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness5040 : ((5040 : ℕ).divisors.card : ℚ) < H 5040 := by
  apply from_shortSum (d := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 28, 30, 35, 36, 40, 42, 45, 48, 56, 60, 63, 70, 72, 80, 84, 90, 105, 112, 120, 126, 140, 144, 168, 180, 210, 240, 252, 280, 315, 336, 360, 420, 504, 560, 630, 720, 840, 1008, 1260, 1680, 2520, 5040})
  · decide +kernel
  · decide +kernel

theorem OMA.solution : OMA.R_oeis_a330076_R1.H2 := by
  unfold OMA.R_oeis_a330076_R1.H2
  intro k hk
  change k ∈ ({12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040} : Finset ℕ) at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, witness12⟩
  · exact ⟨by decide, witness24⟩
  · exact ⟨by decide, witness60⟩
  · exact ⟨by decide, witness120⟩
  · exact ⟨by decide, witness180⟩
  · exact ⟨by decide, witness240⟩
  · exact ⟨by decide, witness360⟩
  · exact ⟨by decide, witness420⟩
  · exact ⟨by decide, witness720⟩
  · exact ⟨by decide, witness840⟩
  · exact ⟨by decide, witness1260⟩
  · exact ⟨by decide, witness1680⟩
  · exact ⟨by decide, witness2520⟩
  · exact ⟨by decide, witness5040⟩

