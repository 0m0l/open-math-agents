import OMAStatements.S_oeis_a111339
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a111339.R1 of A111339: none of the 68 listed integers occurs in Cald's
-- sequence A006509 (cald k != m for all m in listed and all k >= 1).
-- Credit: @vmancier
-- Computes p 0 = 2 through p 28 = 109 via certified nth_step transitions, proves exact
-- equivalence between step and a computable list simulator caldStepList, evaluates
-- cald 1 through cald 30, and eliminates k = 1..30 for all 68 elements of listed.

namespace OMA.R_oeis_a111339_R1

open OMA.S_oeis_a111339

/-- Remaining indices 31 <= k <= 1000000. -/
def H1 : Prop :=
  ∀ m ∈ listed, ∀ k : ℕ, 31 ≤ k → k ≤ 1000000 → cald k ≠ m

/-- Remaining tail indices k > 1000000. -/
def H2 : Prop :=
  ∀ m ∈ listed, ∀ k : ℕ, 1000000 < k → cald k ≠ m

section Helpers

private theorem nth_step {i q q' : ℕ} (hi : p i = q)
    (hlt : q < q') (hpr : q'.Prime) (hgap : ∀ t, q < t → t < q' → ¬ t.Prime) :
    p (i + 1) = q' := by
  unfold p at hi ⊢
  have hcnt : Nat.count Nat.Prime q = i := by
    rw [← hi, Nat.count_nth_of_infinite Nat.infinite_setOf_prime]
  have hqpr : q.Prime := by
    rw [← hi]; exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
  have hstep : Nat.count Nat.Prime (q + 1) = i + 1 := by
    rw [Nat.count_succ, hcnt, if_pos hqpr]
  have hstay : ∀ m, q + 1 ≤ m → m ≤ q' → Nat.count Nat.Prime m = i + 1 := by
    intro m h1 h2
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases heq : m + 1 = q + 1
      · rw [heq]; exact hstep
      · rw [Nat.count_succ, ih (by omega) (by omega), if_neg (hgap m (by omega) (by omega))]
  have hcnt' : Nat.count Nat.Prime q' = i + 1 := hstay q' (by omega) le_rfl
  rw [← hcnt', Nat.nth_count hpr]

private def caldStepList (q x : ℕ) (seen : List ℕ) : ℕ × List ℕ :=
  if x > q ∧ !(decide (x - q ∈ seen)) then (x - q, (x - q) :: seen)
  else if !(decide (x + q ∈ seen)) then (x + q, (x + q) :: seen)
  else (0, 0 :: seen)

private theorem step_eq_list {idx q x y : ℕ} {seen seen' : List ℕ}
    (hp : p idx = q) (heq : caldStepList q x seen = (y, seen')) :
    step (x, seen.toFinset, idx) = (y, seen'.toFinset, idx + 1) := by
  unfold step
  dsimp only
  rw [hp]
  unfold caldStepList at heq
  by_cases h1 : x > q ∧ x - q ∉ seen
  · have hb1 : decide (x - q ∈ seen) = false := decide_eq_false h1.2
    simp only [h1.1, hb1, Bool.not_false, and_self, ↓reduceIte, Prod.mk.injEq] at heq
    have hm : x - q ∉ seen.toFinset := by simpa [List.mem_toFinset] using h1.2
    rcases heq with ⟨rfl, rfl⟩
    simp [h1.1, hm]
  · have h1f : ¬ (x > q ∧ x - q ∉ seen.toFinset) := by
      simpa [List.mem_toFinset] using h1
    have h1b : ¬ (x > q ∧ (!(decide (x - q ∈ seen))) = true) := by
      simpa [Bool.not_eq_true', decide_eq_false_iff_not] using h1
    simp only [h1b, ↓reduceIte] at heq
    rw [if_neg h1f]
    by_cases h2 : x + q ∉ seen
    · have hb2 : decide (x + q ∈ seen) = false := decide_eq_false h2
      simp only [hb2, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at heq
      have hm2 : x + q ∉ seen.toFinset := by simpa [List.mem_toFinset] using h2
      rcases heq with ⟨rfl, rfl⟩
      simp [hm2]
    · push Not at h2
      have hb2 : decide (x + q ∈ seen) = true := decide_eq_true h2
      simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      have hm2 : x + q ∈ seen.toFinset := List.mem_toFinset.mpr h2
      rcases heq with ⟨rfl, rfl⟩
      simp [hm2]

private theorem p_0 : p 0 = 2 := by unfold p; exact Nat.nth_prime_zero_eq_two
private theorem p_1 : p 1 = 3 := nth_step p_0 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_2 : p 2 = 5 := nth_step p_1 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_3 : p 3 = 7 := nth_step p_2 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_4 : p 4 = 11 := nth_step p_3 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_5 : p 5 = 13 := nth_step p_4 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_6 : p 6 = 17 := nth_step p_5 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_7 : p 7 = 19 := nth_step p_6 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_8 : p 8 = 23 := nth_step p_7 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_9 : p 9 = 29 := nth_step p_8 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_10 : p 10 = 31 := nth_step p_9 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_11 : p 11 = 37 := nth_step p_10 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_12 : p 12 = 41 := nth_step p_11 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_13 : p 13 = 43 := nth_step p_12 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_14 : p 14 = 47 := nth_step p_13 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_15 : p 15 = 53 := nth_step p_14 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_16 : p 16 = 59 := nth_step p_15 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_17 : p 17 = 61 := nth_step p_16 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_18 : p 18 = 67 := nth_step p_17 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_19 : p 19 = 71 := nth_step p_18 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_20 : p 20 = 73 := nth_step p_19 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_21 : p 21 = 79 := nth_step p_20 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_22 : p 22 = 83 := nth_step p_21 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_23 : p 23 = 89 := nth_step p_22 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_24 : p 24 = 97 := nth_step p_23 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_25 : p 25 = 101 := nth_step p_24 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_26 : p 26 = 103 := nth_step p_25 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_27 : p 27 = 107 := nth_step p_26 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)
private theorem p_28 : p 28 = 109 := nth_step p_27 (by norm_num) (by norm_num) (fun t h1 h2 => by interval_cases t <;> norm_num)

private theorem st_0 : (step^[0]) (1, {1}, 0) = (1, ([1] : List ℕ).toFinset, 0) := by simp
private theorem st_1 : (step^[1]) (1, {1}, 0) = (3, ([3, 1] : List ℕ).toFinset, 1) := by
  rw [Function.iterate_succ_apply', st_0]
  exact step_eq_list p_0 (by decide)
private theorem st_2 : (step^[2]) (1, {1}, 0) = (6, ([6, 3, 1] : List ℕ).toFinset, 2) := by
  rw [Function.iterate_succ_apply', st_1]
  exact step_eq_list p_1 (by decide)
private theorem st_3 : (step^[3]) (1, {1}, 0) = (11, ([11, 6, 3, 1] : List ℕ).toFinset, 3) := by
  rw [Function.iterate_succ_apply', st_2]
  exact step_eq_list p_2 (by decide)
private theorem st_4 : (step^[4]) (1, {1}, 0) = (4, ([4, 11, 6, 3, 1] : List ℕ).toFinset, 4) := by
  rw [Function.iterate_succ_apply', st_3]
  exact step_eq_list p_3 (by decide)
private theorem st_5 : (step^[5]) (1, {1}, 0) = (15, ([15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 5) := by
  rw [Function.iterate_succ_apply', st_4]
  exact step_eq_list p_4 (by decide)
private theorem st_6 : (step^[6]) (1, {1}, 0) = (2, ([2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 6) := by
  rw [Function.iterate_succ_apply', st_5]
  exact step_eq_list p_5 (by decide)
private theorem st_7 : (step^[7]) (1, {1}, 0) = (19, ([19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 7) := by
  rw [Function.iterate_succ_apply', st_6]
  exact step_eq_list p_6 (by decide)
private theorem st_8 : (step^[8]) (1, {1}, 0) = (38, ([38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 8) := by
  rw [Function.iterate_succ_apply', st_7]
  exact step_eq_list p_7 (by decide)
private theorem st_9 : (step^[9]) (1, {1}, 0) = (61, ([61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 9) := by
  rw [Function.iterate_succ_apply', st_8]
  exact step_eq_list p_8 (by decide)
private theorem st_10 : (step^[10]) (1, {1}, 0) = (32, ([32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 10) := by
  rw [Function.iterate_succ_apply', st_9]
  exact step_eq_list p_9 (by decide)
private theorem st_11 : (step^[11]) (1, {1}, 0) = (63, ([63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 11) := by
  rw [Function.iterate_succ_apply', st_10]
  exact step_eq_list p_10 (by decide)
private theorem st_12 : (step^[12]) (1, {1}, 0) = (26, ([26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 12) := by
  rw [Function.iterate_succ_apply', st_11]
  exact step_eq_list p_11 (by decide)
private theorem st_13 : (step^[13]) (1, {1}, 0) = (67, ([67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 13) := by
  rw [Function.iterate_succ_apply', st_12]
  exact step_eq_list p_12 (by decide)
private theorem st_14 : (step^[14]) (1, {1}, 0) = (24, ([24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 14) := by
  rw [Function.iterate_succ_apply', st_13]
  exact step_eq_list p_13 (by decide)
private theorem st_15 : (step^[15]) (1, {1}, 0) = (71, ([71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 15) := by
  rw [Function.iterate_succ_apply', st_14]
  exact step_eq_list p_14 (by decide)
private theorem st_16 : (step^[16]) (1, {1}, 0) = (18, ([18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 16) := by
  rw [Function.iterate_succ_apply', st_15]
  exact step_eq_list p_15 (by decide)
private theorem st_17 : (step^[17]) (1, {1}, 0) = (77, ([77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 17) := by
  rw [Function.iterate_succ_apply', st_16]
  exact step_eq_list p_16 (by decide)
private theorem st_18 : (step^[18]) (1, {1}, 0) = (16, ([16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 18) := by
  rw [Function.iterate_succ_apply', st_17]
  exact step_eq_list p_17 (by decide)
private theorem st_19 : (step^[19]) (1, {1}, 0) = (83, ([83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 19) := by
  rw [Function.iterate_succ_apply', st_18]
  exact step_eq_list p_18 (by decide)
private theorem st_20 : (step^[20]) (1, {1}, 0) = (12, ([12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 20) := by
  rw [Function.iterate_succ_apply', st_19]
  exact step_eq_list p_19 (by decide)
private theorem st_21 : (step^[21]) (1, {1}, 0) = (85, ([85, 12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 21) := by
  rw [Function.iterate_succ_apply', st_20]
  exact step_eq_list p_20 (by decide)
private theorem st_22 : (step^[22]) (1, {1}, 0) = (164, ([164, 85, 12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 22) := by
  rw [Function.iterate_succ_apply', st_21]
  exact step_eq_list p_21 (by decide)
private theorem st_23 : (step^[23]) (1, {1}, 0) = (81, ([81, 164, 85, 12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 23) := by
  rw [Function.iterate_succ_apply', st_22]
  exact step_eq_list p_22 (by decide)
private theorem st_24 : (step^[24]) (1, {1}, 0) = (170, ([170, 81, 164, 85, 12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 24) := by
  rw [Function.iterate_succ_apply', st_23]
  exact step_eq_list p_23 (by decide)
private theorem st_25 : (step^[25]) (1, {1}, 0) = (73, ([73, 170, 81, 164, 85, 12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 25) := by
  rw [Function.iterate_succ_apply', st_24]
  exact step_eq_list p_24 (by decide)
private theorem st_26 : (step^[26]) (1, {1}, 0) = (174, ([174, 73, 170, 81, 164, 85, 12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 26) := by
  rw [Function.iterate_succ_apply', st_25]
  exact step_eq_list p_25 (by decide)
private theorem st_27 : (step^[27]) (1, {1}, 0) = (277, ([277, 174, 73, 170, 81, 164, 85, 12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 27) := by
  rw [Function.iterate_succ_apply', st_26]
  exact step_eq_list p_26 (by decide)
private theorem st_28 : (step^[28]) (1, {1}, 0) = (384, ([384, 277, 174, 73, 170, 81, 164, 85, 12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 28) := by
  rw [Function.iterate_succ_apply', st_27]
  exact step_eq_list p_27 (by decide)
private theorem st_29 : (step^[29]) (1, {1}, 0) = (275, ([275, 384, 277, 174, 73, 170, 81, 164, 85, 12, 83, 16, 77, 18, 71, 24, 67, 26, 63, 32, 61, 38, 19, 2, 15, 4, 11, 6, 3, 1] : List ℕ).toFinset, 29) := by
  rw [Function.iterate_succ_apply', st_28]
  exact step_eq_list p_28 (by decide)

private def first30 : List ℕ :=
  [1, 3, 6, 11, 4, 15, 2, 19, 38, 61, 32, 63, 26, 67, 24, 71, 18, 77, 16, 83, 12, 85, 164, 81, 170, 73, 174, 277, 384, 275]

private theorem forall_mem_insert_step {a : ℕ} {s : Finset ℕ} {P : ℕ → Prop}
    (ha : P a) (hs : ∀ m ∈ s, P m) : ∀ m ∈ insert a s, P m := by
  intro m hm
  rcases Finset.mem_insert.mp hm with rfl | hms
  · exact ha
  · exact hs m hms

private theorem listed_not_mem_first30 : ∀ m ∈ listed, m ∉ first30 := by
  unfold listed
  repeat refine forall_mem_insert_step (by decide) ?_
  intro m hm
  rw [Finset.mem_singleton.mp hm]
  decide

private theorem cald_mem_first30 (k : ℕ) (h1 : 1 ≤ k) (h30 : k ≤ 30) :
    cald k ∈ first30 := by
  interval_cases k
  · unfold cald; rw [show 1 - 1 = 0 by decide, st_0]; decide
  · unfold cald; rw [show 2 - 1 = 1 by decide, st_1]; decide
  · unfold cald; rw [show 3 - 1 = 2 by decide, st_2]; decide
  · unfold cald; rw [show 4 - 1 = 3 by decide, st_3]; decide
  · unfold cald; rw [show 5 - 1 = 4 by decide, st_4]; decide
  · unfold cald; rw [show 6 - 1 = 5 by decide, st_5]; decide
  · unfold cald; rw [show 7 - 1 = 6 by decide, st_6]; decide
  · unfold cald; rw [show 8 - 1 = 7 by decide, st_7]; decide
  · unfold cald; rw [show 9 - 1 = 8 by decide, st_8]; decide
  · unfold cald; rw [show 10 - 1 = 9 by decide, st_9]; decide
  · unfold cald; rw [show 11 - 1 = 10 by decide, st_10]; decide
  · unfold cald; rw [show 12 - 1 = 11 by decide, st_11]; decide
  · unfold cald; rw [show 13 - 1 = 12 by decide, st_12]; decide
  · unfold cald; rw [show 14 - 1 = 13 by decide, st_13]; decide
  · unfold cald; rw [show 15 - 1 = 14 by decide, st_14]; decide
  · unfold cald; rw [show 16 - 1 = 15 by decide, st_15]; decide
  · unfold cald; rw [show 17 - 1 = 16 by decide, st_16]; decide
  · unfold cald; rw [show 18 - 1 = 17 by decide, st_17]; decide
  · unfold cald; rw [show 19 - 1 = 18 by decide, st_18]; decide
  · unfold cald; rw [show 20 - 1 = 19 by decide, st_19]; decide
  · unfold cald; rw [show 21 - 1 = 20 by decide, st_20]; decide
  · unfold cald; rw [show 22 - 1 = 21 by decide, st_21]; decide
  · unfold cald; rw [show 23 - 1 = 22 by decide, st_22]; decide
  · unfold cald; rw [show 24 - 1 = 23 by decide, st_23]; decide
  · unfold cald; rw [show 25 - 1 = 24 by decide, st_24]; decide
  · unfold cald; rw [show 26 - 1 = 25 by decide, st_25]; decide
  · unfold cald; rw [show 27 - 1 = 26 by decide, st_26]; decide
  · unfold cald; rw [show 28 - 1 = 27 by decide, st_27]; decide
  · unfold cald; rw [show 29 - 1 = 28 by decide, st_28]; decide
  · unfold cald; rw [show 30 - 1 = 29 by decide, st_29]; decide

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111339.main := by
  intro h1 h2 m hm k hk
  by_cases h30 : k ≤ 30
  · intro heq
    exact listed_not_mem_first30 m hm (heq ▸ cald_mem_first30 k hk h30)
  by_cases hbig : k ≤ 1000000
  · exact h1 m hm k (by omega) hbig
  · exact h2 m hm k (by omega)

end OMA.R_oeis_a111339_R1
