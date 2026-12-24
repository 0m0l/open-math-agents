import OMAReductions.R_oeis_a036462_R1
import Mathlib.Data.Nat.Digits.Defs

-- Credit: @KOTATOYADA
namespace OMA.R_oeis_a036462_R1_H1_R1
open OMA.S_oeis_a036462

/-- Remaining finite check through the reference computation's cutoff. -/
def H1 : Prop := ∀ n : ℕ, 600 ≤ n → n ≤ 40000 → ∀ z ∈ listed, 19 * z ≤ 12 * n → zeros n ≠ z

/-- Exclusion beyond the reference computation. -/
def H2 : Prop := ∀ n : ℕ, 40000 < n → zeros n ∉ listed

-- Divide by three until the quotient vanishes. No leading zeros are counted.
private lemma count_correct (f x : ℕ) (hx : x < 3 ^ f) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ r a => if a = 0 then 0 else r (a / 3) + (if a % 3 = 0 then 1 else 0)) f x =
      (Nat.digits 3 x).count 0 := by
  induction f generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    simp
  | succ f ih =>
    by_cases h : x = 0
    · subst x
      simp
    have lt : x / 3 < 3 ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 3)]
      simpa [pow_succ] using hx
    rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero h), List.count_cons]
    simp [h, ih (x / 3) lt]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma block (b : ℕ)
    (ok : (List.range 20).all (fun i =>
      !(listed.contains (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun _ r a => if a = 0 then 0 else r (a / 3) + (if a % 3 = 0 then 1 else 0))
        (b+i+1) (2^(b+i))))) = true) :
    ∀ n : ℕ, b ≤ n → n < b + 20 → zeros n ∉ listed := by
  intro n lo hi
  have t := List.all_eq_true.mp ok (n-b) (List.mem_range.mpr (by omega))
  have lt : 2^n < (3:ℕ)^(n+1) := by
    have h := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
    have p : 0 < (3:ℕ)^n := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega
  rw [Nat.add_sub_of_le lo, count_correct _ _ lt] at t
  simpa [zeros] using t

private lemma lower (x : ℕ) (hx : 0 < x) :
    3 ^ (Nat.digits 3 x).count 0 ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [Nat.digits_of_two_le_of_pos (by decide) hx, List.count_cons]
    by_cases h : x % 3 = 0
    · simp [h, pow_succ]
      have hl := ih (x / 3) (Nat.div_lt_self hx (by decide)) (by omega)
      omega
    · simp [h]
      by_cases hq : x / 3 = 0
      · simp [hq]; omega
      · exact (ih (x / 3) (Nat.div_lt_self hx (by decide)) (by omega)).trans (Nat.div_le_self _ _)

lemma density_bound (n : ℕ) : 19 * zeros n ≤ 12 * n := by
  apply Nat.le_of_not_gt
  intro bad
  have h : 3 ^ (19 * zeros n) ≤ (3 : ℕ) ^ (12 * n) := by
    rw [Nat.mul_comm 19, pow_mul, pow_mul]
    calc
      _ ≤ (2 ^ n) ^ 19 := Nat.pow_le_pow_left (lower _ (Nat.pow_pos (by decide : 0 < 2))) _
      _ = (2 ^ 19) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n]
      _ ≤ _ := Nat.pow_le_pow_left (by decide : 2 ^ 19 ≤ (3:ℕ) ^ 12) _
  exact (Nat.not_lt.mpr h) (Nat.pow_lt_pow_right (by decide) bad)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test0 : ∀ n : ℕ, 0 ≤ n → n < 0 + 20 → zeros n ∉ listed :=
  block 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test1 : ∀ n : ℕ, 20 ≤ n → n < 20 + 20 → zeros n ∉ listed :=
  block 20 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test2 : ∀ n : ℕ, 40 ≤ n → n < 40 + 20 → zeros n ∉ listed :=
  block 40 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test3 : ∀ n : ℕ, 60 ≤ n → n < 60 + 20 → zeros n ∉ listed :=
  block 60 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test4 : ∀ n : ℕ, 80 ≤ n → n < 80 + 20 → zeros n ∉ listed :=
  block 80 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test5 : ∀ n : ℕ, 100 ≤ n → n < 100 + 20 → zeros n ∉ listed :=
  block 100 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test6 : ∀ n : ℕ, 120 ≤ n → n < 120 + 20 → zeros n ∉ listed :=
  block 120 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test7 : ∀ n : ℕ, 140 ≤ n → n < 140 + 20 → zeros n ∉ listed :=
  block 140 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test8 : ∀ n : ℕ, 160 ≤ n → n < 160 + 20 → zeros n ∉ listed :=
  block 160 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test9 : ∀ n : ℕ, 180 ≤ n → n < 180 + 20 → zeros n ∉ listed :=
  block 180 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test10 : ∀ n : ℕ, 200 ≤ n → n < 200 + 20 → zeros n ∉ listed :=
  block 200 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test11 : ∀ n : ℕ, 220 ≤ n → n < 220 + 20 → zeros n ∉ listed :=
  block 220 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test12 : ∀ n : ℕ, 240 ≤ n → n < 240 + 20 → zeros n ∉ listed :=
  block 240 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test13 : ∀ n : ℕ, 260 ≤ n → n < 260 + 20 → zeros n ∉ listed :=
  block 260 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test14 : ∀ n : ℕ, 280 ≤ n → n < 280 + 20 → zeros n ∉ listed :=
  block 280 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test15 : ∀ n : ℕ, 300 ≤ n → n < 300 + 20 → zeros n ∉ listed :=
  block 300 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test16 : ∀ n : ℕ, 320 ≤ n → n < 320 + 20 → zeros n ∉ listed :=
  block 320 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test17 : ∀ n : ℕ, 340 ≤ n → n < 340 + 20 → zeros n ∉ listed :=
  block 340 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test18 : ∀ n : ℕ, 360 ≤ n → n < 360 + 20 → zeros n ∉ listed :=
  block 360 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test19 : ∀ n : ℕ, 380 ≤ n → n < 380 + 20 → zeros n ∉ listed :=
  block 380 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test20 : ∀ n : ℕ, 400 ≤ n → n < 400 + 20 → zeros n ∉ listed :=
  block 400 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test21 : ∀ n : ℕ, 420 ≤ n → n < 420 + 20 → zeros n ∉ listed :=
  block 420 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test22 : ∀ n : ℕ, 440 ≤ n → n < 440 + 20 → zeros n ∉ listed :=
  block 440 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test23 : ∀ n : ℕ, 460 ≤ n → n < 460 + 20 → zeros n ∉ listed :=
  block 460 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test24 : ∀ n : ℕ, 480 ≤ n → n < 480 + 20 → zeros n ∉ listed :=
  block 480 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test25 : ∀ n : ℕ, 500 ≤ n → n < 500 + 20 → zeros n ∉ listed :=
  block 500 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test26 : ∀ n : ℕ, 520 ≤ n → n < 520 + 20 → zeros n ∉ listed :=
  block 520 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test27 : ∀ n : ℕ, 540 ≤ n → n < 540 + 20 → zeros n ∉ listed :=
  block 540 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test28 : ∀ n : ℕ, 560 ≤ n → n < 560 + 20 → zeros n ∉ listed :=
  block 560 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma test29 : ∀ n : ℕ, 580 ≤ n → n < 580 + 20 → zeros n ∉ listed :=
  block 580 (by decide +kernel)

lemma prefix_checked (n : ℕ) (hn : n < 600) : zeros n ∉ listed := by
  by_cases h0 : n < 20
  · exact test0 n (by omega) h0
  by_cases h1 : n < 40
  · exact test1 n (by omega) h1
  by_cases h2 : n < 60
  · exact test2 n (by omega) h2
  by_cases h3 : n < 80
  · exact test3 n (by omega) h3
  by_cases h4 : n < 100
  · exact test4 n (by omega) h4
  by_cases h5 : n < 120
  · exact test5 n (by omega) h5
  by_cases h6 : n < 140
  · exact test6 n (by omega) h6
  by_cases h7 : n < 160
  · exact test7 n (by omega) h7
  by_cases h8 : n < 180
  · exact test8 n (by omega) h8
  by_cases h9 : n < 200
  · exact test9 n (by omega) h9
  by_cases h10 : n < 220
  · exact test10 n (by omega) h10
  by_cases h11 : n < 240
  · exact test11 n (by omega) h11
  by_cases h12 : n < 260
  · exact test12 n (by omega) h12
  by_cases h13 : n < 280
  · exact test13 n (by omega) h13
  by_cases h14 : n < 300
  · exact test14 n (by omega) h14
  by_cases h15 : n < 320
  · exact test15 n (by omega) h15
  by_cases h16 : n < 340
  · exact test16 n (by omega) h16
  by_cases h17 : n < 360
  · exact test17 n (by omega) h17
  by_cases h18 : n < 380
  · exact test18 n (by omega) h18
  by_cases h19 : n < 400
  · exact test19 n (by omega) h19
  by_cases h20 : n < 420
  · exact test20 n (by omega) h20
  by_cases h21 : n < 440
  · exact test21 n (by omega) h21
  by_cases h22 : n < 460
  · exact test22 n (by omega) h22
  by_cases h23 : n < 480
  · exact test23 n (by omega) h23
  by_cases h24 : n < 500
  · exact test24 n (by omega) h24
  by_cases h25 : n < 520
  · exact test25 n (by omega) h25
  by_cases h26 : n < 540
  · exact test26 n (by omega) h26
  by_cases h27 : n < 560
  · exact test27 n (by omega) h27
  by_cases h28 : n < 580
  · exact test28 n (by omega) h28
  exact test29 n (by omega) hn

theorem main : H1 → H2 → OMA.R_oeis_a036462_R1.H1 := by
  intro mid tail z hz n he
  subst z
  by_cases small : n < 600
  · exact prefix_checked n small hz
  by_cases m : n ≤ 40000
  · exact mid n (by omega) m _ hz (density_bound n) rfl
  exact tail n (by omega) hz

end OMA.R_oeis_a036462_R1_H1_R1

