import OMAReductions.R_oeis_a130694_R1

/-!
A ten-bit mask records the digits actually seen in the first 120
least-significant decimal places of each power. The mask is checked
in disjoint blocks. Counting below 169 is exact because those powers
have fewer than 120 digits.

The statement and cutoff are due to the A130694 formalization and the
reduction by @LordMike. @HyperRamzey independently reported the finite
observations on the desk. The mask computation and its connection to
the registered digit predicate are checked here by Lean.
-/

namespace DigitCoverage

-- Each bit records one of the ten decimal digits. Stop at zero so that
-- a leading zero cannot contribute a spurious digit.
private def digitMask : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0 else (2 ^ (n % 10)) ||| digitMask fuel (n / 10)

private def accepts (k : Nat) : Bool := digitMask 120 (2 ^ k) == 1023

private def intervalCheck (start len : Nat) : Bool :=
  (List.range len).all fun j => accepts (start + j)

private theorem bit_spec (fuel n d : ℕ) :
    (digitMask fuel n).testBit d = true ↔ d ∈ (Nat.digits 10 n).take fuel := by
  induction fuel generalizing n with
  | zero => simp [digitMask]
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [hn, digitMask]
    · rw [Nat.digits_eq_cons_digits_div (show 1 < 10 by decide) hn]
      simp [digitMask, hn, Nat.testBit_two_pow, ih, eq_comm (a := d)]

private theorem mask_complete (fuel n : ℕ) :
    digitMask fuel n = 1023 ↔ ∀ d : ℕ, d < 10 → d ∈ (Nat.digits 10 n).take fuel := by
  change digitMask fuel n = 2 ^ 10 - 1 ↔ _
  constructor
  · intro hm d hd
    apply (bit_spec fuel n d).mp
    rw [hm, Nat.testBit_two_pow_sub_one, decide_eq_true hd]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro d
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hd : d < 10
    · rw [decide_eq_true hd]
      exact (bit_spec fuel n d).mpr (h d hd)
    · have hnot : (digitMask fuel n).testBit d ≠ true := by
        intro hb
        exact hd (Nat.digits_lt_base (by decide)
          (List.mem_of_mem_take ((bit_spec fuel n d).mp hb)))
      cases hb : (digitMask fuel n).testBit d <;> simp_all

open OMA.S_oeis_a130694

private theorem covers {k : ℕ} (h : accepts k = true) : P k := by
  have hm : digitMask 120 (2 ^ k) = 1023 := by simpa [accepts] using h
  intro d hd
  exact List.mem_of_mem_take ((mask_complete _ _).mp hm d hd)

private theorem accepts_small {k : ℕ} (hk : k < 169) : accepts k = true ↔ P k := by
  refine ⟨covers, ?_⟩
  intro h
  have hlen : (Nat.digits 10 (2 ^ k)).length ≤ 120 :=
    (Nat.digits_length_le_iff (by decide) _).mpr
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 169 by omega)).trans_lt (by decide))
  have hm : digitMask 120 (2 ^ k) = 1023 := by
    apply (mask_complete _ _).mpr
    rw [List.take_of_length_le hlen]
    exact h
  simp [accepts, hm]

private theorem acceptsWithin {start len k : ℕ} (h : intervalCheck start len = true)
    (hlo : start ≤ k) (hhi : k < start + len) : accepts k = true := by
  have hall : (List.range len).all (fun j => accepts (start + j)) = true := h
  have hj : k - start ∈ List.range len := List.mem_range.mpr (by omega)
  simpa only [Nat.add_sub_of_le hlo] using List.all_eq_true.mp hall (k - start) hj

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smallCount : Nat.count (fun k => accepts k = true) 169 = 77 := by decide +kernel

private def blockStart (q : ℕ) : ℕ := 169 + 512 * q
private def blockLen (q : ℕ) : ℕ := min 512 (10001 - blockStart q)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_0 : intervalCheck (blockStart 0) (blockLen 0) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_1 : intervalCheck (blockStart 1) (blockLen 1) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_2 : intervalCheck (blockStart 2) (blockLen 2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_3 : intervalCheck (blockStart 3) (blockLen 3) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_4 : intervalCheck (blockStart 4) (blockLen 4) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_5 : intervalCheck (blockStart 5) (blockLen 5) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_6 : intervalCheck (blockStart 6) (blockLen 6) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_7 : intervalCheck (blockStart 7) (blockLen 7) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_8 : intervalCheck (blockStart 8) (blockLen 8) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_9 : intervalCheck (blockStart 9) (blockLen 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_10 : intervalCheck (blockStart 10) (blockLen 10) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_11 : intervalCheck (blockStart 11) (blockLen 11) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_12 : intervalCheck (blockStart 12) (blockLen 12) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_13 : intervalCheck (blockStart 13) (blockLen 13) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_14 : intervalCheck (blockStart 14) (blockLen 14) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_15 : intervalCheck (blockStart 15) (blockLen 15) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_16 : intervalCheck (blockStart 16) (blockLen 16) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_17 : intervalCheck (blockStart 17) (blockLen 17) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_18 : intervalCheck (blockStart 18) (blockLen 18) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block_19 : intervalCheck (blockStart 19) (blockLen 19) = true := by
  decide +kernel

private theorem checkBlocks {q : ℕ} (hq : q < 20) :
    intervalCheck (blockStart q) (blockLen q) = true := by
  interval_cases q
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19

private theorem coversInterval (k : ℕ) (hlo : 169 ≤ k) (hhi : k ≤ 10000) : P k := by
  let q := (k - 169) / 512
  have hq : q < 20 := by dsimp [q]; omega
  apply covers
  refine acceptsWithin (checkBlocks hq) ?_ ?_
  · dsimp [blockStart, q]
    omega
  · dsimp [blockLen, blockStart, q]
    omega

end DigitCoverage

theorem OMA.solution : OMA.R_oeis_a130694_R1.H1 := by
  classical
  constructor
  · rw [Nat.count_eq_card_filter_range]
    have h : ((Finset.range 169).filter OMA.S_oeis_a130694.P) =
        (Finset.range 169).filter (fun k => DigitCoverage.accepts k = true) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right (fun hk => (DigitCoverage.accepts_small hk).symm)
    rw [h, ← Nat.count_eq_card_filter_range]
    exact DigitCoverage.smallCount
  · exact DigitCoverage.coversInterval
