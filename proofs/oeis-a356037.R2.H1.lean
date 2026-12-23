import OMAReductions.R_oeis_a356037_R2
import Mathlib

/-!
Adding a tetrahedral summand translates the set of attainable sums by its value.
In a bitset, translation is a left shift, and a slice of all ones certifies
coverage of the corresponding interval.
-/

namespace OMA.R_oeis_a356037_R2

private def tetrahedral (k : ℕ) : ℕ :=
  k * (k - 1) / 2 * (k - 2) / 3

private theorem tetrahedral_eq_choose (k : ℕ) : tetrahedral k = k.choose 3 := by
  have h₂ : k.choose 2 * 2 = k * (k - 1) := by
    simpa using Nat.choose_succ_right_eq k 1
  have h₃ : k.choose 3 * 3 = k.choose 2 * (k - 2) :=
    Nat.choose_succ_right_eq k 2
  unfold tetrahedral
  rw [← h₂, Nat.mul_div_cancel _ (by decide : 0 < 2), ← h₃]
  omega

private def lowMask (width : ℕ) : ℕ := (1 <<< width) - 1

/-- Restrict the shifted bitset to the interval `[start, start + width)` and reindex at zero. -/
private def shiftedSlice (bits offset start width : ℕ) : ℕ :=
  if offset ≤ start then
    (bits >>> (start - offset)) &&& lowMask width
  else
    (bits &&& lowMask (width - (offset - start))) <<< (offset - start)

private theorem shiftedSlice_sound {bits offset start width i : ℕ}
    (h : (shiftedSlice bits offset start width).testBit i = true) :
    offset ≤ start + i ∧ bits.testBit (start + i - offset) = true := by
  unfold shiftedSlice at h
  split at h
  next hle =>
    rw [Nat.testBit_land, Bool.and_eq_true, Nat.testBit_shiftRight] at h
    have heq : start + i - offset = (start - offset) + i := by omega
    exact ⟨by omega, heq ▸ h.1⟩
  next hgt =>
    simp only [Nat.testBit_shiftLeft, Nat.testBit_land, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, hbit, _⟩ := h
    have heq : start + i - offset = i - (offset - start) := by omega
    exact ⟨by omega, heq ▸ hbit⟩

-- This union of shifted bitsets adapts @Genbox's proof of
-- PollocksConjecture.pollock_tetrahedral.ncard_exceptions.
private def extendMask (bits start width : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => extendMask bits start width k ||| shiftedSlice bits (tetrahedral k) start width

private theorem extendMask_bit {bits start width i : ℕ} (bound : ℕ)
    (h : (extendMask bits start width bound).testBit i = true) :
    ∃ k : ℕ, k.choose 3 ≤ start + i ∧ bits.testBit (start + i - k.choose 3) = true := by
  induction bound with
  | zero => simp [extendMask] at h
  | succ k ih =>
    rw [extendMask, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · exact ⟨k, by simpa only [tetrahedral_eq_choose] using shiftedSlice_sound h⟩

private theorem extendMask_sound {bits start width i : ℕ} (bound m : ℕ)
    (hb : ∀ n, bits.testBit n = true → ∃ v : Fin m → ℕ, ∑ j, (v j).choose 3 = n)
    (h : (extendMask bits start width bound).testBit i = true) :
    ∃ v : Fin (m + 1) → ℕ, ∑ j, (v j).choose 3 = start + i := by
  obtain ⟨k, hk, hk'⟩ := extendMask_bit bound h
  obtain ⟨v, hv⟩ := hb _ hk'
  refine ⟨Fin.cons k v, ?_⟩
  rw [Fin.sum_univ_succ]
  change k.choose 3 + ∑ j, (v j).choose 3 = start + i
  rw [hv, Nat.add_sub_of_le hk]

/-- Start with the empty sum, then add a tetrahedral term with index below `bound` at each
step and keep totals below `cutoff`. -/
private def sumMask (bound cutoff : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => extendMask (sumMask bound cutoff m) 0 cutoff bound

private theorem sumMask_sound (bound cutoff m n : ℕ)
    (h : (sumMask bound cutoff m).testBit n = true) :
    ∃ v : Fin m → ℕ, ∑ i, (v i).choose 3 = n := by
  induction m generalizing n with
  | zero =>
    change (1 : ℕ).testBit n = true at h
    have hn : n = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨Fin.elim0, by simp [hn]⟩
  | succ m ih =>
    rw [sumMask] at h
    simpa only [Nat.zero_add] using extendMask_sound bound m ih h

private theorem fullMask_bit {bits width i : ℕ} (h : bits = lowMask width) (hi : i < width) :
    bits.testBit i = true := by
  rw [h, lowMask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem initialMask : sumMask 129 343868 5 = lowMask 343868 := by
  decide +kernel

/-- A slice of four-term sums in which three of the terms total less than 6,250,000. -/
private def bandMask (start width : ℕ) : ℕ :=
  extendMask (sumMask 336 6250000 3) start width 533

private theorem band_of_mask {start width n : ℕ} (h : bandMask start width = lowMask width)
    (hlo : start ≤ n) (hhi : n < start + width) :
    ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = n := by
  have hbit := fullMask_bit h (show n - start < width by omega)
  unfold bandMask at hbit
  obtain ⟨v, hv⟩ := extendMask_sound 533 3 (sumMask_sound 336 6250000 3) hbit
  exact ⟨v, hv.trans (Nat.add_sub_of_le hlo)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem band_coverage (n : ℕ) (hlo : 343868 ≤ n) (hhi : n ≤ 25000000) :
    ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = n := by
  have hq : n / 4000000 < 7 := by omega
  interval_cases h : n / 4000000
  · exact band_of_mask (width := 3656132) (by decide +kernel) hlo (by omega)
  · exact band_of_mask (start := 4000000) (width := 4000000)
      (by decide +kernel) (by omega) (by omega)
  · exact band_of_mask (start := 8000000) (width := 4000000)
      (by decide +kernel) (by omega) (by omega)
  · exact band_of_mask (start := 12000000) (width := 4000000)
      (by decide +kernel) (by omega) (by omega)
  · exact band_of_mask (start := 16000000) (width := 4000000)
      (by decide +kernel) (by omega) (by omega)
  · exact band_of_mask (start := 20000000) (width := 4000000)
      (by decide +kernel) (by omega) (by omega)
  · exact band_of_mask (start := 24000000) (width := 1000001)
      (by decide +kernel) (by omega) (by omega)

end OMA.R_oeis_a356037_R2

open OMA.R_oeis_a356037_R2 in
theorem OMA.solution : OMA.R_oeis_a356037_R2.H1 := by
  constructor
  · intro n hn
    exact sumMask_sound 129 343868 5 n (fullMask_bit initialMask hn)
  · exact band_coverage
