import OMAReductions.R_oeis_a131280_R2_H2_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators
open OMA.R_oeis_a131280_R2_H2_R1

private def oct (n : ℕ) := n * (2 * n ^ 2 + 1) / 3
private def repOct (k n : ℕ) : Prop := ∃ f : Fin k → ℕ, ∑ i, oct (f i) = n

private def spread (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => spread a k ||| (a <<< oct (k+1))

private def bits (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => spread (bits k j) k

private theorem spread_sound (a k n : ℕ) (h : (spread a k).testBit n = true) :
    ∃ x m : ℕ, a.testBit m = true ∧ oct x + m = n := by
  induction k with
  | zero => exact ⟨0, n, h, by simp [oct]⟩
  | succ k ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨k+1, n - oct (k+1), h.2, Nat.add_sub_of_le h.1⟩

private theorem sound (k j n : ℕ) (h : (bits k j).testBit n = true) : repOct j n := by
  induction j generalizing n with
  | zero =>
    have hn : n = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨fun _ => 0, by simp [hn]⟩
  | succ j ih =>
    rw [bits] at h
    obtain ⟨x, m, hm, he⟩ := spread_sound _ _ _ h
    obtain ⟨f, hf⟩ := ih m hm
    refine ⟨Fin.cons x f, ?_⟩
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hf] using he
private theorem mask_sound (a L U n : ℕ) (hl : L ≤ n) (hu : n ≤ U)
    (h : (a >>> L) &&& ((1 <<< (U+1-L))-1) = ((1 <<< (U+1-L))-1)) :
    a.testBit n = true := by
  have he := congrArg (fun x : ℕ => x.testBit (n-L)) h
  have hi : n-L < U+1-L := by omega
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true, Nat.add_sub_of_le hl] at he
  exact he

/-- The closed computation is a single mask comparison on the fivefold sumset. -/
private theorem interval_mask :
    (bits 128 5 >>> 11580) &&& ((1 <<< (3863153+1-11580))-1) =
    ((1 <<< (3863153+1-11580))-1) := by
  decide +kernel

private theorem five (n : ℕ) (hl : 11580 ≤ n) (hu : n ≤ 3863153) : repOct 5 n :=
  sound 128 5 n (mask_sound _ _ _ n hl hu interval_mask)

theorem OMA.solution : OMA.R_oeis_a131280_R2_H2_R1.H1 :=
  five
