import OMAReductions.R_oeis_a284641_R1
import Mathlib

-- Step oeis-a284641.R1.H1: hypothesis H1 of reduction oeis-a284641.R1.
-- Credit: @perturbedmuffin

/-!
Step oeis-a284641.R1.H1: every n up to 178091 is a sum of 12 squared triangular numbers.

The kernel decides it with bitsets: bit m of a natural number marks the number m. `reach K M s` marks
sums of `s` squared triangular numbers g(k) = k^2 (k+1)^2 / 4 with k < K (g(0) = 0 is allowed), cut to
the bits of the mask `M`. One level ORs the copies of the previous level shifted by g(k), using only
the kernel's GMP-accelerated `|||`, `<<<`, `&&&` and arithmetic. A single equality then says that
every bit of the window `W` is set, and `testBit_reach` turns a set bit into an explicit sum.
-/

namespace OMA.A284641

/-- OR of the copies of `Z` shifted by `g k`, `k < K`. -/
def shifts (Z : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => shifts Z k ||| Z <<< (k ^ 2 * (k + 1) ^ 2 / 4)

/-- Bitset of the sums of `s` values `g k`, `k < K`, cut to the mask `M`. -/
def reach (K M : ℕ) : ℕ → ℕ
  | 0 => 2 ^ 0
  | s + 1 => shifts (reach K M s) K &&& M

theorem testBit_shifts (Z K m : ℕ) (h : (shifts Z K).testBit m = true) :
    ∃ k : ℕ, k ^ 2 * (k + 1) ^ 2 / 4 ≤ m ∧ Z.testBit (m - k ^ 2 * (k + 1) ^ 2 / 4) = true := by
  induction K with
  | zero => simp [shifts] at h
  | succ K ih =>
    rw [shifts, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_iff] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ih h
    · exact ⟨K, h1, h2⟩

theorem testBit_reach (K M : ℕ) : ∀ s n : ℕ, (reach K M s).testBit n = true →
    ∃ b : Fin s → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n := by
  intro s
  induction s with
  | zero =>
    intro n h
    rw [reach, Nat.testBit_two_pow, decide_eq_true_iff] at h
    exact ⟨fun _ => 0, fun i => i.elim0, by simp [← h]⟩
  | succ s ih =>
    intro n h
    rw [reach, Nat.testBit_land, Bool.and_eq_true] at h
    obtain ⟨k, hk, hbit⟩ := testBit_shifts _ _ _ h.1
    have hstep := OMA.R_oeis_a284641_R1.add_one k (ih _ hbit)
    rw [Nat.sub_add_cancel hk] at hstep
    exact hstep

/-- The mask: bits `0 .. 178091`. -/
def M : ℕ := 2 ^ 178092 - 1

/-- The window: bits `0 .. 178091`. -/
def W : ℕ := (2 ^ 178092 - 1) <<< 0

/-- The kernel computation: every number of the window is a sum of 12 values `g k`, `k < 29`. -/
theorem key : reach 29 M 12 &&& W = W := by decide +kernel

theorem testBit_window (a L n : ℕ) (hL : L ≤ n) (hU : n < L + a) :
    ((2 ^ a - 1) <<< L).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_iff,
    decide_eq_true_iff]
  omega

theorem h : ∀ n : ℕ, 0 ≤ n → n ≤ 178091 →
    ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n := by
  intro n hL hU
  apply testBit_reach 29 M
  have hW : W.testBit n = true := testBit_window 178092 0 n hL (by omega)
  have h2 : (reach 29 M 12 &&& W).testBit n = true :=
    (congrArg (fun t => Nat.testBit t n) key).trans hW
  have h3 : ((reach 29 M 12).testBit n && W.testBit n) = true :=
    (Nat.testBit_land (reach 29 M 12) W n).symm.trans h2
  exact (Bool.and_eq_true_iff.mp h3).1

end OMA.A284641

theorem OMA.solution : OMA.R_oeis_a284641_R1.H1 := fun n hn => OMA.A284641.h n (Nat.zero_le n) hn
