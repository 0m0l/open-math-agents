import OMAReductions.R_oeis_a067182_R1_H1_R1_H2_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, the case q = 1, a finite check over r < 300.
-- A digit sum with explicit fuel, `ds k n`, agrees with `digitSum n` whenever n < 10 ^ k;
-- the kernel evaluates `ds 130` on F(r + 300) / 100 (at most 123 digits) for every r < 300.

namespace A067182H1

/-- Digit sum of `n` read off its last `k` decimal digits. -/
def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 10 + ds k (n / 10)

theorem ds_eq : ∀ (k n : ℕ), n < 10 ^ k → ds k n = OMA.S_oeis_a067182.digitSum n
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this
    simp [ds, OMA.S_oeis_a067182.digitSum]
  | k + 1, n, h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := ds_eq k 0 (by positivity)
      simp only [ds, Nat.zero_mod, Nat.zero_div, zero_add]
      rw [this]
    · have h2 : n / 10 < 10 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        calc n < 10 ^ (k + 1) := h
          _ = 10 ^ k * 10 := pow_succ 10 k
      simp only [ds]
      rw [ds_eq k (n / 10) h2]
      unfold OMA.S_oeis_a067182.digitSum
      rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]

/-- The check for one `r`. -/
def chk (r : ℕ) : Bool :=
  (r + 300 < 256) || (50 ≤ Nat.fib r % 100) ||
    ((Nat.fib (r + 300) / 100 < 10 ^ 130) &&
      (ds 130 (Nat.fib (r + 300) / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤ r + 300 + 92))

theorem all_chk : (List.range 300).all chk = true := by decide +kernel

end A067182H1

theorem OMA.solution : OMA.R_oeis_a067182_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a067182_R1_H1_R1_H2_R1.H1
  intro q r _ hr h256 hf hq
  subst hq
  have e : r + 300 * 1 = r + 300 := by omega
  rw [e] at h256 ⊢
  have h := List.all_eq_true.mp A067182H1.all_chk r (List.mem_range.mpr hr)
  simp only [A067182H1.chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨hlt, hle⟩
  · omega
  · omega
  · rw [← A067182H1.ds_eq 130 _ hlt]
    exact hle
