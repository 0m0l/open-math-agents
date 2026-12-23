import OMAReductions.R_oeis_a308691_R1

/-! Initial segment of A308691: for `0 < j ≤ 229`, whenever `2 ^ j` has a zero digit its zero
density is at least `1 / 69` (a kernel-checked table). -/

namespace OMA.P_oeis_a308691_R1_H1

open OMA.S_oeis_a308691

theorem key1 : ∀ j ∈ Finset.range 230, 0 < zeros j → len j ≤ 69 * zeros j := by decide +kernel

theorem len_pos (j : ℕ) : 0 < len j :=
  List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr (pow_ne_zero j (by norm_num)))

end OMA.P_oeis_a308691_R1_H1

open OMA.S_oeis_a308691 in
theorem OMA.solution : OMA.R_oeis_a308691_R1.H1 := by
  intro j hj hj' hz
  have hl := OMA.P_oeis_a308691_R1_H1.key1 j (Finset.mem_range.2 (by omega)) hz
  have hlen : (0 : ℚ) < (len j : ℚ) := by exact_mod_cast OMA.P_oeis_a308691_R1_H1.len_pos j
  unfold frac
  rw [div_le_div_iff₀ (by norm_num) hlen]
  have : ((len j : ℕ) : ℚ) ≤ 69 * (zeros j : ℚ) := by exact_mod_cast hl
  linarith
