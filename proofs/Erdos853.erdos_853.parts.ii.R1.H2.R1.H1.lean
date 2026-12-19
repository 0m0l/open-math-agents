import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1
import Mathlib

/-!
# Step `Erdos853.erdos_853.parts.ii.R1.H2.R1.H1`

Take `M = ⌈C⌉₊`. Since `n < 2 ^ (Nat.log 2 n + 1)` and `log 2 < 1`,
`Real.log n ≤ Nat.log 2 n + 1`, so `C log n ≤ M (Nat.log 2 n + 1) ≤ g`.
-/

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H1 := by
  intro h C
  obtain ⟨N, hN⟩ := h ⌈C⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  intro g hg0 hge hnew hall
  have hb := hN n hn hg0 hge hnew hall
  have hlog : Real.log n ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h2 : Real.log n < Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
        Real.log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast h1)
      rw [Real.log_pow] at h2
      have h3 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h4 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at h2 h4 ⊢
      nlinarith
  have hC : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hb' : ((⌈C⌉₊ * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast hb
  push_cast at hb'
  calc C * Real.log n ≤ (⌈C⌉₊ : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hC hlog0
    _ ≤ (⌈C⌉₊ : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ g := by push_cast; exact hb'
