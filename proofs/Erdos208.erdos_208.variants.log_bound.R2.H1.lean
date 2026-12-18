import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2
import Mathlib

-- READY step Erdos208.erdos_208.variants.log_bound.R2.H1 | PR 115325 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R2.H1 := by
  rintro ⟨C, N, hC⟩
  refine Asymptotics.IsBigO.of_bound (2 * C) (Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  have hab : Erdos208.erdos208.s n < Erdos208.erdos208.s (n + 1) := Nat.nth_strictMono
    (Nat.infinite_setOf_prime.mono fun p (hp : p.Prime) => hp.prime.squarefree) n.lt_succ_self
  have hR : (Erdos208.erdos208.s (n + 1) : ℝ) ≤ Erdos208.erdos208.s n + C * Nat.log 2 (Erdos208.erdos208.s n) :=
    mod_cast hC n hn
  set a := Erdos208.erdos208.s n
  have hL : (Nat.log 2 a : ℝ) ≤ 2 * Real.log a := by
    rcases a.eq_zero_or_pos with h0 | h0
    · simp [h0]
    have : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log a := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (mod_cast Nat.pow_log_le_self 2 h0.ne')
    nlinarith [Real.log_two_gt_d9, (Nat.log 2 a).cast_nonneg (α := ℝ)]
  rw [Real.norm_of_nonneg (by linarith [(Nat.cast_lt (α := ℝ)).2 hab]), Real.norm_of_nonneg (Real.log_natCast_nonneg a)]
  nlinarith [mul_le_mul_of_nonneg_left hL C.cast_nonneg]
