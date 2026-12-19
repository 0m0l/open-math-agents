import OMAStatements.S_mo_377690

-- Problem: Spectral Poincaré inequality via orthonormal eigenbasis (MathOverflow 377690)
-- Upstream: statements/mo-377690.lean (declaration OMA.S_mo_377690.main)
-- Credit: @yhay81

open OMA.S_mo_377690 in
theorem OMA.solution : type_of% @OMA.S_mo_377690.main := by
  intro H _ _ _ b lam hlam0 hlam
  constructor
  · intro f hf0 hsum
    have hparseval : HasSum (fun k : ℕ => (inner ℝ (b k) f) ^ 2) (‖f‖ ^ 2) := by
      have h := b.hasSum_inner_mul_inner f f
      rw [real_inner_self_eq_norm_sq] at h
      have hfun : (fun k : ℕ => inner ℝ f (b k) * inner ℝ (b k) f) =
          fun k : ℕ => (inner ℝ (b k) f) ^ 2 :=
        funext fun k => by rw [sq, real_inner_comm (b k) f]
      rwa [hfun] at h
    have hmul : HasSum (fun k : ℕ => lam 1 * (inner ℝ (b k) f) ^ 2) (lam 1 * ‖f‖ ^ 2) :=
      hparseval.mul_left (lam 1)
    rw [← hmul.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) hmul.summable hsum
    cases k with
    | zero =>
      simp [hf0]
    | succ m =>
      exact mul_le_mul_of_nonneg_right (hlam (m + 1) (Nat.succ_le_succ (Nat.zero_le m)))
        (sq_nonneg _)
  · have horth := b.orthonormal
    have hnorm1 : ‖b 1‖ = 1 := horth.1 1
    rw [hnorm1, one_pow, mul_one]
    rw [tsum_eq_single 1]
    · rw [real_inner_self_eq_norm_sq, hnorm1, one_pow, one_pow, mul_one]
    · intro k hk
      rw [horth.2 hk, zero_pow two_ne_zero, mul_zero]
