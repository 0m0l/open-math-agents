import OMAStatements.S_mo_187527
import Mathlib.Algebra.Order.Archimedean.Basic

open OMA.S_mo_187527

theorem OMA.solution : type_of% @OMA.S_mo_187527.main := by
  intro E _ _ φ h₁ h₂
  have inner (n : ℕ) (ξ : E) (h : ‖ξ‖ ≤ (2 : ℝ) ^ n) :
      φ (((2 : ℝ) ^ (-(n : ℤ))) • ξ) = 1 := by
    apply h₁
    rw [norm_smul, zpow_neg, zpow_natCast, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact h
  have outer (n : ℕ) (ξ : E) (h : (2 : ℝ) ^ (n + 1) ≤ ‖ξ‖) :
      φ (((2 : ℝ) ^ (-(n : ℤ))) • ξ) = 0 := by
    apply h₂
    rw [norm_smul, zpow_neg, zpow_natCast, Real.norm_of_nonneg (by positivity),
      le_inv_mul_iff₀ (by positivity), ← pow_succ]
    exact h
  have support (j : ℕ) (ξ : E)
      (h : ‖ξ‖ ≤ (2 : ℝ) ^ j ∨ (2 : ℝ) ^ (j + 2) ≤ ‖ξ‖) :
      dyadicPiece φ (j + 1) ξ = 0 := by
    rw [dyadicPiece, ← Nat.cast_succ]
    rcases h with h | h
    · rw [inner (j + 1) ξ (h.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ j))),
        inner j ξ h, sub_self]
    · rw [outer (j + 1) ξ h,
        outer j ξ ((pow_le_pow_right₀ one_le_two (Nat.le_succ (j + 1))).trans h),
        sub_self]
  have partial_sum (N : ℕ) (ξ : E) :
      ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ =
        φ (((2 : ℝ) ^ (-(N : ℤ))) • ξ) := by
    induction N with
    | zero => simp [dyadicPiece]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, dyadicPiece, Nat.cast_succ, add_comm, sub_add_cancel]
  refine ⟨support, partial_sum, ?_⟩
  intro ξ
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ one_lt_two
  have hs : HasSum (fun k => dyadicPiece φ k ξ) 1 := by
    have heq : ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ = 1 :=
      (partial_sum N ξ).trans (inner N ξ hN.le)
    rw [← heq]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    cases k with
    | zero => exact (Nat.not_succ_le_zero N hk).elim
    | succ j =>
      exact support j ξ (Or.inl (hN.le.trans
        (pow_le_pow_right₀ one_le_two (Nat.le_of_succ_le_succ hk))))
  exact ⟨hs, hs.tsum_eq⟩
