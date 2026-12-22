import OMAStatements.S_mo_489476
import Mathlib

-- Problem: sums of few shifted monomials (MathOverflow 489476)
-- Upstream: formal-conjectures statements/mo-489476.lean (declaration OMA.S_mo_489476.main)
-- Credit: @yhay81
-- Induction on m with all coefficients from 2m on vanishing: one shifted monomial kills
-- coefficients 2m+1 and 2m (a (X + b/((2m+1)a))^(2m+1), or b X^(2m) when a = 0).

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_489476.main := by
  refine ⟨by ring, fun P => ?_⟩
  have hP k (hk : 2 * ((P.natDegree + 2) / 2) ≤ k) : P.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  generalize (P.natDegree + 2) / 2 = m at hP ⊢
  induction m generalizing P with
  | zero => exact ⟨[], le_rfl, by ext k; simp [hP]⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ : ∃ t : ℝ × ℝ × ℕ, ∀ k, 2 * m ≤ k → (P - C t.1 * (X - C t.2.1) ^ t.2.2).coeff k = 0 := by
      refine if ha : P.coeff (2 * m + 1) = 0 then ⟨(P.coeff (2 * m), 0, 2 * m), fun k hk => ?_⟩ else ⟨(P.coeff (2 * m + 1), -(P.coeff (2 * m) / ((2 * m + 1) * P.coeff (2 * m + 1))), 2 * m + 1), fun k hk => ?_⟩
      all_goals obtain rfl | rfl | ⟨hk, _⟩ : k = 2 * m ∨ k = 2 * m + 1 ∨ 2 * (m + 1) ≤ k ∧ 2 * m + 1 < k := by omega
      all_goals simp [coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt, *]
      · omega
      · field_simp; ring
    obtain ⟨L, hL, e⟩ := ih _ ht
    exact ⟨t :: L, by simpa, by simp [← e]⟩
