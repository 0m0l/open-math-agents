import OMAStatements.S_mo_256073
import Mathlib

namespace OMA.P_mo_256073
open OMA.S_mo_256073

lemma diagForm_eq (N : Nat) (d u w : Nat → Int) :
    diagForm N d u w = ∑ k ∈ Finset.range N, d k * u k * w k := by
  unfold diagForm
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp

lemma intFact_pos (k : Nat) : 0 < intFact k := by
  induction k with
  | zero => simp [intFact]
  | succ k ih => simp only [intFact]; positivity

end OMA.P_mo_256073

open OMA.S_mo_256073 OMA.P_mo_256073 in
/-- Direct computation of the brackets and Casimir; adjointness by shifting the truncated sums
(shapDiag/unitaryDiag recurrences absorb the e-coefficient); products for the diagonals. -/
theorem OMA.solution : type_of% @OMA.S_mo_256073.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro lam u k
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hAct, eAct]; push_cast; ring
    · cases k with
      | zero => simp [hAct, fAct]
      | succ k => simp only [hAct, fAct]; push_cast; ring
    · cases k with
      | zero => simp [hAct, fAct, eAct]
      | succ k => simp only [hAct, fAct, eAct]; push_cast; ring
    · cases k with
      | zero => simp [casimirAct, hAct, fAct, eAct]; ring
      | succ k => simp only [casimirAct, hAct, fAct, eAct]; push_cast; ring
  · refine ⟨fun lam => ⟨fun h => by omega, fun h => by omega⟩, fun lam => by ring,
      fun lam => by nlinarith [sq_nonneg (lam + 1)], fun lam => ⟨fun h => ?_, fun h => by subst h; norm_num⟩⟩
    have : (lam + 1) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    omega
  · intro lam N u w hu hw
    simp only [diagForm_eq]
    have hu1 : u (N + 1) = 0 := hu _ (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have key : ∀ k, shapDiag lam k * eAct lam u k * w k =
          shapDiag lam (k + 1) * u (k + 1) * fAct w (k + 1) := by
        intro k; simp only [eAct, shapDiag, fAct]; ring
      simp only [key]
      rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => shapDiag lam k * u k * fAct w k)]
      simp [hu1, fAct]
    · have key : ∀ k, unitaryDiag lam k * eAct lam u k * w k =
          -(unitaryDiag lam (k + 1) * u (k + 1) * fAct w (k + 1)) := by
        intro k; simp only [eAct, unitaryDiag, fAct]; ring
      simp only [key, Finset.sum_neg_distrib]
      rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => unitaryDiag lam k * u k * fAct w k)]
      simp [hu1, fAct]
    · apply Finset.sum_congr rfl; intro k _; simp only [hAct]; ring
    · apply Finset.sum_congr rfl; intro k _; simp only [hAct]; ring
  · refine ⟨?_, ?_⟩
    · intro n k hk
      induction k with
      | zero => simp [shapDiag]
      | succ k ih =>
        simp only [shapDiag]
        have h1 : (0 : Int) < ((k + 1 : Nat) : Int) := by positivity
        have h2 : (0 : Int) < (n : Int) - (k : Int) := by omega
        exact mul_pos (mul_pos h1 h2) (ih (by omega))
    · intro n k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = n + 1 + j := ⟨k - (n + 1), by omega⟩
      induction j with
      | zero => simp [shapDiag]
      | succ j ih =>
        rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by ring, shapDiag, ih (by omega), mul_zero]
  · have hS : ∀ k : Nat, shapDiag (-1) k = (-1) ^ k * (intFact k) ^ 2 := by
      intro k
      induction k with
      | zero => simp [shapDiag, intFact]
      | succ k ih => simp only [shapDiag, intFact, ih]; push_cast; ring
    have hU : ∀ k : Nat, unitaryDiag (-1) k = (intFact k) ^ 2 := by
      intro k
      induction k with
      | zero => simp [unitaryDiag, intFact]
      | succ k ih => simp only [unitaryDiag, intFact, ih]; push_cast; ring
    refine ⟨hS, fun k => ?_, hU, fun k => ?_, ?_⟩
    · rw [hS]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (intFact_pos k).ne')
    · rw [hU]; exact pow_pos (intFact_pos k) 2
    · rintro N u ⟨k, hk, hne⟩
      rw [diagForm_eq]
      apply Finset.sum_pos'
      · intro i _
        rw [hU]
        rw [mul_assoc]
        exact mul_nonneg (pow_nonneg (intFact_pos i).le 2) (mul_self_nonneg _)
      · refine ⟨k, Finset.mem_range.2 hk, ?_⟩
        rw [hU, mul_assoc]
        exact mul_pos (pow_pos (intFact_pos k) 2) (mul_self_pos.2 hne)
