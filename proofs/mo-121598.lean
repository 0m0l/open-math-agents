import OMAStatements.S_mo_121598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_121598.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β a q t N
    refine ⟨fun n => ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [a, q, t, N]
    all_goals ring
  · intro K _ q T k hT hq
    have h1 : (1 - T) ≠ 0 := sub_ne_zero.2 (Ne.symm hT)
    have h2 : (1 - q * T) ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
    constructor
    · rw [mul_inv, mul_div_cancel_left₀ _ (inv_ne_zero h1)]
    · rw [pow_succ, ← mul_assoc, mul_div_cancel_left₀]
      exact mul_ne_zero (inv_ne_zero h1) (pow_ne_zero _ (inv_ne_zero h2))
  · intro n v hv
    have key : (∑ i : Fin (n + 1), (-2 : ℝ) * (v i) ^ 2) +
        2 * (∑ i : Fin n, v i.castSucc * v i.succ)
        = -((v 0)^2 + (∑ i : Fin n, (v i.castSucc - v i.succ)^2) + (v (Fin.last n))^2) := by
      have a := Fin.sum_univ_succ (fun i => (v i)^2)
      have b := Fin.sum_univ_castSucc (fun i => (v i)^2)
      have c : (∑ i : Fin n, (v i.castSucc - v i.succ)^2) = (∑ i : Fin n, (v i.castSucc)^2)
          + (∑ i : Fin n, (v i.succ)^2) - 2 * (∑ i : Fin n, v i.castSucc * v i.succ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [← Finset.mul_sum, c]
      linarith
    rw [key, neg_lt_zero]
    have s : 0 ≤ ∑ i : Fin n, (v i.castSucc - v i.succ)^2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    by_contra h
    have h0 : (v 0)^2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last n))]
    have hs : (∑ i : Fin n, (v i.castSucc - v i.succ)^2) = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last n))]
    have step : ∀ i : Fin n, v i.castSucc = v i.succ := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 hs i (Finset.mem_univ _)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have all : ∀ i : Fin (n+1), v i = 0 := by
      intro i
      induction i using Fin.induction with
      | zero => exact pow_eq_zero_iff two_ne_zero |>.1 h0
      | succ i ih => rw [← step i]; exact ih
    obtain ⟨i, hi⟩ := hv
    exact hi (all i)
  · intro d hd pa
    have big : 4 ≤ d → 3 ≤ pa := by
      intro h
      have : 3 * 2 ≤ (d-1) * (d-2) := Nat.mul_le_mul (by omega) (by omega)
      simp only [pa]; omega
    have c1 : d = 1 → pa = 0 := by intro h; subst h; rfl
    have c2 : d = 2 → pa = 0 := by intro h; subst h; rfl
    have c3 : d = 3 → pa = 1 := by intro h; subst h; rfl
    refine ⟨?_, ?_, big⟩ <;> omega
