import OMAStatements.S_mo_362117

open OMA.S_mo_362117
open Polynomial

namespace OMA.P_mo_362117

theorem branch_iff_zero (z : ℂ) : branch z ↔ z = 0 := by
  have hd (w : ℂ) : deriv cover w = 2 * w := by
    change deriv (fun x : ℂ => x ^ 2) w = 2 * w
    exact (hasDerivAt_pow 2 w).deriv.trans (by norm_num)
  constructor
  · rintro ⟨w, hw, hram⟩
    rw [hd] at hram
    have hw0 := (mul_eq_zero.mp hram).resolve_left (by norm_num)
    simpa [cover, hw0] using hw.symm
  · rintro rfl
    exact ⟨0, by simp [cover], by simp [hd]⟩

theorem polynomial_vanishes (p : ℂ[X]) (h : ∀ z, p.eval z = 0) : p = 0 := by
  apply p.eq_of_infinite_eval_eq 0
  simpa only [h, eval_zero, Set.ofPred_true] using
    (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)

theorem no_linear_relation (r A B : ℂ[X]) (hr : r ≠ 0)
    (h : ∀ w, A.eval (cover w) * gen r w + B.eval (cover w) = 0) :
    A = 0 ∧ B = 0 := by
  have pair (w : ℂ) :
      (A.eval (cover w) * r.eval (cover w)) * w = 0 ∧ B.eval (cover w) = 0 := by
    have hp := h w
    have hn := h (-w)
    simp only [gen, cover, neg_sq, mul_neg] at hp hn
    change (A.eval (w ^ 2) * r.eval (w ^ 2)) * w = 0 ∧ B.eval (w ^ 2) = 0
    constructor
    · linear_combination (1 / 2 : ℂ) * hp - (1 / 2 : ℂ) * hn
    · linear_combination (1 / 2 : ℂ) * hp + (1 / 2 : ℂ) * hn
  have hprod : X * (A * r) = 0 := by
    apply polynomial_vanishes
    intro z
    obtain ⟨w, hw⟩ : ∃ w, cover w = z :=
      IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
    simp only [← hw, eval_mul, eval_X]
    by_cases h0 : w = 0
    · simp [cover, h0]
    · rw [(mul_eq_zero.mp (pair w).1).resolve_right h0, mul_zero]
  refine ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left X_ne_zero)).resolve_right hr, ?_⟩
  apply polynomial_vanishes
  intro z
  obtain ⟨w, hw⟩ : ∃ w, cover w = z :=
    IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
  simpa only [hw] using (pair w).2

end OMA.P_mo_362117

open OMA.P_mo_362117

theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  refine ⟨?_, branch_iff_zero, ?_, ?_⟩
  · intro w t
    change t ^ 2 = w ^ 2 ↔ t = w ∨ t = -w
    constructor
    · intro h
      have hprod : (t - w) * (t + w) = 0 := by linear_combination h
      simpa only [sub_eq_zero, add_eq_zero_iff_eq_neg] using mul_eq_zero.mp hprod
    · rintro (rfl | rfl) <;> simp
  · intro r hr
    refine ⟨?_, ?_, fun A B => no_linear_relation r A B hr, ?_⟩
    · intro w hw
      rw [gen, mul_comm, mul_div_cancel_right₀ _ hw]
    · intro w
      unfold gen constantTerm cover
      ring
    · intro z
      norm_num [disc, constantTerm, branch_iff_zero, mul_eq_zero]
  · refine ⟨?_, by norm_num [disc, constantTerm], by simp [branch_iff_zero]⟩
    intro h
    have h0 := congrArg (eval (0 : ℂ)) h
    norm_num at h0
