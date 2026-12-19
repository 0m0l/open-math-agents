import OMAStatements.S_mo_331407
import Mathlib

namespace Fab3
open OMA.S_mo_331407

noncomputable def A (n : ℕ) : ℝ → ℝ := fun z => (1 - z) ^ n
noncomputable def L : ℝ → ℝ := fun z => Real.log (1 - z)
noncomputable def B (n : ℕ) (t : ℝ) : ℝ → ℝ := fun z => (1 - z * t) ^ (-(n + 1 : ℤ))

theorem dA (n k : ℕ) (u : ℝ) : iteratedDeriv k (A n) u = pTerm n k u := by
  have h : iteratedDeriv k (A n) u = (-1 : ℝ) ^ k • iteratedDeriv k (fun x : ℝ => x ^ n) (1 - u) :=
    congrFun (iteratedDeriv_comp_const_sub (n := k) (f := fun x : ℝ => x ^ n) (s := (1 : ℝ))) u
  rw [h, iteratedDeriv_pow, smul_eq_mul, pTerm]
  ring

theorem dL (k : ℕ) (u : ℝ) : iteratedDeriv k L u = logTerm k u := by
  cases k with
  | zero => simp [logTerm, L]
  | succ k =>
    have h : iteratedDeriv (k + 1) L u = (-1 : ℝ) ^ (k + 1) • iteratedDeriv (k + 1) Real.log (1 - u) :=
      congrFun (iteratedDeriv_comp_const_sub (n := k + 1) (f := Real.log) (s := (1 : ℝ))) u
    rw [h, iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv,
      smul_eq_mul]
    simp only [logTerm]

theorem dB (n k : ℕ) (t u : ℝ) (ht : t ≠ 0) : iteratedDeriv k (B n t) u = denTerm n k t u := by
  have e : ∀ (m : ℤ) (z : ℝ), (1 - z * t) ^ m = t ^ m * (t⁻¹ - z) ^ m := by
    intro m z
    rw [← mul_zpow]
    congr 1
    field_simp
  have e' : B n t = fun z => t ^ (-(n + 1 : ℤ)) * (t⁻¹ - z) ^ (-(n + 1 : ℤ)) := by
    funext z
    exact e _ z
  have h : iteratedDeriv k (fun z : ℝ => (t⁻¹ - z) ^ (-(n + 1 : ℤ))) u =
      (-1 : ℝ) ^ k • iteratedDeriv k (fun x : ℝ => x ^ (-(n + 1 : ℤ))) (t⁻¹ - u) :=
    congrFun (iteratedDeriv_comp_const_sub (n := k) (f := fun x : ℝ => x ^ (-(n + 1 : ℤ)))
      (s := t⁻¹)) u
  rw [e', iteratedDeriv_const_mul_field, h, iteratedDeriv_eq_iterate, iter_deriv_zpow, smul_eq_mul,
    denTerm, e (-(n + 1 : ℤ) - (k : ℤ)) u, zpow_sub₀ ht, zpow_natCast]
  field_simp
  push_cast
  ring

theorem cA (n k : ℕ) (u : ℝ) : ContDiffAt ℝ k (A n) u := by
  have : ContDiff ℝ k (A n) := by unfold A; fun_prop
  exact this.contDiffAt

theorem cL (k : ℕ) (u : ℝ) (hu : u < 1) : ContDiffAt ℝ k L u := by
  unfold L
  apply ContDiffAt.log
  · fun_prop
  · linarith

theorem cB (n k : ℕ) (t u : ℝ) (h : 1 - u * t ≠ 0) : ContDiffAt ℝ k (B n t) u := by
  have e : B n t = fun z => ((1 - z * t) ^ (n + 1))⁻¹ := by
    funext z
    unfold B
    rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  rw [e]
  apply ContDiffAt.inv
  · fun_prop
  · exact pow_ne_zero _ h

end Fab3

open Fab3 OMA.S_mo_331407 in
theorem OMA.solution : type_of% @OMA.S_mo_331407.main := by
  intro n t u hn ht0 ht1 hu0 hu1
  have hne : 1 - u * t ≠ 0 := by nlinarith
  have hf : f n t = A n * L * B n t := by
    funext z
    simp only [f, A, L, B, Pi.mul_apply]
    rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      div_eq_mul_inv]
  have key : iteratedDeriv n (A n * L * B n t) u =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
          denTerm n (n - i) t u := by
    have hAL : ContDiffAt ℝ n (A n * L) u := (cA n n u).mul (cL n u hu1)
    rw [iteratedDeriv_mul hAL (cB n n t u hne)]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDeriv_mul (cA n i u) (cL i u hu1), Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [dA, dL, dB n _ t u ht0.ne']
  rw [hf, key]
  unfold bound
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
