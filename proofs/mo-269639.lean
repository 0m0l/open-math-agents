import OMAStatements.S_mo_269639
import Mathlib

private lemma fe_iter (Lam : ℂ → ℂ) (eps : ℂ) (n : ℕ) (hfe : ∀ s : ℂ, Lam (2 - s) = eps * Lam s) :
    iteratedDeriv n Lam 1 = (-1 : ℂ) ^ n * eps * iteratedDeriv n Lam 1 := by
  have hfun : (fun z : ℂ ↦ Lam (2 - z)) = fun z : ℂ ↦ eps * Lam z := funext hfe
  have hL : iteratedDeriv n (fun z : ℂ ↦ Lam (2 - z)) 1 = (-1 : ℂ) ^ n * iteratedDeriv n Lam 1 := by
    have h := congrFun (iteratedDeriv_comp_const_sub (n := n) (f := Lam) (s := (2 : ℂ))) (1 : ℂ)
    rw [show (2 : ℂ) - 1 = 1 by norm_num, smul_eq_mul] at h
    exact h
  have hR : iteratedDeriv n (fun z : ℂ ↦ eps * Lam z) 1 = eps * iteratedDeriv n Lam 1 :=
    iteratedDeriv_const_mul_field eps Lam
  rw [hfun, hR] at hL
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]; simp
  calc iteratedDeriv n Lam 1
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * iteratedDeriv n Lam 1 := by rw [hsq, one_mul]
    _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * iteratedDeriv n Lam 1) := by ring
    _ = (-1 : ℂ) ^ n * (eps * iteratedDeriv n Lam 1) := by rw [hL]
    _ = (-1 : ℂ) ^ n * eps * iteratedDeriv n Lam 1 := by ring

theorem OMA.solution : type_of% @OMA.S_mo_269639.main := by
  refine ⟨fe_iter, ?_, ?_, ?_⟩
  · intro Lam k hfe
    have h := fe_iter Lam 1 (2 * k + 1) (fun s ↦ by rw [one_mul]; exact hfe s)
    have hp : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hp] at h
    have h2 : (2 : ℂ) * iteratedDeriv (2 * k + 1) Lam 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro Lam k hfe
    have h := fe_iter Lam (-1) (2 * k) (fun s ↦ by rw [neg_one_mul]; exact hfe s)
    have hp : (-1 : ℂ) ^ (2 * k) = 1 := by
      rw [pow_mul]; norm_num
    rw [hp] at h
    have h2 : (2 : ℂ) * iteratedDeriv (2 * k) Lam 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro Lam gam L hfac hg hL hg1 hLam1
    have hd : deriv Lam 1 = deriv gam 1 * L 1 + gam 1 * deriv L 1 := by
      have : Lam = fun s ↦ gam s * L s := funext hfac
      rw [this]
      exact (hg.hasDerivAt.mul hL.hasDerivAt).deriv
    rw [hLam1] at hd
    have heq : deriv L 1 = -L 1 * (deriv gam 1 / gam 1) := by
      field_simp [hg1]
      linear_combination -hd
    refine ⟨heq, fun hL1 hdg1 ↦ ?_⟩
    rw [heq]
    exact mul_ne_zero (neg_ne_zero.mpr hL1) (div_ne_zero hdg1 hg1)
