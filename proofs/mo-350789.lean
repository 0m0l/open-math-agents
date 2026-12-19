import OMAStatements.S_mo_350789
import Mathlib
-- Credit: @pankajarm

open UpperHalfPlane Complex
open scoped Real

theorem OMA.moment_eq_350789 {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ]
    [CuspFormClass F Γ k] (f : F) (c : ℂ) (R : ℝ) (hR : 0 < R) (n : ℕ) :
    OMA.S_mo_350789.moment f c R n
      = (2 * π * Complex.I / n.factorial) • iteratedDeriv n (ModularForm.Λ hk f) c := by
  unfold OMA.S_mo_350789.moment
  rw [← CuspForm.Λ_eq_mellin hk f]
  exact ((CuspForm.differentiable_Λ hk f).differentiableOn).circleIntegral_one_div_sub_center_pow_smul hR n

theorem OMA.solution : type_of% @OMA.S_mo_350789.main := by
  intro Γ _ k hk F _ _ f R hR r
  have hne : ∀ n : ℕ, (2 * π * Complex.I / n.factorial : ℂ) ≠ 0 := fun n =>
    div_ne_zero two_pi_I_ne_zero (by exact_mod_cast n.factorial_ne_zero)
  constructor
  · intro h n hn
    rw [OMA.moment_eq_350789 hk f _ R hR n, h n hn, smul_zero]
  · intro h n hn
    have := h n hn
    rw [OMA.moment_eq_350789 hk f _ R hR n, smul_eq_zero] at this
    exact this.resolve_left (hne n)
