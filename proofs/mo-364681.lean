import OMAStatements.S_mo_364681
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_364681
open Set

theorem OMA.solution : type_of% @OMA.S_mo_364681.main := by
  intro r₁ r₂ c₁ c₂ h₁ h₁₂ hc
  have h₂ : 0 < r₂ := h₁.trans h₁₂
  have hd : 0 < r₂ - r₁ := sub_pos.mpr h₁₂
  constructor
  · dsimp only
    let A := (c₂ * r₂ - c₁ * r₁) / (r₂ - r₁)
    let B := ((c₁ - c₂) * r₁ * r₂) / (r₂ - r₁)
    have hB : 0 < B := by
      dsimp [B]
      exact div_pos (mul_pos (mul_pos (sub_pos.mpr hc) h₁) h₂) hd
    have hform : radialPotential r₁ r₂ c₁ c₂ = fun r => A + B / r := by
      funext r
      dsimp [radialPotential, A, B]
      rw [div_div]
    have hfirst (r : ℝ) (hr : 0 < r) :
        deriv (radialPotential r₁ r₂ c₁ c₂) r = -B / r ^ 2 := by
      rw [hform]
      have h := (hasDerivAt_const r A).add
        ((hasDerivAt_const r B).fun_div (hasDerivAt_id' (x := r)) hr.ne')
      simpa using h.deriv
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold radialPotential
      field_simp [h₁.ne', hd.ne'] <;> ring
    · unfold radialPotential
      field_simp [h₂.ne', hd.ne'] <;> ring
    · intro r hr
      rw [hfirst r hr]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hB) (pow_pos hr 2)
    · intro r hr
      have hnear : deriv (radialPotential r₁ r₂ c₁ c₂) =ᶠ[nhds r]
          (fun x => -B / x ^ 2) :=
        (isOpen_Ioi.eventually_mem (show r ∈ Ioi (0 : ℝ) from hr)).mono
          (fun x hx => hfirst x hx)
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_id' (x := r)).fun_pow 2
      have h := ((hasDerivAt_const r (-B)).fun_div hsq (pow_ne_zero 2 hr.ne')).deriv
      rw [hnear.deriv_eq, h, hfirst r hr]
      field_simp [hr.ne'] <;> ring
  · intro w hw hw' hode hz₁ hz₂ r hr
    have hcont : ContinuousOn w (Icc r₁ r₂) := fun x hx =>
      (hw x (h₁.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero h₁₂ hcont (hz₁.trans hz₂.symm)
    have hzpos : 0 < z := h₁.trans hz.1
    have hconnected : IsPreconnected (Ioi (0 : ℝ)) :=
      (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).isPreconnected
    let flux := fun x : ℝ => x ^ 2 * deriv w x
    have hflux (x : ℝ) (hx : 0 < x) : HasDerivAt flux 0 x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_id' (x := x)).fun_pow 2
      have hdw : deriv (deriv w) x = -(2 / x) * deriv w x := by
        linarith [hode x hx]
      have hvalue : 2 * x * deriv w x + x ^ 2 * deriv (deriv w) x = 0 := by
        rw [hdw]
        field_simp [hx.ne'] <;> ring
      have hprod : HasDerivAt flux
          (2 * x * deriv w x + x ^ 2 * deriv (deriv w) x) x :=
        hsq.fun_mul (hw' x hx).hasDerivAt
      rwa [hvalue] at hprod
    have hzero (x : ℝ) (hx : 0 < x) : deriv w x = 0 := by
      have heq : flux x = flux z :=
        IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi hconnected
          (fun y hy => (hflux y hy).differentiableAt.differentiableWithinAt)
          (fun y hy => (hflux y hy).deriv) hx hzpos
      change x ^ 2 * deriv w x = z ^ 2 * deriv w z at heq
      rw [hz', mul_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 2 hx.ne')
    calc
      w r = w r₁ :=
        IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi hconnected
          (fun x hx => (hw x hx).differentiableWithinAt)
          (fun x hx => hzero x hx) hr h₁
      _ = 0 := hz₁
