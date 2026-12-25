import OMAStatements.S_mo_327765
import Mathlib

open OMA.S_mo_327765

theorem OMA_aux_fd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u ρ₀ : E → ℝ) (x v : E)
    (hu : DifferentiableAt ℝ u x) (hρ : DifferentiableAt ℝ ρ₀ x) :
    fderiv ℝ (fun y => Real.exp (-u y) * ρ₀ y) x v =
      Real.exp (-u x) * fderiv ℝ ρ₀ x v - Real.exp (-u x) * ρ₀ x * fderiv ℝ u x v := by
  have h1 : HasFDerivAt (fun y => Real.exp (-u y)) (Real.exp (-u x) • (-fderiv ℝ u x)) x :=
    (hu.hasFDerivAt.neg).exp
  have h2 : HasFDerivAt (fun y => Real.exp (-u y) * ρ₀ y)
      (Real.exp (-u x) • fderiv ℝ ρ₀ x + ρ₀ x • (Real.exp (-u x) • (-fderiv ℝ u x))) x :=
    h1.mul hρ.hasFDerivAt
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_327765.main := by
  intro n X ρ₀ hρd hρpos
  have key : ∀ (u : (Fin n → ℝ) → ℝ), (∀ x, DifferentiableAt ℝ u x) →
      (IsInvariantDensity (fun x => Real.exp (-u x) * ρ₀ x) X ↔
        ∀ x, fderiv ℝ u x (X x) = volDiv ρ₀ X x) := by
    intro u hu
    unfold OMA.S_mo_327765.IsInvariantDensity
    refine forall_congr' (fun x => ?_)
    show fderiv ℝ (fun y => Real.exp (-u y) * ρ₀ y) x (X x) +
        (Real.exp (-u x) * ρ₀ x) * euclidDiv X x = 0 ↔
      fderiv ℝ u x (X x) = fderiv ℝ ρ₀ x (X x) / ρ₀ x + euclidDiv X x
    rw [OMA_aux_fd u ρ₀ x (X x) (hu x) (hρd x)]
    have he : Real.exp (-u x) ≠ 0 := (Real.exp_pos _).ne'
    have hr : ρ₀ x ≠ 0 := (hρpos x).ne'
    have h4 : ρ₀ x * (fderiv ℝ ρ₀ x (X x) / ρ₀ x) = fderiv ℝ ρ₀ x (X x) := by
      field_simp
    constructor
    · intro h
      have h2 : Real.exp (-u x) * (fderiv ℝ ρ₀ x (X x) - ρ₀ x * fderiv ℝ u x (X x)
          + ρ₀ x * euclidDiv X x) = 0 := by linear_combination h
      have h3 := (mul_eq_zero.mp h2).resolve_left he
      apply mul_left_cancel₀ hr
      linear_combination (-1 : ℝ) * h3 - h4
    · intro h
      rw [h]
      linear_combination (-Real.exp (-u x)) * h4
  refine ⟨key, ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, hρd', hρpos', hinv⟩
    have hdiff : ∀ x, DifferentiableAt ℝ (fun x => Real.log (ρ₀ x) - Real.log (ρ x)) x :=
      fun x => ((hρd x).log (hρpos x).ne').sub ((hρd' x).log (hρpos' x).ne')
    have heq : (fun x => Real.exp (-(Real.log (ρ₀ x) - Real.log (ρ x))) * ρ₀ x) = ρ := by
      funext x
      have hr : ρ₀ x ≠ 0 := (hρpos x).ne'
      rw [neg_sub, Real.exp_sub, Real.exp_log (hρpos' x), Real.exp_log (hρpos x)]
      field_simp
    have hinv' : IsInvariantDensity
        (fun x => Real.exp (-(Real.log (ρ₀ x) - Real.log (ρ x))) * ρ₀ x) X := by
      rw [heq]
      exact hinv
    exact ⟨fun x => Real.log (ρ₀ x) - Real.log (ρ x), hdiff, (key _ hdiff).mp hinv'⟩
  · rintro ⟨u, hu, hcoh⟩
    exact ⟨fun x => Real.exp (-u x) * ρ₀ x, fun x => ((hu x).neg.exp).mul (hρd x),
      fun x => mul_pos (Real.exp_pos _) (hρpos x), (key u hu).mpr hcoh⟩
