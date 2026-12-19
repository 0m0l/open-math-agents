import OMAStatements.S_mo_327765
import Mathlib

namespace OMA.MO327765

open OMA.S_mo_327765

open OMA.S_mo_327765

theorem main' : 
    ∀ {n : ℕ} (X : (Fin n → ℝ) → (Fin n → ℝ)) (ρ₀ : (Fin n → ℝ) → ℝ),
      (∀ x, DifferentiableAt ℝ ρ₀ x) →
      (∀ x, 0 < ρ₀ x) →
      (∀ u : (Fin n → ℝ) → ℝ, (∀ x, DifferentiableAt ℝ u x) →
        (IsInvariantDensity (fun x => Real.exp (-u x) * ρ₀ x) X ↔
          ∀ x, fderiv ℝ u x (X x) = volDiv ρ₀ X x)) ∧
      ((∃ ρ : (Fin n → ℝ) → ℝ, (∀ x, DifferentiableAt ℝ ρ x) ∧ (∀ x, 0 < ρ x) ∧
          IsInvariantDensity ρ X) ↔
        (∃ u : (Fin n → ℝ) → ℝ, (∀ x, DifferentiableAt ℝ u x) ∧
          ∀ x, fderiv ℝ u x (X x) = volDiv ρ₀ X x))
    := by
  intro n X ρ₀ hρ₀ hpos
  have key : ∀ u : (Fin n → ℝ) → ℝ, (∀ x, DifferentiableAt ℝ u x) →
      (OMA.S_mo_327765.IsInvariantDensity (fun x => Real.exp (-u x) * ρ₀ x) X ↔
        ∀ x, fderiv ℝ u x (X x) = OMA.S_mo_327765.volDiv ρ₀ X x) := by
    intro u hu
    unfold OMA.S_mo_327765.IsInvariantDensity OMA.S_mo_327765.volDiv
    refine forall_congr' fun x => ?_
    have h1 : HasFDerivAt (fun x => Real.exp (-u x) * ρ₀ x)
        (Real.exp (-u x) • fderiv ℝ ρ₀ x + ρ₀ x • (Real.exp (-u x) • -(fderiv ℝ u x))) x :=
      (hu x).hasFDerivAt.neg.exp.mul (hρ₀ x).hasFDerivAt
    have hd : fderiv ℝ (fun x => Real.exp (-u x) * ρ₀ x) x (X x) =
        Real.exp (-u x) * fderiv ℝ ρ₀ x (X x) -
          ρ₀ x * (Real.exp (-u x) * fderiv ℝ u x (X x)) := by
      rw [h1.fderiv]
      show Real.exp (-u x) * fderiv ℝ ρ₀ x (X x) +
        ρ₀ x * (Real.exp (-u x) * -(fderiv ℝ u x (X x))) = _
      ring
    have hp := (hpos x).ne'
    have he := (Real.exp_pos (-u x)).ne'
    show fderiv ℝ (fun x => Real.exp (-u x) * ρ₀ x) x (X x) +
        Real.exp (-u x) * ρ₀ x * OMA.S_mo_327765.euclidDiv X x = 0 ↔
      fderiv ℝ u x (X x) = fderiv ℝ ρ₀ x (X x) / ρ₀ x + OMA.S_mo_327765.euclidDiv X x
    rw [hd]
    constructor
    · intro h
      have h3 : Real.exp (-u x) * (ρ₀ x * fderiv ℝ u x (X x) -
          (fderiv ℝ ρ₀ x (X x) + ρ₀ x * OMA.S_mo_327765.euclidDiv X x)) = 0 := by
        linear_combination (-1 : ℝ) * h
      have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left he)
      have h5 : fderiv ℝ u x (X x) =
          (fderiv ℝ ρ₀ x (X x) + ρ₀ x * OMA.S_mo_327765.euclidDiv X x) / ρ₀ x := by
        rw [eq_div_iff hp]
        linear_combination h4
      rw [h5, add_div, mul_div_cancel_left₀ _ hp]
    · intro hx
      have h4 : ρ₀ x * fderiv ℝ u x (X x) =
          fderiv ℝ ρ₀ x (X x) + ρ₀ x * OMA.S_mo_327765.euclidDiv X x := by
        rw [hx, mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hp]
      linear_combination (-Real.exp (-u x)) * h4
  refine ⟨key, ?_, ?_⟩
  · rintro ⟨ρ, hρd, hρp, hinv⟩
    have hdu : ∀ x, DifferentiableAt ℝ (fun x => Real.log (ρ₀ x) - Real.log (ρ x)) x :=
      fun x => ((hρ₀ x).log (hpos x).ne').sub ((hρd x).log (hρp x).ne')
    have e : (fun x => Real.exp (-(Real.log (ρ₀ x) - Real.log (ρ x))) * ρ₀ x) = ρ := by
      funext x
      rw [neg_sub, Real.exp_sub, Real.exp_log (hρp x), Real.exp_log (hpos x),
        div_mul_cancel₀ _ (hpos x).ne']
    have hinv' := hinv
    rw [← e] at hinv'
    exact ⟨fun x => Real.log (ρ₀ x) - Real.log (ρ x), hdu,
      (key (fun x => Real.log (ρ₀ x) - Real.log (ρ x)) hdu).mp hinv'⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨fun x => Real.exp (-u x) * ρ₀ x, fun x => ((hu x).neg.exp).mul (hρ₀ x),
      fun x => mul_pos (Real.exp_pos _) (hpos x), (key u hu).mpr hx⟩

end OMA.MO327765

theorem OMA.solution : type_of% @OMA.S_mo_327765.main := by
  exact OMA.MO327765.main'
