import OMAStatements.S_mo_396623
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_396623.main := by
  intro E _ _ _ f g φ D x t h0 hD hflow hx hint
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s => φ (x s, t - s))
      (D (x s, t - s) (g (x s), 0)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => (x s, t - s)) (f (x s) + g (x s), (-1 : ℝ)) s := by
      have := (hx s hs).prodMk ((hasDerivAt_id s).const_sub t)
      simpa using this
    have h2 := (hD (x s, t - s)).comp_hasDerivAt s h1
    have e : ((f (x s) + g (x s), (-1 : ℝ)) : E × ℝ) = (g (x s), 0) + ((f (x s), 0) - (0, 1)) := by
      ext <;> simp [add_comm]
    have h3 : D (x s, t - s) (f (x s) + g (x s), (-1 : ℝ)) = D (x s, t - s) (g (x s), 0) := by
      rw [e, map_add, map_sub, hflow, sub_self, add_zero]
    rw [h3] at h2
    exact h2
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [this]
  simp only [sub_self, h0]
  abel
