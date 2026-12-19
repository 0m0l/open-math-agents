import OMAStatements.S_mo_406700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406700.main := by
  intro A B _ _ _ ι ev f
  constructor
  intro a ha
  by_contra hna
  set g : A →+* ℝ := ev.comp f with hg
  have hgι : ∀ r : ℝ, g (ι r) = r := by
    intro r
    have h : g.comp ι = RingHom.id ℝ := Subsingleton.elim _ _
    exact RingHom.congr_fun h r
  have hga : IsUnit (g a) := by
    have := ha.map ev
    simpa [hg] using this
  set c := g a with hc
  have hc0 : c ≠ 0 := hga.ne_zero
  have hιc : IsUnit (ι c) := by
    refine IsUnit.of_mul_eq_one (ι c⁻¹) ?_
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hdiff : a - ι c ∈ nonunits A := by
    intro hu
    have := hu.map g
    rw [map_sub, hgι, ← hc, sub_self] at this
    exact not_isUnit_zero this
  have hna' : a ∈ nonunits A := hna
  have hneg : -(a - ι c) ∈ nonunits A := by
    intro hu
    exact hdiff (by simpa using hu.neg)
  have hsum := IsLocalRing.nonunits_add hna' hneg
  apply hsum
  simpa using hιc
