import OMAStatements.S_mo_334710
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Int.Basic

open OMA.S_mo_334710

theorem OMA.solution : type_of% @OMA.S_mo_334710.main := by
  intro K _ _ θ
  have hfwd : IsIntegral ℤ θ →
      (minpoly ℚ θ).Monic ∧ (minpoly ℤ θ).Monic ∧
        minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) := by
    intro hθ
    have hq : IsIntegral ℚ θ := hθ.tower_top
    have heq : minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) ℚ hθ
    exact ⟨minpoly.monic hq, minpoly.monic hθ, heq⟩
  refine ⟨hfwd, ⟨fun hθ => ⟨minpoly ℤ θ, (hfwd hθ).2.1, (hfwd hθ).2.2.symm⟩, ?_⟩⟩
  rintro ⟨f, hfmon, hfeq⟩
  refine ⟨f, hfmon, ?_⟩
  have hne : minpoly ℚ θ ≠ 0 := by
    rw [← hfeq]
    exact (hfmon.map (algebraMap ℤ ℚ)).ne_zero
  have haev : Polynomial.aeval θ (minpoly ℚ θ) = 0 := minpoly.aeval ℚ θ
  rw [← hfeq, Polynomial.aeval_map_algebraMap] at haev
  exact haev
