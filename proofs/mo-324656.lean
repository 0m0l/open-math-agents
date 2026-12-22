import OMAStatements.S_mo_324656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324656.main := by
  rintro ⟨B, _, e, -⟩
  let a : ValuativeRel ℤ := ValuativeRel.ofValuation (1 : Valuation ℤ (WithZero (Multiplicative ℤ)))
  let b : ValuativeRel ℤ := ValuativeRel.ofValuation (Int.padicValuation 2)
  have hab : a = b := (e ℤ).injective (RingHom.ext_int _ _)
  have h1 : a.vle 1 2 := by
    show (1 : Valuation ℤ (WithZero (Multiplicative ℤ))) 1 ≤ (1 : Valuation ℤ (WithZero (Multiplicative ℤ))) 2
    simp [Valuation.one_apply_of_ne_zero]
  rw [hab] at h1
  change Int.padicValuation 2 1 ≤ Int.padicValuation 2 2 at h1
  have h2 : Int.padicValuation 2 2 < 1 := by
    rw [Int.padicValuation_lt_one_iff]; decide
  have h3 : Int.padicValuation 2 1 = 1 := by simp
  rw [h3] at h1
  exact absurd h1 (not_le.mpr h2)
