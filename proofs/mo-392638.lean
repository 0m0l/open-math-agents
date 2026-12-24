import OMAStatements.S_mo_392638
import Mathlib

/-!
Source: https://mathoverflow.net/questions/392638
Credit: @Kay0k1

Integral cochain model for the crystalline torsion obstruction: with p-injective next term, absence of p-torsion in cohomology is equivalent to saturation of incoming boundaries. Applied to a diagonal two-term complex over the integers this detects torsion at every prime dividing a nonzero diagonal entry. No arithmetic family is constructed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392638.main := by
  intro A B C _ _ _ d e p he hi
  constructor
  · constructor
    · rintro h b ⟨a,ha⟩
      apply h b _ ⟨a,ha⟩
      apply hi
      rw [← map_nsmul, ← ha, he]
    · exact fun h b _ => h b
  · rintro k hk ⟨b,rfl⟩ hp
    refine ⟨b, ⟨1, by simp [nsmul_eq_mul]⟩, ?_⟩
    rintro ⟨a,ha⟩
    have hb : b ≠ 0 := right_ne_zero_of_mul hk
    have ha' : (p : ℤ)*a = 1 := mul_left_cancel₀ hb (by linear_combination ha)
    have hp' : (1 : ℤ) < p := by exact_mod_cast hp
    rcases le_or_gt a 0 with h | h
    · nlinarith
    · nlinarith [show (1 : ℤ) ≤ a by omega]
