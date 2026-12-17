import OMAStatements.S_mo_108903
import Mathlib

namespace OMA.MO108903

open OMA.S_mo_108903

open OMA.S_mo_108903

theorem main' : 
    ∀ (L : Type) [Field L],
      Nonempty (L →+* ℝ) →
      ∀ d : ℚ, 0 < d → ¬ ∃ α : L, α ^ 2 = -(d : L)
    := by
  intro L _ hφ d hd
  obtain ⟨φ⟩ := hφ
  rintro ⟨α, hα⟩
  have h := congrArg φ hα
  rw [map_pow, map_neg, map_ratCast] at h
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  nlinarith [sq_nonneg (φ α)]

end OMA.MO108903

theorem OMA.solution : type_of% @OMA.S_mo_108903.main := by
  exact OMA.MO108903.main'
