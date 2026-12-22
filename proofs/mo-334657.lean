import OMAStatements.S_mo_334657
import Mathlib

open Polynomial OMA.S_mo_334657

-- simp with derivative_pow turns the critical-point condition into c^5 - c = 0 or 5 c^4 - 1 = 0;
-- each case is closed by norm_num using (c^5 - c)^4 = c^4 (c^4 - 1)^4.
theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have e (c : ℂ) : (c^5 - c)^4 = c^4 * (c^4 - 1)^4 := by ring
  refine ⟨?_, fun x hx => by simp [P, show x^5 - x = 1 by linear_combination hx]⟩
  ext
  simp [P, derivative_pow]
  refine ⟨fun ⟨c, h, e'⟩ => e' ▸ h.imp (by simp [·]) fun h => by norm_num [e, show c^4 = 1/5 by linear_combination h/5], ?_⟩
  have ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (5⁻¹ : ℂ) four_pos
  rintro (rfl | rfl)
  exacts [⟨0, by simp⟩, ⟨c, by norm_num [e, hc]⟩]
