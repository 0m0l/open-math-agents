import OMAStatements.S_mo_514164
import Mathlib
open MvPolynomial OMA.S_mo_514164
theorem OMA.solution : type_of% @OMA.S_mo_514164.main := by
  have hp : Prime (X 0 - X 1 : R 2) := (MulEquiv.prime_iff (finSuccEquiv ℂ 1)).1 (by rw [map_sub, finSuccEquiv_X_zero, show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_X_succ]; exact Polynomial.prime_X_sub_C _)
  refine ⟨hp, by simp [cocycle], fun c hc => ?_⟩
  have h : rename (Equiv.swap (0 : Fin 2) 1) (C c * (X 0 - X 1) : R 2) = ((-1 : (R 2)ˣ) : R 2) * (C c * (X 0 - X 1)) := by simp; ring
  exact ⟨-1, ⟨h, by simp [cocycle]; norm_num⟩, fun v hv => Units.ext (mul_right_cancel₀ (mul_ne_zero (by simpa using hc) hp.ne_zero) (hv.1.symm.trans h))⟩
