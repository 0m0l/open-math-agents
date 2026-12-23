import OMAStatements.S_mo_52430
import Mathlib
open Polynomial OMA.S_mo_52430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_52430.main) := by
  rintro ⟨F, hc, hd, hk⟩
  let s : E := aeval (-X : A)
  have hs : s.comp s = AlgHom.id ℚ A := algHom_ext (by simp [s])
  have := hc (aeval 0) s (u X X_ne_zero)
  rw [show (aeval (0 : A)).comp s = aeval 0 from algHom_ext (by simp [s]), hd s (fun a b h => by simpa [← AlgHom.comp_apply, hs] using congrArg s h) X X_ne_zero,
    show u (s X) _ = u (C (-1)) (by simp) * u X X_ne_zero from Units.ext (by simp [u, s]), map_mul, hk _ (-1) (by norm_num)] at this
  have := congrArg Units.val (mul_eq_right.1 this.symm)
  norm_num [u] at this
