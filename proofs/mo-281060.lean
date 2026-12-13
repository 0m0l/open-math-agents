import OMAStatements.S_mo_281060
import Mathlib

open OMA.S_mo_281060

/-- The word `(s p^2)^4` is the identity matrix, but its exponent sum in `s` is `4`, while `p ^ 3` has none. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281060.main) := by
  intro h
  let w : FreeGroup (Fin 2) := (.of 1 * .of 0 ^ 2) ^ 4
  have hw : w ∈ (FreeGroup.lift gen).ker := by
    rw [MonoidHom.mem_ker]
    simp [w]
    apply Units.ext
    simp [gen, Units.val_pow_eq_pow_val, P, S]
    decide
  rw [h] at hw
  have := Subgroup.normalClosure_le_normal (N := (FreeGroup.lift ![1, Multiplicative.ofAdd (1 : ℤ)]).ker)
    (by rintro _ rfl; simp) hw
  simp [w] at this
