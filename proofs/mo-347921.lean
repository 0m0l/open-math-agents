import OMAStatements.S_mo_347921
import Mathlib

/-!
Componentwise computation. The first component is the definition of the wedge bracket on the Lorentz
part. In the second component the wedge of the semidirect bracket is
`(⁅ω x, e y⁆ - ⁅ω y, e x⁆) - (⁅ω y, e x⁆ - ⁅ω x, e y⁆)`, twice the mixed wedge, and the factor
`1 / 2` cancels the `2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_347921.main := by
  intro G V X _ _ _ _ _ dG dV ω e x y
  refine Prod.ext rfl ?_
  show dV x y + (1 / 2 : ℝ) • ((⁅ω x, e y⁆ - ⁅ω y, e x⁆) - (⁅ω y, e x⁆ - ⁅ω x, e y⁆)) =
    dV x y + (⁅ω x, e y⁆ - ⁅ω y, e x⁆)
  have h : (⁅ω x, e y⁆ - ⁅ω y, e x⁆) - (⁅ω y, e x⁆ - ⁅ω x, e y⁆) =
      (2 : ℝ) • (⁅ω x, e y⁆ - ⁅ω y, e x⁆) := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num
