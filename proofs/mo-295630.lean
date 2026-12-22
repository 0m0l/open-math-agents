import OMAStatements.S_mo_295630
import Mathlib

/-!
Part 1 is definitional. Part 2: a flat ℤ-module has injective multiplication by the regular
element 2, but 2 • (0, 1) = 0 in ℤ × ZMod 2. Part 3: linear combinations of the hypotheses
(2xy = (2x)y = 0, and -x = x since 2x = 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_295630.main := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro hF
    have hreg := Module.Flat.isSMulRegular_of_isRegular (M := ℤ × ZMod 2)
      (IsRegular.of_ne_zero (by norm_num : (2 : ℤ) ≠ 0))
    have h : (((0 : ℤ), (1 : ZMod 2)) : ℤ × ZMod 2) = 0 :=
      hreg (Prod.ext (by simp) (by decide))
    exact absurd (congrArg Prod.snd h) (by decide)
  · intro R _ x y h2x hx2 h2y hy2
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h2x + h2y
    · linear_combination hx2 + hy2 + y * h2x
    · linear_combination -h2x
    · linear_combination hx2 + h2x
