import OMAStatements.S_mo_239017
import Mathlib

/-!
The derivatives are 1 - 4z, -I(1 + 4z) and -6I z^2. Their squares add up to
(1-4z)^2 - (1+4z)^2 - 36z^4 = -16z - 36z^4 once I^2 = -1 is used.
At z = 1 the value is -52, which is nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have hid : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id' (x := z)
  have hp2 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z :=
    (hasDerivAt_pow 2 z).congr_deriv (by norm_num)
  have hp3 : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z :=
    (hasDerivAt_pow 3 z).congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun w : ℂ => w - 2 * w ^ 2) (1 - 2 * (2 * z)) z :=
    hid.sub (hp2.const_mul 2)
  have h2 : HasDerivAt (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2))
      (-Complex.I * (1 + 2 * (2 * z))) z :=
    (hid.add (hp2.const_mul 2)).const_mul (-Complex.I)
  have h3 : HasDerivAt (fun w : ℂ => -2 * Complex.I * w ^ 3) (-2 * Complex.I * (3 * z ^ 2)) z :=
    hp3.const_mul (-2 * Complex.I)
  refine ⟨?_, by norm_num⟩
  rw [h1.deriv, h2.deriv, h3.deriv]
  linear_combination ((1 + 4 * z) ^ 2 + 36 * z ^ 4) * Complex.I_sq
