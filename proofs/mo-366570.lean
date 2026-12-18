import OMAStatements.S_mo_366570
import Mathlib

/-!
Expanding the bilinear maps, `jac b c t x y z = A + t • B + t ^ 2 • C`, where `B` is the stated
six-term sum. The derivative at `0` of this quadratic polynomial in `t` is `B`.
-/

open OMA.S_mo_366570 in
theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  have key : (fun t => jac b c t x y z) = fun t : ℝ =>
      (b x (b y z) + b y (b z x) + b z (b x y)) +
      t • (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y)) +
      (t ^ 2) • (c x (c y z) + c y (c z x) + c z (c x y)) := by
    funext t
    simp only [jac, deform, map_add, map_smul]
    module
  rw [key]
  have h := ((hasDerivAt_const (x := (0 : ℝ))
    (c := b x (b y z) + b y (b z x) + b z (b x y))).add
    ((hasDerivAt_id' (x := (0 : ℝ))).smul_const
      (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y)))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (c x (c y z) + c y (c z x) + c z (c x y)))
  refine h.congr_deriv ?_
  simp
