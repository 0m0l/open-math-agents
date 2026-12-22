import OMAStatements.S_mo_457329
import Mathlib

/-!
Both sides of the associativity law expand to x + y + z + t (xy + xz + yz) + t^2 xyz.
The difference op t x y - op u x y is (t - u) x y, whose absolute value is at most |t - u|
when |x| and |y| are at most 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  refine ⟨by unfold OMA.S_mo_457329.op; ring, fun hx hy => ?_⟩
  have e : OMA.S_mo_457329.op t x y - OMA.S_mo_457329.op u x y = (t - u) * x * y := by
    unfold OMA.S_mo_457329.op
    ring
  rw [e, abs_mul, abs_mul]
  calc |t - u| * |x| * |y| ≤ |t - u| * 1 * 1 := by gcongr
    _ = |t - u| := by ring
