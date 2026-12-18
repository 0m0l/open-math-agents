import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2_H2_R3
import Mathlib

/-!
The nonzero remainder gives `E+j*p=M*p+M+r`. Positivity of E
forces `j≤M`, and `M+r<p` then identifies the exact residue.
-/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3.H1 := by
  intro M d j hd p q C hrem hhi
  let r := (j * p) % d
  let E := C - d * q
  have hp : p = M + d := rfl
  have hq : q = j * p / d := rfl
  have hC : C = M * p + M := by dsimp only [C]; ring
  have hr : r < d := Nat.mod_lt _ (by omega)
  have hrp : M + r < p := by omega
  have hdiv : r + d * q = j * p := by
    rw [hq]
    exact Nat.mod_add_div _ _
  have hE : E + d * q = C := Nat.sub_add_cancel hhi.le
  have heq : E + j * p = M * p + (M + r) := by omega
  have hj : j ≤ M := by
    by_contra! h
    have hprod := Nat.mul_le_mul_right p (show M + 1 ≤ j by omega)
    rw [add_mul, one_mul] at hprod
    omega
  have hprod := congrArg (fun t => t * p) (Nat.sub_add_cancel hj)
  rw [add_mul] at hprod
  have hrepr : E = M + r + (M - j) * p := by omega
  change M + 1 ≤ E % p
  rw [hrepr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrp]
  change 0 < r at hrem
  omega
