import OMAStatements.S_mo_513392
import Mathlib

open MvPolynomial

namespace OMA.P513392

noncomputable abbrev x : MvPolynomial (Fin 3) ℂ := X 0
noncomputable abbrev y : MvPolynomial (Fin 3) ℂ := X 1
noncomputable abbrev z : MvPolynomial (Fin 3) ℂ := X 2

/-- The counterexample (with u = 1 + x y). -/
noncomputable def G : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![(1 + x * y) ^ 3 * z + y ^ 2 * (1 + x * y) * (4 + 3 * x * y),
    y + 3 * x * (1 + x * y) ^ 2 * z + 3 * x * y ^ 2 * (4 + 3 * x * y),
    2 * x - 3 * x ^ 2 * y - x ^ 3 * z]

lemma d2 (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) ℂ) = 0 := by
  rw [← map_ofNat C 2]; exact pderiv_C

lemma d3 (i : Fin 3) : pderiv i (3 : MvPolynomial (Fin 3) ℂ) = 0 := by
  rw [← map_ofNat C 3]; exact pderiv_C

lemma d4 (i : Fin 3) : pderiv i (4 : MvPolynomial (Fin 3) ℂ) = 0 := by
  rw [← map_ofNat C 4]; exact pderiv_C

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma det_G : (OMA.S_mo_513392.jac G).det = C (-2) := by
  rw [Matrix.det_fin_three]
  simp only [OMA.S_mo_513392.jac, Matrix.of_apply, G, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, x, y, z, map_add, map_sub,
    Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
    smul_eq_mul, d2, d3, d4, Derivation.map_one_eq_zero]
  rw [show (C (-2) : MvPolynomial (Fin 3) ℂ) = -2 by rw [map_neg, map_ofNat]]
  ring

end OMA.P513392

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513392.main) := by
  intro h
  have hinj := h OMA.P513392.G ⟨-2, by norm_num, OMA.P513392.det_G⟩
  have e := @hinj ![0, 0, -1/4] ![1, -3/2, 13/2] (by
    funext i
    fin_cases i <;> simp [OMA.P513392.G] <;> norm_num)
  have := congrFun e 0
  simp at this
