import OMAStatements.S_mo_277400
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_277400

private theorem dual_dual {rows cols : ℕ} (shape : SchubertIndex rows cols) :
    dual (dual shape) = shape := by
  apply Subtype.ext
  funext i
  change (shape.val i.rev.rev).rev.rev = shape.val i
  simp only [Fin.rev_rev]

private theorem diagonalPair {rows cols : ℕ} (scale mass : ℝ)
    (shape : SchubertIndex rows cols) :
    schubertPair scale mass shape shape =
      (mass * hookProduct (rectangle rows cols) / scale ^ (2 * boxCount shape)) *
        starCoefficient shape := by
  simp [schubertPair, poincarePair, dual_dual]

private def empty : SchubertIndex 2 2 :=
  ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

private def oneBox : SchubertIndex 2 2 :=
  ⟨fun i => if i = 0 then 1 else 0, by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := Fin.le_zero_iff.mp (hj ▸ hij)
      simp [hi, hj]
    · simp [hj]⟩

private theorem not_orthonormal (scale mass : ℝ) (hscale : 0 < scale) :
    ¬ SchubertOrthonormal 2 2 scale mass := by
  intro h
  have rectangleHooks : hookProduct (rectangle 2 2) = 12 := by decide
  have emptyDegree : boxCount empty = 0 := by decide
  have emptyHooks : hookProduct empty = 1 := by decide
  have emptyDualHooks : hookProduct (dual empty) = 12 := by decide
  have mass_eq : mass = 1 := by
    have he := h.1 empty
    norm_num [diagonalPair, starCoefficient, rectangleHooks, emptyDegree,
      emptyHooks, emptyDualHooks, mul_assoc] at he
    exact he
  have oneBoxDegree : boxCount oneBox = 1 := by decide
  have oneBoxHooks : hookProduct oneBox = 1 := by decide
  have oneBoxDualHooks : hookProduct (dual oneBox) = 3 := by decide
  have scale_sq : scale ^ 2 = 4 := by
    have ho := h.1 oneBox
    norm_num [diagonalPair, starCoefficient, mass_eq, rectangleHooks, oneBoxDegree,
      oneBoxHooks, oneBoxDualHooks, ← mul_div_right_comm] at ho
    have hpow := (div_eq_iff (pow_ne_zero 2 hscale.ne')).mp ho
    simpa using hpow.symm
  have rectangleDegree : boxCount (rectangle 2 2) = 4 := by decide
  have rectangleDualHooks : hookProduct (dual (rectangle 2 2)) = 1 := by decide
  have scale_pow : scale ^ 8 = 256 := by
    rw [show scale ^ 8 = (scale ^ 2) ^ 4 from pow_mul scale 2 4, scale_sq]
    norm_num
  have hr := h.1 (rectangle 2 2)
  norm_num [diagonalPair, starCoefficient, mass_eq, rectangleHooks, rectangleDegree,
    rectangleDualHooks, scale_pow] at hr

end OMA.S_mo_277400

open OMA.S_mo_277400 in
theorem OMA.solution : type_of% @OMA.S_mo_277400.main := by
  constructor
  · intro rows cols scale mass _ _ shape other hne
    simp [schubertPair, poincarePair, dual_dual, hne]
  · intro scale mass hscale _ h
    exact not_orthonormal scale mass hscale (h 2 2)
