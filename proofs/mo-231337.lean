import OMAStatements.S_mo_231337
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open OMA.S_mo_231337 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_231337.main := by
  intro Z hZ
  let forms (n : ℕ) : Quartic := ⟨(n : ℤ) + 1, 0, 0, 0, 0⟩
  refine ⟨forms, ?_, ?_⟩
  · intro n
    have hp : (forms n).dehomogenize = C ((n : ℚ) + 1) * X ^ 4 := by
      simp [forms, Quartic.dehomogenize]
    refine ⟨?_, ?_, ?_⟩
    · rw [hp]
      exact natDegree_C_mul_X_pow 4 _ (by positivity)
    · simpa [forms, Quartic.height, Quartic.invariantI, Quartic.invariantJ] using hZ
    · have hs : (forms n).dehomogenize.Splits := by
        rw [hp]
        exact Splits.C_mul_X_pow _ 4
      let _ : Unique (forms n).dehomogenize.Gal := Gal.uniqueGalOfSplits _ hs
      exact ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩
  · intro m n hequiv
    obtain ⟨a, b, c, d, hdet, h⟩ := hequiv
    have hb' : ((m : ℤ) + 1) * b ^ 4 = 0 := by
      simpa [forms, Quartic.eval] using h 0 1
    have hb : b = 0 := by
      rcases mul_eq_zero.mp hb' with hm | hb
      · exact False.elim ((show (m : ℤ) + 1 ≠ 0 by positivity) hm)
      · exact eq_zero_of_pow_eq_zero hb
    have had : IsUnit (a * d) := by simpa [hb] using hdet
    have ha : IsUnit a := isUnit_of_mul_isUnit_left had
    have ha4 : a ^ 4 = 1 := by
      rcases Int.isUnit_eq_one_or ha with ha | ha <;> norm_num [ha]
    have hmn : ((m : ℤ) + 1) * a ^ 4 = (n : ℤ) + 1 := by
      simpa [forms, Quartic.eval] using h 1 0
    rw [ha4, mul_one] at hmn
    exact Int.ofNat.inj (add_right_cancel hmn)
