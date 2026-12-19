import OMAStatements.S_mo_131272
import Mathlib
/- Finite checks by decide; the GL_2 part: an upper-triangular conjugate gives an eigenvector (x, y) of s with eigenvalue l = q x + p d y, so d = l * l. -/

namespace OMA.P_mo_131272
open OMA.S_mo_131272

theorem gl2 (K : Type) [CommRing K]
    (hdom : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    (h10 : (1 : K) ≠ 0) (d : K) (hnonsq : ∀ t : K, t * t ≠ d)
    (g gInv : Fin 2 → Fin 2 → K) (h1 : mat2Mul g gInv = mat2One)
    (h2 : mat2Mul gInv g = mat2One) :
    ¬ isUpperTri2 (mat2Mul (mat2Mul g (ellipticS d)) gInv) := by
  intro hup
  have A : gInv 1 0 * g 0 0 + gInv 1 1 * g 1 0 = 0 := by
    have e := congrFun (congrFun h2 1) 0; simpa [mat2Mul, mat2One, mat2] using e
  have B : gInv 1 0 * g 0 1 + gInv 1 1 * g 1 1 = 1 := by
    have e := congrFun (congrFun h2 1) 1; simpa [mat2Mul, mat2One, mat2] using e
  have C : gInv 0 0 * g 0 0 + gInv 0 1 * g 1 0 = 1 := by
    have e := congrFun (congrFun h2 0) 0; simpa [mat2Mul, mat2One, mat2] using e
  have D : gInv 0 0 * g 0 1 + gInv 0 1 * g 1 1 = 0 := by
    have e := congrFun (congrFun h2 0) 1; simpa [mat2Mul, mat2One, mat2] using e
  have E : g 0 0 * gInv 0 0 + g 0 1 * gInv 1 0 = 1 := by
    have e := congrFun (congrFun h1 0) 0; simpa [mat2Mul, mat2One, mat2] using e
  have H : g 1 1 * gInv 0 0 + g 1 0 * d * gInv 1 0 = 0 := by
    have e := hup
    simp [isUpperTri2, mat2Mul, ellipticS, mat2] at e
    linear_combination e
  set p := g 0 0
  set q := g 0 1
  set r := g 1 0
  set u := g 1 1
  set x := gInv 0 0
  set z := gInv 0 1
  set y := gInv 1 0
  set w := gInv 1 1
  have g1 : x = (q * x + p * d * y) * y := by
    linear_combination (-x) * B + w * H - d * y * A
  have g2 : d * y = (q * x + p * d * y) * x := by
    linear_combination (-d * y) * C + z * H + (-x) * D
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0, mul_zero] at g1
    rw [g1, hy0] at E
    simp at E
    exact h10 E.symm
  have : (d - (q * x + p * d * y) * (q * x + p * d * y)) * y = 0 := by
    linear_combination g2 + (q * x + p * d * y) * g1
  rcases hdom _ _ this with h | h
  · exact hnonsq (q * x + p * d * y) (by linear_combination -h)
  · exact hy h

end OMA.P_mo_131272

open OMA.S_mo_131272 OMA.P_mo_131272 in
theorem OMA.solution : type_of% @OMA.S_mo_131272.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n f g h w wInv
    refine ⟨rfl, rfl, rfl, fun hw hw' => ⟨?_, ?_⟩⟩
    · funext x
      have := congrFun hw' (g (wInv x))
      simp only [permConj, permComp, permId] at this ⊢
      rw [this]
    · funext x
      have := congrFun hw x
      simpa [permConj, permComp, permId] using this
  · intro K _ hdom h10 d hnonsq
    refine ⟨fun a b a' b' => ⟨?_, ?_⟩, fun g gInv h1 h2 => gl2 K hdom h10 d hnonsq g gInv h1 h2⟩
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mat2Mul, ellipticTorusElem, ellipticS, mat2] <;> ring
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mat2Mul, ellipticTorusElem, ellipticS, mat2] <;> ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by decide, by decide, ?_⟩
      unfold inW_s1s3
      rintro x (rfl|rfl|rfl|rfl) <;> decide
    · refine ⟨by decide, by decide, ?_⟩
      unfold inW_s1s3
      rintro x (rfl|rfl|rfl|rfl) <;> decide
    · unfold inW_s1s3; decide
    · intro x hx
      exact ⟨hx, rfl⟩
    · intro x
      unfold fixedByConj inW_s1s3
      constructor
      · rintro ⟨(rfl|rfl|rfl|rfl), h⟩ <;> revert h <;> decide
      · rintro (rfl|rfl) <;> decide
    · unfold fixedByConj inW_s1s3; decide
    · unfold fixedByConj inW_s1s3; decide
  · refine ⟨?_, ?_, by decide, by decide, ?_⟩
    · intro K _ a b c hab hac hbc
      intro ds ds'
      refine ⟨fun M hM => ?_, ?_, ?_⟩
      · have m01 : M 0 1 = 0 := hab _ (by
          have := congrFun (congrFun hM 0) 1
          simp [mat4Mul, diag4, ds] at this
          first | linear_combination this | linear_combination -this)
        have m10 : M 1 0 = 0 := hab _ (by
          have := congrFun (congrFun hM 1) 0
          simp [mat4Mul, diag4, ds] at this
          first | linear_combination this | linear_combination -this)
        have m02 : M 0 2 = 0 := hac _ (by
          have := congrFun (congrFun hM 0) 2
          simp [mat4Mul, diag4, ds] at this
          first | linear_combination this | linear_combination -this)
        have m20 : M 2 0 = 0 := hac _ (by
          have := congrFun (congrFun hM 2) 0
          simp [mat4Mul, diag4, ds] at this
          first | linear_combination this | linear_combination -this)
        have m03 : M 0 3 = 0 := hac _ (by
          have := congrFun (congrFun hM 0) 3
          simp [mat4Mul, diag4, ds] at this
          first | linear_combination this | linear_combination -this)
        have m30 : M 3 0 = 0 := hac _ (by
          have := congrFun (congrFun hM 3) 0
          simp [mat4Mul, diag4, ds] at this
          first | linear_combination this | linear_combination -this)
        funext i j
        fin_cases i <;> fin_cases j <;> simp [mat4Mul, diag4, ds', m01, m10, m02, m20, m03, m30] <;> ring
      · funext i j
        fin_cases i <;> fin_cases j <;> simp [mat4Mul, diag4, ds', witnessE12]
      · intro h
        have := congrFun (congrFun h 1) 2
        simp [mat4Mul, diag4, ds, witnessE12] at this
        exact hbc this.symm
    · unfold rootSetJ1 rootSetJ23
      intro h
      have := h 0 rfl
      simp at this
    · unfold inW_s1 inW_s2s3
      rintro x (rfl|rfl)
      · exact ⟨by decide, permId 4, by decide, by decide⟩
      · exact ⟨by decide, s4_s3, by decide, by decide⟩
