import OMAStatements.S_mo_338367
import Mathlib

open OMA.S_mo_338367

theorem OMA.solution : type_of% @OMA.S_mo_338367.main := by
  have hn : ∀ (a : ℝ) (p : Fin 3 → ℝ), normSq3 (a • p) = a^2 * normSq3 p := by
    intro a p; simp [normSq3]; ring
  have h0 : ∀ p : Fin 3 → ℝ, 0 ≤ normSq3 p := by
    intro p; unfold normSq3; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp0 := h0 p
    have h1 : (0:ℝ) < 1 + normSq3 p := by linarith
    have e : normSq3 (kleinOfPoincare p) = 4 * normSq3 p / (1 + normSq3 p)^2 := by
      unfold kleinOfPoincare; rw [hn]; field_simp; ring
    constructor
    · rw [e, div_lt_one (by positivity)]
      nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 hp)]
    · have es : Real.sqrt (1 - normSq3 (kleinOfPoincare p)) = (1 - normSq3 p) / (1 + normSq3 p) := by
        rw [Real.sqrt_eq_iff_eq_sq]
        · rw [e]; field_simp; ring
        · rw [e, sub_nonneg, div_le_one (by positivity)]
          nlinarith [sq_nonneg (1 - normSq3 p)]
        · exact div_nonneg (by linarith) h1.le
      unfold poincareOfKlein
      rw [es]
      unfold kleinOfPoincare
      rw [smul_smul]
      have : 1 / (1 + (1 - normSq3 p) / (1 + normSq3 p)) * (2 / (1 + normSq3 p)) = 1 := by
        have h2 : 1 + (1 - normSq3 p) / (1 + normSq3 p) = 2 / (1 + normSq3 p) := by
          field_simp; ring
        rw [h2]; field_simp
      rw [this, one_smul]
  · intro x hx
    have hs : 0 < Real.sqrt (1 - normSq3 x) := Real.sqrt_pos.2 (by linarith)
    have hs2 : Real.sqrt (1 - normSq3 x)^2 = 1 - normSq3 x := Real.sq_sqrt (by linarith)
    have e : normSq3 (poincareOfKlein x) = (1 - Real.sqrt (1 - normSq3 x)) / (1 + Real.sqrt (1 - normSq3 x)) := by
      unfold poincareOfKlein; rw [hn]
      have : normSq3 x = 1 - Real.sqrt (1 - normSq3 x)^2 := by linarith
      generalize Real.sqrt (1 - normSq3 x) = s at *
      rw [this]; field_simp; ring
    constructor
    · rw [e, div_lt_one (by positivity)]; linarith
    · unfold kleinOfPoincare
      rw [e]
      unfold poincareOfKlein
      rw [smul_smul]
      have : 2 / (1 + (1 - Real.sqrt (1 - normSq3 x)) / (1 + Real.sqrt (1 - normSq3 x))) * (1 / (1 + Real.sqrt (1 - normSq3 x))) = 1 := by
        generalize Real.sqrt (1 - normSq3 x) = s at *
        have h2 : 1 + (1 - s) / (1 + s) = 2 / (1 + s) := by
          field_simp; ring
        rw [h2]; field_simp
      rw [this, one_smul]
  · intro u p c hu hc hc1 hp
    have hp0 := h0 p
    have h1 : (0:ℝ) < 1 + normSq3 p := by linarith
    have h1c : (0:ℝ) < 1 - c := by linarith
    have e1 : normSq3 (p - c • u) = normSq3 p - 2 * c * dot3 p u + c^2 * normSq3 u := by
      simp [normSq3, dot3]; ring
    have e2 : normSq3 (p - u) = normSq3 p - 2 * dot3 p u + normSq3 u := by
      simp [normSq3, dot3]; ring
    have e3 : normSq3 (kleinOfPoincare p) = 4 * normSq3 p / (1 + normSq3 p)^2 := by
      unfold kleinOfPoincare; rw [hn]; field_simp; ring
    have e4 : dot3 (kleinOfPoincare p) u = 2 * dot3 p u / (1 + normSq3 p) := by
      unfold kleinOfPoincare; simp [dot3]; ring
    have hpos : 0 < (1 - normSq3 p) + 2 * c * (normSq3 p - dot3 p u) := by
      have := h0 (p - u)
      rw [e2, hu] at this
      nlinarith [mul_pos (sub_pos.2 hp) h1c, mul_nonneg hc.le this]
    have key : horoQuad ((c / (1 - c)) ^ 2) u (kleinOfPoincare p) =
        (normSq3 p - 2 * c * dot3 p u - 1 + 2 * c) * ((1 - normSq3 p) + 2 * c * (normSq3 p - dot3 p u))
          / ((1 + normSq3 p)^2 * (1 - c)^2) := by
      unfold horoQuad; rw [e3, e4]; field_simp; ring
    have hD : (1 + normSq3 p)^2 * (1 - c)^2 ≠ 0 := by positivity
    rw [key, e1, hu, div_eq_zero_iff, or_iff_left hD, mul_eq_zero, or_iff_left hpos.ne']
    constructor <;> intro h <;> linear_combination h
  · intro lam u x hl hu
    constructor
    · intro h
      unfold horoQuad at h
      nlinarith [mul_nonneg hl.le (sq_nonneg (1 - dot3 x u))]
    · constructor
      · rintro ⟨h, hx⟩
        unfold horoQuad at h
        rw [hx, sub_self, zero_add, mul_eq_zero, or_iff_right hl.ne', sq_eq_zero_iff] at h
        unfold dot3 at h
        unfold normSq3 at hx hu
        have s : (x 0 - u 0)^2 + (x 1 - u 1)^2 + (x 2 - u 2)^2 = 0 := by
          linear_combination hx + hu + 2 * h
        have a := sq_nonneg (x 0 - u 0)
        have b := sq_nonneg (x 1 - u 1)
        have c := sq_nonneg (x 2 - u 2)
        funext i
        fin_cases i
        · exact sub_eq_zero.1 (sq_eq_zero_iff.1 (show (x 0 - u 0)^2 = 0 by linarith))
        · exact sub_eq_zero.1 (sq_eq_zero_iff.1 (show (x 1 - u 1)^2 = 0 by linarith))
        · exact sub_eq_zero.1 (sq_eq_zero_iff.1 (show (x 2 - u 2)^2 = 0 by linarith))
      · rintro rfl
        have : dot3 x x = 1 := by
          rw [← hu]; unfold dot3 normSq3; ring
        refine ⟨?_, hu⟩
        unfold horoQuad; rw [hu, this]; ring
  · intro lam x hl
    have : (1:ℝ) + lam ≠ 0 := by positivity
    simp [horoQuad, normSq3, dot3]
    field_simp
    ring
  · intro lam uHom
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [uHom, quadFormC, minkMatC, Fin.sum_univ_four, Matrix.diagonal]
    · simp [uHom, quadFormC, horoMatC, Fin.sum_univ_four]
      ring
    · funext i
      fin_cases i <;> simp [uHom, horoMatC, minkMatC, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.diagonal] <;> ring
    · intro t
      have m : t • minkMatC - horoMatC lam = Matrix.of ![![t-1, 0, 0, 0], ![0, t-1, 0, 0], ![0, 0, t-(1+lam), lam], ![0, 0, lam, -t-(lam-1)]] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [horoMatC, minkMatC, Matrix.diagonal] <;> ring
      rw [m]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
  · intro b hb
    constructor
    · intro z hz h1 _
      rw [LinearIndependent.pair_iff]
      intro s t h
      have a0 := congrFun h 0
      have a1 := congrFun h 1
      have a2 := congrFun h 2
      have a3 := congrFun h 3
      simp [minkMatC, diagQuadC, Matrix.mulVec_diagonal] at a0 a1 a2 a3
      have key : ∀ i, z i ≠ 0 → s + t * b i = 0 := by
        intro i hi
        fin_cases i
        · exact (mul_eq_zero.1 (show (s + t * b 0) * z 0 = 0 by linear_combination a0)).resolve_right hi
        · exact (mul_eq_zero.1 (show (s + t * b 1) * z 1 = 0 by linear_combination a1)).resolve_right hi
        · exact (mul_eq_zero.1 (show (s + t * b 2) * z 2 = 0 by linear_combination a2)).resolve_right hi
        · exact (mul_eq_zero.1 (show (s + t * b 3) * z 3 = 0 by linear_combination -a3)).resolve_right hi
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
      simp only [Pi.zero_apply] at hi
      by_cases ht : t = 0
      · have := key i hi
        rw [ht, zero_mul, add_zero] at this
        exact ⟨this, ht⟩
      · exfalso
        have other : ∀ j, j ≠ i → z j = 0 := by
          intro j hj
          by_contra hzj
          exact hj (hb (mul_left_cancel₀ ht (by linear_combination key j hzj - key i hi)))
        simp [quadFormC, minkMatC, Fin.sum_univ_four, Matrix.diagonal] at h1
        apply hi
        fin_cases i <;> simp [other] at h1 ⊢ <;> exact h1
    · intro t
      have m : t • minkMatC - diagQuadC b = Matrix.diagonal ![t - b 0, t - b 1, t - b 2, -t + b 3] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diagQuadC, minkMatC, Matrix.diagonal]
      rw [m, Matrix.det_diagonal, Fin.prod_univ_four]
      simp
      ring
