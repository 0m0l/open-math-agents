import OMAStatements.S_mo_332026
import Mathlib

/-!
`f (x, y) = (5x/16, y)` is linear and contracts distances, so it maps each side of `T` onto the
corresponding side of `T'`. The sides are `l = (20, 20, 32)` and `l' = (13, 13, 10)`;
`l 0 + l 1 - l 2 = 8`, while for any labeling the corresponding combination for `T'` is
`36 - 2 l'(σ 2) ≥ 10`.
-/

open OMA.S_mo_332026

namespace OMA.P_mo_332026

/-- The horizontal contraction. -/
noncomputable def g : E →ₗ[ℝ] E where
  toFun v := !₂[5 / 16 * v 0, v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

lemma g_apply (v : E) : g v = !₂[5 / 16 * v 0, v 1] := rfl

lemma dist2 (v w : E) : dist v w = Real.sqrt ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

end OMA.P_mo_332026

open OMA.P_mo_332026 in
theorem OMA.solution : type_of% @OMA.S_mo_332026.main := by
  have hA : g A = A' := by
    ext i; fin_cases i <;> simp [g_apply, A, A'] <;> norm_num
  have hB : g B = B' := by
    ext i; fin_cases i <;> simp [g_apply, B, B'] <;> norm_num
  have hC : g C = C' := by
    ext i; fin_cases i <;> simp [g_apply, C, C']
  have hlip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [dist2, dist2, NNReal.coe_one, one_mul]
    apply Real.sqrt_le_sqrt
    simp only [g_apply]
    simp
    nlinarith [sq_nonneg (v 0 - w 0)]
  refine ⟨⟨g, hlip, hA, hB, hC, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hA, ← hB]; exact image_segment ℝ g.toAffineMap A B
  · rw [← hB, ← hC]; exact image_segment ℝ g.toAffineMap B C
  · rw [← hC, ← hA]; exact image_segment ℝ g.toAffineMap C A
  · intro σ
    have sq : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x ^ 2) = x := fun x hx => Real.sqrt_sq hx
    have hl0 : l 0 = 20 := by
      simp [l, dist2, B, C]
      rw [show (16 : ℝ) ^ 2 + 12 ^ 2 = 20 ^ 2 by norm_num, sq _ (by norm_num)]
    have hl1 : l 1 = 20 := by
      simp [l, dist2, C, A]
      rw [show (16 : ℝ) ^ 2 + 12 ^ 2 = 20 ^ 2 by norm_num, sq _ (by norm_num)]
    have hl2 : l 2 = 32 := by
      simp [l, dist2, A, B]
      rw [show ((-16 : ℝ) - 16) ^ 2 = 32 ^ 2 by norm_num, sq _ (by norm_num)]
    have hm : ∀ i, l' i = if i = 2 then 10 else 13 := by
      intro i
      fin_cases i
      · simp [l', dist2, B', C']
        rw [show (5 : ℝ) ^ 2 + 12 ^ 2 = 13 ^ 2 by norm_num, sq _ (by norm_num)]
      · simp [l', dist2, C', A']
        rw [show (5 : ℝ) ^ 2 + 12 ^ 2 = 13 ^ 2 by norm_num, sq _ (by norm_num)]
      · simp [l', dist2, A', B']
        rw [show ((-5 : ℝ) - 5) ^ 2 = 10 ^ 2 by norm_num, sq _ (by norm_num)]
    refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
    rw [hl0, hl1, hl2, hm, hm, hm]
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    generalize σ 0 = a at h01 h02
    generalize σ 1 = b at h01 h12
    generalize σ 2 = c at h12 h02
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> norm_num
