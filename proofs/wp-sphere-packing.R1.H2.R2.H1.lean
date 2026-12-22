import OMAReductions.R_wp_sphere_packing_R1_H2_R2
import Mathlib

/-! Scaled D₅, following the parity correction method suggested in
@Eloitor's reduction https://github.com/lefttosolve2/open-math-agents/blob/caee3b7a8f6b62e8f0d82681eae775bba97f1661/reductions/wp-sphere-packing.R1.H2.R2.lean
-/
namespace ScaledD5
open MeasureTheory Module
noncomputable section
private abbrev E := EuclideanSpace ℝ (Fin 5)
private abbrev s := Real.sqrt 2
private abbrev e := EuclideanSpace.basisFun (Fin 5) ℝ

private def v (j : Fin 5) : E := WithLp.toLp 2 fun i =>
  if i = 0 then (if j = 0 then 2*s else -s) else if i = j then s else 0

private lemma determinant : e.toBasis.det v = 8*s := by
  rw [Basis.det_apply, Matrix.det_of_isUpperTriangular]
  · have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
    simp [Fin.prod_univ_succ, Basis.toMatrix_apply, e, v]
    ring_nf
    nlinarith [show s^5 = 4*s by rw [show s^5 = (s^2)^2*s by ring, hs]; ring]
  · intro i j h
    change j < i at h
    have h0 : i ≠ 0 := by omega
    simp [Basis.toMatrix_apply, e, v, h0, ne_of_gt h]

private lemma basis_exists : ∃ b : Basis (Fin 5) ℝ E, ⇑b = v ∧
    (volume (ZSpan.fundamentalDomain b)).toReal = 8*s := by
  have hu : IsUnit (e.toBasis.det v) := by
    rw [determinant, isUnit_iff_ne_zero]; unfold s; positivity
  obtain ⟨hl, ht⟩ := (e.toBasis.is_basis_iff_det).mpr hu
  let b := Basis.mk hl ht.ge
  have hb : ⇑b = v := Basis.coe_mk _ _
  refine ⟨b, hb, ?_⟩
  have hvol : volume (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    exact e.volume_parallelepiped
  rw [ZSpan.measure_fundamentalDomain b volume e.toBasis, hvol, mul_one, hb,
    determinant, abs_of_pos (by unfold s; positivity), ENNReal.toReal_ofReal (by unfold s; positivity)]

private def coords (c : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![2*c 0 - c 1 - c 2 - c 3 - c 4, c 1, c 2, c 3, c 4]

private lemma lincomb (c : Fin 5 → ℤ) (i : Fin 5) :
    (∑ j, c j • v j) i = s * coords c i := by
  fin_cases i <;> simp [Fin.sum_univ_succ, v, coords, zsmul_eq_mul] <;> ring

private lemma span_iff (x : E) :
    x ∈ Submodule.span ℤ (Set.range v) ↔
    ∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = s * z i := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨coords c, ⟨c 0, ?_⟩, lincomb c⟩
    simp [Fin.sum_univ_succ, coords]; ring
  · rintro ⟨z, ⟨k, hk⟩, hx⟩
    let c : Fin 5 → ℤ := ![k, z 1, z 2, z 3, z 4]
    have hc : coords c = z := by
      simp [Fin.sum_univ_succ] at hk
      funext i
      fin_cases i <;> simp [coords, c]
      omega
    refine ⟨c, ?_⟩
    ext i
    rw [lincomb, hc, hx]

-- Choose a parity correction at a coordinate of maximal rounding error.
private lemma adjust (n : ℤ) (a : ℝ) (ha : |a| ≤ 1/2) :
    ∃ d : ℤ, Even (n + d) ∧ |a - d| ≤ 1 - |a| := by
  by_cases hn : Even n
  · exact ⟨0, by simpa, by push_cast; rw [sub_zero]; linarith⟩
  rw [Int.even_iff] at hn
  rcases le_total 0 a with h | h
  · refine ⟨1, by rw [Int.even_iff]; omega, ?_⟩
    rw [abs_of_nonneg h] at ha ⊢
    push_cast
    rw [abs_of_nonpos (by linarith)]
    linarith
  · refine ⟨-1, by rw [Int.even_iff]; omega, ?_⟩
    rw [abs_of_nonpos h] at ha ⊢
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma rounding (y : Fin 5 → ℝ) :
    ∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∑ i, (y i - z i)^2 ≤ 5/4 := by
  let r := fun i => round (y i)
  let a := fun i => y i - (r i : ℝ)
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|)
    Finset.univ_nonempty
  have ht : |a k| ≤ 1/2 := abs_sub_round _
  obtain ⟨d, hd, he⟩ := adjust (∑ i, r i) (a k) ht
  let z := fun i => r i + if i = k then d else 0
  refine ⟨z, by simpa [z, Finset.sum_add_distrib] using hd, ?_⟩
  rw [← Finset.sum_erase_add _ _ hk]
  have hsum : ∑ i ∈ Finset.univ.erase k, (y i - z i)^2 ≤ 4 * |a k|^2 := by
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase k, |a k|^2 := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [z, if_neg (Finset.mem_erase.mp hi).1, add_zero]
        change a i ^ 2 ≤ _
        rw [← sq_abs (a i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hm i (Finset.mem_univ _)) _
      _ = _ := by simp [Finset.card_erase_of_mem hk]
  have hlast : (y k - z k)^2 ≤ (1 - |a k|)^2 := by
    simp only [z, if_true, Int.cast_add, ← sub_sub]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  apply (add_le_add hsum hlast).trans
  nlinarith [abs_nonneg (a k)]

private lemma cover (x : E) :
    ∃ w : E, (∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∀ i, w i = s * z i) ∧
      dist x w < 2 := by
  let y := fun i => x i / s
  obtain ⟨z, hz, h⟩ := rounding y
  let w : E := WithLp.toLp 2 fun i => s * z i
  refine ⟨w, ⟨z, hz, fun _ => rfl⟩, ?_⟩
  have hs : s ≠ 0 := by unfold s; positivity
  have hd : dist x w ^ 2 = 2 * ∑ i, (y i - z i)^2 := by
    rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.dist_eq, sq_abs, show x i - w i = s * (y i - z i) by
      change x i - s * z i = s * (x i / s - z i)
      rw [mul_sub, mul_div_cancel₀ _ hs], mul_pow, show s^2 = 2 from Real.sq_sqrt (by norm_num)]
  nlinarith

end
end ScaledD5

open ScaledD5 MeasureTheory

theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H2_R2.H1 := by
  obtain ⟨b, hb, hv⟩ := basis_exists
  refine ⟨b, ?_, hv, cover⟩
  rw [hb]
  exact Set.ext span_iff
