import OMAStatements.S_mo_355739
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

open Matrix

private lemma dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma eq_zero_of_dotProduct_self_le_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : dotProduct x x ≤ 0) : x = 0 := by
  have hsum : ∑ i : Fin n, x i * x i = 0 :=
    le_antisymm hx (dotProduct_self_nonneg x)
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i)).mp hsum
  ext i
  exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))

theorem OMA.solution : type_of% @OMA.S_mo_355739.main := by
  intro n A lam hlam hsymm hellip
  have hdet_ne : A.det ≠ 0 := by
    intro hdet
    obtain ⟨x, hxne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hlow := (hellip x).1
    rw [hx0, dotProduct_zero] at hlow
    have hxx : dotProduct x x ≤ 0 := by nlinarith
    exact hxne (eq_zero_of_dotProduct_self_le_zero hxx)
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hinv_symm : A⁻¹.transpose = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymm]
  refine ⟨hunit, hinv_symm, fun y => ?_⟩
  let x : Fin n → ℝ := A⁻¹.mulVec y
  have hAx : A.mulVec x = y := by
    show A.mulVec (A⁻¹.mulVec y) = y
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hxy : dotProduct x y = dotProduct y x := dotProduct_comm x y
  have hxAy : dotProduct x (A.mulVec y) = dotProduct y y := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hAx]
  constructor
  · let v : Fin n → ℝ := x - lam • y
    have hv0 : 0 ≤ dotProduct v (A.mulVec v) :=
      le_trans (mul_nonneg hlam.le (dotProduct_self_nonneg v)) (hellip v).1
    have hAv : A.mulVec v = y - lam • A.mulVec y := by
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hAx]
    have hexp : dotProduct v (A.mulVec v) =
        dotProduct x y - 2 * lam * dotProduct y y + lam * lam * dotProduct y (A.mulVec y) := by
      rw [hAv]
      simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hxAy]
      ring
    have hup : dotProduct y (A.mulVec y) ≤ lam⁻¹ * dotProduct y y := (hellip y).2
    have hmul_up : lam * lam * dotProduct y (A.mulVec y) ≤ lam * dotProduct y y := by
      calc lam * lam * dotProduct y (A.mulVec y)
          ≤ lam * lam * (lam⁻¹ * dotProduct y y) := by
            exact mul_le_mul_of_nonneg_left hup (mul_self_nonneg lam)
        _ = (lam * lam⁻¹) * (lam * dotProduct y y) := by ring
        _ = lam * dotProduct y y := by rw [mul_inv_cancel₀ hlam.ne', one_mul]
    rw [← hxy]
    linarith
  · let w : Fin n → ℝ := lam • x - y
    have hw0 : 0 ≤ dotProduct w w := dotProduct_self_nonneg w
    have hexp : dotProduct w w =
        lam * lam * dotProduct x x - 2 * lam * dotProduct x y + dotProduct y y := by
      simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hxy]
      ring
    have hlow : lam * dotProduct x x ≤ dotProduct x y := by
      have := (hellip x).1
      rwa [hAx] at this
    have hmul_low : lam * lam * dotProduct x x ≤ lam * dotProduct x y := by
      calc lam * lam * dotProduct x x
          = lam * (lam * dotProduct x x) := by ring
        _ ≤ lam * dotProduct x y := mul_le_mul_of_nonneg_left hlow hlam.le
    have hlam_xy : lam * dotProduct x y ≤ dotProduct y y := by linarith
    have hres : dotProduct x y ≤ lam⁻¹ * dotProduct y y := by
      calc dotProduct x y
          = lam⁻¹ * (lam * dotProduct x y) := by
            rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
        _ ≤ lam⁻¹ * dotProduct y y :=
            mul_le_mul_of_nonneg_left hlam_xy (inv_nonneg.mpr hlam.le)
    rwa [hxy] at hres
