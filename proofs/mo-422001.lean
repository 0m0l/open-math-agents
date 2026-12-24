import OMAStatements.S_mo_422001
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Basic

namespace OMA.S_mo_422001.Helper

private lemma e00 {K : Type*} (a b c d : K) : mat2 a b c d 0 0 = a := rfl
private lemma e01 {K : Type*} (a b c d : K) : mat2 a b c d 0 1 = b := rfl
private lemma e10 {K : Type*} (a b c d : K) : mat2 a b c d 1 0 = c := rfl
private lemma e11 {K : Type*} (a b c d : K) : mat2 a b c d 1 1 = d := rfl

private lemma entries {K : Type*} {M N : Matrix (Fin 2) (Fin 2) K}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma matrix_mul {K : Type*} [Ring K] (a b c d e f g h : K) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  apply entries <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11]

private lemma matrix_one {K : Type*} [Ring K] :
    (1 : Matrix (Fin 2) (Fin 2) K) = mat2 1 0 0 1 := by
  apply entries <;> norm_num [Matrix.one_apply, e00, e01, e10, e11]

private lemma matrix_neg {K : Type*} [Ring K] (a b c d : K) :
    -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by
  apply entries <;> rfl

private lemma matrix_inv {K : Type*} [Ring K] (a b c d : K) :
    inv2 (mat2 a b c d) = mat2 d (-b) (-c) a := rfl

private lemma matrix_det {K : Type*} [Ring K] (a b c d : K) :
    det2 (mat2 a b c d) = a * d - b * c := rfl

private lemma matrix_tr {K : Type*} [Add K] (a b c d : K) :
    tr2 (mat2 a b c d) = a + d := rfl

private lemma inv_product {K : Type*} [Field K] (x y : K) :
    (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  field_simp [hx, hy]

private lemma stepL {K : Type*} [Field K] (t : K) :
    fgStepLeft t = mat2 t t 0 t⁻¹ := by
  simp [fgStepLeft, fgEdge, fgLeft, matrix_mul]

private lemma cuff_entries {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ts : List K) (hp : ∀ t ∈ ts, 0 < t) :
    ∃ x : K, 0 ≤ x ∧ (ts ≠ [] → 0 < x) ∧ 0 < ts.prod ∧
      cuffMonodromy ts = mat2 ts.prod x 0 ts.prod⁻¹ := by
  induction ts with
  | nil => exact ⟨0, le_rfl, fun h => (h rfl).elim, by simp,
      by simp [cuffMonodromy, matrix_one]⟩
  | cons t ts ih =>
    have ht := hp t (List.mem_cons_self ..)
    obtain ⟨x, hx, _, hprod, hM⟩ := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hpos : 0 < t * x + t * ts.prod⁻¹ :=
      add_pos_of_nonneg_of_pos (mul_nonneg ht.le hx) (mul_pos ht (inv_pos.mpr hprod))
    refine ⟨_, hpos.le, fun _ => hpos, mul_pos ht hprod, ?_⟩
    simp [cuffMonodromy, stepL, hM, matrix_mul, inv_product, mul_comm]

private lemma gap_ne_zero {K : Type*} [Field K] {x : K} (hx : x ≠ 0)
    (hx2 : x ^ 2 ≠ 1) : x - x⁻¹ ≠ 0 := by
  intro h
  apply hx2
  calc
    x ^ 2 = x * x := sq x
    _ = x * x⁻¹ := congrArg (x * ·) (sub_eq_zero.mp h)
    _ = 1 := mul_inv_cancel₀ hx

private lemma torusA_entries {K : Type*} [Field K] (a b : K) :
    fgTorusA a b = mat2 (a⁻¹ * b⁻¹ + a * b⁻¹) (-(a * b)) (-(a * b⁻¹)) (a * b) := by
  simp [fgTorusA, fgRight, fgEdge, fgLeft, matrix_mul, matrix_neg]
  apply entries <;> simp only [e00, e01, e10, e11] <;> ring

private lemma torusB_entries {K : Type*} [Field K] (b c : K) :
    fgTorusB b c = mat2 (b⁻¹ * c⁻¹) (-(b * c⁻¹)) (-(b⁻¹ * c⁻¹)) (b * c⁻¹ + b * c) := by
  simp [fgTorusB, fgLeft, fgEdge, fgRight, matrix_mul, matrix_neg]
  apply entries <;> simp only [e00, e01, e10, e11] <;> ring

private lemma diag_comm_trace {K : Type*} [Field K] (x p q r : K) (hx : x ≠ 0)
    (hd : p * r - q * q = 1) :
    tr2 (fgDiag x * mat2 p q q r * inv2 (fgDiag x) * inv2 (mat2 p q q r)) =
      2 - (x - x⁻¹)^2 * q^2 := by
  calc
    _ = 2 * (p * r - q * q) - (x - x⁻¹)^2 * q^2 := by
      simp [fgDiag, matrix_inv, matrix_mul, matrix_tr]
      field_simp [hx] <;> ring
    _ = _ := by rw [hd, mul_one]

end OMA.S_mo_422001.Helper

open OMA.S_mo_422001 OMA.S_mo_422001.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_422001.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ t u a z ht hu ha hz hu2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, stepL t, ?_, ?_, ?_, ?_, ?_⟩
    · simp [fgEdge, matrix_det, ht]
    · simp [fgEdge, matrix_mul, matrix_one, matrix_neg, ht]
    · simp [fgRight, matrix_det]
    · simp [fgLeft, matrix_det]
    · simp [fgLeft, fgRight, matrix_mul, matrix_one]
    · simp [fgLeft, fgRight, matrix_mul, matrix_one]
    · simp [fgRight, matrix_mul, matrix_one, matrix_neg]
    · simp [fgLeft, matrix_mul, matrix_one, matrix_neg]
    · simp [fgStepRight, fgRight, fgEdge, matrix_mul, matrix_neg]
    · simp [fgDiag, fgRight, fgEdge, matrix_mul, matrix_neg]
      apply entries <;> simp [e00, e01, e10, e11] <;> field_simp [ht, hu] <;>
        simp only [hu2] <;> ring
    · simp [fgDiag, fgLeft, fgEdge, matrix_mul]
      apply entries <;> simp [e00, e01, e10, e11] <;> field_simp [ht, hu] <;>
        simp only [hu2] <;> ring
    · simp [fgEdge, fgDiag, matrix_mul, inv_product, mul_comm, mul_neg]
    · simp [fgEdge, fgDiag, matrix_mul, inv_product, mul_comm, mul_neg]
  · intro K _ _ _ ts hts hp
    obtain ⟨x, _, hx, hp', hM⟩ := cuff_entries ts hp
    dsimp only
    rw [hM]
    simp only [matrix_det, matrix_tr, e00, e01, e10, e11, mul_zero, sub_zero,
      mul_inv_cancel₀ hp'.ne', true_and]
    refine ⟨hx hts, ?_⟩
    intro hn
    have hid : ts.prod + ts.prod⁻¹ - 2 = (ts.prod - 1)^2 / ts.prod := by
      field_simp [hp'.ne'] <;> ring
    rw [← sub_pos, hid]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hp'
  · intro K _ l hl hl2
    have hd := gap_ne_zero hl hl2
    constructor
    · intro C
      constructor
      · rintro ⟨hdet, hcomm⟩
        have h01 : C 0 1 * l⁻¹ = l * C 0 1 := by
          simpa [fgDiag, Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11] using
            congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hcomm
        have h10 : C 1 0 * l = l⁻¹ * C 1 0 := by
          simpa [fgDiag, Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11] using
            congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hcomm
        have z01 : C 0 1 = 0 := by
          have h : C 0 1 * (l - l⁻¹) = 0 := by linear_combination -h01
          exact (mul_eq_zero.mp h).resolve_right hd
        have z10 : C 1 0 = 0 := by
          have h : C 1 0 * (l - l⁻¹) = 0 := by linear_combination h10
          exact (mul_eq_zero.mp h).resolve_right hd
        have hprod : C 0 0 * C 1 1 = 1 := by simpa [det2, z01] using hdet
        have hs := left_ne_zero_of_mul_eq_one hprod
        refine ⟨C 0 0, hs, entries rfl z01 z10 ?_⟩
        change C 1 1 = (C 0 0)⁻¹
        calc
          C 1 1 = (C 0 0)⁻¹ * (C 0 0 * C 1 1) := by
            rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
          _ = (C 0 0)⁻¹ := by rw [hprod, mul_one]
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by simp [fgDiag, matrix_det, hs],
          by simp [fgDiag, matrix_mul, mul_comm]⟩
    · intro u v s s₁ s₂ hs hs₁ hs₂
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [cuffDiag, matrix_det]
      · simp [cuffDiag, fgDiag, matrix_inv, matrix_mul]
        apply entries <;> simp [e00, e01, e10, e11] <;> field_simp [hd, hl] <;> ring
      · simp [cuffGlue, cuffDiag, fgDiag, matrix_inv, matrix_mul, matrix_det, hs]
      · simp [cuffGlue, cuffDiag, fgDiag, matrix_inv, matrix_mul]
        apply entries <;> simp [e00, e01, e10, e11] <;> field_simp [hd, hl, hs] <;> ring
      · simp [cuffGlue, cuffDiag, fgDiag, matrix_inv, matrix_mul, inv_product]
        apply entries <;> simp [e00, e01, e10, e11] <;> ring
  · intro K _ a b c ha hb hc
    dsimp only
    have hdA : det2 (fgTorusA a b) = 1 := by
      rw [torusA_entries, matrix_det]
      field_simp [ha, hb] <;> ring
    have hdB : det2 (fgTorusB b c) = 1 := by
      rw [torusB_entries, matrix_det]
      field_simp [hb, hc] <;> ring
    have hA : tr2 (fgTorusA a b) = a * b + a * b⁻¹ + a⁻¹ * b⁻¹ := by
      rw [torusA_entries, matrix_tr]
      ring
    have hB : tr2 (fgTorusB b c) = b * c + b * c⁻¹ + b⁻¹ * c⁻¹ := by
      rw [torusB_entries, matrix_tr]
      ring
    have hC : tr2 (fgTorusA a b * inv2 (fgTorusB b c)) =
        a * c + c * a⁻¹ + c⁻¹ * a⁻¹ := by
      simp only [torusA_entries, torusB_entries, matrix_inv, matrix_mul, matrix_tr]
      field_simp [ha, hb, hc] <;> ring
    have hK : tr2 (fgTorusA a b * fgTorusB b c * inv2 (fgTorusA a b) * inv2 (fgTorusB b c)) =
        -((a * b * c)^2 + ((a * b * c)^2)⁻¹) := by
      simp only [torusA_entries, torusB_entries, matrix_inv, matrix_mul, matrix_tr]
      field_simp [ha, hb, hc] <;> ring
    refine ⟨hdA, hdB, hA, hB, hC, hK, ?_, ?_⟩
    · rw [hA, hB, hC, hK]
      field_simp [ha, hb, hc] <;> ring
    · intro l L k s hl hl2 hL hs hk
      have hd := gap_ne_zero hl hl2
      have hdet : det2 (fnTorusB l L k s) = 1 := by
        simp only [fnTorusB, matrix_det]
        calc
          _ = (k^2 - (L + L⁻¹)^2) / (l - l⁻¹)^2 := by
            field_simp [hd, hs] <;> ring
          _ = 1 := by rw [hk, add_sub_cancel_right, div_self (pow_ne_zero _ hd)]
      have htB : tr2 (fnTorusB l L k s) = k / (l - l⁻¹) * (s + s⁻¹) := by
        simp only [fnTorusB, matrix_tr]
        field_simp [hd, hs] <;> ring
      have htK : tr2 (fgDiag l * fnTorusB l L k s * inv2 (fgDiag l) * inv2 (fnTorusB l L k s)) =
          -(L^2 + (L^2)⁻¹) := by
        simp only [fnTorusB]
        rw [diag_comm_trace _ _ _ _ hl (by simpa only [fnTorusB, matrix_det] using hdet)]
        calc
          _ = 2 - (L + L⁻¹)^2 := by field_simp [hd] <;> ring
          _ = _ := by field_simp [hL] <;> ring
      refine ⟨by simp [fgDiag, matrix_det, hl], hdet, rfl, htB, htK, ?_⟩
      intro hL' hA' hB'
      refine ⟨hA'.trans hA.symm, htB.trans (hB'.trans hB.symm), ?_⟩
      rw [htK, hK, hL']
