import OMAStatements.S_mo_422001
import Mathlib.Tactic

open OMA.S_mo_422001

namespace OMA.P_mo_422001

variable {K : Type*} [Field K]

@[simp] lemma m00 (a b c d : K) : mat2 a b c d 0 0 = a := rfl
@[simp] lemma m01 (a b c d : K) : mat2 a b c d 0 1 = b := rfl
@[simp] lemma m10 (a b c d : K) : mat2 a b c d 1 0 = c := rfl
@[simp] lemma m11 (a b c d : K) : mat2 a b c d 1 1 = d := rfl

lemma asMat (M : Matrix (Fin 2) (Fin 2) K) :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] lemma matMul (a b c d e f g h : K) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] lemma matNeg (a b c d : K) :
    -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] lemma matOne : (1 : Matrix (Fin 2) (Fin 2) K) = mat2 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma matEq (a b c d e f g h : K) :
    mat2 a b c d = mat2 e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by
  constructor
  · intro H
    exact ⟨congrArg (fun M => M 0 0) H, congrArg (fun M => M 0 1) H,
      congrArg (fun M => M 1 0) H, congrArg (fun M => M 1 1) H⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

lemma step (t : K) : fgStepLeft t = mat2 t t 0 t⁻¹ := by
  simp [fgStepLeft, fgEdge, fgLeft]

lemma cuff [LinearOrder K] [IsStrictOrderedRing K] (ts : List K)
    (hp : ∀ t ∈ ts, 0 < t) :
    ∃ u : K, cuffMonodromy ts = mat2 ts.prod u 0 ts.prod⁻¹ ∧
      0 < ts.prod ∧ 0 ≤ u ∧ (ts ≠ [] → 0 < u) := by
  induction ts with
  | nil => exact ⟨0, by simp [cuffMonodromy, matOne]⟩
  | cons t ts ih =>
    have ht := hp t (by simp)
    obtain ⟨u, hu, hprod, hnonneg, _⟩ := ih (fun x hx => hp x (by simp [hx]))
    have hpos : 0 < t * u + t * ts.prod⁻¹ :=
      add_pos_of_nonneg_of_pos (mul_nonneg ht.le hnonneg) (mul_pos ht (inv_pos.mpr hprod))
    refine ⟨_, ?_, mul_pos ht hprod, hpos.le, fun _ => hpos⟩
    simp [cuffMonodromy, step, hu, mul_inv_rev, mul_comm]

end OMA.P_mo_422001

open OMA.P_mo_422001

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_422001.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K inst t u a z ht hu ha hz h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, step t, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      norm_num [det2, fgEdge, fgRight, fgLeft, fgStepRight, fgDiag, matOne, matEq, mul_inv_rev, h]
      <;> (try (field_simp [ht, hu, ha, hz] <;> try ring))
      <;> (try simp only [and_true, true_and])
    all_goals
      first
      | rfl
      | exact matOne.symm
      | rw [matOne] <;> simp
      | exact h.symm
      | linear_combination h
      | skip
  · intro K inst ord strict ts hts hp
    obtain ⟨u, hu, hp', _, hpos⟩ := cuff ts hp
    change det2 (cuffMonodromy ts) = 1 ∧ _
    simp only [hu, det2, tr2, m00, m01, m10, m11, mul_zero, sub_zero,
      mul_inv_cancel₀ hp'.ne', true_and, hpos hts]
    intro hn
    have hsq : 0 < (ts.prod - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    by_contra hle
    have hmul := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hle)) hp'.le
    have he := inv_mul_cancel₀ hp'.ne'
    nlinarith only [hsq, hmul, he]
  · intro K inst l hl hl2
    have hd : l - l⁻¹ ≠ 0 := by
      intro h
      have he := inv_mul_cancel₀ hl
      apply hl2
      rw [← sub_eq_zero.mp h] at he
      simpa [pow_two] using he
    constructor
    · intro C
      rw [asMat C]
      simp only [det2, fgDiag, matMul, m00, m01, m10, m11, mul_zero, zero_mul, zero_add,
        add_zero, matEq]
      constructor
      · rintro ⟨hdet, _, hb, hc, _⟩
        have hb' : C 0 1 = 0 := by
          apply (mul_eq_zero.mp (show C 0 1 * (l - l⁻¹) = 0 by rw [mul_sub, mul_comm (C 0 1) l, ← hb, sub_self])).resolve_right hd
        have hc' : C 1 0 = 0 := by
          apply (mul_eq_zero.mp (show C 1 0 * (l - l⁻¹) = 0 by rw [mul_sub, hc, mul_comm l⁻¹, sub_self])).resolve_right hd
        simp [hb', hc'] at hdet
        have hne : C 0 0 ≠ 0 := by
          intro h
          simp [h] at hdet
        refine ⟨C 0 0, hne, rfl, hb', hc', ?_⟩
        calc
          C 1 1 = (C 0 0)⁻¹ * (C 0 0 * C 1 1) := (inv_mul_cancel_left₀ hne _).symm
          _ = (C 0 0)⁻¹ := by rw [hdet, mul_one]
      · rintro ⟨s, hs, ha, hb, hc, hh⟩
        simp [ha, hb, hc, hh, hs, mul_comm]
    · intro u v s x y hs hx hy
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals
        simp [cuffGlue, cuffDiag, fgDiag, inv2, tr2, det2, matEq, mul_inv_rev]
        <;> field_simp [hl, hd, hs, hx, hy] <;> (try ring) <;> simp
  · intro K inst a b c ha hb hc
    dsimp only
    have hA : tr2 (fgTorusA a b) = a * b + a * b⁻¹ + a⁻¹ * b⁻¹ := by
      simp [fgTorusA, fgRight, fgLeft, fgEdge, tr2]
      <;> ring
    have hB : tr2 (fgTorusB b c) = b * c + b * c⁻¹ + b⁻¹ * c⁻¹ := by
      simp [fgTorusB, fgRight, fgLeft, fgEdge, tr2]
      <;> ring
    have hC : tr2 (fgTorusA a b * inv2 (fgTorusB b c)) =
        a * c + c * a⁻¹ + c⁻¹ * a⁻¹ := by
      simp [fgTorusA, fgTorusB, fgRight, fgLeft, fgEdge, inv2, tr2]
      <;> field_simp [ha, hb, hc] <;> ring
    have hK : tr2 (fgTorusA a b * fgTorusB b c * inv2 (fgTorusA a b) *
        inv2 (fgTorusB b c)) = -((a * b * c) ^ 2 + ((a * b * c) ^ 2)⁻¹) := by
      simp [fgTorusA, fgTorusB, fgRight, fgLeft, fgEdge, inv2, tr2, mul_inv_rev, inv_pow]
      <;> field_simp [ha, hb, hc] <;> ring
    refine ⟨?_, ?_, hA, hB, hC, hK, ?_, ?_⟩
    · simp [fgTorusA, fgRight, fgLeft, fgEdge, det2]
      <;> field_simp [ha, hb] <;> ring
    · simp [fgTorusB, fgRight, fgLeft, fgEdge, det2]
      <;> field_simp [hb, hc] <;> ring
    · rw [hA, hB, hC, hK]
      simp [inv_pow, mul_inv_rev]
      <;> field_simp [ha, hb, hc] <;> ring
    · intro l p k s hl hl2 hp hs hk
      have hd : l - l⁻¹ ≠ 0 := by
        intro h
        have he := inv_mul_cancel₀ hl
        apply hl2
        rw [← sub_eq_zero.mp h] at he
        simpa [pow_two] using he
      have hprod : k * s / (l - l⁻¹) * (k / (s * (l - l⁻¹))) =
          1 + ((p + p⁻¹) / (l - l⁻¹)) ^ 2 := by
        calc
          _ = k ^ 2 / (l - l⁻¹) ^ 2 := by field_simp [hd, hs] <;> ring
          _ = _ := by rw [hk, add_div, div_self (pow_ne_zero _ hd), div_pow]
      have hfn : tr2 (fnTorusB l p k s) = k / (l - l⁻¹) * (s + s⁻¹) := by
        simp [tr2, fnTorusB]
        field_simp [hd, hs]
        <;> ring
      have hcomm (x y z : K) : tr2 (fgDiag l * mat2 x y y z * inv2 (fgDiag l) *
          inv2 (mat2 x y y z)) = 2 * (x * z) - (l ^ 2 + l⁻¹ ^ 2) * y ^ 2 := by
        simp [tr2, fgDiag, inv2]
        <;> field_simp [hl] <;> ring
      have hKfn : tr2 (fgDiag l * fnTorusB l p k s * inv2 (fgDiag l) *
          inv2 (fnTorusB l p k s)) = -(p ^ 2 + (p ^ 2)⁻¹) := by
        rw [fnTorusB, hcomm, hprod]
        simp [inv_pow]
        <;> field_simp [hl, hp, hd] <;> ring
      refine ⟨by simp [fgDiag, det2, hl], ?_, rfl, hfn, hKfn, ?_⟩
      · simp only [fnTorusB, det2, m00, m01, m10, m11]
        rw [hprod, pow_two]
        ring
      · intro h₁ h₂ h₃
        exact ⟨h₂.trans hA.symm, hfn.trans (h₃.trans hB.symm),
          hKfn.trans (by rw [h₁, hK])⟩
