import OMAStatements.S_arxiv_2111_08989
import Mathlib

/-!
Proof of `OMA.S_arxiv_2111_08989.main`: explicit `2 × 2` Cayley–Hamilton SPD square root,
upper-triangular `SO(2)` factorization, Remark `rem:Q`, chain-rule Helmholtz PDE transformation
with Schwarz symmetry, and interface conormal derivative scaling.
-/

namespace Arxiv211108989Aux

open OMA.S_arxiv_2111_08989

private lemma mat2_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma det2 (a b c d : ℝ) :
    Matrix.det (Matrix.of ![![a, b], ![c, d]]) = a * d - b * c := by
  rw [Matrix.det_fin_two]; rfl

/-- Explicit symmetric positive-definite square root of any `2 × 2` real SPD matrix `B`. -/
private lemma exists_spd_sqrt (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : B.transpose = B) (h00 : 0 < B 0 0) (hdet : 0 < B.det) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.transpose = A ∧ 0 < A 0 0 ∧ 0 < A.det ∧ A * A = B := by
  have h10 : B 1 0 = B 0 1 := by
    have := congrFun (congrFun hsym 0) 1
    simpa [Matrix.transpose_apply] using this
  have hd : B 0 0 * B 1 1 - B 0 1 ^ 2 = B.det := by
    rw [Matrix.det_fin_two, h10]; ring
  have h11 : 0 < B 1 1 := by nlinarith [sq_nonneg (B 0 1)]
  let s : ℝ := Real.sqrt B.det
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdet
  have hs_sq : s ^ 2 = B.det := Real.sq_sqrt hdet.le
  let t : ℝ := Real.sqrt (B 0 0 + B 1 1 + 2 * s)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = B 0 0 + B 1 1 + 2 * s := Real.sq_sqrt (by linarith)
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(B 0 0 + s) / t, B 0 1 / t], ![B 0 1 / t, (B 1 1 + s) / t]]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.transpose_apply]
  · simp only [A, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero]
    positivity
  · rw [det2]
    have hnum : (B 0 0 + s) * (B 1 1 + s) - B 0 1 ^ 2 = s * t ^ 2 := by
      rw [ht_sq]; nlinarith [hd, hs_sq]
    have hdetA : ((B 0 0 + s) / t) * ((B 1 1 + s) / t) - (B 0 1 / t) * (B 0 1 / t) = s := by
      field_simp [ht_pos.ne']
      linarith [hnum]
    rw [hdetA]; exact hs_pos
  · ext i j; rw [mat2_mul A A i j]
    fin_cases i <;> fin_cases j <;>
      simp only [A, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, h10]
    · field_simp [ht_pos.ne']; rw [ht_sq]; nlinarith [hd, hs_sq]
    · field_simp [ht_pos.ne']; rw [ht_sq]; ring
    · field_simp [ht_pos.ne']; rw [ht_sq]; ring
    · field_simp [ht_pos.ne']; rw [ht_sq]; nlinarith [hd, hs_sq]

private lemma chain_p1 (S : Matrix (Fin 2) (Fin 2) ℝ) (U : ℝ × ℝ → ℂ)
    (hU : Differentiable ℝ U) (p : ℝ × ℝ) :
    p1 (fun x => U (matAct S x)) p =
      (S 0 0 : ℂ) * p1 U (matAct S p) + (S 1 0 : ℂ) * p2 U (matAct S p) := by
  let q := matAct S p
  let L : ℝ × ℝ →L[ℝ] ℂ := fderiv ℝ U q
  have hUq : HasFDerivAt U L q := (hU q).hasFDerivAt
  have hφ : HasDerivAt (fun t : ℝ => matAct S (t, p.2)) (S 0 0, S 1 0) p.1 := by
    have h1 : HasDerivAt (fun t : ℝ => S 0 0 * t + S 0 1 * p.2) (S 0 0) p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul (S 0 0)).add_const (S 0 1 * p.2)
    have h2 : HasDerivAt (fun t : ℝ => S 1 0 * t + S 1 1 * p.2) (S 1 0) p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul (S 1 0)).add_const (S 1 1 * p.2)
    exact h1.prodMk h2
  have hcomp : HasDerivAt (fun t : ℝ => U (matAct S (t, p.2))) (L (S 0 0, S 1 0)) p.1 :=
    hUq.comp_hasDerivAt p.1 hφ
  have hU1 : p1 U q = L (1, 0) := by
    have h1 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (hUq.comp_hasDerivAt q.1 h1).deriv
  have hU2 : p2 U q = L (0, 1) := by
    have h2 : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hUq.comp_hasDerivAt q.2 h2).deriv
  rw [p1, hcomp.deriv, hU1, hU2]
  have hvec : (S 0 0, S 1 0) = S 0 0 • ((1 : ℝ), (0 : ℝ)) + S 1 0 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

private lemma chain_p2 (S : Matrix (Fin 2) (Fin 2) ℝ) (U : ℝ × ℝ → ℂ)
    (hU : Differentiable ℝ U) (p : ℝ × ℝ) :
    p2 (fun x => U (matAct S x)) p =
      (S 0 1 : ℂ) * p1 U (matAct S p) + (S 1 1 : ℂ) * p2 U (matAct S p) := by
  let q := matAct S p
  let L : ℝ × ℝ →L[ℝ] ℂ := fderiv ℝ U q
  have hUq : HasFDerivAt U L q := (hU q).hasFDerivAt
  have hφ : HasDerivAt (fun t : ℝ => matAct S (p.1, t)) (S 0 1, S 1 1) p.2 := by
    have h1 : HasDerivAt (fun t : ℝ => S 0 0 * p.1 + S 0 1 * t) (S 0 1) p.2 := by
      simpa using ((hasDerivAt_id p.2).const_mul (S 0 1)).const_add (S 0 0 * p.1)
    have h2 : HasDerivAt (fun t : ℝ => S 1 0 * p.1 + S 1 1 * t) (S 1 1) p.2 := by
      simpa using ((hasDerivAt_id p.2).const_mul (S 1 1)).const_add (S 1 0 * p.1)
    exact h1.prodMk h2
  have hcomp : HasDerivAt (fun t : ℝ => U (matAct S (p.1, t))) (L (S 0 1, S 1 1)) p.2 :=
    hUq.comp_hasDerivAt p.2 hφ
  have hU1 : p1 U q = L (1, 0) := by
    have h1 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (hUq.comp_hasDerivAt q.1 h1).deriv
  have hU2 : p2 U q = L (0, 1) := by
    have h2 : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hUq.comp_hasDerivAt q.2 h2).deriv
  rw [p2, hcomp.deriv, hU1, hU2]
  have hvec : (S 0 1, S 1 1) = S 0 1 • ((1 : ℝ), (0 : ℝ)) + S 1 1 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

private lemma diff_p1_p2 {U : ℝ × ℝ → ℂ} (hU : ContDiff ℝ 2 U) :
    Differentiable ℝ (p1 U) ∧ Differentiable ℝ (p2 U) ∧
    (∀ q : ℝ × ℝ, p2 (p1 U) q = p1 (p2 U) q) := by
  have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hfU : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hfd : Differentiable ℝ (fderiv ℝ U) := hfU.differentiable (by norm_num)
  have hp1_eq : p1 U = fun q => fderiv ℝ U q (1, 0) := by
    ext q
    have h1 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact ((hUd q).hasFDerivAt.comp_hasDerivAt q.1 h1).deriv
  have hp2_eq : p2 U = fun q => fderiv ℝ U q (0, 1) := by
    ext q
    have h2 : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact ((hUd q).hasFDerivAt.comp_hasDerivAt q.2 h2).deriv
  have hd1 : Differentiable ℝ (p1 U) := by
    rw [hp1_eq]
    exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).differentiable.comp hfd
  have hd2 : Differentiable ℝ (p2 U) := by
    rw [hp2_eq]
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).differentiable.comp hfd
  have hsym : ∀ q : ℝ × ℝ, p2 (p1 U) q = p1 (p2 U) q := by
    intro q
    have hS : IsSymmSndFDerivAt ℝ U q :=
      hU.contDiffAt.isSymmSndFDerivAt (by simp)
    have hL1 : p2 (p1 U) q = fderiv ℝ (fderiv ℝ U) q (0, 1) (1, 0) := by
      rw [hp1_eq]
      let ev1 : (ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))
      have hc := ev1.hasFDerivAt.comp q (hfd q).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      unfold p2; simpa [ev1, Function.comp_def] using (hc.comp_hasDerivAt q.2 h2).deriv
    have hL2 : p1 (p2 U) q = fderiv ℝ (fderiv ℝ U) q (1, 0) (0, 1) := by
      rw [hp2_eq]
      let ev2 : (ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))
      have hc := ev2.hasFDerivAt.comp q (hfd q).hasFDerivAt
      have h1 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      unfold p1; simpa [ev2, Function.comp_def] using (hc.comp_hasDerivAt q.1 h1).deriv
    rw [hL1, hL2]
    exact hS.eq (0, 1) (1, 0)
  exact ⟨hd1, hd2, hsym⟩

private lemma main_for (ε : Matrix (Fin 2) (Fin 2) ℝ)
    (hsymε : ε.transpose = ε) (hε00 : 0 < ε 0 0) (hdetε : 0 < ε.det) :
    let M := ε.det⁻¹ • ε
    M.transpose = M ∧ 0 < M 0 0 ∧ 0 < M.det ∧
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.transpose = A ∧
      0 < A 0 0 ∧
      0 < A.det ∧
      A * A = M⁻¹ ∧
      let α := Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2)
      let Q := qRot A
      let T := Q * A
      0 < α ∧
      Q.transpose * Q = 1 ∧
      Q * Q.transpose = 1 ∧
      Q.det = 1 ∧
      T 1 0 = 0 ∧
      T 0 0 = α ∧
      T 1 1 = A.det / α ∧
      0 < T 0 0 ∧
      0 < T 1 1 ∧
      (∀ p : ℝ × ℝ, (matAct T p).2 = 0 ↔ p.2 = 0) ∧
      (∀ p : ℝ × ℝ, 0 < (matAct T p).2 ↔ 0 < p.2) ∧
      (∀ p : ℝ × ℝ, (matAct T p).2 < 0 ↔ p.2 < 0) ∧
      (∀ c : ℝ, 0 < c → (c • T) 1 0 = 0 ∧ (c • T) * M * (c • T).transpose = (c ^ 2) • 1) ∧
      (∀ R : Matrix (Fin 2) (Fin 2) ℝ, R * R.transpose = 1 →
        let S := R * A
        S.transpose * S = M⁻¹ ∧
        S * M * S.transpose = 1 ∧
        (∀ (k0 : ℂ) (U : ℝ × ℝ → ℂ), ContDiff ℝ 2 U →
          ∀ p : ℝ × ℝ,
            anisoHelmholtz M k0 (fun x => U (matAct S x)) p =
              isoHelmholtz k0 U (matAct S p))) ∧
      (∀ U : ℝ × ℝ → ℂ, Differentiable ℝ U →
        ∀ p : ℝ × ℝ,
          let u := fun x => U (matAct T x);
          -((M 1 0 : ℂ) * p1 u p + (M 1 1 : ℂ) * p2 u p) =
            ((α / A.det : ℝ) : ℂ) * (-p2 U (matAct T p))) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := ε.det⁻¹ • ε
  have hMsym : M.transpose = M := by
    simp [M, Matrix.transpose_smul, hsymε]
  have hM00 : 0 < M 0 0 := by
    simp only [M, Matrix.smul_apply, smul_eq_mul]; positivity
  have hMdet : M.det = ε.det⁻¹ := by
    rw [show M = ε.det⁻¹ • ε from rfl, Matrix.det_smul, Fintype.card_fin]
    field_simp [hdetε.ne']
  have hMdet_pos : 0 < M.det := by rw [hMdet]; positivity
  have hM10 : M 1 0 = M 0 1 := by
    have := congrFun (congrFun hMsym 0) 1
    simpa [Matrix.transpose_apply] using this
  -- M⁻¹ is symmetric positive definite
  let Minv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![M 1 1 / M.det, -M 0 1 / M.det], ![-M 0 1 / M.det, M 0 0 / M.det]]
  have hMMinv : M * Minv = 1 := by
    have hd : M 0 0 * M 1 1 - M 0 1 ^ 2 = M.det := by rw [Matrix.det_fin_two, hM10]; ring
    ext i j; rw [mat2_mul M Minv i j]
    fin_cases i <;> fin_cases j <;>
      simp only [Minv, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hM10] <;>
      field_simp [hMdet_pos.ne'] <;> linarith [hd]
  have hMinv_eq : M⁻¹ = Minv := by
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet_pos.ne'
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * Minv) := by rw [hMMinv]
      _ = (M⁻¹ * M) * Minv := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Minv := by rw [Matrix.nonsing_inv_mul _ hu]
      _ = Minv := Matrix.one_mul _
  have hMinv_sym : M⁻¹.transpose = M⁻¹ := by
    rw [hMinv_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Minv, Matrix.transpose_apply]
  have hMinv_00 : 0 < M⁻¹ 0 0 := by
    have hd : M 0 0 * M 1 1 - M 0 1 ^ 2 = M.det := by rw [Matrix.det_fin_two, hM10]; ring
    have hM11 : 0 < M 1 1 := by nlinarith [sq_nonneg (M 0 1)]
    rw [hMinv_eq]; simp only [Minv, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero]
    positivity
  have hMinv_det : 0 < M⁻¹.det := by
    have h := congrArg Matrix.det (show M * M⁻¹ = 1 by rwa [hMinv_eq])
    rw [Matrix.det_mul, Matrix.det_one] at h
    have : M⁻¹.det = M.det⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [this]; positivity
  obtain ⟨A, hAsym, hA00, hAdet, hAA⟩ := exists_spd_sqrt M⁻¹ hMinv_sym hMinv_00 hMinv_det
  have hA10 : A 1 0 = A 0 1 := by
    have := congrFun (congrFun hAsym 0) 1
    simpa [Matrix.transpose_apply] using this
  have hAd : A 0 0 * A 1 1 - A 0 1 ^ 2 = A.det := by rw [Matrix.det_fin_two, hA10]; ring
  let α : ℝ := Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (A 0 1)])
  have hα_sq : α ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (A 0 1)])
  let Q : Matrix (Fin 2) (Fin 2) ℝ := qRot A
  let T : Matrix (Fin 2) (Fin 2) ℝ := Q * A
  have hQtQ : Q.transpose * Q = 1 := by
    ext i j; rw [mat2_mul Q.transpose Q i j]
    fin_cases i <;> fin_cases j <;>
      simp only [Q, qRot, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true] <;>
      field_simp [hα_pos.ne'] <;> linarith [hα_sq]
  have hQQt : Q * Q.transpose = 1 := by
    ext i j; rw [mat2_mul Q Q.transpose i j]
    fin_cases i <;> fin_cases j <;>
      simp only [Q, qRot, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true] <;>
      field_simp [hα_pos.ne'] <;> linarith [hα_sq]
  have hQdet : Q.det = 1 := by
    dsimp only [Q, qRot]; rw [det2]
    field_simp [hα_pos.ne']; linarith [hα_sq]
  have hT10 : T 1 0 = 0 := by
    change (Q * A) 1 0 = 0
    rw [mat2_mul Q A 1 0]
    simp only [Q, qRot, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      hA10]
    ring
  have hT00 : T 0 0 = α := by
    change (Q * A) 0 0 = α
    rw [mat2_mul Q A 0 0]
    simp only [Q, qRot, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      hA10]
    field_simp [hα_pos.ne']; linarith [hα_sq]
  have hT11 : T 1 1 = A.det / α := by
    change (Q * A) 1 1 = A.det / α
    rw [mat2_mul Q A 1 1]
    simp only [Q, qRot, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hα_pos.ne']; nlinarith [hAd, hA10]
  have hT11_pos : 0 < T 1 1 := by rw [hT11]; positivity
  have hR_prop : ∀ R : Matrix (Fin 2) (Fin 2) ℝ, R * R.transpose = 1 →
      (R * A).transpose * (R * A) = M⁻¹ ∧ (R * A) * M * (R * A).transpose = 1 := by
    intro R hRRt
    have hdetR : IsUnit R.det := by
      have h := congrArg Matrix.det hRRt
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact isUnit_iff_exists_inv.mpr ⟨_, h⟩
    have hRtR : R.transpose * R = 1 := by
      have hRt : R.transpose = R⁻¹ := by
        calc R.transpose = 1 * R.transpose := (Matrix.one_mul _).symm
          _ = (R⁻¹ * R) * R.transpose := by rw [Matrix.nonsing_inv_mul _ hdetR]
          _ = R⁻¹ * (R * R.transpose) := Matrix.mul_assoc _ _ _
          _ = R⁻¹ := by rw [hRRt, Matrix.mul_one]
      rw [hRt, Matrix.nonsing_inv_mul _ hdetR]
    have hStS : (R * A).transpose * (R * A) = M⁻¹ := by
      calc (R * A).transpose * (R * A)
          = (A.transpose * R.transpose) * (R * A) := by rw [Matrix.transpose_mul]
        _ = A * (R.transpose * R) * A := by rw [hAsym]; simp only [Matrix.mul_assoc]
        _ = A * A := by rw [hRtR, Matrix.mul_one]
        _ = M⁻¹ := hAA
    have hdetA_u : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet.ne'
    have hdetM_u : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet_pos.ne'
    have hAMAT : A * M * A = 1 := by
      have hM_eq : M = (A * A)⁻¹ := by
        rw [hAA]; exact (Matrix.nonsing_inv_nonsing_inv M hdetM_u).symm
      rw [hM_eq]
      have hinv_mul : (A * A)⁻¹ = A⁻¹ * A⁻¹ := by
        calc (A * A)⁻¹ = (A * A)⁻¹ * ((A * A) * (A⁻¹ * A⁻¹)) := by
              rw [show (A * A) * (A⁻¹ * A⁻¹) = A * (A * A⁻¹) * A⁻¹ by
                simp only [Matrix.mul_assoc],
                Matrix.mul_nonsing_inv _ hdetA_u, Matrix.mul_one,
                Matrix.mul_nonsing_inv _ hdetA_u, Matrix.mul_one]
          _ = ((A * A)⁻¹ * (A * A)) * (A⁻¹ * A⁻¹) := (Matrix.mul_assoc _ _ _).symm
          _ = A⁻¹ * A⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ (by rw [Matrix.det_mul]; exact hdetA_u.mul hdetA_u),
                Matrix.one_mul]
      rw [hinv_mul]
      calc A * (A⁻¹ * A⁻¹) * A
          = (A * A⁻¹) * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdetA_u, Matrix.nonsing_inv_mul _ hdetA_u,
          Matrix.mul_one]
    have hSMS : (R * A) * M * (R * A).transpose = 1 := by
      calc (R * A) * M * (R * A).transpose
          = (R * A) * M * (A.transpose * R.transpose) := by rw [Matrix.transpose_mul]
        _ = R * (A * M * A) * R.transpose := by rw [hAsym]; simp only [Matrix.mul_assoc]
        _ = R * R.transpose := by rw [hAMAT, Matrix.mul_one]
        _ = 1 := hRRt
    exact ⟨hStS, hSMS⟩
  have hT_SMS : T * M * T.transpose = 1 := (hR_prop Q hQQt).2
  refine ⟨hMsym, hM00, hMdet_pos, A, hAsym, hA00, hAdet, hAA,
    hα_pos, hQtQ, hQQt, hQdet, hT10, hT00, hT11, (by change 0 < T 0 0; rw [hT00]; exact hα_pos), hT11_pos,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; change T 1 0 * p.1 + T 1 1 * p.2 = 0 ↔ p.2 = 0
    rw [hT10, zero_mul, zero_add]
    exact mul_eq_zero_iff_left hT11_pos.ne'
  · intro p; change 0 < T 1 0 * p.1 + T 1 1 * p.2 ↔ 0 < p.2
    rw [hT10, zero_mul, zero_add]
    exact mul_pos_iff_of_pos_left hT11_pos
  · intro p; change T 1 0 * p.1 + T 1 1 * p.2 < 0 ↔ p.2 < 0
    rw [hT10, zero_mul, zero_add]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · intro c _
    refine ⟨by change c * T 1 0 = 0; rw [hT10, mul_zero], ?_⟩
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hT_SMS, sq]
  · intro R hRRt
    obtain ⟨hStS, hSMS⟩ := hR_prop R hRRt
    refine ⟨hStS, hSMS, ?_⟩
    intro k0 U hU p
    let S := R * A
    let q := matAct S p
    have hUd : Differentiable ℝ U := hU.differentiable (by norm_num)
    obtain ⟨hU1d, hU2d, hschwarz⟩ := diff_p1_p2 hU
    have hp1u : p1 (fun x => U (matAct S x)) =
        fun x => (S 0 0 : ℂ) * p1 U (matAct S x) + (S 1 0 : ℂ) * p2 U (matAct S x) :=
      funext (chain_p1 S U hUd)
    have hp2u : p2 (fun x => U (matAct S x)) =
        fun x => (S 0 1 : ℂ) * p1 U (matAct S x) + (S 1 1 : ℂ) * p2 U (matAct S x) :=
      funext (chain_p2 S U hUd)
    have hlin_p1 : ∀ (a b : ℂ) (f g : ℝ × ℝ → ℂ), Differentiable ℝ f → Differentiable ℝ g →
        p1 (fun x => a * f x + b * g x) p = a * p1 f p + b * p1 g p := by
      intro a b f g hf hg
      have hf1 : HasDerivAt (fun t => f (t, p.2)) (p1 f p) p.1 := by
        have hd : HasDerivAt (fun t => f (t, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
          (hf p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
        exact hd.congr_deriv hd.deriv.symm
      have hg1 : HasDerivAt (fun t => g (t, p.2)) (p1 g p) p.1 := by
        have hd : HasDerivAt (fun t => g (t, p.2)) (fderiv ℝ g p (1, 0)) p.1 :=
          (hg p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
        exact hd.congr_deriv hd.deriv.symm
      exact ((hf1.const_mul a).add (hg1.const_mul b)).deriv
    have hlin_p2 : ∀ (a b : ℂ) (f g : ℝ × ℝ → ℂ), Differentiable ℝ f → Differentiable ℝ g →
        p2 (fun x => a * f x + b * g x) p = a * p2 f p + b * p2 g p := by
      intro a b f g hf hg
      have hf2 : HasDerivAt (fun t => f (p.1, t)) (p2 f p) p.2 := by
        have hd : HasDerivAt (fun t => f (p.1, t)) (fderiv ℝ f p (0, 1)) p.2 :=
          (hf p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        exact hd.congr_deriv hd.deriv.symm
      have hg2 : HasDerivAt (fun t => g (p.1, t)) (p2 g p) p.2 := by
        have hd : HasDerivAt (fun t => g (p.1, t)) (fderiv ℝ g p (0, 1)) p.2 :=
          (hg p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        exact hd.congr_deriv hd.deriv.symm
      exact ((hf2.const_mul a).add (hg2.const_mul b)).deriv
    have hcomp_d : ∀ F : ℝ × ℝ → ℂ, Differentiable ℝ F →
        Differentiable ℝ (fun x => F (matAct S x)) := by
      intro F hF
      let Smap : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        (S 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + S 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (S 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + S 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      exact hF.comp Smap.differentiable
    have h11 : p1 (p1 (fun x => U (matAct S x))) p =
        (S 0 0 ^ 2 : ℝ) * p1 (p1 U) q +
        (2 * S 0 0 * S 1 0 : ℝ) * p1 (p2 U) q +
        (S 1 0 ^ 2 : ℝ) * p2 (p2 U) q := by
      rw [hp1u, hlin_p1 _ _ _ _ (hcomp_d _ hU1d) (hcomp_d _ hU2d),
        chain_p1 S _ hU1d p, chain_p1 S _ hU2d p, hschwarz q]
      push_cast; ring
    have h12 : p1 (p2 (fun x => U (matAct S x))) p =
        (S 0 0 * S 0 1 : ℝ) * p1 (p1 U) q +
        (S 0 0 * S 1 1 + S 0 1 * S 1 0 : ℝ) * p1 (p2 U) q +
        (S 1 0 * S 1 1 : ℝ) * p2 (p2 U) q := by
      rw [hp2u, hlin_p1 _ _ _ _ (hcomp_d _ hU1d) (hcomp_d _ hU2d),
        chain_p1 S _ hU1d p, chain_p1 S _ hU2d p, hschwarz q]
      push_cast; ring
    have h22 : p2 (p2 (fun x => U (matAct S x))) p =
        (S 0 1 ^ 2 : ℝ) * p1 (p1 U) q +
        (2 * S 0 1 * S 1 1 : ℝ) * p1 (p2 U) q +
        (S 1 1 ^ 2 : ℝ) * p2 (p2 U) q := by
      rw [hp2u, hlin_p2 _ _ _ _ (hcomp_d _ hU1d) (hcomp_d _ hU2d),
        chain_p2 S _ hU1d p, chain_p2 S _ hU2d p, hschwarz q]
      push_cast; ring
    have hSMS_00 : M 0 0 * S 0 0 ^ 2 + 2 * M 0 1 * (S 0 0 * S 0 1) + M 1 1 * S 0 1 ^ 2 = 1 := by
      have h := congrFun (congrFun hSMS 0) 0
      rw [mat2_mul (S * M) S.transpose 0 0, mat2_mul S M 0 0, mat2_mul S M 0 1] at h
      simp only [Matrix.transpose_apply, Matrix.one_apply_eq, hM10] at h
      linarith
    have hSMS_11 : M 0 0 * S 1 0 ^ 2 + 2 * M 0 1 * (S 1 0 * S 1 1) + M 1 1 * S 1 1 ^ 2 = 1 := by
      have h := congrFun (congrFun hSMS 1) 1
      rw [mat2_mul (S * M) S.transpose 1 1, mat2_mul S M 1 0, mat2_mul S M 1 1] at h
      simp only [Matrix.transpose_apply, Matrix.one_apply_eq, hM10] at h
      linarith
    have hSMS_01 : M 0 0 * (S 0 0 * S 1 0) + M 0 1 * (S 0 0 * S 1 1 + S 0 1 * S 1 0) +
        M 1 1 * (S 0 1 * S 1 1) = 0 := by
      have h := congrFun (congrFun hSMS 0) 1
      rw [mat2_mul (S * M) S.transpose 0 1, mat2_mul S M 0 0, mat2_mul S M 0 1] at h
      simp only [Matrix.transpose_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        hM10] at h
      linarith
    have hc00 : ((M 0 0 * S 0 0 ^ 2 + 2 * M 0 1 * (S 0 0 * S 0 1) + M 1 1 * S 0 1 ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast hSMS_00
    have hc11 : ((M 0 0 * S 1 0 ^ 2 + 2 * M 0 1 * (S 1 0 * S 1 1) + M 1 1 * S 1 1 ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast hSMS_11
    have hc01 : ((M 0 0 * (S 0 0 * S 1 0) + M 0 1 * (S 0 0 * S 1 1 + S 0 1 * S 1 0) +
        M 1 1 * (S 0 1 * S 1 1) : ℝ) : ℂ) = 0 := by
      exact_mod_cast hSMS_01
    unfold anisoHelmholtz isoHelmholtz
    rw [h11, h12, h22]
    push_cast at hc00 hc11 hc01 ⊢
    linear_combination hc00 * p1 (p1 U) q + 2 * hc01 * p1 (p2 U) q + hc11 * p2 (p2 U) q
  · intro U hU p
    dsimp only
    rw [chain_p1 T U hU p, chain_p2 T U hU p]
    have h10 : M 1 0 * T 0 0 + M 1 1 * T 0 1 = 0 := by
      have h := congrFun (congrFun hT_SMS 0) 1
      rw [mat2_mul (T * M) T.transpose 0 1, mat2_mul T M 0 0, mat2_mul T M 0 1] at h
      simp only [Matrix.transpose_apply, hT10, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, zero_add] at h
      have h0 : T 0 0 * M 0 1 + T 0 1 * M 1 1 = 0 := (mul_eq_zero.mp h).resolve_right hT11_pos.ne'
      rw [hM10]; linarith
    have h11 : M 1 0 * T 1 0 + M 1 1 * T 1 1 = α / A.det := by
      have h := congrFun (congrFun hT_SMS 1) 1
      rw [mat2_mul (T * M) T.transpose 1 1, mat2_mul T M 1 0, mat2_mul T M 1 1] at h
      simp only [Matrix.transpose_apply, hT10, Matrix.one_apply_eq, zero_mul, zero_add] at h
      have h11' : M 1 1 * T 1 1 = α / A.det := by
        rw [hT11] at h ⊢
        have hm : (M 1 1 * (A.det / α)) * (A.det / α) = 1 := by linarith
        calc M 1 1 * (A.det / α) = (A.det / α)⁻¹ := eq_inv_of_mul_eq_one_left hm
          _ = α / A.det := inv_div _ _
      rw [hT10, mul_zero, zero_add]; exact h11'
    have hc10 : ((M 1 0 * T 0 0 + M 1 1 * T 0 1 : ℝ) : ℂ) = 0 := by exact_mod_cast h10
    have hc11 : ((M 1 0 * T 1 0 + M 1 1 * T 1 1 : ℝ) : ℂ) = ((α / A.det : ℝ) : ℂ) := by
      exact_mod_cast h11
    push_cast at hc10 hc11
    rw [show Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2) = α from rfl]
    push_cast
    linear_combination -hc10 * p1 U (matAct T p) - hc11 * p2 U (matAct T p)

end Arxiv211108989Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08989.main :=
  fun ε hsym h00 hdet => Arxiv211108989Aux.main_for ε hsym h00 hdet
