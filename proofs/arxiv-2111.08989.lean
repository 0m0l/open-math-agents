import OMAStatements.S_arxiv_2111_08989
import Mathlib
namespace OMA_H_S
open OMA.S_arxiv_2111_08989

noncomputable def L (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (S 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + S 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  (S 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + S 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma L_eq (S : Matrix (Fin 2) (Fin 2) ℝ) : matAct S = L S := by
  funext p; simp [matAct, L]

lemma p1_eq (f : ℝ × ℝ → ℂ) (hf : Differentiable ℝ f) : p1 f = fun p => fderiv ℝ f p (1,0) := by
  funext p
  have h : HasDerivAt (fun t : ℝ => (t, p.2)) ((1:ℝ),(0:ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  exact ((hf (p.1,p.2)).hasFDerivAt.comp_hasDerivAt p.1 h).deriv

lemma p2_eq (f : ℝ × ℝ → ℂ) (hf : Differentiable ℝ f) : p2 f = fun p => fderiv ℝ f p (0,1) := by
  funext p
  have h : HasDerivAt (fun t : ℝ => (p.1, t)) ((0:ℝ),(1:ℝ)) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
  exact ((hf (p.1,p.2)).hasFDerivAt.comp_hasDerivAt p.2 h).deriv

lemma comp1 (U : ℝ × ℝ → ℂ) (hU : Differentiable ℝ U) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun x => U (A x)) p v = fderiv ℝ U (A p) (A v) := by
  have := ((hU (A p)).hasFDerivAt.comp p A.hasFDerivAt).fderiv
  change fderiv ℝ (U ∘ A) p v = _
  rw [this]; rfl

lemma comp2 (U : ℝ × ℝ → ℂ) (hU : ContDiff ℝ 2 U) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (p v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ (fun x => U (A x)) q w) p v
      = fderiv ℝ (fderiv ℝ U) (A p) (A v) (A w) := by
  have hd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : (fun q => fderiv ℝ (fun x => U (A x)) q w) = fun q => fderiv ℝ U (A q) (A w) := by
    funext q; exact comp1 U hd A q w
  rw [e]
  have := (((h2 (A p)).hasFDerivAt.comp p A.hasFDerivAt).clm_apply (hasFDerivAt_const (A w) p)).fderiv
  simp only [Function.comp_def] at this
  rw [this]; simp

lemma dd (u : ℝ × ℝ → ℂ) (hu : ContDiff ℝ 2 u) (w : ℝ × ℝ) :
    Differentiable ℝ (fun q => fderiv ℝ u q w) :=
  ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
    (differentiable_const _)

lemma pde (M S : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.transpose = M) (h : S * M * S.transpose = 1)
    (k0 : ℂ) (U : ℝ × ℝ → ℂ) (hU : ContDiff ℝ 2 U) (p : ℝ × ℝ) :
    anisoHelmholtz M k0 (fun x => U (matAct S x)) p = isoHelmholtz k0 U (matAct S p) := by
  have hd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hu : ContDiff ℝ 2 (fun x => U (L S x)) := hU.comp (L S).contDiff
  have hud : Differentiable ℝ (fun x => U (L S x)) := hu.differentiable (by norm_num)
  unfold anisoHelmholtz isoHelmholtz
  rw [L_eq]
  rw [p1_eq _ hud, p2_eq _ hud, p1_eq U hd, p2_eq U hd]
  rw [p1_eq _ (dd _ hu _), p1_eq _ (dd _ hu _), p2_eq _ (dd _ hu _),
    p1_eq _ (dd _ hU _), p2_eq _ (dd _ hU _)]
  have c1 := comp2 U hU (ContinuousLinearMap.id ℝ (ℝ × ℝ))
  simp only [ContinuousLinearMap.id_apply] at c1
  simp only [comp2 U hU (L S), c1]
  have hs := (hU.contDiffAt (x := L S p)).isSymmSndFDerivAt (by simp)
  have e1 : L S (1,0) = S 0 0 • ((1:ℝ),(0:ℝ)) + S 1 0 • ((0:ℝ),(1:ℝ)) := by simp [L]
  have e2 : L S (0,1) = S 0 1 • ((1:ℝ),(0:ℝ)) + S 1 1 • ((0:ℝ),(1:ℝ)) := by simp [L]
  rw [e1, e2]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Complex.real_smul]
  rw [hs.eq (0,1) (1,0)]
  have hm : M 1 0 = M 0 1 := congrFun (congrFun hM 0) 1
  have k : ∀ i j, (S * M * S.transpose) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j => by rw [h]
  have k00 := k 0 0
  have k01 := k 0 1
  have k11 := k 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, hm] at k00 k01 k11
  have c00 := congrArg (fun r : ℝ => (r:ℂ)) k00
  have c01 := congrArg (fun r : ℝ => (r:ℂ)) k01
  have c11 := congrArg (fun r : ℝ => (r:ℂ)) k11
  push_cast at c00 c01 c11
  generalize fderiv ℝ (fderiv ℝ U) (L S p) (1,0) (1,0) = X
  generalize fderiv ℝ (fderiv ℝ U) (L S p) (1,0) (0,1) = Y
  generalize fderiv ℝ (fderiv ℝ U) (L S p) (0,1) (0,1) = Z
  linear_combination X * c00 + 2 * Y * c01 + Z * c11

end OMA_H_S

open OMA.S_arxiv_2111_08989 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08989.main := by
  intro ε hsym h00 hdet M
  have h10 : ε 1 0 = ε 0 1 := congrFun (congrFun hsym 0) 1
  have hD : ε.det = ε 0 0 * ε 1 1 - ε 0 1 ^ 2 := by rw [Matrix.det_fin_two, h10]; ring
  have h11 : 0 < ε 1 1 := by
    rw [hD] at hdet
    exact pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg (ε 0 1)) (by linarith)) h00.le
  have hMs : M.transpose = M := by simp [M, Matrix.transpose_smul, hsym]
  have hM00 : 0 < M 0 0 := by simp [M]; positivity
  have hMd : M.det = ε.det⁻¹ := by
    simp only [M, Matrix.det_smul, Fintype.card_fin]; field_simp
  refine ⟨hMs, hM00, by rw [hMd]; positivity, ?_⟩
  set s := Real.sqrt ε.det with hs
  have s0 : 0 < s := Real.sqrt_pos.2 hdet
  have s2 : s^2 = ε 0 0 * ε 1 1 - ε 0 1 ^ 2 := by rw [hs, Real.sq_sqrt hdet.le, hD]
  set t := Real.sqrt (ε 0 0 + ε 1 1 + 2 * s) with ht
  have t0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have t2 : t^2 = ε 0 0 + ε 1 1 + 2 * s := Real.sq_sqrt (by positivity)
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(ε 1 1 + s)/t, -ε 0 1/t; -ε 0 1/t, (ε 0 0 + s)/t] with hA
  have hAs : A.transpose = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA]
  have a00 : 0 < A 0 0 := by simp [hA]; positivity
  have hAd : A.det = s := by
    rw [hA, Matrix.det_fin_two_of]
    field_simp
    rw [t2]; linear_combination (-1 : ℝ) * s2
  have hAA : A * A * M = 1 := by
    have hDne : ε 0 0 * ε 1 1 - ε 0 1 ^ 2 ≠ 0 := by rw [← hD]; exact hdet.ne'
    have hN : A * A = !![ε 1 1, -ε 0 1; -ε 0 1, ε 0 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hA, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> rw [t2]
      · linear_combination s2
      · ring
      · ring
      · linear_combination s2
    rw [hN]
    have h1 : ε.det⁻¹ * (ε 0 0 * ε 1 1 - ε 0 1 ^ 2) = 1 := by
      rw [← hD]; exact inv_mul_cancel₀ hdet.ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two, h10]
    · linear_combination h1
    · ring
    · ring
    · linear_combination h1
  have hinv : A * A = M⁻¹ := (Matrix.inv_eq_left_inv hAA).symm
  have hAP : A * (A * M) = 1 := by rw [← Matrix.mul_assoc]; exact hAA
  have hAMA : A * M * A = 1 := mul_eq_one_comm.1 hAP
  refine ⟨A, hAs, a00, by rw [hAd]; exact s0, hinv, ?_⟩
  intro α Q T
  have α0 : 0 < α := Real.sqrt_pos.2 (by positivity)
  have α2 : α^2 = A 0 0 ^2 + A 0 1 ^2 := Real.sq_sqrt (by positivity)
  have a10 : A 1 0 = A 0 1 := congrFun (congrFun hAs 0) 1
  have hQ : Q = !![A 0 0 / α, A 0 1 / α; -A 0 1 / α, A 0 0 / α] := rfl
  have hQ1 : Q.transpose * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hQ, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> rw [α2] <;> ring
  have hQ2 : Q * Q.transpose = 1 := mul_eq_one_comm.1 hQ1
  have hQd : Q.det = 1 := by
    rw [hQ, Matrix.det_fin_two_of]; field_simp; rw [α2]; ring
  have e : ∀ i j, T i j = Q i 0 * A 0 j + Q i 1 * A 1 j := fun i j => by
    simp only [T, Matrix.mul_apply, Fin.sum_univ_two]
  have q00 : Q 0 0 = A 0 0 / α := by rw [hQ]; rfl
  have q01 : Q 0 1 = A 0 1 / α := by rw [hQ]; rfl
  have q10 : Q 1 0 = -A 0 1 / α := by rw [hQ]; rfl
  have q11 : Q 1 1 = A 0 0 / α := by rw [hQ]; rfl
  have T10 : T 1 0 = 0 := by rw [e, q10, q11, a10]; ring
  have T00 : T 0 0 = α := by
    rw [e, q00, q01, a10]; field_simp; rw [α2]
  have T11 : T 1 1 = A.det / α := by
    rw [e, q10, q11, Matrix.det_fin_two, a10]; ring
  have T11p : 0 < T 1 1 := by rw [T11, hAd]; positivity
  have m2 : ∀ p : ℝ × ℝ, (matAct T p).2 = T 1 1 * p.2 := fun p => by simp [matAct, T10]
  refine ⟨α0, hQ1, hQ2, hQd, T10, T00, T11, by rw [T00]; exact α0, T11p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; rw [m2]; simp [T11p.ne']
  · intro p; rw [m2]; exact mul_pos_iff_of_pos_left T11p
  · intro p; rw [m2]; exact ⟨fun h => neg_of_mul_neg_right h T11p.le, fun h => mul_neg_of_pos_of_neg T11p h⟩
  · intro c _
    refine ⟨by simp [T10], ?_⟩
    have : T * M * T.transpose = 1 := by
      simp only [T, Matrix.transpose_mul, hAs]
      calc Q * A * M * (A * Q.transpose) = Q * (A * M * A) * Q.transpose := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAMA, Matrix.mul_one, hQ2]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, sq]
  · intro R hR S
    have hR' : R.transpose * R = 1 := mul_eq_one_comm.1 hR
    have hS : S * M * S.transpose = 1 := by
      simp only [S, Matrix.transpose_mul, hAs]
      calc R * A * M * (A * R.transpose) = R * (A * M * A) * R.transpose := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAMA, Matrix.mul_one, hR]
    refine ⟨?_, hS, fun k0 U hU p => pde M S hMs hS k0 U hU p⟩
    simp only [S, Matrix.transpose_mul, hAs]
    calc A * R.transpose * (R * A) = A * (R.transpose * R) * A := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ := by rw [hR', Matrix.mul_one, hinv]
  · intro U hU p u
    have hP : A * M = A⁻¹ := (Matrix.inv_eq_right_inv hAP).symm
    have hTM : T * M = Q * A⁻¹ := by rw [← hP]; simp only [T, Matrix.mul_assoc]
    have hAi : A⁻¹ = A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    have k1 := congrFun (congrFun hTM 0) 1
    have k2 := congrFun (congrFun hTM 1) 1
    rw [hAi] at k1 k2
    simp [Matrix.mul_apply, Fin.sum_univ_two, T00, T10, hQ] at k1 k2
    have k1' : α * M 0 1 + T 0 1 * M 1 1 = 0 := by rw [k1]; ring
    have k2' : T 1 1 * M 1 1 = α / A.det := by
      rw [k2, hAd]; field_simp; rw [α2]; ring
    have hm : M 1 0 = M 0 1 := congrFun (congrFun hMs 0) 1
    have hud : Differentiable ℝ (fun x => U (L T x)) := hU.comp (L T).differentiable
    have hu : u = fun x => U (L T x) := by simp only [u, L_eq]
    rw [hu, L_eq, p1_eq _ hud, p2_eq _ hud, p2_eq U hU]
    simp only [comp1 U hU (L T)]
    have e1 : L T (1,0) = α • ((1:ℝ),(0:ℝ)) := by simp [L, T00, T10]
    have e2 : L T (0,1) = T 0 1 • ((1:ℝ),(0:ℝ)) + T 1 1 • ((0:ℝ),(1:ℝ)) := by simp [L]
    rw [e1, e2, ← k2', hm]
    simp only [map_add, map_smul, Complex.real_smul]
    have c1 := congrArg (fun r : ℝ => (r:ℂ)) k1'
    push_cast at c1 ⊢
    linear_combination (-(fderiv ℝ U (L T p) (1,0))) * c1
