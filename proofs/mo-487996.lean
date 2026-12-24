import OMAStatements.S_mo_487996
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_487996 Matrix
open scoped Matrix.Norms.Frobenius

lemma quad_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    quadForm A ξ = ξ ⬝ᵥ (A *ᵥ ξ) := by
  simp [quadForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma vecSq_eq {m : ℕ} (ξ : Fin m → ℝ) : vecSq ξ = ξ ⬝ᵥ ξ := by
  simp [vecSq, dotProduct, sq]

lemma vecSq_nonneg {m : ℕ} (ξ : Fin m → ℝ) : 0 ≤ vecSq ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_nonneg {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) : 0 ≤ frobSq J :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_transpose {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) : frobSq Jᵀ = frobSq J := by
  unfold frobSq
  rw [Finset.sum_comm]
  rfl

lemma vecSq_mulVec {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    vecSq (J *ᵥ ξ) ≤ frobSq J * vecSq ξ := by
  unfold vecSq frobSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (J i) ξ
  simpa only [mulVec, dotProduct] using h

lemma dot_JJ {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    ξ ⬝ᵥ (Jᵀ *ᵥ (J *ᵥ ξ)) = vecSq (J *ᵥ ξ) := by
  rw [vecSq_eq, dotProduct_mulVec, vecMul_transpose]

lemma g_mulVec {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    inducedMetric J *ᵥ ξ = ξ + Jᵀ *ᵥ (J *ᵥ ξ) := by
  simp [inducedMetric, add_mulVec, mulVec_mulVec]

lemma quad_g {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    quadForm (inducedMetric J) ξ = vecSq ξ + vecSq (J *ᵥ ξ) := by
  rw [quad_eq, g_mulVec, dotProduct_add, dot_JJ, vecSq_eq ξ]

lemma vecSq_g {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    vecSq (inducedMetric J *ᵥ ξ) =
      vecSq ξ + 2 * vecSq (J *ᵥ ξ) + vecSq (Jᵀ *ᵥ (J *ᵥ ξ)) := by
  rw [g_mulVec, vecSq_eq, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_comm (Jᵀ *ᵥ (J *ᵥ ξ)) ξ, dot_JJ, ← vecSq_eq, ← vecSq_eq]
  ring

lemma g_symm {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) :
    (inducedMetric J)ᵀ = inducedMetric J := by
  simp [inducedMetric, transpose_mul]

lemma g_det {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) : 0 < (inducedMetric J).det := by
  have h := (PosDef.one (n := Fin m) (R := ℝ)).add_posSemidef (posSemidef_conjTranspose_mul_self J)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_pos

lemma g_unit {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) : IsUnit (inducedMetric J).det :=
  (g_det J).ne'.isUnit

lemma g_inv_symm {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) :
    (inducedMetric J)⁻¹ᵀ = (inducedMetric J)⁻¹ := by
  rw [transpose_nonsing_inv, g_symm]

lemma g_cancel {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    inducedMetric J *ᵥ ((inducedMetric J)⁻¹ *ᵥ ξ) = ξ := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (g_unit J), one_mulVec]

lemma quad_inv {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    quadForm (inducedMetric J)⁻¹ ξ =
      quadForm (inducedMetric J) ((inducedMetric J)⁻¹ *ᵥ ξ) := by
  rw [quad_eq, quad_eq, g_cancel, dotProduct_comm]

lemma vecSq_inv_le {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    vecSq ((inducedMetric J)⁻¹ *ᵥ ξ) ≤ vecSq ξ := by
  have h := vecSq_g J ((inducedMetric J)⁻¹ *ᵥ ξ)
  rw [g_cancel] at h
  have h1 := vecSq_nonneg (J *ᵥ ((inducedMetric J)⁻¹ *ᵥ ξ))
  have h2 := vecSq_nonneg (Jᵀ *ᵥ (J *ᵥ ((inducedMetric J)⁻¹ *ᵥ ξ)))
  linarith

lemma part1 (r m : ℕ) (J : Matrix (Fin r) (Fin m) ℝ) :
      (inducedMetric J).transpose = inducedMetric J ∧
      0 < (inducedMetric J).det ∧
      (inducedMetric J)⁻¹.transpose = (inducedMetric J)⁻¹ ∧
      (∀ ξ : Fin m → ℝ,
        vecSq ξ ≤ quadForm (inducedMetric J) ξ ∧
        quadForm (inducedMetric J) ξ ≤ (1 + frobSq J) * vecSq ξ) ∧
      (∀ ξ : Fin m → ℝ,
        vecSq ξ / (1 + frobSq J) ≤ quadForm (inducedMetric J)⁻¹ ξ ∧
        quadForm (inducedMetric J)⁻¹ ξ ≤ vecSq ξ) := by
  refine ⟨g_symm J, g_det J, g_inv_symm J, fun ξ => ?_, fun ξ => ?_⟩
  · rw [quad_g]
    have h1 := vecSq_nonneg (J *ᵥ ξ)
    have h2 := vecSq_mulVec J ξ
    constructor <;> linarith
  · have hF := frobSq_nonneg J
    have h := vecSq_g J ((inducedMetric J)⁻¹ *ᵥ ξ)
    rw [g_cancel] at h
    rw [quad_inv, quad_g, div_le_iff₀ (by linarith)]
    generalize (inducedMetric J)⁻¹ *ᵥ ξ = η at *
    have h1 := vecSq_nonneg (J *ᵥ η)
    have h2 := vecSq_nonneg (Jᵀ *ᵥ (J *ᵥ η))
    have h3 := vecSq_mulVec J η
    have h4 := vecSq_mulVec Jᵀ (J *ᵥ η)
    rw [frobSq_transpose] at h4
    constructor <;> linarith

lemma part2 (J : Matrix (Fin 2) (Fin 2) ℝ)
      (h : ∀ j : Fin 2, ∑ i : Fin 2, (J i j) ^ 2 ≤ 1) :
      1 ≤ (inducedMetric J).det ∧ (inducedMetric J).det ≤ 4 := by
  have h0 := h 0
  have h1 := h 1
  simp only [Fin.sum_univ_two] at h0 h1
  have e : (inducedMetric J).det = (1 + (J 0 0 ^ 2 + J 1 0 ^ 2)) * (1 + (J 0 1 ^ 2 + J 1 1 ^ 2))
      - (J 0 0 * J 0 1 + J 1 0 * J 1 1) ^ 2 := by
    simp [inducedMetric, det_fin_two, mul_apply, Fin.sum_univ_two]
    ring
  rw [e]
  constructor
  · nlinarith [sq_nonneg (J 0 0 * J 1 1 - J 1 0 * J 0 1), sq_nonneg (J 0 0), sq_nonneg (J 1 0),
      sq_nonneg (J 0 1), sq_nonneg (J 1 1)]
  · have := mul_le_mul (add_le_add_right h0 1) (add_le_add_right h1 1) (by positivity) (by norm_num)
    nlinarith [sq_nonneg (J 0 0 * J 0 1 + J 1 0 * J 1 1)]

lemma frobNorm_eq {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) : frobNorm A = ‖A‖ := by
  rw [frobenius_norm_def, frobNorm, frobSq, Real.sqrt_eq_rpow]
  simp

lemma norm_inv_mul {r m n : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖(inducedMetric J)⁻¹ * X‖ ≤ ‖X‖ := by
  rw [← frobNorm_eq, ← frobNorm_eq]
  apply Real.sqrt_le_sqrt
  rw [← frobSq_transpose, ← frobSq_transpose X]
  exact Finset.sum_le_sum fun j _ => vecSq_inv_le J (fun i => X i j)

lemma norm_mul_inv {r m n : ℕ} (J : Matrix (Fin r) (Fin m) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    ‖X * (inducedMetric J)⁻¹‖ ≤ ‖X‖ := by
  rw [← frobenius_norm_transpose, transpose_mul, g_inv_symm, ← frobenius_norm_transpose X]
  exact norm_inv_mul J _

lemma part3 (r m : ℕ) (J₁ J₂ : Matrix (Fin r) (Fin m) ℝ) :
      frobNorm ((inducedMetric J₁)⁻¹ - (inducedMetric J₂)⁻¹) ≤
        (frobNorm J₁ + frobNorm J₂) * frobNorm (J₁ - J₂) := by
  simp only [frobNorm_eq]
  have e : (inducedMetric J₁)⁻¹ - (inducedMetric J₂)⁻¹ =
      (inducedMetric J₁)⁻¹ * ((inducedMetric J₂ - inducedMetric J₁) * (inducedMetric J₂)⁻¹) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, mul_nonsing_inv _ (g_unit J₂), ← Matrix.mul_assoc,
      nonsing_inv_mul _ (g_unit J₁), Matrix.mul_one, Matrix.one_mul]
  have e2 : inducedMetric J₂ - inducedMetric J₁ = -(J₁ᵀ * (J₁ - J₂) + (J₁ - J₂)ᵀ * J₂) := by
    simp only [inducedMetric, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e]
  refine (norm_inv_mul _ _).trans ((norm_mul_inv _ _).trans ?_)
  rw [e2, norm_neg]
  refine (norm_add_le _ _).trans ?_
  have h1 := frobenius_norm_mul J₁ᵀ (J₁ - J₂)
  have h2 := frobenius_norm_mul (J₁ - J₂)ᵀ J₂
  rw [frobenius_norm_transpose] at h1 h2
  linarith

lemma pd_grim (t : ℝ) (k i : Fin 2) (y : Fin 2 → ℝ) (hy : Real.cos (y k) ≠ 0) :
    pderiv i (fun z => grimReaper2D z t k) y = if i = k then Real.tan (y k) else 0 := by
  unfold pderiv grimReaper2D
  split_ifs with h
  · subst h
    simp only [Function.update_self]
    have := (((Real.hasDerivAt_cos (y i)).log hy).neg).add_const t
    refine this.deriv.trans ?_
    rw [Real.tan_eq_sin_div_cos]; ring
  · simp [Function.update_of_ne (Ne.symm h)]

lemma pd_grim2 (t : ℝ) (k i j : Fin 2) (x : Fin 2 → ℝ) (hx : Real.cos (x k) ≠ 0) :
    pderiv i (fun y => pderiv j (fun z => grimReaper2D z t k) y) x =
      if i = k ∧ j = k then (Real.cos (x k) ^ 2)⁻¹ else 0 := by
  have hc : ContinuousAt (fun s : ℝ => Real.cos (Function.update x i s k)) (x i) := by
    have h1 : Continuous (fun s : ℝ => Function.update x i s) :=
      continuous_const.update i continuous_id
    have h2 : Continuous (fun s : ℝ => Function.update x i s k) := (continuous_apply k).comp h1
    exact (Real.continuous_cos.comp h2).continuousAt
  have hev : (fun s : ℝ => pderiv j (fun z => grimReaper2D z t k) (Function.update x i s))
      =ᶠ[nhds (x i)] fun s => if j = k then Real.tan (Function.update x i s k) else 0 := by
    filter_upwards [hc.eventually_ne (by simpa using hx)] with s hs
    exact pd_grim t k j _ hs
  unfold pderiv at hev ⊢
  rw [hev.deriv_eq]
  by_cases hj : j = k
  · by_cases hi : i = k
    · subst hi
      subst hj
      simp only [Function.update_self, and_self, if_true]
      rw [(Real.hasDerivAt_tan hx).deriv, one_div]
    · simp [hi, hj, Function.update_of_ne (Ne.symm hi)]
  · simp [hj]

lemma part4 (x : Fin 2 → ℝ) (t : ℝ) (h0 : |x 0| < Real.pi / 2) (h1 : |x 1| < Real.pi / 2) :
      let J : Matrix (Fin 2) (Fin 2) ℝ := fun k i => pderiv i (fun y => grimReaper2D y t k) x
      inducedMetric J = Matrix.diagonal (fun k => (Real.cos (x k) ^ 2)⁻¹) ∧
      (inducedMetric J)⁻¹ = Matrix.diagonal (fun k => Real.cos (x k) ^ 2) ∧
      (∀ k : Fin 2,
        deriv (fun s => grimReaper2D x s k) t =
          ∑ i : Fin 2, ∑ j : Fin 2,
            (inducedMetric J)⁻¹ i j *
              pderiv i (fun y => pderiv j (fun z => grimReaper2D z t k) y) x) := by
  intro J
  have hc : ∀ k, Real.cos (x k) ≠ 0 := by
    have hh : ∀ u : ℝ, |u| < Real.pi / 2 → Real.cos u ≠ 0 := fun u hu =>
      (Real.cos_pos_of_mem_Ioo (abs_lt.1 hu)).ne'
    exact Fin.forall_fin_two.2 ⟨hh _ h0, hh _ h1⟩
  have hJ : J = Matrix.diagonal (fun k => Real.tan (x k)) := by
    ext k i
    simp only [J, pd_grim t k i x (hc k), diagonal_apply, eq_comm]
  have hg : inducedMetric J = Matrix.diagonal (fun k => (Real.cos (x k) ^ 2)⁻¹) := by
    rw [hJ, inducedMetric, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one,
      diagonal_add]
    congr 1
    funext k
    rw [← Real.inv_one_add_tan_sq (hc k), inv_inv]; ring
  have hgi : (inducedMetric J)⁻¹ = Matrix.diagonal (fun k => Real.cos (x k) ^ 2) := by
    apply inv_eq_right_inv
    rw [hg, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    exact inv_mul_cancel₀ (pow_ne_zero 2 (hc k))
  refine ⟨hg, hgi, fun k => ?_⟩
  rw [hgi]
  simp only [pd_grim2 t k _ _ x (hc k)]
  have hd : deriv (fun s => grimReaper2D x s k) t = 1 := by
    simp [grimReaper2D]
  rw [hd]
  have := mul_inv_cancel₀ (pow_ne_zero 2 (hc k))
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp),
    Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
  simpa using this.symm

lemma part5 (m : ℕ) (A H : Matrix (Fin m) (Fin m) ℝ)
      (hA : A.transpose = A) (hA' : ∀ ξ : Fin m → ℝ, 0 ≤ quadForm A ξ)
      (hH : ∀ ξ : Fin m → ℝ, quadForm H ξ ≤ 0) :
      ∑ i : Fin m, ∑ j : Fin m, A i j * H i j ≤ 0 := by
  have hp : A.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ξ => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
    · have := hA' ξ
      rw [quad_eq] at this
      simpa using this
  obtain ⟨n, v, hB⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hp
  have e : ∑ i : Fin m, ∑ j : Fin m, A i j * H i j = ∑ k, quadForm H (v k) := by
    unfold quadForm
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [vecMulVec_apply, Pi.star_apply, star_trivial]
    ring
  rw [e]
  exact Finset.sum_nonpos fun k _ => hH _

lemma pd_eq {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ)
    (hf : DifferentiableAt ℝ f x) : pderiv i f x = fderiv ℝ f x (Pi.single i 1) := by
  have h1 := hasDerivAt_update x i (x i)
  have h2 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (x i) h1).deriv

lemma snd_nonpos {m : ℕ} (w : (Fin m → ℝ) → ℝ) (x ξ : Fin m → ℝ)
    (hw : ContDiff ℝ 2 w) (hm : IsLocalMax w x) :
    fderiv ℝ (fderiv ℝ w) x ξ ξ ≤ 0 := by
  have hd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • ξ) ξ s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const ξ).const_add x
  have hx0 : x + (0:ℝ) • ξ = x := by simp
  have h1 : deriv (fun s : ℝ => w (x + s • ξ)) = fun s => fderiv ℝ w (x + s • ξ) ξ := by
    funext s
    exact ((hd _).hasFDerivAt.comp_hasDerivAt s (hl s)).deriv
  have h2 : deriv (deriv (fun s : ℝ => w (x + s • ξ))) 0 = fderiv ℝ (fderiv ℝ w) x ξ ξ := by
    rw [h1]
    have hG := (hd2 x).hasFDerivAt.clm_apply (hasFDerivAt_const ξ x)
    rw [← hx0] at hG
    have h3 := (hG.comp_hasDerivAt (0:ℝ) (hl 0)).deriv
    rw [hx0] at h3
    refine Eq.trans h3 ?_
    simp
  have hc : ContinuousAt (fun s : ℝ => x + s • ξ) 0 := (hl 0).continuousAt
  have hmax : IsLocalMax (fun s : ℝ => w (x + s • ξ)) 0 := by
    have hc' : Filter.Tendsto (fun s : ℝ => x + s • ξ) (nhds 0) (nhds x) := by
      simpa [ContinuousAt] using hc
    have := hc'.eventually hm
    simpa [IsLocalMax, IsMaxFilter] using this
  by_contra hpos
  push Not at hpos
  rw [← h2] at hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero
    ((hd _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).continuousAt
  have hconst : (fun s : ℝ => w (x + s • ξ)) =ᶠ[nhds 0] fun _ => w (x + (0:ℝ) • ξ) := by
    filter_upwards [hmax, hmin] with s a b
    exact le_antisymm a b
  have := hconst.deriv.deriv_eq
  rw [this] at hpos
  simp at hpos

lemma part6 (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (w : (Fin m → ℝ) → ℝ) (x₀ : Fin m → ℝ)
      (hA : A.transpose = A) (hA' : ∀ ξ : Fin m → ℝ, 0 ≤ quadForm A ξ)
      (hw : ContDiff ℝ 2 w) (hm : IsLocalMax w x₀) :
      ∑ i : Fin m, ∑ j : Fin m, A i j * pderiv i (pderiv j w) x₀ ≤ 0 := by
  have hd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : ∀ i j, pderiv i (pderiv j w) x₀ =
      fderiv ℝ (fderiv ℝ w) x₀ (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have : pderiv j w = fun y => fderiv ℝ w y (Pi.single j 1) := by
      funext y; exact pd_eq j w y (hd y)
    have h := (hd2 x₀).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1:ℝ)) x₀)
    rw [this, pd_eq _ _ _ h.differentiableAt, h.fderiv]
    simp
  refine part5 m A (fun i j => pderiv i (pderiv j w) x₀) hA hA' fun ξ => ?_
  have hs : ξ = ∑ i, ξ i • (Pi.single i (1:ℝ) : Fin m → ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h := snd_nonpos w x₀ ξ hw hm
  have e3 : fderiv ℝ (fderiv ℝ w) x₀ ξ ξ =
      quadForm (fun i j => pderiv i (pderiv j w) x₀) ξ := by
    unfold quadForm
    simp only [e]
    generalize fderiv ℝ (fderiv ℝ w) x₀ = L
    have e4 : ∀ η : Fin m → ℝ, L ξ η = ∑ i, ξ i * L (Pi.single i 1) η := by
      intro η
      conv_lhs => rw [hs]
      simp
    have e5 : ∀ i, L (Pi.single i 1) ξ = ∑ j, ξ j * L (Pi.single i 1) (Pi.single j 1) := by
      intro i
      conv_lhs => rw [hs]
      simp
    rw [e4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_487996.main := by
  refine ⟨OMA_Helpers.part1, OMA_Helpers.part2, OMA_Helpers.part3, OMA_Helpers.part4, ?_, ?_⟩
  · intro m A H hA hA' _ hH
    exact OMA_Helpers.part5 m A H hA hA' hH
  · exact OMA_Helpers.part6
