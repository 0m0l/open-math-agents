import OMAReductions.R_arxiv_2611_22414_R2_H1_R1
import Mathlib

-- Step arxiv-2611.22414.R2.H1.R1.H1
-- Credit: @granaria
-- Lean checked the proof via stdin with the three dependency sources inlined.
-- The read-only workspace lacked the compiled reduction and blocked the Obsidian log.
-- OMA.solution depends only on propext, Classical.choice and Quot.sound.

open MeasureTheory ProbabilityTheory Matrix OMA.S_arxiv_2611_22414
open scoped Matrix NNReal

noncomputable section

private abbrev gauss (I : Type) [Fintype I] :=
  Measure.pi (fun _ : I => gaussianReal 0 1)

-- The scalar calculation follows the private Gaussian lemma in reduction R2.
private theorem scalarLaplace (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : ℝ, Real.exp (-t * x ^ 2) ∂gaussianReal 0 1) =
      Real.sqrt (2 * t + 1)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (-t * x ^ 2)) =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * x ^ 2) := by
    funext x
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have ht' : t + 1 / 2 ≠ 0 := by positivity
  have ht'' : 2 * t + 1 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, ht', ht'']

private lemma rotate {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (h : S.IsHermitian)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂gauss (Fin n)) =
      ∫ x, f (h.eigenvectorUnitary.val *ᵥ x) ∂gauss (Fin n) := by
  let g (x : EuclideanSpace ℝ (Fin n)) := f x
  have hg : Continuous g := by unfold g; fun_prop
  have H := congrArg (fun μ => ∫ x, g x ∂μ)
    ((map_pi_eq_stdGaussian (ι := Fin n)).trans
      (stdGaussian_eq_map_pi_orthonormalBasis h.eigenvectorBasis))
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable,
    integral_map (Continuous.aemeasurable (by fun_prop)) hg.aestronglyMeasurable] at H
  refine H.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  apply congrArg f
  funext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma vectorLaplace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, Real.exp (-t * ∑ i, (M *ᵥ x) i ^ 2) ∂gauss (Fin n)) =
      (Real.sqrt (1 + (2*t) • (Mᵀ * M)).det)⁻¹ := by
  let S := Mᵀ * M
  have ps : S.PosSemidef := by simpa [S] using posSemidef_conjTranspose_mul_self M
  let h := ps.isHermitian
  let U := h.eigenvectorUnitary.val
  let d := h.eigenvalues
  have hd (i) : 0 ≤ d i := ps.eigenvalues_nonneg i
  have diag : Uᵀ * S * U = diagonal d := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, d, Function.comp_def] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  have orth : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have detEq : (1 + (2*t) • S).det = ∏ i, (2 * (t * d i) + 1) := by
    have e : Uᵀ * (1 + (2*t) • S) * U =
        diagonal (fun i => 2 * (t * d i) + 1) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, orth, Matrix.mul_smul,
        Matrix.smul_mul, diag]
      ext i j
      by_cases hij : i = j <;> simp [hij]
      ring
    rw [← det_diagonal, ← e, det_mul, det_mul, mul_right_comm, ← det_mul, orth,
      det_one, one_mul]
  have quad (x : Fin n → ℝ) :
      (∑ i, (M *ᵥ (U *ᵥ x)) i ^ 2) = ∑ i, d i * x i ^ 2 := by
    calc
      _ = x ⬝ᵥ ((Uᵀ * S * U) *ᵥ x) := by
        simp only [S, ← mulVec_mulVec]
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]
        simp only [dotProduct, sq]
      _ = _ := by
        rw [diag]
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
  rw [rotate h _ (by simp only [mulVec, dotProduct]; fun_prop), detEq,
    Real.sqrt_prod _ (by intro i _; have := hd i; positivity), ← Finset.prod_inv_distrib]
  have eq (x : Fin n → ℝ) :
      Real.exp (-t * ∑ i, (M *ᵥ (U *ᵥ x)) i ^ 2) =
      ∏ i, Real.exp (-(t * d i) * x i ^ 2) := by
    rw [quad, ← Real.exp_sum, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => by ring)
  change (∫ x, Real.exp (-t * ∑ i, (M *ᵥ (U *ᵥ x)) i ^ 2) ∂gauss (Fin n)) = _
  simp_rw [eq]
  rw [integral_fintype_prod_eq_prod (μ := fun _ => gaussianReal 0 1)
    (fun i y => Real.exp (-(t * d i) * y ^ 2))]
  exact Finset.prod_congr rfl fun i _ => by
    rw [scalarLaplace _ (mul_nonneg ht (hd i)), Real.sqrt_inv]

private lemma rowsLaplace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (b : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫ y, Real.exp (-t * ∑ l : Fin b, ∑ i,
      (M *ᵥ (fun j => y (l,j))) i ^ 2) ∂gauss (Fin b × Fin n)) =
      ((Real.sqrt (1 + (2*t) • (Mᵀ * M)).det)⁻¹)^b := by
  have hp : MeasurePreserving (MeasurableEquiv.curry (Fin b) (Fin n) ℝ).symm
      (Measure.pi (fun _ : Fin b => gauss (Fin n))) (gauss (Fin b × Fin n)) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry_symm (fun (_ : Fin b) (_ : Fin n) => gaussianReal 0 1)
  rw [← hp.integral_comp']
  change (∫ y, Real.exp (-t * ∑ l : Fin b, ∑ i, (M *ᵥ y l) i ^ 2)
    ∂Measure.pi (fun _ : Fin b => gauss (Fin n))) = _
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (ι := Fin b) (μ := gauss (Fin n))
    (fun x => ∏ i, Real.exp (-t * (M *ᵥ x) i ^ 2)), Fintype.card_fin]
  simp_rw [← Real.exp_sum, ← Finset.mul_sum]
  rw [vectorLaplace M t ht]

private lemma splitIntegral {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
    (e : I ⊕ J ≃ R) (f : (R → ℝ) → ℝ) (hf : Integrable f (gauss R))
    (g : (I → ℝ) → (J → ℝ) → ℝ)
    (hg : ∀ v, f v = g (fun i => v (e (.inl i))) (fun j => v (e (.inr j)))) :
    (∫ v, f v ∂gauss R) = ∫ x, ∫ y, g x y ∂gauss J ∂gauss I := by
  let E := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)
  have hp : MeasurePreserving E ((gauss I).prod (gauss J)) (gauss R) :=
    (measurePreserving_piCongrLeft (fun _ : R => gaussianReal 0 1) e).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J => gaussianReal 0 1))
  have he (z : (I → ℝ) × (J → ℝ)) (a : I ⊕ J) :
      E z (e a) = Sum.elim z.1 z.2 a := by
    unfold E
    rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    cases a <;> rfl
  rw [← hp.integral_comp', integral_prod (fun z => f (E z))
    ((hp.integrable_comp_emb E.measurableEmbedding).mpr hf)]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [hg]
  simp only [he, Sum.elim_inl, Sum.elim_inr]

private lemma laplaceInt {N : ℕ} (D : Fin (N+1) → ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => Real.exp (-t * squaredFrobenius v)) (gauss (MatrixEntry D)) := by
  have hp (k : ℕ) (hk : k ≤ N) (i : Fin (D ⟨k, Nat.lt_succ_of_le hk⟩)) (l : Fin (D 0)) :
      Measurable (fun x : MatrixEntry D → ℝ => prefixProduct x k hk i l) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      simp only [prefixProduct]
      exact Finset.measurable_sum _ (fun j _ => (measurable_pi_apply _).mul (ih _ j))
  have hm : Measurable (squaredFrobenius (d := D)) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hp N le_rfl i j).pow_const _
  refine (integrable_const (1 : ℝ)).mono'
    (Real.continuous_exp.measurable.comp (hm.const_mul (-t))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by unfold squaredFrobenius; positivity)

variable {K : ℕ} (D : Fin (K+2) → ℕ)

private abbrev tailD (i : Fin (K+1)) := D i.succ
private abbrev initD (i : Fin (K+1)) := D i.castSucc

-- Transpose the first factor so its columns have the same indexing as independent rows.
private def firstSplit :
    MatrixEntry (tailD D) ⊕ (Fin (D 0) × Fin (D 1)) ≃ MatrixEntry D where
  toFun := Sum.elim (fun a => ⟨a.1.succ, a.2⟩) (fun p => ⟨0, p.swap⟩)
  invFun a := Fin.cases (motive := fun j =>
    (Fin (D j.succ) × Fin (D j.castSucc)) →
      MatrixEntry (tailD D) ⊕ (Fin (D 0) × Fin (D 1)))
    (fun p => .inr p.swap) (fun j p => .inl ⟨j,p⟩) a.1 a.2
  left_inv a := by
    rcases a with ⟨j,p⟩ | p <;> rfl
  right_inv a := by
    rcases a with ⟨j,p⟩
    induction j using Fin.cases <;> rfl

private def lastSplit :
    MatrixEntry (initD D) ⊕ (Fin (D (Fin.last _)) × Fin (D (Fin.last K).castSucc)) ≃
      MatrixEntry D where
  toFun := Sum.elim (fun a => ⟨a.1.castSucc, a.2⟩) (fun p => ⟨Fin.last K, p⟩)
  invFun a := Fin.lastCases (motive := fun j =>
    (Fin (D j.succ) × Fin (D j.castSucc)) →
      MatrixEntry (initD D) ⊕ (Fin (D (Fin.last _)) × Fin (D (Fin.last K).castSucc)))
    (fun p => .inr p) (fun j p => .inl ⟨j,p⟩) a.1 a.2
  left_inv a := by
    rcases a with ⟨j,p⟩ | p <;> simp
  right_inv a := by
    rcases a with ⟨j,p⟩
    induction j using Fin.lastCases <;> simp

private lemma prefixZero {N : ℕ} {d : Fin (N+1) → ℕ} (x : MatrixEntry d → ℝ) :
    prefixProduct x 0 (Nat.zero_le N) = (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) := by
  refine Matrix.ext (fun (i j : Fin (d 0)) => ?_)
  change (if i.val = j.val then (1 : ℝ) else 0) = (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) i j
  simp [Matrix.one_apply, Fin.ext_iff]

private abbrev mm {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) := A * B

private lemma firstProduct (v : MatrixEntry D → ℝ) (k : ℕ) (hk : k ≤ K) :
    prefixProduct v (k+1) (Nat.succ_le_succ hk) =
      prefixProduct (d := tailD D) (fun a => v (firstSplit D (.inl a))) k hk * factor v 0 := by
  let x : MatrixEntry (tailD D) → ℝ := fun a => v (firstSplit D (.inl a))
  induction k with
  | zero =>
    change mm (factor v 0) (prefixProduct v 0 (Nat.zero_le _)) =
      mm (prefixProduct x 0 (Nat.zero_le _)) (factor v 0)
    unfold mm
    erw [prefixZero, prefixZero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    let j : Fin K := ⟨k, hk⟩
    change mm (factor v j.succ) (prefixProduct v (k+1) (Nat.le_succ_of_le hk)) =
      mm (mm (factor x j) (prefixProduct x k (Nat.le_of_succ_le hk))) (factor v 0)
    unfold mm
    rw [ih (Nat.le_of_succ_le hk), Matrix.mul_assoc]
    rfl

private lemma lastProduct (v : MatrixEntry D → ℝ) (k : ℕ) (hk : k ≤ K) :
    prefixProduct v k (Nat.le_succ_of_le hk) =
      prefixProduct (d := initD D) (fun a => v (lastSplit D (.inl a))) k hk := by
  let x : MatrixEntry (initD D) → ℝ := fun a => v (lastSplit D (.inl a))
  induction k with
  | zero => rfl
  | succ k ih =>
    let j : Fin K := ⟨k, hk⟩
    change mm (factor v j.castSucc) (prefixProduct v k (by omega)) =
      mm (factor x j) (prefixProduct x k (by omega))
    rw [ih (Nat.le_of_succ_le hk)]
    rfl

private def avg (w : Fin (K+1) → ℕ) (b : ℕ) (t : ℝ) :=
  ∫ v, (let A := prefixProduct (d := w) v K le_rfl
        ((Real.sqrt (1 + (2*t) • (A * Aᵀ)).det)⁻¹)^b) ∂gauss (MatrixEntry w)

private def lap (t : ℝ) :=
  ∫ v, Real.exp (-t * squaredFrobenius v) ∂gauss (MatrixEntry D)

private lemma firstLap (t : ℝ) (ht : 0 ≤ t) :
    lap D t = avg (tailD D) (D 0) t := by
  let A (x : MatrixEntry (tailD D) → ℝ) := prefixProduct x K le_rfl
  refine (splitIntegral (firstSplit D) _ (laplaceInt D t ht)
    (fun x y => Real.exp (-t * ∑ l : Fin (D 0), ∑ i,
      (A x *ᵥ (fun j => y (l,j))) i ^ 2)) ?_).trans ?_
  · intro v
    unfold squaredFrobenius
    rw [firstProduct D v K le_rfl, Finset.sum_comm]
    rfl
  · apply integral_congr_ae
    filter_upwards with x
    refine (rowsLaplace (A x) (D 0) t ht).trans ?_
    have he : (1 + (2*t) • ((A x)ᵀ * A x)).det = (1 + (2*t) • (A x * (A x)ᵀ)).det := by
      rw [← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul]
    rw [he]

private lemma lastLap (t : ℝ) (ht : 0 ≤ t) :
    lap D t = avg (initD D) (D (Fin.last _)) t := by
  let A (x : MatrixEntry (initD D) → ℝ) := prefixProduct x K le_rfl
  refine (splitIntegral (lastSplit D) _ (laplaceInt D t ht)
    (fun x y => Real.exp (-t * ∑ l : Fin (D (Fin.last _)), ∑ i,
      ((A x)ᵀ *ᵥ (fun j => y (l,j))) i ^ 2)) ?_).trans ?_
  · intro v
    unfold squaredFrobenius
    simp only [prefixProduct, lastProduct D v K le_rfl]
    simp only [mulVec_transpose]
    rfl
  · apply integral_congr_ae
    filter_upwards with x
    refine (rowsLaplace (A x)ᵀ (D (Fin.last _)) t ht).trans ?_
    rw [transpose_transpose]

theorem OMA.solution : OMA.R_arxiv_2611_22414_R2_H1_R1.H1 := by
  intro K w b t ht
  change lap (Fin.cons b w) t = avg w b t ∧
    lap (Fin.snoc (α := fun _ => ℕ) w b) t = avg w b t
  constructor
  · exact firstLap _ t ht
  · rw [lastLap _ t ht, Fin.snoc_last]
    have h : initD (Fin.snoc (α := fun _ => ℕ) w b) = w := by
      funext i
      simp [initD]
    rw [h]

end
