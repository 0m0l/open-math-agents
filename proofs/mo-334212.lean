import OMAStatements.S_mo_334212
import Mathlib

section PartBC

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_334212

-- ===== copy of worker B's partB.lean (namespace L334212B), needed for partB1 =====

namespace L334212B

noncomputable def B_C (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, u; u, 1]
noncomputable def B_B : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1/2, 1/2; 1/2, 1, 1/2; 1/2, 1/2, 1]
noncomputable def B_Ci (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / (1 - u ^ 2), -u / (1 - u ^ 2); -u / (1 - u ^ 2), 1 / (1 - u ^ 2)]
noncomputable def B_Bi : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3/2, -1/2, -1/2; -1/2, 3/2, -1/2; -1/2, -1/2, 3/2]

theorem B_cov_eq (u : ℝ) : OMA.S_mo_334212.covariance u = Matrix.kroneckerMap (· * ·) (B_C u) B_B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [OMA.S_mo_334212.covariance, B_C, B_B, Matrix.kroneckerMap_apply]

theorem B_cov_det (u : ℝ) : (OMA.S_mo_334212.covariance u).det = (1 - u ^ 2) ^ 3 * (1 / 4) := by
  rw [B_cov_eq, Matrix.det_kronecker]
  simp [B_C, B_B, Matrix.det_fin_two_of, Matrix.det_fin_three]
  ring

theorem B_cov_inv (u : ℝ) (hu : 1 - u ^ 2 ≠ 0) :
    (OMA.S_mo_334212.covariance u)⁻¹ = Matrix.kroneckerMap (· * ·) (B_Ci u) B_Bi := by
  apply Matrix.inv_eq_right_inv
  rw [B_cov_eq, ← Matrix.mul_kronecker_mul]
  have h1 : B_C u * B_Ci u = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_C, B_Ci, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have h2 : B_B * B_Bi = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_B, B_Bi, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [h1, h2, Matrix.one_kronecker_one]

/-- explicit quadratic form, times `1 - u^2` -/
theorem B_quad (u : ℝ) (hu : 1 - u ^ 2 ≠ 0) (x : Index → ℝ) :
    (1 - u ^ 2) * dotProduct x (Matrix.mulVec (OMA.S_mo_334212.covariance u)⁻¹ x) =
      ((3/2) * (x (0,0) * x (0,0) + x (0,1) * x (0,1) + x (0,2) * x (0,2))
        - (x (0,0) * x (0,1) + x (0,0) * x (0,2) + x (0,1) * x (0,2)))
      + ((3/2) * (x (1,0) * x (1,0) + x (1,1) * x (1,1) + x (1,2) * x (1,2))
        - (x (1,0) * x (1,1) + x (1,0) * x (1,2) + x (1,1) * x (1,2)))
      - 2 * u * ((3/2) * (x (0,0) * x (1,0) + x (0,1) * x (1,1) + x (0,2) * x (1,2))
        - (1/2) * (x (0,0) * x (1,1) + x (0,0) * x (1,2) + x (0,1) * x (1,0)
          + x (0,1) * x (1,2) + x (0,2) * x (1,0) + x (0,2) * x (1,1))) := by
  rw [B_cov_inv u hu]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.kroneckerMap_apply, B_Ci, B_Bi]
  field_simp
  ring

noncomputable def B_K : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -1, -1, -1; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]

noncomputable def B_P (u : ℝ) (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  if j = 0 then !![1/2, 0; 0, 1/2]
  else !![1 / Real.sqrt 2, 0; u / Real.sqrt 2, Real.sqrt (1 - u ^ 2) / Real.sqrt 2]

noncomputable def B_M (u : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
  Matrix.blockDiagonal (B_P u) * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) B_K

theorem B_K_det : B_K.det = 4 := by
  rw [Matrix.det_succ_row_zero]
  simp [B_K, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  norm_num

theorem B_M_det (u : ℝ) : (B_M u).det = Real.sqrt (1 - u ^ 2) ^ 3 / 2 := by
  rw [B_M, Matrix.det_mul, Matrix.det_blockDiagonal, Matrix.det_kronecker, B_K_det]
  simp [B_P, Fin.prod_univ_four, Matrix.det_fin_two_of]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 2 ^ 6 = 8 := by
    have : Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
    rw [this, h2]; norm_num
  field_simp
  rw [h6]
  ring

noncomputable def B_T (u : ℝ) : (Fin 2 × Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 × Fin 4 → ℝ) :=
  Matrix.toLin' (B_M u)

theorem B_T_det (u : ℝ) : LinearMap.det (B_T u) = Real.sqrt (1 - u ^ 2) ^ 3 / 2 := by
  rw [B_T, LinearMap.det_toLin', B_M_det]

theorem B_T_apply0 (u : ℝ) (w : Fin 2 × Fin 4 → ℝ) (k : Fin 2) :
    B_T u w (k, 0) = (w (k, 0) - w (k, 1) - w (k, 2) - w (k, 3)) / 2 := by
  fin_cases k <;>
  simp [B_T, B_M, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.blockDiagonal_apply,
    B_P, B_K, Matrix.kroneckerMap_apply] <;> ring

theorem B_T_applyX (u : ℝ) (w : Fin 2 × Fin 4 → ℝ) (j : Fin 3) :
    B_T u w (0, j.succ) = (w (0, 0) + w (0, j.succ)) / Real.sqrt 2 := by
  fin_cases j <;>
  simp [B_T, B_M, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.blockDiagonal_apply,
    B_P, B_K, Matrix.kroneckerMap_apply] <;> ring

theorem B_T_applyY (u : ℝ) (w : Fin 2 × Fin 4 → ℝ) (j : Fin 3) :
    B_T u w (1, j.succ) = (u * (w (0, 0) + w (0, j.succ)) +
      Real.sqrt (1 - u ^ 2) * (w (1, 0) + w (1, j.succ))) / Real.sqrt 2 := by
  fin_cases j <;>
  simp [B_T, B_M, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.blockDiagonal_apply,
    B_P, B_K, Matrix.kroneckerMap_apply] <;> ring

theorem B_poly (u s ri w00 w01 w02 w03 w10 w11 w12 w13 : ℝ) (hs : s ^ 2 = 1 - u ^ 2)
    (hri : ri ^ 2 = 1 / 2) :
    (1 - u ^ 2) * (w00 ^ 2 + w01 ^ 2 + w02 ^ 2 + w03 ^ 2 + (w10 ^ 2 + w11 ^ 2 + w12 ^ 2 + w13 ^ 2)) =
    (1 - u ^ 2) * (((w00 - w01 - w02 - w03) / 2) ^ 2 + ((w10 - w11 - w12 - w13) / 2) ^ 2) +
    (((3/2) * ((w00 + w01) * ri * ((w00 + w01) * ri) + (w00 + w02) * ri * ((w00 + w02) * ri)
        + (w00 + w03) * ri * ((w00 + w03) * ri))
      - ((w00 + w01) * ri * ((w00 + w02) * ri) + (w00 + w01) * ri * ((w00 + w03) * ri)
        + (w00 + w02) * ri * ((w00 + w03) * ri)))
    + ((3/2) * ((u * (w00 + w01) + s * (w10 + w11)) * ri * ((u * (w00 + w01) + s * (w10 + w11)) * ri)
        + (u * (w00 + w02) + s * (w10 + w12)) * ri * ((u * (w00 + w02) + s * (w10 + w12)) * ri)
        + (u * (w00 + w03) + s * (w10 + w13)) * ri * ((u * (w00 + w03) + s * (w10 + w13)) * ri))
      - ((u * (w00 + w01) + s * (w10 + w11)) * ri * ((u * (w00 + w02) + s * (w10 + w12)) * ri)
        + (u * (w00 + w01) + s * (w10 + w11)) * ri * ((u * (w00 + w03) + s * (w10 + w13)) * ri)
        + (u * (w00 + w02) + s * (w10 + w12)) * ri * ((u * (w00 + w03) + s * (w10 + w13)) * ri)))
    - 2 * u * ((3/2) * ((w00 + w01) * ri * ((u * (w00 + w01) + s * (w10 + w11)) * ri)
        + (w00 + w02) * ri * ((u * (w00 + w02) + s * (w10 + w12)) * ri)
        + (w00 + w03) * ri * ((u * (w00 + w03) + s * (w10 + w13)) * ri))
      - (1/2) * ((w00 + w01) * ri * ((u * (w00 + w02) + s * (w10 + w12)) * ri)
        + (w00 + w01) * ri * ((u * (w00 + w03) + s * (w10 + w13)) * ri)
        + (w00 + w02) * ri * ((u * (w00 + w01) + s * (w10 + w11)) * ri)
        + (w00 + w02) * ri * ((u * (w00 + w03) + s * (w10 + w13)) * ri)
        + (w00 + w03) * ri * ((u * (w00 + w01) + s * (w10 + w11)) * ri)
        + (w00 + w03) * ri * ((u * (w00 + w02) + s * (w10 + w12)) * ri)))) := by
  linear_combination
    (-ri ^ 2 * (3*w10^2 + 2*w10*w11 + 2*w10*w12 + 2*w10*w13 + 3*w11^2 - 2*w11*w12 - 2*w11*w13
      + 3*w12^2 - 2*w12*w13 + 3*w13^2) / 2) * hs +
    ((u - 1) * (u + 1) * (3*w00^2 + 2*w00*w01 + 2*w00*w02 + 2*w00*w03 + 3*w01^2 - 2*w01*w02
      - 2*w01*w03 + 3*w02^2 - 2*w02*w03 + 3*w03^2 + 3*w10^2 + 2*w10*w11 + 2*w10*w12
      + 2*w10*w13 + 3*w11^2 - 2*w11*w12 - 2*w11*w13 + 3*w12^2 - 2*w12*w13 + 3*w13^2) / 2) * hri

/-- the last six coordinates of `B_T u w`, as a vector indexed by `Index` -/
noncomputable def B_tail (y : Fin 2 × Fin 4 → ℝ) : Index → ℝ := fun i => y (i.1, i.2.succ)

theorem B_quadT (u : ℝ) (h0 : 0 < u) (h1 : u < 1) (w : Fin 2 × Fin 4 → ℝ) :
    ∑ i, w i ^ 2 = B_T u w (0, 0) ^ 2 + B_T u w (1, 0) ^ 2 +
      dotProduct (B_tail (B_T u w))
        (Matrix.mulVec (OMA.S_mo_334212.covariance u)⁻¹ (B_tail (B_T u w))) := by
  have hu : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hq := B_quad u hu (B_tail (B_T u w))
  have hs : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
  have hri : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have key := B_poly u (Real.sqrt (1 - u ^ 2)) (Real.sqrt 2)⁻¹ (w (0,0)) (w (0,1)) (w (0,2))
    (w (0,3)) (w (1,0)) (w (1,1)) (w (1,2)) (w (1,3)) hs hri
  apply mul_left_cancel₀ hu
  rw [mul_add, hq]
  have t00 : B_tail (B_T u w) (0,0) = (w (0,0) + w (0,1)) / Real.sqrt 2 := B_T_applyX u w 0
  have t01 : B_tail (B_T u w) (0,1) = (w (0,0) + w (0,2)) / Real.sqrt 2 := B_T_applyX u w 1
  have t02 : B_tail (B_T u w) (0,2) = (w (0,0) + w (0,3)) / Real.sqrt 2 := B_T_applyX u w 2
  have t10 : B_tail (B_T u w) (1,0) = (u * (w (0,0) + w (0,1)) +
      Real.sqrt (1 - u ^ 2) * (w (1,0) + w (1,1))) / Real.sqrt 2 := B_T_applyY u w 0
  have t11 : B_tail (B_T u w) (1,1) = (u * (w (0,0) + w (0,2)) +
      Real.sqrt (1 - u ^ 2) * (w (1,0) + w (1,2))) / Real.sqrt 2 := B_T_applyY u w 1
  have t12 : B_tail (B_T u w) (1,2) = (u * (w (0,0) + w (0,3)) +
      Real.sqrt (1 - u ^ 2) * (w (1,0) + w (1,3))) / Real.sqrt 2 := B_T_applyY u w 2
  rw [t00, t01, t02, t10, t11, t12, B_T_apply0, B_T_apply0]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
  simp only [div_eq_mul_inv] at key ⊢
  linear_combination key

/-- flattening the nested product measure: `w ↦ (j ↦ k ↦ w (k, j))` is measure preserving
from `Measure.pi` on `κ × ι → ℝ` to the nested product on `ι → κ → ℝ`. -/
theorem B_curry_mp {ι κ : Type} [Fintype ι] [Fintype κ] (ν : Measure ℝ) [SigmaFinite ν] :
    MeasurePreserving (fun w : κ × ι → ℝ => fun j k => w (k, j))
      (Measure.pi fun _ => ν) (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν) := by
  have hmeas : Measurable (fun w : κ × ι → ℝ => fun (j : ι) (k : κ) => w (k, j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun k => measurable_pi_apply _))
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun _ => Set.pi univ '' Set.pi univ fun _ => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hst using hs
  have hmt : ∀ j k, MeasurableSet (t j k) := fun j k => ht j k (mem_univ _)
  have hpre : (fun w : κ × ι → ℝ => fun (j : ι) (k : κ) => w (k, j)) ⁻¹'
      Set.pi univ s = Set.pi univ (fun p : κ × ι => t p.2 p.1) := by
    ext w
    simp only [← hst, mem_preimage, mem_pi, mem_univ, true_implies, Prod.forall]
    exact ⟨fun h k j => h j k, fun h j k => h k j⟩
  have hms : MeasurableSet (Set.pi univ s) := by
    refine MeasurableSet.univ_pi (fun j => ?_)
    rw [← hst j]
    exact MeasurableSet.univ_pi (hmt j)
  rw [Measure.map_apply hmeas hms, hpre, Measure.pi_pi]
  simp_rw [← hst, Measure.pi_pi]
  rw [Fintype.prod_prod_type, Finset.prod_comm]

/-- a finite product of standard Gaussians has the product density -/
theorem B_pi_gauss {ι : Type} [Fintype ι] :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  refine Measure.pi_eq (μ := fun _ : ι => gaussianReal 0 1) (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hint : ∀ i, Integrable (gaussianPDFReal 0 1) (volume.restrict (s i)) :=
    fun i => (integrable_gaussianPDFReal 0 1).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
    (ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [gaussianReal_apply_eq_integral _ one_ne_zero]

/-- linear change of variables in a Bochner integral -/
theorem B_integral_comp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (T : E →ₗ[ℝ] E) (hT : LinearMap.det T ≠ 0) (f : E → ℝ) :
    ∫ x, f (T x) ∂μ = |(LinearMap.det T)⁻¹| * ∫ y, f y ∂μ := by
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hT
  let Te : E ≃L[ℝ] E := (LinearMap.equivOfDetNeZero T hT).toContinuousLinearEquiv
  have hTe : (⇑Te : E → E) = ⇑T := rfl
  have hemb : MeasurableEmbedding (⇑T) := by
    rw [← hTe]; exact Te.toHomeomorph.measurableEmbedding
  rw [← hemb.integral_map f, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul]

/-- the index splitting `Fin 2 × Fin 4 = Fin 2 ⊕ (Fin 2 × Fin 3)` -/
def B_sigf : Fin 2 ⊕ Index → Fin 2 × Fin 4
  | Sum.inl k => (k, 0)
  | Sum.inr i => (i.1, i.2.succ)

theorem B_sigf_bij : Function.Bijective B_sigf := by decide

noncomputable def B_sig : Fin 2 ⊕ Index ≃ Fin 2 × Fin 4 := Equiv.ofBijective B_sigf B_sigf_bij

noncomputable def B_Psi : (Fin 2 → ℝ) × (Index → ℝ) ≃ᵐ (Fin 2 × Fin 4 → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Index => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) B_sig)

theorem B_Psi_mp : MeasurePreserving B_Psi volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) B_sig).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Index => ℝ))

theorem B_Psi_l (p : (Fin 2 → ℝ) × (Index → ℝ)) (k : Fin 2) : B_Psi p (k, 0) = p.1 k := by
  change Equiv.piCongrLeft (fun _ => ℝ) B_sig _ (B_sig (Sum.inl k)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem B_Psi_r (p : (Fin 2 → ℝ) × (Index → ℝ)) (i : Index) :
    B_Psi p (i.1, i.2.succ) = p.2 i := by
  change Equiv.piCongrLeft (fun _ => ℝ) B_sig _ (B_sig (Sum.inr i)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem B_gauss2 : ∫ a : Fin 2 → ℝ, Real.exp (-(a 0 ^ 2 + a 1 ^ 2) / 2) = 2 * Real.pi := by
  have h : (fun a : Fin 2 → ℝ => Real.exp (-(a 0 ^ 2 + a 1 ^ 2) / 2)) =
      fun a => ∏ k, Real.exp (-(1 / 2) * a k ^ 2) := by
    funext a
    rw [Fin.prod_univ_two, ← Real.exp_add]
    ring_nf
  rw [h, integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2)),
    integral_gaussian]
  simp only [Fintype.card_fin]
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem B_phi8 (w : Fin 2 × Fin 4 → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (w i) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ 8 * Real.exp (-(∑ i, w i ^ 2) / 2) := by
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    intro x; simp [gaussianPDFReal]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

theorem partB1 (u : ℝ) (h0 : 0 < u) (h1 : u < 1) :
    orthantSix u = orthantOfCovariance (OMA.S_mo_334212.covariance u) := by
  have hs0 : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hs2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 < Real.sqrt 2 := by positivity
  set A := OMA.S_mo_334212.covariance u with hA
  -- the event on the flat space
  set S' : Set (Fin 2 × Fin 4 → ℝ) := {w | ∀ j : Fin 3, 0 ≤ w (0, 0) + w (0, j.succ) ∧
      0 ≤ correlatedCoordinate u (fun k => w (k, 0)) +
        correlatedCoordinate u (fun k => w (k, j.succ))} with hS'
  have hS'c : IsClosed S' := by
    simp only [hS', Set.setOf_forall, Set.setOf_and]
    exact isClosed_iInter fun j => (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by simp only [correlatedCoordinate]; fun_prop))
  have hSc : IsClosed {z : Fin 4 → Fin 2 → ℝ | ∀ j : Fin 3,
      0 ≤ z 0 0 + z j.succ 0 ∧
      0 ≤ correlatedCoordinate u (z 0) + correlatedCoordinate u (z j.succ)} := by
    simp only [Set.setOf_forall, Set.setOf_and]
    exact isClosed_iInter fun j => (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by simp only [correlatedCoordinate]; fun_prop))
  -- step 1: density form
  have hint : Integrable (fun w : Fin 2 × Fin 4 → ℝ => ∏ i, gaussianPDFReal 0 1 (w i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 1)
  have step1 : orthantSix u =
      ∫ w, S'.indicator (fun w => ∏ i, gaussianPDFReal 0 1 (w i)) w := by
    have hmp := B_curry_mp (ι := Fin 4) (κ := Fin 2) (gaussianReal 0 1)
    rw [orthantSix, ← hmp.measure_preimage hSc.measurableSet.nullMeasurableSet]
    have hpre : (fun w : Fin 2 × Fin 4 → ℝ => fun (j : Fin 4) (k : Fin 2) => w (k, j)) ⁻¹'
        {z : Fin 4 → Fin 2 → ℝ | ∀ j : Fin 3, 0 ≤ z 0 0 + z j.succ 0 ∧
          0 ≤ correlatedCoordinate u (z 0) + correlatedCoordinate u (z j.succ)} = S' := rfl
    rw [hpre, B_pi_gauss, withDensity_apply _ hS'c.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS'c.measurableSet
        (fun x _ => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))),
      integral_indicator hS'c.measurableSet]
  -- step 3: pointwise identity
  set O : Set (Fin 2 × Fin 4 → ℝ) := {y | ∀ i : Index, 0 ≤ y (i.1, i.2.succ)} with hO
  set F : (Index → ℝ) → ℝ := fun x => Real.exp (-dotProduct x (Matrix.mulVec A⁻¹ x) / 2) with hF
  set c0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ 8 with hc0
  set G : (Fin 2 × Fin 4 → ℝ) → ℝ := fun y => c0 * (Real.exp (-(y (0, 0) ^ 2 + y (1, 0) ^ 2) / 2) *
      O.indicator (fun y => F (B_tail y)) y) with hG
  have hmem : ∀ w, w ∈ S' ↔ B_T u w ∈ O := by
    intro w
    simp only [hS', hO, mem_setOf_eq, Prod.forall]
    constructor
    · intro h a j
      fin_cases a
      · simp only [Fin.zero_eta, B_T_applyX]
        exact div_nonneg (h j).1 hr0.le
      · simp only [Fin.mk_one, B_T_applyY]
        refine div_nonneg ?_ hr0.le
        have := (h j).2
        simp only [correlatedCoordinate] at this
        linarith
    · intro h j
      have hx := h 0 j
      have hy := h 1 j
      rw [B_T_applyX] at hx
      rw [B_T_applyY] at hy
      have hx' := (div_nonneg_iff.1 hx)
      have hy' := (div_nonneg_iff.1 hy)
      refine ⟨?_, ?_⟩
      · rcases hx' with h' | h'
        · exact h'.1
        · linarith [h'.2]
      · simp only [correlatedCoordinate]
        rcases hy' with h' | h'
        · linarith [h'.1]
        · linarith [h'.2]
  have step3 : ∀ w, S'.indicator (fun w => ∏ i, gaussianPDFReal 0 1 (w i)) w = G (B_T u w) := by
    intro w
    by_cases h : w ∈ S'
    · rw [indicator_of_mem h, hG]
      simp only
      rw [indicator_of_mem ((hmem w).1 h), B_phi8, B_quadT u h0 h1 w, hF, ← Real.exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem h, hG]
      simp only
      rw [indicator_of_notMem (mt (hmem w).2 h)]
      simp
  -- step 4: change of variables
  have hdet : LinearMap.det (B_T u) ≠ 0 := by
    rw [B_T_det]; positivity
  have step4 : ∫ w, G (B_T u w) = |(LinearMap.det (B_T u))⁻¹| * ∫ y, G y :=
    B_integral_comp_linear volume (B_T u) hdet G
  -- step 5: splitting off the two extra coordinates
  set Opos : Set (Index → ℝ) := {x | ∀ i, 0 ≤ x i} with hOpos
  have hOposm : MeasurableSet Opos := by
    have : Opos = Set.pi univ (fun _ => Ici 0) := by
      ext x; simp only [hOpos, mem_setOf_eq, mem_pi, mem_univ, mem_Ici, true_implies]
    rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ici)
  have hGPsi : ∀ p : (Fin 2 → ℝ) × (Index → ℝ), G (B_Psi p) =
      c0 * (Real.exp (-(p.1 0 ^ 2 + p.1 1 ^ 2) / 2) * Opos.indicator F p.2) := by
    intro p
    have htail : B_tail (B_Psi p) = p.2 := funext (fun i => B_Psi_r p i)
    have hm : B_Psi p ∈ O ↔ p.2 ∈ Opos := by
      simp only [hO, hOpos, mem_setOf_eq, B_Psi_r]
    rw [hG]
    simp only
    rw [B_Psi_l, B_Psi_l]
    by_cases h : p.2 ∈ Opos
    · rw [indicator_of_mem (hm.2 h), indicator_of_mem h, htail]
    · rw [indicator_of_notMem (mt hm.1 h), indicator_of_notMem h]
  have step5 : ∫ y, G y = c0 * ((2 * Real.pi) * ∫ x in Opos, F x) := by
    rw [← B_Psi_mp.integral_comp' G]
    simp_rw [hGPsi]
    rw [integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (fun a : Fin 2 → ℝ => Real.exp (-(a 0 ^ 2 + a 1 ^ 2) / 2))
        (fun x : Index → ℝ => Opos.indicator F x), B_gauss2, integral_indicator hOposm]
  -- step 7: constants
  have hcard : Fintype.card Index = 6 := by simp
  have hdetA : A.det = (1 - u ^ 2) ^ 3 * (1 / 4) := B_cov_det u
  have hsq : Real.sqrt ((2 * Real.pi) ^ Fintype.card Index * A.det) =
      (2 * Real.pi) ^ 3 * Real.sqrt (1 - u ^ 2) ^ 3 / 2 := by
    rw [hcard, hdetA]
    have : (2 * Real.pi) ^ 6 * ((1 - u ^ 2) ^ 3 * (1 / 4)) =
        ((2 * Real.pi) ^ 3 * Real.sqrt (1 - u ^ 2) ^ 3 / 2) ^ 2 := by
      have e2 : Real.sqrt (1 - u ^ 2) ^ 6 = (1 - u ^ 2) ^ 3 := by
        rw [show Real.sqrt (1 - u ^ 2) ^ 6 = (Real.sqrt (1 - u ^ 2) ^ 2) ^ 3 by ring, hs2]
      linear_combination (-(2 * Real.pi) ^ 6 / 4) * e2
    rw [this, Real.sqrt_sq (by positivity)]
  have hc0' : c0 = ((2 * Real.pi) ^ 4)⁻¹ := by
    rw [hc0, inv_pow]
    congr 1
    have : Real.sqrt (2 * Real.pi) ^ 8 = (Real.sqrt (2 * Real.pi) ^ 2) ^ 4 := by ring
    rw [this, Real.sq_sqrt (by positivity)]
  rw [step1, funext step3, step4, step5, orthantOfCovariance, integral_div, hsq, B_T_det, hc0']
  have hI : (∫ x in {x : Index → ℝ | ∀ i, 0 ≤ x i},
      Real.exp (-dotProduct x (Matrix.mulVec A⁻¹ x) / 2)) = ∫ x in Opos, F x := rfl
  rw [hI]
  generalize (∫ x in Opos, F x) = I
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_of_pos (by positivity)]
  field_simp

end L334212B

-- ===== end of copy of partB.lean =====

namespace L334212C

theorem C_one_add_le_exp {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    1 + t ≤ (1 + 1 / k) * Real.exp (k * t) := by
  have h1 : 1 + k * t ≤ Real.exp (k * t) := by
    have := Real.add_one_le_exp (k * t); linarith
  have h2 : 0 ≤ 1 + 1 / k := by positivity
  calc 1 + t ≤ (1 + 1 / k) * (1 + k * t) := by
        field_simp
        nlinarith [mul_nonneg hk.le ht, mul_nonneg (mul_nonneg hk.le hk.le) ht]
    _ ≤ (1 + 1 / k) * Real.exp (k * t) := mul_le_mul_of_nonneg_left h1 h2

theorem C_integrable_gauss {ι : Type} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ι → ℝ => Real.exp (-c * ∑ i, x i ^ 2)) := by
  have : (fun x : ι → ℝ => Real.exp (-c * ∑ i, x i ^ 2)) =
      fun x => ∏ i, (fun (_ : ι) (y : ℝ) => Real.exp (-c * y ^ 2)) i (x i) := by
    funext x
    rw [Finset.mul_sum, Real.exp_sum]
  rw [this]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hc)

theorem C_hd_quad (a b c t : ℝ) : HasDerivAt (fun t => a * t ^ 2 + b * t + c) (2 * a * t + b) t := by
  have h1 := ((hasDerivAt_pow 2 t).const_mul a).add ((hasDerivAt_id t).const_mul b)
  have h2 := h1.add_const c
  refine h2.congr_deriv ?_
  simp; ring

theorem C_hd_expq (a b c t : ℝ) :
    HasDerivAt (fun t => Real.exp (-(a * t ^ 2 + b * t + c) / 2))
      (Real.exp (-(a * t ^ 2 + b * t + c) / 2) * (-(2 * a * t + b) / 2)) t := by
  have h := ((C_hd_quad a b c t).neg.div_const 2).exp
  exact h

theorem C_hd_aff_expq (d e a b c t : ℝ) :
    HasDerivAt (fun t => (d * t + e) * Real.exp (-(a * t ^ 2 + b * t + c) / 2))
      (d * Real.exp (-(a * t ^ 2 + b * t + c) / 2) +
        (d * t + e) * (Real.exp (-(a * t ^ 2 + b * t + c) / 2) * (-(2 * a * t + b) / 2))) t := by
  have h1 : HasDerivAt (fun t => d * t + e) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).add_const e
  exact h1.mul (C_hd_expq a b c t)

/-- the 2D Gaussian kernel -/
noncomputable def C_h (α β γ l μ s t : ℝ) : ℝ :=
  Real.exp (-(α * s ^ 2 + 2 * β * s * t + γ * t ^ 2 + 2 * l * s + 2 * μ * t) / 2)

theorem C_h_pos (α β γ l μ s t : ℝ) : 0 < C_h α β γ l μ s t := Real.exp_pos _

theorem C_h_bound {α β γ l μ m : ℝ} (hm : 0 < m)
    (hq : ∀ s t, m * (s ^ 2 + t ^ 2) ≤ α * s ^ 2 + 2 * β * s * t + γ * t ^ 2) (s t : ℝ) :
    C_h α β γ l μ s t ≤ Real.exp ((l ^ 2 + μ ^ 2) / m) * Real.exp (-(m / 4) * (s ^ 2 + t ^ 2)) := by
  unfold C_h
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := hq s t
  have e1 : -(l * s) ≤ m * s ^ 2 / 4 + l ^ 2 / m := by
    have : 0 ≤ (m * s + 2 * l) ^ 2 / (4 * m) := by positivity
    have e : (m * s + 2 * l) ^ 2 / (4 * m) = m * s ^ 2 / 4 + l * s + l ^ 2 / m := by
      field_simp; ring
    linarith
  have e2 : -(μ * t) ≤ m * t ^ 2 / 4 + μ ^ 2 / m := by
    have : 0 ≤ (m * t + 2 * μ) ^ 2 / (4 * m) := by positivity
    have e : (m * t + 2 * μ) ^ 2 / (4 * m) = m * t ^ 2 / 4 + μ * t + μ ^ 2 / m := by
      field_simp; ring
    linarith
  have : (l ^ 2 + μ ^ 2) / m = l ^ 2 / m + μ ^ 2 / m := by ring
  rw [this]
  nlinarith

/-- polynomial times kernel bound -/
theorem C_poly_h_bound {α β γ l μ m : ℝ} (hm : 0 < m)
    (hq : ∀ s t, m * (s ^ 2 + t ^ 2) ≤ α * s ^ 2 + 2 * β * s * t + γ * t ^ 2)
    (a0 a1 a2 b0 b1 b2 e : ℝ) : ∃ C, ∀ s t,
    |((a0 + a1 * s + a2 * t) * (b0 + b1 * s + b2 * t) + e) * C_h α β γ l μ s t| ≤
      C * (Real.exp (-(m / 8) * s ^ 2) * Real.exp (-(m / 8) * t ^ 2)) := by
  set A := |a0| + |a1| + |a2|
  set B := |b0| + |b1| + |b2|
  set K := (1 + 1 / (m / 16)) ^ 2
  refine ⟨(A * B + |e|) * K * Real.exp ((l ^ 2 + μ ^ 2) / m), fun s t => ?_⟩
  set Y := 1 + (s ^ 2 + t ^ 2)
  have hY1 : 1 ≤ Y := by simp only [Y]; nlinarith [sq_nonneg s, sq_nonneg t]
  have hs : |s| ≤ Y := by
    have : |s| ≤ 1 + s ^ 2 := by
      rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1)]
    nlinarith [sq_nonneg t]
  have ht : |t| ≤ Y := by
    have : |t| ≤ 1 + t ^ 2 := by
      rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
    nlinarith [sq_nonneg s]
  have hA : |a0 + a1 * s + a2 * t| ≤ A * Y := by
    calc |a0 + a1 * s + a2 * t| ≤ |a0| + |a1| * |s| + |a2| * |t| := by
          have := abs_add_three a0 (a1 * s) (a2 * t)
          rwa [abs_mul, abs_mul] at this
      _ ≤ |a0| * Y + |a1| * Y + |a2| * Y := by
          have h1 := mul_le_mul_of_nonneg_left hY1 (abs_nonneg a0)
          have h2 := mul_le_mul_of_nonneg_left hs (abs_nonneg a1)
          have h3 := mul_le_mul_of_nonneg_left ht (abs_nonneg a2)
          linarith
      _ = A * Y := by ring
  have hB : |b0 + b1 * s + b2 * t| ≤ B * Y := by
    calc |b0 + b1 * s + b2 * t| ≤ |b0| + |b1| * |s| + |b2| * |t| := by
          have := abs_add_three b0 (b1 * s) (b2 * t)
          rwa [abs_mul, abs_mul] at this
      _ ≤ |b0| * Y + |b1| * Y + |b2| * Y := by
          have h1 := mul_le_mul_of_nonneg_left hY1 (abs_nonneg b0)
          have h2 := mul_le_mul_of_nonneg_left hs (abs_nonneg b1)
          have h3 := mul_le_mul_of_nonneg_left ht (abs_nonneg b2)
          linarith
      _ = B * Y := by ring
  have hP : |(a0 + a1 * s + a2 * t) * (b0 + b1 * s + b2 * t) + e| ≤ (A * B + |e|) * Y ^ 2 := by
    calc _ ≤ |a0 + a1 * s + a2 * t| * |b0 + b1 * s + b2 * t| + |e| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (A * Y) * (B * Y) + |e| * Y ^ 2 := by
          have h1 := mul_le_mul hA hB (abs_nonneg _) (by positivity)
          have h2 : |e| ≤ |e| * Y ^ 2 := by
            have : 1 ≤ Y ^ 2 := by nlinarith
            nlinarith [abs_nonneg e]
          linarith
      _ = _ := by ring
  have hYe : Y ≤ (1 + 1 / (m / 16)) * Real.exp ((m / 16) * (s ^ 2 + t ^ 2)) :=
    C_one_add_le_exp (by positivity) (by positivity)
  have hY2 : Y ^ 2 ≤ K * Real.exp ((m / 8) * (s ^ 2 + t ^ 2)) := by
    have h0 : 0 ≤ Y := by linarith
    calc Y ^ 2 ≤ ((1 + 1 / (m / 16)) * Real.exp ((m / 16) * (s ^ 2 + t ^ 2))) ^ 2 :=
          pow_le_pow_left₀ h0 hYe 2
      _ = K * Real.exp ((m / 8) * (s ^ 2 + t ^ 2)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hh := C_h_bound (l := l) (μ := μ) hm hq s t
  rw [abs_mul, abs_of_pos (C_h_pos _ _ _ _ _ _ _)]
  have hAB : 0 ≤ A * B + |e| := by positivity
  calc _ ≤ ((A * B + |e|) * Y ^ 2) * (Real.exp ((l ^ 2 + μ ^ 2) / m) *
        Real.exp (-(m / 4) * (s ^ 2 + t ^ 2))) := by
        exact mul_le_mul hP hh (C_h_pos _ _ _ _ _ _ _).le (by positivity)
    _ ≤ ((A * B + |e|) * (K * Real.exp ((m / 8) * (s ^ 2 + t ^ 2)))) *
        (Real.exp ((l ^ 2 + μ ^ 2) / m) * Real.exp (-(m / 4) * (s ^ 2 + t ^ 2))) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY2 hAB) (by positivity)
    _ = _ := by
        have : Real.exp ((m / 8) * (s ^ 2 + t ^ 2)) * Real.exp (-(m / 4) * (s ^ 2 + t ^ 2)) =
            Real.exp (-(m / 8) * s ^ 2) * Real.exp (-(m / 8) * t ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ = (A * B + |e|) * K * Real.exp ((l ^ 2 + μ ^ 2) / m) *
              (Real.exp ((m / 8) * (s ^ 2 + t ^ 2)) * Real.exp (-(m / 4) * (s ^ 2 + t ^ 2))) := by ring
          _ = _ := by rw [this]


theorem C_h_cont (α β γ l μ : ℝ) : Continuous (fun w : ℝ × ℝ => C_h α β γ l μ w.1 w.2) := by
  unfold C_h; fun_prop

theorem C_slice_integrable {α β γ l μ m : ℝ} (hm : 0 < m)
    (hq : ∀ s t, m * (s ^ 2 + t ^ 2) ≤ α * s ^ 2 + 2 * β * s * t + γ * t ^ 2)
    (a0 a1 a2 b0 b1 b2 e s : ℝ) :
    Integrable (fun t => ((a0 + a1 * s + a2 * t) * (b0 + b1 * s + b2 * t) + e) * C_h α β γ l μ s t) := by
  obtain ⟨C, hC⟩ := C_poly_h_bound (l := l) (μ := μ) hm hq a0 a1 a2 b0 b1 b2 e
  refine Integrable.mono' (((integrable_exp_neg_mul_sq (b := m / 8) (by positivity)).const_mul
    (C * Real.exp (-(m / 8) * s ^ 2)))) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold C_h; fun_prop
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [Real.norm_eq_abs]
    calc _ ≤ _ := hC s t
      _ = _ := by ring

theorem C_slice_integrable' {α β γ l μ m : ℝ} (hm : 0 < m)
    (hq : ∀ s t, m * (s ^ 2 + t ^ 2) ≤ α * s ^ 2 + 2 * β * s * t + γ * t ^ 2)
    (a0 a1 a2 b0 b1 b2 e t : ℝ) :
    Integrable (fun s => ((a0 + a1 * s + a2 * t) * (b0 + b1 * s + b2 * t) + e) * C_h α β γ l μ s t) := by
  obtain ⟨C, hC⟩ := C_poly_h_bound (l := l) (μ := μ) hm hq a0 a1 a2 b0 b1 b2 e
  refine Integrable.mono' (((integrable_exp_neg_mul_sq (b := m / 8) (by positivity)).const_mul
    (C * Real.exp (-(m / 8) * t ^ 2)))) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold C_h; fun_prop
  · refine Filter.Eventually.of_forall (fun s => ?_)
    rw [Real.norm_eq_abs]
    calc _ ≤ _ := hC s t
      _ = _ := by ring

theorem C_T2 {α β γ l μ m : ℝ} (hm : 0 < m)
    (hq : ∀ s t, m * (s ^ 2 + t ^ 2) ≤ α * s ^ 2 + 2 * β * s * t + γ * t ^ 2) :
    ∫ w : ℝ × ℝ, (Ici (0:ℝ) ×ˢ Ici (0:ℝ)).indicator (fun w => C_h α β γ l μ w.1 w.2 *
      ((α * w.1 + β * w.2 + l) * (β * w.1 + γ * w.2 + μ) - β)) w = 1 := by
  set D : ℝ × ℝ → ℝ := fun w => C_h α β γ l μ w.1 w.2 *
      ((α * w.1 + β * w.2 + l) * (β * w.1 + γ * w.2 + μ) - β) with hD
  have hDint : Integrable D (volume.prod volume) := by
    obtain ⟨C, hC⟩ := C_poly_h_bound (l := l) (μ := μ) hm hq l α β μ β γ (-β)
    have hb : Integrable (fun w : ℝ × ℝ => Real.exp (-(m / 8) * w.1 ^ 2) *
        Real.exp (-(m / 8) * w.2 ^ 2)) (volume.prod volume) :=
      Integrable.mul_prod (integrable_exp_neg_mul_sq (by positivity))
        (integrable_exp_neg_mul_sq (by positivity))
    refine Integrable.mono' (hb.const_mul C) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      simp only [hD]; unfold C_h; fun_prop
    · refine Filter.Eventually.of_forall (fun w => ?_)
      rw [Real.norm_eq_abs]
      calc |D w| = |((l + α * w.1 + β * w.2) * (μ + β * w.1 + γ * w.2) + -β) *
            C_h α β γ l μ w.1 w.2| := by
            simp only [hD]; congr 1; ring
        _ ≤ _ := hC w.1 w.2
  rw [Measure.volume_eq_prod, integral_prod _ (hDint.indicator (measurableSet_Ici.prod measurableSet_Ici))]
  -- inner integrals
  have hin : ∀ s : ℝ, ∫ t, (Ici (0:ℝ) ×ˢ Ici (0:ℝ)).indicator D (s, t) =
      (Ici (0:ℝ)).indicator (fun s => (α * s + l) * C_h α β γ l μ s 0) s := by
    intro s
    by_cases hs : 0 ≤ s
    · have e1 : (fun t => (Ici (0:ℝ) ×ˢ Ici (0:ℝ)).indicator D (s, t)) =
          (Ici (0:ℝ)).indicator (fun t => D (s, t)) := by
        funext t
        by_cases ht : 0 ≤ t
        · simp [Set.indicator, hs, ht]
        · simp [Set.indicator, hs, ht]
      rw [e1, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        Set.indicator_of_mem (show s ∈ Ici (0:ℝ) from hs)]
      set F : ℝ → ℝ := fun t => (((-(α * s + l)) + 0 * s + (-β) * t) * (1 + 0 * s + 0 * t) + 0) *
        C_h α β γ l μ s t with hF
      have hFd : ∀ t, HasDerivAt F (D (s, t)) t := by
        intro t
        have h := C_hd_aff_expq (-β) (-(α * s + l)) γ (2 * β * s + 2 * μ) (α * s ^ 2 + 2 * l * s) t
        have eF : F = fun t => (-β * t + -(α * s + l)) *
            Real.exp (-(γ * t ^ 2 + (2 * β * s + 2 * μ) * t + (α * s ^ 2 + 2 * l * s)) / 2) := by
          funext t; simp only [hF, C_h]
          congr 1
          · ring
          · congr 1; ring
        rw [eF]
        refine h.congr_deriv ?_
        simp only [hD, C_h]
        have : Real.exp (-(α * s ^ 2 + 2 * β * s * t + γ * t ^ 2 + 2 * l * s + 2 * μ * t) / 2) =
            Real.exp (-(γ * t ^ 2 + (2 * β * s + 2 * μ) * t + (α * s ^ 2 + 2 * l * s)) / 2) := by
          congr 1; ring
        rw [this]; ring
      have hDs : Integrable (fun t => D (s, t)) := by
        have := C_slice_integrable (l := l) (μ := μ) hm hq l α β μ β γ (-β) s
        refine this.congr (Filter.Eventually.of_forall (fun t => ?_))
        simp only [hD]; ring
      have hFi : Integrable F := C_slice_integrable (l := l) (μ := μ) hm hq _ _ _ _ _ _ _ s
      have hlim : Filter.Tendsto F Filter.atTop (nhds 0) :=
        tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun t _ => hFd t)
          hDs.integrableOn hFi.integrableOn
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hFd t) hDs.integrableOn hlim]
      simp only [hF]; ring
    · have e1 : (fun t => (Ici (0:ℝ) ×ˢ Ici (0:ℝ)).indicator D (s, t)) = fun _ => 0 := by
        funext t; simp [Set.indicator, hs]
      rw [e1, Set.indicator_of_notMem (show s ∉ Ici (0:ℝ) from hs)]
      simp
  simp_rw [hin]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  set G : ℝ → ℝ := fun s => (((-1) + 0 * s + 0 * (0:ℝ)) * (1 + 0 * s + 0 * (0:ℝ)) + 0) *
    C_h α β γ l μ s 0 with hG
  have hGd : ∀ s, HasDerivAt G ((α * s + l) * C_h α β γ l μ s 0) s := by
    intro s
    have h := C_hd_aff_expq 0 (-1) α (2 * l) 0 s
    have eG : G = fun s => (0 * s + -1) * Real.exp (-(α * s ^ 2 + 2 * l * s + 0) / 2) := by
      funext s; simp only [hG, C_h]
      congr 1
      · ring
      · congr 1; ring
    rw [eG]
    refine h.congr_deriv ?_
    simp only [C_h]
    have : Real.exp (-(α * s ^ 2 + 2 * β * s * 0 + γ * 0 ^ 2 + 2 * l * s + 2 * μ * 0) / 2) =
        Real.exp (-(α * s ^ 2 + 2 * l * s + 0) / 2) := by
      congr 1; ring
    rw [this]; ring
  have hgi : Integrable (fun s => (α * s + l) * C_h α β γ l μ s 0) := by
    have := C_slice_integrable' (l := l) (μ := μ) hm hq l α 0 1 0 0 0 0
    refine this.congr (Filter.Eventually.of_forall (fun t => ?_))
    simp only []; ring
  have hGi : Integrable G := C_slice_integrable' (l := l) (μ := μ) hm hq _ _ _ _ _ _ _ 0
  have hlim : Filter.Tendsto G Filter.atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun t _ => hGd t)
      hgi.integrableOn hGi.integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hGd t) hgi.integrableOn hlim]
  simp [hG, C_h]




noncomputable def C_ext {ι R : Type} (e : R ⊕ Fin 2 ≃ ι) (y : R → ℝ) (s t : ℝ) : ι → ℝ :=
  fun i => Sum.elim y ![s, t] (e.symm i)

noncomputable def C_Psi {ι R : Type} [Fintype ι] [Fintype R] (e : R ⊕ Fin 2 ≃ ι) :
    (R → ℝ) × (ℝ × ℝ) ≃ᵐ (ι → ℝ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (R → ℝ))
    (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : R ⊕ Fin 2 => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e))

theorem C_Psi_mp {ι R : Type} [Fintype ι] [Fintype R] (e : R ⊕ Fin 2 ≃ ι) :
    MeasurePreserving (C_Psi e) volume volume := by
  unfold C_Psi
  rw [MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans]
  have h1 : MeasurePreserving ((MeasurableEquiv.refl (R → ℝ)).prodCongr
      (MeasurableEquiv.piFinTwo fun _ => ℝ).symm) volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ => ℝ)).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : R ⊕ Fin 2 => ℝ)
  have h3 := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  exact (h3.comp h2).comp h1

theorem C_Psi_apply {ι R : Type} [Fintype ι] [Fintype R] (e : R ⊕ Fin 2 ≃ ι) (w : (R → ℝ) × (ℝ × ℝ)) :
    C_Psi e w = C_ext e w.1 w.2.1 w.2.2 := by
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  unfold C_Psi C_ext
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [Equiv.piCongrLeft_apply_apply]
  simp only [Equiv.symm_apply_apply]
  rcases j with r | k
  · rfl
  · fin_cases k <;> rfl


section face
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

def C_orth (ι : Type) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem C_orth_meas (ι : Type) [Fintype ι] : MeasurableSet (C_orth ι) := by
  have : C_orth ι = Set.pi univ (fun _ => Ici (0:ℝ)) := by
    ext x; simp [C_orth, Pi.le_def]
  rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ici)

def C_PR (e : R ⊕ Fin 2 ≃ ι) (P : Matrix ι ι ℝ) : Matrix R R ℝ :=
  fun a b => P (e (Sum.inl a)) (e (Sum.inl b))

theorem C_ext_inl (e : R ⊕ Fin 2 ≃ ι) (y : R → ℝ) (s t : ℝ) (r : R) :
    C_ext e y s t (e (Sum.inl r)) = y r := by simp [C_ext]

theorem C_ext_inr0 (e : R ⊕ Fin 2 ≃ ι) (y : R → ℝ) (s t : ℝ) :
    C_ext e y s t (e (Sum.inr 0)) = s := by simp [C_ext]

theorem C_ext_inr1 (e : R ⊕ Fin 2 ≃ ι) (y : R → ℝ) (s t : ℝ) :
    C_ext e y s t (e (Sum.inr 1)) = t := by simp [C_ext]

theorem C_sum_e (e : R ⊕ Fin 2 ≃ ι) (f : ι → ℝ) :
    ∑ i, f i = ∑ r, f (e (Sum.inl r)) + (f (e (Sum.inr 0)) + f (e (Sum.inr 1))) := by
  rw [← e.sum_comp]; simp [Fintype.sum_sum_type, Fin.sum_univ_two]

theorem C_mulVec_ext (e : R ⊕ Fin 2 ≃ ι) (P : Matrix ι ι ℝ) (y : R → ℝ) (s t : ℝ) (i : ι) :
    (P.mulVec (C_ext e y s t)) i = ∑ r, P i (e (Sum.inl r)) * y r +
      P i (e (Sum.inr 0)) * s + P i (e (Sum.inr 1)) * t := by
  simp only [Matrix.mulVec, dotProduct]
  rw [C_sum_e e]
  simp only [C_ext_inl, C_ext_inr0, C_ext_inr1]
  ring

theorem C_quad_ext (e : R ⊕ Fin 2 ≃ ι) (P : Matrix ι ι ℝ) (hPs : ∀ i j, P i j = P j i)
    (y : R → ℝ) (s t : ℝ) :
    dotProduct (C_ext e y s t) (P.mulVec (C_ext e y s t)) =
      dotProduct y ((C_PR e P).mulVec y) +
      2 * s * (∑ r, P (e (Sum.inr 0)) (e (Sum.inl r)) * y r) +
      2 * t * (∑ r, P (e (Sum.inr 1)) (e (Sum.inl r)) * y r) +
      P (e (Sum.inr 0)) (e (Sum.inr 0)) * s ^ 2 +
      2 * P (e (Sum.inr 0)) (e (Sum.inr 1)) * s * t +
      P (e (Sum.inr 1)) (e (Sum.inr 1)) * t ^ 2 := by
  rw [dotProduct, C_sum_e e]
  simp only [C_ext_inl, C_ext_inr0, C_ext_inr1, C_mulVec_ext]
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ r, y r * (P (e (Sum.inl r)) (e (Sum.inr 0)) * s) =
      s * ∑ r, P (e (Sum.inr 0)) (e (Sum.inl r)) * y r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_); rw [hPs]; ring
  have h2 : ∑ r, y r * (P (e (Sum.inl r)) (e (Sum.inr 1)) * t) =
      t * ∑ r, P (e (Sum.inr 1)) (e (Sum.inl r)) * y r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_); rw [hPs]; ring
  have h3 : ∑ r, y r * ∑ r', P (e (Sum.inl r)) (e (Sum.inl r')) * y r' =
      dotProduct y ((C_PR e P).mulVec y) := by
    simp [dotProduct, Matrix.mulVec, C_PR]
  have h4 : s * ∑ r, P (e (Sum.inr 0)) (e (Sum.inl r)) * y r =
      ∑ x, s * (P (e (Sum.inr 0)) (e (Sum.inl x)) * y x) := by rw [Finset.mul_sum]
  have h5 : t * ∑ r, P (e (Sum.inr 1)) (e (Sum.inl r)) * y r =
      ∑ x, t * (P (e (Sum.inr 1)) (e (Sum.inl x)) * y x) := by rw [Finset.mul_sum]
  rw [h1, h2, h3, hPs (e (Sum.inr 1)) (e (Sum.inr 0))]
  ring

theorem C_ext_orth (e : R ⊕ Fin 2 ≃ ι) (y : R → ℝ) (s t : ℝ) :
    C_ext e y s t ∈ C_orth ι ↔ (y ∈ C_orth R ∧ (s, t) ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ)) := by
  simp only [C_orth, mem_setOf_eq, mem_prod, mem_Ici]
  constructor
  · intro h
    refine ⟨fun r => ?_, ?_, ?_⟩
    · have := h (e (Sum.inl r)); rwa [C_ext_inl] at this
    · have := h (e (Sum.inr 0)); rwa [C_ext_inr0] at this
    · have := h (e (Sum.inr 1)); rwa [C_ext_inr1] at this
  · rintro ⟨hy, hs, ht⟩ i
    obtain ⟨j, rfl⟩ := e.surjective i
    rcases j with r | k
    · rw [C_ext_inl]; exact hy r
    · fin_cases k
      · simpa [C_ext] using hs
      · simpa [C_ext] using ht

theorem C_quad_cont (P : Matrix ι ι ℝ) : Continuous (fun x : ι → ℝ => dotProduct x (P.mulVec x)) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

theorem C_mulVec_cont (P : Matrix ι ι ℝ) (p : ι) : Continuous (fun x : ι → ℝ => (P.mulVec x) p) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

theorem C_D_bound (P : Matrix ι ι ℝ) {m : ℝ} (hm : 0 < m)
    (hpos : ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ dotProduct x (P.mulVec x)) (p q : ι) (K : ℝ) :
    ∃ C, ∀ x : ι → ℝ, |K * Real.exp (-(dotProduct x (P.mulVec x)) / 2) *
      ((P.mulVec x) p * (P.mulVec x) q - P p q)| ≤ C * Real.exp (-(m / 4) * ∑ i, x i ^ 2) := by
  set M := ∑ i, ∑ j, |P i j|
  have hM0 : 0 ≤ M := by positivity
  refine ⟨|K| * (M ^ 2 + M) * (1 + 1 / (m / 8)) ^ 2, fun x => ?_⟩
  set S := ∑ i, x i ^ 2
  have hS0 : 0 ≤ S := by positivity
  have hxj : ∀ j, |x j| ≤ 1 + S := by
    intro j
    have h1 : x j ^ 2 ≤ S := Finset.single_le_sum (f := fun i => x i ^ 2)
      (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    have : |x j| ≤ 1 + x j ^ 2 := by
      rcases abs_cases (x j) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [sq_nonneg (x j - 1), sq_nonneg (x j + 1)]
    linarith
  have hrow : ∀ i, |(P.mulVec x) i| ≤ M * (1 + S) := by
    intro i
    calc |(P.mulVec x) i| = |∑ j, P i j * x j| := rfl
      _ ≤ ∑ j, |P i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |P i j| * (1 + S) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxj j) (abs_nonneg _)
      _ = (∑ j, |P i j|) * (1 + S) := by rw [Finset.sum_mul]
      _ ≤ M * (1 + S) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.single_le_sum (f := fun i => ∑ j, |P i j|) (fun i _ => by positivity)
            (Finset.mem_univ i)
  have hPpq : |P p q| ≤ M := by
    calc |P p q| ≤ ∑ j, |P p j| := Finset.single_le_sum (f := fun j => |P p j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ q)
      _ ≤ M := Finset.single_le_sum (f := fun i => ∑ j, |P i j|) (fun i _ => by positivity)
            (Finset.mem_univ p)
  have hbr : |(P.mulVec x) p * (P.mulVec x) q - P p q| ≤ (M ^ 2 + M) * (1 + S) ^ 2 := by
    have h1S : 1 ≤ (1 + S) ^ 2 := by nlinarith
    calc _ ≤ |(P.mulVec x) p| * |(P.mulVec x) q| + |P p q| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ (M * (1 + S)) * (M * (1 + S)) + M * (1 + S) ^ 2 := by
          have := mul_le_mul (hrow p) (hrow q) (abs_nonneg _) (by positivity)
          nlinarith
      _ = _ := by ring
  have hY : (1 + S) ^ 2 ≤ (1 + 1 / (m / 8)) ^ 2 * Real.exp ((m / 4) * S) := by
    have h := C_one_add_le_exp (k := m / 8) (by positivity) hS0
    calc (1 + S) ^ 2 ≤ ((1 + 1 / (m / 8)) * Real.exp ((m / 8) * S)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h 2
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hE : Real.exp (-(dotProduct x (P.mulVec x)) / 2) ≤ Real.exp (-(m / 2) * S) := by
    apply Real.exp_le_exp.mpr; have := hpos x; linarith
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |K| * Real.exp (-(dotProduct x (P.mulVec x)) / 2) * |(P.mulVec x) p * (P.mulVec x) q - P p q|
      ≤ |K| * Real.exp (-(m / 2) * S) * ((M ^ 2 + M) * ((1 + 1 / (m / 8)) ^ 2 *
          Real.exp ((m / 4) * S))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hE (abs_nonneg _)) ?_ (abs_nonneg _)
          (by positivity)
        exact hbr.trans (mul_le_mul_of_nonneg_left hY (by positivity))
    _ = _ := by
        have : Real.exp (-(m / 2) * S) * Real.exp ((m / 4) * S) = Real.exp (-(m / 4) * S) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = |K| * (M ^ 2 + M) * (1 + 1 / (m / 8)) ^ 2 *
              (Real.exp (-(m / 2) * S) * Real.exp ((m / 4) * S)) := by ring
          _ = _ := by rw [this]

theorem C_D_integrable (P : Matrix ι ι ℝ) {m : ℝ} (hm : 0 < m)
    (hpos : ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ dotProduct x (P.mulVec x)) (p q : ι) (K : ℝ) :
    Integrable (fun x : ι → ℝ => K * Real.exp (-(dotProduct x (P.mulVec x)) / 2) *
      ((P.mulVec x) p * (P.mulVec x) q - P p q)) := by
  obtain ⟨C, hC⟩ := C_D_bound P hm hpos p q K
  refine Integrable.mono' ((C_integrable_gauss (ι := ι) (c := m / 4) (by positivity)).const_mul C) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have h1 := C_quad_cont P
    have h2 := C_mulVec_cont P p
    have h3 := C_mulVec_cont P q
    fun_prop
  · exact Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC x)


theorem C_face (e : R ⊕ Fin 2 ≃ ι) (P : Matrix ι ι ℝ) (hPs : ∀ i j, P i j = P j i) {m : ℝ}
    (hm : 0 < m) (hpos : ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ dotProduct x (P.mulVec x)) (K : ℝ) :
    ∫ x in C_orth ι, K * Real.exp (-(dotProduct x (P.mulVec x)) / 2) *
      ((P.mulVec x) (e (Sum.inr 0)) * (P.mulVec x) (e (Sum.inr 1)) - P (e (Sum.inr 0)) (e (Sum.inr 1)))
    = ∫ y in C_orth R, K * Real.exp (-(dotProduct y ((C_PR e P).mulVec y)) / 2) := by
  set p := e (Sum.inr 0)
  set q := e (Sum.inr 1)
  set F : (ι → ℝ) → ℝ := fun x => K * Real.exp (-(dotProduct x (P.mulVec x)) / 2) *
      ((P.mulVec x) p * (P.mulVec x) q - P p q) with hF
  have hFi : Integrable F := C_D_integrable P hm hpos p q K
  have hFOi : Integrable ((C_orth ι).indicator F) := hFi.indicator (C_orth_meas ι)
  rw [← integral_indicator (C_orth_meas ι), ← integral_indicator (C_orth_meas R)]
  rw [← (C_Psi_mp e).integral_comp']
  have hint : Integrable (fun w => (C_orth ι).indicator F (C_Psi e w)) (volume.prod volume) := by
    have := ((C_Psi_mp e).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hFOi
    exact this
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  congr 1
  funext y
  simp_rw [C_Psi_apply]
  -- the pointwise identity
  set α := P p p
  set β := P p q
  set γ := P q q
  set L := ∑ r, P p (e (Sum.inl r)) * y r
  set M := ∑ r, P q (e (Sum.inl r)) * y r
  set ν := dotProduct y ((C_PR e P).mulVec y)
  have hpt : ∀ s t, F (C_ext e y s t) = K * Real.exp (-ν / 2) *
      (C_h α β γ L M s t * ((α * s + β * t + L) * (β * s + γ * t + M) - β)) := by
    intro s t
    simp only [hF]
    rw [C_quad_ext e P hPs, C_mulVec_ext, C_mulVec_ext, hPs q p]
    unfold C_h
    have : Real.exp (-(ν + 2 * s * L + 2 * t * M + α * s ^ 2 + 2 * β * s * t + γ * t ^ 2) / 2) =
        Real.exp (-ν / 2) * Real.exp (-(α * s ^ 2 + 2 * β * s * t + γ * t ^ 2 + 2 * L * s +
          2 * M * t) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have hq2 : ∀ s t, m * (s ^ 2 + t ^ 2) ≤ α * s ^ 2 + 2 * β * s * t + γ * t ^ 2 := by
    intro s t
    have h := hpos (C_ext e 0 s t)
    rw [C_quad_ext e P hPs, C_sum_e e] at h
    simp only [C_ext_inl, C_ext_inr0, C_ext_inr1, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      dotProduct_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_dotProduct] at h
    have e2 : α * s ^ 2 + 2 * β * s * t + γ * t ^ 2 = P (e (Sum.inr 0)) (e (Sum.inr 0)) * s ^ 2 +
        2 * P (e (Sum.inr 0)) (e (Sum.inr 1)) * s * t + P (e (Sum.inr 1)) (e (Sum.inr 1)) * t ^ 2 := rfl
    linarith
  by_cases hy : y ∈ C_orth R
  · rw [Set.indicator_of_mem hy]
    have e1 : (fun z : ℝ × ℝ => (C_orth ι).indicator F (C_ext e y z.1 z.2)) =
        fun z => K * Real.exp (-ν / 2) * (Ici (0:ℝ) ×ˢ Ici (0:ℝ)).indicator (fun w => C_h α β γ L M w.1 w.2 *
          ((α * w.1 + β * w.2 + L) * (β * w.1 + γ * w.2 + M) - β)) z := by
      funext z
      by_cases hz : z ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ)
      · rw [Set.indicator_of_mem ((C_ext_orth e y z.1 z.2).mpr ⟨hy, hz⟩), Set.indicator_of_mem hz,
          hpt]
      · rw [Set.indicator_of_notMem (fun h => hz ((C_ext_orth e y z.1 z.2).mp h).2),
          Set.indicator_of_notMem hz]
        simp
    rw [e1, integral_const_mul, C_T2 hm hq2]
    ring
  · rw [Set.indicator_of_notMem hy]
    have e1 : (fun z : ℝ × ℝ => (C_orth ι).indicator F (C_ext e y z.1 z.2)) = fun _ => 0 := by
      funext z
      rw [Set.indicator_of_notMem (fun h => hy ((C_ext_orth e y z.1 z.2).mp h).1)]
    rw [e1]; simp

end face

section plackett
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def C_C (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun a b => if a = b then 1 else v

noncomputable def C_Ci (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => (if a = b then 1 else -v) / (1 - v ^ 2)

theorem C_sq_lt {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 := by
  have : v ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg v]
  linarith

theorem C_C_mul_Ci {v : ℝ} (hv : |v| < 1) : C_C v * C_Ci v = 1 := by
  have h := C_sq_lt hv
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [C_C, C_Ci, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem C_det_C (v : ℝ) : (C_C v).det = 1 - v ^ 2 := by
  rw [Matrix.det_fin_two]; simp [C_C]; ring

theorem C_inv_kron {v : ℝ} (hv : |v| < 1) (B Bi : Matrix κ κ ℝ) (hBBi : B * Bi = 1) :
    (Matrix.kroneckerMap (· * ·) (C_C v) B)⁻¹ = Matrix.kroneckerMap (· * ·) (C_Ci v) Bi := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_kronecker_mul, C_C_mul_Ci hv, hBBi]
  exact Matrix.one_kronecker_one

theorem C_det_kron (v : ℝ) (B : Matrix κ κ ℝ) :
    (Matrix.kroneckerMap (· * ·) (C_C v) B).det = (1 - v ^ 2) ^ Fintype.card κ * B.det ^ 2 := by
  rw [Matrix.det_kronecker, C_det_C]; simp

theorem C_card (κ : Type) [Fintype κ] : Fintype.card (Fin 2 × κ) = 2 * Fintype.card κ := by
  simp [Fintype.card_prod]

/-- blocks -/
def C_blk (x : Fin 2 × κ → ℝ) (a : Fin 2) : κ → ℝ := fun b => x (a, b)

theorem C_P_mulVec0 (v : ℝ) (Bi : Matrix κ κ ℝ) (x : Fin 2 × κ → ℝ) (b : κ) :
    (Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x (0, b) =
      (1 / (1 - v ^ 2)) * ((Bi.mulVec (C_blk x 0)) b - v * (Bi.mulVec (C_blk x 1)) b) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, C_Ci, C_blk]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one]
  simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring

theorem C_P_mulVec1 (v : ℝ) (Bi : Matrix κ κ ℝ) (x : Fin 2 × κ → ℝ) (b : κ) :
    (Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x (1, b) =
      (1 / (1 - v ^ 2)) * ((Bi.mulVec (C_blk x 1)) b - v * (Bi.mulVec (C_blk x 0)) b) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, C_Ci, C_blk]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring

theorem C_dot_split (x y : Fin 2 × κ → ℝ) :
    dotProduct x y = dotProduct (C_blk x 0) (C_blk y 0) + dotProduct (C_blk x 1) (C_blk y 1) := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, C_blk]

theorem C_sumsq_split (x : Fin 2 × κ → ℝ) :
    ∑ i, x i ^ 2 = ∑ b, C_blk x 0 b ^ 2 + ∑ b, C_blk x 1 b ^ 2 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, C_blk]

theorem C_quadP (v : ℝ) (Bi : Matrix κ κ ℝ) (x : Fin 2 × κ → ℝ) :
    dotProduct x ((Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x) =
      (1 / (1 - v ^ 2)) * ((dotProduct (C_blk x 0) (Bi.mulVec (C_blk x 0)) +
        dotProduct (C_blk x 1) (Bi.mulVec (C_blk x 1))) -
        v * (dotProduct (C_blk x 0) (Bi.mulVec (C_blk x 1)) +
          dotProduct (C_blk x 1) (Bi.mulVec (C_blk x 0)))) := by
  rw [C_dot_split]
  have h0 : C_blk ((Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x) 0 =
      (1 / (1 - v ^ 2)) • (Bi.mulVec (C_blk x 0) - v • Bi.mulVec (C_blk x 1)) := by
    funext b; simp only [C_blk]; rw [C_P_mulVec0]; simp [C_blk]
  have h1 : C_blk ((Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x) 1 =
      (1 / (1 - v ^ 2)) • (Bi.mulVec (C_blk x 1) - v • Bi.mulVec (C_blk x 0)) := by
    funext b; simp only [C_blk]; rw [C_P_mulVec1]; simp [C_blk]
  rw [h0, h1]
  simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul]
  ring

theorem C_symm_dot (Bi : Matrix κ κ ℝ) (hBis : ∀ i j, Bi i j = Bi j i) (y z : κ → ℝ) :
    dotProduct y (Bi.mulVec z) = dotProduct z (Bi.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hBis]; ring

theorem C_Q1_le (Bi : Matrix κ κ ℝ) (hBis : ∀ i j, Bi i j = Bi j i)
    (hpsd : ∀ z : κ → ℝ, 0 ≤ dotProduct z (Bi.mulVec z)) (y z : κ → ℝ) :
    |dotProduct y (Bi.mulVec z) + dotProduct z (Bi.mulVec y)| ≤
      dotProduct y (Bi.mulVec y) + dotProduct z (Bi.mulVec z) := by
  have h1 := hpsd (y + z)
  have h2 := hpsd (y - z)
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct] at h1 h2
  rw [abs_le]; constructor <;> linarith


theorem C_wvec0 (v : ℝ) (Bi : Matrix κ κ ℝ) (x : Fin 2 × κ → ℝ) :
    (fun b => (Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x (0, b)) =
      (1 / (1 - v ^ 2)) • (Bi.mulVec (C_blk x 0) - v • Bi.mulVec (C_blk x 1)) := by
  funext b; rw [C_P_mulVec0]; simp

theorem C_wvec1 (v : ℝ) (Bi : Matrix κ κ ℝ) (x : Fin 2 × κ → ℝ) :
    (fun b => (Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x (1, b)) =
      (1 / (1 - v ^ 2)) • (Bi.mulVec (C_blk x 1) - v • Bi.mulVec (C_blk x 0)) := by
  funext b; rw [C_P_mulVec1]; simp

theorem C_trace (B Bi : Matrix κ κ ℝ) (hBBi : B * Bi = 1) (hBis : ∀ i j, Bi i j = Bi j i) :
    ∑ b, ∑ c, B b c * Bi b c = (Fintype.card κ : ℝ) := by
  have : ∀ b, ∑ c, B b c * Bi b c = (B * Bi) b b := by
    intro b; rw [Matrix.mul_apply]; refine Finset.sum_congr rfl (fun c _ => ?_); rw [hBis b c]
  simp_rw [this, hBBi]
  simp

theorem C_bil (B : Matrix κ κ ℝ) (w z : κ → ℝ) :
    ∑ b, ∑ c, B b c * (w b * z c) = dotProduct w (B.mulVec z) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
  ring

/-- the heat identity -/
theorem C_heat (B Bi : Matrix κ κ ℝ) (hBBi : B * Bi = 1) (hBis : ∀ i j, Bi i j = Bi j i)
    (v : ℝ) (x : Fin 2 × κ → ℝ) :
    ∑ b, ∑ c, B b c * ((Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x (0, b) *
        (Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x (1, c) -
        (Matrix.kroneckerMap (· * ·) (C_Ci v) Bi) (0, b) (1, c)) =
      (Fintype.card κ : ℝ) * v / (1 - v ^ 2) +
        ((1 + v ^ 2) * dotProduct (C_blk x 0) (Bi.mulVec (C_blk x 1)) -
          v * (dotProduct (C_blk x 0) (Bi.mulVec (C_blk x 0)) +
            dotProduct (C_blk x 1) (Bi.mulVec (C_blk x 1)))) / (1 - v ^ 2) ^ 2 := by
  set P := Matrix.kroneckerMap (· * ·) (C_Ci v) Bi
  set w := fun b => P.mulVec x (0, b) with hw
  set z := fun b => P.mulVec x (1, b) with hz
  have e1 : ∀ b c, B b c * (P.mulVec x (0, b) * P.mulVec x (1, c) - P (0, b) (1, c)) =
      B b c * (w b * z c) + (v / (1 - v ^ 2)) * (B b c * Bi b c) := by
    intro b c
    simp only [hw, hz, P, Matrix.kroneckerMap_apply, C_Ci]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
    ring
  simp_rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum, C_trace B Bi hBBi hBis, C_bil B w z]
  have hw' : w = (1 / (1 - v ^ 2)) • (Bi.mulVec (C_blk x 0) - v • Bi.mulVec (C_blk x 1)) := C_wvec0 v Bi x
  have hz' : z = (1 / (1 - v ^ 2)) • (Bi.mulVec (C_blk x 1) - v • Bi.mulVec (C_blk x 0)) := C_wvec1 v Bi x
  have hBz : B.mulVec z = (1 / (1 - v ^ 2)) • (C_blk x 1 - v • C_blk x 0) := by
    rw [hz', Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hBBi, Matrix.one_mulVec, Matrix.one_mulVec]
  rw [hBz, hw']
  simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul]
  have s1 : dotProduct (Bi.mulVec (C_blk x 0)) (C_blk x 1) =
      dotProduct (C_blk x 0) (Bi.mulVec (C_blk x 1)) := by
    rw [dotProduct_comm, C_symm_dot Bi hBis]
  have s2 : dotProduct (Bi.mulVec (C_blk x 1)) (C_blk x 0) =
      dotProduct (C_blk x 0) (Bi.mulVec (C_blk x 1)) := by
    rw [dotProduct_comm]
  have s3 : dotProduct (Bi.mulVec (C_blk x 0)) (C_blk x 0) =
      dotProduct (C_blk x 0) (Bi.mulVec (C_blk x 0)) := by
    rw [dotProduct_comm]
  have s4 : dotProduct (Bi.mulVec (C_blk x 1)) (C_blk x 1) =
      dotProduct (C_blk x 1) (Bi.mulVec (C_blk x 1)) := by
    rw [dotProduct_comm]
  rw [s1, s2, s3, s4]
  have h1 : (1 - v ^ 2) ≠ 0 ∨ (1 - v ^ 2) = 0 := by tauto
  rcases h1 with h1 | h1
  · field_simp; ring
  · simp [h1]

/-- the scalar exponent -/
noncomputable def C_phi (n : ℕ) (k a b v : ℝ) : ℝ :=
  -(Real.log k + n * Real.log (1 - v ^ 2)) / 2 - ((1 - v ^ 2)⁻¹ * (a - v * b)) / 2

noncomputable def C_dphi (n : ℕ) (a b v : ℝ) : ℝ :=
  n * v / (1 - v ^ 2) + ((1 + v ^ 2) * (b / 2) - v * a) / (1 - v ^ 2) ^ 2

theorem C_phi_deriv (n : ℕ) (k a b : ℝ) {v : ℝ} (hv : |v| < 1) :
    HasDerivAt (C_phi n k a b) (C_dphi n a b v) v := by
  have h1v := C_sq_lt hv
  have hw : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * v)) v := by
    simpa using ((hasDerivAt_pow 2 v).const_sub 1)
  have hlog := hw.log h1v.ne'
  have hinv := hw.inv h1v.ne'
  have hab : HasDerivAt (fun v : ℝ => a - v * b) (-b) v := by
    simpa using ((hasDerivAt_id v).mul_const b).const_sub a
  have hprod := hinv.mul hab
  have htot := ((hlog.const_mul (n : ℝ)).const_add (Real.log k)).neg.div_const 2 |>.sub (hprod.div_const 2)
  unfold C_phi
  refine htot.congr_deriv ?_
  unfold C_dphi
  simp only [Pi.inv_apply]
  field_simp
  ring


def C_Q0 (Bi : Matrix κ κ ℝ) (x : Fin 2 × κ → ℝ) : ℝ :=
  dotProduct (C_blk x 0) (Bi.mulVec (C_blk x 0)) + dotProduct (C_blk x 1) (Bi.mulVec (C_blk x 1))

def C_Q1 (Bi : Matrix κ κ ℝ) (x : Fin 2 × κ → ℝ) : ℝ :=
  dotProduct (C_blk x 0) (Bi.mulVec (C_blk x 1)) + dotProduct (C_blk x 1) (Bi.mulVec (C_blk x 0))

theorem C_Q0_cont (Bi : Matrix κ κ ℝ) : Continuous (C_Q0 Bi) := by
  unfold C_Q0 C_blk; simp only [dotProduct, Matrix.mulVec]; fun_prop

theorem C_Q1_cont (Bi : Matrix κ κ ℝ) : Continuous (C_Q1 Bi) := by
  unfold C_Q1 C_blk; simp only [dotProduct, Matrix.mulVec]; fun_prop

theorem C_lower {v Q0 Q1 : ℝ} (hv : |v| < 1) (hQ0 : 0 ≤ Q0) (hQ1 : |Q1| ≤ Q0) :
    Q0 / 2 ≤ (1 - v ^ 2)⁻¹ * (Q0 - v * Q1) := by
  have h1 := C_sq_lt hv
  rw [← div_eq_inv_mul, le_div_iff₀ h1]
  have h2 : v * Q1 ≤ |v| * Q0 := by
    calc v * Q1 ≤ |v * Q1| := le_abs_self _
      _ = |v| * |Q1| := abs_mul _ _
      _ ≤ |v| * Q0 := mul_le_mul_of_nonneg_left hQ1 (abs_nonneg _)
  have h3 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  nlinarith [sq_nonneg (|v| - 1), abs_nonneg v]

theorem C_Q_facts (Bi : Matrix κ κ ℝ) (hBis : ∀ i j, Bi i j = Bi j i) {mB : ℝ} (hmB : 0 < mB)
    (hBpos : ∀ z : κ → ℝ, mB * ∑ i, z i ^ 2 ≤ dotProduct z (Bi.mulVec z)) (x : Fin 2 × κ → ℝ) :
    mB * ∑ i, x i ^ 2 ≤ C_Q0 Bi x ∧ |C_Q1 Bi x| ≤ C_Q0 Bi x := by
  have hpsd : ∀ z : κ → ℝ, 0 ≤ dotProduct z (Bi.mulVec z) := fun z =>
    le_trans (by positivity) (hBpos z)
  refine ⟨?_, C_Q1_le Bi hBis hpsd _ _⟩
  rw [C_sumsq_split]
  have := hBpos (C_blk x 0); have := hBpos (C_blk x 1)
  unfold C_Q0; nlinarith

theorem C_P_pos (Bi : Matrix κ κ ℝ) (hBis : ∀ i j, Bi i j = Bi j i) {mB : ℝ} (hmB : 0 < mB)
    (hBpos : ∀ z : κ → ℝ, mB * ∑ i, z i ^ 2 ≤ dotProduct z (Bi.mulVec z)) {v : ℝ} (hv : |v| < 1)
    (x : Fin 2 × κ → ℝ) :
    mB / 2 * ∑ i, x i ^ 2 ≤ dotProduct x ((Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x) := by
  obtain ⟨h1, h2⟩ := C_Q_facts Bi hBis hmB hBpos x
  rw [C_quadP, one_div]
  have h3 := C_lower hv (le_trans (by positivity) h1) h2
  unfold C_Q0 C_Q1 at *
  linarith

theorem C_P_symm (v : ℝ) (Bi : Matrix κ κ ℝ) (hBis : ∀ i j, Bi i j = Bi j i) (i j : Fin 2 × κ) :
    (Matrix.kroneckerMap (· * ·) (C_Ci v) Bi) i j = (Matrix.kroneckerMap (· * ·) (C_Ci v) Bi) j i := by
  simp only [Matrix.kroneckerMap_apply, C_Ci]
  rw [hBis i.2 j.2]
  by_cases h : i.1 = j.1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem C_one_div_sqrt {y : ℝ} (hy : 0 < y) : 1 / Real.sqrt y = Real.exp (-(Real.log y) / 2) := by
  have : Real.sqrt y = Real.exp (Real.log y / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]; ring_nf
  rw [this, one_div, ← Real.exp_neg]; ring_nf

/-- normalising constant -/
noncomputable def C_K (κ : Type) [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℝ) (v : ℝ) : ℝ :=
  1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card (Fin 2 × κ) *
    (Matrix.kroneckerMap (· * ·) (C_C v) B).det)

theorem C_orth_eq (B Bi : Matrix κ κ ℝ) (hBBi : B * Bi = 1) {v : ℝ} (hv : |v| < 1) :
    orthantOfCovariance (Matrix.kroneckerMap (· * ·) (C_C v) B) =
      ∫ x in C_orth (Fin 2 × κ), C_K κ B v *
        Real.exp (-(dotProduct x ((Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x)) / 2) := by
  unfold orthantOfCovariance
  have hi : (Matrix.kroneckerMap (· * ·) (C_C v) B)⁻¹ = Matrix.kroneckerMap (· * ·) (C_Ci v) Bi :=
    C_inv_kron hv B Bi hBBi
  rw [hi]
  refine setIntegral_congr_fun (C_orth_meas _) (fun x _ => ?_)
  unfold C_K; ring

theorem C_K_exp (B Bi : Matrix κ κ ℝ) (hBBi : B * Bi = 1) {v : ℝ} (hv : |v| < 1)
    (x : Fin 2 × κ → ℝ) :
    C_K κ B v * Real.exp (-(dotProduct x ((Matrix.kroneckerMap (· * ·) (C_Ci v) Bi).mulVec x)) / 2) =
      Real.exp (C_phi (Fintype.card κ) ((2 * Real.pi) ^ (2 * Fintype.card κ) * B.det ^ 2)
        (C_Q0 Bi x) (C_Q1 Bi x) v) := by
  have hd : B.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hBBi
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have h1 := C_sq_lt hv
  have hk : 0 < (2 * Real.pi) ^ (2 * Fintype.card κ) * B.det ^ 2 := by
    have := Real.pi_pos; positivity
  unfold C_K
  rw [C_det_kron, C_card, C_quadP]
  have e1 : (2 * Real.pi) ^ (2 * Fintype.card κ) * ((1 - v ^ 2) ^ Fintype.card κ * B.det ^ 2) =
      ((2 * Real.pi) ^ (2 * Fintype.card κ) * B.det ^ 2) * (1 - v ^ 2) ^ Fintype.card κ := by ring
  rw [e1, C_one_div_sqrt (by positivity), ← Real.exp_add, Real.log_mul hk.ne' (by positivity),
    Real.log_pow]
  unfold C_phi C_Q0 C_Q1
  congr 1
  rw [one_div]
  ring


theorem C_phi_le (n : ℕ) {k ρ v Q0 Q1 : ℝ} (hρ : ρ < 1) (hv : |v| ≤ ρ) (hQ0 : 0 ≤ Q0)
    (hQ1 : |Q1| ≤ Q0) :
    C_phi n k Q0 Q1 v ≤ -(Real.log k + n * Real.log (1 - ρ ^ 2)) / 2 - Q0 / 4 := by
  have hv1 : |v| < 1 := lt_of_le_of_lt hv hρ
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg v) hv
  have hr : 0 < 1 - ρ ^ 2 := C_sq_lt (by rw [abs_of_nonneg hρ0]; exact hρ)
  have hvv : v ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hlog : Real.log (1 - ρ ^ 2) ≤ Real.log (1 - v ^ 2) :=
    Real.log_le_log hr (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 := C_lower hv1 hQ0 hQ1
  unfold C_phi
  nlinarith [mul_le_mul_of_nonneg_left hlog hn]

theorem C_dphi_le (n : ℕ) {ρ v Q0 Q1 : ℝ} (hρ : ρ < 1) (hv : |v| ≤ ρ) (hQ0 : 0 ≤ Q0)
    (hQ1 : |Q1| ≤ Q0) :
    |C_dphi n Q0 Q1 v| ≤ (n + 2) / (1 - ρ ^ 2) ^ 2 * (1 + Q0) := by
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg v) hv
  have hr : 0 < 1 - ρ ^ 2 := C_sq_lt (by rw [abs_of_nonneg hρ0]; exact hρ)
  have hvv : v ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hv1 : |v| ≤ 1 := by linarith
  set r := 1 - ρ ^ 2
  set w := 1 - v ^ 2
  have hrw : r ≤ w := by simp only [r, w]; linarith
  have hw : 0 < w := lt_of_lt_of_le hr hrw
  have hr1 : r ≤ 1 := by simp only [r]; nlinarith
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold C_dphi
  have t1 : |(n : ℝ) * v / w| ≤ n / r ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos hw]
    rw [div_le_div_iff₀ hw (by positivity)]
    have : (n : ℝ) * |v| * r ^ 2 ≤ n * 1 * r := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hv1 hn) hr2 (by positivity) (by positivity)
    nlinarith
  have t2 : |(1 + v ^ 2) * (Q1 / 2) - v * Q0| ≤ 2 * Q0 := by
    have a1 : |(1 + v ^ 2) * (Q1 / 2)| ≤ Q0 := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 + v ^ 2), abs_div, abs_two]
      have : v ^ 2 ≤ 1 := by nlinarith
      nlinarith [abs_nonneg Q1]
    have a2 : |v * Q0| ≤ Q0 := by
      rw [abs_mul, abs_of_nonneg hQ0]; nlinarith
    calc _ ≤ |(1 + v ^ 2) * (Q1 / 2)| + |v * Q0| := abs_sub _ _
      _ ≤ _ := by linarith
  have t3 : |((1 + v ^ 2) * (Q1 / 2) - v * Q0) / w ^ 2| ≤ 2 * Q0 / r ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < w ^ 2)]
    calc _ ≤ 2 * Q0 / w ^ 2 := div_le_div_of_nonneg_right t2 (by positivity)
      _ ≤ 2 * Q0 / r ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hr.le hrw 2)
  calc _ ≤ |(n : ℝ) * v / w| + |((1 + v ^ 2) * (Q1 / 2) - v * Q0) / w ^ 2| := abs_add_le _ _
    _ ≤ n / r ^ 2 + 2 * Q0 / r ^ 2 := add_le_add t1 t3
    _ ≤ _ := by
      rw [← add_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith

theorem C_F'_bound (n : ℕ) {k ρ v Q0 Q1 : ℝ} (hρ : ρ < 1) (hv : |v| ≤ ρ) (hQ0 : 0 ≤ Q0)
    (hQ1 : |Q1| ≤ Q0) :
    |Real.exp (C_phi n k Q0 Q1 v) * C_dphi n Q0 Q1 v| ≤
      (Real.exp (-(Real.log k + n * Real.log (1 - ρ ^ 2)) / 2) * ((n + 2) / (1 - ρ ^ 2) ^ 2) * 9) *
        Real.exp (-Q0 / 8) := by
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg v) hv
  have hr : 0 < 1 - ρ ^ 2 := C_sq_lt (by rw [abs_of_nonneg hρ0]; exact hρ)
  set c := Real.exp (-(Real.log k + n * Real.log (1 - ρ ^ 2)) / 2)
  have h1 : Real.exp (C_phi n k Q0 Q1 v) ≤ c * Real.exp (-Q0 / 4) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := C_phi_le n (k := k) hρ hv hQ0 hQ1; linarith
  have h2 := C_dphi_le n hρ hv hQ0 hQ1
  have h3 : 1 + Q0 ≤ 9 * Real.exp (Q0 / 8) := by
    have := C_one_add_le_exp (k := 1 / 8) (by norm_num) hQ0
    norm_num at this
    have e : Q0 / 8 = 8⁻¹ * Q0 := by ring
    rw [e]; linarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ (c * Real.exp (-Q0 / 4)) * ((n + 2) / (1 - ρ ^ 2) ^ 2 * (1 + Q0)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ ≤ (c * Real.exp (-Q0 / 4)) * ((n + 2) / (1 - ρ ^ 2) ^ 2 * (9 * Real.exp (Q0 / 8))) := by
        gcongr
    _ = _ := by
        have : Real.exp (-Q0 / 4) * Real.exp (Q0 / 8) = Real.exp (-Q0 / 8) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = c * ((n + 2) / (1 - ρ ^ 2) ^ 2) * 9 * (Real.exp (-Q0 / 4) * Real.exp (Q0 / 8)) := by
              ring
          _ = _ := by rw [this]


/-- the face integrand -/
noncomputable def C_Dint (κ : Type) [Fintype κ] [DecidableEq κ] (B Bi : Matrix κ κ ℝ) (u : ℝ)
    (b c : κ) : ℝ :=
  ∫ x in C_orth (Fin 2 × κ), C_K κ B u *
    Real.exp (-(dotProduct x ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x)) / 2) *
      ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (0, b) *
        (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (1, c) -
        (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi) (0, b) (1, c))

theorem C_plackett (B Bi : Matrix κ κ ℝ) (hBBi : B * Bi = 1) (hBis : ∀ i j, Bi i j = Bi j i)
    {mB : ℝ} (hmB : 0 < mB) (hBpos : ∀ z : κ → ℝ, mB * ∑ i, z i ^ 2 ≤ dotProduct z (Bi.mulVec z))
    {u : ℝ} (hu : |u| < 1) :
    HasDerivAt (fun v => orthantOfCovariance (Matrix.kroneckerMap (· * ·) (C_C v) B))
      (∑ b, ∑ c, B b c * C_Dint κ B Bi u b c) u := by
  set n := Fintype.card κ
  set k := (2 * Real.pi) ^ (2 * n) * B.det ^ 2
  set ρ := (1 + |u|) / 2 with hρdef
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  set ε := (1 - |u|) / 2 with hεdef
  have hε : 0 < ε := by simp only [ε]; linarith
  have hball : ∀ v ∈ Metric.ball u ε, |v| ≤ ρ := by
    intro v hv
    rw [Metric.mem_ball, Real.dist_eq] at hv
    have := abs_sub_abs_le_abs_sub v u
    simp only [ρ]; simp only [ε] at hv; linarith
  set F : ℝ → (Fin 2 × κ → ℝ) → ℝ := fun v x => Real.exp (C_phi n k (C_Q0 Bi x) (C_Q1 Bi x) v)
  set F' : ℝ → (Fin 2 × κ → ℝ) → ℝ := fun v x =>
    Real.exp (C_phi n k (C_Q0 Bi x) (C_Q1 Bi x) v) * C_dphi n (C_Q0 Bi x) (C_Q1 Bi x) v
  set Cρ := Real.exp (-(Real.log k + n * Real.log (1 - ρ ^ 2)) / 2) * ((n + 2) / (1 - ρ ^ 2) ^ 2) * 9
  set μ := volume.restrict (C_orth (Fin 2 × κ))
  have hQ := C_Q_facts Bi hBis hmB hBpos
  have hQ0c := C_Q0_cont Bi
  have hQ1c := C_Q1_cont Bi
  have hFc : ∀ v, Continuous (F v) := by
    intro v; simp only [F, C_phi]; fun_prop
  have hF'c : Continuous (F' u) := by
    simp only [F', C_phi, C_dphi]; fun_prop
  have hgauss : Integrable (fun x : Fin 2 × κ → ℝ => Real.exp (-(mB / 8) * ∑ i, x i ^ 2)) :=
    C_integrable_gauss (by positivity)
  have hbound : ∀ x, ∀ v ∈ Metric.ball u ε, ‖F' v x‖ ≤ Cρ * Real.exp (-(mB / 8) * ∑ i, x i ^ 2) := by
    intro x v hv
    obtain ⟨h1, h2⟩ := hQ x
    have hQ0 : 0 ≤ C_Q0 Bi x := le_trans (by positivity) h1
    rw [Real.norm_eq_abs]
    refine le_trans (C_F'_bound n hρ1 (hball v hv) hQ0 h2) ?_
    have hc : 0 ≤ Cρ := by
      have : 0 < 1 - ρ ^ 2 := C_sq_lt (by rw [abs_of_nonneg (by positivity)]; exact hρ1)
      positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
    nlinarith
  have hFint : Integrable (F u) μ := by
    refine Integrable.integrableOn (Integrable.mono' (hgauss.const_mul
      (Real.exp (-(Real.log k + n * Real.log (1 - (|u|) ^ 2)) / 2))) (hFc u).aestronglyMeasurable ?_)
    refine Filter.Eventually.of_forall (fun x => ?_)
    obtain ⟨h1, h2⟩ := hQ x
    have hQ0 : 0 ≤ C_Q0 Bi x := le_trans (by positivity) h1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := C_phi_le n (k := k) hu (le_refl _) hQ0 h2
    nlinarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := u) (bound := fun x => Cρ * Real.exp (-(mB / 8) * ∑ i, x i ^ 2))
    (Metric.ball_mem_nhds u hε)
    (Filter.Eventually.of_forall (fun v => (hFc v).aestronglyMeasurable)) hFint
    hF'c.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x v hv => hbound x v hv))
    (hgauss.const_mul Cρ).integrableOn
    (Filter.Eventually.of_forall (fun x v hv =>
      (C_phi_deriv n k (C_Q0 Bi x) (C_Q1 Bi x) (lt_of_le_of_lt (hball v hv) hρ1)).exp))
  have heq : (fun v => orthantOfCovariance (Matrix.kroneckerMap (· * ·) (C_C v) B)) =ᶠ[nhds u]
      (fun v => ∫ x, F v x ∂μ) := by
    have hmem : Ioo (-1 : ℝ) 1 ∈ nhds u := Ioo_mem_nhds (by linarith [neg_abs_le u]) (by linarith [le_abs_self u])
    filter_upwards [hmem] with v hv
    have hv' : |v| < 1 := abs_lt.mpr hv
    rw [C_orth_eq B Bi hBBi hv']
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact C_K_exp B Bi hBBi hv' x
  have hderiv := key.2.congr_of_eventuallyEq heq
  refine hderiv.congr_deriv ?_
  symm
  -- identify the derivative
  have hpt : ∀ x, F' u x = ∑ b, ∑ c, B b c * (C_K κ B u *
      Real.exp (-(dotProduct x ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x)) / 2) *
      ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (0, b) *
        (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (1, c) -
        (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi) (0, b) (1, c))) := by
    intro x
    simp only [F']
    rw [← C_K_exp B Bi hBBi hu x]
    have e1 : ∀ b c, B b c * (C_K κ B u *
        Real.exp (-(dotProduct x ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x)) / 2) *
        ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (0, b) *
          (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (1, c) -
          (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi) (0, b) (1, c))) =
        (C_K κ B u *
        Real.exp (-(dotProduct x ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x)) / 2)) *
        (B b c * ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (0, b) *
          (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (1, c) -
          (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi) (0, b) (1, c))) := by
      intro b c; ring
    simp_rw [e1, ← Finset.mul_sum]
    rw [C_heat B Bi hBBi hBis u x]
    congr 1
    unfold C_dphi C_Q0 C_Q1
    rw [C_symm_dot Bi hBis (C_blk x 1) (C_blk x 0)]
    ring
  have hint : ∀ b c, Integrable (fun x => B b c * (C_K κ B u *
      Real.exp (-(dotProduct x ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x)) / 2) *
      ((Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (0, b) *
        (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi).mulVec x (1, c) -
        (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi) (0, b) (1, c)))) μ := by
    intro b c
    refine Integrable.integrableOn (Integrable.const_mul ?_ _)
    exact C_D_integrable _ (by positivity : 0 < mB / 2) (C_P_pos Bi hBis hmB hBpos hu) _ _ _
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun b _ => integrable_finset_sum _ (fun c _ => hint b c))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_finset_sum _ (fun c _ => hint b c)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [integral_const_mul]
  rfl

end plackett

section apps

theorem C_ode {f g f' : ℝ → ℝ} (hf : ∀ v ∈ Ioo (-1:ℝ) 1, HasDerivAt f (f' v) v)
    (hg : ∀ v ∈ Ioo (-1:ℝ) 1, HasDerivAt g (f' v) v) (h0 : f 0 = g 0) :
    ∀ v ∈ Ioo (-1:ℝ) 1, f v = g v := by
  intro v hv
  have h := IsOpen.eqOn_of_deriv_eq (𝕜 := ℝ) (s := Ioo (-1:ℝ) 1) (f := f) (g := g) isOpen_Ioo
    isPreconnected_Ioo (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hg w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => by rw [(hf w hw).deriv, (hg w hw).deriv]) (by norm_num : (0:ℝ) ∈ Ioo (-1:ℝ) 1) h0
  exact h hv

theorem C_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  rw [show x ^ n = (Real.sqrt x ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]]
  exact Real.sqrt_sq (by positivity)

/-- diagonal orthant -/
theorem C_orth_diag {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 < c) :
    orthantOfCovariance (Matrix.diagonal (fun _ : ι => c)) = (1 / 2) ^ Fintype.card ι := by
  unfold orthantOfCovariance
  have hinv : (Matrix.diagonal (fun _ : ι => c))⁻¹ = Matrix.diagonal (fun _ : ι => c⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [hc.ne']
  rw [hinv, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have hpt : ∀ x : ι → ℝ, Real.exp (-dotProduct x ((Matrix.diagonal (fun _ : ι => c⁻¹)).mulVec x) / 2) /
      Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * c ^ Fintype.card ι) =
      ∏ i, (fun (_ : ι) (y : ℝ) => Real.exp (-(c⁻¹ / 2) * y ^ 2) / Real.sqrt (2 * Real.pi * c)) i (x i) := by
    intro x
    rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ, ← mul_pow,
      C_sqrt_pow (by positivity)]
    congr 2
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hset : {x : ι → ℝ | ∀ i, 0 ≤ x i} = Set.pi univ (fun _ => Ici (0:ℝ)) := by
    ext x; simp [Pi.le_def]
  rw [hset, setIntegral_congr_fun (MeasurableSet.univ_pi (fun _ => measurableSet_Ici)) (fun x _ => hpt x)]
  rw [show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.restrict_pi_pi]
  refine (integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := ι) (E := fun _ => ℝ)
    (fun (_ : ι) (y : ℝ) => Real.exp (-(c⁻¹ / 2) * y ^ 2) / Real.sqrt (2 * Real.pi * c))
    (μ := fun _ => (volume : Measure ℝ).restrict (Ici 0))).trans ?_
  rw [Finset.prod_congr rfl (g := fun _ => (1 / 2 : ℝ))]
  · simp
  intro i _
  rw [integral_div, integral_Ici_eq_integral_Ioi, integral_gaussian_Ioi]
  have h2 : Real.pi / (c⁻¹ / 2) = 2 * Real.pi * c := by field_simp
  rw [h2]
  have : 0 < Real.sqrt (2 * Real.pi * c) := Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
  field_simp

def C_Bm {κ : Type} [DecidableEq κ] (α β : ℝ) : Matrix κ κ ℝ := fun i j => if i = j then α else β

theorem C_Bm_symm {κ : Type} [DecidableEq κ] (α β : ℝ) (i j : κ) :
    (C_Bm α β : Matrix κ κ ℝ) i j = C_Bm α β j i := by
  unfold C_Bm
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem C_Bm_perm {κ : Type} [DecidableEq κ] (α β : ℝ) (σ : Equiv.Perm κ) (i j : κ) :
    (C_Bm α β : Matrix κ κ ℝ) (σ i) (σ j) = C_Bm α β i j := by
  unfold C_Bm
  simp [σ.injective.eq_iff]

theorem C_Bm_diag_quad {κ : Type} [Fintype κ] [DecidableEq κ] (α : ℝ) (z : κ → ℝ) :
    dotProduct z ((C_Bm α 0 : Matrix κ κ ℝ).mulVec z) = α * ∑ i, z i ^ 2 := by
  simp [dotProduct, Matrix.mulVec, C_Bm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem C_kron_diag0 {κ : Type} [Fintype κ] [DecidableEq κ] (c : ℝ) :
    Matrix.kroneckerMap (· * ·) (C_C 0) (C_Bm c 0 : Matrix κ κ ℝ) =
      Matrix.diagonal (fun _ : Fin 2 × κ => c) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.kroneckerMap_apply, C_C, C_Bm, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]


theorem C_face_orth {R : Type} [Fintype R] [DecidableEq R] (A' M : Matrix R R ℝ) (hA : A'⁻¹ = M)
    (hdet : 0 < A'.det) (K : ℝ) :
    ∫ y in C_orth R, K * Real.exp (-(dotProduct y (M.mulVec y)) / 2) =
      K * Real.sqrt ((2 * Real.pi) ^ Fintype.card R * A'.det) * orthantOfCovariance A' := by
  unfold orthantOfCovariance
  rw [hA]
  by_cases h : Real.sqrt ((2 * Real.pi) ^ Fintype.card R * A'.det) = 0
  · exact absurd h (Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)).ne'
  · rw [integral_const_mul]
    have e : ∀ y : R → ℝ, Real.exp (-dotProduct y (M.mulVec y) / 2) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card R * A'.det) =
        (Real.sqrt ((2 * Real.pi) ^ Fintype.card R * A'.det))⁻¹ *
          Real.exp (-dotProduct y (M.mulVec y) / 2) := by
      intro y; rw [div_eq_inv_mul]
    rw [show {x : R → ℝ | ∀ i, 0 ≤ x i} = C_orth R from rfl]
    simp_rw [e]
    rw [integral_const_mul]
    field_simp


theorem C_Dint_face {κ R : Type} [Fintype κ] [DecidableEq κ] [Fintype R] [DecidableEq R]
    (B Bi : Matrix κ κ ℝ) (hBis : ∀ i j, Bi i j = Bi j i)
    {mB : ℝ} (hmB : 0 < mB) (hBpos : ∀ z : κ → ℝ, mB * ∑ i, z i ^ 2 ≤ dotProduct z (Bi.mulVec z))
    {u : ℝ} (hu : |u| < 1) (e : R ⊕ Fin 2 ≃ Fin 2 × κ) (σ : Equiv.Perm κ)
    (hσ : ∀ i j, Bi (σ i) (σ j) = Bi i j) {b c : κ} (he0 : e (Sum.inr 0) = (0, b))
    (he1 : e (Sum.inr 1) = (1, c)) :
    C_Dint κ B Bi u (σ b) (σ c) = ∫ y in C_orth R, C_K κ B u *
      Real.exp (-(dotProduct y ((C_PR e (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi)).mulVec y)) / 2) := by
  set e' := e.trans (Equiv.prodCongr (Equiv.refl (Fin 2)) σ)
  have h0 : ((0 : Fin 2), σ b) = e' (Sum.inr 0) := by simp [e', he0]
  have h1 : ((1 : Fin 2), σ c) = e' (Sum.inr 1) := by simp [e', he1]
  have hPR : C_PR e' (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi) =
      C_PR e (Matrix.kroneckerMap (· * ·) (C_Ci u) Bi) := by
    funext i j
    simp [C_PR, e', Matrix.kroneckerMap_apply, hσ]
  unfold C_Dint
  rw [h0, h1, C_face e' _ (C_P_symm u Bi hBis) (by positivity : 0 < mB / 2)
    (C_P_pos Bi hBis hmB hBpos hu), hPR]


theorem C_Bm_diag {κ : Type} [DecidableEq κ] (α : ℝ) :
    (C_Bm α 0 : Matrix κ κ ℝ) = Matrix.diagonal (fun _ => α) := by
  ext i j; simp [C_Bm, Matrix.diagonal_apply]

theorem C_Bm_diag_mul {κ : Type} [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : c ≠ 0) :
    (C_Bm c 0 : Matrix κ κ ℝ) * C_Bm c⁻¹ 0 = 1 := by
  rw [C_Bm_diag, C_Bm_diag, Matrix.diagonal_mul_diagonal]
  simp [hc]

def C_e2 : Empty ⊕ Fin 2 ≃ Fin 2 × Fin 1 where
  toFun := fun x => match x with
    | Sum.inl z => z.elim
    | Sum.inr k => (k, 0)
  invFun := fun p => Sum.inr p.1
  left_inv := by
    intro x; rcases x with z | k
    · exact z.elim
    · rfl
  right_inv := by
    rintro ⟨a, b⟩; fin_cases b; rfl

theorem C_int_empty (g : (Empty → ℝ) → ℝ) : ∫ y in C_orth Empty, g y = g isEmptyElim := by
  rw [show C_orth Empty = univ by ext y; simp [C_orth], Measure.restrict_univ,
    show (volume : Measure (Empty → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.pi_of_empty, integral_dirac]

theorem C_twoOrthant_deriv {v : ℝ} (hv : v ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt twoOrthant (1 / Real.sqrt (1 - v ^ 2) / (2 * Real.pi)) v := by
  have h1 : -v ≠ -1 := by intro h; linarith [hv.2]
  have h2 : -v ≠ 1 := by intro h; linarith [hv.1]
  have h := ((Real.hasDerivAt_arccos h1 h2).comp v (hasDerivAt_neg v)).div_const (2 * Real.pi)
  unfold twoOrthant
  refine h.congr_deriv ?_
  simp

/-- the bivariate orthant probability -/
theorem C_orth2 {c : ℝ} (hc : 0 < c) {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    orthantOfCovariance (Matrix.kroneckerMap (· * ·) (C_C w) (C_Bm c 0 : Matrix (Fin 1) (Fin 1) ℝ)) =
      twoOrthant w := by
  refine C_ode (f := fun v => orthantOfCovariance (Matrix.kroneckerMap (· * ·) (C_C v)
    (C_Bm c 0 : Matrix (Fin 1) (Fin 1) ℝ)))
    (f' := fun v => 1 / Real.sqrt (1 - v ^ 2) / (2 * Real.pi)) (fun v hv => ?_)
    (fun v hv => C_twoOrthant_deriv hv) ?_ w hw
  · have hv' : |v| < 1 := abs_lt.mpr hv
    have hP := C_plackett (C_Bm c 0 : Matrix (Fin 1) (Fin 1) ℝ) (C_Bm c⁻¹ 0) (C_Bm_diag_mul hc.ne')
      (C_Bm_symm _ _) (mB := c⁻¹) (by positivity)
      (fun z => le_of_eq (C_Bm_diag_quad _ z).symm) hv'
    refine hP.congr_deriv ?_
    simp only [Fin.sum_univ_one]
    have hF := C_Dint_face (C_Bm c 0 : Matrix (Fin 1) (Fin 1) ℝ) (C_Bm c⁻¹ 0) (C_Bm_symm _ _)
      (mB := c⁻¹) (by positivity) (fun z => le_of_eq (C_Bm_diag_quad _ z).symm) hv' C_e2
      (Equiv.refl _) (fun i j => rfl) (b := 0) (c := 0) rfl rfl
    simp only [Equiv.refl_apply] at hF
    rw [hF, C_int_empty]
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_div, Real.exp_zero,
      mul_one]
    unfold C_K
    rw [C_det_kron, C_Bm_diag, Matrix.det_diagonal]
    simp only [Fintype.card_prod, Fintype.card_fin, Finset.univ_unique, Finset.prod_singleton]
    have h1 := C_sq_lt hv'
    have e1 : (2 * Real.pi) ^ (2 * 1) * ((1 - v ^ 2) ^ 1 * c ^ 2) = (2 * Real.pi * c) ^ 2 * (1 - v ^ 2) := by
      ring
    rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by have := Real.pi_pos; positivity)]
    have : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h1
    have hpi := Real.pi_pos
    rw [Matrix.diagonal_apply_eq]
    field_simp
  · rw [C_kron_diag0, C_orth_diag hc]
    unfold twoOrthant
    have hpi := Real.pi_pos
    simp
    field_simp


theorem C_orth_reindex {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (σ : ι' ≃ ι) (A : Matrix ι ι ℝ) :
    orthantOfCovariance (A.submatrix σ σ) = orthantOfCovariance A := by
  unfold orthantOfCovariance
  rw [Matrix.inv_submatrix_equiv, Matrix.det_submatrix_equiv_self, Fintype.card_congr σ]
  set c := Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * A.det)
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ
  have hΦ : MeasurePreserving Φ volume volume := volume_measurePreserving_piCongrLeft _ σ
  have hΦx : ∀ (x : ι' → ℝ) (j : ι), Φ x j = x (σ.symm j) := by
    intro x j
    obtain ⟨i, rfl⟩ := σ.surjective j
    simp only [Φ, MeasurableEquiv.coe_piCongrLeft]
    rw [Equiv.piCongrLeft_apply_apply]; simp
  have hO : MeasurableSet {x : ι → ℝ | ∀ i, 0 ≤ x i} := C_orth_meas ι
  have hO' : MeasurableSet {x : ι' → ℝ | ∀ i, 0 ≤ x i} := C_orth_meas ι'
  rw [← integral_indicator hO, ← integral_indicator hO', ← hΦ.integral_comp']
  congr 1; funext x
  have hmem : (Φ x ∈ {x : ι → ℝ | ∀ i, 0 ≤ x i}) ↔ x ∈ {x : ι' → ℝ | ∀ i, 0 ≤ x i} := by
    simp only [mem_setOf_eq, hΦx]
    constructor
    · intro h i; have := h (σ i); simpa using this
    · intro h j; exact h _
  have hq : dotProduct (Φ x) (A⁻¹.mulVec (Φ x)) = dotProduct x ((A⁻¹.submatrix σ σ).mulVec x) := by
    simp only [dotProduct, Matrix.mulVec, hΦx, Matrix.submatrix_apply]
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← σ.sum_comp]
    simp
  by_cases hx : x ∈ {x : ι' → ℝ | ∀ i, 0 ≤ x i}
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx), hq]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hmem.mp h))]

theorem C_inv_sqrt {x : ℝ} (hx : 0 < x) : 1 / Real.sqrt x = Real.sqrt x / x := by
  have h := Real.sqrt_pos.mpr hx
  rw [div_eq_div_iff h.ne' hx.ne', one_mul, ← sq, Real.sq_sqrt hx.le]

theorem C_sqrt_ident {X Y R : ℝ} (hX : 0 ≤ X) (hY : 0 < Y) (hR : 0 ≤ R) (h : X / Y = R ^ 2) :
    1 / Real.sqrt Y * Real.sqrt X = R := by
  have hX' : X = R ^ 2 * Y := by rw [← h]; field_simp
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  rw [hX', Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]
  field_simp

theorem C_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

/-- a two-dimensional face, written through its precision matrix -/
theorem C_face2 {w d : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) (hd : 0 < d) (K : ℝ) :
    ∫ y in C_orth (Fin 2 × Fin 1), K * Real.exp (-(dotProduct y
      ((Matrix.kroneckerMap (· * ·) (C_Ci w) (C_Bm d 0 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec y)) / 2) =
      K * (2 * Real.pi * Real.sqrt (1 - w ^ 2) / d) * twoOrthant w := by
  have hw' : |w| < 1 := abs_lt.mpr hw
  have h1 := C_sq_lt hw'
  have hinv : (Matrix.kroneckerMap (· * ·) (C_C w) (C_Bm d⁻¹ 0 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      Matrix.kroneckerMap (· * ·) (C_Ci w) (C_Bm d 0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have := C_inv_kron hw' (C_Bm d⁻¹ 0 : Matrix (Fin 1) (Fin 1) ℝ) (C_Bm d⁻¹⁻¹ 0)
      (C_Bm_diag_mul (inv_ne_zero hd.ne'))
    rwa [inv_inv] at this
  have hdet : (Matrix.kroneckerMap (· * ·) (C_C w) (C_Bm d⁻¹ 0 : Matrix (Fin 1) (Fin 1) ℝ)).det =
      (1 - w ^ 2) * (d⁻¹) ^ 2 := by
    rw [C_det_kron, C_Bm_diag, Matrix.det_diagonal]; simp
  rw [C_face_orth _ _ hinv (by rw [hdet]; positivity), C_orth2 (by positivity) hw, hdet]
  congr 2
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hpi := Real.pi_pos
  apply C_sq_eq (Real.sqrt_nonneg _) (by positivity)
  rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow, Real.sq_sqrt h1.le]
  field_simp


def C_e40 : (Fin 2 × Fin 1) ⊕ Fin 2 ≃ Fin 2 × Fin 2 where
  toFun := fun x => match x with
    | Sum.inl p => (p.1, 1)
    | Sum.inr k => (k, 0)
  invFun := fun p => if p.2 = 1 then Sum.inl (p.1, 0) else Sum.inr p.1
  left_inv := by decide
  right_inv := by decide

def C_e41 : (Fin 2 × Fin 1) ⊕ Fin 2 ≃ Fin 2 × Fin 2 where
  toFun := fun x => match x with
    | Sum.inl p => (p.1, if p.1 = 0 then 1 else 0)
    | Sum.inr k => (k, k)
  invFun := fun p => if p.1 = p.2 then Sum.inr p.1 else Sum.inl (p.1, 0)
  left_inv := by decide
  right_inv := by decide

theorem C_PR_e40 (w α β : ℝ) :
    C_PR C_e40 (Matrix.kroneckerMap (· * ·) (C_Ci w) (C_Bm α β : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.kroneckerMap (· * ·) (C_Ci w) (C_Bm α 0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  funext ⟨a, i⟩ ⟨a', i'⟩
  fin_cases i; fin_cases i'
  simp [C_PR, C_e40, Matrix.kroneckerMap_apply, C_Bm]

theorem C_K_eq (κ : Type) [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℝ) (v : ℝ) :
    C_K κ B v = 1 / Real.sqrt ((2 * Real.pi) ^ (2 * Fintype.card κ) *
      ((1 - v ^ 2) ^ Fintype.card κ * B.det ^ 2)) := by
  unfold C_K; rw [C_det_kron, C_card]

theorem C_det_Bm_diag2 (c : ℝ) : (C_Bm c 0 : Matrix (Fin 2) (Fin 2) ℝ).det = c ^ 2 := by
  rw [C_Bm_diag, Matrix.det_diagonal]; simp [Fin.prod_univ_two]

theorem C_twoOrthant_zero : twoOrthant 0 = 1 / 4 := by
  unfold twoOrthant
  have hpi := Real.pi_pos
  simp; field_simp; norm_num

theorem C_orth4diag {c : ℝ} (hc : 0 < c) {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    orthantOfCovariance (Matrix.kroneckerMap (· * ·) (C_C w) (C_Bm c 0 : Matrix (Fin 2) (Fin 2) ℝ)) =
      twoOrthant w ^ 2 := by
  refine C_ode (f := fun v => orthantOfCovariance (Matrix.kroneckerMap (· * ·) (C_C v)
    (C_Bm c 0 : Matrix (Fin 2) (Fin 2) ℝ))) (g := fun v => twoOrthant v ^ 2)
    (f' := fun v => 2 * twoOrthant v * (1 / Real.sqrt (1 - v ^ 2) / (2 * Real.pi))) (fun v hv => ?_)
    (fun v hv => ?_) ?_ w hw
  · have hv' : |v| < 1 := abs_lt.mpr hv
    have hpos : ∀ z : Fin 2 → ℝ, c⁻¹ * ∑ i, z i ^ 2 ≤ dotProduct z ((C_Bm c⁻¹ 0).mulVec z) :=
      fun z => le_of_eq (C_Bm_diag_quad _ z).symm
    have hP := C_plackett (C_Bm c 0 : Matrix (Fin 2) (Fin 2) ℝ) (C_Bm c⁻¹ 0) (C_Bm_diag_mul hc.ne')
      (C_Bm_symm _ _) (mB := c⁻¹) (by positivity) hpos hv'
    refine hP.congr_deriv ?_
    have hF0 := C_Dint_face (C_Bm c 0 : Matrix (Fin 2) (Fin 2) ℝ) (C_Bm c⁻¹ 0) (C_Bm_symm _ _)
      (mB := c⁻¹) (by positivity) hpos hv' C_e40 (Equiv.refl _) (fun i j => rfl) (b := 0) (c := 0) rfl rfl
    have hF1 := C_Dint_face (C_Bm c 0 : Matrix (Fin 2) (Fin 2) ℝ) (C_Bm c⁻¹ 0) (C_Bm_symm _ _)
      (mB := c⁻¹) (by positivity) hpos hv' C_e40 (Equiv.swap 0 1) (C_Bm_perm _ _ _) (b := 0) (c := 0)
      rfl rfl
    simp only [Equiv.refl_apply, Equiv.swap_apply_left] at hF0 hF1
    rw [C_PR_e40, C_face2 hv (by positivity)] at hF0 hF1
    simp only [Fin.sum_univ_two, C_Bm, if_true, Fin.isValue, zero_ne_one, one_ne_zero, if_false,
      zero_mul, add_zero, zero_add]
    rw [hF0, hF1, C_K_eq, C_det_Bm_diag2]
    simp only [Fintype.card_fin]
    have h1 := C_sq_lt hv'
    have hs : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h1
    have hpi := Real.pi_pos
    have e1 : Real.sqrt ((2 * Real.pi) ^ (2 * 2) * ((1 - v ^ 2) ^ 2 * (c ^ 2) ^ 2)) =
        (2 * Real.pi) ^ 2 * (1 - v ^ 2) * c ^ 2 := by
      rw [show (2 * Real.pi) ^ (2 * 2) * ((1 - v ^ 2) ^ 2 * (c ^ 2) ^ 2) =
        ((2 * Real.pi) ^ 2 * (1 - v ^ 2) * c ^ 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [e1]
    have e2 : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h1.le
    field_simp
    rw [e2]; ring
  · have h := (C_twoOrthant_deriv hv).pow 2
    refine h.congr_deriv ?_
    simp
  · show orthantOfCovariance _ = twoOrthant 0 ^ 2
    rw [C_kron_diag0, C_orth_diag hc, C_twoOrthant_zero]
    simp [Fintype.card_prod]; norm_num


theorem C_B4_mul : (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ) * C_Bm (3/2) (-1/2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, C_Bm] <;> norm_num

theorem C_B4_pos (z : Fin 2 → ℝ) :
    1 * ∑ i, z i ^ 2 ≤ dotProduct z ((C_Bm (3/2) (-1/2) : Matrix (Fin 2) (Fin 2) ℝ).mulVec z) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, C_Bm]
  nlinarith [sq_nonneg (z 0 - z 1)]

theorem C_B4_det : (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 / 2 := by
  rw [Matrix.det_fin_two]; simp [C_Bm]; norm_num

theorem C_PR_e41 {v : ℝ} (hv : |v| < 1) :
    C_PR C_e41 (Matrix.kroneckerMap (· * ·) (C_Ci v) (C_Bm (3/2) (-1/2) : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.kroneckerMap (· * ·) (C_Ci (-v / 3))
        (C_Bm ((9 - v ^ 2) / (6 * (1 - v ^ 2))) 0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have h1 := C_sq_lt hv
  have h2 : (9 : ℝ) - v ^ 2 ≠ 0 := by nlinarith
  have h3 : (1 : ℝ) - (-v / 3) ^ 2 ≠ 0 := by nlinarith
  have h5 : (1 : ℝ) - v ^ 2 ≠ 0 := h1.ne'
  funext ⟨a, i⟩ ⟨a', i'⟩
  fin_cases i; fin_cases i'
  have e9 : (1:ℝ) - (-v / 3) ^ 2 = (9 - v ^ 2) / 9 := by ring
  fin_cases a <;> fin_cases a' <;>
    simp [C_PR, C_e41, Matrix.kroneckerMap_apply, C_Bm, C_Ci] <;> (try rw [e9]) <;> field_simp <;> ring

theorem C_twoOrthant_deriv3 {v : ℝ} (hv : v ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun v => twoOrthant (-v / 3))
      (1 / Real.sqrt (1 - (-v / 3) ^ 2) / (2 * Real.pi) * (-1 / 3)) v := by
  have hv3 : -v / 3 ∈ Ioo (-1:ℝ) 1 := by constructor <;> linarith [hv.1, hv.2]
  have h1 : HasDerivAt (fun v : ℝ => -v / 3) (-1 / 3) v := by
    simpa using ((hasDerivAt_id v).neg.div_const 3)
  exact (C_twoOrthant_deriv hv3).comp v h1

theorem C_kron_swap :
    Matrix.kroneckerMap (· * ·) (C_C 0) (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Matrix.kroneckerMap (· * ·) (C_C (1/3)) (C_Bm (3/4) 0 : Matrix (Fin 2) (Fin 2) ℝ)).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [C_C, C_Bm, Matrix.kroneckerMap_apply] <;> norm_num

/-- the four-dimensional orthant probability (same pair) -/
theorem C_orth4 {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    orthantOfCovariance (Matrix.kroneckerMap (· * ·) (C_C w)
      (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ)) = samePairProbability w := by
  refine C_ode (f := fun v => orthantOfCovariance (Matrix.kroneckerMap (· * ·) (C_C v)
    (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ))) (g := samePairProbability)
    (f' := fun v => 2 * twoOrthant v * (1 / Real.sqrt (1 - v ^ 2) / (2 * Real.pi)) -
      2 * twoOrthant (-v / 3) * (1 / Real.sqrt (1 - (-v / 3) ^ 2) / (2 * Real.pi) * (-1 / 3)))
    (fun v hv => ?_) (fun v hv => ?_) ?_ w hw
  · have hv' : |v| < 1 := abs_lt.mpr hv
    have hP := C_plackett (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ) (C_Bm (3/2) (-1/2)) C_B4_mul
      (C_Bm_symm _ _) (mB := 1) one_pos C_B4_pos hv'
    refine hP.congr_deriv ?_
    have hv3 : -v / 3 ∈ Ioo (-1:ℝ) 1 := by constructor <;> linarith [hv.1, hv.2]
    have h1 := C_sq_lt hv'
    have hdpos : 0 < (9 - v ^ 2) / (6 * (1 - v ^ 2)) := by
      apply div_pos <;> nlinarith
    have hF00 := C_Dint_face (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ) (C_Bm (3/2) (-1/2))
      (C_Bm_symm _ _) (mB := 1) one_pos C_B4_pos hv' C_e40 (Equiv.refl _) (fun i j => rfl)
      (b := 0) (c := 0) rfl rfl
    have hF11 := C_Dint_face (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ) (C_Bm (3/2) (-1/2))
      (C_Bm_symm _ _) (mB := 1) one_pos C_B4_pos hv' C_e40 (Equiv.swap 0 1) (C_Bm_perm _ _ _)
      (b := 0) (c := 0) rfl rfl
    have hF01 := C_Dint_face (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ) (C_Bm (3/2) (-1/2))
      (C_Bm_symm _ _) (mB := 1) one_pos C_B4_pos hv' C_e41 (Equiv.refl _) (fun i j => rfl)
      (b := 0) (c := 1) rfl rfl
    have hF10 := C_Dint_face (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ) (C_Bm (3/2) (-1/2))
      (C_Bm_symm _ _) (mB := 1) one_pos C_B4_pos hv' C_e41 (Equiv.swap 0 1) (C_Bm_perm _ _ _)
      (b := 0) (c := 1) rfl rfl
    simp only [Equiv.refl_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hF00 hF11 hF01 hF10
    rw [C_PR_e40, C_face2 hv (by norm_num)] at hF00 hF11
    rw [C_PR_e41 hv', C_face2 hv3 hdpos] at hF01 hF10
    simp only [Fin.sum_univ_two]
    rw [hF00, hF11, hF01, hF10]
    simp only [C_Bm, if_true, Fin.isValue, zero_ne_one, one_ne_zero, if_false]
    rw [C_K_eq, C_B4_det]
    simp only [Fintype.card_fin]
    have hpi := Real.pi_pos
    have e1 : Real.sqrt ((2 * Real.pi) ^ (2 * 2) * ((1 - v ^ 2) ^ 2 * (1 / 2) ^ 2)) =
        (2 * Real.pi) ^ 2 * (1 - v ^ 2) / 2 := by
      rw [show (2 * Real.pi) ^ (2 * 2) * ((1 - v ^ 2) ^ 2 * (1 / 2) ^ 2) =
        ((2 * Real.pi) ^ 2 * (1 - v ^ 2) / 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [e1]
    have hs1 : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h1
    have h3 : 0 < 1 - (-v / 3) ^ 2 := by nlinarith
    have hs3 : 0 < Real.sqrt (1 - (-v / 3) ^ 2) := Real.sqrt_pos.mpr h3
    have h9 : (9 : ℝ) - v ^ 2 ≠ 0 := by nlinarith
    rw [C_inv_sqrt h1, C_inv_sqrt h3]
    have e9 : (1:ℝ) - (-v / 3) ^ 2 = (9 - v ^ 2) / 9 := by ring
    generalize Real.sqrt (1 - v ^ 2) = s1 at hs1 ⊢
    generalize Real.sqrt (1 - (-v / 3) ^ 2) = s3 at hs3 ⊢
    rw [e9]
    field_simp
    ring
  · have h1 := ((C_twoOrthant_deriv hv).pow 2).add_const (twoOrthant (1 / 3) ^ 2)
    have h2 := h1.sub ((C_twoOrthant_deriv3 hv).pow 2)
    unfold samePairProbability
    refine h2.congr_deriv ?_
    simp
  · show orthantOfCovariance _ = samePairProbability 0
    rw [C_kron_swap, C_orth_reindex, C_orth4diag (by norm_num) (by norm_num)]
    unfold samePairProbability
    simp


section linalg6


def C_r01 : Remaining := ⟨(0, 1), by decide⟩
def C_r02 : Remaining := ⟨(0, 2), by decide⟩
def C_r10 : Remaining := ⟨(1, 0), by decide⟩
def C_r12 : Remaining := ⟨(1, 2), by decide⟩

theorem C_univ_rem : (Finset.univ : Finset Remaining) = {C_r01, C_r02, C_r10, C_r12} := by decide

theorem C_sum_rem (f : Remaining → ℝ) : ∑ r, f r = f C_r01 + f C_r02 + f C_r10 + f C_r12 := by
  rw [C_univ_rem, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

noncomputable def C_S (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun a b => OMA.S_mo_334212.covariance u (pivot a) (pivot b)

noncomputable def C_Si (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => (if a = b then 1 else -u / 2) / (1 - u ^ 2 / 4)

theorem C_Sinv (u : ℝ) (hu : u ^ 2 < 4) : (C_S u)⁻¹ = C_Si u := by
  have h : (1 : ℝ) - u ^ 2 / 4 ≠ 0 := by intro h; nlinarith
  have h' : (4 : ℝ) - u ^ 2 ≠ 0 := by intro h; nlinarith
  apply Matrix.inv_eq_right_inv
  ext a b
  rw [Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;>
    simp [C_S, C_Si, Fin.sum_univ_two, OMA.S_mo_334212.covariance, pivot] <;> field_simp <;> ring

theorem C_unequal_entry (u : ℝ) (hu : u ^ 2 < 4) (i j : Remaining) :
    unequalPairCovariance u i j = OMA.S_mo_334212.covariance u i.val j.val -
      (OMA.S_mo_334212.covariance u i.val (0, 0) * OMA.S_mo_334212.covariance u (0, 0) j.val -
        u / 2 * (OMA.S_mo_334212.covariance u i.val (0, 0) * OMA.S_mo_334212.covariance u (1, 1) j.val +
          OMA.S_mo_334212.covariance u i.val (1, 1) * OMA.S_mo_334212.covariance u (0, 0) j.val) +
        OMA.S_mo_334212.covariance u i.val (1, 1) * OMA.S_mo_334212.covariance u (1, 1) j.val) / (1 - u ^ 2 / 4) := by
  have h : (1 : ℝ) - u ^ 2 / 4 ≠ 0 := by intro h; nlinarith
  unfold unequalPairCovariance
  change OMA.S_mo_334212.covariance u i.val j.val - ∑ a : Fin 2, ∑ b : Fin 2,
    OMA.S_mo_334212.covariance u i.val (pivot a) * (C_S u)⁻¹ a b * OMA.S_mo_334212.covariance u (pivot b) j.val = _
  rw [C_Sinv u hu]
  simp [Fin.sum_univ_two, pivot, C_Si]
  field_simp
  ring



theorem C_rem_cases (r : Remaining) : r = C_r01 ∨ r = C_r02 ∨ r = C_r10 ∨ r = C_r12 := by
  revert r; decide

noncomputable def C_Mrem (u : ℝ) : Matrix Remaining Remaining ℝ := fun r r' =>
  (Matrix.kroneckerMap (· * ·) (C_Ci u) (C_Bm (3/2) (-1/2) : Matrix (Fin 3) (Fin 3) ℝ)) r.val r'.val

theorem C_unequal_inv {u : ℝ} (hu : |u| < 1) : (unequalPairCovariance u)⁻¹ = C_Mrem u := by
  have hu2 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hu4 : u ^ 2 < 4 := by linarith
  have h1 : (1 : ℝ) - u ^ 2 ≠ 0 := by intro h; nlinarith
  have h4 : (4 : ℝ) - u ^ 2 ≠ 0 := by intro h; nlinarith
  have h4' : (1 : ℝ) - u ^ 2 / 4 ≠ 0 := by intro h; nlinarith
  apply Matrix.inv_eq_right_inv
  ext r r'
  rw [Matrix.mul_apply, C_sum_rem]
  simp only [C_unequal_entry u hu4]
  rcases C_rem_cases r with rfl | rfl | rfl | rfl <;> rcases C_rem_cases r' with rfl | rfl | rfl | rfl <;>
    simp [Matrix.one_apply, C_r01, C_r02, C_r10, C_r12, OMA.S_mo_334212.covariance, Matrix.kroneckerMap_apply, C_Ci,
      C_Bm, C_Mrem] <;>
    field_simp <;> ring


noncomputable def C_e4 : Fin 4 ≃ Remaining :=
  Equiv.ofBijective (fun i => ![C_r01, C_r02, C_r10, C_r12] i) (by decide)

noncomputable def C_N0 (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![3 * (1 - u ^ 2), 1 - u ^ 2, -3 * u * (1 - u ^ 2) / 2, -u * (1 - u ^ 2) / 2],
    ![1 - u ^ 2, 3 - u ^ 2, -u * (1 - u ^ 2) / 2, u * (5 - u ^ 2) / 2],
    ![-3 * u * (1 - u ^ 2) / 2, -u * (1 - u ^ 2) / 2, 3 * (1 - u ^ 2), 1 - u ^ 2],
    ![-u * (1 - u ^ 2) / 2, u * (5 - u ^ 2) / 2, 1 - u ^ 2, 3 - u ^ 2]]

theorem C_N0_det (u : ℝ) : (C_N0 u).det = (1 - u ^ 2) ^ 3 * (4 - u ^ 2) ^ 3 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, C_N0, Fin.succAbove]
  ring

theorem C_unequal_N0 {u : ℝ} (hu : |u| < 1) :
    (unequalPairCovariance u).submatrix C_e4 C_e4 = (1 / (4 - u ^ 2)) • C_N0 u := by
  have hu2 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hu4 : u ^ 2 < 4 := by linarith
  have h4 : (4 : ℝ) - u ^ 2 ≠ 0 := by intro h; nlinarith
  have h4' : (1 : ℝ) - u ^ 2 / 4 ≠ 0 := by intro h; nlinarith
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, C_unequal_entry u hu4]
  fin_cases i <;> fin_cases j <;>
    simp [C_e4, C_N0, C_r01, C_r02, C_r10, C_r12, OMA.S_mo_334212.covariance] <;> field_simp <;> ring

theorem C_unequal_det {u : ℝ} (hu : |u| < 1) :
    (unequalPairCovariance u).det = (1 - u ^ 2) ^ 3 / (4 - u ^ 2) := by
  have hu2 : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have h4 : (4 : ℝ) - u ^ 2 ≠ 0 := by intro h; nlinarith
  rw [← Matrix.det_submatrix_equiv_self C_e4, C_unequal_N0 hu, Matrix.det_smul, C_N0_det]
  simp only [Fintype.card_fin]
  field_simp


end linalg6


section six

theorem C_cov_eq (u : ℝ) : OMA.S_mo_334212.covariance u =
    Matrix.kroneckerMap (· * ·) (C_C u) (C_Bm 1 (1/2) : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; rfl

theorem C_B6_mul : (C_Bm 1 (1/2) : Matrix (Fin 3) (Fin 3) ℝ) * C_Bm (3/2) (-1/2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, C_Bm] <;> norm_num

theorem C_B6_pos (z : Fin 3 → ℝ) :
    1 / 2 * ∑ i, z i ^ 2 ≤ dotProduct z ((C_Bm (3/2) (-1/2) : Matrix (Fin 3) (Fin 3) ℝ).mulVec z) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, C_Bm]
  nlinarith [sq_nonneg (z 0 - z 1), sq_nonneg (z 1 - z 2), sq_nonneg (z 0 - z 2)]

theorem C_B6_det : (C_Bm 1 (1/2) : Matrix (Fin 3) (Fin 3) ℝ).det = 1 / 2 := by
  rw [Matrix.det_fin_three]; simp [C_Bm]; norm_num

def C_e60 : (Fin 2 × Fin 2) ⊕ Fin 2 ≃ Fin 2 × Fin 3 where
  toFun := fun x => match x with
    | Sum.inl p => (p.1, p.2.succ)
    | Sum.inr k => (k, 0)
  invFun := fun p => if p.2 = 0 then Sum.inr p.1 else
    if p.2 = 1 then Sum.inl (p.1, 0) else Sum.inl (p.1, 1)
  left_inv := by decide
  right_inv := by decide

def C_e61 : Remaining ⊕ Fin 2 ≃ Fin 2 × Fin 3 where
  toFun := fun x => match x with
    | Sum.inl r => r.val
    | Sum.inr k => if k = 0 then (0, 0) else (1, 1)
  invFun := fun p => if h : p = (0, 0) then Sum.inr 0 else
    if h' : p = (1, 1) then Sum.inr 1 else Sum.inl ⟨p, h, h'⟩
  left_inv := by decide
  right_inv := by decide

theorem C_PR_e60 (u : ℝ) :
    C_PR C_e60 (Matrix.kroneckerMap (· * ·) (C_Ci u) (C_Bm (3/2) (-1/2) : Matrix (Fin 3) (Fin 3) ℝ)) =
      Matrix.kroneckerMap (· * ·) (C_Ci u) (C_Bm (3/2) (-1/2) : Matrix (Fin 2) (Fin 2) ℝ) := by
  funext ⟨a, j⟩ ⟨a', j'⟩
  simp [C_PR, C_e60, Matrix.kroneckerMap_apply, C_Bm, Fin.succ_inj]

theorem C_PR_e61 (u : ℝ) :
    C_PR C_e61 (Matrix.kroneckerMap (· * ·) (C_Ci u) (C_Bm (3/2) (-1/2) : Matrix (Fin 3) (Fin 3) ℝ)) =
      C_Mrem u := by
  funext r r'; rfl

theorem C_card_rem : Fintype.card Remaining = 4 := by decide

/-- the six-dimensional derivative -/
theorem C_deriv6 {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun v => orthantOfCovariance (OMA.S_mo_334212.covariance v)) (derivativeFormula u) u := by
  have hu' : |u| < 1 := abs_lt.mpr hu
  simp_rw [C_cov_eq]
  have hP := C_plackett (C_Bm 1 (1/2) : Matrix (Fin 3) (Fin 3) ℝ) (C_Bm (3/2) (-1/2)) C_B6_mul
    (C_Bm_symm _ _) (mB := 1 / 2) (by norm_num) C_B6_pos hu'
  refine hP.congr_deriv ?_
  set K := C_K (Fin 3) (C_Bm 1 (1/2) : Matrix (Fin 3) (Fin 3) ℝ) u
  set Vs := K * Real.sqrt ((2 * Real.pi) ^ Fintype.card (Fin 2 × Fin 2) *
    (Matrix.kroneckerMap (· * ·) (C_C u) (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ)).det) *
    samePairProbability u
  set Vu := K * Real.sqrt ((2 * Real.pi) ^ Fintype.card Remaining * (unequalPairCovariance u).det) *
    orthantOfCovariance (unequalPairCovariance u)
  have h1 := C_sq_lt hu'
  have hdet4 : (Matrix.kroneckerMap (· * ·) (C_C u) (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (1 - u ^ 2) ^ 2 * (1 / 2) ^ 2 := by
    rw [C_det_kron, C_B4_det]; simp
  have hS : ∀ σ : Equiv.Perm (Fin 3), C_Dint (Fin 3) (C_Bm 1 (1/2)) (C_Bm (3/2) (-1/2)) u (σ 0) (σ 0) = Vs := by
    intro σ
    rw [C_Dint_face (C_Bm 1 (1/2) : Matrix (Fin 3) (Fin 3) ℝ) (C_Bm (3/2) (-1/2)) (C_Bm_symm _ _)
      (mB := 1 / 2) (by norm_num) C_B6_pos hu' C_e60 σ (C_Bm_perm _ _ σ) (b := 0) (c := 0) rfl rfl,
      C_PR_e60, C_face_orth _ _ (C_inv_kron hu' _ _ C_B4_mul) (by rw [hdet4]; positivity),
      C_orth4 hu]
  have hU : ∀ σ : Equiv.Perm (Fin 3), C_Dint (Fin 3) (C_Bm 1 (1/2)) (C_Bm (3/2) (-1/2)) u (σ 0) (σ 1) = Vu := by
    intro σ
    rw [C_Dint_face (C_Bm 1 (1/2) : Matrix (Fin 3) (Fin 3) ℝ) (C_Bm (3/2) (-1/2)) (C_Bm_symm _ _)
      (mB := 1 / 2) (by norm_num) C_B6_pos hu' C_e61 σ (C_Bm_perm _ _ σ) (b := 0) (c := 1) rfl rfl,
      C_PR_e61, C_face_orth _ _ (C_unequal_inv hu') (by rw [C_unequal_det hu']; exact div_pos (pow_pos h1 3) (by nlinarith))]
  have hD : ∀ (σ : Equiv.Perm (Fin 3)) (b c : Fin 3), σ 0 = b → σ 1 = c →
      C_Dint (Fin 3) (C_Bm 1 (1/2)) (C_Bm (3/2) (-1/2)) u b c = Vu := by
    intro σ b c hb hc; rw [← hb, ← hc]; exact hU σ
  have hE : ∀ (σ : Equiv.Perm (Fin 3)) (b : Fin 3), σ 0 = b →
      C_Dint (Fin 3) (C_Bm 1 (1/2)) (C_Bm (3/2) (-1/2)) u b b = Vs := by
    intro σ b hb; rw [← hb]; exact hS σ
  have d00 := hE 1 0 (by decide)
  have d11 := hE (Equiv.swap 0 1) 1 (by decide)
  have d22 := hE (Equiv.swap 0 2) 2 (by decide)
  have d01 := hD 1 0 1 (by decide) (by decide)
  have d02 := hD (Equiv.swap 1 2) 0 2 (by decide) (by decide)
  have d10 := hD (Equiv.swap 0 1) 1 0 (by decide) (by decide)
  have d12 := hD (Equiv.swap 0 1 * Equiv.swap 1 2) 1 2 (by decide) (by decide)
  have d20 := hD (Equiv.swap 1 2 * Equiv.swap 0 1) 2 0 (by decide) (by decide)
  have d21 := hD (Equiv.swap 0 2) 2 1 (by decide) (by decide)
  simp only [Fin.sum_univ_three]
  rw [d00, d11, d22, d01, d02, d10, d12, d20, d21]
  have beq : ∀ i : Fin 3, (C_Bm 1 (1/2) : Matrix (Fin 3) (Fin 3) ℝ) i i = 1 := fun i => if_pos rfl
  have bne : ∀ i j : Fin 3, i ≠ j → (C_Bm 1 (1/2) : Matrix (Fin 3) (Fin 3) ℝ) i j = 1 / 2 :=
    fun i j h => if_neg h
  rw [beq, beq, beq, bne 0 1 (by decide), bne 0 2 (by decide), bne 1 0 (by decide),
    bne 1 2 (by decide), bne 2 0 (by decide), bne 2 1 (by decide)]
  -- constants
  have hpi := Real.pi_pos
  have hKs : K * Real.sqrt ((2 * Real.pi) ^ Fintype.card (Fin 2 × Fin 2) *
      (Matrix.kroneckerMap (· * ·) (C_C u) (C_Bm (3/4) (1/4) : Matrix (Fin 2) (Fin 2) ℝ)).det) =
      1 / (2 * Real.pi) * (1 / Real.sqrt (1 - u ^ 2)) := by
    rw [hdet4]
    simp only [K, C_K_eq, C_B6_det, Fintype.card_fin, Fintype.card_prod]
    have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1
    apply C_sqrt_ident (by positivity) (by positivity) (by positivity)
    rw [show (1 / (2 * Real.pi) * (1 / Real.sqrt (1 - u ^ 2))) ^ 2 = 1 / ((2 * Real.pi) ^ 2 * (1 - u ^ 2))
      by rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt h1.le]; field_simp]
    field_simp
    ring
  have h4 : 0 < 1 - (u / 2) ^ 2 := by nlinarith
  have hKu : K * Real.sqrt ((2 * Real.pi) ^ Fintype.card Remaining * (unequalPairCovariance u).det) =
      1 / (2 * Real.pi) * (1 / Real.sqrt (1 - (u / 2) ^ 2)) := by
    rw [C_unequal_det hu', C_card_rem]
    simp only [K, C_K_eq, C_B6_det, Fintype.card_fin]
    have hs : 0 < Real.sqrt (1 - (u / 2) ^ 2) := Real.sqrt_pos.mpr h4
    have h4' : 0 < 4 - u ^ 2 := by nlinarith
    have h4ne : (4 : ℝ) - u ^ 2 ≠ 0 := h4'.ne'
    apply C_sqrt_ident (by positivity) (by positivity) (by positivity)
    rw [show (1 / (2 * Real.pi) * (1 / Real.sqrt (1 - (u / 2) ^ 2))) ^ 2 =
      1 / ((2 * Real.pi) ^ 2 * (1 - (u / 2) ^ 2))
      by rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt h4.le]; field_simp]
    rw [show (1:ℝ) - (u / 2) ^ 2 = (4 - u ^ 2) / 4 by ring]
    field_simp
    ring
  simp only [Vs, Vu]
  rw [hKs, hKu]
  unfold derivativeFormula
  ring


/-- `partC` from worker B's `partB1` (orthantSix = orthantOfCovariance (covariance u)). -/
theorem C_partC_of (hB1 : ∀ v : ℝ, 0 < v → v < 1 →
      orthantSix v = orthantOfCovariance (OMA.S_mo_334212.covariance v))
    (u : ℝ) (h0 : 0 < u) (h1 : u < 1) : HasDerivAt orthantSix (derivativeFormula u) u := by
  have h := C_deriv6 (u := u) ⟨by linarith, h1⟩
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with v hv
  exact hB1 v hv.1 hv.2

end six

end apps

theorem partC (u : ℝ) (h0 : 0 < u) (h1 : u < 1) : HasDerivAt orthantSix (derivativeFormula u) u :=
  C_partC_of L334212B.partB1 u h0 h1

end L334212C

end PartBC

section PartA

open MeasureTheory ProbabilityTheory Set Filter Topology
open OMA.S_mo_334212

namespace L334212A

/-- The pair relation. -/
def A_R (u : ℝ) : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  {p | 0 ≤ p.1 0 + p.2 0 ∧ 0 ≤ correlatedCoordinate u p.1 + correlatedCoordinate u p.2}

lemma A_continuous_cc (u : ℝ) : Continuous (correlatedCoordinate u) := by
  unfold correlatedCoordinate; fun_prop

lemma A_measurableSet_R (u : ℝ) : MeasurableSet (A_R u) := by
  have hc := (A_continuous_cc u).measurable
  apply MeasurableSet.inter
  · exact measurableSet_le measurable_const
      (((measurable_pi_apply 0).comp measurable_fst).add ((measurable_pi_apply 0).comp measurable_snd))
  · exact measurableSet_le measurable_const
      ((hc.comp measurable_fst).add (hc.comp measurable_snd))

lemma A_orthantSix_eq (u : ℝ) : orthantSix u =
    ((Measure.pi fun _ : Fin 4 => Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      {z : Fin 4 → Fin 2 → ℝ | ∀ j : Fin 3, (z 0, z j.succ) ∈ A_R u}).toReal := rfl

lemma A_fubini {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {R : Set (X × X)} (hR : MeasurableSet R) :
    (Measure.pi fun _ : Fin 4 => ν) {z | ∀ j : Fin 3, (z 0, z j.succ) ∈ R}
      = ∫⁻ a, ν (Prod.mk a ⁻¹' R) ^ 3 ∂ν := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => ν) 0
  have hm : MeasurableSet {p : X × (Fin 3 → X) | ∀ j : Fin 3, (p.1, p.2 j) ∈ R} := by
    have : {p : X × (Fin 3 → X) | ∀ j : Fin 3, (p.1, p.2 j) ∈ R}
        = ⋂ j : Fin 3, (fun p : X × (Fin 3 → X) => (p.1, p.2 j)) ⁻¹' R := by
      ext p; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) hR
  have hS : {z : Fin 4 → X | ∀ j : Fin 3, (z 0, z j.succ) ∈ R}
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => X) 0) ⁻¹'
          {p | ∀ j : Fin 3, (p.1, p.2 j) ∈ R} := by
    ext z; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth]
    rfl
  rw [hS, h.measure_preimage hm.nullMeasurableSet, Measure.prod_apply hm]
  congr 1; funext a
  have : Prod.mk a ⁻¹' {p : X × (Fin 3 → X) | ∀ j, (p.1, p.2 j) ∈ R}
      = Set.univ.pi (fun _ => Prod.mk a ⁻¹' R) := by ext w; simp
  rw [this, Measure.pi_pi]; simp [Finset.prod_const]

lemma A_pair {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {R : Set (X × X)} (hR : MeasurableSet R) (j : Fin 3) :
    (Measure.pi fun _ : Fin 4 => ν) {z | (z 0, z j.succ) ∈ R} = (ν.prod ν) R := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => ν) 0
  have hm : MeasurableSet {p : X × (Fin 3 → X) | (p.1, p.2 j) ∈ R} :=
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) hR
  have hS : {z : Fin 4 → X | (z 0, z j.succ) ∈ R}
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => X) 0) ⁻¹'
          {p | (p.1, p.2 j) ∈ R} := by
    ext z; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth]
    rfl
  rw [hS, h.measure_preimage hm.nullMeasurableSet, Measure.prod_apply hm, Measure.prod_apply hR]
  congr 1; funext a
  have : Prod.mk a ⁻¹' {p : X × (Fin 3 → X) | (p.1, p.2 j) ∈ R}
      = Function.eval j ⁻¹' (Prod.mk a ⁻¹' R) := by ext w; simp
  rw [this, (measurePreserving_eval (fun _ : Fin 3 => ν) j).measure_preimage
    (measurable_prodMk_left hR).nullMeasurableSet]


/-! ### The one-dimensional integral `∫ Φ^3 dγ = 1/4` -/

lemma A_cont_pdf : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]; fun_prop

lemma A_cdf_eq_integral (y : ℝ) :
    cdf (gaussianReal 0 1) y = ∫ t in Iic y, gaussianPDFReal 0 1 t := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic (fun t _ => gaussianPDFReal_nonneg _ _ _)

lemma A_hasDerivAt_cdf (x : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x := by
  have hI : ∀ y, IntegrableOn (gaussianPDFReal 0 1) (Iic y) volume :=
    fun y => (integrable_gaussianPDFReal 0 1).integrableOn
  have heq : (cdf (gaussianReal 0 1) : ℝ → ℝ) = fun y =>
      cdf (gaussianReal 0 1) 0 + ∫ t in (0:ℝ)..y, gaussianPDFReal 0 1 t := by
    funext y
    rw [A_cdf_eq_integral, A_cdf_eq_integral, ← intervalIntegral.integral_Iic_sub_Iic (hI 0) (hI y)]
    ring
  rw [heq]
  exact ((A_cont_pdf.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _

lemma A_integral_cube : ∫ x, cdf (gaussianReal 0 1) x ^ 3 ∂(gaussianReal 0 1) = 1 / 4 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hd : ∀ x, HasDerivAt (fun y => cdf (gaussianReal 0 1) y ^ 4 / 4)
      (gaussianPDFReal 0 1 x • cdf (gaussianReal 0 1) x ^ 3) x := by
    intro x
    have := ((A_hasDerivAt_cdf x).pow 4).div_const 4
    refine this.congr_deriv ?_
    rw [smul_eq_mul]; norm_num; ring
  have hint : Integrable (fun x => gaussianPDFReal 0 1 x • cdf (gaussianReal 0 1) x ^ 3) := by
    refine (integrable_gaussianPDFReal 0 1).mono ?_ ?_
    · exact (A_cont_pdf.aestronglyMeasurable).smul
        ((((cdf (gaussianReal 0 1)).mono.measurable).pow_const 3).aestronglyMeasurable)
    · refine ae_of_all _ fun x => ?_
      have h0 := cdf_nonneg (gaussianReal 0 1) x
      have h1 := cdf_le_one (gaussianReal 0 1) x
      have hp := gaussianPDFReal_nonneg 0 1 x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, smul_eq_mul,
        abs_of_nonneg (mul_nonneg hp (pow_nonneg h0 3))]
      have : cdf (gaussianReal 0 1) x ^ 3 ≤ 1 := pow_le_one₀ h0 h1
      nlinarith
  have hbot : Tendsto (fun y => cdf (gaussianReal 0 1) y ^ 4 / 4) atBot (𝓝 0) := by
    have := ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).pow 4).div_const 4
    simpa using this
  have htop : Tendsto (fun y => cdf (gaussianReal 0 1) y ^ 4 / 4) atTop (𝓝 (1 / 4)) := by
    have := ((tendsto_cdf_atTop (μ := gaussianReal 0 1)).pow 4).div_const 4
    simpa using this
  rw [integral_of_hasDerivAt_of_tendsto hd hint hbot htop]
  ring

lemma A_lintegral_cube :
    ∫⁻ x, (gaussianReal 0 1 (Iic x)) ^ 3 ∂(gaussianReal 0 1) = ENNReal.ofReal (1 / 4) := by
  rw [← A_integral_cube, ofReal_integral_eq_lintegral_ofReal]
  · congr 1; funext x
    rw [ENNReal.ofReal_pow (cdf_nonneg _ x), ofReal_cdf]
  · refine Integrable.of_bound
      ((((cdf (gaussianReal 0 1)).mono.measurable).pow_const 3).aestronglyMeasurable) 1
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (cdf_nonneg _ x) 3)]
    exact pow_le_one₀ (cdf_nonneg _ x) (cdf_le_one _ x)
  · exact ae_of_all _ fun x => pow_nonneg (cdf_nonneg _ x) 3


/-! ### Slices and endpoint values -/

lemma A_neg_mp : MeasurePreserving (fun v : Fin 2 → ℝ => -v)
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) := by
  have h1 : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg]; simp⟩
  exact measurePreserving_pi _ _ (fun _ => h1)

lemma A_cc_neg (u : ℝ) (v : Fin 2 → ℝ) :
    correlatedCoordinate u (-v) = -correlatedCoordinate u v := by
  unfold correlatedCoordinate; simp only [Pi.neg_apply]; ring

lemma A_slice (u : ℝ) (a : Fin 2 → ℝ) :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (Prod.mk a ⁻¹' A_R u)
      = (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
          {v | v 0 ≤ a 0 ∧ correlatedCoordinate u v ≤ correlatedCoordinate u a} := by
  have hc := (A_continuous_cc u).measurable
  have hm : MeasurableSet {v : Fin 2 → ℝ | v 0 ≤ a 0 ∧ correlatedCoordinate u v ≤ correlatedCoordinate u a} :=
    (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_le hc measurable_const)
  rw [← A_neg_mp.measure_preimage hm.nullMeasurableSet]
  congr 1
  ext v
  simp only [A_R, mem_preimage, mem_setOf_eq, Pi.neg_apply, A_cc_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma A_value_zero : orthantSix 0 = 1 / 16 := by
  rw [A_orthantSix_eq, A_fubini _ (A_measurableSet_R 0)]
  have hs : ∀ a : Fin 2 → ℝ, (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (Prod.mk a ⁻¹' A_R 0)
      = gaussianReal 0 1 (Iic (a 0)) * gaussianReal 0 1 (Iic (a 1)) := by
    intro a
    rw [A_slice]
    have : {v : Fin 2 → ℝ | v 0 ≤ a 0 ∧ correlatedCoordinate 0 v ≤ correlatedCoordinate 0 a}
        = Set.univ.pi (fun i => Iic (a i)) := by
      ext v; simp only [correlatedCoordinate, mem_setOf_eq, mem_univ_pi, mem_Iic,
        Fin.forall_fin_two]
      norm_num
    rw [this, Measure.pi_pi, Fin.prod_univ_two]
  simp_rw [hs, mul_pow]
  have hF : Measurable fun x : ℝ => gaussianReal 0 1 (Iic x) ^ 3 :=
    (Monotone.measurable fun x y hxy => measure_mono (Iic_subset_Iic.2 hxy)).pow_const 3
  have := (measurePreserving_finTwoArrow (gaussianReal 0 1)).lintegral_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding
    (fun p : ℝ × ℝ => gaussianReal 0 1 (Iic p.1) ^ 3 * gaussianReal 0 1 (Iic p.2) ^ 3)
  simp only [MeasurableEquiv.finTwoArrow_apply] at this
  rw [this, lintegral_prod_mul hF.aemeasurable hF.aemeasurable, A_lintegral_cube,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

lemma A_value_one : orthantSix 1 = 1 / 4 := by
  rw [A_orthantSix_eq, A_fubini _ (A_measurableSet_R 1)]
  have hs : ∀ a : Fin 2 → ℝ, (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (Prod.mk a ⁻¹' A_R 1)
      = gaussianReal 0 1 (Iic (a 0)) := by
    intro a
    rw [A_slice]
    have : {v : Fin 2 → ℝ | v 0 ≤ a 0 ∧ correlatedCoordinate 1 v ≤ correlatedCoordinate 1 a}
        = Function.eval 0 ⁻¹' Iic (a 0) := by
      ext v; simp [correlatedCoordinate]
    rw [this, (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) 0).measure_preimage
      measurableSet_Iic.nullMeasurableSet]
  simp_rw [hs]
  have hF : Measurable fun x : ℝ => gaussianReal 0 1 (Iic x) ^ 3 :=
    (Monotone.measurable fun x y hxy => measure_mono (Iic_subset_Iic.2 hxy)).pow_const 3
  rw [(measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) 0).lintegral_comp hF
    (f := fun x : ℝ => gaussianReal 0 1 (Iic x) ^ 3)]
  rw [A_lintegral_cube, ENNReal.toReal_ofReal (by norm_num)]


/-! ### Continuity -/

lemma A_null_line (p q t : ℝ) (h : p ≠ 0 ∨ q ≠ 0) :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) {v | p * v 0 + q * v 1 = t} = 0 := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hm : MeasurableSet {x : ℝ × ℝ | p * x.1 + q * x.2 = t} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hpre : {v : Fin 2 → ℝ | p * v 0 + q * v 1 = t}
      = MeasurableEquiv.finTwoArrow ⁻¹' {x : ℝ × ℝ | p * x.1 + q * x.2 = t} := by
    ext v; simp
  rw [hpre, (measurePreserving_finTwoArrow (gaussianReal 0 1)).measure_preimage
    hm.nullMeasurableSet]
  rcases h with hp | hq
  · rw [Measure.prod_apply_symm hm]
    have : ∀ y : ℝ, gaussianReal 0 1 ((fun x => (x, y)) ⁻¹' {x : ℝ × ℝ | p * x.1 + q * x.2 = t})
        = 0 := by
      intro y
      refine measure_mono_null (fun x hx => ?_) (measure_singleton ((t - q * y) / p))
      simp only [mem_preimage, mem_setOf_eq] at hx
      simp only [mem_singleton_iff]
      field_simp; linarith
    exact (lintegral_congr this).trans lintegral_zero
  · rw [Measure.prod_apply hm]
    have : ∀ x : ℝ, gaussianReal 0 1 (Prod.mk x ⁻¹' {x : ℝ × ℝ | p * x.1 + q * x.2 = t})
        = 0 := by
      intro x
      refine measure_mono_null (fun y hy => ?_) (measure_singleton ((t - p * x) / q))
      simp only [mem_preimage, mem_setOf_eq] at hy
      simp only [mem_singleton_iff]
      field_simp; linarith
    exact (lintegral_congr this).trans lintegral_zero

lemma A_coef_ne (u : ℝ) : u ≠ 0 ∨ Real.sqrt (1 - u ^ 2) ≠ 0 := by
  by_cases hu : u = 0
  · right; simp [hu]
  · left; exact hu

lemma A_null_b (u : ℝ) (j : Fin 3) :
    (Measure.pi fun _ : Fin 4 => Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      {z | (z 0, z j.succ) ∈ {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        correlatedCoordinate u p.1 + correlatedCoordinate u p.2 = 0}} = 0 := by
  have hc := (A_continuous_cc u).measurable
  have hm : MeasurableSet {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      correlatedCoordinate u p.1 + correlatedCoordinate u p.2 = 0} :=
    measurableSet_eq_fun ((hc.comp measurable_fst).add (hc.comp measurable_snd)) measurable_const
  rw [A_pair _ hm, Measure.prod_apply hm]
  have : ∀ a : Fin 2 → ℝ, (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      (Prod.mk a ⁻¹' {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        correlatedCoordinate u p.1 + correlatedCoordinate u p.2 = 0}) = 0 := by
    intro a
    have he : Prod.mk a ⁻¹' {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        correlatedCoordinate u p.1 + correlatedCoordinate u p.2 = 0}
        = {v | u * v 0 + Real.sqrt (1 - u ^ 2) * v 1 = -correlatedCoordinate u a} := by
      ext v; simp only [mem_preimage, mem_setOf_eq, correlatedCoordinate]
      constructor <;> intro h <;> linarith
    rw [he]
    exact A_null_line _ _ _ (A_coef_ne u)
  exact (lintegral_congr this).trans lintegral_zero

lemma A_measurableSet_S (u : ℝ) :
    MeasurableSet {z : Fin 4 → Fin 2 → ℝ | ∀ j : Fin 3, (z 0, z j.succ) ∈ A_R u} := by
  have : {z : Fin 4 → Fin 2 → ℝ | ∀ j : Fin 3, (z 0, z j.succ) ∈ A_R u}
      = ⋂ j : Fin 3, (fun z : Fin 4 → Fin 2 → ℝ => (z 0, z j.succ)) ⁻¹' A_R u := by
    ext z; simp
  rw [this]
  exact MeasurableSet.iInter fun j =>
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply j.succ)) (A_measurableSet_R u)

lemma A_continuous : Continuous orthantSix := by
  rw [continuous_iff_continuousAt]
  intro u
  have hfun : orthantSix = fun u =>
      ((Measure.pi fun _ : Fin 4 => Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
        {z : Fin 4 → Fin 2 → ℝ | ∀ j : Fin 3, (z 0, z j.succ) ∈ A_R u}).toReal := by
    funext u; exact A_orthantSix_eq u
  rw [ContinuousAt, hfun]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 u)
    (A_measurableSet_S u) A_measurableSet_S ?_
  have hae : ∀ᵐ z ∂(Measure.pi fun _ : Fin 4 => Measure.pi fun _ : Fin 2 => gaussianReal 0 1),
      ∀ j : Fin 3, correlatedCoordinate u (z 0) + correlatedCoordinate u (z j.succ) ≠ 0 := by
    rw [ae_all_iff]; intro j
    rw [ae_iff]
    simpa using A_null_b u j
  filter_upwards [hae] with z hz
  have hj : ∀ j : Fin 3, ∀ᶠ u' in 𝓝 u,
      (0 ≤ correlatedCoordinate u' (z 0) + correlatedCoordinate u' (z j.succ) ↔
        0 ≤ correlatedCoordinate u (z 0) + correlatedCoordinate u (z j.succ)) := by
    intro j
    have hcont : Continuous fun u' : ℝ =>
        correlatedCoordinate u' (z 0) + correlatedCoordinate u' (z j.succ) := by
      unfold correlatedCoordinate; fun_prop
    rcases lt_or_gt_of_ne (hz j) with hneg | hpos
    · filter_upwards [(hcont.tendsto u).eventually (gt_mem_nhds hneg)] with u' hu'
      exact ⟨fun h => absurd h (not_le.2 hu'), fun h => absurd h (not_le.2 hneg)⟩
    · filter_upwards [(hcont.tendsto u).eventually (lt_mem_nhds hpos)] with u' hu'
      exact ⟨fun _ => hpos.le, fun _ => hu'.le⟩
  filter_upwards [Filter.eventually_all.2 hj] with u' hu'
  simp only [A_R, mem_setOf_eq]
  exact forall_congr' fun j => and_congr Iff.rfl (hu' j)

theorem A_partA : orthantSix 0 = 1 / 16 ∧ orthantSix 1 = 1 / 4 ∧
    ContinuousOn orthantSix (Icc 0 1) :=
  ⟨A_value_zero, A_value_one, A_continuous.continuousOn⟩


/-! ### Bivariate density (part B2) -/

lemma A_map_affine (m c : ℝ) :
    (gaussianReal 0 1).map (fun b => m + c * b) = gaussianReal m ⟨c ^ 2, sq_nonneg _⟩ := by
  have h1 : (fun b : ℝ => m + c * b) = (fun x => m + x) ∘ (fun b => c * b) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · exact mul_one _

lemma A_density_eq (u : ℝ) (hu : u ^ 2 < 1) (v : NNReal) (hv : (v : ℝ) = 1 - u ^ 2) (a t : ℝ) :
    bivariateDensity u (a, t) = gaussianPDFReal 0 1 a * gaussianPDFReal (u * a) v t := by
  have hpos : 0 < 1 - u ^ 2 := by linarith
  unfold gaussianPDFReal
  rw [hv, NNReal.coe_one]
  simp only [bivariateDensity]
  have e1 : Real.sqrt (2 * Real.pi * (1 - u ^ 2)) = Real.sqrt (2 * Real.pi) * Real.sqrt (1 - u ^ 2) :=
    Real.sqrt_mul (by positivity) _
  have e2 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hexp : Real.exp (-(a ^ 2 - 2 * u * a * t + t ^ 2) / (2 * (1 - u ^ 2)))
      = Real.exp (-(a - 0) ^ 2 / (2 * 1)) * Real.exp (-(t - u * a) ^ 2 / (2 * (1 - u ^ 2))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hs1 : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.2 hpos
  have hs2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [hexp, e1, mul_one]
  field_simp
  exact Real.sq_sqrt (by positivity)


/-- The pair `(v 0, correlatedCoordinate u v)`. -/
noncomputable def A_T (u : ℝ) (v : Fin 2 → ℝ) : ℝ × ℝ := (v 0, correlatedCoordinate u v)

lemma A_measurable_T (u : ℝ) : Measurable (A_T u) :=
  (measurable_pi_apply 0).prodMk (A_continuous_cc u).measurable

lemma A_cont_density (u : ℝ) : Continuous (bivariateDensity u) := by
  unfold bivariateDensity; fun_prop

lemma A_lintegral_gauss (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ a, g a ∂(gaussianReal 0 1) = ∫⁻ a, gaussianPDF 0 1 a * g a := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hg]
  rfl

lemma A_map_T (u : ℝ) (hu : u ^ 2 < 1) :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map (A_T u)
      = (volume : Measure (ℝ × ℝ)).withDensity
          (fun w => ENNReal.ofReal (bivariateDensity u w)) := by
  have hpos : 0 < 1 - u ^ 2 := by linarith
  set s := Real.sqrt (1 - u ^ 2) with hs_def
  let T' : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, u * p.1 + s * p.2)
  have hT' : Measurable T' := by fun_prop
  have hcomp : A_T u = T' ∘ MeasurableEquiv.finTwoArrow := by
    funext v; rfl
  rw [hcomp, ← Measure.map_map hT' MeasurableEquiv.finTwoArrow.measurable,
    (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq]
  ext A hA
  rw [Measure.map_apply hT' hA, withDensity_apply _ hA, Measure.prod_apply (hT' hA)]
  have hv : ((⟨s ^ 2, sq_nonneg _⟩ : NNReal) : ℝ) = 1 - u ^ 2 := Real.sq_sqrt hpos.le
  have hv0 : (⟨s ^ 2, sq_nonneg _⟩ : NNReal) ≠ 0 := by
    intro h
    rw [h] at hv
    simp at hv; linarith
  have inner : ∀ a : ℝ, gaussianPDF 0 1 a * gaussianReal 0 1 (Prod.mk a ⁻¹' (T' ⁻¹' A))
      = ∫⁻ t, A.indicator (fun w => ENNReal.ofReal (bivariateDensity u w)) (a, t) := by
    intro a
    have h1 : Prod.mk a ⁻¹' (T' ⁻¹' A) = (fun b => u * a + s * b) ⁻¹' (Prod.mk a ⁻¹' A) := rfl
    rw [h1, ← Measure.map_apply (by fun_prop) (measurable_prodMk_left hA), A_map_affine,
      gaussianReal_apply _ hv0,
      ← lintegral_const_mul' (gaussianPDF 0 1 a) _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (measurable_prodMk_left hA)]
    congr 1; funext t
    by_cases ht : (a, t) ∈ A
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Prod.mk a ⁻¹' A from ht)]
      rw [A_density_eq u hu _ hv, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      rfl
    · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ Prod.mk a ⁻¹' A from ht)]
  have hF : Measurable (A.indicator (fun w : ℝ × ℝ => ENNReal.ofReal (bivariateDensity u w))) :=
    ((A_cont_density u).measurable.ennreal_ofReal).indicator hA
  rw [A_lintegral_gauss _ (measurable_measure_prodMk_left (hT' hA)), lintegral_congr inner,
    ← lintegral_prod _ hF.aemeasurable, ← Measure.volume_eq_prod, lintegral_indicator hA]


lemma A_density_nonneg (u : ℝ) (w : ℝ × ℝ) : 0 ≤ bivariateDensity u w := by
  unfold bivariateDensity; positivity

lemma A_lintegral_density (u : ℝ) (hu : u ^ 2 < 1) :
    ∫⁻ w, ENNReal.ofReal (bivariateDensity u w) = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← A_map_T u hu,
    Measure.map_apply (A_measurable_T u) MeasurableSet.univ, preimage_univ, measure_univ]

lemma A_integrable_density (u : ℝ) (hu : u ^ 2 < 1) : Integrable (bivariateDensity u) :=
  ⟨(A_cont_density u).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (A_density_nonneg u))).2
      (by rw [A_lintegral_density u hu]; exact ENNReal.one_lt_top)⟩

lemma A_cdf_nonneg (u : ℝ) (z : ℝ × ℝ) : 0 ≤ bivariateCDF u z :=
  setIntegral_nonneg (measurableSet_Iic.prod measurableSet_Iic)
    (fun w _ => A_density_nonneg u w)

lemma A_measurable_cdf (u : ℝ) : Measurable (bivariateCDF u) := by
  have hS : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.1 ≤ p.1.1 ∧ p.2.2 ≤ p.1.2} :=
    (measurableSet_le (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) (g := fun p => p.1.1)
      (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) (g := fun p => p.1.2)
      (by fun_prop) (by fun_prop))
  have hf : StronglyMeasurable ({p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.1 ≤ p.1.1 ∧ p.2.2 ≤ p.1.2}.indicator
      (fun p => bivariateDensity u p.2)) :=
    (((A_cont_density u).measurable.comp measurable_snd).indicator hS).stronglyMeasurable
  have : bivariateCDF u = fun z => ∫ w, ({p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.1 ≤ p.1.1 ∧ p.2.2 ≤ p.1.2}.indicator
      (fun p => bivariateDensity u p.2)) (z, w) := by
    funext z
    unfold bivariateCDF
    rw [← integral_indicator (measurableSet_Iic.prod measurableSet_Iic)]
    rfl
  rw [this]
  exact (StronglyMeasurable.integral_prod_right' (ν := volume) hf).measurable

lemma A_slice_cdf (u : ℝ) (hu : u ^ 2 < 1) (a : Fin 2 → ℝ) :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (Prod.mk a ⁻¹' A_R u)
      = ENNReal.ofReal (bivariateCDF u (A_T u a)) := by
  have hS : MeasurableSet (Iic (a 0) ×ˢ Iic (correlatedCoordinate u a)) :=
    measurableSet_Iic.prod measurableSet_Iic
  rw [A_slice]
  have : {v : Fin 2 → ℝ | v 0 ≤ a 0 ∧ correlatedCoordinate u v ≤ correlatedCoordinate u a}
      = A_T u ⁻¹' (Iic (a 0) ×ˢ Iic (correlatedCoordinate u a)) := by
    ext v; simp [A_T]
  rw [this, ← Measure.map_apply (A_measurable_T u) hS, A_map_T u hu, withDensity_apply _ hS]
  unfold bivariateCDF
  rw [ofReal_integral_eq_lintegral_ofReal (A_integrable_density u hu).integrableOn
    (ae_of_all _ (A_density_nonneg u))]
  rfl

theorem A_partB2 (u : ℝ) (h0 : 0 < u) (h1 : u < 1) :
    orthantSix u = ∫ z : ℝ × ℝ, bivariateDensity u z * (bivariateCDF u z) ^ 3 := by
  have hu : u ^ 2 < 1 := by nlinarith
  rw [A_orthantSix_eq, A_fubini _ (A_measurableSet_R u)]
  simp_rw [A_slice_cdf u hu]
  have hG : Measurable fun w => ENNReal.ofReal (bivariateCDF u w) ^ 3 :=
    ((A_measurable_cdf u).ennreal_ofReal).pow_const 3
  rw [show (∫⁻ a, ENNReal.ofReal (bivariateCDF u (A_T u a)) ^ 3
        ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1))
      = ∫⁻ w, ENNReal.ofReal (bivariateCDF u w) ^ 3
        ∂((Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map (A_T u)) from
      (lintegral_map hG (A_measurable_T u)).symm]
  rw [A_map_T u hu, lintegral_withDensity_eq_lintegral_mul _
    ((A_cont_density u).measurable.ennreal_ofReal) hG]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun w => mul_nonneg (A_density_nonneg u w) (pow_nonneg (A_cdf_nonneg u w) 3))
    (((A_cont_density u).measurable.mul ((A_measurable_cdf u).pow_const 3)).aestronglyMeasurable)]
  congr 1
  apply lintegral_congr
  intro w
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (A_density_nonneg u w), ENNReal.ofReal_pow (A_cdf_nonneg u w)]

end L334212A

theorem L334212A.partA : orthantSix 0 = 1 / 16 ∧ orthantSix 1 = 1 / 4 ∧
    ContinuousOn orthantSix (Icc 0 1) := L334212A.A_partA

theorem L334212A.partB2 (u : ℝ) (h0 : 0 < u) (h1 : u < 1) :
    orthantSix u = ∫ z : ℝ × ℝ, bivariateDensity u z * (bivariateCDF u z) ^ 3 :=
  L334212A.A_partB2 u h0 h1

end PartA

theorem OMA.solution : type_of% @OMA.S_mo_334212.main :=
  ⟨L334212A.partA.1, L334212A.partA.2.1, L334212A.partA.2.2, fun u h0 h1 =>
    ⟨L334212B.partB1 u h0 h1, L334212A.partB2 u h0 h1, L334212C.partC u h0 h1⟩⟩
