import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H1_R1
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory Filter Set Real Complex BoundedContinuousFunction NLSCritical
open scoped Topology ENNReal NNReal Laplacian FourierTransform ContDiff

namespace NLSCriticalSubcritR4H1H2

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev e3 (j : Fin 3) : R3 := EuclideanSpace.single j 1
noncomputable abbrev pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)

lemma norm_e3 (j : Fin 3) : ‖e3 j‖ = 1 := by simp [e3]

-- ==========================================================================
-- Section 1: Polynomial weights w_k(ξ) = (1 + ‖ξ‖)^k, I₄, and ‖φ̂‖_{L¹} ≤ C₀ √(H2sq φ)
-- ==========================================================================
noncomputable def w (k : ℕ) (ξ : R3) : ℝ := (1 + ‖ξ‖) ^ k

lemma w_pos (k : ℕ) (ξ : R3) : 0 < w k ξ := by unfold w; positivity
lemma w_nonneg (k : ℕ) (ξ : R3) : 0 ≤ w k ξ := (w_pos k ξ).le
lemma w_ge_one (k : ℕ) (ξ : R3) : 1 ≤ w k ξ := one_le_pow₀ (by linarith [norm_nonneg ξ])
lemma w_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (ξ : R3) : w k₁ ξ ≤ w k₂ ξ :=
 pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) h
lemma w_neg (k : ℕ) (ξ : R3) : w k (-ξ) = w k ξ := by simp [w]
lemma continuous_w (k : ℕ) : Continuous (w k) := (continuous_const.add continuous_norm).pow k

lemma w_tame (k : ℕ) (ξ η : R3) : w k ξ ≤ (2 : ℝ) ^ k * (w k (ξ - η) + w k η) := by
 have h1 : 1 + ‖ξ‖ ≤ 2 * max (1 + ‖ξ - η‖) (1 + ‖η‖) := by
  have htri : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by simpa only [sub_add_cancel] using norm_add_le (ξ - η) η
  linarith [le_max_left (1 + ‖ξ - η‖) (1 + ‖η‖), le_max_right (1 + ‖ξ - η‖) (1 + ‖η‖)]
 calc w k ξ = (1 + ‖ξ‖) ^ k := rfl
  _ ≤ (2 * max (1 + ‖ξ - η‖) (1 + ‖η‖)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
  _ = (2 : ℝ) ^ k * (max (1 + ‖ξ - η‖) (1 + ‖η‖)) ^ k := mul_pow _ _ k
  _ ≤ (2 : ℝ) ^ k * (w k (ξ - η) + w k η) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (1 + ‖ξ - η‖) (1 + ‖η‖) with hle | hle
    · rw [max_eq_right hle]; exact le_add_of_nonneg_left (w_nonneg k _)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_right (w_nonneg k _)

lemma integrable_1d_rpow : Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) volume := by
 have hc : Continuous (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) :=
  (continuous_const.add (continuous_id.pow 2)).rpow_const fun t => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))
 have h1 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) (Icc (-1) 1) volume := hc.continuousOn.integrableOn_Icc
 have h2 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) (Ioi 1) volume := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 / 3 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).mono'
   hc.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc (1 + t ^ 2) ^ (-(2 / 3 : ℝ)) ≤ (t ^ 2) ^ (-(2 / 3 : ℝ)) :=
     Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
   _ = t ^ (-(4 / 3 : ℝ)) := by rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; norm_num
 have h3 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) (Iio (-1)) volume := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
   (f := fun t : ℝ => (1 + t ^ 2) ^ (-(2 / 3 : ℝ))) (s := Ioi 1) (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre : (fun t : ℝ => -t) ⁻¹' Ioi 1 = Iio (-1) := by ext t; simp [lt_neg]
  rw [← hpre]
  refine (hneg.mpr h2).congr_fun (fun t _ => by simp only [Function.comp_apply, neg_sq]) (by rw [hpre]; exact measurableSet_Iio)
 have hunion : (univ : Set ℝ) = (Iio (-1) ∪ Icc (-1) 1) ∪ Ioi 1 := by
  ext t; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
  rcases lt_or_ge t (-1) with h | h
  · exact Or.inl (Or.inl h)
  · rcases le_or_gt t 1 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr h'
 rw [← integrableOn_univ, hunion]
 exact (h3.union h1).union h2

lemma integrable_prod_1d : Integrable (fun ξ : R3 =>
  (1 + (ξ 0) ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + (ξ 1) ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + (ξ 2) ^ 2) ^ (-(2 / 3 : ℝ))) volume := by
 let e : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
   ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
     ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ)))))
 have he_mp : MeasurePreserving e (volume : Measure R3) ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
   ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurePreserving.id volume).prod
     ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ)))))
 have hprod : Integrable (fun p : ℝ × (ℝ × ℝ) =>
   (1 + p.1 ^ 2) ^ (-(2 / 3 : ℝ)) * ((1 + p.2.1 ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + p.2.2 ^ 2) ^ (-(2 / 3 : ℝ))))
   (volume.prod (volume.prod volume)) := integrable_1d_rpow.mul_prod (integrable_1d_rpow.mul_prod integrable_1d_rpow)
 have hcomp := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hprod
 refine hcomp.congr (Eventually.of_forall fun ξ => ?_)
 dsimp only [e, Function.comp_apply, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk,
  Equiv.prodCongr_apply, Prod.map_apply, MeasurableEquiv.refl_apply, MeasurableEquiv.funUnique_apply]
 simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail, mul_assoc]

lemma integrable_w4_inv : Integrable (fun ξ : R3 => (w 4 ξ)⁻¹) volume := by
 have hc : Continuous (fun ξ : R3 => (w 4 ξ)⁻¹) := (continuous_w 4).inv₀ fun ξ => (w_pos 4 ξ).ne'
 refine integrable_prod_1d.mono' hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
 rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (w_pos 4 ξ))]
 have hle_j : ∀ j : Fin 3, 1 + (ξ j) ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := fun j => by
  have hj : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
   rw [EuclideanSpace.norm_sq_eq]
   have ht := Finset.single_le_sum (f := fun i : Fin 3 => ‖ξ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
   rwa [Real.norm_eq_abs, sq_abs] at ht
  nlinarith [norm_nonneg ξ]
 have hprod_le : (1 + (ξ 0) ^ 2) * (1 + (ξ 1) ^ 2) * (1 + (ξ 2) ^ 2) ≤ (1 + ‖ξ‖) ^ 6 := by
  have h0 := hle_j 0; have h1 := hle_j 1; have h2 := hle_j 2
  calc (1 + (ξ 0) ^ 2) * (1 + (ξ 1) ^ 2) * (1 + (ξ 2) ^ 2)
    ≤ (1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ 2 :=
      mul_le_mul (mul_le_mul h0 h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
   _ = (1 + ‖ξ‖) ^ 6 := by ring
 have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hprod_le (by norm_num : -(2 / 3 : ℝ) ≤ 0)
 rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity),
  show ((6 : ℕ) : ℝ) * -(2 / 3 : ℝ) = -(4 : ℝ) by norm_num,
  Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hpow
 have heq : (w 4 ξ)⁻¹ = (1 + ‖ξ‖) ^ (-(4 : ℝ)) := by
  unfold w; rw [Real.rpow_neg (by positivity)]; norm_cast
 rw [heq]; exact hpow

noncomputable def I₄ : ℝ := ∫ ξ : R3, (w 4 ξ)⁻¹

lemma I₄_pos : 0 < I₄ := by
 have hc : Continuous (fun ξ : R3 => (w 4 ξ)⁻¹) := (continuous_w 4).inv₀ fun ξ => (w_pos 4 ξ).ne'
 exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hc integrable_w4_inv
  (fun _ => inv_nonneg.mpr (w_nonneg 4 _)) (x := (0 : R3)) (by simp [w])

lemma integrable_of_wk_bound {f : R3 → ℂ} {k : ℕ} (hk : 4 ≤ k) {C : ℝ}
  (hf_m : AEStronglyMeasurable f volume) (hbd : ∀ ξ : R3, w k ξ * ‖f ξ‖ ≤ C) :
  Integrable f volume := by
 refine (integrable_w4_inv.const_mul (max C 0)).mono' hf_m (Eventually.of_forall fun ξ => ?_)
 have h1 : w 4 ξ * ‖f ξ‖ ≤ max C 0 :=
  (mul_le_mul_of_nonneg_right (w_mono hk ξ) (norm_nonneg _)).trans ((hbd ξ).trans (le_max_left _ _))
 rw [mul_comm, ← div_eq_inv_mul]
 exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)

lemma integral_norm_le_I₄_mul {f : R3 → ℂ} {k : ℕ} (hk : 4 ≤ k) {C : ℝ} (hC : 0 ≤ C)
  (hf_m : AEStronglyMeasurable f volume) (hbd : ∀ ξ : R3, w k ξ * ‖f ξ‖ ≤ C) :
  ∫ ξ : R3, ‖f ξ‖ ≤ I₄ * C := by
 have hf_int : Integrable (fun ξ : R3 => ‖f ξ‖) volume := (integrable_of_wk_bound hk hf_m hbd).norm
 calc ∫ ξ : R3, ‖f ξ‖
  _ ≤ ∫ ξ : R3, C * (w 4 ξ)⁻¹ := by
      refine integral_mono hf_int (integrable_w4_inv.const_mul C) fun ξ => ?_
      have h1 : w 4 ξ * ‖f ξ‖ ≤ C := (mul_le_mul_of_nonneg_right (w_mono hk ξ) (norm_nonneg _)).trans (hbd ξ)
      rw [mul_comm, ← div_eq_inv_mul]
      exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)
  _ = C * I₄ := integral_const_mul C _
  _ = I₄ * C := mul_comm _ _

-- ==========================================================================
-- Section 2: Right-Associated Convolution, conjFlip, phase, quinticFreq & Fourier Identities
-- ==========================================================================
noncomputable def conv (f h : R3 → ℂ) (ξ : R3) : ℂ := ∫ η : R3, f (ξ - η) * h η
noncomputable def conjFlip (f : R3 → ℂ) (ξ : R3) : ℂ := starRingEnd ℂ (f (-ξ))
noncomputable def phase (s : ℝ) (ξ : R3) : ℂ := Complex.exp (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * s) : ℝ) : ℂ) * Complex.I)
noncomputable def Mphase (s : ℝ) (f : R3 → ℂ) (ξ : R3) : ℂ := phase s ξ * f ξ

-- Right-associated 5-fold convolution so quinticFreq s f = Mphase (-s) (conv (Mphase s f) (Q s)) by rfl!
noncomputable def quadKernel (s : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
 let a := Mphase s f
 let b := conjFlip a
 conv b (conv a (conv b a))

noncomputable def quinticFreq (s : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
 Mphase (-s) (conv (Mphase s f) (quadKernel s f))

lemma norm_phase (s : ℝ) (ξ : R3) : ‖phase s ξ‖ = 1 := by
 unfold phase; exact Complex.norm_exp_ofReal_mul_I _

lemma phase_zero (ξ : R3) : phase 0 ξ = 1 := by simp [phase]

lemma phase_add (s₁ s₂ : ℝ) (ξ : R3) : phase (s₁ + s₂) ξ = phase s₁ ξ * phase s₂ ξ := by
 unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma phase_neg_mul (s : ℝ) (ξ : R3) : phase (-s) ξ * phase s ξ = 1 := by
 rw [← phase_add, neg_add_cancel, phase_zero]

lemma continuous_phase : Continuous (fun p : ℝ × R3 => phase p.1 p.2) := by
 unfold phase
 exact Complex.continuous_exp.comp
  ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_norm.comp continuous_snd |>.pow 2)).mul continuous_fst |>.neg)).mul continuous_const)

lemma norm_Mphase (s : ℝ) (f : R3 → ℂ) (ξ : R3) : ‖Mphase s f ξ‖ = ‖f ξ‖ := by
 unfold Mphase; rw [norm_mul, norm_phase, one_mul]

lemma norm_conjFlip (f : R3 → ℂ) (ξ : R3) : ‖conjFlip f ξ‖ = ‖f (-ξ)‖ := by
 unfold conjFlip; exact Complex.norm_conj _

lemma integral_norm_conjFlip (f : R3 → ℂ) : ∫ ξ : R3, ‖conjFlip f ξ‖ = ∫ ξ : R3, ‖f ξ‖ := by
 simp_rw [norm_conjFlip]
 exact MeasureTheory.integral_neg_eq_self (fun ξ : R3 => ‖f ξ‖) volume

lemma integrable_conjFlip {f : R3 → ℂ} (hf : Integrable f volume) : Integrable (conjFlip f) volume := by
 have hneg : Integrable (fun ξ : R3 => f (-ξ)) volume :=
  (Measure.measurePreserving_neg (volume : Measure R3)).integrable_comp_emb (MeasurableEquiv.neg R3).measurableEmbedding |>.mpr hf
 exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hneg

lemma integrable_Mphase {s : ℝ} {f : R3 → ℂ} (hf : Integrable f volume) : Integrable (Mphase s f) volume := by
 have hpc : Continuous (phase s) := (continuous_phase.comp ((continuous_const (y := s)).prodMk continuous_id)).congr fun _ => rfl
 exact hf.norm.mono' (hpc.aestronglyMeasurable.mul hf.1) (Eventually.of_forall fun ξ => by rw [norm_Mphase])

lemma conv_sub_left (f₁ f₂ h : R3 → ℂ) {ξ : R3}
  (h1 : Integrable (fun η : R3 => f₁ (ξ - η) * h η) volume)
  (h2 : Integrable (fun η : R3 => f₂ (ξ - η) * h η) volume) :
  conv f₁ h ξ - conv f₂ h ξ = conv (fun z => f₁ z - f₂ z) h ξ := by
 unfold conv; rw [← integral_sub h1 h2]; refine integral_congr_ae (Eventually.of_forall fun η => by ring)

lemma conv_sub_right (f h₁ h₂ : R3 → ℂ) {ξ : R3}
  (h1 : Integrable (fun η : R3 => f (ξ - η) * h₁ η) volume)
  (h2 : Integrable (fun η : R3 => f (ξ - η) * h₂ η) volume) :
  conv f h₁ ξ - conv f h₂ ξ = conv f (fun z => h₁ z - h₂ z) ξ := by
 unfold conv; rw [← integral_sub h1 h2]; refine integral_congr_ae (Eventually.of_forall fun η => by ring)

lemma conv_wk_le {k : ℕ} {f h : R3 → ℂ} {Lf Lh Mf Mh : ℝ}
  (hf_int : Integrable f volume) (hh_int : Integrable h volume)
  (hLf : ∫ ξ : R3, ‖f ξ‖ ≤ Lf) (hLh : ∫ ξ : R3, ‖h ξ‖ ≤ Lh)
  (hMf : ∀ ξ : R3, w k ξ * ‖f ξ‖ ≤ Mf) (hMh : ∀ ξ : R3, w k ξ * ‖h ξ‖ ≤ Mh)
  (hMf_nn : 0 ≤ Mf) (hMh_nn : 0 ≤ Mh) (ξ : R3) :
  w k ξ * ‖conv f h ξ‖ ≤ (2 : ℝ) ^ k * (Mf * Lh + Lf * Mh) := by
 have hsub_int : Integrable (fun η : R3 => ‖f (ξ - η)‖) volume := by
  have h1 : (fun η : R3 => ‖f (ξ - η)‖) = fun η => ‖f (-(η - ξ))‖ := by ext η; congr 2; abel
  have hmp1 := Measure.measurePreserving_neg (volume : Measure R3)
  have hmp2 := measurePreserving_sub_right (volume : Measure R3) ξ
  have hint1 : Integrable (fun z : R3 => ‖f (-z)‖) volume := (hmp1.integrable_comp_emb (MeasurableEquiv.neg R3).measurableEmbedding).mpr hf_int.norm
  have hint2 : Integrable (fun η : R3 => ‖f (-(η - ξ))‖) volume := (hmp2.integrable_comp_emb (measurableEmbedding_subRight ξ)).mpr hint1
  rwa [← h1] at hint2
 have hsub_eq : ∫ η : R3, ‖f (ξ - η)‖ = ∫ η : R3, ‖f η‖ := by
  have h1 : (fun η : R3 => ‖f (ξ - η)‖) = fun η => ‖f (-(η - ξ))‖ := by ext η; congr 2; abel
  rw [h1, MeasureTheory.integral_sub_right_eq_self (fun z => ‖f (-z)‖) ξ, MeasureTheory.integral_neg_eq_self (fun z => ‖f z‖) volume]
 have hprod_int : Integrable (fun η : R3 => ‖f (ξ - η)‖ * ‖h η‖) volume := by
  refine (hh_int.norm.const_mul Mf).mono' (hsub_int.1.mul hh_int.norm.1) (Eventually.of_forall fun η => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hf_le : ‖f (ξ - η)‖ ≤ Mf := by
   have h1 := hMf (ξ - η)
   have h2 : 1 * ‖f (ξ - η)‖ ≤ w k (ξ - η) * ‖f (ξ - η)‖ := mul_le_mul_of_nonneg_right (w_ge_one k _) (norm_nonneg _)
   linarith
  exact mul_le_mul_of_nonneg_right hf_le (norm_nonneg _)
 have hdom_int : Integrable (fun η : R3 => (2 : ℝ) ^ k * (Mf * ‖h η‖ + ‖f (ξ - η)‖ * Mh)) volume :=
  ((hh_int.norm.const_mul Mf).add (hsub_int.mul_const Mh)).const_mul _
 calc w k ξ * ‖conv f h ξ‖
   ≤ w k ξ * ∫ η : R3, ‖f (ξ - η) * h η‖ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (w_nonneg k ξ)
  _ = ∫ η : R3, w k ξ * (‖f (ξ - η)‖ * ‖h η‖) := by rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun η => by dsimp only; rw [norm_mul])
  _ ≤ ∫ η : R3, (2 : ℝ) ^ k * (Mf * ‖h η‖ + ‖f (ξ - η)‖ * Mh) := by
    refine integral_mono (hprod_int.const_mul _) hdom_int fun η => ?_
    have ht := w_tame k ξ η
    have ha : w k (ξ - η) * ‖f (ξ - η)‖ ≤ Mf := hMf (ξ - η)
    have hb : w k η * ‖h η‖ ≤ Mh := hMh η
    have hmul := mul_le_mul_of_nonneg_right ht (mul_nonneg (norm_nonneg (f (ξ - η))) (norm_nonneg (h η)))
    have hstep : (w k (ξ - η) + w k η) * (‖f (ξ - η)‖ * ‖h η‖) ≤ Mf * ‖h η‖ + ‖f (ξ - η)‖ * Mh := by
     have h1 : w k (ξ - η) * ‖f (ξ - η)‖ * ‖h η‖ ≤ Mf * ‖h η‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
     have h2 : ‖f (ξ - η)‖ * (w k η * ‖h η‖) ≤ ‖f (ξ - η)‖ * Mh := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
     linarith
    calc w k ξ * (‖f (ξ - η)‖ * ‖h η‖)
      ≤ (2 : ℝ) ^ k * (w k (ξ - η) + w k η) * (‖f (ξ - η)‖ * ‖h η‖) := hmul
     _ = (2 : ℝ) ^ k * ((w k (ξ - η) + w k η) * (‖f (ξ - η)‖ * ‖h η‖)) := by ring
     _ ≤ (2 : ℝ) ^ k * (Mf * ‖h η‖ + ‖f (ξ - η)‖ * Mh) := mul_le_mul_of_nonneg_left hstep (by positivity)
  _ = (2 : ℝ) ^ k * (Mf * (∫ η : R3, ‖h η‖) + (∫ η : R3, ‖f (ξ - η)‖) * Mh) := by
    have ha1 : Integrable (fun η : R3 => Mf * ‖h η‖) volume := hh_int.norm.const_mul Mf
    have ha2 : Integrable (fun η : R3 => ‖f (ξ - η)‖ * Mh) volume := hsub_int.mul_const Mh
    rw [integral_const_mul, integral_add ha1 ha2, integral_const_mul, integral_mul_const]
  _ = (2 : ℝ) ^ k * (Mf * (∫ η : R3, ‖h η‖) + (∫ η : R3, ‖f η‖) * Mh) := by rw [hsub_eq]
  _ ≤ (2 : ℝ) ^ k * (Mf * Lh + Lf * Mh) := by
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hLh hMf_nn) (mul_le_mul_of_nonneg_right hLf hMh_nn)) (by positivity)

def shearSubEquiv : R3 × R3 ≃ᵐ R3 × R3 where
 toFun p := (p.1 - p.2, p.2)
 invFun p := (p.1 + p.2, p.2)
 left_inv p := by ext <;> simp
 right_inv p := by ext <;> simp
 measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
 measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

lemma measurePreserving_shearSub :
  MeasurePreserving shearSubEquiv (volume.prod volume) (volume.prod volume) := by
 refine ⟨shearSubEquiv.measurable, ?_⟩
 ext s hs
 rw [Measure.map_apply shearSubEquiv.measurable hs,
  Measure.prod_apply_symm (shearSubEquiv.measurable hs), Measure.prod_apply_symm hs]
 refine lintegral_congr fun y => ?_
 have hpre : (fun x : R3 => (x, y)) ⁻¹' (shearSubEquiv ⁻¹' s) = (fun x : R3 => x - y) ⁻¹' ((fun x : R3 => (x, y)) ⁻¹' s) := rfl
 rw [hpre]
 exact (measurePreserving_sub_right (volume : Measure R3) y).measure_preimage (measurable_prodMk_right hs).nullMeasurableSet

lemma conv_L1_le {f h : R3 → ℂ} (hf : Integrable f volume) (hh : Integrable h volume) :
  Integrable (conv f h) volume ∧ ∫ ξ : R3, ‖conv f h ξ‖ ≤ (∫ ξ : R3, ‖f ξ‖) * (∫ ξ : R3, ‖h ξ‖) := by
 have hprod_meas : AEStronglyMeasurable (fun p : R3 × R3 => f (p.1 - p.2) * h p.2) (volume.prod volume) := by
  have h1 : AEStronglyMeasurable (fun p : R3 × R3 => f (p.1 - p.2)) (volume.prod volume) :=
   hf.1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst.comp measurePreserving_shearSub.quasiMeasurePreserving)
  exact h1.mul (hh.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
 have hlint : ∫⁻ ξ : R3, ∫⁻ η : R3, ‖f (ξ - η) * h η‖ₑ =
   (∫⁻ ξ : R3, ‖f ξ‖ₑ) * (∫⁻ η : R3, ‖h η‖ₑ) := by
  rw [lintegral_lintegral_swap hprod_meas.enorm]
  have hinner : ∀ η : R3, ∫⁻ ξ : R3, ‖f (ξ - η) * h η‖ₑ = (∫⁻ ξ : R3, ‖f ξ‖ₑ) * ‖h η‖ₑ := fun η => by
   simp_rw [enorm_mul]
   have hm : AEMeasurable (fun ξ : R3 => ‖f (ξ - η)‖ₑ) volume :=
    hf.1.enorm.comp_quasiMeasurePreserving (measurePreserving_sub_right volume η).quasiMeasurePreserving
   rw [lintegral_mul_const'' _ hm]
   congr 1
   exact MeasureTheory.lintegral_sub_right_eq_self (fun z => ‖f z‖ₑ) η
  simp_rw [hinner]
  rw [lintegral_const_mul'' _ hh.1.enorm]
 have hprod_int : Integrable (fun p : R3 × R3 => f (p.1 - p.2) * h p.2) (volume.prod volume) := by
  refine ⟨hprod_meas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hprod_meas.enorm, hlint]
  exact ENNReal.mul_lt_top hf.2 hh.2
 have hint_conv : Integrable (conv f h) volume := hprod_int.integral_prod_left
 refine ⟨hint_conv, ?_⟩
 have h1 : ENNReal.ofReal (∫ ξ : R3, ‖conv f h ξ‖) ≤ ENNReal.ofReal ((∫ ξ : R3, ‖f ξ‖) * (∫ ξ : R3, ‖h ξ‖)) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint_conv.norm (Eventually.of_forall fun _ => norm_nonneg _),
   ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _),
   ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall fun _ => norm_nonneg _),
   ofReal_integral_eq_lintegral_ofReal hh.norm (Eventually.of_forall fun _ => norm_nonneg _)]
  have hof : ∀ {G : R3 → ℂ}, ∫⁻ z : R3, ENNReal.ofReal ‖G z‖ = ∫⁻ z : R3, ‖G z‖ₑ := fun {G} =>
   lintegral_congr fun z => ofReal_norm (G z)
  rw [hof, hof, hof, ← hlint]
  refine lintegral_mono fun ξ => ?_
  exact enorm_integral_le_lintegral_enorm _
 exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))).mp h1

lemma conv_continuous_param {T : ℝ} {f h : ℝ → R3 → ℂ} {Mf Mh : ℝ}
  (hf_c : ContinuousOn (Function.uncurry f) (Icc (-T) T ×ˢ univ))
  (hh_c : ContinuousOn (Function.uncurry h) (Icc (-T) T ×ˢ univ))
  (hf_bd : ∀ t ∈ Icc (-T) T, ∀ ξ : R3, w 4 ξ * ‖f t ξ‖ ≤ Mf)
  (hh_bd : ∀ t ∈ Icc (-T) T, ∀ ξ : R3, w 4 ξ * ‖h t ξ‖ ≤ Mh) :
  ContinuousOn (fun p : ℝ × R3 => conv (f p.1) (h p.1) p.2) (Icc (-T) T ×ˢ univ) := by
 set B : ℝ := max Mf 0 * max Mh 0
 have hbd_int : Integrable (fun η : R3 => B * (w 4 η)⁻¹) volume := integrable_w4_inv.const_mul B
 refine continuousOn_of_dominated (bound := fun η => B * (w 4 η)⁻¹) (fun p hp => ?_) (fun p hp => ?_) hbd_int ?_
 · have hc1 : Continuous (fun η : R3 => f p.1 (p.2 - η)) := by
    rw [← continuousOn_univ]
    exact hf_c.comp ((continuousOn_const (c := p.1)).prodMk ((continuousOn_const (c := p.2)).sub continuousOn_id)) (fun _ _ => ⟨hp.1, trivial⟩)
   have hc2 : Continuous (fun η : R3 => h p.1 η) := by
    rw [← continuousOn_univ]
    exact hh_c.comp ((continuousOn_const (c := p.1)).prodMk continuousOn_id) (fun _ _ => ⟨hp.1, trivial⟩)
   exact (hc1.mul hc2).aestronglyMeasurable
 · refine Eventually.of_forall fun η => ?_
   rw [norm_mul]
   have h1 : ‖f p.1 (p.2 - η)‖ ≤ max Mf 0 := by
    have hle := hf_bd p.1 hp.1 (p.2 - η)
    have hge : 1 * ‖f p.1 (p.2 - η)‖ ≤ w 4 (p.2 - η) * ‖f p.1 (p.2 - η)‖ := mul_le_mul_of_nonneg_right (w_ge_one 4 _) (norm_nonneg _)
    linarith [le_max_left Mf 0]
   have h2 : ‖h p.1 η‖ ≤ max Mh 0 * (w 4 η)⁻¹ := by
    have hle := (hh_bd p.1 hp.1 η).trans (le_max_left Mh 0)
    rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 η)).mpr (by linarith)
   calc ‖f p.1 (p.2 - η)‖ * ‖h p.1 η‖ ≤ max Mf 0 * (max Mh 0 * (w 4 η)⁻¹) := mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
    _ = B * (w 4 η)⁻¹ := by dsimp only [B]; ring
 · refine Eventually.of_forall fun η => ?_
   have hc1 : ContinuousOn (fun p : ℝ × R3 => f p.1 (p.2 - η)) (Icc (-T) T ×ˢ univ) :=
    hf_c.comp (continuousOn_fst.prodMk (continuousOn_snd.sub (continuousOn_const (c := η)))) (fun p hp => ⟨hp.1, trivial⟩)
   have hc2 : ContinuousOn (fun p : ℝ × R3 => h p.1 η) (Icc (-T) T ×ˢ univ) :=
    hh_c.comp (continuousOn_fst.prodMk (continuousOn_const (c := η))) (fun p hp => ⟨hp.1, trivial⟩)
   exact hc1.mul hc2

lemma fourierInv_conv {f h : R3 → ℂ} (hf : Integrable f volume) (hh : Integrable h volume) (x : R3) :
  𝓕⁻ (conv f h) x = 𝓕⁻ f x * 𝓕⁻ h x := by
 rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
 have hprod_int : Integrable (fun p : R3 × R3 => (Real.fourierChar (inner ℝ p.1 x) : ℂ) * (f (p.1 - p.2) * h p.2)) (volume.prod volume) := by
  have hbase : Integrable (fun p : R3 × R3 => f (p.1 - p.2) * h p.2) (volume.prod volume) := by
   have h1 : Integrable (fun p : R3 × R3 => f p.1 * h p.2) (volume.prod volume) := hf.mul_prod hh
   exact (measurePreserving_shearSub.integrable_comp_emb shearSubEquiv.measurableEmbedding).mpr h1
  have hfc : Continuous (fun p : R3 × R3 => (Real.fourierChar (inner ℝ p.1 x) : ℂ)) := by
   have heq : (fun p : R3 × R3 => (Real.fourierChar (inner ℝ p.1 x) : ℂ)) = fun p => Complex.exp (((2 * Real.pi * inner ℝ p.1 x : ℝ) : ℂ) * Complex.I) := by
    ext p; rw [Real.fourierChar_apply]
   rw [heq]; exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.inner continuous_const))).mul continuous_const)
  exact hbase.norm.mono' (hfc.aestronglyMeasurable.mul hbase.1) (Eventually.of_forall fun p => by rw [norm_mul, Circle.norm_coe, one_mul])
 simp_rw [Circle.smul_def, smul_eq_mul]
 have h1 : ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ x) : ℂ) * conv f h ξ =
   ∫ ξ : R3, ∫ η : R3, (Real.fourierChar (inner ℝ ξ x) : ℂ) * (f (ξ - η) * h η) :=
  integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; unfold conv; rw [← integral_const_mul])
 rw [h1, integral_integral_swap hprod_int]
 have hinner : ∀ η : R3, ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ x) : ℂ) * (f (ξ - η) * h η) =
   (∫ ζ : R3, (Real.fourierChar (inner ℝ ζ x) : ℂ) * f ζ) * ((Real.fourierChar (inner ℝ η x) : ℂ) * h η) := fun η => by
  have heq : (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * (f (ξ - η) * h η)) =
    fun ξ => ((Real.fourierChar (inner ℝ (ξ - η) x) : ℂ) * f (ξ - η)) * ((Real.fourierChar (inner ℝ η x) : ℂ) * h η) := by
   ext ξ
   have hchar : (Real.fourierChar (inner ℝ ξ x) : ℂ) = (Real.fourierChar (inner ℝ (ξ - η) x) : ℂ) * (Real.fourierChar (inner ℝ η x) : ℂ) := by
    have hin : inner ℝ ξ x = inner ℝ (ξ - η) x + inner ℝ η x := by rw [← inner_add_left, sub_add_cancel]
    rw [hin, AddChar.map_add_eq_mul, Circle.coe_mul]
   rw [hchar]; ring
  rw [heq, integral_mul_const, MeasureTheory.integral_sub_right_eq_self (fun ζ : R3 => (Real.fourierChar (inner ℝ ζ x) : ℂ) * f ζ) η]
 simp_rw [hinner, integral_const_mul]

lemma fourierInv_conjFlip {f : R3 → ℂ} (x : R3) :
  𝓕⁻ (conjFlip f) x = starRingEnd ℂ (𝓕⁻ f x) := by
 rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj]
 simp_rw [Circle.smul_def, smul_eq_mul, map_mul]
 rw [← MeasureTheory.integral_neg_eq_self (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * conjFlip f ξ) volume]
 refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
 dsimp only [conjFlip]; rw [neg_neg, inner_neg_left]
 congr 1; rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
 simp [Complex.conj_ofReal, map_ofNat]

lemma fourierInv_quinticFreq {s : ℝ} {f : R3 → ℂ} (hf : Integrable f volume) (x : R3) :
  𝓕⁻ (Mphase s (quinticFreq s f)) x = ((‖𝓕⁻ (Mphase s f) x‖ ^ 4 : ℝ) : ℂ) * 𝓕⁻ (Mphase s f) x := by
 set a := Mphase s f
 set b := conjFlip a
 have ha : Integrable a volume := integrable_Mphase hf
 have hb : Integrable b volume := integrable_conjFlip ha
 have hba : Integrable (conv b a) volume := (conv_L1_le hb ha).1
 have haba : Integrable (conv a (conv b a)) volume := (conv_L1_le ha hba).1
 have hbaba : Integrable (conv b (conv a (conv b a))) volume := (conv_L1_le hb haba).1
 have hcancel : Mphase s (quinticFreq s f) = conv a (conv b (conv a (conv b a))) := by
  ext ξ; dsimp only [Mphase, quinticFreq, quadKernel, a, b]
  rw [← mul_assoc, mul_comm (phase s ξ), phase_neg_mul, one_mul]
 rw [hcancel, fourierInv_conv ha hbaba, fourierInv_conv hb haba, fourierInv_conv ha hba, fourierInv_conv hb ha, fourierInv_conjFlip]
 set z := 𝓕⁻ a x
 have hmul : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; rfl
 calc z * (starRingEnd ℂ z * (z * (starRingEnd ℂ z * z)))
   = (starRingEnd ℂ z * z) * (starRingEnd ℂ z * z) * z := by ring
  _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) * z := by rw [hmul]
  _ = ((‖z‖ ^ 4 : ℝ) : ℂ) * z := by push_cast; ring

-- ==========================================================================
-- Section 3: Quintic Bounds, Lipschitz Telescope & Weighted Picard Contraction
-- ==========================================================================
lemma quinticFreq_bounds {k : ℕ} {s : ℝ} {f : R3 → ℂ} {L M : ℝ}
  (hf_int : Integrable f volume) (hL_nn : 0 ≤ L) (hM_nn : 0 ≤ M)
  (hL : ∫ ξ : R3, ‖f ξ‖ ≤ L) (hM : ∀ ξ : R3, w k ξ * ‖f ξ‖ ≤ M) :
  Integrable (quinticFreq s f) volume ∧
  (∫ ξ : R3, ‖quinticFreq s f ξ‖ ≤ L ^ 5) ∧
  (∀ ξ : R3, w k ξ * ‖quinticFreq s f ξ‖ ≤ 5 * (2 : ℝ) ^ (4 * k) * M * L ^ 4) := by
 set a := Mphase s f
 set b := conjFlip a
 have ha_int : Integrable a volume := integrable_Mphase hf_int
 have hb_int : Integrable b volume := integrable_conjFlip ha_int
 have ha_L : ∫ ξ : R3, ‖a ξ‖ ≤ L := by simpa only [a, norm_Mphase] using hL
 have hb_L : ∫ ξ : R3, ‖b ξ‖ ≤ L := by rw [integral_norm_conjFlip]; exact ha_L
 have ha_M : ∀ ξ : R3, w k ξ * ‖a ξ‖ ≤ M := fun ξ => by simpa only [a, norm_Mphase] using hM ξ
 have hb_M : ∀ ξ : R3, w k ξ * ‖b ξ‖ ≤ M := fun ξ => by dsimp only [b]; rw [norm_conjFlip, ← w_neg k ξ]; exact ha_M (-ξ)
 have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
 -- Step 1: ba = conv b a
 have hba_L1 := conv_L1_le hb_int ha_int
 have hba_L : ∫ ξ : R3, ‖conv b a ξ‖ ≤ L ^ 2 := hba_L1.2.trans (by
  have h1 := mul_le_mul hb_L ha_L (integral_nonneg fun _ => norm_nonneg _) hL_nn; linarith)
 have hba_M : ∀ ξ : R3, w k ξ * ‖conv b a ξ‖ ≤ 2 * (2 : ℝ) ^ k * M * L := fun ξ =>
  (conv_wk_le hb_int ha_int hb_L ha_L hb_M ha_M hM_nn hM_nn ξ).trans_eq (by ring)
 -- Step 2: aba = conv a ba
 have haba_L1 := conv_L1_le ha_int hba_L1.1
 have haba_L : ∫ ξ : R3, ‖conv a (conv b a) ξ‖ ≤ L ^ 3 := haba_L1.2.trans (by
  have h1 := mul_le_mul ha_L hba_L (integral_nonneg fun _ => norm_nonneg _) hL_nn; linarith)
 have haba_M : ∀ ξ : R3, w k ξ * ‖conv a (conv b a) ξ‖ ≤ 3 * (2 : ℝ) ^ (2 * k) * M * L ^ 2 := fun ξ => by
  have h1 := conv_wk_le ha_int hba_L1.1 ha_L hba_L ha_M hba_M hM_nn (by positivity) ξ
  have hp : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
  have hle : (2 : ℝ) ^ k * (M * L ^ 2) ≤ (2 : ℝ) ^ (2 * k) * (M * L ^ 2) :=
   mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (mul_nonneg hM_nn (sq_nonneg L))
  calc w k ξ * ‖conv a (conv b a) ξ‖ ≤ (2 : ℝ) ^ k * (M * L ^ 2 + L * (2 * (2 : ℝ) ^ k * M * L)) := h1
   _ = (2 : ℝ) ^ k * (M * L ^ 2) + 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (M * L ^ 2) := by ring
   _ ≤ (2 : ℝ) ^ (2 * k) * (M * L ^ 2) + 2 * (2 : ℝ) ^ (2 * k) * (M * L ^ 2) := by rw [hp]; linarith
   _ = 3 * (2 : ℝ) ^ (2 * k) * M * L ^ 2 := by ring
 -- Step 3: baba = conv b aba
 have hbaba_L1 := conv_L1_le hb_int haba_L1.1
 have hbaba_L : ∫ ξ : R3, ‖conv b (conv a (conv b a)) ξ‖ ≤ L ^ 4 := hbaba_L1.2.trans (by
  have h1 := mul_le_mul hb_L haba_L (integral_nonneg fun _ => norm_nonneg _) hL_nn; linarith)
 have hbaba_M : ∀ ξ : R3, w k ξ * ‖conv b (conv a (conv b a)) ξ‖ ≤ 4 * (2 : ℝ) ^ (3 * k) * M * L ^ 3 := fun ξ => by
  have h1 := conv_wk_le hb_int haba_L1.1 hb_L haba_L hb_M haba_M hM_nn (by positivity) ξ
  have hp : (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (3 * k) := by rw [← pow_add]; congr 1; omega
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc w k ξ * ‖conv b (conv a (conv b a)) ξ‖ ≤ (2 : ℝ) ^ k * (M * L ^ 3 + L * (3 * (2 : ℝ) ^ (2 * k) * M * L ^ 2)) := h1
   _ = (2 : ℝ) ^ k * (M * L ^ 3) + 3 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * (M * L ^ 3) := by ring
   _ ≤ (2 : ℝ) ^ (3 * k) * (M * L ^ 3) + 3 * (2 : ℝ) ^ (3 * k) * (M * L ^ 3) := by
     rw [hp]; linarith [mul_le_mul_of_nonneg_right h2k_le (mul_nonneg hM_nn (pow_nonneg hL_nn 3))]
   _ = 4 * (2 : ℝ) ^ (3 * k) * M * L ^ 3 := by ring
 -- Step 4: quinticFreq = Mphase (-s) (conv a baba)
 have hq_L1 := conv_L1_le ha_int hbaba_L1.1
 refine ⟨integrable_Mphase hq_L1.1, ?_, fun ξ => ?_⟩
 · simp_rw [quinticFreq, quadKernel, norm_Mphase]
   exact hq_L1.2.trans (by have h1 := mul_le_mul ha_L hbaba_L (integral_nonneg fun _ => norm_nonneg _) hL_nn; linarith)
 · simp_rw [quinticFreq, quadKernel, norm_Mphase]
   have h1 := conv_wk_le ha_int hbaba_L1.1 ha_L hbaba_L ha_M hbaba_M hM_nn (by positivity) ξ
   have hp : (2 : ℝ) ^ k * (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (4 * k) := by rw [← pow_add]; congr 1; omega
   have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (4 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
   calc w k ξ * ‖conv a (conv b (conv a (conv b a))) ξ‖
     ≤ (2 : ℝ) ^ k * (M * L ^ 4 + L * (4 * (2 : ℝ) ^ (3 * k) * M * L ^ 3)) := h1
    _ = (2 : ℝ) ^ k * (M * L ^ 4) + 4 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (3 * k)) * (M * L ^ 4) := by ring
    _ ≤ (2 : ℝ) ^ (4 * k) * (M * L ^ 4) + 4 * (2 : ℝ) ^ (4 * k) * (M * L ^ 4) := by
      rw [hp]; linarith [mul_le_mul_of_nonneg_right h2k_le (mul_nonneg hM_nn (pow_nonneg hL_nn 4))]
    _ = 5 * (2 : ℝ) ^ (4 * k) * M * L ^ 4 := by ring

lemma exp_neg_mul_integral_exp_le {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
  Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, Real.exp (lam * |s|) ≤ 1 / lam := by
 rcases le_total 0 t with ht | ht
 · rw [abs_of_nonneg ht, Set.uIoc_of_le ht, ← intervalIntegral.integral_of_le ht]
   have heq : ∫ s in (0 : ℝ)..t, Real.exp (lam * |s|) = ∫ s in (0 : ℝ)..t, Real.exp (lam * s) :=
    intervalIntegral.integral_congr fun s hs => by rw [Set.uIcc_of_le ht] at hs; rw [abs_of_nonneg hs.1]
   have hftc : ∫ s in (0 : ℝ)..t, Real.exp (lam * s) = (Real.exp (lam * t) - 1) / lam := by
    have hder : ∀ s : ℝ, HasDerivAt (fun r : ℝ => Real.exp (lam * r) / lam) (Real.exp (lam * s)) s := fun s => by
     have h1 : HasDerivAt (fun r : ℝ => lam * r) lam s := by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul lam
     have h2 := h1.exp.div_const lam
     refine h2.congr_deriv ?_; field_simp [hlam.ne']
    have hc : Continuous (fun s : ℝ => Real.exp (lam * s)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) (hc.intervalIntegrable 0 t)
    simpa only [mul_zero, Real.exp_zero, sub_div] using h
   rw [heq, hftc]
   have h1 : Real.exp (-lam * t) * ((Real.exp (lam * t) - 1) / lam) = (1 - Real.exp (-lam * t)) / lam := by
    rw [mul_div_assoc', mul_sub, mul_one, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero]
   rw [h1]
   exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * t)]) hlam.le
 · rw [abs_of_nonpos ht, Set.uIoc_of_ge ht, ← intervalIntegral.integral_of_le ht]
   have heq : ∫ s in t..(0 : ℝ), Real.exp (lam * |s|) = ∫ s in t..(0 : ℝ), Real.exp (-lam * s) :=
    intervalIntegral.integral_congr fun s hs => by rw [Set.uIcc_of_le ht] at hs; rw [abs_of_nonpos hs.2]; ring_nf
   have hftc : ∫ s in t..(0 : ℝ), Real.exp (-lam * s) = (Real.exp (-lam * t) - 1) / lam := by
    have hder : ∀ s : ℝ, HasDerivAt (fun r : ℝ => -Real.exp (-lam * r) / lam) (Real.exp (-lam * s)) s := fun s => by
     have h1 : HasDerivAt (fun r : ℝ => -lam * r) (-lam) s := by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-lam)
     have h2 := h1.exp.neg.div_const lam
     refine h2.congr_deriv ?_; field_simp [hlam.ne']
    have hc : Continuous (fun s : ℝ => Real.exp (-lam * s)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) (hc.intervalIntegrable t 0)
    rw [h]; simp only [mul_zero, Real.exp_zero]; ring
   rw [heq, hftc]
   have h1 : Real.exp (-lam * -t) * ((Real.exp (-lam * t) - 1) / lam) = (1 - Real.exp (lam * t)) / lam := by
    rw [mul_div_assoc', mul_sub, mul_one, ← Real.exp_add, show -lam * -t + -lam * t = 0 by ring, Real.exp_zero, show -lam * -t = lam * t by ring]
   rw [h1]
   exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (lam * t)]) hlam.le

lemma integral_mul_exp_abs_eq {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
  ∫ s in uIoc (0 : ℝ) t, μ * Real.exp (μ * |s|) = Real.exp (μ * |t|) - 1 := by
 rcases le_total 0 t with ht | ht
 · rw [abs_of_nonneg ht, Set.uIoc_of_le ht, ← intervalIntegral.integral_of_le ht]
   have heq : ∫ s in (0 : ℝ)..t, μ * Real.exp (μ * |s|) = ∫ s in (0 : ℝ)..t, μ * Real.exp (μ * s) :=
    intervalIntegral.integral_congr fun s hs => by rw [Set.uIcc_of_le ht] at hs; rw [abs_of_nonneg hs.1]
   have hder : ∀ s : ℝ, HasDerivAt (fun r : ℝ => Real.exp (μ * r)) (μ * Real.exp (μ * s)) s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => μ * r) μ s := by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul μ
    refine h1.exp.congr_deriv ?_; ring
   have hc : Continuous (fun s : ℝ => μ * Real.exp (μ * s)) := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
   rw [heq]; simpa only [mul_zero, Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) (hc.intervalIntegrable 0 t)
 · rw [abs_of_nonpos ht, Set.uIoc_of_ge ht, ← intervalIntegral.integral_of_le ht]
   have heq : ∫ s in t..(0 : ℝ), μ * Real.exp (μ * |s|) = ∫ s in t..(0 : ℝ), μ * Real.exp (-μ * s) :=
    intervalIntegral.integral_congr fun s hs => by rw [Set.uIcc_of_le ht] at hs; rw [abs_of_nonpos hs.2]; ring_nf
   have hder : ∀ s : ℝ, HasDerivAt (fun r : ℝ => -Real.exp (-μ * r)) (μ * Real.exp (-μ * s)) s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => -μ * r) (-μ) s := by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-μ)
    refine h1.exp.neg.congr_deriv ?_; ring
   have hc : Continuous (fun s : ℝ => μ * Real.exp (-μ * s)) := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
   rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) (hc.intervalIntegrable t 0)]
   simp only [mul_zero, Real.exp_zero, neg_mul, neg_neg, sub_neg_eq_add]; ring

lemma conv_diff_bounds {k : ℕ} {u₁ u₂ v₁ v₂ : R3 → ℂ} {Lu Lv Mu Mv Ldu Ldv Du Dv : ℝ}
  (hu₁ : Integrable u₁ volume) (hu₂ : Integrable u₂ volume) (hv₁ : Integrable v₁ volume) (hv₂ : Integrable v₂ volume)
  (hLu : ∫ ξ : R3, ‖u₂ ξ‖ ≤ Lu) (hLv : ∫ ξ : R3, ‖v₁ ξ‖ ≤ Lv)
  (hMu : ∀ ξ : R3, w k ξ * ‖u₂ ξ‖ ≤ Mu) (hMv : ∀ ξ : R3, w k ξ * ‖v₁ ξ‖ ≤ Mv)
  (hLdu : ∫ ξ : R3, ‖u₁ ξ - u₂ ξ‖ ≤ Ldu) (hLdv : ∫ ξ : R3, ‖v₁ ξ - v₂ ξ‖ ≤ Ldv)
  (hDu : ∀ ξ : R3, w k ξ * ‖u₁ ξ - u₂ ξ‖ ≤ Du) (hDv : ∀ ξ : R3, w k ξ * ‖v₁ ξ - v₂ ξ‖ ≤ Dv)
  (hMu_nn : 0 ≤ Mu) (hMv_nn : 0 ≤ Mv) (hDu_nn : 0 ≤ Du) (hDv_nn : 0 ≤ Dv) :
  (∫ ξ : R3, ‖conv u₁ v₁ ξ - conv u₂ v₂ ξ‖ ≤ Ldu * Lv + Lu * Ldv) ∧
  (∀ ξ : R3, w k ξ * ‖conv u₁ v₁ ξ - conv u₂ v₂ ξ‖ ≤ (2 : ℝ) ^ k * (Du * Lv + Ldu * Mv + Mu * Ldv + Lu * Dv)) := by
 have hsplit : ∀ ξ : R3, conv u₁ v₁ ξ - conv u₂ v₂ ξ =
   conv (fun z => u₁ z - u₂ z) v₁ ξ + conv u₂ (fun z => v₁ z - v₂ z) ξ := fun ξ => by
  have hint_prod : ∀ {f h : R3 → ℂ}, Integrable f volume → Integrable h volume → (∃ M ≥ 0, ∀ z, ‖f z‖ ≤ M) →
    Integrable (fun η : R3 => f (ξ - η) * h η) volume := fun {f h} hf hh ⟨M, hM, hbd⟩ => by
   have hsub_meas : AEStronglyMeasurable (fun η : R3 => f (ξ - η)) volume := by
    have h1 : (fun η : R3 => f (ξ - η)) = fun η => f (-(η - ξ)) := by ext η; congr 1; abel
    rw [h1]
    exact ((hf.1.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving).comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume ξ).quasiMeasurePreserving)
   refine (hh.norm.const_mul M).mono' (hsub_meas.mul hh.1) (Eventually.of_forall fun η => ?_)
   rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg _)
  have hbd_u2 : ∃ M ≥ 0, ∀ z, ‖u₂ z‖ ≤ M := ⟨Mu, hMu_nn, fun z => by
   have h1 := hMu z; have h2 : 1 * ‖u₂ z‖ ≤ w k z * ‖u₂ z‖ := mul_le_mul_of_nonneg_right (w_ge_one k z) (norm_nonneg _); linarith⟩
  have hbd_u1 : ∃ M ≥ 0, ∀ z, ‖u₁ z‖ ≤ M := ⟨Du + Mu, by linarith, fun z => by
   have h1 := hDu z; have h2 := hMu z
   have h3 : 1 * ‖u₁ z - u₂ z‖ ≤ w k z * ‖u₁ z - u₂ z‖ := mul_le_mul_of_nonneg_right (w_ge_one k z) (norm_nonneg _)
   have h4 : 1 * ‖u₂ z‖ ≤ w k z * ‖u₂ z‖ := mul_le_mul_of_nonneg_right (w_ge_one k z) (norm_nonneg _)
   linarith [norm_le_insert' (u₁ z) (u₂ z)]⟩
  have h1 := conv_sub_left u₁ u₂ v₁ (hint_prod hu₁ hv₁ hbd_u1) (hint_prod hu₂ hv₁ hbd_u2)
  have h2 := conv_sub_right u₂ v₁ v₂ (hint_prod hu₂ hv₁ hbd_u2) (hint_prod hu₂ hv₂ hbd_u2)
  linear_combination h1 + h2
 have hL1_1 := conv_L1_le (hu₁.sub hu₂) hv₁
 have hL1_2 := conv_L1_le hu₂ (hv₁.sub hv₂)
 refine ⟨?_, fun ξ => ?_⟩
 · calc ∫ ξ : R3, ‖conv u₁ v₁ ξ - conv u₂ v₂ ξ‖
    _ ≤ ∫ ξ : R3, (‖conv (fun z => u₁ z - u₂ z) v₁ ξ‖ + ‖conv u₂ (fun z => v₁ z - v₂ z) ξ‖) := by
       refine integral_mono (((conv_L1_le hu₁ hv₁).1.sub (conv_L1_le hu₂ hv₂).1).norm) (hL1_1.1.norm.add hL1_2.1.norm) fun ξ => ?_
       rw [hsplit ξ]; exact norm_add_le _ _
    _ = (∫ ξ : R3, ‖conv (fun z => u₁ z - u₂ z) v₁ ξ‖) + (∫ ξ : R3, ‖conv u₂ (fun z => v₁ z - v₂ z) ξ‖) := integral_add hL1_1.1.norm hL1_2.1.norm
    _ ≤ (∫ ξ : R3, ‖u₁ ξ - u₂ ξ‖) * (∫ ξ : R3, ‖v₁ ξ‖) + (∫ ξ : R3, ‖u₂ ξ‖) * (∫ ξ : R3, ‖v₁ ξ - v₂ ξ‖) := add_le_add hL1_1.2 hL1_2.2
    _ ≤ Ldu * Lv + Lu * Ldv := add_le_add
       (mul_le_mul hLdu hLv (integral_nonneg fun _ => norm_nonneg _) (le_trans (integral_nonneg fun _ => norm_nonneg _) hLdu))
       (mul_le_mul hLu hLdv (integral_nonneg fun _ => norm_nonneg _) (le_trans (integral_nonneg fun _ => norm_nonneg _) hLu))
 · have h1 := conv_wk_le (hu₁.sub hu₂) hv₁ hLdu hLv hDu hMv hDu_nn hMv_nn ξ
   have h2 := conv_wk_le hu₂ (hv₁.sub hv₂) hLu hLdv hMu hDv hMu_nn hDv_nn ξ
   calc w k ξ * ‖conv u₁ v₁ ξ - conv u₂ v₂ ξ‖
     ≤ w k ξ * (‖conv (fun z => u₁ z - u₂ z) v₁ ξ‖ + ‖conv u₂ (fun z => v₁ z - v₂ z) ξ‖) :=
       mul_le_mul_of_nonneg_left (by rw [hsplit ξ]; exact norm_add_le _ _) (w_nonneg k ξ)
    _ = w k ξ * ‖conv (fun z => u₁ z - u₂ z) v₁ ξ‖ + w k ξ * ‖conv u₂ (fun z => v₁ z - v₂ z) ξ‖ := by ring
    _ ≤ (2 : ℝ) ^ k * (Du * Lv + Ldu * Mv) + (2 : ℝ) ^ k * (Mu * Ldv + Lu * Dv) := add_le_add h1 h2
    _ = (2 : ℝ) ^ k * (Du * Lv + Ldu * Mv + Mu * Ldv + Lu * Dv) := by ring

lemma quinticFreq_diff_wk_le {k : ℕ} {s : ℝ} {f₁ f₂ : R3 → ℂ} {L M Ld D : ℝ}
  (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
  (hL_nn : 0 ≤ L) (hM_nn : 0 ≤ M) (hLd_nn : 0 ≤ Ld) (hD_nn : 0 ≤ D)
  (hL₁ : ∫ ξ : R3, ‖f₁ ξ‖ ≤ L) (hL₂ : ∫ ξ : R3, ‖f₂ ξ‖ ≤ L)
  (hM₁ : ∀ ξ : R3, w k ξ * ‖f₁ ξ‖ ≤ M) (hM₂ : ∀ ξ : R3, w k ξ * ‖f₂ ξ‖ ≤ M)
  (hLd : ∫ ξ : R3, ‖f₁ ξ - f₂ ξ‖ ≤ Ld) (hD : ∀ ξ : R3, w k ξ * ‖f₁ ξ - f₂ ξ‖ ≤ D) (ξ : R3) :
  w k ξ * ‖quinticFreq s f₁ ξ - quinticFreq s f₂ ξ‖ ≤
    (2 : ℝ) ^ (4 * k) * (5 * D * L ^ 4 + 20 * M * L ^ 3 * Ld) := by
 set a₁ := Mphase s f₁; set a₂ := Mphase s f₂
 set b₁ := conjFlip a₁; set b₂ := conjFlip a₂
 have ha₁ : Integrable a₁ volume := integrable_Mphase hf₁
 have ha₂ : Integrable a₂ volume := integrable_Mphase hf₂
 have hb₁ : Integrable b₁ volume := integrable_conjFlip ha₁
 have hb₂ : Integrable b₂ volume := integrable_conjFlip ha₂
 have ha₁L : ∫ z : R3, ‖a₁ z‖ ≤ L := by simpa only [a₁, norm_Mphase] using hL₁
 have ha₂L : ∫ z : R3, ‖a₂ z‖ ≤ L := by simpa only [a₂, norm_Mphase] using hL₂
 have hb₁L : ∫ z : R3, ‖b₁ z‖ ≤ L := by rw [integral_norm_conjFlip]; exact ha₁L
 have hb₂L : ∫ z : R3, ‖b₂ z‖ ≤ L := by rw [integral_norm_conjFlip]; exact ha₂L
 have ha₁M : ∀ z, w k z * ‖a₁ z‖ ≤ M := fun z => by simpa only [a₁, norm_Mphase] using hM₁ z
 have ha₂M : ∀ z, w k z * ‖a₂ z‖ ≤ M := fun z => by simpa only [a₂, norm_Mphase] using hM₂ z
 have hb₁M : ∀ z, w k z * ‖b₁ z‖ ≤ M := fun z => by dsimp only [b₁]; rw [norm_conjFlip, ← w_neg k z]; exact ha₁M (-z)
 have hb₂M : ∀ z, w k z * ‖b₂ z‖ ≤ M := fun z => by dsimp only [b₂]; rw [norm_conjFlip, ← w_neg k z]; exact ha₂M (-z)
 have hdaL : ∫ z : R3, ‖a₁ z - a₂ z‖ ≤ Ld := by
  have heq : (fun z : R3 => ‖a₁ z - a₂ z‖) = fun z => ‖f₁ z - f₂ z‖ := funext fun z => by
   dsimp only [a₁, a₂, Mphase]; rw [← mul_sub, norm_mul, norm_phase, one_mul]
  rw [heq]; exact hLd
 have hdaD : ∀ z, w k z * ‖a₁ z - a₂ z‖ ≤ D := fun z => by
  have heq : ‖a₁ z - a₂ z‖ = ‖f₁ z - f₂ z‖ := by dsimp only [a₁, a₂, Mphase]; rw [← mul_sub, norm_mul, norm_phase, one_mul]
  rw [heq]; exact hD z
 have hdbL : ∫ z : R3, ‖b₁ z - b₂ z‖ ≤ Ld := by
  have heq : (fun z : R3 => ‖b₁ z - b₂ z‖) = fun z => ‖a₁ (-z) - a₂ (-z)‖ := funext fun z => by
   dsimp only [b₁, b₂, conjFlip]; rw [← map_sub, Complex.norm_conj]
  rw [heq, MeasureTheory.integral_neg_eq_self (fun z => ‖a₁ z - a₂ z‖) volume]; exact hdaL
 have hdbD : ∀ z, w k z * ‖b₁ z - b₂ z‖ ≤ D := fun z => by
  have heq : ‖b₁ z - b₂ z‖ = ‖a₁ (-z) - a₂ (-z)‖ := by dsimp only [b₁, b₂, conjFlip]; rw [← map_sub, Complex.norm_conj]
  rw [heq, ← w_neg k z]; exact hdaD (-z)
 have hba₁_int := (conv_L1_le hb₁ ha₁).1
 have hba₂_int := (conv_L1_le hb₂ ha₂).1
 have hba₁_L : ∫ z : R3, ‖conv b₁ a₁ z‖ ≤ L ^ 2 := (conv_L1_le hb₁ ha₁).2.trans (by
  have := mul_le_mul hb₁L ha₁L (integral_nonneg fun _ => norm_nonneg _) hL_nn; linarith)
 have hba₁_M : ∀ z, w k z * ‖conv b₁ a₁ z‖ ≤ 2 * (2 : ℝ) ^ k * M * L := fun z =>
  (conv_wk_le hb₁ ha₁ hb₁L ha₁L hb₁M ha₁M hM_nn hM_nn z).trans_eq (by ring)
 have hd1 := conv_diff_bounds hb₁ hb₂ ha₁ ha₂ hb₂L ha₁L hb₂M ha₁M hdbL hdaL hdbD hdaD hM_nn hM_nn hD_nn hD_nn
 have hd1_L : ∫ z : R3, ‖conv b₁ a₁ z - conv b₂ a₂ z‖ ≤ 2 * L * Ld := hd1.1.trans_eq (by ring)
 have hd1_D : ∀ z, w k z * ‖conv b₁ a₁ z - conv b₂ a₂ z‖ ≤ (2 : ℝ) ^ k * (2 * D * L + 2 * M * Ld) := fun z =>
  (hd1.2 z).trans_eq (by ring)
 have haba₁_int := (conv_L1_le ha₁ hba₁_int).1
 have haba₂_int := (conv_L1_le ha₂ hba₂_int).1
 have haba₁_L : ∫ z : R3, ‖conv a₁ (conv b₁ a₁) z‖ ≤ L ^ 3 := (conv_L1_le ha₁ hba₁_int).2.trans (by
  have := mul_le_mul ha₁L hba₁_L (integral_nonneg fun _ => norm_nonneg _) hL_nn; linarith)
 have haba₁_M : ∀ z, w k z * ‖conv a₁ (conv b₁ a₁) z‖ ≤ 3 * (2 : ℝ) ^ (2 * k) * M * L ^ 2 := fun z => by
  have h1 := conv_wk_le ha₁ hba₁_int ha₁L hba₁_L ha₁M hba₁_M hM_nn (by positivity) z
  have hp : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
  have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ (2 : ℝ) ^ k * (M * L ^ 2) + 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (M * L ^ 2) := h1.trans_eq (by ring)
   _ ≤ (2 : ℝ) ^ (2 * k) * (M * L ^ 2) + 2 * (2 : ℝ) ^ (2 * k) * (M * L ^ 2) := by
     rw [hp]; linarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hM_nn (sq_nonneg L))]
   _ = 3 * (2 : ℝ) ^ (2 * k) * M * L ^ 2 := by ring
 have hd2 := conv_diff_bounds ha₁ ha₂ hba₁_int hba₂_int ha₂L hba₁_L ha₂M hba₁_M hdaL hd1_L hdaD hd1_D hM_nn (by positivity) hD_nn (by positivity)
 have hd2_L : ∫ z : R3, ‖conv a₁ (conv b₁ a₁) z - conv a₂ (conv b₂ a₂) z‖ ≤ 3 * L ^ 2 * Ld := hd2.1.trans_eq (by ring)
 have hd2_D : ∀ z, w k z * ‖conv a₁ (conv b₁ a₁) z - conv a₂ (conv b₂ a₂) z‖ ≤ (2 : ℝ) ^ (2 * k) * (3 * D * L ^ 2 + 6 * M * L * Ld) := fun z => by
  have hp : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
  have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 := hd2.2 z
  calc _ ≤ (2 : ℝ) ^ k * (D * L ^ 2 + 2 * M * L * Ld) + ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (2 * D * L ^ 2 + 4 * M * L * Ld) := h1.trans_eq (by ring)
   _ ≤ (2 : ℝ) ^ (2 * k) * (D * L ^ 2 + 2 * M * L * Ld) + (2 : ℝ) ^ (2 * k) * (2 * D * L ^ 2 + 4 * M * L * Ld) := by
     rw [hp]; linarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ D * L ^ 2 + 2 * M * L * Ld)]
   _ = (2 : ℝ) ^ (2 * k) * (3 * D * L ^ 2 + 6 * M * L * Ld) := by ring
 have hbaba₁_int := (conv_L1_le hb₁ haba₁_int).1
 have hbaba₂_int := (conv_L1_le hb₂ haba₂_int).1
 have hbaba₁_L : ∫ z : R3, ‖conv b₁ (conv a₁ (conv b₁ a₁)) z‖ ≤ L ^ 4 := (conv_L1_le hb₁ haba₁_int).2.trans (by
  have := mul_le_mul hb₁L haba₁_L (integral_nonneg fun _ => norm_nonneg _) hL_nn; linarith)
 have hbaba₁_M : ∀ z, w k z * ‖conv b₁ (conv a₁ (conv b₁ a₁)) z‖ ≤ 4 * (2 : ℝ) ^ (3 * k) * M * L ^ 3 := fun z => by
  have h1 := conv_wk_le hb₁ haba₁_int hb₁L haba₁_L hb₁M haba₁_M hM_nn (by positivity) z
  have hp : (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (3 * k) := by rw [← pow_add]; congr 1; omega
  have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ (2 : ℝ) ^ k * (M * L ^ 3) + 3 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * (M * L ^ 3) := h1.trans_eq (by ring)
   _ ≤ (2 : ℝ) ^ (3 * k) * (M * L ^ 3) + 3 * (2 : ℝ) ^ (3 * k) * (M * L ^ 3) := by
     rw [hp]; linarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hM_nn (pow_nonneg hL_nn 3))]
   _ = 4 * (2 : ℝ) ^ (3 * k) * M * L ^ 3 := by ring
 have hd3 := conv_diff_bounds hb₁ hb₂ haba₁_int haba₂_int hb₂L haba₁_L hb₂M haba₁_M hdbL hd2_L hdbD hd2_D hM_nn (by positivity) hD_nn (by positivity)
 have hd3_L : ∫ z : R3, ‖conv b₁ (conv a₁ (conv b₁ a₁)) z - conv b₂ (conv a₂ (conv b₂ a₂)) z‖ ≤ 4 * L ^ 3 * Ld := hd3.1.trans_eq (by ring)
 have hd3_D : ∀ z, w k z * ‖conv b₁ (conv a₁ (conv b₁ a₁)) z - conv b₂ (conv a₂ (conv b₂ a₂)) z‖ ≤ (2 : ℝ) ^ (3 * k) * (4 * D * L ^ 3 + 12 * M * L ^ 2 * Ld) := fun z => by
  have hp : (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (3 * k) := by rw [← pow_add]; congr 1; omega
  have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 := hd3.2 z
  calc _ ≤ (2 : ℝ) ^ k * (D * L ^ 3 + 3 * M * L ^ 2 * Ld) + ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * (3 * D * L ^ 3 + 9 * M * L ^ 2 * Ld) := h1.trans_eq (by ring)
   _ ≤ (2 : ℝ) ^ (3 * k) * (D * L ^ 3 + 3 * M * L ^ 2 * Ld) + (2 : ℝ) ^ (3 * k) * (3 * D * L ^ 3 + 9 * M * L ^ 2 * Ld) := by
     rw [hp]; linarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ D * L ^ 3 + 3 * M * L ^ 2 * Ld)]
   _ = (2 : ℝ) ^ (3 * k) * (4 * D * L ^ 3 + 12 * M * L ^ 2 * Ld) := by ring
 have hd4 := conv_diff_bounds ha₁ ha₂ hbaba₁_int hbaba₂_int ha₂L hbaba₁_L ha₂M hbaba₁_M hdaL hd3_L hdaD hd3_D hM_nn (by positivity) hD_nn (by positivity)
 have heq_norm : ‖quinticFreq s f₁ ξ - quinticFreq s f₂ ξ‖ = ‖conv a₁ (conv b₁ (conv a₁ (conv b₁ a₁))) ξ - conv a₂ (conv b₂ (conv a₂ (conv b₂ a₂))) ξ‖ := by
  dsimp only [quinticFreq, quadKernel, Mphase, a₁, a₂, b₁, b₂]; rw [← mul_sub, norm_mul, norm_phase, one_mul]
 rw [heq_norm]
 have hp : (2 : ℝ) ^ k * (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (4 * k) := by rw [← pow_add]; congr 1; omega
 have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (4 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
 have h1 := hd4.2 ξ
 calc _ ≤ (2 : ℝ) ^ k * (D * L ^ 4 + 4 * M * L ^ 3 * Ld) + ((2 : ℝ) ^ k * (2 : ℝ) ^ (3 * k)) * (4 * D * L ^ 4 + 16 * M * L ^ 3 * Ld) := h1.trans_eq (by ring)
  _ ≤ (2 : ℝ) ^ (4 * k) * (D * L ^ 4 + 4 * M * L ^ 3 * Ld) + (2 : ℝ) ^ (4 * k) * (4 * D * L ^ 4 + 16 * M * L ^ 3 * Ld) := by
    rw [hp]; linarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ D * L ^ 4 + 4 * M * L ^ 3 * Ld)]
  _ = (2 : ℝ) ^ (4 * k) * (5 * D * L ^ 4 + 20 * M * L ^ 3 * Ld) := by ring

lemma banach_fixed_point_closed {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {S : Set E} (hS_cl : IsClosed S) {x₀ : E} (hx₀ : x₀ ∈ S)
  {Φ : E → E} (hΦ_mem : ∀ x ∈ S, Φ x ∈ S)
  (hΦ_lip : ∀ x ∈ S, ∀ y ∈ S, ‖Φ x - Φ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
  ∃ x ∈ S, Φ x = x ∧ ∀ y ∈ S, Φ y = y → y = x := by
 let u : ℕ → E := fun n => Φ^[n] x₀
 have hu_mem : ∀ n : ℕ, u n ∈ S := fun n => by
  induction n with
  | zero => exact hx₀
  | succ n ih => change Φ^[n + 1] x₀ ∈ S; rw [Function.iterate_succ_apply']; exact hΦ_mem (u n) ih
 have hu_dist : ∀ n : ℕ, dist (u n) (u (n + 1)) ≤ ‖x₀ - Φ x₀‖ * (1 / 2 : ℝ) ^ n := fun n => by
  induction n with
  | zero => simp [u, dist_eq_norm]
  | succ n ih =>
    have hstep : u (n + 1) = Φ (u n) := Function.iterate_succ_apply' Φ n x₀
    have hstep2 : u (n + 2) = Φ (u (n + 1)) := Function.iterate_succ_apply' Φ (n + 1) x₀
    rw [dist_eq_norm, hstep, hstep2]
    calc ‖Φ (u n) - Φ (u (n + 1))‖ ≤ (1 / 2 : ℝ) * ‖u n - u (n + 1)‖ := hΦ_lip _ (hu_mem n) _ (hu_mem (n + 1))
     _ ≤ (1 / 2 : ℝ) * (‖x₀ - Φ x₀‖ * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm] at ih) (by norm_num)
     _ = ‖x₀ - Φ x₀‖ * (1 / 2 : ℝ) ^ (n + 1) := by ring
 have hcauchy : CauchySeq u := cauchySeq_of_le_geometric (1 / 2) ‖x₀ - Φ x₀‖ (by norm_num) hu_dist
 obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
 have hx_mem : x ∈ S := hS_cl.mem_of_tendsto hx (Eventually.of_forall hu_mem)
 have hΦx : Φ x = x := by
  have h1 : Tendsto (fun n => u (n + 1)) atTop (𝓝 (Φ x)) := by
   rw [Metric.tendsto_atTop]; intro ε hε
   obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hx) ε hε
   refine ⟨N, fun n hn => ?_⟩
   have hstep : u (n + 1) = Φ (u n) := Function.iterate_succ_apply' Φ n x₀
   rw [dist_eq_norm, hstep]
   have hle := hΦ_lip (u n) (hu_mem n) x hx_mem
   have hlt : ‖u n - x‖ < ε := by simpa only [dist_eq_norm] using hN n hn
   linarith [norm_nonneg (u n - x)]
  exact tendsto_nhds_unique h1 (hx.comp (tendsto_add_atTop_nat 1))
 refine ⟨x, hx_mem, hΦx, fun y hy hΦy => ?_⟩
 have hle : ‖y - x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ := by
  calc ‖y - x‖ = ‖Φ y - Φ x‖ := by rw [hΦy, hΦx]
   _ ≤ (1 / 2 : ℝ) * ‖y - x‖ := hΦ_lip y hy x hx_mem
 have hz : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
 exact sub_eq_zero.mp (norm_eq_zero.mp hz)

lemma continuousOn_intervalIntegral_param {L : ℝ} (hL : 0 < L) {F : ℝ → R3 → ℂ}
  (hF_c : ContinuousOn (Function.uncurry F) (Icc (-L) L ×ˢ univ)) :
  ContinuousOn (fun p : ℝ × R3 => ∫ s in (0 : ℝ)..p.1, F s p.2) (Icc (-L) L ×ˢ univ) := by
 intro p hp
 rw [Metric.continuousWithinAt_iff]
 intro ε hε
 have hK : IsCompact (Icc (-L) L ×ˢ Metric.closedBall p.2 1) := isCompact_Icc.prod (isCompact_closedBall p.2 1)
 obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF_c.mono (Set.prod_mono Subset.rfl (subset_univ _)))
 set M' : ℝ := max M 0 + 1
 have hM'_pos : 0 < M' := by dsimp only [M']; linarith [le_max_right M 0]
 have huc : UniformContinuousOn (Function.uncurry F) (Icc (-L) L ×ˢ Metric.closedBall p.2 1) :=
  hK.uniformContinuousOn_of_continuous (hF_c.mono (Set.prod_mono Subset.rfl (subset_univ _)))
 obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (L + 1))) (by positivity)
 set δ : ℝ := min (min (1 / 2) (δ₁ / 2)) (ε / (2 * M'))
 refine ⟨δ, by dsimp only [δ]; positivity, fun q hq hdist => ?_⟩
 rw [Prod.dist_eq] at hdist
 have hq_t : |q.1 - p.1| < δ := (le_max_left _ _).trans_lt (by simpa only [Real.dist_eq] using hdist)
 have hq_x : ‖q.2 - p.2‖ < δ := (le_max_right _ _).trans_lt (by simpa only [dist_eq_norm] using hdist)
 have hq_ball : q.2 ∈ Metric.closedBall p.2 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm]; linarith [min_le_left (1 / 2) (δ₁ / 2), min_le_left (min (1 / 2) (δ₁ / 2)) (ε / (2 * M'))]
 have hi_qp : IntervalIntegrable (fun s => F s q.2) volume 0 p.1 := by
  have h1 : ContinuousOn (fun s : ℝ => F s q.2) (Icc (-L) L) :=
   (hF_c.comp (continuousOn_id.prodMk (continuousOn_const (c := q.2))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl
  exact (h1.mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ hp.1)).intervalIntegrable
 have hi_p1 : IntervalIntegrable (fun s => F s q.2) volume p.1 q.1 := by
  have h1 : ContinuousOn (fun s : ℝ => F s q.2) (Icc (-L) L) :=
   (hF_c.comp (continuousOn_id.prodMk (continuousOn_const (c := q.2))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl
  exact (h1.mono (Set.uIcc_subset_Icc hp.1 hq.1)).intervalIntegrable
 have hi_p : IntervalIntegrable (fun s => F s p.2) volume 0 p.1 := by
  have h1 : ContinuousOn (fun s : ℝ => F s p.2) (Icc (-L) L) :=
   (hF_c.comp (continuousOn_id.prodMk (continuousOn_const (c := p.2))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl
  exact (h1.mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ hp.1)).intervalIntegrable
 have hsplit : (∫ s in (0 : ℝ)..q.1, F s q.2) - (∫ s in (0 : ℝ)..p.1, F s p.2) =
   (∫ s in p.1..q.1, F s q.2) + (∫ s in (0 : ℝ)..p.1, (F s q.2 - F s p.2)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_qp hi_p1, intervalIntegral.integral_sub hi_qp hi_p]; ring
 rw [dist_eq_norm, hsplit]
 have ht1 : ‖∫ s in p.1..q.1, F s q.2‖ ≤ M' * |q.1 - p.1| := by
  exact intervalIntegral.norm_integral_le_of_norm_le_const (a := p.1) (b := q.1) (f := fun s => F s q.2) (C := M') fun s hs => by
   have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc hp.1 hq.1 (Set.uIoc_subset_uIcc hs)
   have hMs : ‖F s q.2‖ ≤ M := hM (s, q.2) ⟨hs_icc, hq_ball⟩
   dsimp only [M']; linarith [le_max_left M 0]
 have ht2 : ‖∫ s in (0 : ℝ)..p.1, (F s q.2 - F s p.2)‖ ≤ (ε / (2 * (L + 1))) * |p.1| := by
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p.1) (f := fun s => F s q.2 - F s p.2) (C := ε / (2 * (L + 1))) fun s hs => by
   have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ hp.1 (Set.uIoc_subset_uIcc hs)
   have hpair_dist : dist (s, q.2) (s, p.2) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
    linarith [min_le_right (1 / 2) (δ₁ / 2), min_le_left (min (1 / 2) (δ₁ / 2)) (ε / (2 * M'))]
   have h1 := hδ₁ (s, q.2) ⟨hs_icc, hq_ball⟩ (s, p.2) ⟨hs_icc, Metric.mem_closedBall_self zero_le_one⟩ hpair_dist
   rw [dist_eq_norm] at h1; exact h1.le
  simpa only [sub_zero] using hbd
 have h1_lt : M' * |q.1 - p.1| < ε / 2 := by
  have hle_d : δ ≤ ε / (2 * M') := min_le_right _ _
  calc M' * |q.1 - p.1| < M' * δ := mul_lt_mul_of_pos_left hq_t hM'_pos
   _ ≤ M' * (ε / (2 * M')) := mul_le_mul_of_nonneg_left hle_d hM'_pos.le
   _ = ε / 2 := by field_simp [hM'_pos.ne']
 have h2_le : (ε / (2 * (L + 1))) * |p.1| ≤ ε / 2 := by
  have hp_abs : |p.1| ≤ L + 1 := (abs_le.mpr hp.1).trans (by linarith)
  calc (ε / (2 * (L + 1))) * |p.1| ≤ (ε / (2 * (L + 1))) * (L + 1) := mul_le_mul_of_nonneg_left hp_abs (by positivity)
   _ = ε / 2 := by field_simp [(by linarith : L + 1 ≠ 0)]
 exact (norm_add_le _ _).trans_lt (by linarith)

lemma quinticFreq_continuous_param {L : ℝ} {f : ℝ → R3 → ℂ} {M : ℝ}
  (hf_c : ContinuousOn (Function.uncurry f) (Icc (-L) L ×ˢ univ))
  (hf_bd : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖f t ξ‖ ≤ M) :
  ContinuousOn (fun p : ℝ × R3 => quinticFreq p.1 (f p.1) p.2) (Icc (-L) L ×ˢ univ) := by
 set M' : ℝ := max M 0
 have ha_c : ContinuousOn (Function.uncurry (fun t => Mphase t (f t))) (Icc (-L) L ×ˢ univ) :=
  (continuous_phase.continuousOn.mul hf_c).congr fun _ _ => rfl
 have hb_c : ContinuousOn (Function.uncurry (fun t => conjFlip (Mphase t (f t)))) (Icc (-L) L ×ˢ univ) := by
  have hneg : ContinuousOn (fun p : ℝ × R3 => (p.1, -p.2)) (Icc (-L) L ×ˢ univ) := continuousOn_fst.prodMk continuousOn_snd.neg
  exact (Complex.conjCLE.continuous.comp_continuousOn ((ha_c.comp hneg (fun p hp => ⟨hp.1, trivial⟩)).congr fun _ _ => rfl)).congr fun _ _ => rfl
 have ha_bd : ∀ t ∈ Icc (-L) L, ∀ ξ, w 4 ξ * ‖Mphase t (f t) ξ‖ ≤ M' := fun t ht ξ => by
  rw [norm_Mphase]; exact (hf_bd t ht ξ).trans (le_max_left _ _)
 have hb_bd : ∀ t ∈ Icc (-L) L, ∀ ξ, w 4 ξ * ‖conjFlip (Mphase t (f t)) ξ‖ ≤ M' := fun t ht ξ => by
  rw [norm_conjFlip, ← w_neg 4 ξ]; exact ha_bd t ht (-ξ)
 have ha_int : ∀ t ∈ Icc (-L) L, Integrable (Mphase t (f t)) volume := fun t ht =>
  integrable_of_wk_bound le_rfl (continuousOn_univ.mp ((ha_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (ha_bd t ht)
 have hb_int : ∀ t ∈ Icc (-L) L, Integrable (conjFlip (Mphase t (f t))) volume := fun t ht => integrable_conjFlip (ha_int t ht)
 have ha_L : ∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖Mphase t (f t) ξ‖ ≤ I₄ * M' := fun t ht =>
  integral_norm_le_I₄_mul le_rfl (le_max_right _ _) (ha_int t ht).1 (ha_bd t ht)
 have hb_L : ∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖conjFlip (Mphase t (f t)) ξ‖ ≤ I₄ * M' := fun t ht => by
  rw [integral_norm_conjFlip]; exact ha_L t ht
 have hba_c : ContinuousOn (Function.uncurry (fun t => conv (conjFlip (Mphase t (f t))) (Mphase t (f t)))) (Icc (-L) L ×ˢ univ) :=
  (conv_continuous_param hb_c ha_c hb_bd ha_bd).congr fun _ _ => rfl
 have hba_bd : ∀ t ∈ Icc (-L) L, ∀ ξ, w 4 ξ * ‖conv (conjFlip (Mphase t (f t))) (Mphase t (f t)) ξ‖ ≤ 32 * M' * (I₄ * M') := fun t ht ξ =>
  (conv_wk_le (hb_int t ht) (ha_int t ht) (hb_L t ht) (ha_L t ht) (hb_bd t ht) (ha_bd t ht) (le_max_right _ _) (le_max_right _ _) ξ).trans_eq (by ring)
 have haba_c : ContinuousOn (Function.uncurry (fun t => conv (Mphase t (f t)) (conv (conjFlip (Mphase t (f t))) (Mphase t (f t))))) (Icc (-L) L ×ˢ univ) :=
  (conv_continuous_param ha_c hba_c ha_bd hba_bd).congr fun _ _ => rfl
 have haba_bd : ∀ t ∈ Icc (-L) L, ∀ ξ, w 4 ξ * ‖conv (Mphase t (f t)) (conv (conjFlip (Mphase t (f t))) (Mphase t (f t))) ξ‖ ≤
   16 * (M' * (I₄ * M') ^ 2 + (I₄ * M') * (32 * M' * (I₄ * M'))) := fun t ht ξ => by
  have h1 := conv_L1_le (hb_int t ht) (ha_int t ht)
  have hba_L : ∫ z : R3, ‖conv (conjFlip (Mphase t (f t))) (Mphase t (f t)) z‖ ≤ (I₄ * M') ^ 2 := h1.2.trans (by
   have := mul_le_mul (hb_L t ht) (ha_L t ht) (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg I₄_pos.le (le_max_right _ _)); linarith)
  exact (conv_wk_le (ha_int t ht) h1.1 (ha_L t ht) hba_L (ha_bd t ht) (hba_bd t ht) (le_max_right _ _) (by have := I₄_pos; positivity) ξ).trans_eq (by ring)
 have hbaba_c : ContinuousOn (Function.uncurry (fun t => quadKernel t (f t))) (Icc (-L) L ×ˢ univ) :=
  (conv_continuous_param hb_c haba_c hb_bd haba_bd).congr fun _ _ => rfl
 have hbaba_bd : ∀ t ∈ Icc (-L) L, ∀ ξ, w 4 ξ * ‖quadKernel t (f t) ξ‖ ≤
   16 * (M' * (I₄ * M') ^ 3 + (I₄ * M') * (16 * (M' * (I₄ * M') ^ 2 + (I₄ * M') * (32 * M' * (I₄ * M'))))) := fun t ht ξ => by
  have h1 := conv_L1_le (hb_int t ht) (ha_int t ht)
  have h2 := conv_L1_le (ha_int t ht) h1.1
  have haba_L : ∫ z : R3, ‖conv (Mphase t (f t)) (conv (conjFlip (Mphase t (f t))) (Mphase t (f t))) z‖ ≤ (I₄ * M') ^ 3 := by
   have hba_L : ∫ z : R3, ‖conv (conjFlip (Mphase t (f t))) (Mphase t (f t)) z‖ ≤ (I₄ * M') ^ 2 := h1.2.trans (by
    have := mul_le_mul (hb_L t ht) (ha_L t ht) (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg I₄_pos.le (le_max_right _ _)); linarith)
   exact h2.2.trans (by have := mul_le_mul (ha_L t ht) hba_L (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg I₄_pos.le (le_max_right _ _)); linarith)
  exact (conv_wk_le (hb_int t ht) h2.1 (hb_L t ht) haba_L (hb_bd t ht) (haba_bd t ht) (le_max_right _ _) (by have := I₄_pos; positivity) ξ).trans_eq (by ring)
 have hconv5 : ContinuousOn (fun p : ℝ × R3 => conv (Mphase p.1 (f p.1)) (quadKernel p.1 (f p.1)) p.2) (Icc (-L) L ×ˢ univ) :=
  conv_continuous_param ha_c hbaba_c ha_bd hbaba_bd
 have hneg_p : ContinuousOn (fun p : ℝ × R3 => (-p.1, p.2)) (Icc (-L) L ×ˢ univ) := continuousOn_fst.neg.prodMk continuousOn_snd
 exact (((continuous_phase.continuousOn (s := univ)).comp hneg_p (fun _ _ => trivial)).congr fun _ _ => rfl).mul hconv5 |>.congr fun _ _ => rfl

lemma schwartz_wk_bound (f : SchwartzMap R3 ℂ) (k : ℕ) :
  ∃ M : ℝ, 1 ≤ M ∧ ∀ ξ : R3, w k ξ * ‖(f : R3 → ℂ) ξ‖ ≤ M := by
 obtain ⟨C, hC⟩ := f.decay' k 0
 obtain ⟨C₀, hC₀⟩ := f.decay' 0 0
 refine ⟨(2 : ℝ) ^ k * (max C₀ 0 + max C 0) + 1, by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k * (max C₀ 0 + max C 0) by positivity], fun ξ => ?_⟩
 have h0 : ‖(f : R3 → ℂ) ξ‖ ≤ max C₀ 0 := by
  have := hC₀ ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
  exact this.trans (le_max_left _ _)
 have hk : ‖ξ‖ ^ k * ‖(f : R3 → ℂ) ξ‖ ≤ max C 0 := by
  have := hC ξ; simp only [norm_iteratedFDeriv_zero] at this
  exact this.trans (le_max_left _ _)
 have hw_le : w k ξ ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) := by
  have h1 : 1 + ‖ξ‖ ≤ 2 * max 1 ‖ξ‖ := by linarith [le_max_left (1 : ℝ) ‖ξ‖, le_max_right (1 : ℝ) ‖ξ‖]
  calc w k ξ = (1 + ‖ξ‖) ^ k := rfl
   _ ≤ (2 * max 1 ‖ξ‖) ^ k := pow_le_pow_left₀ (by positivity) h1 k
   _ = (2 : ℝ) ^ k * (max 1 ‖ξ‖) ^ k := mul_pow _ _ k
   _ ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) := by
     refine mul_le_mul_of_nonneg_left ?_ (by positivity)
     rcases le_total 1 ‖ξ‖ with h | h
     · rw [max_eq_right h]; linarith
     · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg ξ) k]
 calc w k ξ * ‖(f : R3 → ℂ) ξ‖ ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) * ‖(f : R3 → ℂ) ξ‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
  _ = (2 : ℝ) ^ k * (‖(f : R3 → ℂ) ξ‖ + ‖ξ‖ ^ k * ‖(f : R3 → ℂ) ξ‖) := by ring
  _ ≤ (2 : ℝ) ^ k * (max C₀ 0 + max C 0) := mul_le_mul_of_nonneg_left (add_le_add h0 hk) (by positivity)
  _ ≤ (2 : ℝ) ^ k * (max C₀ 0 + max C 0) + 1 := by linarith



-- ==========================================================================
-- Section 1b: Forward Fourier Twins via 𝓕 f ξ = 𝓕⁻ f (-ξ)
-- ==========================================================================
lemma fourier_apply_eq (f : R3 → ℂ) (ξ : R3) :
  𝓕 f ξ = ∫ x : R3, (Real.fourierChar (-inner ℝ x ξ) : ℂ) * f x := by
 rw [Real.fourier_eq]
 simp_rw [Circle.smul_def, smul_eq_mul]

lemma fourier_eq_fourierInv_neg (f : R3 → ℂ) (ξ : R3) : 𝓕 f ξ = 𝓕⁻ f (-ξ) := by
 rw [fourier_apply_eq, Real.fourierInv_eq]
 simp_rw [Circle.smul_def, smul_eq_mul, inner_neg_right]

lemma fourier_conv {f h : R3 → ℂ} (hf : Integrable f volume) (hh : Integrable h volume) (ξ : R3) :
  𝓕 (conv f h) ξ = 𝓕 f ξ * 𝓕 h ξ := by
 rw [fourier_eq_fourierInv_neg, fourier_eq_fourierInv_neg, fourier_eq_fourierInv_neg]
 exact fourierInv_conv hf hh (-ξ)

lemma fourier_conjFlip {f : R3 → ℂ} (ξ : R3) :
  𝓕 (conjFlip f) ξ = starRingEnd ℂ (𝓕 f ξ) := by
 rw [fourier_eq_fourierInv_neg, fourier_eq_fourierInv_neg]
 exact fourierInv_conjFlip (-ξ)

lemma fourier_quinticFreq {s : ℝ} {f : R3 → ℂ} (hf : Integrable f volume) (ξ : R3) :
  𝓕 (Mphase s (quinticFreq s f)) ξ = ((‖𝓕 (Mphase s f) ξ‖ ^ 4 : ℝ) : ℂ) * 𝓕 (Mphase s f) ξ := by
 rw [fourier_eq_fourierInv_neg, fourier_eq_fourierInv_neg]
 exact fourierInv_quinticFreq hf (-ξ)

-- ==========================================================================
-- Section 2b: Pseudoconformal Quintic Volterra Picard on [-L, L]
-- ==========================================================================
noncomputable def Cpc : ℝ := 256 * Real.pi ^ 4

lemma Cpc_pos : 0 < Cpc := by unfold Cpc; positivity

lemma Cpc_ge_one : 1 ≤ Cpc := by
 unfold Cpc
 have hpi : 3 < Real.pi := Real.pi_gt_three
 have h2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
 have h4 : (81 : ℝ) ≤ Real.pi ^ 4 := by nlinarith [sq_nonneg Real.pi]
 linarith

noncomputable def pcQuintic (s : ℝ) (f : R3 → ℂ) (y : R3) : ℂ :=
 ((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ) * quinticFreq s f y

lemma norm_pc_coeff_le {s : ℝ} (hs : |s| ≤ 1) :
  ‖((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ)‖ ≤ Cpc := by
 rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
 have hs4 : s ^ 4 ≤ 1 := by
  have h1 : |s| ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (abs_nonneg s) hs 4
  have h2 : |s| ^ 4 = s ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  linarith
 unfold Cpc; nlinarith [pow_nonneg Real.pi_pos.le 4]

lemma pcQuintic_bounds {k : ℕ} {s : ℝ} (hs : |s| ≤ 1) {f : R3 → ℂ} {L M : ℝ}
  (hf : Integrable f volume) (hL : 0 ≤ L) (hM : 0 ≤ M)
  (hL1 : ∫ ξ : R3, ‖f ξ‖ ≤ L) (hMk : ∀ ξ : R3, w k ξ * ‖f ξ‖ ≤ M) :
  Integrable (pcQuintic s f) volume ∧
  (∫ ξ : R3, ‖pcQuintic s f ξ‖ ≤ Cpc * L ^ 5) ∧
  (∀ ξ : R3, w k ξ * ‖pcQuintic s f ξ‖ ≤ Cpc * (5 * (2 : ℝ) ^ (4 * k) * M * L ^ 4)) := by
 obtain ⟨hq_int, hq_L1, hq_wk⟩ := quinticFreq_bounds (s := s) hf hL hM hL1 hMk
 have hcoeff := norm_pc_coeff_le hs
 refine ⟨hq_int.const_mul _, ?_, fun ξ => ?_⟩
 · have heq : (fun ξ : R3 => ‖pcQuintic s f ξ‖) = fun ξ => ‖((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ)‖ * ‖quinticFreq s f ξ‖ :=
    funext fun ξ => norm_mul _ _
   rw [heq, integral_const_mul]
   exact mul_le_mul hcoeff hq_L1 (integral_nonneg fun _ => norm_nonneg _) Cpc_pos.le
 · dsimp only [pcQuintic]; rw [norm_mul]
   calc w k ξ * (‖((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ)‖ * ‖quinticFreq s f ξ‖)
     = ‖((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ)‖ * (w k ξ * ‖quinticFreq s f ξ‖) := by ring
    _ ≤ Cpc * (5 * (2 : ℝ) ^ (4 * k) * M * L ^ 4) :=
      mul_le_mul hcoeff (hq_wk ξ) (mul_nonneg (w_nonneg k ξ) (norm_nonneg _)) Cpc_pos.le

lemma pcQuintic_diff_wk_le {k : ℕ} {s : ℝ} (hs : |s| ≤ 1) {f₁ f₂ : R3 → ℂ} {L M Ld D : ℝ}
  (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume)
  (hL : 0 ≤ L) (hM : 0 ≤ M) (hLd : 0 ≤ Ld) (hD : 0 ≤ D)
  (hL1 : ∫ ξ : R3, ‖f₁ ξ‖ ≤ L) (hL2 : ∫ ξ : R3, ‖f₂ ξ‖ ≤ L)
  (hM1 : ∀ ξ : R3, w k ξ * ‖f₁ ξ‖ ≤ M) (hM2 : ∀ ξ : R3, w k ξ * ‖f₂ ξ‖ ≤ M)
  (hLd_b : ∫ ξ : R3, ‖f₁ ξ - f₂ ξ‖ ≤ Ld) (hD_b : ∀ ξ : R3, w k ξ * ‖f₁ ξ - f₂ ξ‖ ≤ D) (ξ : R3) :
  w k ξ * ‖pcQuintic s f₁ ξ - pcQuintic s f₂ ξ‖ ≤
    Cpc * ((2 : ℝ) ^ (4 * k) * (5 * D * L ^ 4 + 20 * M * Ld * L ^ 3)) := by
 dsimp only [pcQuintic]; rw [← mul_sub, norm_mul]
 have h1 := quinticFreq_diff_wk_le (s := s) hf₁ hf₂ hL hM hLd hD hL1 hL2 hM1 hM2 hLd_b hD_b ξ
 calc w k ξ * (‖((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ)‖ * ‖quinticFreq s f₁ ξ - quinticFreq s f₂ ξ‖)
   = ‖((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ)‖ * (w k ξ * ‖quinticFreq s f₁ ξ - quinticFreq s f₂ ξ‖) := by ring
  _ ≤ Cpc * ((2 : ℝ) ^ (4 * k) * (5 * D * L ^ 4 + 20 * M * Ld * L ^ 3)) :=
    mul_le_mul (norm_pc_coeff_le hs) (h1.trans_eq (by ring)) (mul_nonneg (w_nonneg k ξ) (norm_nonneg _)) Cpc_pos.le

lemma pcQuintic_continuous_param {L : ℝ} {f : ℝ → R3 → ℂ} {M : ℝ}
  (hf_c : ContinuousOn (Function.uncurry f) (Icc (-L) L ×ˢ univ))
  (hf_M : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖f t ξ‖ ≤ M) :
  ContinuousOn (fun p : ℝ × R3 => pcQuintic p.1 (f p.1) p.2) (Icc (-L) L ×ˢ univ) := by
 have hcoeff : ContinuousOn (fun p : ℝ × R3 => ((256 * Real.pi ^ 4 * p.1 ^ 4 : ℝ) : ℂ)) (Icc (-L) L ×ˢ univ) :=
  (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.pow 4))).continuousOn
 exact hcoeff.mul (quinticFreq_continuous_param hf_c hf_M)

noncomputable def picardDecode (L lam : ℝ) (k : ℕ) (h : (↥(Icc (-L) L) × R3) →ᵇ ℂ) (t : ℝ) (ξ : R3) : ℂ :=
 if ht : t ∈ Icc (-L) L then ((Real.exp (lam * |t|) * (w k ξ)⁻¹ : ℝ) : ℂ) * h (⟨t, ht⟩, ξ) else 0

lemma picardDecode_norm {L lam : ℝ} {k : ℕ} (h : (↥(Icc (-L) L) × R3) →ᵇ ℂ) {t : ℝ} (ht : t ∈ Icc (-L) L) (ξ : R3) :
  w k ξ * ‖picardDecode L lam k h t ξ‖ = Real.exp (lam * |t|) * ‖h (⟨t, ht⟩, ξ)‖ := by
 dsimp only [picardDecode]; rw [dif_pos ht, norm_mul, Complex.norm_real, Real.norm_eq_abs,
  abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (w_pos k ξ)))]
 have hw_ne : w k ξ ≠ 0 := (w_pos k ξ).ne'
 field_simp [hw_ne]

lemma picardDecode_cont {L lam : ℝ} (hL_pos : 0 < L) {k : ℕ} (h : (↥(Icc (-L) L) × R3) →ᵇ ℂ) :
  ContinuousOn (Function.uncurry (picardDecode L lam k h)) (Icc (-L) L ×ˢ univ) := by
 have hclamp : Continuous (fun q : ℝ × R3 => (⟨max (-L) (min L q.1), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩ : ↥(Icc (-L) L))) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_fst)) _
 have hcl : ContinuousOn (fun q : ℝ × R3 => ((Real.exp (lam * |q.1|) * (w k q.2)⁻¹ : ℝ) : ℂ) * h (⟨max (-L) (min L q.1), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩, q.2)) (Icc (-L) L ×ˢ univ) :=
  ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).mul
   ((continuous_w k).comp continuous_snd |>.inv₀ fun q => (w_pos k q.2).ne'))).mul (h.continuous.comp (hclamp.prodMk continuous_snd))).continuousOn
 refine hcl.congr fun q hq => ?_
 dsimp only [Function.uncurry, picardDecode]; rw [dif_pos hq.1]
 have hq_cl : max (-L) (min L q.1) = q.1 := by rw [min_eq_right hq.1.2, max_eq_right hq.1.1]
 have hsub : (⟨max (-L) (min L q.1), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩ : ↥(Icc (-L) L)) = ⟨q.1, hq.1⟩ := Subtype.ext hq_cl
 congr 1; exact congrArg (fun a => h (a, q.2)) hsub.symm

lemma picard_S_closed {L R M μ lam : ℝ} {k : ℕ} (hL_pos : 0 < L) (hM_pos : 0 < M) (hμ_pos : 0 < μ) (hk : 4 ≤ k) :
  IsClosed ({h : (↥(Icc (-L) L) × R3) →ᵇ ℂ |
    (∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖picardDecode L lam k h t ξ‖ ≤ 2 * R) ∧
    (∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k h t ξ‖ ≤ 2 * M * Real.exp (μ * |t|))}) := by
 set B : ℝ := 2 * M * Real.exp (μ * L)
 rw [← isSeqClosed_iff_isClosed]
 intro hn h hmem htend
 have hpt : ∀ p : ↥(Icc (-L) L) × R3, Tendsto (fun n => hn n p) atTop (𝓝 (h p)) := fun p => by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨N, fun n hn' => ?_⟩
  have h1 := BoundedContinuousFunction.norm_coe_le_norm (hn n - h) p
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply] at h1
  have h2 := hN n hn'; rw [dist_eq_norm] at h2; rw [dist_eq_norm]; exact lt_of_le_of_lt h1 h2
 have hS_B : ∀ n, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k (hn n) t ξ‖ ≤ B := fun n t ht ξ => by
  have h1 := (hmem n).2 t ht ξ
  have hle : Real.exp (μ * |t|) ≤ Real.exp (μ * L) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hμ_pos.le)
  exact h1.trans (mul_le_mul_of_nonneg_left hle (by positivity))
 have hS_int : ∀ n, ∀ t ∈ Icc (-L) L, Integrable (picardDecode L lam k (hn n) t) volume := fun n t ht =>
  integrable_of_wk_bound hk
   (continuousOn_univ.mp (((picardDecode_cont hL_pos (hn n)).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable
   (hS_B n t ht)
 have hwk : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k h t ξ‖ ≤ 2 * M * Real.exp (μ * |t|) := fun t ht ξ => by
  rw [picardDecode_norm h ht ξ]
  have htn : Tendsto (fun n => Real.exp (lam * |t|) * ‖hn n (⟨t, ht⟩, ξ)‖) atTop (𝓝 (Real.exp (lam * |t|) * ‖h (⟨t, ht⟩, ξ)‖)) :=
   ((hpt (⟨t, ht⟩, ξ)).norm).const_mul _
  refine le_of_tendsto htn (Eventually.of_forall fun n => ?_)
  rw [← picardDecode_norm (hn n) ht ξ]; exact (hmem n).2 t ht ξ
 refine ⟨fun t ht => ?_, hwk⟩
 have hdom_int : Integrable (fun ξ : R3 => B * (w 4 ξ)⁻¹) volume := integrable_w4_inv.const_mul B
 have htend_L1 : Tendsto (fun n => ∫ ξ : R3, ‖picardDecode L lam k (hn n) t ξ‖) atTop (𝓝 (∫ ξ : R3, ‖picardDecode L lam k h t ξ‖)) := by
  refine tendsto_integral_of_dominated_convergence (fun ξ => B * (w 4 ξ)⁻¹) (fun n => (hS_int n t ht).norm.1) hdom_int (fun n => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h1 : w 4 ξ * ‖picardDecode L lam k (hn n) t ξ‖ ≤ B := (mul_le_mul_of_nonneg_right (w_mono hk ξ) (norm_nonneg _)).trans (hS_B n t ht ξ)
    rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)
  · have heq_n : (fun n => ‖picardDecode L lam k (hn n) t ξ‖) = fun n => ‖((Real.exp (lam * |t|) * (w k ξ)⁻¹ : ℝ) : ℂ) * hn n (⟨t, ht⟩, ξ)‖ := funext fun n => by dsimp only [picardDecode]; rw [dif_pos ht]
    have heq_0 : ‖picardDecode L lam k h t ξ‖ = ‖((Real.exp (lam * |t|) * (w k ξ)⁻¹ : ℝ) : ℂ) * h (⟨t, ht⟩, ξ)‖ := by dsimp only [picardDecode]; rw [dif_pos ht]
    rw [heq_n, heq_0]; exact ((hpt (⟨t, ht⟩, ξ)).const_mul _).norm
 exact le_of_tendsto htend_L1 (Eventually.of_forall fun n => (hmem n).1 t ht)

lemma pc_picard_gNew_props (f₀ : R3 → ℂ) {L M lam : ℝ} {k : ℕ}
  (hL_pos : 0 < L) (hL_le1 : L ≤ 1) (hM_pos : 0 < M) (hlam_pos : 0 < lam) (hk : 4 ≤ k)
  (hφ_c : Continuous f₀) (hφ_wk : ∀ ξ : R3, w k ξ * ‖f₀ ξ‖ ≤ M)
  (h : (↥(Icc (-L) L) × R3) →ᵇ ℂ) :
  let gNew : ℝ → R3 → ℂ := fun t ξ => f₀ ξ - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ
  ContinuousOn (Function.uncurry gNew) (Icc (-L) L ×ˢ univ) ∧
  ∃ C_h ≥ 0, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖gNew t ξ‖ ≤ C_h := by
 intro gNew
 set Mh : ℝ := Real.exp (lam * L) * ‖h‖
 have hMh_nn : 0 ≤ Mh := by dsimp only [Mh]; positivity
 have hdec_bd : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k h t ξ‖ ≤ Mh := fun t ht ξ => by
  rw [picardDecode_norm h ht ξ]
  have h1 : Real.exp (lam * |t|) ≤ Real.exp (lam * L) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hlam_pos.le)
  exact mul_le_mul h1 (BoundedContinuousFunction.norm_coe_le_norm h (⟨t, ht⟩, ξ)) (norm_nonneg _) (Real.exp_pos _).le
 have hdec_bd4 : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖picardDecode L lam k h t ξ‖ ≤ Mh := fun t ht ξ =>
  (mul_le_mul_of_nonneg_right (w_mono hk ξ) (norm_nonneg _)).trans (hdec_bd t ht ξ)
 have hqf_c : ContinuousOn (fun p : ℝ × R3 => pcQuintic p.1 (picardDecode L lam k h p.1) p.2) (Icc (-L) L ×ˢ univ) :=
  pcQuintic_continuous_param (picardDecode_cont hL_pos h) hdec_bd4
 have hint_c : ContinuousOn (fun p : ℝ × R3 => ∫ s in (0 : ℝ)..p.1, pcQuintic s (picardDecode L lam k h s) p.2) (Icc (-L) L ×ˢ univ) :=
  continuousOn_intervalIntegral_param hL_pos (F := fun s ξ => pcQuintic s (picardDecode L lam k h s) ξ) hqf_c
 refine ⟨(hφ_c.comp continuous_snd).continuousOn.sub (continuousOn_const.mul hint_c),
  M + L * (Cpc * (5 * (2 : ℝ) ^ (4 * k) * Mh * (I₄ * Mh) ^ 4)), by have := I₄_pos; have := Cpc_pos; positivity, fun t ht ξ => ?_⟩
 have hqf_bd : ∀ s ∈ Icc (-L) L, w k ξ * ‖pcQuintic s (picardDecode L lam k h s) ξ‖ ≤ Cpc * (5 * (2 : ℝ) ^ (4 * k) * Mh * (I₄ * Mh) ^ 4) := fun s hs => by
  have hs_int : Integrable (picardDecode L lam k h s) volume := integrable_of_wk_bound hk
   (continuousOn_univ.mp (((picardDecode_cont hL_pos h).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (hdec_bd s hs)
  have hs_L1 : ∫ z : R3, ‖picardDecode L lam k h s z‖ ≤ I₄ * Mh := integral_norm_le_I₄_mul hk hMh_nn hs_int.1 (hdec_bd s hs)
  exact (pcQuintic_bounds ((abs_le.mpr hs).trans hL_le1) hs_int (by have := I₄_pos; positivity) hMh_nn hs_L1 (hdec_bd s hs)).2.2 ξ
 have hint_bd : w k ξ * ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖ ≤ L * (Cpc * (5 * (2 : ℝ) ^ (4 * k) * Mh * (I₄ * Mh) ^ 4)) := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
   (f := fun s => pcQuintic s (picardDecode L lam k h s) ξ) (C := (Cpc * (5 * (2 : ℝ) ^ (4 * k) * Mh * (I₄ * Mh) ^ 4)) * (w k ξ)⁻¹) fun s hs => by
    have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht (Set.uIoc_subset_uIcc hs)
    have h2 := hqf_bd s hs_icc
    rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos k ξ)).mpr (by linarith)
  rw [sub_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (w_nonneg k ξ)
  have hw_ne : w k ξ ≠ 0 := (w_pos k ξ).ne'
  have heq : w k ξ * (Cpc * (5 * (2 : ℝ) ^ (4 * k) * Mh * (I₄ * Mh) ^ 4) * (w k ξ)⁻¹ * |t|) = |t| * (Cpc * (5 * (2 : ℝ) ^ (4 * k) * Mh * (I₄ * Mh) ^ 4)) := by
   field_simp [hw_ne]
  rw [heq] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (abs_le.mpr ht) (by have := I₄_pos; have := Cpc_pos; positivity))
 calc w k ξ * ‖gNew t ξ‖
   ≤ w k ξ * (‖f₀ ξ‖ + ‖Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖) :=
     mul_le_mul_of_nonneg_left (norm_sub_le _ _) (w_nonneg k ξ)
  _ = w k ξ * ‖f₀ ξ‖ + w k ξ * ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖ := by rw [norm_mul, Complex.norm_I, one_mul]; ring
  _ ≤ M + L * (Cpc * (5 * (2 : ℝ) ^ (4 * k) * Mh * (I₄ * Mh) ^ 4)) := add_le_add (hφ_wk ξ) hint_bd

lemma pc_picard_gNew_mem (f₀ : R3 → ℂ) {L R M μ lam : ℝ} {k : ℕ}
  (hR : 1 ≤ R) (hL_eq : L = 1 / (20 * Cpc * (2 * R) ^ 4)) (hμ_eq : μ = 5 * Cpc * (2 : ℝ) ^ (4 * k) * (2 * R) ^ 4)
  (hM_pos : 0 < M) (hlam_pos : 0 < lam) (hk : 4 ≤ k)
  (hφ_c : Continuous f₀) (hφ_int : Integrable f₀ volume)
  (hφ_L1 : ∫ ξ : R3, ‖f₀ ξ‖ ≤ R) (hφ_wk : ∀ ξ : R3, w k ξ * ‖f₀ ξ‖ ≤ M)
  (h : (↥(Icc (-L) L) × R3) →ᵇ ℂ)
  (h1 : ∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖picardDecode L lam k h t ξ‖ ≤ 2 * R)
  (h2 : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k h t ξ‖ ≤ 2 * M * Real.exp (μ * |t|)) :
  let gNew : ℝ → R3 → ℂ := fun t ξ => f₀ ξ - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ
  (∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖gNew t ξ‖ ≤ 2 * R) ∧
  (∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖gNew t ξ‖ ≤ 2 * M * Real.exp (μ * |t|)) := by
 intro gNew
 have hR_pos : 0 < R := by linarith
 have hCpc_pos := Cpc_pos
 have hCpc_ge1 := Cpc_ge_one
 have hL_pos : 0 < L := by rw [hL_eq]; positivity
 have hL_le1 : L ≤ 1 := by
  rw [hL_eq, div_le_one (by positivity)]
  have h16 : (1 : ℝ) ≤ (2 * R) ^ 4 := one_le_pow₀ (by linarith)
  nlinarith
 have hμ_pos : 0 < μ := by rw [hμ_eq]; positivity
 set B : ℝ := 2 * M * Real.exp (μ * L)
 have hB_pos : 0 < B := by dsimp only [B]; positivity
 have hS_B : ∀ s ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k h s ξ‖ ≤ B := fun s hs ξ =>
  (h2 s hs ξ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hμ_pos.le)) (by positivity))
 have hS_int : ∀ s ∈ Icc (-L) L, Integrable (picardDecode L lam k h s) volume := fun s hs =>
  integrable_of_wk_bound hk (continuousOn_univ.mp (((picardDecode_cont hL_pos h).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (hS_B s hs)
 have hdec_bd4 : ∀ s ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖picardDecode L lam k h s ξ‖ ≤ B := fun s hs ξ =>
  (mul_le_mul_of_nonneg_right (w_mono hk ξ) (norm_nonneg _)).trans (hS_B s hs ξ)
 have hqf_c : ContinuousOn (fun p : ℝ × R3 => pcQuintic p.1 (picardDecode L lam k h p.1) p.2) (Icc (-L) L ×ˢ univ) :=
  pcQuintic_continuous_param (picardDecode_cont hL_pos h) hdec_bd4
 have hqf_all : ∀ s ∈ Icc (-L) L,
   Integrable (pcQuintic s (picardDecode L lam k h s)) volume ∧
   (∫ ξ : R3, ‖pcQuintic s (picardDecode L lam k h s) ξ‖ ≤ Cpc * (2 * R) ^ 5) ∧
   (∀ ξ : R3, w k ξ * ‖pcQuintic s (picardDecode L lam k h s) ξ‖ ≤ 2 * M * (μ * Real.exp (μ * |s|))) := fun s hs => by
  have hq := pcQuintic_bounds ((abs_le.mpr hs).trans hL_le1) (hS_int s hs) (by positivity) (by positivity) (h1 s hs) (h2 s hs)
  refine ⟨hq.1, hq.2.1, fun ξ => (hq.2.2 ξ).trans_eq (by rw [hμ_eq]; ring)⟩
 refine ⟨fun t ht => ?_, fun t ht ξ => ?_⟩
 · have hprod_int : Integrable (fun p : ℝ × R3 => ‖pcQuintic p.1 (picardDecode L lam k h p.1) p.2‖) ((volume.restrict (uIoc 0 t)).prod volume) := by
    have hsm : AEStronglyMeasurable (fun p : ℝ × R3 => ‖pcQuintic p.1 (picardDecode L lam k h p.1) p.2‖) ((volume.restrict (uIoc 0 t)).prod volume) := by
     have hsub : uIoc 0 t ×ˢ (univ : Set R3) ⊆ Icc (-L) L ×ˢ univ := Set.prod_mono ((Set.uIoc_subset_uIcc).trans (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht)) Subset.rfl
     have hm := (hqf_c.norm.mono hsub).aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure R3)) (measurableSet_uIoc.prod MeasurableSet.univ)
     rwa [← Measure.restrict_prod_eq_prod_univ] at hm
    set hC_dom : ℝ := Cpc * (5 * (2 : ℝ) ^ (4 * k) * B * (2 * R) ^ 4)
    have h1_int : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (uIoc 0 t)) :=
     integrableOn_const (by simp [Real.volume_uIoc])
    have hdom : Integrable (fun p : ℝ × R3 => (1 : ℝ) * (hC_dom * (w 4 p.2)⁻¹)) ((volume.restrict (uIoc 0 t)).prod volume) :=
     h1_int.mul_prod (integrable_w4_inv.const_mul hC_dom)
    refine hdom.mono' hsm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)] with p hp
    have hp_icc : p.1 ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht (Set.uIoc_subset_uIcc hp)
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hq1 := (pcQuintic_bounds ((abs_le.mpr hp_icc).trans hL_le1) (hS_int p.1 hp_icc) (by positivity) hB_pos.le (h1 p.1 hp_icc) (hS_B p.1 hp_icc)).2.2 p.2
    have hq2 : w 4 p.2 * ‖pcQuintic p.1 (picardDecode L lam k h p.1) p.2‖ ≤ hC_dom :=
     (mul_le_mul_of_nonneg_right (w_mono hk p.2) (norm_nonneg _)).trans hq1
    rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 p.2)).mpr (by linarith)
   have hswap : ∫ ξ : R3, ∫ s in uIoc (0 : ℝ) t, ‖pcQuintic s (picardDecode L lam k h s) ξ‖ =
     ∫ s in uIoc (0 : ℝ) t, ∫ ξ : R3, ‖pcQuintic s (picardDecode L lam k h s) ξ‖ := (integral_integral_swap hprod_int).symm
   have hint_outer : Integrable (fun ξ : R3 => ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖) volume := by
    have hcont_t : Continuous (fun ξ : R3 => ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖) := by
     rw [← continuousOn_univ]
     exact (((continuousOn_intervalIntegral_param hL_pos (F := fun s ξ => pcQuintic s (picardDecode L lam k h s) ξ) hqf_c).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl).norm
    refine hprod_int.integral_prod_right.mono' hcont_t.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rcases le_total 0 t with hle | hle
    · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; exact norm_integral_le_integral_norm _
    · rw [intervalIntegral.integral_of_ge hle, norm_neg, Set.uIoc_of_ge hle]; exact norm_integral_le_integral_norm _
   have hI_le : ∫ ξ : R3, ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖ ≤ R := by
    calc ∫ ξ : R3, ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖
     _ ≤ ∫ ξ : R3, ∫ s in uIoc (0 : ℝ) t, ‖pcQuintic s (picardDecode L lam k h s) ξ‖ := by
        refine integral_mono hint_outer hprod_int.integral_prod_right fun ξ => ?_
        rcases le_total 0 t with hle | hle
        · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; exact norm_integral_le_integral_norm _
        · rw [intervalIntegral.integral_of_ge hle, norm_neg, Set.uIoc_of_ge hle]; exact norm_integral_le_integral_norm _
     _ = ∫ s in uIoc (0 : ℝ) t, ∫ ξ : R3, ‖pcQuintic s (picardDecode L lam k h s) ξ‖ := hswap
     _ ≤ ∫ _s in uIoc (0 : ℝ) t, Cpc * (2 * R) ^ 5 := by
        refine setIntegral_mono_on hprod_int.integral_prod_left (integrableOn_const (by simp [Real.volume_uIoc])) measurableSet_uIoc fun s hs => ?_
        exact (hqf_all s (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht (Set.uIoc_subset_uIcc hs))).2.1
     _ = |t| * (Cpc * (2 * R) ^ 5) := by simp [Measure.real_def, Real.volume_uIoc]
     _ ≤ L * (Cpc * (2 * R) ^ 5) := mul_le_mul_of_nonneg_right (abs_le.mpr ht) (by positivity)
     _ = R / 10 := by rw [hL_eq]; field_simp [hCpc_pos.ne', (by positivity : (2 * R) ^ 4 ≠ 0)]; ring
     _ ≤ R := by linarith
   have hg_int : Integrable (fun ξ : R3 => ‖gNew t ξ‖) volume := by
    have hcont_g : Continuous (fun ξ : R3 => gNew t ξ) := by
     rw [← continuousOn_univ]
     exact ((pc_picard_gNew_props f₀ hL_pos hL_le1 hM_pos hlam_pos hk hφ_c hφ_wk h).1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl
    refine (hφ_int.norm.add hint_outer).mono' hcont_g.norm.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_I, one_mul]; rfl)
   calc ∫ ξ : R3, ‖gNew t ξ‖
    _ ≤ ∫ ξ : R3, (‖f₀ ξ‖ + ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖) := by
       refine integral_mono hg_int (hφ_int.norm.add hint_outer) fun ξ => ?_
       exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_I, one_mul])
    _ = (∫ ξ : R3, ‖f₀ ξ‖) + (∫ ξ : R3, ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖) := integral_add hφ_int.norm hint_outer
    _ ≤ R + R := add_le_add hφ_L1 hI_le
    _ = 2 * R := by ring
 · have hnorm_int : ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖ ≤ ∫ s in uIoc (0 : ℝ) t, ‖pcQuintic s (picardDecode L lam k h s) ξ‖ := by
    rcases le_total 0 t with hle | hle
    · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; exact norm_integral_le_integral_norm _
    · rw [intervalIntegral.integral_of_ge hle, norm_neg, Set.uIoc_of_ge hle]; exact norm_integral_le_integral_norm _
   have hcs_s : ContinuousOn (fun s : ℝ => ‖pcQuintic s (picardDecode L lam k h s) ξ‖) (Icc (-L) L) :=
    ((hqf_c.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).norm
   have hi_s : IntegrableOn (fun s : ℝ => ‖pcQuintic s (picardDecode L lam k h s) ξ‖) (uIoc 0 t) volume :=
    (hcs_s.mono (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht)).integrableOn_Icc.mono_set Set.uIoc_subset_uIcc
   have hexp_int : IntegrableOn (fun s : ℝ => 2 * M * (μ * Real.exp (μ * |s|))) (uIoc 0 t) volume :=
    ((continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))).continuousOn.integrableOn_Icc (a := min 0 t) (b := max 0 t)).mono_set Set.uIoc_subset_uIcc
   have hwk_int : w k ξ * ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖ ≤ 2 * M * (Real.exp (μ * |t|) - 1) := by
    calc w k ξ * ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖
      ≤ w k ξ * ∫ s in uIoc (0 : ℝ) t, ‖pcQuintic s (picardDecode L lam k h s) ξ‖ := mul_le_mul_of_nonneg_left hnorm_int (w_nonneg k ξ)
     _ = ∫ s in uIoc (0 : ℝ) t, w k ξ * ‖pcQuintic s (picardDecode L lam k h s) ξ‖ := (integral_const_mul _ _).symm
     _ ≤ ∫ s in uIoc (0 : ℝ) t, 2 * M * (μ * Real.exp (μ * |s|)) := by
        refine setIntegral_mono_on (hi_s.const_mul _) hexp_int measurableSet_uIoc fun s hs => ?_
        exact (hqf_all s (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht (Set.uIoc_subset_uIcc hs))).2.2 ξ
     _ = 2 * M * ∫ s in uIoc (0 : ℝ) t, μ * Real.exp (μ * |s|) := integral_const_mul _ _
     _ = 2 * M * (Real.exp (μ * |t|) - 1) := by rw [integral_mul_exp_abs_eq hμ_pos t]
   calc w k ξ * ‖gNew t ξ‖
     ≤ w k ξ * (‖f₀ ξ‖ + ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖) :=
       mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_I, one_mul])) (w_nonneg k ξ)
    _ = w k ξ * ‖f₀ ξ‖ + w k ξ * ‖∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ‖ := by ring
    _ ≤ M + 2 * M * (Real.exp (μ * |t|) - 1) := add_le_add (hφ_wk ξ) hwk_int
    _ ≤ 2 * M * Real.exp (μ * |t|) := by linarith

lemma pc_picard_gNew_lip {L R B lam : ℝ} {k : ℕ}
  (hL_pos : 0 < L) (hL_le1 : L ≤ 1) (hR_pos : 0 < R) (hB_pos : 0 < B) (hk : 4 ≤ k)
  (hlam : lam = 2 * (Cpc * (2 : ℝ) ^ (4 * k) * (5 * (2 * R) ^ 4 + 20 * B * (2 * R) ^ 3 * I₄)) + 1)
  (h₁ h₂ : (↥(Icc (-L) L) × R3) →ᵇ ℂ)
  (h₁_L1 : ∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖picardDecode L lam k h₁ t ξ‖ ≤ 2 * R)
  (h₂_L1 : ∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖picardDecode L lam k h₂ t ξ‖ ≤ 2 * R)
  (h₁_B : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k h₁ t ξ‖ ≤ B)
  (h₂_B : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k h₂ t ξ‖ ≤ B)
  (p : ↥(Icc (-L) L) × R3) :
  ‖((Real.exp (-lam * |p.1.1|) * w k p.2 : ℝ) : ℂ) *
    (-Complex.I * ((∫ s in (0 : ℝ)..p.1.1, pcQuintic s (picardDecode L lam k h₁ s) p.2) -
      (∫ s in (0 : ℝ)..p.1.1, pcQuintic s (picardDecode L lam k h₂ s) p.2)))‖ ≤ (1 / 2 : ℝ) * ‖h₁ - h₂‖ := by
 set C_lip : ℝ := Cpc * (2 : ℝ) ^ (4 * k) * (5 * (2 * R) ^ 4 + 20 * B * (2 * R) ^ 3 * I₄)
 have hClip_nn : 0 ≤ C_lip := by dsimp only [C_lip]; have := I₄_pos; have := Cpc_pos; positivity
 have hlam_pos : 0 < lam := by rw [hlam]; linarith
 set t : ℝ := p.1.1; have ht : t ∈ Icc (-L) L := p.1.2; set ξ : R3 := p.2
 have hS_int1 : ∀ s ∈ Icc (-L) L, Integrable (picardDecode L lam k h₁ s) volume := fun s hs =>
  integrable_of_wk_bound hk (continuousOn_univ.mp (((picardDecode_cont hL_pos h₁).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (h₁_B s hs)
 have hS_int2 : ∀ s ∈ Icc (-L) L, Integrable (picardDecode L lam k h₂ s) volume := fun s hs =>
  integrable_of_wk_bound hk (continuousOn_univ.mp (((picardDecode_cont hL_pos h₂).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (h₂_B s hs)
 have hqf_c1 := pcQuintic_continuous_param (picardDecode_cont hL_pos h₁) (fun s hs z => (mul_le_mul_of_nonneg_right (w_mono hk z) (norm_nonneg _)).trans (h₁_B s hs z))
 have hqf_c2 := pcQuintic_continuous_param (picardDecode_cont hL_pos h₂) (fun s hs z => (mul_le_mul_of_nonneg_right (w_mono hk z) (norm_nonneg _)).trans (h₂_B s hs z))
 have hi1 : IntervalIntegrable (fun s => pcQuintic s (picardDecode L lam k h₁ s) ξ) volume 0 t :=
  (((hqf_c1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht)).intervalIntegrable
 have hi2 : IntervalIntegrable (fun s => pcQuintic s (picardDecode L lam k h₂ s) ξ) volume 0 t :=
  (((hqf_c2.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht)).intervalIntegrable
 rw [← intervalIntegral.integral_sub hi1 hi2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
  abs_of_pos (mul_pos (Real.exp_pos _) (w_pos k ξ)), norm_neg, Complex.norm_I, one_mul, mul_assoc]
 have hnorm_int : ‖∫ s in (0 : ℝ)..t, (pcQuintic s (picardDecode L lam k h₁ s) ξ - pcQuintic s (picardDecode L lam k h₂ s) ξ)‖ ≤
   ∫ s in uIoc (0 : ℝ) t, ‖pcQuintic s (picardDecode L lam k h₁ s) ξ - pcQuintic s (picardDecode L lam k h₂ s) ξ‖ := by
  rcases le_total 0 t with hle | hle
  · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; exact norm_integral_le_integral_norm _
  · rw [intervalIntegral.integral_of_ge hle, norm_neg, Set.uIoc_of_ge hle]; exact norm_integral_le_integral_norm _
 have hcs_d : ContinuousOn (fun s : ℝ => ‖pcQuintic s (picardDecode L lam k h₁ s) ξ - pcQuintic s (picardDecode L lam k h₂ s) ξ‖) (Icc (-L) L) :=
  (((hqf_c1.sub hqf_c2).comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).norm
 have hi_d : IntegrableOn (fun s : ℝ => ‖pcQuintic s (picardDecode L lam k h₁ s) ξ - pcQuintic s (picardDecode L lam k h₂ s) ξ‖) (uIoc 0 t) volume :=
  (hcs_d.mono (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht)).integrableOn_Icc.mono_set Set.uIoc_subset_uIcc
 have hexp_i : IntegrableOn (fun s : ℝ => C_lip * ‖h₁ - h₂‖ * Real.exp (lam * |s|)) (uIoc 0 t) volume :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).continuousOn.integrableOn_Icc (a := min 0 t) (b := max 0 t)).mono_set Set.uIoc_subset_uIcc
 have hpt_s : ∀ s ∈ uIoc 0 t, w k ξ * ‖pcQuintic s (picardDecode L lam k h₁ s) ξ - pcQuintic s (picardDecode L lam k h₂ s) ξ‖ ≤ C_lip * ‖h₁ - h₂‖ * Real.exp (lam * |s|) := fun s hs => by
  have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ht (Set.uIoc_subset_uIcc hs)
  set Ds : ℝ := Real.exp (lam * |s|) * ‖h₁ - h₂‖
  have hDs_nn : 0 ≤ Ds := by dsimp only [Ds]; positivity
  have hD_s : ∀ z : R3, w k z * ‖picardDecode L lam k h₁ s z - picardDecode L lam k h₂ s z‖ ≤ Ds := fun z => by
   have heq : picardDecode L lam k h₁ s z - picardDecode L lam k h₂ s z = picardDecode L lam k (h₁ - h₂) s z := by
    dsimp only [picardDecode]; simp only [dif_pos hs_icc]; change _ = _ * (h₁ (⟨s, hs_icc⟩, z) - h₂ (⟨s, hs_icc⟩, z)); ring
   rw [heq, picardDecode_norm (h₁ - h₂) hs_icc z]
   exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (h₁ - h₂) (⟨s, hs_icc⟩, z)) (Real.exp_pos _).le
  have hLd_s : ∫ z : R3, ‖picardDecode L lam k h₁ s z - picardDecode L lam k h₂ s z‖ ≤ I₄ * Ds :=
   integral_norm_le_I₄_mul hk hDs_nn ((hS_int1 s hs_icc).sub (hS_int2 s hs_icc)).1 hD_s
  exact (pcQuintic_diff_wk_le ((abs_le.mpr hs_icc).trans hL_le1) (hS_int1 s hs_icc) (hS_int2 s hs_icc)
   (by positivity) hB_pos.le (by have := I₄_pos; positivity) hDs_nn
   (h₁_L1 s hs_icc) (h₂_L1 s hs_icc) (h₁_B s hs_icc) (h₂_B s hs_icc) hLd_s hD_s ξ).trans_eq (by dsimp only [C_lip, Ds]; ring)
 calc Real.exp (-lam * |t|) * (w k ξ * ‖∫ s in (0 : ℝ)..t, (pcQuintic s (picardDecode L lam k h₁ s) ξ - pcQuintic s (picardDecode L lam k h₂ s) ξ)‖)
   ≤ Real.exp (-lam * |t|) * (w k ξ * ∫ s in uIoc (0 : ℝ) t, ‖pcQuintic s (picardDecode L lam k h₁ s) ξ - pcQuintic s (picardDecode L lam k h₂ s) ξ‖) :=
     mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_int (w_nonneg k ξ)) (Real.exp_pos _).le
  _ = Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, w k ξ * ‖pcQuintic s (picardDecode L lam k h₁ s) ξ - pcQuintic s (picardDecode L lam k h₂ s) ξ‖ := by rw [integral_const_mul]
  _ ≤ Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, C_lip * ‖h₁ - h₂‖ * Real.exp (lam * |s|) :=
     mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi_d.const_mul _) hexp_i measurableSet_uIoc hpt_s) (Real.exp_pos _).le
  _ = (C_lip * ‖h₁ - h₂‖) * (Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, Real.exp (lam * |s|)) := by rw [integral_const_mul]; ring
  _ ≤ (C_lip * ‖h₁ - h₂‖) * (1 / lam) := mul_le_mul_of_nonneg_left (exp_neg_mul_integral_exp_le hlam_pos t) (mul_nonneg hClip_nn (norm_nonneg _))
  _ = (C_lip / lam) * ‖h₁ - h₂‖ := by ring
  _ ≤ (1 / 2 : ℝ) * ‖h₁ - h₂‖ := by
     refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
     rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 2), hlam]; dsimp only [C_lip]; linarith

lemma pc_volterra_picard_k_aux (f₀ : R3 → ℂ) {L R M : ℝ} {k : ℕ} (hR : 1 ≤ R)
  (hL_eq : L = 1 / (20 * Cpc * (2 * R) ^ 4)) (hM_pos : 0 < M) (hk : 4 ≤ k)
  (hφ_c : Continuous f₀) (hφ_int : Integrable f₀ volume)
  (hφ_L1 : ∫ ξ : R3, ‖f₀ ξ‖ ≤ R) (hφ_wk : ∀ ξ : R3, w k ξ * ‖f₀ ξ‖ ≤ M) :
  ∃ (g : ℝ → R3 → ℂ) (C : ℝ), 0 ≤ C ∧
    ContinuousOn (Function.uncurry g) (Icc (-L) L ×ˢ univ) ∧
    (∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖g t ξ‖ ≤ 2 * R) ∧
    (∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖g t ξ‖ ≤ C) ∧
    (∀ t ∈ Icc (-L) L, ∀ ξ : R3, g t ξ = f₀ ξ - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (g s) ξ) := by
 have hR_pos : 0 < R := by linarith
 have hCpc_pos := Cpc_pos
 have hCpc_ge1 := Cpc_ge_one
 have hL_pos : 0 < L := by rw [hL_eq]; positivity
 have hL_le1 : L ≤ 1 := by
  rw [hL_eq, div_le_one (by positivity)]
  have h16 : (1 : ℝ) ≤ (2 * R) ^ 4 := one_le_pow₀ (by linarith)
  nlinarith
 set μ : ℝ := 5 * Cpc * (2 : ℝ) ^ (4 * k) * (2 * R) ^ 4
 have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
 set B : ℝ := 2 * M * Real.exp (μ * L)
 have hB_pos : 0 < B := by dsimp only [B]; positivity
 set C_lip : ℝ := Cpc * (2 : ℝ) ^ (4 * k) * (5 * (2 * R) ^ 4 + 20 * B * (2 * R) ^ 3 * I₄)
 have hClip_nn : 0 ≤ C_lip := by dsimp only [C_lip]; have := I₄_pos; positivity
 set lam : ℝ := 2 * C_lip + 1
 have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
 let Dom := ↥(Icc (-L) L) × R3
 let E := Dom →ᵇ ℂ
 let S : Set E := {h | (∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖picardDecode L lam k h t ξ‖ ≤ 2 * R) ∧
   (∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k h t ξ‖ ≤ 2 * M * Real.exp (μ * |t|))}
 have hS_B : ∀ h ∈ S, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖picardDecode L lam k h t ξ‖ ≤ B := fun h hh t ht ξ =>
  (hh.2 t ht ξ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hμ_pos.le)) (by positivity))
 have hS_closed : IsClosed S := picard_S_closed hL_pos hM_pos hμ_pos hk
 obtain ⟨h0, hh0_apply⟩ : ∃ h0 : E, ∀ p : Dom, h0 p = ((Real.exp (-lam * |p.1.1|) * w k p.2 : ℝ) : ℂ) * f₀ p.2 :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
   (fun p : Dom => ((Real.exp (-lam * |p.1.1|) * w k p.2 : ℝ) : ℂ) * f₀ p.2)
   ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst).abs)).mul ((continuous_w k).comp continuous_snd))).mul (hφ_c.comp continuous_snd))
   M (fun p => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (w_pos k p.2)), mul_assoc]
    have hexp1 : Real.exp (-lam * |p.1.1|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg p.1.1])
    exact (mul_le_of_le_one_left (mul_nonneg (w_nonneg k p.2) (norm_nonneg _)) hexp1).trans (hφ_wk p.2)),
   fun p => congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _) p⟩
 have hcancel_wt : ∀ (t : ℝ) (ξ : R3), (((Real.exp (lam * |t|) * (w k ξ)⁻¹ : ℝ) : ℂ) * ((Real.exp (-lam * |t|) * w k ξ : ℝ) : ℂ)) = 1 := fun t ξ => by
  rw [← Complex.ofReal_mul]; norm_cast
  have hw_ne : w k ξ ≠ 0 := (w_pos k ξ).ne'
  calc Real.exp (lam * |t|) * (w k ξ)⁻¹ * (Real.exp (-lam * |t|) * w k ξ)
    = (Real.exp (lam * |t|) * Real.exp (-lam * |t|)) * ((w k ξ)⁻¹ * w k ξ) := by ring
   _ = 1 := by rw [← Real.exp_add, show lam * |t| + -lam * |t| = 0 by ring, Real.exp_zero, inv_mul_cancel₀ hw_ne, one_mul]
 have h0_dec : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, picardDecode L lam k h0 t ξ = f₀ ξ := fun t ht ξ => by
  dsimp only [picardDecode]; rw [dif_pos ht, hh0_apply (⟨t, ht⟩, ξ), ← mul_assoc, hcancel_wt, one_mul]
 have h0_mem : h0 ∈ S := by
  refine ⟨fun t ht => ?_, fun t ht ξ => ?_⟩
  · simp_rw [h0_dec t ht]; linarith
  · rw [h0_dec t ht ξ]; have hexp : 1 ≤ Real.exp (μ * |t|) := Real.one_le_exp (mul_nonneg hμ_pos.le (abs_nonneg t)); nlinarith [hφ_wk ξ]
 let gNew : E → ℝ → R3 → ℂ := fun h t ξ => f₀ ξ - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (picardDecode L lam k h s) ξ
 obtain ⟨Φ, hΦ_apply⟩ : ∃ Φ : E → E, ∀ (h : E) (p : Dom), Φ h p = ((Real.exp (-lam * |p.1.1|) * w k p.2 : ℝ) : ℂ) * gNew h p.1.1 p.2 :=
  ⟨fun h =>
    let hprop := pc_picard_gNew_props f₀ hL_pos hL_le1 hM_pos hlam_pos hk hφ_c hφ_wk h
    BoundedContinuousFunction.ofNormedAddCommGroup
     (fun p : Dom => ((Real.exp (-lam * |p.1.1|) * w k p.2 : ℝ) : ℂ) * gNew h p.1.1 p.2)
     ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst).abs)).mul ((continuous_w k).comp continuous_snd))).mul
      (hprop.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨p.1.2, trivial⟩)))
     hprop.2.choose (fun p => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (w_pos k p.2)), mul_assoc]
      have hexp1 : Real.exp (-lam * |p.1.1|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg p.1.1])
      exact (mul_le_of_le_one_left (mul_nonneg (w_nonneg k p.2) (norm_nonneg _)) hexp1).trans (hprop.2.choose_spec.2 p.1.1 p.1.2 p.2)),
   fun h p => congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _) p⟩
 have hΦ_dec : ∀ (h : E) {t : ℝ} (ht : t ∈ Icc (-L) L) (ξ : R3), picardDecode L lam k (Φ h) t ξ = gNew h t ξ := fun h {t} ht ξ => by
  dsimp only [picardDecode]; rw [dif_pos ht, hΦ_apply h (⟨t, ht⟩, ξ), ← mul_assoc, hcancel_wt, one_mul]
 have hΦ_mem : ∀ h ∈ S, Φ h ∈ S := fun h hh => by
  have hm := pc_picard_gNew_mem f₀ hR hL_eq rfl hM_pos hlam_pos hk hφ_c hφ_int hφ_L1 hφ_wk h hh.1 hh.2
  refine ⟨fun t ht => ?_, fun t ht ξ => ?_⟩
  · simp_rw [hΦ_dec h ht]; exact hm.1 t ht
  · rw [hΦ_dec h ht ξ]; exact hm.2 t ht ξ
 have hΦ_lip : ∀ h₁ ∈ S, ∀ h₂ ∈ S, ‖Φ h₁ - Φ h₂‖ ≤ (1 / 2 : ℝ) * ‖h₁ - h₂‖ := fun h₁ hh₁ h₂ hh₂ => by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
  have hsub : (Φ h₁ - Φ h₂) p = ((Real.exp (-lam * |p.1.1|) * w k p.2 : ℝ) : ℂ) *
    (-Complex.I * ((∫ s in (0 : ℝ)..p.1.1, pcQuintic s (picardDecode L lam k h₁ s) p.2) -
      (∫ s in (0 : ℝ)..p.1.1, pcQuintic s (picardDecode L lam k h₂ s) p.2))) := by
   change Φ h₁ p - Φ h₂ p = _; rw [hΦ_apply h₁ p, hΦ_apply h₂ p]; dsimp only [gNew]; ring
  rw [hsub]
  exact pc_picard_gNew_lip hL_pos hL_le1 hR_pos hB_pos hk rfl h₁ h₂ hh₁.1 hh₂.1 (hS_B h₁ hh₁) (hS_B h₂ hh₂) p
 obtain ⟨hstar, hstar_mem, hstar_fix, _⟩ := banach_fixed_point_closed hS_closed h0_mem hΦ_mem hΦ_lip
 refine ⟨picardDecode L lam k hstar, B, hB_pos.le, picardDecode_cont hL_pos hstar, hstar_mem.1, hS_B hstar hstar_mem, fun t ht ξ => ?_⟩
 nth_rw 1 [← hstar_fix]; rw [hΦ_dec hstar ht ξ]

lemma pc_volterra_picard_unique (f₀ : R3 → ℂ) {L R M : ℝ} (hL : 0 < L) (hL_le1 : L ≤ 1) (hR : 0 ≤ R) (hM : 0 ≤ M)
  {g₁ g₂ : ℝ → R3 → ℂ}
  (hg₁_c : ContinuousOn (Function.uncurry g₁) (Icc (-L) L ×ˢ univ))
  (hg₂_c : ContinuousOn (Function.uncurry g₂) (Icc (-L) L ×ˢ univ))
  (hg₁_L1 : ∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖g₁ t ξ‖ ≤ 2 * R)
  (hg₂_L1 : ∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖g₂ t ξ‖ ≤ 2 * R)
  (hg₁_M : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖g₁ t ξ‖ ≤ M)
  (hg₂_M : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖g₂ t ξ‖ ≤ M)
  (hg₁_eq : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, g₁ t ξ = f₀ ξ - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (g₁ s) ξ)
  (hg₂_eq : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, g₂ t ξ = f₀ ξ - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (g₂ s) ξ) :
  ∀ t ∈ Icc (-L) L, ∀ ξ : R3, g₁ t ξ = g₂ t ξ := by
 set C_lip : ℝ := Cpc * (2 : ℝ) ^ 16 * (5 * (2 * R) ^ 4 + 20 * M * (2 * R) ^ 3 * I₄)
 have hClip_nn : 0 ≤ C_lip := by dsimp only [C_lip]; have := I₄_pos; have := Cpc_pos; positivity
 set lam : ℝ := 2 * C_lip + 1
 have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
 let Dom := ↥(Icc (-L) L) × R3
 let F : Dom → ℝ := fun p => Real.exp (-lam * |p.1.1|) * w 4 p.2 * ‖g₁ p.1.1 p.2 - g₂ p.1.1 p.2‖
 have hF_nn : ∀ p : Dom, 0 ≤ F p := fun p => by dsimp only [F]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (w_nonneg 4 p.2)) (norm_nonneg _)
 have hF_bdd : BddAbove (Set.range F) := by
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only [F]
  have hexp1 : Real.exp (-lam * |p.1.1|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg p.1.1])
  have htri : w 4 p.2 * ‖g₁ p.1.1 p.2 - g₂ p.1.1 p.2‖ ≤ 2 * M := by
   have h1 := hg₁_M p.1.1 p.1.2 p.2; have h2 := hg₂_M p.1.1 p.1.2 p.2
   calc w 4 p.2 * ‖g₁ p.1.1 p.2 - g₂ p.1.1 p.2‖ ≤ w 4 p.2 * (‖g₁ p.1.1 p.2‖ + ‖g₂ p.1.1 p.2‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (w_nonneg 4 p.2)
    _ = w 4 p.2 * ‖g₁ p.1.1 p.2‖ + w 4 p.2 * ‖g₂ p.1.1 p.2‖ := by ring
    _ ≤ 2 * M := by linarith
  rw [mul_assoc]; exact (mul_le_of_le_one_left (mul_nonneg (w_nonneg 4 p.2) (norm_nonneg _)) hexp1).trans htri
 set D : ℝ := ⨆ p : Dom, F p
 haveI : Nonempty Dom := ⟨(⟨0, by linarith, hL.le⟩, 0)⟩
 have hD_nn : 0 ≤ D := le_trans (hF_nn (⟨0, by linarith, hL.le⟩, 0)) (le_ciSup hF_bdd _)
 have hg₁_int : ∀ s ∈ Icc (-L) L, Integrable (g₁ s) volume := fun s hs =>
  integrable_of_wk_bound le_rfl (continuousOn_univ.mp ((hg₁_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (hg₁_M s hs)
 have hg₂_int : ∀ s ∈ Icc (-L) L, Integrable (g₂ s) volume := fun s hs =>
  integrable_of_wk_bound le_rfl (continuousOn_univ.mp ((hg₂_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (hg₂_M s hs)
 have hqf_c1 := pcQuintic_continuous_param hg₁_c hg₁_M
 have hqf_c2 := pcQuintic_continuous_param hg₂_c hg₂_M
 have hF_le : ∀ p : Dom, F p ≤ (1 / 2 : ℝ) * D := fun p => by
  set t : ℝ := p.1.1; have ht : t ∈ Icc (-L) L := p.1.2; set ξ : R3 := p.2
  have hi1 : IntervalIntegrable (fun s => pcQuintic s (g₁ s) ξ) volume 0 t :=
   (((hqf_c1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s => pcQuintic s (g₂ s) ξ) volume 0 t :=
   (((hqf_c2.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).intervalIntegrable
  have hsub : g₁ t ξ - g₂ t ξ = -Complex.I * ∫ s in (0 : ℝ)..t, (pcQuintic s (g₁ s) ξ - pcQuintic s (g₂ s) ξ) := by
   rw [hg₁_eq t ht ξ, hg₂_eq t ht ξ, intervalIntegral.integral_sub hi1 hi2]; ring
  have hnorm_int : ‖g₁ t ξ - g₂ t ξ‖ ≤ ∫ s in uIoc (0 : ℝ) t, ‖pcQuintic s (g₁ s) ξ - pcQuintic s (g₂ s) ξ‖ := by
   rw [hsub, norm_mul, norm_neg, Complex.norm_I, one_mul]
   rcases le_total 0 t with hle | hle
   · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; exact norm_integral_le_integral_norm _
   · rw [intervalIntegral.integral_of_ge hle, norm_neg, Set.uIoc_of_ge hle]; exact norm_integral_le_integral_norm _
  have hcs_d : ContinuousOn (fun s : ℝ => ‖pcQuintic s (g₁ s) ξ - pcQuintic s (g₂ s) ξ‖) (Icc (-L) L) :=
   (((hqf_c1.sub hqf_c2).comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).norm
  have hi_d : IntegrableOn (fun s : ℝ => ‖pcQuintic s (g₁ s) ξ - pcQuintic s (g₂ s) ξ‖) (uIoc 0 t) volume :=
   (hcs_d.mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).integrableOn_Icc.mono_set Set.uIoc_subset_uIcc
  have hexp_i : IntegrableOn (fun s : ℝ => C_lip * D * Real.exp (lam * |s|)) (uIoc 0 t) volume :=
   ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).continuousOn.integrableOn_Icc (a := min 0 t) (b := max 0 t)).mono_set Set.uIoc_subset_uIcc
  have hpt_s : ∀ s ∈ uIoc 0 t, w 4 ξ * ‖pcQuintic s (g₁ s) ξ - pcQuintic s (g₂ s) ξ‖ ≤ C_lip * D * Real.exp (lam * |s|) := fun s hs => by
   have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht (Set.uIoc_subset_uIcc hs)
   set Ds : ℝ := Real.exp (lam * |s|) * D
   have hDs_nn : 0 ≤ Ds := by dsimp only [Ds]; positivity
   have hD_s : ∀ z : R3, w 4 z * ‖g₁ s z - g₂ s z‖ ≤ Ds := fun z => by
    have hle : F (⟨s, hs_icc⟩, z) ≤ D := le_ciSup hF_bdd (⟨s, hs_icc⟩, z)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (lam * |s|)).le
    dsimp only [F] at hmul
    have hcancel : Real.exp (lam * |s|) * (Real.exp (-lam * |s|) * w 4 z * ‖g₁ s z - g₂ s z‖) = w 4 z * ‖g₁ s z - g₂ s z‖ := by
     rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, show lam * |s| + -lam * |s| = 0 by ring, Real.exp_zero, one_mul]
    rwa [hcancel] at hmul
   have hLd_s : ∫ z : R3, ‖g₁ s z - g₂ s z‖ ≤ I₄ * Ds :=
    integral_norm_le_I₄_mul le_rfl hDs_nn ((hg₁_int s hs_icc).sub (hg₂_int s hs_icc)).1 hD_s
   exact (pcQuintic_diff_wk_le (k := 4) ((abs_le.mpr hs_icc).trans hL_le1) (hg₁_int s hs_icc) (hg₂_int s hs_icc)
    (by positivity) hM (by have := I₄_pos; positivity) hDs_nn
    (hg₁_L1 s hs_icc) (hg₂_L1 s hs_icc) (hg₁_M s hs_icc) (hg₂_M s hs_icc) hLd_s hD_s ξ).trans_eq (by dsimp only [C_lip, Ds]; ring)
  dsimp only [F]; rw [mul_assoc]
  calc Real.exp (-lam * |t|) * (w 4 ξ * ‖g₁ t ξ - g₂ t ξ‖)
    ≤ Real.exp (-lam * |t|) * (w 4 ξ * ∫ s in uIoc (0 : ℝ) t, ‖pcQuintic s (g₁ s) ξ - pcQuintic s (g₂ s) ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_int (w_nonneg 4 ξ)) (Real.exp_pos _).le
   _ = Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, w 4 ξ * ‖pcQuintic s (g₁ s) ξ - pcQuintic s (g₂ s) ξ‖ := by rw [integral_const_mul]
   _ ≤ Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, C_lip * D * Real.exp (lam * |s|) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi_d.const_mul _) hexp_i measurableSet_uIoc hpt_s) (Real.exp_pos _).le
   _ = (C_lip * D) * (Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, Real.exp (lam * |s|)) := by rw [integral_const_mul]; ring
   _ ≤ (C_lip * D) * (1 / lam) := mul_le_mul_of_nonneg_left (exp_neg_mul_integral_exp_le hlam_pos t) (mul_nonneg hClip_nn hD_nn)
   _ = (C_lip / lam) * D := by ring
   _ ≤ (1 / 2 : ℝ) * D := by
      refine mul_le_mul_of_nonneg_right ?_ hD_nn
      rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 2)]; dsimp only [lam]; linarith
 have hD_le : D ≤ (1 / 2 : ℝ) * D := ciSup_le hF_le
 have hD_zero : D = 0 := le_antisymm (by linarith) hD_nn
 intro t ht ξ
 have hFp : F (⟨t, ht⟩, ξ) ≤ 0 := hD_zero ▸ le_ciSup hF_bdd (⟨t, ht⟩, ξ)
 have hFp_z : F (⟨t, ht⟩, ξ) = 0 := le_antisymm hFp (hF_nn _)
 dsimp only [F] at hFp_z
 have hpos : 0 < Real.exp (-lam * |t|) * w 4 ξ := mul_pos (Real.exp_pos _) (w_pos 4 ξ)
 have hnz : ‖g₁ t ξ - g₂ t ξ‖ = 0 := by
  rcases mul_eq_zero.mp hFp_z with h0 | h0
  · linarith
  · exact h0
 exact sub_eq_zero.mp (norm_eq_zero.mp hnz)

lemma pc_volterra_picard_all_k (φ : SchwartzMap R3 ℂ) {R : ℝ} (hR : 1 ≤ R)
  (hφ_L1 : ∫ ξ : R3, ‖(φ : R3 → ℂ) ξ‖ ≤ R) :
  let L : ℝ := 1 / (20 * Cpc * (2 * R) ^ 4)
  ∃ g : ℝ → R3 → ℂ,
    ContinuousOn (Function.uncurry g) (Icc (-L) L ×ˢ univ) ∧
    (∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖g t ξ‖ ≤ 2 * R) ∧
    (∀ k : ℕ, ∃ C ≥ 0, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖g t ξ‖ ≤ C) ∧
    (∀ t ∈ Icc (-L) L, ∀ ξ : R3, g t ξ = (φ : R3 → ℂ) ξ - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (g s) ξ) := by
 intro L
 have hR_pos : 0 < R := by linarith
 have hCpc_pos := Cpc_pos
 have hCpc_ge1 := Cpc_ge_one
 have hL_pos : 0 < L := by dsimp only [L]; positivity
 have hL_le1 : L ≤ 1 := by
  dsimp only [L]; rw [div_le_one (by positivity)]
  have h16 : (1 : ℝ) ≤ (2 * R) ^ 4 := one_le_pow₀ (by linarith)
  nlinarith
 obtain ⟨M4, hM4_ge1, hφ_M4⟩ := schwartz_wk_bound φ 4
 obtain ⟨g4, C4, hC4_nn, hg4_c, hg4_L1, hg4_M4, hg4_eq⟩ :=
  pc_volterra_picard_k_aux (φ : R3 → ℂ) (L := L) (k := 4) hR rfl (by linarith) le_rfl φ.continuous φ.integrable hφ_L1 hφ_M4
 refine ⟨g4, hg4_c, hg4_L1, fun k => ?_, hg4_eq⟩
 set k' : ℕ := max k 4
 have hk'4 : 4 ≤ k' := le_max_right k 4
 obtain ⟨Mk, hMk_ge1, hφ_Mk⟩ := schwartz_wk_bound φ k'
 obtain ⟨gk, Ck, hCk_nn, hgk_c, hgk_L1, hgk_Mk, hgk_eq⟩ :=
  pc_volterra_picard_k_aux (φ : R3 → ℂ) (L := L) (k := k') hR rfl (by linarith) hk'4 φ.continuous φ.integrable hφ_L1 hφ_Mk
 have hgk_M4 : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖gk t ξ‖ ≤ max C4 Ck := fun t ht ξ =>
  (mul_le_mul_of_nonneg_right (w_mono hk'4 ξ) (norm_nonneg _)).trans ((hgk_Mk t ht ξ).trans (le_max_right _ _))
 have hg4_M4' : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖g4 t ξ‖ ≤ max C4 Ck := fun t ht ξ =>
  (hg4_M4 t ht ξ).trans (le_max_left _ _)
 have heq := pc_volterra_picard_unique (φ : R3 → ℂ) hL_pos hL_le1 hR_pos.le (le_trans hC4_nn (le_max_left _ _))
  hg4_c hgk_c hg4_L1 hgk_L1 hg4_M4' hgk_M4 hg4_eq hgk_eq
 refine ⟨Ck, hCk_nn, fun t ht ξ => ?_⟩
 rw [heq t ht ξ]
 exact (mul_le_mul_of_nonneg_right (w_mono (le_max_left k 4) ξ) (norm_nonneg _)).trans (hgk_Mk t ht ξ)

def RapidDecay (L : ℝ) (F : ℝ → R3 → ℂ) : Prop :=
 ContinuousOn (Function.uncurry F) (Icc (-L) L ×ˢ univ) ∧
 ∀ k : ℕ, ∃ C ≥ 0, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖F t ξ‖ ≤ C

lemma RapidDecay.integrable {L : ℝ} {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) {t : ℝ} (ht : t ∈ Icc (-L) L) :
  Integrable (F t) volume := by
 obtain ⟨C, _, hC⟩ := hF.2 4
 exact integrable_of_wk_bound le_rfl
  (continuousOn_univ.mp ((hF.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable
  (hC t ht)

lemma RapidDecay.L1_bound {L : ℝ} {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) :
  ∃ B ≥ 0, ∀ t ∈ Icc (-L) L, ∫ ξ : R3, ‖F t ξ‖ ≤ B := by
 obtain ⟨C, hC_nn, hC⟩ := hF.2 4
 exact ⟨I₄ * C, mul_nonneg I₄_pos.le hC_nn, fun t ht => integral_norm_le_I₄_mul le_rfl hC_nn (hF.integrable ht).1 (hC t ht)⟩

lemma RapidDecay.add {L : ℝ} {F G : ℝ → R3 → ℂ} (hF : RapidDecay L F) (hG : RapidDecay L G) :
  RapidDecay L (fun t ξ => F t ξ + G t ξ) := by
 refine ⟨hF.1.add hG.1, fun k => ?_⟩
 obtain ⟨C₁, hC₁_nn, hC₁⟩ := hF.2 k
 obtain ⟨C₂, hC₂_nn, hC₂⟩ := hG.2 k
 refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun t ht ξ => ?_⟩
 calc w k ξ * ‖F t ξ + G t ξ‖ ≤ w k ξ * (‖F t ξ‖ + ‖G t ξ‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (w_nonneg k ξ)
  _ = w k ξ * ‖F t ξ‖ + w k ξ * ‖G t ξ‖ := by ring
  _ ≤ C₁ + C₂ := add_le_add (hC₁ t ht ξ) (hC₂ t ht ξ)

lemma RapidDecay.const_mul {L : ℝ} {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) (c : ℂ) :
  RapidDecay L (fun t ξ => c * F t ξ) := by
 refine ⟨continuousOn_const.mul hF.1, fun k => ?_⟩
 obtain ⟨C, hC_nn, hC⟩ := hF.2 k
 refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC_nn, fun t ht ξ => ?_⟩
 rw [norm_mul]; calc w k ξ * (‖c‖ * ‖F t ξ‖) = ‖c‖ * (w k ξ * ‖F t ξ‖) := by ring
  _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC t ht ξ) (norm_nonneg c)

lemma RapidDecay.mul_t {L : ℝ} (hL : 0 < L) {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) :
  RapidDecay L (fun t ξ => (t : ℂ) * F t ξ) := by
 refine ⟨(Complex.continuous_ofReal.comp_continuousOn continuousOn_fst).mul hF.1, fun k => ?_⟩
 obtain ⟨C, hC_nn, hC⟩ := hF.2 k
 refine ⟨L * C, mul_nonneg hL.le hC_nn, fun t ht ξ => ?_⟩
 rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
 calc w k ξ * (|t| * ‖F t ξ‖) = |t| * (w k ξ * ‖F t ξ‖) := by ring
  _ ≤ L * C := mul_le_mul (abs_le.mpr ht) (hC t ht ξ) (mul_nonneg (w_nonneg k ξ) (norm_nonneg _)) hL.le

lemma RapidDecay.mul_coord {L : ℝ} {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) (j : Fin 3) :
  RapidDecay L (fun t ξ => (ξ j : ℂ) * F t ξ) := by
 have hc : ContinuousOn (fun p : ℝ × R3 => ((p.2 j : ℝ) : ℂ)) (Icc (-L) L ×ˢ univ) :=
  (Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp continuous_snd)).continuousOn
 refine ⟨hc.mul hF.1, fun k => ?_⟩
 obtain ⟨C, hC_nn, hC⟩ := hF.2 (k + 1)
 refine ⟨C, hC_nn, fun t ht ξ => ?_⟩
 rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
 have hj : |ξ j| ≤ 1 + ‖ξ‖ := by
  have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  linarith
 calc w k ξ * (|ξ j| * ‖F t ξ‖) ≤ w k ξ * ((1 + ‖ξ‖) * ‖F t ξ‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (norm_nonneg _)) (w_nonneg k ξ)
  _ = w (k + 1) ξ * ‖F t ξ‖ := by unfold w; rw [pow_succ]; ring
  _ ≤ C := hC t ht ξ

lemma RapidDecay.Mphase {L : ℝ} {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) :
  RapidDecay L (fun t => Mphase t (F t)) := by
 refine ⟨continuous_phase.continuousOn.mul hF.1, fun k => ?_⟩
 obtain ⟨C, hC_nn, hC⟩ := hF.2 k
 exact ⟨C, hC_nn, fun t ht ξ => by rw [norm_Mphase]; exact hC t ht ξ⟩

lemma RapidDecay.Mphase_neg {L : ℝ} {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) :
  RapidDecay L (fun t => _root_.NLSCriticalSubcritR4H1H2.Mphase (-t) (F t)) := by
 have hp : ContinuousOn (fun p : ℝ × R3 => phase (-p.1) p.2) (Icc (-L) L ×ˢ univ) :=
  ((continuous_phase.continuousOn (s := univ)).comp (continuousOn_fst.neg.prodMk continuousOn_snd) (fun _ _ => trivial)).congr fun _ _ => rfl
 refine ⟨hp.mul hF.1, fun k => ?_⟩
 obtain ⟨C, hC_nn, hC⟩ := hF.2 k
 exact ⟨C, hC_nn, fun t ht ξ => by rw [norm_Mphase]; exact hC t ht ξ⟩

lemma RapidDecay.conjFlip {L : ℝ} {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) :
  RapidDecay L (fun t => conjFlip (F t)) := by
 have hneg : ContinuousOn (fun p : ℝ × R3 => (p.1, -p.2)) (Icc (-L) L ×ˢ univ) := continuousOn_fst.prodMk continuousOn_snd.neg
 refine ⟨Complex.conjCLE.continuous.comp_continuousOn ((hF.1.comp hneg (fun p hp => ⟨hp.1, trivial⟩)).congr fun _ _ => rfl), fun k => ?_⟩
 obtain ⟨C, hC_nn, hC⟩ := hF.2 k
 exact ⟨C, hC_nn, fun t ht ξ => by rw [norm_conjFlip, ← w_neg k ξ]; exact hC t ht (-ξ)⟩

lemma RapidDecay.conv {L : ℝ} {F G : ℝ → R3 → ℂ} (hF : RapidDecay L F) (hG : RapidDecay L G) :
  RapidDecay L (fun t => conv (F t) (G t)) := by
 obtain ⟨MF4, _, hMF4⟩ := hF.2 4
 obtain ⟨MG4, _, hMG4⟩ := hG.2 4
 obtain ⟨LF, hLF_nn, hLF⟩ := hF.L1_bound
 obtain ⟨LG, hLG_nn, hLG⟩ := hG.L1_bound
 refine ⟨conv_continuous_param hF.1 hG.1 hMF4 hMG4, fun k => ?_⟩
 obtain ⟨MF, hMF_nn, hMF⟩ := hF.2 k
 obtain ⟨MG, hMG_nn, hMG⟩ := hG.2 k
 exact ⟨(2 : ℝ) ^ k * (MF * LG + LF * MG), by positivity, fun t ht ξ =>
  conv_wk_le (hF.integrable ht) (hG.integrable ht) (hLF t ht) (hLG t ht) (hMF t ht) (hMG t ht) hMF_nn hMG_nn ξ⟩

lemma RapidDecay.intervalIntegral {L : ℝ} (hL : 0 < L) {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) :
  RapidDecay L (fun t ξ => ∫ s in (0 : ℝ)..t, F s ξ) := by
 refine ⟨continuousOn_intervalIntegral_param hL hF.1, fun k => ?_⟩
 obtain ⟨C, hC_nn, hC⟩ := hF.2 k
 refine ⟨L * C, mul_nonneg hL.le hC_nn, fun t ht ξ => ?_⟩
 have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
  (f := fun s => F s ξ) (C := C * (w k ξ)⁻¹) fun s hs => by
   have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht (Set.uIoc_subset_uIcc hs)
   have h1 := hC s hs_icc ξ
   rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos k ξ)).mpr (by linarith)
 rw [sub_zero] at hbd
 have hmul := mul_le_mul_of_nonneg_left hbd (w_nonneg k ξ)
 have hw_ne : w k ξ ≠ 0 := (w_pos k ξ).ne'
 have heq : w k ξ * (C * (w k ξ)⁻¹ * |t|) = |t| * C := by field_simp [hw_ne]
 rw [heq] at hmul
 exact hmul.trans (mul_le_mul_of_nonneg_right (abs_le.mpr ht) hC_nn)

lemma RapidDecay.quadKernel {L : ℝ} {g : ℝ → R3 → ℂ} (hg : RapidDecay L g) :
  RapidDecay L (fun t => quadKernel t (g t)) :=
 let ha := hg.Mphase; let hb := ha.conjFlip
 hb.conv (ha.conv (hb.conv ha))

lemma RapidDecay.uniform_wk_shift_tendsto {L : ℝ} (hL : 0 < L) {F : ℝ → R3 → ℂ} (hF : RapidDecay L F)
  (r : Fin 3) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
  ∃ δ > (0 : ℝ), ∀ h : ℝ, |h| < δ → ∀ t ∈ Icc (-L) L, ∀ ξ : R3,
    w k ξ * ‖F t (ξ + h • e3 r) - F t ξ‖ ≤ ε := by
 obtain ⟨C, hC_nn, hC⟩ := hF.2 (k + 1)
 set M : ℝ := ((2 : ℝ) ^ (k + 1) + 1) * C + 1
 have hM_pos : 0 < M := by dsimp only [M]; positivity
 set R₀ : ℝ := M / ε + 1
 have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
 have hK : IsCompact (Icc (-L) L ×ˢ Metric.closedBall (0 : R3) (R₀ + 1)) :=
  isCompact_Icc.prod (isCompact_closedBall 0 (R₀ + 1))
 have huc : UniformContinuousOn (Function.uncurry F) (Icc (-L) L ×ˢ Metric.closedBall (0 : R3) (R₀ + 1)) :=
  hK.uniformContinuousOn_of_continuous (hF.1.mono (Set.prod_mono Subset.rfl (subset_univ _)))
 obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (1 + R₀) ^ k) (by positivity)
 refine ⟨min (min δ₁ 1) (1 / 2), by positivity, fun h hh t ht ξ => ?_⟩
 have hh_1 : |h| ≤ 1 := le_trans hh.le ((min_le_right _ _).trans (by norm_num))
 have hh_d1 : |h| < δ₁ := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
 by_cases hR : ‖ξ‖ ≤ R₀
 · have hξ1 : ξ ∈ Metric.closedBall (0 : R3) (R₀ + 1) := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
   have hξ2 : ξ + h • e3 r ∈ Metric.closedBall (0 : R3) (R₀ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖ξ + h • e3 r‖ ≤ ‖ξ‖ + ‖h • e3 r‖ := norm_add_le _ _
     _ = ‖ξ‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, norm_e3, mul_one]
     _ ≤ R₀ + 1 := by linarith
   have hdist : dist (t, ξ + h • e3 r) (t, ξ) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_e3, mul_one]
    exact hh_d1
   have hdiff := hδ₁ (t, ξ + h • e3 r) ⟨ht, hξ2⟩ (t, ξ) ⟨ht, hξ1⟩ hdist
   rw [dist_eq_norm] at hdiff
   have hw_le : w k ξ ≤ (1 + R₀) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
   calc w k ξ * ‖F t (ξ + h • e3 r) - F t ξ‖ ≤ (1 + R₀) ^ k * (ε / (1 + R₀) ^ k) :=
      mul_le_mul hw_le hdiff.le (norm_nonneg _) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)
 · push Not at hR
   have hw_shift : w (k + 1) ξ ≤ (2 : ℝ) ^ (k + 1) * w (k + 1) (ξ + h • e3 r) := by
    have h1 : 1 + ‖ξ‖ ≤ 2 * (1 + ‖ξ + h • e3 r‖) := by
     have htri : ‖ξ‖ ≤ ‖ξ + h • e3 r‖ + ‖-(h • e3 r)‖ := by simpa only [add_neg_cancel_right] using norm_add_le (ξ + h • e3 r) (-(h • e3 r))
     rw [norm_neg, norm_smul, Real.norm_eq_abs, norm_e3, mul_one] at htri
     linarith [norm_nonneg (ξ + h • e3 r)]
    calc w (k + 1) ξ = (1 + ‖ξ‖) ^ (k + 1) := rfl
     _ ≤ (2 * (1 + ‖ξ + h • e3 r‖)) ^ (k + 1) := pow_le_pow_left₀ (by positivity) h1 (k + 1)
     _ = (2 : ℝ) ^ (k + 1) * w (k + 1) (ξ + h • e3 r) := mul_pow _ _ _
   have hsum_le : w (k + 1) ξ * ‖F t (ξ + h • e3 r) - F t ξ‖ ≤ M := by
    have h1 : w (k + 1) ξ * ‖F t (ξ + h • e3 r)‖ ≤ (2 : ℝ) ^ (k + 1) * C :=
     (mul_le_mul_of_nonneg_right hw_shift (norm_nonneg _)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC t ht _) (by positivity))
    have h2 : w (k + 1) ξ * ‖F t ξ‖ ≤ C := hC t ht ξ
    calc w (k + 1) ξ * ‖F t (ξ + h • e3 r) - F t ξ‖
      ≤ w (k + 1) ξ * (‖F t (ξ + h • e3 r)‖ + ‖F t ξ‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (w_nonneg (k + 1) ξ)
     _ = w (k + 1) ξ * ‖F t (ξ + h • e3 r)‖ + w (k + 1) ξ * ‖F t ξ‖ := by ring
     _ ≤ (2 : ℝ) ^ (k + 1) * C + C := add_le_add h1 h2
     _ ≤ M := by dsimp only [M]; linarith
   have h1_mul : (1 + ‖ξ‖) * (w k ξ * ‖F t (ξ + h • e3 r) - F t ξ‖) ≤ M := by
    simpa only [w, pow_succ, mul_assoc, mul_comm (1 + ‖ξ‖)] using hsum_le
   have hden : M / ε ≤ 1 + ‖ξ‖ := by dsimp only [R₀] at hR; linarith
   have hmul_ε : (M / ε) * (w k ξ * ‖F t (ξ + h • e3 r) - F t ξ‖) ≤ M :=
    (mul_le_mul_of_nonneg_right hden (mul_nonneg (w_nonneg k ξ) (norm_nonneg _))).trans h1_mul
   have hdiv := mul_le_mul_of_nonneg_left hmul_ε (div_nonneg hε.le hM_pos.le)
   have heqL : (ε / M) * ((M / ε) * (w k ξ * ‖F t (ξ + h • e3 r) - F t ξ‖)) = w k ξ * ‖F t (ξ + h • e3 r) - F t ξ‖ := by
    field_simp [hM_pos.ne', hε.ne']
   have heqR : (ε / M) * M = ε := by field_simp [hM_pos.ne']
   rwa [heqL, heqR] at hdiv

noncomputable def linVolterra (Q F : ℝ → R3 → ℂ) (t : ℝ) (ξ : R3) : ℂ :=
 -Complex.I * ∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (F s)) (Q s)) ξ

lemma linear_volterra_gronwall {L : ℝ} (hL : 0 < L) {Q : ℝ → R3 → ℂ} (hQ : RapidDecay L Q) :
  ∃ C_gr : ℝ, 0 < C_gr ∧ ∀ {H : ℝ → R3 → ℂ} {ε : ℝ}, 0 ≤ ε →
    ContinuousOn (Function.uncurry H) (Icc (-L) L ×ˢ univ) →
    (∃ B ≥ 0, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖H t ξ‖ ≤ B) →
    (∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖H t ξ - linVolterra Q H t ξ‖ ≤ ε) →
    ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖H t ξ‖ ≤ C_gr * ε := by
 obtain ⟨LQ, hLQ_nn, hLQ⟩ := hQ.L1_bound
 obtain ⟨MQ, hMQ_nn, hMQ⟩ := hQ.2 4
 set C_lin : ℝ := (2 : ℝ) ^ 4 * (LQ + I₄ * MQ)
 have hClin_nn : 0 ≤ C_lin := by dsimp only [C_lin]; have := I₄_pos; positivity
 set lam : ℝ := 2 * C_lin + 1
 have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
 refine ⟨2 * Real.exp (lam * L), by positivity, fun {H ε} hε hH_c ⟨B, hB_nn, hB⟩ hres => ?_⟩
 let Dom := ↥(Icc (-L) L) × R3
 let F : Dom → ℝ := fun p => Real.exp (-lam * |p.1.1|) * w 4 p.2 * ‖H p.1.1 p.2‖
 have hF_nn : ∀ p : Dom, 0 ≤ F p := fun p => by dsimp only [F]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (w_nonneg 4 p.2)) (norm_nonneg _)
 have hF_bdd : BddAbove (Set.range F) := by
  refine ⟨B, ?_⟩; rintro _ ⟨p, rfl⟩; dsimp only [F]; rw [mul_assoc]
  have hexp1 : Real.exp (-lam * |p.1.1|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg p.1.1])
  exact (mul_le_of_le_one_left (mul_nonneg (w_nonneg 4 p.2) (norm_nonneg _)) hexp1).trans (hB p.1.1 p.1.2 p.2)
 set D : ℝ := ⨆ p : Dom, F p
 haveI : Nonempty Dom := ⟨(⟨0, by linarith, hL.le⟩, 0)⟩
 have hD_nn : 0 ≤ D := le_trans (hF_nn (⟨0, by linarith, hL.le⟩, 0)) (le_ciSup hF_bdd _)
 have hH_int : ∀ s ∈ Icc (-L) L, Integrable (H s) volume := fun s hs =>
  integrable_of_wk_bound le_rfl (continuousOn_univ.mp ((hH_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (hB s hs)
 have hconv_c : ContinuousOn (fun p : ℝ × R3 => Mphase (-p.1) (conv (Mphase p.1 (H p.1)) (Q p.1)) p.2) (Icc (-L) L ×ˢ univ) := by
  have ha_c : ContinuousOn (Function.uncurry (fun s => Mphase s (H s))) (Icc (-L) L ×ˢ univ) := (continuous_phase.continuousOn.mul hH_c).congr fun _ _ => rfl
  have hc1 := conv_continuous_param ha_c hQ.1 (fun s hs z => by rw [norm_Mphase]; exact hB s hs z) hMQ
  have hp_neg : ContinuousOn (fun p : ℝ × R3 => phase (-p.1) p.2) (Icc (-L) L ×ˢ univ) :=
   ((continuous_phase.continuousOn (s := univ)).comp (continuousOn_fst.neg.prodMk continuousOn_snd) (fun _ _ => trivial)).congr fun _ _ => rfl
  exact hp_neg.mul hc1
 have hF_le : ∀ p : Dom, F p ≤ ε + (1 / 2 : ℝ) * D := fun p => by
  set t : ℝ := p.1.1; have ht : t ∈ Icc (-L) L := p.1.2; set ξ : R3 := p.2
  have htri : ‖H t ξ‖ ≤ ‖H t ξ - linVolterra Q H t ξ‖ + ‖linVolterra Q H t ξ‖ := by
   simpa only [sub_add_cancel] using norm_add_le (H t ξ - linVolterra Q H t ξ) (linVolterra Q H t ξ)
  have hnorm_v : ‖linVolterra Q H t ξ‖ ≤ ∫ s in uIoc (0 : ℝ) t, ‖Mphase (-s) (conv (Mphase s (H s)) (Q s)) ξ‖ := by
   unfold linVolterra; rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
   rcases le_total 0 t with hle | hle
   · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; exact norm_integral_le_integral_norm _
   · rw [intervalIntegral.integral_of_ge hle, norm_neg, Set.uIoc_of_ge hle]; exact norm_integral_le_integral_norm _
  have hcs_v : ContinuousOn (fun s : ℝ => ‖Mphase (-s) (conv (Mphase s (H s)) (Q s)) ξ‖) (Icc (-L) L) :=
   ((hconv_c.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).norm
  have hi_v : IntegrableOn (fun s : ℝ => ‖Mphase (-s) (conv (Mphase s (H s)) (Q s)) ξ‖) (uIoc 0 t) volume :=
   (hcs_v.mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).integrableOn_Icc.mono_set Set.uIoc_subset_uIcc
  have hexp_i : IntegrableOn (fun s : ℝ => C_lin * D * Real.exp (lam * |s|)) (uIoc 0 t) volume :=
   ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).continuousOn.integrableOn_Icc (a := min 0 t) (b := max 0 t)).mono_set Set.uIoc_subset_uIcc
  have hpt_s : ∀ s ∈ uIoc 0 t, w 4 ξ * ‖Mphase (-s) (conv (Mphase s (H s)) (Q s)) ξ‖ ≤ C_lin * D * Real.exp (lam * |s|) := fun s hs => by
   have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht (Set.uIoc_subset_uIcc hs)
   set Ds : ℝ := Real.exp (lam * |s|) * D
   have hDs_nn : 0 ≤ Ds := by dsimp only [Ds]; positivity
   have hD_s : ∀ z : R3, w 4 z * ‖Mphase s (H s) z‖ ≤ Ds := fun z => by
    rw [norm_Mphase]
    have hle : F (⟨s, hs_icc⟩, z) ≤ D := le_ciSup hF_bdd (⟨s, hs_icc⟩, z)
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (lam * |s|)).le
    dsimp only [F] at hmul
    have hcancel : Real.exp (lam * |s|) * (Real.exp (-lam * |s|) * w 4 z * ‖H s z‖) = w 4 z * ‖H s z‖ := by
     rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, show lam * |s| + -lam * |s| = 0 by ring, Real.exp_zero, one_mul]
    rwa [hcancel] at hmul
   have hLd_s : ∫ z : R3, ‖Mphase s (H s) z‖ ≤ I₄ * Ds :=
    integral_norm_le_I₄_mul le_rfl hDs_nn (integrable_Mphase (hH_int s hs_icc)).1 hD_s
   rw [norm_Mphase]
   exact (conv_wk_le (integrable_Mphase (hH_int s hs_icc)) (hQ.integrable hs_icc) hLd_s (hLQ s hs_icc) hD_s (hMQ s hs_icc) hDs_nn hMQ_nn ξ).trans_eq (by dsimp only [C_lin, Ds]; ring)
  have hexp1 : Real.exp (-lam * |t|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
  dsimp only [F]; rw [mul_assoc]
  calc Real.exp (-lam * |t|) * (w 4 ξ * ‖H t ξ‖)
   _ ≤ Real.exp (-lam * |t|) * (w 4 ξ * ‖H t ξ - linVolterra Q H t ξ‖) + Real.exp (-lam * |t|) * (w 4 ξ * ‖linVolterra Q H t ξ‖) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (w_nonneg 4 ξ)) (Real.exp_pos (-lam * |t|)).le; linarith
   _ ≤ 1 * ε + Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, w 4 ξ * ‖Mphase (-s) (conv (Mphase s (H s)) (Q s)) ξ‖ := by
      refine add_le_add (mul_le_mul hexp1 (hres t ht ξ) (mul_nonneg (w_nonneg 4 ξ) (norm_nonneg _)) zero_le_one) ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_v (w_nonneg 4 ξ)) (Real.exp_pos _).le
   _ ≤ ε + Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, C_lin * D * Real.exp (lam * |s|) := by
      rw [one_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi_v.const_mul _) hexp_i measurableSet_uIoc hpt_s) (Real.exp_pos _).le)
   _ = ε + (C_lin * D) * (Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, Real.exp (lam * |s|)) := by rw [integral_const_mul]; ring
   _ ≤ ε + (C_lin * D) * (1 / lam) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_neg_mul_integral_exp_le hlam_pos t) (mul_nonneg hClin_nn hD_nn))
   _ ≤ ε + (1 / 2 : ℝ) * D := by
      refine add_le_add le_rfl ?_
      rw [show (C_lin * D) * (1 / lam) = (C_lin / lam) * D by ring]
      refine mul_le_mul_of_nonneg_right ?_ hD_nn
      rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 2)]; dsimp only [lam]; linarith
 have hD_le : D ≤ ε + (1 / 2 : ℝ) * D := ciSup_le hF_le
 have hD_2e : D ≤ 2 * ε := by linarith
 intro t ht ξ
 have h1 : F (⟨t, ht⟩, ξ) ≤ 2 * ε := (le_ciSup hF_bdd (⟨t, ht⟩, ξ)).trans hD_2e
 have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * |t|)).le
 dsimp only [F] at hmul
 have hcancel : Real.exp (lam * |t|) * (Real.exp (-lam * |t|) * w 4 ξ * ‖H t ξ‖) = w 4 ξ * ‖H t ξ‖ := by
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, show lam * |t| + -lam * |t| = 0 by ring, Real.exp_zero, one_mul]
 rw [hcancel] at hmul
 have hexpL : Real.exp (lam * |t|) ≤ Real.exp (lam * L) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hlam_pos.le)
 exact hmul.trans (by nlinarith)

lemma linear_volterra_solve_k {L : ℝ} (hL : 0 < L) {Q F₀ : ℝ → R3 → ℂ} (hQ : RapidDecay L Q) (hF₀ : RapidDecay L F₀)
  {k : ℕ} (hk : 4 ≤ k) :
  ∃ (H : ℝ → R3 → ℂ) (C : ℝ), 0 ≤ C ∧
    ContinuousOn (Function.uncurry H) (Icc (-L) L ×ˢ univ) ∧
    (∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖H t ξ‖ ≤ C) ∧
    (∀ t ∈ Icc (-L) L, ∀ ξ : R3, H t ξ = F₀ t ξ + linVolterra Q H t ξ) := by
 obtain ⟨LQ, hLQ_nn, hLQ⟩ := hQ.L1_bound
 obtain ⟨MQ, hMQ_nn, hMQ⟩ := hQ.2 k
 obtain ⟨MQ4, _, hMQ4⟩ := hQ.2 4
 obtain ⟨MF₀, hMF₀_nn, hMF₀⟩ := hF₀.2 k
 set C_lin : ℝ := (2 : ℝ) ^ k * (LQ + I₄ * MQ)
 have hClin_nn : 0 ≤ C_lin := by dsimp only [C_lin]; have := I₄_pos; positivity
 set lam : ℝ := 2 * C_lin + 1
 have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
 let Dom := ↥(Icc (-L) L) × R3
 let E := Dom →ᵇ ℂ
 let decode : E → ℝ → R3 → ℂ := fun h t ξ =>
  if ht : t ∈ Icc (-L) L then ((Real.exp (lam * |t|) * (w k ξ)⁻¹ : ℝ) : ℂ) * h (⟨t, ht⟩, ξ) else 0
 have hdec_norm : ∀ (h : E) {t : ℝ} (ht : t ∈ Icc (-L) L) (ξ : R3),
   w k ξ * ‖decode h t ξ‖ = Real.exp (lam * |t|) * ‖h (⟨t, ht⟩, ξ)‖ := fun h {t} ht ξ => by
  dsimp only [decode]; rw [dif_pos ht, norm_mul, Complex.norm_real, Real.norm_eq_abs,
   abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (w_pos k ξ)))]
  have hw_ne : w k ξ ≠ 0 := (w_pos k ξ).ne'
  field_simp [hw_ne]
 have hdec_cont : ∀ h : E, ContinuousOn (Function.uncurry (decode h)) (Icc (-L) L ×ˢ univ) := fun h => by
  have hclamp : Continuous (fun q : ℝ × R3 => (⟨max (-L) (min L q.1), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩ : ↥(Icc (-L) L))) :=
   Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_fst)) _
  have hcl : ContinuousOn (fun q : ℝ × R3 => ((Real.exp (lam * |q.1|) * (w k q.2)⁻¹ : ℝ) : ℂ) * h (⟨max (-L) (min L q.1), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩, q.2)) (Icc (-L) L ×ˢ univ) :=
   ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).mul
    ((continuous_w k).comp continuous_snd |>.inv₀ fun q => (w_pos k q.2).ne'))).mul (h.continuous.comp (hclamp.prodMk continuous_snd))).continuousOn
  refine hcl.congr fun q hq => ?_
  dsimp only [Function.uncurry, decode]; rw [dif_pos hq.1]
  have hq_cl : max (-L) (min L q.1) = q.1 := by rw [min_eq_right hq.1.2, max_eq_right hq.1.1]
  have hsub : (⟨max (-L) (min L q.1), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩ : ↥(Icc (-L) L)) = ⟨q.1, hq.1⟩ := Subtype.ext hq_cl
  congr 1; exact congrArg (fun a => h (a, q.2)) hsub.symm
 let hNew : E → ℝ → R3 → ℂ := fun h t ξ => F₀ t ξ + linVolterra Q (decode h) t ξ
 have hhNew_props : ∀ h : E,
   ContinuousOn (Function.uncurry (hNew h)) (Icc (-L) L ×ˢ univ) ∧
   ∃ C_h ≥ 0, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖hNew h t ξ‖ ≤ C_h := fun h => by
  set Mh : ℝ := Real.exp (lam * L) * ‖h‖
  have hMh_nn : 0 ≤ Mh := by dsimp only [Mh]; positivity
  have hdec_bd : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w k ξ * ‖decode h t ξ‖ ≤ Mh := fun t ht ξ => by
   rw [hdec_norm h ht ξ]
   exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hlam_pos.le))
    (BoundedContinuousFunction.norm_coe_le_norm h (⟨t, ht⟩, ξ)) (norm_nonneg _) (Real.exp_pos _).le
  have hdec_int : ∀ s ∈ Icc (-L) L, Integrable (decode h s) volume := fun s hs =>
   integrable_of_wk_bound hk (continuousOn_univ.mp (((hdec_cont h).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (hdec_bd s hs)
  have hconv_c : ContinuousOn (fun p : ℝ × R3 => Mphase (-p.1) (conv (Mphase p.1 (decode h p.1)) (Q p.1)) p.2) (Icc (-L) L ×ˢ univ) := by
   have ha_c : ContinuousOn (Function.uncurry (fun s => Mphase s (decode h s))) (Icc (-L) L ×ˢ univ) := (continuous_phase.continuousOn.mul (hdec_cont h)).congr fun _ _ => rfl
   have hc1 := conv_continuous_param ha_c hQ.1 (fun s hs z => by rw [norm_Mphase]; exact (mul_le_mul_of_nonneg_right (w_mono hk z) (norm_nonneg _)).trans (hdec_bd s hs z)) hMQ4
   have hp_neg : ContinuousOn (fun p : ℝ × R3 => phase (-p.1) p.2) (Icc (-L) L ×ˢ univ) :=
    ((continuous_phase.continuousOn (s := univ)).comp (continuousOn_fst.neg.prodMk continuousOn_snd) (fun _ _ => trivial)).congr fun _ _ => rfl
   exact hp_neg.mul hc1
  refine ⟨hF₀.1.add (continuousOn_const.mul (continuousOn_intervalIntegral_param hL hconv_c)),
   MF₀ + L * (C_lin * Mh), by positivity, fun t ht ξ => ?_⟩
  have hbd_v : w k ξ * ‖linVolterra Q (decode h) t ξ‖ ≤ L * (C_lin * Mh) := by
   unfold linVolterra; rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
   have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun s => Mphase (-s) (conv (Mphase s (decode h s)) (Q s)) ξ) (C := (C_lin * Mh) * (w k ξ)⁻¹) fun s hs => by
     have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht (Set.uIoc_subset_uIcc hs)
     have hLd : ∫ z : R3, ‖Mphase s (decode h s) z‖ ≤ I₄ * Mh :=
      integral_norm_le_I₄_mul hk hMh_nn (integrable_Mphase (hdec_int s hs_icc)).1 (fun z => by rw [norm_Mphase]; exact hdec_bd s hs_icc z)
     have hcw : w k ξ * ‖Mphase (-s) (conv (Mphase s (decode h s)) (Q s)) ξ‖ ≤ C_lin * Mh := by
      rw [norm_Mphase]
      exact (conv_wk_le (integrable_Mphase (hdec_int s hs_icc)) (hQ.integrable hs_icc) hLd (hLQ s hs_icc)
       (fun z => by rw [norm_Mphase]; exact hdec_bd s hs_icc z) (hMQ s hs_icc) hMh_nn hMQ_nn ξ).trans_eq (by dsimp only [C_lin]; ring)
     rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos k ξ)).mpr (by linarith)
   rw [sub_zero] at h1
   have h2 := mul_le_mul_of_nonneg_left h1 (w_nonneg k ξ)
   have hw_ne : w k ξ ≠ 0 := (w_pos k ξ).ne'
   have heq : w k ξ * (C_lin * Mh * (w k ξ)⁻¹ * |t|) = |t| * (C_lin * Mh) := by field_simp [hw_ne]
   rw [heq] at h2
   exact h2.trans (mul_le_mul_of_nonneg_right (abs_le.mpr ht) (mul_nonneg hClin_nn hMh_nn))
  calc w k ξ * ‖hNew h t ξ‖ ≤ w k ξ * (‖F₀ t ξ‖ + ‖linVolterra Q (decode h) t ξ‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (w_nonneg k ξ)
   _ = w k ξ * ‖F₀ t ξ‖ + w k ξ * ‖linVolterra Q (decode h) t ξ‖ := by ring
   _ ≤ MF₀ + L * (C_lin * Mh) := add_le_add (hMF₀ t ht ξ) hbd_v
 let Φ : E → E := fun h =>
  let hprop := hhNew_props h
  BoundedContinuousFunction.ofNormedAddCommGroup
   (fun p : Dom => ((Real.exp (-lam * |p.1.1|) * w k p.2 : ℝ) : ℂ) * hNew h p.1.1 p.2)
   ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst).abs)).mul ((continuous_w k).comp continuous_snd))).mul
    (hprop.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨p.1.2, trivial⟩)))
   hprop.2.choose (fun p => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (w_pos k p.2)), mul_assoc]
    have hexp1 : Real.exp (-lam * |p.1.1|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg p.1.1])
    exact (mul_le_of_le_one_left (mul_nonneg (w_nonneg k p.2) (norm_nonneg _)) hexp1).trans (hprop.2.choose_spec.2 p.1.1 p.1.2 p.2))
 have hΦ_apply : ∀ (h : E) (p : Dom), Φ h p = ((Real.exp (-lam * |p.1.1|) * w k p.2 : ℝ) : ℂ) * hNew h p.1.1 p.2 :=
  fun h p => congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _) p
 have hΦ_dec : ∀ (h : E) {t : ℝ} (ht : t ∈ Icc (-L) L) (ξ : R3), decode (Φ h) t ξ = hNew h t ξ := fun h {t} ht ξ => by
  dsimp only [decode]; rw [dif_pos ht, hΦ_apply h (⟨t, ht⟩, ξ), ← mul_assoc]
  have h1 : (((Real.exp (lam * |t|) * (w k ξ)⁻¹ : ℝ) : ℂ) * ((Real.exp (-lam * |t|) * w k ξ : ℝ) : ℂ)) = 1 := by
   rw [← Complex.ofReal_mul]; norm_cast
   have hw_ne : w k ξ ≠ 0 := (w_pos k ξ).ne'
   calc Real.exp (lam * |t|) * (w k ξ)⁻¹ * (Real.exp (-lam * |t|) * w k ξ)
     = (Real.exp (lam * |t|) * Real.exp (-lam * |t|)) * ((w k ξ)⁻¹ * w k ξ) := by ring
    _ = 1 := by rw [← Real.exp_add, show lam * |t| + -lam * |t| = 0 by ring, Real.exp_zero, inv_mul_cancel₀ hw_ne, one_mul]
  rw [h1, one_mul]
 have hΦ_lip : ∀ h₁ ∈ (univ : Set E), ∀ h₂ ∈ (univ : Set E), ‖Φ h₁ - Φ h₂‖ ≤ (1 / 2 : ℝ) * ‖h₁ - h₂‖ := fun h₁ _ h₂ _ => by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
  set t : ℝ := p.1.1; have ht : t ∈ Icc (-L) L := p.1.2; set ξ : R3 := p.2
  have hdec_int : ∀ (h : E) (s : ℝ), s ∈ Icc (-L) L → Integrable (decode h s) volume := fun h s hs => by
   refine integrable_of_wk_bound hk (continuousOn_univ.mp (((hdec_cont h).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable
    (C := Real.exp (lam * L) * ‖h‖) (fun z => by
     rw [hdec_norm h hs z]
     exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hlam_pos.le))
      (BoundedContinuousFunction.norm_coe_le_norm h (⟨s, hs⟩, z)) (norm_nonneg _) (Real.exp_pos _).le)
  have hconv_c : ∀ h : E, ContinuousOn (fun q : ℝ × R3 => Mphase (-q.1) (conv (Mphase q.1 (decode h q.1)) (Q q.1)) q.2) (Icc (-L) L ×ˢ univ) := fun h => by
   have ha_c : ContinuousOn (Function.uncurry (fun s => Mphase s (decode h s))) (Icc (-L) L ×ˢ univ) := (continuous_phase.continuousOn.mul (hdec_cont h)).congr fun _ _ => rfl
   have hc1 := conv_continuous_param ha_c hQ.1 (Mf := Real.exp (lam * L) * ‖h‖) (fun s hs z => by
    rw [norm_Mphase]
    exact (mul_le_mul_of_nonneg_right (w_mono hk z) (norm_nonneg _)).trans
     (by rw [hdec_norm h hs z]; exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hlam_pos.le)) (BoundedContinuousFunction.norm_coe_le_norm h (⟨s, hs⟩, z)) (norm_nonneg _) (Real.exp_pos _).le)) hMQ4
   have hp_neg : ContinuousOn (fun q : ℝ × R3 => phase (-q.1) q.2) (Icc (-L) L ×ˢ univ) :=
    ((continuous_phase.continuousOn (s := univ)).comp (continuousOn_fst.neg.prodMk continuousOn_snd) (fun _ _ => trivial)).congr fun _ _ => rfl
   exact hp_neg.mul hc1
  have hdiff_eq : (Φ h₁ - Φ h₂) p = ((Real.exp (-lam * |t|) * w k ξ : ℝ) : ℂ) * linVolterra Q (decode (h₁ - h₂)) t ξ := by
   change Φ h₁ p - Φ h₂ p = _
   rw [hΦ_apply h₁ p, hΦ_apply h₂ p]; dsimp only [hNew, linVolterra, t, ξ]
   have hi1 : IntervalIntegrable (fun s => Mphase (-s) (conv (Mphase s (decode h₁ s)) (Q s)) ξ) volume 0 t :=
    ((((hconv_c h₁).comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).intervalIntegrable
   have hi2 : IntervalIntegrable (fun s => Mphase (-s) (conv (Mphase s (decode h₂ s)) (Q s)) ξ) volume 0 t :=
    ((((hconv_c h₂).comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).intervalIntegrable
   have hsub_s : ∀ s ∈ Set.uIcc 0 t,
     Mphase (-s) (conv (Mphase s (decode h₁ s)) (Q s)) ξ - Mphase (-s) (conv (Mphase s (decode h₂ s)) (Q s)) ξ =
     Mphase (-s) (conv (Mphase s (decode (h₁ - h₂) s)) (Q s)) ξ := fun s hs => by
    have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht hs
    have hint_p : ∀ (h : E), Integrable (fun η : R3 => Mphase s (decode h s) (ξ - η) * Q s η) volume := fun h => by
     have hsub_m : AEStronglyMeasurable (fun η : R3 => Mphase s (decode h s) (ξ - η)) volume := by
      have h1 : (fun η : R3 => Mphase s (decode h s) (ξ - η)) = fun η => Mphase s (decode h s) (-(η - ξ)) := by ext η; congr 1; abel
      rw [h1]
      exact (((integrable_Mphase (hdec_int h s hs_icc)).1.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving).comp_quasiMeasurePreserving
       (measurePreserving_sub_right volume ξ).quasiMeasurePreserving)
     refine ((hQ.integrable hs_icc).norm.const_mul (Real.exp (lam * L) * ‖h‖)).mono' (hsub_m.mul (hQ.integrable hs_icc).1) (Eventually.of_forall fun η => ?_)
     rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
     rw [norm_Mphase]
     have h1 : 1 * ‖decode h s (ξ - η)‖ ≤ w k (ξ - η) * ‖decode h s (ξ - η)‖ := mul_le_mul_of_nonneg_right (w_ge_one k _) (norm_nonneg _)
     rw [hdec_norm h hs_icc] at h1
     have h2 := mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs_icc) hlam_pos.le))
      (BoundedContinuousFunction.norm_coe_le_norm h (⟨s, hs_icc⟩, ξ - η)) (norm_nonneg _) (Real.exp_pos _).le
     linarith
    dsimp only [Mphase]; rw [← mul_sub, conv_sub_left _ _ _ (hint_p h₁) (hint_p h₂)]
    congr 1; unfold conv; refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only [Mphase, decode]; rw [dif_pos hs_icc, dif_pos hs_icc, dif_pos hs_icc]
    change _ = phase s (ξ - η) * (_ * (h₁ (⟨s, hs_icc⟩, ξ - η) - h₂ (⟨s, hs_icc⟩, ξ - η))) * Q s η; ring
   have hint_sub : (∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (decode h₁ s)) (Q s)) ξ) -
     (∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (decode h₂ s)) (Q s)) ξ) =
     ∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (decode (h₁ - h₂) s)) (Q s)) ξ := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr hsub_s
   linear_combination ((Real.exp (-lam * |t|) * w k ξ : ℝ) : ℂ) * (-Complex.I) * hint_sub
  rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (w_pos k ξ)), mul_assoc]
  unfold linVolterra; rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hnorm_int : ‖∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (decode (h₁ - h₂) s)) (Q s)) ξ‖ ≤
    ∫ s in uIoc (0 : ℝ) t, ‖Mphase (-s) (conv (Mphase s (decode (h₁ - h₂) s)) (Q s)) ξ‖ := by
   rcases le_total 0 t with hle | hle
   · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; exact norm_integral_le_integral_norm _
   · rw [intervalIntegral.integral_of_ge hle, norm_neg, Set.uIoc_of_ge hle]; exact norm_integral_le_integral_norm _
  have hi_v : IntegrableOn (fun s : ℝ => ‖Mphase (-s) (conv (Mphase s (decode (h₁ - h₂) s)) (Q s)) ξ‖) (uIoc 0 t) volume :=
   ((((hconv_c (h₁ - h₂)).comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).norm.mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).integrableOn_Icc.mono_set Set.uIoc_subset_uIcc
  have hexp_i : IntegrableOn (fun s : ℝ => C_lin * ‖h₁ - h₂‖ * Real.exp (lam * |s|)) (uIoc 0 t) volume :=
   ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).continuousOn.integrableOn_Icc (a := min 0 t) (b := max 0 t)).mono_set Set.uIoc_subset_uIcc
  have hpt_s : ∀ s ∈ uIoc 0 t, w k ξ * ‖Mphase (-s) (conv (Mphase s (decode (h₁ - h₂) s)) (Q s)) ξ‖ ≤ C_lin * ‖h₁ - h₂‖ * Real.exp (lam * |s|) := fun s hs => by
   have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht (Set.uIoc_subset_uIcc hs)
   set Ds : ℝ := Real.exp (lam * |s|) * ‖h₁ - h₂‖
   have hD_s : ∀ z : R3, w k z * ‖Mphase s (decode (h₁ - h₂) s) z‖ ≤ Ds := fun z => by
    rw [norm_Mphase, hdec_norm (h₁ - h₂) hs_icc z]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (h₁ - h₂) (⟨s, hs_icc⟩, z)) (Real.exp_pos _).le
   have hLd_s : ∫ z : R3, ‖Mphase s (decode (h₁ - h₂) s) z‖ ≤ I₄ * Ds :=
    integral_norm_le_I₄_mul hk (by dsimp only [Ds]; positivity) (integrable_Mphase (hdec_int (h₁ - h₂) s hs_icc)).1 hD_s
   rw [norm_Mphase]
   exact (conv_wk_le (integrable_Mphase (hdec_int (h₁ - h₂) s hs_icc)) (hQ.integrable hs_icc) hLd_s (hLQ s hs_icc) hD_s (hMQ s hs_icc) (by dsimp only [Ds]; positivity) hMQ_nn ξ).trans_eq (by dsimp only [C_lin, Ds]; ring)
  calc Real.exp (-lam * |t|) * (w k ξ * ‖∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (decode (h₁ - h₂) s)) (Q s)) ξ‖)
   _ ≤ Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, w k ξ * ‖Mphase (-s) (conv (Mphase s (decode (h₁ - h₂) s)) (Q s)) ξ‖ := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_int (w_nonneg k ξ)) (Real.exp_pos _).le
   _ ≤ Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, C_lin * ‖h₁ - h₂‖ * Real.exp (lam * |s|) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi_v.const_mul _) hexp_i measurableSet_uIoc hpt_s) (Real.exp_pos _).le
   _ = (C_lin * ‖h₁ - h₂‖) * (Real.exp (-lam * |t|) * ∫ s in uIoc (0 : ℝ) t, Real.exp (lam * |s|)) := by rw [integral_const_mul]; ring
   _ ≤ (C_lin * ‖h₁ - h₂‖) * (1 / lam) := mul_le_mul_of_nonneg_left (exp_neg_mul_integral_exp_le hlam_pos t) (mul_nonneg hClin_nn (norm_nonneg _))
   _ = (C_lin / lam) * ‖h₁ - h₂‖ := by ring
   _ ≤ (1 / 2 : ℝ) * ‖h₁ - h₂‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 2)]; dsimp only [lam]; linarith
 obtain ⟨hstar, _, hstar_fix, _⟩ := banach_fixed_point_closed isClosed_univ (mem_univ (0 : E)) (fun _ _ => mem_univ _) hΦ_lip
 refine ⟨decode hstar, Real.exp (lam * L) * ‖hstar‖, by positivity, hdec_cont hstar, fun t ht ξ => ?_, fun t ht ξ => ?_⟩
 · rw [hdec_norm hstar ht ξ]
   exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hlam_pos.le))
    (BoundedContinuousFunction.norm_coe_le_norm hstar (⟨t, ht⟩, ξ)) (norm_nonneg _) (Real.exp_pos _).le
 · nth_rw 1 [← hstar_fix]; rw [hΦ_dec hstar ht ξ]

lemma linear_volterra_solve {L : ℝ} (hL : 0 < L) {Q F₀ : ℝ → R3 → ℂ} (hQ : RapidDecay L Q) (hF₀ : RapidDecay L F₀) :
  ∃ H : ℝ → R3 → ℂ, RapidDecay L H ∧ ∀ t ∈ Icc (-L) L, ∀ ξ : R3, H t ξ = F₀ t ξ + linVolterra Q H t ξ := by
 obtain ⟨H4, C4, hC4_nn, hH4_c, hH4_M, hH4_eq⟩ := linear_volterra_solve_k hL hQ hF₀ (k := 4) le_rfl
 obtain ⟨C_gr, _, hgr⟩ := linear_volterra_gronwall hL hQ
 refine ⟨H4, ⟨hH4_c, fun k => ?_⟩, hH4_eq⟩
 obtain ⟨Hk, Ck, hCk_nn, hHk_c, hHk_M, hHk_eq⟩ := linear_volterra_solve_k hL hQ hF₀ (k := max k 4) (le_max_right _ _)
 have hdiff_res : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖(H4 t ξ - Hk t ξ) - linVolterra Q (fun s z => H4 s z - Hk s z) t ξ‖ ≤ 0 := fun t ht ξ => by
  have hlin : linVolterra Q H4 t ξ - linVolterra Q Hk t ξ = linVolterra Q (fun s z => H4 s z - Hk s z) t ξ := by
   have hH4_int : ∀ s ∈ Icc (-L) L, Integrable (H4 s) volume := fun s hs =>
    integrable_of_wk_bound le_rfl (continuousOn_univ.mp ((hH4_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (hH4_M s hs)
   have hHk_int : ∀ s ∈ Icc (-L) L, Integrable (Hk s) volume := fun s hs =>
    integrable_of_wk_bound (le_max_right k 4) (continuousOn_univ.mp ((hHk_c.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)).aestronglyMeasurable (hHk_M s hs)
   have hHk_M4 : ∀ s ∈ Icc (-L) L, ∀ z : R3, w 4 z * ‖Hk s z‖ ≤ Ck := fun s hs z =>
    (mul_le_mul_of_nonneg_right (w_mono (le_max_right k 4) z) (norm_nonneg _)).trans (hHk_M s hs z)
   obtain ⟨MQ4, _, hMQ4⟩ := hQ.2 4
   have hc_lv : ∀ {G : ℝ → R3 → ℂ} {MG : ℝ}, ContinuousOn (Function.uncurry G) (Icc (-L) L ×ˢ univ) → (∀ s ∈ Icc (-L) L, ∀ z, w 4 z * ‖G s z‖ ≤ MG) →
     IntervalIntegrable (fun s => Mphase (-s) (conv (Mphase s (G s)) (Q s)) ξ) volume 0 t := fun {G MG} hGc hGM => by
    have ha_c : ContinuousOn (Function.uncurry (fun s => Mphase s (G s))) (Icc (-L) L ×ˢ univ) := (continuous_phase.continuousOn.mul hGc).congr fun _ _ => rfl
    have h1 := conv_continuous_param ha_c hQ.1 (fun s hs z => by rw [norm_Mphase]; exact hGM s hs z) hMQ4
    have hp_neg : ContinuousOn (fun q : ℝ × R3 => phase (-q.1) q.2) (Icc (-L) L ×ˢ univ) :=
     ((continuous_phase.continuousOn (s := univ)).comp (continuousOn_fst.neg.prodMk continuousOn_snd) (fun _ _ => trivial)).congr fun _ _ => rfl
    exact ((((hp_neg.mul h1).comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).intervalIntegrable
   unfold linVolterra; rw [← mul_sub, ← intervalIntegral.integral_sub (hc_lv hH4_c hH4_M) (hc_lv hHk_c hHk_M4)]
   congr 1; refine intervalIntegral.integral_congr fun s hs => ?_
   have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht hs
   have hint_p : ∀ {G : ℝ → R3 → ℂ} {MG : ℝ}, 0 ≤ MG → (∀ z, w 4 z * ‖G s z‖ ≤ MG) → Integrable (G s) volume →
     Integrable (fun η : R3 => Mphase s (G s) (ξ - η) * Q s η) volume := fun {G MG} hMG_nn hGM hGi => by
    have hsub_m : AEStronglyMeasurable (fun η : R3 => Mphase s (G s) (ξ - η)) volume := by
     have h1 : (fun η : R3 => Mphase s (G s) (ξ - η)) = fun η => Mphase s (G s) (-(η - ξ)) := by ext η; congr 1; abel
     rw [h1]; exact (((integrable_Mphase hGi).1.comp_quasiMeasurePreserving (Measure.measurePreserving_neg volume).quasiMeasurePreserving).comp_quasiMeasurePreserving (measurePreserving_sub_right volume ξ).quasiMeasurePreserving)
    refine ((hQ.integrable hs_icc).norm.const_mul MG).mono' (hsub_m.mul (hQ.integrable hs_icc).1) (Eventually.of_forall fun η => ?_)
    rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_Mphase]; have h1 := hGM (ξ - η); have h2 : 1 * ‖G s (ξ - η)‖ ≤ w 4 (ξ - η) * ‖G s (ξ - η)‖ := mul_le_mul_of_nonneg_right (w_ge_one 4 _) (norm_nonneg _); linarith
   dsimp only [Mphase]; rw [← mul_sub, conv_sub_left _ _ _ (hint_p hC4_nn (hH4_M s hs_icc) (hH4_int s hs_icc)) (hint_p hCk_nn (hHk_M4 s hs_icc) (hHk_int s hs_icc))]
   congr 1; unfold conv; refine integral_congr_ae (Eventually.of_forall fun η => ?_); dsimp only [Mphase]; ring
  have hz : (H4 t ξ - Hk t ξ) - linVolterra Q (fun s z => H4 s z - Hk s z) t ξ = 0 := by
   rw [← hlin, hH4_eq t ht ξ, hHk_eq t ht ξ]; ring
  rw [hz, norm_zero, mul_zero]
 have hdiff_bd : ∃ B ≥ 0, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖H4 t ξ - Hk t ξ‖ ≤ B :=
  ⟨C4 + Ck, add_nonneg hC4_nn hCk_nn, fun t ht ξ => by
   have h1 := hH4_M t ht ξ
   have h2 : w 4 ξ * ‖Hk t ξ‖ ≤ Ck := (mul_le_mul_of_nonneg_right (w_mono (le_max_right k 4) ξ) (norm_nonneg _)).trans (hHk_M t ht ξ)
   calc w 4 ξ * ‖H4 t ξ - Hk t ξ‖ ≤ w 4 ξ * (‖H4 t ξ‖ + ‖Hk t ξ‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (w_nonneg 4 ξ)
    _ ≤ C4 + Ck := by linarith⟩
 have hdiff_c : ContinuousOn (Function.uncurry (fun s z => H4 s z - Hk s z)) (Icc (-L) L ×ˢ univ) := (hH4_c.sub hHk_c).congr fun _ _ => rfl
 have heq := hgr le_rfl hdiff_c hdiff_bd hdiff_res
 refine ⟨Ck, hCk_nn, fun t ht ξ => ?_⟩
 have hzero : H4 t ξ = Hk t ξ := by
  have h1 := heq t ht ξ; rw [mul_zero] at h1
  have h2 : ‖H4 t ξ - Hk t ξ‖ = 0 := by nlinarith [w_pos 4 ξ, norm_nonneg (H4 t ξ - Hk t ξ)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)
 rw [hzero]
 exact (mul_le_mul_of_nonneg_right (w_mono (le_max_left k 4) ξ) (norm_nonneg _)).trans (hHk_M t ht ξ)

-- ==========================================================================
-- Section 4b: Phase Directional Derivatives, HasIterPdr, & Volterra Bootstrap
-- ==========================================================================
noncomputable def pdr (r : Fin 3) (f : R3 → ℂ) (ξ : R3) : ℂ :=
 deriv (fun θ : ℝ => f (ξ + θ • e3 r)) 0

lemma hasDerivAt_phase_line (s : ℝ) (r : Fin 3) (ξ : R3) (θ : ℝ) :
  HasDerivAt (fun τ : ℝ => phase s (ξ + τ • e3 r))
    (((-(8 * Real.pi ^ 2 * s * (ξ r + θ) : ℝ) : ℂ) * Complex.I) * phase s (ξ + θ • e3 r)) θ := by
 unfold phase
 have hnorm_sq : ∀ τ : ℝ, ‖ξ + τ • e3 r‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ξ r * τ + τ ^ 2 := fun τ => by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_e3, mul_one, sq_abs,
   inner_smul_right, real_inner_comm, EuclideanSpace.inner_single_left]
  simp [e3]; ring
 simp_rw [hnorm_sq]
 have h1 : HasDerivAt (fun τ : ℝ => -(4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 + 2 * ξ r * τ + τ ^ 2) * s))
   (-(8 * Real.pi ^ 2 * s * (ξ r + θ))) θ := by
  have ha : HasDerivAt (fun τ : ℝ => ‖ξ‖ ^ 2 + 2 * ξ r * τ + τ ^ 2) (2 * ξ r + 2 * θ) θ := by
   have hlin : HasDerivAt (fun τ : ℝ => ‖ξ‖ ^ 2 + 2 * ξ r * τ) (2 * ξ r) θ := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id θ).const_mul (2 * ξ r)).const_add (‖ξ‖ ^ 2)
   have hsq : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * θ) θ := by
    have h := hasDerivAt_pow 2 θ
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h
   exact hlin.add hsq
  have hb := ((ha.const_mul (4 * Real.pi ^ 2)).mul_const s).neg
  refine hb.congr_deriv ?_; ring
 have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ h1).mul_const Complex.I).cexp
 refine h2.congr_deriv ?_; simp only [Function.comp_apply, Complex.ofRealCLM_apply]; push_cast; ring

lemma phase_diffQuot_bounds {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : |s| ≤ L) (r : Fin 3) (ξ : R3) {h : ℝ} (hh0 : h ≠ 0) (hh1 : |h| ≤ 1) :
  ‖((h⁻¹ : ℝ) : ℂ) * (phase s (ξ + h • e3 r) - phase s ξ)‖ ≤ 8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) ∧
  ‖((h⁻¹ : ℝ) : ℂ) * (phase s (ξ + h • e3 r) - phase s ξ) - ((-(8 * Real.pi ^ 2 * s * ξ r : ℝ) : ℂ) * Complex.I) * phase s ξ‖ ≤
    (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (1 + ‖ξ‖ + 1) ^ 2 * |h| := by
 let dp : ℝ → ℂ := fun θ => (((-(8 * Real.pi ^ 2 * s * (ξ r + θ) : ℝ) : ℂ) * Complex.I) * phase s (ξ + θ • e3 r))
 have hdp_c : Continuous dp := by
  have hp_c : Continuous (fun θ : ℝ => phase s (ξ + θ • e3 r)) :=
   (continuous_phase.comp ((continuous_const (y := s)).prodMk (continuous_const.add (continuous_id.smul continuous_const)))).congr fun _ => rfl
  exact (((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.add continuous_id))).neg).mul continuous_const).mul hp_c
 have hftc : phase s (ξ + h • e3 r) - phase s ξ = ∫ θ in (0 : ℝ)..h, dp θ := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_phase_line s r ξ θ) (hdp_c.intervalIntegrable 0 h)
  simpa only [zero_smul, add_zero] using h1.symm
 have hξr : |ξ r| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ r
 have hdp_bd : ∀ θ ∈ Set.uIcc 0 h, ‖dp θ‖ ≤ 8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) := fun θ hθ => by
  have hθ_le : |θ| ≤ |h| := by
   rcases le_total 0 h with hle | hle
   · rw [Set.uIcc_of_le hle] at hθ; rw [abs_of_nonneg hθ.1, abs_of_nonneg hle]; exact hθ.2
   · rw [Set.uIcc_of_ge hle] at hθ; rw [abs_of_nonpos hθ.2, abs_of_nonpos hle]; linarith [hθ.1]
  dsimp only [dp]
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, norm_phase, mul_one,
   Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi ^ 2)]
  have hsum : |ξ r + θ| ≤ 1 + ‖ξ‖ + 1 := (abs_add_le _ _).trans (by linarith)
  have h1 : 8 * Real.pi ^ 2 * |s| * |ξ r + θ| ≤ 8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) := by
   refine mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hsum (abs_nonneg _) (by positivity)
  exact h1
 refine ⟨?_, ?_⟩
 · rw [hftc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
   have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h) (f := dp)
    (C := 8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1)) fun θ hθ => hdp_bd θ (Set.uIoc_subset_uIcc hθ)
   rw [sub_zero] at hbd
   calc |h|⁻¹ * ‖∫ θ in (0 : ℝ)..h, dp θ‖ ≤ |h|⁻¹ * (8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) * |h|) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) := by field_simp [abs_ne_zero.mpr hh0]
 · have hdp0 : dp 0 = ((-(8 * Real.pi ^ 2 * s * ξ r : ℝ) : ℂ) * Complex.I) * phase s ξ := by
    dsimp only [dp]; simp only [add_zero, zero_smul]
   have hdiff : ((h⁻¹ : ℝ) : ℂ) * (phase s (ξ + h • e3 r) - phase s ξ) - dp 0 =
     ((h⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..h, (dp θ - dp 0) := by
    rw [hftc, intervalIntegral.integral_sub (hdp_c.intervalIntegrable 0 h) intervalIntegrable_const,
     intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_sub]
    have hinv : ((h⁻¹ : ℝ) : ℂ) * ((h : ℂ) * dp 0) = dp 0 := by
     rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hh0, Complex.ofReal_one, one_mul]
    rw [hinv]
   rw [← hdp0, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
   have hdp_lip : ∀ θ ∈ Set.uIcc 0 h, ‖dp θ - dp 0‖ ≤ (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (1 + ‖ξ‖ + 1) ^ 2 * |h| := fun θ hθ => by
    have hθ_le : |θ| ≤ |h| := by
     rcases le_total 0 h with hle | hle
     · rw [Set.uIcc_of_le hle] at hθ; rw [abs_of_nonneg hθ.1, abs_of_nonneg hle]; exact hθ.2
     · rw [Set.uIcc_of_ge hle] at hθ; rw [abs_of_nonpos hθ.2, abs_of_nonpos hle]; linarith [hθ.1]
    have hph_diff : ‖phase s (ξ + θ • e3 r) - phase s ξ‖ ≤ 8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) * |θ| := by
     have hftc_θ : phase s (ξ + θ • e3 r) - phase s ξ = ∫ τ in (0 : ℝ)..θ, dp τ := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hasDerivAt_phase_line s r ξ τ) (hdp_c.intervalIntegrable 0 θ)
      simpa only [zero_smul, add_zero] using h1.symm
     rw [hftc_θ]
     simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ) (f := dp)
      (C := 8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1)) fun τ hτ => hdp_bd τ (Set.uIcc_subset_uIcc Set.left_mem_uIcc hθ (Set.uIoc_subset_uIcc hτ))
    have hsplit : dp θ - dp 0 =
      (((-(8 * Real.pi ^ 2 * s * θ : ℝ) : ℂ) * Complex.I) * phase s (ξ + θ • e3 r)) +
      (((-(8 * Real.pi ^ 2 * s * ξ r : ℝ) : ℂ) * Complex.I) * (phase s (ξ + θ • e3 r) - phase s ξ)) := by
     dsimp only [dp]; simp only [add_zero, zero_smul]; push_cast; ring
    rw [hsplit]
    have ht1 : ‖((-(8 * Real.pi ^ 2 * s * θ : ℝ) : ℂ) * Complex.I) * phase s (ξ + θ • e3 r)‖ ≤ 8 * Real.pi ^ 2 * L * |h| := by
     rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, norm_phase, mul_one,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi ^ 2)]
     exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hθ_le (abs_nonneg _) (by positivity)
    have ht2 : ‖((-(8 * Real.pi ^ 2 * s * ξ r : ℝ) : ℂ) * Complex.I) * (phase s (ξ + θ • e3 r) - phase s ξ)‖ ≤
      64 * Real.pi ^ 4 * L ^ 2 * (1 + ‖ξ‖ + 1) ^ 2 * |h| := by
     rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi ^ 2)]
     have hcoeff : 8 * Real.pi ^ 2 * |s| * |ξ r| ≤ 8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) (by linarith) (abs_nonneg _) (by positivity)
     calc 8 * Real.pi ^ 2 * |s| * |ξ r| * ‖phase s (ξ + θ • e3 r) - phase s ξ‖
       ≤ (8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1)) * (8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) * |θ|) :=
         mul_le_mul hcoeff hph_diff (norm_nonneg _) (by positivity)
      _ ≤ (8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1)) * (8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) * |h|) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_le (by positivity)) (by positivity)
      _ = 64 * Real.pi ^ 4 * L ^ 2 * (1 + ‖ξ‖ + 1) ^ 2 * |h| := by ring
    have hsq1 : (1 : ℝ) ≤ (1 + ‖ξ‖ + 1) ^ 2 := by nlinarith [norm_nonneg ξ]
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
     _ ≤ 8 * Real.pi ^ 2 * L * |h| + 64 * Real.pi ^ 4 * L ^ 2 * (1 + ‖ξ‖ + 1) ^ 2 * |h| := add_le_add ht1 ht2
     _ ≤ 8 * Real.pi ^ 2 * L * (1 + ‖ξ‖ + 1) ^ 2 * |h| + 64 * Real.pi ^ 4 * L ^ 2 * (1 + ‖ξ‖ + 1) ^ 2 * |h| := by
       nlinarith [abs_nonneg h, mul_nonneg (by positivity : 0 ≤ 8 * Real.pi ^ 2 * L) (abs_nonneg h)]
     _ = (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (1 + ‖ξ‖ + 1) ^ 2 * |h| := by ring
   have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h) (f := fun θ => dp θ - dp 0)
    (C := (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (1 + ‖ξ‖ + 1) ^ 2 * |h|) fun θ hθ => hdp_lip θ (Set.uIoc_subset_uIcc hθ)
   rw [sub_zero] at hbd
   calc |h|⁻¹ * ‖∫ θ in (0 : ℝ)..h, (dp θ - dp 0)‖
     ≤ |h|⁻¹ * ((8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (1 + ‖ξ‖ + 1) ^ 2 * |h| * |h|) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (1 + ‖ξ‖ + 1) ^ 2 * |h| := by field_simp [abs_ne_zero.mpr hh0]

def HasIterPdr (L : ℝ) : ℕ → (ℝ → R3 → ℂ) → Prop
 | 0, F => RapidDecay L F
 | m + 1, F => HasIterPdr L m F ∧ ∀ r : Fin 3,
    (∀ t ∈ Icc (-L) L, ∀ ξ : R3, HasDerivAt (fun θ : ℝ => F t (ξ + θ • e3 r)) (pdr r (F t) ξ) 0) ∧
    HasIterPdr L m (fun t => pdr r (F t))

lemma HasIterPdr.rapidDecay {L : ℝ} {m : ℕ} {F : ℝ → R3 → ℂ} (h : HasIterPdr L m F) : RapidDecay L F := by
 induction m with
 | zero => exact h
 | succ m ih => exact ih h.1

lemma HasIterPdr.congr_Icc {L : ℝ} {m : ℕ} {F G : ℝ → R3 → ℂ} (hF : HasIterPdr L m F)
  (heq : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, F t ξ = G t ξ) : HasIterPdr L m G := by
 induction m generalizing F G with
 | zero =>
   refine ⟨hF.1.congr fun p hp => (heq p.1 hp.1 p.2).symm, fun k => ?_⟩
   obtain ⟨C, hC_nn, hC⟩ := hF.2 k
   exact ⟨C, hC_nn, fun t ht ξ => by rw [← heq t ht ξ]; exact hC t ht ξ⟩
 | succ m ih =>
   refine ⟨ih hF.1 heq, fun r => ?_⟩
   have hpdr_eq : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, pdr r (F t) ξ = pdr r (G t) ξ := fun t ht ξ => by
    unfold pdr; congr 1; ext θ; exact heq t ht _
   refine ⟨fun t ht ξ => ?_, ih (hF.2 r).2 hpdr_eq⟩
   have h1 := (hF.2 r).1 t ht ξ
   rw [hpdr_eq t ht ξ] at h1
   have hfun : (fun θ : ℝ => F t (ξ + θ • e3 r)) = fun θ => G t (ξ + θ • e3 r) := funext fun θ => heq t ht _
   rwa [hfun] at h1

lemma HasIterPdr.add {L : ℝ} {m : ℕ} {F G : ℝ → R3 → ℂ} (hF : HasIterPdr L m F) (hG : HasIterPdr L m G) :
  HasIterPdr L m (fun t ξ => F t ξ + G t ξ) := by
 induction m generalizing F G with
 | zero => exact RapidDecay.add hF hG
 | succ m ih =>
   refine ⟨ih hF.1 hG.1, fun r => ?_⟩
   have hder : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, HasDerivAt (fun θ : ℝ => F t (ξ + θ • e3 r) + G t (ξ + θ • e3 r))
     (pdr r (F t) ξ + pdr r (G t) ξ) 0 := fun t ht ξ => ((hF.2 r).1 t ht ξ).add ((hG.2 r).1 t ht ξ)
   have hpdr : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, pdr r (fun z => F t z + G t z) ξ = pdr r (F t) ξ + pdr r (G t) ξ := fun t ht ξ =>
    (hder t ht ξ).deriv
   exact ⟨fun t ht ξ => by rw [hpdr t ht ξ]; exact hder t ht ξ,
    (ih (hF.2 r).2 (hG.2 r).2).congr_Icc (fun t ht ξ => (hpdr t ht ξ).symm)⟩

lemma HasIterPdr.const_mul {L : ℝ} {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasIterPdr L m F) (c : ℂ) :
  HasIterPdr L m (fun t ξ => c * F t ξ) := by
 induction m generalizing F with
 | zero => exact RapidDecay.const_mul hF c
 | succ m ih =>
   refine ⟨ih hF.1, fun r => ?_⟩
   have hder : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, HasDerivAt (fun θ : ℝ => c * F t (ξ + θ • e3 r))
     (c * pdr r (F t) ξ) 0 := fun t ht ξ => ((hF.2 r).1 t ht ξ).const_mul c
   have hpdr : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, pdr r (fun z => c * F t z) ξ = c * pdr r (F t) ξ := fun t ht ξ => (hder t ht ξ).deriv
   exact ⟨fun t ht ξ => by rw [hpdr t ht ξ]; exact hder t ht ξ,
    (ih (hF.2 r).2).congr_Icc (fun t ht ξ => (hpdr t ht ξ).symm)⟩

lemma HasIterPdr.mul_t {L : ℝ} (hL : 0 < L) {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasIterPdr L m F) :
  HasIterPdr L m (fun t ξ => (t : ℂ) * F t ξ) := by
 induction m generalizing F with
 | zero => exact RapidDecay.mul_t hL hF
 | succ m ih =>
   refine ⟨ih hF.1, fun r => ?_⟩
   have hder : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, HasDerivAt (fun θ : ℝ => (t : ℂ) * F t (ξ + θ • e3 r))
     ((t : ℂ) * pdr r (F t) ξ) 0 := fun t ht ξ => ((hF.2 r).1 t ht ξ).const_mul (t : ℂ)
   have hpdr : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, pdr r (fun z => (t : ℂ) * F t z) ξ = (t : ℂ) * pdr r (F t) ξ := fun t ht ξ => (hder t ht ξ).deriv
   exact ⟨fun t ht ξ => by rw [hpdr t ht ξ]; exact hder t ht ξ,
    (ih (hF.2 r).2).congr_Icc (fun t ht ξ => (hpdr t ht ξ).symm)⟩

lemma HasIterPdr.mul_coord {L : ℝ} {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasIterPdr L m F) (j : Fin 3) :
  HasIterPdr L m (fun t ξ => (ξ j : ℂ) * F t ξ) := by
 induction m generalizing F with
 | zero => exact RapidDecay.mul_coord hF j
 | succ m ih =>
   refine ⟨ih hF.1, fun r => ?_⟩
   have hcoord : ∀ ξ : R3, HasDerivAt (fun θ : ℝ => (((ξ + θ • e3 r) j : ℝ) : ℂ)) (if r = j then 1 else 0) 0 := fun ξ => by
    have hfun : (fun θ : ℝ => (ξ + θ • e3 r) j) = fun θ => ξ j + (if r = j then 1 else 0) * θ := by
     ext θ; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3, EuclideanSpace.single_apply]
     by_cases hrj : r = j
     · subst hrj; simp
     · rw [if_neg (Ne.symm hrj), if_neg hrj]; ring
    have h1 : HasDerivAt (fun θ : ℝ => (ξ + θ • e3 r) j) (if r = j then 1 else 0) 0 := by
     rw [hfun]; simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (if r = j then (1 : ℝ) else 0)).const_add (ξ j)
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    refine h2.congr_deriv ?_; split_ifs <;> simp
   have hder : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, HasDerivAt (fun θ : ℝ => (((ξ + θ • e3 r) j : ℝ) : ℂ) * F t (ξ + θ • e3 r))
     ((if r = j then (1 : ℂ) else 0) * F t ξ + (ξ j : ℂ) * pdr r (F t) ξ) 0 := fun t ht ξ => by
    have hm := (hcoord ξ).mul ((hF.2 r).1 t ht ξ)
    simp only [zero_smul, add_zero] at hm; exact hm
   have hpdr : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, pdr r (fun z => (z j : ℂ) * F t z) ξ =
     (if r = j then (1 : ℂ) else 0) * F t ξ + (ξ j : ℂ) * pdr r (F t) ξ := fun t ht ξ => (hder t ht ξ).deriv
   refine ⟨fun t ht ξ => by rw [hpdr t ht ξ]; exact hder t ht ξ, ?_⟩
   exact ((hF.1.const_mul (if r = j then (1 : ℂ) else 0)).add (ih (hF.2 r).2)).congr_Icc (fun t ht ξ => (hpdr t ht ξ).symm)

lemma HasIterPdr.Mphase_sign {L : ℝ} (hL : 0 < L) (σ : ℝ) {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasIterPdr L m F) :
  HasIterPdr L m (fun t ξ => phase (σ * t) ξ * F t ξ) := by
 induction m generalizing F with
 | zero =>
   have hp : ContinuousOn (fun p : ℝ × R3 => phase (σ * p.1) p.2) (Icc (-L) L ×ˢ univ) :=
    ((continuous_phase.continuousOn (s := univ)).comp ((continuousOn_const.mul continuousOn_fst).prodMk continuousOn_snd) (fun _ _ => trivial)).congr fun _ _ => rfl
   refine ⟨hp.mul hF.1, fun k => ?_⟩
   obtain ⟨C, hC_nn, hC⟩ := hF.2 k
   exact ⟨C, hC_nn, fun t ht ξ => by rw [norm_mul, norm_phase, one_mul]; exact hC t ht ξ⟩
 | succ m ih =>
   refine ⟨ih hF.1, fun r => ?_⟩
   have hder : ∀ t ∈ Icc (-L) L, ∀ ξ : R3,
     HasDerivAt (fun θ : ℝ => phase (σ * t) (ξ + θ • e3 r) * F t (ξ + θ • e3 r))
       (((-(8 * Real.pi ^ 2 * σ : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * ((ξ r : ℂ) * (phase (σ * t) ξ * F t ξ))) +
        phase (σ * t) ξ * pdr r (F t) ξ) 0 := fun t ht ξ => by
    have hp := hasDerivAt_phase_line (σ * t) r ξ 0
    have hmul := hp.mul ((hF.2 r).1 t ht ξ)
    simp only [zero_smul, add_zero] at hmul
    refine hmul.congr_deriv ?_; push_cast; ring
   have hpdr : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, pdr r (fun z => phase (σ * t) z * F t z) ξ =
     (((-(8 * Real.pi ^ 2 * σ : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * ((ξ r : ℂ) * (phase (σ * t) ξ * F t ξ)))) +
     phase (σ * t) ξ * pdr r (F t) ξ := fun t ht ξ => (hder t ht ξ).deriv
   refine ⟨fun t ht ξ => by rw [hpdr t ht ξ]; exact hder t ht ξ, ?_⟩
   have h1 : HasIterPdr L m (fun t ξ => ((-(8 * Real.pi ^ 2 * σ : ℝ) : ℂ) * Complex.I) * ((t : ℂ) * ((ξ r : ℂ) * (phase (σ * t) ξ * F t ξ)))) :=
    (((ih hF.1).mul_coord r).mul_t hL).const_mul _
   exact (h1.add (ih (hF.2 r).2)).congr_Icc (fun t ht ξ => (hpdr t ht ξ).symm)

lemma HasIterPdr.conv_left {L : ℝ} {m : ℕ} {F Q : ℝ → R3 → ℂ} (hF : HasIterPdr L m F) (hQ : RapidDecay L Q) :
  HasIterPdr L m (fun t => conv (F t) (Q t)) := by
 induction m generalizing F with
 | zero => exact RapidDecay.conv hF hQ
 | succ m ih =>
   refine ⟨ih hF.1, fun r => ?_⟩
   have hder : ∀ t ∈ Icc (-L) L, ∀ ξ : R3,
     HasDerivAt (fun θ : ℝ => conv (F t) (Q t) (ξ + θ • e3 r)) (conv (pdr r (F t)) (Q t) ξ) 0 := fun t ht ξ => by
    obtain ⟨C_d, hCd_nn, hCd⟩ := (hF.2 r).2.rapidDecay.2 0
    have hbound_int : Integrable (fun η : R3 => C_d * ‖Q t η‖) volume := (hQ.integrable ht).norm.const_mul C_d
    have hF_rd := hF.rapidDecay
    have hpF_rd := (hF.2 r).2.rapidDecay
    have hmeas_F : ∀ θ : ℝ, AEStronglyMeasurable (fun η : R3 => F t (ξ + θ • e3 r - η) * Q t η) volume := fun θ => by
     have hc1 : Continuous (fun η : R3 => F t (ξ + θ • e3 r - η)) :=
      continuousOn_univ.mp ((hF_rd.1.comp ((continuousOn_const (c := t)).prodMk ((continuousOn_const (c := ξ + θ • e3 r)).sub continuousOn_id)) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl)
     have hc2 : Continuous (fun η : R3 => Q t η) :=
      continuousOn_univ.mp ((hQ.1.comp ((continuousOn_const (c := t)).prodMk continuousOn_id) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl)
     exact (hc1.mul hc2).aestronglyMeasurable
    have hmeas_dF : AEStronglyMeasurable (fun η : R3 => pdr r (F t) (ξ - η) * Q t η) volume := by
     have hc1 : Continuous (fun η : R3 => pdr r (F t) (ξ - η)) :=
      continuousOn_univ.mp ((hpF_rd.1.comp ((continuousOn_const (c := t)).prodMk ((continuousOn_const (c := ξ)).sub continuousOn_id)) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl)
     have hc2 : Continuous (fun η : R3 => Q t η) :=
      continuousOn_univ.mp ((hQ.1.comp ((continuousOn_const (c := t)).prodMk continuousOn_id) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl)
     exact (hc1.mul hc2).aestronglyMeasurable
    have hint_0 : Integrable (fun η : R3 => F t (ξ + (0 : ℝ) • e3 r - η) * Q t η) volume := by
     obtain ⟨C₀, hC₀_nn, hC₀⟩ := hF_rd.2 0
     refine ((hQ.integrable ht).norm.const_mul C₀).mono' (hmeas_F 0) (Eventually.of_forall fun η => ?_)
     rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by simpa only [w, pow_zero, one_mul] using hC₀ t ht _) (norm_nonneg _)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (F := fun θ η => F t (ξ + θ • e3 r - η) * Q t η)
     (F' := fun θ η => pdr r (F t) (ξ + θ • e3 r - η) * Q t η)
     (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
     (Eventually.of_forall hmeas_F) hint_0
     (by simpa only [zero_smul, add_zero] using hmeas_dF)
     (Eventually.of_forall fun η θ _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by simpa only [w, pow_zero, one_mul] using hCd t ht _) (norm_nonneg _))
     hbound_int
     (Eventually.of_forall fun η θ _ => by
      have hshift : (fun τ : ℝ => F t (ξ + τ • e3 r - η) * Q t η) = fun τ => F t ((ξ + θ • e3 r - η) + (τ - θ) • e3 r) * Q t η := by
       ext τ; congr 2; rw [sub_smul]; abel
      rw [hshift]
      have hd0 : HasDerivAt (fun τ : ℝ => F t ((ξ + θ • e3 r - η) + τ • e3 r)) (pdr r (F t) (ξ + θ • e3 r - η)) (θ - θ) := by
       rw [sub_self]; exact (hF.2 r).1 t ht (ξ + θ • e3 r - η)
      have hlin : HasDerivAt (fun τ : ℝ => τ - θ) 1 θ := (hasDerivAt_id' θ).sub_const θ
      have hcomp := HasDerivAt.scomp (h := fun τ : ℝ => τ - θ) θ hd0 hlin
      simpa only [Function.comp_apply, one_smul] using hcomp.mul_const (Q t η))).2.congr_deriv (by unfold conv; simp only [zero_smul, add_zero])
   have hpdr : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, pdr r (conv (F t) (Q t)) ξ = conv (pdr r (F t)) (Q t) ξ := fun t ht ξ => (hder t ht ξ).deriv
   exact ⟨fun t ht ξ => by rw [hpdr t ht ξ]; exact hder t ht ξ,
    (ih (hF.2 r).2).congr_Icc (fun t ht ξ => (hpdr t ht ξ).symm)⟩

lemma HasIterPdr.intervalIntegral {L : ℝ} (hL : 0 < L) {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasIterPdr L m F) :
  HasIterPdr L m (fun t ξ => ∫ s in (0 : ℝ)..t, F s ξ) := by
 induction m generalizing F with
 | zero => exact RapidDecay.intervalIntegral hL hF
 | succ m ih =>
   refine ⟨ih hF.1, fun r => ?_⟩
   have hder : ∀ t ∈ Icc (-L) L, ∀ ξ : R3,
     HasDerivAt (fun θ : ℝ => ∫ s in (0 : ℝ)..t, F s (ξ + θ • e3 r)) (∫ s in (0 : ℝ)..t, pdr r (F s) ξ) 0 := fun t ht ξ => by
    obtain ⟨C_d, hCd_nn, hCd⟩ := (hF.2 r).2.rapidDecay.2 0
    have hF_rd := hF.rapidDecay
    have hpF_rd := (hF.2 r).2.rapidDecay
    have hIoc_sub : Set.uIoc 0 t ⊆ Icc (-L) L := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)
    have hset : HasDerivAt (fun θ : ℝ => ∫ s in uIoc (0 : ℝ) t, F s (ξ + θ • e3 r)) (∫ s in uIoc (0 : ℝ) t, pdr r (F s) ξ) 0 := by
     have hbound_int : Integrable (fun _s : ℝ => C_d) (volume.restrict (uIoc 0 t)) := integrableOn_const (by simp [Real.volume_uIoc])
     refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (uIoc 0 t))
      (F := fun θ s => F s (ξ + θ • e3 r))
      (F' := fun θ s => pdr r (F s) (ξ + θ • e3 r))
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun θ =>
       (((hF_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ + θ • e3 r))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc)
      ((((hF_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ + (0 : ℝ) • e3 r))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).integrableOn_Icc.mono_set Set.uIoc_subset_uIcc)
      ((((hpF_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ + (0 : ℝ) • e3 r))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc)
      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs θ _; simpa only [w, pow_zero, one_mul] using hCd s (hIoc_sub hs) _)
      hbound_int
      (by
       filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs θ _
       have hshift : (fun τ : ℝ => F s (ξ + τ • e3 r)) = fun τ => F s ((ξ + θ • e3 r) + (τ - θ) • e3 r) := by
        ext τ; congr 1; rw [sub_smul]; abel
       rw [hshift]
       have hd0 : HasDerivAt (fun τ : ℝ => F s ((ξ + θ • e3 r) + τ • e3 r)) (pdr r (F s) (ξ + θ • e3 r)) (θ - θ) := by
        rw [sub_self]; exact (hF.2 r).1 s (hIoc_sub hs) (ξ + θ • e3 r)
       have hlin : HasDerivAt (fun τ : ℝ => τ - θ) 1 θ := (hasDerivAt_id' θ).sub_const θ
       simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp (h := fun τ : ℝ => τ - θ) θ hd0 hlin)).2.congr_deriv (by simp only [zero_smul, add_zero])
    rcases le_total 0 t with hle | hle
    · have heq : (fun θ : ℝ => ∫ s in (0 : ℝ)..t, F s (ξ + θ • e3 r)) = fun θ => ∫ s in uIoc (0 : ℝ) t, F s (ξ + θ • e3 r) :=
       funext fun θ => by rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
      rw [heq, intervalIntegral.integral_of_le hle, ← Set.uIoc_of_le hle]; exact hset
    · have heq : (fun θ : ℝ => ∫ s in (0 : ℝ)..t, F s (ξ + θ • e3 r)) = fun θ => -(∫ s in uIoc (0 : ℝ) t, F s (ξ + θ • e3 r)) :=
       funext fun θ => by rw [intervalIntegral.integral_of_ge hle, Set.uIoc_of_ge hle]
      rw [heq, intervalIntegral.integral_of_ge hle, ← Set.uIoc_of_ge hle]; exact hset.neg
   have hpdr : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, pdr r (fun z => ∫ s in (0 : ℝ)..t, F s z) ξ = ∫ s in (0 : ℝ)..t, pdr r (F s) ξ := fun t ht ξ => (hder t ht ξ).deriv
   exact ⟨fun t ht ξ => by rw [hpdr t ht ξ]; exact hder t ht ξ,
    (ih (hF.2 r).2).congr_Icc (fun t ht ξ => (hpdr t ht ξ).symm)⟩

lemma HasIterPdr.of_schwartz_const {L : ℝ} (f : SchwartzMap R3 ℂ) (m : ℕ) :
  HasIterPdr L m (fun _ ξ => (f : R3 → ℂ) ξ) := by
 induction m generalizing f with
 | zero =>
   refine ⟨(f.continuous.comp continuous_snd).continuousOn, fun k => ?_⟩
   obtain ⟨M, hM, hbd⟩ := schwartz_wk_bound f k
   exact ⟨M, by linarith, fun _ _ ξ => hbd ξ⟩
 | succ m ih =>
   refine ⟨ih f, fun r => ?_⟩
   let df : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (e3 r) (SchwartzMap.fderivCLM ℝ R3 ℂ f)
   have hder : ∀ ξ : R3, HasDerivAt (fun θ : ℝ => (f : R3 → ℂ) (ξ + θ • e3 r)) (df ξ) 0 := fun ξ => by
    have hline : HasDerivAt (fun θ : ℝ => ξ + θ • e3 r) (e3 r) 0 := by
     simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 r)).const_add ξ
    have hfd : HasFDerivAt (f : R3 → ℂ) (fderiv ℝ (f : R3 → ℂ) ξ) (ξ + (0 : ℝ) • e3 r) := by
     simpa only [zero_smul, add_zero] using ((f.smooth 1).differentiable one_ne_zero ξ).hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
   have hpdr : ∀ ξ : R3, pdr r (f : R3 → ℂ) ξ = df ξ := fun ξ => (hder ξ).deriv
   exact ⟨fun _ _ ξ => by rw [hpdr ξ]; exact hder ξ, (ih df).congr_Icc (fun _ _ ξ => (hpdr ξ).symm)⟩

set_option maxHeartbeats 2400000 in
lemma volterra_hasIterPdr {L : ℝ} (hL : 0 < L) {Q : ℝ → R3 → ℂ} (hQ : RapidDecay L Q) :
  ∀ (m : ℕ) (F F₀ : ℝ → R3 → ℂ), RapidDecay L F → HasIterPdr L m F₀ →
    (∀ t ∈ Icc (-L) L, ∀ ξ : R3, F t ξ = F₀ t ξ + linVolterra Q F t ξ) →
    HasIterPdr L m F := by
 intro m
 induction m with
 | zero => intro F F₀ hF _ _; exact hF
 | succ m ih =>
   intro F F₀ hF hF₀ hF_eq
   have hF_m : HasIterPdr L m F := ih F F₀ hF hF₀.1 hF_eq
   refine ⟨hF_m, fun r => ?_⟩
   let B : ℝ → R3 → ℂ := fun s => conv (Mphase s (F s)) (Q s)
   have hB_rd : RapidDecay L B := hF.Mphase.conv hQ
   let K1 : ℝ → R3 → ℂ := fun s ξ => (((8 * Real.pi ^ 2 : ℝ) : ℂ) * Complex.I) * ((s : ℂ) * ((ξ r : ℂ) * (phase ((-1) * s) ξ * B s ξ)))
   let K2_in : ℝ → R3 → ℂ := fun s ζ => (((-(8 * Real.pi ^ 2 : ℝ) : ℂ) * Complex.I) * ((s : ℂ) * ((ζ r : ℂ) * (phase (1 * s) ζ * F s ζ))))
   let K2 : ℝ → R3 → ℂ := fun s ξ => phase ((-1) * s) ξ * conv (K2_in s) (Q s) ξ
   let H_known : ℝ → R3 → ℂ := fun t ξ => pdr r (F₀ t) ξ + (-Complex.I) * ∫ s in (0 : ℝ)..t, (K1 s ξ + K2 s ξ)
   have hFM_m : HasIterPdr L m (fun s => Mphase s (F s)) :=
    (hF_m.Mphase_sign hL 1).congr_Icc fun s _ ξ => by dsimp only [Mphase]; rw [one_mul]
   have hB_m : HasIterPdr L m B := hFM_m.conv_left hQ
   have hK1_m : HasIterPdr L m K1 := ((((hB_m.Mphase_sign hL (-1)).mul_coord r).mul_t hL).const_mul _)
   have hK2in_m : HasIterPdr L m K2_in := ((((hF_m.Mphase_sign hL 1).mul_coord r).mul_t hL).const_mul _)
   have hK2_m : HasIterPdr L m K2 := (hK2in_m.conv_left hQ).Mphase_sign hL (-1)
   have hHk_m : HasIterPdr L m H_known := (hF₀.2 r).2.add (((hK1_m.add hK2_m).intervalIntegral hL).const_mul (-Complex.I))
   obtain ⟨H, hH_rd, hH_eq⟩ := linear_volterra_solve hL hQ hHk_m.rapidDecay
   obtain ⟨C_gr, hCgr_pos, hgr⟩ := linear_volterra_gronwall hL hQ
   -- Prove difference quotient Δ_h F -> H uniformly in w_4 norm!
   have hdiff_tend : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ h : ℝ, h ≠ 0 → |h| < δ →
     ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 4 ξ * ‖((h⁻¹ : ℝ) : ℂ) * (F t (ξ + h • e3 r) - F t ξ) - H t ξ‖ ≤ C_gr * ε := by
    intro ε hε
    obtain ⟨LQ, hLQ_nn, hLQ⟩ := hQ.L1_bound
    obtain ⟨MQ4, hMQ4_nn, hMQ4⟩ := hQ.2 4
    obtain ⟨CB6, hCB6_nn, hCB6⟩ := hB_rd.2 6
    obtain ⟨CF6, hCF6_nn, hCF6⟩ := hF.2 6
    set Cp1 : ℝ := 16 * Real.pi ^ 2 * L + 1
    set Cp2 : ℝ := 4 * (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) + 1
    set Cq : ℝ := (2 : ℝ) ^ 4 * (LQ + I₄ * MQ4) + 1
    have hCp1_pos : 0 < Cp1 := by dsimp only [Cp1]; positivity
    have hCp2_pos : 0 < Cp2 := by dsimp only [Cp2]; positivity
    have hCq_pos : 0 < Cq := by dsimp only [Cq]; have := I₄_pos; positivity
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (hF₀.2 r).2.rapidDecay.uniform_wk_shift_tendsto hL r 4 (ε := ε / 5) (by positivity)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hB_rd.uniform_wk_shift_tendsto hL r 5 (ε := ε / (5 * L * Cp1)) (by positivity)
    obtain ⟨δ₄, hδ₄_pos, hδ₄⟩ := hF.uniform_wk_shift_tendsto hL r 5 (ε := ε / (5 * L * Cq * Cp1)) (by positivity)
    set δ₁ : ℝ := ε / (5 * L * Cp2 * (CB6 + 1))
    set δ₃ : ℝ := ε / (5 * L * Cq * Cp2 * (CF6 + 1))
    set δ : ℝ := min (min (min δ₀ δ₂) (min δ₄ 1)) (min δ₁ δ₃)
    refine ⟨δ, by dsimp only [δ, δ₁, δ₃]; positivity, fun h hh0 hh_lt => ?_⟩
    have hh1 : |h| ≤ 1 := le_trans hh_lt.le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hh_d0 : |h| < δ₀ := lt_of_lt_of_le hh_lt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hh_d2 : |h| < δ₂ := lt_of_lt_of_le hh_lt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hh_d4 : |h| < δ₄ := lt_of_lt_of_le hh_lt (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have hh_d1 : |h| < δ₁ := lt_of_lt_of_le hh_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hh_d3 : |h| < δ₃ := lt_of_lt_of_le hh_lt ((min_le_right _ _).trans (min_le_right _ _))
    let ΔF : ℝ → R3 → ℂ := fun t ξ => ((h⁻¹ : ℝ) : ℂ) * (F t (ξ + h • e3 r) - F t ξ)
    let E_h : ℝ → R3 → ℂ := fun t ξ => ΔF t ξ - H t ξ
    have hΔF_rd : RapidDecay L ΔF := by
     have hsh_c : ContinuousOn (fun p : ℝ × R3 => F p.1 (p.2 + h • e3 r)) (Icc (-L) L ×ˢ univ) :=
      (hF.1.comp (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const)) (fun p hp => ⟨hp.1, trivial⟩)).congr fun _ _ => rfl
     refine ⟨continuousOn_const.mul (hsh_c.sub hF.1), fun k => ?_⟩
     obtain ⟨Ck, hCk_nn, hCk⟩ := hF.2 k
     refine ⟨|h|⁻¹ * (((2 : ℝ) ^ k + 1) * Ck), by positivity, fun t ht ξ => ?_⟩
     have hw_sh : w k ξ ≤ (2 : ℝ) ^ k * w k (ξ + h • e3 r) := by
      have h1 : 1 + ‖ξ‖ ≤ 2 * (1 + ‖ξ + h • e3 r‖) := by
       have htri : ‖ξ‖ ≤ ‖ξ + h • e3 r‖ + ‖-(h • e3 r)‖ := by simpa only [add_neg_cancel_right] using norm_add_le (ξ + h • e3 r) (-(h • e3 r))
       rw [norm_neg, norm_smul, Real.norm_eq_abs, norm_e3, mul_one] at htri; linarith [norm_nonneg (ξ + h • e3 r)]
      calc w k ξ = (1 + ‖ξ‖) ^ k := rfl
       _ ≤ (2 * (1 + ‖ξ + h • e3 r‖)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
       _ = (2 : ℝ) ^ k * w k (ξ + h • e3 r) := mul_pow _ _ _
     dsimp only [ΔF]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
     have hsub : w k ξ * ‖F t (ξ + h • e3 r) - F t ξ‖ ≤ ((2 : ℝ) ^ k + 1) * Ck := by
      have h1 : w k ξ * ‖F t (ξ + h • e3 r)‖ ≤ (2 : ℝ) ^ k * Ck :=
       (mul_le_mul_of_nonneg_right hw_sh (norm_nonneg _)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hCk t ht _) (by positivity))
      calc w k ξ * ‖F t (ξ + h • e3 r) - F t ξ‖ ≤ w k ξ * (‖F t (ξ + h • e3 r)‖ + ‖F t ξ‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (w_nonneg k ξ)
       _ = w k ξ * ‖F t (ξ + h • e3 r)‖ + w k ξ * ‖F t ξ‖ := by ring
       _ ≤ (2 : ℝ) ^ k * Ck + Ck := add_le_add h1 (hCk t ht ξ)
       _ = ((2 : ℝ) ^ k + 1) * Ck := by ring
     calc w k ξ * (|h|⁻¹ * ‖F t (ξ + h • e3 r) - F t ξ‖) = |h|⁻¹ * (w k ξ * ‖F t (ξ + h • e3 r) - F t ξ‖) := by ring
      _ ≤ |h|⁻¹ * (((2 : ℝ) ^ k + 1) * Ck) := mul_le_mul_of_nonneg_left hsub (by positivity)
    have hEh_rd : RapidDecay L E_h := by
     refine ⟨hΔF_rd.1.sub hH_rd.1, fun k => ?_⟩
     obtain ⟨C₁, hC₁_nn, hC₁⟩ := hΔF_rd.2 k
     obtain ⟨C₂, hC₂_nn, hC₂⟩ := hH_rd.2 k
     exact ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun t ht ξ =>
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (w_nonneg k ξ)).trans (by linarith [hC₁ t ht ξ, hC₂ t ht ξ])⟩
    obtain ⟨BE, hBE_nn, hBE⟩ := hEh_rd.2 4
    refine hgr hε.le hEh_rd.1 ⟨BE, hBE_nn, hBE⟩ (fun t ht ξ => ?_)
    -- Bound residual w 4 ξ * ‖E_h t ξ - linVolterra Q E_h t ξ‖ ≤ ε via the 5 pieces!
    let dph : ℝ → R3 → ℂ := fun s z => ((h⁻¹ : ℝ) : ℂ) * (phase s (z + h • e3 r) - phase s z)
    let dp : ℝ → R3 → ℂ := fun s z => (((-(8 * Real.pi ^ 2 * s * z r : ℝ) : ℂ) * Complex.I) * phase s z)
    let T1 : ℝ → R3 → ℂ := fun s z => (dph (-s) z - dp (-s) z) * B s z
    let T2 : ℝ → R3 → ℂ := fun s z => dph (-s) z * (B s (z + h • e3 r) - B s z)
    let T3_in : ℝ → R3 → ℂ := fun s ζ => (dph s ζ - dp s ζ) * F s ζ
    let T4_in : ℝ → R3 → ℂ := fun s ζ => dph s ζ * (F s (ζ + h • e3 r) - F s ζ)
    let T3 : ℝ → R3 → ℂ := fun s z => phase (-s) z * conv (T3_in s) (Q s) z
    let T4 : ℝ → R3 → ℂ := fun s z => phase (-s) z * conv (T4_in s) (Q s) z
    have h_alg_s : ∀ s ∈ Icc (-L) L,
      ((h⁻¹ : ℝ) : ℂ) * (Mphase (-s) (B s) (ξ + h • e3 r) - Mphase (-s) (B s) ξ) -
        (K1 s ξ + K2 s ξ) - Mphase (-s) (conv (Mphase s (ΔF s)) (Q s)) ξ =
      T1 s ξ + T2 s ξ + T3 s ξ + T4 s ξ := fun s hs => by
     have hB_sh : B s (ξ + h • e3 r) = conv (fun ζ => Mphase s (F s) (ζ + h • e3 r)) (Q s) ξ := by
      unfold B conv; refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      have hpt : ξ + h • e3 r - η = (ξ - η) + h • e3 r := by abel
      dsimp only; rw [hpt]
     have hconv_id : ((h⁻¹ : ℝ) : ℂ) * (B s (ξ + h • e3 r) - B s ξ) - conv (K2_in s) (Q s) ξ - conv (Mphase s (ΔF s)) (Q s) ξ =
       conv (T3_in s) (Q s) ξ + conv (T4_in s) (Q s) ξ := by
      -- Prove integrability of each product with Q s η, then combine inside ∫ η!
      have hint_q : ∀ {G : R3 → ℂ}, Continuous G → (∃ C ≥ 0, ∀ ζ, ‖G ζ‖ ≤ C) → Integrable (fun η : R3 => G (ξ - η) * Q s η) volume := fun {G} hGc ⟨C, hC_nn, hCG⟩ => by
       have hQc : Continuous (Q s) := continuousOn_univ.mp ((hQ.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)
       refine ((hQ.integrable hs).norm.const_mul C).mono' ((hGc.comp (continuous_const.sub continuous_id)).mul hQc).aestronglyMeasurable (Eventually.of_forall fun η => ?_)
       rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCG _) (norm_nonneg _)
      have hFc : Continuous (F s) := continuousOn_univ.mp ((hF.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)
      have hHc : Continuous (H s) := continuousOn_univ.mp ((hH_rd.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)
      have hpc : Continuous (phase s) := (continuous_phase.comp ((continuous_const (y := s)).prodMk continuous_id)).congr fun _ => rfl
      obtain ⟨CF0, hCF0_nn, hCF0⟩ := hF.2 0
      obtain ⟨CF1, hCF1_nn, hCF1⟩ := hF.2 1
      obtain ⟨CH0, hCH0_nn, hCH0⟩ := hH_rd.2 0
      have hi_sh := hint_q (G := fun ζ => Mphase s (F s) (ζ + h • e3 r)) ((hpc.mul hFc).comp (continuous_id.add continuous_const))
       ⟨CF0, hCF0_nn, fun ζ => by rw [norm_Mphase]; simpa only [w, pow_zero, one_mul] using hCF0 s hs _⟩
      have hi_0 := hint_q (G := Mphase s (F s)) (hpc.mul hFc)
       ⟨CF0, hCF0_nn, fun ζ => by rw [norm_Mphase]; simpa only [w, pow_zero, one_mul] using hCF0 s hs _⟩
      have hi_K2 := hint_q (G := K2_in s)
       (continuous_const.mul (continuous_const.mul ((Complex.continuous_ofReal.comp (EuclideanSpace.proj r).continuous).mul (((continuous_phase.comp ((continuous_const (y := 1 * s)).prodMk continuous_id)).congr fun _ => rfl).mul hFc))))
       ⟨8 * Real.pi ^ 2 * L * CF1, by positivity, fun ζ => by
        dsimp only [K2_in]; rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, norm_phase, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi ^ 2)]
        have hζr : |ζ r| ≤ 1 + ‖ζ‖ := by have := PiLp.norm_apply_le ζ r; rw [Real.norm_eq_abs] at this; linarith
        have hF1 := hCF1 s hs ζ; simp only [w, pow_one] at hF1
        calc 8 * Real.pi ^ 2 * (|s| * (|ζ r| * ‖F s ζ‖)) ≤ 8 * Real.pi ^ 2 * (L * ((1 + ‖ζ‖) * ‖F s ζ‖)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul (abs_le.mpr hs) (mul_le_mul_of_nonneg_right hζr (norm_nonneg _)) (by positivity) hL.le) (by positivity)
         _ ≤ 8 * Real.pi ^ 2 * (L * CF1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF1 hL.le) (by positivity)
         _ = 8 * Real.pi ^ 2 * L * CF1 := by ring⟩
      have hi_E := hint_q (G := Mphase s (ΔF s)) (hpc.mul (continuous_const.mul ((hFc.comp (continuous_id.add continuous_const)).sub hFc)))
       ⟨|h|⁻¹ * (2 * CF0), by positivity, fun ζ => by
        rw [norm_Mphase]; dsimp only [ΔF]
        have h1 : ‖F s (ζ + h • e3 r)‖ ≤ CF0 := by simpa only [w, pow_zero, one_mul] using hCF0 s hs _
        have h2 : ‖F s ζ‖ ≤ CF0 := by simpa only [w, pow_zero, one_mul] using hCF0 s hs _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity)⟩
      have hi_T3 := hint_q (G := T3_in s)
       (((continuous_const.mul ((hpc.comp (continuous_id.add continuous_const)).sub hpc)).sub
         ((((Complex.continuous_ofReal.comp (continuous_const.mul (EuclideanSpace.proj r).continuous)).neg).mul continuous_const).mul hpc)).mul hFc)
       ⟨Cp2 * CF6, by positivity, fun ζ => by
        dsimp only [T3_in, dph, dp]; rw [norm_mul]
        have hpd := (phase_diffQuot_bounds hL (abs_le.mpr hs) r ζ hh0 hh1).2
        have hw2 : (1 + ‖ζ‖ + 1) ^ 2 ≤ 4 * w 2 ζ := by unfold w; nlinarith [norm_nonneg ζ]
        have hF2 : w 2 ζ * ‖F s ζ‖ ≤ CF6 := (mul_le_mul_of_nonneg_right (w_mono (by omega : 2 ≤ 6) ζ) (norm_nonneg _)).trans (hCF6 s hs ζ)
        have h1 : ‖((h⁻¹ : ℝ) : ℂ) * (phase s (ζ + h • e3 r) - phase s ζ) - ((-(8 * Real.pi ^ 2 * s * ζ r : ℝ) : ℂ) * Complex.I) * phase s ζ‖ ≤ Cp2 * w 2 ζ := by
         calc _ ≤ (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (1 + ‖ζ‖ + 1) ^ 2 * 1 :=
            hpd.trans (mul_le_mul_of_nonneg_left hh1 (by positivity))
          _ ≤ (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (4 * w 2 ζ) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hw2 (by positivity)
          _ ≤ Cp2 * w 2 ζ := by dsimp only [Cp2]; nlinarith [w_nonneg 2 ζ]
        calc _ ≤ (Cp2 * w 2 ζ) * ‖F s ζ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
         _ = Cp2 * (w 2 ζ * ‖F s ζ‖) := by ring
         _ ≤ Cp2 * CF6 := mul_le_mul_of_nonneg_left hF2 hCp2_pos.le⟩
      have hi_T4 := hint_q (G := T4_in s)
       ((continuous_const.mul ((hpc.comp (continuous_id.add continuous_const)).sub hpc)).mul ((hFc.comp (continuous_id.add continuous_const)).sub hFc))
       ⟨Cp1 * (4 * CF1), by positivity, fun ζ => by
        dsimp only [T4_in, dph]; rw [norm_mul]
        have hpd := (phase_diffQuot_bounds hL (abs_le.mpr hs) r ζ hh0 hh1).1
        have h1 : ‖((h⁻¹ : ℝ) : ℂ) * (phase s (ζ + h • e3 r) - phase s ζ)‖ ≤ Cp1 * w 1 ζ := by
         have hw1 : 1 + ‖ζ‖ + 1 ≤ 2 * w 1 ζ := by unfold w; rw [pow_one]; linarith [norm_nonneg ζ]
         calc _ ≤ 8 * Real.pi ^ 2 * L * (2 * w 1 ζ) := hpd.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))
          _ ≤ Cp1 * w 1 ζ := by dsimp only [Cp1]; nlinarith [w_nonneg 1 ζ]
        have h2 : w 1 ζ * ‖F s (ζ + h • e3 r) - F s ζ‖ ≤ 4 * CF1 := by
         have hw_sh : w 1 ζ ≤ 2 * w 1 (ζ + h • e3 r) := by
          have htri : ‖ζ‖ ≤ ‖ζ + h • e3 r‖ + ‖-(h • e3 r)‖ := by simpa only [add_neg_cancel_right] using norm_add_le (ζ + h • e3 r) (-(h • e3 r))
          rw [norm_neg, norm_smul, Real.norm_eq_abs, norm_e3, mul_one] at htri; unfold w; rw [pow_one, pow_one]; linarith [norm_nonneg (ζ + h • e3 r)]
         calc w 1 ζ * ‖F s (ζ + h • e3 r) - F s ζ‖ ≤ w 1 ζ * (‖F s (ζ + h • e3 r)‖ + ‖F s ζ‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (w_nonneg 1 ζ)
          _ ≤ 2 * (w 1 (ζ + h • e3 r) * ‖F s (ζ + h • e3 r)‖) + w 1 ζ * ‖F s ζ‖ := by nlinarith [norm_nonneg (F s (ζ + h • e3 r))]
          _ ≤ 2 * CF1 + CF1 := add_le_add (mul_le_mul_of_nonneg_left (hCF1 s hs _) (by norm_num)) (hCF1 s hs ζ)
          _ ≤ 4 * CF1 := by linarith
        calc _ ≤ (Cp1 * w 1 ζ) * ‖F s (ζ + h • e3 r) - F s ζ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
         _ = Cp1 * (w 1 ζ * ‖F s (ζ + h • e3 r) - F s ζ‖) := by ring
         _ ≤ Cp1 * (4 * CF1) := mul_le_mul_of_nonneg_left h2 hCp1_pos.le⟩
      have hi_sh0 : Integrable (fun a : R3 => ((h⁻¹ : ℝ) : ℂ) * (Mphase s (F s) (ξ - a + h • e3 r) * Q s a - Mphase s (F s) (ξ - a) * Q s a)) volume :=
       (hi_sh.sub hi_0).const_mul _
      have hi_sub3 : Integrable (fun a : R3 => ((h⁻¹ : ℝ) : ℂ) * (Mphase s (F s) (ξ - a + h • e3 r) * Q s a - Mphase s (F s) (ξ - a) * Q s a) - K2_in s (ξ - a) * Q s a) volume :=
       hi_sh0.sub hi_K2
      rw [hB_sh]; unfold B conv
      rw [← integral_sub hi_sh hi_0, ← integral_const_mul, ← integral_sub hi_sh0 hi_K2,
       ← integral_sub hi_sub3 hi_E, ← integral_add hi_T3 hi_T4]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      dsimp only [Mphase, K2_in, ΔF, T3_in, T4_in, dph, dp]
      rw [one_mul]; push_cast; ring
     have hK1_eq : K1 s ξ = dp (-s) ξ * B s ξ := by
      dsimp only [K1, dp]; rw [neg_one_mul]; push_cast; ring
     have hK2_eq : K2 s ξ = phase (-s) ξ * conv (K2_in s) (Q s) ξ := by
      dsimp only [K2]; rw [neg_one_mul]
     dsimp only [Mphase, T1, T2, T3, T4, dph]
     rw [hK1_eq, hK2_eq]
     linear_combination phase (-s) ξ * hconv_id
    -- Integrate h_alg_s over 0..t and bound each of the 5 pieces by ε / 5!
    have hF₀_piece : w 4 ξ * ‖((h⁻¹ : ℝ) : ℂ) * (F₀ t (ξ + h • e3 r) - F₀ t ξ) - pdr r (F₀ t) ξ‖ ≤ ε / 5 := by
     have hpf_c : Continuous (fun θ : ℝ => pdr r (F₀ t) (ξ + θ • e3 r)) := by
      have h1 := (hF₀.2 r).2.rapidDecay.1
      exact continuousOn_univ.mp ((h1.comp ((continuousOn_const (c := t)).prodMk (continuousOn_const.add (continuousOn_id.smul continuousOn_const))) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl)
     have hftc : F₀ t (ξ + h • e3 r) - F₀ t ξ = ∫ θ in (0 : ℝ)..h, pdr r (F₀ t) (ξ + θ • e3 r) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := h) (f := fun θ => F₀ t (ξ + θ • e3 r)) (f' := fun θ => pdr r (F₀ t) (ξ + θ • e3 r))
       (fun θ _ => by
        have hsh : (fun τ : ℝ => F₀ t (ξ + τ • e3 r)) = fun τ => F₀ t ((ξ + θ • e3 r) + (τ - θ) • e3 r) := by ext τ; congr 1; rw [sub_smul]; abel
        rw [hsh]
        have hd0 : HasDerivAt (fun τ : ℝ => F₀ t ((ξ + θ • e3 r) + τ • e3 r)) (pdr r (F₀ t) (ξ + θ • e3 r)) (θ - θ) := by
         rw [sub_self]; exact (hF₀.2 r).1 t ht (ξ + θ • e3 r)
        have hlin : HasDerivAt (fun τ : ℝ => τ - θ) 1 θ := (hasDerivAt_id' θ).sub_const θ
        simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp (h := fun τ : ℝ => τ - θ) θ hd0 hlin)
       (hpf_c.intervalIntegrable 0 h)
      simpa only [zero_smul, add_zero] using h1.symm
     have hdiff : ((h⁻¹ : ℝ) : ℂ) * (F₀ t (ξ + h • e3 r) - F₀ t ξ) - pdr r (F₀ t) ξ =
       ((h⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..h, (pdr r (F₀ t) (ξ + θ • e3 r) - pdr r (F₀ t) ξ) := by
      rw [hftc, intervalIntegral.integral_sub (hpf_c.intervalIntegrable 0 h) intervalIntegrable_const,
       intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_sub]
      have hinv : ((h⁻¹ : ℝ) : ℂ) * ((h : ℂ) * pdr r (F₀ t) ξ) = pdr r (F₀ t) ξ := by
       rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hh0, Complex.ofReal_one, one_mul]
      rw [hinv]
     rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
     have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
      (f := fun θ => pdr r (F₀ t) (ξ + θ • e3 r) - pdr r (F₀ t) ξ) (C := (ε / 5) * (w 4 ξ)⁻¹) fun θ hθ => by
       have hθ_lt : |θ| < δ₀ := by
        have hθ_le : |θ| ≤ |h| := by
         have hθ' := Set.uIoc_subset_uIcc hθ
         rcases le_total 0 h with hle | hle
         · rw [Set.uIcc_of_le hle] at hθ'; rw [abs_of_nonneg hθ'.1, abs_of_nonneg hle]; exact hθ'.2
         · rw [Set.uIcc_of_ge hle] at hθ'; rw [abs_of_nonpos hθ'.2, abs_of_nonpos hle]; linarith [hθ'.1]
        exact lt_of_le_of_lt hθ_le hh_d0
       have h1 := hδ₀ θ hθ_lt t ht ξ
       rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)
     rw [sub_zero] at hbd
     have hw_ne : w 4 ξ ≠ 0 := (w_pos 4 ξ).ne'
     calc w 4 ξ * (|h|⁻¹ * ‖∫ θ in (0 : ℝ)..h, (pdr r (F₀ t) (ξ + θ • e3 r) - pdr r (F₀ t) ξ)‖)
       ≤ w 4 ξ * (|h|⁻¹ * ((ε / 5) * (w 4 ξ)⁻¹ * |h|)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (by positivity)) (w_nonneg 4 ξ)
      _ = ε / 5 := by field_simp [hw_ne, abs_ne_zero.mpr hh0]
    have hT_bd : ∀ s ∈ Icc (-L) L, w 4 ξ * ‖T1 s ξ + T2 s ξ + T3 s ξ + T4 s ξ‖ ≤ (4 * ε) / (5 * L) := fun s hs => by
     have hT1 : w 4 ξ * ‖T1 s ξ‖ ≤ ε / (5 * L) := by
      dsimp only [T1, dph, dp]; rw [norm_mul]
      have hpd := (phase_diffQuot_bounds hL (by rw [abs_neg]; exact abs_le.mpr hs) r ξ hh0 hh1).2
      have hw2 : (1 + ‖ξ‖ + 1) ^ 2 ≤ 4 * w 2 ξ := by unfold w; nlinarith [norm_nonneg ξ]
      have h1 : ‖((h⁻¹ : ℝ) : ℂ) * (phase (-s) (ξ + h • e3 r) - phase (-s) ξ) - ((-(8 * Real.pi ^ 2 * -s * ξ r : ℝ) : ℂ) * Complex.I) * phase (-s) ξ‖ ≤ Cp2 * w 2 ξ * |h| := by
       calc _ ≤ (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (4 * w 2 ξ) * |h| :=
          hpd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 (by positivity)) (abs_nonneg h))
        _ ≤ Cp2 * w 2 ξ * |h| := by dsimp only [Cp2]; nlinarith [w_nonneg 2 ξ, abs_nonneg h]
      have hB6 : w 6 ξ * ‖B s ξ‖ ≤ CB6 := hCB6 s hs ξ
      have hw46 : w 4 ξ * w 2 ξ = w 6 ξ := by unfold w; rw [← pow_add]
      calc w 4 ξ * (‖_‖ * ‖B s ξ‖) ≤ w 4 ξ * ((Cp2 * w 2 ξ * |h|) * ‖B s ξ‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (w_nonneg 4 ξ)
       _ = Cp2 * |h| * (w 4 ξ * w 2 ξ * ‖B s ξ‖) := by ring
       _ ≤ Cp2 * |h| * (CB6 + 1) := by rw [hw46]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
       _ ≤ Cp2 * δ₁ * (CB6 + 1) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_d1.le hCp2_pos.le) (by positivity)
       _ = ε / (5 * L) := by dsimp only [δ₁]; field_simp [hL.ne', hCp2_pos.ne', (by linarith : CB6 + 1 ≠ 0)]
     have hT2 : w 4 ξ * ‖T2 s ξ‖ ≤ ε / (5 * L) := by
      dsimp only [T2, dph]; rw [norm_mul]
      have hpd := (phase_diffQuot_bounds hL (by rw [abs_neg]; exact abs_le.mpr hs) r ξ hh0 hh1).1
      have hw1 : 1 + ‖ξ‖ + 1 ≤ 2 * w 1 ξ := by unfold w; rw [pow_one]; linarith [norm_nonneg ξ]
      have h1 : ‖((h⁻¹ : ℝ) : ℂ) * (phase (-s) (ξ + h • e3 r) - phase (-s) ξ)‖ ≤ Cp1 * w 1 ξ := by
       calc _ ≤ 8 * Real.pi ^ 2 * L * (2 * w 1 ξ) := hpd.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))
        _ ≤ Cp1 * w 1 ξ := by dsimp only [Cp1]; nlinarith [w_nonneg 1 ξ]
      have hw45 : w 4 ξ * w 1 ξ = w 5 ξ := by unfold w; rw [← pow_add]
      calc w 4 ξ * (‖_‖ * ‖B s (ξ + h • e3 r) - B s ξ‖)
        ≤ w 4 ξ * ((Cp1 * w 1 ξ) * ‖B s (ξ + h • e3 r) - B s ξ‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (w_nonneg 4 ξ)
       _ = Cp1 * (w 5 ξ * ‖B s (ξ + h • e3 r) - B s ξ‖) := by rw [← hw45]; ring
       _ ≤ Cp1 * (ε / (5 * L * Cp1)) := mul_le_mul_of_nonneg_left (hδ₂ h hh_d2 s hs ξ) hCp1_pos.le
       _ = ε / (5 * L) := by field_simp [hL.ne', hCp1_pos.ne']
     have hT3 : w 4 ξ * ‖T3 s ξ‖ ≤ ε / (5 * L) := by
      dsimp only [T3]; rw [norm_mul, norm_phase, one_mul]
      have hM3 : ∀ ζ : R3, w 4 ζ * ‖T3_in s ζ‖ ≤ Cp2 * |h| * (CF6 + 1) := fun ζ => by
       dsimp only [T3_in, dph, dp]; rw [norm_mul]
       have hpd := (phase_diffQuot_bounds hL (abs_le.mpr hs) r ζ hh0 hh1).2
       have hw2 : (1 + ‖ζ‖ + 1) ^ 2 ≤ 4 * w 2 ζ := by unfold w; nlinarith [norm_nonneg ζ]
       have h1 : ‖((h⁻¹ : ℝ) : ℂ) * (phase s (ζ + h • e3 r) - phase s ζ) - ((-(8 * Real.pi ^ 2 * s * ζ r : ℝ) : ℂ) * Complex.I) * phase s ζ‖ ≤ Cp2 * w 2 ζ * |h| := by
        calc _ ≤ (8 * Real.pi ^ 2 * L + 64 * Real.pi ^ 4 * L ^ 2) * (4 * w 2 ζ) * |h| :=
           hpd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 (by positivity)) (abs_nonneg h))
         _ ≤ Cp2 * w 2 ζ * |h| := by dsimp only [Cp2]; nlinarith [w_nonneg 2 ζ, abs_nonneg h]
       have hw46 : w 4 ζ * w 2 ζ = w 6 ζ := by unfold w; rw [← pow_add]
       calc w 4 ζ * (‖_‖ * ‖F s ζ‖) ≤ w 4 ζ * ((Cp2 * w 2 ζ * |h|) * ‖F s ζ‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (w_nonneg 4 ζ)
        _ = Cp2 * |h| * (w 6 ζ * ‖F s ζ‖) := by rw [← hw46]; ring
        _ ≤ Cp2 * |h| * (CF6 + 1) := mul_le_mul_of_nonneg_left (by linarith [hCF6 s hs ζ]) (by positivity)
      have hT3_c : Continuous (T3_in s) := by
       have hFc := continuousOn_univ.mp ((hF.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)
       have hpc : Continuous (phase s) := (continuous_phase.comp ((continuous_const (y := s)).prodMk continuous_id)).congr fun _ => rfl
       exact (((continuous_const.mul ((hpc.comp (continuous_id.add continuous_const)).sub hpc)).sub
         ((((Complex.continuous_ofReal.comp (continuous_const.mul (EuclideanSpace.proj r).continuous)).neg).mul continuous_const).mul hpc)).mul hFc)
      have hT3_int : Integrable (T3_in s) volume := integrable_of_wk_bound le_rfl hT3_c.aestronglyMeasurable hM3
      have hT3_L1 : ∫ ζ : R3, ‖T3_in s ζ‖ ≤ I₄ * (Cp2 * |h| * (CF6 + 1)) := integral_norm_le_I₄_mul le_rfl (by positivity) hT3_int.1 hM3
      have hcw := conv_wk_le hT3_int (hQ.integrable hs) hT3_L1 (hLQ s hs) hM3 (hMQ4 s hs) (by positivity) hMQ4_nn ξ
      calc w 4 ξ * ‖conv (T3_in s) (Q s) ξ‖ ≤ ((2 : ℝ) ^ 4 * (LQ + I₄ * MQ4)) * (Cp2 * |h| * (CF6 + 1)) := hcw.trans_eq (by ring)
       _ ≤ Cq * (Cp2 * δ₃ * (CF6 + 1)) := by
         refine mul_le_mul (by dsimp only [Cq]; linarith) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_d3.le hCp2_pos.le) (by positivity)) (by positivity) hCq_pos.le
       _ = ε / (5 * L) := by dsimp only [δ₃]; field_simp [hL.ne', hCq_pos.ne', hCp2_pos.ne', (by linarith : CF6 + 1 ≠ 0)]
     have hT4 : w 4 ξ * ‖T4 s ξ‖ ≤ ε / (5 * L) := by
      dsimp only [T4]; rw [norm_mul, norm_phase, one_mul]
      have hM4 : ∀ ζ : R3, w 4 ζ * ‖T4_in s ζ‖ ≤ ε / (5 * L * Cq) := fun ζ => by
       dsimp only [T4_in, dph]; rw [norm_mul]
       have hpd := (phase_diffQuot_bounds hL (abs_le.mpr hs) r ζ hh0 hh1).1
       have hw1 : 1 + ‖ζ‖ + 1 ≤ 2 * w 1 ζ := by unfold w; rw [pow_one]; linarith [norm_nonneg ζ]
       have h1 : ‖((h⁻¹ : ℝ) : ℂ) * (phase s (ζ + h • e3 r) - phase s ζ)‖ ≤ Cp1 * w 1 ζ := by
        calc _ ≤ 8 * Real.pi ^ 2 * L * (2 * w 1 ζ) := hpd.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))
         _ ≤ Cp1 * w 1 ζ := by dsimp only [Cp1]; nlinarith [w_nonneg 1 ζ]
       have hw45 : w 4 ζ * w 1 ζ = w 5 ζ := by unfold w; rw [← pow_add]
       calc w 4 ζ * (‖_‖ * ‖F s (ζ + h • e3 r) - F s ζ‖)
         ≤ w 4 ζ * ((Cp1 * w 1 ζ) * ‖F s (ζ + h • e3 r) - F s ζ‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (w_nonneg 4 ζ)
        _ = Cp1 * (w 5 ζ * ‖F s (ζ + h • e3 r) - F s ζ‖) := by rw [← hw45]; ring
        _ ≤ Cp1 * (ε / (5 * L * Cq * Cp1)) := mul_le_mul_of_nonneg_left (hδ₄ h hh_d4 s hs ζ) hCp1_pos.le
        _ = ε / (5 * L * Cq) := by field_simp [hL.ne', hCq_pos.ne', hCp1_pos.ne']
      have hT4_c : Continuous (T4_in s) := by
       have hFc := continuousOn_univ.mp ((hF.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)
       have hpc : Continuous (phase s) := (continuous_phase.comp ((continuous_const (y := s)).prodMk continuous_id)).congr fun _ => rfl
       exact (continuous_const.mul ((hpc.comp (continuous_id.add continuous_const)).sub hpc)).mul ((hFc.comp (continuous_id.add continuous_const)).sub hFc)
      have hT4_int : Integrable (T4_in s) volume := integrable_of_wk_bound le_rfl hT4_c.aestronglyMeasurable hM4
      have hT4_L1 : ∫ ζ : R3, ‖T4_in s ζ‖ ≤ I₄ * (ε / (5 * L * Cq)) := integral_norm_le_I₄_mul le_rfl (by positivity) hT4_int.1 hM4
      have hcw := conv_wk_le hT4_int (hQ.integrable hs) hT4_L1 (hLQ s hs) hM4 (hMQ4 s hs) (by positivity) hMQ4_nn ξ
      calc w 4 ξ * ‖conv (T4_in s) (Q s) ξ‖ ≤ ((2 : ℝ) ^ 4 * (LQ + I₄ * MQ4)) * (ε / (5 * L * Cq)) := hcw.trans_eq (by ring)
       _ ≤ Cq * (ε / (5 * L * Cq)) := mul_le_mul_of_nonneg_right (by dsimp only [Cq]; linarith) (by positivity)
       _ = ε / (5 * L) := by field_simp [hL.ne', hCq_pos.ne']
     have htri : ‖T1 s ξ + T2 s ξ + T3 s ξ + T4 s ξ‖ ≤ ‖T1 s ξ‖ + ‖T2 s ξ‖ + ‖T3 s ξ‖ + ‖T4 s ξ‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
     calc w 4 ξ * ‖T1 s ξ + T2 s ξ + T3 s ξ + T4 s ξ‖
      _ ≤ w 4 ξ * ‖T1 s ξ‖ + w 4 ξ * ‖T2 s ξ‖ + w 4 ξ * ‖T3 s ξ‖ + w 4 ξ * ‖T4 s ξ‖ := by
         have := mul_le_mul_of_nonneg_left htri (w_nonneg 4 ξ); linarith
      _ ≤ ε / (5 * L) + ε / (5 * L) + ε / (5 * L) + ε / (5 * L) := by linarith
      _ = (4 * ε) / (5 * L) := by ring
    -- Combine the Volterra integral identity!
    have h_ii : ∀ {G : ℝ → R3 → ℂ}, RapidDecay L G → IntervalIntegrable (fun s => G s ξ) volume 0 t := fun {G} hG =>
     (((hG.1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).intervalIntegrable
    have hMB_rd : RapidDecay L (fun s => Mphase (-s) (B s)) := hB_rd.Mphase_neg
    have hMB_sh_ii : IntervalIntegrable (fun s => Mphase (-s) (B s) (ξ + h • e3 r)) volume 0 t :=
     (((hMB_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ + h • e3 r))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht)).intervalIntegrable
    have hres_eq : E_h t ξ - linVolterra Q E_h t ξ =
      (((h⁻¹ : ℝ) : ℂ) * (F₀ t (ξ + h • e3 r) - F₀ t ξ) - pdr r (F₀ t) ξ) +
      (-Complex.I) * ∫ s in (0 : ℝ)..t, (T1 s ξ + T2 s ξ + T3 s ξ + T4 s ξ) := by
     have hlin_sum : ∀ s ∈ Icc (-L) L,
       Mphase (-s) (conv (Mphase s (H s)) (Q s)) ξ + Mphase (-s) (conv (Mphase s (E_h s)) (Q s)) ξ =
       Mphase (-s) (conv (Mphase s (ΔF s)) (Q s)) ξ := fun s hs => by
      have hint_lin : ∀ {G : ℝ → R3 → ℂ}, RapidDecay L G → Integrable (fun η : R3 => Mphase s (G s) (ξ - η) * Q s η) volume := fun {G} hG => by
       obtain ⟨CG, _, hCG⟩ := hG.2 0
       have hGc := continuousOn_univ.mp ((hG.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)
       have hQc := continuousOn_univ.mp ((hQ.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)
       have hpc : Continuous (phase s) := (continuous_phase.comp ((continuous_const (y := s)).prodMk continuous_id)).congr fun _ => rfl
       refine ((hQ.integrable hs).norm.const_mul CG).mono' (((hpc.mul hGc).comp (continuous_const.sub continuous_id)).mul hQc).aestronglyMeasurable (Eventually.of_forall fun η => ?_)
       rw [norm_mul, norm_Mphase]; exact mul_le_mul_of_nonneg_right (by simpa only [w, pow_zero, one_mul] using hCG s hs _) (norm_nonneg _)
      dsimp only [Mphase]; rw [← mul_add]; congr 1; unfold conv
      rw [← integral_add (hint_lin hH_rd) (hint_lin hEh_rd)]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      dsimp only [Mphase, E_h]; ring
     have hi_H := h_ii ((hH_rd.Mphase.conv hQ).Mphase_neg)
     have hi_Eh := h_ii ((hEh_rd.Mphase.conv hQ).Mphase_neg)
     have hi_ΔF := h_ii ((hΔF_rd.Mphase.conv hQ).Mphase_neg)
     have hint_sum : (∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (H s)) (Q s)) ξ) +
         (∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (E_h s)) (Q s)) ξ) =
         ∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (ΔF s)) (Q s)) ξ := by
      rw [← intervalIntegral.integral_add hi_H hi_Eh]
      exact intervalIntegral.integral_congr fun s hs => hlin_sum s (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht hs)
     have h1 : E_h t ξ - linVolterra Q E_h t ξ =
       (((h⁻¹ : ℝ) : ℂ) * (F₀ t (ξ + h • e3 r) - F₀ t ξ) - pdr r (F₀ t) ξ) +
       (-Complex.I) * (((h⁻¹ : ℝ) : ℂ) * ((∫ s in (0 : ℝ)..t, Mphase (-s) (B s) (ξ + h • e3 r)) - (∫ s in (0 : ℝ)..t, Mphase (-s) (B s) ξ)) -
         (∫ s in (0 : ℝ)..t, (K1 s ξ + K2 s ξ)) - (∫ s in (0 : ℝ)..t, Mphase (-s) (conv (Mphase s (ΔF s)) (Q s)) ξ)) := by
      dsimp only [E_h, ΔF]; rw [hF_eq t ht (ξ + h • e3 r), hF_eq t ht ξ, hH_eq t ht ξ]
      dsimp only [H_known, linVolterra, B]
      linear_combination Complex.I * hint_sum
     rw [h1]; congr 2
     have hi_K12 := h_ii (hK1_m.rapidDecay.add hK2_m.rapidDecay)
     have hi_mb_sub : IntervalIntegrable (fun s => ((h⁻¹ : ℝ) : ℂ) * (Mphase (-s) (B s) (ξ + h • e3 r) - Mphase (-s) (B s) ξ)) volume 0 t :=
      (hMB_sh_ii.sub (h_ii hMB_rd)).const_mul _
     have hi_mb_k : IntervalIntegrable (fun s => ((h⁻¹ : ℝ) : ℂ) * (Mphase (-s) (B s) (ξ + h • e3 r) - Mphase (-s) (B s) ξ) - (K1 s ξ + K2 s ξ)) volume 0 t :=
      hi_mb_sub.sub hi_K12
     rw [← intervalIntegral.integral_sub hMB_sh_ii (h_ii hMB_rd), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi_mb_sub hi_K12,
      ← intervalIntegral.integral_sub hi_mb_k hi_ΔF]
     exact intervalIntegral.integral_congr fun s hs => h_alg_s s (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht hs)
    rw [hres_eq]
    have hI_bd : w 4 ξ * ‖(-Complex.I) * ∫ s in (0 : ℝ)..t, (T1 s ξ + T2 s ξ + T3 s ξ + T4 s ξ)‖ ≤ 4 * ε / 5 := by
     rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
     have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun s => T1 s ξ + T2 s ξ + T3 s ξ + T4 s ξ) (C := ((4 * ε) / (5 * L)) * (w 4 ξ)⁻¹) fun s hs => by
       have hs_icc : s ∈ Icc (-L) L := Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ht (Set.uIoc_subset_uIcc hs)
       have h1 := hT_bd s hs_icc
       rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)
     rw [sub_zero] at hbd
     have hw_ne : w 4 ξ ≠ 0 := (w_pos 4 ξ).ne'
     calc w 4 ξ * ‖∫ s in (0 : ℝ)..t, (T1 s ξ + T2 s ξ + T3 s ξ + T4 s ξ)‖
       ≤ w 4 ξ * (((4 * ε) / (5 * L)) * (w 4 ξ)⁻¹ * |t|) := mul_le_mul_of_nonneg_left hbd (w_nonneg 4 ξ)
      _ = ((4 * ε) / (5 * L)) * |t| := by field_simp [hw_ne]
      _ ≤ ((4 * ε) / (5 * L)) * L := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
      _ = 4 * ε / 5 := by field_simp [hL.ne']
    calc w 4 ξ * ‖_ + _‖ ≤ w 4 ξ * (‖_‖ + ‖_‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (w_nonneg 4 ξ)
     _ = w 4 ξ * ‖_‖ + w 4 ξ * ‖_‖ := by ring
     _ ≤ ε / 5 + 4 * ε / 5 := add_le_add hF₀_piece hI_bd
     _ = ε := by ring
   -- Deduce HasDerivAt for F t along e3 r with derivative H t ξ, then apply IH(m) to H!
   have hF_der : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, HasDerivAt (fun θ : ℝ => F t (ξ + θ • e3 r)) (H t ξ) 0 := fun t ht ξ => by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hdiff_tend (ε / (2 * C_gr)) (by positivity)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh hne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have h1 := hδ h hne hh t ht ξ
    have h2 : 1 * ‖((h⁻¹ : ℝ) : ℂ) * (F t (ξ + h • e3 r) - F t ξ) - H t ξ‖ ≤ w 4 ξ * ‖((h⁻¹ : ℝ) : ℂ) * (F t (ξ + h • e3 r) - F t ξ) - H t ξ‖ :=
     mul_le_mul_of_nonneg_right (w_ge_one 4 ξ) (norm_nonneg _)
    have hlt : C_gr * (ε / (2 * C_gr)) < ε := by field_simp [hCgr_pos.ne']; linarith
    simpa only [zero_add, zero_smul, add_zero, dist_eq_norm, Complex.real_smul, one_mul] using lt_of_le_of_lt (h2.trans h1) hlt
   have hpdr_eq : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, pdr r (F t) ξ = H t ξ := fun t ht ξ => (hF_der t ht ξ).deriv
   have hH_m : HasIterPdr L m H := ih H H_known hH_rd hHk_m hH_eq
   exact ⟨fun t ht ξ => by rw [hpdr_eq t ht ξ]; exact hF_der t ht ξ, hH_m.congr_Icc (fun t ht ξ => (hpdr_eq t ht ξ).symm)⟩

-- ==========================================================================
-- Section 5a: 3D FTC Lemma -> ContDiff ℝ ∞ & SchwartzMap, and Time Derivatives
-- ==========================================================================
lemma pdr_to_hasFDerivAt {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
  (hg_c : ∀ r : Fin 3, Continuous (g r))
  (hder : ∀ (r : Fin 3) (ξ : R3), HasDerivAt (fun θ : ℝ => f (ξ + θ • e3 r)) (g r ξ) 0) (ξ : R3) :
  HasFDerivAt f (∑ r : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) r).smulRight (g r ξ)) ξ := by
 have hftc : ∀ (r : Fin 3) (x : R3) (a : ℝ), f (x + a • e3 r) - f x = ∫ θ in (0 : ℝ)..a, g r (x + θ • e3 r) := fun r x a => by
  have hd : ∀ θ : ℝ, HasDerivAt (fun τ : ℝ => f (x + τ • e3 r)) (g r (x + θ • e3 r)) θ := fun θ => by
   have hsh : (fun τ : ℝ => f (x + τ • e3 r)) = fun τ => f ((x + θ • e3 r) + (τ - θ) • e3 r) := by ext τ; congr 1; rw [sub_smul]; abel
   rw [hsh]
   have hd0 : HasDerivAt (fun τ : ℝ => f ((x + θ • e3 r) + τ • e3 r)) (g r (x + θ • e3 r)) (θ - θ) := by
    rw [sub_self]; exact hder r (x + θ • e3 r)
   have hlin : HasDerivAt (fun τ : ℝ => τ - θ) 1 θ := (hasDerivAt_id' θ).sub_const θ
   simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp (h := fun τ : ℝ => τ - θ) θ hd0 hlin
  have hc : Continuous (fun θ : ℝ => g r (x + θ • e3 r)) := (hg_c r).comp (continuous_const.add (continuous_id.smul continuous_const))
  simpa only [zero_smul, add_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hc.intervalIntegrable 0 a)).symm
 rw [hasFDerivAt_iff_isLittleO_nhds_zero]
 rw [Asymptotics.isLittleO_iff]
 intro c hc
 have hball_r : ∀ r : Fin 3, ∃ δ > (0 : ℝ), ∀ z : R3, ‖z - ξ‖ < δ → ‖g r z - g r ξ‖ ≤ c / 3 := fun r => by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_c r).continuousAt (c / 3) (by positivity)
  exact ⟨δ, hδ_pos, fun z hz => by simpa only [dist_eq_norm] using (hδ (by simpa only [dist_eq_norm] using hz)).le⟩
 choose δr hδr_pos hδr using hball_r
 set δ : ℝ := min (min (δr 0) (δr 1)) (δr 2) / 4
 have hδ_pos : 0 < δ := by dsimp only [δ]; have := hδr_pos 0; have := hδr_pos 1; have := hδr_pos 2; positivity
 filter_upwards [Metric.ball_mem_nhds (0 : R3) hδ_pos] with h hh
 rw [Metric.mem_ball, dist_zero_right] at hh
 let x0 : R3 := ξ
 let x1 : R3 := x0 + h 0 • e3 0
 let x2 : R3 := x1 + h 1 • e3 1
 let x3 : R3 := x2 + h 2 • e3 2
 have hx3 : x3 = ξ + h := by
  ext i; fin_cases i <;> simp [x3, x2, x1, x0, e3]
 have hcoord_le : ∀ r : Fin 3, |h r| ≤ ‖h‖ := fun r => by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h r
 have hstep_bd : ∀ (r : Fin 3) (base : R3), ‖base - ξ‖ ≤ 2 * ‖h‖ →
   ‖(f (base + h r • e3 r) - f base) - ((h r : ℝ) : ℂ) * g r ξ‖ ≤ (c / 3) * ‖h‖ := fun r base hbase => by
  rw [hftc r base (h r)]
  have hc_int : Continuous (fun θ : ℝ => g r (base + θ • e3 r)) := (hg_c r).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hsub_eq : (∫ θ in (0 : ℝ)..(h r), g r (base + θ • e3 r)) - ((h r : ℝ) : ℂ) * g r ξ =
    ∫ θ in (0 : ℝ)..(h r), (g r (base + θ • e3 r) - g r ξ) := by
   rw [intervalIntegral.integral_sub (hc_int.intervalIntegrable 0 (h r)) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  rw [hsub_eq]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h r)
   (f := fun θ => g r (base + θ • e3 r) - g r ξ) (C := c / 3) fun θ hθ => by
    have hθ_le : |θ| ≤ |h r| := by
     have hθ' := Set.uIoc_subset_uIcc hθ
     rcases le_total 0 (h r) with hle | hle
     · rw [Set.uIcc_of_le hle] at hθ'; rw [abs_of_nonneg hθ'.1, abs_of_nonneg hle]; exact hθ'.2
     · rw [Set.uIcc_of_ge hle] at hθ'; rw [abs_of_nonpos hθ'.2, abs_of_nonpos hle]; linarith [hθ'.1]
    have hdist_lt : ‖(base + θ • e3 r) - ξ‖ < δr r := by
     have htri : ‖(base + θ • e3 r) - ξ‖ ≤ ‖base - ξ‖ + ‖θ • e3 r‖ := by
      simpa only [add_sub_right_comm] using norm_add_le (base - ξ) (θ • e3 r)
     rw [norm_smul, Real.norm_eq_abs, norm_e3, mul_one] at htri
     have hδ_le : 4 * δ ≤ δr r := by
      have hm01 := min_le_left (min (δr 0) (δr 1)) (δr 2)
      have hm0 := min_le_left (δr 0) (δr 1)
      have hm1 := min_le_right (δr 0) (δr 1)
      have hm2 := min_le_right (min (δr 0) (δr 1)) (δr 2)
      fin_cases r
      · change 4 * δ ≤ δr 0; dsimp only [δ]; linarith
      · change 4 * δ ≤ δr 1; dsimp only [δ]; linarith
      · change 4 * δ ≤ δr 2; dsimp only [δ]; linarith
     linarith [hcoord_le r]
    exact hδr r (base + θ • e3 r) hdist_lt
  rw [sub_zero] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_left (hcoord_le r) (by positivity))
 have hL_eval : (∑ r : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) r).smulRight (g r ξ)) h =
   ((h 0 : ℝ) : ℂ) * g 0 ξ + ((h 1 : ℝ) : ℂ) * g 1 ξ + ((h 2 : ℝ) : ℂ) * g 2 ξ := by
  simp only [ContinuousLinearMap.sum_apply, Fin.sum_univ_three, ContinuousLinearMap.smulRight_apply, Complex.real_smul]; rfl
 have htele : f (ξ + h) - f ξ - (∑ r : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) r).smulRight (g r ξ)) h =
   ((f x1 - f x0) - ((h 0 : ℝ) : ℂ) * g 0 ξ) +
   ((f x2 - f x1) - ((h 1 : ℝ) : ℂ) * g 1 ξ) +
   ((f x3 - f x2) - ((h 2 : ℝ) : ℂ) * g 2 ξ) := by
  rw [hL_eval, ← hx3]; dsimp only [x0]; ring
 rw [htele]
 have hb0 : ‖x0 - ξ‖ ≤ 2 * ‖h‖ := by dsimp only [x0]; rw [sub_self, norm_zero]; positivity
 have hb1 : ‖x1 - ξ‖ ≤ 2 * ‖h‖ := by
  dsimp only [x1, x0]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_e3, mul_one]; linarith [hcoord_le 0, norm_nonneg h]
 have hb2 : ‖x2 - ξ‖ ≤ 2 * ‖h‖ := by
  have h1 : x2 - ξ = h 0 • e3 0 + h 1 • e3 1 := by dsimp only [x2, x1, x0]; abel
  rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_e3, norm_e3, mul_one, mul_one]; linarith [hcoord_le 0, hcoord_le 1])
 have hs0 := hstep_bd 0 x0 hb0
 have hs1 := hstep_bd 1 x1 hb1
 have hs2 := hstep_bd 2 x2 hb2
 calc ‖_ + _ + _‖ ≤ ‖_‖ + ‖_‖ + ‖_‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  _ ≤ (c / 3) * ‖h‖ + (c / 3) * ‖h‖ + (c / 3) * ‖h‖ := add_le_add (add_le_add hs0 hs1) hs2
  _ = c * ‖h‖ := by ring

lemma hasIterPdr_slice_contDiff_decay {L : ℝ} {t : ℝ} (ht : t ∈ Icc (-L) L) :
  ∀ (n : ℕ) (F : ℝ → R3 → ℂ), HasIterPdr L n F →
    ContDiff ℝ n (F t) ∧ ∀ k : ℕ, ∃ C ≥ 0, ∀ ξ : R3, w k ξ * ‖iteratedFDeriv ℝ n (F t) ξ‖ ≤ C := by
 intro n
 induction n with
 | zero =>
   intro F hF
   have hc : Continuous (F t) := continuousOn_univ.mp ((hF.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl)
   refine ⟨contDiff_zero.mpr hc, fun k => ?_⟩
   obtain ⟨C, hC_nn, hC⟩ := hF.2 k
   exact ⟨C, hC_nn, fun ξ => by simpa only [norm_iteratedFDeriv_zero] using hC t ht ξ⟩
 | succ n ih =>
   intro F hF
   have hfd_at : ∀ ξ : R3, HasFDerivAt (F t) (∑ r : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) r).smulRight (pdr r (F t) ξ)) ξ :=
    pdr_to_hasFDerivAt
     (fun r => continuousOn_univ.mp (((hF.2 r).2.rapidDecay.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, trivial⟩)).congr fun _ _ => rfl))
     (fun r ξ => (hF.2 r).1 t ht ξ)
   have hfd_eq : fderiv ℝ (F t) = fun ξ => ∑ r : Fin 3, (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)) (pdr r (F t) ξ) :=
    funext fun ξ => (hfd_at ξ).fderiv
   have hcd_r : ∀ r : Fin 3, ContDiff ℝ n (fun ξ => (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)) (pdr r (F t) ξ)) := fun r =>
    (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)).contDiff.comp (ih _ (hF.2 r).2).1
   have hcd_fd : ContDiff ℝ n (fderiv ℝ (F t)) := by
    rw [hfd_eq]; exact ContDiff.sum fun r _ => hcd_r r
   have hcd_succ : ContDiff ℝ (n + 1 : ℕ) (F t) := by
    rw [Nat.cast_succ]; exact contDiff_succ_iff_fderiv.mpr ⟨fun ξ => (hfd_at ξ).differentiableAt, fun h => absurd h (by simp), hcd_fd⟩
   refine ⟨hcd_succ, fun k => ?_⟩
   have hbd_r : ∀ r : Fin 3, ∃ C ≥ 0, ∀ ξ : R3, w k ξ * ‖iteratedFDeriv ℝ n (fun z => (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)) (pdr r (F t) z)) ξ‖ ≤ C := fun r => by
    obtain ⟨C, hC_nn, hC⟩ := (ih _ (hF.2 r).2).2 k
    let Lr := ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)
    refine ⟨‖Lr‖ * C, mul_nonneg (norm_nonneg Lr) hC_nn, fun ξ => ?_⟩
    have hcomp := Lr.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ n (pdr r (F t)) ξ)
    have heq : iteratedFDeriv ℝ n (fun z => Lr (pdr r (F t) z)) ξ = Lr.compContinuousMultilinearMap (iteratedFDeriv ℝ n (pdr r (F t)) ξ) :=
     Lr.iteratedFDeriv_comp_left ((ih _ (hF.2 r).2).1.contDiffAt) (by norm_num)
    rw [heq]
    calc w k ξ * ‖Lr.compContinuousMultilinearMap (iteratedFDeriv ℝ n (pdr r (F t)) ξ)‖
      ≤ w k ξ * (‖Lr‖ * ‖iteratedFDeriv ℝ n (pdr r (F t)) ξ‖) := mul_le_mul_of_nonneg_left hcomp (w_nonneg k ξ)
     _ = ‖Lr‖ * (w k ξ * ‖iteratedFDeriv ℝ n (pdr r (F t)) ξ‖) := by ring
     _ ≤ ‖Lr‖ * C := mul_le_mul_of_nonneg_left (hC ξ) (norm_nonneg Lr)
   choose Cr hCr_nn hCr using hbd_r
   refine ⟨∑ r : Fin 3, Cr r, Finset.sum_nonneg fun r _ => hCr_nn r, fun ξ => ?_⟩
   rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
   have hsum_ifd : iteratedFDeriv ℝ n (fun z => ∑ r : Fin 3, (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)) (pdr r (F t) z)) ξ =
     ∑ r : Fin 3, iteratedFDeriv ℝ n (fun z => (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)) (pdr r (F t) z)) ξ := by
    simp_rw [Fin.sum_univ_three]
    have h0 := (hcd_r 0).contDiffAt (x := ξ)
    have h1 := (hcd_r 1).contDiffAt (x := ξ)
    have h2 := (hcd_r 2).contDiffAt (x := ξ)
    rw [fun_iteratedFDeriv_add_apply (h0.add h1) h2, fun_iteratedFDeriv_add_apply h0 h1]
   rw [hsum_ifd]
   calc w k ξ * ‖∑ r : Fin 3, iteratedFDeriv ℝ n (fun z => (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)) (pdr r (F t) z)) ξ‖
     ≤ w k ξ * ∑ r : Fin 3, ‖iteratedFDeriv ℝ n (fun z => (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)) (pdr r (F t) z)) ξ‖ :=
       mul_le_mul_of_nonneg_left (norm_sum_le _ _) (w_nonneg k ξ)
    _ = ∑ r : Fin 3, w k ξ * ‖iteratedFDeriv ℝ n (fun z => (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)) (pdr r (F t) z)) ξ‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ r : Fin 3, Cr r := Finset.sum_le_sum fun r _ => hCr r ξ

lemma hasIterPdr_to_schwartz {L : ℝ} {F : ℝ → R3 → ℂ} (hF : ∀ n : ℕ, HasIterPdr L n F) {t : ℝ} (ht : t ∈ Icc (-L) L) :
  ∃ f : SchwartzMap R3 ℂ, (f : R3 → ℂ) = F t := by
 have hsmooth : ContDiff ℝ ∞ (F t) := contDiff_infty.mpr fun n => (hasIterPdr_slice_contDiff_decay ht n F (hF n)).1
 have hdecay : ∀ k n : ℕ, ∃ C : ℝ, ∀ ξ : R3, ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (F t) ξ‖ ≤ C := fun k n => by
  obtain ⟨C, _, hC⟩ := (hasIterPdr_slice_contDiff_decay ht n F (hF n)).2 k
  refine ⟨C, fun ξ => ?_⟩
  have hle : ‖ξ‖ ^ k ≤ w k ξ := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) k
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (hC ξ)
 exact ⟨⟨F t, hsmooth, hdecay⟩, rfl⟩

-- ==========================================================================
-- Section 5b: Time Derivatives of g & Joint Smoothness of u(t, x) = 𝓕⁻(Mphase t (g t)) x
-- ==========================================================================
def HasTimeDerivs (L : ℝ) : ℕ → (ℝ → R3 → ℂ) → Prop
 | 0, F => RapidDecay L F
 | m + 1, F => HasTimeDerivs L m F ∧ ∃ F' : ℝ → R3 → ℂ, HasTimeDerivs L m F' ∧
    ∀ t ∈ Ioo (-L) L, ∀ ξ : R3, HasDerivAt (fun s : ℝ => F s ξ) (F' t ξ) t

lemma HasTimeDerivs.rapidDecay {L : ℝ} {m : ℕ} {F : ℝ → R3 → ℂ} (h : HasTimeDerivs L m F) : RapidDecay L F := by
 induction m with
 | zero => exact h
 | succ m ih => exact ih h.1

lemma HasTimeDerivs.congr_Icc {L : ℝ} {m : ℕ} {F G : ℝ → R3 → ℂ} (hF : HasTimeDerivs L m F)
  (heq : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, F t ξ = G t ξ) : HasTimeDerivs L m G := by
 induction m generalizing F G with
 | zero =>
   refine ⟨hF.1.congr fun p hp => (heq p.1 hp.1 p.2).symm, fun k => ?_⟩
   obtain ⟨C, hC_nn, hC⟩ := hF.2 k
   exact ⟨C, hC_nn, fun t ht ξ => by rw [← heq t ht ξ]; exact hC t ht ξ⟩
 | succ m ih =>
   obtain ⟨F', hF', hder⟩ := hF.2
   refine ⟨ih hF.1 heq, F', hF', fun t ht ξ => ?_⟩
   refine (hder t ht ξ).congr_of_eventuallyEq ?_
   filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
   exact (heq s ⟨hs.1.le, hs.2.le⟩ ξ).symm

lemma HasTimeDerivs.add {L : ℝ} {m : ℕ} {F G : ℝ → R3 → ℂ} (hF : HasTimeDerivs L m F) (hG : HasTimeDerivs L m G) :
  HasTimeDerivs L m (fun t ξ => F t ξ + G t ξ) := by
 induction m generalizing F G with
 | zero => exact RapidDecay.add hF hG
 | succ m ih =>
   obtain ⟨F', hF', hdF⟩ := hF.2
   obtain ⟨G', hG', hdG⟩ := hG.2
   exact ⟨ih hF.1 hG.1, fun t ξ => F' t ξ + G' t ξ, ih hF' hG', fun t ht ξ => (hdF t ht ξ).add (hdG t ht ξ)⟩

lemma HasTimeDerivs.const_mul {L : ℝ} {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasTimeDerivs L m F) (c : ℂ) :
  HasTimeDerivs L m (fun t ξ => c * F t ξ) := by
 induction m generalizing F with
 | zero => exact RapidDecay.const_mul hF c
 | succ m ih =>
   obtain ⟨F', hF', hdF⟩ := hF.2
   exact ⟨ih hF.1, fun t ξ => c * F' t ξ, ih hF', fun t ht ξ => (hdF t ht ξ).const_mul c⟩

lemma HasTimeDerivs.mul_coord {L : ℝ} {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasTimeDerivs L m F) (j : Fin 3) :
  HasTimeDerivs L m (fun t ξ => (ξ j : ℂ) * F t ξ) := by
 induction m generalizing F with
 | zero => exact RapidDecay.mul_coord hF j
 | succ m ih =>
   obtain ⟨F', hF', hdF⟩ := hF.2
   exact ⟨ih hF.1, fun t ξ => (ξ j : ℂ) * F' t ξ, ih hF', fun t ht ξ => (hdF t ht ξ).const_mul (ξ j : ℂ)⟩

lemma HasTimeDerivs.mul_norm_sq {L : ℝ} {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasTimeDerivs L m F) :
  HasTimeDerivs L m (fun t ξ => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * F t ξ) := by
 have heq : ∀ t ∈ Icc (-L) L, ∀ ξ : R3,
   ((ξ 0 : ℂ) * ((ξ 0 : ℂ) * F t ξ) + (ξ 1 : ℂ) * ((ξ 1 : ℂ) * F t ξ)) + (ξ 2 : ℂ) * ((ξ 2 : ℂ) * F t ξ) =
   ((‖ξ‖ ^ 2 : ℝ) : ℂ) * F t ξ := fun t _ ξ => by
  have hsq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
   rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  rw [hsq]; push_cast; ring
 exact ((((hF.mul_coord 0).mul_coord 0).add ((hF.mul_coord 1).mul_coord 1)).add ((hF.mul_coord 2).mul_coord 2)).congr_Icc heq

lemma HasTimeDerivs.conjFlip {L : ℝ} {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasTimeDerivs L m F) :
  HasTimeDerivs L m (fun t => _root_.NLSCriticalSubcritR4H1H2.conjFlip (F t)) := by
 induction m generalizing F with
 | zero => exact RapidDecay.conjFlip hF
 | succ m ih =>
   obtain ⟨F', hF', hdF⟩ := hF.2
   refine ⟨ih hF.1, fun t => _root_.NLSCriticalSubcritR4H1H2.conjFlip (F' t), ih hF', fun t ht ξ => ?_⟩
   exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hdF t ht (-ξ))

lemma HasTimeDerivs.Mphase_sign {L : ℝ} (σ : ℝ) {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasTimeDerivs L m F) :
  HasTimeDerivs L m (fun t ξ => phase (σ * t) ξ * F t ξ) := by
 induction m generalizing F with
 | zero =>
   have hp : ContinuousOn (fun p : ℝ × R3 => phase (σ * p.1) p.2) (Icc (-L) L ×ˢ univ) :=
    ((continuous_phase.continuousOn (s := univ)).comp ((continuousOn_const.mul continuousOn_fst).prodMk continuousOn_snd) (fun _ _ => trivial)).congr fun _ _ => rfl
   refine ⟨hp.mul hF.1, fun k => ?_⟩
   obtain ⟨C, hC_nn, hC⟩ := hF.2 k
   exact ⟨C, hC_nn, fun t ht ξ => by rw [norm_mul, norm_phase, one_mul]; exact hC t ht ξ⟩
 | succ m ih =>
   obtain ⟨F', hF', hdF⟩ := hF.2
   refine ⟨ih hF.1, fun t ξ => ((-(4 * Real.pi ^ 2 * σ : ℝ) : ℂ) * Complex.I) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * (phase (σ * t) ξ * F t ξ)) + phase (σ * t) ξ * F' t ξ,
    (((ih hF.1).mul_norm_sq).const_mul (((-(4 * Real.pi ^ 2 * σ : ℝ) : ℂ) * Complex.I))).add (ih hF'), fun t ht ξ => ?_⟩
   have hp_der : HasDerivAt (fun s : ℝ => phase (σ * s) ξ) (((-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * phase (σ * t) ξ) t := by
    unfold phase
    have h1 : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * (σ * s))) (-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2)) t := by
     have h2 := ((hasDerivAt_id t).const_mul σ).const_mul (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) |>.neg
     refine h2.congr_deriv ?_; ring
    have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).mul_const Complex.I).cexp
    refine h2.congr_deriv ?_; simp only [Function.comp_apply, Complex.ofRealCLM_apply]; push_cast; ring
   refine (hp_der.mul (hdF t ht ξ)).congr_deriv ?_; push_cast; ring

lemma HasTimeDerivs.conv {L : ℝ} {m : ℕ} {F G : ℝ → R3 → ℂ} (hF : HasTimeDerivs L m F) (hG : HasTimeDerivs L m G) :
  HasTimeDerivs L m (fun t => _root_.NLSCriticalSubcritR4H1H2.conv (F t) (G t)) := by
 induction m generalizing F G with
 | zero => exact RapidDecay.conv hF hG
 | succ m ih =>
   obtain ⟨F', hF', hdF⟩ := hF.2
   obtain ⟨G', hG', hdG⟩ := hG.2
   refine ⟨ih hF.1 hG.1, fun t ξ => _root_.NLSCriticalSubcritR4H1H2.conv (F' t) (G t) ξ + _root_.NLSCriticalSubcritR4H1H2.conv (F t) (G' t) ξ, (ih hF' hG.1).add (ih hF.1 hG'), fun t ht ξ => ?_⟩
   obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
   have hFrd := hF.rapidDecay; have hGrd := hG.rapidDecay
   have hF'rd := hF'.rapidDecay; have hG'rd := hG'.rapidDecay
   obtain ⟨CF0, hCF0_nn, hCF0⟩ := hFrd.2 0
   obtain ⟨CF'0, hCF'0_nn, hCF'0⟩ := hF'rd.2 0
   obtain ⟨CG4, hCG4_nn, hCG4⟩ := hGrd.2 4
   obtain ⟨CG'4, hCG'4_nn, hCG'4⟩ := hG'rd.2 4
   let bound : R3 → ℝ := fun η => (CF'0 * CG4 + CF0 * CG'4) * (w 4 η)⁻¹
   have hbound_int : Integrable bound volume := integrable_w4_inv.const_mul _
   have hmeas_F : ∀ s ∈ Icc (-L) L, AEStronglyMeasurable (fun η : R3 => F s (ξ - η) * G s η) volume := fun s hs => by
    have hc1 : Continuous (fun η : R3 => F s (ξ - η)) := continuousOn_univ.mp ((hFrd.1.comp ((continuousOn_const (c := s)).prodMk ((continuousOn_const (c := ξ)).sub continuousOn_id)) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)
    have hc2 : Continuous (fun η : R3 => G s η) := continuousOn_univ.mp ((hGrd.1.comp ((continuousOn_const (c := s)).prodMk continuousOn_id) (fun _ _ => ⟨hs, trivial⟩)).congr fun _ _ => rfl)
    exact (hc1.mul hc2).aestronglyMeasurable
   have hmeas_d : AEStronglyMeasurable (fun η : R3 => F' t (ξ - η) * G t η + F t (ξ - η) * G' t η) volume := by
    have ht_icc : t ∈ Icc (-L) L := ⟨ht.1.le, ht.2.le⟩
    have hcF : Continuous (fun η : R3 => F t (ξ - η)) := continuousOn_univ.mp ((hFrd.1.comp ((continuousOn_const (c := t)).prodMk ((continuousOn_const (c := ξ)).sub continuousOn_id)) (fun _ _ => ⟨ht_icc, trivial⟩)).congr fun _ _ => rfl)
    have hcF' : Continuous (fun η : R3 => F' t (ξ - η)) := continuousOn_univ.mp ((hF'rd.1.comp ((continuousOn_const (c := t)).prodMk ((continuousOn_const (c := ξ)).sub continuousOn_id)) (fun _ _ => ⟨ht_icc, trivial⟩)).congr fun _ _ => rfl)
    have hcG : Continuous (fun η : R3 => G t η) := continuousOn_univ.mp ((hGrd.1.comp ((continuousOn_const (c := t)).prodMk continuousOn_id) (fun _ _ => ⟨ht_icc, trivial⟩)).congr fun _ _ => rfl)
    have hcG' : Continuous (fun η : R3 => G' t η) := continuousOn_univ.mp ((hG'rd.1.comp ((continuousOn_const (c := t)).prodMk continuousOn_id) (fun _ _ => ⟨ht_icc, trivial⟩)).congr fun _ _ => rfl)
    exact ((hcF'.mul hcG).add (hcF.mul hcG')).aestronglyMeasurable
   have hint_t : Integrable (fun η : R3 => F t (ξ - η) * G t η) volume := by
    have ht_icc : t ∈ Icc (-L) L := ⟨ht.1.le, ht.2.le⟩
    refine ((hGrd.integrable ht_icc).norm.const_mul CF0).mono' (hmeas_F t ht_icc) (Eventually.of_forall fun η => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by simpa only [w, pow_zero, one_mul] using hCF0 t ht_icc _) (norm_nonneg _)
   have hint_1 : Integrable (fun η : R3 => F' t (ξ - η) * G t η) volume := by
    have ht_icc : t ∈ Icc (-L) L := ⟨ht.1.le, ht.2.le⟩
    have hcF' : Continuous (fun η : R3 => F' t (ξ - η)) := continuousOn_univ.mp ((hF'rd.1.comp ((continuousOn_const (c := t)).prodMk ((continuousOn_const (c := ξ)).sub continuousOn_id)) (fun _ _ => ⟨ht_icc, trivial⟩)).congr fun _ _ => rfl)
    have hcG : Continuous (fun η : R3 => G t η) := continuousOn_univ.mp ((hGrd.1.comp ((continuousOn_const (c := t)).prodMk continuousOn_id) (fun _ _ => ⟨ht_icc, trivial⟩)).congr fun _ _ => rfl)
    refine ((hGrd.integrable ht_icc).norm.const_mul CF'0).mono' (hcF'.mul hcG).aestronglyMeasurable (Eventually.of_forall fun η => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by simpa only [w, pow_zero, one_mul] using hCF'0 t ht_icc _) (norm_nonneg _)
   have hint_2 : Integrable (fun η : R3 => F t (ξ - η) * G' t η) volume := by
    have ht_icc : t ∈ Icc (-L) L := ⟨ht.1.le, ht.2.le⟩
    have hcF : Continuous (fun η : R3 => F t (ξ - η)) := continuousOn_univ.mp ((hFrd.1.comp ((continuousOn_const (c := t)).prodMk ((continuousOn_const (c := ξ)).sub continuousOn_id)) (fun _ _ => ⟨ht_icc, trivial⟩)).congr fun _ _ => rfl)
    have hcG' : Continuous (fun η : R3 => G' t η) := continuousOn_univ.mp ((hG'rd.1.comp ((continuousOn_const (c := t)).prodMk continuousOn_id) (fun _ _ => ⟨ht_icc, trivial⟩)).congr fun _ _ => rfl)
    refine ((hG'rd.integrable ht_icc).norm.const_mul CF0).mono' (hcF.mul hcG').aestronglyMeasurable (Eventually.of_forall fun η => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by simpa only [w, pow_zero, one_mul] using hCF0 t ht_icc _) (norm_nonneg _)
   have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s η => F s (ξ - η) * G s η)
    (F' := fun s η => F' s (ξ - η) * G s η + F s (ξ - η) * G' s η)
    (Metric.ball_mem_nhds t hε_pos)
    (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hmeas_F s ⟨hs.1.le, hs.2.le⟩)
    hint_t hmeas_d
    (Eventually.of_forall fun η s hs => by
     have hs_icc : s ∈ Icc (-L) L := ⟨(hball hs).1.le, (hball hs).2.le⟩
     have h1 : ‖F' s (ξ - η)‖ ≤ CF'0 := by simpa only [w, pow_zero, one_mul] using hCF'0 s hs_icc _
     have h2 : ‖F s (ξ - η)‖ ≤ CF0 := by simpa only [w, pow_zero, one_mul] using hCF0 s hs_icc _
     have h3 : ‖G s η‖ ≤ CG4 * (w 4 η)⁻¹ := by have := hCG4 s hs_icc η; rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 η)).mpr (by linarith)
     have h4 : ‖G' s η‖ ≤ CG'4 * (w 4 η)⁻¹ := by have := hCG'4 s hs_icc η; rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 η)).mpr (by linarith)
     calc ‖F' s (ξ - η) * G s η + F s (ξ - η) * G' s η‖
       ≤ ‖F' s (ξ - η)‖ * ‖G s η‖ + ‖F s (ξ - η)‖ * ‖G' s η‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ CF'0 * (CG4 * (w 4 η)⁻¹) + CF0 * (CG'4 * (w 4 η)⁻¹) := add_le_add (mul_le_mul h1 h3 (norm_nonneg _) hCF'0_nn) (mul_le_mul h2 h4 (norm_nonneg _) hCF0_nn)
      _ = bound η := by dsimp only [bound]; ring)
    hbound_int
    (Eventually.of_forall fun η s hs => (hdF s (hball hs) (ξ - η)).mul (hdG s (hball hs) η))).2
   refine hd_int.congr_deriv ?_; exact integral_add hint_1 hint_2

lemma HasTimeDerivs.quinticFreq {L : ℝ} {m : ℕ} {g : ℝ → R3 → ℂ} (hg : HasTimeDerivs L m g) :
  HasTimeDerivs L m (fun t => _root_.NLSCriticalSubcritR4H1H2.quinticFreq t (g t)) := by
 have ha : HasTimeDerivs L m (fun t => _root_.NLSCriticalSubcritR4H1H2.Mphase t (g t)) :=
  (hg.Mphase_sign 1).congr_Icc fun t _ ξ => by dsimp only [_root_.NLSCriticalSubcritR4H1H2.Mphase]; rw [one_mul]
 have hb : HasTimeDerivs L m (fun t => _root_.NLSCriticalSubcritR4H1H2.conjFlip (_root_.NLSCriticalSubcritR4H1H2.Mphase t (g t))) := ha.conjFlip
 have hq : HasTimeDerivs L m (fun t => _root_.NLSCriticalSubcritR4H1H2.quadKernel t (g t)) := hb.conv (ha.conv (hb.conv ha))
 exact ((ha.conv hq).Mphase_sign (-1)).congr_Icc fun t _ ξ => by dsimp only [_root_.NLSCriticalSubcritR4H1H2.quinticFreq, _root_.NLSCriticalSubcritR4H1H2.Mphase]; rw [neg_one_mul]

lemma g_hasTimeDerivs {L : ℝ} (hL : 0 < L) (φ : SchwartzMap R3 ℂ) {g : ℝ → R3 → ℂ}
  (hg_rd : RapidDecay L g)
  (hg_eq : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, g t ξ = 𝓕 (φ : R3 → ℂ) ξ - Complex.I * ∫ s in (0 : ℝ)..t, quinticFreq s (g s) ξ) :
  ∀ m : ℕ, HasTimeDerivs L m g := by
 intro m
 induction m with
 | zero => exact hg_rd
 | succ m ih =>
   refine ⟨ih, fun t ξ => -Complex.I * quinticFreq t (g t) ξ, ih.quinticFreq.const_mul (-Complex.I), fun t ht ξ => ?_⟩
   have hqf_rd : RapidDecay L (fun s => quinticFreq s (g s)) := ih.quinticFreq.rapidDecay
   have hc_s : ContinuousOn (fun s : ℝ => quinticFreq s (g s) ξ) (Icc (-L) L) :=
    (hqf_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl
   have hca : ContinuousAt (fun s : ℝ => quinticFreq s (g s) ξ) t :=
    (hc_s t ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
   have hii : ∀ᶠ r in 𝓝 t, IntervalIntegrable (fun s => quinticFreq s (g s) ξ) volume 0 r := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (hc_s.mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ⟨hr.1.le, hr.2.le⟩)).intervalIntegrable
   have hd_int : HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r, quinticFreq s (g s) ξ) (quinticFreq t (g t) ξ) t :=
    intervalIntegral.integral_hasDerivAt_right (hii.self_of_nhds) ((hc_s.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hca
   have hd_rhs : HasDerivAt (fun r : ℝ => 𝓕 (φ : R3 → ℂ) ξ - Complex.I * ∫ s in (0 : ℝ)..r, quinticFreq s (g s) ξ)
     (-Complex.I * quinticFreq t (g t) ξ) t := by
    have h1 := ((hd_int.const_mul Complex.I).const_sub (𝓕 (φ : R3 → ℂ) ξ))
    refine h1.congr_deriv ?_; ring
   refine hd_rhs.congr_of_eventuallyEq ?_
   filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
   exact hg_eq r ⟨hr.1.le, hr.2.le⟩ ξ

-- ==========================================================================
-- Section 5c: Fourier Inversion Derivatives, Joint Smoothness, PDE, L10, C0H1 & H1 Main
-- ==========================================================================
lemma fourierInv_apply_eq (f : R3 → ℂ) (x : R3) :
  𝓕⁻ f x = ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ x) : ℂ) * f ξ := by
 rw [Real.fourierInv_eq]
 refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
 dsimp only; rw [Circle.smul_def, smul_eq_mul]

lemma continuous_fourierChar_inner : Continuous (fun p : R3 × R3 => (Real.fourierChar (inner ℝ p.1 p.2) : ℂ)) := by
 have heq : (fun p : R3 × R3 => (Real.fourierChar (inner ℝ p.1 p.2) : ℂ)) =
   fun p => Complex.exp (((2 * Real.pi * inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I) := by
  ext p; rw [Real.fourierChar_apply]
 rw [heq]
 exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.inner continuous_snd))).mul continuous_const)

lemma fourierInv_continuousOn {L : ℝ} {F : ℝ → R3 → ℂ} (hF : RapidDecay L F) :
  ContinuousOn (fun p : ℝ × R3 => 𝓕⁻ (F p.1) p.2) (Icc (-L) L ×ˢ univ) := by
 simp_rw [fourierInv_apply_eq]
 obtain ⟨C4, hC4_nn, hC4⟩ := hF.2 4
 refine continuousOn_of_dominated (bound := fun ξ => C4 * (w 4 ξ)⁻¹) (fun p hp => ?_) (fun p hp => ?_) (integrable_w4_inv.const_mul C4) ?_
 · have hc1 : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) :=
    (continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl
   have hc2 : Continuous (F p.1) := continuousOn_univ.mp ((hF.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hp.1, trivial⟩)).congr fun _ _ => rfl)
   exact (hc1.mul hc2).aestronglyMeasurable
 · refine Eventually.of_forall fun ξ => ?_
   rw [norm_mul, Circle.norm_coe, one_mul]
   have h1 := hC4 p.1 hp.1 ξ
   rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)
 · refine Eventually.of_forall fun ξ => ?_
   have hc1 : ContinuousOn (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) (Icc (-L) L ×ˢ univ) :=
    ((continuous_fourierChar_inner.comp ((continuous_const (y := ξ)).prodMk continuous_snd)).congr fun _ => rfl).continuousOn
   have hc2 : ContinuousOn (fun p : ℝ × R3 => F p.1 ξ) (Icc (-L) L ×ˢ univ) :=
    (hF.1.comp (continuousOn_fst.prodMk (continuousOn_const (c := ξ))) (fun p hp => ⟨hp.1, trivial⟩)).congr fun _ _ => rfl
   exact hc1.mul hc2

lemma fourierInv_hasDerivAt_t {L : ℝ} {F F' : ℝ → R3 → ℂ} (hF : RapidDecay L F) (hF' : RapidDecay L F')
  (hder : ∀ t ∈ Ioo (-L) L, ∀ ξ : R3, HasDerivAt (fun s : ℝ => F s ξ) (F' t ξ) t)
  {t : ℝ} (ht : t ∈ Ioo (-L) L) (x : R3) :
  HasDerivAt (fun s : ℝ => 𝓕⁻ (F s) x) (𝓕⁻ (F' t) x) t := by
 simp_rw [fourierInv_apply_eq]
 obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
 obtain ⟨C4, hC4_nn, hC4⟩ := hF'.2 4
 have hfc : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ)) :=
  (continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (F := fun s ξ => (Real.fourierChar (inner ℝ ξ x) : ℂ) * F s ξ)
  (F' := fun s ξ => (Real.fourierChar (inner ℝ ξ x) : ℂ) * F' s ξ)
  (Metric.ball_mem_nhds t hε_pos)
  (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hsc : Continuous (F s) := continuousOn_univ.mp ((hF.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨⟨hs.1.le, hs.2.le⟩, trivial⟩)).congr fun _ _ => rfl)
      exact (hfc.mul hsc).aestronglyMeasurable)
  ((hF.integrable ⟨ht.1.le, ht.2.le⟩).norm.mono'
    (hfc.mul (continuousOn_univ.mp ((hF.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨⟨ht.1.le, ht.2.le⟩, trivial⟩)).congr fun _ _ => rfl))).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by rw [norm_mul, Circle.norm_coe, one_mul]))
  ((hfc.mul (continuousOn_univ.mp ((hF'.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨⟨ht.1.le, ht.2.le⟩, trivial⟩)).congr fun _ _ => rfl))).aestronglyMeasurable)
  (Eventually.of_forall fun ξ s hs => by
   rw [norm_mul, Circle.norm_coe, one_mul]
   have h1 := hC4 s ⟨(hball hs).1.le, (hball hs).2.le⟩ ξ
   rw [mul_comm, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith))
  (integrable_w4_inv.const_mul C4)
  (Eventually.of_forall fun ξ s hs => (hder s (hball hs) ξ).const_mul _)).2

lemma fourierInv_hasDerivAt_x {f : R3 → ℂ} (hf_c : Continuous f) {C5 : ℝ} (hC5_nn : 0 ≤ C5)
  (hf_bd : ∀ ξ : R3, w 5 ξ * ‖f ξ‖ ≤ C5) (j : Fin 3) (x : R3) :
  HasDerivAt (fun θ : ℝ => 𝓕⁻ f (x + θ • e3 j)) (𝓕⁻ (fun ξ => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ) x) 0 := by
 simp_rw [fourierInv_apply_eq]
 have hder_char : ∀ (ξ : R3) (θ : ℝ),
   HasDerivAt (fun τ : ℝ => (Real.fourierChar (inner ℝ ξ (x + τ • e3 j)) : ℂ))
     ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * (Real.fourierChar (inner ℝ ξ (x + θ • e3 j)) : ℂ)) θ := fun ξ θ => by
  have heq : (fun τ : ℝ => (Real.fourierChar (inner ℝ ξ (x + τ • e3 j)) : ℂ)) =
    fun τ => Complex.exp (((2 * Real.pi * inner ℝ ξ x + 2 * Real.pi * ξ j * τ : ℝ) : ℂ) * Complex.I) := by
   ext τ
   have hin : inner ℝ ξ (e3 j) = ξ j := by rw [real_inner_comm]; dsimp only [e3]; rw [EuclideanSpace.inner_single_left]; simp
   rw [Real.fourierChar_apply, inner_add_right, inner_smul_right, hin]; congr 1; push_cast; ring
  rw [heq]
  have h1 : HasDerivAt (fun τ : ℝ => 2 * Real.pi * inner ℝ ξ x + 2 * Real.pi * ξ j * τ) (2 * Real.pi * ξ j) θ := by
   simpa only [id_eq, mul_one] using ((hasDerivAt_id θ).const_mul (2 * Real.pi * ξ j)).const_add _
  have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ h1).mul_const Complex.I).cexp
  refine h2.congr_deriv ?_; simp only [Function.comp_apply, Complex.ofRealCLM_apply]; rw [congrFun heq θ]; ring
 have hf_int : Integrable f volume := integrable_of_wk_bound (by omega : 4 ≤ 5) hf_c.aestronglyMeasurable hf_bd
 have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (F := fun θ ξ => (Real.fourierChar (inner ℝ ξ (x + θ • e3 j)) : ℂ) * f ξ)
  (F' := fun θ ξ => ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * (Real.fourierChar (inner ℝ ξ (x + θ • e3 j)) : ℂ)) * f ξ)
  (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  (Eventually.of_forall fun θ => (((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul hf_c).aestronglyMeasurable)
  (hf_int.norm.mono' (((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul hf_c).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by rw [norm_mul, Circle.norm_coe, one_mul]))
  ((((Complex.continuous_ofReal.comp (continuous_const.mul (EuclideanSpace.proj j).continuous)).mul continuous_const).mul
    ((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl)).mul hf_c).aestronglyMeasurable
  (Eventually.of_forall fun ξ θ _ => by
   rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Circle.norm_coe, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
   have hj : |ξ j| ≤ 1 + ‖ξ‖ := by have := PiLp.norm_apply_le ξ j; rw [Real.norm_eq_abs] at this; linarith
   have h1 : w 4 ξ * (|ξ j| * ‖f ξ‖) ≤ C5 := by
    calc w 4 ξ * (|ξ j| * ‖f ξ‖) ≤ w 4 ξ * ((1 + ‖ξ‖) * ‖f ξ‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (norm_nonneg _)) (w_nonneg 4 ξ)
     _ = w 5 ξ * ‖f ξ‖ := by unfold w; rw [pow_succ]; ring
     _ ≤ C5 := hf_bd ξ
   have h2 : 2 * Real.pi * |ξ j| * ‖f ξ‖ ≤ (2 * Real.pi * C5) * (w 4 ξ)⁻¹ := by
    rw [mul_comm (2 * Real.pi * C5), ← div_eq_inv_mul]
    exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by nlinarith [Real.pi_pos])
   exact h2)
  (integrable_w4_inv.const_mul (2 * Real.pi * C5))
  (Eventually.of_forall fun ξ θ _ => (hder_char ξ θ).mul_const (f ξ))).2
 refine hd_int.congr_deriv ?_
 refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
 simp only [zero_smul, add_zero]; ring

lemma pdr4_to_hasFDerivAt {U : Set (ℝ × R3)} (hU : IsOpen U) {f : ℝ × R3 → ℂ}
  {gt : ℝ × R3 → ℂ} {gx : Fin 3 → ℝ × R3 → ℂ}
  (hgt_c : ContinuousOn gt U) (hgx_c : ∀ r : Fin 3, ContinuousOn (gx r) U)
  (hdt : ∀ p ∈ U, HasDerivAt (fun s : ℝ => f (s, p.2)) (gt p) p.1)
  (hdx : ∀ (r : Fin 3), ∀ p ∈ U, HasDerivAt (fun θ : ℝ => f (p.1, p.2 + θ • e3 r)) (gx r p) 0)
  {p : ℝ × R3} (hp : p ∈ U) :
  HasFDerivAt f
    ((ContinuousLinearMap.fst ℝ ℝ R3).smulRight (gt p) +
     ∑ r : Fin 3, ((EuclideanSpace.proj r).comp (ContinuousLinearMap.snd ℝ ℝ R3)).smulRight (gx r p)) p := by
 obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU p hp
 rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
 intro c hc
 have hball_t : ∃ δ > (0 : ℝ), ∀ q ∈ Metric.ball p δ, ‖gt q - gt p‖ ≤ c / 4 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp ((hgt_c p hp).continuousAt (hU.mem_nhds hp)) (c / 4) (by positivity)
  exact ⟨δ, hδ_pos, fun q hq => by simpa only [dist_eq_norm] using (hδ hq).le⟩
 obtain ⟨δt, hδt_pos, hδt⟩ := hball_t
 have hball_r : ∀ r : Fin 3, ∃ δ > (0 : ℝ), ∀ q ∈ Metric.ball p δ, ‖gx r q - gx r p‖ ≤ c / 4 := fun r => by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp ((hgx_c r p hp).continuousAt (hU.mem_nhds hp)) (c / 4) (by positivity)
  exact ⟨δ, hδ_pos, fun q hq => by simpa only [dist_eq_norm] using (hδ hq).le⟩
 choose δr hδr_pos hδr using hball_r
 set δ : ℝ := min (min r₀ δt) (min (min (δr 0) (δr 1)) (δr 2)) / 5
 have hδ_pos : 0 < δ := by dsimp only [δ]; have := hδr_pos 0; have := hδr_pos 1; have := hδr_pos 2; positivity
 filter_upwards [Metric.ball_mem_nhds (0 : ℝ × R3) hδ_pos] with h hh
 rw [Metric.mem_ball, dist_zero_right] at hh
 have ht_le : |h.1| ≤ ‖h‖ := le_max_left _ _
 have hx_le : ‖h.2‖ ≤ ‖h‖ := le_max_right _ _
 have hcoord_le : ∀ r : Fin 3, |h.2 r| ≤ ‖h‖ := fun r =>
  (show |h.2 r| ≤ ‖h.2‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h.2 r).trans hx_le
 have h5δ_r0 : 5 * δ ≤ r₀ := by dsimp only [δ]; linarith [min_le_left (min r₀ δt) (min (min (δr 0) (δr 1)) (δr 2)), min_le_left r₀ δt]
 have h5δ_dt : 5 * δ ≤ δt := by dsimp only [δ]; linarith [min_le_left (min r₀ δt) (min (min (δr 0) (δr 1)) (δr 2)), min_le_right r₀ δt]
 have h5δ_dr : ∀ r : Fin 3, 5 * δ ≤ δr r := fun r => by
  have h1 := min_le_right (min r₀ δt) (min (min (δr 0) (δr 1)) (δr 2))
  have hm01 := min_le_left (min (δr 0) (δr 1)) (δr 2)
  have hm0 := min_le_left (δr 0) (δr 1)
  have hm1 := min_le_right (δr 0) (δr 1)
  have hm2 := min_le_right (min (δr 0) (δr 1)) (δr 2)
  fin_cases r
  · change 5 * δ ≤ δr 0; dsimp only [δ]; linarith
  · change 5 * δ ≤ δr 1; dsimp only [δ]; linarith
  · change 5 * δ ≤ δr 2; dsimp only [δ]; linarith
 -- Step 0: time segment p -> (p.1 + h.1, p.2)
 let p0 : ℝ × R3 := (p.1 + h.1, p.2)
 let p1 : ℝ × R3 := (p.1 + h.1, p.2 + h.2 0 • e3 0)
 let p2 : ℝ × R3 := (p.1 + h.1, p.2 + h.2 0 • e3 0 + h.2 1 • e3 1)
 let p3 : ℝ × R3 := (p.1 + h.1, p.2 + h.2 0 • e3 0 + h.2 1 • e3 1 + h.2 2 • e3 2)
 have hp3 : p3 = p + h := by
  ext
  · rfl
  · rename_i i; fin_cases i <;> simp [p3, e3]
 have hst_t : ‖(f p0 - f p) - ((h.1 : ℝ) : ℂ) * gt p‖ ≤ (c / 4) * ‖h‖ := by
  have hseg : ∀ s ∈ Set.uIcc p.1 (p.1 + h.1), (s, p.2) ∈ Metric.ball p (min r₀ δt) := fun s hs => by
   have hs_le : |s - p.1| ≤ |h.1| := by
    rcases le_total 0 h.1 with hle | hle
    · rw [Set.uIcc_of_le (by linarith)] at hs; rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg hle]; linarith [hs.2]
    · rw [Set.uIcc_of_ge (by linarith)] at hs; rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos hle]; linarith [hs.1]
   rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
   have : |h.1| < δ := lt_of_le_of_lt ht_le hh
   exact lt_of_le_of_lt hs_le (lt_of_lt_of_le this (le_min (by linarith) (by linarith)))
  have hgt_seg : ContinuousOn (fun s : ℝ => gt (s, p.2)) (Set.uIcc p.1 (p.1 + h.1)) :=
   (hgt_c.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hseg s hs)))).congr fun _ _ => rfl
  have hftc : f p0 - f p = ∫ s in p.1..(p.1 + h.1), gt (s, p.2) :=
   (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (s, p.2)) (fun s hs => hdt (s, p.2) (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hseg s hs)))) hgt_seg.intervalIntegrable).symm
  rw [hftc]
  have hsub : (∫ s in p.1..(p.1 + h.1), gt (s, p.2)) - ((h.1 : ℝ) : ℂ) * gt p = ∫ s in p.1..(p.1 + h.1), (gt (s, p.2) - gt p) := by
   rw [intervalIntegral.integral_sub hgt_seg.intervalIntegrable intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul]
  rw [hsub]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := p.1) (b := p.1 + h.1) (f := fun s => gt (s, p.2) - gt p) (C := c / 4) fun s hs =>
   hδt (s, p.2) (Metric.ball_subset_ball (min_le_right _ _) (hseg s (Set.uIoc_subset_uIcc hs)))
  rw [add_sub_cancel_left] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_left ht_le (by positivity))
 have hst_x : ∀ (r : Fin 3) (base : R3), ‖base - p.2‖ ≤ 2 * ‖h‖ →
   ‖(f (p.1 + h.1, base + h.2 r • e3 r) - f (p.1 + h.1, base)) - ((h.2 r : ℝ) : ℂ) * gx r p‖ ≤ (c / 4) * ‖h‖ := fun r base hbase => by
  have hseg : ∀ θ ∈ Set.uIcc 0 (h.2 r), (p.1 + h.1, base + θ • e3 r) ∈ Metric.ball p (min r₀ (δr r)) := fun θ hθ => by
   have hθ_le : |θ| ≤ |h.2 r| := by
    rcases le_total 0 (h.2 r) with hle | hle
    · rw [Set.uIcc_of_le hle] at hθ; rw [abs_of_nonneg hθ.1, abs_of_nonneg hle]; exact hθ.2
    · rw [Set.uIcc_of_ge hle] at hθ; rw [abs_of_nonpos hθ.2, abs_of_nonpos hle]; linarith [hθ.1]
   rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, dist_eq_norm]
   have htri : ‖(base + θ • e3 r) - p.2‖ ≤ ‖base - p.2‖ + ‖θ • e3 r‖ := by simpa only [add_sub_right_comm] using norm_add_le (base - p.2) (θ • e3 r)
   rw [norm_smul, Real.norm_eq_abs, norm_e3, mul_one] at htri
   have hmr := h5δ_dr r
   exact max_lt (lt_of_le_of_lt ht_le (lt_of_lt_of_le hh (le_min (by linarith) (by linarith))))
    (lt_of_le_of_lt htri (by linarith [hcoord_le r, le_min h5δ_r0 hmr]))
  have hgx_seg : ContinuousOn (fun θ : ℝ => gx r (p.1 + h.1, base + θ • e3 r)) (Set.uIcc 0 (h.2 r)) :=
   ((hgx_c r).comp (continuousOn_const.prodMk (continuousOn_const.add (continuousOn_id.smul continuousOn_const)))
    (fun θ hθ => hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hseg θ hθ)))).congr fun _ _ => rfl
  have hftc : f (p.1 + h.1, base + h.2 r • e3 r) - f (p.1 + h.1, base) = ∫ θ in (0 : ℝ)..(h.2 r), gx r (p.1 + h.1, base + θ • e3 r) := by
   have hd : ∀ θ ∈ Set.uIcc 0 (h.2 r), HasDerivAt (fun τ : ℝ => f (p.1 + h.1, base + τ • e3 r)) (gx r (p.1 + h.1, base + θ • e3 r)) θ := fun θ hθ => by
    have hsh : (fun τ : ℝ => f (p.1 + h.1, base + τ • e3 r)) = fun τ => f (p.1 + h.1, (base + θ • e3 r) + (τ - θ) • e3 r) := by ext τ; congr 2; rw [sub_smul]; abel
    rw [hsh]
    have hd0 : HasDerivAt (fun τ : ℝ => f (p.1 + h.1, (base + θ • e3 r) + τ • e3 r)) (gx r (p.1 + h.1, base + θ • e3 r)) (θ - θ) := by
     rw [sub_self]; exact hdx r (p.1 + h.1, base + θ • e3 r) (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hseg θ hθ)))
    have hlin : HasDerivAt (fun τ : ℝ => τ - θ) 1 θ := (hasDerivAt_id' θ).sub_const θ
    simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp (h := fun τ : ℝ => τ - θ) θ hd0 hlin
   simpa only [zero_smul, add_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hgx_seg.intervalIntegrable).symm
  rw [hftc]
  have hsub : (∫ θ in (0 : ℝ)..(h.2 r), gx r (p.1 + h.1, base + θ • e3 r)) - ((h.2 r : ℝ) : ℂ) * gx r p =
    ∫ θ in (0 : ℝ)..(h.2 r), (gx r (p.1 + h.1, base + θ • e3 r) - gx r p) := by
   rw [intervalIntegral.integral_sub hgx_seg.intervalIntegrable intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  rw [hsub]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h.2 r)
   (f := fun θ => gx r (p.1 + h.1, base + θ • e3 r) - gx r p) (C := c / 4) fun θ hθ =>
    hδr r (p.1 + h.1, base + θ • e3 r) (Metric.ball_subset_ball (min_le_right _ _) (hseg θ (Set.uIoc_subset_uIcc hθ)))
  rw [sub_zero] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_left (hcoord_le r) (by positivity))
 have hL_eval : ((ContinuousLinearMap.fst ℝ ℝ R3).smulRight (gt p) +
   ∑ r : Fin 3, ((EuclideanSpace.proj r).comp (ContinuousLinearMap.snd ℝ ℝ R3)).smulRight (gx r p)) h =
   ((h.1 : ℝ) : ℂ) * gt p + ((h.2 0 : ℝ) : ℂ) * gx 0 p + ((h.2 1 : ℝ) : ℂ) * gx 1 p + ((h.2 2 : ℝ) : ℂ) * gx 2 p := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, Fin.sum_univ_three,
   ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
   ContinuousLinearMap.coe_snd', Complex.real_smul]; change ((h.1 : ℝ) : ℂ) * gt p + (((h.2 0 : ℝ) : ℂ) * gx 0 p + ((h.2 1 : ℝ) : ℂ) * gx 1 p + ((h.2 2 : ℝ) : ℂ) * gx 2 p) = _; ring
 have htele : f (p + h) - f p - ((ContinuousLinearMap.fst ℝ ℝ R3).smulRight (gt p) +
   ∑ r : Fin 3, ((EuclideanSpace.proj r).comp (ContinuousLinearMap.snd ℝ ℝ R3)).smulRight (gx r p)) h =
   ((f p0 - f p) - ((h.1 : ℝ) : ℂ) * gt p) +
   ((f p1 - f p0) - ((h.2 0 : ℝ) : ℂ) * gx 0 p) +
   ((f p2 - f p1) - ((h.2 1 : ℝ) : ℂ) * gx 1 p) +
   ((f p3 - f p2) - ((h.2 2 : ℝ) : ℂ) * gx 2 p) := by
  rw [hL_eval, ← hp3]; ring
 rw [htele]
 have hb0 : ‖p.2 - p.2‖ ≤ 2 * ‖h‖ := by rw [sub_self, norm_zero]; positivity
 have hb1 : ‖(p.2 + h.2 0 • e3 0) - p.2‖ ≤ 2 * ‖h‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_e3, mul_one]; linarith [hcoord_le 0, norm_nonneg h]
 have hb2 : ‖(p.2 + h.2 0 • e3 0 + h.2 1 • e3 1) - p.2‖ ≤ 2 * ‖h‖ := by
  have h1 : (p.2 + h.2 0 • e3 0 + h.2 1 • e3 1) - p.2 = h.2 0 • e3 0 + h.2 1 • e3 1 := by abel
  rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_e3, norm_e3, mul_one, mul_one]; linarith [hcoord_le 0, hcoord_le 1])
 have hs0 := hst_x 0 p.2 hb0
 have hs1 := hst_x 1 (p.2 + h.2 0 • e3 0) hb1
 have hs2 := hst_x 2 (p.2 + h.2 0 • e3 0 + h.2 1 • e3 1) hb2
 calc ‖_ + _ + _ + _‖ ≤ ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  _ ≤ (c / 4) * ‖h‖ + (c / 4) * ‖h‖ + (c / 4) * ‖h‖ + (c / 4) * ‖h‖ := add_le_add (add_le_add (add_le_add hst_t hs0) hs1) hs2
  _ = c * ‖h‖ := by ring

lemma fourierInv_contDiffOn {L : ℝ} (hL : 0 < L) :
  ∀ (n : ℕ) (F : ℝ → R3 → ℂ), (∀ m : ℕ, HasTimeDerivs L m F) →
    ContDiffOn ℝ n (fun p : ℝ × R3 => 𝓕⁻ (F p.1) p.2) (Ioo (-L) L ×ˢ univ) := by
 intro n
 induction n with
 | zero =>
   intro F hF
   exact contDiffOn_zero.mpr ((fourierInv_continuousOn (hF 0)).mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
 | succ n ih =>
   intro F hF
   have hopen : IsOpen (Ioo (-L) L ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
   obtain ⟨F', hF'_all, hder_t⟩ : ∃ F' : ℝ → R3 → ℂ, (∀ m : ℕ, HasTimeDerivs L m F') ∧
     ∀ t ∈ Ioo (-L) L, ∀ ξ : R3, HasDerivAt (fun s : ℝ => F s ξ) (F' t ξ) t := by
    obtain ⟨F', hF'1_raw, hder⟩ := (hF 1).2
    refine ⟨F', fun m => ?_, hder⟩
    obtain ⟨F'', hF''_m, hder''⟩ := (hF (m + 1)).2
    have heq : ∀ t ∈ Ioo (-L) L, ∀ ξ : R3, F'' t ξ = F' t ξ := fun t ht ξ => (hder'' t ht ξ).unique (hder t ht ξ)
    have heq_Icc : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, F'' t ξ = F' t ξ := fun t ht ξ => by
     have hF'1 : RapidDecay L F' := hF'1_raw.rapidDecay
     have hc1 : ContinuousOn (fun s : ℝ => F'' s ξ) (Icc (-L) L) :=
      (hF''_m.rapidDecay.1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl
     have hc2 : ContinuousOn (fun s : ℝ => F' s ξ) (Icc (-L) L) :=
      (hF'1.1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl
     let tn : ℕ → ℝ := fun k => (1 - 1 / ((k : ℝ) + 2)) * t
     have htn_oo : ∀ k : ℕ, tn k ∈ Ioo (-L) L := fun k => by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hlt1 : (1 / ((k : ℝ) + 2) : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp only [tn]; constructor <;> nlinarith [ht.1, ht.2]
     have htn_tend : Tendsto tn atTop (𝓝 t) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
       have hsub := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
       exact hsub.congr fun k => by dsimp only [Function.comp_apply]; push_cast; ring
      simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const t
     have ht1 : Tendsto (fun k => F'' (tn k) ξ) atTop (𝓝 (F'' t ξ)) :=
      (hc1 t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn_tend (Eventually.of_forall fun k => ⟨(htn_oo k).1.le, (htn_oo k).2.le⟩))
     have ht2 : Tendsto (fun k => F' (tn k) ξ) atTop (𝓝 (F' t ξ)) :=
      (hc2 t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn_tend (Eventually.of_forall fun k => ⟨(htn_oo k).1.le, (htn_oo k).2.le⟩))
     exact tendsto_nhds_unique ht1 (ht2.congr fun k => (heq (tn k) (htn_oo k) ξ).symm)
    exact hF''_m.congr_Icc heq_Icc
   let Fx : Fin 3 → ℝ → R3 → ℂ := fun j s ξ => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * F s ξ
   have hFx_all : ∀ (j : Fin 3) (m : ℕ), HasTimeDerivs L m (Fx j) := fun j m => by
    have h1 := ((hF m).mul_coord j).const_mul (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
    exact h1.congr_Icc fun t _ ξ => by dsimp only [Fx]; push_cast; ring
   have hfd_at : ∀ p ∈ Ioo (-L) L ×ˢ (univ : Set R3),
     HasFDerivAt (fun q : ℝ × R3 => 𝓕⁻ (F q.1) q.2)
       ((ContinuousLinearMap.fst ℝ ℝ R3).smulRight (𝓕⁻ (F' p.1) p.2) +
        ∑ r : Fin 3, ((EuclideanSpace.proj r).comp (ContinuousLinearMap.snd ℝ ℝ R3)).smulRight (𝓕⁻ (Fx r p.1) p.2)) p := fun p hp => by
    refine pdr4_to_hasFDerivAt hopen
     ((fourierInv_continuousOn (hF'_all 0)).mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
     (fun r => (fourierInv_continuousOn (hFx_all r 0)).mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
     (fun q hq => fourierInv_hasDerivAt_t (hF 0) (hF'_all 0) hder_t hq.1 q.2)
     (fun r q hq => by
      obtain ⟨C5, hC5_nn, hC5⟩ := (hF 0).2 5
      have hqc : Continuous (F q.1) := continuousOn_univ.mp (((hF 0).1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨⟨hq.1.1.le, hq.1.2.le⟩, trivial⟩)).congr fun _ _ => rfl)
      exact fourierInv_hasDerivAt_x hqc hC5_nn (hC5 q.1 ⟨hq.1.1.le, hq.1.2.le⟩) r q.2) hp
   rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn]
   refine ⟨fun p hp => (hfd_at p hp).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
   have hfd_eq : Set.EqOn (fderivWithin ℝ (fun q : ℝ × R3 => 𝓕⁻ (F q.1) q.2) (Ioo (-L) L ×ˢ univ))
     (fun p => (ContinuousLinearMap.smulRightL ℝ (ℝ × R3) ℂ (ContinuousLinearMap.fst ℝ ℝ R3)) (𝓕⁻ (F' p.1) p.2) +
       ∑ r : Fin 3, (ContinuousLinearMap.smulRightL ℝ (ℝ × R3) ℂ ((EuclideanSpace.proj r).comp (ContinuousLinearMap.snd ℝ ℝ R3))) (𝓕⁻ (Fx r p.1) p.2))
     (Ioo (-L) L ×ˢ univ) := fun p hp => (hfd_at p hp).hasFDerivWithinAt.fderivWithin (hopen.uniqueDiffWithinAt hp)
   refine ContDiffOn.congr ?_ hfd_eq
   refine ((ContinuousLinearMap.smulRightL ℝ (ℝ × R3) ℂ (ContinuousLinearMap.fst ℝ ℝ R3)).contDiff.comp_contDiffOn (ih F' hF'_all)).add ?_
   exact ContDiffOn.sum fun r _ => (ContinuousLinearMap.smulRightL ℝ (ℝ × R3) ℂ ((EuclideanSpace.proj r).comp (ContinuousLinearMap.snd ℝ ℝ R3))).contDiff.comp_contDiffOn (ih (Fx r) (hFx_all r))

lemma fourierInv_laplacian {f : R3 → ℂ} (hf_c : Continuous f) {C6 : ℝ} (hC6_nn : 0 ≤ C6)
  (hf_bd : ∀ ξ : R3, w 6 ξ * ‖f ξ‖ ≤ C6) (x : R3) :
  Δ (𝓕⁻ f) x = 𝓕⁻ (fun ξ : R3 => -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * f ξ) x := by
 have hF5 : ∀ ξ : R3, w 5 ξ * ‖f ξ‖ ≤ C6 := fun ξ => (mul_le_mul_of_nonneg_right (w_mono (by omega : 5 ≤ 6) ξ) (norm_nonneg _)).trans (hf_bd ξ)

 -- Direct formula for Δ via EuclideanSpace.laplacian_eq_sum_second_deriv / fderiv!
 have hderiv1 : ∀ (j : Fin 3) (y : R3), HasDerivAt (fun θ : ℝ => 𝓕⁻ f (y + θ • e3 j)) (𝓕⁻ (fun ξ => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ) y) 0 :=
  fun j y => fourierInv_hasDerivAt_x hf_c hC6_nn hF5 j y
 have hfj_c : ∀ j : Fin 3, Continuous (fun ξ : R3 => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ) := fun j =>
  ((Complex.continuous_ofReal.comp (continuous_const.mul (EuclideanSpace.proj j).continuous)).mul continuous_const).mul hf_c
 have hfj_bd5 : ∀ (j : Fin 3) (ξ : R3), w 5 ξ * ‖(((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ‖ ≤ 2 * Real.pi * C6 := fun j ξ => by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have hj : |ξ j| ≤ 1 + ‖ξ‖ := by have := PiLp.norm_apply_le ξ j; rw [Real.norm_eq_abs] at this; linarith
  calc w 5 ξ * (2 * Real.pi * |ξ j| * ‖f ξ‖)
   _ = 2 * Real.pi * (w 5 ξ * (|ξ j| * ‖f ξ‖)) := by ring
   _ ≤ 2 * Real.pi * (w 5 ξ * ((1 + ‖ξ‖) * ‖f ξ‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (norm_nonneg _)) (w_nonneg 5 ξ)) (by positivity)
   _ = 2 * Real.pi * (w 6 ξ * ‖f ξ‖) := by unfold w; rw [pow_succ]; ring
   _ ≤ 2 * Real.pi * C6 := mul_le_mul_of_nonneg_left (hf_bd ξ) (by positivity)
 have hF1_c : ∀ j : Fin 3, Continuous (𝓕⁻ (fun ξ : R3 => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ)) := fun j => by
  have heq : 𝓕⁻ (fun ξ : R3 => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ) =
    fun y => ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ y) : ℂ) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ) := funext fun y => fourierInv_apply_eq _ y
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ => (2 * Real.pi * C6) * (w 4 ξ)⁻¹)
   (fun y => (((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul (hfj_c j)).aestronglyMeasurable)
   (fun y => Eventually.of_forall fun ξ => by
    rw [norm_mul, Circle.norm_coe, one_mul]
    have h1 := (mul_le_mul_of_nonneg_right (w_mono (by omega : 4 ≤ 5) ξ) (norm_nonneg _)).trans (hfj_bd5 j ξ)
    rw [mul_comm (2 * Real.pi * C6), ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith))
   (integrable_w4_inv.const_mul _)
   (Eventually.of_forall fun ξ => ((continuous_fourierChar_inner.comp ((continuous_const (y := ξ)).prodMk continuous_id)).congr fun _ => rfl).mul continuous_const)
 have hfd1 : ∀ y : R3, fderiv ℝ (𝓕⁻ f) y = ∑ j : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (𝓕⁻ (fun ξ => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ) y) :=
  fun y => (pdr_to_hasFDerivAt hF1_c hderiv1 y).fderiv
 have hderiv2 : ∀ (j r : Fin 3) (y : R3),
   HasDerivAt (fun θ : ℝ => 𝓕⁻ (fun ξ => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ) (y + θ • e3 r))
     (𝓕⁻ (fun ξ => (((2 * Real.pi * ξ r : ℝ) : ℂ) * Complex.I) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ)) y) 0 :=
  fun j r y => fourierInv_hasDerivAt_x (hfj_c j) (by positivity) (hfj_bd5 j) r y
 have hfjr_c : ∀ j r : Fin 3, Continuous (fun ξ : R3 => (((2 * Real.pi * ξ r : ℝ) : ℂ) * Complex.I) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ)) := fun j r =>
  ((Complex.continuous_ofReal.comp (continuous_const.mul (EuclideanSpace.proj r).continuous)).mul continuous_const).mul (hfj_c j)
 have hfjr_bd4 : ∀ (j r : Fin 3) (ξ : R3), w 4 ξ * ‖(((2 * Real.pi * ξ r : ℝ) : ℂ) * Complex.I) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ)‖ ≤ (2 * Real.pi) ^ 2 * C6 := fun j r ξ => by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have hr : |ξ r| ≤ 1 + ‖ξ‖ := by have := PiLp.norm_apply_le ξ r; rw [Real.norm_eq_abs] at this; linarith
  set fjξ : ℂ := (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ
  calc w 4 ξ * (2 * Real.pi * |ξ r| * ‖fjξ‖)
   _ = 2 * Real.pi * (w 4 ξ * (|ξ r| * ‖fjξ‖)) := by ring
   _ ≤ 2 * Real.pi * (w 4 ξ * ((1 + ‖ξ‖) * ‖fjξ‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (w_nonneg 4 ξ)) (by positivity)
   _ = 2 * Real.pi * (w 5 ξ * ‖fjξ‖) := by unfold w; rw [pow_succ]; ring
   _ ≤ 2 * Real.pi * (2 * Real.pi * C6) := mul_le_mul_of_nonneg_left (hfj_bd5 j ξ) (by positivity)
   _ = (2 * Real.pi) ^ 2 * C6 := by ring
 have hF2_c : ∀ j r : Fin 3, Continuous (𝓕⁻ (fun ξ => (((2 * Real.pi * ξ r : ℝ) : ℂ) * Complex.I) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ))) := fun j r => by
  have heq : 𝓕⁻ (fun ξ => (((2 * Real.pi * ξ r : ℝ) : ℂ) * Complex.I) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ)) =
    fun y => ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ y) : ℂ) * ((((2 * Real.pi * ξ r : ℝ) : ℂ) * Complex.I) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ)) := funext fun y => fourierInv_apply_eq _ y
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ => ((2 * Real.pi) ^ 2 * C6) * (w 4 ξ)⁻¹)
   (fun y => (((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul (hfjr_c j r)).aestronglyMeasurable)
   (fun y => Eventually.of_forall fun ξ => by
    rw [norm_mul, Circle.norm_coe, one_mul]
    have h1 := hfjr_bd4 j r ξ
    rw [mul_comm ((2 * Real.pi) ^ 2 * C6), ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith))
   (integrable_w4_inv.const_mul _)
   (Eventually.of_forall fun ξ => ((continuous_fourierChar_inner.comp ((continuous_const (y := ξ)).prodMk continuous_id)).congr fun _ => rfl).mul continuous_const)
 have hfd2 : ∀ j : Fin 3, fderiv ℝ (𝓕⁻ (fun ξ => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ)) x =
   ∑ r : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) r).smulRight (𝓕⁻ (fun ξ => (((2 * Real.pi * ξ r : ℝ) : ℂ) * Complex.I) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ)) x) :=
  fun j => (pdr_to_hasFDerivAt (hF2_c j) (hderiv2 j) x).fderiv
 -- Compute Δ (𝓕⁻ f) x = ∑ j, fderiv (fun y => fderiv (𝓕⁻ f) y (e3 j)) x (e3 j)!
 have hlap_sum : Δ (𝓕⁻ f) x = ∑ j : Fin 3, 𝓕⁻ (fun ξ => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ)) x := by
  have hlap_def : Δ (𝓕⁻ f) x = ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ (𝓕⁻ f) y (e3 j)) x (e3 j) := by
   have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (𝓕⁻ f) (EuclideanSpace.basisFun (Fin 3) ℝ)) x
   rw [hlap]
   refine Finset.sum_congr rfl fun j _ => ?_
   rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
   have hcd1 : DifferentiableAt ℝ (fderiv ℝ (𝓕⁻ f)) x := by
    rw [funext hfd1]
    have hr : ∀ r : Fin 3, DifferentiableAt ℝ (fun y => (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)) (𝓕⁻ (fun ξ => (((2 * Real.pi * ξ r : ℝ) : ℂ) * Complex.I) * f ξ) y)) x := fun r =>
     (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj r)).differentiableAt.comp x
      (pdr_to_hasFDerivAt (hF2_c r) (hderiv2 r) x).differentiableAt
    simp_rw [Fin.sum_univ_three]
    exact ((hr 0).add (hr 1)).add (hr 2)
   have h1 := ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x hcd1.hasFDerivAt).fderiv
   change (fderiv ℝ (fderiv ℝ (𝓕⁻ f)) x (e3 j)) (e3 j) = _
   rw [show (fun y => fderiv ℝ (𝓕⁻ f) y (e3 j)) = (ContinuousLinearMap.apply ℝ ℂ (e3 j)) ∘ fderiv ℝ (𝓕⁻ f) from rfl, h1]
   rfl
  rw [hlap_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  have heval : (fun y : R3 => fderiv ℝ (𝓕⁻ f) y (e3 j)) = 𝓕⁻ (fun ξ => (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ) := funext fun y => by
   rw [hfd1 y, ContinuousLinearMap.sum_apply, Finset.sum_eq_single j]
   · simp [e3]
   · intro r _ hrj; simp [e3, EuclideanSpace.single_apply, hrj]
   · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [heval, hfd2 j, ContinuousLinearMap.sum_apply, Finset.sum_eq_single j]
  · simp [e3]
  · intro r _ hrj; simp [e3, EuclideanSpace.single_apply, hrj]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem
 rw [hlap_sum]; simp_rw [fourierInv_apply_eq]
 have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * f ξ))) volume := fun j =>
  (integrable_of_wk_bound le_rfl (hfjr_c j j).aestronglyMeasurable (hfjr_bd4 j j)).norm.mono'
   (((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul (hfjr_c j j)).aestronglyMeasurable
   (Eventually.of_forall fun ξ => by rw [norm_mul, Circle.norm_coe, one_mul])
 rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]
 refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
 have hsq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
 dsimp only; rw [Fin.sum_univ_three, hsq]; push_cast
 have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
 linear_combination ((Real.fourierChar (inner ℝ ξ x) : ℂ) * f ξ * (4 * (Real.pi : ℂ) ^ 2 * ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2))) * hi2



-- ==========================================================================
-- Section 6: Exact Schrodinger Chirp-Fourier Kernel, Tail Solution & Wave Operator
-- ==========================================================================
lemma HasTimeDerivs.mul_t {L : ℝ} (hL : 0 < L) {m : ℕ} {F : ℝ → R3 → ℂ} (hF : HasTimeDerivs L m F) :
  HasTimeDerivs L m (fun t ξ => (t : ℂ) * F t ξ) := by
 induction m generalizing F with
 | zero => exact RapidDecay.mul_t hL hF
 | succ m ih =>
   obtain ⟨F', hF', hdF⟩ := hF.2
   refine ⟨ih hF.1, fun t ξ => F t ξ + (t : ℂ) * F' t ξ, hF.1.add (ih hF'), fun t ht ξ => ?_⟩
   have ht_der : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
   exact (ht_der.mul (hdF t ht ξ)).congr_deriv (by ring)

lemma HasTimeDerivs.pcQuintic {L : ℝ} (hL : 0 < L) {m : ℕ} {g : ℝ → R3 → ℂ} (hg : HasTimeDerivs L m g) :
  HasTimeDerivs L m (fun t => pcQuintic t (g t)) := by
 have h1 := (((((hg.quinticFreq.mul_t hL).mul_t hL).mul_t hL).mul_t hL).const_mul ((256 * Real.pi ^ 4 : ℝ) : ℂ))
 exact h1.congr_Icc fun t _ ξ => by unfold _root_.NLSCriticalSubcritR4H1H2.pcQuintic; push_cast; ring

lemma pc_g_hasTimeDerivs {L : ℝ} (hL : 0 < L) (φ : SchwartzMap R3 ℂ) {g : ℝ → R3 → ℂ}
  (hg_rd : RapidDecay L g)
  (hg_eq : ∀ t ∈ Icc (-L) L, ∀ ξ : R3, g t ξ = (φ : R3 → ℂ) ξ - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (g s) ξ) :
  ∀ m : ℕ, HasTimeDerivs L m g := by
 intro m
 induction m with
 | zero => exact hg_rd
 | succ m ih =>
   refine ⟨ih, fun s ξ => -Complex.I * pcQuintic s (g s) ξ, (ih.pcQuintic hL).const_mul (-Complex.I), fun t ht ξ => ?_⟩
   have hqf_rd : RapidDecay L (fun s => pcQuintic s (g s)) := (ih.pcQuintic hL).rapidDecay
   have hc_s : ContinuousOn (fun s : ℝ => pcQuintic s (g s) ξ) (Icc (-L) L) :=
    (hqf_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := ξ))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl
   have hca : ContinuousAt (fun s : ℝ => pcQuintic s (g s) ξ) t := (hc_s t ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
   have hii : IntervalIntegrable (fun s => pcQuintic s (g s) ξ) volume 0 t :=
    (hc_s.mono (Set.uIcc_subset_Icc ⟨by linarith, hL.le⟩ ⟨ht.1.le, ht.2.le⟩)).intervalIntegrable
   have hd_int := intervalIntegral.integral_hasDerivAt_right hii
    ((hc_s.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hca
   have hd_rhs : HasDerivAt (fun r : ℝ => (φ : R3 → ℂ) ξ - Complex.I * ∫ s in (0 : ℝ)..r, pcQuintic s (g s) ξ) (-Complex.I * pcQuintic t (g t) ξ) t := by
    refine ((hd_int.const_mul Complex.I).const_sub ((φ : R3 → ℂ) ξ)).congr_deriv ?_; ring
   exact hd_rhs.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hg_eq r ⟨hr.1.le, hr.2.le⟩ ξ)

lemma continuous_fourierChar_neg_inner : Continuous (fun p : R3 × R3 => (Real.fourierChar (-inner ℝ p.1 p.2) : ℂ)) := by
 have heq : (fun p : R3 × R3 => (Real.fourierChar (-inner ℝ p.1 p.2) : ℂ)) =
   fun p => Complex.exp (((2 * Real.pi * (-inner ℝ p.1 p.2) : ℝ) : ℂ) * Complex.I) := by
  ext p; rw [Real.fourierChar_apply]
 rw [heq]
 exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.inner continuous_snd).neg)).mul continuous_const)

lemma phase_eq_Ufree_exp (t : ℝ) (ξ : R3) :
  phase t ξ = Complex.exp (((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
 unfold phase; congr 3; ring

noncomputable def c0_schrod : ℂ := (-Complex.I) ^ ((3 / 2 : ℝ) : ℂ)

lemma norm_c0_schrod : ‖c0_schrod‖ = 1 := by
 dsimp only [c0_schrod]; rw [Complex.norm_cpow_real, norm_neg, Complex.norm_I, Real.one_rpow]

noncomputable def Ufree (t : ℝ) (g : R3 → ℂ) (x : R3) : ℂ :=
 𝓕⁻ (fun ξ => Complex.exp (((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * 𝓕 g ξ) x

lemma finrank_R3_h2 : Module.finrank ℝ R3 = 3 := by simp [R3, EuclideanSpace]

lemma integrable_exp_neg_sq_R3 {ε : ℝ} (hε : 0 < ε) :
  Integrable (fun ξ : R3 => Real.exp (-ε * ‖ξ‖ ^ 2)) volume := by
 have hc : Continuous (fun ξ : R3 => Real.exp (-ε * ‖ξ‖ ^ 2)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
 set C : ℝ := 16 * (1 + 2 / ε ^ 2)
 refine (integrable_w4_inv.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
 rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
 have hexp_ge : 1 + (ε * ‖ξ‖ ^ 2) ^ 2 / 2 ≤ Real.exp (ε * ‖ξ‖ ^ 2) := by
  have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ ε * ‖ξ‖ ^ 2 by positivity) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h1
  linarith [show 0 ≤ ε * ‖ξ‖ ^ 2 by positivity]
 have hw4 : w 4 ξ ≤ 16 * (1 + ‖ξ‖ ^ 4) := by
  have h1 : (1 + ‖ξ‖) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖ξ‖)]
  have h2 : (1 + ‖ξ‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 4) := by nlinarith [sq_nonneg (1 - ‖ξ‖ ^ 2)]
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : (1 + ‖ξ‖) ^ 4 = ((1 + ‖ξ‖) ^ 2) ^ 2 := by ring
  have h5 : (2 * (1 + ‖ξ‖ ^ 2)) ^ 2 = 4 * (1 + ‖ξ‖ ^ 2) ^ 2 := by ring
  have hnn : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 4 := by positivity
  unfold w; linarith
 have hbound : w 4 ξ ≤ C * Real.exp (ε * ‖ξ‖ ^ 2) := by
  have h1 : 1 + ‖ξ‖ ^ 4 ≤ (1 + 2 / ε ^ 2) * (1 + (ε * ‖ξ‖ ^ 2) ^ 2 / 2) := by
   have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
   have hterm : (2 / ε ^ 2) * ((ε * ‖ξ‖ ^ 2) ^ 2 / 2) = ‖ξ‖ ^ 4 := by field_simp [he2.ne']
   nlinarith [show 0 ≤ (ε * ‖ξ‖ ^ 2) ^ 2 / 2 by positivity, show 0 ≤ 2 / ε ^ 2 by positivity]
  have h2 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 1 + 2 / ε ^ 2)
  dsimp only [C]; linarith
 have hprod : w 4 ξ * Real.exp (-ε * ‖ξ‖ ^ 2) ≤ C := by
  calc w 4 ξ * Real.exp (-ε * ‖ξ‖ ^ 2) ≤ (C * Real.exp (ε * ‖ξ‖ ^ 2)) * Real.exp (-ε * ‖ξ‖ ^ 2) :=
     mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
   _ = C * (Real.exp (ε * ‖ξ‖ ^ 2) * Real.exp (-ε * ‖ξ‖ ^ 2)) := by ring
   _ = C := by rw [← Real.exp_add, show ε * ‖ξ‖ ^ 2 + -ε * ‖ξ‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]
 rw [mul_comm C, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)

set_option maxHeartbeats 800000 in
lemma schrod_eq_chirp_fourier (f : SchwartzMap R3 ℂ) {s : ℝ} (hs : 0 < s) (x : R3) :
  Ufree s (f : R3 → ℂ) x =
    c0_schrod * (((4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      phase (-(1 / (16 * Real.pi ^ 2 * s))) x *
      𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * s))) (f : R3 → ℂ)) ((1 / (4 * Real.pi * s)) • x) := by
 let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
 have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp only [ε]; positivity
 have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
 let b : ℕ → ℂ := fun n => ((ε n : ℝ) : ℂ) + ((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I
 have hb_re : ∀ n : ℕ, 0 < (b n).re := fun n => by
  dsimp only [b]; rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linarith [hε_pos n]
 have hb_ne : ∀ n : ℕ, b n ≠ 0 := fun n h0 => by have := hb_re n; rw [h0] at this; simp at this
 have hb_tend : Tendsto b atTop (𝓝 (((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I)) := by
  have h1 : Tendsto (fun n => ((ε n : ℝ) : ℂ)) atTop (𝓝 0) := (Complex.continuous_ofReal.tendsto 0).comp hε_tend
  simpa only [zero_add] using h1.add (tendsto_const_nhds (x := ((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I))
 have hexp_re : ∀ (n : ℕ) (ξ : R3),
   (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)).re = -ε n * ‖ξ‖ ^ 2 := fun n ξ => by
  have h1 : -b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ) =
    ((-ε n * ‖ξ‖ ^ 2 : ℝ) : ℂ) + (((2 * Real.pi * inner ℝ x ξ - 4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) := by
   dsimp only [b]; push_cast; ring
  rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
 -- Step 1: Fubini identity for each n
 have hfub : ∀ n : ℕ,
   ∫ ξ : R3, Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * 𝓕 (f : R3 → ℂ) ξ =
   ((Real.pi : ℂ) / b n) ^ ((3 : ℂ) / 2) * ∫ y : R3, Complex.exp (-((Real.pi : ℂ) ^ 2) * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / b n) * (f : R3 → ℂ) y := fun n => by
  have hnorm_g : ∀ ξ : R3, ‖Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))‖ = Real.exp (-ε n * ‖ξ‖ ^ 2) := fun ξ => by
   rw [Complex.norm_exp, hexp_re n ξ]
  have hprod_int : Integrable (fun p : R3 × R3 => Complex.exp (-b n * ((‖p.1‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x p.1 : ℝ) : ℂ)) * ((Real.fourierChar (-inner ℝ p.2 p.1) : ℂ) * (f : R3 → ℂ) p.2)) (volume.prod volume) := by
   have hc : Continuous (fun p : R3 × R3 => Complex.exp (-b n * ((‖p.1‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x p.1 : ℝ) : ℂ)) * ((Real.fourierChar (-inner ℝ p.2 p.1) : ℂ) * (f : R3 → ℂ) p.2)) := by
    have hc1 : Continuous (fun ξ : R3 => Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) :=
     Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))).add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
    have hc2 : Continuous (fun p : R3 × R3 => (Real.fourierChar (-inner ℝ p.2 p.1) : ℂ)) :=
     continuous_fourierChar_neg_inner.comp (continuous_snd.prodMk continuous_fst)
    exact (hc1.comp continuous_fst).mul (hc2.mul (f.continuous.comp continuous_snd))
   refine ((integrable_exp_neg_sq_R3 (hε_pos n)).mul_prod f.integrable.norm).mono' hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
   rw [norm_mul, norm_mul, hnorm_g p.1, Circle.norm_coe, one_mul]
  have hlhs : ∫ ξ : R3, Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * 𝓕 (f : R3 → ℂ) ξ =
    ∫ ξ : R3, ∫ y : R3, Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * ((Real.fourierChar (-inner ℝ y ξ) : ℂ) * (f : R3 → ℂ) y) := by
   refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
   dsimp only; rw [fourier_apply_eq, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hinner : ∫ ξ : R3, Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * ((Real.fourierChar (-inner ℝ y ξ) : ℂ) * (f : R3 → ℂ) y) =
    (∫ ξ : R3, (Real.fourierChar (-inner ℝ ξ y) : ℂ) * Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) * (f : R3 → ℂ) y := by
   rw [← integral_mul_const]
   refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
   dsimp only; rw [real_inner_comm ξ y]; ring
  rw [hinner]
  have hgauss := fourier_gaussian_innerProductSpace' (V := R3) (b := b n) (hb_re n) x y
  rw [finrank_R3_h2, fourier_apply_eq] at hgauss
  have hgauss' : ∫ ξ : R3, (Real.fourierChar (-inner ℝ ξ y) : ℂ) * Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) =
    ((Real.pi : ℂ) / b n) ^ ((3 : ℂ) / 2) * Complex.exp (-((Real.pi : ℂ) ^ 2) * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / b n) := by
   convert hgauss using 2 with ξ
   · push_cast; rfl
   · push_cast; rfl
   · push_cast; rfl
  rw [hgauss', mul_assoc]
 -- Step 2: LHS converges to Ufree s f x
 have hFf_int : Integrable (fun ξ : R3 => ‖𝓕 (f : R3 → ℂ) ξ‖) volume := by
  have heq : (fun ξ : R3 => ‖𝓕 (f : R3 → ℂ) ξ‖) = fun ξ => ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖ := funext fun ξ => by rw [SchwartzMap.fourier_coe]
  rw [heq]; exact (𝓕 f).integrable.norm
 have hFf_c : Continuous (𝓕 (f : R3 → ℂ)) := by
  have heq : 𝓕 (f : R3 → ℂ) = (𝓕 f : SchwartzMap R3 ℂ) := funext fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  rw [heq]; exact (𝓕 f).continuous
 have htend_lhs : Tendsto (fun n => ∫ ξ : R3, Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * 𝓕 (f : R3 → ℂ) ξ) atTop (𝓝 (Ufree s (f : R3 → ℂ) x)) := by
  unfold Ufree; rw [fourierInv_apply_eq]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖𝓕 (f : R3 → ℂ) ξ‖) (fun n => ?_) hFf_int (fun n => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
  · exact ((Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))).add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))).mul hFf_c).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp, hexp_re n ξ]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by have := hε_pos n; nlinarith [sq_nonneg ‖ξ‖]))
  · have hlim_exp : Tendsto (fun n => Complex.exp (-b n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) atTop
      (𝓝 (Complex.exp (-(((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)))) :=
     (Complex.continuous_exp.tendsto _).comp (((hb_tend.neg.mul tendsto_const_nhds).add tendsto_const_nhds))
    have heq_lim : Complex.exp (-(((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * 𝓕 (f : R3 → ℂ) ξ =
      (Real.fourierChar (inner ℝ ξ x) : ℂ) * (Complex.exp (((-(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * 𝓕 (f : R3 → ℂ) ξ) := by
     rw [Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add, real_inner_comm ξ x]; congr 2; push_cast; ring
    rw [← heq_lim]; exact hlim_exp.mul_const _
 -- Step 3: RHS converges to chirp-Fourier formula
 have hlim_b_ne : (((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
 have hdiv_eq : (Real.pi : ℂ) / (((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I) = (((4 * Real.pi * s)⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
  rw [div_eq_iff hlim_b_ne]; push_cast
  have h4 : (4 * (Real.pi : ℂ) * (s : ℂ))⁻¹ * (4 * (Real.pi : ℂ) ^ 2 * (s : ℂ)) = (Real.pi : ℂ) := by
   field_simp [(Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'), (Complex.ofReal_ne_zero.mpr hs.ne')]
  have h5 : ((4 * (Real.pi : ℂ) * (s : ℂ))⁻¹ * -Complex.I) * (4 * (Real.pi : ℂ) ^ 2 * (s : ℂ) * Complex.I) =
    ((4 * (Real.pi : ℂ) * (s : ℂ))⁻¹ * (4 * (Real.pi : ℂ) ^ 2 * (s : ℂ))) * (-(Complex.I ^ 2)) := by ring
  rw [h5, Complex.I_sq, neg_neg, mul_one, h4]
 have hslit : ((Real.pi : ℂ) / (((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I)) ∈ Complex.slitPlane := by
  right; rw [hdiv_eq]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  have hpos : (0 : ℝ) < (4 * Real.pi * s)⁻¹ := by positivity
  linarith
 have hc_tend : Tendsto (fun n => ((Real.pi : ℂ) / b n) ^ ((3 : ℂ) / 2)) atTop
   (𝓝 (c0_schrod * (((4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ))) := by
  have h1 : Tendsto (fun n => (Real.pi : ℂ) / b n) atTop (𝓝 ((Real.pi : ℂ) / (((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I))) :=
   tendsto_const_nhds.div hb_tend hlim_b_ne
  have h2 : Tendsto (fun n => ((Real.pi : ℂ) / b n) ^ ((3 : ℂ) / 2)) atTop
    (𝓝 (((Real.pi : ℂ) / (((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I)) ^ ((3 : ℂ) / 2))) :=
   (continuousAt_cpow_const (b := (3 : ℂ) / 2) hslit).tendsto.comp h1
  have hval : ((Real.pi : ℂ) / (((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I)) ^ ((3 : ℂ) / 2) =
    c0_schrod * (((4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
   have ha_pos : (0 : ℝ) < (4 * Real.pi * s)⁻¹ := by positivity
   have ha_ne : (((4 * Real.pi * s)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
   have hni_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
   rw [hdiv_eq, show ((3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hni_ne),
    Complex.log_ofReal_mul ha_pos hni_ne, add_mul, Complex.exp_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos ha_pos,
    ← Complex.cpow_def_of_ne_zero hni_ne, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
   dsimp only [c0_schrod]; ring
  rw [← hval]; exact h2
 have hint_tend : Tendsto (fun n => ∫ y : R3, Complex.exp (-((Real.pi : ℂ) ^ 2) * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / b n) * (f : R3 → ℂ) y) atTop
   (𝓝 (phase (-(1 / (16 * Real.pi ^ 2 * s))) x * 𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * s))) (f : R3 → ℂ)) ((1 / (4 * Real.pi * s)) • x))) := by
  rw [fourier_apply_eq, ← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖(f : R3 → ℂ) y‖) (fun n => ?_) f.integrable.norm (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  · exact ((Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).norm.pow 2))).div_const _)).mul f.continuous).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp]
    have hre_le : (-((Real.pi : ℂ) ^ 2) * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / b n).re ≤ 0 := by
     have hrew : -((Real.pi : ℂ) ^ 2) * ((‖x - y‖ ^ 2 : ℝ) : ℂ) = ((-(Real.pi ^ 2 * ‖x - y‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
     rw [hrew, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
     exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg Real.pi, sq_nonneg ‖x - y‖]) (hb_re n).le) (Complex.normSq_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hre_le)
  · have hlim_e : Tendsto (fun n => Complex.exp (-((Real.pi : ℂ) ^ 2) * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / b n)) atTop
      (𝓝 (Complex.exp (-((Real.pi : ℂ) ^ 2) * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / (((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I)))) :=
     (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.div hb_tend hlim_b_ne)
    have heq_pt : Complex.exp (-((Real.pi : ℂ) ^ 2) * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / (((4 * Real.pi ^ 2 * s : ℝ) : ℂ) * Complex.I)) * (f : R3 → ℂ) y =
      phase (-(1 / (16 * Real.pi ^ 2 * s))) x * ((Real.fourierChar (-inner ℝ y ((1 / (4 * Real.pi * s)) • x)) : ℂ) * Mphase (-(1 / (16 * Real.pi ^ 2 * s))) (f : R3 → ℂ) y) := by
     dsimp only [Mphase, phase]; rw [Real.fourierChar_apply]
     have hnorm_sub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ y x + ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm x y]
     have hexp_mul : Complex.exp (((-(4 * Real.pi ^ 2 * ‖x‖ ^ 2 * -(1 / (16 * Real.pi ^ 2 * s))) : ℝ) : ℂ) * Complex.I) *
       (Complex.exp (((2 * Real.pi * -inner ℝ y ((1 / (4 * Real.pi * s)) • x) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-(4 * Real.pi ^ 2 * ‖y‖ ^ 2 * -(1 / (16 * Real.pi ^ 2 * s))) : ℝ) : ℂ) * Complex.I) * (f : R3 → ℂ) y)) =
       Complex.exp (((-(4 * Real.pi ^ 2 * ‖x‖ ^ 2 * -(1 / (16 * Real.pi ^ 2 * s))) : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * -inner ℝ y ((1 / (4 * Real.pi * s)) • x) : ℝ) : ℂ) * Complex.I +
        ((-(4 * Real.pi ^ 2 * ‖y‖ ^ 2 * -(1 / (16 * Real.pi ^ 2 * s))) : ℝ) : ℂ) * Complex.I) * (f : R3 → ℂ) y := by
      rw [Complex.exp_add, Complex.exp_add]; ring
     rw [hexp_mul]; congr 2
     rw [inner_smul_right, hnorm_sub]
     rw [div_eq_iff hlim_b_ne]
     push_cast
     have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
     have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
     field_simp [hpi_ne, hs_ne]
     rw [Complex.I_sq]; ring
    rw [← heq_pt]; exact hlim_e.mul_const _
 have htend_rhs := hc_tend.mul hint_tend
 simp_rw [hfub] at htend_lhs
 have hlim_assoc : (c0_schrod * (((4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) *
     (phase (-(1 / (16 * Real.pi ^ 2 * s))) x * 𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * s))) (f : R3 → ℂ)) ((1 / (4 * Real.pi * s)) • x)) =
   c0_schrod * (((4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
     phase (-(1 / (16 * Real.pi ^ 2 * s))) x * 𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * s))) (f : R3 → ℂ)) ((1 / (4 * Real.pi * s)) • x) := by ring
 rw [hlim_assoc] at htend_rhs
 exact tendsto_nhds_unique htend_lhs htend_rhs

-- Fourier derivative identity and uniform frequency decay from HasIterPdr
lemma fourier_fderiv_e3 (f : SchwartzMap R3 ℂ) (j : Fin 3) (ξ : R3) :
  𝓕 (fun y : R3 => fderiv ℝ (f : R3 → ℂ) y (e3 j)) ξ =
    (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * 𝓕 (f : R3 → ℂ) ξ := by
 have hF_c : Continuous (𝓕 (f : R3 → ℂ)) := by
  have heq : 𝓕 (f : R3 → ℂ) = (𝓕 f : SchwartzMap R3 ℂ) := funext fun z => (congrFun (SchwartzMap.fourier_coe f) z).symm
  rw [heq]; exact (𝓕 f).continuous
 obtain ⟨C5, hC5_ge1, hC5_bd⟩ := schwartz_wk_bound (𝓕 f) 5
 have hF_bd5 : ∀ z : R3, w 5 z * ‖𝓕 (f : R3 → ℂ) z‖ ≤ C5 := fun z => by
  rw [show 𝓕 (f : R3 → ℂ) z = (𝓕 f : SchwartzMap R3 ℂ) z from (congrFun (SchwartzMap.fourier_coe f) z).symm]
  exact hC5_bd z
 have hinv : (f : R3 → ℂ) = 𝓕⁻ (𝓕 (f : R3 → ℂ)) := funext fun y => by
  have h1 : (𝓕⁻ (𝓕 f) : SchwartzMap R3 ℂ) y = f y := congrArg (fun g : SchwartzMap R3 ℂ => g y) (FourierPair.fourierInv_fourier_eq f)
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at h1; exact h1.symm
 have hfd_eq : (fun y : R3 => fderiv ℝ (f : R3 → ℂ) y (e3 j)) =
   𝓕⁻ (fun z : R3 => (((2 * Real.pi * z j : ℝ) : ℂ) * Complex.I) * 𝓕 (f : R3 → ℂ) z) := funext fun y => by
  have h1 : HasDerivAt (fun θ : ℝ => (f : R3 → ℂ) (y + θ • e3 j)) (fderiv ℝ (f : R3 → ℂ) y (e3 j)) 0 := by
   have hline : HasDerivAt (fun θ : ℝ => y + θ • e3 j) (e3 j) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add y
   have hfd : HasFDerivAt (f : R3 → ℂ) (fderiv ℝ (f : R3 → ℂ) y) (y + (0 : ℝ) • e3 j) := by
    simpa only [zero_smul, add_zero] using ((f.smooth 1).differentiable one_ne_zero y).hasFDerivAt
   exact hfd.comp_hasDerivAt (0 : ℝ) hline
  have h2 := fourierInv_hasDerivAt_x hF_c (by linarith) hF_bd5 j y
  rw [← hinv] at h2
  exact h1.unique h2
 -- Package z ↦ (2π z_j I) * 𝓕 f z as a SchwartzMap G via HasIterPdr
 have hG_pdr : ∀ n : ℕ, HasIterPdr 1 n (fun _ z => (((2 * Real.pi * z j : ℝ) : ℂ) * Complex.I) * 𝓕 (f : R3 → ℂ) z) := fun n =>
  ((((HasIterPdr.of_schwartz_const (𝓕 f) n).congr_Icc fun _ _ z => by rw [SchwartzMap.fourier_coe]).mul_coord j).const_mul (((2 * Real.pi : ℝ) : ℂ) * Complex.I)).congr_Icc fun _ _ z => by push_cast; ring
 obtain ⟨G, hG⟩ := hasIterPdr_to_schwartz hG_pdr (t := (0 : ℝ)) ⟨by norm_num, by norm_num⟩
 have hinv2 : 𝓕 (𝓕⁻ (G : R3 → ℂ)) ξ = (G : R3 → ℂ) ξ := by
  have h1 : (𝓕 (𝓕⁻ G) : SchwartzMap R3 ℂ) ξ = G ξ := congrArg (fun g : SchwartzMap R3 ℂ => g ξ) (FourierInvPair.fourier_fourierInv_eq G)
  rwa [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe] at h1
 rw [hfd_eq, ← hG, hinv2, hG]

lemma pdr_eq_fderiv_e3 {f : SchwartzMap R3 ℂ} (j : Fin 3) (y : R3) :
  pdr j (f : R3 → ℂ) y = fderiv ℝ (f : R3 → ℂ) y (e3 j) := by
 have hline : HasDerivAt (fun θ : ℝ => y + θ • e3 j) (e3 j) 0 := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add y
 have hfd : HasFDerivAt (f : R3 → ℂ) (fderiv ℝ (f : R3 → ℂ) y) (y + (0 : ℝ) • e3 j) := by
  simpa only [zero_smul, add_zero] using ((f.smooth 1).differentiable one_ne_zero y).hasFDerivAt
 exact (hfd.comp_hasDerivAt (0 : ℝ) hline).deriv

lemma fourier_pdr_eq {f : SchwartzMap R3 ℂ} (j : Fin 3) (ξ : R3) :
  𝓕 (pdr j (f : R3 → ℂ)) ξ = (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) * 𝓕 (f : R3 → ℂ) ξ := by
 have heq : pdr j (f : R3 → ℂ) = fun y => fderiv ℝ (f : R3 → ℂ) y (e3 j) := funext (pdr_eq_fderiv_e3 j)
 rw [heq]; exact fourier_fderiv_e3 f j ξ

lemma fourier_wk6_uniform {L : ℝ} {F : ℝ → R3 → ℂ} (hF : ∀ m : ℕ, HasIterPdr L m F) :
  ∃ C ≥ 0, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, w 6 ξ * ‖𝓕 (F t) ξ‖ ≤ C := by
 -- Bound ‖𝓕 (F t) ξ‖ and |2π ξ_j|^6 ‖𝓕 (F t) ξ‖ uniformly via 6 iterated pdr's!
 obtain ⟨L0, hL0_nn, hL0⟩ := (hF 0).rapidDecay.L1_bound
 have h6_j : ∀ j : Fin 3, ∃ Cj ≥ 0, ∀ t ∈ Icc (-L) L, ∀ ξ : R3, |ξ j| ^ 6 * ‖𝓕 (F t) ξ‖ ≤ Cj := fun j => by
  have hiter : HasIterPdr L 0 (fun t => pdr j (pdr j (pdr j (pdr j (pdr j (pdr j (F t))))))) :=
   (((((((hF 6).2 j).2.2 j).2.2 j).2.2 j).2.2 j).2.2 j).2
  obtain ⟨L6, hL6_nn, hL6⟩ := hiter.rapidDecay.L1_bound
  refine ⟨L6 / (2 * Real.pi) ^ 6, by positivity, fun t ht ξ => ?_⟩
  -- For fixed t ∈ Icc (-L) L, F t and its 1..5 pdr's are SchwartzMap!
  obtain ⟨f0, hf0⟩ := hasIterPdr_to_schwartz hF ht
  obtain ⟨f1, hf1⟩ := hasIterPdr_to_schwartz (fun n => ((hF (n + 1)).2 j).2) ht
  obtain ⟨f2, hf2⟩ := hasIterPdr_to_schwartz (fun n => (((hF (n + 2)).2 j).2.2 j).2) ht
  obtain ⟨f3, hf3⟩ := hasIterPdr_to_schwartz (fun n => ((((hF (n + 3)).2 j).2.2 j).2.2 j).2) ht
  obtain ⟨f4, hf4⟩ := hasIterPdr_to_schwartz (fun n => (((((hF (n + 4)).2 j).2.2 j).2.2 j).2.2 j).2) ht
  obtain ⟨f5, hf5⟩ := hasIterPdr_to_schwartz (fun n => ((((((hF (n + 5)).2 j).2.2 j).2.2 j).2.2 j).2.2 j).2) ht
  have heq6 : 𝓕 (pdr j (pdr j (pdr j (pdr j (pdr j (pdr j (F t))))))) ξ =
    ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) ^ 6) * 𝓕 (F t) ξ := by
   have h6 : pdr j (pdr j (pdr j (pdr j (pdr j (pdr j (F t)))))) = pdr j (f5 : R3 → ℂ) := by rw [hf5]
   have h5 : (f5 : R3 → ℂ) = pdr j (f4 : R3 → ℂ) := by rw [hf5, hf4]
   have h4 : (f4 : R3 → ℂ) = pdr j (f3 : R3 → ℂ) := by rw [hf4, hf3]
   have h3 : (f3 : R3 → ℂ) = pdr j (f2 : R3 → ℂ) := by rw [hf3, hf2]
   have h2 : (f2 : R3 → ℂ) = pdr j (f1 : R3 → ℂ) := by rw [hf2, hf1]
   have h1 : (f1 : R3 → ℂ) = pdr j (f0 : R3 → ℂ) := by rw [hf1, hf0]
   rw [h6, fourier_pdr_eq j ξ, h5, fourier_pdr_eq j ξ, h4, fourier_pdr_eq j ξ, h3, fourier_pdr_eq j ξ,
    h2, fourier_pdr_eq j ξ, h1, fourier_pdr_eq j ξ, hf0]; ring
  have hnorm6 : (2 * Real.pi) ^ 6 * |ξ j| ^ 6 * ‖𝓕 (F t) ξ‖ ≤ L6 := by
   have h1 : ‖𝓕 (pdr j (pdr j (pdr j (pdr j (pdr j (pdr j (F t))))))) ξ‖ ≤ L6 := by
    rw [fourier_apply_eq]
    calc ‖∫ y : R3, (Real.fourierChar (-inner ℝ y ξ) : ℂ) * pdr j (pdr j (pdr j (pdr j (pdr j (pdr j (F t)))))) y‖
      ≤ ∫ y : R3, ‖(Real.fourierChar (-inner ℝ y ξ) : ℂ) * pdr j (pdr j (pdr j (pdr j (pdr j (pdr j (F t)))))) y‖ := norm_integral_le_integral_norm _
     _ = ∫ y : R3, ‖pdr j (pdr j (pdr j (pdr j (pdr j (pdr j (F t)))))) y‖ := by
        refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [norm_mul, Circle.norm_coe, one_mul])
     _ ≤ L6 := hL6 t ht
   rw [heq6, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), mul_pow] at h1
   exact h1
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 6)).mpr (by linarith)
 choose Cj hCj_nn hCj using h6_j
 refine ⟨(2 : ℝ) ^ 6 * L0 + (2 : ℝ) ^ 6 * 27 * (Cj 0 + Cj 1 + Cj 2), by have := hCj_nn 0; have := hCj_nn 1; have := hCj_nn 2; positivity, fun t ht ξ => ?_⟩
 have hnorm0 : ‖𝓕 (F t) ξ‖ ≤ L0 := by
  rw [fourier_apply_eq]
  calc ‖∫ y : R3, (Real.fourierChar (-inner ℝ y ξ) : ℂ) * F t y‖
    ≤ ∫ y : R3, ‖(Real.fourierChar (-inner ℝ y ξ) : ℂ) * F t y‖ := norm_integral_le_integral_norm _
   _ = ∫ y : R3, ‖F t y‖ := integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [norm_mul, Circle.norm_coe, one_mul])
   _ ≤ L0 := hL0 t ht
 have hw6 : w 6 ξ ≤ (2 : ℝ) ^ 6 * (1 + 27 * (|ξ 0| ^ 6 + |ξ 1| ^ 6 + |ξ 2| ^ 6)) := by
  have hsq : ‖ξ‖ ^ 2 = |ξ 0| ^ 2 + |ξ 1| ^ 2 + |ξ 2| ^ 2 := by
   rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs]
  have h6 : ‖ξ‖ ^ 6 ≤ 27 * (|ξ 0| ^ 6 + |ξ 1| ^ 6 + |ξ 2| ^ 6) := by
   set a := |ξ 0| ^ 2; set b := |ξ 1| ^ 2; set c := |ξ 2| ^ 2
   have hm : a + b + c ≤ 3 * max (max a b) c := by
    linarith [le_max_left a b, le_max_right a b, le_max_left (max a b) c, le_max_right (max a b) c]
   have hm3 : (a + b + c) ^ 3 ≤ 27 * (max (max a b) c) ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hm 3
    linarith [show (3 * max (max a b) c) ^ 3 = 27 * (max (max a b) c) ^ 3 by ring]
   have hmax3 : (max (max a b) c) ^ 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    rcases le_total (max a b) c with h1 | h1
    · rw [max_eq_right h1]; linarith [pow_nonneg (show 0 ≤ a by positivity) 3, pow_nonneg (show 0 ≤ b by positivity) 3]
    · rw [max_eq_left h1]
      rcases le_total a b with h2 | h2
      · rw [max_eq_right h2]; linarith [pow_nonneg (show 0 ≤ a by positivity) 3, pow_nonneg (show 0 ≤ c by positivity) 3]
      · rw [max_eq_left h2]; linarith [pow_nonneg (show 0 ≤ b by positivity) 3, pow_nonneg (show 0 ≤ c by positivity) 3]
   have hpow6 : ‖ξ‖ ^ 6 = (a + b + c) ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hsq]
   have ha3 : a ^ 3 = |ξ 0| ^ 6 := by dsimp only [a]; ring
   have hb3 : b ^ 3 = |ξ 1| ^ 6 := by dsimp only [b]; ring
   have hc3 : c ^ 3 = |ξ 2| ^ 6 := by dsimp only [c]; ring
   linarith
  have h1 : w 6 ξ ≤ (2 : ℝ) ^ 6 * (1 + ‖ξ‖ ^ 6) := by
   have h2 : 1 + ‖ξ‖ ≤ 2 * max 1 ‖ξ‖ := by linarith [le_max_left (1 : ℝ) ‖ξ‖, le_max_right (1 : ℝ) ‖ξ‖]
   have h3 := pow_le_pow_left₀ (by positivity) h2 6
   rw [mul_pow] at h3
   have h4 : (max (1 : ℝ) ‖ξ‖) ^ 6 ≤ 1 + ‖ξ‖ ^ 6 := by
    rcases le_total (1 : ℝ) ‖ξ‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg ξ) 6]
   unfold w; nlinarith
  nlinarith
 calc w 6 ξ * ‖𝓕 (F t) ξ‖ ≤ (2 : ℝ) ^ 6 * (1 + 27 * (|ξ 0| ^ 6 + |ξ 1| ^ 6 + |ξ 2| ^ 6)) * ‖𝓕 (F t) ξ‖ :=
    mul_le_mul_of_nonneg_right hw6 (norm_nonneg _)
  _ = (2 : ℝ) ^ 6 * ‖𝓕 (F t) ξ‖ + (2 : ℝ) ^ 6 * 27 * (|ξ 0| ^ 6 * ‖𝓕 (F t) ξ‖ + |ξ 1| ^ 6 * ‖𝓕 (F t) ξ‖ + |ξ 2| ^ 6 * ‖𝓕 (F t) ξ‖) := by ring
  _ ≤ (2 : ℝ) ^ 6 * L0 + (2 : ℝ) ^ 6 * 27 * (Cj 0 + Cj 1 + Cj 2) := by
    have := hCj 0 t ht ξ; have := hCj 1 t ht ξ; have := hCj 2 t ht ξ; nlinarith

-- Plancherel L2 & kinetic energy for Schwartz functions
lemma schwartz_L2_norm_sq (f : SchwartzMap R3 ℂ) :
  ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2 = ‖f.toLp 2 volume‖ ^ 2 := by
 have h2 : ENNReal.ofReal (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2) = ENNReal.ofReal (‖f.toLp 2 volume‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (f.memLp 2 volume).norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
   Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
   eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  refine lintegral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
 exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h2

lemma schwartz_Ufree_exists (f : SchwartzMap R3 ℂ) (t : ℝ) :
  ∃ ψ : SchwartzMap R3 ℂ, (ψ : R3 → ℂ) = Ufree t (f : R3 → ℂ) := by
 have hM_pdr : ∀ n : ℕ, HasIterPdr (|t| + 1) n (fun s ξ => phase s ξ * 𝓕 (f : R3 → ℂ) ξ) := fun n =>
  (((HasIterPdr.of_schwartz_const (𝓕 f) n).congr_Icc fun _ _ ξ => by rw [SchwartzMap.fourier_coe]).Mphase_sign (by positivity) 1).congr_Icc fun s _ ξ => by rw [one_mul]
 obtain ⟨G, hG⟩ := hasIterPdr_to_schwartz hM_pdr (t := t) (abs_le.mp (by linarith))
 refine ⟨𝓕⁻ G, funext fun x => ?_⟩
 rw [SchwartzMap.fourierInv_coe, hG]; unfold Ufree
 exact congrArg (fun g : R3 → ℂ => 𝓕⁻ g x) (funext fun ξ => by rw [phase_eq_Ufree_exp])

lemma schwartz_Ufree_L2_eq (f : SchwartzMap R3 ℂ) (t : ℝ) :
  ∫ x : R3, ‖Ufree t (f : R3 → ℂ) x‖ ^ 2 = ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 2 := by
 have hM_pdr : ∀ n : ℕ, HasIterPdr (|t| + 1) n (fun s ξ => phase s ξ * 𝓕 (f : R3 → ℂ) ξ) := fun n =>
  (((HasIterPdr.of_schwartz_const (𝓕 f) n).congr_Icc fun _ _ ξ => by rw [SchwartzMap.fourier_coe]).Mphase_sign (by positivity) 1).congr_Icc fun s _ ξ => by rw [one_mul]
 obtain ⟨G, hG⟩ := hasIterPdr_to_schwartz hM_pdr (t := t) (abs_le.mp (by linarith))
 have hU : Ufree t (f : R3 → ℂ) = (𝓕⁻ G : SchwartzMap R3 ℂ) := funext fun x => by
  rw [SchwartzMap.fourierInv_coe, hG]; unfold Ufree
  exact congrArg (fun g : R3 → ℂ => 𝓕⁻ g x) (funext fun ξ => by rw [phase_eq_Ufree_exp])
 have hiso1 : ‖(𝓕⁻ G).toLp 2 volume‖ = ‖G.toLp 2 volume‖ := by
  rw [← SchwartzMap.toLp_fourierInv_eq G]; exact (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map _
 have hiso2 : ‖f.toLp 2 volume‖ = ‖(𝓕 f).toLp 2 volume‖ := by
  have h1 := SchwartzMap.toLp_fourierInv_eq (𝓕 f)
  rw [FourierPair.fourierInv_fourier_eq f] at h1
  rw [← h1]; exact (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map _
 rw [hU, schwartz_L2_norm_sq (𝓕⁻ G), hiso1, ← schwartz_L2_norm_sq G, schwartz_L2_norm_sq f, hiso2, ← schwartz_L2_norm_sq (𝓕 f)]
 refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
 rw [hG, SchwartzMap.fourier_coe]; dsimp only; rw [norm_mul, norm_phase, one_mul]

lemma schwartz_Ufree_fderiv_eq (f : SchwartzMap R3 ℂ) (t : ℝ) (j : Fin 3) (x : R3) :
  fderiv ℝ (Ufree t (f : R3 → ℂ)) x (e3 j) = Ufree t (fun y => fderiv ℝ (f : R3 → ℂ) y (e3 j)) x := by
 obtain ⟨C5, hC5_ge1, hC5_bd⟩ := schwartz_wk_bound (𝓕 f) 5
 have hFc : Continuous (fun ξ : R3 => phase t ξ * 𝓕 (f : R3 → ℂ) ξ) :=
  ((continuous_phase.comp ((continuous_const (y := t)).prodMk continuous_id)).congr fun _ => rfl).mul
   (by rw [show 𝓕 (f : R3 → ℂ) = (𝓕 f : SchwartzMap R3 ℂ) from funext fun z => (congrFun (SchwartzMap.fourier_coe f) z).symm]; exact (𝓕 f).continuous)
 have hFbd5 : ∀ ξ : R3, w 5 ξ * ‖phase t ξ * 𝓕 (f : R3 → ℂ) ξ‖ ≤ C5 := fun ξ => by
  rw [norm_mul, norm_phase, one_mul, show 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ from (congrFun (SchwartzMap.fourier_coe f) ξ).symm]
  exact hC5_bd ξ
 obtain ⟨ψ, hψ⟩ := schwartz_Ufree_exists f t
 have hline : HasDerivAt (fun θ : ℝ => Ufree t (f : R3 → ℂ) (x + θ • e3 j)) (fderiv ℝ (Ufree t (f : R3 → ℂ)) x (e3 j)) 0 := by
  have hl : HasDerivAt (fun θ : ℝ => x + θ • e3 j) (e3 j) 0 := by
   simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add x
  have hfd : HasFDerivAt (Ufree t (f : R3 → ℂ)) (fderiv ℝ (Ufree t (f : R3 → ℂ)) x) (x + (0 : ℝ) • e3 j) := by
   rw [← hψ]; simpa only [zero_smul, add_zero] using ((ψ.smooth 1).differentiable one_ne_zero x).hasFDerivAt
  exact hfd.comp_hasDerivAt (0 : ℝ) hl
 have h2 := fourierInv_hasDerivAt_x hFc (by linarith) hFbd5 j x
 have hUeq : 𝓕⁻ (fun ξ : R3 => phase t ξ * 𝓕 (f : R3 → ℂ) ξ) = Ufree t (f : R3 → ℂ) := by
  unfold Ufree; congr 1; ext ξ; rw [phase_eq_Ufree_exp]
 rw [hUeq] at h2
 rw [hline.unique h2]; unfold Ufree
 exact congrArg (fun g : R3 → ℂ => 𝓕⁻ g x) (funext fun ξ => by rw [fourier_fderiv_e3 f j ξ, phase_eq_Ufree_exp]; ring)

lemma schwartz_Ufree_kinetic_eq (f : SchwartzMap R3 ℂ) (t : ℝ) :
  ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (Ufree t (f : R3 → ℂ)) x (e3 j)‖ ^ 2 =
  ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2 := by
 refine Finset.sum_congr rfl fun j _ => ?_
 simp_rw [schwartz_Ufree_fderiv_eq f t j]
 let djf : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)
 exact schwartz_Ufree_L2_eq djf t

lemma schwartz_energy_split (f : SchwartzMap R3 ℂ) :
  energy (f : R3 → ℂ) =
    (1 / 2 : ℝ) * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) +
    (1 / 6 : ℝ) * ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 6 := by
 have hi_j : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) volume := fun j =>
  ((SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume).norm.integrable_sq
 have hi_6 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 6) volume :=
  (f.memLp 6 volume).integrable_norm_pow (by norm_num)
 unfold energy
 rw [integral_add ((integrable_finsetSum Finset.univ fun j _ => hi_j j).const_mul _) (hi_6.const_mul _),
  integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun j _ => hi_j j]

-- Shared helper: HasIterPdr for pcQuintic
lemma pcQuintic_hasIterPdr {L : ℝ} (hL_pos : 0 < L) {h : ℝ → R3 → ℂ}
  (hh_rd : RapidDecay L h) (hh_pdr : ∀ m : ℕ, HasIterPdr L m h) (m : ℕ) :
  HasIterPdr L m (fun r => pcQuintic r (h r)) := by
 let Qpc : ℝ → R3 → ℂ := fun s y => ((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ) * quadKernel s (h s) y
 have hQpc_rd : RapidDecay L Qpc := by
  have h1 := ((((hh_rd.quadKernel.mul_t hL_pos).mul_t hL_pos).mul_t hL_pos).mul_t hL_pos).const_mul ((256 * Real.pi ^ 4 : ℝ) : ℂ)
  refine ⟨h1.1.congr fun p _ => by dsimp only [Function.uncurry, Qpc]; push_cast; ring, fun k => ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := h1.2 k
  exact ⟨C, hC_nn, fun s hs y => by
   have heq : Qpc s y = ((256 * Real.pi ^ 4 : ℝ) : ℂ) * ((s : ℂ) * ((s : ℂ) * ((s : ℂ) * ((s : ℂ) * quadKernel s (h s) y)))) := by dsimp only [Qpc]; push_cast; ring
   rw [heq]; exact hC s hs y⟩
 have hM1 : HasIterPdr L m (fun r => Mphase r (h r)) :=
  ((hh_pdr m).Mphase_sign hL_pos 1).congr_Icc fun s _ y => by dsimp only [Mphase]; rw [one_mul]
 have hC1 := hM1.conv_left hQpc_rd
 have h1 : HasIterPdr L m (fun r => Mphase (-r) (conv (Mphase r (h r)) (Qpc r))) :=
  (hC1.Mphase_sign hL_pos (-1)).congr_Icc fun s _ y => by dsimp only [Mphase]; rw [neg_one_mul]
 refine h1.congr_Icc fun s _ y => ?_
 dsimp only [pcQuintic, quinticFreq, Qpc, Mphase, conv]
 have hi : ∫ η : R3, Mphase s (h s) (y - η) * (((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ) * quadKernel s (h s) η) =
   ((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ) * ∫ η : R3, Mphase s (h s) (y - η) * quadKernel s (h s) η := by
  rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun η => by dsimp only; ring)
 dsimp only [Mphase] at hi; rw [hi]; ring

-- Helper 1 for tail_solution_exists: PDE on (T₀, ∞)
set_option maxHeartbeats 800000 in
lemma tail_pde_on_Ioi (φ : SchwartzMap R3 ℂ) {L : ℝ} (hL_pos : 0 < L)
  {h : ℝ → R3 → ℂ} (hh_rd : RapidDecay L h) (hh_pdr : ∀ m : ℕ, HasIterPdr L m h)
  (hh_eq : ∀ t ∈ Icc (-L) L, ∀ y : R3, h t y = (φ : R3 → ℂ) y - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (h s) y) :
  let T₀ : ℝ := 1 / (16 * Real.pi ^ 2 * L)
  let τ : ℝ → ℝ := fun t => -(1 / (16 * Real.pi ^ 2 * t))
  let u : ℝ → R3 → ℂ := fun t x =>
    c0_schrod * (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      phase (τ t) x * 𝓕 (Mphase (τ t) (h (τ t))) ((1 / (4 * Real.pi * t)) • x)
  ∀ t : ℝ, T₀ < t → ∀ x : R3, Complex.I * deriv (fun r => u r x) t + Δ (u t) x = ((‖u t x‖ ^ 4 : ℝ) : ℂ) * u t x := by
 intro T₀ τ u t ht x
 have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
 have hτ_mem : ∀ s : ℝ, T₀ < s → τ s ∈ Ioo (-L) 0 := fun s hs => by
  have hs_pos : 0 < s := hT₀_pos.trans hs
  have h1 : 1 / (16 * Real.pi ^ 2 * s) < L := by
   rw [div_lt_iff₀ (by positivity)]
   have h2 : 1 = 16 * Real.pi ^ 2 * L * T₀ := by dsimp only [T₀]; field_simp [Real.pi_pos.ne', hL_pos.ne']
   nlinarith [Real.pi_pos]
  exact ⟨by dsimp only [τ]; linarith, by dsimp only [τ]; exact neg_lt_zero.mpr (by positivity)⟩
 have hτ_icc : ∀ s : ℝ, T₀ < s → τ s ∈ Icc (-L) L := fun s hs =>
  ⟨(hτ_mem s hs).1.le, (hτ_mem s hs).2.le.trans hL_pos.le⟩
 have hu_eq_U : ∀ s : ℝ, T₀ < s → ∀ z : R3, u s z = Ufree s (h (τ s)) z := fun s hs z => by
  obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc s hs)
  rw [← hfh]
  have h1 := schrod_eq_chirp_fourier fh (hT₀_pos.trans hs) z
  dsimp only [u, τ]; rw [h1, hfh]
 have hdist_pos : 0 < (t - T₀) / 2 := by linarith
 set δ : ℝ := (t - T₀) / 2
 have hball_gt : ∀ s ∈ Metric.ball t δ, T₀ < s := fun s hs => by
  rw [Metric.mem_ball, Real.dist_eq] at hs; dsimp only [δ] at hs; linarith [(abs_lt.mp hs).1]
 have hτ_der : ∀ s : ℝ, 0 < s → HasDerivAt τ (1 / (16 * Real.pi ^ 2 * s ^ 2)) s := fun s hs => by
  have h1 : HasDerivAt (fun r : ℝ => 16 * Real.pi ^ 2 * r) (16 * Real.pi ^ 2) s := by
   simpa only [id_eq, mul_one] using (hasDerivAt_id' s).const_mul (16 * Real.pi ^ 2)
  have h2 := (h1.inv (by positivity : 16 * Real.pi ^ 2 * s ≠ 0)).neg
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => by dsimp only [τ, Pi.neg_apply, Pi.inv_apply]; rw [one_div])).congr_deriv ?_
  field_simp [Real.pi_pos.ne', hs.ne']
 have hpc_pdr : ∀ m : ℕ, HasIterPdr L m (fun r => pcQuintic r (h r)) := pcQuintic_hasIterPdr hL_pos hh_rd hh_pdr
 obtain ⟨CF6, hCF6_nn, hCF6⟩ := fourier_wk6_uniform hh_pdr
 obtain ⟨CQ6, hCQ6_nn, hCQ6⟩ := fourier_wk6_uniform hpc_pdr
 have hH_der : ∀ s ∈ Metric.ball t δ, ∀ ξ : R3,
   HasDerivAt (fun r : ℝ => 𝓕 (h (τ r)) ξ)
     ((-Complex.I / ((16 * Real.pi ^ 2 * s ^ 2 : ℝ) : ℂ)) * 𝓕 (pcQuintic (τ s) (h (τ s))) ξ) s := fun s hs ξ => by
  have hs_gt : T₀ < s := hball_gt s hs
  have hs_pos : 0 < s := hT₀_pos.trans hs_gt
  obtain ⟨C4_pc, hC4_pc_nn, hC4_pc⟩ := (hpc_pdr 0).rapidDecay.2 4
  have hder_h_r : ∀ r ∈ Ioo (-L) L, ∀ y : R3, HasDerivAt (fun ρ => h ρ y) (-Complex.I * pcQuintic r (h r) y) r := fun r hr y => by
   have hqf_rd := (hpc_pdr 0).rapidDecay
   have hc_r : ContinuousOn (fun ρ : ℝ => pcQuintic ρ (h ρ) y) (Icc (-L) L) :=
    (hqf_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := y))) (fun ρ hρ => ⟨hρ, trivial⟩)).congr fun _ _ => rfl
   have hca : ContinuousAt (fun ρ : ℝ => pcQuintic ρ (h ρ) y) r := (hc_r r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2)
   have hii : IntervalIntegrable (fun ρ => pcQuintic ρ (h ρ) y) volume 0 r :=
    (hc_r.mono (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ ⟨hr.1.le, hr.2.le⟩)).intervalIntegrable
   have hd_int := intervalIntegral.integral_hasDerivAt_right hii
    ((hc_r.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr) hca
   have hd_rhs : HasDerivAt (fun ρ : ℝ => (φ : R3 → ℂ) y - Complex.I * ∫ σ in (0 : ℝ)..ρ, pcQuintic σ (h σ) y) (-Complex.I * pcQuintic r (h r) y) r := by
    refine ((hd_int.const_mul Complex.I).const_sub ((φ : R3 → ℂ) y)).congr_deriv ?_; ring
   exact hd_rhs.congr_of_eventuallyEq (by filter_upwards [isOpen_Ioo.mem_nhds hr] with ρ hρ; exact hh_eq ρ ⟨hρ.1.le, hρ.2.le⟩ y)
  have hdist_s : 0 < (s - T₀) / 2 := by linarith
  have hball_s : Metric.ball s ((s - T₀) / 2) ⊆ Ioi T₀ := fun r hr => by
   rw [Metric.mem_ball, Real.dist_eq] at hr; change T₀ < r; linarith [(abs_lt.mp hr).1]
  have hchar_c : Continuous (fun y : R3 => (Real.fourierChar (-inner ℝ y ξ) : ℂ)) :=
   continuous_fourierChar_neg_inner.comp (continuous_id.prodMk continuous_const)
  have hder_F : HasDerivAt (fun r : ℝ => ∫ y : R3, (Real.fourierChar (-inner ℝ y ξ) : ℂ) * h (τ r) y)
    (∫ y : R3, (Real.fourierChar (-inner ℝ y ξ) : ℂ) * ((-Complex.I / ((16 * Real.pi ^ 2 * s ^ 2 : ℝ) : ℂ)) * pcQuintic (τ s) (h (τ s)) y)) s := by
   refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y => (Real.fourierChar (-inner ℝ y ξ) : ℂ) * h (τ r) y)
    (F' := fun r y => (Real.fourierChar (-inner ℝ y ξ) : ℂ) * ((-Complex.I / ((16 * Real.pi ^ 2 * r ^ 2 : ℝ) : ℂ)) * pcQuintic (τ r) (h (τ r)) y))
    (Metric.ball_mem_nhds s hdist_s)
    (by filter_upwards [Metric.ball_mem_nhds s hdist_s] with r hr
        have hτr := hτ_icc r (hball_s hr)
        have hhc := continuousOn_univ.mp ((hh_rd.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hτr, trivial⟩)).congr fun _ _ => rfl)
        exact (hchar_c.mul hhc).aestronglyMeasurable)
    ((hh_rd.integrable (hτ_icc s hs_gt)).norm.mono'
      (hchar_c.mul (continuousOn_univ.mp ((hh_rd.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hτ_icc s hs_gt, trivial⟩)).congr fun _ _ => rfl))).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [norm_mul, Circle.norm_coe, one_mul]))
    (hchar_c.mul (continuous_const.mul (continuousOn_univ.mp (((hpc_pdr 0).rapidDecay.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hτ_icc s hs_gt, trivial⟩)).congr fun _ _ => rfl)))).aestronglyMeasurable
    (Eventually.of_forall fun y r hr => by
     have hr_gt : T₀ < r := hball_s hr
     have hr_pos : 0 < r := hT₀_pos.trans hr_gt
     rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
     have h1 : 1 / (16 * Real.pi ^ 2 * r ^ 2) ≤ 1 / (16 * Real.pi ^ 2 * T₀ ^ 2) := by
      have hsq : T₀ ^ 2 ≤ r ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_pos_of_pos Real.pi_pos])
     have h2 : ‖pcQuintic (τ r) (h (τ r)) y‖ ≤ C4_pc * (w 4 y)⁻¹ := by
      have h3 := hC4_pc (τ r) (hτ_icc r hr_gt) y
      rw [mul_comm C4_pc, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 y)).mpr (by linarith)
     calc 1 / (16 * Real.pi ^ 2 * r ^ 2) * ‖pcQuintic (τ r) (h (τ r)) y‖
       ≤ (1 / (16 * Real.pi ^ 2 * T₀ ^ 2)) * (C4_pc * (w 4 y)⁻¹) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (C4_pc / (16 * Real.pi ^ 2 * T₀ ^ 2)) * (w 4 y)⁻¹ := by ring)
    (integrable_w4_inv.const_mul (C4_pc / (16 * Real.pi ^ 2 * T₀ ^ 2)))
    (Eventually.of_forall fun y r hr => by
     have hr_gt : T₀ < r := hball_s hr
     have hcomp := HasDerivAt.scomp (h := τ) r (hder_h_r (τ r) ⟨(hτ_mem r hr_gt).1, (hτ_mem r hr_gt).2.trans hL_pos⟩ y) (hτ_der r (hT₀_pos.trans hr_gt))
     refine ((hcomp.const_mul _).congr_deriv ?_)
     simp only [Complex.real_smul]; push_cast; ring)).2
  simp_rw [fourier_apply_eq]
  refine hder_F.congr_deriv ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
 have hM_der : ∀ s ∈ Metric.ball t δ, ∀ ξ : R3,
   HasDerivAt (fun r : ℝ => phase r ξ * 𝓕 (h (τ r)) ξ)
     (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * (phase s ξ * 𝓕 (h (τ s)) ξ) +
      phase s ξ * ((-Complex.I / ((16 * Real.pi ^ 2 * s ^ 2 : ℝ) : ℂ)) * 𝓕 (pcQuintic (τ s) (h (τ s))) ξ)) s := fun s hs ξ => by
  have hp_der : HasDerivAt (fun r : ℝ => phase r ξ) (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * phase s ξ) s := by
   unfold phase
   have h0 : HasDerivAt (fun r : ℝ => -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * r) (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * 1) s :=
    (hasDerivAt_id' s).const_mul (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
   have hfn : (fun r : ℝ => -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * r)) = fun r => -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * r := funext fun r => by ring
   have h1 : HasDerivAt (fun r : ℝ => -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * r)) (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) s := by
    rw [hfn]; simpa only [mul_one] using h0
   have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const Complex.I).cexp
   refine h2.congr_deriv ?_; simp only [Function.comp_apply, Complex.ofRealCLM_apply]; push_cast; ring
  exact (hp_der.mul (hH_der s hs ξ)).congr_deriv (by ring)
 have hF_c_at : ∀ s : ℝ, T₀ < s → Continuous (𝓕 (h (τ s))) := fun s hs => by
  obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc s hs)
  rw [← hfh, show 𝓕 (fh : R3 → ℂ) = (𝓕 fh : SchwartzMap R3 ℂ) from funext fun z => (congrFun (SchwartzMap.fourier_coe fh) z).symm]
  exact (𝓕 fh).continuous
 have hQ_c_at : ∀ s : ℝ, T₀ < s → Continuous (𝓕 (pcQuintic (τ s) (h (τ s)))) := fun s hs => by
  obtain ⟨fq, hfq⟩ := hasIterPdr_to_schwartz hpc_pdr (hτ_icc s hs)
  rw [← hfq, show 𝓕 (fq : R3 → ℂ) = (𝓕 fq : SchwartzMap R3 ℂ) from funext fun z => (congrFun (SchwartzMap.fourier_coe fq) z).symm]
  exact (𝓕 fq).continuous
 have hdom_pt : ∀ s : ℝ, T₀ < s → ∀ ξ : R3,
   ‖((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * (phase s ξ * 𝓕 (h (τ s)) ξ) +
    phase s ξ * ((-Complex.I / ((16 * Real.pi ^ 2 * s ^ 2 : ℝ) : ℂ)) * 𝓕 (pcQuintic (τ s) (h (τ s))) ξ)‖ ≤
    (4 * Real.pi ^ 2 * CF6 + CQ6 / (16 * Real.pi ^ 2 * T₀ ^ 2)) * (w 4 ξ)⁻¹ := fun s hs_gt ξ => by
  have h1 : ‖((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * (phase s ξ * 𝓕 (h (τ s)) ξ)‖ ≤ (4 * Real.pi ^ 2 * CF6) * (w 4 ξ)⁻¹ := by
   rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, norm_phase, one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
   have hw2 : ‖ξ‖ ^ 2 ≤ w 2 ξ := by unfold w; nlinarith [norm_nonneg ξ]
   have h42 : w 4 ξ * w 2 ξ = w 6 ξ := by unfold w; rw [← pow_add]
   have hb : w 4 ξ * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (h (τ s)) ξ‖) ≤ 4 * Real.pi ^ 2 * CF6 := by
    calc w 4 ξ * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (h (τ s)) ξ‖)
      = 4 * Real.pi ^ 2 * (w 4 ξ * ‖ξ‖ ^ 2 * ‖𝓕 (h (τ s)) ξ‖) := by ring
     _ ≤ 4 * Real.pi ^ 2 * (w 4 ξ * w 2 ξ * ‖𝓕 (h (τ s)) ξ‖) :=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 (w_nonneg 4 ξ)) (norm_nonneg _)) (by positivity)
     _ = 4 * Real.pi ^ 2 * (w 6 ξ * ‖𝓕 (h (τ s)) ξ‖) := by rw [h42]
     _ ≤ 4 * Real.pi ^ 2 * CF6 := mul_le_mul_of_nonneg_left (hCF6 (τ s) (hτ_icc s hs_gt) ξ) (by positivity)
   rw [mul_comm (4 * Real.pi ^ 2 * CF6), ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)
  have h2 : ‖phase s ξ * ((-Complex.I / ((16 * Real.pi ^ 2 * s ^ 2 : ℝ) : ℂ)) * 𝓕 (pcQuintic (τ s) (h (τ s))) ξ)‖ ≤ (CQ6 / (16 * Real.pi ^ 2 * T₀ ^ 2)) * (w 4 ξ)⁻¹ := by
   have hs_pos : 0 < s := hT₀_pos.trans hs_gt
   rw [norm_mul, norm_phase, one_mul, norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 16 * Real.pi ^ 2 * s ^ 2)]
   have hs2 : 1 / (16 * Real.pi ^ 2 * s ^ 2) ≤ 1 / (16 * Real.pi ^ 2 * T₀ ^ 2) := by
    have hsq : T₀ ^ 2 ≤ s ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_pos_of_pos Real.pi_pos])
   have hq4 : ‖𝓕 (pcQuintic (τ s) (h (τ s))) ξ‖ ≤ CQ6 * (w 4 ξ)⁻¹ := by
    have h3 := (mul_le_mul_of_nonneg_right (w_mono (by omega : 4 ≤ 6) ξ) (norm_nonneg _)).trans (hCQ6 (τ s) (hτ_icc s hs_gt) ξ)
    rw [mul_comm CQ6, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)
   calc 1 / (16 * Real.pi ^ 2 * s ^ 2) * ‖𝓕 (pcQuintic (τ s) (h (τ s))) ξ‖
     ≤ (1 / (16 * Real.pi ^ 2 * T₀ ^ 2)) * (CQ6 * (w 4 ξ)⁻¹) := mul_le_mul hs2 hq4 (norm_nonneg _) (by positivity)
    _ = (CQ6 / (16 * Real.pi ^ 2 * T₀ ^ 2)) * (w 4 ξ)⁻¹ := by ring
  exact (norm_add_le _ _).trans (by linarith [add_le_add h1 h2])
 have hc_F' : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) *
     (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * (phase t ξ * 𝓕 (h (τ t)) ξ) +
      phase t ξ * ((-Complex.I / ((16 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ)) * 𝓕 (pcQuintic (τ t) (h (τ t))) ξ))) := by
  have hc_c : Continuous (fun ξ : R3 => ((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I)) :=
   ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))).neg).mul continuous_const
  exact ((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul
    ((hc_c.mul (((continuous_phase.comp ((continuous_const (y := t)).prodMk continuous_id)).congr fun _ => rfl).mul (hF_c_at t ht))).add
      (((continuous_phase.comp ((continuous_const (y := t)).prodMk continuous_id)).congr fun _ => rfl).mul (continuous_const.mul (hQ_c_at t ht))))
 have hdt_u : HasDerivAt (fun r : ℝ => u r x)
   (∫ ξ : R3, (Real.fourierChar (inner ℝ ξ x) : ℂ) *
     (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * (phase t ξ * 𝓕 (h (τ t)) ξ) +
      phase t ξ * ((-Complex.I / ((16 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ)) * 𝓕 (pcQuintic (τ t) (h (τ t))) ξ))) t := by
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F := fun s ξ => (Real.fourierChar (inner ℝ ξ x) : ℂ) * (phase s ξ * 𝓕 (h (τ s)) ξ))
   (F' := fun s ξ => (Real.fourierChar (inner ℝ ξ x) : ℂ) *
     (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * (phase s ξ * 𝓕 (h (τ s)) ξ) +
      phase s ξ * ((-Complex.I / ((16 * Real.pi ^ 2 * s ^ 2 : ℝ) : ℂ)) * 𝓕 (pcQuintic (τ s) (h (τ s))) ξ)))
   (Metric.ball_mem_nhds t hdist_pos)
   (by filter_upwards [Metric.ball_mem_nhds t hdist_pos] with s hs
       exact (((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul
        (((continuous_phase.comp ((continuous_const (y := s)).prodMk continuous_id)).congr fun _ => rfl).mul (hF_c_at s (hball_gt s hs)))).aestronglyMeasurable)
   (by
    have hM4 : ∀ ξ : R3, w 4 ξ * ‖(Real.fourierChar (inner ℝ ξ x) : ℂ) * (phase t ξ * 𝓕 (h (τ t)) ξ)‖ ≤ CF6 := fun ξ => by
     rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, norm_phase, one_mul]
     exact (mul_le_mul_of_nonneg_right (w_mono (by omega : 4 ≤ 6) ξ) (norm_nonneg _)).trans (hCF6 (τ t) (hτ_icc t ht) ξ)
    exact integrable_of_wk_bound le_rfl
     (((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul
       (((continuous_phase.comp ((continuous_const (y := t)).prodMk continuous_id)).congr fun _ => rfl).mul (hF_c_at t ht))).aestronglyMeasurable hM4)
   hc_F'.aestronglyMeasurable
   (Eventually.of_forall fun ξ s hs => by rw [norm_mul, Circle.norm_coe, one_mul]; exact hdom_pt s (hball_gt s hs) ξ)
   (integrable_w4_inv.const_mul (4 * Real.pi ^ 2 * CF6 + CQ6 / (16 * Real.pi ^ 2 * T₀ ^ 2)))
   (Eventually.of_forall fun ξ s hs => (hM_der s hs ξ).const_mul _)).2
  exact hd_int.congr_of_eventuallyEq (by
   filter_upwards [Metric.ball_mem_nhds t hdist_pos] with s hs
   rw [hu_eq_U s (hball_gt s hs) x]; unfold Ufree; rw [fourierInv_apply_eq]
   exact integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [phase_eq_Ufree_exp]))
 have hlap_u : Δ (u t) x = ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ x) : ℂ) * (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (phase t ξ * 𝓕 (h (τ t)) ξ)) := by
  have hu_fn : u t = 𝓕⁻ (fun ξ => phase t ξ * 𝓕 (h (τ t)) ξ) := funext fun y => by
   rw [hu_eq_U t ht y]; unfold Ufree
   exact congrArg (fun g : R3 → ℂ => 𝓕⁻ g y) (funext fun ξ => by rw [phase_eq_Ufree_exp])
  rw [hu_fn]
  have h1 := fourierInv_laplacian (f := fun ξ => phase t ξ * 𝓕 (h (τ t)) ξ)
   (((continuous_phase.comp ((continuous_const (y := t)).prodMk continuous_id)).congr fun _ => rfl).mul (hF_c_at t ht))
   hCF6_nn (fun ξ => by rw [norm_mul, norm_phase, one_mul]; exact hCF6 (τ t) (hτ_icc t ht) ξ) x
  rw [h1, fourierInv_apply_eq]
 have hi_1 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) *
     (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * (phase t ξ * 𝓕 (h (τ t)) ξ) +
      phase t ξ * ((-Complex.I / ((16 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ)) * 𝓕 (pcQuintic (τ t) (h (τ t))) ξ))) volume :=
  (integrable_w4_inv.const_mul (4 * Real.pi ^ 2 * CF6 + CQ6 / (16 * Real.pi ^ 2 * T₀ ^ 2))).mono' hc_F'.aestronglyMeasurable
   (Eventually.of_forall fun ξ => by rw [norm_mul, Circle.norm_coe, one_mul]; exact hdom_pt t ht ξ)
 have hi_2 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (phase t ξ * 𝓕 (h (τ t)) ξ))) volume := by
  have hc : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (phase t ξ * 𝓕 (h (τ t)) ξ))) :=
   ((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul
    (((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))).neg).mul
     (((continuous_phase.comp ((continuous_const (y := t)).prodMk continuous_id)).congr fun _ => rfl).mul (hF_c_at t ht)))
  refine (integrable_w4_inv.const_mul (4 * Real.pi ^ 2 * CF6)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, norm_phase, one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hw2 : ‖ξ‖ ^ 2 ≤ w 2 ξ := by unfold w; nlinarith [norm_nonneg ξ]
  have h42 : w 4 ξ * w 2 ξ = w 6 ξ := by unfold w; rw [← pow_add]
  have hb : w 4 ξ * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (h (τ t)) ξ‖) ≤ 4 * Real.pi ^ 2 * CF6 := by
   calc w 4 ξ * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (h (τ t)) ξ‖)
     = 4 * Real.pi ^ 2 * (w 4 ξ * ‖ξ‖ ^ 2 * ‖𝓕 (h (τ t)) ξ‖) := by ring
    _ ≤ 4 * Real.pi ^ 2 * (w 4 ξ * w 2 ξ * ‖𝓕 (h (τ t)) ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 (w_nonneg 4 ξ)) (norm_nonneg _)) (by positivity)
    _ = 4 * Real.pi ^ 2 * (w 6 ξ * ‖𝓕 (h (τ t)) ξ‖) := by rw [h42]
    _ ≤ 4 * Real.pi ^ 2 * CF6 := mul_le_mul_of_nonneg_left (hCF6 (τ t) (hτ_icc t ht) ξ) (by positivity)
  rw [mul_comm (4 * Real.pi ^ 2 * CF6), ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 ξ)).mpr (by linarith)
 rw [hdt_u.deriv, hlap_u, ← integral_const_mul, ← integral_add (hi_1.const_mul Complex.I) hi_2]
 have hcancel : ∫ ξ : R3, (Complex.I * ((Real.fourierChar (inner ℝ ξ x) : ℂ) *
     (((-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * (phase t ξ * 𝓕 (h (τ t)) ξ) +
      phase t ξ * ((-Complex.I / ((16 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ)) * 𝓕 (pcQuintic (τ t) (h (τ t))) ξ))) +
     (Real.fourierChar (inner ℝ ξ x) : ℂ) * (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (phase t ξ * 𝓕 (h (τ t)) ξ))) =
   (1 / ((16 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ)) * Ufree t (pcQuintic (τ t) (h (τ t))) x := by
  unfold Ufree; rw [fourierInv_apply_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only; rw [phase_eq_Ufree_exp]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (((Real.fourierChar (inner ℝ ξ x) : ℂ) * (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
    Complex.exp (((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * 𝓕 (h (τ t)) ξ) -
    ((Real.fourierChar (inner ℝ ξ x) : ℂ) * Complex.exp (((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) *
    𝓕 (pcQuintic (τ t) (h (τ t))) ξ / ((16 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ))) * hi2
 rw [hcancel]
 obtain ⟨fq, hfq⟩ := hasIterPdr_to_schwartz hpc_pdr (hτ_icc t ht)
 rw [← hfq, schrod_eq_chirp_fourier fq (hT₀_pos.trans ht) x, hfq]
 have hpc_eq : Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (pcQuintic (τ t) (h (τ t))) =
   fun y => ((256 * Real.pi ^ 4 * (τ t) ^ 4 : ℝ) : ℂ) * Mphase (τ t) (quinticFreq (τ t) (h (τ t))) y := funext fun y => by
  dsimp only [Mphase, pcQuintic, τ]; ring
 rw [hpc_eq, fourier_apply_eq]
 have hpull : ∫ y : R3, (Real.fourierChar (-inner ℝ y ((1 / (4 * Real.pi * t)) • x)) : ℂ) *
     (((256 * Real.pi ^ 4 * (τ t) ^ 4 : ℝ) : ℂ) * Mphase (τ t) (quinticFreq (τ t) (h (τ t))) y) =
   ((256 * Real.pi ^ 4 * (τ t) ^ 4 : ℝ) : ℂ) * 𝓕 (Mphase (τ t) (quinticFreq (τ t) (h (τ t)))) ((1 / (4 * Real.pi * t)) • x) := by
  rw [fourier_apply_eq, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; ring)
 rw [hpull, fourier_quinticFreq (hh_rd.integrable (hτ_icc t ht))]
 have ht_pos : 0 < t := hT₀_pos.trans ht
 have hnorm_u4 : ((‖u t x‖ ^ 4 : ℝ) : ℂ) =
   (((4 * Real.pi * t) ^ 6 : ℝ) : ℂ)⁻¹ * ((‖𝓕 (Mphase (τ t) (h (τ t))) ((1 / (4 * Real.pi * t)) • x)‖ ^ 4 : ℝ) : ℂ) := by
  have h1 : ‖u t x‖ = (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * ‖𝓕 (Mphase (τ t) (h (τ t))) ((1 / (4 * Real.pi * t)) • x)‖ := by
   dsimp only [u]
   rw [norm_mul, norm_mul, norm_mul, norm_c0_schrod, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), norm_phase, mul_one]
  rw [h1, mul_pow, ← Real.rpow_natCast ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ))) 4, ← Real.rpow_mul (by positivity)]
  have hexp : -(3 / 2 : ℝ) * (4 : ℕ) = -((6 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]; push_cast; rfl
 rw [hnorm_u4]; dsimp only [u, τ]
 have hscalar : (1 / ((16 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ)) * ((256 * Real.pi ^ 4 * (-(1 / (16 * Real.pi ^ 2 * t))) ^ 4 : ℝ) : ℂ) =
   (((4 * Real.pi * t) ^ 6 : ℝ) : ℂ)⁻¹ := by
  push_cast
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  field_simp [hpi_ne, ht_ne]; ring
 calc (1 / ((16 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ)) *
     (c0_schrod * (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * phase (-(1 / (16 * Real.pi ^ 2 * t))) x *
       (((256 * Real.pi ^ 4 * (-(1 / (16 * Real.pi ^ 2 * t))) ^ 4 : ℝ) : ℂ) *
         (((‖𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (h (-(1 / (16 * Real.pi ^ 2 * t))))) ((1 / (4 * Real.pi * t)) • x)‖ ^ 4 : ℝ) : ℂ) *
           𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (h (-(1 / (16 * Real.pi ^ 2 * t))))) ((1 / (4 * Real.pi * t)) • x))))
   = ((1 / ((16 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ)) * ((256 * Real.pi ^ 4 * (-(1 / (16 * Real.pi ^ 2 * t))) ^ 4 : ℝ) : ℂ)) *
     ((‖𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (h (-(1 / (16 * Real.pi ^ 2 * t))))) ((1 / (4 * Real.pi * t)) • x)‖ ^ 4 : ℝ) : ℂ) *
     (c0_schrod * (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * phase (-(1 / (16 * Real.pi ^ 2 * t))) x *
       𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (h (-(1 / (16 * Real.pi ^ 2 * t))))) ((1 / (4 * Real.pi * t)) • x)) := by ring
  _ = _ := by rw [hscalar]

-- Helper 2 for tail_solution_exists: LocalSchwartzSolution on every [a, b] ⊆ [2 T₀, ∞)
lemma tail_local_sol {L R : ℝ} (hL_pos : 0 < L) (hR_pos : 0 < R)
  {h : ℝ → R3 → ℂ} (hh_rd : RapidDecay L h) (hh_pdr : ∀ m : ℕ, HasIterPdr L m h)
  (hh_L1 : ∀ t ∈ Icc (-L) L, ∫ y : R3, ‖h t y‖ ≤ 2 * R)
  (u : ℝ → R3 → ℂ)
  (hu_def : ∀ t x, u t x = c0_schrod * (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
    phase (-(1 / (16 * Real.pi ^ 2 * t))) x * 𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (h (-(1 / (16 * Real.pi ^ 2 * t))))) ((1 / (4 * Real.pi * t)) • x))
  (hu_eq_U : ∀ t : ℝ, 1 / (16 * Real.pi ^ 2 * L) < t → ∀ x : R3, u t x = Ufree t (h (-(1 / (16 * Real.pi ^ 2 * t)))) x)
  (hu_smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi (1 / (16 * Real.pi ^ 2 * L)) ×ˢ univ))
  (hu_schwartz : ∀ t : ℝ, 1 / (16 * Real.pi ^ 2 * L) < t → ∃ f : SchwartzMap R3 ℂ, u t = f)
  (hu_pde : ∀ t : ℝ, 1 / (16 * Real.pi ^ 2 * L) < t → ∀ x : R3, Complex.I * deriv (fun r => u r x) t + Δ (u t) x = ((‖u t x‖ ^ 4 : ℝ) : ℂ) * u t x)
  (a b : ℝ) (ha : 2 * (1 / (16 * Real.pi ^ 2 * L)) ≤ a) (hab : a < b) :
  ∃ s : LocalSchwartzSolution ((b - a) / 2), ∀ t ∈ Icc a b, ∀ x : R3, s.u (t - (a + b) / 2) x = u t x := by
 set T₀ : ℝ := 1 / (16 * Real.pi ^ 2 * L)
 have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
 let τ : ℝ → ℝ := fun t => -(1 / (16 * Real.pi ^ 2 * t))
 have hτ_icc : ∀ t : ℝ, T₀ < t → τ t ∈ Icc (-L) L := fun t ht => by
  have ht_pos : 0 < t := hT₀_pos.trans ht
  have h1 : 1 / (16 * Real.pi ^ 2 * t) < L := by
   rw [div_lt_iff₀ (by positivity)]
   have h2 : 1 = 16 * Real.pi ^ 2 * L * T₀ := by dsimp only [T₀]; field_simp [Real.pi_pos.ne', hL_pos.ne']
   nlinarith [Real.pi_pos]
  exact ⟨by dsimp only [τ]; linarith, (neg_lt_zero.mpr (by positivity)).le.trans hL_pos.le⟩
 set m : ℝ := (a + b) / 2
 set l : ℝ := (b - a) / 2
 have hl_pos : 0 < l := by dsimp only [l]; linarith
 have hshift_gt : ∀ r ∈ Icc (-l) l, T₀ < r + m := fun r hr => by dsimp only [m, l] at hr ⊢; linarith [hr.1]
 let us : ℝ → R3 → ℂ := fun r x => u (r + m) x
 have hus_sm : ContDiffOn ℝ ∞ (Function.uncurry us) (Icc (-l) l ×ˢ univ) :=
  hu_smooth.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn fun p hp => ⟨hshift_gt p.1 hp.1, trivial⟩
 have hus_schw : ∀ r ∈ Icc (-l) l, ∃ f : SchwartzMap R3 ℂ, us r = f := fun r hr => hu_schwartz (r + m) (hshift_gt r hr)
 have hus_L10 : IntegrableOn (fun r : ℝ => ∫ x : R3, ‖us r x‖ ^ 10) (Icc (-l) l) volume := by
  obtain ⟨C4_h, hC4_h_nn, hC4_h⟩ := hh_rd.2 4
  have hL2_bd : ∀ t : ℝ, T₀ < t → ∫ x : R3, ‖u t x‖ ^ 2 ≤ C4_h ^ 2 * I₄ := fun t ht => by
   obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc t ht)
   have heq : (fun x : R3 => ‖u t x‖ ^ 2) = fun x => ‖Ufree t (fh : R3 → ℂ) x‖ ^ 2 := funext fun x => by rw [hu_eq_U t ht x, hfh]
   rw [heq, schwartz_Ufree_L2_eq fh t]
   calc ∫ y : R3, ‖(fh : R3 → ℂ) y‖ ^ 2
    _ ≤ ∫ y : R3, C4_h ^ 2 * (w 4 y)⁻¹ := by
       refine integral_mono (fh.memLp 2 volume).norm.integrable_sq (integrable_w4_inv.const_mul _) fun y => ?_
       have h1 : ‖(fh : R3 → ℂ) y‖ ≤ C4_h * (w 4 y)⁻¹ := by
        have h2 := hC4_h (τ t) (hτ_icc t ht) y; rw [← hfh] at h2
        rw [mul_comm C4_h, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 y)).mpr (by linarith)
       have h3 : ((w 4 y)⁻¹) ^ 2 ≤ (w 4 y)⁻¹ := by have := inv_le_one_of_one_le₀ (w_ge_one 4 y); nlinarith [inv_nonneg.mpr (w_nonneg 4 y)]
       calc ‖(fh : R3 → ℂ) y‖ ^ 2 ≤ (C4_h * (w 4 y)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C4_h ^ 2 * ((w 4 y)⁻¹) ^ 2 := by ring
        _ ≤ C4_h ^ 2 * (w 4 y)⁻¹ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = C4_h ^ 2 * I₄ := integral_const_mul _ _
  have hLinf_bd : ∀ t : ℝ, T₀ < t → ∀ x : R3, ‖u t x‖ ≤ (4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * (2 * R) := fun t ht x => by
   rw [hu_def t x]
   rw [norm_mul, norm_mul, norm_mul, norm_c0_schrod, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by have := hT₀_pos.trans ht; positivity) _), norm_phase, mul_one]
   have h1 : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
   have h2 : ‖𝓕 (Mphase (τ t) (h (τ t))) ((1 / (4 * Real.pi * t)) • x)‖ ≤ 2 * R := by
    rw [fourier_apply_eq]
    calc ‖∫ y : R3, (Real.fourierChar (-inner ℝ y ((1 / (4 * Real.pi * t)) • x)) : ℂ) * Mphase (τ t) (h (τ t)) y‖
      ≤ ∫ y : R3, ‖(Real.fourierChar (-inner ℝ y ((1 / (4 * Real.pi * t)) • x)) : ℂ) * Mphase (τ t) (h (τ t)) y‖ := norm_integral_le_integral_norm _
     _ = ∫ y : R3, ‖h (τ t) y‖ := integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [norm_mul, Circle.norm_coe, one_mul, norm_Mphase])
     _ ≤ 2 * R := hh_L1 (τ t) (hτ_icc t ht)
   exact mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_pos_of_pos (by positivity) _).le
  set M10 : ℝ := ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * (2 * R)) ^ 8 * (C4_h ^ 2 * I₄)
  have hmeas : AEStronglyMeasurable (fun r : ℝ => ∫ x : R3, ‖us r x‖ ^ 10) (volume.restrict (Icc (-l) l)) := by
   have hjoint : AEStronglyMeasurable (fun p : ℝ × R3 => ‖us p.1 p.2‖ ^ 10) ((volume.restrict (Icc (-l) l)).prod volume) := by
    have hm := ((hus_sm.continuousOn.norm.pow 10)).aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure R3)) (measurableSet_Icc.prod MeasurableSet.univ)
    rwa [← Measure.restrict_prod_eq_prod_univ] at hm
   exact hjoint.integral_prod_right'
  refine (integrableOn_const (C := M10) (by simp)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 10)]
  obtain ⟨f_r, hf_r⟩ := hus_schw r hr
  have hi10 : Integrable (fun x : R3 => ‖us r x‖ ^ 10) volume := by rw [hf_r]; exact (f_r.memLp 10 volume).integrable_norm_pow (by norm_num)
  have hi2 : Integrable (fun x : R3 => ‖us r x‖ ^ 2) volume := by rw [hf_r]; exact (f_r.memLp 2 volume).norm.integrable_sq
  calc ∫ x : R3, ‖us r x‖ ^ 10
   _ ≤ ∫ x : R3, ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * (2 * R)) ^ 8 * ‖us r x‖ ^ 2 := by
      refine integral_mono hi10 (hi2.const_mul _) fun x => ?_
      have h8 := pow_le_pow_left₀ (norm_nonneg _) (hLinf_bd (r + m) (hshift_gt r hr) x) 8
      calc ‖us r x‖ ^ 10 = ‖us r x‖ ^ 8 * ‖us r x‖ ^ 2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
   _ = ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * (2 * R)) ^ 8 * ∫ x : R3, ‖us r x‖ ^ 2 := integral_const_mul _ _
   _ ≤ M10 := mul_le_mul_of_nonneg_left (hL2_bd (r + m) (hshift_gt r hr)) (by positivity)
 have hus_C0H1 : ∃ wC : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ r ∈ Icc (-l) l, ∀ᵐ x : R3, fderiv ℝ (us r) x = wC r x := by
  let cl : ℝ → ℝ := fun r => max (-l) (min l r)
  have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ r : ℝ, cl r ∈ Icc (-l) l := fun r => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_eq : ∀ r ∈ Icc (-l) l, cl r = r := fun r hr => by dsimp only [cl]; rw [min_eq_right hr.2, max_eq_right hr.1]
  let Pj : Fin 3 → ℝ → R3 → ℂ := fun j r y => pdr j (h (τ (cl r + m))) y
  have hPj_mem2 : ∀ (j : Fin 3) (r : ℝ), MemLp (Pj j r) 2 volume := fun j r => by
   obtain ⟨f, hf⟩ := hasIterPdr_to_schwartz (fun n => ((hh_pdr (n + 1)).2 j).2) (hτ_icc (cl r + m) (hshift_gt (cl r) (hcl_mem r)))
   dsimp only [Pj]; rw [← hf]; exact f.memLp 2 volume
  have hPj_cont : ∀ j : Fin 3, Continuous (fun r : ℝ => (hPj_mem2 j r).toLp (Pj j r)) := fun j => by
   rw [Metric.continuous_iff]
   intro r₀ ε hε
   by_contra hnot; push Not at hnot
   choose rn hrn_d hrn_ge using fun n : ℕ => hnot (1 / ((n : ℝ) + 1)) (by positivity)
   have hrn_tend : Tendsto rn atTop (𝓝 r₀) := Metric.tendsto_atTop.mpr fun η hη => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    exact ⟨N, fun n hn => (hrn_d n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)⟩
   obtain ⟨B4, hB4_nn, hB4⟩ := ((hh_pdr 1).2 j).2.rapidDecay.2 4
   have htend_sq : Tendsto (fun n => ∫ y : R3, ‖Pj j (rn n) y - Pj j r₀ y‖ ^ 2) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _y : R3, (0 : ℝ) from by simp]
    refine tendsto_integral_of_dominated_convergence (fun y => 4 * B4 ^ 2 * (w 4 y)⁻¹)
     (fun n => ((hPj_mem2 j (rn n)).sub (hPj_mem2 j r₀)).norm.integrable_sq.1) (integrable_w4_inv.const_mul _)
     (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hbd : ∀ r : ℝ, ‖Pj j r y‖ ≤ B4 * (w 4 y)⁻¹ := fun r => by
       have h1 := hB4 (τ (cl r + m)) (hτ_icc (cl r + m) (hshift_gt (cl r) (hcl_mem r))) y
       rw [mul_comm B4, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 y)).mpr (by linarith)
      have htri : ‖Pj j (rn n) y - Pj j r₀ y‖ ≤ 2 * B4 * (w 4 y)⁻¹ := (norm_sub_le _ _).trans (by linarith [hbd (rn n), hbd r₀])
      have h3 : ((w 4 y)⁻¹) ^ 2 ≤ (w 4 y)⁻¹ := by have := inv_le_one_of_one_le₀ (w_ge_one 4 y); nlinarith [inv_nonneg.mpr (w_nonneg 4 y)]
      calc ‖Pj j (rn n) y - Pj j r₀ y‖ ^ 2 ≤ (2 * B4 * (w 4 y)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
       _ = 4 * B4 ^ 2 * ((w 4 y)⁻¹) ^ 2 := by ring
       _ ≤ 4 * B4 ^ 2 * (w 4 y)⁻¹ := mul_le_mul_of_nonneg_left h3 (by positivity)
    · have hτ_c : Continuous (fun r : ℝ => τ (cl r + m)) :=
       (continuous_const.div (continuous_const.mul (hcl_c.add continuous_const))
        (fun r => by have hpos : 0 < cl r + m := hT₀_pos.trans (hshift_gt (cl r) (hcl_mem r)); exact mul_ne_zero (by positivity) hpos.ne')).neg
      have hc_s : ContinuousOn (fun s : ℝ => pdr j (h s) y) (Icc (-L) L) :=
       (((hh_pdr 1).2 j).2.rapidDecay.1.comp (continuousOn_id.prodMk (continuousOn_const (c := y))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl
      have hP_t : Tendsto (fun n => Pj j (rn n) y) atTop (𝓝 (Pj j r₀ y)) :=
       (hc_s (τ (cl r₀ + m)) (hτ_icc (cl r₀ + m) (hshift_gt (cl r₀) (hcl_mem r₀)))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((hτ_c.tendsto r₀).comp hrn_tend)
         (Eventually.of_forall fun n => hτ_icc (cl (rn n) + m) (hshift_gt (cl (rn n)) (hcl_mem (rn n)))))
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using ((hP_t.sub (tendsto_const_nhds (x := Pj j r₀ y))).norm).pow 2
   have hdist_sq : ∀ n : ℕ, ε ^ 2 ≤ ∫ y : R3, ‖Pj j (rn n) y - Pj j r₀ y‖ ^ 2 := fun n => by
    have h1 : dist ((hPj_mem2 j (rn n)).toLp _) ((hPj_mem2 j r₀).toLp _) ^ 2 = ∫ y : R3, ‖Pj j (rn n) y - Pj j r₀ y‖ ^ 2 := by
     rw [dist_eq_norm]
     have h2 : ENNReal.ofReal (‖(hPj_mem2 j (rn n)).toLp _ - (hPj_mem2 j r₀).toLp _‖ ^ 2) = ENNReal.ofReal (∫ y : R3, ‖Pj j (rn n) y - Pj j r₀ y‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (show Integrable (fun y : R3 => ‖Pj j (rn n) y - Pj j r₀ y‖ ^ 2) volume from ((hPj_mem2 j (rn n)).sub (hPj_mem2 j r₀)).norm.integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _),
       Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
       eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hPj_mem2 j (rn n)).toLp _) ((hPj_mem2 j r₀).toLp _), (hPj_mem2 j (rn n)).coeFn_toLp, (hPj_mem2 j r₀).coeFn_toLp] with y hsub h1' h2'
      rw [hsub, Pi.sub_apply, h1', h2', ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
     exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).mp h2
    rw [← h1]; exact pow_le_pow_left₀ hε.le (hrn_ge n) 2
   have hle0 : ε ^ 2 ≤ 0 := ge_of_tendsto htend_sq (Eventually.of_forall hdist_sq)
   nlinarith [sq_pos_of_pos hε]
  let Fj : Fin 3 → ℝ → R3 → ℂ := fun j r ξ => phase (cl r + m) ξ * 𝓕 (Pj j r) ξ
  have hFj_mem2 : ∀ (j : Fin 3) (r : ℝ), MemLp (Fj j r) 2 volume := fun j r => by
   obtain ⟨f, hf⟩ := hasIterPdr_to_schwartz (fun n => ((hh_pdr (n + 1)).2 j).2) (hτ_icc (cl r + m) (hshift_gt (cl r) (hcl_mem r)))
   have h1 : MemLp (𝓕 (Pj j r)) 2 volume := by
    dsimp only [Pj]; rw [← hf, show 𝓕 (f : R3 → ℂ) = (𝓕 f : SchwartzMap R3 ℂ) from funext fun z => (congrFun (SchwartzMap.fourier_coe f) z).symm]
    exact (𝓕 f).memLp 2 volume
   refine h1.mono ((((continuous_phase.comp ((continuous_const (y := cl r + m)).prodMk continuous_id)).congr fun _ => rfl).aestronglyMeasurable).mul h1.1) (Eventually.of_forall fun ξ => ?_)
   dsimp only [Fj]; rw [norm_mul, norm_phase, one_mul]
  have hFj_cont : ∀ j : Fin 3, Continuous (fun r : ℝ => (hFj_mem2 j r).toLp (Fj j r)) := fun j => by
   rw [Metric.continuous_iff]
   intro r₀ ε hε
   obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.mp (hPj_cont j) r₀ (ε / 2) (by positivity)
   have hph_cont : ∃ δ₂ > (0 : ℝ), ∀ r : ℝ, dist r r₀ < δ₂ →
     Real.sqrt (∫ ξ : R3, ‖(phase (cl r + m) ξ - phase (cl r₀ + m) ξ) * 𝓕 (Pj j r₀) ξ‖ ^ 2) < ε / 2 := by
    by_contra hnot; push Not at hnot
    choose rn hrn_d hrn_ge using fun n : ℕ => hnot (1 / ((n : ℝ) + 1)) (by positivity)
    have hrn_tend : Tendsto rn atTop (𝓝 r₀) := Metric.tendsto_atTop.mpr fun η hη => by
     obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
     exact ⟨N, fun n hn => (hrn_d n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN)⟩
    obtain ⟨f0, hf0⟩ := hasIterPdr_to_schwartz (fun n => ((hh_pdr (n + 1)).2 j).2) (hτ_icc (cl r₀ + m) (hshift_gt (cl r₀) (hcl_mem r₀)))
    have hF0_sq : Integrable (fun ξ : R3 => 4 * ‖𝓕 (Pj j r₀) ξ‖ ^ 2) volume := by
     have heq : (fun ξ : R3 => ‖𝓕 (Pj j r₀) ξ‖ ^ 2) = fun ξ => ‖(𝓕 f0 : SchwartzMap R3 ℂ) ξ‖ ^ 2 := funext fun ξ => by
      dsimp only [Pj]; rw [← hf0, SchwartzMap.fourier_coe]
     rw [show (fun ξ : R3 => 4 * ‖𝓕 (Pj j r₀) ξ‖ ^ 2) = fun ξ => 4 * ‖(𝓕 f0 : SchwartzMap R3 ℂ) ξ‖ ^ 2 from funext fun ξ => by rw [congrFun heq ξ]]
     exact ((𝓕 f0).memLp 2 volume).norm.integrable_sq.const_mul 4
    have htend0 : Tendsto (fun n => ∫ ξ : R3, ‖(phase (cl (rn n) + m) ξ - phase (cl r₀ + m) ξ) * 𝓕 (Pj j r₀) ξ‖ ^ 2) atTop (𝓝 0) := by
     rw [show (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) from by simp]
     refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖𝓕 (Pj j r₀) ξ‖ ^ 2) (fun n => ?_) hF0_sq
      (fun n => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
     · have hFc0 : Continuous (𝓕 (Pj j r₀)) := by
        dsimp only [Pj]; rw [← hf0, show 𝓕 (f0 : R3 → ℂ) = (𝓕 f0 : SchwartzMap R3 ℂ) from funext fun z => (congrFun (SchwartzMap.fourier_coe f0) z).symm]
        exact (𝓕 f0).continuous
       exact (((((continuous_phase.comp ((continuous_const (y := cl (rn n) + m)).prodMk continuous_id)).congr fun _ => rfl).sub
        ((continuous_phase.comp ((continuous_const (y := cl r₀ + m)).prodMk continuous_id)).congr fun _ => rfl)).mul hFc0).norm.pow 2).aestronglyMeasurable
     · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
       have hph2 : ‖phase (cl (rn n) + m) ξ - phase (cl r₀ + m) ξ‖ ^ 2 ≤ 4 := by
        have h1 : ‖phase (cl (rn n) + m) ξ - phase (cl r₀ + m) ξ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_phase, norm_phase]; norm_num)
        calc _ ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
         _ = 4 := by norm_num
       exact mul_le_mul_of_nonneg_right hph2 (sq_nonneg _)
     · have hpc : Continuous (fun r : ℝ => phase (cl r + m) ξ) :=
        (continuous_phase.comp ((hcl_c.add continuous_const).prodMk continuous_const)).congr fun _ => rfl
       have hpt := (hpc.tendsto r₀).comp hrn_tend
       simpa only [Function.comp_def, sub_self, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using (((hpt.sub (tendsto_const_nhds (x := phase (cl r₀ + m) ξ))).mul_const (𝓕 (Pj j r₀) ξ)).norm).pow 2
    have hge_sq : ∀ n : ℕ, (ε / 2) ^ 2 ≤ ∫ ξ : R3, ‖(phase (cl (rn n) + m) ξ - phase (cl r₀ + m) ξ) * 𝓕 (Pj j r₀) ξ‖ ^ 2 := fun n => by
     have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ ε / 2) (hrn_ge n) 2
     rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h1
    have hle0 : (ε / 2) ^ 2 ≤ 0 := ge_of_tendsto htend0 (Eventually.of_forall hge_sq)
    nlinarith [sq_pos_of_pos (show 0 < ε / 2 by positivity)]
   obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hph_cont
   refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun r hr => ?_⟩
   have hr1 : dist r r₀ < δ₁ := lt_of_lt_of_le hr (min_le_left _ _)
   have hr2 : dist r r₀ < δ₂ := lt_of_lt_of_le hr (min_le_right _ _)
   let mid : R3 → ℂ := fun ξ => phase (cl r + m) ξ * 𝓕 (Pj j r₀) ξ
   have hmid_mem : MemLp mid 2 volume := by
    obtain ⟨f0, hf0⟩ := hasIterPdr_to_schwartz (fun n => ((hh_pdr (n + 1)).2 j).2) (hτ_icc (cl r₀ + m) (hshift_gt (cl r₀) (hcl_mem r₀)))
    have h1 : MemLp (𝓕 (Pj j r₀)) 2 volume := by
     dsimp only [Pj]; rw [← hf0, show 𝓕 (f0 : R3 → ℂ) = (𝓕 f0 : SchwartzMap R3 ℂ) from funext fun z => (congrFun (SchwartzMap.fourier_coe f0) z).symm]
     exact (𝓕 f0).memLp 2 volume
    refine h1.mono ((((continuous_phase.comp ((continuous_const (y := cl r + m)).prodMk continuous_id)).congr fun _ => rfl).aestronglyMeasurable).mul h1.1) (Eventually.of_forall fun ξ => ?_)
    dsimp only [mid]; rw [norm_mul, norm_phase, one_mul]
   have hL2_eq_sq : ∀ {A B : R3 → ℂ} (hA : MemLp A 2 volume) (hB : MemLp B 2 volume),
     dist (hA.toLp A) (hB.toLp B) = Real.sqrt (∫ ξ : R3, ‖A ξ - B ξ‖ ^ 2) := fun {A B} hA hB => by
    have hsq : dist (hA.toLp A) (hB.toLp B) ^ 2 = ∫ ξ : R3, ‖A ξ - B ξ‖ ^ 2 := by
     rw [dist_eq_norm]
     have h2 : ENNReal.ofReal (‖hA.toLp A - hB.toLp B‖ ^ 2) = ENNReal.ofReal (∫ ξ : R3, ‖A ξ - B ξ‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (show Integrable (fun ξ : R3 => ‖A ξ - B ξ‖ ^ 2) volume from (hA.sub hB).norm.integrable_sq) (Eventually.of_forall fun _ => sq_nonneg _),
       Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
       eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hA.toLp A) (hB.toLp B), hA.coeFn_toLp, hB.coeFn_toLp] with ξ hsub h1' h2'
      rw [hsub, Pi.sub_apply, h1', h2', ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
     exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).mp h2
    rw [← hsq, Real.sqrt_sq dist_nonneg]
   have hd1 : dist ((hFj_mem2 j r).toLp _) (hmid_mem.toLp _) < ε / 2 := by
    rw [hL2_eq_sq]
    have heq1 : ∫ ξ : R3, ‖Fj j r ξ - mid ξ‖ ^ 2 = ∫ y : R3, ‖Pj j r y - Pj j r₀ y‖ ^ 2 := by
     obtain ⟨fr, hfr⟩ := hasIterPdr_to_schwartz (fun n => ((hh_pdr (n + 1)).2 j).2) (hτ_icc (cl r + m) (hshift_gt (cl r) (hcl_mem r)))
     obtain ⟨f0, hf0⟩ := hasIterPdr_to_schwartz (fun n => ((hh_pdr (n + 1)).2 j).2) (hτ_icc (cl r₀ + m) (hshift_gt (cl r₀) (hcl_mem r₀)))
     have hpl : ∫ ξ : R3, ‖𝓕 ((fr - f0 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 = ∫ y : R3, ‖((fr - f0 : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 2 := by
      have h1 := SchwartzMap.toLp_fourierInv_eq (𝓕 (fr - f0))
      rw [FourierPair.fourierInv_fourier_eq (fr - f0)] at h1
      have hiso : ‖(fr - f0).toLp 2 volume‖ = ‖(𝓕 (fr - f0)).toLp 2 volume‖ := by rw [← h1]; exact (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map _
      rw [schwartz_L2_norm_sq (fr - f0), hiso, ← schwartz_L2_norm_sq (𝓕 (fr - f0))]
      exact integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [SchwartzMap.fourier_coe])
     have hFsub : ∀ ξ : R3, 𝓕 (Pj j r) ξ - 𝓕 (Pj j r₀) ξ = 𝓕 ((fr - f0 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ := fun ξ => by
      have h1 : 𝓕 (Pj j r) ξ = (𝓕 fr : SchwartzMap R3 ℂ) ξ := by dsimp only [Pj]; rw [← hfr, SchwartzMap.fourier_coe]
      have h2 : 𝓕 (Pj j r₀) ξ = (𝓕 f0 : SchwartzMap R3 ℂ) ξ := by dsimp only [Pj]; rw [← hf0, SchwartzMap.fourier_coe]
      have h3 : 𝓕 ((fr - f0 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = (𝓕 (fr - f0) : SchwartzMap R3 ℂ) ξ := by rw [SchwartzMap.fourier_coe]
      rw [h1, h2, h3]
      exact (congrFun (congrArg DFunLike.coe ((SchwartzMap.fourierTransformCLM ℂ : SchwartzMap R3 ℂ →L[ℂ] SchwartzMap R3 ℂ).map_sub fr f0)) ξ).symm
     calc ∫ ξ : R3, ‖Fj j r ξ - mid ξ‖ ^ 2
      _ = ∫ ξ : R3, ‖𝓕 ((fr - f0 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
         refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
         dsimp only [Fj, mid]; rw [← mul_sub, norm_mul, norm_phase, one_mul, hFsub ξ]
      _ = ∫ y : R3, ‖((fr - f0 : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 2 := hpl
      _ = ∫ y : R3, ‖Pj j r y - Pj j r₀ y‖ ^ 2 := integral_congr_ae (Eventually.of_forall fun y => by change ‖fr y - f0 y‖ ^ 2 = _; dsimp only [Pj]; rw [hfr, hf0])
    rw [heq1, ← hL2_eq_sq (hPj_mem2 j r) (hPj_mem2 j r₀)]
    exact hδ₁ r hr1
   have hd2 : dist (hmid_mem.toLp _) ((hFj_mem2 j r₀).toLp _) < ε / 2 := by
    rw [hL2_eq_sq]
    have heq2 : ∫ ξ : R3, ‖mid ξ - Fj j r₀ ξ‖ ^ 2 = ∫ ξ : R3, ‖(phase (cl r + m) ξ - phase (cl r₀ + m) ξ) * 𝓕 (Pj j r₀) ξ‖ ^ 2 :=
     integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only [mid, Fj]; rw [← sub_mul])
    rw [heq2]; exact hδ₂ r hr2
   exact (dist_triangle _ (hmid_mem.toLp _) _).trans_lt (by linarith)
  let dj : Fin 3 → ℝ → Lp ℂ 2 (volume : Measure R3) := fun j r => (Lp.fourierTransformₗᵢ R3 ℂ).symm ((hFj_mem2 j r).toLp (Fj j r))
  have hdj_cont : ∀ j : Fin 3, Continuous (dj j) := fun j => (Lp.fourierTransformₗᵢ R3 ℂ).symm.continuous.comp (hFj_cont j)
  let liftJ : Fin 3 → (Lp ℂ 2 (volume : Measure R3)) →L[ℝ] (R3 →₂[volume] R3 →L[ℝ] ℂ) :=
   fun j => (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj j)).compLpL 2 volume
  let wFun : ℝ → (R3 →₂[volume] R3 →L[ℝ] ℂ) := fun r => ∑ j : Fin 3, liftJ j (dj j r)
  have hw_cont : Continuous wFun := continuous_finsetSum Finset.univ fun j _ => (liftJ j).continuous.comp (hdj_cont j)
  refine ⟨⟨wFun, hw_cont⟩, fun r hr => ?_⟩
  have hdj_ae : ∀ j : Fin 3, ∀ᵐ x : R3, (dj j r : R3 → ℂ) x = fderiv ℝ (us r) x (e3 j) := fun j => by
   obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc (r + m) (hshift_gt r hr))
   let dfh : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ fh)
   have hM_pdr : ∀ n : ℕ, HasIterPdr (|r + m| + 1) n (fun s ξ => phase s ξ * 𝓕 (dfh : R3 → ℂ) ξ) := fun n =>
    (((HasIterPdr.of_schwartz_const (𝓕 dfh) n).congr_Icc fun _ _ ξ => by rw [SchwartzMap.fourier_coe]).Mphase_sign (by positivity) 1).congr_Icc fun s _ ξ => by rw [one_mul]
   obtain ⟨Gj, hGj⟩ := hasIterPdr_to_schwartz hM_pdr (t := r + m) (abs_le.mp (by linarith))
   have hlp_eq : (hFj_mem2 j r).toLp _ = Gj.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(hFj_mem2 j r).coeFn_toLp, Gj.coeFn_toLp 2 volume] with ξ h1 h2
    rw [h1, h2, hGj]; dsimp only [Fj, Pj]; rw [hcl_eq r hr]
    congr 1
    exact congrArg (fun g : R3 → ℂ => 𝓕 g ξ) (funext fun y => by rw [← hfh, pdr_eq_fderiv_e3 j y]; rfl)
   have hdj_eq : dj j r = (𝓕⁻ Gj).toLp 2 volume := by dsimp only [dj]; rw [hlp_eq, ← SchwartzMap.toLp_fourierInv_eq Gj]; rfl
   rw [hdj_eq]
   filter_upwards [(𝓕⁻ Gj).coeFn_toLp 2 volume] with x hx
   rw [hx, SchwartzMap.fourierInv_coe, hGj]
   have hus_eq : us r = Ufree (r + m) (fh : R3 → ℂ) := funext fun y => by dsimp only [us]; rw [hu_eq_U (r + m) (hshift_gt r hr) y, hfh]
   rw [hus_eq, schwartz_Ufree_fderiv_eq fh (r + m) j x]; unfold Ufree
   exact congrArg (fun g : R3 → ℂ => 𝓕⁻ g x) (funext fun ξ => by rw [phase_eq_Ufree_exp]; rfl)
  have hlift_ae : ∀ j : Fin 3, ∀ᵐ x : R3, (liftJ j (dj j r) : R3 → R3 →L[ℝ] ℂ) x = (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (fderiv ℝ (us r) x (e3 j)) := fun j => by
   filter_upwards [(ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj j)).coeFn_compLp (dj j r), hdj_ae j] with x h1 h2
   change (ContinuousLinearMap.smulRightL ℝ R3 ℂ (EuclideanSpace.proj j)).compLp (dj j r) x = _
   rw [h1, h2]; rfl
  have hsum_ae : ∀ᵐ x : R3, (wFun r : R3 → R3 →L[ℝ] ℂ) x = ∑ j : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (fderiv ℝ (us r) x (e3 j)) := by
   have hw3 : wFun r = (liftJ 0 (dj 0 r) + liftJ 1 (dj 1 r)) + liftJ 2 (dj 2 r) := by dsimp only [wFun]; rw [Fin.sum_univ_three]
   rw [hw3]
   filter_upwards [Lp.coeFn_add (liftJ 0 (dj 0 r) + liftJ 1 (dj 1 r)) (liftJ 2 (dj 2 r)),
    Lp.coeFn_add (liftJ 0 (dj 0 r)) (liftJ 1 (dj 1 r)), hlift_ae 0, hlift_ae 1, hlift_ae 2] with x ha1 ha2 h0 h1 h2
   rw [ha1, Pi.add_apply, ha2, Pi.add_apply, h0, h1, h2, Fin.sum_univ_three]
  filter_upwards [hsum_ae] with x hx
  change fderiv ℝ (us r) x = (wFun r : R3 → R3 →L[ℝ] ℂ) x
  rw [hx]; ext v
  have hv : v = ∑ j : Fin 3, v j • e3 j := by ext i; fin_cases i <;> simp [e3, Fin.sum_univ_three]
  conv_lhs => rw [hv]
  rw [map_sum]; simp only [map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun j _ => ?_; rfl
 have hus_sol : ∀ r ∈ Icc (-l) l, ∀ x : R3, Complex.I * deriv (fun s => us s x) r + Δ (us r) x = ‖us r x‖ ^ 4 * us r x := fun r hr x => by
  have hd : deriv (fun s => us s x) r = deriv (fun s => u s x) (r + m) := deriv_comp_add_const (fun s => u s x) m r
  rw [hd]
  have hp := hu_pde (r + m) (hshift_gt r hr) x
  push_cast at hp; exact hp
 refine ⟨⟨us, hus_sm, hus_schw, hus_L10, hus_C0H1, hus_sol⟩, fun t ht x => ?_⟩
 dsimp only [us, m]; rw [sub_add_cancel]

-- Helper 3 for tail_solution_exists: difference bounds for h(τ t) - φ and its spatial derivatives
lemma tail_diff_w4_bounds (φ : SchwartzMap R3 ℂ) {L : ℝ} (hL_pos : 0 < L)
  {h : ℝ → R3 → ℂ} (hh_rd : RapidDecay L h) (hh_pdr : ∀ m : ℕ, HasIterPdr L m h)
  (hh_eq : ∀ t ∈ Icc (-L) L, ∀ y : R3, h t y = (φ : R3 → ℂ) y - Complex.I * ∫ s in (0 : ℝ)..t, pcQuintic s (h s) y) :
  let T₀ : ℝ := 1 / (16 * Real.pi ^ 2 * L)
  let τ : ℝ → ℝ := fun t => -(1 / (16 * Real.pi ^ 2 * t))
  (∃ C4 ≥ 0, ∀ t : ℝ, T₀ < t → ∀ y : R3, w 4 y * ‖h (τ t) y - (φ : R3 → ℂ) y‖ ≤ C4 * |τ t|) ∧
  (∀ j : Fin 3, ∃ C1 ≥ 0, ∀ t : ℝ, T₀ < t → ∀ y : R3, w 4 y * ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ≤ C1 * |τ t|) := by
 intro T₀ τ
 have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
 have hτ_mem : ∀ t : ℝ, T₀ < t → τ t ∈ Ioo (-L) 0 := fun t ht => by
  have ht_pos : 0 < t := hT₀_pos.trans ht
  have h1 : 1 / (16 * Real.pi ^ 2 * t) < L := by
   rw [div_lt_iff₀ (by positivity)]
   have h2 : 1 = 16 * Real.pi ^ 2 * L * T₀ := by dsimp only [T₀]; field_simp [Real.pi_pos.ne', hL_pos.ne']
   nlinarith [Real.pi_pos]
  exact ⟨by dsimp only [τ]; linarith, by dsimp only [τ]; exact neg_lt_zero.mpr (by positivity)⟩
 have hτ_icc : ∀ t : ℝ, T₀ < t → τ t ∈ Icc (-L) L := fun t ht =>
  ⟨(hτ_mem t ht).1.le, (hτ_mem t ht).2.le.trans hL_pos.le⟩
 have hpc1 : HasIterPdr L 1 (fun r => pcQuintic r (h r)) := pcQuintic_hasIterPdr hL_pos hh_rd hh_pdr 1
 obtain ⟨C4_pc, hC4_pc_nn, hC4_pc⟩ := hpc1.rapidDecay.2 4
 refine ⟨⟨C4_pc, hC4_pc_nn, fun t ht y => ?_⟩, fun j => ?_⟩
 · have hsub : h (τ t) y - (φ : R3 → ℂ) y = -Complex.I * ∫ s in (0 : ℝ)..(τ t), pcQuintic s (h s) y := by
    rw [hh_eq (τ t) (hτ_icc t ht) y]; ring
   rw [hsub, norm_mul, norm_neg, Complex.norm_I, one_mul]
   have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ t)
    (f := fun s => pcQuintic s (h s) y) (C := C4_pc * (w 4 y)⁻¹) fun s hs => by
     have hs_icc := Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ (hτ_icc t ht) (Set.uIoc_subset_uIcc hs)
     have h1 := hC4_pc s hs_icc y
     rw [mul_comm C4_pc, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 y)).mpr (by linarith)
   rw [sub_zero] at hbd
   have hw_ne : w 4 y ≠ 0 := (w_pos 4 y).ne'
   calc w 4 y * ‖∫ s in (0 : ℝ)..(τ t), pcQuintic s (h s) y‖
     ≤ w 4 y * (C4_pc * (w 4 y)⁻¹ * |τ t|) := mul_le_mul_of_nonneg_left hbd (w_nonneg 4 y)
    _ = C4_pc * |τ t| := by field_simp [hw_ne]
 · obtain ⟨C1, hC1_nn, hC1⟩ := (hpc1.2 j).2.rapidDecay.2 4
   refine ⟨C1, hC1_nn, fun t ht y => ?_⟩
   have hpdr_eq : pdr j (h (τ t)) y = pdr j (φ : R3 → ℂ) y - Complex.I * ∫ s in (0 : ℝ)..(τ t), pdr j (pcQuintic s (h s)) y := by
    have hF_rd := hpc1.rapidDecay; have hpF_rd := (hpc1.2 j).2.rapidDecay
    obtain ⟨C_d, _, hCd⟩ := hpF_rd.2 0
    have hIoc_sub : Set.uIoc 0 (τ t) ⊆ Icc (-L) L := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ (hτ_icc t ht))
    have hset : HasDerivAt (fun θ : ℝ => ∫ s in uIoc (0 : ℝ) (τ t), pcQuintic s (h s) (y + θ • e3 j)) (∫ s in uIoc (0 : ℝ) (τ t), pdr j (pcQuintic s (h s)) y) 0 := by
     refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (uIoc 0 (τ t)))
      (F := fun θ s => pcQuintic s (h s) (y + θ • e3 j))
      (F' := fun θ s => pdr j (pcQuintic s (h s)) (y + θ • e3 j))
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun θ => (((hF_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := y + θ • e3 j))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc)
      ((((hF_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := y + (0 : ℝ) • e3 j))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono (Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ (hτ_icc t ht))).integrableOn_Icc.mono_set Set.uIoc_subset_uIcc)
      ((((hpF_rd.1.comp (continuousOn_id.prodMk (continuousOn_const (c := y + (0 : ℝ) • e3 j))) (fun s hs => ⟨hs, trivial⟩)).congr fun _ _ => rfl).mono hIoc_sub).aestronglyMeasurable measurableSet_uIoc)
      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs θ _; simpa only [w, pow_zero, one_mul] using hCd s (hIoc_sub hs) _)
      (integrableOn_const (by simp [Real.volume_uIoc]))
      (by
       filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs θ _
       have hshift : (fun τ' : ℝ => pcQuintic s (h s) (y + τ' • e3 j)) = fun τ' => pcQuintic s (h s) ((y + θ • e3 j) + (τ' - θ) • e3 j) := by ext τ'; congr 1; rw [sub_smul]; abel
       rw [hshift]
       have hd0 : HasDerivAt (fun τ' : ℝ => pcQuintic s (h s) ((y + θ • e3 j) + τ' • e3 j)) (pdr j (pcQuintic s (h s)) (y + θ • e3 j)) (θ - θ) := by
        rw [sub_self]; exact (hpc1.2 j).1 s (hIoc_sub hs) (y + θ • e3 j)
       have hlin : HasDerivAt (fun τ' : ℝ => τ' - θ) 1 θ := (hasDerivAt_id' θ).sub_const θ
       simpa only [Function.comp_def, one_smul] using HasDerivAt.scomp (h := fun τ' : ℝ => τ' - θ) θ hd0 hlin)).2.congr_deriv (by simp only [zero_smul, add_zero])
    have hle : τ t ≤ 0 := (hτ_mem t ht).2.le
    have heq : (fun θ : ℝ => ∫ s in (0 : ℝ)..(τ t), pcQuintic s (h s) (y + θ • e3 j)) = fun θ => -(∫ s in uIoc (0 : ℝ) (τ t), pcQuintic s (h s) (y + θ • e3 j)) :=
     funext fun θ => by rw [intervalIntegral.integral_of_ge hle, Set.uIoc_of_ge hle]
    have hder_int : HasDerivAt (fun θ : ℝ => ∫ s in (0 : ℝ)..(τ t), pcQuintic s (h s) (y + θ • e3 j)) (∫ s in (0 : ℝ)..(τ t), pdr j (pcQuintic s (h s)) y) 0 := by
     rw [heq, intervalIntegral.integral_of_ge hle, ← Set.uIoc_of_ge hle]; exact hset.neg
    have hder_φ : HasDerivAt (fun θ : ℝ => (φ : R3 → ℂ) (y + θ • e3 j)) (pdr j (φ : R3 → ℂ) y) 0 :=
     ((HasIterPdr.of_schwartz_const φ 1).2 j).1 0 ⟨by linarith, hL_pos.le⟩ y
    have hder_h : HasDerivAt (fun θ : ℝ => h (τ t) (y + θ • e3 j)) (pdr j (h (τ t)) y) 0 :=
     ((hh_pdr 1).2 j).1 (τ t) (hτ_icc t ht) y
    have hder_rhs := hder_φ.sub (hder_int.const_mul Complex.I)
    have heq_fn : (fun θ : ℝ => h (τ t) (y + θ • e3 j)) = fun θ => (φ : R3 → ℂ) (y + θ • e3 j) - Complex.I * ∫ s in (0 : ℝ)..(τ t), pcQuintic s (h s) (y + θ • e3 j) :=
     funext fun θ => hh_eq (τ t) (hτ_icc t ht) (y + θ • e3 j)
    rw [heq_fn] at hder_h
    exact hder_h.unique hder_rhs
   rw [hpdr_eq, show (pdr j (φ : R3 → ℂ) y - Complex.I * (∫ s in (0 : ℝ)..(τ t), pdr j (pcQuintic s (h s)) y)) - pdr j (φ : R3 → ℂ) y =
     -Complex.I * (∫ s in (0 : ℝ)..(τ t), pdr j (pcQuintic s (h s)) y) by ring, norm_mul, norm_neg, Complex.norm_I, one_mul]
   have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ t)
    (f := fun s => pdr j (pcQuintic s (h s)) y) (C := C1 * (w 4 y)⁻¹) fun s hs => by
     have hs_icc := Set.uIcc_subset_Icc ⟨by linarith, hL_pos.le⟩ (hτ_icc t ht) (Set.uIoc_subset_uIcc hs)
     have h1 := hC1 s hs_icc y
     rw [mul_comm C1, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 y)).mpr (by linarith)
   rw [sub_zero] at hbd
   have hw_ne : w 4 y ≠ 0 := (w_pos 4 y).ne'
   calc w 4 y * ‖∫ s in (0 : ℝ)..(τ t), pdr j (pcQuintic s (h s)) y‖
     ≤ w 4 y * (C1 * (w 4 y)⁻¹ * |τ t|) := mul_le_mul_of_nonneg_left hbd (w_nonneg 4 y)
    _ = C1 * |τ t| := by field_simp [hw_ne]

-- Helper 4 for tail_solution_exists: energy(u t - Ufree t φ) -> 0
lemma tail_diff_tendsto (φ : SchwartzMap R3 ℂ) {L : ℝ} (hL_pos : 0 < L) (hL_le1 : L ≤ 1)
  {h : ℝ → R3 → ℂ} (hh_pdr : ∀ m : ℕ, HasIterPdr L m h)
  (u : ℝ → R3 → ℂ)
  (hu_eq_U : ∀ t : ℝ, 1 / (16 * Real.pi ^ 2 * L) < t → ∀ x : R3, u t x = Ufree t (h (-(1 / (16 * Real.pi ^ 2 * t)))) x)
  {C4_pc : ℝ} (hC4_pc_nn : 0 ≤ C4_pc)
  (hdiff_w4 : ∀ t : ℝ, 1 / (16 * Real.pi ^ 2 * L) < t → ∀ y : R3, w 4 y * ‖h (-(1 / (16 * Real.pi ^ 2 * t))) y - (φ : R3 → ℂ) y‖ ≤ C4_pc * |-(1 / (16 * Real.pi ^ 2 * t))|)
  (C1j : Fin 3 → ℝ) (hC1j_nn : ∀ j, 0 ≤ C1j j)
  (hC1j : ∀ j : Fin 3, ∀ t : ℝ, 1 / (16 * Real.pi ^ 2 * L) < t → ∀ y : R3, w 4 y * ‖pdr j (h (-(1 / (16 * Real.pi ^ 2 * t)))) y - pdr j (φ : R3 → ℂ) y‖ ≤ C1j j * |-(1 / (16 * Real.pi ^ 2 * t))|) :
  Tendsto (fun t : ℝ => energy (fun z => u t z - Ufree t (φ : R3 → ℂ) z)) atTop (𝓝 0) := by
 set T₀ : ℝ := 1 / (16 * Real.pi ^ 2 * L)
 have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
 let τ : ℝ → ℝ := fun t => -(1 / (16 * Real.pi ^ 2 * t))
 have hτ_icc : ∀ t : ℝ, T₀ < t → τ t ∈ Icc (-L) L := fun t ht => by
  have ht_pos : 0 < t := hT₀_pos.trans ht
  have h1 : 1 / (16 * Real.pi ^ 2 * t) < L := by
   rw [div_lt_iff₀ (by positivity)]
   have h2 : 1 = 16 * Real.pi ^ 2 * L * T₀ := by dsimp only [T₀]; field_simp [Real.pi_pos.ne', hL_pos.ne']
   nlinarith [Real.pi_pos]
  exact ⟨by dsimp only [τ]; linarith, (neg_lt_zero.mpr (by positivity)).le.trans hL_pos.le⟩
 have hτ_tend : Tendsto τ atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (16 * Real.pi ^ 2)⁻¹ * t⁻¹) atTop (𝓝 ((16 * Real.pi ^ 2)⁻¹ * 0)) :=
   tendsto_inv_atTop_zero.const_mul _
  rw [mul_zero] at h1
  have h2 := h1.neg; rw [neg_zero] at h2
  refine h2.congr fun t => ?_; dsimp only [τ]; field_simp
 set C1 : ℝ := max (max (C1j 0) (C1j 1)) (C1j 2)
 have hC1_nn : 0 ≤ C1 := (hC1j_nn 0).trans ((le_max_left _ _).trans (le_max_left _ _))
 have hC1_ge : ∀ j : Fin 3, C1j j ≤ C1 := fun j => by
  fin_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _
 have hbound_ev : ∀ᶠ t in atTop,
   0 ≤ energy (fun z => u t z - Ufree t (φ : R3 → ℂ) z) ∧
   energy (fun z => u t z - Ufree t (φ : R3 → ℂ) z) ≤
     ((3 / 2 : ℝ) * C1 ^ 2 * I₄ + (1 / 6 : ℝ) * ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * I₄ * C4_pc) ^ 4 * (C4_pc ^ 2 * I₄)) * |τ t| ^ 2 := by
  filter_upwards [eventually_gt_atTop (max T₀ 1)] with t ht
  have ht_gt : T₀ < t := (le_max_left _ _).trans_lt ht
  have hτ_le1 : |τ t| ≤ 1 := (abs_le.mpr (hτ_icc t ht_gt)).trans hL_le1
  obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc t ht_gt)
  let dS : SchwartzMap R3 ℂ := fh - φ
  obtain ⟨ψd, hψd⟩ := schwartz_Ufree_exists dS t
  have hdiff_eq : (fun z => u t z - Ufree t (φ : R3 → ℂ) z) = (ψd : R3 → ℂ) := funext fun z => by
   rw [hψd, hu_eq_U t ht_gt z, ← hfh]
   unfold Ufree; rw [fourierInv_apply_eq, fourierInv_apply_eq, fourierInv_apply_eq]
   have hFsub : ∀ ξ : R3, 𝓕 (fh : R3 → ℂ) ξ - 𝓕 (φ : R3 → ℂ) ξ = 𝓕 (dS : R3 → ℂ) ξ := fun ξ => by
    have h1 : 𝓕 (fh : R3 → ℂ) ξ = (𝓕 fh : SchwartzMap R3 ℂ) ξ := by rw [SchwartzMap.fourier_coe]
    have h2 : 𝓕 (φ : R3 → ℂ) ξ = (𝓕 φ : SchwartzMap R3 ℂ) ξ := by rw [SchwartzMap.fourier_coe]
    have h3 : 𝓕 (dS : R3 → ℂ) ξ = (𝓕 dS : SchwartzMap R3 ℂ) ξ := by rw [SchwartzMap.fourier_coe]
    rw [h1, h2, h3]; dsimp only [dS]
    exact (congrFun (congrArg DFunLike.coe ((SchwartzMap.fourierTransformCLM ℂ : SchwartzMap R3 ℂ →L[ℂ] SchwartzMap R3 ℂ).map_sub fh φ)) ξ).symm
   have hi1 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ z) : ℂ) * (Complex.exp (((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * 𝓕 (fh : R3 → ℂ) ξ)) volume := by
    have h1 : (fun ξ : R3 => ‖(Real.fourierChar (inner ℝ ξ z) : ℂ) * (Complex.exp (((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * 𝓕 (fh : R3 → ℂ) ξ)‖) = fun ξ => ‖(𝓕 fh : SchwartzMap R3 ℂ) ξ‖ :=
     funext fun ξ => by rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, SchwartzMap.fourier_coe]
    refine (𝓕 fh).integrable.norm.mono' (by
     have hc : Continuous (𝓕 (fh : R3 → ℂ)) := by rw [show 𝓕 (fh : R3 → ℂ) = (𝓕 fh : SchwartzMap R3 ℂ) from funext fun ξ => (congrFun (SchwartzMap.fourier_coe fh) ξ).symm]; exact (𝓕 fh).continuous
     exact (((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const)).mul hc)).aestronglyMeasurable)
     (Eventually.of_forall fun ξ => by rw [congrFun h1 ξ])
   have hi2 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ z) : ℂ) * (Complex.exp (((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * 𝓕 (φ : R3 → ℂ) ξ)) volume := by
    have h1 : (fun ξ : R3 => ‖(Real.fourierChar (inner ℝ ξ z) : ℂ) * (Complex.exp (((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * 𝓕 (φ : R3 → ℂ) ξ)‖) = fun ξ => ‖(𝓕 φ : SchwartzMap R3 ℂ) ξ‖ :=
     funext fun ξ => by rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, SchwartzMap.fourier_coe]
    refine (𝓕 φ).integrable.norm.mono' (by
     have hc : Continuous (𝓕 (φ : R3 → ℂ)) := by rw [show 𝓕 (φ : R3 → ℂ) = (𝓕 φ : SchwartzMap R3 ℂ) from funext fun ξ => (congrFun (SchwartzMap.fourier_coe φ) ξ).symm]; exact (𝓕 φ).continuous
     exact (((continuous_fourierChar_inner.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl).mul
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const)).mul hc)).aestronglyMeasurable)
     (Eventually.of_forall fun ξ => by rw [congrFun h1 ξ])
   rw [← integral_sub hi1 hi2]
   refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
   dsimp only; rw [← mul_sub, ← mul_sub, hFsub ξ]
  rw [hdiff_eq, schwartz_energy_split ψd]
  refine ⟨add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)) (mul_nonneg (by norm_num) (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 6)), ?_⟩
  have hkin_bd : ∑ j : Fin 3, ∫ z : R3, ‖fderiv ℝ (ψd : R3 → ℂ) z (e3 j)‖ ^ 2 ≤ 3 * C1 ^ 2 * I₄ * |τ t| ^ 2 := by
   rw [hψd, schwartz_Ufree_kinetic_eq dS t]
   have hj_bd : ∀ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (dS : R3 → ℂ) y (e3 j)‖ ^ 2 ≤ C1 ^ 2 * I₄ * |τ t| ^ 2 := fun j => by
    have hhi : Integrable (fun y : R3 => ‖fderiv ℝ (dS : R3 → ℂ) y (e3 j)‖ ^ 2) volume :=
     ((SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ dS)).memLp 2 volume).norm.integrable_sq
    calc ∫ y : R3, ‖fderiv ℝ (dS : R3 → ℂ) y (e3 j)‖ ^ 2
     _ ≤ ∫ y : R3, (C1 * |τ t|) ^ 2 * (w 4 y)⁻¹ := by
        refine integral_mono hhi (integrable_w4_inv.const_mul _) fun y => ?_
        have hfd_eq : fderiv ℝ (dS : R3 → ℂ) y (e3 j) = pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y := by
         have h1 : fderiv ℝ (dS : R3 → ℂ) y (e3 j) = fderiv ℝ (fh : R3 → ℂ) y (e3 j) - fderiv ℝ (φ : R3 → ℂ) y (e3 j) := by
          change (fderiv ℝ ((fh : R3 → ℂ) - (φ : R3 → ℂ)) y) (e3 j) = _
          rw [fderiv_sub ((fh.smooth 1).differentiable one_ne_zero y) ((φ.smooth 1).differentiable one_ne_zero y)]; rfl
         rw [h1, ← pdr_eq_fderiv_e3 j y, ← pdr_eq_fderiv_e3 j y, hfh]
        rw [hfd_eq]
        have h1 : ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ≤ (C1 * |τ t|) * (w 4 y)⁻¹ := by
         have h2 : w 4 y * ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ≤ C1 * |τ t| :=
          (hC1j j t ht_gt y).trans (mul_le_mul_of_nonneg_right (hC1_ge j) (abs_nonneg _))
         rw [mul_comm (C1 * |τ t|), ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 y)).mpr (by linarith)
        have h3 : ((w 4 y)⁻¹) ^ 2 ≤ (w 4 y)⁻¹ := by have := inv_le_one_of_one_le₀ (w_ge_one 4 y); nlinarith [inv_nonneg.mpr (w_nonneg 4 y)]
        calc ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2 ≤ ((C1 * |τ t|) * (w 4 y)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
         _ = (C1 * |τ t|) ^ 2 * ((w 4 y)⁻¹) ^ 2 := by ring
         _ ≤ (C1 * |τ t|) ^ 2 * (w 4 y)⁻¹ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
     _ = (C1 * |τ t|) ^ 2 * I₄ := integral_const_mul _ _
     _ = C1 ^ 2 * I₄ * |τ t| ^ 2 := by ring
   calc ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (dS : R3 → ℂ) y (e3 j)‖ ^ 2
     ≤ ∑ _j : Fin 3, (C1 ^ 2 * I₄ * |τ t| ^ 2) := Finset.sum_le_sum fun j _ => hj_bd j
    _ = 3 * C1 ^ 2 * I₄ * |τ t| ^ 2 := by simp [Finset.sum_const]; ring
  have hpot_bd : ∫ z : R3, ‖(ψd : R3 → ℂ) z‖ ^ 6 ≤ ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * I₄ * C4_pc) ^ 4 * (C4_pc ^ 2 * I₄) * |τ t| ^ 2 := by
   have hd_L1 : ∫ y : R3, ‖(dS : R3 → ℂ) y‖ ≤ I₄ * (C4_pc * |τ t|) :=
    integral_norm_le_I₄_mul le_rfl (by positivity) dS.integrable.1 (fun y => by change w 4 y * ‖fh y - φ y‖ ≤ _; rw [hfh]; exact hdiff_w4 t ht_gt y)
   have hinf : ∀ z : R3, ‖(ψd : R3 → ℂ) z‖ ≤ (4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * I₄ * C4_pc := fun z => by
    rw [hψd, schrod_eq_chirp_fourier dS (hT₀_pos.trans ht_gt) z]
    rw [norm_mul, norm_mul, norm_mul, norm_c0_schrod, one_mul, Complex.norm_real, Real.norm_eq_abs,
     abs_of_pos (Real.rpow_pos_of_pos (by have := hT₀_pos.trans ht_gt; positivity) _), norm_phase, mul_one]
    have h1 : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) ≤ (4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) :=
     Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
    have h2 : ‖𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (dS : R3 → ℂ)) ((1 / (4 * Real.pi * t)) • z)‖ ≤ I₄ * C4_pc := by
     rw [fourier_apply_eq]
     calc ‖∫ y : R3, (Real.fourierChar (-inner ℝ y ((1 / (4 * Real.pi * t)) • z)) : ℂ) * Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (dS : R3 → ℂ) y‖
       ≤ ∫ y : R3, ‖(Real.fourierChar (-inner ℝ y ((1 / (4 * Real.pi * t)) • z)) : ℂ) * Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (dS : R3 → ℂ) y‖ := norm_integral_le_integral_norm _
      _ = ∫ y : R3, ‖(dS : R3 → ℂ) y‖ := integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [norm_mul, Circle.norm_coe, one_mul, norm_Mphase])
      _ ≤ I₄ * (C4_pc * |τ t|) := hd_L1
      _ ≤ I₄ * (C4_pc * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ_le1 hC4_pc_nn) I₄_pos.le
      _ = I₄ * C4_pc := by ring
    calc _ ≤ (4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * (I₄ * C4_pc) := mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_pos_of_pos (by positivity) _).le
     _ = _ := by ring
   have hL2 : ∫ z : R3, ‖(ψd : R3 → ℂ) z‖ ^ 2 ≤ C4_pc ^ 2 * I₄ * |τ t| ^ 2 := by
    rw [hψd, schwartz_Ufree_L2_eq dS t]
    calc ∫ y : R3, ‖(dS : R3 → ℂ) y‖ ^ 2
     _ ≤ ∫ y : R3, (C4_pc * |τ t|) ^ 2 * (w 4 y)⁻¹ := by
        refine integral_mono (dS.memLp 2 volume).norm.integrable_sq (integrable_w4_inv.const_mul _) fun y => ?_
        have h1 : ‖(dS : R3 → ℂ) y‖ ≤ (C4_pc * |τ t|) * (w 4 y)⁻¹ := by
         have h2 : w 4 y * ‖(dS : R3 → ℂ) y‖ ≤ C4_pc * |τ t| := by change w 4 y * ‖fh y - φ y‖ ≤ _; rw [hfh]; exact hdiff_w4 t ht_gt y
         rw [mul_comm (C4_pc * |τ t|), ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 y)).mpr (by linarith)
        have h3 : ((w 4 y)⁻¹) ^ 2 ≤ (w 4 y)⁻¹ := by have := inv_le_one_of_one_le₀ (w_ge_one 4 y); nlinarith [inv_nonneg.mpr (w_nonneg 4 y)]
        calc ‖(dS : R3 → ℂ) y‖ ^ 2 ≤ ((C4_pc * |τ t|) * (w 4 y)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
         _ = (C4_pc * |τ t|) ^ 2 * ((w 4 y)⁻¹) ^ 2 := by ring
         _ ≤ (C4_pc * |τ t|) ^ 2 * (w 4 y)⁻¹ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
     _ = (C4_pc * |τ t|) ^ 2 * I₄ := integral_const_mul _ _
     _ = C4_pc ^ 2 * I₄ * |τ t| ^ 2 := by ring
   calc ∫ z : R3, ‖(ψd : R3 → ℂ) z‖ ^ 6
    _ ≤ ∫ z : R3, ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * I₄ * C4_pc) ^ 4 * ‖(ψd : R3 → ℂ) z‖ ^ 2 := by
       refine integral_mono ((ψd.memLp 6 volume).integrable_norm_pow (by norm_num)) ((ψd.memLp 2 volume).norm.integrable_sq.const_mul _) fun z => ?_
       have h4 := pow_le_pow_left₀ (norm_nonneg _) (hinf z) 4
       calc ‖(ψd : R3 → ℂ) z‖ ^ 6 = ‖(ψd : R3 → ℂ) z‖ ^ 4 * ‖(ψd : R3 → ℂ) z‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * I₄ * C4_pc) ^ 4 * ∫ z : R3, ‖(ψd : R3 → ℂ) z‖ ^ 2 := integral_const_mul _ _
    _ ≤ ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * I₄ * C4_pc) ^ 4 * (C4_pc ^ 2 * I₄ * |τ t| ^ 2) := mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * I₄ * C4_pc) ^ 4 * (C4_pc ^ 2 * I₄) * |τ t| ^ 2 := by ring
  linarith
 have htend_rhs : Tendsto (fun t : ℝ => ((3 / 2 : ℝ) * C1 ^ 2 * I₄ + (1 / 6 : ℝ) * ((4 * Real.pi * T₀) ^ (-(3 / 2 : ℝ)) * I₄ * C4_pc) ^ 4 * (C4_pc ^ 2 * I₄)) * |τ t| ^ 2) atTop (𝓝 0) := by
  simpa only [abs_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using ((hτ_tend.abs).pow 2).const_mul _
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs (hbound_ev.mono fun _ h => h.1) (hbound_ev.mono fun _ h => h.2)

-- Helper 5 for tail_solution_exists: energy(u t) -> kinetic(φ)
lemma tail_energy_tendsto (φ : SchwartzMap R3 ℂ) {L R : ℝ} (hL_pos : 0 < L) (hR_pos : 0 < R)
  {h : ℝ → R3 → ℂ} (hh_rd : RapidDecay L h) (hh_pdr : ∀ m : ℕ, HasIterPdr L m h)
  (hh_L1 : ∀ t ∈ Icc (-L) L, ∫ y : R3, ‖h t y‖ ≤ 2 * R)
  (u : ℝ → R3 → ℂ)
  (hu_def : ∀ t x, u t x = c0_schrod * (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
    phase (-(1 / (16 * Real.pi ^ 2 * t))) x * 𝓕 (Mphase (-(1 / (16 * Real.pi ^ 2 * t))) (h (-(1 / (16 * Real.pi ^ 2 * t))))) ((1 / (4 * Real.pi * t)) • x))
  (hu_eq_U : ∀ t : ℝ, 1 / (16 * Real.pi ^ 2 * L) < t → ∀ x : R3, u t x = Ufree t (h (-(1 / (16 * Real.pi ^ 2 * t)))) x)
  (hu_schwartz : ∀ t : ℝ, 1 / (16 * Real.pi ^ 2 * L) < t → ∃ f : SchwartzMap R3 ℂ, u t = f)
  (C1j : Fin 3 → ℝ) (hC1j_nn : ∀ j, 0 ≤ C1j j)
  (hC1j : ∀ j : Fin 3, ∀ t : ℝ, 1 / (16 * Real.pi ^ 2 * L) < t → ∀ y : R3, w 4 y * ‖pdr j (h (-(1 / (16 * Real.pi ^ 2 * t)))) y - pdr j (φ : R3 → ℂ) y‖ ≤ C1j j * |-(1 / (16 * Real.pi ^ 2 * t))|) :
  Tendsto (fun t : ℝ => energy (u t)) atTop
    (𝓝 ((1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2)) := by
 set T₀ : ℝ := 1 / (16 * Real.pi ^ 2 * L)
 have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
 let τ : ℝ → ℝ := fun t => -(1 / (16 * Real.pi ^ 2 * t))
 have hτ_icc : ∀ t : ℝ, T₀ < t → τ t ∈ Icc (-L) L := fun t ht => by
  have ht_pos : 0 < t := hT₀_pos.trans ht
  have h1 : 1 / (16 * Real.pi ^ 2 * t) < L := by
   rw [div_lt_iff₀ (by positivity)]
   have h2 : 1 = 16 * Real.pi ^ 2 * L * T₀ := by dsimp only [T₀]; field_simp [Real.pi_pos.ne', hL_pos.ne']
   nlinarith [Real.pi_pos]
  exact ⟨by dsimp only [τ]; linarith, (neg_lt_zero.mpr (by positivity)).le.trans hL_pos.le⟩
 have hτ_tend : Tendsto τ atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (16 * Real.pi ^ 2)⁻¹ * t⁻¹) atTop (𝓝 ((16 * Real.pi ^ 2)⁻¹ * 0)) :=
   tendsto_inv_atTop_zero.const_mul _
  rw [mul_zero] at h1
  have h2 := h1.neg; rw [neg_zero] at h2
  refine h2.congr fun t => ?_; dsimp only [τ]; field_simp
 obtain ⟨C4_h, hC4_h_nn, hC4_h⟩ := hh_rd.2 4
 have hkin_t : Tendsto (fun t : ℝ => ∑ j : Fin 3, ∫ y : R3, ‖pdr j (h (τ t)) y‖ ^ 2) atTop
   (𝓝 (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2)) := by
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  have hdiff_j : Tendsto (fun t : ℝ => ∫ y : R3, ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2) atTop (𝓝 0) := by
   have hbd_ev : ∀ᶠ t in atTop, 0 ≤ ∫ y : R3, ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2 ∧
     ∫ y : R3, ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2 ≤ (C1j j ^ 2 * I₄) * |τ t| ^ 2 := by
    filter_upwards [eventually_gt_atTop T₀] with t ht
    obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc t ht)
    let df : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ (fh - φ))
    have hi : Integrable (fun y : R3 => ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2) volume := by
     have heq : (fun y : R3 => ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2) = fun y => ‖(df : R3 → ℂ) y‖ ^ 2 := funext fun y => by
      have h1 : (df : R3 → ℂ) y = fderiv ℝ (fh : R3 → ℂ) y (e3 j) - fderiv ℝ (φ : R3 → ℂ) y (e3 j) := by
       change (fderiv ℝ ((fh : R3 → ℂ) - (φ : R3 → ℂ)) y) (e3 j) = _
       rw [fderiv_sub ((fh.smooth 1).differentiable one_ne_zero y) ((φ.smooth 1).differentiable one_ne_zero y)]; rfl
      rw [h1, ← pdr_eq_fderiv_e3 j y, ← pdr_eq_fderiv_e3 j y, hfh]
     rw [heq]; exact (df.memLp 2 volume).norm.integrable_sq
    refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
    calc ∫ y : R3, ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2
     _ ≤ ∫ y : R3, (C1j j * |τ t|) ^ 2 * (w 4 y)⁻¹ := by
        refine integral_mono hi (integrable_w4_inv.const_mul _) fun y => ?_
        have h1 : ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ≤ (C1j j * |τ t|) * (w 4 y)⁻¹ := by
         have h2 := hC1j j t ht y
         rw [mul_comm (C1j j * |τ t|), ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 y)).mpr (by linarith)
        have h3 : ((w 4 y)⁻¹) ^ 2 ≤ (w 4 y)⁻¹ := by have := inv_le_one_of_one_le₀ (w_ge_one 4 y); nlinarith [inv_nonneg.mpr (w_nonneg 4 y)]
        calc _ ≤ ((C1j j * |τ t|) * (w 4 y)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
         _ = (C1j j * |τ t|) ^ 2 * ((w 4 y)⁻¹) ^ 2 := by ring
         _ ≤ (C1j j * |τ t|) ^ 2 * (w 4 y)⁻¹ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
     _ = (C1j j * |τ t|) ^ 2 * I₄ := integral_const_mul _ _
     _ = (C1j j ^ 2 * I₄) * |τ t| ^ 2 := by ring
   exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [abs_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using ((hτ_tend.abs).pow 2).const_mul (C1j j ^ 2 * I₄))
    (hbd_ev.mono fun _ h => h.1) (hbd_ev.mono fun _ h => h.2)
  let gφ : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ φ)
  have hnorm_tend : Tendsto (fun t : ℝ => Real.sqrt (∫ y : R3, ‖pdr j (h (τ t)) y‖ ^ 2)) atTop (𝓝 (Real.sqrt (∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2))) := by
   rw [Metric.tendsto_nhds]
   intro ε hε
   have hsqrt_0 : Tendsto (fun t : ℝ => Real.sqrt (∫ y : R3, ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiff_j
   filter_upwards [(Metric.tendsto_nhds.mp hsqrt_0) ε hε, eventually_gt_atTop T₀] with t ht_eps ht_gt
   rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at ht_eps
   obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc t ht_gt)
   let gh : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ fh)
   have h1 : Real.sqrt (∫ y : R3, ‖pdr j (h (τ t)) y‖ ^ 2) = ‖gh.toLp 2 volume‖ := by
    have heq : (fun y : R3 => ‖pdr j (h (τ t)) y‖ ^ 2) = fun y => ‖(gh : R3 → ℂ) y‖ ^ 2 := funext fun y => by
     rw [← hfh, pdr_eq_fderiv_e3 j y]; rfl
    rw [heq, schwartz_L2_norm_sq gh, Real.sqrt_sq (norm_nonneg _)]
   have h2 : Real.sqrt (∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2) = ‖gφ.toLp 2 volume‖ := by
    have heq : (fun y : R3 => ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2) = fun y => ‖(gφ : R3 → ℂ) y‖ ^ 2 := funext fun y => rfl
    rw [heq, schwartz_L2_norm_sq gφ, Real.sqrt_sq (norm_nonneg _)]
   have h3 : Real.sqrt (∫ y : R3, ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2) = ‖gh.toLp 2 volume - gφ.toLp 2 volume‖ := by
    have hsub_lp : gh.toLp 2 volume - gφ.toLp 2 volume = (gh - gφ).toLp 2 volume := by
     apply Lp.ext; filter_upwards [Lp.coeFn_sub (gh.toLp 2 volume) (gφ.toLp 2 volume), gh.coeFn_toLp 2 volume, gφ.coeFn_toLp 2 volume, (gh - gφ).coeFn_toLp 2 volume] with y hs h1' h2' h3'
     rw [hs, Pi.sub_apply, h1', h2', h3']; rfl
    have heq : (fun y : R3 => ‖pdr j (h (τ t)) y - pdr j (φ : R3 → ℂ) y‖ ^ 2) = fun y => ‖((gh - gφ : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 2 := funext fun y => by
     rw [← hfh, pdr_eq_fderiv_e3 j y, pdr_eq_fderiv_e3 j y]; rfl
    rw [heq, schwartz_L2_norm_sq (gh - gφ), ← hsub_lp, Real.sqrt_sq (norm_nonneg _)]
   rw [Real.dist_eq, h1, h2]
   exact (abs_norm_sub_norm_le _ _).trans_lt (h3 ▸ ht_eps)
  have hsq_tend := hnorm_tend.pow 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq_tend
  exact hsq_tend.congr fun t => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
 have hpot_t : Tendsto (fun t : ℝ => ∫ x : R3, ‖u t x‖ ^ 6) atTop (𝓝 0) := by
  have hbd_ev : ∀ᶠ t in atTop, 0 ≤ ∫ x : R3, ‖u t x‖ ^ 6 ∧
    ∫ x : R3, ‖u t x‖ ^ 6 ≤ ((2 * R) ^ 4 * (C4_h ^ 2 * I₄)) * ((4 * Real.pi) ^ (-6 : ℝ) * t ^ (-6 : ℝ)) := by
   filter_upwards [eventually_gt_atTop T₀] with t ht
   have ht_pos : 0 < t := hT₀_pos.trans ht
   obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc t ht)
   obtain ⟨ψ, hψ⟩ := hu_schwartz t ht
   refine ⟨integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 6, ?_⟩
   have hinf : ∀ x : R3, ‖u t x‖ ≤ (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * (2 * R) := fun x => by
    rw [hu_def t x]
    rw [norm_mul, norm_mul, norm_mul, norm_c0_schrod, one_mul, Complex.norm_real, Real.norm_eq_abs,
     abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), norm_phase, mul_one]
    have h2 : ‖𝓕 (Mphase (τ t) (h (τ t))) ((1 / (4 * Real.pi * t)) • x)‖ ≤ 2 * R := by
     rw [fourier_apply_eq]
     calc ‖∫ y : R3, (Real.fourierChar (-inner ℝ y ((1 / (4 * Real.pi * t)) • x)) : ℂ) * Mphase (τ t) (h (τ t)) y‖
       ≤ ∫ y : R3, ‖(Real.fourierChar (-inner ℝ y ((1 / (4 * Real.pi * t)) • x)) : ℂ) * Mphase (τ t) (h (τ t)) y‖ := norm_integral_le_integral_norm _
      _ = ∫ y : R3, ‖h (τ t) y‖ := integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [norm_mul, Circle.norm_coe, one_mul, norm_Mphase])
      _ ≤ 2 * R := hh_L1 (τ t) (hτ_icc t ht)
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos (by positivity) _).le
   have hL2 : ∫ x : R3, ‖u t x‖ ^ 2 ≤ C4_h ^ 2 * I₄ := by
    have heq : (fun x : R3 => ‖u t x‖ ^ 2) = fun x => ‖Ufree t (fh : R3 → ℂ) x‖ ^ 2 := funext fun x => by rw [hu_eq_U t ht x, hfh]
    rw [heq, schwartz_Ufree_L2_eq fh t]
    calc ∫ y : R3, ‖(fh : R3 → ℂ) y‖ ^ 2
     _ ≤ ∫ y : R3, C4_h ^ 2 * (w 4 y)⁻¹ := by
        refine integral_mono (fh.memLp 2 volume).norm.integrable_sq (integrable_w4_inv.const_mul _) fun y => ?_
        have h1 : ‖(fh : R3 → ℂ) y‖ ≤ C4_h * (w 4 y)⁻¹ := by
         have h2 := hC4_h (τ t) (hτ_icc t ht) y; rw [← hfh] at h2
         rw [mul_comm C4_h, ← div_eq_inv_mul]; exact (le_div_iff₀ (w_pos 4 y)).mpr (by linarith)
        have h3 : ((w 4 y)⁻¹) ^ 2 ≤ (w 4 y)⁻¹ := by have := inv_le_one_of_one_le₀ (w_ge_one 4 y); nlinarith [inv_nonneg.mpr (w_nonneg 4 y)]
        calc ‖(fh : R3 → ℂ) y‖ ^ 2 ≤ (C4_h * (w 4 y)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
         _ = C4_h ^ 2 * ((w 4 y)⁻¹) ^ 2 := by ring
         _ ≤ C4_h ^ 2 * (w 4 y)⁻¹ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
     _ = C4_h ^ 2 * I₄ := integral_const_mul _ _
   have hp4 : ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ))) ^ 4 = (4 * Real.pi) ^ (-6 : ℝ) * t ^ (-6 : ℝ) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity), show -(3 / 2 : ℝ) * (4 : ℕ) = -6 by norm_num, Real.mul_rpow (by positivity) ht_pos.le]
   have hi6 : Integrable (fun x : R3 => ‖u t x‖ ^ 6) volume := by rw [hψ]; exact (ψ.memLp 6 volume).integrable_norm_pow (by norm_num)
   have hi2 : Integrable (fun x : R3 => ‖u t x‖ ^ 2) volume := by rw [hψ]; exact (ψ.memLp 2 volume).norm.integrable_sq
   calc ∫ x : R3, ‖u t x‖ ^ 6
    _ ≤ ∫ x : R3, ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * (2 * R)) ^ 4 * ‖u t x‖ ^ 2 := by
       refine integral_mono hi6 (hi2.const_mul _) fun x => ?_
       have h4 := pow_le_pow_left₀ (norm_nonneg _) (hinf x) 4
       calc ‖u t x‖ ^ 6 = ‖u t x‖ ^ 4 * ‖u t x‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * (2 * R)) ^ 4 * ∫ x : R3, ‖u t x‖ ^ 2 := integral_const_mul _ _
    _ ≤ ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * (2 * R)) ^ 4 * (C4_h ^ 2 * I₄) := mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = ((2 * R) ^ 4 * (C4_h ^ 2 * I₄)) * ((4 * Real.pi) ^ (-6 : ℝ) * t ^ (-6 : ℝ)) := by rw [mul_pow, hp4]; ring
  have ht6 : Tendsto (fun t : ℝ => t ^ (-6 : ℝ)) atTop (𝓝 0) :=
   tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (by simpa only [mul_zero] using (ht6.const_mul _).const_mul _)
   (hbd_ev.mono fun _ h => h.1) (hbd_ev.mono fun _ h => h.2)
 have hsum_t := (hkin_t.const_mul (1 / 2 : ℝ)).add (hpot_t.const_mul (1 / 6 : ℝ))
 rw [mul_zero, add_zero] at hsum_t
 refine hsum_t.congr' ?_
 filter_upwards [eventually_gt_atTop T₀] with t ht
 obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc t ht)
 obtain ⟨ψ, hψ⟩ := hu_schwartz t ht
 rw [hψ, schwartz_energy_split ψ, ← hψ]
 congr 1; congr 1
 have hu_fn : u t = Ufree t (fh : R3 → ℂ) := funext fun x => by rw [hu_eq_U t ht x, hfh]
 rw [hu_fn, schwartz_Ufree_kinetic_eq fh t]
 refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun y => ?_)
 dsimp only; rw [← hfh, pdr_eq_fderiv_e3 j y]

-- Main tail wave-operator solution on [T₁, ∞) for sgn = -1
lemma tail_solution_exists (φ : SchwartzMap R3 ℂ) :
  ∃ (T₁ : ℝ) (u : ℝ → R3 → ℂ), 0 < T₁ ∧
    (∀ t ≥ T₁, ∃ f : SchwartzMap R3 ℂ, u t = f) ∧
    (∀ a b : ℝ, T₁ ≤ a → a < b →
      ∃ s : LocalSchwartzSolution ((b - a) / 2), ∀ t ∈ Icc a b, ∀ x : R3, s.u (t - (a + b) / 2) x = u t x) ∧
    Tendsto (fun t : ℝ => energy (fun z => u t z - Ufree t (φ : R3 → ℂ) z)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => energy (u t)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2)) := by
 set R : ℝ := max (∫ y : R3, ‖(φ : R3 → ℂ) y‖) 1
 have hR_ge1 : 1 ≤ R := le_max_right _ _
 have hR_pos : 0 < R := by linarith
 have hCpc_pos := Cpc_pos
 have hCpc_ge1 := Cpc_ge_one
 set L : ℝ := 1 / (20 * Cpc * (2 * R) ^ 4)
 have hL_pos : 0 < L := by dsimp only [L]; positivity
 have hL_le1 : L ≤ 1 := by
  dsimp only [L]; rw [div_le_one (by positivity)]
  have h16 : (1 : ℝ) ≤ (2 * R) ^ 4 := one_le_pow₀ (by linarith)
  nlinarith
 obtain ⟨h, hh_c, hh_L1, hh_wk, hh_eq⟩ := pc_volterra_picard_all_k φ hR_ge1 (le_max_left _ _)
 have hh_rd : RapidDecay L h := ⟨hh_c, hh_wk⟩
 let Qpc : ℝ → R3 → ℂ := fun s y => ((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ) * quadKernel s (h s) y
 have hQpc_rd : RapidDecay L Qpc := by
  have h1 := ((((hh_rd.quadKernel.mul_t hL_pos).mul_t hL_pos).mul_t hL_pos).mul_t hL_pos).const_mul ((256 * Real.pi ^ 4 : ℝ) : ℂ)
  refine ⟨h1.1.congr fun p _ => by dsimp only [Function.uncurry, Qpc]; push_cast; ring, fun k => ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := h1.2 k
  exact ⟨C, hC_nn, fun s hs y => by
   have heq : Qpc s y = ((256 * Real.pi ^ 4 : ℝ) : ℂ) * ((s : ℂ) * ((s : ℂ) * ((s : ℂ) * ((s : ℂ) * quadKernel s (h s) y)))) := by dsimp only [Qpc]; push_cast; ring
   rw [heq]; exact hC s hs y⟩
 have hh_pdr : ∀ m : ℕ, HasIterPdr L m h := fun m => by
  refine volterra_hasIterPdr hL_pos hQpc_rd m h (fun _ y => (φ : R3 → ℂ) y) hh_rd (HasIterPdr.of_schwartz_const φ m) fun t ht y => ?_
  rw [hh_eq t ht y]; unfold linVolterra pcQuintic quinticFreq; dsimp only [Qpc]
  have heq_in : ∀ s : ℝ, ((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ) * Mphase (-s) (conv (Mphase s (h s)) (quadKernel s (h s))) y =
    Mphase (-s) (conv (Mphase s (h s)) (fun z => ((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ) * quadKernel s (h s) z)) y := fun s => by
   dsimp only [Mphase, conv]; rw [← mul_assoc, mul_comm ((256 * Real.pi ^ 4 * s ^ 4 : ℝ) : ℂ), mul_assoc]; congr 1
   rw [← integral_const_mul]
   exact integral_congr_ae (Eventually.of_forall fun η => by dsimp only; ring)
  simp_rw [heq_in]; ring
 have hh_td : ∀ m : ℕ, HasTimeDerivs L m h := pc_g_hasTimeDerivs hL_pos φ hh_rd hh_eq
 have hMh_td : ∀ m : ℕ, HasTimeDerivs L m (fun r => Mphase r (h r)) := fun m =>
  ((hh_td m).Mphase_sign 1).congr_Icc fun r _ y => by dsimp only [Mphase]; rw [one_mul]
 set T₀ : ℝ := 1 / (16 * Real.pi ^ 2 * L)
 have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
 set T₁ : ℝ := 2 * T₀
 have hT₁_pos : 0 < T₁ := by linarith
 let τ : ℝ → ℝ := fun t => -(1 / (16 * Real.pi ^ 2 * t))
 have hτ_mem : ∀ t : ℝ, T₀ < t → τ t ∈ Ioo (-L) 0 := fun t ht => by
  have ht_pos : 0 < t := hT₀_pos.trans ht
  have h1 : 1 / (16 * Real.pi ^ 2 * t) < L := by
   rw [div_lt_iff₀ (by positivity)]
   have h2 : 1 = 16 * Real.pi ^ 2 * L * T₀ := by dsimp only [T₀]; field_simp [Real.pi_pos.ne', hL_pos.ne']
   nlinarith [Real.pi_pos]
  exact ⟨by dsimp only [τ]; linarith, by dsimp only [τ]; exact neg_lt_zero.mpr (by positivity)⟩
 have hτ_icc : ∀ t : ℝ, T₀ < t → τ t ∈ Icc (-L) L := fun t ht =>
  ⟨(hτ_mem t ht).1.le, (hτ_mem t ht).2.le.trans hL_pos.le⟩
 let u : ℝ → R3 → ℂ := fun t x =>
  c0_schrod * (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
    phase (τ t) x * 𝓕 (Mphase (τ t) (h (τ t))) ((1 / (4 * Real.pi * t)) • x)
 have hu_eq_U : ∀ t : ℝ, T₀ < t → ∀ x : R3, u t x = Ufree t (h (τ t)) x := fun t ht x => by
  obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc t ht)
  rw [← hfh]
  have h1 := schrod_eq_chirp_fourier fh (hT₀_pos.trans ht) x
  dsimp only [u, τ]; rw [h1, hfh]
 have hu_smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi T₀ ×ˢ univ) := by
  have hF_inv_sm : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => 𝓕⁻ (Mphase p.1 (h p.1)) p.2) (Ioo (-L) L ×ˢ univ) :=
   contDiffOn_infty.mpr fun n => fourierInv_contDiffOn hL_pos n _ hMh_td
  have hτ_cd : ContDiffOn ℝ ∞ τ (Ioi T₀) :=
   (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) (fun t ht => by have : 0 < t := hT₀_pos.trans ht; positivity)).neg
  have hscale_cd : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => -((1 / (4 * Real.pi * p.1)) • p.2)) (Ioi T₀ ×ˢ univ) := by
   have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => 1 / (4 * Real.pi * p.1)) (Ioi T₀ ×ˢ univ) :=
    contDiffOn_const.div (contDiffOn_const.mul contDiffOn_fst) (fun p hp => by have : 0 < p.1 := hT₀_pos.trans hp.1; positivity)
   exact (h1.smul contDiffOn_snd).neg
  have hmap : MapsTo (fun p : ℝ × R3 => (τ p.1, -((1 / (4 * Real.pi * p.1)) • p.2))) (Ioi T₀ ×ˢ univ) (Ioo (-L) L ×ˢ univ) :=
   fun p hp => ⟨⟨(hτ_mem p.1 hp.1).1, (hτ_mem p.1 hp.1).2.trans hL_pos⟩, trivial⟩
  have hF_cd : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => 𝓕 (Mphase (τ p.1) (h (τ p.1))) ((1 / (4 * Real.pi * p.1)) • p.2)) (Ioi T₀ ×ˢ univ) := by
   have h1 := hF_inv_sm.comp ((hτ_cd.comp contDiffOn_fst (fun p hp => hp.1)).prodMk hscale_cd) hmap
   refine h1.congr fun p _ => ?_
   dsimp only [Function.comp_apply, Function.uncurry]; exact fourier_eq_fourierInv_neg _ _
  have hc_cd : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => c0_schrod * (((4 * Real.pi * p.1) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) (Ioi T₀ ×ˢ univ) :=
   contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_const.mul contDiffOn_fst).rpow_const_of_ne (fun p hp => ne_of_gt (by have : 0 < p.1 := hT₀_pos.trans hp.1; positivity))))
  have hph_cd : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => phase (τ p.1) p.2) (Ioi T₀ ×ˢ univ) := by
   have hnsq : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => ‖p.2‖ ^ 2) (Ioi T₀ ×ˢ univ) :=
    (contDiff_norm_sq ℝ).comp_contDiffOn contDiffOn_snd
   have hτ_p : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => τ p.1) (Ioi T₀ ×ˢ univ) :=
    hτ_cd.comp contDiffOn_fst (fun p hp => hp.1)
   have hexp : ContDiffOn ℝ ∞ (fun p : ℝ × R3 => ((-(4 * Real.pi ^ 2 * ‖p.2‖ ^ 2 * τ p.1) : ℝ) : ℂ) * Complex.I) (Ioi T₀ ×ˢ univ) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (((contDiffOn_const.mul hnsq).mul hτ_p).neg)).mul contDiffOn_const
   exact (Complex.contDiff_exp.comp_contDiffOn hexp).congr fun _ _ => rfl
  exact ((hc_cd.mul hph_cd).mul hF_cd).congr fun _ _ => rfl
 have hu_schwartz : ∀ t : ℝ, T₀ < t → ∃ f : SchwartzMap R3 ℂ, u t = f := fun t ht => by
  obtain ⟨fh, hfh⟩ := hasIterPdr_to_schwartz hh_pdr (hτ_icc t ht)
  obtain ⟨ψ, hψ⟩ := schwartz_Ufree_exists fh t
  refine ⟨ψ, funext fun x => ?_⟩
  rw [hu_eq_U t ht x, ← hfh, ← hψ]
 have hu_pde := tail_pde_on_Ioi φ hL_pos hh_rd hh_pdr hh_eq
 have hu_loc : ∀ a b : ℝ, T₁ ≤ a → a < b →
   ∃ s : LocalSchwartzSolution ((b - a) / 2), ∀ t ∈ Icc a b, ∀ x : R3, s.u (t - (a + b) / 2) x = u t x :=
  tail_local_sol hL_pos hR_pos hh_rd hh_pdr hh_L1 u (fun _ _ => rfl) hu_eq_U hu_smooth hu_schwartz hu_pde
 obtain ⟨⟨C4_pc, hC4_pc_nn, hdiff_w4⟩, hdiff_pdr_w4⟩ := tail_diff_w4_bounds φ hL_pos hh_rd hh_pdr hh_eq
 choose C1j hC1j_nn hC1j using hdiff_pdr_w4
 have htend_diff := tail_diff_tendsto φ hL_pos hL_le1 hh_pdr u hu_eq_U hC4_pc_nn hdiff_w4 C1j hC1j_nn hC1j
 have htend_E := tail_energy_tendsto φ hL_pos hR_pos hh_rd hh_pdr hh_L1 u (fun _ _ => rfl) hu_eq_U hu_schwartz C1j hC1j_nn hC1j
 exact ⟨T₁, u, hT₁_pos, fun t ht => hu_schwartz t (by linarith), hu_loc, htend_diff, htend_E⟩

-- Helper: shift a LocalSchwartzSolution in time
lemma shift_local_sol {l T₁ : ℝ} (_hl : 0 < l) (hT₁ : 0 ≤ T₁) (s₀ : LocalSchwartzSolution (l + T₁)) :
  ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y : R3, s.u t y = s₀.u (t - T₁) y := by
 let u : ℝ → R3 → ℂ := fun t y => s₀.u (t - T₁) y
 have hmap : MapsTo (fun p : ℝ × R3 => (p.1 - T₁, p.2)) (Icc (-l) l ×ˢ univ) (Icc (-(l + T₁)) (l + T₁) ×ˢ univ) :=
  fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
 have hsm : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (-l) l ×ˢ univ) :=
  s₀.smooth.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn hmap
 have hschw : ∀ t ∈ Icc (-l) l, ∃ f : SchwartzMap R3 ℂ, u t = f :=
  fun t ht => s₀.schwartz (t - T₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
 have hL10 : IntegrableOn (fun t : ℝ => ∫ x : R3, ‖u t x‖ ^ 10) (Icc (-l) l) volume := by
  have h1 := s₀.L10_loc.mono_set (show Icc (-l - T₁) (l - T₁) ⊆ Icc (-(l + T₁)) (l + T₁) from Icc_subset_Icc (by linarith) (by linarith))
  have hpre : (fun t : ℝ => t + (-T₁)) ⁻¹' Icc (-l - T₁) (l - T₁) = Icc (-l) l := by
   ext t; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have h2 := ((measurePreserving_add_right volume (-T₁)).integrableOn_comp_preimage (MeasurableEquiv.addRight (-T₁)).measurableEmbedding (f := fun r : ℝ => ∫ x : R3, ‖s₀.u r x‖ ^ 10) (s := Icc (-l - T₁) (l - T₁))).mpr h1
  rw [hpre] at h2
  have hfn : (fun t : ℝ => ∫ x : R3, ‖u t x‖ ^ 10) = (fun r : ℝ => ∫ x : R3, ‖s₀.u r x‖ ^ 10) ∘ (fun t : ℝ => t + (-T₁)) :=
   funext fun t => by dsimp only [u, Function.comp_apply]; rw [sub_eq_add_neg]
  rwa [hfn]
 have hC0 : ∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t ∈ Icc (-l) l, ∀ᵐ x : R3, fderiv ℝ (u t) x = w t x := by
  obtain ⟨w₀, hw₀⟩ := s₀.C0H1
  refine ⟨⟨fun t => w₀ (t - T₁), w₀.continuous.comp (continuous_id.sub continuous_const)⟩, fun t ht => ?_⟩
  exact hw₀ (t - T₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩
 have hsol : ∀ t ∈ Icc (-l) l, ∀ x : R3, Complex.I * deriv (fun r => u r x) t + Δ (u t) x = ‖u t x‖ ^ 4 * u t x := fun t ht x => by
  rw [show deriv (fun r => u r x) t = deriv (fun r => s₀.u r x) (t - T₁) from deriv_comp_sub_const (fun r => s₀.u r x) T₁ t]
  exact s₀.solution (t - T₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
 exact ⟨⟨u, hsm, hschw, hL10, hC0, hsol⟩, fun _ _ _ => rfl⟩

-- Wave operator existence for sgn = -1 (t -> +∞)
lemma h2_wave_neg
  (hEcons : ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0))
  (huniq : ∀ l₁ l₂ : ℝ, 0 < l₁ → 0 < l₂ → ∀ (τ₁ τ₂ : ℝ) (s₁ : LocalSchwartzSolution l₁) (s₂ : LocalSchwartzSolution l₂),
    ∀ t₀ : ℝ, t₀ - τ₁ ∈ Icc (-l₁) l₁ → t₀ - τ₂ ∈ Icc (-l₂) l₂ → (∀ y : R3, s₁.u (t₀ - τ₁) y = s₂.u (t₀ - τ₂) y) →
    ∀ t : ℝ, t - τ₁ ∈ Icc (-l₁) l₁ → t - τ₂ ∈ Icc (-l₂) l₂ → ∀ y : R3, s₁.u (t - τ₁) y = s₂.u (t - τ₂) y)
  {e : ℝ}
  (h1_ex : ∀ φ : SchwartzMap R3 ℂ, energy φ ≤ e →
    ∃ v : ℝ → R3 → ℂ, ContDiff ℝ ∞ (Function.uncurry v) ∧ (∀ y, v 0 y = φ y) ∧
      (∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y))
  (φ : SchwartzMap R3 ℂ) {E_v : ℝ} (hEv : E_v ≤ e)
  (hkin : (1 / 2 : ℝ) * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2) ≤ E_v) :
  ∃ v : ℝ → R3 → ℂ, ContDiff ℝ ∞ (Function.uncurry v) ∧
    (∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y) ∧
    (∀ t : ℝ, energy (v t) ≤ E_v) ∧
    (∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t ≥ T, energy (fun z => v t z - Ufree t (φ : R3 → ℂ) z) ≤ ε) := by
 obtain ⟨T₁, u, hT₁_pos, hu_schw, hu_loc, htend_diff, htend_E⟩ := tail_solution_exists φ
 have hu_E_const : ∀ t : ℝ, T₁ < t → energy (u t) = energy (u T₁) := fun t ht => by
  obtain ⟨s, hs⟩ := hu_loc T₁ t le_rfl ht
  have hl_pos : 0 < (t - T₁) / 2 := by linarith
  have h1 : s.u (t - (T₁ + t) / 2) = u t := funext fun y => hs t ⟨ht.le, le_rfl⟩ y
  have h2 : s.u (T₁ - (T₁ + t) / 2) = u T₁ := funext fun y => hs T₁ ⟨le_rfl, ht.le⟩ y
  rw [← h1, ← h2]
  have he1 := hEcons _ hl_pos s (t - (T₁ + t) / 2) ⟨by linarith, by linarith⟩
  have he2 := hEcons _ hl_pos s (T₁ - (T₁ + t) / 2) ⟨by linarith, by linarith⟩
  rw [he1, he2]
 have hEuT₁ : energy (u T₁) = (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2 := by
  have hconst_tend : Tendsto (fun _ : ℝ => energy (u T₁)) atTop (𝓝 (energy (u T₁))) := tendsto_const_nhds
  have hev : (fun t : ℝ => energy (u t)) =ᶠ[atTop] (fun _ : ℝ => energy (u T₁)) := by
   filter_upwards [eventually_gt_atTop T₁] with t ht; exact hu_E_const t ht
  exact tendsto_nhds_unique (hconst_tend.congr' hev.symm) htend_E
 obtain ⟨ψ, hψ⟩ := hu_schw T₁ le_rfl
 have hEψ : energy (ψ : R3 → ℂ) ≤ E_v := by rw [← hψ, hEuT₁]; exact hkin
 obtain ⟨v₀, hv₀_sm, hv₀_0, hv₀_loc⟩ := h1_ex ψ (hEψ.trans hEv)
 let v : ℝ → R3 → ℂ := fun t y => v₀ (t - T₁) y
 have hv_sm : ContDiff ℝ ∞ (Function.uncurry v) :=
  hv₀_sm.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
 have hv_loc : ∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y : R3, s.u t y = v t y := fun l hl => by
  obtain ⟨s₀, hs₀⟩ := hv₀_loc (l + T₁) (by linarith)
  obtain ⟨s, hs⟩ := shift_local_sol hl hT₁_pos.le s₀
  exact ⟨s, fun t ht y => by rw [hs t ht y, hs₀ (t - T₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y]⟩
 have hv_E : ∀ t : ℝ, energy (v t) ≤ E_v := fun t => by
  set l : ℝ := |t| + T₁ + 1
  have hl_pos : 0 < l := by dsimp only [l]; positivity
  obtain ⟨s, hs⟩ := hv_loc l hl_pos
  have ht_mem : t ∈ Icc (-l) l := abs_le.mp (by dsimp only [l]; linarith)
  have hT₁_mem : T₁ ∈ Icc (-l) l := ⟨by dsimp only [l]; linarith [abs_nonneg t], by dsimp only [l]; linarith [abs_nonneg t]⟩
  have hst : s.u t = v t := funext fun y => hs t ht_mem y
  have hsT : s.u T₁ = (ψ : R3 → ℂ) := funext fun y => by rw [hs T₁ hT₁_mem y]; dsimp only [v]; rw [sub_self, hv₀_0 y]
  rw [← hst, hEcons l hl_pos s t ht_mem, ← hEcons l hl_pos s T₁ hT₁_mem, hsT]
  exact hEψ
 have hv_eq_u : ∀ t : ℝ, T₁ ≤ t → ∀ y : R3, v t y = u t y := fun t ht y => by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · dsimp only [v]; rw [sub_self, hv₀_0 y, ← hψ]
  · set b : ℝ := t + 1
    obtain ⟨su, hsu⟩ := hu_loc T₁ b le_rfl (by linarith)
    set lv : ℝ := b + 1
    have hlv_pos : 0 < lv := by dsimp only [lv, b]; linarith
    obtain ⟨sv, hsv⟩ := hv_loc lv hlv_pos
    have h1 := huniq lv ((b - T₁) / 2) hlv_pos (by linarith) 0 ((T₁ + b) / 2) sv su T₁
     (by rw [sub_zero]; exact ⟨by dsimp only [lv, b]; linarith, by dsimp only [lv, b]; linarith⟩)
     ⟨by linarith, by linarith⟩
     (fun z => by
       rw [sub_zero, hsv T₁ ⟨by dsimp only [lv, b]; linarith, by dsimp only [lv, b]; linarith⟩ z,
        hsu T₁ ⟨le_rfl, by linarith⟩ z]; dsimp only [v]; rw [sub_self, hv₀_0 z, ← hψ])
     t (by rw [sub_zero]; exact ⟨by dsimp only [lv, b]; linarith, by dsimp only [lv, b]; linarith⟩)
     ⟨by linarith, by linarith⟩ y
    rw [sub_zero, hsv t ⟨by dsimp only [lv, b]; linarith, by dsimp only [lv, b]; linarith⟩ y,
     hsu t ⟨ht, by linarith⟩ y] at h1
    exact h1
 refine ⟨v, hv_sm, hv_loc, hv_E, fun ε hε => ?_⟩
 obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htend_diff) ε hε)
 refine ⟨max T₁ T₂, fun t ht => ?_⟩
 have h1 : (fun z => v t z - Ufree t (φ : R3 → ℂ) z) = fun z => u t z - Ufree t (φ : R3 → ℂ) z :=
  funext fun z => by rw [hv_eq_u t ((le_max_left _ _).trans ht) z]
 rw [h1]
 have h2 := hT₂ t ((le_max_right _ _).trans ht)
 rw [Real.dist_eq, sub_zero] at h2
 exact (le_abs_self _).trans h2.le

-- Conjugation helpers for sgn = 1 (t -> -∞)
lemma schwartz_conj (φ : SchwartzMap R3 ℂ) :
  ∃ ψ : SchwartzMap R3 ℂ, ∀ x : R3, (ψ : R3 → ℂ) x = starRingEnd ℂ ((φ : R3 → ℂ) x) := by
 have hcd : ContDiff ℝ ∞ (fun x : R3 => starRingEnd ℂ ((φ : R3 → ℂ) x)) :=
  Complex.conjCLE.contDiff.comp φ.smooth'
 have hdec : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : R3, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : R3 => starRingEnd ℂ ((φ : R3 → ℂ) y)) x‖ ≤ C := fun k n => by
  obtain ⟨C, hC⟩ := φ.decay' k n
  refine ⟨max C 0 * ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖, fun x => ?_⟩
  have heq : iteratedFDeriv ℝ n (fun y : R3 => (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((φ : R3 → ℂ) y)) x =
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousMultilinearMap (iteratedFDeriv ℝ n (φ : R3 → ℂ) x) :=
   (Complex.conjCLE : ℂ →L[ℝ] ℂ).iteratedFDeriv_comp_left (φ.smooth'.contDiffAt) (WithTop.coe_le_coe.mpr le_top)
  rw [show (fun y : R3 => starRingEnd ℂ ((φ : R3 → ℂ) y)) = fun y => (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((φ : R3 → ℂ) y) from rfl, heq]
  have hcomp := (Complex.conjCLE : ℂ →L[ℝ] ℂ).norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ n (φ : R3 → ℂ) x)
  calc ‖x‖ ^ k * ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousMultilinearMap (iteratedFDeriv ℝ n (φ : R3 → ℂ) x)‖
    ≤ ‖x‖ ^ k * (‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) x‖) := mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg x) k)
   _ = (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) x‖) * ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ := by ring
   _ ≤ max C 0 * ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ := mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ _)) (norm_nonneg _)
 exact ⟨⟨fun x => starRingEnd ℂ ((φ : R3 → ℂ) x), hcd, hdec⟩, fun _ => rfl⟩

lemma energy_conj_eq (f : R3 → ℂ) (hf : Differentiable ℝ f) :
  energy (fun x => starRingEnd ℂ (f x)) = energy f := by
 unfold energy
 refine integral_congr_ae (Eventually.of_forall fun x => ?_)
 dsimp only
 have hfd : fderiv ℝ (fun y => starRingEnd ℂ (f y)) x = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f x) :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
 rw [hfd]
 simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, RCLike.norm_conj]

lemma Ufree_conj_neg (φ : SchwartzMap R3 ℂ) (t : ℝ) (z : R3) :
  starRingEnd ℂ (Ufree (-t) (fun y => starRingEnd ℂ ((φ : R3 → ℂ) y)) z) = Ufree t (φ : R3 → ℂ) z := by
 unfold Ufree
 rw [fourierInv_apply_eq, fourierInv_apply_eq, ← integral_conj]
 rw [← MeasureTheory.integral_neg_eq_self (fun ξ : R3 => starRingEnd ℂ ((Real.fourierChar (inner ℝ ξ z) : ℂ) * (Complex.exp (((-(4 * Real.pi ^ 2 * -t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * 𝓕 (fun y => starRingEnd ℂ ((φ : R3 → ℂ) y)) ξ))) volume]
 refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
 dsimp only; rw [map_mul, map_mul]
 have h1 : starRingEnd ℂ (Real.fourierChar (inner ℝ (-ξ) z) : ℂ) = (Real.fourierChar (inner ℝ ξ z) : ℂ) := by
  rw [inner_neg_left, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
  simp [Complex.conj_ofReal, map_ofNat]
 have h2 : starRingEnd ℂ (Complex.exp (((-(4 * Real.pi ^ 2 * -t * ‖-ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) =
   Complex.exp (((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
  rw [norm_neg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring
 have h3 : starRingEnd ℂ (𝓕 (fun y => starRingEnd ℂ ((φ : R3 → ℂ) y)) (-ξ)) = 𝓕 (φ : R3 → ℂ) ξ := by
  rw [fourier_apply_eq, fourier_apply_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only; rw [map_mul]
  have hchar : starRingEnd ℂ (Real.fourierChar (-inner ℝ y (-ξ)) : ℂ) = (Real.fourierChar (-inner ℝ y ξ) : ℂ) := by
   rw [inner_neg_right, neg_neg, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
   simp [Complex.conj_ofReal, map_ofNat]
  rw [hchar, starRingEnd_self_apply]
 rw [h1, h2, h3]

lemma conj_time_rev_local_sol {l : ℝ} (s : LocalSchwartzSolution l) :
  ∃ s' : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y : R3, s'.u t y = starRingEnd ℂ (s.u (-t) y) := by
 let u : ℝ → R3 → ℂ := fun t y => starRingEnd ℂ (s.u (-t) y)
 have hmap : MapsTo (fun p : ℝ × R3 => (-p.1, p.2)) (Icc (-l) l ×ˢ univ) (Icc (-l) l ×ˢ univ) :=
  fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, trivial⟩
 have hsm : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (-l) l ×ˢ univ) :=
  Complex.conjCLE.contDiff.comp_contDiffOn (s.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn hmap)
 have hschw : ∀ t ∈ Icc (-l) l, ∃ f : SchwartzMap R3 ℂ, u t = f := fun t ht => by
  obtain ⟨f, hf⟩ := s.schwartz (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨fc, hfc⟩ := schwartz_conj f
  exact ⟨fc, funext fun y => by dsimp only [u]; rw [hf, hfc y]⟩
 have hL10 : IntegrableOn (fun t : ℝ => ∫ x : R3, ‖u t x‖ ^ 10) (Icc (-l) l) volume := by
  have heq : (fun t : ℝ => ∫ x : R3, ‖u t x‖ ^ 10) = (fun r : ℝ => ∫ x : R3, ‖s.u r x‖ ^ 10) ∘ (fun t : ℝ => -t) :=
   funext fun t => integral_congr_ae (Eventually.of_forall fun x => by dsimp only [u, Function.comp_apply]; rw [RCLike.norm_conj])
  rw [heq]
  have hpre : (fun t : ℝ => -t) ⁻¹' Icc (-l) l = Icc (-l) l := by
   ext r; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have h1 := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun r : ℝ => ∫ x : R3, ‖s.u r x‖ ^ 10) (s := Icc (-l) l)).mpr s.L10_loc
  rwa [hpre] at h1
 have hC0 : ∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t ∈ Icc (-l) l, ∀ᵐ x : R3, fderiv ℝ (u t) x = w t x := by
  obtain ⟨w₀, hw₀⟩ := s.C0H1
  let postConj : (R3 →L[ℝ] ℂ) →L[ℝ] (R3 →L[ℝ] ℂ) := ContinuousLinearMap.compL ℝ R3 ℂ ℂ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let liftC : (R3 →₂[volume] R3 →L[ℝ] ℂ) →L[ℝ] (R3 →₂[volume] R3 →L[ℝ] ℂ) := postConj.compLpL 2 volume
  refine ⟨⟨fun t => liftC (w₀ (-t)), liftC.continuous.comp (w₀.continuous.comp continuous_neg)⟩, fun t ht => ?_⟩
  obtain ⟨f, hf⟩ := s.schwartz (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  filter_upwards [hw₀ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, postConj.coeFn_compLp (w₀ (-t))] with x hx hlp
  change fderiv ℝ (u t) x = postConj.compLp (w₀ (-t)) x
  rw [hlp, ← hx]
  have hfd : fderiv ℝ (u t) x = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (s.u (-t)) x) := by
   have hd : DifferentiableAt ℝ (s.u (-t)) x := by rw [hf]; exact (f.smooth 1).differentiable one_ne_zero x
   exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hfd]; rfl
 have hsol : ∀ t ∈ Icc (-l) l, ∀ x : R3, Complex.I * deriv (fun r => u r x) t + Δ (u t) x = ‖u t x‖ ^ 4 * u t x := fun t ht x => by
  have ht' : -t ∈ Icc (-l) l := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hdt : deriv (fun r => u r x) t = -starRingEnd ℂ (deriv (fun r => s.u r x) (-t)) := by
   by_cases hd : DifferentiableAt ℝ (fun r => s.u r x) (-t)
   · have h1 : HasDerivAt (fun r => s.u (-r) x) (-deriv (fun r => s.u r x) (-t)) t := by
      simpa only [Function.comp_def, neg_one_smul] using HasDerivAt.scomp (h := fun r : ℝ => -r) t hd.hasDerivAt (hasDerivAt_id' t).neg
     have h2 : HasDerivAt (fun r => u r x) ((Complex.conjCLE : ℂ →L[ℝ] ℂ) (-deriv (fun r => s.u r x) (-t))) t :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h1
     simpa only [map_neg, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using h2.deriv
   · have hnd : ¬ DifferentiableAt ℝ (fun r => u r x) t := fun hdu => by
      have h1 : (fun r => s.u r x) = fun r => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (u (-r) x) := funext fun r => by
       dsimp only [u]; rw [neg_neg, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_self_apply]
      rw [h1] at hd
      have hdu' : DifferentiableAt ℝ (fun r => u r x) (-(-t)) := by rwa [neg_neg]
      exact hd ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp (-t) (hdu'.comp (-t) differentiableAt_id.neg))
     rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, map_zero, neg_zero]
  have hlap : Δ (u t) x = starRingEnd ℂ (Δ (s.u (-t)) x) := by
   obtain ⟨f, hf⟩ := s.schwartz (-t) ht'
   rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (u t) (EuclideanSpace.basisFun (Fin 3) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (s.u (-t)) (EuclideanSpace.basisFun (Fin 3) ℝ),
    map_sum]
   refine Finset.sum_congr rfl fun j _ => ?_
   have heq : iteratedFDeriv ℝ 2 (u t) x = (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousMultilinearMap (iteratedFDeriv ℝ 2 (s.u (-t)) x) := by
    have hcd2 : ContDiffAt ℝ 2 (s.u (-t)) x := by rw [hf]; exact (f.smooth 2).contDiffAt
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).iteratedFDeriv_comp_left hcd2 le_rfl
   rw [heq]; rfl
  rw [hdt, hlap]
  have hs_sol := s.solution (-t) ht' x
  have hconj := congrArg (starRingEnd ℂ) hs_sol
  simp only [map_add, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal] at hconj
  have hnorm_eq : (‖u t x‖ : ℂ) ^ 4 * u t x = (‖s.u (-t) x‖ : ℂ) ^ 4 * starRingEnd ℂ (s.u (-t) x) := by
   dsimp only [u]; rw [RCLike.norm_conj]
  rw [hnorm_eq, ← hconj]; ring
 exact ⟨⟨u, hsm, hschw, hL10, hC0, hsol⟩, fun _ _ _ => rfl⟩

lemma h2_wave_main
  (hEcons : ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0))
  (huniq : ∀ l₁ l₂ : ℝ, 0 < l₁ → 0 < l₂ → ∀ (τ₁ τ₂ : ℝ) (s₁ : LocalSchwartzSolution l₁) (s₂ : LocalSchwartzSolution l₂),
    ∀ t₀ : ℝ, t₀ - τ₁ ∈ Icc (-l₁) l₁ → t₀ - τ₂ ∈ Icc (-l₂) l₂ → (∀ y : R3, s₁.u (t₀ - τ₁) y = s₂.u (t₀ - τ₂) y) →
    ∀ t : ℝ, t - τ₁ ∈ Icc (-l₁) l₁ → t - τ₂ ∈ Icc (-l₂) l₂ → ∀ y : R3, s₁.u (t - τ₁) y = s₂.u (t - τ₂) y)
  (e : ℝ)
  (h1_ex : ∀ φ : SchwartzMap R3 ℂ, energy φ ≤ e →
    ∃ v : ℝ → R3 → ℂ, ContDiff ℝ ∞ (Function.uncurry v) ∧ (∀ y, v 0 y = φ y) ∧
      (∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y))
  (φ : SchwartzMap R3 ℂ) (E_v : ℝ) (hEv : E_v ≤ e)
  (hkin : (1 / 2 : ℝ) * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2) ≤ E_v)
  (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1) :
  ∃ v : ℝ → R3 → ℂ, ContDiff ℝ ∞ (Function.uncurry v) ∧
    (∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y) ∧
    (∀ t : ℝ, energy (v t) ≤ E_v) ∧
    (sgn = 1 → ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t ≤ -T, energy (fun z => v t z - Ufree t (φ : R3 → ℂ) z) ≤ ε) ∧
    (sgn = -1 → ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t ≥ T, energy (fun z => v t z - Ufree t (φ : R3 → ℂ) z) ≤ ε) := by
 rcases hsgn with rfl | rfl
 · obtain ⟨φc, hφc⟩ := schwartz_conj φ
   have hkin_c : (1 / 2 : ℝ) * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φc : R3 → ℂ) y (e3 j)‖ ^ 2) ≤ E_v := by
    have heq : ∀ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φc : R3 → ℂ) y (e3 j)‖ ^ 2 = ∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (e3 j)‖ ^ 2 := fun j => by
     refine integral_congr_ae (Eventually.of_forall fun y => ?_)
     dsimp only
     have hfn : (φc : R3 → ℂ) = fun z => starRingEnd ℂ ((φ : R3 → ℂ) z) := funext hφc
     have hfd : fderiv ℝ (φc : R3 → ℂ) y = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (φ : R3 → ℂ) y) := by
      rw [hfn]; exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y ((φ.smooth 1).differentiable one_ne_zero y).hasFDerivAt).fderiv
     rw [hfd]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, RCLike.norm_conj]
    simp_rw [heq]; exact hkin
   obtain ⟨w, hw_sm, hw_loc, hw_E, hw_scat⟩ := h2_wave_neg hEcons huniq h1_ex φc hEv hkin_c
   let v : ℝ → R3 → ℂ := fun t y => starRingEnd ℂ (w (-t) y)
   have hv_sm : ContDiff ℝ ∞ (Function.uncurry v) :=
    Complex.conjCLE.contDiff.comp (hw_sm.comp (contDiff_fst.neg.prodMk contDiff_snd))
   have hv_loc : ∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y : R3, s.u t y = v t y := fun l hl => by
    obtain ⟨sw, hsw⟩ := hw_loc l hl
    obtain ⟨sv, hsv⟩ := conj_time_rev_local_sol sw
    exact ⟨sv, fun t ht y => by rw [hsv t ht y, hsw (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ y]⟩
   have hv_E : ∀ t : ℝ, energy (v t) ≤ E_v := fun t => by
    have hd : Differentiable ℝ (w (-t)) := fun y =>
     ((hw_sm.differentiable (by simp)).comp (differentiable_const (-t) |>.prodMk differentiable_id)) y
    dsimp only [v]; rw [energy_conj_eq (w (-t)) hd]; exact hw_E (-t)
   refine ⟨v, hv_sm, hv_loc, hv_E, fun _ ε hε => ?_, fun h => absurd h (by decide)⟩
   obtain ⟨T, hT⟩ := hw_scat ε hε
   refine ⟨T, fun t ht => ?_⟩
   have hdiff_eq : (fun z => v t z - Ufree t (φ : R3 → ℂ) z) = fun z => starRingEnd ℂ (w (-t) z - Ufree (-t) (φc : R3 → ℂ) z) := funext fun z => by
    dsimp only [v]; rw [map_sub, show (φc : R3 → ℂ) = fun y => starRingEnd ℂ ((φ : R3 → ℂ) y) from funext hφc, Ufree_conj_neg φ t z]
   have hdiff_d : Differentiable ℝ (fun z => w (-t) z - Ufree (-t) (φc : R3 → ℂ) z) := by
    have hd1 : Differentiable ℝ (w (-t)) := fun y =>
     ((hw_sm.differentiable (by simp)).comp (differentiable_const (-t) |>.prodMk differentiable_id)) y
    obtain ⟨ψu, hψu⟩ := schwartz_Ufree_exists φc (-t)
    have hd2 : Differentiable ℝ (Ufree (-t) (φc : R3 → ℂ)) := by rw [← hψu]; exact (ψu.smooth 1).differentiable one_ne_zero
    exact hd1.sub hd2
   rw [hdiff_eq, energy_conj_eq _ hdiff_d]
   exact hT (-t) (by linarith)
 · obtain ⟨v, hv_sm, hv_loc, hv_E, hv_scat⟩ := h2_wave_neg hEcons huniq h1_ex φ hEv hkin
   exact ⟨v, hv_sm, hv_loc, hv_E, fun h => absurd h (by decide), fun _ => hv_scat⟩

end NLSCriticalSubcritR4H1H2

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H1_R1.H2 :=
  NLSCriticalSubcritR4H1H2.h2_wave_main
