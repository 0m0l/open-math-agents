import OMAStatements.S_mo_374139
import Mathlib

-- Problem: Green operator of elliptic differential operator and radius of convergence
-- Upstream: formal-conjectures statements/mo-374139.lean:0 (declaration OMA.S_mo_374139.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10df77ba5cc772c9e091226e1da220be5cd3a96b/proofs/mo-307301.lean#L2280-L2350 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10df77ba5cc772c9e091226e1da220be5cd3a96b/statements/mo-307301.lean

section

namespace OMA.S_mo_307301

open scoped Topology ContDiff

open Set

abbrev Coord (n : ℕ) := Fin n → ℝ

end OMA.S_mo_307301

end

namespace OMA.Mo307301Proof

open Set Filter MeasureTheory Matrix

open scoped Topology ContDiff BigOperators

open OMA.S_mo_307301

noncomputable def eVec {n : ℕ} (i : Fin n) : Coord n :=
  Pi.single i 1

noncomputable def pDeriv {n : ℕ} (i : Fin n) (F : Coord n → ℝ) (x : Coord n) : ℝ :=
  fderiv ℝ F x (eVec i)

noncomputable def iterPDeriv {n : ℕ} (i : Fin n) : ℕ → (Coord n → ℝ) → Coord n → ℝ
  | 0, F => F
  | m + 1, F => pDeriv i (iterPDeriv i m F)

abbrev Freq (n : ℕ) := Fin n → ℤ

noncomputable def l1Freq {n : ℕ} (ξ : Freq n) : ℝ :=
  ∑ i : Fin n, |(ξ i : ℝ)|

lemma l1Freq_nonneg {n : ℕ} (ξ : Freq n) : 0 ≤ l1Freq ξ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma summable_int_one_add_sq_inv :
    Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) := by
  have hp : Summable (fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hnat : Summable (fun j : ℕ => (1 + (j : ℝ) ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1] at hp ⊢
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hp
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
    exact inv_anti₀ hpos (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun j => by push_cast; ring_nf⟩

lemma summable_freq_inv_pow (n : ℕ) :
    Summable (fun ξ : Freq n => ∏ i : Fin n, (1 + (ξ i : ℝ) ^ 2)⁻¹) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    let e : ℤ × Freq m ≃ Freq (m + 1) := Fin.consEquiv fun _ => ℤ
    have hnn1 : ∀ k : ℤ, 0 ≤ (1 + (k : ℝ) ^ 2)⁻¹ := fun k =>
      inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _))
    have hnn2 : ∀ ξ' : Freq m, 0 ≤ ∏ i : Fin m, (1 + (ξ' i : ℝ) ^ 2)⁻¹ := fun ξ' =>
      Finset.prod_nonneg fun i _ => hnn1 (ξ' i)
    have hprod : Summable (fun p : ℤ × Freq m =>
        (1 + (p.1 : ℝ) ^ 2)⁻¹ * ∏ i : Fin m, (1 + (p.2 i : ℝ) ^ 2)⁻¹) :=
      (summable_prod_of_nonneg fun p => mul_nonneg (hnn1 p.1) (hnn2 p.2)).mpr
        ⟨fun k => ih.mul_left (1 + (k : ℝ) ^ 2)⁻¹,
         by simpa only [tsum_mul_left] using summable_int_one_add_sq_inv.mul_right _⟩
    have hcongr : ∀ p : ℤ × Freq m,
        (1 + (p.1 : ℝ) ^ 2)⁻¹ * (∏ i : Fin m, (1 + (p.2 i : ℝ) ^ 2)⁻¹) =
          ∏ i : Fin (m + 1), (1 + (e p i : ℝ) ^ 2)⁻¹ := fun p => by
      have h1 : e p = Fin.cons p.1 p.2 := rfl
      rw [h1, Fin.prod_univ_succ]; rfl
    exact (Equiv.summable_iff e).mp (hprod.congr hcongr)

lemma summable_one_add_l1Freq_inv (n : ℕ) :
    Summable (fun ξ : Freq n => ((1 + l1Freq ξ) ^ (2 * n))⁻¹) := by
  refine Summable.of_nonneg_of_le
    (fun ξ => inv_nonneg.mpr (pow_nonneg (by linarith [l1Freq_nonneg ξ]) _))
    (fun ξ => ?_) (summable_freq_inv_pow n)
  have hP_pos : 0 < ∏ j : Fin n, (1 + (ξ j : ℝ) ^ 2) :=
    Finset.prod_pos fun j _ => by positivity
  have hfac : ∀ j : Fin n, 1 + (ξ j : ℝ) ^ 2 ≤ (1 + l1Freq ξ) ^ 2 := fun j => by
    have hj : |(ξ j : ℝ)| ≤ l1Freq ξ :=
      Finset.single_le_sum (f := fun i => |(ξ i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_abs (ξ j : ℝ), abs_nonneg (ξ j : ℝ), l1Freq_nonneg ξ]
  have hprod : (∏ j : Fin n, (1 + (ξ j : ℝ) ^ 2)) ≤ (1 + l1Freq ξ) ^ (2 * n) :=
    (Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => hfac j).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul])
  have hpinv : (∏ i : Fin n, (1 + (ξ i : ℝ) ^ 2)⁻¹) = (∏ i : Fin n, (1 + (ξ i : ℝ) ^ 2))⁻¹ :=
    Finset.prod_inv_distrib (s := Finset.univ) (f := fun i : Fin n => 1 + (ξ i : ℝ) ^ 2)
  rw [hpinv]
  exact inv_anti₀ hP_pos hprod

noncomputable def phaseCLM {n : ℕ} (ξ : Freq n) : Coord n →L[ℝ] ℝ :=
  ∑ i : Fin n, (ξ i : ℝ) • ContinuousLinearMap.proj (R := ℝ) i

lemma phaseCLM_apply {n : ℕ} (ξ : Freq n) (z : Coord n) :
    phaseCLM ξ z = ∑ i : Fin n, (ξ i : ℝ) * z i := by
  simp [phaseCLM, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]

noncomputable def expMode {n : ℕ} (ξ : Freq n) (z : Coord n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (phaseCLM ξ z : ℂ))

lemma norm_expMode {n : ℕ} (ξ : Freq n) (z : Coord n) : ‖expMode ξ z‖ = 1 := by
  unfold expMode
  have h : 2 * (Real.pi : ℂ) * Complex.I * (phaseCLM ξ z : ℂ) =
      ((2 * Real.pi * phaseCLM ξ z : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma contDiff_expMode {n : ℕ} (ξ : Freq n) : ContDiff ℝ ∞ (expMode ξ) := by
  unfold expMode
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (phaseCLM ξ).contDiff))

noncomputable def cubeSet (n : ℕ) : Set (Coord n) :=
  Set.pi Set.univ fun _ : Fin n => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)

lemma measurableSet_cubeSet (n : ℕ) : MeasurableSet (cubeSet n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma isCompact_cubeSet (n : ℕ) : IsCompact (cubeSet n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma volume_cubeSet (n : ℕ) : volume (cubeSet n) = 1 := by
  rw [cubeSet, MeasureTheory.volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc]
  norm_num

noncomputable def fCoeffC {n : ℕ} (F : Coord n → ℂ) (ξ : Freq n) : ℂ :=
  ∫ z in cubeSet n, expMode (-ξ) z * F z

noncomputable def fCoeff {n : ℕ} (F : Coord n → ℝ) (ξ : Freq n) : ℂ :=
  fCoeffC (fun z => (F z : ℂ)) ξ

lemma norm_fCoeff_le {n : ℕ} {F : Coord n → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ z ∈ cubeSet n, |F z| ≤ M) (ξ : Freq n) :
    ‖fCoeff F ξ‖ ≤ M := by
  unfold fCoeff fCoeffC
  refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := M)
    (by rw [volume_cubeSet]; exact ENNReal.one_lt_top)
    fun z hz => ?_).trans ?_
  · rw [norm_mul, norm_expMode, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hbd z hz
  · simp [Measure.real, volume_cubeSet]

lemma expMode_insertNth {m : ℕ} (i : Fin (m + 1)) (η : Freq (m + 1)) (t : ℝ) (y : Coord m) :
    expMode η (i.insertNth t y) =
      expMode (fun j => η (i.succAbove j)) y *
        Complex.exp (2 * Real.pi * Complex.I * (η i : ℂ) * (t : ℂ)) := by
  unfold expMode
  rw [← Complex.exp_add]; congr 1
  simp only [phaseCLM_apply, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

lemma fCoeffC_split {m : ℕ} (i : Fin (m + 1)) {G : Coord (m + 1) → ℂ} (hG : Continuous G)
    (ξ : Freq (m + 1)) :
    fCoeffC G ξ = ∫ y in cubeSet m, expMode (-(fun j => ξ (i.succAbove j))) y *
      (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ i : ℂ) * (t : ℂ))) *
          G (i.insertNth t y)) := by
  unfold fCoeffC
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  let I1 : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hpre : e.symm ⁻¹' cubeSet (m + 1) = I1 ×ˢ cubeSet m := by
    ext ⟨t, y⟩
    simp only [cubeSet, I1, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact ⟨fun h => ⟨by simpa using h i, fun j => by simpa using h (i.succAbove j)⟩,
      fun ⟨hi, hj⟩ k => by
        by_cases hki : k = i
        · subst hki; simpa using hi
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simpa using hj j⟩
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding _ (cubeSet (m + 1)), hpre]
  let H : ℝ × Coord m → ℂ := fun p => expMode (-ξ) (e.symm p) * G (e.symm p)
  have he_cont : Continuous e.symm := continuous_pi fun k => by
    by_cases h : k = i
    · subst h
      have hfst : (fun p : ℝ × Coord m => e.symm p k) = Prod.fst := by ext p; simp [e]
      exact hfst ▸ continuous_fst
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
      have hsnd : (fun p : ℝ × Coord m => e.symm p (i.succAbove j)) = fun p => p.2 j := by
        ext p; simp [e]
      exact hsnd ▸ ((continuous_apply j).comp continuous_snd)
  have hH_cont : Continuous H :=
    ((contDiff_expMode (-ξ)).continuous.comp he_cont).mul (hG.comp he_cont)
  have hH_int : IntegrableOn H (I1 ×ˢ cubeSet m) volume :=
    hH_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_cubeSet m))
  change ∫ p in I1 ×ˢ cubeSet m, H p = _
  have hvol : (volume : Measure (ℝ × Coord m)) = volume.prod volume := rfl
  have hH_int' : IntegrableOn H (I1 ×ˢ cubeSet m) (volume.prod volume) := hH_int
  rw [hvol, MeasureTheory.setIntegral_prod _ hH_int']
  have hH_rst : Integrable H ((volume.restrict I1).prod (volume.restrict (cubeSet m))) := by
    rwa [Measure.prod_restrict]
  rw [MeasureTheory.integral_integral_swap hH_rst]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_cubeSet m) fun y _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  have he : e.symm (t, y) = i.insertNth t y := rfl
  simp only [H, he, expMode_insertNth]
  have h1 : (fun j : Fin m => (-ξ) (i.succAbove j)) = -(fun j => ξ (i.succAbove j)) := rfl
  have h2 : 2 * Real.pi * Complex.I * (((-ξ) i : ℤ) : ℂ) * (t : ℂ) =
      -(2 * Real.pi * Complex.I * (ξ i : ℂ) * (t : ℂ)) := by
    simp only [Pi.neg_apply, Int.cast_neg]; ring
  rw [h1, h2, mul_assoc]

lemma fCoeff_pDeriv {n : ℕ} (i : Fin n) {F : Coord n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ z : Coord n, 3 / 8 < ‖z‖ → F z = 0) (ξ : Freq n) :
    fCoeff (pDeriv i F) ξ = (2 * Real.pi * Complex.I * (ξ i : ℂ)) * fCoeff F ξ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hpF_cd : ContDiff ℝ ∞ (pDeriv i F) := by
      unfold pDeriv
      exact ((ContinuousLinearMap.apply ℝ ℝ (eVec i)).contDiff.comp
        (hF.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)))
    unfold fCoeff
    rw [fCoeffC_split i (G := fun z =>
      (pDeriv i F z : ℂ)) (Complex.continuous_ofReal.comp hpF_cd.continuous),
      fCoeffC_split i (G := fun z => (F z : ℂ)) (Complex.continuous_ofReal.comp hF.continuous),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_cubeSet m) fun y _ => ?_
    let α : ℂ := 2 * Real.pi * Complex.I * (ξ i : ℂ)
    change expMode (-(fun j => ξ (i.succAbove j))) y *
        (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          Complex.exp (-(α * (t : ℂ))) * (pDeriv i F (i.insertNth t y) : ℂ)) =
      α * (expMode (-(fun j => ξ (i.succAbove j))) y *
        (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          Complex.exp (-(α * (t : ℂ))) * (F (i.insertNth t y) : ℂ)))
    suffices h1d : (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          Complex.exp (-(α * (t : ℂ))) * (pDeriv i F (i.insertNth t y) : ℂ)) =
        α * (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          Complex.exp (-(α * (t : ℂ))) * (F (i.insertNth t y) : ℂ)) by
      rw [h1d]; ring
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
    let u : ℝ → ℂ := fun t => Complex.exp (-(α * (t : ℂ)))
    let u' : ℝ → ℂ := fun t => -α * u t
    let v : ℝ → ℂ := fun t => (F (i.insertNth t y) : ℂ)
    let v' : ℝ → ℂ := fun t => (pDeriv i F (i.insertNth t y) : ℂ)
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => -(α * (s : ℂ))) (-α) t :=
        (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α).neg).congr_deriv (by simp)
      simpa [u, u', mul_comm] using h1.cexp
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t => by
      have hins : HasDerivAt (fun s : ℝ => i.insertNth s y) (eVec i) t := by
        rw [hasDerivAt_pi]; intro j
        by_cases hji : j = i
        · subst hji; simp only [Fin.insertNth_apply_same, eVec, Pi.single_eq_same];
          exact hasDerivAt_id' t
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simpa [eVec, Fin.succAbove_ne] using hasDerivAt_const t (y k)
      have hFr : HasDerivAt (fun s : ℝ => F (i.insertNth s y)) (pDeriv i F (i.insertNth t y)) t :=
        ((hF.contDiffAt.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠
          0)).hasFDerivAt).comp_hasDerivAt
          t hins
      refine ((Complex.ofRealCLM.hasFDerivAt (x :=
        F (i.insertNth t y))).comp_hasDerivAt t hFr).congr_deriv ?_
      simp [v']
    have hu'_cont : Continuous u' :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul Complex.continuous_ofReal)))
    have hv'_cont : Continuous v' :=
      Complex.continuous_ofReal.comp (hpF_cd.continuous.comp
        (continuous_pi fun k => by
          by_cases h : k = i
          · rw [h]
            have h1 : (fun s : ℝ => Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i s y i) = id :=
              by
              ext s; exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) => ℝ) i s y
            rw [h1]; exact continuous_id
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
            have h1 : (fun s : ℝ => Fin.insertNth (α := fun _ : Fin (m + 1) =>
              ℝ) i s y (i.succAbove j)) =
                fun _ => y j := by
              ext s; exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) i s y j
            rw [h1]; exact continuous_const))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (fun t _ => hu t) (fun t _ => hv t)
      (hu'_cont.intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2 : ℝ))
      (hv'_cont.intervalIntegrable (-(1 / 2 : ℝ)) (1 / 2 : ℝ))
    have hbd_zero : ∀ t : ℝ, |t| = 1 / 2 → v t = 0 := fun t ht => by
      let pt : Coord (m + 1) := Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i t y
      have hnt : 3 / 8 < ‖pt‖ := by
        have hle : |t| ≤ ‖pt‖ := by
          have hp : pt i = t := Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) => ℝ) i t y
          simpa [hp, Real.norm_eq_abs] using norm_le_pi_norm pt i
        linarith
      simp [v, pt, hsupp pt hnt]
    have hv_top : v (1 / 2) = 0 := hbd_zero _ (by norm_num)
    have hv_bot : v (-(1 / 2)) = 0 := hbd_zero _ (by norm_num)
    change ∫ t in (-(1 / 2 : ℝ))..(1 / 2), u t * v' t =
      α * ∫ t in (-(1 / 2 : ℝ))..(1 / 2), u t * v t
    rw [hibp, hv_top, hv_bot, mul_zero, mul_zero, sub_self, zero_sub]
    have heq : (fun t : ℝ => u' t * v t) = fun t => (-α) * (u t * v t) := by
      ext t; simp [u', mul_assoc]
    simp_rw [heq, intervalIntegral.integral_const_mul]
    ring

lemma contDiff_iterPDeriv {n : ℕ} (i : Fin n) (k : ℕ) {F : Coord n → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (iterPDeriv i k F) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    exact (ContinuousLinearMap.apply ℝ ℝ (eVec i)).contDiff.comp
      (ih.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))

lemma supp_iterPDeriv {n : ℕ} (i : Fin n) (k : ℕ) {F : Coord n → ℝ}
    (hsupp : ∀ z : Coord n, 3 / 8 < ‖z‖ → F z = 0) :
    ∀ z : Coord n, 3 / 8 < ‖z‖ → iterPDeriv i k F z = 0 := by
  induction k with
  | zero => exact hsupp
  | succ k ih =>
    intro z hz
    have hopen : IsOpen {w : Coord n | (3 / 8 : ℝ) < ‖w‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : iterPDeriv i k F =ᶠ[𝓝 z] (0 : Coord n → ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => ih w hw
    simp [iterPDeriv, pDeriv, hev.fderiv_eq]

lemma fCoeff_iterPDeriv {n : ℕ} (i : Fin n) (k : ℕ) {F : Coord n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ z : Coord n, 3 / 8 < ‖z‖ → F z = 0) (ξ : Freq n) :
    fCoeff (iterPDeriv i k F) ξ = (2 * Real.pi * Complex.I * (ξ i : ℂ)) ^ k * fCoeff F ξ := by
  induction k with
  | zero => simp [iterPDeriv]
  | succ k ih =>
    rw [iterPDeriv, fCoeff_pDeriv i (contDiff_iterPDeriv i k hF) (supp_iterPDeriv i k hsupp),
      ih, pow_succ']
    ring

noncomputable def fCoeffDecayConst (n s : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ (s + 2 * n)) * ∑' ξ : Freq n, ((1 + l1Freq ξ) ^ (2 * n))⁻¹

lemma summable_weighted_fCoeff_bound {n : ℕ} (s : ℕ) {F : Coord n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hsupp : ∀ z : Coord n, 3 / 8 < ‖z‖ → F z = 0) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ k ≤ s + 2 * n, ∀ z ∈ cubeSet n,
      |F z| ≤ M ∧ ∀ i : Fin n, |iterPDeriv i k F z| ≤ M) :
    Summable (fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖) ∧
      (∑' ξ : Freq n, (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖) ≤ fCoeffDecayConst n s * M := by
  let N : ℕ := s + 2 * n
  have hpt : ∀ ξ : Freq n,
      (1 + l1Freq ξ) ^ N * ‖fCoeff F ξ‖ ≤ ((n + 1 : ℝ) ^ N) * M := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 : ‖fCoeff F 0‖ ≤ M := norm_fCoeff_le hM (fun z hz => (hbd 0 (Nat.zero_le _) z hz).1) 0
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ N := one_le_pow₀ (by linarith)
      simp only [l1Freq, Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero, add_zero,
        one_pow, one_mul]
      exact h0.trans (le_mul_of_one_le_left hM h1)
    · have hex : ∃ i : Fin n, ξ i ≠ 0 := by
        by_contra h; push Not at h; exact hξ (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => |(ξ j : ℝ)|) hne
      have hi1 : (1 : ℝ) ≤ |(ξ i : ℝ)| := by
        have h1 : (1 : ℝ) ≤ |(ξ i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
        exact h1.trans (himax i₀ (Finset.mem_univ i₀))
      have hl1 : 1 + l1Freq ξ ≤ (n + 1 : ℝ) * |(ξ i : ℝ)| := by
        have hsum : l1Freq ξ ≤ (n : ℝ) * |(ξ i : ℝ)| := by
          unfold l1Freq
          calc ∑ j : Fin n, |(ξ j : ℝ)|
              ≤ ∑ _j : Fin n, |(ξ i : ℝ)| := Finset.sum_le_sum fun j hj => himax j hj
            _ = (n : ℝ) * |(ξ i : ℝ)| := by simp
        nlinarith
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hiter : (2 * Real.pi * |(ξ i : ℝ)|) ^ N * ‖fCoeff F ξ‖ ≤ M := by
        have hfc := congrArg norm (fCoeff_iterPDeriv i N hF hsupp ξ)
        rw [norm_mul, norm_pow] at hfc
        have hbase : ‖(2 * Real.pi * Complex.I * (ξ i : ℂ))‖ = 2 * Real.pi * |(ξ i : ℝ)| := by
          simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        rw [hbase] at hfc
        rw [← hfc]
        exact norm_fCoeff_le hM (fun z hz => (hbd N le_rfl z hz).2 i) ξ
      have hle_pow : |(ξ i : ℝ)| ^ N ≤ (2 * Real.pi * |(ξ i : ℝ)|) ^ N :=
        pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) h2pi) N
      calc (1 + l1Freq ξ) ^ N * ‖fCoeff F ξ‖
          ≤ ((n + 1 : ℝ) * |(ξ i : ℝ)|) ^ N * ‖fCoeff F ξ‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [l1Freq_nonneg ξ]) hl1 N)
              (norm_nonneg _)
        _ = ((n + 1 : ℝ) ^ N) * (|(ξ i : ℝ)| ^ N * ‖fCoeff F ξ‖) := by rw [mul_pow, mul_assoc]
        _ ≤ ((n + 1 : ℝ) ^ N) * ((2 * Real.pi * |(ξ i : ℝ)|) ^ N * ‖fCoeff F ξ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_pow (norm_nonneg _))
              (by positivity)
        _ ≤ ((n + 1 : ℝ) ^ N) * M := mul_le_mul_of_nonneg_left hiter (by positivity)
  have hdom : ∀ ξ : Freq n,
      (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖ ≤
        ((n + 1 : ℝ) ^ N * M) * ((1 + l1Freq ξ) ^ (2 * n))⁻¹ := fun ξ => by
    have hpos : 0 < (1 + l1Freq ξ) ^ (2 * n) := pow_pos (by linarith [l1Freq_nonneg ξ]) _
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpow_eq : (1 + l1Freq ξ) ^ s * (1 + l1Freq ξ) ^ (2 * n) = (1 + l1Freq ξ) ^ N :=
      (pow_add _ s (2 * n)).symm
    calc (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖ * (1 + l1Freq ξ) ^ (2 * n)
        = ((1 + l1Freq ξ) ^ s * (1 + l1Freq ξ) ^ (2 * n)) * ‖fCoeff F ξ‖ := by ring
      _ = (1 + l1Freq ξ) ^ N * ‖fCoeff F ξ‖ := by rw [hpow_eq]
      _ ≤ (n + 1 : ℝ) ^ N * M := hpt ξ
  have hsum_maj : Summable fun ξ : Freq n =>
      ((n + 1 : ℝ) ^ N * M) * ((1 + l1Freq ξ) ^ (2 * n))⁻¹ :=
    (summable_one_add_l1Freq_inv n).mul_left _
  have hsum : Summable fun ξ : Freq n => (1 + l1Freq ξ) ^ s * ‖fCoeff F ξ‖ :=
    Summable.of_nonneg_of_le (fun ξ =>
      mul_nonneg (pow_nonneg (by linarith [l1Freq_nonneg ξ]) s) (norm_nonneg _)) hdom hsum_maj
  refine ⟨hsum, (hsum.tsum_le_tsum hdom hsum_maj).trans ?_⟩
  rw [tsum_mul_left]; unfold fCoeffDecayConst N; linarith


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10df77ba5cc772c9e091226e1da220be5cd3a96b/proofs/mo-307301.lean#L2354-L2519 (via LTS Wiki)
lemma expMode_zero {n : ℕ} (z : Coord n) : expMode (0 : Freq n) z = 1 := by
  simp [expMode, phaseCLM_apply]

noncomputable def evalSeries {n : ℕ} (c : Freq n → ℂ) (z : Coord n) : ℂ :=
  ∑' ξ : Freq n, c ξ * expMode ξ z

lemma evalSeries_fCoeffC_eq : ∀ {n : ℕ} {G : Coord n → ℂ}, Continuous G →
    (∀ z : Coord n, 3 / 8 < ‖z‖ → G z = 0) →
    Summable (fun ξ : Freq n => ‖fCoeffC G ξ‖) →
    ∀ {z : Coord n}, (∀ i : Fin n, |z i| < 1 / 2) →
      evalSeries (fCoeffC G) z = G z
  | 0, G, _, _, _, z, _ => by
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    unfold evalSeries fCoeffC
    rw [tsum_fintype]
    have huniv : (Finset.univ : Finset (Freq 0)) = {0} := by
      ext ξ; exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim ξ 0), fun _ =>
        Finset.mem_univ ξ⟩
    rw [huniv, Finset.sum_singleton, neg_zero, expMode_zero, mul_one]
    have hconst : ∀ w : Coord 0, expMode 0 w * G w = G 0 := fun w => by
      rw [expMode_zero, one_mul, Subsingleton.elim w 0]
    simp_rw [hconst]
    rw [MeasureTheory.setIntegral_const, Measure.real, volume_cubeSet]
    simp
  | m + 1, G, hG, hsupp, hsum, z, hz => by
    let eFreq : ℤ × Freq m ≃ Freq (m + 1) := Fin.consEquiv fun _ => ℤ
    have hsum_pair : Summable fun p : ℤ × Freq m => ‖fCoeffC G (eFreq p)‖ :=
      eFreq.summable_iff.mpr hsum
    
    let slice : ℤ → Coord m → ℂ := fun k y =>
      ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) * G (Fin.cons t y)
    have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : Coord (m + 1), ‖G w‖ ≤ M := by
      obtain ⟨w₀, _, hw₀⟩ := (isCompact_closedBall (0 : Coord (m + 1)) 1).exists_isMaxOn
        ⟨0, by simp⟩ hG.norm.continuousOn
      refine ⟨‖G w₀‖, norm_nonneg _, fun w => ?_⟩
      by_cases hw : ‖w‖ ≤ 1
      · exact hw₀ (by simpa using hw)
      · push Not at hw
        rw [hsupp w (by linarith), norm_zero]; exact norm_nonneg _
    obtain ⟨M, _, hM⟩ := hM_exists
    have hslice_cont : ∀ k : ℤ, Continuous (slice k) := fun k => by
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ : ℝ => M)
        (fun y => ((Complex.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul Complex.continuous_ofReal))).mul
          (hG.comp (show Continuous fun t : ℝ => (Fin.cons t y : Coord (m +
            1)) from continuous_pi (Fin.cases continuous_id fun _ =>
            continuous_const)))).aestronglyMeasurable)
        (fun y => Filter.Eventually.of_forall fun t => by
          have hexp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))‖ = 1 := by
            have : -(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
                ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp, one_mul]; exact hM _)
        (MeasureTheory.integrableOn_const (by simp))
        (Filter.Eventually.of_forall fun t => continuous_const.mul
          (hG.comp (show Continuous fun y : Coord m => (Fin.cons t y : Coord (m +
            1)) from continuous_pi (Fin.cases continuous_const fun j => continuous_apply j))))
    have hslice_supp : ∀ k : ℤ, ∀ y : Coord m, 3 / 8 < ‖y‖ → slice k y = 0 := fun k y hy => by
      have hzero : ∀ t : ℝ, G (Fin.cons t y) = 0 := fun t => by
        have hle : ‖y‖ ≤ ‖(Fin.cons t y : Coord (m + 1))‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
            simpa using norm_le_pi_norm (Fin.cons t y : Coord (m + 1)) j.succ
        exact hsupp _ (lt_of_lt_of_le hy hle)
      simp [slice, hzero]
    have hslice_fc : ∀ (k : ℤ) (ξ' : Freq m),
        fCoeffC (slice k) ξ' = fCoeffC G (Fin.cons k ξ') := fun k ξ' => by
      have hsp := fCoeffC_split (0 : Fin (m + 1)) hG (Fin.cons k ξ')
      have h1 : (fun j : Fin m => (Fin.cons k ξ' : Freq (m + 1)) ((0 : Fin (m + 1)).succAbove j)) =
        ξ' := rfl
      have h2 : (Fin.cons k ξ' : Freq (m + 1)) 0 = k := rfl
      have h3 : ∀ (t : ℝ) (w : Coord m), Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) 0 t w =
        Fin.cons t w := fun t w => by ext j; refine Fin.cases rfl (fun _ => rfl) j
      simp_rw [h1, h2, h3] at hsp
      exact hsp.symm
    let y : Coord m := Fin.tail z
    have hy : ∀ j : Fin m, |y j| < 1 / 2 := fun j => hz j.succ
    have hslice_inv : ∀ k : ℤ, evalSeries (fun ξ' => fCoeffC G (Fin.cons k ξ')) y = slice k y := by
      intro k
      have hs_k : Summable fun ξ' : Freq m => ‖fCoeffC (slice k) ξ'‖ := by
        simp_rw [hslice_fc]
        exact hsum_pair.prod_factor k
      have hih := evalSeries_fCoeffC_eq (hslice_cont k) (hslice_supp k) hs_k hy
      simpa only [evalSeries, hslice_fc] using hih
    
    let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let g0 : ℝ → ℂ := fun t => G (Fin.cons t y)
    have hg0_end : ∀ t : ℝ, |t| = 1 / 2 → g0 t = 0 := fun t ht => by
      have hle : |t| ≤ ‖(Fin.cons t y : Coord (m + 1))‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (Fin.cons t y : Coord (m + 1)) 0
      exact hsupp _ (by linarith)
    have hper_eq : g0 (-(1 / 2 : ℝ)) = g0 (-(1 / 2 : ℝ) + 1) := by
      rw [hg0_end _ (by norm_num), hg0_end _ (by norm_num)]
    have hg0_cont : Continuous g0 :=
      hG.comp (continuous_pi (Fin.cases continuous_id fun _ => continuous_const))
    let gC : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨AddCircle.liftIco (1 : ℝ) (-(1 / 2 : ℝ)) g0,
        AddCircle.liftIco_continuous hper_eq hg0_cont.continuousOn⟩
    have hfc_gC : ∀ k : ℤ, fourierCoeff gC k = slice k y := fun k => by
      rw [fourierCoeff_eq_intervalIntegral gC k (-(1 / 2 : ℝ))]
      have htop : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
      rw [htop]
      simp only [one_div, inv_one, one_smul]
      have hneg : (-(2 : ℝ)⁻¹) = -(1 / 2 : ℝ) := by norm_num
      have hpos' : ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num
      rw [intervalIntegral.integral_of_le (by norm_num : (-(2 : ℝ)⁻¹) ≤ 2⁻¹), hneg, hpos',
        ← MeasureTheory.integral_Ico_eq_integral_Ioc]
      dsimp only [slice]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
      have hval : gC (t : AddCircle (1 : ℝ)) = g0 t :=
        AddCircle.liftIco_coe_apply (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (f := g0) (x := t) ⟨ht.1,
          by linarith [ht.2]⟩
      rw [hval, fourier_coe_apply]
      simp only [smul_eq_mul, Int.cast_neg, Complex.ofReal_one, g0]
      congr 1; congr 1; norm_num
    have hfc_sum : Summable (fourierCoeff gC) := by
      have hrow_sm : Summable fun k : ℤ => ∑' ξ' : Freq m, ‖fCoeffC G (Fin.cons k ξ')‖ :=
        hsum_pair.prod
      refine Summable.of_norm_bounded hrow_sm fun k => ?_
      rw [hfc_gC k, ← hslice_inv k]
      unfold evalSeries
      have hsk : Summable fun ξ' : Freq m => ‖fCoeffC G (Fin.cons k ξ') * expMode ξ' y‖ :=
        (hsum_pair.prod_factor k).congr fun ξ' => by rw [norm_mul, norm_expMode, mul_one]; rfl
      refine (norm_tsum_le_tsum_norm hsk).trans (le_of_eq (tsum_congr fun ξ' => ?_))
      rw [norm_mul, norm_expMode, mul_one]
    have h1d := hasSum_fourier_series_of_summable (f := gC) hfc_sum
    have h1d_ev : HasSum (fun k : ℤ => slice k y *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z 0 : ℂ))) (G z) := by
      have hev := ((ContinuousMap.evalCLM ℂ (z 0 : AddCircle (1 : ℝ))).hasSum h1d)
      have hz0_mem : z 0 ∈ Set.Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
        have := abs_lt.mp (hz 0); constructor <;> linarith
      have hgC_z0 : gC (z 0 : AddCircle (1 : ℝ)) = G z := by
        change AddCircle.liftIco (1 : ℝ) (-(1 / 2 : ℝ)) g0 (z 0 : AddCircle (1 : ℝ)) = G z
        rw [AddCircle.liftIco_coe_apply (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (f := g0) (x :=
          z 0) hz0_mem]
        simp [g0, y, Fin.cons_self_tail]
      simp only [ContinuousMap.evalCLM_apply] at hev
      rw [hgC_z0] at hev
      refine hev.congr_fun fun k => ?_
      change slice k y * Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑(z 0)) =
        fourierCoeff gC k * fourier k (z 0 : AddCircle (1 : ℝ))
      rw [hfc_gC k, fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]
    
    unfold evalSeries
    rw [← eFreq.tsum_eq]
    have hterm_sum : Summable fun p : ℤ × Freq m =>
        fCoeffC G (eFreq p) * expMode (eFreq p) z :=
      Summable.of_norm_bounded hsum_pair fun p => by rw [norm_mul, norm_expMode, mul_one]
    rw [hterm_sum.tsum_prod]
    have hrow : ∀ k : ℤ, (∑' ξ' : Freq m,
        fCoeffC G (eFreq (k, ξ')) * expMode (eFreq (k, ξ')) z) =
        slice k y * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z 0 : ℂ)) := fun k => by
      have hsplit : ∀ ξ' : Freq m,
          fCoeffC G (eFreq (k, ξ')) * expMode (eFreq (k, ξ')) z =
            (fCoeffC G (Fin.cons k ξ') * expMode ξ' y) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z 0 : ℂ)) := fun ξ' => by
        have hz_eq : z = Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) 0 (z 0) y := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        conv_lhs => arg 2; rw [hz_eq]
        have hek : eFreq (k, ξ') = Fin.cons k ξ' := rfl
        rw [hek, expMode_insertNth 0]
        have ht1 : (fun j : Fin m => (Fin.cons k ξ' : Freq (m + 1)) ((0 : Fin (m +
          1)).succAbove j)) = ξ' := rfl
        have ht2 : (Fin.cons k ξ' : Freq (m + 1)) 0 = k := rfl
        rw [ht1, ht2]; ring
      simp_rw [hsplit, tsum_mul_right]
      rw [← hslice_inv k]; rfl
    simp_rw [hrow]
    exact h1d_ev.tsum_eq

end OMA.Mo307301Proof

namespace OMA374139

open Set Filter MeasureTheory Topology
open scoped ContDiff BigOperators
open OMA.Mo307301Proof

/-- character -/
noncomputable def ep {ι : Type*} [Fintype ι] (k : ι → ℤ) (x : ι → ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ∑ j, (k j : ℝ) * x j : ℝ) : ℂ) * Complex.I)

section ep
variable {ι : Type*} [Fintype ι]

lemma norm_ep (k : ι → ℤ) (x : ι → ℝ) : ‖ep k x‖ = 1 := by
  unfold ep; exact Complex.norm_exp_ofReal_mul_I _

lemma ep_add (k m : ι → ℤ) (x : ι → ℝ) : ep (k + m) x = ep k x * ep m x := by
  unfold ep
  have : ∑ j, (((k + m) j : ℤ) : ℝ) * x j = ∑ j, (k j : ℝ) * x j + ∑ j, (m j : ℝ) * x j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply]; push_cast; ring
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← mul_add, this]

lemma ep_zero_left (x : ι → ℝ) : ep (0 : ι → ℤ) x = 1 := by simp [ep]

lemma ep_zero_right (k : ι → ℤ) : ep k (0 : ι → ℝ) = 1 := by simp [ep]

lemma continuous_ep (k : ι → ℤ) : Continuous (ep k) := by
  unfold ep; fun_prop

lemma ep_eq_prod (k : ι → ℤ) (x : ι → ℝ) :
    ep k x = ∏ j, Complex.exp (((2 * Real.pi * ((k j : ℝ) * x j) : ℝ) : ℂ) * Complex.I) := by
  unfold ep
  rw [← Complex.exp_sum, ← Finset.sum_mul, Finset.mul_sum]
  push_cast
  rfl
end ep

lemma expMode_eq_ep {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℝ) : expMode k x = ep k x := by
  unfold expMode ep
  rw [phaseCLM_apply]
  congr 1; push_cast; ring

lemma exists_bound_cube {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ cubeSet n, |g z| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_cubeSet n).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩

lemma summable_fCoeff_real {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : ∀ z, 3 / 8 < ‖z‖ → F z = 0) : Summable (fun k => ‖fCoeff F k‖) := by
  obtain ⟨C0, hC0, h0⟩ := exists_bound_cube hF.continuous
  have h1 : ∀ i : Fin n, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ cubeSet n, |iterPDeriv i k F z| ≤ C :=
    fun i k => exists_bound_cube (contDiff_iterPDeriv i k hF).continuous
  choose C hC hb using h1
  let M : ℝ := C0 + ∑ k ∈ Finset.range (0 + 2 * n + 1), ∑ i, C i k
  have hnn : 0 ≤ ∑ k ∈ Finset.range (0 + 2 * n + 1), ∑ i, C i k :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => hC i k
  have := (summable_weighted_fCoeff_bound 0 hF hs (M := M) (by positivity) ?_).1
  · simpa using this
  · intro k hk z hz
    refine ⟨(h0 z hz).trans (by simp only [M]; linarith), fun i => (hb i k z hz).trans ?_⟩
    have a1 : C i k ≤ ∑ i, C i k :=
      Finset.single_le_sum (f := fun i => C i k) (fun i _ => hC i k) (Finset.mem_univ i)
    have a2 : ∑ i, C i k ≤ ∑ k ∈ Finset.range (0 + 2 * n + 1), ∑ i, C i k :=
      Finset.single_le_sum (f := fun k => ∑ i, C i k)
        (fun k _ => Finset.sum_nonneg fun i _ => hC i k) (Finset.mem_range.mpr (by omega))
    simp only [M]; linarith

lemma fCoeffC_re_im {n : ℕ} {g : (Fin n → ℝ) → ℂ} (hg : Continuous g) (k : Fin n → ℤ) :
    fCoeffC g k = fCoeff (fun z => (g z).re) k + Complex.I * fCoeff (fun z => (g z).im) k := by
  unfold fCoeff fCoeffC
  have hc : Continuous (expMode (-k)) := (contDiff_expMode (-k)).continuous
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add]
  · refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    conv_lhs => rw [← Complex.re_add_im (g z)]
    ring
  · exact ((hc.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hg))).continuousOn).integrableOn_compact (isCompact_cubeSet n)
  · exact ((continuous_const.mul (hc.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hg)))).continuousOn).integrableOn_compact (isCompact_cubeSet n)

lemma FL_fin {n : ℕ} {g : (Fin n → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g)
    (hs : ∀ z, 3 / 8 < ‖z‖ → g z = 0) :
    Summable (fun k => ‖fCoeffC g k‖) ∧
    (∀ z, (∀ i, |z i| < 1 / 2) → HasSum (fun k => ep k z * fCoeffC g k) (g z)) ∧
    ∀ (l : Fin n) k, fCoeffC (fun z => fderiv ℝ g z (Pi.single l 1)) k =
      (2 * Real.pi * Complex.I * (k l : ℂ)) * fCoeffC g k := by
  have hre : ContDiff ℝ ∞ (fun z => (g z).re) := Complex.reCLM.contDiff.comp hg
  have him : ContDiff ℝ ∞ (fun z => (g z).im) := Complex.imCLM.contDiff.comp hg
  have hsre : ∀ z, 3 / 8 < ‖z‖ → (g z).re = 0 := fun z hz => by rw [hs z hz]; rfl
  have hsim : ∀ z, 3 / 8 < ‖z‖ → (g z).im = 0 := fun z hz => by rw [hs z hz]; rfl
  have hsum : Summable (fun k => ‖fCoeffC g k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_fCoeff_real hre hsre).add (summable_fCoeff_real him hsim))
    rw [fCoeffC_re_im hg.continuous]
    refine (norm_add_le _ _).trans ?_
    simp
  refine ⟨hsum, fun z hz => ?_, fun l k => ?_⟩
  · have h := evalSeries_fCoeffC_eq hg.continuous hs hsum hz
    have hs2 : Summable (fun k => ep k z * fCoeffC g k) :=
      Summable.of_norm (by simpa [norm_ep] using hsum)
    have h3 := hs2.hasSum
    rw [← h]
    convert h3 using 1
    unfold evalSeries
    exact tsum_congr fun k => by rw [expMode_eq_ep, mul_comm]
  · have hd : ∀ z, DifferentiableAt ℝ g z := fun z => hg.differentiable (by simp) z
    have hg' : Continuous (fun z => fderiv ℝ g z (Pi.single l 1)) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [fCoeffC_re_im hg', fCoeffC_re_im hg.continuous]
    have e1 : (fun z => (fderiv ℝ g z (Pi.single l 1)).re) = pDeriv l (fun z => (g z).re) := by
      ext z
      have := (Complex.reCLM.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv
      unfold pDeriv eVec
      change _ = fderiv ℝ (Complex.reCLM ∘ g) z _
      rw [this]; rfl
    have e2 : (fun z => (fderiv ℝ g z (Pi.single l 1)).im) = pDeriv l (fun z => (g z).im) := by
      ext z
      have := (Complex.imCLM.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv
      unfold pDeriv eVec
      change _ = fderiv ℝ (Complex.imCLM ∘ g) z _
      rw [this]; rfl
    rw [e1, e2, fCoeff_pDeriv l hre hsre, fCoeff_pDeriv l him hsim]
    ring

/-- Fourier expansion with derivatives, scalar case, general index type. -/
lemma FL_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g)
    (hs : ∀ z, 3 / 8 < ‖z‖ → g z = 0) :
    ∃ c : (ι → ℤ) → ℂ, Summable (fun k => ‖c k‖) ∧
      (∀ z, (∀ i, |z i| < 1 / 2) → HasSum (fun k => ep k z * c k) (g z)) ∧
      ∀ l : ι, Summable (fun k => ‖(2 * Real.pi * Complex.I * (k l : ℂ)) * c k‖) ∧
        ∀ z, (∀ i, |z i| < 1 / 2) → HasSum (fun k => ep k z *
          ((2 * Real.pi * Complex.I * (k l : ℂ)) * c k)) (fderiv ℝ g z (Pi.single l 1)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A : (Fin (Fintype.card ι) → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  have hA : ∀ y i, A y i = y (e i) := fun y i => rfl
  have hAn : ∀ y, ‖A y‖ = ‖y‖ := fun y => by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm y (e i)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      have := norm_le_pi_norm (A y) (e.symm i)
      simpa [hA] using this
  let G : (Fin (Fintype.card ι) → ℝ) → ℂ := fun y => g (A y)
  have hG : ContDiff ℝ ∞ G := hg.comp A.contDiff
  have hGs : ∀ z, 3 / 8 < ‖z‖ → G z = 0 := fun z hz => hs _ (by rw [hAn]; exact hz)
  obtain ⟨h1, h2, h3⟩ := FL_fin hG hGs
  let E : (ι → ℤ) ≃ (Fin (Fintype.card ι) → ℤ) := e.arrowCongr (Equiv.refl ℤ)
  have hE : ∀ k i, E k (e i) = k i := fun k i => by simp [E, Equiv.arrowCongr]
  have hep : ∀ k (y : ι → ℝ), ep (E k) (fun j => y (e.symm j)) = ep k y := fun k y => by
    unfold ep
    congr 5
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [hE]; simp
  have hAs : ∀ y : ι → ℝ, A (fun j => y (e.symm j)) = y := fun y => by ext i; simp [hA]
  refine ⟨fun k => fCoeffC G (E k), h1.comp_injective E.injective, fun z hz => ?_, fun l => ?_⟩
  · have := (E.hasSum_iff.mpr (h2 (fun j => z (e.symm j)) (fun i => hz _)))
    simp only [Function.comp_def, hep, G, hAs] at this
    exact this
  · have hG' : ContDiff ℝ ∞ (fun z => fderiv ℝ G z (Pi.single (e l) 1)) :=
      (hG.fderiv_right (by simp)).clm_apply contDiff_const
    have hGs' : ∀ z, 3 / 8 < ‖z‖ → fderiv ℝ G z (Pi.single (e l) 1) = 0 := fun z hz => by
      have hopen : IsOpen {w : (Fin (Fintype.card ι) → ℝ) | (3 / 8 : ℝ) < ‖w‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : G =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => hGs w hw
      rw [hev.fderiv_eq]; simp
    obtain ⟨k1, k2, _⟩ := FL_fin hG' hGs'
    have hAe : A (Pi.single (e l) 1) = Pi.single l 1 := by
      ext i; rw [hA]
      by_cases h : i = l
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (e.injective h'))]
    have hderiv : ∀ y, fderiv ℝ G y (Pi.single (e l) 1) = fderiv ℝ g (A y) (Pi.single l 1) := by
      intro y
      have := ((hg.differentiable (by simp) (A y)).hasFDerivAt.comp y A.hasFDerivAt).fderiv
      change fderiv ℝ (g ∘ A) y _ = _
      rw [this, ContinuousLinearMap.comp_apply, hAe]
    constructor
    · have := k1.comp_injective E.injective
      refine this.congr fun k => ?_
      simp only [Function.comp_def]
      rw [h3, hE]
    · intro z hz
      have := (E.hasSum_iff.mpr (k2 (fun j => z (e.symm j)) (fun i => hz _)))
      simp only [Function.comp_def, hep, hAs, hderiv] at this
      convert this using 2 with k
      have h4 := h3 (e l) (E k)
      simp only [hderiv, hE] at h4
      rw [h4]

lemma FL {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {g : (ι → ℝ) → V} (hg : ContDiff ℝ ∞ g)
    (hs : ∀ z, 3 / 8 < ‖z‖ → g z = 0) :
    ∃ c : (ι → ℤ) → V, Summable (fun k => ‖c k‖) ∧
      (∀ z, (∀ i, |z i| < 1 / 2) → HasSum (fun k => ep k z • c k) (g z)) ∧
      ∀ l : ι, Summable (fun k => ‖(2 * Real.pi * Complex.I * (k l : ℂ)) • c k‖) ∧
        ∀ z, (∀ i, |z i| < 1 / 2) → HasSum (fun k => ep k z •
          ((2 * Real.pi * Complex.I * (k l : ℂ)) • c k)) (fderiv ℝ g z (Pi.single l 1)) := by
  let b := Module.finBasis ℂ V
  let φ : ∀ i, V →L[ℂ] ℂ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hφ : ∀ v, ∑ i, φ i v • b i = v := fun v => by
    simpa [φ] using b.sum_repr v
  have hgi : ∀ i, ContDiff ℝ ∞ (fun z => φ i (g z)) := fun i =>
    ((φ i).restrictScalars ℝ).contDiff.comp hg
  have hgs : ∀ i z, 3 / 8 < ‖z‖ → φ i (g z) = 0 := fun i z hz => by rw [hs z hz]; simp
  choose c h1 h2 h3 using fun i => FL_scalar (hgi i) (hgs i)
  have hd : ∀ i z v, fderiv ℝ (fun z => φ i (g z)) z v = φ i (fderiv ℝ g z v) := fun i z v => by
    have := (((φ i).restrictScalars ℝ).hasFDerivAt.comp z
      (hg.differentiable (by simp) z).hasFDerivAt).fderiv
    change fderiv ℝ (((φ i).restrictScalars ℝ) ∘ g) z v = _
    rw [this]; rfl
  refine ⟨fun k => ∑ i, c i k • b i, ?_, fun z hz => ?_, fun l => ⟨?_, fun z hz => ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_sum_le _ _)
      (summable_sum fun i _ => ?_)
    simpa only [norm_smul] using (h1 i).mul_right ‖b i‖
  · have : HasSum (fun k => ∑ i, (ep k z * c i k) • b i) (∑ i, φ i (g z) • b i) :=
      hasSum_sum fun i _ => (h2 i z hz).smul_const (b i)
    rw [hφ] at this
    convert this using 2 with k
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_sum fun i (_ : i ∈ Finset.univ) => ((h3 i l).1.mul_right ‖b i‖))
    rw [Finset.smul_sum]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, norm_smul]
  · have : HasSum (fun k => ∑ i, (ep k z * ((2 * Real.pi * Complex.I * (k l : ℂ)) * c i k)) • b i)
        (∑ i, φ i (fderiv ℝ g z (Pi.single l 1)) • b i) :=
      hasSum_sum fun i _ => by
        have := ((h3 i l).2 z hz).smul_const (b i)
        rwa [hd] at this
    rw [hφ] at this
    convert this using 2 with k
    rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, mul_assoc]

/-! uniqueness of coefficients -/

lemma integral_exp_1d (m : ℤ) :
    ∫ t in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
      Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I) = if m = 0 then 1 else 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
  split_ifs with h
  · subst h; simp; norm_num
  · have hc : (2 * Real.pi * (m : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, h]
    have : (fun t : ℝ => Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ => Complex.exp ((2 * Real.pi * (m : ℂ) * Complex.I) * t) := by
      ext t; congr 1; push_cast; ring
    rw [this, integral_exp_mul_complex hc]
    rw [div_eq_zero_iff]; left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩

lemma integral_ep {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℤ) :
    ∫ x in Set.pi Set.univ (fun _ : ι => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)), ep m x =
      if m = 0 then 1 else 0 := by
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  simp_rw [ep_eq_prod]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (j : ι) (t : ℝ) => Complex.exp (((2 * Real.pi * ((m j : ℝ) * t) : ℝ) : ℂ) * Complex.I))]
  simp_rw [integral_exp_1d]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h'; push Not at h'; exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma INJ {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] {c : (ι → ℤ) → V} (hc : Summable (fun k => ‖c k‖))
    (h : ∀ z : ι → ℝ, (∀ i, |z i| < 1 / 2) → HasSum (fun k => ep k z • c k) 0) : c = 0 := by
  ext m
  let Q : Set (ι → ℝ) := Set.pi Set.univ (fun _ : ι => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hQfin : volume Q < ⊤ := by
    simp only [Q, MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Ioo]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hF : HasSum (fun k => ∫ x in Q, ep (-m) x • ep k x • c k)
      (∫ x in Q, ∑' k, ep (-m) x • ep k x • c k) := by
    refine MeasureTheory.hasSum_integral_of_summable_integral_norm (fun k => ?_) ?_
    · refine MeasureTheory.Measure.integrableOn_of_bounded (M := ‖c k‖) hQfin.ne ?_ ?_
      · exact ((continuous_ep _).smul ((continuous_ep k).smul continuous_const)).aestronglyMeasurable
      · exact Eventually.of_forall fun x => by simp [norm_smul, norm_ep]
    · simp only [norm_smul, norm_ep, one_mul, MeasureTheory.setIntegral_const, smul_eq_mul]
      exact hc.mul_left _
  have h0 : ∫ x in Q, ∑' k, ep (-m) x • ep k x • c k = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun hQm (g := fun _ => (0 : V))]
    · simp
    · intro x hx
      have := (h x (fun i => abs_lt.mpr (hx i (Set.mem_univ i)))).const_smul (ep (-m) x)
      simpa using this.tsum_eq
  rw [h0] at hF
  have h1 : ∀ k, ∫ x in Q, ep (-m) x • ep k x • c k = if k = m then c m else 0 := by
    intro k
    simp_rw [smul_smul, ← ep_add]
    rw [integral_smul_const, integral_ep]
    by_cases hk : k = m
    · subst hk; simp
    · have : ¬ (-m + k = 0) := fun h' => hk (by rw [neg_add_eq_zero] at h'; exact h'.symm)
      simp [hk, this]
  simp_rw [h1] at hF
  have := hF.unique (hasSum_ite_eq m (c m))
  simpa using this.symm

end OMA374139

namespace OMA374139

open Set Filter MeasureTheory Topology
open scoped ContDiff BigOperators ENNReal NNReal

/-- absolutely summable families with values in V -/
abbrev WE (ι : Type*) (V : Type*) [NormedAddCommGroup V] := lp (fun _ : ι → ℤ => V) 1

section WE
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℂ V] [CompleteSpace V] in
lemma WE.summable (f : WE ι V) : Summable (fun k => ‖f k‖) := by
  have := (memℓp_gen_iff (p := 1) (by simp)).mp f.2
  simpa using this

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℂ V] [CompleteSpace V] in
lemma WE.norm_eq (f : WE ι V) : ‖f‖ = ∑' k, ‖f k‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]; simp

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℂ V] [CompleteSpace V] in
lemma WE.memℓp {c : (ι → ℤ) → V} (h : Summable (fun k => ‖c k‖)) :
    Memℓp (E := fun _ : ι → ℤ => V) c 1 :=
  (memℓp_gen_iff (p := 1) (by simp)).mpr (by simpa using h)

/-- build an element from a summable family -/
def WE.mk (c : (ι → ℤ) → V) (h : Summable (fun k => ‖c k‖)) : WE ι V := ⟨c, WE.memℓp h⟩

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℂ V] [CompleteSpace V] in
lemma WE.mk_apply (c : (ι → ℤ) → V) (h : Summable (fun k => ‖c k‖)) (k : ι → ℤ) :
    WE.mk c h k = c k := rfl

omit [DecidableEq ι] in
lemma WE.summable_ev (x : ι → ℝ) (f : WE ι V) : Summable (fun k => ep k x • f k) :=
  Summable.of_norm (by simpa [norm_smul, norm_ep] using (WE.summable f))

/-- evaluation -/
noncomputable def ev (x : ι → ℝ) : WE ι V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑' k, ep k x • f k
      map_add' := fun f g => by
        rw [← (WE.summable_ev x f).tsum_add (WE.summable_ev x g)]
        exact tsum_congr fun k => by rw [lp.coeFn_add, Pi.add_apply, smul_add]
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← (WE.summable_ev x f).tsum_const_smul]
        exact tsum_congr fun k => by rw [lp.coeFn_smul, Pi.smul_apply, smul_comm] } 1
    (fun f => by
      rw [one_mul, WE.norm_eq]
      have : Summable (fun k => ‖ep k x • f k‖) := by simpa [norm_smul, norm_ep] using (WE.summable f)
      refine (norm_tsum_le_tsum_norm this).trans (le_of_eq (tsum_congr fun k => ?_))
      rw [norm_smul, norm_ep, one_mul])

omit [DecidableEq ι] in
lemma hasSum_ev (x : ι → ℝ) (f : WE ι V) : HasSum (fun k => ep k x • f k) (ev x f) :=
  (WE.summable_ev x f).hasSum

lemma WE.ext_ev {f g : WE ι V} (h : ∀ x : ι → ℝ, (∀ i, |x i| < 1 / 2) → ev x f = ev x g) :
    f = g := by
  have h1 : ((f - g : WE ι V) : (ι → ℤ) → V) = 0 := by
    refine INJ (WE.summable (f - g)) fun z hz => ?_
    have := hasSum_ev z (f - g)
    rwa [map_sub, h z hz, sub_self] at this
  have h2 : f - g = 0 := lp.ext (by rw [h1]; rfl)
  exact sub_eq_zero.mp h2

/-- diagonal operators -/
noncomputable def dg (m : (ι → ℤ) → V →L[ℂ] V') (C : ℝ) (hC : ∀ k, ‖m k‖ ≤ C) :
    WE ι V →L[ℂ] WE ι V' :=
  LinearMap.mkContinuous
    { toFun := fun f => WE.mk (fun k => m k (f k))
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => ((m k).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))) ((WE.summable f).mul_left C))
      map_add' := fun f g => lp.ext (by
        ext k; exact map_add (m k) (f k) (g k))
      map_smul' := fun a f => lp.ext (by
        ext k; exact map_smul (m k) a (f k)) } C
    (fun f => by
      rw [WE.norm_eq, WE.norm_eq, ← tsum_mul_left]
      have h1 : ∀ k, ‖m k (f k)‖ ≤ C * ‖f k‖ := fun k =>
        ((m k).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1
        ((WE.summable f).mul_left C)).tsum_le_tsum h1 ((WE.summable f).mul_left C))

omit [Fintype ι] [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] in
lemma dg_apply (m : (ι → ℤ) → V →L[ℂ] V') (C : ℝ) (hC : ∀ k, ‖m k‖ ≤ C) (f : WE ι V)
    (k : ι → ℤ) : dg m C hC f k = m k (f k) := rfl

omit [Fintype ι] [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] in
lemma norm_dg_le (m : (ι → ℤ) → V →L[ℂ] V') (C : ℝ) (hC : ∀ k, ‖m k‖ ≤ C) (h0 : 0 ≤ C) :
    ‖dg m C hC‖ ≤ C := LinearMap.mkContinuous_norm_le _ h0 _

/-- constant matrix, coefficientwise -/
noncomputable def cm (A : V →L[ℂ] V') : WE ι V →L[ℂ] WE ι V' := dg (fun _ => A) ‖A‖ (fun _ => le_rfl)

omit [Fintype ι] [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] in
lemma cm_apply (A : V →L[ℂ] V') (f : WE ι V) (k : ι → ℤ) : cm A f k = A (f k) := rfl

omit [Fintype ι] [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] in
lemma norm_cm_le (A : V →L[ℂ] V') : ‖(cm A : WE ι V →L[ℂ] WE ι V')‖ ≤ ‖A‖ :=
  norm_dg_le _ _ _ (norm_nonneg _)

omit [DecidableEq ι] in
lemma ev_cm (A : V →L[ℂ] V') (f : WE ι V) (x : ι → ℝ) : ev x (cm A f) = A (ev x f) := by
  have h1 := (hasSum_ev x f).mapL A
  have h2 := hasSum_ev x (cm A f)
  refine h2.unique ?_
  convert h1 using 2 with k
  rw [cm_apply, map_smul]

/-- shift operators -/
noncomputable def sh (m : ι → ℤ) : WE ι V →L[ℂ] WE ι V :=
  LinearMap.mkContinuous
    { toFun := fun f => WE.mk (fun k => f (k - m))
        ((WE.summable f).comp_injective (sub_left_injective (b := m)))
      map_add' := fun f g => lp.ext (by
        ext k; rfl)
      map_smul' := fun a f => lp.ext (by
        ext k; rfl) } 1
    (fun f => by
      rw [one_mul, WE.norm_eq, WE.norm_eq]
      exact le_of_eq ((Equiv.subRight m).tsum_eq (fun k => ‖f k‖)))

omit [Fintype ι] [DecidableEq ι] [CompleteSpace V] in
lemma norm_sh_le (m : ι → ℤ) : ‖(sh m : WE ι V →L[ℂ] WE ι V)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [DecidableEq ι] in
lemma ev_sh (m : ι → ℤ) (f : WE ι V) (x : ι → ℝ) : ev x (sh m f) = ep m x • ev x f := by
  have h1 := (hasSum_ev x f).const_smul (ep m x)
  have h2 := hasSum_ev x (sh m f)
  refine h2.unique ?_
  rw [← (Equiv.subRight m).hasSum_iff] at h1
  convert h1 using 2 with k
  simp only [Function.comp_apply, Equiv.subRight_apply]
  rw [smul_smul, ← ep_add, add_sub_cancel]; rfl

/-- multiplication by a scalar function with summable coefficients -/
noncomputable def Mop (a : WE ι ℂ) : WE ι V →L[ℂ] WE ι V := ∑' m, a m • sh m

omit [Fintype ι] [DecidableEq ι] in
lemma summable_Mop (a : WE ι ℂ) : Summable (fun m => a m • (sh m : WE ι V →L[ℂ] WE ι V)) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (WE.summable a))
  have h1 : ‖(sh m : WE ι V →L[ℂ] WE ι V)‖ ≤ 1 := norm_sh_le m
  refine (norm_smul_le (a m) (sh m : WE ι V →L[ℂ] WE ι V)).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) h1

omit [DecidableEq ι] in
lemma ev_Mop (a : WE ι ℂ) (f : WE ι V) (x : ι → ℝ) : ev x (Mop a f) = ev x a • ev x f := by
  have h1 : HasSum (fun m => ev x ((a m • (sh m : WE ι V →L[ℂ] WE ι V)) f)) (ev x (Mop a f)) :=
    ((ContinuousLinearMap.apply ℂ (WE ι V) f).hasSum (summable_Mop a).hasSum).mapL (ev x)
  have h2 := (hasSum_ev x a).smul_const (ev x f)
  refine h1.unique ?_
  convert h2 using 2 with m
  rw [_root_.smul_apply, map_smul, ev_sh, smul_smul, smul_eq_mul, mul_comm]

/-- constant functions -/
noncomputable def cst : V →L[ℂ] WE ι V :=
  LinearMap.mkContinuous
    { toFun := fun v => WE.mk (fun k => if k = 0 then v else 0)
        (summable_of_ne_finset_zero (s := {0}) (fun k hk => by
          rw [if_neg (by simpa using hk), norm_zero]))
      map_add' := fun f g => lp.ext (by
        ext k; rw [lp.coeFn_add, Pi.add_apply, WE.mk_apply, WE.mk_apply, WE.mk_apply]
        split_ifs <;> simp)
      map_smul' := fun a f => lp.ext (by
        ext k; rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, WE.mk_apply, WE.mk_apply]
        split_ifs <;> simp) } 1
    (fun f => by
      rw [one_mul, WE.norm_eq, tsum_eq_single 0 (fun k hk => by
        change ‖(if k = 0 then f else 0 : V)‖ = 0
        rw [if_neg hk, norm_zero])]
      change ‖(if (0 : ι → ℤ) = 0 then f else 0 : V)‖ ≤ _
      rw [if_pos rfl])

omit [CompleteSpace V] in
lemma cst_apply (v : V) (k : ι → ℤ) : (cst v : WE ι V) k = if k = 0 then v else 0 := rfl

lemma ev_cst (v : V) (x : ι → ℝ) : ev x (cst v : WE ι V) = v := by
  refine (hasSum_ev x (cst v)).unique ?_
  convert hasSum_ite_eq (0 : ι → ℤ) v using 2 with k
  rw [cst_apply]; split_ifs with h
  · subst h; rw [ep_zero_left, one_smul]
  · rw [smul_zero]

end WE

/-! operator valued power series in words -/
section Words
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']

/-- multilinear word product followed by constant matrices -/
noncomputable def wps (c : (k : ℕ) → (Fin k → ι) → V →L[ℂ] V') :
    FormalMultilinearSeries ℂ (ι → (WE ι V →L[ℂ] WE ι V)) (WE ι V →L[ℂ] WE ι V') := fun k =>
  ∑ a : Fin k → ι,
    (ContinuousLinearMap.compL ℂ (WE ι V) (WE ι V) (WE ι V') (cm (c k a))).compContinuousMultilinearMap
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ k (WE ι V →L[ℂ] WE ι V)).compContinuousLinearMap
        (fun i => ContinuousLinearMap.proj (a i)))

omit [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] in
lemma wps_apply (c : (k : ℕ) → (Fin k → ι) → V →L[ℂ] V') (k : ℕ)
    (T : Fin k → ι → (WE ι V →L[ℂ] WE ι V)) :
    wps c k T = ∑ a : Fin k → ι, (cm (c k a)).comp (List.ofFn (fun i => T i (a i))).prod := by
  unfold wps
  rw [_root_.sum_apply]
  rfl

lemma norm_list_prod_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (l : List (W →L[ℂ] W)) : ‖l.prod‖ ≤ (l.map (fun A => ‖A‖)).prod := by
  induction l with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil]; exact ContinuousLinearMap.norm_id_le
  | cons A l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

omit [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] in
lemma norm_wps_le (c : (k : ℕ) → (Fin k → ι) → V →L[ℂ] V') (k : ℕ) :
    ‖wps c k‖ ≤ ∑ a : Fin k → ι, ‖c k a‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun T => ?_)
  rw [wps_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_cm_le _) ?_ (norm_nonneg _) (norm_nonneg _))
  refine (norm_list_prod_le _).trans ?_
  rw [List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (T i) (a i))

omit [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] in
lemma wps_radius (c : (k : ℕ) → (Fin k → ι) → V →L[ℂ] V') {C ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ k, (∑ a : Fin k → ι, ‖c k a‖) * ρ ^ k ≤ C) :
    ENNReal.ofReal ρ ≤ (wps c).radius := by
  refine (wps c).le_radius_of_bound C (r := ρ.toNNReal) (fun k => ?_)
  rw [Real.coe_toNNReal _ hρ.le]
  exact (mul_le_mul_of_nonneg_right (norm_wps_le c k) (by positivity)).trans (hc k)

omit [DecidableEq ι] in
lemma ev_word {x : ι → ℝ} {h : ι → ℂ} (L : List ι) (T : ι → (WE ι V →L[ℂ] WE ι V))
    (hT : ∀ j u, ev x (T j u) = h j • ev x u) (f : WE ι V) :
    ev x ((L.map T).prod f) = (L.map h).prod • ev x f := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, _root_.mul_apply_eq_comp,
      hT, ih, smul_smul]

omit [DecidableEq ι] in
lemma ev_wps {c : (k : ℕ) → (Fin k → ι) → V →L[ℂ] V'} {C ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ k, (∑ a : Fin k → ι, ‖c k a‖) * ρ ^ k ≤ C)
    {x : ι → ℝ} {h : ι → ℂ} {T : ι → (WE ι V →L[ℂ] WE ι V)}
    (hT : ∀ j u, ev x (T j u) = h j • ev x u) (hTn : ‖T‖ < ρ) {B : V →L[ℂ] V'}
    (hB : HasSum (fun k => ∑ a : Fin k → ι, (∏ i, h (a i)) • c k a) B) (f : WE ι V) :
    ev x ((wps c).sum T f) = B (ev x f) := by
  have hr := wps_radius c hρ hc
  have hs : HasSum (fun k => wps c k (fun _ => T)) ((wps c).sum T) := by
    apply FormalMultilinearSeries.hasSum
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hr
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hTn
  have h1 : HasSum (fun k => ev x (wps c k (fun _ => T) f)) (ev x ((wps c).sum T f)) :=
    ((ContinuousLinearMap.apply ℂ (WE ι V') f).hasSum hs).mapL (ev x)
  have h2 : HasSum (fun k => (∑ a : Fin k → ι, (∏ i, h (a i)) • c k a) (ev x f)) (B (ev x f)) :=
    (ContinuousLinearMap.apply ℂ V' (ev x f)).hasSum hB
  refine h1.unique ?_
  convert h2 using 2 with k
  rw [wps_apply, _root_.sum_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ContinuousLinearMap.comp_apply, ev_cm]
  have : (List.ofFn fun i => T (a i)) = (List.ofFn a).map T := by rw [List.map_ofFn]; rfl
  rw [this, ev_word _ T hT, List.map_ofFn, List.prod_ofFn, map_smul, _root_.smul_apply]
  rfl

omit [DecidableEq ι] [CompleteSpace V] in
lemma wps_analytic {c : (k : ℕ) → (Fin k → ι) → V →L[ℂ] V'} {C ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ k, (∑ a : Fin k → ι, ‖c k a‖) * ρ ^ k ≤ C) :
    AnalyticOnNhd ℂ (wps c).sum (Metric.ball 0 ρ) := by
  have hr := wps_radius c hρ hc
  have h0 : 0 < (wps c).radius := lt_of_lt_of_le (by simpa using hρ) hr
  have := (FormalMultilinearSeries.hasFPowerSeriesOnBall (wps c) h0).analyticOnNhd
  refine this.mono fun T hT => ?_
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ hr
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by simpa using hT)

omit [DecidableEq ι] in
lemma wps_zero {c : (k : ℕ) → (Fin k → ι) → V →L[ℂ] V'} {C ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ k, (∑ a : Fin k → ι, ‖c k a‖) * ρ ^ k ≤ C) :
    (wps c).sum 0 = cm (c 0 (fun i => i.elim0)) := by
  have hr := wps_radius c hρ hc
  have h0 : 0 < (wps c).radius := lt_of_lt_of_le (by simpa using hρ) hr
  have := (FormalMultilinearSeries.hasFPowerSeriesOnBall (wps c) h0).coeff_zero (fun i => i.elim0)
  rw [← this, wps_apply]
  rw [Fintype.sum_eq_single (fun i : Fin 0 => i.elim0) (fun a ha => absurd (Subsingleton.elim _ _) ha)]
  simp
  rfl
end Words

/-! power series of an analytic function in words -/
lemma PS {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {b : (ι → ℂ) → G} {w0 : ι → ℂ} (hb : AnalyticAt ℂ b w0) :
    ∃ (c : (k : ℕ) → (Fin k → ι) → G) (C ρ : ℝ), 0 < ρ ∧
      (∀ k, (∑ a : Fin k → ι, ‖c k a‖) * ρ ^ k ≤ C) ∧
      (c 0 (fun i => i.elim0) = b w0) ∧
      ∀ h : ι → ℂ, ‖h‖ < ρ →
        HasSum (fun k => ∑ a : Fin k → ι, (∏ i, h (a i)) • c k a) (b (w0 + h)) := by
  obtain ⟨p, r, hp⟩ := hb
  have hr := hp.r_pos
  obtain ⟨r', hr'0, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hr'pos : (0 : ℝ) < r' := by exact_mod_cast hr'0
  obtain ⟨C, hC, hCb⟩ := p.norm_mul_pow_le_of_lt_radius (lt_of_lt_of_le hr' hp.r_le)
  let n : ℝ := Fintype.card ι + 1
  have hn : 0 < n := by positivity
  have hword : ∀ (k : ℕ) (h : ι → ℂ), p k (fun _ => h) =
      ∑ a : Fin k → ι, (∏ i, h (a i)) • p k (fun i => Pi.single (a i) (1 : ℂ)) := by
    intro k h
    have h1 : (fun _ : Fin k => h) = fun _ : Fin k => ∑ j : ι, h j • (Pi.single j (1 : ℂ) : ι → ℂ) := by
      ext i j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [ContinuousMultilinearMap.map_smul_univ]
  refine ⟨fun k a => p k (fun i => Pi.single (a i) (1 : ℂ)), C, r' / n, by positivity, fun k => ?_,
    ?_, fun h hh => ?_⟩
  · have h1 : ∀ a : Fin k → ι, ‖p k (fun i => Pi.single (a i) (1 : ℂ))‖ ≤ ‖p k‖ := fun a => by
      refine ((p k).le_opNorm _).trans ?_
      refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun i _ => ?_)
      rw [Pi.norm_single]; simp
    calc (∑ a : Fin k → ι, ‖p k (fun i => Pi.single (a i) (1 : ℂ))‖) * (r' / n) ^ k
        ≤ (∑ a : Fin k → ι, ‖p k‖) * (r' / n) ^ k := by gcongr with a _; exact h1 a
      _ = ((Fintype.card ι : ℝ) ^ k / n ^ k) * (‖p k‖ * r' ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            div_pow]; push_cast; ring
      _ ≤ 1 * (‖p k‖ * r' ^ k) := by
          gcongr
          rw [← div_pow]
          exact pow_le_one₀ (by positivity) ((div_le_one hn).mpr (by simp [n]))
      _ ≤ C := by rw [one_mul]; exact hCb k
  · simp only
    rw [← hp.coeff_zero (fun i => i.elim0)]
    congr 1; ext i; exact i.elim0
  · have hmem : h ∈ Metric.eball (0 : ι → ℂ) r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      refine lt_trans ?_ hr'
      rw [← ENNReal.ofReal_coe_nnreal]
      refine (ENNReal.ofReal_lt_ofReal_iff hr'pos).mpr (hh.trans_le ?_)
      exact div_le_self hr'pos.le (by simp [n])
    have := hp.hasSum hmem
    simpa only [hword] using this

end OMA374139

namespace OMA374139

open Set Filter MeasureTheory Topology
open scoped ContDiff BigOperators ENNReal NNReal

section LTprep
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']
  [FiniteDimensional ℂ V']

/-- complexified real point -/
noncomputable def cx : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

omit [Fintype ι] [DecidableEq ι] in
lemma cx_apply (x : ι → ℝ) (i : ι) : cx x i = (x i : ℂ) := rfl

omit [DecidableEq ι] in
lemma norm_cx (x : ι → ℝ) : ‖cx x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [cx_apply, Complex.norm_real]; exact norm_le_pi_norm x i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    have := norm_le_pi_norm (cx x) i
    rwa [cx_apply, Complex.norm_real] at this

omit [CompleteSpace V'] [DecidableEq ι] in
lemma LI (σ : ι → V →L[ℂ] V')
    (hσ : ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective (∑ l, (ξ l : ℂ) • σ l : V →L[ℂ] V')) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ι → ℝ, ξ ≠ 0 → ∃ S : V' →L[ℂ] V,
      S.comp (∑ l, (ξ l : ℂ) • σ l) = ContinuousLinearMap.id ℂ V ∧ ‖S‖ * ‖ξ‖ ≤ C := by
  let s : (ι → ℝ) → V →L[ℂ] V' := fun ξ => ∑ l, (ξ l : ℂ) • σ l
  have hs : Continuous s := by
    refine continuous_finset_sum _ fun l _ => ?_
    exact (Complex.continuous_ofReal.comp (continuous_apply l)).smul continuous_const
  have key : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ Metric.sphere (0 : ι → ℝ) 1, ∃ S : V' →L[ℂ] V,
      S.comp (s ξ) = ContinuousLinearMap.id ℂ V ∧ ‖S‖ ≤ C := by
    refine (isCompact_sphere (0 : ι → ℝ) 1).induction_on (p := fun t => ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ t,
      ∃ S : V' →L[ℂ] V, S.comp (s ξ) = ContinuousLinearMap.id ℂ V ∧ ‖S‖ ≤ C) ?_ ?_ ?_ ?_
    · exact ⟨0, le_rfl, fun ξ h => absurd h (Set.notMem_empty _)⟩
    · rintro t1 t2 h ⟨C, h0, hC⟩
      exact ⟨C, h0, fun ξ hξ => hC ξ (h hξ)⟩
    · rintro t1 t2 ⟨C1, h1, hC1⟩ ⟨C2, h2, hC2⟩
      refine ⟨max C1 C2, h1.trans (le_max_left _ _), fun ξ hξ => ?_⟩
      rcases hξ with h | h
      · obtain ⟨S, hS, hn⟩ := hC1 ξ h; exact ⟨S, hS, hn.trans (le_max_left _ _)⟩
      · obtain ⟨S, hS, hn⟩ := hC2 ξ h; exact ⟨S, hS, hn.trans (le_max_right _ _)⟩
    · intro ξ0 hξ0
      have hne : ξ0 ≠ 0 := by
        rintro rfl; simp at hξ0
      obtain ⟨S1, hS1⟩ := (s ξ0 : V →ₗ[ℂ] V').exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr (hσ ξ0 hne))
      let S0 : V' →L[ℂ] V := LinearMap.toContinuousLinearMap S1
      have hS0 : S0.comp (s ξ0) = 1 := by
        ext v; exact LinearMap.congr_fun hS1 v
      have hc : Continuous (fun ξ => 1 - S0.comp (s ξ)) :=
        continuous_const.sub (continuous_const.clm_comp hs)
      have hev : ∀ᶠ ξ in 𝓝 ξ0, ‖1 - S0.comp (s ξ)‖ < 1 / 2 := by
        have : ‖1 - S0.comp (s ξ0)‖ < 1 / 2 := by rw [hS0, sub_self, norm_zero]; norm_num
        exact hc.norm.continuousAt.eventually_lt continuousAt_const this
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hev, 2 * ‖S0‖, by positivity, fun ξ hξ => ?_⟩
      have hξ' : ‖1 - S0.comp (s ξ)‖ < 1 / 2 := hξ
      set t : V →L[ℂ] V := 1 - S0.comp (s ξ) with ht
      have h1 : ‖t‖ < 1 := hξ'.trans (by norm_num)
      let u := ∑' n : ℕ, t ^ n
      have hu : u * (1 - t) = 1 := geom_series_mul_neg t h1
      have hst : 1 - t = S0.comp (s ξ) := by rw [ht]; abel
      refine ⟨u.comp S0, ?_, ?_⟩
      · rw [ContinuousLinearMap.comp_assoc, ← hst]; exact hu
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have h2 := tsum_geometric_le_of_norm_lt_one t h1
        have h3 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have h4 : (1 - ‖t‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        linarith
  obtain ⟨C, h0, hC⟩ := key
  refine ⟨C, h0, fun ξ hξ => ?_⟩
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  obtain ⟨S, hS, hSn⟩ := hC (‖ξ‖⁻¹ • ξ) (by simp [norm_smul, hn.ne'])
  refine ⟨((‖ξ‖⁻¹ : ℝ) : ℂ) • S, ?_, ?_⟩
  · rw [← hS, ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.comp_smul]
    congr 1
    simp only [s, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]
    calc ‖ξ‖⁻¹ * ‖S‖ * ‖ξ‖ = ‖S‖ := by field_simp
      _ ≤ C := hSn

omit [Fintype ι] [DecidableEq ι] [CompleteSpace V] [FiniteDimensional ℂ V] in
lemma norm_Mop_le (a : WE ι ℂ) : ‖(Mop a : WE ι V →L[ℂ] WE ι V)‖ ≤ ‖a‖ := by
  unfold Mop
  rw [WE.norm_eq]
  have h1 : ∀ m, ‖a m • (sh m : WE ι V →L[ℂ] WE ι V)‖ ≤ ‖a m‖ := fun m => by
    have h1 : ‖(sh m : WE ι V →L[ℂ] WE ι V)‖ ≤ 1 := norm_sh_le m
    refine (norm_smul_le (a m) (sh m : WE ι V →L[ℂ] WE ι V)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have h2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 (WE.summable a)
  exact (norm_tsum_le_tsum_norm h2).trans (h2.tsum_le_tsum h1 (WE.summable a))

omit [FiniteDimensional ℂ V] in
lemma norm_ev_le (a : WE ι V) (x : ι → ℝ) : ‖ev x a‖ ≤ ‖a‖ := by
  have h := hasSum_ev x a
  have h1 : ∀ k, ‖ep k x • a k‖ = ‖a k‖ := fun k => by rw [norm_smul, norm_ep, one_mul]
  have h2 : Summable fun k => ‖ep k x • a k‖ := by simp_rw [h1]; exact WE.summable a
  rw [← h.tsum_eq, WE.norm_eq]
  refine (norm_tsum_le_tsum_norm h2).trans (le_of_eq ?_)
  exact tsum_congr h1

/-- representation of a compactly supported smooth function -/
lemma rep_smooth {g : (ι → ℝ) → V} (hg : ContDiff ℝ ∞ g) (hs : ∀ z, 3 / 8 < ‖z‖ → g z = 0) :
    ∃ f : WE ι V, (∀ z, (∀ i, |z i| < 1 / 2) → ev z f = g z) ∧
      ∀ l, ∃ d : WE ι V, (∀ k, d k = (2 * Real.pi * Complex.I * (k l : ℂ)) • f k) ∧
        ∀ z, (∀ i, |z i| < 1 / 2) → ev z d = fderiv ℝ g z (Pi.single l 1) := by
  obtain ⟨c, h1, h2, h3⟩ := FL hg hs
  refine ⟨WE.mk c h1, fun z hz => ?_, fun l => ⟨WE.mk _ (h3 l).1, fun k => rfl, fun z hz => ?_⟩⟩
  · exact (hasSum_ev z (WE.mk c h1)).unique (h2 z hz)
  · exact (hasSum_ev z (WE.mk _ (h3 l).1)).unique ((h3 l).2 z hz)

omit [DecidableEq ι] in
lemma cube_of_norm {z : ι → ℝ} (h : ‖z‖ < 1 / 2) : ∀ i, |z i| < 1 / 2 := fun i =>
  lt_of_le_of_lt (norm_le_pi_norm z i) h

/-- the deformed function and its derivatives in coefficients -/
lemma core_rep {g : (ι → ℝ) → V} (hg : ContDiff ℝ ∞ g) (hs : ∀ z, 1 / 4 ≤ ‖z‖ → g z = 0)
    {η : (ι → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : ∀ z, 1 / 16 ≤ ‖z‖ → η z = 0)
    {dη : ι → WE ι ℂ} (hdη : ∀ l z, (∀ i, |z i| < 1 / 2) →
      ev z (dη l) = ((fderiv ℝ η z (Pi.single l 1) : ℝ) : ℂ)) (θ : ι → ℝ) :
    ∃ (f : WE ι V) (y : ι → WE ι V),
      (∀ z, (∀ i, |z i| < 1 / 2) → ev z f = g (z + η z • θ)) ∧
      (∀ l z, (∀ i, |z i| < 1 / 2) →
        ev z (y l) = fderiv ℝ g (z + η z • θ) (Pi.single l 1)) ∧
      ∀ l k, (y l + Mop (dη l) (∑ j, (θ j : ℂ) • y j)) k =
        (2 * Real.pi * Complex.I * (k l : ℂ)) • f k := by
  let Φ : (ι → ℝ) → (ι → ℝ) := fun z => z + η z • θ
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_id.add (hη.smul contDiff_const)
  have hΦs : ∀ z, 1 / 16 ≤ ‖z‖ → Φ z = z := fun z hz => by simp [Φ, hηs z hz]
  have hg0 : ∀ z, 1 / 4 < ‖z‖ → fderiv ℝ g z = 0 := fun z hz => by
    have hopen : IsOpen {w : ι → ℝ | (1 / 4 : ℝ) < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hev : g =ᶠ[𝓝 z] (fun _ => (0 : V)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => hs w (le_of_lt hw)
    rw [hev.fderiv_eq]; simp
  have h1 : ∀ z, 3 / 8 < ‖z‖ → g (Φ z) = 0 := fun z hz => by
    rw [hΦs z (by linarith)]; exact hs z (by linarith)
  have h2 : ∀ l z, 3 / 8 < ‖z‖ → fderiv ℝ g (Φ z) (Pi.single l 1) = 0 := fun l z hz => by
    rw [hΦs z (by linarith), hg0 z (by linarith)]; rfl
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  obtain ⟨f, hf, hfd⟩ := rep_smooth (hg.comp hΦ) h1
  choose y hy _ using fun l : ι => rep_smooth (V := V)
    (g := fun z => fderiv ℝ g (Φ z) (Pi.single l 1)) ((hg'.comp hΦ).clm_apply contDiff_const) (h2 l)
  refine ⟨f, y, hf, hy, fun l k => ?_⟩
  obtain ⟨d, hdk, hd⟩ := hfd l
  rw [← hdk]
  suffices hsuff : y l + Mop (dη l) (∑ j, (θ j : ℂ) • y j) = d by rw [hsuff]
  refine WE.ext_ev fun z hz => ?_
  rw [hd z hz, map_add, ev_Mop, hdη l z hz, map_sum, hy l z hz]
  have hgz : HasFDerivAt g (fderiv ℝ g (Φ z)) (Φ z) := (hg.differentiable (by simp) _).hasFDerivAt
  have hηz : HasFDerivAt η (fderiv ℝ η z) z := (hη.differentiable (by simp) _).hasFDerivAt
  have hΦz : HasFDerivAt Φ (ContinuousLinearMap.id ℝ (ι → ℝ) + (fderiv ℝ η z).smulRight θ) z :=
    (hasFDerivAt_id z).add (hηz.smul_const θ)
  rw [(hgz.comp z hΦz).fderiv, ContinuousLinearMap.comp_apply]
  have e1 : (ContinuousLinearMap.id ℝ (ι → ℝ) + (fderiv ℝ η z).smulRight θ) (Pi.single l 1) =
      (Pi.single l 1 : ι → ℝ) + (fderiv ℝ η z (Pi.single l 1)) • θ := rfl
  rw [e1, map_add, map_smul]
  congr 1
  have e2 : fderiv ℝ g (Φ z) θ = ∑ j, (θ j : ℂ) • fderiv ℝ g (Φ z) (Pi.single j 1) := by
    conv_lhs => rw [← Finset.univ_sum_single θ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Pi.single j (θ j) : ι → ℝ) = θ j • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul]; exact (Complex.coe_smul _ _).symm
  rw [e2]
  have e3 : ∀ j, ev z ((θ j : ℂ) • y j) = (θ j : ℂ) • fderiv ℝ g (Φ z) (Pi.single j 1) := fun j => by
    rw [map_smul, hy j z hz]
  simp_rw [e3]
  exact (Complex.coe_smul _ _).symm

end LTprep
end OMA374139

namespace OMA374139

open Set Filter MeasureTheory Topology
open scoped ContDiff BigOperators ENNReal NNReal

section Bump
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma BUMP : ∃ (η : (ι → ℝ) → ℝ) (ηh : WE ι ℂ) (dη : ι → WE ι ℂ) (xh : ι → WE ι ℂ),
    ContDiff ℝ ∞ η ∧ (∀ z, 1 / 16 ≤ ‖z‖ → η z = 0) ∧ η 0 = 1 ∧ (∀ z, |η z| ≤ 1) ∧
    (∀ z, (∀ i, |z i| < 1 / 2) → ev z ηh = (η z : ℂ)) ∧
    (∀ l z, (∀ i, |z i| < 1 / 2) → ev z (dη l) = ((fderiv ℝ η z (Pi.single l 1) : ℝ) : ℂ)) ∧
    (∀ l z, ‖z‖ < 1 / 4 → ev z (xh l) = (z l : ℂ)) := by
  let η : ContDiffBump (0 : ι → ℝ) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
  let χ : ContDiffBump (0 : ι → ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  have hη : ContDiff ℝ ∞ (η : (ι → ℝ) → ℝ) := η.contDiff
  have hχ : ContDiff ℝ ∞ (χ : (ι → ℝ) → ℝ) := χ.contDiff
  have hη0 : ∀ z, 1 / 16 ≤ ‖z‖ → η z = 0 := fun z hz =>
    η.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
  have hχ0 : ∀ z, 3 / 8 ≤ ‖z‖ → χ z = 0 := fun z hz =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
  have hχ1 : ∀ z, ‖z‖ < 1 / 4 → χ z = 1 := fun z hz =>
    χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hz.le)
  have hηC : ContDiff ℝ ∞ (fun z => ((η z : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hη
  obtain ⟨ηh, h1, h2⟩ := rep_smooth hηC (fun z hz => by
    rw [hη0 z (by linarith)]; simp)
  choose dη _ hd using h2
  choose xh hx _ using fun l : ι => rep_smooth (V := ℂ) (g := fun z => ((χ z * z l : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (hχ.mul (contDiff_apply ℝ ℝ l))) (fun z hz => by
      rw [hχ0 z hz.le]; simp)
  refine ⟨η, ηh, dη, xh, hη, hη0, ?_, ?_, h1, ?_, ?_⟩
  · exact η.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  · intro z; rw [abs_of_nonneg η.nonneg]; exact η.le_one
  · intro l z hz
    rw [hd l z hz]
    have h3 : HasFDerivAt (fun z => ((η z : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ η z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z ((hη.differentiable (by simp) z).hasFDerivAt)
    rw [h3.fderiv]; rfl
  · intro l z hz
    rw [hx l z (cube_of_norm (by linarith)), hχ1 z hz, one_mul]

omit [DecidableEq ι] in
lemma CUT {v : (ι → ℝ) → V} (hv : ContDiffOn ℝ ∞ v (Metric.ball 0 1)) :
    ∃ g : (ι → ℝ) → V, ContDiff ℝ ∞ g ∧ (∀ z, 3 / 16 ≤ ‖z‖ → g z = 0) ∧
      ∀ z, ‖z‖ < 1 / 8 → g =ᶠ[𝓝 z] v := by
  let χ : ContDiffBump (0 : ι → ℝ) := ⟨1 / 8, 3 / 16, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ (χ : (ι → ℝ) → ℝ) := χ.contDiff
  have hχ0 : ∀ z, 3 / 16 ≤ ‖z‖ → χ z = 0 := fun z hz =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
  have hχ1 : ∀ z, ‖z‖ < 1 / 8 → χ z = 1 := fun z hz =>
    χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hz.le)
  refine ⟨fun z => χ z • v z, ?_, fun z hz => by simp only [hχ0 z hz, zero_smul], fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < 1
    · exact hχ.contDiffAt.smul (hv.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hx)))
    · have hopen : IsOpen {w : ι → ℝ | (3 / 16 : ℝ) < ‖w‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : (fun z => χ z • v z) =ᶠ[𝓝 x] (fun _ => (0 : V)) :=
        Filter.eventually_of_mem (hopen.mem_nhds (by
          simp only [Set.mem_setOf_eq]; linarith [not_lt.mp hx])) fun w hw => by
            simp only [hχ0 w (le_of_lt hw), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hopen : IsOpen {w : ι → ℝ | ‖w‖ < (1 / 8 : ℝ)} := isOpen_lt continuous_norm continuous_const
    exact Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => by
      simp only [hχ1 w hw, one_smul]

end Bump

section Alg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']
  [FiniteDimensional ℂ V']

omit [CompleteSpace V'] [DecidableEq ι] in
lemma INVS (σ : ι → V →L[ℂ] V')
    (hσ : ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective (∑ l, (ξ l : ℂ) • σ l : V →L[ℂ] V')) :
    ∃ (S : (ι → ℤ) → V' →L[ℂ] V) (C : ℝ), 0 ≤ C ∧ (∀ k, ‖S k‖ ≤ C) ∧
      (∀ l k, ‖(2 * Real.pi * Complex.I * (k l : ℂ)) • S k‖ ≤ C) ∧ S 0 = 0 ∧
      ∀ k, k ≠ 0 → ∀ u, S k (∑ l, (2 * Real.pi * Complex.I * (k l : ℂ)) • σ l u) = u := by
  obtain ⟨C, hC, h⟩ := LI σ hσ
  have hne : ∀ k : ι → ℤ, k ≠ 0 → (fun l => (k l : ℝ)) ≠ 0 := fun k hk h => hk (by
    ext l; have := congrFun h l; simpa using this)
  choose S0 h1 h2 using h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hpin : 1 ≤ ‖(2 * Real.pi * Complex.I : ℂ)‖ := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Complex.norm_two,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  let S : (ι → ℤ) → V' →L[ℂ] V := fun k => if hk : k = 0 then 0 else
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • S0 _ (hne k hk)
  have hS0 : S 0 = 0 := by simp [S]
  have hSk : ∀ k (hk : k ≠ 0), S k = (2 * Real.pi * Complex.I : ℂ)⁻¹ • S0 _ (hne k hk) := fun k hk => by
    simp only [S, dif_neg hk]
  have hkn : ∀ k : ι → ℤ, k ≠ 0 → 1 ≤ ‖(fun l => (k l : ℝ))‖ := fun k hk => by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hk
    refine le_trans ?_ (norm_le_pi_norm (fun l => (k l : ℝ)) l)
    rw [Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hl
  refine ⟨S, C, hC, fun k => ?_, fun l k => ?_, hS0, fun k hk u => ?_⟩
  · by_cases hk : k = 0
    · subst hk; rw [hS0, norm_zero]; exact hC
    · rw [hSk k hk, norm_smul, norm_inv]
      have h3 := h2 _ (hne k hk)
      have h4 : ‖S0 _ (hne k hk)‖ ≤ C := le_trans (le_mul_of_one_le_right (norm_nonneg _) (hkn k hk)) h3
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hpin)).trans h4
  · by_cases hk : k = 0
    · subst hk; rw [hS0, smul_zero, norm_zero]; exact hC
    · rw [hSk k hk, smul_smul, mul_comm (2 * Real.pi * Complex.I : ℂ), mul_assoc,
        mul_inv_cancel₀ hpi, mul_one, norm_smul, mul_comm]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (h2 _ (hne k hk))
      have := norm_le_pi_norm (fun l => (k l : ℝ)) l
      rw [Complex.norm_intCast]; exact this
  · rw [hSk k hk]
    have h3 := congrArg (fun A => A u) (h1 _ (hne k hk))
    simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply] at h3
    have h4 : ∑ l, (2 * Real.pi * Complex.I * (k l : ℂ)) • σ l u =
        (2 * Real.pi * Complex.I : ℂ) • ∑ l, (((k l : ℝ)) : ℂ) • σ l u := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul]; simp
    rw [h4, _root_.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hpi, one_smul]
    exact h3

lemma SOL (σ : ι → V →L[ℂ] V') (x0 : ι → ℝ)
    (hσ : ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective (∑ l, (ξ l : ℂ) • σ l : V →L[ℂ] V')) :
    ∃ (𝒮 : WE ι V' →L[ℂ] WE ι V) (𝒮' : ι → WE ι V' →L[ℂ] WE ι V),
      ∀ (f : WE ι V) (d : ι → WE ι V),
        (∀ l k, d l k = (2 * Real.pi * Complex.I * (k l : ℂ)) • f k) → ev x0 f = 0 →
        𝒮 (∑ l, cm (σ l) (d l)) = f ∧ ∀ l, 𝒮' l (∑ j, cm (σ j) (d j)) = d l := by
  obtain ⟨S, C, hC, h1, h2, h3, h4⟩ := INVS σ hσ
  let D : WE ι V' →L[ℂ] WE ι V := dg S C h1
  refine ⟨D - cst.comp ((ev x0).comp D), fun l => dg _ C (h2 l), fun f d hd hf => ?_⟩
  have hs : ∀ k, (∑ l, cm (σ l) (d l) : WE ι V') k =
      ∑ l, (2 * Real.pi * Complex.I * (k l : ℂ)) • σ l (f k) := fun k => by
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cm_apply, hd, map_smul]
  have hD : ∀ k, k ≠ 0 → D (∑ l, cm (σ l) (d l)) k = f k := fun k hk => by
    rw [dg_apply, hs, h4 k hk]
  have hD0 : D (∑ l, cm (σ l) (d l)) 0 = 0 := by
    rw [dg_apply, h3]; rfl
  have hDf : D (∑ l, cm (σ l) (d l)) = f - cst (f 0) := by
    refine lp.ext (funext fun k => ?_)
    rw [lp.coeFn_sub, Pi.sub_apply, cst_apply]
    by_cases hk : k = 0
    · subst hk; rw [hD0, if_pos rfl, sub_self]
    · rw [hD k hk, if_neg hk, sub_zero]
  constructor
  · rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hDf, map_sub, hf,
      ev_cst, map_sub, map_zero]
    abel
  · intro l
    refine lp.ext (funext fun k => ?_)
    rw [dg_apply, hs, hd]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [_root_.smul_apply, h4 k hk]

end Alg
end OMA374139

namespace OMA374139

open Set Filter MeasureTheory Topology
open scoped ContDiff BigOperators ENNReal NNReal

section AnComp
variable {P E F G : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

lemma anComp {f : P → F →L[ℂ] G} {g : P → E →L[ℂ] F} {p : P} (hf : AnalyticAt ℂ f p)
    (hg : AnalyticAt ℂ g p) : AnalyticAt ℂ (fun q => (f q).comp (g q)) p :=
  ((ContinuousLinearMap.compL ℂ E F G).analyticAt_bilinear (f p, g p)).comp₂ hf hg

lemma anApp {f : P → F →L[ℂ] G} {p : P} (hf : AnalyticAt ℂ f p) (u : F) :
    AnalyticAt ℂ (fun q => f q u) p :=
  ((ContinuousLinearMap.apply ℂ G u).analyticAt (f p)).comp hf

/-- resolvent with an analytic parameter -/
lemma SOLVE [CompleteSpace E] {K : P → E →L[ℂ] E} {ρ : ℝ} (hρ : 0 < ρ)
    (hK : ∀ p, ‖p‖ < ρ → AnalyticAt ℂ K p) (h0 : K 0 = 0) :
    ∃ ε, 0 < ε ∧ ε ≤ ρ ∧ ∃ I : P → E →L[ℂ] E, (∀ p, ‖p‖ < ε → AnalyticAt ℂ I p) ∧
      ∀ p, ‖p‖ < ε → ∀ Z g : E, Z + K p Z = g → Z = I p g := by
  have hc : ContinuousAt K 0 := (hK 0 (by simpa using hρ)).continuousAt
  have hev : ∀ᶠ p in 𝓝 (0 : P), ‖K p‖ < 1 / 2 := by
    refine hc.norm.eventually_lt continuousAt_const ?_
    rw [h0, norm_zero]; norm_num
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min ε ρ, lt_min hε hρ, min_le_right _ _, fun p => Ring.inverse (1 + K p), fun p hp => ?_, ?_⟩
  · have h1 : ‖-K p‖ < 1 := by
      rw [norm_neg]
      exact (hb (by rw [dist_zero_right]; exact hp.trans_le (min_le_left _ _))).trans (by norm_num)
    have h2 := analyticAt_inverse (𝕜 := ℂ) (Units.oneSub (-K p) h1)
    have h3 : ((Units.oneSub (-K p) h1 : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = 1 + K p := by
      rw [Units.val_oneSub, sub_neg_eq_add]
    rw [h3] at h2
    exact h2.comp (f := fun p => 1 + K p)
      (analyticAt_const.add (hK p (hp.trans_le (min_le_right _ _))))
  · intro p hp Z g hZ
    have h1 : ‖-K p‖ < 1 := by
      rw [norm_neg]
      exact (hb (by rw [dist_zero_right]; exact hp.trans_le (min_le_left _ _))).trans (by norm_num)
    have h3 : ((Units.oneSub (-K p) h1 : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = 1 + K p := by
      rw [Units.val_oneSub, sub_neg_eq_add]
    have h4 : Ring.inverse (1 + K p) * (1 + K p) = 1 :=
      Ring.inverse_mul_cancel _ ⟨_, h3⟩
    have h5 := congrArg (fun A : E →L[ℂ] E => A Z) h4
    simp only [_root_.mul_apply_eq_comp, _root_.add_apply, ContinuousLinearMap.one_apply] at h5
    rw [← hZ]
    exact h5.symm

end AnComp

section LT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']
  [FiniteDimensional ℂ V']

lemma PSfam {β G : Type*} [Fintype β] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {b : β → (ι → ℂ) → G} {w0 : ι → ℂ} (hb : ∀ i, AnalyticAt ℂ (b i) w0) :
    ∃ (c : β → (k : ℕ) → (Fin k → ι) → G) (C ρ : ℝ), 0 < ρ ∧
      (∀ i k, (∑ a : Fin k → ι, ‖c i k a‖) * ρ ^ k ≤ C) ∧
      (∀ i, c i 0 (fun i => i.elim0) = b i w0) ∧
      ∀ i, ∀ h : ι → ℂ, ‖h‖ < ρ →
        HasSum (fun k => ∑ a : Fin k → ι, (∏ i, h (a i)) • c i k a) (b i (w0 + h)) := by
  obtain ⟨c, C, ρ, h0, h1, h2, h3⟩ := PS (b := fun w i => b i w) (analyticAt_pi_iff.mpr hb)
  refine ⟨fun i k a => c k a i, C, ρ, h0, fun i k => ?_, fun i => ?_, fun i h hh => ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (h1 k)
    exact Finset.sum_le_sum fun a _ => norm_le_pi_norm (c k a) i
  · exact congrFun h2 i
  · have := (Pi.hasSum.mp (h3 h hh)) i
    simpa only [Finset.sum_apply, Pi.smul_apply] using this

/-- the linear combination of the derivative components -/
noncomputable def comb (θ : ι → ℂ) : (WE ι V × (ι → WE ι V)) →L[ℂ] WE ι V :=
  ∑ j, θ j • (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ _ _)

omit [DecidableEq ι] [CompleteSpace V] [FiniteDimensional ℂ V] in
lemma comb_apply (θ : ι → ℂ) (Z : WE ι V × (ι → WE ι V)) : comb θ Z = ∑ j, θ j • Z.2 j := by
  unfold comb
  rw [_root_.sum_apply]; rfl

/-- the remainder operator -/
noncomputable def Rop (B : ι → WE ι V →L[ℂ] WE ι V') (B0 : WE ι V →L[ℂ] WE ι V')
    (s : ι → WE ι V →L[ℂ] WE ι V') (M : ι → WE ι V →L[ℂ] WE ι V) (θ : ι → ℂ) :
    (WE ι V × (ι → WE ι V)) →L[ℂ] WE ι V' :=
  ∑ l, (B l - s l).comp ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℂ _ _))
    - (∑ l, (s l).comp (M l)).comp (comb θ) + B0.comp (ContinuousLinearMap.fst ℂ _ _)

/-- the fixed point operator -/
noncomputable def Kop (S : WE ι V' →L[ℂ] WE ι V) (S' : ι → WE ι V' →L[ℂ] WE ι V)
    (B : ι → WE ι V →L[ℂ] WE ι V') (B0 : WE ι V →L[ℂ] WE ι V')
    (s : ι → WE ι V →L[ℂ] WE ι V') (M : ι → WE ι V →L[ℂ] WE ι V) (θ : ι → ℂ) :
    (WE ι V × (ι → WE ι V)) →L[ℂ] (WE ι V × (ι → WE ι V)) :=
  (S.prod (ContinuousLinearMap.pi S')).comp (Rop B B0 s M θ) +
    ((0 : WE ι V →L[ℂ] WE ι V).prod (ContinuousLinearMap.pi M)).comp (comb θ)

omit [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ V'] in
lemma Kop_eq (S : WE ι V' →L[ℂ] WE ι V) (S' : ι → WE ι V' →L[ℂ] WE ι V)
    (B : ι → WE ι V →L[ℂ] WE ι V') (B0 : WE ι V →L[ℂ] WE ι V')
    (s : ι → WE ι V →L[ℂ] WE ι V') (M : ι → WE ι V →L[ℂ] WE ι V) (θ : ι → ℂ)
    (f : WE ι V) (y d : ι → WE ι V) (h : WE ι V')
    (h1 : ∑ l, B l (y l) + B0 f = h) (h2 : ∀ l, d l = y l + M l (∑ j, θ j • y j))
    (h3 : S (∑ l, s l (d l)) = f) (h4 : ∀ l, S' l (∑ j, s j (d j)) = d l) :
    (f, y) + Kop S S' B B0 s M θ (f, y) = (S h, fun l => S' l h) := by
  have hR : Rop B B0 s M θ (f, y) = h - ∑ l, s l (d l) := by
    unfold Rop
    rw [_root_.add_apply, _root_.sub_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply (∑ l, _),
      comb_apply, _root_.sum_apply, ← h1]
    simp only [h2, ContinuousLinearMap.comp_apply, _root_.sub_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', map_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  unfold Kop
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hR, comb_apply]
  ext1
  · change f + (S (h - ∑ l, s l (d l)) + 0) = S h
    rw [map_sub, h3]; abel
  · funext l
    change y l + (S' l (h - ∑ l, s l (d l)) + M l (∑ j, θ j • y j)) = S' l h
    rw [map_sub, h4, h2]; abel

omit [DecidableEq ι] [CompleteSpace V] [FiniteDimensional ℂ V] in
lemma analytic_comb {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {θ : P → ι → ℂ} {p : P}
    (hθ : ∀ j, AnalyticAt ℂ (fun q => θ q j) p) :
    AnalyticAt ℂ (fun q => (comb (θ q) : (WE ι V × (ι → WE ι V)) →L[ℂ] WE ι V)) p := by
  unfold comb
  exact Finset.analyticAt_fun_sum _ fun j _ => (hθ j).smul analyticAt_const

omit [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ V'] in
lemma analytic_Kop {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {θ : P → ι → ℂ} {p : P}
    (S : WE ι V' →L[ℂ] WE ι V) (S' : ι → WE ι V' →L[ℂ] WE ι V)
    (s : ι → WE ι V →L[ℂ] WE ι V') (M : ι → WE ι V →L[ℂ] WE ι V)
    {B : P → ι → WE ι V →L[ℂ] WE ι V'} {B0 : P → WE ι V →L[ℂ] WE ι V'}
    (hθ : ∀ j, AnalyticAt ℂ (fun q => θ q j) p) (hB : ∀ l, AnalyticAt ℂ (fun q => B q l) p)
    (hB0 : AnalyticAt ℂ B0 p) :
    AnalyticAt ℂ (fun q => Kop S S' (B q) (B0 q) s M (θ q)) p := by
  unfold Kop Rop
  refine AnalyticAt.fun_add (anComp analyticAt_const ?_) (anComp analyticAt_const (analytic_comb hθ))
  refine AnalyticAt.fun_add (AnalyticAt.fun_sub ?_ (anComp analyticAt_const (analytic_comb hθ)))
    (anComp hB0 analyticAt_const)
  exact Finset.analyticAt_fun_sum _ fun l _ =>
    anComp ((hB l).fun_sub analyticAt_const) analyticAt_const

omit [DecidableEq ι] [CompleteSpace V] [CompleteSpace V'] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ V'] in
lemma Kop_zero (S : WE ι V' →L[ℂ] WE ι V) (S' : ι → WE ι V' →L[ℂ] WE ι V)
    (s : ι → WE ι V →L[ℂ] WE ι V') (M : ι → WE ι V →L[ℂ] WE ι V) :
    Kop S S' s 0 s M 0 = 0 := by
  have h : (comb 0 : (WE ι V × (ι → WE ι V)) →L[ℂ] WE ι V) = 0 := by
    refine ContinuousLinearMap.ext fun Z => ?_
    rw [comb_apply]; simp
  unfold Kop Rop
  rw [h]; simp

end LT
end OMA374139

namespace OMA374139

open Set Filter MeasureTheory Topology
open scoped ContDiff BigOperators ENNReal NNReal

section LTmain
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']
  [FiniteDimensional ℂ V']

/-- multiplication by the deformed coordinates -/
noncomputable def Tt (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (J : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ηh : WE ι ℂ) (xh : ι → WE ι ℂ) (r : ℂ) (e θ : ι → ℂ) :
    ι → (WE ι V →L[ℂ] WE ι V) :=
  fun j => r • (e j • (1 : WE ι V →L[ℂ] WE ι V) +
    ∑ l, J (Pi.single l 1) j • ((Mop (xh l) : WE ι V →L[ℂ] WE ι V) + θ l • Mop ηh))

noncomputable def K1 (J : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ηh : WE ι ℂ) (xh : ι → WE ι ℂ) : ℝ :=
  1 + ∑ l, ‖J (Pi.single l 1)‖ * (‖xh l‖ + ‖ηh‖)

lemma K1_pos (J : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ηh : WE ι ℂ) (xh : ι → WE ι ℂ) : 0 < K1 J ηh xh := by
  unfold K1
  have : 0 ≤ ∑ l, ‖J (Pi.single l 1)‖ * (‖xh l‖ + ‖ηh‖) :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
lemma norm_Tt_le (J : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ηh : WE ι ℂ) (xh : ι → WE ι ℂ) (r : ℂ) (e θ : ι → ℂ)
    (he : ‖e‖ ≤ 1) (hθ : ‖θ‖ ≤ 1) : ‖Tt V J ηh xh r e θ‖ ≤ ‖r‖ * K1 J ηh xh := by
  have hK := K1_pos J ηh xh
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  unfold Tt
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold K1
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_one₀ ((norm_le_pi_norm e j).trans he) (norm_nonneg _) ContinuousLinearMap.norm_id_le
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul]
    refine mul_le_mul (norm_le_pi_norm _ j) ?_ (norm_nonneg _) (norm_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add (norm_Mop_le _) ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm θ l).trans hθ)).trans
      (norm_Mop_le _)

lemma J_expand (J : (ι → ℂ) →L[ℂ] (ι → ℂ)) (z : ι → ℂ) :
    J z = ∑ l, z l • J (Pi.single l 1) := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- the value of the deformed coordinates at a point -/
noncomputable def hh (J : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ηh : WE ι ℂ) (xh : ι → WE ι ℂ) (r : ℂ) (e θ : ι → ℂ)
    (x : ι → ℝ) : ι → ℂ := r • (e + J (fun l => ev x (xh l) + θ l * ev x ηh))

lemma norm_hh_le (J : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ηh : WE ι ℂ) (xh : ι → WE ι ℂ) (r : ℂ) (e θ : ι → ℂ)
    (x : ι → ℝ) (he : ‖e‖ ≤ 1) (hθ : ‖θ‖ ≤ 1) : ‖hh J ηh xh r e θ x‖ ≤ ‖r‖ * K1 J ηh xh := by
  unfold hh K1
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add he ?_)
  rw [J_expand]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add (norm_ev_le _ _) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm θ l).trans hθ)).trans
    (norm_ev_le _ _)

omit [FiniteDimensional ℂ V] in
lemma ev_Tt (J : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ηh : WE ι ℂ) (xh : ι → WE ι ℂ) (r : ℂ) (e θ : ι → ℂ)
    (x : ι → ℝ) (j : ι) (u : WE ι V) :
    ev x (Tt V J ηh xh r e θ j u) = hh J ηh xh r e θ x j • ev x u := by
  unfold Tt hh
  rw [J_expand]
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.one_apply, map_smul,
    map_add, map_sum, ev_Mop, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, mul_smul, add_smul,
    Finset.sum_smul, smul_add]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [smul_smul, ← add_smul]
  congr 1; ring

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
lemma analytic_Tt (J : (ι → ℂ) →L[ℂ] (ι → ℂ)) (ηh : WE ι ℂ) (xh : ι → WE ι ℂ) (r : ℂ) (e θ : ι → ℂ) :
    AnalyticAt ℂ (fun θ => Tt V J ηh xh r e θ) θ := by
  unfold Tt
  refine analyticAt_pi_iff.mpr fun j => analyticAt_const.fun_smul (analyticAt_const.fun_add
    (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_smul (analyticAt_const.fun_add
      (AnalyticAt.fun_smul ?_ analyticAt_const))))
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) l).analyticAt θ

theorem LT [Nonempty ι] (b : ι → (ι → ℂ) → V →L[ℂ] V') (b0 : (ι → ℂ) → V →L[ℂ] V') (w0 : ι → ℂ)
    (hb : ∀ l, AnalyticAt ℂ (b l) w0) (hb0 : AnalyticAt ℂ b0 w0) (J : (ι → ℂ) →L[ℂ] (ι → ℂ))
    (hσ : ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective (∑ l, (ξ l : ℂ) • b l w0 : V →L[ℂ] V')) :
    ∃ κ, 0 < κ ∧ ∃ r0, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r < r0 → ∀ e : ι → ℂ, ‖e‖ ≤ 1 →
      ∀ v : (ι → ℝ) → V, ContDiffOn ℝ ∞ v (Metric.ball 0 1) →
      (∀ x ∈ Metric.ball (0 : ι → ℝ) 1,
        ∑ l, b l (w0 + (r : ℂ) • (e + J (cx x))) (fderiv ℝ v x (Pi.single l 1)) +
          (r : ℂ) • b0 (w0 + (r : ℂ) • (e + J (cx x))) (v x) = 0) →
      ∃ g : (ι → ℂ) → V, AnalyticOnNhd ℂ g (Metric.ball 0 κ) ∧
        ∀ x : ι → ℝ, ‖x‖ < κ → g (cx x) = v x := by
  obtain ⟨η, ηh, dη, xh, hη, hη0, hη1, hηle, hηh, hdη, hxh⟩ := BUMP (ι := ι)
  obtain ⟨c, C, ρ, hρ, hc, hc0, hcs⟩ := PSfam (β := Option ι) (w0 := w0)
    (b := fun o w => match o with | some l => b l w | none => b0 w) (by
      intro o; cases o with
      | none => exact hb0
      | some l => exact hb l)
  let x0 : ι → ℝ := fun _ => 7 / 16
  have hx0n : ‖x0‖ = 7 / 16 := by
    simp only [x0, pi_norm_const]; norm_num
  obtain ⟨S, S', hS⟩ := SOL (fun l => b l w0) x0 hσ
  let M : ι → WE ι V →L[ℂ] WE ι V := fun l => Mop (dη l)
  let s : ι → WE ι V →L[ℂ] WE ι V' := fun l => cm (b l w0)
  let B : (ι → (WE ι V →L[ℂ] WE ι V)) → ι → WE ι V →L[ℂ] WE ι V' := fun T l => (wps (c (some l))).sum T
  let B0 : (ι → (WE ι V →L[ℂ] WE ι V)) → WE ι V →L[ℂ] WE ι V' := fun T => (wps (c none)).sum T
  let K : (ι → (WE ι V →L[ℂ] WE ι V)) × ℂ × (ι → ℂ) →
      (WE ι V × (ι → WE ι V)) →L[ℂ] (WE ι V × (ι → WE ι V)) :=
    fun p => Kop S S' (B p.1) (p.2.1 • B0 p.1) s M p.2.2
  have hKan : ∀ p, ‖p‖ < ρ → AnalyticAt ℂ K p := by
    intro p hp
    have hp1 : p.1 ∈ Metric.ball (0 : ι → (WE ι V →L[ℂ] WE ι V)) ρ := by
      rw [mem_ball_zero_iff]; exact (norm_fst_le p).trans_lt hp
    refine analytic_Kop S S' s M (fun j => ?_) (fun l => ?_) ?_
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt _).comp
        (analyticAt_snd.comp analyticAt_snd)
    · exact AnalyticAt.comp (g := (wps (c (some l))).sum) (f := Prod.fst)
        (wps_analytic hρ (hc (some l)) _ hp1) analyticAt_fst
    · exact AnalyticAt.fun_smul (analyticAt_fst.comp analyticAt_snd)
        (AnalyticAt.comp (g := (wps (c none)).sum) (f := Prod.fst)
          (wps_analytic hρ (hc none) _ hp1) analyticAt_fst)
  have hK0 : K 0 = 0 := by
    have h1 : B 0 = s := by
      funext l
      change (wps (c (some l))).sum 0 = cm (b l w0)
      rw [wps_zero hρ (hc (some l)), hc0]
    change Kop S S' (B 0) ((0 : ℂ) • B0 0) s M 0 = 0
    rw [h1, zero_smul, Kop_zero]
  obtain ⟨ε, hε, hερ, I, hI, hIs⟩ := SOLVE hρ hKan hK0
  have hK1 := K1_pos J ηh xh
  refine ⟨min ε (1 / 16), by positivity, ε / (K1 J ηh xh + 1), by positivity, ?_⟩
  intro r hr hr0 e he v hv heq
  rw [lt_div_iff₀ (by positivity)] at hr0
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hrK : r * K1 J ηh xh < ε := by nlinarith
  have hrε : r < ε := by nlinarith
  obtain ⟨g0, hg0, hg0s, hg0v⟩ := CUT hv
  choose f y hf hy hd using fun θ' : ι → ℝ =>
    core_rep hg0 (fun z hz => hg0s z (by linarith)) hη hη0 hdη θ'
  let T : (ι → ℂ) → ι → (WE ι V →L[ℂ] WE ι V) := fun θ => Tt V J ηh xh r e θ
  let op : (ι → ℝ) → WE ι V' := fun θ' =>
    ∑ l, B (T (cx θ')) l (y θ' l) + ((r : ℂ) • B0 (T (cx θ'))) (f θ')
  have hTn : ∀ θ : ι → ℂ, ‖θ‖ ≤ 1 → ‖T θ‖ < ε := fun θ hθ => by
    have := norm_Tt_le (V := V) J ηh xh r e θ he hθ
    rw [hrn] at this; exact this.trans_lt hrK
  -- evaluation
  have hev : ∀ θ' : ι → ℝ, ‖θ'‖ ≤ 1 → ∀ x, (∀ i, |x i| < 1 / 2) → ev x (op θ') =
      ∑ l, b l (w0 + hh J ηh xh r e (cx θ') x) (fderiv ℝ g0 (x + η x • θ') (Pi.single l 1)) +
        (r : ℂ) • b0 (w0 + hh J ηh xh r e (cx θ') x) (g0 (x + η x • θ')) := by
    intro θ' hθ' x hx
    have hθn : ‖cx θ'‖ ≤ 1 := by rw [norm_cx]; exact hθ'
    have h1 : ‖hh J ηh xh r e (cx θ') x‖ < ρ := by
      have := norm_hh_le J ηh xh r e (cx θ') x he hθn
      rw [hrn] at this; exact (this.trans_lt hrK).trans_le hερ
    have h2 : ∀ j u, ev x (T (cx θ') j u) = hh J ηh xh r e (cx θ') x j • ev x u := fun j u =>
      ev_Tt J ηh xh r e (cx θ') x j u
    have h3 := (hTn _ hθn).trans_le hερ
    change ev x (∑ l, B (T (cx θ')) l (y θ' l) + ((r : ℂ) • B0 (T (cx θ'))) (f θ')) = _
    rw [map_add, map_sum, _root_.smul_apply, map_smul]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hy θ' l x hx]
      exact ev_wps hρ (hc (some l)) h2 h3 (hcs (some l) _ h1) _
    · congr 1
      rw [← hf θ' x hx]
      exact ev_wps hρ (hc none) h2 h3 (hcs none _ h1) _
  -- independence of the deformation parameter
  have hind : ∀ θ' : ι → ℝ, ‖θ'‖ < 1 / 16 → op θ' = op 0 := by
    intro θ' hθ'
    refine WE.ext_ev fun x hx => ?_
    rw [hev θ' (by linarith) x hx, hev 0 (by simp) x hx]
    by_cases hx16 : 1 / 16 ≤ ‖x‖
    · have hz : η x = 0 := hη0 x hx16
      have hhe : hh J ηh xh r e (cx θ') x = hh J ηh xh r e (cx 0) x := by
        unfold hh; rw [hηh x hx, hz]; simp
      rw [hz, zero_smul, zero_smul, hhe]
    · have hx16 : ‖x‖ < 1 / 16 := not_le.mp hx16
      have key : ∀ θ'' : ι → ℝ, ‖θ''‖ < 1 / 16 →
          ∑ l, b l (w0 + hh J ηh xh r e (cx θ'') x) (fderiv ℝ g0 (x + η x • θ'') (Pi.single l 1)) +
          (r : ℂ) • b0 (w0 + hh J ηh xh r e (cx θ'') x) (g0 (x + η x • θ'')) = 0 := by
        intro θ'' hθ''
        have h1 : ‖x + η x • θ''‖ < 1 / 8 := by
          refine (norm_add_le _ _).trans_lt ?_
          rw [norm_smul, Real.norm_eq_abs]
          have := mul_le_mul_of_nonneg_right (hηle x) (norm_nonneg θ'')
          linarith
        have h2 : hh J ηh xh r e (cx θ'') x = (r : ℂ) • (e + J (cx (x + η x • θ''))) := by
          unfold hh
          congr 3
          funext l
          rw [hxh l x (by linarith), hηh x hx]
          simp only [cx_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
          ring
        rw [h2, (hg0v _ h1).fderiv_eq, (hg0v _ h1).eq_of_nhds]
        exact heq _ (by rw [mem_ball_zero_iff]; linarith)
      rw [key θ' hθ', key 0 (by simp)]
  -- conclusion
  let Q : WE ι V × (ι → WE ι V) := (S (op 0), fun l => S' l (op 0))
  let p : (ι → ℂ) → (ι → (WE ι V →L[ℂ] WE ι V)) × ℂ × (ι → ℂ) := fun θ => (T θ, (r : ℂ), θ)
  have hpn : ∀ θ : ι → ℂ, ‖θ‖ < min ε (1 / 16) → ‖p θ‖ < ε := fun θ hθ => by
    have h1 := hθ.trans_le (min_le_left _ _)
    have h2 := hθ.trans_le (min_le_right _ _)
    refine max_lt (hTn θ (by linarith)) (max_lt ?_ h1)
    change ‖(r : ℂ)‖ < ε
    rw [hrn]; exact hrε
  refine ⟨fun θ => ev 0 (I (p θ) Q).1, fun θ hθ => ?_, fun x hx => ?_⟩
  · rw [mem_ball_zero_iff] at hθ
    have h1 : AnalyticAt ℂ p θ := (analytic_Tt J ηh xh r e θ).prod (analyticAt_const.prod analyticAt_id)
    have h2 : AnalyticAt ℂ (fun θ => I (p θ)) θ := AnalyticAt.comp (hI _ (hpn θ hθ)) h1
    exact (((ev 0).comp (ContinuousLinearMap.fst ℂ (WE ι V) (ι → WE ι V))).analyticAt _).comp
      (anApp h2 Q)
  · have hx1 := hx.trans_le (min_le_right _ _)
    have hf0 : ev x0 (f x) = 0 := by
      rw [hf x x0 (cube_of_norm (by rw [hx0n]; norm_num)), hη0 x0 (by rw [hx0n]; norm_num), zero_smul,
        add_zero]
      exact hg0s x0 (by rw [hx0n]; norm_num)
    obtain ⟨hs1, hs2⟩ := hS (f x) (fun l => y x l + M l (∑ j, cx x j • y x j)) (hd x) hf0
    have h1 := Kop_eq S S' (B (T (cx x))) ((r : ℂ) • B0 (T (cx x))) s M (cx x) (f x) (y x) _ (op 0)
      (hind x hx1) (fun l => rfl) hs1 hs2
    have h2 := hIs (p (cx x)) (hpn _ (by rw [norm_cx]; exact hx)) (f x, y x) Q h1
    change ev 0 (I (p (cx x)) Q).1 = v x
    rw [← h2]
    change ev 0 (f x) = v x
    rw [hf x 0 (fun i => by simp), hη1, one_smul, zero_add]
    exact (hg0v x (by linarith)).eq_of_nhds

end LTmain
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section Unique
variable {ι : Type*} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

noncomputable def reP : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)
noncomputable def imP : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)

omit [Fintype ι] in
lemma reP_apply (z : ι → ℂ) (i : ι) : reP z i = (z i).re := rfl
omit [Fintype ι] in
lemma imP_apply (z : ι → ℂ) (i : ι) : imP z i = (z i).im := rfl
omit [Fintype ι] in
lemma reP_cx (x : ι → ℝ) : reP (cx x) = x := by ext i; rw [reP_apply, cx_apply, Complex.ofReal_re]
omit [Fintype ι] in
lemma imP_cx (x : ι → ℝ) : imP (cx x) = 0 := by ext i; rw [imP_apply, cx_apply, Complex.ofReal_im]; rfl
omit [Fintype ι] in
lemma re_im (z : ι → ℂ) : cx (reP z) + Complex.I • cx (imP z) = z := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, cx_apply, reP_apply, imP_apply, smul_eq_mul]
  rw [mul_comm]; exact Complex.re_add_im _

lemma norm_reP_le (z : ι → ℂ) : ‖reP z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)
lemma norm_imP_le (z : ι → ℂ) : ‖imP z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)

/-- a holomorphic function vanishing at small real points vanishes near zero -/
lemma UL0 {F : (ι → ℂ) → V} {ρ : ℝ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 ρ))
    (h : ∀ x : ι → ℝ, ‖x‖ < ρ → F (cx x) = 0) {z : ι → ℂ} (hz : ‖z‖ < ρ / 2) : F z = 0 := by
  let γ : ℂ → (ι → ℂ) := fun l => cx (reP z) + l • cx (imP z)
  let L : Set ℂ := γ ⁻¹' Metric.ball 0 ρ
  have hγ : ∀ l, AnalyticAt ℂ γ l := fun l =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hLc : Convex ℝ L := by
    intro a ha b hb s t hs ht hst
    have : γ (s • a + t • b) = s • γ a + t • γ b := by
      simp only [γ, smul_add, add_smul, smul_assoc]
      have : cx (reP z) = s • cx (reP z) + t • cx (reP z) := by rw [← add_smul, hst, one_smul]
      conv_lhs => rw [this]
      abel
    change γ (s • a + t • b) ∈ Metric.ball (0 : ι → ℂ) ρ
    rw [this]
    exact convex_ball (0 : ι → ℂ) ρ ha hb hs ht hst
  have hre := norm_reP_le z
  have him := norm_imP_le z
  have h0 : (0 : ℂ) ∈ L := by
    change γ 0 ∈ Metric.ball (0 : ι → ℂ) ρ
    simp only [γ, zero_smul, add_zero, mem_ball_zero_iff, norm_cx]; linarith [norm_nonneg z]
  have hI : Complex.I ∈ L := by
    change γ Complex.I ∈ Metric.ball (0 : ι → ℂ) ρ
    simp only [γ, re_im, mem_ball_zero_iff]; linarith [norm_nonneg z]
  have hreal : ∀ᶠ l : ℝ in 𝓝 0, F (γ (l : ℂ)) = 0 := by
    have h1 : ∀ l : ℝ, γ (l : ℂ) = cx (reP z + l • imP z) := fun l => by
      ext i; simp [γ, cx_apply]
    have h2 : ∀ᶠ l : ℝ in 𝓝 0, ‖reP z + l • imP z‖ < ρ := by
      have hc : Continuous fun l : ℝ => ‖reP z + l • imP z‖ := by fun_prop
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      rw [zero_smul, add_zero]; linarith [norm_nonneg z]
    filter_upwards [h2] with l hl
    rw [h1]; exact h _ hl
  have hfreq : ∃ᶠ l in 𝓝[≠] (0 : ℂ), (F ∘ γ) l = 0 := by
    have ht : Tendsto (fun l : ℝ => (l : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with l hl
        simpa using hl
    exact ht.frequently ((hreal.filter_mono nhdsWithin_le_nhds).frequently)
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (f := F ∘ γ) (U := L) (fun l hl => (hF _ hl).comp (hγ l)) hLc.isPreconnected h0 hfreq hI
  have h9 : F (γ Complex.I) = 0 := this
  simpa only [γ, re_im] using h9

lemma UL {O : Set (ι → ℂ)} (hO : IsOpen O) (hp : IsPreconnected O) {f : (ι → ℂ) → V}
    (hf : AnalyticOnNhd ℂ f O) {w1 : ι → ℂ} (hw : w1 ∈ O) (J Ji : (ι → ℂ) →L[ℂ] (ι → ℂ))
    (hJ : ∀ z, J (Ji z) = z)
    (h : ∀ᶠ x : ι → ℝ in 𝓝 0, f (w1 + J (cx x)) = 0) : ∀ w ∈ O, f w = 0 := by
  have hc : Continuous fun z => w1 + J z := by fun_prop
  have h1 : (fun z => w1 + J z) ⁻¹' O ∈ 𝓝 (0 : ι → ℂ) :=
    (hO.preimage hc).mem_nhds (by simpa using hw)
  obtain ⟨ρ1, hρ1, hb1⟩ := Metric.mem_nhds_iff.mp h1
  obtain ⟨ρ2, hρ2, hb2⟩ := Metric.eventually_nhds_iff.mp h
  have hF : AnalyticOnNhd ℂ (fun z => f (w1 + J z)) (Metric.ball 0 (min ρ1 ρ2)) := fun z hz =>
    AnalyticAt.comp (g := f) (hf _ (hb1 (Metric.ball_subset_ball (min_le_left _ _) hz)))
      (analyticAt_const.add (J.analyticAt z))
  have h2 : ∀ x : ι → ℝ, ‖x‖ < min ρ1 ρ2 → f (w1 + J (cx x)) = 0 := fun x hx =>
    hb2 (by rw [dist_zero_right]; exact hx.trans_le (min_le_right _ _))
  have h3 : f =ᶠ[𝓝 w1] 0 := by
    have hc2 : Continuous fun w => ‖Ji (w - w1)‖ := by fun_prop
    have : ∀ᶠ w in 𝓝 w1, ‖Ji (w - w1)‖ < min ρ1 ρ2 / 2 := by
      refine hc2.continuousAt.eventually_lt continuousAt_const ?_
      rw [sub_self, map_zero, norm_zero]; positivity
    filter_upwards [this] with w hw
    have := UL0 hF h2 hw
    simp only [hJ, add_sub_cancel] at this
    exact this
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hp hw h3

/-- existence of a holomorphic extension -/
def Ext (W : (ι → ℝ) → V) (S : Set (ι → ℂ)) : Prop :=
  ∃ g : (ι → ℂ) → V, AnalyticOnNhd ℂ g S ∧ ∀ a, cx a ∈ S → g (cx a) = W a

/-- uniqueness at a real point -/
lemma UR {W : (ι → ℝ) → V} {O : Set (ι → ℂ)} (hO : IsOpen O) (hp : IsPreconnected O)
    {f g : (ι → ℂ) → V} (hf : AnalyticOnNhd ℂ f O) (hg : AnalyticOnNhd ℂ g O)
    (hfW : ∀ a, cx a ∈ O → f (cx a) = W a) (hgW : ∀ a, cx a ∈ O → g (cx a) = W a)
    {a0 : ι → ℝ} (ha : cx a0 ∈ O) : ∀ w ∈ O, f w = g w := by
  have := UL (f := f - g) hO hp (hf.sub hg) ha (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
    (fun _ => rfl) (by
      have hc : Continuous fun x : ι → ℝ => cx (a0 + x) := by fun_prop
      have h1 : ∀ᶠ x in 𝓝 (0 : ι → ℝ), cx (a0 + x) ∈ O :=
        hc.continuousAt.eventually_mem (hO.mem_nhds (by simpa using ha))
      filter_upwards [h1] with x hx
      rw [ContinuousLinearMap.id_apply, ← map_add, Pi.sub_apply, hfW _ hx, hgW _ hx, sub_self])
  exact fun w hw => sub_eq_zero.mp (this w hw)

lemma DU {β : Type*} {W : (ι → ℝ) → V} {T : β → Set (ι → ℂ)} (hTo : ∀ i, IsOpen (T i))
    (hTc : ∀ i, Convex ℝ (T i)) (h0 : ∀ i, (0 : ι → ℂ) ∈ T i) (h : ∀ i, Ext W (T i)) :
    Ext W (⋃ i, T i) := by
  classical
  choose g hg hgW using h
  have huniq : ∀ i j, ∀ w ∈ T i ∩ T j, g i w = g j w := fun i j =>
    UR (W := W) (a0 := 0) ((hTo i).inter (hTo j)) ((hTc i).inter (hTc j)).isPreconnected
      ((hg i).mono inter_subset_left) ((hg j).mono inter_subset_right)
      (fun a ha => hgW i a ha.1) (fun a ha => hgW j a ha.2)
      (by rw [map_zero]; exact ⟨h0 i, h0 j⟩)
  let G : (ι → ℂ) → V := fun w => if hw : ∃ i, w ∈ T i then g hw.choose w else 0
  have hG : ∀ i, ∀ w ∈ T i, G w = g i w := fun i w hw => by
    have hw' : ∃ i, w ∈ T i := ⟨i, hw⟩
    simp only [G, dif_pos hw']
    exact huniq _ _ w ⟨hw'.choose_spec, hw⟩
  refine ⟨G, fun w hw => ?_, fun a ha => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    refine (hg i w hi).congr ?_
    filter_upwards [(hTo i).mem_nhds hi] with z hz
    exact (hG i z hz).symm
  · obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    rw [hG i _ hi, hgW i a hi]

/-- gluing over the closure of a convex set -/
lemma GLUE {W : (ι → ℝ) → V} {T : Set (ι → ℂ)} (hTo : IsOpen T) (hTc : Convex ℝ T)
    {g : (ι → ℂ) → V} (hg : AnalyticOnNhd ℂ g T)
    (loc : ∀ w ∈ closure T, ∃ ρ, 0 < ρ ∧ ∃ h : (ι → ℂ) → V, AnalyticOnNhd ℂ h (Metric.ball w ρ) ∧
      (∀ z ∈ Metric.ball w ρ, z ∈ T → h z = g z) ∧ ∀ a, cx a ∈ Metric.ball w ρ → h (cx a) = W a) :
    ∃ U, IsOpen U ∧ closure T ⊆ U ∧ Ext W U := by
  classical
  choose! ρ hρ h hh hhg hhW using loc
  let B : closure T → Set (ι → ℂ) := fun w => Metric.ball w.1 (ρ w.1 / 3)
  have key : ∀ i j : closure T, ρ j.1 ≤ ρ i.1 → ∀ z, z ∈ B i → z ∈ B j → h i.1 z = h j.1 z := by
    intro i j hij z hzi hzj
    have hρi := hρ i.1 i.2
    have hρj := hρ j.1 j.2
    have hsub : B j ⊆ Metric.ball i.1 (ρ i.1) := by
      intro u hu
      have h1 : dist z i.1 < ρ i.1 / 3 := hzi
      have h2 : dist z j.1 < ρ j.1 / 3 := hzj
      have h3 : dist u j.1 < ρ j.1 / 3 := hu
      rw [Metric.mem_ball]
      calc dist u i.1 ≤ dist u j.1 + dist j.1 z + dist z i.1 := dist_triangle4 _ _ _ _
        _ < ρ i.1 := by rw [dist_comm j.1 z]; linarith
    have hsubj : B j ⊆ Metric.ball j.1 (ρ j.1) := Metric.ball_subset_ball (by linarith)
    obtain ⟨u, huT, huB⟩ : ∃ u ∈ T, u ∈ B j := by
      obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp j.2 (ρ j.1 / 3) (by linarith)
      exact ⟨u, hu, by change dist u j.1 < _; rwa [dist_comm]⟩
    have h1 : AnalyticOnNhd ℂ (h i.1 - h j.1) (B j) :=
      ((hh i.1 i.2).mono hsub).sub ((hh j.1 j.2).mono hsubj)
    have h2 : (h i.1 - h j.1) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hTo.mem_nhds huT, Metric.isOpen_ball.mem_nhds huB] with y hyT hyB
      rw [Pi.sub_apply, hhg i.1 i.2 y (hsub hyB) hyT, hhg j.1 j.2 y (hsubj hyB) hyT, sub_self]; rfl
    have h3 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      huB h2 hzj
    exact sub_eq_zero.mp h3
  have key2 : ∀ i j : closure T, ∀ z, z ∈ B i → z ∈ B j → h i.1 z = h j.1 z := fun i j z hi hj => by
    rcases le_total (ρ j.1) (ρ i.1) with hl | hl
    · exact key i j hl z hi hj
    · exact (key j i hl z hj hi).symm
  let G : (ι → ℂ) → V := fun w => if hw : ∃ i, w ∈ B i then h hw.choose.1 w else 0
  have hG : ∀ i, ∀ w ∈ B i, G w = h i.1 w := fun i w hw => by
    have hw' : ∃ i, w ∈ B i := ⟨i, hw⟩
    simp only [G, dif_pos hw']
    exact key2 _ _ w hw'.choose_spec hw
  have hBs : ∀ i, B i ⊆ Metric.ball i.1 (ρ i.1) := fun i => Metric.ball_subset_ball (by
    linarith [hρ i.1 i.2])
  refine ⟨⋃ i, B i, isOpen_iUnion fun i => Metric.isOpen_ball, fun w hw => ?_, G, fun w hw => ?_,
    fun a ha => ?_⟩
  · exact mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (by linarith [hρ w hw])⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    refine (hh i.1 i.2 w (hBs i hi)).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hi] with z hz
    exact (hG i z hz).symm
  · obtain ⟨i, hi⟩ := mem_iUnion.mp ha
    rw [hG i _ hi, hhW i.1 i.2 a (hBs i hi)]

end Unique
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section Sweep
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']

noncomputable def ssq (a : ι → ℝ) : ℝ := ∑ j, a j ^ 2

omit [DecidableEq ι] in
lemma ssq_nonneg (a : ι → ℝ) : 0 ≤ ssq a := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
lemma ssq_smul (c : ℝ) (a : ι → ℝ) : ssq (c • a) = c ^ 2 * ssq a := by
  unfold ssq; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]

omit [DecidableEq ι] in
lemma ssq_add (a x : ι → ℝ) (r : ℝ) :
    ssq (a + r • x) = ssq a + 2 * r * ∑ j, a j * x j + r ^ 2 * ssq x := by
  unfold ssq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

omit [DecidableEq ι] in
lemma ssq_convex (a b : ι → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    ssq (s • a + t • b) ≤ s * ssq a + t * ssq b := by
  unfold ssq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : s * a j ^ 2 + t * b j ^ 2 - (s * a j + t * b j) ^ 2 = s * t * (a j - b j) ^ 2 := by
    have : t = 1 - s := by linarith
    subst this; ring
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a j - b j))]

omit [DecidableEq ι] in
lemma ssq_le_card (x : ι → ℝ) (hx : ‖x‖ < 1) : ssq x ≤ Fintype.card ι := by
  unfold ssq
  calc ∑ j, x j ^ 2 ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        have := (norm_le_pi_norm x j).trans hx.le
        rw [Real.norm_eq_abs] at this
        exact (sq_le_one_iff_abs_le_one _).mpr this
    _ = _ := by simp

omit [DecidableEq ι] in
lemma continuous_ssq : Continuous (ssq : (ι → ℝ) → ℝ) := by unfold ssq; fun_prop

/-- gauge of the sweeping family -/
noncomputable def Ng (ε : ℝ) (w : ι → ℂ) : ℝ := ‖imP w‖ + ε * ssq (reP w)

/-- the sweeping family -/
def Ts (ε t : ℝ) : Set (ι → ℂ) := {w | Ng ε w < t}

omit [DecidableEq ι] in
lemma continuous_Ng (ε : ℝ) : Continuous (Ng ε : (ι → ℂ) → ℝ) := by
  unfold Ng
  exact (continuous_norm.comp imP.continuous).add
    (continuous_const.mul (continuous_ssq.comp reP.continuous))

omit [DecidableEq ι] in
lemma Ts_open (ε t : ℝ) : IsOpen (Ts ε t : Set (ι → ℂ)) := isOpen_lt (continuous_Ng ε) continuous_const

omit [DecidableEq ι] in
lemma Ts_convex {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : Convex ℝ (Ts ε t : Set (ι → ℂ)) := by
  intro a ha b hb s u hs hu hsu
  change Ng ε _ < t
  have ha' : Ng ε a < t := ha
  have hb' : Ng ε b < t := hb
  have h1 : Ng ε (s • a + u • b) ≤ s * Ng ε a + u * Ng ε b := by
    unfold Ng
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    have h2 : ‖s • imP a + u • imP b‖ ≤ s * ‖imP a‖ + u * ‖imP b‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg hu]
    have h3 := mul_le_mul_of_nonneg_left (ssq_convex (reP a) (reP b) hs hu hsu) hε
    nlinarith
  refine h1.trans_lt ?_
  rcases hs.eq_or_lt with h | h
  · subst h; have : u = 1 := by linarith
    subst this; linarith
  · have h3 := mul_lt_mul_of_pos_left ha' h
    have h4 := mul_le_mul_of_nonneg_left hb'.le hu
    have h5 : s * t + u * t = t := by rw [← add_mul, hsu, one_mul]
    linarith

omit [DecidableEq ι] in
lemma Ng_cx (ε : ℝ) (a : ι → ℝ) : Ng ε (cx a) = ε * ssq a := by
  unfold Ng; rw [imP_cx, reP_cx, norm_zero, zero_add]

omit [DecidableEq ι] in
lemma zero_mem_Ts (ε : ℝ) {t : ℝ} (ht : 0 < t) : (0 : ι → ℂ) ∈ Ts ε t := by
  change Ng ε 0 < t
  unfold Ng; simpa [ssq] using ht

omit [DecidableEq ι] in
lemma closure_Ts (ε t : ℝ) : closure (Ts ε t : Set (ι → ℂ)) ⊆ {w | Ng ε w ≤ t} :=
  closure_minimal (fun w (h : Ng ε w < t) => show Ng ε w ≤ t from h.le) (isClosed_le (continuous_Ng ε) continuous_const)

omit [DecidableEq ι] in
lemma im_le_of_Ng {ε t : ℝ} (hε : 0 ≤ ε) {w : ι → ℂ} (h : Ng ε w ≤ t) : ‖imP w‖ ≤ t := by
  unfold Ng at h; nlinarith [ssq_nonneg (reP w)]

lemma cx_single (l : ι) : cx (Pi.single l (1 : ℝ)) = Pi.single l (1 : ℂ) := by
  ext i; rw [cx_apply]
  by_cases h : i = l
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma anAp2 {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : P → E →L[ℂ] F} {u : P → E} {p : P} (hf : AnalyticAt ℂ f p) (hu : AnalyticAt ℂ u p) :
    AnalyticAt ℂ (fun q => f q (u q)) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear (f p, u p)).comp₂ hf hu

/-- derivative of the restriction to the real points of an affine image -/
lemma fderiv_affine {g : (ι → ℂ) → V} {w1 : ι → ℂ} {A : (ι → ℂ) →L[ℂ] (ι → ℂ)} {x : ι → ℝ}
    (hg : AnalyticAt ℂ g (w1 + A (cx x))) (u : ι → ℝ) :
    fderiv ℝ (fun x => g (w1 + A (cx x))) x u = fderiv ℂ g (w1 + A (cx x)) (A (cx u)) := by
  have h1 : HasFDerivAt g ((fderiv ℂ g (w1 + A (cx x))).restrictScalars ℝ) (w1 + A (cx x)) :=
    hg.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun x : ι → ℝ => w1 + A (cx x)) ((A.restrictScalars ℝ).comp cx) x :=
    (((A.restrictScalars ℝ).comp cx).hasFDerivAt).const_add w1
  have h3 : HasFDerivAt (fun x : ι → ℝ => g (w1 + A (cx x))) _ x := h1.comp x h2
  rw [h3.fderiv]; rfl

variable [CompleteSpace V] [CompleteSpace V'] [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']

omit [CompleteSpace V'] [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] in
/-- the equation persists for the extension -/
lemma EQX {b : ι → (ι → ℂ) → V →L[ℂ] V'} {b0 : (ι → ℂ) → V →L[ℂ] V'} {T : Set (ι → ℂ)}
    (hTo : IsOpen T) (hTc : Convex ℝ T) (h0 : (0 : ι → ℂ) ∈ T)
    (hb : ∀ l, ∀ w ∈ T, AnalyticAt ℂ (b l) w) (hb0 : ∀ w ∈ T, AnalyticAt ℂ b0 w)
    {W : (ι → ℝ) → V}
    (heq : ∀ a, ∑ l, b l (cx a) (fderiv ℝ W a (Pi.single l 1)) + b0 (cx a) (W a) = 0)
    {g : (ι → ℂ) → V} (hg : AnalyticOnNhd ℂ g T) (hgW : ∀ a, cx a ∈ T → g (cx a) = W a) :
    ∀ w ∈ T, ∑ l, b l w (fderiv ℂ g w (Pi.single l 1)) + b0 w (g w) = 0 := by
  refine UR (W := fun _ => (0 : V')) (a0 := 0) hTo hTc.isPreconnected
    (f := fun w => ∑ l, b l w (fderiv ℂ g w (Pi.single l 1)) + b0 w (g w)) (g := fun _ => 0)
    (fun w hw => ?_) (fun w _ => analyticAt_const) (fun a ha => ?_) (fun a _ => rfl)
    (by rw [map_zero]; exact h0)
  · refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun l _ => anAp2 (hb l w hw)
      (anApp (hg w hw).fderiv _)) (anAp2 (hb0 w hw) (hg w hw))
  · have h1 : W =ᶠ[𝓝 a] fun x => g (0 + (ContinuousLinearMap.id ℂ (ι → ℂ)) (cx x)) := by
      filter_upwards [cx.continuous.continuousAt.eventually_mem (hTo.mem_nhds ha)] with x hx
      rw [zero_add, ContinuousLinearMap.id_apply, hgW x hx]
    have h2 : ∀ l, fderiv ℝ W a (Pi.single l 1) = fderiv ℂ g (cx a) (Pi.single l 1) := fun l => by
      rw [h1.fderiv_eq, fderiv_affine (by
        rw [zero_add, ContinuousLinearMap.id_apply]; exact hg _ ha), zero_add,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, cx_single]
    have h3 := heq a
    simp only [h2] at h3
    rw [← hgW a ha] at h3
    exact h3

omit [Fintype ι] [DecidableEq ι] in
lemma convex_affine_preimage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) (c : F) {S : Set F} (hS : Convex ℝ S) :
    Convex ℝ {w | L w + c ∈ S} := by
  intro a ha b hb s t hs ht hst
  have h1 : L (s • a + t • b) + c = s • (L a + c) + t • (L b + c) := by
    have h2 : c = s • c + t • c := by rw [← add_smul, hst, one_smul]
    have h3 : ∀ (s : ℝ) a, L (s • a) = s • L a := fun s a => (L.restrictScalars ℝ).map_smul s a
    rw [map_add, h3, h3, smul_add, smul_add]
    conv_lhs => rw [h2]
    abel
  change L (s • a + t • b) + c ∈ S
  rw [h1]; exact hS ha hb hs ht hst

/-- local data at a real boundary point -/
lemma LOC1 [Nonempty ι] {b : ι → (ι → ℂ) → V →L[ℂ] V'} {b0 : (ι → ℂ) → V →L[ℂ] V'} {ε t : ℝ}
    (hε : 0 ≤ ε) {W : (ι → ℝ) → V} (hW : ContDiff ℝ ∞ W)
    (heq : ∀ a, ∑ l, b l (cx a) (fderiv ℝ W a (Pi.single l 1)) + b0 (cx a) (W a) = 0)
    {g : (ι → ℂ) → V} (hg : AnalyticOnNhd ℂ g (Ts ε t))
    (hgW : ∀ a, cx a ∈ Ts ε t → g (cx a) = W a) (a0 : ι → ℝ)
    (hb : ∀ l, AnalyticAt ℂ (b l) (cx a0)) (hb0 : AnalyticAt ℂ b0 (cx a0))
    (hσ : ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective (∑ l, (ξ l : ℂ) • b l (cx a0) : V →L[ℂ] V')) :
    ∃ ρ, 0 < ρ ∧ ∃ h : (ι → ℂ) → V, AnalyticOnNhd ℂ h (Metric.ball (cx a0) ρ) ∧
      (∀ z ∈ Metric.ball (cx a0) ρ, z ∈ Ts ε t → h z = g z) ∧
      ∀ a, cx a ∈ Metric.ball (cx a0) ρ → h (cx a) = W a := by
  obtain ⟨κ, hκ, r0, hr0, H⟩ := LT b b0 (cx a0) hb hb0 (ContinuousLinearMap.id ℂ _) hσ
  let r := r0 / 2
  have hr : 0 < r := by positivity
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨g', hg', hgv⟩ := H r hr (by simp only [r]; linarith) 0 (by simp) (fun x => W (a0 + r • x))
    ((hW.comp (contDiff_const.add (contDiff_const_smul r))).contDiffOn) (fun x _ => by
      have h1 : ∀ l, fderiv ℝ (fun x => W (a0 + r • x)) x (Pi.single l 1) =
          (r : ℂ) • fderiv ℝ W (a0 + r • x) (Pi.single l 1) := fun l => by
        have h2 : HasFDerivAt (fun x : ι → ℝ => a0 + r • x) (r • ContinuousLinearMap.id ℝ _) x :=
          ((hasFDerivAt_id x).const_smul r).const_add a0
        have h3 : HasFDerivAt (fun x => W (a0 + r • x)) _ x :=
          ((hW.differentiable (by simp) (a0 + r • x)).hasFDerivAt).comp x h2
        rw [h3.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul,
          ContinuousLinearMap.id_apply]
        exact (Complex.coe_smul _ _).symm
      have h4 : cx a0 + (r : ℂ) • ((0 : ι → ℂ) + (ContinuousLinearMap.id ℂ (ι → ℂ)) (cx x)) =
          cx (a0 + r • x) := by
        ext i; simp [cx_apply]
      rw [h4]
      simp only [h1, map_smul]
      rw [← Finset.smul_sum, ← smul_add, heq, smul_zero])
  have hζ : ∀ z ∈ Metric.ball (cx a0) (r * κ), (r : ℂ)⁻¹ • (z - cx a0) ∈ Metric.ball (0 : ι → ℂ) κ := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
      inv_mul_lt_iff₀ hr]
    exact hz
  have han : AnalyticOnNhd ℂ (fun z => g' ((r : ℂ)⁻¹ • (z - cx a0))) (Metric.ball (cx a0) (r * κ)) :=
    fun z hz => AnalyticAt.comp (g := g') (hg' _ (hζ z hz))
      (analyticAt_const.fun_smul (analyticAt_id.fun_sub analyticAt_const))
  have hre : ∀ a, cx a ∈ Metric.ball (cx a0) (r * κ) → g' ((r : ℂ)⁻¹ • (cx a - cx a0)) = W a := by
    intro a ha
    have h1 : (r : ℂ)⁻¹ • (cx a - cx a0) = cx (r⁻¹ • (a - a0)) := by
      ext i; simp [cx_apply]
    have h2 := hζ _ ha
    rw [h1, mem_ball_zero_iff, norm_cx] at h2
    rw [h1, hgv _ h2, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  refine ⟨r * κ, by positivity, fun z => g' ((r : ℂ)⁻¹ • (z - cx a0)), han, fun z hz hzT => ?_, hre⟩
  refine UR (W := W) (a0 := reP z) (Metric.isOpen_ball.inter (Ts_open ε t))
    ((convex_ball (cx a0) (r * κ)).inter (Ts_convex hε t)).isPreconnected
    (han.mono inter_subset_left) (hg.mono inter_subset_right) (fun a ha => hre a ha.1)
    (fun a ha => hgW a ha.2) ⟨?_, ?_⟩ z ⟨hz, hzT⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rw [← map_sub, norm_cx]
    have := norm_reP_le (z - cx a0)
    rw [map_sub, reP_cx] at this
    exact this.trans_lt hz
  · change Ng ε _ < t
    rw [Ng_cx]
    have h1 : Ng ε z < t := hzT
    unfold Ng at h1
    linarith [norm_nonneg (imP z)]

end Sweep
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section Sweep2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def kL (ε : ℝ) (a0 : ι → ℝ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ j, (2 * Complex.I * ε * a0 j) • ContinuousLinearMap.proj j

omit [DecidableEq ι] in
lemma kL_apply (ε : ℝ) (a0 : ι → ℝ) (z : ι → ℂ) :
    kL ε a0 z = ∑ j, 2 * Complex.I * ε * a0 j * z j := by
  unfold kL; rw [_root_.sum_apply]; rfl

omit [DecidableEq ι] in
lemma kL_cx (ε : ℝ) (a0 x : ι → ℝ) :
    kL ε a0 (cx x) = Complex.I * ((2 * ε * ∑ j, a0 j * x j : ℝ) : ℂ) := by
  rw [kL_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [cx_apply]; ring

lemma kL_single (ε : ℝ) (a0 : ι → ℝ) (j : ι) : kL ε a0 (Pi.single j 1) = 2 * Complex.I * ε * a0 j := by
  rw [kL_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq ι] in
lemma kL_ne (ε : ℝ) (a0 x : ι → ℝ) : 1 - kL ε a0 (cx x) ≠ 0 := by
  rw [kL_cx]
  intro h
  have := congrArg Complex.re h
  simp at this

noncomputable def JJ (ε : ℝ) (a0 β : ι → ℝ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.id ℂ _ - (kL ε a0).smulRight (cx β)
noncomputable def JI (ε : ℝ) (a0 β : ι → ℝ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.id ℂ _ + (kL ε a0).smulRight ((1 - kL ε a0 (cx β))⁻¹ • cx β)

omit [DecidableEq ι] in
lemma JJ_apply (ε : ℝ) (a0 β : ι → ℝ) (z : ι → ℂ) : JJ ε a0 β z = z - kL ε a0 z • cx β := rfl
omit [DecidableEq ι] in
lemma JI_apply (ε : ℝ) (a0 β : ι → ℝ) (z : ι → ℂ) :
    JI ε a0 β z = z + kL ε a0 z • ((1 - kL ε a0 (cx β))⁻¹ • cx β) := rfl

omit [DecidableEq ι] in
lemma JJ_JI (ε : ℝ) (a0 β : ι → ℝ) (z : ι → ℂ) : JJ ε a0 β (JI ε a0 β z) = z := by
  have hD := kL_ne ε a0 β
  rw [JJ_apply, JI_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_smul]
  rw [add_sub_assoc, ← sub_smul]
  have : kL ε a0 z * (1 - kL ε a0 (cx β))⁻¹ -
      (kL ε a0 z + kL ε a0 z * ((1 - kL ε a0 (cx β))⁻¹ * kL ε a0 (cx β))) = 0 := by
    field_simp; ring
  rw [this, zero_smul, add_zero]

omit [DecidableEq ι] in
lemma JI_JJ (ε : ℝ) (a0 β : ι → ℝ) (z : ι → ℂ) : JI ε a0 β (JJ ε a0 β z) = z := by
  have hD := kL_ne ε a0 β
  rw [JI_apply, JJ_apply, map_sub, map_smul, smul_eq_mul, smul_smul]
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
  have : (kL ε a0 z - kL ε a0 z * kL ε a0 (cx β)) * (1 - kL ε a0 (cx β))⁻¹ - kL ε a0 z = 0 := by
    field_simp; ring
  rw [this, zero_smul, add_zero]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']

lemma SYM {b : ι → V →L[ℂ] V'} {ε : ℝ} {a0 β : ι → ℝ}
    (h : ∀ ξ' : ι → ℂ, ξ' ≠ 0 →
      (∀ l, (ξ' l - 2 * Complex.I * ε * (∑ j, (β j : ℂ) * ξ' j) * a0 l).im = 0) →
      Function.Injective (∑ l, ξ' l • b l : V →L[ℂ] V')) :
    ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective
      (∑ l, (ξ l : ℂ) • ∑ j, JI ε a0 β (Pi.single j 1) l • b j : V →L[ℂ] V') := by
  intro ξ hξ
  have hD := kL_ne ε a0 β
  set D : ℂ := 1 - kL ε a0 (cx β) with hDd
  let q : ℂ := ∑ l, (ξ l : ℂ) * β l
  let ξ' : ι → ℂ := fun j => ∑ l, (ξ l : ℂ) * JI ε a0 β (Pi.single j 1) l
  have h1 : ∀ j, ξ' j = ξ j + 2 * Complex.I * ε * a0 j * D⁻¹ * q := by
    intro j
    change ∑ l, (ξ l : ℂ) * JI ε a0 β (Pi.single j 1) l = _
    simp only [JI_apply, kL_single, Pi.add_apply, Pi.smul_apply, cx_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : ∑ j, (β j : ℂ) * ξ' j = D⁻¹ * q := by
    simp only [h1, mul_add, Finset.sum_add_distrib]
    have h3 : ∑ j, (β j : ℂ) * (2 * Complex.I * ε * a0 j * D⁻¹ * q) = (1 - D) * D⁻¹ * q := by
      rw [hDd, sub_sub_cancel, kL_apply, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [cx_apply]; ring
    have h4 : ∑ j, (β j : ℂ) * (ξ j : ℂ) = q := Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h3, h4]
    field_simp; ring
  have h5 : ∀ l, ξ' l - 2 * Complex.I * ε * (∑ j, (β j : ℂ) * ξ' j) * a0 l = ξ l := fun l => by
    rw [h2, h1]; ring
  have h6 : ξ' ≠ 0 := by
    intro h0
    apply hξ
    funext l
    have := h5 l
    rw [h0] at this
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, sub_zero] at this
    exact_mod_cast this.symm
  have h7 := h ξ' h6 (fun l => by rw [h5]; exact Complex.ofReal_im _)
  have h8 : (∑ l, (ξ l : ℂ) • ∑ j, JI ε a0 β (Pi.single j 1) l • b j : V →L[ℂ] V') =
      ∑ l, ξ' l • b l := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
  rw [h8]; exact h7

/-- the shift -/
noncomputable def ee (ε r : ℝ) (β : ι → ℝ) : ι → ℂ :=
  -(Complex.I * ((2 * Fintype.card ι * ε * r : ℝ) : ℂ)) • cx β

omit [DecidableEq ι] in
lemma norm_ee {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) {β : ι → ℝ} (hβ : ‖β‖ = 1) :
    ‖ee ε r β‖ = 2 * Fintype.card ι * ε * r := by
  unfold ee
  rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_cx, hβ, mul_one,
    Real.norm_of_nonneg (by positivity)]

omit [DecidableEq ι] in
lemma WP [Nonempty ι] {ε t r φ : ℝ} (hε : 0 < ε) (hr : 0 < r) {w0 : ι → ℂ} {β : ι → ℝ} (hβ : ‖β‖ = 1)
    (hw : Ng ε w0 = t) (hφ : imP w0 = φ • β) (hφ0 : 0 ≤ φ)
    (hr2 : r * (2 * ε * ∑ j, |reP w0 j|) + 2 * Fintype.card ι * ε * r ^ 2 ≤ φ) {x : ι → ℝ}
    (hx : ‖x‖ < 1) :
    w0 + (r : ℂ) • (ee ε r β + JJ ε (reP w0) β (cx x)) ∈ Ts ε t := by
  set a0 := reP w0 with ha0
  let A : ℝ := φ - r * (2 * ε * ∑ j, a0 j * x j) - 2 * Fintype.card ι * ε * r ^ 2
  have hre : reP (w0 + (r : ℂ) • (ee ε r β + JJ ε a0 β (cx x))) = a0 + r • x := by
    ext i
    rw [JJ_apply, kL_cx, ha0]
    unfold ee
    simp [reP_apply, cx_apply]
  have him : imP (w0 + (r : ℂ) • (ee ε r β + JJ ε a0 β (cx x))) = A • β := by
    ext i
    have h1 : (w0 i).im = φ * β i := by
      have := congrFun hφ i; rwa [imP_apply] at this
    rw [JJ_apply, kL_cx]
    unfold ee
    simp only [imP_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, cx_apply, smul_eq_mul,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, h1, A]
    ring
  have hsum : ∑ j, a0 j * x j ≤ ∑ j, |a0 j| := Finset.sum_le_sum fun j _ => by
    have h1 := (norm_le_pi_norm x j).trans hx.le
    rw [Real.norm_eq_abs] at h1
    calc a0 j * x j ≤ |a0 j * x j| := le_abs_self _
      _ = |a0 j| * |x j| := abs_mul _ _
      _ ≤ |a0 j| := mul_le_of_le_one_right (abs_nonneg _) h1
  have hA : 0 ≤ A := by
    have : r * (2 * ε * ∑ j, a0 j * x j) ≤ r * (2 * ε * ∑ j, |a0 j|) := by gcongr
    simp only [A]; linarith
  have hφn : ‖imP w0‖ = φ := by rw [hφ, norm_smul, hβ, mul_one, Real.norm_of_nonneg hφ0]
  change Ng ε _ < t
  unfold Ng at hw ⊢
  rw [hre, him, norm_smul, hβ, mul_one, Real.norm_of_nonneg hA, ssq_add]
  rw [hφn] at hw
  have h2 := ssq_le_card x hx
  have h3 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h4 : ε * r ^ 2 * ssq x ≤ ε * r ^ 2 * Fintype.card ι := by gcongr
  have h5 : 0 < ε * r ^ 2 * Fintype.card ι := by positivity
  simp only [A]
  nlinarith

variable [CompleteSpace V] [CompleteSpace V'] [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']

/-- local data at a non-real boundary point -/
lemma LOC2 [Nonempty ι] {b : ι → (ι → ℂ) → V →L[ℂ] V'} {b0 : (ι → ℂ) → V →L[ℂ] V'} {ε t : ℝ}
    (hε : 0 < ε) {W : (ι → ℝ) → V}
    {g : (ι → ℂ) → V} (hg : AnalyticOnNhd ℂ g (Ts ε t))
    (heq : ∀ w ∈ Ts ε t, ∑ l, b l w (fderiv ℂ g w (Pi.single l 1)) + b0 w (g w) = 0)
    (hgW : ∀ a, cx a ∈ Ts ε t → g (cx a) = W a) {w0 : ι → ℂ} (hw0 : Ng ε w0 = t)
    (him : imP w0 ≠ 0)
    (hb : ∀ l, AnalyticAt ℂ (b l) w0) (hb0 : AnalyticAt ℂ b0 w0)
    (hEll : ∀ β : ι → ℝ, ‖β‖ ≤ 1 → ∀ ξ' : ι → ℂ, ξ' ≠ 0 →
      (∀ l, (ξ' l - 2 * Complex.I * ε * (∑ j, (β j : ℂ) * ξ' j) * (reP w0 l : ℝ)).im = 0) →
      Function.Injective (∑ l, ξ' l • b l w0 : V →L[ℂ] V')) :
    ∃ ρ, 0 < ρ ∧ ∃ h : (ι → ℂ) → V, AnalyticOnNhd ℂ h (Metric.ball w0 ρ) ∧
      (∀ z ∈ Metric.ball w0 ρ, z ∈ Ts ε t → h z = g z) ∧
      ∀ a, cx a ∈ Metric.ball w0 ρ → h (cx a) = W a := by
  set a0 := reP w0 with ha0
  let φ := ‖imP w0‖
  have hφ : 0 < φ := norm_pos_iff.mpr him
  let β : ι → ℝ := φ⁻¹ • imP w0
  have hβ : ‖β‖ = 1 := by
    simp only [β, norm_smul, norm_inv, φ, norm_norm]; exact inv_mul_cancel₀ hφ.ne'
  have hφβ : imP w0 = φ • β := by
    simp only [β, smul_smul, mul_inv_cancel₀ hφ.ne', one_smul]
  let J := JJ ε a0 β
  let Ji := JI ε a0 β
  have hJ1 : ∀ z, J (Ji z) = z := JJ_JI ε a0 β
  have hJ2 : ∀ z, Ji (J z) = z := JI_JJ ε a0 β
  let bh : ι → (ι → ℂ) → V →L[ℂ] V' := fun l w => ∑ j, Ji (Pi.single j 1) l • b j w
  obtain ⟨κ, hκ, r0, hr0, H⟩ := LT bh b0 w0
    (fun l => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.fun_smul (hb j)) hb0 J
    (SYM (hEll β hβ.le))
  obtain ⟨r, hr, hrr0, hr1, hrκ, hrφ⟩ : ∃ r : ℝ, 0 < r ∧ r < r0 ∧ 2 * Fintype.card ι * ε * r < 1 ∧
      ‖Ji‖ * (2 * Fintype.card ι * ε * r) < κ ∧
      r * (2 * ε * ∑ j, |a0 j|) + 2 * Fintype.card ι * ε * r ^ 2 < φ := by
    have h1 : ∀ᶠ r : ℝ in 𝓝 0, r < r0 := eventually_lt_nhds hr0
    have h2 : ∀ᶠ r : ℝ in 𝓝 0, 2 * Fintype.card ι * ε * r < 1 := by
      have hc : Continuous fun r : ℝ => 2 * Fintype.card ι * ε * r := by fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, ‖Ji‖ * (2 * Fintype.card ι * ε * r) < κ := by
      have hc : Continuous fun r : ℝ => ‖Ji‖ * (2 * Fintype.card ι * ε * r) := by fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hκ)
    have h4 : ∀ᶠ r : ℝ in 𝓝 0, r * (2 * ε * ∑ j, |a0 j|) + 2 * Fintype.card ι * ε * r ^ 2 < φ := by
      have hc : Continuous fun r : ℝ => r * (2 * ε * ∑ j, |a0 j|) + 2 * Fintype.card ι * ε * r ^ 2 := by
        fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hφ)
    have h5 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r, h, h'⟩ := (h5.and (((h1.and h2).and (h3.and h4)).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨r, h, h'.1.1, h'.1.2, h'.2.1, h'.2.2⟩
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let e := ee ε r β
  have hen : ‖e‖ = 2 * Fintype.card ι * ε * r := norm_ee hε.le hr.le hβ
  let w : (ι → ℝ) → (ι → ℂ) := fun x => w0 + (r : ℂ) • (e + J (cx x))
  have hwT : ∀ x, ‖x‖ < 1 → w x ∈ Ts ε t := fun x hx =>
    WP hε hr hβ hw0 hφβ hφ.le hrφ.le hx
  let w1 := w0 + (r : ℂ) • e
  let A : (ι → ℂ) →L[ℂ] (ι → ℂ) := (r : ℂ) • J
  have hwA : ∀ x, w x = w1 + A (cx x) := fun x => by
    simp only [w, w1, A, smul_add, _root_.smul_apply]; abel
  have hwfun : w = fun x => w1 + A (cx x) := funext hwA
  obtain ⟨g', hg', hgv⟩ := H r hr hrr0 e (by rw [hen]; exact hr1.le) (fun x => g (w x))
    (by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      have h1 : ContDiffAt ℝ ∞ g (w x) :=
        ((hg _ (hwT x hx)).contDiffAt (n := ∞)).restrict_scalars ℝ
      have h2 : ContDiff ℝ ∞ w := by
        rw [hwfun]; exact contDiff_const.add ((A.restrictScalars ℝ).comp cx).contDiff
      exact (h1.comp x h2.contDiffAt).contDiffWithinAt)
    (by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      have hT := hwT x hx
      have h1 : ∀ l, fderiv ℝ (fun x => g (w x)) x (Pi.single l 1) =
          (r : ℂ) • fderiv ℂ g (w x) (J (Pi.single l 1)) := fun l => by
        rw [hwfun]
        rw [fderiv_affine (by rw [← hwA]; exact hg _ hT), cx_single]
        simp only [A, _root_.smul_apply, map_smul]
      change ∑ l, bh l (w x) (fderiv ℝ (fun x => g (w x)) x (Pi.single l 1)) +
        (r : ℂ) • b0 (w x) (g (w x)) = 0
      have h2 : ∑ l, bh l (w x) (fderiv ℝ (fun x => g (w x)) x (Pi.single l 1)) =
          (r : ℂ) • ∑ j, b j (w x) (fderiv ℂ g (w x) (Pi.single j 1)) := by
        simp only [h1, map_smul, bh, _root_.sum_apply, _root_.smul_apply]
        rw [← Finset.smul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have h3 : (Pi.single j 1 : ι → ℂ) = ∑ l, Ji (Pi.single j 1) l • J (Pi.single l 1) := by
          rw [← J_expand, hJ1]
        conv_rhs => rw [h3, map_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, map_smul]
      rw [h2, ← smul_add, heq _ hT, smul_zero])
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) := (r : ℂ)⁻¹ • Ji
  let ζ : (ι → ℂ) → (ι → ℂ) := fun z => L z + -(L w1)
  have hLA : ∀ z, L (A z) = z := fun z => by
    simp only [L, A, _root_.smul_apply, map_smul, hJ2, smul_smul, mul_inv_cancel₀ hrC, inv_mul_cancel₀ hrC, one_smul]
  have hLe : L ((r : ℂ) • e) = Ji e := by
    simp only [L, _root_.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hrC, inv_mul_cancel₀ hrC, one_smul]
  have hζw : ∀ x, ζ (w x) = cx x := fun x => by
    change L (w x) + -(L w1) = cx x
    rw [hwA, map_add, hLA]; abel
  have hζ0 : ‖ζ w0‖ < κ := by
    have h1 : ζ w0 = -(Ji e) := by
      change L w0 + -(L (w0 + (r : ℂ) • e)) = _
      rw [map_add, hLe]; abel
    rw [h1, norm_neg]
    exact (Ji.le_opNorm e).trans_lt (by rw [hen]; exact hrκ)
  have hζc : Continuous ζ := L.continuous.add continuous_const
  let O : Set (ι → ℂ) := {z | L z + -(L w1) ∈ Metric.ball (0 : ι → ℂ) κ}
  have hOo : IsOpen O := Metric.isOpen_ball.preimage hζc
  have hOc : Convex ℝ O := convex_affine_preimage L _ (convex_ball _ _)
  have han : AnalyticOnNhd ℂ (fun z => g' (ζ z)) O := fun z hz =>
    AnalyticAt.comp (g := g') (hg' _ hz) ((L.analyticAt z).add analyticAt_const)
  have hw1 : w 0 = w1 := by rw [hwA, map_zero, map_zero, add_zero]
  have hagree : ∀ z ∈ O ∩ Ts ε t, (fun z => g' (ζ z)) z - g z = 0 := by
    refine UL (f := fun z => g' (ζ z) - g z) (hOo.inter (Ts_open ε t))
      (hOc.inter (Ts_convex hε.le t)).isPreconnected
      ((han.mono inter_subset_left).sub (hg.mono inter_subset_right)) (w1 := w1) ⟨?_, ?_⟩ A L
      (fun z => ?_) ?_
    · change ζ w1 ∈ Metric.ball (0 : ι → ℂ) κ
      rw [← hw1, hζw, map_zero]; exact Metric.mem_ball_self hκ
    · rw [← hw1]; exact hwT 0 (by simp)
    · simp only [A, L, _root_.smul_apply, map_smul, hJ1, smul_smul, inv_mul_cancel₀ hrC, one_smul]
    · have h1 : ∀ᶠ x : ι → ℝ in 𝓝 0, ‖x‖ < κ :=
        continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hκ)
      filter_upwards [h1] with x hx
      rw [← hwA, hζw, hgv x hx, sub_self]
  have hO' : O ∩ {z | ε * ssq (reP z) < t} ∈ 𝓝 w0 := by
    refine (hOo.inter (isOpen_lt (continuous_const.mul (continuous_ssq.comp reP.continuous))
      continuous_const)).mem_nhds ⟨?_, ?_⟩
    · change ζ w0 ∈ Metric.ball (0 : ι → ℂ) κ
      rw [mem_ball_zero_iff]; exact hζ0
    · change ε * ssq (reP w0) < t
      rw [← hw0]; unfold Ng
      have : 0 < ‖imP w0‖ := hφ
      linarith
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.mp hO'
  refine ⟨ρ, hρ, fun z => g' (ζ z), han.mono fun z hz => (hρb hz).1, fun z hz hzT =>
    sub_eq_zero.mp (hagree z ⟨(hρb hz).1, hzT⟩), fun a ha => ?_⟩
  have h1 := hρb ha
  have h2 : cx a ∈ Ts ε t := by
    change Ng ε _ < t
    rw [Ng_cx]
    have := h1.2
    change ε * ssq (reP (cx a)) < t at this
    rwa [reP_cx] at this
  rw [← hgW a h2]
  exact sub_eq_zero.mp (hagree _ ⟨h1.1, h2⟩)

end Sweep2
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section Sweep3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']

omit [DecidableEq ι] in
lemma Ext.mono {W : (ι → ℝ) → V} {S T : Set (ι → ℂ)} (h : Ext W T) (hST : S ⊆ T) : Ext W S := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, h1.mono hST, fun a ha => h2 a (hST ha)⟩

omit [DecidableEq ι] in
lemma norm_le_re_im (w : ι → ℂ) : ‖w‖ ≤ ‖reP w‖ + ‖imP w‖ := by
  conv_lhs => rw [← re_im w]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, Complex.norm_I, one_mul, norm_cx, norm_cx]

omit [DecidableEq ι] in
lemma norm_lt_of_ssq {a : ι → ℝ} {c : ℝ} (hc : 0 < c) (h : ssq a < c ^ 2) : ‖a‖ < c := by
  refine (pi_norm_lt_iff hc).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  refine abs_lt_of_sq_lt_sq ?_ hc.le
  exact (Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_lt h

omit [DecidableEq ι] in
lemma Ng_nonneg {ε : ℝ} (hε : 0 ≤ ε) (w : ι → ℂ) : 0 ≤ Ng ε w := by
  unfold Ng; have := ssq_nonneg (reP w); positivity

omit [DecidableEq ι] in
lemma Ng_compact {ε : ℝ} (hε : 0 < ε) (t : ℝ) : IsCompact {w : ι → ℂ | Ng ε w ≤ t} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_Ng ε) continuous_const) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(1 + t / ε) + t, fun w hw => (norm_le_re_im w).trans ?_⟩
  have hw' : Ng ε w ≤ t := hw
  have ht : 0 ≤ t := (Ng_nonneg hε.le w).trans hw'
  have h1 := im_le_of_Ng hε.le hw'
  have h2 : ssq (reP w) ≤ t / ε := by
    rw [le_div_iff₀ hε]; unfold Ng at hw'; linarith [norm_nonneg (imP w)]
  have h3 : ‖reP w‖ < 1 + t / ε := by
    refine norm_lt_of_ssq (by positivity) ?_
    have : 0 ≤ t / ε := by positivity
    nlinarith
  linarith

omit [DecidableEq ι] in
lemma Ng_smul_le {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) (hc1 : c ≤ 1) (w : ι → ℂ) :
    Ng ε (c • w) ≤ c * Ng ε w := by
  unfold Ng
  rw [map_smul, map_smul, ssq_smul, norm_smul, Real.norm_of_nonneg hc]
  have h1 := mul_nonneg hε (ssq_nonneg (reP w))
  have h2 : c ^ 2 ≤ c := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 h1]

omit [DecidableEq ι] in
lemma subset_closure_Ts {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) :
    {w : ι → ℂ | Ng ε w ≤ t} ⊆ closure (Ts ε t) := by
  intro w hw
  have hc : Continuous fun c : ℝ => c • w := by fun_prop
  have h1 : Tendsto (fun c : ℝ => c • w) (𝓝[<] 1) (𝓝 w) :=
    (hc.tendsto' 1 w (one_smul _ _)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  have h2 : ∀ᶠ c : ℝ in 𝓝[<] 1, 0 < c := (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [h2, self_mem_nhdsWithin] with c hc0 hc1
  have hc1' : c < 1 := hc1
  change Ng ε (c • w) < t
  have hw' : Ng ε w ≤ t := hw
  calc Ng ε (c • w) ≤ c * Ng ε w := Ng_smul_le hε hc0.le hc1'.le w
    _ ≤ c * t := by gcongr
    _ < t := by nlinarith

variable [CompleteSpace V] [CompleteSpace V'] [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']

/-- the ellipticity condition in complex position -/
def EllAt (b : ι → (ι → ℂ) → V →L[ℂ] V') (ε δ : ℝ) : Prop :=
  ∀ w0 : ι → ℂ, ‖imP w0‖ ≤ δ → ε * ssq (reP w0) ≤ δ → ∀ β : ι → ℝ, ‖β‖ ≤ 1 → ∀ ξ' : ι → ℂ, ξ' ≠ 0 →
      (∀ l, (ξ' l - 2 * Complex.I * ε * (∑ j, (β j : ℂ) * ξ' j) * (reP w0 l : ℝ)).im = 0) →
      Function.Injective (∑ l, ξ' l • b l w0 : V →L[ℂ] V')

omit [CompleteSpace V] [CompleteSpace V'] [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
  [DecidableEq ι] in
lemma EllAt.real {b : ι → (ι → ℂ) → V →L[ℂ] V'} {ε δ : ℝ} (h : EllAt b ε δ) (hδ : 0 ≤ δ) (a0 : ι → ℝ)
    (ha : ε * ssq a0 ≤ δ) :
    ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective (∑ l, (ξ l : ℂ) • b l (cx a0) : V →L[ℂ] V') := by
  intro ξ hξ
  refine h (cx a0) (by rw [imP_cx, norm_zero]; exact hδ) (by rw [reP_cx]; exact ha) 0 (by simp)
    (fun l => (ξ l : ℂ)) ?_ ?_
  · intro h0; apply hξ; funext l
    have h1 : ((ξ l : ℝ) : ℂ) = 0 := congrFun h0 l
    exact Complex.ofReal_eq_zero.mp h1
  · intro l; simp

theorem SWEEP [Nonempty ι] {b : ι → (ι → ℂ) → V →L[ℂ] V'} {b0 : (ι → ℂ) → V →L[ℂ] V'} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hb : ∀ l w, ‖imP w‖ ≤ δ → AnalyticAt ℂ (b l) w)
    (hb0 : ∀ w, ‖imP w‖ ≤ δ → AnalyticAt ℂ b0 w) {W : (ι → ℝ) → V} (hW : ContDiff ℝ ∞ W)
    (heq : ∀ a, ∑ l, b l (cx a) (fderiv ℝ W a (Pi.single l 1)) + b0 (cx a) (W a) = 0)
    (hEll : EllAt b ε δ) : Ext W (Ts ε δ) := by
  have him0 : ∀ a : ι → ℝ, ‖imP (cx a)‖ ≤ δ := fun a => by rw [imP_cx, norm_zero]; exact hδ.le
  -- start
  have hstart : ∃ a, 0 < a ∧ a ≤ δ ∧ Ext W (Ts ε a) := by
    have hemp : ∀ w : ι → ℂ, w ∉ Ts ε 0 := fun w hw =>
      absurd (show Ng ε w < 0 from hw) (not_lt.mpr (Ng_nonneg hε.le w))
    have hs0 : ε * ssq (0 : ι → ℝ) ≤ δ := by simp [ssq]; exact hδ.le
    obtain ⟨ρ, hρ, h, h1, -, h3⟩ := LOC1 (g := fun _ => (0 : V)) (t := 0) hε.le hW heq
      (fun w hw => absurd hw (hemp w)) (fun a ha => absurd ha (hemp _)) 0
      (fun l => hb l _ (him0 0)) (hb0 _ (him0 0)) (hEll.real hδ.le 0 hs0)
    refine ⟨min δ (min (ρ / 2) (ε * (ρ / 2) ^ 2)), by positivity, min_le_left _ _, h, h1.mono ?_, ?_⟩
    · intro w hw
      have hw' : Ng ε w < _ := hw
      have h4 := hw'.trans_le (min_le_right _ _)
      have h5 := h4.trans_le (min_le_left _ _)
      have h6 := h4.trans_le (min_le_right _ _)
      rw [map_zero, mem_ball_zero_iff]
      have h7 : ssq (reP w) < (ρ / 2) ^ 2 := by
        unfold Ng at h6
        have : ε * ssq (reP w) < ε * (ρ / 2) ^ 2 := by linarith [norm_nonneg (imP w)]
        exact lt_of_mul_lt_mul_left this hε.le
      have h8 := norm_lt_of_ssq (by positivity) h7
      have h9 := im_le_of_Ng hε.le h5.le
      have h10 := norm_le_re_im w
      have h11 : ‖imP w‖ < ρ / 2 := by
        unfold Ng at h5; nlinarith [ssq_nonneg (reP w)]
      linarith
    · intro a ha
      refine h3 a ?_
      have hw' : Ng ε (cx a) < min δ (min (ρ / 2) (ε * (ρ / 2) ^ 2)) := ha
      have h6 := (hw'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
      rw [Ng_cx] at h6
      rw [map_zero, mem_ball_zero_iff, norm_cx]
      exact (norm_lt_of_ssq (by positivity) (lt_of_mul_lt_mul_left h6 hε.le)).trans (by linarith)
  -- step
  have hstep : ∀ t, 0 < t → t < δ → Ext W (Ts ε t) → ∃ t', t < t' ∧ t' ≤ δ ∧ Ext W (Ts ε t') := by
    intro t ht htδ ⟨g, hg, hgW⟩
    have hTδ : ∀ w ∈ (Ts ε t : Set (ι → ℂ)), ‖imP w‖ ≤ δ := fun w hw =>
      (im_le_of_Ng (t := t) hε.le (le_of_lt (show Ng ε w < t from hw))).trans htδ.le
    have heqg := EQX (Ts_open ε t) (Ts_convex hε.le t) (zero_mem_Ts ε ht)
      (fun l w hw => hb l w (hTδ w hw)) (fun w hw => hb0 w (hTδ w hw)) heq hg hgW
    obtain ⟨U, hUo, hUc, hUE⟩ := GLUE (Ts_open ε t) (Ts_convex hε.le t) hg (W := W) (by
      intro w hw
      have hwt : Ng ε w ≤ t := closure_Ts ε t hw
      rcases hwt.lt_or_eq with hlt | heqt
      · obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp (Ts_open ε t) w hlt
        exact ⟨ρ, hρ, g, hg.mono hb, fun _ _ _ => rfl, fun a ha => hgW a (hb ha)⟩
      · have h1 : ‖imP w‖ ≤ δ := (im_le_of_Ng hε.le hwt).trans htδ.le
        have h2 : ε * ssq (reP w) ≤ δ := by
          unfold Ng at hwt; linarith [norm_nonneg (imP w)]
        by_cases him : imP w = 0
        · have h3 : w = cx (reP w) := by
            conv_lhs => rw [← re_im w, him, map_zero, smul_zero, add_zero]
          rw [h3]
          exact LOC1 hε.le hW heq hg hgW (reP w) (fun l => hb l _ (him0 _)) (hb0 _ (him0 _))
            (hEll.real hδ.le _ h2)
        · exact LOC2 hε hg heqg hgW heqt him (fun l => hb l w h1) (hb0 w h1) (hEll w h1 h2))
    by_cases hne : ({w : ι → ℂ | Ng ε w ≤ δ} \ U).Nonempty
    · obtain ⟨w, hw, hmin⟩ := ((Ng_compact hε δ).diff hUo).exists_isMinOn hne (continuous_Ng ε).continuousOn
      have h1 : t < Ng ε w := by
        by_contra hcon
        exact hw.2 (hUc (subset_closure_Ts hε.le ht (not_lt.mp hcon)))
      refine ⟨min δ (Ng ε w), lt_min htδ h1, min_le_left _ _, hUE.mono fun z hz => ?_⟩
      by_contra hzU
      have h2 : Ng ε z < _ := hz
      have h3 := hmin (show z ∈ {w : ι → ℂ | Ng ε w ≤ δ} \ U from
        ⟨(h2.trans_le (min_le_left _ _)).le, hzU⟩)
      exact absurd (h2.trans_le (min_le_right _ _)) (not_lt.mpr h3)
    · refine ⟨δ, htδ, le_rfl, hUE.mono fun z hz => ?_⟩
      by_contra hzU
      exact hne ⟨z, le_of_lt (show Ng ε z < δ from hz), hzU⟩
  -- supremum
  let A : Set ℝ := {t | 0 < t ∧ t ≤ δ ∧ Ext W (Ts ε t)}
  obtain ⟨a, ha0, haδ, haE⟩ := hstart
  have hAne : A.Nonempty := ⟨a, ha0, haδ, haE⟩
  have hAb : BddAbove A := ⟨δ, fun t ht => ht.2.1⟩
  have hτ0 : 0 < sSup A := ha0.trans_le (le_csSup hAb ⟨ha0, haδ, haE⟩)
  have hτδ : sSup A ≤ δ := csSup_le hAne fun t ht => ht.2.1
  have hτE : Ext W (Ts ε (sSup A)) := by
    refine (DU (T := fun t : A => Ts ε t.1) (fun t => Ts_open ε _) (fun t => Ts_convex hε.le _)
      (fun t => zero_mem_Ts ε t.2.1) (fun t => t.2.2.2)).mono fun w hw => ?_
    obtain ⟨t, htA, ht⟩ := exists_lt_of_lt_csSup hAne (show Ng ε w < sSup A from hw)
    exact mem_iUnion.mpr ⟨⟨t, htA⟩, ht⟩
  rcases hτδ.lt_or_eq with h | h
  · obtain ⟨t', h1, h2, h3⟩ := hstep _ hτ0 h hτE
    exact absurd (le_csSup hAb ⟨hτ0.trans h1, h2, h3⟩) (not_le.mpr h1)
  · rw [← h]; exact hτE

theorem TUBE [Nonempty ι] {b : ι → (ι → ℂ) → V →L[ℂ] V'} {b0 : (ι → ℂ) → V →L[ℂ] V'} {ε1 δ : ℝ}
    (hε1 : 0 < ε1) (hδ : 0 < δ) (hb : ∀ l w, ‖imP w‖ ≤ δ → AnalyticAt ℂ (b l) w)
    (hb0 : ∀ w, ‖imP w‖ ≤ δ → AnalyticAt ℂ b0 w) {W : (ι → ℝ) → V} (hW : ContDiff ℝ ∞ W)
    (heq : ∀ a, ∑ l, b l (cx a) (fderiv ℝ W a (Pi.single l 1)) + b0 (cx a) (W a) = 0)
    (hEll : ∀ ε, 0 < ε → ε < ε1 → EllAt b ε δ) : Ext W {w | ‖imP w‖ < δ} := by
  refine (DU (T := fun e : {ε : ℝ // 0 < ε ∧ ε < ε1} => Ts e.1 δ) (fun e => Ts_open _ _)
    (fun e => Ts_convex e.2.1.le _) (fun e => zero_mem_Ts _ hδ)
    (fun e => SWEEP e.2.1 hδ hb hb0 hW heq (hEll e.1 e.2.1 e.2.2))).mono fun w hw => ?_
  have hw' : ‖imP w‖ < δ := hw
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, Ng ε w < δ := by
    have hc : Continuous fun ε : ℝ => Ng ε w := by unfold Ng; fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by unfold Ng; simpa using hw')
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, ε < ε1 := eventually_lt_nhds hε1
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, h4, h5⟩ := (h3.and ((h1.and h2).filter_mono nhdsWithin_le_nhds)).exists
  exact mem_iUnion.mpr ⟨⟨ε, h4, h5.2⟩, h5.1⟩

end Sweep3
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section Geo
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- complex square root -/
noncomputable def qC (s : ι → ℂ) : ℂ := Complex.exp (Complex.log (1 + ∑ j, s j ^ 2) / 2)

noncomputable def Qr (a : ι → ℝ) : ℝ := Real.sqrt (1 + ssq a)

omit [DecidableEq ι] in
lemma Qr_sq (a : ι → ℝ) : Qr a ^ 2 = 1 + ssq a :=
  Real.sq_sqrt (by linarith [ssq_nonneg a])

omit [DecidableEq ι] in
lemma one_le_Qr (a : ι → ℝ) : 1 ≤ Qr a := by
  unfold Qr; rw [Real.one_le_sqrt]; linarith [ssq_nonneg a]

omit [DecidableEq ι] in
lemma norm_lt_Qr (a : ι → ℝ) : ‖a‖ < Qr a :=
  norm_lt_of_ssq' (by linarith [one_le_Qr a]) (by rw [Qr_sq]; linarith)
where
  norm_lt_of_ssq' {a : ι → ℝ} {c : ℝ} (hc : 0 < c) (h : ssq a < c ^ 2) : ‖a‖ < c := by
    refine (pi_norm_lt_iff hc).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    refine abs_lt_of_sq_lt_sq ?_ hc.le
    exact (Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_lt h

omit [DecidableEq ι] in
lemma sum_mul_le (a b : ι → ℝ) {x y : ℝ} (ha : ∀ j, |a j| ≤ x) (hb : ∀ j, |b j| ≤ y) :
    |∑ j, a j * b j| ≤ Fintype.card ι * x * y := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |a j * b j| ≤ ∑ _j : ι, x * y := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul (ha j) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (ha j))
    _ = _ := by simp; ring

omit [DecidableEq ι] in
lemma abs_le_of_norm {a : ι → ℝ} {c : ℝ} (h : ‖a‖ ≤ c) (j : ι) : |a j| ≤ c := by
  have := norm_le_pi_norm a j
  rw [Real.norm_eq_abs] at this; exact this.trans h

omit [DecidableEq ι] in
lemma sum_sq_split (s : ι → ℂ) : (∑ j, s j ^ 2 : ℂ) =
    ((ssq (reP s) - ssq (imP s) : ℝ) : ℂ) + Complex.I * ((2 * ∑ j, reP s j * imP s j : ℝ) : ℂ) := by
  unfold ssq
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [reP_apply, imP_apply]
  conv_lhs => rw [← Complex.re_add_im (s j)]
  ring_nf
  rw [Complex.I_sq]; ring

omit [DecidableEq ι] in
lemma ssq_im_le [Nonempty ι] {b : ι → ℝ} {δ : ℝ} (hδ : 3 * Fintype.card ι * δ ≤ 1)
    (hb : ‖b‖ ≤ δ) : ssq b ≤ Fintype.card ι * δ * δ ∧ Fintype.card ι * δ * δ ≤ 1 / 9 ∧ δ ≤ 1 / 3 := by
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hb
  have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h2 : δ ≤ 1 / 3 := by nlinarith
  refine ⟨?_, by nlinarith, h2⟩
  have h3 := sum_mul_le b b (abs_le_of_norm hb) (abs_le_of_norm hb)
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h3)
  unfold ssq; exact Finset.sum_congr rfl fun j _ => sq _

omit [DecidableEq ι] in
lemma re_pos [Nonempty ι] {s : ι → ℂ} {δ : ℝ} (hδ : 3 * Fintype.card ι * δ ≤ 1) (hs : ‖imP s‖ ≤ δ) :
    0 < (1 + ∑ j, s j ^ 2).re := by
  obtain ⟨h1, h2, -⟩ := ssq_im_le hδ hs
  rw [sum_sq_split]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im]
  linarith [ssq_nonneg (reP s)]

omit [DecidableEq ι] in
lemma qC_sq {s : ι → ℂ} (h : 0 < (1 + ∑ j, s j ^ 2).re) : qC s * qC s = 1 + ∑ j, s j ^ 2 := by
  unfold qC
  rw [← Complex.exp_add, add_halves, Complex.exp_log]
  intro h0; rw [h0] at h; simp at h

omit [DecidableEq ι] in
lemma qC_re (s : ι → ℂ) : 0 ≤ (qC s).re := by
  unfold qC
  rw [Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  have h1 := Complex.neg_pi_lt_arg (1 + ∑ j, s j ^ 2)
  have h2 := Complex.arg_le_pi (1 + ∑ j, s j ^ 2)
  have h3 : (Complex.log (1 + ∑ j, s j ^ 2) / 2).im = Complex.arg (1 + ∑ j, s j ^ 2) / 2 := by
    rw [← Complex.log_im]; simp
  rw [h3]
  constructor <;> linarith

omit [DecidableEq ι] in
lemma qC_sub [Nonempty ι] {s : ι → ℂ} {δ : ℝ} (hδ : 3 * Fintype.card ι * δ ≤ 1) (hs : ‖imP s‖ ≤ δ) :
    ‖qC s - Qr (reP s)‖ ≤ 3 * Fintype.card ι * δ := by
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hs
  obtain ⟨h1, h2, h3⟩ := ssq_im_le hδ hs
  have hQ := one_le_Qr (reP s)
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h4 : (qC s - Qr (reP s)) * (qC s + Qr (reP s)) =
      ((-ssq (imP s) : ℝ) : ℂ) + Complex.I * ((2 * ∑ j, reP s j * imP s j : ℝ) : ℂ) := by
    have h5 : ((Qr (reP s) : ℝ) : ℂ) ^ 2 = 1 + ssq (reP s) := by
      rw [← Complex.ofReal_pow, Qr_sq]; push_cast; ring
    have h6 := qC_sq (re_pos hδ hs)
    rw [sum_sq_split] at h6
    calc _ = qC s * qC s - ((Qr (reP s) : ℝ) : ℂ) ^ 2 := by ring
      _ = _ := by rw [h5, h6]; push_cast; ring
  have h5 : Qr (reP s) ≤ ‖qC s + Qr (reP s)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re]; linarith [qC_re s]
  have h6 : ‖(qC s - Qr (reP s)) * (qC s + Qr (reP s))‖ ≤
      Fintype.card ι * δ * δ + 2 * (Fintype.card ι * Qr (reP s) * δ) := by
    rw [h4]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (ssq_nonneg _)]; exact h1
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (sum_mul_le _ _ (abs_le_of_norm (norm_lt_Qr _).le)
        (abs_le_of_norm hs)) (by norm_num)
  rw [norm_mul] at h6
  have h7 : ‖qC s - Qr (reP s)‖ * Qr (reP s) ≤ 3 * Fintype.card ι * δ * Qr (reP s) := by
    calc _ ≤ ‖qC s - Qr (reP s)‖ * ‖qC s + Qr (reP s)‖ := by gcongr
      _ ≤ _ := h6
      _ ≤ _ := by
        have h8 : Fintype.card ι * δ * δ ≤ Fintype.card ι * δ * Qr (reP s) := by gcongr; linarith
        linarith
  exact le_of_mul_le_mul_right h7 (by linarith)

omit [DecidableEq ι] in
lemma qC_cx [Nonempty ι] (a : ι → ℝ) : qC (cx a) = Qr a := by
  have h := qC_sub (s := cx a) (δ := 0) (by simp) (by rw [imP_cx, norm_zero])
  rw [reP_cx, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

omit [DecidableEq ι] in
lemma qC_analytic {s : ι → ℂ} (h : 0 < (1 + ∑ j, s j ^ 2).re) : AnalyticAt ℂ qC s := by
  unfold qC
  have h1 : AnalyticAt ℂ (fun s : ι → ℂ => 1 + ∑ j, s j ^ 2) s :=
    analyticAt_const.fun_add (Finset.analyticAt_fun_sum _ fun j _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt s).fun_pow 2)
  exact (AnalyticAt.fun_div (h1.clog (Or.inl h)) analyticAt_const (by norm_num)).cexp

omit [DecidableEq ι] in
lemma one_add_qC [Nonempty ι] {s : ι → ℂ} {δ : ℝ} (hδ : 3 * Fintype.card ι * δ ≤ 1)
    (hs : ‖imP s‖ ≤ δ) : Qr (reP s) ≤ ‖1 + qC s‖ := by
  have h1 := qC_sub hδ hs
  have h2 : (1 + Qr (reP s) : ℝ) ≤ ‖1 + qC s‖ + ‖qC s - Qr (reP s)‖ := by
    have : ((1 + Qr (reP s) : ℝ) : ℂ) = (1 + qC s) - (qC s - Qr (reP s)) := by push_cast; ring
    calc (1 + Qr (reP s) : ℝ) = ‖((1 + Qr (reP s) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [one_le_Qr (reP s)])]
      _ ≤ _ := by rw [this]; exact norm_sub_le _ _
  linarith

/-- the bounded coordinate map -/
noncomputable def GC (s : ι → ℂ) : ι → ℂ := (1 + qC s)⁻¹ • s
noncomputable def G1 (a : ι → ℝ) : ι → ℝ := (1 + Qr a)⁻¹ • a

omit [DecidableEq ι] in
lemma GC_cx [Nonempty ι] (a : ι → ℝ) : GC (cx a) = cx (G1 a) := by
  unfold GC G1
  rw [qC_cx]
  ext i; simp [cx_apply]

omit [DecidableEq ι] in
lemma norm_G1_lt (a : ι → ℝ) : ‖G1 a‖ < 1 := by
  unfold G1
  have h1 := one_le_Qr a
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_lt_iff₀ (by linarith)]
  linarith [norm_lt_Qr a]

omit [DecidableEq ι] in
lemma norm_GC_le [Nonempty ι] {s : ι → ℂ} {δ : ℝ} (hδ : 3 * Fintype.card ι * δ ≤ 1)
    (hs : ‖imP s‖ ≤ δ) : ‖GC s‖ ≤ 2 := by
  unfold GC
  have h1 := one_le_Qr (reP s)
  have h2 := one_add_qC hδ hs
  obtain ⟨-, -, h3⟩ := ssq_im_le hδ hs
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ (by linarith)]
  have h4 : ‖s‖ ≤ ‖reP s‖ + ‖imP s‖ := by
    conv_lhs => rw [← re_im s]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, Complex.norm_I, one_mul, norm_cx, norm_cx]
  linarith [norm_lt_Qr (reP s)]

omit [DecidableEq ι] in
lemma GC_analytic [Nonempty ι] {s : ι → ℂ} {δ : ℝ} (hδ : 3 * Fintype.card ι * δ ≤ 1)
    (hs : ‖imP s‖ ≤ δ) : AnalyticAt ℂ GC s := by
  unfold GC
  have h1 := one_le_Qr (reP s)
  have h2 := one_add_qC hδ hs
  refine AnalyticAt.fun_smul (AnalyticAt.fun_inv (analyticAt_const.fun_add (qC_analytic (re_pos hδ hs))) ?_)
    analyticAt_id
  intro h0; rw [h0, norm_zero] at h2; linarith

/-- the estimate comparing the complex covector with a real one -/
lemma ZE [Nonempty ι] {s ξ' : ι → ℂ} {ξ β : ι → ℝ} {ε δ : ℝ} (hδ : 3 * Fintype.card ι * δ ≤ 1)
    (hs : ‖imP s‖ ≤ δ) (hε : 0 < ε) (hεδ : ε ≤ δ) (ha : ε * ssq (reP s) ≤ δ) (hβ : ‖β‖ ≤ 1)
    (hξ : ∀ l, ξ' l = ξ l + 2 * Complex.I * ε * (∑ j, (β j : ℂ) * ξ' j) * (reP s l : ℝ)) (j : ι) :
    ‖((1 + qC s) * ξ' j + s j * ∑ l, s l * ξ' l) -
      (((1 + Qr (reP s)) * ξ j + reP s j * ∑ l, reP s l * ξ l : ℝ) : ℂ)‖ ≤
      30 * Fintype.card ι * δ * (Qr (reP s) * ‖ξ‖) := by
  set a := reP s with haa
  set b := imP s with hbb
  set Q := Qr a with hQQ
  set X := ‖ξ‖ with hXX
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hnn
  set μ : ℂ := ∑ j, (β j : ℂ) * ξ' j with hμμ
  have hQ : 1 ≤ Q := one_le_Qr a
  have hn : (1 : ℝ) ≤ n := by simp only [n]; exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hs
  have hX : 0 ≤ X := norm_nonneg _
  obtain ⟨-, -, hδ3⟩ := ssq_im_le hδ hs
  have hεQ : ε * Q ^ 2 ≤ 2 * δ := by rw [hQQ, Qr_sq]; linarith
  have hεQ1 : ε * Q ≤ 2 * δ := by
    refine le_trans ?_ hεQ
    have : Q ≤ Q ^ 2 := by nlinarith
    gcongr
  have haQ : ∀ j, |a j| ≤ Q := abs_le_of_norm (norm_lt_Qr a).le
  have hbδ : ∀ j, |b j| ≤ δ := abs_le_of_norm hs
  have hξX : ∀ j, |ξ j| ≤ X := abs_le_of_norm le_rfl
  have hsab : ∀ j, s j = a j + b j * Complex.I := fun j => (Complex.re_add_im (s j)).symm
  -- the size of mu
  have hμ : ‖μ‖ ≤ n * X := by
    have h1 : μ * (1 - Complex.I * ((2 * ε * ∑ j, β j * a j : ℝ) : ℂ)) = ((∑ j, β j * ξ j : ℝ) : ℂ) := by
      have h2 : μ = ((∑ j, β j * ξ j : ℝ) : ℂ) + 2 * Complex.I * ε * μ * ((∑ j, β j * a j : ℝ) : ℂ) := by
        conv_lhs => rw [hμμ]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [hξ j]
        ring
      calc _ = μ - 2 * Complex.I * ε * μ * ((∑ j, β j * a j : ℝ) : ℂ) := by push_cast; ring
        _ = _ := by linear_combination h2
    have h2 : 1 ≤ ‖(1 - Complex.I * ((2 * ε * ∑ j, β j * a j : ℝ) : ℂ))‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp
    have h3 : ‖μ‖ * 1 ≤ ‖μ‖ * ‖(1 - Complex.I * ((2 * ε * ∑ j, β j * a j : ℝ) : ℂ))‖ := by gcongr
    rw [← norm_mul, h1, Complex.norm_real, Real.norm_eq_abs, mul_one] at h3
    refine h3.trans ((sum_mul_le _ _ (abs_le_of_norm hβ) hξX).trans (by rw [mul_one]))
  -- decomposition
  let p1 : ℝ := ∑ l, a l * ξ l
  let p2 : ℝ := ∑ l, b l * ξ l
  let p3 : ℝ := ∑ l, b l * a l
  have hσ : ∑ l, s l * ξ' l = p1 + Complex.I * p2 + 2 * Complex.I * ε * μ * (ssq a + Complex.I * p3) := by
    clear_value μ
    simp only [p1, p2, p3, ssq]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsab l, hξ l]; ring
  have hdec : ((1 + qC s) * ξ' j + s j * ∑ l, s l * ξ' l) -
      (((1 + Q) * ξ j + a j * ∑ l, a l * ξ l : ℝ) : ℂ) =
      (qC s - Q) * ξ j + ((1 + qC s) * (2 * Complex.I * ε * μ * a j) +
        (Complex.I * b j * p1 + s j * (Complex.I * p2 + 2 * Complex.I * ε * μ * (ssq a + Complex.I * p3)))) := by
    rw [hσ, hξ j]
    have : ((∑ l, a l * ξ l : ℝ) : ℂ) = p1 := rfl
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, this]
    push_cast
    linear_combination (norm := ring_nf) (p1 : ℂ) * hsab j
  rw [hdec]
  have hq := qC_sub hδ hs
  have hq1 : ‖1 + qC s‖ ≤ 3 * Q := by
    have h1 : (1 + qC s) = ((1 + Q : ℝ) : ℂ) + (qC s - Q) := by push_cast; ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hsn : ‖s j‖ ≤ 2 * Q := by
    rw [hsab j]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith [haQ j, hbδ j]
  have hp1 : |p1| ≤ n * Q * X := sum_mul_le _ _ haQ hξX
  have hp2 : |p2| ≤ n * δ * X := sum_mul_le _ _ hbδ hξX
  have hp3 : |p3| ≤ n * δ * Q := sum_mul_le _ _ hbδ haQ
  have hnX : 0 ≤ n * X := by positivity
  have T1 : ‖(qC s - Q) * ξ j‖ ≤ 3 * n * δ * (Q * X) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 3 * n * δ * X := mul_le_mul hq (hξX j) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        have : X ≤ Q * X := le_mul_of_one_le_left hX hQ
        gcongr
  have T2 : ‖(1 + qC s) * (2 * Complex.I * ε * μ * a j)‖ ≤ 12 * n * δ * (Q * X) := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε, mul_one]
    calc _ ≤ 3 * Q * (2 * ε * (n * X) * Q) := by
          have := haQ j
          gcongr
      _ = 6 * (n * X) * (ε * Q ^ 2) := by ring
      _ ≤ 6 * (n * X) * (2 * δ) := by gcongr
      _ = 12 * n * δ * (1 * X) := by ring
      _ ≤ _ := by gcongr
  have T3 : ‖Complex.I * b j * p1‖ ≤ n * δ * (Q * X) := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc _ ≤ δ * (n * Q * X) := mul_le_mul (hbδ j) hp1 (abs_nonneg _) h0
      _ = _ := by ring
  have T4 : ‖s j * (Complex.I * p2 + 2 * Complex.I * ε * μ * (ssq a + Complex.I * p3))‖ ≤
      14 * n * δ * (Q * X) := by
    rw [norm_mul]
    have h1 : ‖Complex.I * p2 + 2 * Complex.I * ε * μ * (ssq a + Complex.I * p3)‖ ≤ 7 * n * δ * X := by
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖Complex.I * (p2 : ℂ)‖ ≤ n * δ * X := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact hp2
      have h3 : ‖(ssq a : ℂ) + Complex.I * p3‖ ≤ ssq a + n * δ * Q := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_of_nonneg (ssq_nonneg _)]
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact hp3
      have h4 : ‖2 * Complex.I * ε * μ * ((ssq a : ℂ) + Complex.I * p3)‖ ≤ 6 * n * δ * X := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε, mul_one]
        have h5 : 0 ≤ ssq a := ssq_nonneg a
        calc _ ≤ 2 * ε * (n * X) * (ssq a + n * δ * Q) := by gcongr
          _ = 2 * (n * X) * (ε * ssq a + n * δ * (ε * Q)) := by ring
          _ ≤ 2 * (n * X) * (δ + 1 / 3 * (2 * δ)) := by
            have h6 : n * δ ≤ 1 / 3 := by linarith
            gcongr
          _ ≤ 6 * n * δ * X := by nlinarith [mul_nonneg hnX h0]
      linarith
    calc _ ≤ 2 * Q * (7 * n * δ * X) := by gcongr
      _ = _ := by ring
  calc _ ≤ 3 * n * δ * (Q * X) + (12 * n * δ * (Q * X) + (n * δ * (Q * X) + 14 * n * δ * (Q * X))) :=
        (norm_add_le _ _).trans (add_le_add T1 ((norm_add_le _ _).trans (add_le_add T2
          ((norm_add_le _ _).trans (add_le_add T3 T4)))))
    _ = _ := by ring

omit [DecidableEq ι] in
/-- lower bound for the real comparison vector -/
lemma RE [Nonempty ι] (a ξ : ι → ℝ) :
    (1 + Qr a) * ‖ξ‖ ≤ Fintype.card ι * ‖(fun j => (1 + Qr a) * ξ j + a j * ∑ l, a l * ξ l : ι → ℝ)‖ := by
  set R : ι → ℝ := fun j => (1 + Qr a) * ξ j + a j * ∑ l, a l * ξ l with hR
  have hQ := one_le_Qr a
  rcases (norm_nonneg ξ).eq_or_lt with h | h
  · rw [← h, mul_zero]; positivity
  have h1 : ∑ j, R j * ξ j = (1 + Qr a) * ssq ξ + (∑ l, a l * ξ l) ^ 2 := by
    have h5 : ∀ j, R j * ξ j = (1 + Qr a) * ξ j ^ 2 + a j * ξ j * ∑ l, a l * ξ l := fun j => by
      simp only [hR]; ring
    rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rfl
  have h2 : ‖ξ‖ ^ 2 ≤ ssq ξ := by
    obtain ⟨j, hj⟩ : ∃ j, ‖ξ‖ = ‖ξ j‖ := by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) (fun j => ‖ξ j‖₊)
      refine ⟨j, ?_⟩
      rw [← coe_nnnorm, ← coe_nnnorm, Pi.nnnorm_def, ← hj, Finset.sup'_eq_sup]
    rw [hj, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j => ξ j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 := (le_abs_self _).trans (sum_mul_le R ξ (abs_le_of_norm le_rfl) (abs_le_of_norm le_rfl))
  rw [h1] at h3
  have h4 : (1 + Qr a) * ‖ξ‖ * ‖ξ‖ ≤ Fintype.card ι * ‖R‖ * ‖ξ‖ := by
    have : (1 + Qr a) * ‖ξ‖ ^ 2 ≤ (1 + Qr a) * ssq ξ := by gcongr
    nlinarith [sq_nonneg (∑ l, a l * ξ l)]
  exact le_of_mul_le_mul_right h4 h

end Geo
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section Prep
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma ssq_hasFDerivAt (a : ι → ℝ) : HasFDerivAt (ssq : (ι → ℝ) → ℝ)
    (∑ j, (2 * a j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) a := by
  unfold ssq
  refine HasFDerivAt.fun_sum fun j _ => ?_
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt (x := a)).pow 2
  simpa using h

omit [DecidableEq ι] in
lemma ssq_contDiff : ContDiff ℝ ∞ (ssq : (ι → ℝ) → ℝ) := by
  unfold ssq; fun_prop

omit [DecidableEq ι] in
lemma Qr_contDiff : ContDiff ℝ ∞ (Qr : (ι → ℝ) → ℝ) := by
  unfold Qr
  exact (contDiff_const.add ssq_contDiff).sqrt fun a => by linarith [ssq_nonneg a]

omit [DecidableEq ι] in
lemma G1_contDiff : ContDiff ℝ ∞ (G1 : (ι → ℝ) → (ι → ℝ)) := by
  unfold G1
  exact ((contDiff_const.add Qr_contDiff).inv fun a => by linarith [one_le_Qr a]).smul contDiff_id

/-- the vector dual to the chart coordinate -/
noncomputable def Mv (a : ι → ℝ) (j : ι) : ι → ℝ := (1 + Qr a) • Pi.single j 1 + a j • a

lemma G1_fderiv (a : ι → ℝ) (j : ι) : fderiv ℝ G1 a (Mv a j) = Pi.single j 1 := by
  have hQ := one_le_Qr a
  have hs : 1 + ssq a ≠ 0 := by linarith [ssq_nonneg a]
  have h1 : HasFDerivAt (Qr : (ι → ℝ) → ℝ) _ a := ((ssq_hasFDerivAt a).const_add 1).sqrt hs
  have h2 : HasFDerivAt (fun a : ι → ℝ => (1 + Qr a)⁻¹) _ a :=
    (hasDerivAt_inv (show 1 + Qr a ≠ 0 by linarith)).comp_hasFDerivAt a (h1.const_add 1)
  have h3 : HasFDerivAt (G1 : (ι → ℝ) → (ι → ℝ)) _ a := h2.smul (hasFDerivAt_id a)
  have h4 : (∑ j, (2 * a j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) (Mv a j) =
      2 * ((1 + Qr a) * Qr a * a j) := by
    rw [_root_.sum_apply]
    have : ∀ i, ((2 * a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) (Mv a j) =
        2 * (1 + Qr a) * (a i * (Pi.single j 1 : ι → ℝ) i) + 2 * a j * a i ^ 2 := fun i => by
      change (2 * a i) * (Mv a j i) = _
      unfold Mv
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h5 : ∑ i, a i * (Pi.single j 1 : ι → ℝ) i = a j := by
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h6 : ∑ i, a i ^ 2 = Qr a ^ 2 - 1 := by rw [Qr_sq]; unfold ssq; ring
    rw [h5, h6]; ring
  have hQ0 : Qr a ≠ 0 := by linarith
  have hQ1 : 1 + Qr a ≠ 0 := by linarith
  have hsq : Real.sqrt (1 + ssq a) = Qr a := rfl
  rw [h3.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, h4, hsq, id]
  unfold Mv
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- operator-valued analyticity from pointwise analyticity -/
lemma AN_of_apply {P V V' : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V']
    {f : P → V →L[ℂ] V'} {p : P} (h : ∀ v, AnalyticAt ℂ (fun q => f q v) p) : AnalyticAt ℂ f p := by
  let B := Module.finBasis ℂ V
  let co : Fin (Module.finrank ℂ V) → V →L[ℂ] ℂ := fun i =>
    LinearMap.toContinuousLinearMap (B.coord i)
  have h1 : f = fun q => ∑ i, (ContinuousLinearMap.smulRightL ℂ V V' (co i)) (f q (B i)) := by
    funext q
    refine ContinuousLinearMap.ext fun v => ?_
    rw [_root_.sum_apply]
    conv_lhs => rw [← B.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℂ V V' (co i)).analyticAt _).comp (h (B i))

omit [Fintype ι] in
/-- words -/
lemma WORD {F : Type*} [AddCommGroup F] [Module ℂ F] {m : ℕ} {ζ : ι → ℂ} {w : (Fin m → ι) → F}
    (h : ∀ j i α, ζ j • w α = ζ (α i) • w (Function.update α i j)) {j0 : ι} (h0 : ζ j0 ≠ 0) :
    ∃ c, ∀ α, w α = (∏ i, ζ (α i)) • c := by
  classical
  have key : ∀ (α : Fin m → ι) (S : Finset (Fin m)), ζ j0 ^ S.card • w α =
      (∏ i ∈ S, ζ (α i)) • w (fun i => if i ∈ S then j0 else α i) := by
    intro α S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ', mul_smul, ih, smul_smul, mul_comm, ← smul_smul,
        h j0 i, if_neg hi, smul_smul, Finset.prod_insert hi, mul_comm (ζ (α i))]
      congr 2
      funext l
      by_cases hl : l = i
      · subst hl; simp
      · simp [Function.update_of_ne hl, hl]
  refine ⟨(ζ j0 ^ m)⁻¹ • w (fun _ => j0), fun α => ?_⟩
  have := key α Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, if_true] at this
  rw [smul_comm, ← this, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h0), one_smul]

/-- stability of ellipticity -/
lemma ELL0 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {m : ℕ}
    {A : (Fin m → ι) → (ι → ℂ) → (F →L[ℂ] F)} {Z0 : ι → ℂ} (hA : ∀ α, ContinuousAt (A α) Z0)
    (h : ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective (∑ α, (∏ i, (ξ (α i) : ℂ)) • A α Z0 : F →L[ℂ] F)) :
    ∃ ε0 R0 : ℝ, 0 < ε0 ∧ ε0 ≤ 1 / 2 ∧ 0 < R0 ∧ ∀ Z, ‖Z - Z0‖ < R0 → ∀ (ζ : ι → ℂ) (R : ι → ℝ),
      R ≠ 0 → ‖ζ - cx R‖ ≤ ε0 * ‖R‖ →
      Function.Injective (∑ α, (∏ i, ζ (α i)) • A α Z : F →L[ℂ] F) := by
  let Φ : (ι → ℂ) → (ι → ℂ) → (F →L[ℂ] F) := fun Z ζ => ∑ α, (∏ i, ζ (α i)) • A α Z
  have h1 : ∀ᶠ p : (ι → ℂ) × (ι → ℂ) in 𝓝 (Z0, 0), ∀ ξ ∈ Metric.sphere (0 : ι → ℝ) 1,
      Function.Injective (Φ p.1 (cx ξ + p.2)) := by
    refine (isCompact_sphere (0 : ι → ℝ) 1).eventually_forall_of_forall_eventually fun ξ hξ => ?_
    have hc : ContinuousAt (fun z : ((ι → ℂ) × (ι → ℂ)) × (ι → ℝ) => Φ z.1.1 (cx z.2 + z.1.2))
        ((Z0, 0), ξ) := by
      refine tendsto_finset_sum _ fun α _ => ?_
      refine Tendsto.smul ?_ ?_
      · have : Continuous fun z : ((ι → ℂ) × (ι → ℂ)) × (ι → ℝ) => ∏ i, (cx z.2 + z.1.2) (α i) := by
          refine continuous_finset_prod _ fun i _ => ?_
          exact (continuous_apply (α i)).comp
            ((cx.continuous.comp continuous_snd).add (continuous_snd.comp continuous_fst))
        exact this.continuousAt
      · exact (hA α).tendsto.comp ((continuous_fst.comp continuous_fst).tendsto' _ _ rfl)
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
    have hinj : Function.Injective (Φ Z0 (cx ξ + 0)) := by
      rw [add_zero]; exact h ξ hξ0
    exact hc.eventually_mem ((ContinuousLinearMap.isOpen_injective (𝕜 := ℂ) (E := F) (F := F)).mem_nhds hinj)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨min (1 / 2) (r / 2), r, by positivity, min_le_left _ _, hr, ?_⟩
  intro Z hZ ζ R hR hζ
  have hRn : 0 < ‖R‖ := norm_pos_iff.mpr hR
  let c : ℂ := ((‖R‖ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp only [c]; exact_mod_cast hRn.ne'
  let ξ : ι → ℝ := ‖R‖⁻¹ • R
  let η : ι → ℂ := c⁻¹ • (ζ - cx R)
  have hξ : ξ ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    simp [ξ, norm_smul, hRn.ne']
  have hη : ‖η‖ < r := by
    simp only [η, c, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    rw [inv_mul_lt_iff₀ hRn]
    refine hζ.trans_lt ?_
    have : min (1 / 2) (r / 2) ≤ r / 2 := min_le_right _ _
    nlinarith
  have h2 : Function.Injective (Φ Z (cx ξ + η)) :=
    hb (y := (Z, η)) (by
      rw [dist_eq_norm, Prod.norm_def]
      refine max_lt hZ ?_
      change ‖η - 0‖ < r
      rwa [sub_zero]) ξ hξ
  have h3 : ζ = c • (cx ξ + η) := by
    have h4 : cx R = c • cx ξ := by
      ext i
      simp only [Pi.smul_apply, cx_apply, ξ, c, smul_eq_mul]
      rw [← Complex.ofReal_mul, mul_inv_cancel_left₀ hRn.ne']
    rw [smul_add, ← h4]
    simp only [η, smul_smul, mul_inv_cancel₀ hc, one_smul, add_sub_cancel]
  have h5 : (∑ α, (∏ i, ζ (α i)) • A α Z : F →L[ℂ] F) = c ^ m • Φ Z (cx ξ + η) := by
    simp only [Φ, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    conv_lhs => rw [h3]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [h5]
  intro x y hxy
  simp only [_root_.smul_apply] at hxy
  exact h2 (smul_right_injective F (pow_ne_zero m hc) hxy)

end Prep
end OMA374139

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10df77ba5cc772c9e091226e1da220be5cd3a96b/proofs/mo-323552.lean#L320-L336 (via LTS Wiki)

namespace OMA.JetProof

open Set Function Filter Module
open scoped BigOperators ContDiff ENNReal Topology

section Calculus

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}

theorem nat_lt_smooth (n : ℕ) : (n : ℕ∞ω) < (∞ : ℕ∞ω) :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)

theorem iterated_swap_first {x : E} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    {n : ℕ} (a b : E) (v : Fin n → E) :
    iteratedFDeriv ℝ (n+2) f x (Fin.cons a (Fin.cons b v)) =
      iteratedFDeriv ℝ (n+2) f x (Fin.cons b (Fin.cons a v)) := by
  let g (y : E) := iteratedFDeriv ℝ n f y v
  have hg : ContDiffAt ℝ 2 g x :=
    (ContinuousMultilinearMap.apply ℝ _ G v).contDiff.contDiffAt.comp x
      (h.self_of_nhds.iteratedFDeriv_right (by
        rw [show (2 : ℕ∞ω) = ↑(2 : ℕ) from rfl, ← Nat.cast_add]
        exact (nat_lt_smooth _).le))
  have e (c d : E) : iteratedFDeriv ℝ (n+2) f x (Fin.cons c (Fin.cons d v)) =
      fderiv ℝ (fderiv ℝ g) x c d := by
    rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
      (h.self_of_nhds.differentiableAt_iteratedFDeriv (nat_lt_smooth _))]
    simp only [Fin.tail_cons, Fin.cons_zero]
    have he : (fun y ↦ iteratedFDeriv ℝ (n+1) f y (Fin.cons d v)) =ᶠ[𝓝 x]
        (fun y ↦ fderiv ℝ g y d) := by
      filter_upwards [h] with y hy
      rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
        (hy.differentiableAt_iteratedFDeriv (nat_lt_smooth _))]
      simp [g]
    rw [he.fderiv_eq, fderiv_clm_apply]
    · simp
    · exact (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt_one
    · exact differentiableAt_const _
  rw [e, e]
  exact hg.isSymmSndFDerivAt (by simp [minSmoothness]) a b

theorem iterated_swap_adjacent (n : ℕ) {x : E}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (i : Fin n) (v : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) f x (v ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (n+1) f x v := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hv : v = Fin.cons (v 0) (Fin.cons (Fin.tail v 0) (Fin.tail (Fin.tail v))) := by
        conv_lhs => rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail (Fin.tail v)]
      rw [hv]
      change iteratedFDeriv ℝ (n+2) f x
            (Matrix.vecCons (v 0) (Matrix.vecCons (Fin.tail v 0) (Fin.tail (Fin.tail v))) ∘
              Equiv.swap 0 1) = _
      rw [Matrix.cons_cons_comp_swap_zero_one]
      exact iterated_swap_first h _ _ _
    · let w := Fin.tail v
      have hv : v = Fin.cons (v 0) w := (Fin.cons_self_tail v).symm
      have he : v ∘ Equiv.swap j.succ.castSucc j.succ.succ =
          Fin.cons (v 0) (w ∘ Equiv.swap j.castSucc j.succ) := by
        rw [show j.succ.castSucc = j.castSucc.succ from rfl]
        exact (congrArg (fun t : Fin (n+2) → E ↦
          t ∘ Equiv.swap j.castSucc.succ j.succ.succ) hv).trans
          (Matrix.cons_swap _ _ _ _).symm
      rw [he]
      conv_rhs => rw [hv]
      rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
          (h.self_of_nhds.differentiableAt_iteratedFDeriv (nat_lt_smooth _)),
        DifferentiableAt.iteratedFDeriv_succ_apply_left'
          (h.self_of_nhds.differentiableAt_iteratedFDeriv (nat_lt_smooth _))]
      simp only [Fin.tail_cons, Fin.cons_zero]
      have heq : (fun y ↦ iteratedFDeriv ℝ (n+1) f y (w ∘ Equiv.swap j.castSucc j.succ))
          =ᶠ[𝓝 x] (fun y ↦ iteratedFDeriv ℝ (n+1) f y w) := by
        filter_upwards [h.eventually_nhds] with y hy
        exact ih hy j w
      rw [heq.fderiv_eq]

theorem smooth_iterated_perm {x : E} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (n : ℕ) (e : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x (v ∘ e) = iteratedFDeriv ℝ n f x v := by
  cases n with
  | zero => rw [Subsingleton.elim e 1]; rfl
  | succ n =>
    have hmem : e ∈ Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    revert v
    refine Submonoid.closure_induction (motive := fun (e : Equiv.Perm (Fin (n+1))) _ ↦ ∀ v : Fin (n+1) → E,
      iteratedFDeriv ℝ (n+1) f x (v ∘ e) = iteratedFDeriv ℝ (n+1) f x v)
        ?_ (fun _ ↦ rfl) ?_ hmem
    · rintro _ ⟨i, rfl⟩ v
      exact iterated_swap_adjacent n h i v
    · intro e₁ e₂ _ _ h₁ h₂ v
      exact (h₂ (v ∘ e₁)).trans (h₁ v)

end Calculus

end OMA.JetProof

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section Sys
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- jets indexed by words, together with a constant component -/
abbrev Vs (ι F : Type*) (m : ℕ) := ((k : Fin (m + 1)) → (Fin k.val → ι) → F) × ℂ
/-- space of equations -/
abbrev Vt (ι F : Type*) (m : ℕ) := ((ι × (Σ k : Fin m, (Fin k.val → ι))) → F) ×
  ((ι × Fin m × (Fin m → ι)) → F) × (ι → F) × (ι → ℂ)

/-- coefficients of the vector fields -/
noncomputable def MC (l j : ι) (s : ι → ℂ) : ℂ := (if l = j then 1 + qC s else 0) + s l * s j

/-- the jet component with a shifted index -/
def low {m : ℕ} (w : (k : Fin (m + 1)) → (Fin k.val → ι) → F) (k : Fin m) (α : Fin k.val → ι) : F :=
  w k.castSucc α
def top {m : ℕ} (w : (k : Fin (m + 1)) → (Fin k.val → ι) → F) (α : Fin m → ι) : F :=
  w (Fin.last m) α
def nxt {m : ℕ} (w : (k : Fin (m + 1)) → (Fin k.val → ι) → F) (k : Fin m) (α : Fin (k.val + 1) → ι) : F :=
  w k.succ α

variable {m : ℕ}

/-- principal part -/
noncomputable def bL (A : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F)) (l : ι)
    (s : ι → ℂ) : Vs ι F m →L[ℂ] Vt ι F m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun p => MC l p.1 s • low w.1 p.2.1 p.2.2,
        fun p => MC l p.1 s • top w.1 p.2.2 -
          MC l (p.2.2 p.2.1) s • top w.1 (Function.update p.2.2 p.2.1 p.1),
        fun l' => if l' = l then ∑ k, ∑ α, A k α s (w.1 k α) else 0,
        fun l' => if l' = l then w.2 else 0)
      map_add' := fun v w => by
        refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
          (Prod.ext (funext fun l' => ?_) (funext fun l' => ?_)))
        · simp [low, smul_add]
        · simp only [top, Prod.fst_add, Pi.add_apply, smul_add, Prod.snd_add]; abel
        · simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, map_add, Finset.sum_add_distrib]
          split_ifs <;> simp
        · simp only [Pi.add_apply, Prod.snd_add]
          split_ifs <;> simp
      map_smul' := fun c w => by
        refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
          (Prod.ext (funext fun l' => ?_) (funext fun l' => ?_)))
        · simp only [low, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]
        · simp only [top, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_sub]
          exact congrArg₂ (· - ·) (smul_comm _ _ _) (smul_comm _ _ _)
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, map_smul,
            ← Finset.smul_sum]
          split_ifs <;> simp
        · simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
          split_ifs <;> simp }

lemma bL_apply (A : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F)) (l : ι)
    (s : ι → ℂ) (w : Vs ι F m) : bL A l s w = (fun p => MC l p.1 s • low w.1 p.2.1 p.2.2,
        fun p => MC l p.1 s • top w.1 p.2.2 -
          MC l (p.2.2 p.2.1) s • top w.1 (Function.update p.2.2 p.2.1 p.1),
        fun l' => if l' = l then ∑ k, ∑ α, A k α s (w.1 k α) else 0,
        fun l' => if l' = l then w.2 else 0) := rfl

/-- zero order part -/
noncomputable def b0L (ρ : ℂ) (dA : ι → (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F))
    (dg : ι → (ι → ℂ) → F) (s : ι → ℂ) : Vs ι F m →L[ℂ] Vt ι F m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun p => -(ρ • nxt w.1 p.2.1 (Fin.cons p.1 p.2.2)), 0,
        fun l' => ∑ k, ∑ α, dA l' k α s (w.1 k α) - w.2 • dg l' s, 0)
      map_add' := fun v w => by
        refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
          (Prod.ext (funext fun l' => ?_) (funext fun l' => ?_)))
        · simp only [nxt, Prod.fst_add, Pi.add_apply, smul_add]; abel
        · simp
        · simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, map_add, Finset.sum_add_distrib, add_smul]
          abel
        · simp
      map_smul' := fun c w => by
        refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
          (Prod.ext (funext fun l' => ?_) (funext fun l' => ?_)))
        · simp only [nxt, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply, smul_neg]; rw [smul_comm]
        · simp
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, map_smul,
            ← Finset.smul_sum, smul_sub, smul_eq_mul, mul_smul]
        · simp }

lemma b0L_apply (ρ : ℂ) (dA : ι → (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F))
    (dg : ι → (ι → ℂ) → F) (s : ι → ℂ) (w : Vs ι F m) : b0L ρ dA dg s w =
      (fun p => -(ρ • nxt w.1 p.2.1 (Fin.cons p.1 p.2.2)), 0,
        fun l' => ∑ k, ∑ α, dA l' k α s (w.1 k α) - w.2 • dg l' s, 0) := rfl

lemma MC_analytic {s : ι → ℂ} (h : AnalyticAt ℂ qC s) (l j : ι) : AnalyticAt ℂ (MC l j) s := by
  unfold MC
  have hp : ∀ j : ι, AnalyticAt ℂ (fun s : ι → ℂ => s j) s := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt s
  refine AnalyticAt.fun_add ?_ ((hp l).fun_mul (hp j))
  split_ifs
  · exact analyticAt_const.fun_add h
  · exact analyticAt_const

lemma bL_analytic {A : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F)} {s : ι → ℂ}
    (hA : ∀ k α, AnalyticAt ℂ (A k α) s) (hq : AnalyticAt ℂ qC s) (l : ι) :
    AnalyticAt ℂ (bL A l) s := by
  haveI : CompleteSpace (Vs ι F m) := FiniteDimensional.complete ℂ _
  refine AN_of_apply fun w => ?_
  simp only [bL_apply]
  refine AnalyticAt.prod (analyticAt_pi_iff.mpr fun p => ?_) (AnalyticAt.prod
    (analyticAt_pi_iff.mpr fun p => ?_) (AnalyticAt.prod (analyticAt_pi_iff.mpr fun l' => ?_)
      (analyticAt_pi_iff.mpr fun l' => analyticAt_const)))
  · exact (MC_analytic hq _ _).fun_smul analyticAt_const
  · exact ((MC_analytic hq _ _).fun_smul analyticAt_const).fun_sub
      ((MC_analytic hq _ _).fun_smul analyticAt_const)
  · split_ifs
    · exact Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun α _ => anApp (hA k α) _
    · exact analyticAt_const

lemma b0L_analytic {ρ : ℂ} {dA : ι → (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F)}
    {dg : ι → (ι → ℂ) → F} {s : ι → ℂ} (hA : ∀ l k α, AnalyticAt ℂ (dA l k α) s)
    (hg : ∀ l, AnalyticAt ℂ (dg l) s) : AnalyticAt ℂ (b0L ρ dA dg) s := by
  haveI : CompleteSpace (Vs ι F m) := FiniteDimensional.complete ℂ _
  refine AN_of_apply fun w => ?_
  simp only [b0L_apply]
  refine AnalyticAt.prod (analyticAt_pi_iff.mpr fun p => analyticAt_const) (AnalyticAt.prod
    analyticAt_const (AnalyticAt.prod (analyticAt_pi_iff.mpr fun l' => ?_) analyticAt_const))
  exact (Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun α _ =>
    anApp (hA l' k α) _).fun_sub (analyticAt_const.fun_smul (hg l'))

lemma MC_sum (ξ' s : ι → ℂ) (j : ι) :
    ∑ l, ξ' l * MC l j s = (1 + qC s) * ξ' j + s j * ∑ l, s l * ξ' l := by
  unfold MC
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun l _ => by ring

omit [FiniteDimensional ℂ F] in
lemma MC_sum_smul (ξ' s : ι → ℂ) (j : ι) (x : F) :
    ∑ l, ξ' l • MC l j s • x = ((1 + qC s) * ξ' j + s j * ∑ l, s l * ξ' l) • x := by
  rw [← MC_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _

lemma symb_eq (A : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F))
    (ξ' s : ι → ℂ) (w : Vs ι F m) {ζ : ι → ℂ}
    (hζ : ∀ j, ζ j = (1 + qC s) * ξ' j + s j * ∑ l, s l * ξ' l) :
    (∑ l, ξ' l • bL A l s : Vs ι F m →L[ℂ] Vt ι F m) w = (fun p => ζ p.1 • low w.1 p.2.1 p.2.2,
        fun p => ζ p.1 • top w.1 p.2.2 -
          ζ (p.2.2 p.2.1) • top w.1 (Function.update p.2.2 p.2.1 p.1),
        fun l' => ξ' l' • ∑ k, ∑ α, A k α s (w.1 k α),
        fun l' => ξ' l' * w.2) := by
  rw [_root_.sum_apply]
  simp only [_root_.smul_apply, bL_apply]
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
    (Prod.ext (funext fun l' => ?_) (funext fun l' => ?_)))
  · simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply]
    rw [MC_sum_smul, hζ]
  · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_sub, Finset.sum_sub_distrib]
    rw [MC_sum_smul, MC_sum_smul, hζ, hζ]
  · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma bL_inj (A : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F))
    {ξ' s : ι → ℂ} (hξ : ξ' ≠ 0) {ζ : ι → ℂ}
    (hζ : ∀ j, ζ j = (1 + qC s) * ξ' j + s j * ∑ l, s l * ξ' l) (hζ0 : ζ ≠ 0)
    (hinj : Function.Injective (∑ α : Fin m → ι, (∏ i, ζ (α i)) • A (Fin.last m) α s : F →L[ℂ] F)) :
    Function.Injective (∑ l, ξ' l • bL A l s : Vs ι F m →L[ℂ] Vt ι F m) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [symb_eq A ξ' s w hζ] at hw
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hζ0
  obtain ⟨l0, hl0⟩ := Function.ne_iff.mp hξ
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg (fun x => x.2.1) hw
  have h3 := congrArg (fun x => x.2.2.1) hw
  have h4 := congrArg (fun x => x.2.2.2) hw
  have hlow : ∀ (k : Fin m) (α : Fin k.val → ι), low w.1 k α = 0 := fun k α =>
    (smul_eq_zero.mp (congrFun h1 (j0, ⟨k, α⟩))).resolve_left hj0
  have hw2 : w.2 = 0 := (mul_eq_zero.mp (congrFun h4 l0)).resolve_left hl0
  obtain ⟨c, hc⟩ := WORD (ζ := ζ) (w := top w.1) (fun j i α =>
    sub_eq_zero.mp (congrFun h2 (j, i, α))) hj0
  have hsum : ∑ k, ∑ α, A k α s (w.1 k α) = 0 := (smul_eq_zero.mp (congrFun h3 l0)).resolve_left hl0
  rw [Fin.sum_univ_castSucc] at hsum
  have h5 : ∑ k : Fin m, ∑ α, A k.castSucc α s (w.1 k.castSucc α) = 0 :=
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun α _ => by
      have : w.1 k.castSucc α = 0 := hlow k α
      rw [this, map_zero]
  rw [h5, zero_add] at hsum
  have h6 : c = 0 := by
    refine (injective_iff_map_eq_zero _).mp hinj c ?_
    rw [_root_.sum_apply, ← hsum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have : w.1 (Fin.last m) α = (∏ i, ζ (α i)) • c := hc α
    rw [this, map_smul]; rfl
  have htop : ∀ α : Fin m → ι, top w.1 α = 0 := fun α => by rw [hc, h6, smul_zero]
  refine Prod.ext (funext fun k => funext fun α => ?_) hw2
  revert α
  refine Fin.lastCases (fun α => htop α) (fun k α => hlow k α) k

end Sys
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section Jets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- derivative along a word -/
noncomputable def Dw (u : (ι → ℝ) → F) (k : ℕ) (α : Fin k → ι) (p : ι → ℝ) : F :=
  iteratedFDeriv ℝ k u p (fun i => Pi.single (α i) 1)

lemma nat_lt_inf (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) < (∞ : WithTop ℕ∞) :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)

lemma Dw_smooth {u : (ι → ℝ) → F} {p : ι → ℝ} (hu : ContDiffAt ℝ ∞ u p) (k : ℕ) (α : Fin k → ι) :
    ContDiffAt ℝ ∞ (Dw u k α) p := by
  unfold Dw
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ι → ℝ) F
    (fun i => Pi.single (α i) 1)).contDiff.contDiffAt.comp p
    (hu.iteratedFDeriv_right (m := ∞) (i := k) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + (k : ℕ∞) ≤ ⊤)))

lemma Dw_fderiv {u : (ι → ℝ) → F} {p : ι → ℝ} (hu : ContDiffAt ℝ ∞ u p) (k : ℕ) (α : Fin k → ι) (j : ι) :
    fderiv ℝ (Dw u k α) p (Pi.single j 1) = Dw u (k + 1) (Fin.cons j α) p := by
  unfold Dw
  rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
      (hu.differentiableAt_iteratedFDeriv (nat_lt_inf _))]
  simp only [Fin.cons_zero]
  rfl

lemma Dw_swap {u : (ι → ℝ) → F} {p : ι → ℝ} (hu : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ u y) {k : ℕ}
    (α : Fin k → ι) (i : Fin k) (j : ι) :
    Dw u (k + 1) (Fin.cons j α) p = Dw u (k + 1) (Fin.cons (α i) (Function.update α i j)) p := by
  unfold Dw
  rw [← OMA.JetProof.smooth_iterated_perm hu (k + 1) (Equiv.swap 0 i.succ)
    (fun l => Pi.single ((Fin.cons (α i) (Function.update α i j) : Fin (k + 1) → ι) l) 1)]
  congr 1
  funext l
  simp only [Function.comp_apply]
  congr 1
  refine Fin.cases ?_ (fun l => ?_) l
  · rw [Equiv.swap_apply_left]; simp
  · by_cases hl : l = i
    · subst hl; rw [Equiv.swap_apply_right]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero l) (fun h => hl (Fin.succ_injective _ h))]
      simp [Function.update_of_ne hl]

/-- the chart -/
noncomputable def Gm (z0 : ι → ℝ) (ρ : ℝ) (a : ι → ℝ) : ι → ℝ := z0 + ρ • G1 a

omit [DecidableEq ι] in
lemma Gm_mem (z0 : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (a : ι → ℝ) : Gm z0 ρ a ∈ Metric.ball z0 ρ := by
  rw [mem_ball_iff_norm]
  unfold Gm
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
  exact mul_lt_of_lt_one_right hρ (norm_G1_lt a)

omit [DecidableEq ι] in
lemma Gm_contDiff (z0 : ι → ℝ) (ρ : ℝ) : ContDiff ℝ ∞ (Gm z0 ρ) := by
  unfold Gm; exact contDiff_const.add (G1_contDiff.const_smul ρ)

lemma Gm_fderiv (z0 : ι → ℝ) (ρ : ℝ) (a : ι → ℝ) (j : ι) :
    fderiv ℝ (Gm z0 ρ) a (Mv a j) = ρ • Pi.single j 1 := by
  have h1 : HasFDerivAt (G1 : (ι → ℝ) → (ι → ℝ)) (fderiv ℝ G1 a) a :=
    (G1_contDiff.differentiable (by simp) a).hasFDerivAt
  have h2 : HasFDerivAt (Gm z0 ρ) (ρ • fderiv ℝ G1 a) a := (h1.const_smul ρ).const_add z0
  rw [h2.fderiv, _root_.smul_apply, G1_fderiv]

/-- transported jets -/
noncomputable def wj (z0 : ι → ℝ) (ρ : ℝ) (u : (ι → ℝ) → F) (k : ℕ) (α : Fin k → ι) (a : ι → ℝ) : F :=
  Dw u k α (Gm z0 ρ a)

variable {z0 : ι → ℝ} {ρ : ℝ} {u : (ι → ℝ) → F}

lemma u_at (hρ : 0 < ρ) (hu : ContDiffOn ℝ ∞ u (Metric.ball z0 ρ)) (a : ι → ℝ) :
    ∀ᶠ y in 𝓝 (Gm z0 ρ a), ContDiffAt ℝ ∞ u y := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Gm_mem z0 hρ a)] with y hy
  exact hu.contDiffAt (Metric.isOpen_ball.mem_nhds hy)

lemma wj_contDiff (hρ : 0 < ρ) (hu : ContDiffOn ℝ ∞ u (Metric.ball z0 ρ)) (k : ℕ) (α : Fin k → ι) :
    ContDiff ℝ ∞ (wj z0 ρ u k α) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  exact (Dw_smooth (u_at hρ hu a).self_of_nhds k α).comp a (Gm_contDiff z0 ρ).contDiffAt

lemma wj_fderiv (hρ : 0 < ρ) (hu : ContDiffOn ℝ ∞ u (Metric.ball z0 ρ)) (k : ℕ) (α : Fin k → ι)
    (a : ι → ℝ) (j : ι) :
    fderiv ℝ (wj z0 ρ u k α) a (Mv a j) = (ρ : ℂ) • wj z0 ρ u (k + 1) (Fin.cons j α) a := by
  have h1 := (u_at hρ hu a).self_of_nhds
  have h2 : HasFDerivAt (wj z0 ρ u k α) _ a :=
    ((Dw_smooth h1 k α).differentiableAt (by simp)).hasFDerivAt.comp a
      ((Gm_contDiff z0 ρ).differentiable (by simp) a).hasFDerivAt
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, Gm_fderiv, map_smul, Dw_fderiv h1]
  exact (Complex.coe_smul _ _).symm

lemma MC_real [Nonempty ι] (a : ι → ℝ) (L : (ι → ℝ) →L[ℝ] F) (j : ι) :
    ∑ l, MC l j (cx a) • L (Pi.single l 1) = L (Mv a j) := by
  have h1 : ∀ l, MC l j (cx a) = (((if l = j then 1 + Qr a else 0) + a l * a j : ℝ) : ℂ) := fun l => by
    unfold MC; rw [qC_cx, cx_apply, cx_apply]; split_ifs <;> push_cast <;> ring
  have h2 : Mv a j = ∑ l, ((if l = j then 1 + Qr a else 0) + a l * a j) • (Pi.single l 1 : ι → ℝ) := by
    ext i
    unfold Mv
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
      by_cases h : i = j
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, if_neg h]; ring
    · intro l _ hl; rw [Pi.single_eq_of_ne (Ne.symm hl), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h2, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h1, map_smul]; exact Complex.coe_smul _ _

variable {m : ℕ} [FiniteDimensional ℂ F]

/-- the full unknown -/
noncomputable def Wf (z0 : ι → ℝ) (ρ : ℝ) (u : (ι → ℝ) → F) (m : ℕ) (a : ι → ℝ) : Vs ι F m :=
  (fun k α => wj z0 ρ u k.val α a, 1)

noncomputable def pj (k : Fin (m + 1)) (α : Fin k.val → ι) : Vs ι F m →L[ℂ] F :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k.val → ι => F) α).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun k : Fin (m + 1) => (Fin k.val → ι) → F) k).comp
      (ContinuousLinearMap.fst ℂ _ _))

omit [DecidableEq ι] [FiniteDimensional ℂ F] in
lemma pj_apply (k : Fin (m + 1)) (α : Fin k.val → ι) (w : Vs ι F m) : pj k α w = w.1 k α := rfl

lemma Wf_contDiff (hρ : 0 < ρ) (hu : ContDiffOn ℝ ∞ u (Metric.ball z0 ρ)) :
    ContDiff ℝ ∞ (Wf z0 ρ u m) := by
  classical
  let inj : (k : Fin (m + 1)) → (Fin k.val → ι) → F →L[ℂ] Vs ι F m := fun k α =>
    (ContinuousLinearMap.inl ℂ _ _).comp
      ((ContinuousLinearMap.single ℂ (fun k : Fin (m + 1) => (Fin k.val → ι) → F) k).comp
        (ContinuousLinearMap.single ℂ (fun _ : Fin k.val → ι => F) α))
  have h1 : Wf z0 ρ u m = fun a => (∑ k, ∑ α, inj k α (wj z0 ρ u k.val α a)) + (0, 1) := by
    funext a
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add]
      simp only [Prod.fst_sum, add_zero]
      have : ∀ (k : Fin (m + 1)) (α : Fin k.val → ι), (inj k α (wj z0 ρ u k.val α a)).1 =
          Pi.single k (Pi.single α (wj z0 ρ u k.val α a)) := fun k α => rfl
      simp only [this]
      have h2 : ∀ k : Fin (m + 1), ∑ α : Fin k.val → ι, (Pi.single k (Pi.single α (wj z0 ρ u k.val α a)) :
          (k : Fin (m + 1)) → (Fin k.val → ι) → F) = Pi.single k (fun α => wj z0 ρ u k.val α a) := fun k => by
        conv_rhs => rw [← Finset.univ_sum_single (fun α => wj z0 ρ u k.val α a)]
        exact (map_sum (AddMonoidHom.single (fun k : Fin (m + 1) => (Fin k.val → ι) → F) k) _ _).symm
      simp only [h2]
      exact (Finset.univ_sum_single (fun (k : Fin (m + 1)) => fun α => wj z0 ρ u k.val α a)).symm
    · rw [Prod.snd_add]
      simp only [Prod.snd_sum]
      have : ∀ (k : Fin (m + 1)) (α : Fin k.val → ι), (inj k α (wj z0 ρ u k.val α a)).2 = 0 := fun k α => rfl
      simp [this, Wf]
  rw [h1]
  refine ContDiff.add (ContDiff.sum fun k _ => ContDiff.sum fun α _ => ?_) contDiff_const
  exact ((inj k α).restrictScalars ℝ).contDiff.comp (wj_contDiff hρ hu k.val α)

lemma Wf_fderiv_fst (hρ : 0 < ρ) (hu : ContDiffOn ℝ ∞ u (Metric.ball z0 ρ)) (a v : ι → ℝ)
    (k : Fin (m + 1)) (α : Fin k.val → ι) :
    (fderiv ℝ (Wf z0 ρ u m) a v).1 k α = fderiv ℝ (wj z0 ρ u k.val α) a v := by
  have h1 : HasFDerivAt (Wf z0 ρ u m) _ a :=
    ((Wf_contDiff hρ hu).differentiable (by simp) a).hasFDerivAt
  let P : Vs ι F m →L[ℝ] F := (pj k α).restrictScalars ℝ
  have hP : HasFDerivAt (fun w => P w) P (Wf z0 ρ u m a) := P.hasFDerivAt
  have h2 : HasFDerivAt (fun x => P (Wf z0 ρ u m x)) (P.comp (fderiv ℝ (Wf z0 ρ u m) a)) a := hP.comp a h1
  have h3 : fderiv ℝ (wj z0 ρ u k.val α) a = _ := h2.fderiv
  rw [h3]; rfl

lemma Wf_fderiv_snd (hρ : 0 < ρ) (hu : ContDiffOn ℝ ∞ u (Metric.ball z0 ρ)) (a v : ι → ℝ) :
    (fderiv ℝ (Wf z0 ρ u m) a v).2 = 0 := by
  have h1 : HasFDerivAt (Wf z0 ρ u m) _ a :=
    ((Wf_contDiff hρ hu).differentiable (by simp) a).hasFDerivAt
  have h2 : HasFDerivAt (fun _ : ι → ℝ => (1 : ℂ)) _ a :=
    ((ContinuousLinearMap.snd ℂ ((k : Fin (m + 1)) → (Fin k.val → ι) → F) ℂ).restrictScalars
      ℝ).hasFDerivAt.comp a h1
  have h3 := h2.unique (hasFDerivAt_const (1 : ℂ) a)
  exact congrArg (fun L => L v) h3

/-- the transported system on the real space -/
lemma REQ [Nonempty ι] (hρ : 0 < ρ) (hu : ContDiffOn ℝ ∞ u (Metric.ball z0 ρ))
    {A : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F)} {gf : (ι → ℂ) → F}
    (hA : ∀ k α (a : ι → ℝ), AnalyticAt ℂ (A k α) (cx a)) (hg : ∀ a : ι → ℝ, AnalyticAt ℂ gf (cx a))
    (heq : ∀ a, ∑ k, ∑ α, A k α (cx a) (wj z0 ρ u k.val α a) = gf (cx a)) (a : ι → ℝ) :
    ∑ l, bL A l (cx a) (fderiv ℝ (Wf z0 ρ u m) a (Pi.single l 1)) +
      b0L (ρ : ℂ) (fun l k α s => fderiv ℂ (A k α) s (Pi.single l 1))
        (fun l s => fderiv ℂ gf s (Pi.single l 1)) (cx a) (Wf z0 ρ u m a) = 0 := by
  simp only [bL_apply, b0L_apply]
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
    (Prod.ext (funext fun l' => ?_) (funext fun l' => ?_)))
  · simp only [Prod.fst_add, Prod.fst_sum, Finset.sum_apply, Pi.add_apply]
    have h1 : ∀ l, low (fderiv ℝ (Wf z0 ρ u m) a (Pi.single l 1)).1 p.2.1 p.2.2 =
        fderiv ℝ (wj z0 ρ u p.2.1.val p.2.2) a (Pi.single l 1) := fun l =>
      Wf_fderiv_fst hρ hu a _ p.2.1.castSucc p.2.2
    simp only [h1]
    rw [MC_real, wj_fderiv hρ hu]
    exact add_neg_cancel _
  · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.add_apply]
    have h1 : ∀ l α, top (fderiv ℝ (Wf z0 ρ u m) a (Pi.single l 1)).1 α =
        fderiv ℝ (wj z0 ρ u m α) a (Pi.single l 1) := fun l α =>
      Wf_fderiv_fst hρ hu a _ (Fin.last m) α
    simp only [h1, Finset.sum_sub_distrib]
    rw [MC_real, MC_real, wj_fderiv hρ hu, wj_fderiv hρ hu]
    have h2 := Dw_swap (u_at hρ hu a) p.2.2 p.2.1 p.1
    unfold wj
    rw [h2, sub_self]; exact add_zero _
  · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.add_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Wf_fderiv_fst hρ hu]
    have hcx : HasFDerivAt (fun a : ι → ℝ => cx a) (cx : (ι → ℝ) →L[ℝ] (ι → ℂ)) a := cx.hasFDerivAt
    have h1 : ∀ (k : Fin (m + 1)) (α : Fin k.val → ι), HasFDerivAt (fun a => A k α (cx a) (wj z0 ρ u k.val α a))
        ((((A k α (cx a)).restrictScalars ℝ).comp (fderiv ℝ (wj z0 ρ u k.val α) a)) +
          ((((ContinuousLinearMap.apply ℂ F (wj z0 ρ u k.val α a)).comp
            (fderiv ℂ (A k α) (cx a))).restrictScalars ℝ).comp cx)) a := by
      intro k α
      have h2 : HasFDerivAt (A k α) ((fderiv ℂ (A k α) (cx a)).restrictScalars ℝ) (cx a) :=
        (hA k α a).differentiableAt.hasFDerivAt.restrictScalars ℝ
      have h3 : HasFDerivAt (wj z0 ρ u k.val α) (fderiv ℝ (wj z0 ρ u k.val α) a) a :=
        ((wj_contDiff hρ hu k.val α).differentiable (by simp) a).hasFDerivAt
      have h5 := h2.comp a hcx
      have h6 : HasFDerivAt (fun a => (A k α (cx a)).restrictScalars ℝ)
          (((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).restrictScalars ℝ).comp
            (((fderiv ℂ (A k α) (cx a)).restrictScalars ℝ).comp cx)) a :=
        ((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).restrictScalars ℝ).hasFDerivAt.comp a h5
      have h7 := h6.clm_apply h3
      refine h7.congr_fderiv ?_
      ext v
      rfl
    have h2 : HasFDerivAt (fun a => ∑ k, ∑ α, A k α (cx a) (wj z0 ρ u k.val α a)) _ a :=
      HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun α _ => h1 k α
    have h3 : HasFDerivAt (fun a => gf (cx a)) (((fderiv ℂ gf (cx a)).restrictScalars ℝ).comp cx) a :=
      ((hg a).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp a hcx
    rw [show (fun a => gf (cx a)) = fun a => ∑ k, ∑ α, A k α (cx a) (wj z0 ρ u k.val α a) from
      funext fun a => (heq a).symm] at h3
    have h4 := congrArg (fun L => L (Pi.single l' 1)) (h2.unique h3)
    simp only [_root_.sum_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', cx_single, ContinuousLinearMap.apply_apply,
      Finset.sum_add_distrib] at h4
    simp only [Wf, one_smul]
    rw [← h4]
    abel_nf
    simp
  · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_apply, Pi.add_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Wf_fderiv_snd hρ hu]
    simp

end Jets
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section KTsec
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [DecidableEq ι] in
lemma XI_ne {ε : ℝ} {β a : ι → ℝ} {ξ' : ι → ℂ} (hξ' : ξ' ≠ 0) {ξ : ι → ℝ}
    (hξ : ∀ l, ξ' l = ξ l + 2 * Complex.I * ε * (∑ j, (β j : ℂ) * ξ' j) * (a l : ℝ)) : ξ ≠ 0 := by
  intro h0
  set μ : ℂ := ∑ j, (β j : ℂ) * ξ' j with hμ
  have h1 : ∀ l, ξ' l = 2 * Complex.I * ε * μ * (a l : ℝ) := fun l => by rw [hξ l, h0]; simp
  have h2 : μ = 2 * Complex.I * ε * μ * ((∑ j, β j * a j : ℝ) : ℂ) := by
    conv_lhs => rw [hμ]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h1 j]; ring
  have h3 : μ * (1 - 2 * Complex.I * ε * ((∑ j, β j * a j : ℝ) : ℂ)) = 0 := by linear_combination h2
  have h4 : (1 - 2 * Complex.I * ε * ((∑ j, β j * a j : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [Complex.mul_re, Complex.mul_im] at this
  have h5 : μ = 0 := (mul_eq_zero.mp h3).resolve_right h4
  exact hξ' (funext fun l => by rw [h1 l, h5]; simp)

lemma ELLT [Nonempty ι] {m : ℕ} {z0 : ι → ℝ}
    {AC : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F)} {ε0 R0 δ ρ : ℝ}
    (h0 : 0 < ε0) (h1 : ε0 ≤ 1 / 2)
    (hE : ∀ Z, ‖Z - cx z0‖ < R0 → ∀ (ζ : ι → ℂ) (R : ι → ℝ), R ≠ 0 → ‖ζ - cx R‖ ≤ ε0 * ‖R‖ →
      Function.Injective (∑ α, (∏ i, ζ (α i)) • AC (Fin.last m) α Z : F →L[ℂ] F))
    (hδ : 30 * (Fintype.card ι : ℝ) ^ 2 * δ ≤ ε0) (hδ3 : 3 * Fintype.card ι * δ ≤ 1)
    (hρ : 0 < ρ) (hρ0 : 2 * ρ < R0) {ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) :
    EllAt (bL (fun k α s => AC k α (cx z0 + (ρ : ℂ) • GC s))) ε δ := by
  intro s hs ha β hβ ξ' hξ' him
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  have hδ0 : 0 < δ := hε.trans_le hεδ
  let ξ : ι → ℝ := fun l => (ξ' l - 2 * Complex.I * ε * (∑ j, (β j : ℂ) * ξ' j) * (reP s l : ℝ)).re
  have hξ : ∀ l, ξ' l = ξ l + 2 * Complex.I * ε * (∑ j, (β j : ℂ) * ξ' j) * (reP s l : ℝ) := fun l => by
    have h2 : ((ξ l : ℝ) : ℂ) = ξ' l - 2 * Complex.I * ε * (∑ j, (β j : ℂ) * ξ' j) * (reP s l : ℝ) := by
      refine Complex.ext (Complex.ofReal_re _) ?_
      rw [Complex.ofReal_im, him l]
    rw [h2]; ring
  have hξ0 : ξ ≠ 0 := XI_ne hξ' hξ
  let ζ : ι → ℂ := fun j => (1 + qC s) * ξ' j + s j * ∑ l, s l * ξ' l
  let R : ι → ℝ := fun j => (1 + Qr (reP s)) * ξ j + reP s j * ∑ l, reP s l * ξ l
  have hRE : (1 + Qr (reP s)) * ‖ξ‖ ≤ n * ‖R‖ := RE (reP s) ξ
  have hQ : 1 ≤ Qr (reP s) := one_le_Qr _
  have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hRp : 0 < ‖R‖ := by
    by_contra h
    have : ‖R‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [this, mul_zero] at hRE
    nlinarith
  have hR0 : R ≠ 0 := norm_pos_iff.mp hRp
  have hd : ‖ζ - cx R‖ ≤ ε0 * ‖R‖ := by
    have h3 : ∀ j, ‖(ζ - cx R) j‖ ≤ 30 * n * δ * (Qr (reP s) * ‖ξ‖) := fun j =>
      ZE hδ3 hs hε hεδ ha hβ hξ j
    have h4 : ‖ζ - cx R‖ ≤ 30 * n * δ * (Qr (reP s) * ‖ξ‖) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr h3
    have h5 : Qr (reP s) * ‖ξ‖ ≤ n * ‖R‖ := by nlinarith
    calc ‖ζ - cx R‖ ≤ 30 * n * δ * (Qr (reP s) * ‖ξ‖) := h4
      _ ≤ 30 * n * δ * (n * ‖R‖) := by gcongr
      _ = (30 * n ^ 2 * δ) * ‖R‖ := by ring
      _ ≤ ε0 * ‖R‖ := by gcongr
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_cx] at hd
    nlinarith
  refine bL_inj _ hξ' (ζ := ζ) (fun j => rfl) hζ0 ?_
  refine hE _ ?_ ζ R hR0 hd
  rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have := norm_GC_le hδ3 hs
  nlinarith

theorem KT [Nonempty ι] {m : ℕ} {z0 : ι → ℝ} {RA : ℝ} (hRA : 0 < RA)
    {AC : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F)}
    (hAC : ∀ k α, ∀ Z ∈ Metric.ball (cx z0) RA, AnalyticAt ℂ (AC k α) Z)
    (hell : ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective
      (∑ α, (∏ i, (ξ (α i) : ℂ)) • AC (Fin.last m) α (cx z0) : F →L[ℂ] F)) :
    ∃ δ ρ0 : ℝ, 0 < δ ∧ 0 < ρ0 ∧ 3 * Fintype.card ι * δ ≤ 1 ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ0 →
      ∀ u f : (ι → ℝ) → F, ContDiffOn ℝ ∞ u (Metric.ball z0 ρ) →
      (∀ p ∈ Metric.ball z0 ρ, ∑ k, ∑ α, AC k α (cx p) (Dw u k.val α p) = f p) →
      Ext (fun a => f (Gm z0 ρ a)) {w : ι → ℂ | ‖imP w‖ < δ} →
      Ext (fun a => u (Gm z0 ρ a)) {w : ι → ℂ | ‖imP w‖ < δ} := by
  classical
  obtain ⟨ε0, R0, h0, h1, hR0, hE⟩ := ELL0 (A := fun α => AC (Fin.last m) α) (Z0 := cx z0)
    (fun α => (hAC _ α _ (Metric.mem_ball_self hRA)).continuousAt) hell
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]; exact_mod_cast Fintype.card_pos (α := ι)
  have hδ : 0 < ε0 / (30 * n ^ 2) := by positivity
  set δ : ℝ := ε0 / (30 * n ^ 2) with hδd
  have hδe : 30 * n ^ 2 * δ = ε0 := by rw [hδd]; field_simp
  have hδ3 : 3 * n * δ ≤ 1 := by nlinarith [mul_pos (by linarith : (0:ℝ) < n) hδ]
  have hmin : 0 < min RA R0 := lt_min hRA hR0
  refine ⟨δ, min RA R0 / 3, hδ, by positivity, hδ3, ?_⟩
  intro ρ hρ hρ0 u f hu heq hf
  have hρA : 2 * ρ < RA := by have := min_le_left RA R0; linarith
  have hρR : 2 * ρ < R0 := by have := min_le_right RA R0; linarith
  obtain ⟨gf, hgf, hgfe⟩ := hf
  -- the coefficients
  let At : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F) :=
    fun k α s => AC k α (cx z0 + (ρ : ℂ) • GC s)
  have hAt : ∀ k α (s : ι → ℂ), ‖imP s‖ ≤ δ → AnalyticAt ℂ (At k α) s := by
    intro k α s hs
    have h2 : AnalyticAt ℂ (fun s : ι → ℂ => cx z0 + (ρ : ℂ) • GC s) s :=
      analyticAt_const.fun_add ((GC_analytic hδ3 hs).fun_const_smul)
    refine AnalyticAt.comp' (hAC k α _ ?_) h2
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have := norm_GC_le hδ3 hs
    nlinarith
  have hAtr : ∀ k α (a : ι → ℝ), At k α (cx a) = AC k α (cx (Gm z0 ρ a)) := by
    intro k α a
    show AC k α _ = AC k α _
    congr 1
    unfold Gm
    rw [map_add, map_smul, GC_cx]
    congr 1
  have hT : ∀ δ' : Set.Ioo (0:ℝ) δ, Ext (fun a => u (Gm z0 ρ a)) {w : ι → ℂ | ‖imP w‖ < δ'.val} := by
    rintro ⟨δ', hδ'0, hδ'⟩
    have hlt : ∀ s : ι → ℂ, ‖imP s‖ ≤ δ' → ‖imP s‖ ≤ δ := fun s hs => hs.trans hδ'.le
    have hlt2 : ∀ s : ι → ℂ, ‖imP s‖ ≤ δ' → AnalyticAt ℂ gf s := fun s hs =>
      hgf s (show ‖imP s‖ < δ from hs.trans_lt hδ')
    have hr : ∀ a : ι → ℝ, ‖imP (cx a)‖ ≤ δ' := fun a => by rw [imP_cx, norm_zero]; exact hδ'0.le
    have hδ'3 : 3 * n * δ' ≤ 1 := le_trans (by gcongr) hδ3
    have key := TUBE (ι := ι) (V := Vs ι F m) (V' := Vt ι F m) (b := bL At)
      (b0 := b0L (ρ : ℂ) (fun l k α s => fderiv ℂ (At k α) s (Pi.single l 1))
        (fun l s => fderiv ℂ gf s (Pi.single l 1))) (ε1 := δ') (δ := δ') hδ'0 hδ'0
      (fun l w hw => bL_analytic (fun k α => hAt k α w (hlt w hw)) (qC_analytic (re_pos hδ3 (hlt w hw))) l)
      (fun w hw => b0L_analytic
        (fun l k α => anApp (hAt k α w (hlt w hw)).fderiv _)
        (fun l => anApp (hlt2 w hw).fderiv _))
      (W := Wf z0 ρ u m) (Wf_contDiff hρ hu)
      (REQ hρ hu (fun k α a => hAt k α _ (hlt _ (hr a))) (fun a => hlt2 _ (hr a)) (by
        intro a
        rw [hgfe a (show ‖imP (cx a)‖ < δ from (hr a).trans_lt hδ')]
        refine Eq.trans ?_ (heq _ (Gm_mem z0 hρ a))
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => ?_
        rw [hAtr]; rfl))
      (fun ε hε hεδ => ELLT h0 h1 hE (by rw [← hδe]; gcongr) hδ'3 hρ hρR hε hεδ.le)
    obtain ⟨g, hg, hgW⟩ := key
    let P : Vs ι F m →L[ℂ] F := pj 0 (fun i => i.elim0)
    refine ⟨fun w => P (g w), fun w hw => (P.analyticAt _).comp' (hg w hw), fun a ha => ?_⟩
    show P (g (cx a)) = _
    rw [hgW a ha]
    show Dw u 0 (fun i => i.elim0) (Gm z0 ρ a) = u (Gm z0 ρ a)
    unfold Dw
    rw [iteratedFDeriv_zero_apply]
  have hU := DU (W := fun a => u (Gm z0 ρ a)) (T := fun δ' : Set.Ioo (0:ℝ) δ => {w : ι → ℂ | ‖imP w‖ < δ'.val})
    (fun δ' => isOpen_lt imP.continuous.norm continuous_const)
    (fun δ' => by
      have : {w : ι → ℂ | ‖imP w‖ < δ'.val} = imP ⁻¹' (Metric.ball 0 δ'.val) := by
        ext w; simp
      rw [this]
      exact (convex_ball (0 : ι → ℝ) δ'.val).linear_preimage (imP (ι := ι)).toLinearMap)
    (fun δ' => by show ‖imP 0‖ < δ'.val; rw [map_zero, norm_zero]; exact δ'.2.1) hT
  refine hU.mono fun w hw => ?_
  have hw' : ‖imP w‖ < δ := hw
  refine mem_iUnion.mpr ⟨⟨(‖imP w‖ + δ) / 2, by have := norm_nonneg (imP w); constructor <;> linarith⟩, ?_⟩
  show ‖imP w‖ < (‖imP w‖ + δ) / 2
  linarith

end KTsec
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section MSsec
variable {ι : Type*} [Fintype ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- word monomial -/
noncomputable def mp (k : ℕ) (a : Fin k → ι) (v : F) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => ι → ℂ) F :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin k) v).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) (a j))

lemma mp_apply (k : ℕ) (a : Fin k → ι) (v : F) (m : Fin k → ι → ℂ) :
    mp k a v m = (∏ j, m j (a j)) • v := by
  simp [mp, ContinuousMultilinearMap.mkPiRing_apply]

lemma norm_mp_le (k : ℕ) (a : Fin k → ι) (v : F) : ‖mp k a v‖ ≤ ‖v‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg v) (fun m => ?_)
  rw [mp_apply, norm_smul, norm_prod, mul_comm]
  gcongr with j _
  exact norm_le_pi_norm (m j) (a j)

/-- sum of a word series on a polydisc -/
lemma MS [CompleteSpace F] {R : ℝ} (hR : 0 < R) (c : (k : ℕ) → (Fin k → ι) → F)
    (hc : ∀ ρ, 0 ≤ ρ → ρ < R → ∃ C, ∀ k, (∑ a : Fin k → ι, ‖c k a‖) * ρ ^ k ≤ C) :
    ∃ G : (ι → ℂ) → F, AnalyticOnNhd ℂ G (Metric.ball 0 R) ∧ ∀ z : ι → ℂ, ‖z‖ < R →
      HasSum (fun k => ∑ a : Fin k → ι, (∏ i, z (a i)) • c k a) (G z) := by
  let q : FormalMultilinearSeries ℂ (ι → ℂ) F := fun k => ∑ a, mp k a (c k a)
  have hq : ∀ k, ‖q k‖ ≤ ∑ a : Fin k → ι, ‖c k a‖ := fun k =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_mp_le k a _)
  have hr : ENNReal.ofReal R ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr' : (r : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hr
    obtain ⟨C, hC⟩ := hc r r.2 hr'
    exact q.le_radius_of_bound C fun k => (mul_le_mul_of_nonneg_right (hq k) (by positivity)).trans (hC k)
  have hpos : 0 < q.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR) hr
  have hf := (q.hasFPowerSeriesOnBall hpos).mono (ENNReal.ofReal_pos.mpr hR) hr
  have hm : ∀ z : ι → ℂ, ‖z‖ < R → z ∈ Metric.eball (0 : ι → ℂ) (ENNReal.ofReal R) := fun z hz => by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hz
  refine ⟨q.sum, fun z hz => hf.analyticOnNhd z (hm z (by simpa using hz)), fun z hz => ?_⟩
  have h1 := hf.hasSum (hm z hz)
  rw [zero_add] at h1
  refine h1.congr_fun ?_ |> id
  intro k
  show _ = (∑ a, mp k a (c k a)) (fun _ => z)
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun a _ => (mp_apply k a _ _).symm

variable [DecidableEq ι]

/-- the Taylor term -/
noncomputable def Tm (g : (ι → ℝ) → F) (x : ι → ℝ) (a : Σ n : ℕ, Fin n → ι) : F :=
  ((∏ j, x (a.2 j)) / (a.1.factorial : ℝ)) • Dw g a.1 a.2 0

/-- Taylor representation on the open cube -/
def TR (g : (ι → ℝ) → F) : Prop :=
  ∀ x : ι → ℝ, ‖x‖ < 1 → Summable (fun a => ‖Tm g x a‖) ∧ HasSum (fun a => Tm g x a) (g x)

lemma TR1 [CompleteSpace F] {g : (ι → ℝ) → F} (h : TR g) :
    ∃ G : (ι → ℂ) → F, AnalyticOnNhd ℂ G (Metric.ball 0 1) ∧ ∀ x : ι → ℝ, ‖x‖ < 1 → G (cx x) = g x := by
  let c : (k : ℕ) → (Fin k → ι) → F := fun k a => ((k.factorial : ℝ)⁻¹) • Dw g k a 0
  obtain ⟨G, hG, hGs⟩ := MS (R := 1) one_pos c (by
    intro ρ hρ0 hρ
    have hx : ‖(fun _ : ι => ρ)‖ < 1 := (pi_norm_lt_iff one_pos).mpr fun _ => by
      rw [Real.norm_of_nonneg hρ0]; exact hρ
    have hs := (h _ hx).1
    refine ⟨∑' a, ‖Tm g (fun _ => ρ) a‖, fun k => ?_⟩
    have h1 := hs.sum_le_tsum (Finset.univ.map (Function.Embedding.sigmaMk (β := fun n : ℕ => Fin n → ι) k))
      (fun _ _ => norm_nonneg _)
    rw [Finset.sum_map] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    show ‖((k.factorial : ℝ)⁻¹) • Dw g k a 0‖ * ρ ^ k = ‖((∏ _j : Fin k, ρ) / (k.factorial : ℝ)) • Dw g k a 0‖
    rw [norm_smul, norm_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_div,
      norm_inv, Real.norm_of_nonneg (pow_nonneg hρ0 k)]
    ring)
  refine ⟨G, hG, fun x hx => ?_⟩
  have h1 := hGs (cx x) (by rw [norm_cx]; exact hx)
  have h2 := (h x hx).2.sigma (fun k => hasSum_fintype (fun a : Fin k → ι => Tm g x ⟨k, a⟩))
  refine h1.unique ?_
  convert h2 using 2 with k
  refine Finset.sum_congr rfl fun a _ => ?_
  show (∏ i, ((x (a i) : ℝ) : ℂ)) • ((k.factorial : ℝ)⁻¹) • Dw g k a 0 =
    ((∏ j, x (a j)) / (k.factorial : ℝ)) • Dw g k a 0
  rw [← Complex.ofReal_prod, Complex.coe_smul, smul_smul]; rfl

/-- complexification of a real analytic function -/
lemma CX [CompleteSpace F] {f : (ι → ℝ) → F} {z0 : ι → ℝ} (hf : AnalyticAt ℝ f z0) :
    ∃ r > 0, ∃ fC : (ι → ℂ) → F, AnalyticOnNhd ℂ fC (Metric.ball (cx z0) r) ∧
      ∀ p ∈ Metric.ball z0 r, fC (cx p) = f p := by
  obtain ⟨p, r, hp⟩ := hf
  have hr := hp.r_pos
  obtain ⟨r', hr'0, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hr'pos : (0 : ℝ) < r' := by exact_mod_cast hr'0
  obtain ⟨C, hC, hCb⟩ := p.norm_mul_pow_le_of_lt_radius (lt_of_lt_of_le hr' hp.r_le)
  let n : ℝ := Fintype.card ι + 1
  have hn : 0 < n := by positivity
  have hword : ∀ (k : ℕ) (h : ι → ℝ), p k (fun _ => h) =
      ∑ a : Fin k → ι, (∏ i, h (a i)) • p k (fun i => Pi.single (a i) (1 : ℝ)) := by
    intro k h
    have h1 : (fun _ : Fin k => h) = fun _ : Fin k => ∑ j : ι, h j • (Pi.single j (1 : ℝ) : ι → ℝ) := by
      ext i j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [ContinuousMultilinearMap.map_smul_univ]
  have hR : 0 < r' / n := by positivity
  obtain ⟨G, hG, hGs⟩ := MS (F := F) hR (fun k a => p k (fun i => Pi.single (a i) (1 : ℝ))) (by
    intro ρ hρ0 hρ
    refine ⟨C, fun k => ?_⟩
    have h1 : ∀ a : Fin k → ι, ‖p k (fun i => Pi.single (a i) (1 : ℝ))‖ ≤ ‖p k‖ := fun a => by
      refine ((p k).le_opNorm _).trans ?_
      refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun i _ => ?_)
      rw [Pi.norm_single]; simp
    calc (∑ a : Fin k → ι, ‖p k (fun i => Pi.single (a i) (1 : ℝ))‖) * ρ ^ k
        ≤ (∑ a : Fin k → ι, ‖p k‖) * (r' / n) ^ k := by gcongr with a _; exact h1 a
      _ = ((Fintype.card ι : ℝ) ^ k / n ^ k) * (‖p k‖ * r' ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            div_pow]; push_cast; ring
      _ ≤ 1 * (‖p k‖ * r' ^ k) := by
          gcongr
          rw [← div_pow]
          exact pow_le_one₀ (by positivity) ((div_le_one hn).mpr (by simp [n]))
      _ ≤ C := by rw [one_mul]; exact hCb k)
  refine ⟨r' / n, hR, fun w => G (w - cx z0), fun w hw => ?_, fun q hq => ?_⟩
  · refine AnalyticAt.comp' (hG _ ?_) (analyticAt_id.fun_sub analyticAt_const)
    simpa [dist_eq_norm] using hw
  · have hq' : ‖q - z0‖ < r' / n := by simpa [dist_eq_norm] using hq
    have h1 := hGs (cx (q - z0)) (by rw [norm_cx]; exact hq')
    have hmem : q - z0 ∈ Metric.eball (0 : ι → ℝ) r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      refine lt_trans ?_ hr'
      rw [← ENNReal.ofReal_coe_nnreal]
      refine (ENNReal.ofReal_lt_ofReal_iff hr'pos).mpr (hq'.trans_le ?_)
      exact div_le_self hr'pos.le (by simp [n])
    have h2 := hp.hasSum hmem
    rw [add_sub_cancel] at h2
    show G (cx q - cx z0) = f q
    rw [← map_sub]
    refine h1.unique ?_
    convert h2 using 2 with k
    rw [hword]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.coe_smul, Complex.ofReal_prod]; rfl

/-- KT without the nonemptiness assumption -/
theorem KT0 [FiniteDimensional ℂ F] {m : ℕ} {z0 : ι → ℝ} {RA : ℝ} (hRA : 0 < RA)
    {AC : (k : Fin (m + 1)) → (Fin k.val → ι) → (ι → ℂ) → (F →L[ℂ] F)}
    (hAC : ∀ k α, ∀ Z ∈ Metric.ball (cx z0) RA, AnalyticAt ℂ (AC k α) Z)
    (hell : ∀ ξ : ι → ℝ, ξ ≠ 0 → Function.Injective
      (∑ α, (∏ i, (ξ (α i) : ℂ)) • AC (Fin.last m) α (cx z0) : F →L[ℂ] F)) :
    ∃ δ ρ0 : ℝ, 0 < δ ∧ 0 < ρ0 ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ0 →
      ∀ u f : (ι → ℝ) → F, ContDiffOn ℝ ∞ u (Metric.ball z0 ρ) →
      (∀ p ∈ Metric.ball z0 ρ, ∑ k, ∑ α, AC k α (cx p) (Dw u k.val α p) = f p) →
      Ext (fun a => f (Gm z0 ρ a)) {w : ι → ℂ | ‖imP w‖ < δ} →
      Ext (fun a => u (Gm z0 ρ a)) {w : ι → ℂ | ‖imP w‖ < δ} := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, 1, one_pos, one_pos, fun ρ _ _ u f _ _ _ => ⟨fun _ => u (Gm z0 ρ 0), fun _ _ => analyticAt_const, fun a _ => ?_⟩⟩
    rw [Subsingleton.elim a 0]
  · obtain ⟨δ, ρ0, h1, h2, -, h3⟩ := KT hRA hAC hell
    exact ⟨δ, ρ0, h1, h2, h3⟩

end MSsec
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section TR2sec
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

noncomputable def pd (l : ι) (H : (ι → ℂ) → F) (z : ι → ℂ) : F := fderiv ℂ H z (Pi.single l 1)

noncomputable def pdL (L : List ι) (H : (ι → ℂ) → F) : (ι → ℂ) → F := L.foldr pd H

lemma pdL_cons (l : ι) (L : List ι) (H : (ι → ℂ) → F) : pdL (l :: L) H = pd l (pdL L H) := rfl
lemma pdL_append (L L' : List ι) (H : (ι → ℂ) → F) : pdL (L ++ L') H = pdL L (pdL L' H) :=
  List.foldr_append

lemma pd_an [CompleteSpace F] {l : ι} {H : (ι → ℂ) → F} (h : AnalyticOnNhd ℂ H (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (pd l H) (Metric.ball 0 1) := fun z hz => anApp (h z hz).fderiv _

lemma pdL_an [CompleteSpace F] (L : List ι) {H : (ι → ℂ) → F} (h : AnalyticOnNhd ℂ H (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (pdL L H) (Metric.ball 0 1) := by
  induction L with
  | nil => exact h
  | cons l L ih => exact pd_an ih

lemma pd_congr {l : ι} {H H' : (ι → ℂ) → F} (h : EqOn H H' (Metric.ball 0 1)) :
    EqOn (pd l H) (pd l H') (Metric.ball 0 1) := by
  intro z hz
  unfold pd
  rw [(h.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)).fderiv_eq]

lemma pd_comm [CompleteSpace F] {l l' : ι} {H : (ι → ℂ) → F} (h : AnalyticOnNhd ℂ H (Metric.ball 0 1)) :
    EqOn (pd l (pd l' H)) (pd l' (pd l H)) (Metric.ball 0 1) := by
  intro z hz
  have h1 : ∀ i j : ι, pd i (pd j H) z = fderiv ℂ (fderiv ℂ H) z (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have h2 : HasFDerivAt (fun w => fderiv ℂ H w (Pi.single j 1)) _ z :=
      (ContinuousLinearMap.apply ℂ F (Pi.single j (1 : ℂ) : ι → ℂ)).hasFDerivAt.comp z
        (h z hz).fderiv.differentiableAt.hasFDerivAt
    show fderiv ℂ (fun w => fderiv ℂ H w (Pi.single j 1)) z _ = _
    rw [h2.fderiv]; rfl
  rw [h1, h1]
  exact ((h z hz).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) _ _

lemma pdL_perm [CompleteSpace F] {L L' : List ι} (hL : L.Perm L') {H : (ι → ℂ) → F}
    (h : AnalyticOnNhd ℂ H (Metric.ball 0 1)) :
    EqOn (pdL L H) (pdL L' H) (Metric.ball 0 1) := by
  induction hL with
  | nil => exact fun _ _ => rfl
  | cons l _ ih => exact pd_congr ih
  | swap l l' L => exact pd_comm (pdL_an L h)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma LINE {K : (ι → ℂ) → F} {z v : ι → ℂ} {t : ℂ} (h : DifferentiableAt ℂ K (z + t • v)) :
    HasDerivAt (fun s : ℂ => K (z + s • v)) (fderiv ℂ K (z + t • v) v) t := by
  have h1 : HasDerivAt (fun s : ℂ => z + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  exact h.hasFDerivAt.comp_hasDerivAt t h1

lemma isOpen_line (z v : ι → ℂ) : IsOpen {t : ℂ | z + t • v ∈ Metric.ball (0 : ι → ℂ) 1} :=
  Metric.isOpen_ball.preimage (by fun_prop)

lemma pdL_rep [CompleteSpace F] {H : (ι → ℂ) → F} (h : AnalyticOnNhd ℂ H (Metric.ball 0 1))
    (l : ι) (z : ι → ℂ) (n : ℕ) : ∀ t : ℂ, z + t • Pi.single l 1 ∈ Metric.ball (0 : ι → ℂ) 1 →
      iteratedDeriv n (fun s : ℂ => H (z + s • Pi.single l 1)) t =
        pdL (List.replicate n l) H (z + t • Pi.single l 1) := by
  induction n with
  | zero => intro t _; rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv n (fun s : ℂ => H (z + s • Pi.single l 1)) =ᶠ[𝓝 t]
        fun s => pdL (List.replicate n l) H (z + s • Pi.single l 1) :=
      Filter.eventuallyEq_of_mem ((isOpen_line z _).mem_nhds ht) ih
    rw [h1.deriv_eq, (LINE (pdL_an _ h _ ht).differentiableAt).deriv]
    rfl

lemma prod_count (l : ι) (L : List ι) :
    ∏ i, (L.count i).factorial =
      (L.count l).factorial * ∏ i, ((L.filter (fun j => ¬ j = l)).count i).factorial := by
  have h1 : ∀ i, (L.count i).factorial = (if i = l then (L.count l).factorial else 1) *
      ((L.filter (fun j => ¬ j = l)).count i).factorial := by
    intro i
    by_cases hi : i = l
    · subst hi
      have hnm : i ∉ L.filter (fun j => ¬ j = i) := by simp
      rw [if_pos rfl, List.count_eq_zero_of_not_mem hnm]; simp
    · rw [if_neg hi, one_mul, List.count_filter (by simpa using hi)]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib]
  simp

lemma perm_count (l : ι) (L : List ι) :
    L.Perm (L.filter (fun j => ¬ j = l) ++ List.replicate (L.count l) l) := by
  rw [List.perm_iff_count]
  intro i
  rw [List.count_append, List.count_replicate]
  by_cases hi : i = l
  · subst hi
    have hnm : i ∉ L.filter (fun j => ¬ j = i) := by simp
    rw [List.count_eq_zero_of_not_mem hnm]; simp
  · rw [List.count_filter (by simpa using hi)]
    simp [Ne.symm hi]

/-- Cauchy estimate along a word -/
lemma CAU [CompleteSpace F] {R : ℝ} (hR : 0 < R) (hR1 : R < 1) : ∀ (N : ℕ) (L : List ι), L.length ≤ N →
    ∀ {H : (ι → ℂ) → F}, AnalyticOnNhd ℂ H (Metric.ball 0 1) → ∀ {M : ℝ},
    (∀ z : ι → ℂ, ‖z‖ ≤ R → (∀ l, l ∉ L → z l = 0) → ‖H z‖ ≤ M) →
    ‖pdL L H 0‖ ≤ M * (∏ i, (L.count i).factorial : ℕ) / R ^ L.length := by
  intro N
  induction N with
  | zero =>
    intro L hL H _ M hM
    have : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hL)
    subst this
    simpa [pdL] using hM 0 (by simpa using hR.le) (fun _ _ => rfl)
  | succ N ih =>
    intro L hL H hH M hM
    rcases L with _ | ⟨l, T⟩
    · simpa [pdL] using hM 0 (by simpa using hR.le) (fun _ _ => rfl)
    set L := l :: T with hLd
    set n := L.count l with hn
    have hn1 : 1 ≤ n := List.count_pos_iff.mpr (by simp [hLd])
    set L' := L.filter (fun j => ¬ j = l) with hL'
    have hp : L.Perm (L' ++ List.replicate n l) := perm_count l L
    have hlen : L.length = L'.length + n := by
      rw [hp.length_eq, List.length_append, List.length_replicate]
    have h0 : (0 : ι → ℂ) ∈ Metric.ball (0 : ι → ℂ) 1 := Metric.mem_ball_self one_pos
    rw [pdL_perm hp hH h0, pdL_append]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR.le) (fun _ _ => rfl))
    have hbd : ∀ z : ι → ℂ, ‖z‖ ≤ R → (∀ i, i ∉ L' → z i = 0) →
        ‖pdL (List.replicate n l) H z‖ ≤ n.factorial * M / R ^ n := by
      intro z hz hz0
      have hzl : z l = 0 := hz0 l (by simp [hL'])
      have hnorm : ∀ s : ℂ, ‖s‖ ≤ R → ‖z + s • (Pi.single l 1 : ι → ℂ)‖ ≤ R := by
        intro s hs
        refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun i => ?_
        by_cases hi : i = l
        · subst hi; simpa [hzl] using hs
        · simpa [Pi.single_eq_of_ne hi] using (norm_le_pi_norm z i).trans hz
      have hmem : ∀ s : ℂ, ‖s‖ ≤ R → z + s • (Pi.single l 1 : ι → ℂ) ∈ Metric.ball (0 : ι → ℂ) 1 :=
        fun s hs => by rw [mem_ball_zero_iff]; exact (hnorm s hs).trans_lt hR1
      have h1 := pdL_rep hH l z n 0 (hmem 0 (by simpa using hR.le))
      rw [zero_smul, add_zero] at h1
      rw [← h1]
      refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR ?_ ?_
      · refine DifferentiableOn.diffContOnCl_ball (U := {t : ℂ | z + t • (Pi.single l 1 : ι → ℂ) ∈ Metric.ball (0 : ι → ℂ) 1}) ?_ ?_
        · intro s hs
          exact (LINE (hH _ hs).differentiableAt).differentiableAt.differentiableWithinAt
        · intro s hs
          exact hmem s (by simpa using hs)
      · intro s hs
        have hs' : ‖s‖ = R := by simpa using hs
        refine hM _ (hnorm s hs'.le) fun i hi => ?_
        have hil : i ≠ l := fun h => hi (by rw [h, hLd]; simp)
        have hi' : i ∉ L' := fun h => hi (List.mem_of_mem_filter h)
        simp [Pi.single_eq_of_ne hil, hz0 i hi']
    have h2 := ih L' (by omega) (pdL_an (List.replicate n l) hH) hbd
    refine h2.trans (le_of_eq ?_)
    have hpc := prod_count l L
    rw [← hn, ← hL'] at hpc
    rw [hpc, hlen, pow_add]
    push_cast
    field_simp

lemma sum_cons {α : Type*} [AddCommMonoid α] (k : ℕ) (f : (Fin (k + 1) → ι) → α) :
    ∑ a, f a = ∑ l : ι, ∑ a : Fin k → ι, f (Fin.cons l a) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => ι)) _ _ (fun p => rfl)).symm

lemma ofFn_cons' {k : ℕ} (l : ι) (a : Fin k → ι) :
    List.ofFn (Fin.cons l a : Fin (k + 1) → ι) = l :: List.ofFn a := by
  rw [List.ofFn_succ]; simp

lemma sum_fact (k : ℕ) : ∑ a : Fin k → ι, ∏ i, ((List.ofFn a).count i).factorial =
    ∏ j ∈ Finset.range k, (Fintype.card ι + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_cons, Finset.sum_comm, Finset.prod_range_succ, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ l, ∏ i, ((List.ofFn (Fin.cons l a : Fin (k + 1) → ι)).count i).factorial =
        ((List.ofFn a).count l + 1) * ∏ i, ((List.ofFn a).count i).factorial := by
      intro l
      have h2 : ∀ i, ((List.ofFn (Fin.cons l a : Fin (k + 1) → ι)).count i).factorial =
          (if i = l then (List.ofFn a).count l + 1 else 1) * ((List.ofFn a).count i).factorial := by
        intro i
        rw [ofFn_cons', List.count_cons]
        by_cases hi : i = l
        · subst hi; simp [Nat.factorial_succ]
        · simp [hi, Ne.symm hi]
      rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib]
      simp
    rw [Finset.sum_congr rfl fun l _ => h1 l, ← Finset.sum_mul, Finset.sum_add_distrib]
    have h3 : ∑ l, (List.ofFn a).count l = k := by
      have := Multiset.sum_count_eq_card (s := Finset.univ) (m := (↑(List.ofFn a) : Multiset ι))
        (fun _ _ => Finset.mem_univ _)
      simpa using this
    rw [h3]
    simp
    ring

lemma sum_ratio {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) (N : ℕ) :
    Summable (fun k : ℕ => τ ^ k / k.factorial * ((∏ j ∈ Finset.range k, (N + j) : ℕ) : ℝ)) := by
  refine summable_of_ratio_norm_eventually_le (r := (τ + 1) / 2) (by linarith) ?_
  have hd : 0 < (τ + 1) / 2 - τ := by linarith
  obtain ⟨k0, hk0⟩ := exists_nat_ge (τ * N / ((τ + 1) / 2 - τ))
  filter_upwards [eventually_ge_atTop k0] with k hk
  have hk' : τ * N ≤ k * ((τ + 1) / 2 - τ) := by
    rw [← div_le_iff₀ hd]; exact hk0.trans (by exact_mod_cast hk)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  push_cast
  have hkp : (0 : ℝ) < k + 1 := by positivity
  have h3 : τ * (N + k) / (k + 1) ≤ (τ + 1) / 2 := by
    rw [div_le_iff₀ hkp]; nlinarith
  have h4 : 0 ≤ τ ^ k / (k.factorial : ℝ) * ∏ j ∈ Finset.range k, ((N : ℝ) + j) := by positivity
  calc τ ^ k * τ / ((k + 1) * (k.factorial : ℝ)) * ((∏ j ∈ Finset.range k, ((N : ℝ) + j)) * (N + k))
      = (τ * (N + k) / (k + 1)) * (τ ^ k / (k.factorial : ℝ) * ∏ j ∈ Finset.range k, ((N : ℝ) + j)) := by
        field_simp
    _ ≤ _ := by gcongr

lemma fderiv_words (K : (ι → ℂ) → F) (z v : ι → ℂ) : fderiv ℂ K z v = ∑ l, v l • pd l K z := by
  have h1 : v = ∑ l, v l • (Pi.single l (1 : ℂ) : ι → ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; rfl

lemma ITL [CompleteSpace F] {G : (ι → ℂ) → F} (h : AnalyticOnNhd ℂ G (Metric.ball 0 1)) (v : ι → ℂ) (k : ℕ) :
    ∀ t : ℂ, 0 + t • v ∈ Metric.ball (0 : ι → ℂ) 1 →
      iteratedDeriv k (fun s : ℂ => G (0 + s • v)) t =
        ∑ a : Fin k → ι, (∏ j, v (a j)) • pdL (List.ofFn a) G (0 + t • v) := by
  induction k with
  | zero => intro t _; rw [iteratedDeriv_zero]; simp [pdL]
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv k (fun s : ℂ => G (0 + s • v)) =ᶠ[𝓝 t]
        fun s => ∑ a : Fin k → ι, (∏ j, v (a j)) • pdL (List.ofFn a) G (0 + s • v) :=
      Filter.eventuallyEq_of_mem ((isOpen_line 0 _).mem_nhds ht) ih
    have h2 : HasDerivAt (fun s => ∑ a : Fin k → ι, (∏ j, v (a j)) • pdL (List.ofFn a) G (0 + s • v))
        (∑ a : Fin k → ι, (∏ j, v (a j)) • fderiv ℂ (pdL (List.ofFn a) G) (0 + t • v) v) t :=
      HasDerivAt.fun_sum fun a _ => (LINE (pdL_an _ h _ ht).differentiableAt).const_smul _
    rw [h1.deriv_eq, h2.deriv, sum_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fderiv_words, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ofFn_cons', pdL_cons, Fin.prod_univ_succ, smul_smul, mul_comm]
    simp

lemma Dw_pdL [CompleteSpace F] {g : (ι → ℝ) → F} {G : (ι → ℂ) → F}
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1)) (h : ∀ x : ι → ℝ, ‖x‖ < 1 → G (cx x) = g x) (k : ℕ) :
    ∀ (a : Fin k → ι) (x : ι → ℝ), ‖x‖ < 1 → Dw g k a x = pdL (List.ofFn a) G (cx x) := by
  have hmem : ∀ x : ι → ℝ, ‖x‖ < 1 → cx x ∈ Metric.ball (0 : ι → ℂ) 1 := fun x hx => by
    rw [mem_ball_zero_iff, norm_cx]; exact hx
  have hnh : ∀ x : ι → ℝ, ‖x‖ < 1 → ∀ᶠ y in 𝓝 x, ‖y‖ < 1 := fun x hx =>
    (isOpen_lt continuous_norm continuous_const).mem_nhds hx
  have hg : ∀ x : ι → ℝ, ‖x‖ < 1 → ContDiffAt ℝ ∞ g x := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ (fun y => G (cx y)) x :=
      ((hG _ (hmem x hx)).contDiffAt.restrict_scalars ℝ).comp x
        (cx : (ι → ℝ) →L[ℝ] (ι → ℂ)).contDiff.contDiffAt
    exact h1.congr_of_eventuallyEq ((hnh x hx).mono fun y hy => (h y hy).symm)
  induction k with
  | zero =>
    intro a x hx
    unfold Dw
    rw [iteratedFDeriv_zero_apply, ← h x hx]; simp [pdL]
  | succ k ih =>
    intro a x hx
    rw [← Fin.cons_self_tail a, ← Dw_fderiv (hg x hx), ofFn_cons', pdL_cons]
    have h1 : Dw g k (Fin.tail a) =ᶠ[𝓝 x] fun y => pdL (List.ofFn (Fin.tail a)) G (cx y) :=
      (hnh x hx).mono fun y hy => ih _ y hy
    have h2 : HasFDerivAt (fun y => pdL (List.ofFn (Fin.tail a)) G (cx y)) _ x :=
      ((pdL_an _ hG _ (hmem x hx)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x cx.hasFDerivAt
    rw [h1.fderiv_eq, h2.fderiv]
    show fderiv ℂ _ (cx x) (cx (Pi.single (a 0) 1)) = _
    rw [cx_single]; rfl

theorem TR2 [CompleteSpace F] {g : (ι → ℝ) → F} {G : (ι → ℂ) → F}
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1)) (h : ∀ x : ι → ℝ, ‖x‖ < 1 → G (cx x) = g x) : TR g := by
  intro x hx
  set t := ‖x‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg x
  set R := (t + 1) / 2 with hRd
  have hR : 0 < R := by positivity
  have hR1 : R < 1 := by linarith
  have htR : t < R := by linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ι → ℂ) R).exists_bound_of_continuousOn
    (f := G) (fun z hz => (hG z (Metric.closedBall_subset_ball hR1 hz)).continuousAt.continuousWithinAt)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hR.le))
  have hD : ∀ (k : ℕ) (a : Fin k → ι), Dw g k a 0 = pdL (List.ofFn a) G 0 := fun k a => by
    have := Dw_pdL hG h k a 0 (by simp)
    rwa [map_zero] at this
  set τ := t / R with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ < 1 := (div_lt_one hR).mpr htR
  clear_value τ R
  have hbd : ∀ a : Σ n : ℕ, Fin n → ι, ‖Tm g x a‖ ≤
      M * (τ ^ a.1 / a.1.factorial * ((∏ i, ((List.ofFn a.2).count i).factorial : ℕ) : ℝ)) := by
    rintro ⟨k, a⟩
    have h1 := CAU hR hR1 _ (List.ofFn a) le_rfl hG (M := M) (fun z hz _ => hM z (by simpa using hz))
    rw [← hD, List.length_ofFn] at h1
    have h2 : ‖∏ j, x (a j)‖ ≤ t ^ k := by
      rw [norm_prod]
      refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm x (a j)).trans ?_
      simp [ht]
    show ‖((∏ j, x (a j)) / (k.factorial : ℝ)) • Dw g k a 0‖ ≤ _
    rw [norm_smul, norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (k.factorial : ℝ))]
    calc ‖∏ j, x (a j)‖ / (k.factorial : ℝ) * ‖Dw g k a 0‖
        ≤ t ^ k / (k.factorial : ℝ) * (M * ((∏ i, ((List.ofFn a).count i).factorial : ℕ) : ℝ) / R ^ k) := by
          gcongr
      _ = _ := by rw [hτ, div_pow]; field_simp
  have hsb : Summable (fun a : Σ n : ℕ, Fin n → ι =>
      M * (τ ^ a.1 / a.1.factorial * ((∏ i, ((List.ofFn a.2).count i).factorial : ℕ) : ℝ))) := by
    refine Summable.mul_left _ ?_
    refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr ⟨fun k => (hasSum_fintype _).summable, ?_⟩
    refine (sum_ratio hτ0 hτ1 (Fintype.card ι)).congr fun k => ?_
    rw [tsum_fintype]
    show _ = ∑ a : Fin k → ι, τ ^ k / (k.factorial : ℝ) * ((∏ i, ((List.ofFn a).count i).factorial : ℕ) : ℝ)
    rw [← Finset.mul_sum, ← sum_fact, Nat.cast_sum]
  have hs : Summable (fun a => ‖Tm g x a‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsb
  refine ⟨hs, ?_⟩
  have hs' := hs.of_norm.hasSum
  have h2 := hs'.sigma (fun k => hasSum_fintype (fun a : Fin k → ι => Tm g x ⟨k, a⟩))
  -- the line
  have hcm : ∀ s ∈ Metric.ball (0 : ℂ) (1 / R), 0 + s • cx x ∈ Metric.ball (0 : ι → ℂ) 1 := by
    intro s hs
    have hs1 : ‖s‖ < 1 / R := by simpa using hs
    rw [zero_add, mem_ball_zero_iff, norm_smul, norm_cx]
    calc ‖s‖ * ‖x‖ ≤ 1 / R * t := by gcongr
      _ = τ := by rw [hτ]; ring
      _ < 1 := hτ1
  have h1R : 1 < 1 / R := by rw [lt_div_iff₀ hR]; linarith
  have h3 := Complex.hasSum_taylorSeries_on_ball (f := fun s : ℂ => G (0 + s • cx x)) (c := 0) (r := 1 / R)
    (fun s hs => (LINE (hG _ (hcm s hs)).differentiableAt).differentiableAt.differentiableWithinAt)
    (z := 1) (by simpa using h1R)
  have h4 : G (0 + (1 : ℂ) • cx x) = g x := by rw [one_smul, zero_add]; exact h x hx
  rw [h4] at h3
  have h5 : ∑' a, Tm g x a = g x := by
    refine h2.unique ?_
    convert h3 using 2 with k
    rw [ITL hG (cx x) k 0 (by simp), sub_zero, one_pow, one_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    show ((∏ j, x (a j)) / (k.factorial : ℝ)) • Dw g k a 0 = _
    rw [hD, zero_smul, add_zero]
    have h6 : ∏ j, cx x (a j) = ((∏ j, x (a j) : ℝ) : ℂ) := by rw [Complex.ofReal_prod]; rfl
    rw [h6, Complex.coe_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul, smul_smul]
    congr 1; ring
  rw [← h5]; exact hs'

end TR2sec
end OMA374139

namespace OMA374139

open Set Filter Topology
open scoped ContDiff BigOperators

section scalar

noncomputable def tr (δ a : ℝ) : ℝ :=
  (Real.exp (Real.pi * a / (2 * δ)) - 1) / (Real.exp (Real.pi * a / (2 * δ)) + 1)
noncomputable def sr (δ x : ℝ) : ℝ := (2 * δ / Real.pi) * Real.log ((1 + x) / (1 - x))
noncomputable def tC (δ : ℝ) (a : ℂ) : ℂ :=
  (Complex.exp (Real.pi * a / (2 * δ)) - 1) / (Complex.exp (Real.pi * a / (2 * δ)) + 1)
noncomputable def sC (δ : ℝ) (x : ℂ) : ℂ := (2 * δ / Real.pi) * Complex.log ((1 + x) / (1 - x))

lemma tr_lt (δ a : ℝ) : |tr δ a| < 1 := by
  unfold tr
  have h := Real.exp_pos (Real.pi * a / (2 * δ))
  set e := Real.exp (Real.pi * a / (2 * δ))
  rw [abs_div, abs_of_pos (by linarith : 0 < e + 1), div_lt_one (by linarith), abs_lt]
  constructor <;> linarith

lemma sr_tr {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : sr δ (tr δ a) = a := by
  unfold sr tr
  have h := Real.exp_pos (Real.pi * a / (2 * δ))
  have h2 : (1 + (Real.exp (Real.pi * a / (2 * δ)) - 1) / (Real.exp (Real.pi * a / (2 * δ)) + 1)) /
      (1 - (Real.exp (Real.pi * a / (2 * δ)) - 1) / (Real.exp (Real.pi * a / (2 * δ)) + 1)) =
      Real.exp (Real.pi * a / (2 * δ)) := by
    set e := Real.exp (Real.pi * a / (2 * δ))
    have h1 : e + 1 ≠ 0 := by positivity
    have h3 : 1 - (e - 1) / (e + 1) = 2 / (e + 1) := by field_simp; ring
    rw [h3]; field_simp; ring
  rw [h2, Real.log_exp]
  have := Real.pi_pos.ne'
  field_simp

lemma tr_sr {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : |x| < 1) : tr δ (sr δ x) = x := by
  unfold sr tr
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have h3 : 0 < 1 - x := by linarith
  have h4 : 0 < (1 + x) / (1 - x) := div_pos (by linarith) h3
  have h5 : Real.pi * (2 * δ / Real.pi * Real.log ((1 + x) / (1 - x))) / (2 * δ) =
      Real.log ((1 + x) / (1 - x)) := by
    have := Real.pi_pos.ne'
    field_simp
  rw [h5, Real.exp_log h4]
  have h6 : (1 + x) / (1 - x) + 1 = 2 / (1 - x) := by field_simp; ring
  rw [h6]; field_simp; ring

lemma tC_cx (δ a : ℝ) : tC δ (a : ℂ) = (tr δ a : ℝ) := by
  unfold tC tr; push_cast; rfl

lemma sC_cx (δ : ℝ) {x : ℝ} (hx : |x| < 1) : sC δ (x : ℂ) = (sr δ x : ℝ) := by
  unfold sC sr
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have h4 : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  rw [Complex.ofReal_mul, Complex.ofReal_log h4.le]; push_cast; rfl

lemma re_exp_pos {δ : ℝ} (hδ : 0 < δ) {a : ℂ} (ha : |a.im| < δ) :
    0 < (Complex.exp (Real.pi * a / (2 * δ))).re := by
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 : (Real.pi * a / (2 * δ) : ℂ).im = Real.pi * a.im / (2 * δ) := by
    have : (Real.pi * a / (2 * δ) : ℂ) = ((Real.pi / (2 * δ) : ℝ) : ℂ) * a := by push_cast; ring
    rw [this, Complex.im_ofReal_mul]; ring
  rw [h1]
  obtain ⟨h2, h3⟩ := abs_lt.mp ha
  have hp := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

lemma tC_lt {δ : ℝ} (hδ : 0 < δ) {a : ℂ} (ha : |a.im| < δ) :
    ‖tC δ a‖ < 1 ∧ AnalyticAt ℂ (tC δ) a := by
  have h := re_exp_pos hδ ha
  have h1 : Complex.exp (Real.pi * a / (2 * δ)) + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  constructor
  · unfold tC
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h1)]
    set e := Complex.exp (Real.pi * a / (2 * δ))
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  · unfold tC
    have h2 : AnalyticAt ℂ (fun a : ℂ => Complex.exp (Real.pi * a / (2 * δ))) a := by
      refine AnalyticAt.cexp' ?_
      exact (analyticAt_const.fun_mul analyticAt_id).fun_div analyticAt_const (by
        have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
        simpa using this)
    exact (h2.fun_sub analyticAt_const).fun_div (h2.fun_add analyticAt_const) h1

lemma sC_lt {δ : ℝ} (hδ : 0 < δ) {x : ℂ} (hx : ‖x‖ < 1) :
    |(sC δ x).im| < δ ∧ AnalyticAt ℂ (sC δ) x := by
  have h1 : 1 - x ≠ 0 := fun h => by
    have : x = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hx; exact lt_irrefl _ hx
  have h2 : 0 < ((1 + x) / (1 - x)).re := by
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.mpr h1)
    have h3 : x.re ^ 2 + x.im ^ 2 < 1 := by
      have h4 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      rw [Complex.sq_norm, Complex.normSq_apply] at h4; nlinarith
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hp := Real.pi_pos
  constructor
  · unfold sC
    have h3 : (2 * δ / Real.pi * Complex.log ((1 + x) / (1 - x)) : ℂ) =
        ((2 * δ / Real.pi : ℝ) : ℂ) * Complex.log ((1 + x) / (1 - x)) := by push_cast; ring
    rw [h3, Complex.im_ofReal_mul, Complex.log_im, abs_mul, abs_of_pos (by positivity)]
    have h4 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2)
    calc 2 * δ / Real.pi * |((1 + x) / (1 - x)).arg| < 2 * δ / Real.pi * (Real.pi / 2) := by gcongr
      _ = δ := by field_simp
  · unfold sC
    refine analyticAt_const.fun_mul (AnalyticAt.clog ?_ (Or.inl h2))
    exact (analyticAt_const.fun_add analyticAt_id).fun_div (analyticAt_const.fun_sub analyticAt_id) h1

lemma tr_smooth (δ : ℝ) : ContDiff ℝ ω (tr δ) := by
  unfold tr
  have h : ContDiff ℝ ω (fun a => Real.exp (Real.pi * a / (2 * δ))) :=
    ((contDiff_const.mul contDiff_id).div_const _).exp
  exact (h.sub contDiff_const).div (h.add contDiff_const) fun a => by positivity

lemma sr_smooth (δ : ℝ) {x : ℝ} (hx : |x| < 1) : ContDiffAt ℝ ω (sr δ) x := by
  unfold sr
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have h3 : 1 - x ≠ 0 := by linarith
  have h4 : (1 + x) / (1 - x) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  refine contDiffAt_const.mul (ContDiffAt.log ?_ h4)
  exact (contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) h3

end scalar

section chart
variable {ι : Type*} [Fintype ι]

noncomputable def Gi (y : ι → ℝ) : ι → ℝ := (2 / (1 - ssq y)) • y

lemma ssq_G1 (a : ι → ℝ) : ssq (G1 a) = (Qr a - 1) / (Qr a + 1) := by
  unfold G1
  rw [ssq_smul]
  have h1 := Qr_sq a
  have h2 := one_le_Qr a
  have h3 : ssq a = (Qr a - 1) * (Qr a + 1) := by linarith
  rw [h3]
  have : Qr a + 1 ≠ 0 := by positivity
  rw [add_comm 1 (Qr a)]
  field_simp

lemma ssq_G1_lt (a : ι → ℝ) : ssq (G1 a) < 1 := by
  have h2 := one_le_Qr a
  rw [ssq_G1, div_lt_one (by linarith)]; linarith

lemma Gi_G1 (a : ι → ℝ) : Gi (G1 a) = a := by
  have h2 := one_le_Qr a
  have h3 : Qr a + 1 ≠ 0 := by positivity
  have h4 : 1 - ssq (G1 a) = 2 / (Qr a + 1) := by rw [ssq_G1]; field_simp; ring
  unfold Gi
  rw [h4]; unfold G1; rw [smul_smul, add_comm 1 (Qr a)]
  have : 2 / (2 / (Qr a + 1)) * (Qr a + 1)⁻¹ = 1 := by field_simp
  rw [this, one_smul]

lemma G1_Gi {y : ι → ℝ} (hy : ssq y < 1) : G1 (Gi y) = y := by
  have h0 := ssq_nonneg y
  have h1 : 0 < 1 - ssq y := by linarith
  have h2 : Qr (Gi y) = (1 + ssq y) / (1 - ssq y) := by
    unfold Qr Gi
    rw [ssq_smul]
    have h3 : 1 + (2 / (1 - ssq y)) ^ 2 * ssq y = ((1 + ssq y) / (1 - ssq y)) ^ 2 := by
      field_simp; ring
    rw [h3, Real.sqrt_sq (by positivity)]
  unfold G1
  rw [h2]
  unfold Gi
  rw [smul_smul]
  have h4 : 1 + (1 + ssq y) / (1 - ssq y) = 2 / (1 - ssq y) := by field_simp; ring
  have : (1 + (1 + ssq y) / (1 - ssq y))⁻¹ * (2 / (1 - ssq y)) = 1 := by
    rw [h4]; exact inv_mul_cancel₀ (by positivity)
  rw [this, one_smul]

lemma ssq_an : ContDiff ℝ ω (ssq : (ι → ℝ) → ℝ) := by unfold ssq; fun_prop

lemma G1_an : ContDiff ℝ ω (G1 : (ι → ℝ) → (ι → ℝ)) := by
  have h1 : ContDiff ℝ ω (Qr : (ι → ℝ) → ℝ) := by
    unfold Qr
    exact (contDiff_const.add ssq_an).sqrt fun a => by linarith [ssq_nonneg a]
  unfold G1
  exact ((contDiff_const.add h1).inv fun a => by linarith [one_le_Qr a]).smul contDiff_id

lemma Gi_an {y : ι → ℝ} (hy : ssq y < 1) : ContDiffAt ℝ ω (Gi : (ι → ℝ) → (ι → ℝ)) y := by
  unfold Gi
  exact (contDiffAt_const.div (contDiffAt_const.sub ssq_an.contDiffAt) (by linarith)).smul contDiffAt_id

/-- the polydisc chart -/
noncomputable def TH (z0 : ι → ℝ) (ρ δ : ℝ) (p : ι → ℝ) : ι → ℝ :=
  fun j => tr δ (Gi (ρ⁻¹ • (p - z0)) j)
noncomputable def THi (z0 : ι → ℝ) (ρ δ : ℝ) (x : ι → ℝ) : ι → ℝ := Gm z0 ρ (fun j => sr δ (x j))
def THs (z0 : ι → ℝ) (ρ : ℝ) : Set (ι → ℝ) := {p | ssq (ρ⁻¹ • (p - z0)) < 1}

lemma TH_mem (z0 : ι → ℝ) (ρ δ : ℝ) (p : ι → ℝ) (j : ι) : |TH z0 ρ δ p j| < 1 := tr_lt _ _

lemma THi_mem (z0 : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) (x : ι → ℝ) : THi z0 ρ δ x ∈ THs z0 ρ := by
  show ssq (ρ⁻¹ • (z0 + ρ • G1 _ - z0)) < 1
  rw [add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
  exact ssq_G1_lt _

lemma THs_sub (z0 : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) : THs z0 ρ ⊆ Metric.ball z0 ρ := by
  intro p hp
  have h1 : ‖ρ⁻¹ • (p - z0)‖ < 1 := norm_lt_of_ssq one_pos (by rw [one_pow]; exact hp)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ, mul_one] at h1
  rwa [mem_ball_iff_norm]

lemma THs_center (z0 : ι → ℝ) (ρ : ℝ) : z0 ∈ THs z0 ρ := by
  show ssq (ρ⁻¹ • (z0 - z0)) < 1
  simp [ssq]

lemma TH_center (z0 : ι → ℝ) (ρ δ : ℝ) : TH z0 ρ δ z0 = 0 := by
  funext j; simp [TH, Gi, tr]

lemma THs_open (z0 : ι → ℝ) (ρ : ℝ) : IsOpen (THs z0 ρ) := by
  refine isOpen_lt ?_ continuous_const
  exact (ssq_an (ι := ι)).continuous.comp (by fun_prop)

lemma THi_TH (z0 : ι → ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {p : ι → ℝ} (hp : p ∈ THs z0 ρ) :
    THi z0 ρ δ (TH z0 ρ δ p) = p := by
  unfold THi TH
  simp only [sr_tr hδ]
  unfold Gm
  rw [G1_Gi hp, smul_inv_smul₀ hρ.ne', add_sub_cancel]

lemma TH_THi (z0 : ι → ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {x : ι → ℝ} (hx : ∀ j, |x j| < 1) :
    TH z0 ρ δ (THi z0 ρ δ x) = x := by
  unfold THi TH Gm
  rw [add_sub_cancel_left, inv_smul_smul₀ hρ.ne', Gi_G1]
  funext j
  exact tr_sr hδ (hx j)

lemma TH_an (z0 : ι → ℝ) (ρ δ : ℝ) {p : ι → ℝ} (hp : p ∈ THs z0 ρ) : ContDiffAt ℝ ω (TH z0 ρ δ) p := by
  have h0 : ContDiffAt ℝ ω (fun p : ι → ℝ => ρ⁻¹ • (p - z0)) p := by fun_prop
  have h1 : ContDiffAt ℝ ω (fun p : ι → ℝ => Gi (ρ⁻¹ • (p - z0))) p :=
    ContDiffAt.comp (g := Gi) p (Gi_an hp) h0
  refine contDiffAt_pi.mpr fun j => ?_
  exact (tr_smooth δ).contDiffAt.comp p (contDiffAt_pi.mp h1 j)

lemma THi_an (z0 : ι → ℝ) (ρ δ : ℝ) {x : ι → ℝ} (hx : ∀ j, |x j| < 1) :
    ContDiffAt ℝ ω (THi z0 ρ δ) x := by
  have h1 : ContDiffAt ℝ ω (fun x : ι → ℝ => fun j => sr δ (x j)) x :=
    contDiffAt_pi.mpr fun j =>
      ContDiffAt.comp (g := sr δ) (f := fun x : ι → ℝ => x j) x (sr_smooth δ (hx j)) (contDiffAt_apply ℝ ℝ j x)
  have h2 : ContDiff ℝ ω (Gm z0 ρ) := by
    unfold Gm; exact contDiff_const.add (G1_an.const_smul ρ)
  exact h2.contDiffAt.comp x h1

/-- pullbacks between the tube and the polydisc -/
lemma EXT_of_disc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {δ : ℝ} (hδ : 0 < δ)
    {z0 : ι → ℝ} {ρ : ℝ} {u : (ι → ℝ) → F} {G : (ι → ℂ) → F} (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1))
    (h : ∀ x : ι → ℝ, ‖x‖ < 1 → G (cx x) = u (THi z0 ρ δ x)) :
    Ext (fun a => u (Gm z0 ρ a)) {w : ι → ℂ | ‖imP w‖ < δ} := by
  have him : ∀ w : ι → ℂ, ‖imP w‖ < δ → ∀ j, |(w j).im| < δ := fun w hw j =>
    (norm_le_pi_norm (imP w) j).trans_lt hw
  refine ⟨fun w => G (fun j => tC δ (w j)), fun w hw => ?_, fun a _ => ?_⟩
  · refine AnalyticAt.comp' (hG _ ?_) (analyticAt_pi_iff.mpr fun j => ?_)
    · rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
      exact fun j => (tC_lt hδ (him w hw j)).1
    · exact AnalyticAt.comp' (f := fun w : ι → ℂ => w j) (tC_lt hδ (him w hw j)).2
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt w)
  · have h1 : (fun j => tC δ (cx a j)) = cx (fun j => tr δ (a j)) := funext fun j => tC_cx δ (a j)
    show G (fun j => tC δ (cx a j)) = _
    rw [h1, h _ ((pi_norm_lt_iff one_pos).mpr fun j => tr_lt δ (a j))]
    unfold THi
    simp only [sr_tr hδ]

lemma DISC_of_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {δ : ℝ} (hδ : 0 < δ)
    {z0 : ι → ℝ} {ρ : ℝ} {u : (ι → ℝ) → F}
    (h : Ext (fun a => u (Gm z0 ρ a)) {w : ι → ℂ | ‖imP w‖ < δ}) :
    ∃ G : (ι → ℂ) → F, AnalyticOnNhd ℂ G (Metric.ball 0 1) ∧
      ∀ x : ι → ℝ, ‖x‖ < 1 → G (cx x) = u (THi z0 ρ δ x) := by
  obtain ⟨g, hg, hgu⟩ := h
  have hj : ∀ w : ι → ℂ, ‖w‖ < 1 → ∀ j, ‖w j‖ < 1 := fun w hw j => (norm_le_pi_norm w j).trans_lt hw
  refine ⟨fun w => g (fun j => sC δ (w j)), fun w hw => ?_, fun x hx => ?_⟩
  · have hw' : ‖w‖ < 1 := by simpa using hw
    refine AnalyticAt.comp' (hg _ ?_) (analyticAt_pi_iff.mpr fun j => ?_)
    · show ‖imP _‖ < δ
      rw [pi_norm_lt_iff hδ]
      exact fun j => (sC_lt hδ (hj w hw' j)).1
    · exact AnalyticAt.comp' (f := fun w : ι → ℂ => w j) (sC_lt hδ (hj w hw' j)).2
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt w)
  · have h1 : (fun j => sC δ (cx x j)) = cx (fun j => sr δ (x j)) :=
      funext fun j => sC_cx δ ((norm_le_pi_norm x j).trans_lt hx)
    show g (fun j => sC δ (cx x j)) = _
    rw [h1, hgu _ (by show ‖imP (cx _)‖ < δ; rw [imP_cx, norm_zero]; exact hδ)]
    rfl

end chart
end OMA374139

namespace OMA374139

open Set Filter Topology Manifold
open scoped ContDiff BigOperators
open OMA.S_mo_374139

section final
variable {d r : ℕ}

/-- real coordinates -/
noncomputable def PhiL (d : ℕ) : Coordinates d ≃ₗ[ℝ] (RealIndex d → ℝ) where
  toFun z j := realCoordinate z j
  map_add' z w := by
    funext j; unfold realCoordinate; by_cases h : j.2 = 0 <;> simp [h]
  map_smul' c z := by
    funext j; unfold realCoordinate; by_cases h : j.2 = 0 <;> simp [h]
  invFun x := WithLp.toLp 2 (fun j => (x (j, 0) : ℂ) + (x (j, 1) : ℂ) * Complex.I)
  left_inv z := by
    ext j; simp [realCoordinate, Complex.re_add_im]
  right_inv x := by
    funext ⟨j, l⟩
    fin_cases l <;> simp [realCoordinate]

noncomputable def Phi (d : ℕ) : Coordinates d ≃L[ℝ] (RealIndex d → ℝ) := (PhiL d).toContinuousLinearEquiv

lemma Phi_apply (z : Coordinates d) (j : RealIndex d) : Phi d z j = realCoordinate z j := rfl

lemma Phi_basis (j : RealIndex d) : Phi d (realBasisVector j) = Pi.single j 1 := by
  funext l
  rw [Phi_apply]
  obtain ⟨j1, j2⟩ := j
  obtain ⟨l1, l2⟩ := l
  unfold realCoordinate realBasisVector
  by_cases h : l1 = j1
  · subst h
    fin_cases j2 <;> fin_cases l2 <;> simp [Pi.single_apply]
  · have h2 : ((l1, l2) : RealIndex d) ≠ (j1, j2) := fun h3 => h (Prod.ext_iff.mp h3).1
    rw [Pi.single_eq_of_ne h2]
    simp [h]

lemma Phi_symm_single (j : RealIndex d) : (Phi d).symm (Pi.single j 1) = realBasisVector j := by
  rw [← Phi_basis, ContinuousLinearEquiv.symm_apply_apply]

lemma JET (f : Coordinates d → Coordinates r) (k : ℕ) (a : Fin k → RealIndex d) (z : Coordinates d) :
    iteratedFDeriv ℝ k f z (fun l => realBasisVector (a l)) =
      Dw (fun y => f ((Phi d).symm y)) k a (Phi d z) := by
  unfold Dw
  have h := (Phi d).symm.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := Phi d z) (mem_univ _) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  have h2 := congrArg (fun T => T (fun i => Pi.single (a i) 1)) h
  refine Eq.trans ?_ h2.symm
  show _ = iteratedFDeriv ℝ k f z (fun i => (Phi d).symm (Pi.single (a i) 1))
  congr 1
  funext l
  exact (Phi_symm_single _).symm

lemma TAY (f : Coordinates d → Coordinates r) (z : Coordinates d) (a : Σ n : ℕ, Fin n → RealIndex d) :
    taylorTerm f 0 z a = Tm (fun y => f ((Phi d).symm y)) (Phi d z) a := by
  unfold taylorTerm Tm
  rw [JET, sub_zero, map_zero]
  rfl

def Cube (d : ℕ) : Set (Coordinates d) := {z | ∀ j, |realCoordinate z j| < 1}

lemma cube_iff (z : Coordinates d) : z ∈ Cube d ↔ ‖Phi d z‖ < 1 := by
  rw [pi_norm_lt_iff one_pos]; rfl

lemma TAYR (f : Coordinates d → Coordinates r) :
    TaylorRepresentsOn f 0 (Cube d) ↔ TR (fun y => f ((Phi d).symm y)) := by
  constructor
  · intro h x hx
    have h1 := h ((Phi d).symm x) ((cube_iff _).mpr (by rwa [ContinuousLinearEquiv.apply_symm_apply]))
    simp only [TAY, ContinuousLinearEquiv.apply_symm_apply] at h1
    exact h1
  · intro h z hz
    have h1 := h (Phi d z) ((cube_iff z).mp hz)
    simp only [TAY]
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    have e : (fun y => f ((Phi d).symm y)) (Phi d z) = f z := by
      show f ((Phi d).symm (Phi d z)) = f z
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [e] at h2
    exact h2

/-- the second chart -/
noncomputable def Th2 (z0 : RealIndex d → ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    OpenPartialHomeomorph (Coordinates d) (Coordinates d) where
  toFun z := (Phi d).symm (TH z0 ρ δ (Phi d z))
  invFun z := (Phi d).symm (THi z0 ρ δ (Phi d z))
  source := Phi d ⁻¹' THs z0 ρ
  target := Cube d
  map_source' z _ j := by
    show |Phi d ((Phi d).symm (TH z0 ρ δ (Phi d z))) j| < 1
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact TH_mem _ _ _ _ _
  map_target' z _ := by
    show Phi d ((Phi d).symm (THi z0 ρ δ (Phi d z))) ∈ THs z0 ρ
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact THi_mem z0 hρ δ _
  left_inv' z hz := by
    show (Phi d).symm (THi z0 ρ δ (Phi d ((Phi d).symm _))) = z
    rw [ContinuousLinearEquiv.apply_symm_apply, THi_TH z0 hρ hδ hz, ContinuousLinearEquiv.symm_apply_apply]
  right_inv' z hz := by
    show (Phi d).symm (TH z0 ρ δ (Phi d ((Phi d).symm _))) = z
    rw [ContinuousLinearEquiv.apply_symm_apply, TH_THi z0 hρ hδ (x := Phi d z) hz, ContinuousLinearEquiv.symm_apply_apply]
  open_source := (THs_open z0 ρ).preimage (Phi d).continuous
  open_target := by
    have : Cube d = Phi d ⁻¹' {x | ‖x‖ < 1} := by ext z; exact cube_iff z
    rw [this]
    exact (isOpen_lt continuous_norm continuous_const).preimage (Phi d).continuous
  continuousOn_toFun := fun z hz => by
    have h1 : ContinuousAt (TH z0 ρ δ) (Phi d z) := (TH_an z0 ρ δ hz).continuousAt
    exact ((Phi d).symm.continuous.continuousAt.comp
      (h1.comp (Phi d).continuous.continuousAt)).continuousWithinAt
  continuousOn_invFun := fun z hz => by
    have h1 : ContinuousAt (THi z0 ρ δ) (Phi d z) := (THi_an z0 ρ δ hz).continuousAt
    exact ((Phi d).symm.continuous.continuousAt.comp
      (h1.comp (Phi d).continuous.continuousAt)).continuousWithinAt

lemma Th2_an (z0 : RealIndex d → ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ContDiffOn ℝ ω (Th2 z0 hρ hδ) (Th2 z0 hρ hδ).source := fun z hz => by
  have h1 : ContDiffAt ℝ ω (TH z0 ρ δ) (Phi d z) := TH_an z0 ρ δ hz
  have h2 : ContDiffAt ℝ ω (fun z => TH z0 ρ δ (Phi d z)) z := h1.comp z (Phi d).contDiff.contDiffAt
  exact ((Phi d).symm.contDiff.contDiffAt.comp z h2).contDiffWithinAt

lemma Th2_symm_an (z0 : RealIndex d → ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ContDiffOn ℝ ω (Th2 z0 hρ hδ).symm (Th2 z0 hρ hδ).target := fun z hz => by
  have h1 : ContDiffAt ℝ ω (THi z0 ρ δ) (Phi d z) := THi_an z0 ρ δ hz
  have h2 : ContDiffAt ℝ ω (fun z => THi z0 ρ δ (Phi d z)) z := h1.comp z (Phi d).contDiff.contDiffAt
  exact ((Phi d).symm.contDiff.contDiffAt.comp z h2).contDiffWithinAt

end final
end OMA374139

namespace OMA374139

open Set Filter Topology Manifold
open scoped ContDiff BigOperators
open OMA.S_mo_374139

universe u v

section final2
variable {d r : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates d) X]
  [IsManifold (realModel d) ω X] {ι : Type v}

omit [ChartedSpace (Coordinates d) X] [IsManifold (realModel d) ω X] in
lemma ls_apply (E : Core X r ι) (i : ι) (s : ∀ x, E.Fiber x) (x : X) :
    localSection E i s x = E.coordChange (E.indexAt x) i x (s x) := by
  unfold localSection
  rw [VectorBundleCore.localTriv_apply]

omit [ChartedSpace (Coordinates d) X] [IsManifold (realModel d) ω X] in
lemma ls_zero (E : Core X r ι) (i : ι) (s : ∀ x, E.Fiber x) (x : X) (h : s x = 0) :
    localSection E i s x = 0 := by
  rw [ls_apply, h]; exact map_zero (E.coordChange (E.indexAt x) i x)

omit [ChartedSpace (Coordinates d) X] [IsManifold (realModel d) ω X] in
lemma ls_sub (E : Core X r ι) (i : ι) (a t s : ∀ x, E.Fiber x) (x : X) (h : a x + t x = s x) :
    localSection E i a x = localSection E i s x - localSection E i t x := by
  rw [ls_apply, ls_apply, ls_apply, ← h]
  exact eq_sub_of_add_eq (map_add (E.coordChange (E.indexAt x) i x) (a x) (t x)).symm

/-- local expression of a section in real coordinates -/
noncomputable def us (E : Core X r ι) (i : ι) (x : X) (s : ∀ x, E.Fiber x) (y : RealIndex d → ℝ) :
    Coordinates r :=
  localSection E i s ((chartAt (Coordinates d) x).symm ((Phi d).symm y))

lemma us_smooth (E : Core X r ι) (i : ι) (x : X) (s : SmoothSection (d := d) E)
    {S : Set (RealIndex d → ℝ)}
    (hS : ∀ y ∈ S, (Phi d).symm y ∈
      (chartAt (Coordinates d) x) '' ((chartAt (Coordinates d) x).source ∩ E.baseSet i)) :
    ContDiffOn ℝ ∞ (us E i x s.val) S := by
  set ch := chartAt (Coordinates d) x with hch
  have hman : IsManifold (realModel d) ∞ X := IsManifold.of_le (n := ω) le_top
  have h1 : ContMDiffOn (realModel d) (realModel d) ∞ ch.symm ch.target := contMDiffOn_chart_symm
  have h2 : ContMDiffOn (realModel d) (realModel r) ∞ (fun z => localSection E i s.val (ch.symm z))
      (ch '' (ch.source ∩ E.baseSet i)) := by
    refine (s.2 i).comp (h1.mono ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩; exact ch.map_source hq.1
    · rintro _ ⟨q, hq, rfl⟩
      show ch.symm (ch q) ∈ E.baseSet i
      rw [ch.left_inv hq.1]; exact hq.2
  have h3 := contMDiffOn_iff_contDiffOn.mp h2
  exact h3.comp (Phi d).symm.contDiff.contDiffOn hS

lemma Ext_sub {ι' F : Type*} [Fintype ι'] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {W W' : (ι' → ℝ) → F} {S : Set (ι' → ℂ)} (h : Ext W S) (h' : Ext W' S) :
    Ext (fun a => W a - W' a) S := by
  obtain ⟨g, hg, hgW⟩ := h
  obtain ⟨g', hg', hgW'⟩ := h'
  exact ⟨fun w => g w - g' w, fun w hw => (hg w hw).fun_sub (hg' w hw), fun a ha => by
    show g (cx a) - g' (cx a) = _
    rw [hgW a ha, hgW' a ha]⟩

/-- continuation for the operator L near a point -/
lemma LOCAL (E : Core X r ι) (L : SmoothSection (d := d) E → SmoothSection (d := d) E)
    (hL : HasAnalyticEllipticExpression E L) (x : X) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
      (∀ y ∈ Metric.ball (Phi d (chartAt (Coordinates d) x x)) ρ, (Phi d).symm y ∈
        (chartAt (Coordinates d) x) '' ((chartAt (Coordinates d) x).source ∩ E.baseSet (E.indexAt x))) ∧
      ∀ s : SmoothSection (d := d) E,
        Ext (fun a => us E (E.indexAt x) x (L s).val (Gm (Phi d (chartAt (Coordinates d) x x)) ρ a))
          {w : RealIndex d → ℂ | ‖imP w‖ < δ} →
        Ext (fun a => us E (E.indexAt x) x s.val (Gm (Phi d (chartAt (Coordinates d) x x)) ρ a))
          {w : RealIndex d → ℂ | ‖imP w‖ < δ} := by
  classical
  obtain ⟨m, hm⟩ := hL
  obtain ⟨A, hA1, hA2, hA3⟩ := hm x (E.indexAt x)
  set ch := chartAt (Coordinates d) x with hch
  set i := E.indexAt x with hi
  set U0 := ch '' (ch.source ∩ E.baseSet i) with hU0
  have hU0o : IsOpen U0 := ch.isOpen_image_of_subset_source
    (ch.open_source.inter (E.isOpen_baseSet i)) inter_subset_left
  have hx0 : ch x ∈ U0 := ⟨x, ⟨mem_chart_source _ x, E.mem_baseSet_at x⟩, rfl⟩
  set z0 : RealIndex d → ℝ := Phi d (ch x) with hz0
  have hz0' : (Phi d).symm z0 = ch x := (Phi d).symm_apply_apply _
  have hAf : ∀ (k : Fin (m + 1)) (a : Fin k.val → RealIndex d),
      AnalyticAt ℝ (fun y => A k a ((Phi d).symm y)) z0 := by
    intro k a
    have h1 : ContDiffAt ℝ ω (A k a) ((Phi d).symm z0) := by
      rw [hz0']; exact (hA1 k a).contDiffAt (hU0o.mem_nhds hx0)
    have h2 : ContDiffAt ℝ ω (fun y => A k a ((Phi d).symm y)) z0 :=
      h1.comp z0 (Phi d).symm.contDiff.contDiffAt
    exact h2.analyticAt
  choose rA hrA AC hAC hACe using fun (k : Fin (m + 1)) (a : Fin k.val → RealIndex d) => CX (hAf k a)
  obtain ⟨RA, hRA, hRA0⟩ : ∃ RA : ℝ, (∀ k a, RA < rA k a) ∧ 0 < RA := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k a, ε < rA k a :=
      Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun a =>
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hrA k a))
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨δ, ρ0, hδ, hρ0, hKT⟩ := KT0 (z0 := z0) (m := m) hRA0 (AC := AC)
    (fun k a Z hZ => hAC k a Z (Metric.ball_subset_ball (hRA k a).le hZ)) (by
      intro ξ hξ
      have h1 := (hA3 (ch x) hx0 ξ hξ).1
      have h2 : ∀ a, AC (Fin.last m) a (cx z0) = A (Fin.last m) a (ch x) := fun a => by
        rw [hACe _ a z0 (Metric.mem_ball_self (hrA _ _)), hz0']
      convert h1 using 1
      funext b
      rw [_root_.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h2, _root_.smul_apply, ← Complex.ofReal_prod, Complex.coe_smul]
      rfl)
  have hpre : IsOpen ((Phi d).symm ⁻¹' U0) := hU0o.preimage (Phi d).symm.continuous
  obtain ⟨ρ1, hρ1, hρ1s⟩ := Metric.isOpen_iff.mp hpre z0 (by show (Phi d).symm z0 ∈ U0; rw [hz0']; exact hx0)
  set ρ := min ρ0 (min RA ρ1) with hρ
  have hρ' : 0 < ρ := lt_min hρ0 (lt_min hRA0 hρ1)
  have hball : ∀ y ∈ Metric.ball z0 ρ, (Phi d).symm y ∈ U0 := fun y hy =>
    hρ1s (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)
  refine ⟨δ, ρ, hδ, hρ', hball, fun s hs => ?_⟩
  refine hKT ρ hρ' (min_le_left _ _) (us E i x s.val) (us E i x (L s).val)
    (us_smooth E i x s hball) (fun p hp => ?_) hs
  have h1 := hA2 s ((Phi d).symm p) (hball p hp)
  refine Eq.trans ?_ h1.symm
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  have hpr : p ∈ Metric.ball z0 (rA k a) := by
    refine Metric.ball_subset_ball ?_ hp
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hRA k a).le
  rw [hACe k a p hpr, JET, ContinuousLinearEquiv.apply_symm_apply]
  rfl

end final2

end OMA374139

open scoped ContDiff in
open Set Filter Topology Manifold OMA374139 OMA.S_mo_374139 in
theorem OMA.solution : type_of% @OMA.S_mo_374139.main := by
  intro d r X _ _ _ _ _ _ g _ ι E _ h _ k p _ L G hL _ hG x
  obtain ⟨δ, ρ, hδ, hρ, hball, hE⟩ := LOCAL E L hL x
  set ch := chartAt (Coordinates d) x with hch
  set i := E.indexAt x with hi
  set z0 : RealIndex d → ℝ := Phi d (ch x) with hz0
  let T := Th2 z0 hρ hδ
  let chart : OpenPartialHomeomorph X (Coordinates d) := ch.trans T
  have hxs : x ∈ chart.source := by
    show x ∈ (ch.trans T).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source _ x, THs_center z0 ρ⟩
  have hcx : chart x = 0 := by
    show (Phi d).symm (TH z0 ρ δ (Phi d (ch x))) = 0
    rw [← hz0, TH_center, map_zero]
  have hbase : ∀ z ∈ Cube d, T.symm z ∈ ch '' (ch.source ∩ E.baseSet i) := by
    intro z hz
    have h1 : T.symm z ∈ T.source := T.map_target hz
    have h2 := hball _ (THs_sub z0 hρ h1)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h2
  have hU : IsOpen (Cube d) := T.open_target
  refine ⟨chart, i, Cube d, fun _ => ContinuousLinearMap.id ℂ _, hxs, hU, ?_, ?_, ?_, ?_,
    contDiffOn_const, fun _ _ => Function.bijective_id, ?_⟩
  · rw [hcx]; exact (cube_iff _).mpr (by rw [map_zero, norm_zero]; exact one_pos)
  · intro z hz
    obtain ⟨q, hq, hqz⟩ := hbase z hz
    refine ⟨q, ⟨?_, hq.2⟩, ?_⟩
    · show q ∈ (ch.trans T).source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hq.1, ?_⟩
      show ch q ∈ T.source
      rw [hqz]; exact T.map_target hz
    · show T (ch q) = z
      rw [hqz]; exact T.right_inv hz
  · have h1 : ContMDiffOn (realModel d) (realModel d) ω ch ch.source := contMDiffOn_chart
    have h2 : ContMDiffOn (realModel d) (realModel d) ω T T.source :=
      contMDiffOn_iff_contDiffOn.mpr (Th2_an z0 hρ hδ)
    show ContMDiffOn _ _ _ (T ∘ ch) (ch.trans T).source
    rw [OpenPartialHomeomorph.trans_source]
    exact h2.comp (h1.mono inter_subset_left) fun q hq => hq.2
  · have h1 : ContMDiffOn (realModel d) (realModel d) ω ch.symm ch.target := contMDiffOn_chart_symm
    have h2 : ContMDiffOn (realModel d) (realModel d) ω T.symm T.target :=
      contMDiffOn_iff_contDiffOn.mpr (Th2_symm_an z0 hρ hδ)
    show ContMDiffOn _ _ _ (ch.symm ∘ T.symm) (ch.trans T).target
    rw [OpenPartialHomeomorph.trans_target]
    exact h1.comp (h2.mono inter_subset_left) fun q hq => hq.2
  · intro s hs
    rw [hcx] at hs ⊢
    have key : ∀ s : SmoothSection (d := d) E,
        (fun y => (fun z => (ContinuousLinearMap.id ℂ (Coordinates r)) (localSection E i s.val (chart.symm z)))
          ((Phi d).symm y)) = fun y => us E i x s.val (THi z0 ρ δ y) := by
      intro s
      funext y
      show localSection E i s.val (ch.symm ((Phi d).symm (THi z0 ρ δ (Phi d ((Phi d).symm y))))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [TAYR, key] at hs ⊢
    obtain ⟨D, hD, hDs⟩ := TR1 hs
    have h1 := EXT_of_disc hδ (u := us E i x s.val) hD hDs
    obtain ⟨⟨t, ht0, hts⟩, -⟩ := hG s
    have hzero : ∀ y, us (d := d) E i x (L t).val y = 0 := fun y => ls_zero E i _ _ (ht0 _)
    have h2 := hE t (by
      simp only [hzero]
      exact ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ _ => rfl⟩)
    have hsub : ∀ y, us (d := d) E i x (L (G s)).val y = us (d := d) E i x s.val y - us (d := d) E i x t.val y :=
      fun y => ls_sub E i _ _ _ _ (hts _)
    have h3 := hE (G s) (by
      simp only [hsub]
      exact Ext_sub h1 h2)
    obtain ⟨D', hD', hD's⟩ := DISC_of_ext hδ (u := us E i x (G s).val) h3
    exact TR2 hD' hD's

