import OMAStatements.S_mo_136801
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

open OMA.S_mo_136801

namespace OMA.P_mo_136801

open MeasureTheory
open scoped BigOperators Matrix ENNReal ComplexOrder

noncomputable section

private abbrev rowVol (k : ℕ) : Measure (Fin k → ℂ) :=
  Measure.pi fun _ : Fin k => (volume : Measure ℂ)

private lemma isAddHaarMeasure_rowVol (k : ℕ) :
    Measure.IsAddHaarMeasure (rowVol k) := by
  have h1 : ∀ (n : ℕ), Measure.IsAddHaarMeasure (rowVol n) := by
    intro n
    induction n with
    | zero =>
      let e0 : (Fin 0 → ℝ) ≃ₗ[ℝ] (Fin 0 → ℂ) :=
        { toFun := fun _ i => Fin.elim0 i
          invFun := fun _ i => Fin.elim0 i
          left_inv := fun f => funext fun i => Fin.elim0 i
          right_inv := fun f => funext fun i => Fin.elim0 i
          map_add' := fun _ _ => funext fun i => Fin.elim0 i
          map_smul' := fun _ _ => funext fun i => Fin.elim0 i }
      have he0_meas : Measurable (e0 : (Fin 0 → ℝ) → (Fin 0 → ℂ)) :=
        e0.continuous_of_finiteDimensional.measurable
      have hmap : Measure.map e0 (volume : Measure (Fin 0 → ℝ)) = rowVol 0 := by
        refine Measure.ext fun s hs => ?_
        rw [Measure.map_apply he0_meas hs]
        by_cases hne : s.Nonempty
        · obtain ⟨x, hx⟩ := hne
          have hsu : s = Set.univ := Set.eq_univ_of_forall fun y => by
            rwa [show y = x from funext fun i => Fin.elim0 i]
          rw [hsu]
          change (volume : Measure (Fin 0 → ℝ)) Set.univ = rowVol 0 Set.univ
          simp [rowVol, volume_pi]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]
          simp
      rw [← hmap]
      have := MeasureTheory.isAddHaarMeasure_volume_pi (Fin 0)
      exact e0.toContinuousLinearEquiv.isAddHaarMeasure_map (volume : Measure (Fin 0 → ℝ))
    | succ n ih =>
      have : Measure.IsAddHaarMeasure (rowVol n) := ih
      have : Measure.IsAddHaarMeasure (volume : Measure ℂ) := inferInstance
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm
      let eL : (ℂ × (Fin n → ℂ)) ≃ₗ[ℝ] (Fin (n + 1) → ℂ) :=
        { toFun := e
          invFun := e.symm
          left_inv := e.left_inv
          right_inv := e.right_inv
          map_add' := fun p q => by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          map_smul' := fun r p => by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply] }
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0).symm
      change Measure.IsAddHaarMeasure (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℂ))
      rw [← hmp.map_eq]
      exact eL.toContinuousLinearEquiv.isAddHaarMeasure_map ((volume : Measure ℂ).prod (rowVol n))
  exact h1 k

private lemma measurable_complex_matrix_det (k : ℕ) :
    Measurable (fun A : ComplexMatrix k k => A.det) := by
  have hdet_eq : (fun A : ComplexMatrix k k => A.det) =
      fun A => ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i := by
    funext A; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  refine Finset.measurable_prod _ fun i _ => ?_
  exact (measurable_pi_apply i).comp (measurable_pi_apply (σ i))

private lemma measurable_complex_matrix_adjugate (k : ℕ) :
    Measurable (fun A : ComplexMatrix k k => A.adjugate) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [Matrix.adjugate_apply]
  refine (measurable_complex_matrix_det k).comp ?_
  refine measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun c => ?_
  by_cases h : r = j
  · subst h
    simp [Matrix.updateRow_self]
  · simp only [Matrix.updateRow_ne h]
    exact (measurable_pi_apply c).comp (measurable_pi_apply r)

private lemma measurable_complex_matrix_inv (k : ℕ) :
    Measurable (fun A : ComplexMatrix k k => A⁻¹) := by
  have h : (fun A : ComplexMatrix k k => A⁻¹) =
      fun A => (A.det)⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv]
  rw [h]
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  exact (measurable_inv.comp (measurable_complex_matrix_det k)).mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_complex_matrix_adjugate k)))

private lemma measurable_matrix_entry {rows cols : ℕ} (i : Fin rows) (j : Fin cols) :
    Measurable (fun A : ComplexMatrix rows cols => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_complex_matrix_mul (a b c : ℕ) :
    Measurable (fun p : ComplexMatrix a b × ComplexMatrix b c => p.1 * p.2) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun r _ => ?_
  exact ((measurable_matrix_entry i r).comp measurable_fst).mul
    ((measurable_matrix_entry r j).comp measurable_snd)

private lemma continuous_energy (rows cols : ℕ) :
    Continuous (energy (rows := rows) (cols := cols)) := by
  unfold energy
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))

private lemma measurable_energy (rows cols : ℕ) :
    Measurable (energy (rows := rows) (cols := cols)) := by
  unfold energy
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact Complex.continuous_normSq.measurable.comp (measurable_matrix_entry i j)

private lemma sigmaFinite_matrixVolume (rows cols : ℕ) :
    SigmaFinite (matrixVolume rows cols) := by
  have : SigmaFinite (rowVol cols) :=
    Measure.pi.sigmaFinite (μ := fun _ : Fin cols => (volume : Measure ℂ))
  exact Measure.pi.sigmaFinite (μ := fun _ : Fin rows => rowVol cols)

private lemma pi_smul_measure {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Measure.pi (fun _ : ι => c • ν) = c ^ Fintype.card ι • Measure.pi (fun _ : ι => ν) := by
  let r : NNReal := c.toNNReal
  have hr : c = (r : ℝ≥0∞) := (ENNReal.coe_toNNReal hc).symm
  have hsmul : c • ν = r • ν := by rw [hr]; rfl
  have hpi_eq : Measure.pi (fun _ : ι => c • ν) = Measure.pi (fun _ : ι => r • ν) := by
    congr 1; funext _; exact hsmul
  rw [hpi_eq]
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← hsmul]

private lemma map_mulVec_rowVol {k : ℕ} (A : ComplexMatrix k k) (hA : A.det ≠ 0) :
    Measure.map (fun v : Fin k → ℂ => A *ᵥ v) (rowVol k) =
      ENNReal.ofReal ((Complex.normSq A.det)⁻¹) • rowVol k := by
  have : Measure.IsAddHaarMeasure (rowVol k) := isAddHaarMeasure_rowVol k
  let fC : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ) := Matrix.toLin' A
  let fR : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ) := fC.restrictScalars ℝ
  have hdetC : fC.det = A.det := LinearMap.det_toLin' A
  have hdetR : fR.det = Complex.normSq A.det := by
    change (fC.restrictScalars ℝ).det = Complex.normSq A.det
    rw [LinearMap.det_restrictScalars, hdetC, Algebra.norm_complex_eq]
    rfl
  have hpos : 0 < Complex.normSq A.det := Complex.normSq_pos.mpr hA
  have hne : fR.det ≠ 0 := by rw [hdetR]; exact ne_of_gt hpos
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (rowVol k) hne
  rw [hdetR, abs_of_pos (inv_pos.mpr hpos)] at hmap
  exact hmap

private lemma map_mul_right_matrixVolume {k m : ℕ} (A : ComplexMatrix k k) (hA : A.det ≠ 0) :
    Measure.map (fun Z : ComplexMatrix m k => Z * A) (matrixVolume m k) =
      ENNReal.ofReal ((Complex.normSq A.det)⁻¹ ^ m) • matrixVolume m k := by
  let g : (Fin k → ℂ) → (Fin k → ℂ) := fun v => Aᵀ *ᵥ v
  have hg_meas : Measurable g :=
    ((Matrix.toLin' Aᵀ).restrictScalars ℝ).continuous_of_finiteDimensional.measurable
  have hAT : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hg_map : Measure.map g (rowVol k) =
      ENNReal.ofReal ((Complex.normSq A.det)⁻¹) • rowVol k := by
    have h := map_mulVec_rowVol Aᵀ hAT
    rwa [Matrix.det_transpose] at h
  have hsig_g : SigmaFinite ((rowVol k).map g) := by
    rw [hg_map]
    let r : NNReal := (ENNReal.ofReal ((Complex.normSq A.det)⁻¹)).toNNReal
    have hr : ENNReal.ofReal ((Complex.normSq A.det)⁻¹) = (r : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
    rw [hr]
    change SigmaFinite (r • rowVol k)
    infer_instance
  have hmap_eq : Measure.map (fun Z : ComplexMatrix m k => Z * A) (matrixVolume m k) =
      Measure.map (fun (Z : Fin m → Fin k → ℂ) i => g (Z i))
        (Measure.pi fun _ : Fin m => rowVol k) := by
    congr 1
    funext Z i j
    simp [g, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hpi := Measure.pi_map_pi (ι := Fin m)
    (X := fun _ => Fin k → ℂ) (Y := fun _ => Fin k → ℂ)
    (μ := fun _ => rowVol k) (f := fun _ => g)
    (hμ := fun _ => hsig_g) (fun _ => hg_meas.aemeasurable)
  rw [hmap_eq]
  refine hpi.trans ?_
  simp only [hg_map]
  rw [pi_smul_measure (rowVol k) ENNReal.ofReal_ne_top, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr (Complex.normSq_nonneg A.det))]
  rfl

private lemma lintegral_mul_right_matrixVolume {k m : ℕ} (A : ComplexMatrix k k) (hA : A.det ≠ 0)
    {f : ComplexMatrix m k → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ B, f B ∂matrixVolume m k =
      ENNReal.ofReal (Complex.normSq A.det ^ m) * ∫⁻ Z, f (Z * A) ∂matrixVolume m k := by
  have hAinv_det : A⁻¹.det = A.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hAinv : A⁻¹.det ≠ 0 := by
    rw [hAinv_det]; exact inv_ne_zero hA
  have hmap := map_mul_right_matrixVolume (m := m) A⁻¹ hAinv
  rw [hAinv_det, map_inv₀, inv_inv] at hmap
  have hmeas_inv : Measurable (fun B : ComplexMatrix m k => B * A⁻¹) :=
    (measurable_complex_matrix_mul m k k).comp (measurable_id.prodMk measurable_const)
  have hmeas_comp : Measurable (fun Z : ComplexMatrix m k => f (Z * A)) :=
    hf.comp ((measurable_complex_matrix_mul m k k).comp (measurable_id.prodMk measurable_const))
  have h1 : ∫⁻ Z, f (Z * A) ∂(Measure.map (fun B : ComplexMatrix m k => B * A⁻¹) (matrixVolume m k)) =
      ∫⁻ B, f ((B * A⁻¹) * A) ∂matrixVolume m k :=
    lintegral_map hmeas_comp hmeas_inv
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
  have h2 : (fun B : ComplexMatrix m k => f ((B * A⁻¹) * A)) = f := by
    funext B
    have : (B * A⁻¹) * A = B := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
    rw [this]
  rw [h2] at h1
  exact h1.symm

private lemma measurePreserving_split_col0 (rows cols : ℕ) :
    MeasurePreserving
      (fun B : ComplexMatrix rows (cols + 1) =>
        (fun i : Fin rows => B i 0, fun (i : Fin rows) (j : Fin cols) => B i j.succ))
      (matrixVolume rows (cols + 1))
      ((rowVol rows).prod (matrixVolume rows cols)) := by
  have h1 : MeasurePreserving
      (fun B : ComplexMatrix rows (cols + 1) => fun i : Fin rows =>
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (cols + 1) => ℂ) 0 (B i))
      (matrixVolume rows (cols + 1))
      (Measure.pi fun _ : Fin rows => (volume : Measure ℂ).prod (rowVol cols)) := by
    have hstep := measurePreserving_piFinSuccAbove (fun _ : Fin (cols + 1) => (volume : Measure ℂ)) 0
    refine ⟨measurable_pi_lambda _ fun i => hstep.measurable.comp (measurable_pi_apply i), ?_⟩
    have hsig : ∀ _ : Fin rows, SigmaFinite ((rowVol (cols + 1)).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (cols + 1) => ℂ) 0)) := by
      intro _
      rw [show rowVol (cols + 1) = Measure.pi fun _ : Fin (cols + 1) => (volume : Measure ℂ) from rfl,
        hstep.map_eq]
      infer_instance
    have hpi := Measure.pi_map_pi (ι := Fin rows)
      (X := fun _ => Fin (cols + 1) → ℂ)
      (Y := fun _ => ℂ × (Fin cols → ℂ))
      (μ := fun _ => rowVol (cols + 1))
      (f := fun _ => MeasurableEquiv.piFinSuccAbove (fun _ : Fin (cols + 1) => ℂ) 0)
      (hμ := hsig) (fun _ => hstep.measurable.aemeasurable)
    refine hpi.trans ?_
    congr 1
    funext _
    exact hstep.map_eq
  have h2 := measurePreserving_arrowProdEquivProdArrow ℂ (Fin cols → ℂ) (Fin rows)
    (fun _ => (volume : Measure ℂ)) (fun _ => rowVol cols)
  have hcomp := h2.comp h1
  have hfun : (fun B : ComplexMatrix rows (cols + 1) =>
      (fun i : Fin rows => B i 0, fun (i : Fin rows) (j : Fin cols) => B i j.succ)) =
      (MeasurableEquiv.arrowProdEquivProdArrow ℂ (Fin cols → ℂ) (Fin rows)) ∘
        (fun B : ComplexMatrix rows (cols + 1) => fun i : Fin rows =>
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (cols + 1) => ℂ) 0 (B i)) := by
    funext B
    ext i j <;> rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hcomp.measurable
  · change Measure.map _ (matrixVolume rows (cols + 1)) =
      (Measure.pi fun _ : Fin rows => (volume : Measure ℂ)).prod
        (Measure.pi fun _ : Fin rows => rowVol cols)
    rw [hfun, hcomp.map_eq]

private lemma measurePreserving_transpose_aux (rows cols : ℕ) :
    MeasurePreserving
      (fun A : ComplexMatrix rows cols => Aᵀ)
      (matrixVolume rows cols)
      (matrixVolume cols rows) := by
  induction rows with
  | zero =>
    have hmeas : Measurable (fun A : ComplexMatrix 0 cols => Aᵀ) :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => Fin.elim0 j
    refine ⟨hmeas, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hmeas hs]
    have : Subsingleton (ComplexMatrix cols 0) :=
      ⟨fun x y => funext fun i => funext fun j => Fin.elim0 j⟩
    have : Subsingleton (ComplexMatrix 0 cols) :=
      ⟨fun x y => funext fun i => Fin.elim0 i⟩
    haveI : SigmaFinite (rowVol 0) :=
      Measure.pi.sigmaFinite (μ := fun _ : Fin 0 => (volume : Measure ℂ))
    haveI : SigmaFinite (rowVol cols) :=
      Measure.pi.sigmaFinite (μ := fun _ : Fin cols => (volume : Measure ℂ))
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hsu : s = Set.univ := Set.eq_univ_of_forall fun y => by rwa [Subsingleton.elim y x]
      rw [hsu]
      change (Measure.pi fun _ : Fin 0 => rowVol cols) Set.univ =
        (Measure.pi fun _ : Fin cols => rowVol 0) Set.univ
      rw [Measure.pi_univ (μ := fun _ : Fin 0 => rowVol cols),
        Measure.pi_univ (μ := fun _ : Fin cols => rowVol 0)]
      have h0 : rowVol 0 Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 => (volume : Measure ℂ)) Set.univ = 1
        rw [Measure.pi_univ]
        simp
      simp [h0]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  | succ r ih =>
    have : SigmaFinite (rowVol cols) :=
      Measure.pi.sigmaFinite (μ := fun _ : Fin cols => (volume : Measure ℂ))
    have : SigmaFinite (matrixVolume r cols) := sigmaFinite_matrixVolume r cols
    let splitRow := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Fin cols → ℂ) 0
    have hmpRow : MeasurePreserving splitRow (matrixVolume (r + 1) cols)
        ((rowVol cols).prod (matrixVolume r cols)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => rowVol cols) 0
    have hmpCol := measurePreserving_split_col0 cols r
    let splitColEquiv : ComplexMatrix cols (r + 1) ≃ᵐ (Fin cols → ℂ) × ComplexMatrix cols r :=
      (MeasurableEquiv.piCongrRight fun _ =>
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℂ) 0).trans
        (MeasurableEquiv.arrowProdEquivProdArrow ℂ (Fin r → ℂ) (Fin cols))
    have hmpColE : MeasurePreserving splitColEquiv (matrixVolume cols (r + 1))
        ((rowVol cols).prod (matrixVolume cols r)) := hmpCol
    have hmpProd : MeasurePreserving (Prod.map id (fun A : ComplexMatrix r cols => Aᵀ))
        ((rowVol cols).prod (matrixVolume r cols))
        ((rowVol cols).prod (matrixVolume cols r)) :=
      (MeasurePreserving.id (rowVol cols)).prod ih
    have hcomp := (hmpColE.symm.comp hmpProd).comp hmpRow
    have hfun : (fun A : ComplexMatrix (r + 1) cols => Aᵀ) =
        (splitColEquiv.symm ∘ Prod.map id (fun A : ComplexMatrix r cols => Aᵀ)) ∘ splitRow := by
      funext A
      ext i j
      have h1 : ∀ (v : Fin cols → ℂ) (M : ComplexMatrix cols r),
          splitColEquiv.symm (v, M) i =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℂ) 0).symm (v i, M i) :=
        fun _ _ => rfl
      have h2 : (splitRow A).1 = A 0 := rfl
      have h3 : ∀ j' : Fin r, (splitRow A).2 j' = A j'.succ := by
        intro j'
        simp [splitRow, MeasurableEquiv.piFinSuccAbove_apply]
        rfl
      change A j i = splitColEquiv.symm ((splitRow A).1, (splitRow A).2ᵀ) i j
      rw [h1]
      refine Fin.cases ?_ ?_ j
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, h2]
      · intro j'
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact (h3 j').symm ▸ rfl
    rw [hfun]
    exact hcomp

private lemma lintegral_mul_left_matrixVolume {k : ℕ} (M : ComplexMatrix k k) (hM : M.det ≠ 0)
    {f : ComplexMatrix k k → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ A, f A ∂matrixVolume k k =
      ENNReal.ofReal (Complex.normSq M.det ^ k) * ∫⁻ W, f (M * W) ∂matrixVolume k k := by
  have hT := measurePreserving_transpose_aux k k
  have hMT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hfT : Measurable (fun B : ComplexMatrix k k => f Bᵀ) := hf.comp hT.measurable
  calc
    ∫⁻ A, f A ∂matrixVolume k k
        = ∫⁻ B, f Bᵀ ∂matrixVolume k k := by
          rw [← hT.lintegral_comp hf]
    _ = ENNReal.ofReal (Complex.normSq Mᵀ.det ^ k) *
          ∫⁻ Z, f (Z * Mᵀ)ᵀ ∂matrixVolume k k :=
          lintegral_mul_right_matrixVolume Mᵀ hMT hfT
    _ = ENNReal.ofReal (Complex.normSq M.det ^ k) *
          ∫⁻ Z, f (M * Zᵀ) ∂matrixVolume k k := by
          simp [Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = ENNReal.ofReal (Complex.normSq M.det ^ k) *
          ∫⁻ W, f (M * W) ∂matrixVolume k k := by
          congr 1
          have hmeas_MW : Measurable (fun W : ComplexMatrix k k => f (M * W)) :=
            hf.comp ((measurable_complex_matrix_mul k k k).comp (measurable_const.prodMk measurable_id))
          exact hT.lintegral_comp hmeas_MW

private lemma matrixVolume_det_eq_zero (k : ℕ) :
    matrixVolume k k {A : ComplexMatrix k k | A.det = 0} = 0 := by
  induction k with
  | zero =>
    have : {A : ComplexMatrix 0 0 | A.det = 0} = ∅ := by
      ext A; simp
    simp
  | succ k ih =>
    have : SigmaFinite (rowVol k) :=
      Measure.pi.sigmaFinite (μ := fun _ : Fin k => (volume : Measure ℂ))
    have : SigmaFinite (rowVol (k + 1)) :=
      Measure.pi.sigmaFinite (μ := fun _ : Fin (k + 1) => (volume : Measure ℂ))
    have : SigmaFinite (matrixVolume k k) :=
      Measure.pi.sigmaFinite (μ := fun _ : Fin k => rowVol k)
    have : SigmaFinite (matrixVolume k (k + 1)) :=
      Measure.pi.sigmaFinite (μ := fun _ : Fin k => rowVol (k + 1))
    let S_det : Set (Fin (k + 1) → Fin (k + 1) → ℂ) :=
      {A : Fin (k + 1) → Fin (k + 1) → ℂ | Matrix.det (A : ComplexMatrix (k + 1) (k + 1)) = 0}
    have hset_meas : MeasurableSet S_det :=
      (measurable_complex_matrix_det (k + 1)) (measurableSet_singleton 0)
    have hmpRow := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => rowVol (k + 1)) 0).symm
    let eRow := (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k + 1) => Fin (k + 1) → ℂ) 0).symm
    have hind_meas : Measurable (S_det.indicator (1 : (Fin (k + 1) → Fin (k + 1) → ℂ) → ℝ≥0∞)) :=
      measurable_const.indicator hset_meas
    have h1 : matrixVolume (k + 1) (k + 1) {A : ComplexMatrix (k + 1) (k + 1) | A.det = 0} =
        ∫⁻ p : (Fin (k + 1) → ℂ) × (Fin k → Fin (k + 1) → ℂ),
          S_det.indicator 1 (eRow p)
          ∂(rowVol (k + 1)).prod (Measure.pi fun _ : Fin k => rowVol (k + 1)) := by
      change (Measure.pi fun _ : Fin (k + 1) => rowVol (k + 1)) S_det = _
      rw [← lintegral_indicator_one hset_meas]
      exact (hmpRow.lintegral_comp hind_meas).symm
    rw [h1]
    have hcomp_meas : Measurable (fun p : (Fin (k + 1) → ℂ) × (Fin k → Fin (k + 1) → ℂ) =>
        S_det.indicator 1 (eRow p)) := hind_meas.comp hmpRow.measurable
    rw [lintegral_prod _ hcomp_meas.aemeasurable]
    -- First show that for a.e. bottom block B, the top-left k×k minor B₀ has nonzero det
    have hmpSplit := measurePreserving_split_col0 k k
    have hminor_zero : matrixVolume k (k + 1)
        {B : ComplexMatrix k (k + 1) | (B.submatrix id Fin.succ).det = 0} = 0 := by
      let S : Set (ComplexMatrix k k) := {C | C.det = 0}
      have hS_meas : MeasurableSet S := (measurable_complex_matrix_det k) (measurableSet_singleton 0)
      have hpre : {B : ComplexMatrix k (k + 1) | (B.submatrix id Fin.succ).det = 0} =
          (fun B : ComplexMatrix k (k + 1) =>
            (fun i => B i 0, fun i j => B i j.succ)) ⁻¹' (Set.univ ×ˢ S) := by
        ext B
        change (B.submatrix id Fin.succ).det = 0 ↔
          (fun i => B i 0) ∈ (Set.univ : Set (Fin k → ℂ)) ∧
          (Matrix.of fun i j => B i j.succ : ComplexMatrix k k) ∈ S
        simp only [Set.mem_univ, true_and, S, Set.mem_ofPred_eq]
        rfl
      rw [hpre, hmpSplit.measure_preimage (MeasurableSet.univ.prod hS_meas).nullMeasurableSet]
      exact (Measure.prod_prod (μ := rowVol k) (ν := matrixVolume k k) Set.univ S).trans
        (by rw [ih, mul_zero])
    -- Now use Tonelli swapping order: integrate over row0 inside, B outside
    have hswap := MeasureTheory.lintegral_lintegral_swap
      (μ := rowVol (k + 1)) (ν := Measure.pi fun _ : Fin k => rowVol (k + 1))
      (f := fun r B => S_det.indicator 1 (eRow (r, B))) hcomp_meas.aemeasurable
    rw [hswap]
    have hae : ∀ᵐ B ∂(Measure.pi fun _ : Fin k => rowVol (k + 1)),
        ((Matrix.of B : ComplexMatrix k (k + 1)).submatrix id Fin.succ).det ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact hminor_zero
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · exact hcomp_meas.lintegral_prod_left'.aemeasurable
    filter_upwards [hae] with B hB
    -- For fixed B with nonzero (0,0)-minor, split row r into (r 0, fun j => r j.succ)
    have hmpR := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => (volume : Measure ℂ)) 0).symm
    let eR := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) 0).symm
    have hB_meas : Measurable (fun r : Fin (k + 1) → ℂ => S_det.indicator 1 (eRow (r, B))) :=
      hind_meas.comp (hmpRow.measurable.comp (measurable_id.prodMk measurable_const))
    rw [← hmpR.lintegral_comp hB_meas]
    have hcompR_meas : Measurable (fun a : ℂ × (Fin k → ℂ) =>
        S_det.indicator 1 (eRow (eR a, B))) :=
      hB_meas.comp hmpR.measurable
    change ∫⁻ a : ℂ × (Fin k → ℂ), S_det.indicator 1 (eRow (eR a, B))
        ∂((volume : Measure ℂ).prod (rowVol k)) = 0
    rw [lintegral_prod (μ := (volume : Measure ℂ)) (ν := rowVol k) _ hcompR_meas.aemeasurable]
    have hswapR := MeasureTheory.lintegral_lintegral_swap
      (μ := (volume : Measure ℂ)) (ν := rowVol k)
      (f := fun r0 r' => S_det.indicator 1 (eRow (eR (r0, r'), B)))
      hcompR_meas.aemeasurable
    rw [hswapR]
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · exact hcompR_meas.lintegral_prod_left'.aemeasurable
    refine Filter.Eventually.of_forall fun r' => ?_
    let Bm : ComplexMatrix k (k + 1) := Matrix.of B
    let c0 : ℂ := (Bm.submatrix id Fin.succ).det
    have hBc0 : c0 ≠ 0 := hB
    let c1 : ℂ := ∑ j : Fin k, (-1 : ℂ) ^ (j.val + 1) * r' j * (Bm.submatrix id j.succ.succAbove).det
    let mkM : ℂ → ComplexMatrix (k + 1) (k + 1) :=
      fun r0 => Matrix.of (eRow (eR (r0, r'), B))
    have hdet_form : ∀ r0 : ℂ, (mkM r0).det = r0 * c0 + c1 := by
      intro r0
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hsub0 : (mkM r0).submatrix Fin.succ (Fin.succAbove 0) = Bm.submatrix id Fin.succ := by
        ext i j; simp [mkM, eRow, eR, Bm, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have h0 : mkM r0 0 0 = r0 := by
        simp [mkM, eRow, eR, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [h0, hsub0]
      simp only [Fin.val_zero, pow_zero, one_mul, c0, c1]
      congr 1
    have hsub : {r0 : ℂ | (mkM r0).det = 0} = {-c1 / c0} := by
      ext r0
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hdet_form]
      constructor
      · intro h
        have : r0 * c0 = -c1 := eq_neg_of_add_eq_zero_left h
        rw [← this, mul_div_cancel_right₀ _ hBc0]
      · intro h
        rw [h, div_mul_cancel₀ _ hBc0, neg_add_cancel]
    have hmeas0 : MeasurableSet {r0 : ℂ | (mkM r0).det = 0} := by
      rw [hsub]; exact measurableSet_singleton _
    have hind : (fun r0 : ℂ => S_det.indicator (1 : (Fin (k + 1) → Fin (k + 1) → ℂ) → ℝ≥0∞)
        (eRow (eR (r0, r'), B))) =
        Set.indicator {r0 : ℂ | (mkM r0).det = 0} (1 : ℂ → ℝ≥0∞) := by
      funext r0
      have hmem : eRow (eR (r0, r'), B) ∈ S_det ↔ (mkM r0).det = 0 := Iff.rfl
      by_cases h : (mkM r0).det = 0
      · simp [hmem.mpr h, h]
      · simp [mt hmem.mp h, h]
    dsimp only [Pi.zero_apply]
    rw [hind, lintegral_indicator_one hmeas0, hsub, measure_singleton]

private lemma lintegral_exp_neg_normSq_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-a * Complex.normSq z)) ∂(volume : Measure ℂ) =
      ENNReal.ofReal (Real.pi / a) := by
  have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-a * x ^ 2)) ∂(volume : Measure ℝ) =
      ENNReal.ofReal (Real.sqrt (Real.pi / a)) := by
    have hint : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) :=
      integrable_exp_neg_mul_sq ha
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    rw [integral_gaussian a]
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hmeas : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-a * Complex.normSq z))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_normSq.measurable))
  rw [← hmp.lintegral_comp hmeas]
  have hsplit : (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-a * Complex.normSq (Complex.measurableEquivRealProd.symm p)))) =
      fun p : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (-a * p.1 ^ 2)) * ENNReal.ofReal (Real.exp (-a * p.2 ^ 2)) := by
    funext p
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp [Complex.measurableEquivRealProd_symm_apply, Complex.normSq_apply]
    ring
  rw [hsplit]
  have hm1 : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-a * x ^ 2))) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.pow_const 2)))).aemeasurable
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl]
  rw [lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hm1 hm1,
    h1, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    Real.mul_self_sqrt (div_nonneg Real.pi_pos.le ha.le)]

private lemma lintegral_exp_neg_energy_mul (rows cols : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ W : ComplexMatrix rows cols, ENNReal.ofReal (Real.exp (-a * energy W))
      ∂matrixVolume rows cols =
      ENNReal.ofReal ((Real.pi / a) ^ (rows * cols)) := by
  have hrow : ∫⁻ v : Fin cols → ℂ, ENNReal.ofReal (Real.exp (-a * ∑ j, Complex.normSq (v j)))
      ∂rowVol cols = ENNReal.ofReal ((Real.pi / a) ^ cols) := by
    clear rows
    induction cols with
    | zero => simp [rowVol]
    | succ c ih =>
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (c + 1) => (volume : Measure ℂ)) 0).symm
      have hm : Measurable (fun v : Fin (c + 1) → ℂ =>
          ENNReal.ofReal (Real.exp (-a * ∑ j, Complex.normSq (v j)))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
            Complex.continuous_normSq.measurable.comp (measurable_pi_apply j))))
      rw [← hmp.lintegral_comp hm]
      have hsplit : (fun p : ℂ × (Fin c → ℂ) =>
          ENNReal.ofReal (Real.exp (-a * ∑ j, Complex.normSq
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (c + 1) => ℂ) 0 |>.symm p j)))) =
          fun p : ℂ × (Fin c → ℂ) =>
            ENNReal.ofReal (Real.exp (-a * Complex.normSq p.1)) *
            ENNReal.ofReal (Real.exp (-a * ∑ j, Complex.normSq (p.2 j))) := by
        funext p
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        rw [Fin.sum_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, mul_add]
      rw [hsplit]
      have hm1 : AEMeasurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-a * Complex.normSq z)))
          (volume : Measure ℂ) :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_normSq.measurable))).aemeasurable
      have hm2 : AEMeasurable (fun v : Fin c → ℂ =>
          ENNReal.ofReal (Real.exp (-a * ∑ j, Complex.normSq (v j)))) (rowVol c) :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
            Complex.continuous_normSq.measurable.comp (measurable_pi_apply j))))).aemeasurable
      rw [lintegral_prod_mul (μ := (volume : Measure ℂ)) (ν := rowVol c) hm1 hm2,
        lintegral_exp_neg_normSq_mul ha, ih,
        ← ENNReal.ofReal_mul (div_nonneg Real.pi_pos.le ha.le), pow_succ']
  have : SigmaFinite (rowVol cols) :=
    Measure.pi.sigmaFinite (μ := fun _ : Fin cols => (volume : Measure ℂ))
  induction rows with
  | zero =>
    simp only [energy, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one, zero_mul, pow_zero]
    change (∫⁻ _ : Fin 0 → Fin cols → ℂ, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 0 => rowVol cols)) = 1
    rw [lintegral_one, Measure.pi_univ]
    simp
  | succ r ih =>
    have : SigmaFinite (matrixVolume r cols) :=
      Measure.pi.sigmaFinite (μ := fun _ : Fin r => rowVol cols)
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (r + 1) => rowVol cols) 0).symm
    have hm : Measurable (fun W : ComplexMatrix (r + 1) cols =>
        ENNReal.ofReal (Real.exp (-a * energy W))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_energy (r + 1) cols)))
    change ∫⁻ W : Fin (r + 1) → Fin cols → ℂ, ENNReal.ofReal (Real.exp (-a * energy W))
      ∂(Measure.pi fun _ : Fin (r + 1) => rowVol cols) = _
    rw [← hmp.lintegral_comp hm]
    have hsplit : ∀ p : (Fin cols → ℂ) × (Fin r → Fin cols → ℂ),
        ENNReal.ofReal (Real.exp (-a * energy
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Fin cols → ℂ) 0).symm p :
            ComplexMatrix (r + 1) cols))) =
        ENNReal.ofReal (Real.exp (-a * ∑ j, Complex.normSq (p.1 j))) *
        ENNReal.ofReal (Real.exp (-a * energy (p.2 : ComplexMatrix r cols))) := by
      intro p
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      unfold energy
      rw [Fin.sum_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, mul_add]
    have hlhs : (∫⁻ p : (Fin cols → ℂ) × (Fin r → Fin cols → ℂ),
        ENNReal.ofReal (Real.exp (-a * energy
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Fin cols → ℂ) 0).symm p :
            ComplexMatrix (r + 1) cols)))
        ∂(rowVol cols).prod (Measure.pi fun _ : Fin r => rowVol cols)) =
        ∫⁻ p : (Fin cols → ℂ) × (Fin r → Fin cols → ℂ),
          ENNReal.ofReal (Real.exp (-a * ∑ j, Complex.normSq (p.1 j))) *
          ENNReal.ofReal (Real.exp (-a * energy (p.2 : ComplexMatrix r cols)))
        ∂(rowVol cols).prod (Measure.pi fun _ : Fin r => rowVol cols) :=
      lintegral_congr hsplit
    rw [hlhs]
    have hm1 : AEMeasurable (fun v : Fin cols → ℂ =>
        ENNReal.ofReal (Real.exp (-a * ∑ j, Complex.normSq (v j)))) (rowVol cols) :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          Complex.continuous_normSq.measurable.comp (measurable_pi_apply j))))).aemeasurable
    have hm2 : AEMeasurable (fun W : ComplexMatrix r cols =>
        ENNReal.ofReal (Real.exp (-a * energy W))) (matrixVolume r cols) :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_energy r cols)))).aemeasurable
    change ∫⁻ p : (Fin cols → ℂ) × ComplexMatrix r cols,
        ENNReal.ofReal (Real.exp (-a * ∑ j, Complex.normSq (p.1 j))) *
        ENNReal.ofReal (Real.exp (-a * energy p.2))
      ∂(rowVol cols).prod (matrixVolume r cols) = _
    rw [lintegral_prod_mul (μ := rowVol cols) (ν := matrixVolume r cols) hm1 hm2, hrow, ih,
      ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg Real.pi_pos.le ha.le) cols),
      ← pow_add]
    congr 2
    ring

private lemma energy_eq_trace_re {rows cols : ℕ} (A : ComplexMatrix rows cols) :
    energy A = (Aᴴ * A).trace.re := by
  unfold energy Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  calc
    ∑ i, ∑ j, Complex.normSq (A i j)
        = ∑ j, ∑ i, Complex.normSq (A i j) := Finset.sum_comm
    _ = ∑ j, ((Aᴴ * A) j j).re := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.conjTranspose_apply, mul_comm, Complex.mul_conj]

private lemma energy_add_mul {k m : ℕ} (A : ComplexMatrix k k) (Z : ComplexMatrix m k) :
    energy A + energy (Z * A) = (Aᴴ * (1 + Zᴴ * Z) * A).trace.re := by
  rw [energy_eq_trace_re A, energy_eq_trace_re (Z * A)]
  rw [← Complex.add_re, ← Matrix.trace_add]
  congr 2
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma gram_posDef {k m : ℕ} (Z : ComplexMatrix m k) :
    (1 + Zᴴ * Z).PosDef := by
  have h1 : (1 : ComplexMatrix k k).PosDef := Matrix.PosDef.one
  have h2 : (Zᴴ * Z).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Z
  exact h1.add_posSemidef h2

private lemma gram_whitening {k m : ℕ} (Z : ComplexMatrix m k) :
    ∃ M : ComplexMatrix k k,
      M.det ≠ 0 ∧
      0 < gramDet Z ∧
      Mᴴ * (1 + Zᴴ * Z) * M = 1 ∧
      Complex.normSq M.det = (gramDet Z)⁻¹ := by
  set H : ComplexMatrix k k := 1 + Zᴴ * Z
  have hPos : H.PosDef := gram_posDef Z
  have hH : H.IsHermitian := hPos.isHermitian
  let U : ComplexMatrix k k := (hH.eigenvectorUnitary : ComplexMatrix k k)
  let lam : Fin k → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := fun i => hPos.eigenvalues_pos i
  let s : Fin k → ℝ := fun i => (Real.sqrt (lam i))⁻¹
  let D : ComplexMatrix k k := Matrix.diagonal (fun i => (lam i : ℂ))
  let S : ComplexMatrix k k := Matrix.diagonal (fun i => (s i : ℂ))
  let M : ComplexMatrix k k := U * S
  have hspec : H = U * D * Uᴴ := by
    have h := hH.spectral_theorem
    simpa [U, D, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    change star (hH.eigenvectorUnitary : ComplexMatrix k k) * hH.eigenvectorUnitary = 1
    exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hdetU : Complex.normSq U.det = 1 := by
    have h1 : Uᴴ.det * U.det = 1 := by
      rw [← Matrix.det_mul, hUU, Matrix.det_one]
    have h2 : Uᴴ.det = star U.det := by
      rw [Matrix.det_conjTranspose]
    rw [h2] at h1
    have h3 : (Complex.normSq U.det : ℂ) = 1 := by
      rw [← Complex.mul_conj, mul_comm]
      exact h1
    exact_mod_cast h3
  have hdetH_prod : gramDet Z = ∏ i, lam i := by
    unfold gramDet
    have h := hH.det_eq_prod_eigenvalues
    change (H.det).re = ∏ i, lam i
    rw [h]
    change (∏ i, (lam i : ℂ)).re = ∏ i, lam i
    have hcast : (∏ i, (lam i : ℂ)) = ((∏ i, lam i : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hgram_pos : 0 < gramDet Z := by
    rw [hdetH_prod]
    exact Finset.prod_pos fun i _ => hlam_pos i
  have hSDS : Sᴴ * D * S = 1 := by
    have hSH : Sᴴ = S := by
      ext i j
      by_cases h : i = j
      · subst h; simp [S, Matrix.conjTranspose_apply]
      · simp [S, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
    rw [hSH]
    ext i j
    simp only [S, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, s]
      have hl : 0 < lam i := hlam_pos i
      have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt hl.le
      have hsqne : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hl)
      have hr : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ = 1 := by
        have h1 : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ =
            (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) *
              (Real.sqrt (lam i))⁻¹ := by rw [hsq]
        rw [h1]
        field_simp [hsqne]
      exact_mod_cast hr
    · simp [h]
  have hMHM : Mᴴ * H * M = 1 := by
    calc
      Mᴴ * H * M = (Sᴴ * Uᴴ) * (U * D * Uᴴ) * (U * S) := by
        simp [M, hspec, Matrix.conjTranspose_mul]
      _ = Sᴴ * (Uᴴ * U) * D * (Uᴴ * U) * S := by
        simp only [Matrix.mul_assoc]
      _ = Sᴴ * D * S := by
        rw [hUU, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hSDS
  have hnormSqM : Complex.normSq M.det = (gramDet Z)⁻¹ := by
    rw [show M = U * S from rfl, Matrix.det_mul, map_mul, hdetU, one_mul]
    rw [show S = Matrix.diagonal (fun i => (s i : ℂ)) from rfl, Matrix.det_diagonal, map_prod]
    rw [hdetH_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [s, Complex.normSq_ofReal]
    rw [← mul_inv, Real.mul_self_sqrt (hlam_pos i).le]
  have hMdet_ne : M.det ≠ 0 := by
    intro h0
    have : Complex.normSq M.det = 0 := by simp [h0]
    rw [hnormSqM] at this
    exact ne_of_gt (inv_pos.mpr hgram_pos) this
  exact ⟨M, hMdet_ne, hgram_pos, hMHM, hnormSqM⟩

private lemma normSq_det_pow_bound (k m : ℕ) (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ W : ComplexMatrix k k,
      Complex.normSq W.det ^ m ≤ K * Real.exp (energy W / 2) := by
  let B : ℝ := Real.sqrt (4 * m : ℝ)
  let K : ℝ := ((k.factorial : ℝ) * B ^ k) ^ (2 * m)
  have hBpos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hKpos : 0 < K := by positivity
  refine ⟨K, hKpos, fun W => ?_⟩
  have hentry : ∀ z : ℂ, ‖z‖ ≤ B * Real.exp (Complex.normSq z / (4 * m)) := by
    intro z
    have h4m : (0 : ℝ) < 4 * m := by positivity
    let t : ℝ := Complex.normSq z / (4 * m)
    have ht : 0 ≤ t := div_nonneg (Complex.normSq_nonneg z) h4m.le
    have hsq : ‖z‖ ^ 2 ≤ (B * (1 + t)) ^ 2 := by
      rw [mul_pow, show B ^ 2 = (4 * m : ℝ) from Real.sq_sqrt h4m.le]
      have hzt : ‖z‖ ^ 2 = 4 * m * t := by
        dsimp [t]
        rw [Complex.normSq_eq_norm_sq]
        field_simp [h4m.ne']
      nlinarith [sq_nonneg t]
    have hlin : ‖z‖ ≤ B * (1 + t) := by
      nlinarith [norm_nonneg z, mul_nonneg hBpos.le (show (0 : ℝ) ≤ 1 + t by linarith)]
    calc
      ‖z‖ ≤ B * (1 + t) := hlin
      _ ≤ B * Real.exp t := by
          gcongr
          linarith [Real.add_one_le_exp t]
  have hdet_bound : ‖W.det‖ ≤ (k.factorial : ℝ) * B ^ k * Real.exp (energy W / (4 * m)) := by
    rw [Matrix.det_apply]
    calc
      ‖∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, W (σ i) i‖
          ≤ ∑ σ : Equiv.Perm (Fin k), ‖Equiv.Perm.sign σ • ∏ i, W (σ i) i‖ :=
            norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin k), ∏ i, ‖W (σ i) i‖ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
            have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul]
      _ ≤ ∑ σ : Equiv.Perm (Fin k), B ^ k * Real.exp (energy W / (4 * m)) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            calc
              ∏ i : Fin k, ‖W (σ i) i‖
                  ≤ ∏ i : Fin k, (B * Real.exp (Complex.normSq (W (σ i) i) / (4 * m))) :=
                    Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hentry _)
              _ = B ^ k * Real.exp ((∑ i : Fin k, Complex.normSq (W (σ i) i)) / (4 * m)) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
                      ← Real.exp_sum, Finset.sum_div]
              _ ≤ B ^ k * Real.exp (energy W / (4 * m)) := by
                    gcongr
                    unfold energy
                    calc
                      ∑ i : Fin k, Complex.normSq (W (σ i) i)
                          ≤ ∑ i : Fin k, ∑ j : Fin k, Complex.normSq (W (σ i) j) :=
                            Finset.sum_le_sum fun i _ =>
                              Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
                      _ = ∑ i : Fin k, ∑ j : Fin k, Complex.normSq (W i j) :=
                            Equiv.sum_comp σ (fun i => ∑ j, Complex.normSq (W i j))
      _ = (k.factorial : ℝ) * B ^ k * Real.exp (energy W / (4 * m)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_assoc]
  rw [Complex.normSq_eq_norm_sq, ← pow_mul]
  calc
    ‖W.det‖ ^ (2 * m)
        ≤ ((k.factorial : ℝ) * B ^ k * Real.exp (energy W / (4 * m))) ^ (2 * m) :=
          pow_le_pow_left₀ (norm_nonneg _) hdet_bound (2 * m)
    _ = K * (Real.exp (energy W / (4 * m))) ^ (2 * m) := by
          rw [mul_pow]
    _ = K * Real.exp (energy W / 2) := by
          congr 1
          rw [← Real.exp_nat_mul]
          congr 1
          have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
          push_cast
          field_simp [hmne]
          ring

private def detMoment (k m : ℕ) : ℝ≥0∞ :=
  ∫⁻ W : ComplexMatrix k k,
    ENNReal.ofReal (Real.exp (-energy W) * Complex.normSq W.det ^ m)
    ∂matrixVolume k k

private lemma detMoment_lt_top (k m : ℕ) (hm : 0 < m) : detMoment k m < ⊤ := by
  obtain ⟨K, hKpos, hbound⟩ := normSq_det_pow_bound k m hm
  have hle : detMoment k m ≤
      ENNReal.ofReal K * ∫⁻ W : ComplexMatrix k k,
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * energy W)) ∂matrixVolume k k := by
    have hmW : Measurable (fun W : ComplexMatrix k k =>
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * energy W))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_energy k k)))
    rw [← lintegral_const_mul _ hmW]
    refine lintegral_mono fun W => ?_
    rw [← ENNReal.ofReal_mul hKpos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hbound W
    calc
      Real.exp (-energy W) * Complex.normSq W.det ^ m
          ≤ Real.exp (-energy W) * (K * Real.exp (energy W / 2)) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = K * (Real.exp (-energy W) * Real.exp (energy W / 2)) := by ring
      _ = K * Real.exp (-(1 / 2 : ℝ) * energy W) := by
            rw [← Real.exp_add]; congr 2; ring
  have hgauss := lintegral_exp_neg_energy_mul k k (show (0 : ℝ) < 1 / 2 by norm_num)
  refine lt_of_le_of_lt hle ?_
  rw [hgauss]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma detMoment_pos (k m : ℕ) : 0 < detMoment k m := by
  let f : ComplexMatrix k k → ℝ := fun W => Real.exp (-energy W) * Complex.normSq W.det ^ m
  have hf_det : Continuous (fun W : ComplexMatrix k k => W.det) := by
    have hdet_eq : (fun W : ComplexMatrix k k => W.det) =
        fun W => ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, W (σ i) i := by
      funext W; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
    exact continuous_finsetProd _ fun i _ => (continuous_apply i).comp (continuous_apply (σ i))
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_energy k k).neg).mul
      ((Complex.continuous_normSq.comp hf_det).pow m)
  have hf1_pos : 0 < f 1 := by
    simp only [f, Matrix.det_one, map_one, one_pow, mul_one]
    exact Real.exp_pos _
  let x0 : Fin k → Fin k → ℂ := (1 : ComplexMatrix k k)
  let U : Set (Fin k → Fin k → ℂ) := {W : ComplexMatrix k k | f 1 / 2 < f W}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf_cont
  have hx0U : x0 ∈ U := by change f 1 / 2 < f 1; linarith
  have hbox : ∃ t : Fin k → Fin k → Set ℂ,
      (∀ i j, IsOpen (t i j) ∧ x0 i j ∈ t i j) ∧
      Set.univ.pi (fun i => Set.univ.pi (t i)) ⊆ U := by
    obtain ⟨I, u, hu, hsub⟩ := (isOpen_pi_iff.mp hU_open) x0 hx0U
    have hinner : ∀ i : Fin k, ∃ v : Fin k → Set ℂ,
        (∀ j, IsOpen (v j) ∧ x0 i j ∈ v j) ∧
        (i ∈ I → Set.univ.pi v ⊆ u i) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨J, w, hw, hsub_i⟩ := (isOpen_pi_iff.mp (hu i hi).1) (x0 i) (hu i hi).2
        refine ⟨fun j => if j ∈ J then w j else Set.univ, fun j => ?_, fun _ x hx => ?_⟩
        · by_cases hj : j ∈ J
          · simp [hj, hw j hj]
          · simp [hj, isOpen_univ]
        · exact hsub_i fun j hj => by
            have hxj := hx j (Set.mem_univ j)
            dsimp only at hxj
            rw [if_pos (Finset.mem_coe.mp hj)] at hxj
            exact hxj
      · exact ⟨fun _ => Set.univ, fun _ => ⟨isOpen_univ, Set.mem_univ _⟩, fun h => (hi h).elim⟩
    choose t ht htsub using hinner
    refine ⟨t, ht, fun x hx => hsub fun i hi => htsub i hi (hx i (Set.mem_univ i))⟩
  obtain ⟨t, ht, hsubU⟩ := hbox
  let S : Set (ComplexMatrix k k) := Set.univ.pi fun i => Set.univ.pi (t i)
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun j => (ht i j).1.measurableSet
  have hS_pos : 0 < matrixVolume k k S := by
    have : SigmaFinite (rowVol k) :=
      Measure.pi.sigmaFinite (μ := fun _ : Fin k => (volume : Measure ℂ))
    change 0 < (Measure.pi fun _ : Fin k => rowVol k) (Set.univ.pi fun i => Set.univ.pi (t i))
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    change (Measure.pi fun _ : Fin k => (volume : Measure ℂ)) (Set.univ.pi (t i)) ≠ 0
    rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
    intro j _
    exact ((ht i j).1.measure_pos volume ⟨x0 i j, (ht i j).2⟩).ne'
  calc
    (0 : ℝ≥0∞) < ENNReal.ofReal (f 1 / 2) * matrixVolume k k S :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' hS_pos.ne'
    _ = ∫⁻ _ in S, ENNReal.ofReal (f 1 / 2) ∂matrixVolume k k := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ W in S, ENNReal.ofReal (f W) ∂matrixVolume k k :=
          setLIntegral_mono' hS_meas fun W hW => ENNReal.ofReal_le_ofReal (le_of_lt (hsubU hW))
    _ ≤ detMoment k m := setLIntegral_le_lintegral _ _

end

end OMA.P_mo_136801

section
open OMA.P_mo_136801 MeasureTheory
open scoped ENNReal BigOperators Matrix
theorem OMA.solution : type_of% @OMA.S_mo_136801.main := by
  intro k m hk hm
  have : SigmaFinite (matrixVolume k k) := sigmaFinite_matrixVolume k k
  have : SigmaFinite (matrixVolume m k) := sigmaFinite_matrixVolume m k
  let μ := (matrixVolume k k).prod (matrixVolume m k)
  let density : ComplexMatrix k k × ComplexMatrix m k → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (-(energy p.1 + energy p.2)) / Real.pi ^ (k * (k + m)))
  have hdens_meas : Measurable density :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp
        (((measurable_energy k k).comp measurable_fst).add
          ((measurable_energy m k).comp measurable_snd)).neg).div_const _)
  have hchart_meas : Measurable (fun p : ComplexMatrix k k × ComplexMatrix m k => p.2 * p.1⁻¹) :=
    (measurable_complex_matrix_mul m k k).comp
      (measurable_snd.prodMk ((measurable_complex_matrix_inv k).comp measurable_fst))
  have hgood_meas : MeasurableSet {p : ComplexMatrix k k × ComplexMatrix m k | p.1.det ≠ 0} :=
    ((measurable_complex_matrix_det k).comp measurable_fst) (measurableSet_singleton 0) |>.compl
  have hbad_zero : μ {p : ComplexMatrix k k × ComplexMatrix m k | p.1.det = 0} = 0 := by
    have hpre : {p : ComplexMatrix k k × ComplexMatrix m k | p.1.det = 0} =
        {A : ComplexMatrix k k | A.det = 0} ×ˢ Set.univ := by ext p; simp
    rw [hpre, Measure.prod_prod, matrixVolume_det_eq_zero k, zero_mul]
  have hprob : IsProbabilityMeasure (haarChart k m) := by
    constructor
    unfold haarChart
    change Measure.map (fun p : ComplexMatrix k k × ComplexMatrix m k => p.2 * p.1⁻¹)
      ((μ.withDensity density).restrict {p | p.1.det ≠ 0}) Set.univ = 1
    rw [Measure.map_apply hchart_meas MeasurableSet.univ, Set.preimage_univ]
    have hae : ∀ᵐ p ∂μ, p ∈ {p : ComplexMatrix k k × ComplexMatrix m k | p.1.det ≠ 0} := by
      rw [ae_iff]; simpa using hbad_zero
    have hres : (μ.withDensity density).restrict {p | p.1.det ≠ 0} = μ.withDensity density :=
      Measure.restrict_eq_self_of_ae_mem (withDensity_absolutelyContinuous μ density hae)
    rw [hres, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hsplit : density = fun p : ComplexMatrix k k × ComplexMatrix m k =>
        ENNReal.ofReal (Real.pi ^ (k * (k + m)))⁻¹ *
          (ENNReal.ofReal (Real.exp (-1 * energy p.1)) *
           ENNReal.ofReal (Real.exp (-1 * energy p.2))) := by
      funext p
      dsimp only [density]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg Real.pi_pos.le _)),
        ← Real.exp_add]
      congr 1
      rw [div_eq_inv_mul]
      congr 2
      ring
    rw [hsplit, lintegral_const_mul _ (by
      exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_energy k k).comp measurable_fst)))).mul
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((measurable_energy m k).comp measurable_snd)))))]
    rw [show μ = (matrixVolume k k).prod (matrixVolume m k) from rfl]
    rw [lintegral_prod_mul
      (f := fun A : ComplexMatrix k k => ENNReal.ofReal (Real.exp (-1 * energy A)))
      (g := fun B : ComplexMatrix m k => ENNReal.ofReal (Real.exp (-1 * energy B)))
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_energy k k)))).aemeasurable
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_energy m k)))).aemeasurable]
    rw [lintegral_exp_neg_energy_mul k k one_pos, lintegral_exp_neg_energy_mul m k one_pos]
    simp only [div_one]
    rw [← ENNReal.ofReal_mul (pow_nonneg Real.pi_pos.le _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg Real.pi_pos.le _)),
      ← pow_add]
    have hexp : k * k + m * k = k * (k + m) := by ring
    rw [hexp, inv_mul_cancel₀ (pow_ne_zero _ Real.pi_pos.ne'), ENNReal.ofReal_one]
  let c : ℝ := (detMoment k m).toReal / Real.pi ^ (k * (k + m))
  have hc_pos : 0 < c := by
    refine div_pos ?_ (pow_pos Real.pi_pos _)
    exact ENNReal.toReal_pos (detMoment_pos k m).ne' (detMoment_lt_top k m hm).ne
  refine ⟨c, hc_pos, hprob, ?_⟩
  refine Measure.ext fun s hs => ?_
  unfold haarChart
  change Measure.map (fun p : ComplexMatrix k k × ComplexMatrix m k => p.2 * p.1⁻¹)
    ((μ.withDensity density).restrict {p | p.1.det ≠ 0}) s =
    (matrixVolume m k).withDensity
      (fun Z => ENNReal.ofReal (c / gramDet Z ^ (k + m))) s
  rw [Measure.map_apply hchart_meas hs, Measure.restrict_apply (hchart_meas hs),
    withDensity_apply _ ((hchart_meas hs).inter hgood_meas), withDensity_apply _ hs]
  rw [← lintegral_indicator ((hchart_meas hs).inter hgood_meas),
    ← lintegral_indicator hs]
  let g : ComplexMatrix m k → ℝ≥0∞ := Set.indicator s 1
  have hg_meas : Measurable g := measurable_const.indicator hs
  have hind_eq : Set.indicator ((fun p : ComplexMatrix k k × ComplexMatrix m k => p.2 * p.1⁻¹) ⁻¹' s ∩
      {p | p.1.det ≠ 0}) density =
      fun p : ComplexMatrix k k × ComplexMatrix m k =>
        Set.indicator {A : ComplexMatrix k k | A.det ≠ 0} 1 p.1 * (g (p.2 * p.1⁻¹) * density p) := by
    funext p
    by_cases hA : p.1.det ≠ 0
    · by_cases hZ : p.2 * p.1⁻¹ ∈ s
      · simp [g, hA, hZ]
      · simp [g, hA, hZ]
    · simp [g, hA]
  rw [hind_eq]
  have hintegrand_meas : Measurable (fun p : ComplexMatrix k k × ComplexMatrix m k =>
      Set.indicator {A : ComplexMatrix k k | A.det ≠ 0} 1 p.1 * (g (p.2 * p.1⁻¹) * density p)) := by
    have hA_meas : MeasurableSet {A : ComplexMatrix k k | A.det ≠ 0} :=
      (measurable_complex_matrix_det k) (measurableSet_singleton 0) |>.compl
    exact ((measurable_const.indicator hA_meas).comp measurable_fst).mul
      ((hg_meas.comp hchart_meas).mul hdens_meas)
  rw [lintegral_prod _ hintegrand_meas.aemeasurable]
  have hinner : ∀ A : ComplexMatrix k k,
      ∫⁻ B, Set.indicator {A : ComplexMatrix k k | A.det ≠ 0} 1 A * (g (B * A⁻¹) * density (A, B))
        ∂matrixVolume m k =
      Set.indicator {A : ComplexMatrix k k | A.det ≠ 0} 1 A *
        ∫⁻ Z, g Z * (ENNReal.ofReal (Complex.normSq A.det ^ m) * density (A, Z * A))
          ∂matrixVolume m k := by
    intro A
    by_cases hA : A.det ≠ 0
    · simp only [Set.indicator_of_mem (show A ∈ {A | A.det ≠ 0} from hA), Pi.one_apply, one_mul]
      have hf_meas : Measurable (fun B : ComplexMatrix m k => g (B * A⁻¹) * density (A, B)) :=
        (hg_meas.comp ((measurable_complex_matrix_mul m k k).comp
          (measurable_id.prodMk measurable_const))).mul
          (hdens_meas.comp (measurable_const.prodMk measurable_id))
      rw [lintegral_mul_right_matrixVolume A hA hf_meas]
      have hcancel : ∀ Z : ComplexMatrix m k, (Z * A) * A⁻¹ = Z := fun Z => by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
      simp_rw [hcancel]
      have hZA_meas : Measurable (fun Z : ComplexMatrix m k => g Z * density (A, Z * A)) :=
        hg_meas.mul (hdens_meas.comp
          (measurable_const.prodMk ((measurable_complex_matrix_mul m k k).comp
            (measurable_id.prodMk measurable_const))))
      rw [← lintegral_const_mul _ hZA_meas]
      refine lintegral_congr fun Z => ?_
      ring
    · simp [hA]
  simp_rw [hinner]
  have hdrop : (∫⁻ A, Set.indicator {A : ComplexMatrix k k | A.det ≠ 0} 1 A *
      ∫⁻ Z, g Z * (ENNReal.ofReal (Complex.normSq A.det ^ m) * density (A, Z * A))
        ∂matrixVolume m k ∂matrixVolume k k) =
      ∫⁻ A, ∫⁻ Z, g Z * (ENNReal.ofReal (Complex.normSq A.det ^ m) * density (A, Z * A))
        ∂matrixVolume m k ∂matrixVolume k k := by
    refine lintegral_congr_ae ?_
    have haeA : ∀ᵐ A ∂matrixVolume k k, A.det ≠ 0 := by
      rw [ae_iff]; simpa using matrixVolume_det_eq_zero k
    filter_upwards [haeA] with A hA
    simp [hA]
  rw [hdrop]
  have hmeas_AZ : Measurable (fun p : ComplexMatrix k k × ComplexMatrix m k =>
      g p.2 * (ENNReal.ofReal (Complex.normSq p.1.det ^ m) * density (p.1, p.2 * p.1))) :=
    (hg_meas.comp measurable_snd).mul
      (((ENNReal.measurable_ofReal.comp
        ((Complex.continuous_normSq.measurable.comp
          ((measurable_complex_matrix_det k).comp measurable_fst)).pow_const m))).mul
        (hdens_meas.comp (measurable_fst.prodMk
          ((measurable_complex_matrix_mul m k k).comp (measurable_snd.prodMk measurable_fst)))))
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_AZ.aemeasurable]
  refine lintegral_congr fun Z => ?_
  rw [lintegral_const_mul _ (by
    exact ((ENNReal.measurable_ofReal.comp
      ((Complex.continuous_normSq.measurable.comp (measurable_complex_matrix_det k)).pow_const m))).mul
      (hdens_meas.comp (measurable_id.prodMk
        ((measurable_complex_matrix_mul m k k).comp (measurable_const.prodMk measurable_id)))))]
  have hdensZ : ∀ A : ComplexMatrix k k,
      ENNReal.ofReal (Complex.normSq A.det ^ m) * density (A, Z * A) =
      ENNReal.ofReal (Real.pi ^ (k * (k + m)))⁻¹ *
        ENNReal.ofReal (Real.exp (-(energy A + energy (Z * A))) * Complex.normSq A.det ^ m) := by
    intro A
    simp only [density, div_eq_inv_mul]
    rw [← ENNReal.ofReal_mul (pow_nonneg (Complex.normSq_nonneg _) m),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg Real.pi_pos.le _))]
    congr 1; ring
  simp_rw [hdensZ]
  have hmeas_phi : Measurable (fun A : ComplexMatrix k k =>
      ENNReal.ofReal (Real.exp (-(energy A + energy (Z * A))) * Complex.normSq A.det ^ m)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp
        ((measurable_energy k k).add
          ((measurable_energy m k).comp
            ((measurable_complex_matrix_mul m k k).comp
              (measurable_const.prodMk measurable_id)))).neg).mul
        ((Complex.continuous_normSq.measurable.comp (measurable_complex_matrix_det k)).pow_const m))
  rw [lintegral_const_mul _ hmeas_phi]
  obtain ⟨M, hMdet, hgram_pos, hMHM, hnormSqM⟩ := gram_whitening Z
  rw [lintegral_mul_left_matrixVolume M hMdet hmeas_phi]
  have htrans : ∀ W : ComplexMatrix k k,
      ENNReal.ofReal (Real.exp (-(energy (M * W) + energy (Z * (M * W)))) *
        Complex.normSq (M * W).det ^ m) =
      ENNReal.ofReal ((gramDet Z)⁻¹ ^ m) *
        ENNReal.ofReal (Real.exp (-energy W) * Complex.normSq W.det ^ m) := by
    intro W
    have hen : energy (M * W) + energy (Z * (M * W)) = energy W := by
      rw [energy_add_mul, energy_eq_trace_re W]
      congr 2
      calc
        (M * W)ᴴ * (1 + Zᴴ * Z) * (M * W)
            = Wᴴ * (Mᴴ * (1 + Zᴴ * Z) * M) * W := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Wᴴ * W := by rw [hMHM, Matrix.mul_one]
    have hdetW : Complex.normSq (M * W).det ^ m =
        (gramDet Z)⁻¹ ^ m * Complex.normSq W.det ^ m := by
      rw [Matrix.det_mul, map_mul, hnormSqM, mul_pow]
    rw [hen, hdetW, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hgram_pos.le) m)]
    congr 1; ring
  simp_rw [htrans]
  have hmeas_W : Measurable (fun W : ComplexMatrix k k =>
      ENNReal.ofReal (Real.exp (-energy W) * Complex.normSq W.det ^ m)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_energy k k).neg).mul
        ((Complex.continuous_normSq.measurable.comp (measurable_complex_matrix_det k)).pow_const m))
  rw [lintegral_const_mul _ hmeas_W]
  have hval : ENNReal.ofReal (Real.pi ^ (k * (k + m)))⁻¹ *
    (ENNReal.ofReal (Complex.normSq M.det ^ k) *
      (ENNReal.ofReal ((gramDet Z)⁻¹ ^ m) *
        ∫⁻ W : ComplexMatrix k k,
          ENNReal.ofReal (Real.exp (-energy W) * Complex.normSq W.det ^ m)
          ∂matrixVolume k k)) =
    ENNReal.ofReal (c / gramDet Z ^ (k + m)) := by
    change ENNReal.ofReal (Real.pi ^ (k * (k + m)))⁻¹ *
      (ENNReal.ofReal (Complex.normSq M.det ^ k) *
        (ENNReal.ofReal ((gramDet Z)⁻¹ ^ m) * detMoment k m)) =
      ENNReal.ofReal (c / gramDet Z ^ (k + m))
    rw [hnormSqM, ← ENNReal.ofReal_toReal (detMoment_lt_top k m hm).ne]
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hgram_pos.le) m),
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hgram_pos.le) k),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg Real.pi_pos.le _))]
    congr 1
    simp only [c]
    rw [pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow, inv_pow]
    ring
  rw [hval]
  by_cases hZs : Z ∈ s <;> simp [g, hZs]
end
