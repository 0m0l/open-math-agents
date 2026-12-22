import OMAReductions.R_wp_spectral_gap_conjecture_R1
import Mathlib

noncomputable section SpectralGapZeroOneLaw

open Filter MeasureTheory Set Real OMA.S_wp_spectral_gap_conjecture
open scoped Matrix ENNReal

local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩

local instance : SecondCountableTopology SU2 := by
  let emb : SU2 → (Fin 2 → Fin 2 → ℂ) := fun A i j => A.1 i j
  have hi : Topology.IsInducing emb := ⟨rfl⟩
  exact hi.secondCountableTopology

local instance : IsTopologicalGroup SU2 where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

private lemma su2_entry_norm_le_one (A : SU2) (i j : Fin 2) : ‖A.1 i j‖ ≤ 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B i i) hu
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Fin.sum_univ_two] at h
  have h' : Complex.normSq (A.1 i 0) + Complex.normSq (A.1 i 1) = 1 := by
    apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj, starRingEnd_apply] using h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h'
  fin_cases j
  · change ‖A.1 i 0‖ ≤ 1; nlinarith [sq_nonneg ‖A.1 i 1‖, norm_nonneg (A.1 i 0)]
  · change ‖A.1 i 1‖ ≤ 1; nlinarith [sq_nonneg ‖A.1 i 0‖, norm_nonneg (A.1 i 1)]

private lemma compact_su2 : IsCompact (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hc : IsClosed (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    change IsClosed ((Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∩
      (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det) ⁻¹' {1})
    exact isClosed_unitary.inter (isClosed_singleton.preimage (by fun_prop))
  apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hc
  intro A hA i j
  simpa [Metric.mem_closedBall, dist_zero_right] using su2_entry_norm_le_one ⟨A, hA⟩ i j

local instance : CompactSpace SU2 := isCompact_iff_compactSpace.mp compact_su2

private lemma cMap_integrable (μ : Measure SU2) [IsFiniteMeasure μ] (f : C(SU2, ℝ)) :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private def integralCLM (μ : Measure SU2) [IsProbabilityMeasure μ] : C(SU2, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (cMap_integrable μ f) (cMap_integrable μ g)
      map_smul' := fun c f => by simp [integral_const_mul] }
    1
    (fun f => by
      calc ‖∫ x, f x ∂μ‖
        _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖f‖ ∂μ :=
            integral_mono (cMap_integrable μ f).norm (integrable_const ‖f‖)
              (fun x => f.norm_coe_le_norm x)
        _ = 1 * ‖f‖ := by simp)

private lemma continuous_integral_cMap (μ : Measure SU2) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(SU2, ℝ) => ∫ x, f x ∂μ) :=
  (integralCLM μ).continuous

private lemma continuous_const_cMap : Continuous (fun c : ℝ => ContinuousMap.const SU2 c) := by
  refine Metric.continuous_iff.mpr fun c ε hε => ⟨ε, hε, fun c' hc' => ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  simpa using hc'

private lemma continuous_dirichlet_in_U (μ : Measure SU2) [IsProbabilityMeasure μ]
    {n : ℕ} (g : C(SU2, ℝ)) (j : Fin n) :
    Continuous (fun U : Fin n → SU2 => ∫ x, (g (U j * x) - g x) ^ 2 ∂μ) := by
  let F : C((Fin n → SU2) × SU2, ℝ) :=
    ⟨fun p => (g (p.1 j * p.2) - g p.2) ^ 2, by fun_prop⟩
  change Continuous ((fun h : C(SU2, ℝ) => ∫ x, h x ∂μ) ∘ F.curry)
  exact (continuous_integral_cMap μ).comp F.curry.continuous

private lemma measurableSet_hasSpectralGap (μ : Measure SU2) [IsProbabilityMeasure μ] :
    MeasurableSet {U : Fin 2 → SU2 | HasSpectralGap μ U} := by
  let d : ℕ → C(SU2, ℝ) := TopologicalSpace.denseSeq C(SU2, ℝ)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq C(SU2, ℝ)
  let proj0 : C(SU2, ℝ) → C(SU2, ℝ) := fun h => h - ContinuousMap.const SU2 (∫ x, h x ∂μ)
  have hproj_cont : Continuous proj0 :=
    continuous_id.sub (continuous_const_cMap.comp (continuous_integral_cMap μ))
  have hproj_mean : ∀ h : C(SU2, ℝ), (∫ x, proj0 h x ∂μ) = 0 := by
    intro h
    simp only [proj0, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    rw [integral_sub (cMap_integrable μ h) (integrable_const _)]
    simp
  let g : ℕ → C(SU2, ℝ) := fun k => proj0 (d k)
  have hEq : {U : Fin 2 → SU2 | HasSpectralGap μ U} =
      ⋃ m : ℕ, ⋂ k : ℕ,
        {U : Fin 2 → SU2 |
          (1 / ((m : ℝ) + 1)) * (∫ x, (g k x) ^ 2 ∂μ) ≤
            ∑ j : Fin 2, ∫ x, (g k (U j * x) - g k x) ^ 2 ∂μ} := by
    ext U
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨δ, hδ, hgap⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine ⟨m, fun k => ?_⟩
      have h1 := hgap (g k) (hproj_mean (d k))
      have hnn : 0 ≤ ∫ x, (g k x) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right hm.le hnn).trans h1
    · rintro ⟨m, hm⟩
      refine ⟨1 / ((m : ℝ) + 1), by positivity, fun f hf => ?_⟩
      let L : C(SU2, ℝ) → ℝ := fun h => (1 / ((m : ℝ) + 1)) * ∫ x, ((h ^ 2 : C(SU2, ℝ)) x) ∂μ
      let R : C(SU2, ℝ) → ℝ := fun h =>
        ∑ j : Fin 2, ∫ x, (((h.comp ⟨fun x => U j * x, by fun_prop⟩ - h) ^ 2 : C(SU2, ℝ)) x) ∂μ
      have hL : Continuous (L ∘ proj0) :=
        (continuous_const.mul ((continuous_integral_cMap μ).comp (continuous_pow 2))).comp hproj_cont
      have hR : Continuous (R ∘ proj0) := by
        refine (continuous_finsetSum _ fun j _ => ?_).comp hproj_cont
        refine (continuous_integral_cMap μ).comp ?_
        exact ((ContinuousMap.continuous_precomp _).sub continuous_id).pow 2
      have hclosed : IsClosed {h : C(SU2, ℝ) | (L ∘ proj0) h ≤ (R ∘ proj0) h} :=
        isClosed_le hL hR
      have hall : ∀ h : C(SU2, ℝ), (L ∘ proj0) h ≤ (R ∘ proj0) h :=
        fun h => hd.induction_on h hclosed (fun k => hm k)
      have hf0 : proj0 f = f := by ext x; simp [proj0, hf]
      have hres := hall f
      simpa only [Function.comp_apply, hf0, L, R, ContinuousMap.pow_apply,
        ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk] using hres
  rw [hEq]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k => IsClosed.measurableSet ?_
  refine isClosed_le continuous_const ?_
  exact continuous_finsetSum _ fun j _ => continuous_dirichlet_in_U μ (g k) j

-- Algebraic symmetries of HasSpectralGap (using ONLY IsMulLeftInvariant μ and IsFiniteMeasure μ!)
private lemma hasSpectralGap_conj_imp (μ : Measure SU2) [μ.IsMulLeftInvariant]
    {n : ℕ} (g : SU2) (U : Fin n → SU2)
    (h : HasSpectralGap μ U) : HasSpectralGap μ (fun j => g * U j * g⁻¹) := by
  obtain ⟨δ, hδ, hgap⟩ := h
  refine ⟨δ, hδ, fun f hf => ?_⟩
  let f' : C(SU2, ℝ) := ⟨fun x => f (g * x), by fun_prop⟩
  have hf' : ∫ x, f' x ∂μ = 0 := by
    simpa [f'] using (integral_mul_left_eq_self (fun x => f x) g).trans hf
  have hsq : ∫ x, (f' x) ^ 2 ∂μ = ∫ x, (f x) ^ 2 ∂μ := by
    simpa [f'] using integral_mul_left_eq_self (fun x => (f x) ^ 2) g
  have hdir : ∀ j : Fin n,
      ∫ x, (f' (U j * x) - f' x) ^ 2 ∂μ = ∫ x, (f (g * U j * g⁻¹ * x) - f x) ^ 2 ∂μ := by
    intro j
    calc ∫ x, (f' (U j * x) - f' x) ^ 2 ∂μ
      _ = ∫ x, (f (g * U j * g⁻¹ * (g * x)) - f (g * x)) ^ 2 ∂μ := by
          congr 1; ext x; simp [f', mul_assoc]
      _ = ∫ x, (f (g * U j * g⁻¹ * x) - f x) ^ 2 ∂μ :=
          integral_mul_left_eq_self (fun x => (f (g * U j * g⁻¹ * x) - f x) ^ 2) g
  simpa [hsq, hdir] using hgap f' hf'

private lemma hasSpectralGap_conj_iff (μ : Measure SU2) [μ.IsMulLeftInvariant]
    {n : ℕ} (g : SU2) (U : Fin n → SU2) :
    HasSpectralGap μ (fun j => g * U j * g⁻¹) ↔ HasSpectralGap μ U := by
  constructor
  · intro h
    have h' := hasSpectralGap_conj_imp μ g⁻¹ (fun j => g * U j * g⁻¹) h
    convert h' using 1
    ext j; group
  · exact hasSpectralGap_conj_imp μ g U

private lemma hasSpectralGap_swap_iff (μ : Measure SU2) (U : Fin 2 → SU2) :
    HasSpectralGap μ ![U 1, U 0] ↔ HasSpectralGap μ U := by
  unfold HasSpectralGap
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> (rintro ⟨δ, hδ, h⟩; refine ⟨δ, hδ, fun f hf => ?_⟩; linarith [h f hf])

private lemma dirichlet_inv_eq (μ : Measure SU2) [μ.IsMulLeftInvariant]
    (a : SU2) (f : C(SU2, ℝ)) :
    ∫ x, (f (a⁻¹ * x) - f x) ^ 2 ∂μ = ∫ x, (f (a * x) - f x) ^ 2 ∂μ := by
  calc ∫ x, (f (a⁻¹ * x) - f x) ^ 2 ∂μ
    _ = ∫ x, (f (a⁻¹ * (a * x)) - f (a * x)) ^ 2 ∂μ :=
        (integral_mul_left_eq_self (fun x => (f (a⁻¹ * x) - f x) ^ 2) a).symm
    _ = ∫ x, (f (a * x) - f x) ^ 2 ∂μ := by
        congr 1; ext x; rw [inv_mul_cancel_left]; ring

private lemma dirichlet_mul_le (μ : Measure SU2) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ]
    (a b : SU2) (f : C(SU2, ℝ)) :
    ∫ x, (f (a * b * x) - f x) ^ 2 ∂μ ≤
      2 * ∫ x, (f (a * x) - f x) ^ 2 ∂μ + 2 * ∫ x, (f (b * x) - f x) ^ 2 ∂μ := by
  have h1 : Integrable (fun x => (f (a * b * x) - f x) ^ 2) μ :=
    cMap_integrable μ ⟨fun x => (f (a * b * x) - f x) ^ 2, by fun_prop⟩
  have h2 : Integrable (fun x => (f (a * (b * x)) - f (b * x)) ^ 2) μ :=
    cMap_integrable μ ⟨fun x => (f (a * (b * x)) - f (b * x)) ^ 2, by fun_prop⟩
  have h3 : Integrable (fun x => (f (b * x) - f x) ^ 2) μ :=
    cMap_integrable μ ⟨fun x => (f (b * x) - f x) ^ 2, by fun_prop⟩
  calc ∫ x, (f (a * b * x) - f x) ^ 2 ∂μ
    _ ≤ ∫ x, (2 * (f (a * (b * x)) - f (b * x)) ^ 2 + 2 * (f (b * x) - f x) ^ 2) ∂μ := by
        refine integral_mono h1 ((h2.const_mul 2).add (h3.const_mul 2)) fun x => ?_
        have hmul : a * b * x = a * (b * x) := mul_assoc a b x
        rw [hmul]
        nlinarith [sq_nonneg ((f (a * (b * x)) - f (b * x)) - (f (b * x) - f x))]
    _ = 2 * ∫ x, (f (a * (b * x)) - f (b * x)) ^ 2 ∂μ + 2 * ∫ x, (f (b * x) - f x) ^ 2 ∂μ := by
        rw [integral_add (h2.const_mul 2) (h3.const_mul 2), integral_const_mul, integral_const_mul]
    _ = 2 * ∫ x, (f (a * x) - f x) ^ 2 ∂μ + 2 * ∫ x, (f (b * x) - f x) ^ 2 ∂μ := by
        rw [integral_mul_left_eq_self (fun x => (f (a * x) - f x) ^ 2) b]

private lemma hasSpectralGap_twist_iff (μ : Measure SU2) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ]
    (a b : SU2) :
    HasSpectralGap μ ![a, a * b] ↔ HasSpectralGap μ ![a, b] := by
  constructor
  · rintro ⟨δ, hδ, hgap⟩
    refine ⟨δ / 3, by positivity, fun f hf => ?_⟩
    have h0 := hgap f hf
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 ⊢
    have h1 := dirichlet_mul_le μ a b f
    have hnn : 0 ≤ ∫ x, (f (b * x) - f x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    linarith
  · rintro ⟨δ, hδ, hgap⟩
    refine ⟨δ / 3, by positivity, fun f hf => ?_⟩
    have h0 := hgap f hf
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 ⊢
    have h1 := dirichlet_mul_le μ a⁻¹ (a * b) f
    rw [inv_mul_cancel_left, dirichlet_inv_eq μ a f] at h1
    have hnn : 0 ≤ ∫ x, (f (a * b * x) - f x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    linarith

private lemma hasSpectralGap_of_sq (μ : Measure SU2) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ]
    (a b : SU2) (h : HasSpectralGap μ ![a * a, b]) :
    HasSpectralGap μ ![a, b] := by
  obtain ⟨δ, hδ, hgap⟩ := h
  refine ⟨δ / 4, by positivity, fun f hf => ?_⟩
  have h0 := hgap f hf
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 ⊢
  have h1 := dirichlet_mul_le μ a a f
  have hnn : 0 ≤ ∫ x, (f (b * x) - f x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  linarith


private def su2Mat (z₁ z₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z₁, -star z₂; z₂, star z₁]

private lemma su2Mat_mul (z₁ z₂ w₁ w₂ : ℂ) :
    su2Mat z₁ z₂ * su2Mat w₁ w₂ = su2Mat (z₁ * w₁ - star z₂ * w₂) (z₂ * w₁ + star z₁ * w₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma su2Mat_star (z₁ z₂ : ℂ) :
    star (su2Mat z₁ z₂) = su2Mat (star z₁) (-z₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

private lemma su2Mat_det (z₁ z₂ : ℂ) :
    (su2Mat z₁ z₂).det = ((Complex.normSq z₁ + Complex.normSq z₂ : ℝ) : ℂ) := by
  simp only [su2Mat, Matrix.det_fin_two_of, Complex.ofReal_add, ← Complex.mul_conj, starRingEnd_apply]
  change z₁ * star z₁ - -star z₂ * z₂ = z₁ * star z₁ + z₂ * star z₂
  ring

private lemma su2Mat_one : su2Mat 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

private def su2Mk (z₁ z₂ : ℂ) (h : Complex.normSq z₁ + Complex.normSq z₂ = 1) : SU2 :=
  ⟨su2Mat z₁ z₂, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hdet : (su2Mat z₁ z₂).det = 1 := by rw [su2Mat_det, h, Complex.ofReal_one]
    refine ⟨?_, hdet⟩
    rw [su2Mat_star, su2Mat_mul]
    have h1 : z₁ * star z₁ - star z₂ * (-z₂) = 1 := by
      calc z₁ * star z₁ - star z₂ * (-z₂) = z₁ * star z₁ + z₂ * star z₂ := by ring
        _ = ((Complex.normSq z₁ + Complex.normSq z₂ : ℝ) : ℂ) := by
            simp only [Complex.ofReal_add, ← Complex.mul_conj, starRingEnd_apply]
        _ = 1 := by rw [h, Complex.ofReal_one]
    have h2 : z₂ * star z₁ + star z₁ * (-z₂) = 0 := by ring
    rw [h1, h2, su2Mat_one]⟩

@[simp]
private lemma su2Mk_val (z₁ z₂ : ℂ) (h : Complex.normSq z₁ + Complex.normSq z₂ = 1) :
    (su2Mk z₁ z₂ h).1 = su2Mat z₁ z₂ := rfl

private lemma su2_eq_su2Mat (A : SU2) :
    A.1 = su2Mat (A.1 0 0) (A.1 1 0) ∧
      Complex.normSq (A.1 0 0) + Complex.normSq (A.1 1 0) = 1 := by
  obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp A.2
  have hsu : star A.1 * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0]
  have hAN : A.1 * N = 1 := by
    have hd : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hd
    · ring
    · ring
    · linear_combination hd
  have hst : star A.1 = N := by
    calc star A.1 = star A.1 * 1 := (mul_one _).symm
      _ = star A.1 * (A.1 * N) := by rw [hAN]
      _ = (star A.1 * A.1) * N := (mul_assoc _ _ _).symm
      _ = 1 * N := by rw [hsu]
      _ = N := one_mul _
  have h11 : A.1 1 1 = star (A.1 0 0) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hst
    simpa [N, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using this.symm
  have h01 : A.1 0 1 = -star (A.1 1 0) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hst
    simp only [N, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    calc A.1 0 1 = -(-A.1 0 1) := (neg_neg _).symm
      _ = -star (A.1 1 0) := by rw [← this]
  have hmat : A.1 = su2Mat (A.1 0 0) (A.1 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, h11, h01]
  refine ⟨hmat, ?_⟩
  have hd' : ((Complex.normSq (A.1 0 0) + Complex.normSq (A.1 1 0) : ℝ) : ℂ) = 1 := by
    rw [← su2Mat_det, ← hmat, hdet]
  exact_mod_cast hd'

private abbrev E2C := EuclideanSpace ℂ (Fin 2)

private def toMat : E2C →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := su2Mat (x 0) (x 1)
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> (simp [su2Mat]; try ring)
  map_smul' c x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [su2Mat, Complex.real_smul, star_mul, Complex.conj_ofReal]; try ring)

private def ofMat : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] E2C where
  toFun M := WithLp.toLp 2 ![M 0 0, M 1 0]
  map_add' M N := by ext i; fin_cases i <;> simp
  map_smul' c M := by ext i; fin_cases i <;> simp

private lemma ofMat_toMat (x : E2C) : ofMat (toMat x) = x := by
  ext i; fin_cases i <;> simp [ofMat, toMat, su2Mat]

private lemma toMat_ofMat_su2Mat (z₁ z₂ : ℂ) : toMat (ofMat (su2Mat z₁ z₂)) = su2Mat z₁ z₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofMat, toMat, su2Mat]

private lemma toMat_mul_mem (x y : E2C) :
    toMat (ofMat (toMat x * toMat y)) = toMat x * toMat y := by
  change toMat (ofMat (su2Mat (x 0) (x 1) * su2Mat (y 0) (y 1))) =
    su2Mat (x 0) (x 1) * su2Mat (y 0) (y 1)
  rw [su2Mat_mul, toMat_ofMat_su2Mat]

private lemma toMat_left_su2 (B : SU2) (x : E2C) :
    toMat (ofMat (B.1 * toMat x)) = B.1 * toMat x := by
  obtain ⟨hB, _⟩ := su2_eq_su2Mat B
  have hB' : toMat (ofMat B.1) = B.1 := by
    conv_lhs => rw [hB]
    rw [toMat_ofMat_su2Mat, ← hB]
  conv_lhs => rw [← hB']
  rw [toMat_mul_mem, hB']

private lemma toMat_right_su2 (B : SU2) (x : E2C) :
    toMat (ofMat (toMat x * B.1)) = toMat x * B.1 := by
  obtain ⟨hB, _⟩ := su2_eq_su2Mat B
  have hB' : toMat (ofMat B.1) = B.1 := by
    conv_lhs => rw [hB]
    rw [toMat_ofMat_su2Mat, ← hB]
  conv_lhs => rw [← hB']
  rw [toMat_mul_mem, hB']

private lemma det_toMat (x : E2C) : (toMat x).det = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  change (su2Mat (x 0) (x 1)).det = ((‖x‖ ^ 2 : ℝ) : ℂ)
  rw [su2Mat_det, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Complex.normSq_eq_norm_sq]

private def leftActL (B : SU2) : E2C ≃ₗᵢ[ℝ] E2C where
  toFun x := ofMat (B.1 * toMat x)
  map_add' x y := by simp [mul_add, map_add]
  map_smul' c x := by simp [map_smul]
  invFun x := ofMat (B⁻¹.1 * toMat x)
  left_inv x := by
    simp only [toMat_left_su2]
    have h1 : B⁻¹.1 * (B.1 * toMat x) = toMat x := by
      rw [← mul_assoc, show B⁻¹.1 * B.1 = 1 from congrArg Subtype.val (inv_mul_cancel B), one_mul]
    rw [h1, ofMat_toMat]
  right_inv x := by
    simp only [toMat_left_su2]
    have h1 : B.1 * (B⁻¹.1 * toMat x) = toMat x := by
      rw [← mul_assoc, show B.1 * B⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel B), one_mul]
    rw [h1, ofMat_toMat]
  norm_map' x := by
    change ‖ofMat (B.1 * toMat x)‖ = ‖x‖
    have hsq : ‖ofMat (B.1 * toMat x)‖ ^ 2 = ‖x‖ ^ 2 := by
      apply Complex.ofReal_inj.mp
      rw [← det_toMat, toMat_left_su2, Matrix.det_mul,
        (Matrix.mem_specialUnitaryGroup_iff.mp B.2).2, one_mul, det_toMat]
    nlinarith [norm_nonneg (ofMat (B.1 * toMat x)), norm_nonneg x]

private def rightActL (B : SU2) : E2C ≃ₗᵢ[ℝ] E2C where
  toFun x := ofMat (toMat x * B.1)
  map_add' x y := by simp [add_mul, map_add]
  map_smul' c x := by simp [map_smul]
  invFun x := ofMat (toMat x * B⁻¹.1)
  left_inv x := by
    simp only [toMat_right_su2]
    have h1 : (toMat x * B.1) * B⁻¹.1 = toMat x := by
      rw [mul_assoc, show B.1 * B⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel B), mul_one]
    rw [h1, ofMat_toMat]
  right_inv x := by
    simp only [toMat_right_su2]
    have h1 : (toMat x * B⁻¹.1) * B.1 = toMat x := by
      rw [mul_assoc, show B⁻¹.1 * B.1 = 1 from congrArg Subtype.val (inv_mul_cancel B), mul_one]
    rw [h1, ofMat_toMat]
  norm_map' x := by
    change ‖ofMat (toMat x * B.1)‖ = ‖x‖
    have hsq : ‖ofMat (toMat x * B.1)‖ ^ 2 = ‖x‖ ^ 2 := by
      apply Complex.ofReal_inj.mp
      rw [← det_toMat, toMat_right_su2, Matrix.det_mul,
        (Matrix.mem_specialUnitaryGroup_iff.mp B.2).2, mul_one, det_toMat]
    nlinarith [norm_nonneg (ofMat (toMat x * B.1)), norm_nonneg x]

private def gaussDens (x : E2C) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2 * Real.exp (-(‖x‖ ^ 2) / 2))

private def γ₄ : Measure E2C := volume.withDensity gaussDens

private lemma measurePreserving_isom_γ₄ (L : E2C ≃ₗᵢ[ℝ] E2C) :
    MeasurePreserving L γ₄ γ₄ := by
  have hm : Measurable L := L.continuous.measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, γ₄, withDensity_apply _ hs, withDensity_apply _ (hm hs)]
  have h1 := L.measurePreserving.setLIntegral_comp_emb
    L.toHomeomorph.toMeasurableEquiv.measurableEmbedding gaussDens (L ⁻¹' s)
  have hpre : (L : E2C → E2C) '' (L ⁻¹' s) = s := L.surjective.image_preimage s
  rw [hpre] at h1
  rw [← h1]
  refine setLIntegral_congr_fun (hm hs) fun x _ => ?_
  simp [gaussDens, L.norm_map]

private def projSU2 (x : E2C) : SU2 :=
  if hx : x = 0 then 1
  else su2Mk ((‖x‖⁻¹ : ℝ) • x 0) ((‖x‖⁻¹ : ℝ) • x 1) (by
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hsq : Complex.normSq (x 0) + Complex.normSq (x 1) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Complex.normSq_eq_norm_sq]
    simp only [Complex.real_smul, map_mul, Complex.normSq_ofReal]
    calc ‖x‖⁻¹ * ‖x‖⁻¹ * Complex.normSq (x 0) + ‖x‖⁻¹ * ‖x‖⁻¹ * Complex.normSq (x 1)
      _ = (‖x‖ ^ 2)⁻¹ * (Complex.normSq (x 0) + Complex.normSq (x 1)) := by ring
      _ = (‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2 := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hnx))

private lemma projSU2_val_of_ne_zero {x : E2C} (hx : x ≠ 0) :
    (projSU2 x).1 = (‖x‖⁻¹ : ℝ) • toMat x := by
  rw [← LinearMap.map_smul]
  simp only [projSU2, dif_neg hx, su2Mk]
  rfl

private lemma measurable_projSU2 : Measurable projSU2 := by
  let U : Set E2C := {0}ᶜ
  have hU : MeasurableSet U := isOpen_compl_singleton.measurableSet
  let fU : U → SU2 := U.domRestrict projSU2
  have hfU_cont : Continuous fU := by
    refine continuous_induced_rng.mpr ?_
    have h0 : (fun y : U => (fU y).1) = (fun y : U => (‖y.1‖⁻¹ : ℝ) • toMat y.1) := by
      ext y i j
      rw [show fU y = projSU2 y.1 from rfl, projSU2_val_of_ne_zero y.2]
    change Continuous (fun y : U => (fU y).1)
    rw [h0]
    exact (Continuous.inv₀ (continuous_norm.comp continuous_subtype_val)
      (fun y => norm_ne_zero_iff.mpr y.2)).smul
      (toMat.continuous_of_finiteDimensional.comp continuous_subtype_val)
  intro s hs
  have h1 : projSU2 ⁻¹' s = Subtype.val '' (fU ⁻¹' s) ∪ ({0} ∩ projSU2 ⁻¹' s) := by
    ext x
    by_cases hx : x = 0
    · simp [hx, U]
    · simp [hx, U, fU]
  rw [h1]
  refine MeasurableSet.union ?_ ?_
  · exact (MeasurableEmbedding.subtype_coe hU).measurableSet_image.mpr (hfU_cont.measurable hs)
  · by_cases h0 : (1 : SU2) ∈ s
    · have : ({0} : Set E2C) ∩ projSU2 ⁻¹' s = {0} := by
        ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, and_iff_left_iff_imp]
        rintro rfl; simpa [projSU2] using h0
      rw [this]; exact measurableSet_singleton 0
    · have : ({0} : Set E2C) ∩ projSU2 ⁻¹' s = ∅ := by
        ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl; simpa [projSU2] using h0
      rw [this]; exact MeasurableSet.empty

private lemma projSU2_leftActL (B : SU2) {x : E2C} (hx : x ≠ 0) :
    projSU2 (leftActL B x) = B * projSU2 x := by
  have hx' : leftActL B x ≠ 0 := fun h =>
    hx (norm_eq_zero.mp (by simpa [h] using ((leftActL B).norm_map x).symm))
  apply Subtype.ext
  change (projSU2 (leftActL B x)).1 = B.1 * (projSU2 x).1
  rw [projSU2_val_of_ne_zero hx', projSU2_val_of_ne_zero hx, (leftActL B).norm_map]
  change (‖x‖⁻¹ : ℝ) • toMat (ofMat (B.1 * toMat x)) = B.1 * (‖x‖⁻¹ • toMat x)
  rw [toMat_left_su2, mul_smul_comm]

private lemma projSU2_rightActL (B : SU2) {x : E2C} (hx : x ≠ 0) :
    projSU2 (rightActL B x) = projSU2 x * B := by
  have hx' : rightActL B x ≠ 0 := fun h =>
    hx (norm_eq_zero.mp (by simpa [h] using ((rightActL B).norm_map x).symm))
  apply Subtype.ext
  change (projSU2 (rightActL B x)).1 = (projSU2 x).1 * B.1
  rw [projSU2_val_of_ne_zero hx', projSU2_val_of_ne_zero hx, (rightActL B).norm_map]
  change (‖x‖⁻¹ : ℝ) • toMat (ofMat (toMat x * B.1)) = (‖x‖⁻¹ • toMat x) * B.1
  rw [toMat_right_su2, smul_mul_assoc]

private lemma γ₄_singleton_zero : γ₄ ({0} : Set E2C) = 0 := by
  have hv : (volume : Measure E2C) ({0} : Set E2C) = 0 := measure_singleton (0 : E2C)
  exact withDensity_absolutelyContinuous volume gaussDens hv

private lemma exists_μ₀ : ∃ m : Measure SU2, m = γ₄.map projSU2 := ⟨γ₄.map projSU2, rfl⟩

private def μ₀ : Measure SU2 := exists_μ₀.choose

private lemma μ₀_def : μ₀ = γ₄.map projSU2 := exists_μ₀.choose_spec

private lemma μ₀_isMulLeftInvariant : μ₀.IsMulLeftInvariant where
  map_mul_left_eq_self B := by
    rw [μ₀_def]
    have hmB : Measurable (fun A : SU2 => B * A) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hmB measurable_projSU2]
    have hae : ((fun A => B * A) ∘ projSU2) =ᵐ[γ₄] (projSU2 ∘ leftActL B) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) γ₄_singleton_zero
      by_contra hne
      exact hx (projSU2_leftActL B hne).symm
    rw [Measure.map_congr hae, ← Measure.map_map measurable_projSU2 (leftActL B).continuous.measurable,
      (measurePreserving_isom_γ₄ (leftActL B)).map_eq]

private lemma μ₀_isMulRightInvariant : μ₀.IsMulRightInvariant where
  map_mul_right_eq_self B := by
    rw [μ₀_def]
    have hmB : Measurable (fun A : SU2 => A * B) := (continuous_id.mul continuous_const).measurable
    rw [Measure.map_map hmB measurable_projSU2]
    have hae : ((fun A => A * B) ∘ projSU2) =ᵐ[γ₄] (projSU2 ∘ rightActL B) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx => ?_) γ₄_singleton_zero
      by_contra hne
      exact hx (projSU2_rightActL B hne).symm
    rw [Measure.map_congr hae, ← Measure.map_map measurable_projSU2 (rightActL B).continuous.measurable,
      (measurePreserving_isom_γ₄ (rightActL B)).map_eq]

private lemma lintegral_complex_gauss :
    ∫⁻ z : ℂ, ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2) / 2)) = 1 := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have h1 : ∀ p : ℝ × ℝ, p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi →
      ENNReal.ofReal p.1 • ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖Complex.polarCoord.symm p‖ ^ 2) / 2)) =
        ENNReal.ofReal (p.1 * Real.exp (-(p.1 ^ 2) / 2)) * ENNReal.ofReal (2 * Real.pi)⁻¹ := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hr0 : 0 < r := hr
    change ENNReal.ofReal r * ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖Complex.polarCoord.symm (r, θ)‖ ^ 2) / 2)) =
      ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) * ENNReal.ofReal (2 * Real.pi)⁻¹
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr0,
      ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h1]
  change ∫⁻ p : ℝ × ℝ, _ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict _ = 1
  rw [← Measure.prod_restrict (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi),
    lintegral_prod _ (by fun_prop)]
  have hθ : ∀ r : ℝ,
      ∫⁻ _ : ℝ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) * ENNReal.ofReal (2 * Real.pi)⁻¹ =
        ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) := by
    intro r
    rw [setLIntegral_const, Real.volume_Ioo]
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hpi.ne', ENNReal.ofReal_one, mul_one]
  simp_rw [hθ]
  let sq2 : ℝ → ℝ := fun r => r ^ 2 / 2
  have himg : sq2 '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi, sq2]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hu
      refine ⟨Real.sqrt (2 * u), by positivity, ?_⟩
      rw [Real.sq_sqrt (by positivity)]; ring
  have hinj : InjOn sq2 (Ioi 0) := by
    intro x hx y hy hxy
    change 0 < x at hx; change 0 < y at hy
    dsimp [sq2] at hxy
    nlinarith
  have hder : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt sq2 r (Ioi 0) r := by
    intro r _
    have hd : HasDerivAt sq2 r r := by
      simpa [sq2] using ((hasDerivAt_pow 2 r).div_const 2)
    exact hd.hasDerivWithinAt
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj
    (fun u => ENNReal.ofReal (Real.exp (-u)))
  rw [himg] at hsub
  have h2 : ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal |r| * ENNReal.ofReal (Real.exp (-sq2 r)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    dsimp [sq2] at hr ⊢
    rw [abs_of_pos hr, ← ENNReal.ofReal_mul hr.le, neg_div]
  rw [h2, ← hsub]
  have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) volume := by
    simpa using integrableOn_exp_neg_Ioi (0 : ℝ)
  rw [← ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun u => (Real.exp_pos _).le)]
  have hftc : ∫ u : ℝ in Ioi 0, Real.exp (-u) = 0 - (-Real.exp (-0)) := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto (f := fun u : ℝ => -Real.exp (-u))
      (Continuous.continuousWithinAt (by fun_prop))
      (fun u _ => ?_)
      hexp_int ?_
    · convert ((hasDerivAt_neg u).exp).fun_neg using 1; ring
    · simpa using tendsto_exp_neg_atTop_nhds_zero.neg
  rw [hftc]; simp

private def eR4toE2C : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] E2C where
  toFun v := WithLp.toLp 2 ![↑(v 0) + ↑(v 1) * Complex.I, ↑(v 2) + ↑(v 3) * Complex.I]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp [Complex.real_smul] <;> ring
  invFun z := WithLp.toLp 2 ![(z 0).re, (z 0).im, (z 1).re, (z 1).im]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp [Complex.re_add_im]
  norm_map' v := by
    change ‖(WithLp.toLp 2 ![↑(v 0) + ↑(v 1) * Complex.I, ↑(v 2) + ↑(v 3) * Complex.I] : E2C)‖ = ‖v‖
    have hsq : ‖(WithLp.toLp 2 ![↑(v 0) + ↑(v 1) * Complex.I, ↑(v 2) + ↑(v 3) * Complex.I] : E2C)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add_mul_I, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![↑(v 0) + ↑(v 1) * Complex.I, ↑(v 2) + ↑(v 3) * Complex.I] : E2C),
      norm_nonneg v]

private lemma measurePreserving_prod4 :
    MeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (![p.1.1, p.1.2, p.2.1, p.2.2] : Fin 4 → ℝ))
      volume volume := by
  have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (![p.1.1, p.1.2, p.2.1, p.2.2] : Fin 4 → ℝ)) := by
    refine measurable_pi_lambda _ fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (![p.1.1, p.1.2, p.2.1, p.2.2] : Fin 4 → ℝ)) ⁻¹'
      Set.univ.pi s = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp [Fin.forall_fin_succ]; tauto
  rw [hpre]
  change ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) _ = _
  rw [Measure.prod_prod]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (s 0 ×ˢ s 1) *
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) (s 2 ×ˢ s 3) = _
  rw [Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
  ring

private lemma measurePreserving_c2_to_e2c :
    MeasurePreserving (fun p : ℂ × ℂ => (WithLp.toLp 2 ![p.1, p.2] : E2C)) volume volume := by
  have h1 : MeasurePreserving
      (eR4toE2C ∘ WithLp.toLp 2 ∘
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (![q.1.1, q.1.2, q.2.1, q.2.2] : Fin 4 → ℝ)) ∘
        Prod.map Complex.measurableEquivRealProd Complex.measurableEquivRealProd)
      volume volume :=
    eR4toE2C.measurePreserving.comp <|
      (PiLp.volume_preserving_toLp (Fin 4)).comp <|
        measurePreserving_prod4.comp <|
          Complex.volume_preserving_equiv_real_prod.prod Complex.volume_preserving_equiv_real_prod
  convert h1 using 1
  ext ⟨z₁, z₂⟩ i
  fin_cases i <;> simp [eR4toE2C, Complex.re_add_im]

private lemma γ₄_isProbabilityMeasure : IsProbabilityMeasure γ₄ where
  measure_univ := by
    have hgd : Measurable gaussDens := by unfold gaussDens; fun_prop
    rw [γ₄, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← measurePreserving_c2_to_e2c.lintegral_comp hgd]
    have hsplit : ∀ p : ℂ × ℂ,
        gaussDens (WithLp.toLp 2 ![p.1, p.2]) =
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖p.1‖ ^ 2) / 2)) *
            ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖p.2‖ ^ 2) / 2)) := by
      intro ⟨z₁, z₂⟩
      simp only [gaussDens, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show -(‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2 = -(‖z₁‖ ^ 2) / 2 + -(‖z₂‖ ^ 2) / 2 by ring,
        Real.exp_add]
      ring
    simp_rw [hsplit]
    change ∫⁻ p : ℂ × ℂ, _ ∂(volume : Measure ℂ).prod (volume : Measure ℂ) = 1
    rw [lintegral_prod _ (by fun_prop)]
    have hz : ∀ z₁ : ℂ,
        ∫⁻ z₂ : ℂ, ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z₁‖ ^ 2) / 2)) *
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z₂‖ ^ 2) / 2)) =
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z₁‖ ^ 2) / 2)) := fun z₁ => by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_complex_gauss, mul_one]
    simp_rw [hz, lintegral_complex_gauss]

private lemma μ₀_isProbabilityMeasure : IsProbabilityMeasure μ₀ := by
  rw [μ₀_def]
  have := γ₄_isProbabilityMeasure
  exact Measure.isProbabilityMeasure_map measurable_projSU2.aemeasurable

private lemma eq_μ₀ (μ : Measure SU2) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ = μ₀ := by
  have := μ₀_isProbabilityMeasure
  have := μ₀_isMulLeftInvariant
  have := μ₀_isMulRightInvariant
  refine Measure.ext fun S hS => ?_
  let M : Set (SU2 × SU2) := (fun p : SU2 × SU2 => p.1 * p.2) ⁻¹' S
  have hM : MeasurableSet M := (continuous_fst.mul continuous_snd).measurable hS
  have hprod1 : (μ₀.prod μ) M = μ S := by
    rw [Measure.prod_apply hM]
    have hslice : ∀ g : SU2, μ (Prod.mk g ⁻¹' M) = μ S := fun g =>
      measure_preimage_mul μ g S
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]
  have hprod2 : (μ₀.prod μ) M = μ₀ S := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hM,
      Measure.prod_apply (measurable_swap hM)]
    have hslice : ∀ h : SU2, μ₀ (Prod.mk h ⁻¹' (Prod.swap ⁻¹' M)) = μ₀ S := fun h =>
      measure_preimage_mul_right μ₀ h S
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]
  exact hprod1.symm.trans hprod2


private lemma normSq_exp_mul_I (θ : ℝ) : Complex.normSq (Complex.exp (↑θ * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma star_exp_mul_I (θ : ℝ) :
    star (Complex.exp (↑θ * Complex.I)) = Complex.exp (↑(-θ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private def sClamp (s : ℝ) : ℝ := max 0 (min 1 s)

private lemma sClamp_nonneg (s : ℝ) : 0 ≤ sClamp s := le_max_left 0 _
private lemma sClamp_le_one (s : ℝ) : sClamp s ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 s)
private lemma sClamp_eq_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : sClamp s = s := by
  simp [sClamp, min_eq_right hs.2, max_eq_right hs.1]

private def su2PolarRaw (s θ ψ : ℝ) : SU2 :=
  su2Mk (↑(Real.sqrt (1 - sClamp s)) * Complex.exp (↑θ * Complex.I))
        (↑(Real.sqrt (sClamp s)) * Complex.exp (↑ψ * Complex.I)) (by
    simp only [map_mul, Complex.normSq_ofReal, normSq_exp_mul_I, mul_one]
    have h0 : 0 ≤ sClamp s := sClamp_nonneg s
    have h1 : 0 ≤ 1 - sClamp s := sub_nonneg.mpr (sClamp_le_one s)
    rw [← sq, ← sq, Real.sq_sqrt h1, Real.sq_sqrt h0]
    ring)

private lemma exists_su2Polar : ∃ f : ℝ → ℝ → ℝ → SU2, f = su2PolarRaw := ⟨su2PolarRaw, rfl⟩

private def su2Polar : ℝ → ℝ → ℝ → SU2 := exists_su2Polar.choose

private lemma su2Polar_eq : su2Polar = su2PolarRaw := exists_su2Polar.choose_spec

private lemma su2Polar_val (s θ ψ : ℝ) :
    (su2Polar s θ ψ).1 =
      su2Mat (↑(Real.sqrt (1 - sClamp s)) * Complex.exp (↑θ * Complex.I))
             (↑(Real.sqrt (sClamp s)) * Complex.exp (↑ψ * Complex.I)) := by
  rw [su2Polar_eq]; rfl

private lemma continuous_su2Polar :
    Continuous (fun p : ℝ × ℝ × ℝ => su2Polar p.1 p.2.1 p.2.2) := by
  rw [su2Polar_eq]
  refine continuous_induced_rng.mpr ?_
  have hs : Continuous (fun p : ℝ × ℝ × ℝ => sClamp p.1) :=
    continuous_const.max (continuous_const.min continuous_fst)
  change Continuous (fun p : ℝ × ℝ × ℝ =>
    su2Mat (↑(Real.sqrt (1 - sClamp p.1)) * Complex.exp (↑p.2.1 * Complex.I))
           (↑(Real.sqrt (sClamp p.1)) * Complex.exp (↑p.2.2 * Complex.I)))
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> fun_prop

private def D_matRaw (α : ℝ) : SU2 :=
  su2Mk (Complex.exp (↑α * Complex.I)) 0 (by simp [normSq_exp_mul_I])

private lemma exists_D_mat : ∃ f : ℝ → SU2, f = D_matRaw := ⟨D_matRaw, rfl⟩

private def D_mat : ℝ → SU2 := exists_D_mat.choose

private lemma D_mat_eq : D_mat = D_matRaw := exists_D_mat.choose_spec

private lemma D_mat_val (α : ℝ) :
    (D_mat α).1 = su2Mat (Complex.exp (↑α * Complex.I)) 0 := by
  rw [D_mat_eq]; rfl

private lemma continuous_D_mat : Continuous D_mat := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun α : ℝ => (D_mat α).1
  simp_rw [D_mat_val]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> fun_prop

private lemma D_mat_add (α β : ℝ) : D_mat (α + β) = D_mat α * D_mat β := by
  apply Subtype.ext
  change (D_mat (α + β)).1 = (D_mat α).1 * (D_mat β).1
  rw [D_mat_val, D_mat_val, D_mat_val, su2Mat_mul]
  simp only [star_zero, mul_zero, sub_zero, zero_mul, add_zero, Complex.ofReal_add, add_mul,
    Complex.exp_add]

private lemma D_mat_zero : D_mat 0 = 1 := by
  apply Subtype.ext
  change (D_mat 0).1 = 1
  rw [D_mat_val]
  simp [su2Mat_one]

private lemma D_mat_inv (α : ℝ) : (D_mat α)⁻¹ = D_mat (-α) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← D_mat_add, add_neg_cancel, D_mat_zero]

private lemma D_mat_conj_su2Mat (φ : ℝ) (z₁ z₂ : ℂ) :
    (D_mat φ).1 * su2Mat z₁ z₂ * (D_mat φ)⁻¹.1 =
      su2Mat z₁ (Complex.exp (↑(-2 * φ) * Complex.I) * z₂) := by
  rw [D_mat_inv, D_mat_val, D_mat_val, su2Mat_mul, su2Mat_mul, star_exp_mul_I]
  simp only [star_zero, zero_mul, sub_zero, mul_zero, add_zero, zero_add]
  congr 1
  · rw [mul_right_comm, ← Complex.exp_add]
    have : (↑φ : ℂ) * Complex.I + ↑(-φ) * Complex.I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, one_mul]
  · rw [mul_right_comm, ← Complex.exp_add]
    congr 2; push_cast; ring

private def B_mat (s ϑ : ℝ) : SU2 := su2Polar s ϑ 0

private def ΨRaw (α s ϑ : ℝ) : Fin 2 → SU2 := ![D_mat α, B_mat s ϑ]

private lemma exists_Ψ : ∃ f : ℝ → ℝ → ℝ → Fin 2 → SU2, f = ΨRaw := ⟨ΨRaw, rfl⟩

private def Ψ : ℝ → ℝ → ℝ → Fin 2 → SU2 := exists_Ψ.choose

private lemma Ψ_eq : Ψ = ΨRaw := exists_Ψ.choose_spec

private lemma Ψ_def (α s ϑ : ℝ) : Ψ α s ϑ = ![D_mat α, B_mat s ϑ] := by
  rw [Ψ_eq]; rfl

private lemma B_mat_add_two_pi (s ϑ : ℝ) : B_mat s (ϑ + 2 * Real.pi) = B_mat s ϑ := by
  unfold B_mat
  apply Subtype.ext
  rw [su2Polar_val, su2Polar_val]
  have hexp : Complex.exp (↑(ϑ + 2 * Real.pi) * Complex.I) = Complex.exp (↑ϑ * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma Ψ_add_two_pi (α s ϑ : ℝ) : Ψ α s (ϑ + 2 * Real.pi) = Ψ α s ϑ := by
  rw [Ψ_def, Ψ_def, B_mat_add_two_pi]

private lemma continuous_Ψ : Continuous (fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2) := by
  refine continuous_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Ψ_def, Matrix.cons_val_zero]
    exact continuous_D_mat.comp continuous_fst
  · simp only [Ψ_def, B_mat, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact continuous_su2Polar.comp (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_const))

private lemma conj_su2Polar_eq_Ψ (α s θ ψ : ℝ) :
    (fun j => D_mat (ψ / 2) * (![D_mat α, su2Polar s θ ψ] j) * (D_mat (ψ / 2))⁻¹) = Ψ α s θ := by
  funext j; revert j
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Ψ_def, Matrix.cons_val_zero]
    rw [D_mat_inv, ← D_mat_add, ← D_mat_add]
    congr 1; ring
  · simp only [Ψ_def, B_mat, Matrix.cons_val_one, Matrix.cons_val_zero]
    apply Subtype.ext
    change (D_mat (ψ / 2)).1 * (su2Polar s θ ψ).1 * (D_mat (ψ / 2))⁻¹.1 = (su2Polar s θ 0).1
    rw [su2Polar_val, su2Polar_val, D_mat_conj_su2Mat]
    congr 1
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    calc Complex.exp (↑(-2 * (ψ / 2)) * Complex.I) * (↑√(sClamp s) * Complex.exp (↑ψ * Complex.I))
      _ = ↑√(sClamp s) * (Complex.exp (↑(-2 * (ψ / 2)) * Complex.I) * Complex.exp (↑ψ * Complex.I)) := by ring
      _ = ↑√(sClamp s) * 1 := by
          rw [← Complex.exp_add]
          have : (↑(-2 * (ψ / 2)) : ℂ) * Complex.I + ↑ψ * Complex.I = 0 := by push_cast; ring
          rw [this, Complex.exp_zero]
      _ = ↑√(sClamp s) := mul_one _

private lemma conj_twist_eq_Ψ (α s ϑ : ℝ) :
    (fun j => D_mat (-α / 2) * (![D_mat α, D_mat α * B_mat s ϑ] j) * (D_mat (-α / 2))⁻¹) =
      Ψ α s (ϑ + α) := by
  funext j; revert j
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Ψ_def, Matrix.cons_val_zero]
    rw [D_mat_inv, ← D_mat_add, ← D_mat_add]
    congr 1; ring
  · simp only [Ψ_def, B_mat, Matrix.cons_val_one, Matrix.cons_val_zero]
    apply Subtype.ext
    change (D_mat (-α / 2)).1 * ((D_mat α).1 * (su2Polar s ϑ 0).1) * (D_mat (-α / 2))⁻¹.1 =
      (su2Polar s (ϑ + α) 0).1
    rw [su2Polar_val, su2Polar_val]
    have hmul : (D_mat α).1 * su2Mat (↑√(1 - sClamp s) * Complex.exp (↑ϑ * Complex.I))
        (↑√(sClamp s) * Complex.exp (↑(0 : ℝ) * Complex.I)) =
        su2Mat (↑√(1 - sClamp s) * Complex.exp (↑(ϑ + α) * Complex.I))
               (↑√(sClamp s) * Complex.exp (↑(-α) * Complex.I)) := by
      rw [D_mat_val, su2Mat_mul, star_exp_mul_I]
      simp only [star_zero, sub_zero, zero_mul, zero_add, Complex.ofReal_zero,
        Complex.exp_zero, mul_one]
      congr 1
      · rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      · ring
    rw [hmul, D_mat_conj_su2Mat]
    congr 1
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    calc Complex.exp (↑(-2 * (-α / 2)) * Complex.I) * (↑√(sClamp s) * Complex.exp (↑(-α) * Complex.I))
      _ = ↑√(sClamp s) * (Complex.exp (↑(-2 * (-α / 2)) * Complex.I) * Complex.exp (↑(-α) * Complex.I)) := by ring
      _ = ↑√(sClamp s) * 1 := by
          rw [← Complex.exp_add]
          have : (↑(-2 * (-α / 2)) : ℂ) * Complex.I + ↑(-α) * Complex.I = 0 := by push_cast; ring
          rw [this, Complex.exp_zero]
      _ = ↑√(sClamp s) := mul_one _

private lemma sq_Ψ (α s ϑ : ℝ) :
    ![(Ψ α s ϑ 0) * (Ψ α s ϑ 0), Ψ α s ϑ 1] = Ψ (2 * α) s ϑ := by
  funext j; revert j
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Ψ_def, Matrix.cons_val_zero, ← D_mat_add, two_mul]
  · simp only [Ψ_def, Matrix.cons_val_one, Matrix.cons_val_zero]

private def trSU2Raw (A : SU2) : ℝ := 2 * (A.1 0 0).re

private lemma exists_trSU2 : ∃ f : SU2 → ℝ, f = trSU2Raw := ⟨trSU2Raw, rfl⟩

private def trSU2 : SU2 → ℝ := exists_trSU2.choose

private lemma trSU2_eq : trSU2 = trSU2Raw := exists_trSU2.choose_spec

private lemma trSU2_def (A : SU2) : trSU2 A = 2 * (A.1 0 0).re := by
  rw [trSU2_eq]; rfl

private lemma continuous_trSU2 : Continuous trSU2 := by
  rw [trSU2_eq]
  have he : Continuous (fun A : SU2 => A.1 0 0) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
  exact continuous_const.mul (Complex.continuous_re.comp he)

private lemma trSU2_eq_re_trace (A : SU2) : trSU2 A = (A.1.trace).re := by
  obtain ⟨hmat, _⟩ := su2_eq_su2Mat A
  have h11 : A.1 1 1 = star (A.1 0 0) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hmat
    simpa [su2Mat] using this
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h11, Complex.add_re,
    Complex.star_def, Complex.conj_re, trSU2_def]
  ring

private lemma trSU2_inv (A : SU2) : trSU2 A⁻¹ = trSU2 A := by
  have hinv : A⁻¹.1 = star A.1 := rfl
  simp [trSU2_def, hinv]

private lemma trSU2_conj (g A : SU2) : trSU2 (g * A * g⁻¹) = trSU2 A := by
  rw [trSU2_eq_re_trace, trSU2_eq_re_trace]
  congr 1
  change ((g.1 * A.1) * g⁻¹.1).trace = A.1.trace
  rw [Matrix.trace_mul_comm, ← mul_assoc,
    show g⁻¹.1 * g.1 = 1 from congrArg Subtype.val (inv_mul_cancel g), one_mul]

private def commSU2 (a b : SU2) : SU2 := a * b * a⁻¹ * b⁻¹

private lemma trSU2_comm_swap (a b : SU2) : trSU2 (commSU2 b a) = trSU2 (commSU2 a b) := by
  have h : commSU2 b a = (commSU2 a b)⁻¹ := by unfold commSU2; group
  rw [h, trSU2_inv]

private lemma trSU2_comm_conj (g a b : SU2) :
    trSU2 (commSU2 (g * a * g⁻¹) (g * b * g⁻¹)) = trSU2 (commSU2 a b) := by
  have h : commSU2 (g * a * g⁻¹) (g * b * g⁻¹) = g * commSU2 a b * g⁻¹ := by
    unfold commSU2; group
  rw [h, trSU2_conj]

private lemma trSU2_su2Polar (s θ ψ : ℝ) :
    trSU2 (su2Polar s θ ψ) = 2 * Real.sqrt (1 - sClamp s) * Real.cos θ := by
  rw [trSU2_def, su2Polar_val]
  simp only [su2Mat, Matrix.of_apply, Matrix.cons_val_zero, Complex.exp_mul_I,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  ring

private lemma trSU2_D_mat (α : ℝ) : trSU2 (D_mat α) = 2 * Real.cos α := by
  rw [trSU2_def, D_mat_val]
  simp [su2Mat, Complex.exp_mul_I, Complex.cos_ofReal_re]

private lemma trSU2_B_mat (s ϑ : ℝ) : trSU2 (B_mat s ϑ) = 2 * Real.sqrt (1 - sClamp s) * Real.cos ϑ :=
  trSU2_su2Polar s ϑ 0

private lemma trSU2_comm_Ψ (α s ϑ : ℝ) :
    trSU2 (commSU2 (D_mat α) (B_mat s ϑ)) = 2 - 4 * sClamp s * Real.sin α ^ 2 := by
  have hb : (B_mat s ϑ).1 =
      su2Mat (↑√(1 - sClamp s) * (↑(Real.cos ϑ) + ↑(Real.sin ϑ) * Complex.I)) (↑√(sClamp s)) := by
    rw [B_mat, su2Polar_val]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hbi : (B_mat s ϑ)⁻¹.1 = star (B_mat s ϑ).1 := rfl
  have hd : (D_mat α).1 = su2Mat (↑(Real.cos α) + ↑(Real.sin α) * Complex.I) 0 := by
    rw [D_mat_val]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hdi : (D_mat α)⁻¹.1 = star (D_mat α).1 := rfl
  have hval : (commSU2 (D_mat α) (B_mat s ϑ)).1 =
      (D_mat α).1 * (B_mat s ϑ).1 * (D_mat α)⁻¹.1 * (B_mat s ϑ)⁻¹.1 := rfl
  rw [trSU2_def, hval, hdi, hbi, hd, hb, su2Mat_star, su2Mat_star, su2Mat_mul, su2Mat_mul, su2Mat_mul]
  simp only [su2Mat, Matrix.of_apply, Matrix.cons_val_zero, star_zero, neg_zero, mul_zero,
    sub_zero, zero_mul, add_zero, zero_add, star_mul, star_add, map_neg,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg]
  have h0 : 0 ≤ sClamp s := sClamp_nonneg s
  have h1 : 0 ≤ 1 - sClamp s := sub_nonneg.mpr (sClamp_le_one s)
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  calc _ = 2 * ((√(1 - sClamp s) ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) *
        (Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2) +
      (√(sClamp s) ^ 2) * (Real.cos α ^ 2 - Real.sin α ^ 2)) := by ring
    _ = 2 - 4 * sClamp s * Real.sin α ^ 2 := by
      rw [Real.sq_sqrt h1, Real.sq_sqrt h0, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq,
        Real.cos_sq' α]
      ring

private lemma trSU2_Ψ_zero (α s ϑ : ℝ) : trSU2 (Ψ α s ϑ 0) = 2 * Real.cos α := by
  rw [Ψ_def, Matrix.cons_val_zero]; exact trSU2_D_mat α

private lemma trSU2_Ψ_one {α s ϑ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    trSU2 (Ψ α s ϑ 1) = 2 * Real.sqrt (1 - s) * Real.cos ϑ := by
  simp only [Ψ_def, Matrix.cons_val_one, Matrix.cons_val_zero, trSU2_B_mat, sClamp_eq_of_mem hs]

private lemma trSU2_comm_Ψ_mem {α s ϑ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    trSU2 (commSU2 (Ψ α s ϑ 0) (Ψ α s ϑ 1)) = 2 - 4 * s * Real.sin α ^ 2 := by
  simp only [Ψ_def, Matrix.cons_val_zero, Matrix.cons_val_one, trSU2_comm_Ψ, sClamp_eq_of_mem hs]

private lemma exists_conj_D_mat (a : SU2) (ha : trSU2 a ∈ Ioo (-2) 2) :
    ∃ g : SU2, g * a * g⁻¹ = D_mat (Real.arccos (trSU2 a / 2)) := by
  obtain ⟨hmat, hnorm⟩ := su2_eq_su2Mat a
  set z₁ : ℂ := a.1 0 0
  set z₂ : ℂ := a.1 1 0
  have htr : trSU2 a / 2 = z₁.re := by simp [trSU2_def, z₁]
  rw [htr]
  set α : ℝ := Real.arccos z₁.re
  have hz1_lt : -1 < z₁.re ∧ z₁.re < 1 := by
    obtain ⟨h1, h2⟩ := ha; simp only [trSU2_def] at h1 h2; constructor <;> linarith
  have hcos : Real.cos α = z₁.re := Real.cos_arccos hz1_lt.1.le hz1_lt.2.le
  by_cases hz2 : z₂ = 0
  · have hns : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by
      simpa [hz2, Complex.normSq_apply, sq] using hnorm
    have hsin_sq : z₁.im ^ 2 = Real.sin α ^ 2 := by
      rw [Real.sin_sq, hcos]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with him | him
    · refine ⟨1, ?_⟩
      simp only [one_mul, inv_one, mul_one]
      apply Subtype.ext
      rw [hmat, hz2, D_mat_val]
      congr 1
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, ← him,
        Complex.re_add_im]
    · let J : SU2 := su2Mk 0 1 (by simp)
      refine ⟨J, ?_⟩
      apply Subtype.ext
      have hJi : J⁻¹.1 = star J.1 := rfl
      change J.1 * a.1 * J⁻¹.1 = (D_mat α).1
      rw [hJi, hmat, hz2, D_mat_val]
      change su2Mat 0 1 * su2Mat z₁ 0 * star (su2Mat 0 1) = su2Mat (Complex.exp (↑α * Complex.I)) 0
      rw [su2Mat_star, su2Mat_mul, su2Mat_mul]
      simp only [star_zero, mul_zero, sub_zero, zero_mul, add_zero, zero_add, star_one, one_mul,
        mul_neg, mul_one, sub_neg_eq_add, neg_zero]
      congr 1
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos,
        show Real.sin α = -z₁.im by linarith, ← Complex.re_add_im z₁]
      simp [Complex.ext_iff]
  · let v₁ : ℂ := star z₂
    let v₂ : ℂ := z₁ - Complex.exp (↑α * Complex.I)
    have hv1 : v₁ ≠ 0 := star_ne_zero.mpr hz2
    set R2 : ℝ := Complex.normSq v₁ + Complex.normSq v₂
    have hR2_pos : 0 < R2 :=
      add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hv1) (Complex.normSq_nonneg v₂)
    set R : ℝ := Real.sqrt R2
    let h : SU2 := su2Mk ((R⁻¹ : ℝ) • v₁) ((R⁻¹ : ℝ) • v₂) (by
      simp only [Complex.real_smul, map_mul, Complex.normSq_ofReal]
      calc R⁻¹ * R⁻¹ * Complex.normSq v₁ + R⁻¹ * R⁻¹ * Complex.normSq v₂
        _ = (R ^ 2)⁻¹ * R2 := by ring
        _ = R2⁻¹ * R2 := by rw [Real.sq_sqrt hR2_pos.le]
        _ = 1 := inv_mul_cancel₀ hR2_pos.ne')
    have hah : a * h = h * D_mat α := by
      apply Subtype.ext
      change a.1 * h.1 = h.1 * (D_mat α).1
      rw [hmat, D_mat_val, su2Mk_val, su2Mat_mul, su2Mat_mul]
      simp only [Complex.real_smul, mul_zero, sub_zero, add_zero,
        star_mul, Complex.star_def, Complex.conj_ofReal]
      have hc1 : z₁ * v₁ - star z₂ * v₂ = v₁ * Complex.exp (↑α * Complex.I) := by
        dsimp [v₁, v₂]; ring
      have hc2 : z₂ * v₁ + star z₁ * v₂ = v₂ * Complex.exp (↑α * Complex.I) := by
        have hnC : z₁ * star z₁ + z₂ * star z₂ = 1 := by
          have : ((Complex.normSq z₁ + Complex.normSq z₂ : ℝ) : ℂ) = 1 := by
            rw [hnorm, Complex.ofReal_one]
          simpa only [Complex.ofReal_add, ← Complex.mul_conj, starRingEnd_apply] using this
        have hreC : z₁ + star z₁ =
            Complex.exp (↑α * Complex.I) + Complex.exp (↑(-α) * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
            Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos]
          apply Complex.ext <;> (simp; try ring)
        have hexp : Complex.exp (↑α * Complex.I) * Complex.exp (↑(-α) * Complex.I) = 1 := by
          rw [← Complex.exp_add]
          have : (↑α : ℂ) * Complex.I + ↑(-α) * Complex.I = 0 := by push_cast; ring
          rw [this, Complex.exp_zero]
        dsimp [v₁, v₂]
        change z₂ * star z₂ + star z₁ * (z₁ - Complex.exp (↑α * Complex.I)) =
          (z₁ - Complex.exp (↑α * Complex.I)) * Complex.exp (↑α * Complex.I)
        linear_combination hnC - Complex.exp (↑α * Complex.I) * hreC - hexp
      congr 1
      · calc z₁ * (↑R⁻¹ * v₁) - star z₂ * (↑R⁻¹ * v₂)
          _ = ↑R⁻¹ * (z₁ * v₁ - star z₂ * v₂) := by ring
          _ = ↑R⁻¹ * v₁ * Complex.exp (↑α * Complex.I) := by rw [hc1]; ring
      · calc z₂ * (↑R⁻¹ * v₁) + star z₁ * (↑R⁻¹ * v₂)
          _ = ↑R⁻¹ * (z₂ * v₁ + star z₁ * v₂) := by ring
          _ = ↑R⁻¹ * v₂ * Complex.exp (↑α * Complex.I) := by rw [hc2]; ring
    refine ⟨h⁻¹, ?_⟩
    rw [inv_inv, mul_assoc, hah, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma lintegral_w_exp :
    ∫⁻ w : ℝ in Ioi 0, ENNReal.ofReal (w * Real.exp (-w)) = 1 := by
  let g : ℝ → ℝ := fun w => -(w + 1) * Real.exp (-w)
  let g' : ℝ → ℝ := fun w => w * Real.exp (-w)
  have hcont : ContinuousWithinAt g (Ici 0) 0 := Continuous.continuousWithinAt (by fun_prop)
  have hder : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt g (g' w) w := by
    intro w _
    have h1 : HasDerivAt (fun w : ℝ => -(w + 1)) (-1) w := by
      simpa using ((hasDerivAt_id w).add_const 1).fun_neg
    have h2 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-w)) w :=
      ((hasDerivAt_neg w).exp).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by dsimp [g']; ring)
  have hlim : Tendsto g atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 : Tendsto (fun w : ℝ => -(w ^ 1 * Real.exp (-w) + Real.exp (-w))) atTop (nhds (-(0 + 0))) :=
      (h1.add h2).neg
    convert h3 using 1
    · ext w; dsimp [g]; ring
    · norm_num
  have hint : IntegrableOn g' (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont hder
      (fun w hw => mul_nonneg (le_of_lt hw) (Real.exp_pos _).le) hlim
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g' :=
    (ae_restrict_mem measurableSet_Ioi).mono fun w hw => mul_nonneg (le_of_lt hw) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_Ioi_of_hasDerivAt_of_tendsto hcont hder hint hlim]
  simp [g]

private lemma lintegral_sq2_Ioi (H : ℝ → ℝ≥0∞) :
    ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r * H (r ^ 2 / 2) = ∫⁻ u : ℝ in Ioi 0, H u := by
  let sq2 : ℝ → ℝ := fun r => r ^ 2 / 2
  have himg : sq2 '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi, sq2]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hu; refine ⟨Real.sqrt (2 * u), by positivity, ?_⟩
      rw [Real.sq_sqrt (by positivity)]; ring
  have hinj : InjOn sq2 (Ioi 0) := by
    intro x hx y hy hxy
    change 0 < x at hx; change 0 < y at hy; dsimp [sq2] at hxy; nlinarith
  have hder : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt sq2 r (Ioi 0) r := by
    intro r _
    exact (by simpa [sq2] using ((hasDerivAt_pow 2 r).div_const 2) : HasDerivAt sq2 r r).hasDerivWithinAt
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj H
  rw [himg] at hsub
  rw [hsub]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [abs_of_pos hr]

private lemma lintegral_radial_s (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ r₁ : ℝ in Ioi 0, ∫⁻ r₂ : ℝ in Ioi 0,
      ENNReal.ofReal (r₁ * r₂ * Real.exp (-(r₁ ^ 2 + r₂ ^ 2) / 2)) *
        G (r₂ ^ 2 / (r₁ ^ 2 + r₂ ^ 2)) =
      ∫⁻ s : ℝ in Ioo 0 1, G s := by
  have hstep1 : ∀ r₁ ∈ Ioi (0 : ℝ),
      ∫⁻ r₂ : ℝ in Ioi 0,
        ENNReal.ofReal (r₁ * r₂ * Real.exp (-(r₁ ^ 2 + r₂ ^ 2) / 2)) *
          G (r₂ ^ 2 / (r₁ ^ 2 + r₂ ^ 2)) =
      ENNReal.ofReal r₁ * ∫⁻ u₂ : ℝ in Ioi 0,
        ENNReal.ofReal (Real.exp (-(r₁ ^ 2 / 2 + u₂))) * G (u₂ / (r₁ ^ 2 / 2 + u₂)) := by
    intro r₁ hr₁
    change 0 < r₁ at hr₁
    rw [← lintegral_sq2_Ioi (fun u₂ => ENNReal.ofReal (Real.exp (-(r₁ ^ 2 / 2 + u₂))) *
      G (u₂ / (r₁ ^ 2 / 2 + u₂))),
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r₂ hr₂ => ?_
    change 0 < r₂ at hr₂
    have hrat : (r₂ ^ 2 / 2) / (r₁ ^ 2 / 2 + r₂ ^ 2 / 2) = r₂ ^ 2 / (r₁ ^ 2 + r₂ ^ 2) := by
      field_simp
    have hexp : -(r₁ ^ 2 / 2 + r₂ ^ 2 / 2) = -(r₁ ^ 2 + r₂ ^ 2) / 2 := by ring
    rw [hrat, hexp, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hr₁.le,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep1,
    lintegral_sq2_Ioi (fun u₁ => ∫⁻ u₂ : ℝ in Ioi 0,
      ENNReal.ofReal (Real.exp (-(u₁ + u₂))) * G (u₂ / (u₁ + u₂)))]
  have hstep2 : ∀ u₁ ∈ Ioi (0 : ℝ),
      ∫⁻ u₂ : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-(u₁ + u₂))) * G (u₂ / (u₁ + u₂)) =
      ∫⁻ s : ℝ in Ioo 0 1,
        ENNReal.ofReal (u₁ / (1 - s) ^ 2 * Real.exp (-u₁ / (1 - s))) * G s := by
    intro u₁ hu₁
    change 0 < u₁ at hu₁
    let φ : ℝ → ℝ := fun s => u₁ * s / (1 - s)
    let φ' : ℝ → ℝ := fun s => u₁ / (1 - s) ^ 2
    have himg : φ '' Ioo 0 1 = Ioi 0 := by
      ext u₂; simp only [mem_image, mem_Ioo, mem_Ioi, φ]
      constructor
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        have : 0 < 1 - s := sub_pos.mpr hs1
        positivity
      · intro hu₂
        refine ⟨u₂ / (u₁ + u₂), ⟨by positivity, ?_⟩, ?_⟩
        · rw [div_lt_one (by positivity)]; linarith
        · have hu1_ne : u₁ ≠ 0 := hu₁.ne'
          have hne : u₁ + u₂ ≠ 0 := by positivity
          have h1m : 1 - u₂ / (u₁ + u₂) = u₁ / (u₁ + u₂) := by field_simp; ring
          rw [h1m]; field_simp
    have hinj : InjOn φ (Ioo 0 1) := by
      intro s₁ hs₁ s₂ hs₂ h12
      have d1 : 0 < 1 - s₁ := sub_pos.mpr hs₁.2
      have d2 : 0 < 1 - s₂ := sub_pos.mpr hs₂.2
      dsimp [φ] at h12
      rw [div_eq_div_iff d1.ne' d2.ne'] at h12
      nlinarith
    have hder : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' s) (Ioo 0 1) s := by
      intro s hs
      have d1 : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
      have hnum : HasDerivAt (fun s : ℝ => u₁ * s) (u₁ * 1) s := (hasDerivAt_id s).const_mul u₁
      have hden : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) s :=
        (hasDerivAt_const s 1).sub (hasDerivAt_id s)
      exact ((hnum.div hden d1).congr_deriv (by dsimp [φ']; field_simp; ring)).hasDerivWithinAt
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj
      (fun u₂ => ENNReal.ofReal (Real.exp (-(u₁ + u₂))) * G (u₂ / (u₁ + u₂)))
    rw [himg] at hsub
    rw [hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    have hφ' : 0 < φ' s := by dsimp [φ']; positivity
    have hsum : u₁ + φ s = u₁ / (1 - s) := by dsimp [φ]; field_simp; ring
    have hrat : φ s / (u₁ + φ s) = s := by
      rw [hsum]; dsimp [φ]; field_simp
    rw [abs_of_pos hφ', hrat, hsum, ← mul_assoc, ← ENNReal.ofReal_mul hφ'.le]
    dsimp [φ']; rw [neg_div]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep2]
  rw [lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    rw [lintegral_mul_const'' (G s) (by fun_prop)]
    let lin : ℝ → ℝ := fun w => (1 - s) * w
    have himg : lin '' Ioi 0 = Ioi 0 := by
      ext u₁; simp only [mem_image, mem_Ioi, lin]
      constructor
      · rintro ⟨w, hw, rfl⟩; positivity
      · intro hu₁; exact ⟨u₁ / (1 - s), by positivity, mul_div_cancel₀ _ hs1.ne'⟩
    have hinj : InjOn lin (Ioi 0) := fun x _ y _ hxy => mul_left_cancel₀ hs1.ne' hxy
    have hder : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt lin (1 - s) (Ioi 0) w := fun w _ =>
      (by simpa [lin] using (hasDerivAt_id w).const_mul (1 - s) : HasDerivAt lin (1 - s) w).hasDerivWithinAt
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj
      (fun u₁ => ENNReal.ofReal (u₁ / (1 - s) ^ 2 * Real.exp (-u₁ / (1 - s))))
    rw [himg] at hsub
    have h1 : ∫⁻ w : ℝ in Ioi 0, ENNReal.ofReal |1 - s| *
        ENNReal.ofReal (lin w / (1 - s) ^ 2 * Real.exp (-lin w / (1 - s))) =
        ∫⁻ w : ℝ in Ioi 0, ENNReal.ofReal (w * Real.exp (-w)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
      rw [abs_of_pos hs1, ← ENNReal.ofReal_mul hs1.le]
      congr 1
      dsimp [lin]
      have harg : -((1 - s) * w) / (1 - s) = -w := by field_simp
      rw [harg]; field_simp
    rw [hsub, h1, lintegral_w_exp, one_mul]
  · refine Measurable.aemeasurable ?_
    exact (Measurable.ennreal_ofReal (by fun_prop)).mul (hG.comp measurable_snd)

private lemma projSU2_polarCoord {r₁ θ r₂ ψ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    projSU2 (WithLp.toLp 2 ![Complex.polarCoord.symm (r₁, θ), Complex.polarCoord.symm (r₂, ψ)]) =
      su2Polar (r₂ ^ 2 / (r₁ ^ 2 + r₂ ^ 2)) θ ψ := by
  let x : E2C := WithLp.toLp 2 ![Complex.polarCoord.symm (r₁, θ), Complex.polarCoord.symm (r₂, ψ)]
  have hnorm_sq : ‖x‖ ^ 2 = r₁ ^ 2 + r₂ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x, abs_of_pos hr₁, abs_of_pos hr₂]
  have hnorm : ‖x‖ = Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg x)]
  have hx0 : x ≠ 0 := by
    intro h
    have : ‖x‖ ^ 2 = 0 := by simp [h]
    linarith [sq_pos_of_pos hr₁, sq_pos_of_pos hr₂]
  set s : ℝ := r₂ ^ 2 / (r₁ ^ 2 + r₂ ^ 2)
  have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [sq_nonneg r₁])⟩
  have h1s : Real.sqrt (1 - sClamp s) = r₁ / Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
    rw [sClamp_eq_of_mem hs_mem,
      show 1 - s = r₁ ^ 2 / (r₁ ^ 2 + r₂ ^ 2) by dsimp [s]; field_simp; ring,
      Real.sqrt_div (sq_nonneg r₁), Real.sqrt_sq hr₁.le]
  have hs : Real.sqrt (sClamp s) = r₂ / Real.sqrt (r₁ ^ 2 + r₂ ^ 2) := by
    rw [sClamp_eq_of_mem hs_mem, Real.sqrt_div (sq_nonneg r₂), Real.sqrt_sq hr₂.le]
  apply Subtype.ext
  change (projSU2 x).1 = (su2Polar s θ ψ).1
  rw [projSU2_val_of_ne_zero hx0, ← LinearMap.map_smul, hnorm, su2Polar_val]
  change su2Mat (↑(Real.sqrt (r₁ ^ 2 + r₂ ^ 2))⁻¹ * (Complex.polarCoord.symm (r₁, θ) : ℂ))
                (↑(Real.sqrt (r₁ ^ 2 + r₂ ^ 2))⁻¹ * (Complex.polarCoord.symm (r₂, ψ) : ℂ)) = _
  rw [h1s, hs]
  congr 1
  · simp only [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  · simp only [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring

private lemma lintegral_μ₀_polar (F : SU2 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ b, F b ∂μ₀ =
      ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ *
        ∫⁻ s in Ioo 0 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ ψ in Ioo (-Real.pi) Real.pi,
          F (su2Polar s θ ψ) := by
  have hgd : Measurable gaussDens := by unfold gaussDens; fun_prop
  rw [μ₀_def, lintegral_map hF measurable_projSU2, γ₄]
  change ∫⁻ a : E2C, (F ∘ projSU2) a ∂volume.withDensity gaussDens = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hgd.aemeasurable (hF.comp measurable_projSU2).aemeasurable]
  change ∫⁻ x : E2C, gaussDens x * F (projSU2 x) = _
  rw [← measurePreserving_c2_to_e2c.lintegral_comp
    (f := fun x : E2C => gaussDens x * F (projSU2 x))
    (hgd.mul (hF.comp measurable_projSU2))]
  change ∫⁻ p : ℂ × ℂ, _ ∂(volume : Measure ℂ).prod (volume : Measure ℂ) = _
  rw [lintegral_prod _ (by
    refine Measurable.aemeasurable ?_
    exact (hgd.mul (hF.comp measurable_projSU2)).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).measurable.comp
        (measurable_pi_lambda _ fun i => by fin_cases i <;> simp <;> fun_prop)))]
  simp_rw [← Complex.lintegral_comp_polarCoord_symm]
  rw [polarCoord_target]
  have hinner : ∀ p₁ ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p₁.1 •
        ∫⁻ p₂ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p₂.1 •
            (gaussDens (WithLp.toLp 2 ![Complex.polarCoord.symm p₁, Complex.polarCoord.symm p₂]) *
              F (projSU2 (WithLp.toLp 2 ![Complex.polarCoord.symm p₁, Complex.polarCoord.symm p₂]))) =
      ∫⁻ p₂ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ *
          (ENNReal.ofReal (p₁.1 * p₂.1 * Real.exp (-(p₁.1 ^ 2 + p₂.1 ^ 2) / 2)) *
            F (su2Polar (p₂.1 ^ 2 / (p₁.1 ^ 2 + p₂.1 ^ 2)) p₁.2 p₂.2)) := by
    rintro ⟨r₁, θ⟩ ⟨hr₁, _⟩
    change 0 < r₁ at hr₁
    change ENNReal.ofReal r₁ * ∫⁻ p₂ in _, _ = _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r₂, ψ⟩ ⟨hr₂, _⟩
    change 0 < r₂ at hr₂
    change ENNReal.ofReal r₁ * (ENNReal.ofReal r₂ * _) = _
    rw [projSU2_polarCoord hr₁ hr₂]
    have hnorm : ‖(WithLp.toLp 2 ![Complex.polarCoord.symm (r₁, θ), Complex.polarCoord.symm (r₂, ψ)] : E2C)‖ ^ 2 =
        r₁ ^ 2 + r₂ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [abs_of_pos hr₁, abs_of_pos hr₂]
    simp only [gaussDens, hnorm]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hr₁.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hinner]
  let K : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun r₁ θ r₂ ψ =>
    ENNReal.ofReal (r₁ * r₂ * Real.exp (-(r₁ ^ 2 + r₂ ^ 2) / 2)) *
      F (su2Polar (r₂ ^ 2 / (r₁ ^ 2 + r₂ ^ 2)) θ ψ)
  have hK : Measurable (fun x : ℝ × ℝ × ℝ × ℝ => K x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    have hm_coord : Measurable (fun x : ℝ × ℝ × ℝ × ℝ =>
        (x.2.2.1 ^ 2 / (x.1 ^ 2 + x.2.2.1 ^ 2), x.2.1, x.2.2.2)) :=
      Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop) (by fun_prop))
    exact (Measurable.ennreal_ofReal (by fun_prop)).mul
      (hF.comp (continuous_su2Polar.measurable.comp hm_coord))
  have hpull : ∀ p₁ : ℝ × ℝ,
      ∫⁻ p₂ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ * K p₁.1 p₁.2 p₂.1 p₂.2 =
      ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ *
        ∫⁻ p₂ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, K p₁.1 p₁.2 p₂.1 p₂.2 := fun p₁ =>
    lintegral_const_mul' (ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹) _ ENNReal.ofReal_ne_top
  change ∫⁻ p₁ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    (∫⁻ p₂ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ * K p₁.1 p₁.2 p₂.1 p₂.2) = _
  simp_rw [hpull]
  rw [lintegral_const_mul' (ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹) _ ENNReal.ofReal_ne_top]
  congr 1
  have hp2 : ∀ r₁ θ : ℝ,
      ∫⁻ p₂ : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, K r₁ θ p₂.1 p₂.2 =
      ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ∫⁻ r₂ in Ioi 0, K r₁ θ r₂ ψ := by
    intro r₁ θ
    change ∫⁻ p₂ : ℝ × ℝ, _ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict _ = _
    rw [← Measure.prod_restrict, lintegral_prod]
    · rw [lintegral_lintegral_swap]
      exact (hK.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable
    · exact (hK.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable
  change ∫⁻ p₁ : ℝ × ℝ, _ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict _ = _
  rw [← Measure.prod_restrict, lintegral_prod]
  · simp_rw [hp2]
    rw [lintegral_lintegral_swap]
    · have hswap_psi : ∀ θ : ℝ,
          ∫⁻ r₁ in Ioi 0, ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ∫⁻ r₂ in Ioi 0, K r₁ θ r₂ ψ =
          ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioo 0 1, F (su2Polar s θ ψ) := by
        intro θ
        rw [lintegral_lintegral_swap]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun ψ _ => ?_
          exact lintegral_radial_s (fun s => F (su2Polar s θ ψ))
            (hF.comp (continuous_su2Polar.measurable.comp
              (measurable_id.prodMk (measurable_const.prodMk measurable_const))))
        · refine Measurable.aemeasurable ?_
          exact Measurable.lintegral_prod_right'
            (hK.comp (measurable_fst.fst.prodMk (measurable_const.prodMk
              (measurable_snd.prodMk measurable_fst.snd))))
      simp_rw [hswap_psi]
      have hF_polar : Measurable (fun x : ℝ × ℝ × ℝ => F (su2Polar x.1 x.2.1 x.2.2)) :=
        hF.comp continuous_su2Polar.measurable
      have hswap2 : ∀ θ : ℝ,
          ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ∫⁻ s in Ioo 0 1, F (su2Polar s θ ψ) =
          ∫⁻ s in Ioo 0 1, ∫⁻ ψ in Ioo (-Real.pi) Real.pi, F (su2Polar s θ ψ) := fun θ =>
        lintegral_lintegral_swap
          (hF_polar.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aemeasurable
      simp_rw [hswap2]
      rw [lintegral_lintegral_swap]
      refine Measurable.aemeasurable ?_
      exact Measurable.lintegral_prod_right'
        (hF_polar.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)))
    · refine Measurable.aemeasurable ?_
      exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
        (hK.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk
          (measurable_snd.prodMk measurable_fst.snd)))))
  · refine Measurable.aemeasurable ?_
    simp_rw [hp2]
    exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
      (hK.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk
        (measurable_snd.prodMk measurable_fst.snd)))))

private lemma lintegral_image_eq_zero_iff {s : Set ℝ} {f f' : ℝ → ℝ}
    (hs : MeasurableSet s)
    (hf : Measurable f)
    (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hf'_meas : Measurable f')
    (hne : ∀ x ∈ s, f' x ≠ 0)
    (hinj : InjOn f s)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in f '' s, g y = 0) ↔ (∫⁻ x in s, g (f x) = 0) := by
  have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal |f' x| * g (f x)) :=
    (Measurable.ennreal_ofReal hf'_meas.abs).mul (hg.comp hf)
  have hm2 : Measurable (fun x : ℝ => g (f x)) := hg.comp hf
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hs hf' hinj g,
    lintegral_eq_zero_iff hm1, lintegral_eq_zero_iff hm2]
  constructor <;> intro h
  · filter_upwards [ae_restrict_mem hs, h] with x hx hx0
    have hc : ENNReal.ofReal |f' x| ≠ 0 := by
      simp [hne x hx]
    exact (mul_eq_zero.mp hx0).resolve_left hc
  · filter_upwards [h] with x hx0
    simp [hx0]

private lemma lintegral_cos_eq_zero_iff {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in Ioo (-R) R, g y = 0) ↔ (∫⁻ θ in Ioo 0 Real.pi, g (R * Real.cos θ) = 0) := by
  let f : ℝ → ℝ := fun θ => R * Real.cos θ
  let f' : ℝ → ℝ := fun θ => -(R * Real.sin θ)
  have himg : f '' Ioo 0 Real.pi = Ioo (-R) R := by
    ext y; simp only [mem_image, mem_Ioo, f]
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      have hc1 : -1 < Real.cos θ := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
      have hc2 : Real.cos θ < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
      constructor <;> nlinarith
    · rintro ⟨hy1, hy2⟩
      have hdiv : -1 < y / R ∧ y / R < 1 := by
        constructor
        · rw [lt_div_iff₀ hR]; linarith
        · rw [div_lt_iff₀ hR]; linarith
      refine ⟨Real.arccos (y / R), ⟨?_, ?_⟩, ?_⟩
      · exact Real.arccos_pos.mpr hdiv.2
      · exact Real.arccos_lt_pi.mpr hdiv.1
      · rw [Real.cos_arccos hdiv.1.le hdiv.2.le, mul_div_cancel₀ _ hR.ne']
  have hinj : InjOn f (Ioo 0 Real.pi) := by
    intro x hx y hy hxy
    dsimp [f] at hxy
    have hcos : Real.cos x = Real.cos y := mul_left_cancel₀ hR.ne' hxy
    exact Real.strictAntiOn_cos.injOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hcos
  have hder : ∀ θ ∈ Ioo 0 Real.pi, HasDerivWithinAt f (f' θ) (Ioo 0 Real.pi) θ := by
    intro θ _
    exact (((Real.hasDerivAt_cos θ).const_mul R).congr_deriv (by dsimp [f']; ring)).hasDerivWithinAt
  have hne : ∀ θ ∈ Ioo 0 Real.pi, f' θ ≠ 0 := by
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    dsimp [f']; linarith [mul_pos hR hsin]
  rw [← himg]
  exact lintegral_image_eq_zero_iff measurableSet_Ioo (by fun_prop) hder (by fun_prop) hne hinj hg

private def μ₂ : Measure (Fin 2 → SU2) := Measure.pi (fun _ : Fin 2 => μ₀)

private lemma measurePreserving_pair_μ₂ :
    MeasurePreserving (fun p : SU2 × SU2 => (![p.1, p.2] : Fin 2 → SU2)) (μ₀.prod μ₀) μ₂ := by
  have := μ₀_isProbabilityMeasure
  have hm : Measurable (fun p : SU2 × SU2 => (![p.1, p.2] : Fin 2 → SU2)) := by
    refine measurable_pi_lambda _ fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : SU2 × SU2 => (![p.1, p.2] : Fin 2 → SU2)) ⁻¹' Set.univ.pi s =
      s 0 ×ˢ s 1 := by
    ext ⟨a, b⟩; simp [Fin.forall_fin_two]
  rw [hpre, Measure.prod_prod, Fin.prod_univ_two]

private lemma μ₀_compl_Ioo_trSU2 : μ₀ {a : SU2 | trSU2 a ∉ Ioo (-2) 2} = 0 := by
  let S : Set SU2 := {a : SU2 | trSU2 a ∉ Ioo (-2) 2}
  have hS : MeasurableSet S := ((isOpen_Ioo.preimage continuous_trSU2).measurableSet).compl
  rw [← lintegral_indicator_one hS]
  rw [lintegral_μ₀_polar (S.indicator (1 : SU2 → ℝ≥0∞)) (measurable_const.indicator hS)]
  have h0 : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (-Real.pi) Real.pi, ∀ ψ ∈ Ioo (-Real.pi) Real.pi,
      S.indicator (1 : SU2 → ℝ≥0∞) (su2Polar s θ ψ) = 0 := by
    intro s hs θ _ ψ _
    refine indicator_of_notMem ?_ _
    change ¬ trSU2 (su2Polar s θ ψ) ∉ Ioo (-2) 2
    rw [not_not, trSU2_su2Polar, sClamp_eq_of_mem ⟨hs.1.le, hs.2.le⟩]
    have hsq_pos : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr (sub_pos.mpr hs.2)
    have hsq_lt : Real.sqrt (1 - s) < 1 := by
      calc Real.sqrt (1 - s) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (sub_nonneg.mpr hs.2.le) (by linarith [hs.1])
        _ = 1 := Real.sqrt_one
    have hc1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hc2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    exact ⟨by nlinarith, by nlinarith⟩
  have hz : ∫⁻ s in Ioo 0 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ ψ in Ioo (-Real.pi) Real.pi,
      S.indicator (1 : SU2 → ℝ≥0∞) (su2Polar s θ ψ) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_).trans lintegral_zero
    exact (setLIntegral_congr_fun measurableSet_Ioo fun ψ hψ => h0 s hs θ hθ ψ hψ).trans lintegral_zero
  rw [hz, mul_zero]

private lemma μ₀_conj_measurePreserving (g : SU2) :
    MeasurePreserving (fun b : SU2 => g⁻¹ * b * g) μ₀ μ₀ := by
  have := μ₀_isMulLeftInvariant
  have := μ₀_isMulRightInvariant
  have h1 : MeasurePreserving (fun b : SU2 => g⁻¹ * b) μ₀ μ₀ :=
    ⟨(continuous_const.mul continuous_id).measurable, map_mul_left_eq_self μ₀ g⁻¹⟩
  have h2 : MeasurePreserving (fun b : SU2 => b * g) μ₀ μ₀ :=
    ⟨(continuous_id.mul continuous_const).measurable, map_mul_right_eq_self μ₀ g⟩
  exact h2.comp h1

private lemma μ₂_conj_inv_eq_zero_iff (Δ : Set (Fin 2 → SU2)) (hΔ : MeasurableSet Δ)
    (hconj : ∀ (g : SU2) (U : Fin 2 → SU2), (fun j => g * U j * g⁻¹) ∈ Δ ↔ U ∈ Δ) :
    μ₂ Δ = 0 ↔
      (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
        Δ.indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α s ϑ)) = 0 := by
  have := μ₀_isProbabilityMeasure
  let ind : (Fin 2 → SU2) → ℝ≥0∞ := Δ.indicator (fun _ => (1 : ℝ≥0∞))
  have hind : Measurable ind := measurable_const.indicator hΔ
  let φ : ℝ → ℝ≥0∞ := fun α =>
    ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, ind (Ψ α s ϑ)
  have hφ_meas : Measurable φ := by
    have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ => ind (Ψ q.1.1 q.1.2 q.2)) :=
      (hind.comp continuous_Ψ.measurable).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have hm2 : Measurable (fun p : ℝ × ℝ => ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, ind (Ψ p.1 p.2 ϑ)) :=
      Measurable.lintegral_prod_right' hm1
    exact Measurable.lintegral_prod_right' hm2
  have hpair : μ₂ Δ = ∫⁻ a, ∫⁻ b, ind ![a, b] ∂μ₀ ∂μ₀ := by
    rw [← lintegral_indicator_one hΔ]
    change ∫⁻ U, ind U ∂μ₂ = _
    rw [← measurePreserving_pair_μ₂.lintegral_comp hind, lintegral_prod]
    exact (hind.comp measurePreserving_pair_μ₂.measurable).aemeasurable
  have hinner_a : ∀ a : SU2, trSU2 a ∈ Ioo (-2) 2 →
      ∫⁻ b, ind ![a, b] ∂μ₀ = ENNReal.ofReal (2 * Real.pi)⁻¹ * φ (Real.arccos (trSU2 a / 2)) := by
    intro a ha
    obtain ⟨g, hg⟩ := exists_conj_D_mat a ha
    set α := Real.arccos (trSU2 a / 2)
    have hm_ab : Measurable (fun b : SU2 => ind ![a, b]) :=
      hind.comp (measurable_pi_lambda _ (Fin.forall_fin_two.mpr ⟨measurable_const, measurable_id⟩))
    rw [← (μ₀_conj_measurePreserving g).lintegral_comp (f := fun b => ind ![a, b]) hm_ab]
    have hcg : ∀ b : SU2, ind ![a, g⁻¹ * b * g] = ind ![D_mat α, b] := by
      intro b
      have heq : (fun j => g * (![a, g⁻¹ * b * g] j) * g⁻¹) = ![D_mat α, b] := by
        funext j; revert j; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simpa using hg
        · simp [mul_assoc]
      rw [← heq]
      dsimp only [ind]
      by_cases hmem : (![a, g⁻¹ * b * g] : Fin 2 → SU2) ∈ Δ
      · rw [indicator_of_mem hmem, indicator_of_mem ((hconj g _).mpr hmem)]
      · rw [indicator_of_notMem hmem, indicator_of_notMem (mt (hconj g _).mp hmem)]
    change ∫⁻ b, ind ![a, g⁻¹ * b * g] ∂μ₀ = _
    simp_rw [hcg]
    rw [lintegral_μ₀_polar (fun b => ind ![D_mat α, b])
      (hind.comp (measurable_pi_lambda _ (Fin.forall_fin_two.mpr ⟨measurable_const, measurable_id⟩)))]
    have hpolar_psi : ∀ s θ ψ : ℝ, ind ![D_mat α, su2Polar s θ ψ] = ind (Ψ α s θ) := by
      intro s θ ψ
      rw [← conj_su2Polar_eq_Ψ α s θ ψ]
      dsimp only [ind]
      by_cases hmem : (![D_mat α, su2Polar s θ ψ] : Fin 2 → SU2) ∈ Δ
      · rw [indicator_of_mem hmem, indicator_of_mem ((hconj (D_mat (ψ / 2)) _).mpr hmem)]
      · rw [indicator_of_notMem hmem, indicator_of_notMem (mt (hconj (D_mat (ψ / 2)) _).mp hmem)]
    have hpsi_int : ∀ s θ : ℝ,
        ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ind ![D_mat α, su2Polar s θ ψ] =
        ind (Ψ α s θ) * ENNReal.ofReal (2 * Real.pi) := fun s θ => by
      simp_rw [hpolar_psi s θ]
      rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring]
    have htheta_int : ∀ s : ℝ,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ind ![D_mat α, su2Polar s θ ψ] =
        (∫⁻ θ in Ioo (-Real.pi) Real.pi, ind (Ψ α s θ)) * ENNReal.ofReal (2 * Real.pi) := fun s => by
      simp_rw [hpsi_int s]
      exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    simp_rw [htheta_int]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ * (φ α * ENNReal.ofReal (2 * Real.pi)) = _
    rw [mul_comm (φ α), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have hae_mem : ∀ᵐ a ∂μ₀, trSU2 a ∈ Ioo (-2) 2 := by
    rw [ae_iff]; simpa only [not_not] using μ₀_compl_Ioo_trSU2
  have hae_a : (fun a : SU2 => ∫⁻ b, ind ![a, b] ∂μ₀) =ᵐ[μ₀]
      (fun a : SU2 => ENNReal.ofReal (2 * Real.pi)⁻¹ * φ (Real.arccos (trSU2 a / 2))) :=
    hae_mem.mono fun a ha => hinner_a a ha
  rw [hpair, lintegral_congr_ae hae_a,
    lintegral_const_mul' (ENNReal.ofReal (2 * Real.pi)⁻¹) _ ENNReal.ofReal_ne_top]
  have hc_ne : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 := by simp [Real.pi_pos]
  rw [mul_eq_zero, or_iff_right hc_ne]
  let ψx : ℝ → ℝ≥0∞ := fun x => φ (Real.arccos (x / 2))
  have hψx : Measurable ψx :=
    hφ_meas.comp (Real.continuous_arccos.measurable.comp (measurable_id.div_const 2))
  have hm_scos : Measurable (fun p : ℝ × ℝ => 2 * Real.sqrt (1 - p.1) * Real.cos p.2) := by
    fun_prop
  have hcos2 : (∫⁻ x in Ioo (-2 : ℝ) 2, ψx x = 0) ↔ (∫⁻ α in Ioo 0 Real.pi, φ α = 0) := by
    rw [lintegral_cos_eq_zero_iff (by norm_num : (0 : ℝ) < 2) hψx]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> (
      rw [← h]; refine setLIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
      dsimp [ψx]
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        Real.arccos_cos hα.1.le hα.2.le])
  rw [← hcos2, lintegral_μ₀_polar (fun a => ψx (trSU2 a)) (hψx.comp continuous_trSU2.measurable)]
  have hc4_ne : ENNReal.ofReal (4 * Real.pi ^ 2)⁻¹ ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [mul_eq_zero, or_iff_right hc4_ne]
  have hpol_tr : ∀ s ∈ Ioo (0 : ℝ) 1,
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ψx (trSU2 (su2Polar s θ ψ)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ψx (2 * Real.sqrt (1 - s) * Real.cos θ) := by
    intro s hs
    have hs_eq : sClamp s = s := sClamp_eq_of_mem ⟨hs.1.le, hs.2.le⟩
    simp_rw [trSU2_su2Polar, hs_eq, setLIntegral_const, Real.volume_Ioo,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpol_tr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mul_eq_zero, or_iff_right (by simp [Real.pi_pos] : ENNReal.ofReal (2 * Real.pi) ≠ 0)]
  have hsym_θ : ∀ R : ℝ,
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ψx (R * Real.cos θ) =
      2 * ∫⁻ θ in Ioo 0 Real.pi, ψx (R * Real.cos θ) := by
    intro R
    have hunion : Ioo (-Real.pi) Real.pi =ᵐ[volume] (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi : Set ℝ) := by
      change (fun θ : ℝ => θ ∈ Ioo (-Real.pi) Real.pi) =ᵐ[volume]
        (fun θ : ℝ => θ ∈ Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi)
      rw [Filter.EventuallyEq, ae_iff]
      have hdiff : {θ : ℝ | ¬((θ ∈ Ioo (-Real.pi) Real.pi) = (θ ∈ Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi))} = {0} := by
        ext θ; simp only [mem_ofPred_eq, mem_Ioo, mem_union, mem_singleton_iff, eq_iff_iff]
        constructor
        · intro hne
          by_contra h0
          rcases lt_or_gt_of_ne h0 with hlt | hgt
          · by_cases h1 : -Real.pi < θ
            · simp [h1, hlt, hlt.trans Real.pi_pos] at hne
            · simp [h1] at hne; linarith
          · by_cases h2 : θ < Real.pi
            · simp [h2, hgt, (neg_lt_zero.mpr Real.pi_pos).trans hgt] at hne
            · simp [h2] at hne; linarith
        · rintro rfl; simp [Real.pi_pos]
      rw [hdiff, measure_singleton]
    rw [setLIntegral_congr hunion, lintegral_union measurableSet_Ioo
      (disjoint_left.mpr fun x hx1 hx2 => (hx1.2.trans hx2.1).false)]
    have hneg : ∫⁻ θ in Ioo (-Real.pi) 0, ψx (R * Real.cos θ) =
        ∫⁻ θ in Ioo 0 Real.pi, ψx (R * Real.cos θ) := by
      let negf : ℝ → ℝ := fun θ => -θ
      have himg : negf '' Ioo 0 Real.pi = Ioo (-Real.pi) 0 := by
        ext θ; simp only [mem_image, mem_Ioo, negf]
        exact ⟨fun ⟨u, ⟨h1, h2⟩, h3⟩ => ⟨by linarith, by linarith⟩,
               fun ⟨h1, h2⟩ => ⟨-θ, ⟨by linarith, by linarith⟩, neg_neg θ⟩⟩
      have hder : ∀ θ ∈ Ioo 0 Real.pi, HasDerivWithinAt negf (-1) (Ioo 0 Real.pi) θ :=
        fun θ _ => (hasDerivAt_neg θ).hasDerivWithinAt
      have hinj : InjOn negf (Ioo 0 Real.pi) := neg_injective.injOn
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      simp [negf, Real.cos_neg]
    rw [hneg, two_mul]
  simp_rw [hsym_θ]
  rw [lintegral_const_mul' 2 _ (by norm_num),
    mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  have hm_int : Measurable (fun a : ℝ => ∫⁻ θ in Ioo 0 Real.pi, ψx (2 * Real.sqrt (1 - a) * Real.cos θ)) :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ψx (2 * Real.sqrt (1 - p.1) * Real.cos p.2))
      (hψx.comp hm_scos)
  rw [lintegral_eq_zero_iff hm_int]
  constructor
  · intro hae
    have hex : ∀ n : ℕ, ∃ s ∈ Ioo (0 : ℝ) 1,
        s < 1 / ((n : ℝ) + 2) ∧ ∫⁻ y in Ioo (-(2 * Real.sqrt (1 - s))) (2 * Real.sqrt (1 - s)), ψx y = 0 := by
      intro n
      have hpos : 0 < volume (Ioo (0 : ℝ) (1 / ((n : ℝ) + 2))) := by
        rw [Real.volume_Ioo]; simp; positivity
      have hsub : Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)) ⊆ Ioo 0 1 :=
        Ioo_subset_Ioo_right (div_le_one_of_le₀ (by linarith) (by positivity))
      have hae' : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)))),
          ∫⁻ θ in Ioo 0 Real.pi, ψx (2 * Real.sqrt (1 - s) * Real.cos θ) = 0 :=
        ae_restrict_of_ae_restrict_of_subset hsub hae
      have hmem : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)))),
          s ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)) := ae_restrict_mem measurableSet_Ioo
      have : NeZero (volume.restrict (Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)))) :=
        ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hpos.ne'⟩
      obtain ⟨s, hs_mem, hs0⟩ := (hmem.and hae').exists
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := hsub hs_mem
      have hR : 0 < 2 * Real.sqrt (1 - s) := by
        have : 0 < 1 - s := sub_pos.mpr hs01.2
        positivity
      exact ⟨s, hs01, hs_mem.2, (lintegral_cos_eq_zero_iff hR hψx).mpr hs0⟩
    choose s_seq _ hs_lt hs_zero using hex
    have hcov : Ioo (-2 : ℝ) 2 ⊆ ⋃ n : ℕ, Ioo (-(2 * Real.sqrt (1 - s_seq n))) (2 * Real.sqrt (1 - s_seq n)) := by
      intro x ⟨hx1, hx2⟩
      have hax : |x| < 2 := abs_lt.mpr ⟨hx1, hx2⟩
      have hd : 0 < 1 - (|x| / 2) ^ 2 := by
        have : |x| / 2 < 1 := by linarith
        nlinarith [abs_nonneg x]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      refine mem_iUnion.mpr ⟨n, ?_⟩
      have hsn : s_seq n < 1 - (|x| / 2) ^ 2 := by
        calc s_seq n < 1 / ((n : ℝ) + 2) := hs_lt n
          _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
          _ < 1 - (|x| / 2) ^ 2 := hn
      have hlt_sq : |x| / 2 < Real.sqrt (1 - s_seq n) :=
        Real.lt_sqrt_of_sq_lt (by linarith)
      exact abs_lt.mp (by linarith)
    refine le_antisymm ?_ bot_le
    calc ∫⁻ x in Ioo (-2 : ℝ) 2, ψx x
      _ ≤ ∫⁻ x in ⋃ n : ℕ, Ioo (-(2 * Real.sqrt (1 - s_seq n))) (2 * Real.sqrt (1 - s_seq n)), ψx x :=
          lintegral_mono_set hcov
      _ ≤ ∑' n : ℕ, ∫⁻ x in Ioo (-(2 * Real.sqrt (1 - s_seq n))) (2 * Real.sqrt (1 - s_seq n)), ψx x :=
          lintegral_iUnion_le _ _
      _ = 0 := by simp [hs_zero]
  · intro hzero
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change ∫⁻ θ in Ioo 0 Real.pi, ψx (2 * Real.sqrt (1 - s) * Real.cos θ) = 0
    have hR : 0 < 2 * Real.sqrt (1 - s) := by
      have : 0 < 1 - s := sub_pos.mpr hs.2
      positivity
    rw [← lintegral_cos_eq_zero_iff hR hψx]
    refine le_antisymm ((lintegral_mono_set ?_).trans hzero.le) bot_le
    have hlt1 : Real.sqrt (1 - s) < 1 := by
      calc Real.sqrt (1 - s) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (sub_nonneg.mpr hs.2.le) (by linarith [hs.1])
        _ = 1 := Real.sqrt_one
    exact Ioo_subset_Ioo (by linarith) (by linarith)


private lemma measurableSet_ne_iff {α : Type*} [MeasurableSpace α] {s₁ s₂ : Set α}
    (h₁ : MeasurableSet s₁) (h₂ : MeasurableSet s₂) :
    MeasurableSet {x | (x ∈ s₁) ≠ (x ∈ s₂)} := by
  have heq : {x | (x ∈ s₁) ≠ (x ∈ s₂)} = (s₁ \ s₂) ∪ (s₂ \ s₁) := by
    ext x; by_cases hx1 : x ∈ s₁ <;> by_cases hx2 : x ∈ s₂ <;> simp [hx1, hx2]
  rw [heq]; exact (h₁.diff h₂).union (h₂.diff h₁)

-- =====================================================================
-- STEP 4.1: Irrational Circle Rotation Ergodicity via Parseval on AddCircle (2π)
-- =====================================================================

private lemma circle_rotation_zero_or_full {S : Set ℝ} (hS : MeasurableSet S)
    (hper : ∀ ϑ : ℝ, ϑ + 2 * Real.pi ∈ S ↔ ϑ ∈ S)
    {α : ℝ} (hinv : ∀ ϑ : ℝ, ϑ + α ∈ S ↔ ϑ ∈ S)
    (hα : ∀ n : ℤ, n ≠ 0 → Complex.exp (↑(n : ℝ) * ↑α * Complex.I) ≠ 1) :
    (∫⁻ ϑ in Ioo (-Real.pi) Real.pi, S.indicator (fun _ => (1 : ℝ≥0∞)) ϑ) = 0 ∨
      (∫⁻ ϑ in Ioo (-Real.pi) Real.pi, Sᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ϑ) = 0 := by
  let T : ℝ := 2 * Real.pi
  have hT_pos : 0 < T := by positivity
  have : Fact (0 < T) := ⟨hT_pos⟩
  let fR : ℝ → ℂ := S.indicator 1
  have hfR_per : Function.Periodic fR T := fun ϑ => by
    dsimp [fR]
    by_cases h : ϑ ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hper ϑ).mpr h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hper ϑ).mp h)]
  let fC : AddCircle T → ℂ := Function.Periodic.lift hfR_per
  have hfC_coe : ∀ ϑ : ℝ, fC (ϑ : AddCircle T) = fR ϑ := Function.Periodic.lift_coe hfR_per
  have hfC_eq_equiv : fC = fun z : AddCircle T => fR ((AddCircle.equivIco T 0 z) : ℝ) := by
    ext z
    have hz : (((AddCircle.equivIco T 0 z) : ℝ) : AddCircle T) = z :=
      (AddCircle.equivIco T 0).left_inv z
    rw [← hfC_coe, hz]
  have hfC_meas : Measurable fC := by
    rw [hfC_eq_equiv]
    exact ((measurable_const.indicator hS).comp measurable_subtype_coe).comp
      (AddCircle.measurableEquivIco T 0).measurable
  have hfC_01 : ∀ z : AddCircle T, fC z = 0 ∨ fC z = 1 := by
    intro z
    induction z using QuotientAddGroup.induction_on with | H ϑ =>
    rw [hfC_coe]
    by_cases h : ϑ ∈ S
    · exact Or.inr (indicator_of_mem h _)
    · exact Or.inl (indicator_of_notMem h _)
  have hfC_norm : ∀ z : AddCircle T, ‖fC z‖ ≤ 1 := by
    intro z
    rcases hfC_01 z with h0 | h1
    · simp [h0]
    · simp [h1]
  have hfC_shift : ∀ z : AddCircle T, fC (z + (α : AddCircle T)) = fC z := by
    intro z
    induction z using QuotientAddGroup.induction_on with | H ϑ =>
    rw [← QuotientAddGroup.mk_add, hfC_coe, hfC_coe]
    dsimp [fR]
    by_cases h : ϑ ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hinv ϑ).mpr h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hinv ϑ).mp h)]
  have hfC_L2 : MemLp fC 2 AddCircle.haarAddCircle :=
    MemLp.of_bound hfC_meas.aestronglyMeasurable 1 (ae_of_all _ hfC_norm)
  have hcoeff_zero : ∀ n : ℤ, n ≠ 0 → fourierCoeff fC n = 0 := by
    intro n hn
    have hrot : fourierCoeff fC n = fourier (-n) (α : AddCircle T) * fourierCoeff fC n := by
      unfold fourierCoeff
      conv_lhs =>
        rw [← integral_add_right_eq_self
          (fun t : AddCircle T => fourier (-n) t • fC t) (α : AddCircle T)]
      have hfun : (fun t : AddCircle T => fourier (-n) (t + (α : AddCircle T)) • fC (t + (α : AddCircle T))) =
          (fun t : AddCircle T => (fourier (-n) (α : AddCircle T) : ℂ) * (fourier (-n) t • fC t)) := by
        ext t
        rw [hfC_shift t]
        simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, smul_eq_mul]
        ring
      rw [hfun, integral_const_mul]
    have hne1 : (fourier (-n) (α : AddCircle T) : ℂ) ≠ 1 := by
      rw [fourier_coe_apply]
      have harg : 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑α / ↑T =
          ↑(((-n : ℤ) : ℝ)) * ↑α * Complex.I := by
        have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
          exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        dsimp [T]; push_cast; field_simp
      rw [harg]
      exact hα (-n) (neg_ne_zero.mpr hn)
    have hsub : (1 - (fourier (-n) (α : AddCircle T) : ℂ)) * fourierCoeff fC n = 0 := by
      linear_combination hrot
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1.symm)
  set c : ℂ := fourierCoeff fC 0
  let gC : AddCircle T → ℂ := fun z => fC z - c * fourier 0 z
  have hgC_meas : Measurable gC := hfC_meas.sub (measurable_const.mul (fourier 0).continuous.measurable)
  have hgC_L2 : MemLp gC 2 AddCircle.haarAddCircle :=
    MemLp.of_bound hgC_meas.aestronglyMeasurable (1 + ‖c‖) (ae_of_all _ fun z => by
      change ‖fC z - c * fourier 0 z‖ ≤ 1 + ‖c‖
      rw [fourier_zero, mul_one]
      exact (norm_sub_le _ _).trans (add_le_add (hfC_norm z) le_rfl))
  have hgC_coeff : ∀ n : ℤ, fourierCoeff (hgC_L2.toLp) n = 0 := by
    intro n
    rw [congrFun (fourierCoeff_congr_ae hgC_L2.coeFn_toLp) n]
    have hf_int : Integrable fC AddCircle.haarAddCircle :=
      hfC_L2.integrable (by norm_num)
    have h0_int : Integrable (fun z : AddCircle T => (-c) * fourier 0 z) AddCircle.haarAddCircle :=
      ((fourier 0).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul (-c)
    have hrew : gC = fC + (fun z : AddCircle T => (-c) * fourier 0 z) := by
      ext z; dsimp [gC]; ring
    rw [hrew, congrFun (fourierCoeff.add hf_int h0_int) n,
      Pi.add_apply, fourierCoeff.const_mul, fourierCoeff_fourier]
    by_cases hn : n = 0
    · subst hn; simp [c]
    · simp [hn, hcoeff_zero n hn]
  have hparseval := tsum_sq_fourierCoeff hgC_L2.toLp
  simp_rw [hgC_coeff, norm_zero, zero_pow (by norm_num : 2 ≠ 0), tsum_zero] at hparseval
  have hg_int_sq : Integrable (fun z : AddCircle T => ‖(hgC_L2.toLp : AddCircle T → ℂ) z‖ ^ 2)
      AddCircle.haarAddCircle :=
    (Lp.memLp hgC_L2.toLp).norm.integrable_sq
  have hg_ae0 : (fun z : AddCircle T => ‖(hgC_L2.toLp : AddCircle T → ℂ) z‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hg_int_sq).mp hparseval.symm
  have hf_ae_c : fC =ᵐ[AddCircle.haarAddCircle] fun _ => c := by
    filter_upwards [hgC_L2.coeFn_toLp, hg_ae0] with z hz1 hz2
    have hnorm0 : ‖gC z‖ = 0 := sq_eq_zero_iff.mp (by simpa [hz1] using hz2)
    have hsub0 : fC z - c = 0 := by
      have hgz : gC z = fC z - c := by change fC z - c * fourier 0 z = _; rw [fourier_zero, mul_one]
      rw [← hgz]; exact norm_eq_zero.mp hnorm0
    exact sub_eq_zero.mp hsub0
  obtain ⟨z₀, hz₀⟩ := hf_ae_c.exists
  have hc01 : c = 0 ∨ c = 1 := by
    rcases hfC_01 z₀ with h0 | h1 <;> [exact Or.inl (hz₀.symm.trans h0); exact Or.inr (hz₀.symm.trans h1)]
  have hf_ae_vol : fC =ᵐ[volume] fun _ => c := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure hf_ae_c _
  rcases hc01 with hc | hc
  · left
    let indC : AddCircle T → ℝ≥0∞ := fun z => ENNReal.ofReal ‖fC z‖
    have hvol0 : ∫⁻ z : AddCircle T, indC z = 0 :=
      (lintegral_congr_ae (hf_ae_vol.mono fun z hz => by dsimp [indC]; rw [hz, hc]; simp)).trans
        lintegral_zero
    have hpre := AddCircle.lintegral_preimage T (-Real.pi) indC
    rw [show -Real.pi + T = Real.pi by dsimp [T]; ring, hvol0] at hpre
    have hsub : Ioo (-Real.pi) Real.pi ⊆ Ioc (-Real.pi) Real.pi := Ioo_subset_Ioc_self
    refine le_antisymm ((lintegral_mono_set hsub).trans (le_of_eq ?_)) bot_le
    rw [← hpre]
    refine setLIntegral_congr_fun measurableSet_Ioc fun ϑ _ => ?_
    dsimp [indC]
    rw [hfC_coe]
    by_cases h : ϑ ∈ S <;> simp [fR, h]
  · right
    let indC : AddCircle T → ℝ≥0∞ := fun z => ENNReal.ofReal ‖1 - fC z‖
    have hvol0 : ∫⁻ z : AddCircle T, indC z = 0 :=
      (lintegral_congr_ae (hf_ae_vol.mono fun z hz => by dsimp [indC]; rw [hz, hc]; simp)).trans
        lintegral_zero
    have hpre := AddCircle.lintegral_preimage T (-Real.pi) indC
    rw [show -Real.pi + T = Real.pi by dsimp [T]; ring, hvol0] at hpre
    have hsub : Ioo (-Real.pi) Real.pi ⊆ Ioc (-Real.pi) Real.pi := Ioo_subset_Ioc_self
    refine le_antisymm ((lintegral_mono_set hsub).trans (le_of_eq ?_)) bot_le
    rw [← hpre]
    refine setLIntegral_congr_fun measurableSet_Ioc fun ϑ _ => ?_
    dsimp [indC]
    rw [hfC_coe]
    by_cases h : ϑ ∈ S <;> simp [fR, h]

private lemma volume_bad_angles_eq_zero :
    volume {α : ℝ | ∃ n : ℤ, n ≠ 0 ∧ Complex.exp (↑(n : ℝ) * ↑α * Complex.I) = 1} = 0 := by
  let S := {α : ℝ | ∃ n : ℤ, n ≠ 0 ∧ Complex.exp (↑(n : ℝ) * ↑α * Complex.I) = 1}
  have hsub : S ⊆ Set.range (fun p : ℤ × ℤ => (p.2 : ℝ) * (2 * Real.pi) / (p.1 : ℝ)) := by
    rintro α ⟨n, hn, hexp⟩
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk' : (↑(n : ℝ) * ↑α : ℂ) * Complex.I = (↑(k : ℝ) * (2 * ↑Real.pi) : ℂ) * Complex.I := by
      push_cast; linear_combination hk
    have hkR : (n : ℝ) * α = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hk'
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    refine ⟨(n, k), ?_⟩
    dsimp
    rw [div_eq_iff hnR]; linarith
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

-- =====================================================================
-- 1D & 2D Coordinate Null-Set Helpers
-- =====================================================================

private lemma lintegral_affine_pos_eq_zero_iff {a b u v : ℝ} (ha : 0 < a)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in Ioo (a * u + b) (a * v + b), g y = 0) ↔
      (∫⁻ x in Ioo u v, g (a * x + b) = 0) := by
  let f : ℝ → ℝ := fun x => a * x + b
  have himg : f '' Ioo u v = Ioo (a * u + b) (a * v + b) := by
    ext y; simp only [mem_image, mem_Ioo, f]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; constructor <;> nlinarith
    · rintro ⟨hy1, hy2⟩
      refine ⟨(y - b) / a, ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ ha]; linarith
      · rw [div_lt_iff₀ ha]; linarith
      · field_simp; ring
  have hinj : InjOn f (Ioo u v) := fun x _ y _ hxy => by dsimp [f] at hxy; nlinarith
  have hder : ∀ x ∈ Ioo u v, HasDerivWithinAt f a (Ioo u v) x := fun x _ =>
    (((hasDerivAt_id x).const_mul a).add_const b |>.congr_deriv (by ring)).hasDerivWithinAt
  rw [← himg]
  exact lintegral_image_eq_zero_iff measurableSet_Ioo (by fun_prop) hder
    measurable_const (fun _ _ => ha.ne') hinj hg

private lemma lintegral_affine_neg_eq_zero_iff {a b u v : ℝ} (ha : a < 0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in Ioo (a * v + b) (a * u + b), g y = 0) ↔
      (∫⁻ x in Ioo u v, g (a * x + b) = 0) := by
  let f : ℝ → ℝ := fun x => a * x + b
  have himg : f '' Ioo u v = Ioo (a * v + b) (a * u + b) := by
    ext y; simp only [mem_image, mem_Ioo, f]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; constructor <;> nlinarith
    · rintro ⟨hy1, hy2⟩
      have hna : 0 < -a := neg_pos.mpr ha
      refine ⟨(b - y) / (-a), ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hna]; linarith
      · rw [div_lt_iff₀ hna]; linarith
      · have hane : a ≠ 0 := ha.ne; field_simp; ring
  have hinj : InjOn f (Ioo u v) := fun x _ y _ hxy => by dsimp [f] at hxy; nlinarith
  have hder : ∀ x ∈ Ioo u v, HasDerivWithinAt f a (Ioo u v) x := fun x _ =>
    (((hasDerivAt_id x).const_mul a).add_const b |>.congr_deriv (by ring)).hasDerivWithinAt
  rw [← himg]
  exact lintegral_image_eq_zero_iff measurableSet_Ioo (by fun_prop) hder
    measurable_const (fun _ _ => ha.ne) hinj hg

private lemma lintegral_four_sin_sq_eq_zero_iff {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p in Ioo (0 : ℝ) 4, g p = 0) ↔
      (∫⁻ α in Ioo 0 (Real.pi / 2), g (4 * Real.sin α ^ 2) = 0) := by
  let f : ℝ → ℝ := fun α => 4 * Real.sin α ^ 2
  let f' : ℝ → ℝ := fun α => 8 * Real.sin α * Real.cos α
  have himg : f '' Ioo 0 (Real.pi / 2) = Ioo 0 4 := by
    ext p; simp only [mem_image, mem_Ioo, f]
    constructor
    · rintro ⟨α, ⟨h0, hpi2⟩, rfl⟩
      have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
      have hs1 : Real.sin α < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hpi2.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hpi2
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨hp0, hp4⟩
      set r := Real.sqrt p / 2
      have hr0 : 0 < r := by dsimp [r]; positivity
      have hr1 : r < 1 := by
        dsimp [r]
        have : Real.sqrt p < 2 := by
          calc Real.sqrt p < Real.sqrt 4 := Real.sqrt_lt_sqrt hp0.le hp4
            _ = 2 := by norm_num
        linarith
      refine ⟨Real.arcsin r, ⟨Real.arcsin_pos.mpr hr0, ?_⟩, ?_⟩
      · rw [Real.arcsin_lt_pi_div_two]; exact hr1
      · rw [Real.sin_arcsin (by linarith) hr1.le]
        dsimp [r]; rw [div_pow, Real.sq_sqrt hp0.le]; ring
  have hinj : InjOn f (Ioo 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    dsimp [f] at hxy
    have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
    have hsin : Real.sin x = Real.sin y := by nlinarith
    exact Real.strictMonoOn_sin.injOn
      ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
      ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩ hsin
  have hder : ∀ α ∈ Ioo 0 (Real.pi / 2), HasDerivWithinAt f (f' α) (Ioo 0 (Real.pi / 2)) α := by
    intro α _
    have hd : HasDerivAt (fun α : ℝ => Real.sin α ^ 2) (2 * Real.sin α ^ 1 * Real.cos α) α :=
      (hasDerivAt_pow 2 (Real.sin α)).comp α (Real.hasDerivAt_sin α)
    exact ((hd.const_mul 4).congr_deriv (by dsimp [f']; ring)).hasDerivWithinAt
  have hne : ∀ α ∈ Ioo 0 (Real.pi / 2), f' α ≠ 0 := by
    intro α hα
    have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    dsimp [f']; positivity
  rw [← himg]
  exact lintegral_image_eq_zero_iff measurableSet_Ioo (by fun_prop) hder (by fun_prop) hne hinj hg

private lemma lintegral_alpha_s_eq_zero_iff {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, G (2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2) = 0) ↔
      (∫⁻ t in Ioo (-2 : ℝ) 2, ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)), G (x, t) = 0) := by
  let Dset : Set (ℝ × ℝ) := {q | q.1 ^ 2 - 2 < q.2}
  have hDset : MeasurableSet Dset := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  let G' : ℝ × ℝ → ℝ≥0∞ := Dset.indicator G
  have hG' : Measurable G' := hG.indicator hDset
  let φ : ℝ → ℝ≥0∞ := fun x => ∫⁻ t in Ioo (-2 : ℝ) 2, G' (x, t)
  have hφ : Measurable φ := Measurable.lintegral_prod_right' hG'
  have hinner_α : ∀ α ∈ Ioo 0 Real.pi,
      (∫⁻ s in Ioo 0 1, G (2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2) = 0) ↔
        φ (2 * Real.cos α) = 0 := by
    intro α hα
    set x := 2 * Real.cos α
    have hx_mem : x ∈ Ioo (-2 : ℝ) 2 := by
      have hc1 : -1 < Real.cos α := by
        rw [← Real.cos_pi]; exact Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα.2
      have hc2 : Real.cos α < 1 := by
        rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1.le, hα.2.le⟩ hα.1
      dsimp [x]; constructor <;> linarith
    have hsin : 4 * Real.sin α ^ 2 = 4 - x ^ 2 := by
      dsimp [x]; rw [Real.sin_sq]; ring
    have ha : -(4 - x ^ 2) < 0 := by nlinarith [hx_mem.1, hx_mem.2]
    have haff := lintegral_affine_neg_eq_zero_iff ha (u := 0) (v := 1)
      (b := 2) (g := fun t => G (x, t)) (hG.comp (measurable_const.prodMk measurable_id))
    have hrew1 : ∫⁻ s in Ioo (0 : ℝ) 1, G (x, 2 - 4 * s * Real.sin α ^ 2) =
        ∫⁻ s in Ioo (0 : ℝ) 1, G (x, -(4 - x ^ 2) * s + 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      congr 2; linear_combination -s * hsin
    have hrew2 : ∫⁻ t in Ioo (-(4 - x ^ 2) * 1 + 2) (-(4 - x ^ 2) * 0 + 2), G (x, t) =
        φ x := by
      rw [show -(4 - x ^ 2) * 1 + 2 = x ^ 2 - 2 by ring,
        show -(4 - x ^ 2) * 0 + 2 = (2 : ℝ) by ring]
      dsimp [φ, G']
      let Sx : Set ℝ := {t | (x, t) ∈ Dset}
      have hSx : MeasurableSet Sx := hDset.preimage (by fun_prop)
      have hind_x : ∀ t : ℝ, Dset.indicator G (x, t) = Sx.indicator (fun t => G (x, t)) t := fun t => by
        by_cases h : (x, t) ∈ Dset <;> simp [Sx, h]
      simp_rw [hind_x]
      rw [setLIntegral_indicator hSx]
      have hset : Ioo (-2 : ℝ) 2 ∩ Sx = Ioo (x ^ 2 - 2) 2 := by
        ext t; simp only [mem_inter_iff, mem_Ioo, Sx, Dset, mem_ofPred_eq]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨by nlinarith [sq_nonneg x], h2⟩, h1⟩⟩
      rw [inter_comm, hset]
    rw [hrew1, ← haff, hrew2]
  have hm_map : Measurable (fun p : ℝ × ℝ => (2 * Real.cos p.1, 2 - 4 * p.2 * Real.sin p.1 ^ 2)) := by
    fun_prop
  have hm_lhs : Measurable (fun α : ℝ => ∫⁻ s in Ioo 0 1, G (2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2)) :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => G (2 * Real.cos p.1, 2 - 4 * p.2 * Real.sin p.1 ^ 2))
      (hG.comp hm_map)
  have hcos_iff : (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, G (2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2) = 0) ↔
      (∫⁻ α in Ioo 0 Real.pi, φ (2 * Real.cos α) = 0) := by
    rw [lintegral_eq_zero_iff hm_lhs,
      lintegral_eq_zero_iff (f := fun α => φ (2 * Real.cos α)) (hφ.comp (by fun_prop))]
    constructor <;> intro h <;> filter_upwards [ae_restrict_mem measurableSet_Ioo, h] with α hα h0
    · exact (hinner_α α hα).mp h0
    · exact (hinner_α α hα).mpr h0
  rw [hcos_iff, ← lintegral_cos_eq_zero_iff (by norm_num : (0 : ℝ) < 2) hφ]
  dsimp [φ]
  rw [lintegral_lintegral_swap (f := fun x t => G' (x, t)) hG'.aemeasurable]
  have hinner_t : ∀ t ∈ Ioo (-2 : ℝ) 2,
      ∫⁻ x in Ioo (-2 : ℝ) 2, G' (x, t) =
      ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)), G (x, t) := by
    intro t ht
    have ht2 : 0 < t + 2 := by linarith [ht.1]
    have hsq_lt2 : Real.sqrt (t + 2) < 2 := by
      calc Real.sqrt (t + 2) < Real.sqrt 4 := Real.sqrt_lt_sqrt ht2.le (by linarith [ht.2])
        _ = 2 := by norm_num
    let St : Set ℝ := {x | (x, t) ∈ Dset}
    have hSt : MeasurableSet St := hDset.preimage (by fun_prop)
    have hind_t : ∀ x : ℝ, G' (x, t) = St.indicator (fun x => G (x, t)) x := fun x => by
      by_cases h : (x, t) ∈ Dset <;> simp [G', St, h]
    simp_rw [hind_t]
    rw [setLIntegral_indicator hSt]
    have hset : Ioo (-2 : ℝ) 2 ∩ St = Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)) := by
      ext x; simp only [mem_inter_iff, mem_Ioo, St, Dset, mem_ofPred_eq]
      constructor
      · rintro ⟨_, hxt⟩
        have hlt : |x| < Real.sqrt (t + 2) :=
          Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
        exact abs_lt.mp hlt
      · rintro ⟨hx1, hx2⟩
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have habs : |x| < Real.sqrt (t + 2) := abs_lt.mpr ⟨hx1, hx2⟩
        have hsq : x ^ 2 < (Real.sqrt (t + 2)) ^ 2 := by
          rw [← sq_abs]; exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos (Real.sqrt_pos.mpr ht2)]; exact habs)
        rw [Real.sq_sqrt ht2.le] at hsq
        linarith
    rw [inter_comm, hset]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner_t]

-- =====================================================================
-- Modular Sub-Lemmas for Steps 4.2 & 4.3
-- =====================================================================

private lemma swap_measurePreserving_μ₂ :
    MeasurePreserving (fun U : Fin 2 → SU2 => ![U 1, U 0]) μ₂ μ₂ := by
  have := μ₀_isProbabilityMeasure
  let sw : (Fin 2 → SU2) → (Fin 2 → SU2) := fun U => ![U 1, U 0]
  have hm : Measurable sw :=
    measurable_pi_lambda _ (Fin.forall_fin_two.mpr ⟨measurable_pi_apply 1, measurable_pi_apply 0⟩)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : sw ⁻¹' Set.univ.pi s = Set.univ.pi ![s 1, s 0] := by
    ext U; simp [sw, Fin.forall_fin_two]; tauto
  unfold μ₂
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [mul_comm]

-- Sub-lemma A: Circle step producing A_N ⊆ ℝ × ℝ
private def circleSetA (N : Set (Fin 2 → SU2)) : Set (ℝ × ℝ) :=
  {p | 0 < ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, N.indicator (fun _ => (1 : ℝ≥0∞)) (Ψ p.1 p.2 ϑ)}

private lemma measurableSet_circleSetA {N : Set (Fin 2 → SU2)} (hN : MeasurableSet N) :
    MeasurableSet (circleSetA N) := by
  have hm_c : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hm : Measurable (fun p : ℝ × ℝ =>
      ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, N.indicator (fun _ => (1 : ℝ≥0∞)) (Ψ p.1 p.2 ϑ)) :=
    Measurable.lintegral_prod_right'
      (f := fun q : (ℝ × ℝ) × ℝ => N.indicator (fun _ => (1 : ℝ≥0∞)) (Ψ q.1.1 q.1.2 q.2))
      (((measurable_const.indicator hN).comp continuous_Ψ.measurable).comp hm_c)
  exact measurableSet_Ioi.preimage hm

private lemma circleSetA_sq {N : Set (Fin 2 → SU2)}
    (hsq : ∀ α s ϑ : ℝ, Ψ α s ϑ ∈ N → Ψ (2 * α) s ϑ ∈ N)
    {α s : ℝ} (h : (α, s) ∈ circleSetA N) : (2 * α, s) ∈ circleSetA N := by
  simp only [circleSetA, mem_ofPred_eq] at h ⊢
  refine h.trans_le (lintegral_mono fun ϑ => ?_)
  by_cases hm : Ψ α s ϑ ∈ N
  · rw [indicator_of_mem hm, indicator_of_mem (hsq α s ϑ hm)]
  · rw [indicator_of_notMem hm]; exact bot_le

private lemma circleSetA_diff_zero {N : Set (Fin 2 → SU2)} (hN : MeasurableSet N)
    (hrot : ∀ α s ϑ : ℝ, Ψ α s (ϑ + α) ∈ N ↔ Ψ α s ϑ ∈ N) :
    (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
      {p : ℝ × ℝ × ℝ | (Ψ p.1 p.2.1 p.2.2 ∈ N) ≠ ((p.1, p.2.1) ∈ circleSetA N)}.indicator
        (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ)) = 0 := by
  let A_N := circleSetA N
  have hA_N : MeasurableSet A_N := measurableSet_circleSetA hN
  let Diff_A : Set (ℝ × ℝ × ℝ) := {p | (Ψ p.1 p.2.1 p.2.2 ∈ N) ≠ ((p.1, p.2.1) ∈ A_N)}
  have hDiff_A_meas : MeasurableSet Diff_A :=
    measurableSet_ne_iff (continuous_Ψ.measurable hN) ((measurable_fst.prodMk measurable_snd.fst) hA_N)
  let Bad := {α : ℝ | ∃ n : ℤ, n ≠ 0 ∧ Complex.exp (↑(n : ℝ) * ↑α * Complex.I) = 1}
  have hgood : ∀ α : ℝ, α ∉ Bad → ∀ s : ℝ,
      ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, Diff_A.indicator (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ) = 0 := by
    intro α hα s
    have hα' : ∀ n : ℤ, n ≠ 0 → Complex.exp (↑(n : ℝ) * ↑α * Complex.I) ≠ 1 :=
      fun n hn heq => hα ⟨n, hn, heq⟩
    let S_ϑ : Set ℝ := {ϑ | Ψ α s ϑ ∈ N}
    have hS_meas : MeasurableSet S_ϑ :=
      (continuous_Ψ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable hN
    have hS_per : ∀ ϑ : ℝ, ϑ + 2 * Real.pi ∈ S_ϑ ↔ ϑ ∈ S_ϑ :=
      fun ϑ => by simp [S_ϑ, Ψ_add_two_pi]
    have hS_inv : ∀ ϑ : ℝ, ϑ + α ∈ S_ϑ ↔ ϑ ∈ S_ϑ :=
      fun ϑ => hrot α s ϑ
    rcases circle_rotation_zero_or_full hS_meas hS_per hS_inv hα' with h0 | h1
    · have hnotA : (α, s) ∉ A_N := by
        simp only [A_N, circleSetA, mem_ofPred_eq]
        have heq : ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, N.indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α s ϑ) =
            ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, S_ϑ.indicator (fun _ => (1 : ℝ≥0∞)) ϑ :=
          setLIntegral_congr_fun measurableSet_Ioo fun ϑ _ => by
            by_cases h : Ψ α s ϑ ∈ N <;> simp [S_ϑ, h]
        rw [heq, h0]; simp
      rw [← h0]
      refine setLIntegral_congr_fun measurableSet_Ioo fun ϑ _ => ?_
      by_cases h : Ψ α s ϑ ∈ N <;> simp [Diff_A, S_ϑ, h, hnotA]
    · by_cases hA : (α, s) ∈ A_N
      · rw [← h1]
        refine setLIntegral_congr_fun measurableSet_Ioo fun ϑ _ => ?_
        by_cases h : Ψ α s ϑ ∈ N <;> simp [Diff_A, S_ϑ, h, hA]
      · have hz : ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, N.indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α s ϑ) = 0 := by
          simp only [A_N, circleSetA, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hA
          exact hA
        rw [← hz]
        refine setLIntegral_congr_fun measurableSet_Ioo fun ϑ _ => ?_
        by_cases h : Ψ α s ϑ ∈ N <;> simp [Diff_A, h, hA]
  have hm_c : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ => Diff_A.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.1, q.1.2, q.2)) :=
    (measurable_const.indicator hDiff_A_meas).comp hm_c
  have hm_α : Measurable (fun α : ℝ => ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
      Diff_A.indicator (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ)) :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm1)
  rw [lintegral_eq_zero_iff hm_α]
  have hbad0 : volume {α : ℝ | ¬ α ∉ Bad} = 0 := by
    have : {α : ℝ | ¬ α ∉ Bad} = Bad := by ext α; simp
    rw [this]; exact volume_bad_angles_eq_zero
  have hae_bad : ∀ᵐ α ∂volume.restrict (Ioo 0 Real.pi), α ∉ Bad :=
    ae_restrict_of_ae (ae_iff.mpr hbad0)
  filter_upwards [hae_bad] with α hα
  change ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, Diff_A.indicator (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ) = 0
  exact (setLIntegral_congr_fun measurableSet_Ioo fun s _ => hgood α hα s).trans lintegral_zero

-- Sub-lemma B: Swap symmetry step producing I_N ⊆ ℝ from A_N ⊆ ℝ × ℝ
private def traceSetB (A_N : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | (Real.arccos (q.1 / 2), (2 - q.2) / (4 - q.1 ^ 2)) ∈ A_N}

private def commSetI (A_N : Set (ℝ × ℝ)) : Set ℝ :=
  {t | 0 < ∫⁻ y in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)),
    (traceSetB A_N).indicator (fun _ => (1 : ℝ≥0∞)) (y, t)}

private lemma measurableSet_traceSetB {A_N : Set (ℝ × ℝ)} (hA : MeasurableSet A_N) :
    MeasurableSet (traceSetB A_N) :=
  hA.preimage ((Real.continuous_arccos.measurable.comp (measurable_fst.div_const 2)).prodMk (by fun_prop))

private lemma measurableSet_commSetI {A_N : Set (ℝ × ℝ)} (hA : MeasurableSet A_N) :
    MeasurableSet (commSetI A_N) := by
  have hB : MeasurableSet (traceSetB A_N) := measurableSet_traceSetB hA
  let SubY : Set (ℝ × ℝ) := {q | q.2 ∈ Ioo (-Real.sqrt (q.1 + 2)) (Real.sqrt (q.1 + 2))}
  have hSubY : MeasurableSet SubY :=
    (isOpen_lt (by fun_prop) continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd (by fun_prop)).measurableSet
  have hm_ind : Measurable (fun q : ℝ × ℝ =>
      SubY.indicator (fun q => (traceSetB A_N).indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1)) q) :=
    ((measurable_const.indicator hB).comp (measurable_snd.prodMk measurable_fst)).indicator hSubY
  have heq : commSetI A_N =
      (fun t : ℝ => ∫⁻ y, SubY.indicator (fun q => (traceSetB A_N).indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1)) (t, y)) ⁻¹' Ioi 0 := by
    ext t; simp only [commSetI, mem_ofPred_eq, mem_preimage, mem_Ioi]
    suffices (∫⁻ y in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)),
        (traceSetB A_N).indicator (fun _ => (1 : ℝ≥0∞)) (y, t)) =
      ∫⁻ y, SubY.indicator (fun q => (traceSetB A_N).indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1)) (t, y) by
      rw [this]
    rw [← lintegral_indicator (measurableSet_Ioo : MeasurableSet (Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2))))]
    congr 1
  rw [heq]
  exact measurableSet_Ioi.preimage (Measurable.lintegral_prod_right' hm_ind)

private def swapRadius (q : ℝ × ℝ) : ℝ :=
  2 * Real.sqrt ((q.2 + 2 - q.1 ^ 2) / (4 - q.1 ^ 2))

private def swapPair0 (U : Fin 2 → SU2) : ℝ × ℝ :=
  (trSU2 (U 0), trSU2 (commSU2 (U 0) (U 1)))

private def swapPair1 (U : Fin 2 → SU2) : ℝ × ℝ :=
  (trSU2 (U 1), trSU2 (commSU2 (U 0) (U 1)))

private def swapDiffSet (B_N : Set (ℝ × ℝ)) : Set (Fin 2 → SU2) :=
  {U | (swapPair0 U ∈ B_N) ≠ (swapPair1 U ∈ B_N)}

private def swapMSet (B_N : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {z | z.2 ∈ Ioo (-swapRadius z.1) (swapRadius z.1) ∧ ((z.1 ∈ B_N) ≠ ((z.2, z.1.2) ∈ B_N))}

private def swapGFun (B_N : Set (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ y, (swapMSet B_N).indicator (fun _ => (1 : ℝ≥0∞)) (q, y)

private lemma measurableSet_swapMSet {B_N : Set (ℝ × ℝ)} (hB_N : MeasurableSet B_N) :
    MeasurableSet (swapMSet B_N) := by
  have hR : Measurable swapRadius := by unfold swapRadius; fun_prop
  have h1 : MeasurableSet {z : (ℝ × ℝ) × ℝ | z.2 ∈ Ioo (-swapRadius z.1) (swapRadius z.1)} :=
    (measurableSet_lt (hR.neg.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hR.comp measurable_fst))
  have h2 : MeasurableSet {z : (ℝ × ℝ) × ℝ | (z.1 ∈ B_N) ≠ ((z.2, z.1.2) ∈ B_N)} :=
    measurableSet_ne_iff (measurable_fst hB_N) ((measurable_snd.prodMk measurable_fst.snd) hB_N)
  exact h1.inter h2

private lemma measurable_swapGFun {B_N : Set (ℝ × ℝ)} (hB_N : MeasurableSet B_N) :
    Measurable (swapGFun B_N) :=
  Measurable.lintegral_prod_right' (measurable_const.indicator (measurableSet_swapMSet hB_N))

private lemma measurable_swapPair0 : Measurable swapPair0 :=
  (continuous_trSU2.comp (continuous_apply 0)).measurable.prodMk
    (continuous_trSU2.comp ((continuous_apply 0).mul (continuous_apply 1) |>.mul
      (continuous_apply 0).inv |>.mul (continuous_apply 1).inv)).measurable

private lemma measurable_swapPair1 : Measurable swapPair1 :=
  (continuous_trSU2.comp (continuous_apply 1)).measurable.prodMk measurable_swapPair0.snd

private lemma μ₂_swapDiffSet_eq_zero {N : Set (Fin 2 → SU2)} (hN : MeasurableSet N)
    (hconj : ∀ (g : SU2) (U : Fin 2 → SU2), (fun j => g * U j * g⁻¹) ∈ N ↔ U ∈ N)
    (hswap : ∀ U : Fin 2 → SU2, ![U 1, U 0] ∈ N ↔ U ∈ N)
    {A_N : Set (ℝ × ℝ)} (hA_N : MeasurableSet A_N)
    (hDiff_A_zero : (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
      {p : ℝ × ℝ × ℝ | (Ψ p.1 p.2.1 p.2.2 ∈ N) ≠ ((p.1, p.2.1) ∈ A_N)}.indicator
        (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ)) = 0) :
    μ₂ (swapDiffSet (traceSetB A_N)) = 0 := by
  have hB_N : MeasurableSet (traceSetB A_N) := measurableSet_traceSetB hA_N
  have hBA_eq : ∀ α ∈ Ioo 0 Real.pi, ∀ s : ℝ,
      ((2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2) ∈ traceSetB A_N) ↔ ((α, s) ∈ A_N) := by
    intro α hα s
    have h1 : Real.arccos ((2 * Real.cos α) / 2) = α := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.arccos_cos hα.1.le hα.2.le]
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
    have h2 : (2 - (2 - 4 * s * Real.sin α ^ 2)) / (4 - (2 * Real.cos α) ^ 2) = s := by
      have hd : 4 - (2 * Real.cos α) ^ 2 = 4 * Real.sin α ^ 2 := by rw [Real.sin_sq]; ring
      rw [hd]; have : Real.sin α ≠ 0 := hsin_pos.ne'; field_simp; ring
    simp only [traceSetB, mem_ofPred_eq, h1, h2]
  let Δ_B : Set (Fin 2 → SU2) := {U | (U ∈ N) ≠ (swapPair0 U ∈ traceSetB A_N)}
  have hΔ_B_meas : MeasurableSet Δ_B := measurableSet_ne_iff hN (measurable_swapPair0 hB_N)
  have hΔ_B_conj : ∀ (g : SU2) (U : Fin 2 → SU2), (fun j => g * U j * g⁻¹) ∈ Δ_B ↔ U ∈ Δ_B := by
    intro g U
    simp only [Δ_B, mem_ofPred_eq, swapPair0, trSU2_conj, trSU2_comm_conj, hconj g U]
  have hμ₂_Δ_B : μ₂ Δ_B = 0 := by
    rw [μ₂_conj_inv_eq_zero_iff Δ_B hΔ_B_meas hΔ_B_conj, ← hDiff_A_zero]
    refine setLIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun ϑ _ => ?_
    have hπΨ : swapPair0 (Ψ α s ϑ) = (2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2) := by
      simp only [swapPair0, trSU2_Ψ_zero, trSU2_comm_Ψ_mem ⟨hs.1.le, hs.2.le⟩]
    have hiff : (Ψ α s ϑ ∈ Δ_B) ↔ ((Ψ α s ϑ ∈ N) ≠ ((α, s) ∈ A_N)) := by
      simp only [Δ_B, mem_ofPred_eq, hπΨ, hBA_eq α hα s]
    by_cases hm : (Ψ α s ϑ ∈ N) ≠ ((α, s) ∈ A_N)
    · rw [indicator_of_mem (hiff.mpr hm), indicator_of_mem hm]
    · rw [indicator_of_notMem (mt hiff.mp hm), indicator_of_notMem hm]
  let sw : (Fin 2 → SU2) → (Fin 2 → SU2) := fun U => ![U 1, U 0]
  have hsub : swapDiffSet (traceSetB A_N) ⊆ Δ_B ∪ sw ⁻¹' Δ_B := by
    intro U hU
    by_contra hnot
    rw [mem_union, not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    simp only [Δ_B, mem_ofPred_eq, mem_preimage, not_ne_iff] at h1 h2
    have hπsw : swapPair0 (sw U) = swapPair1 U := by
      simp only [swapPair0, swapPair1, sw, Matrix.cons_val_zero, Matrix.cons_val_one, trSU2_comm_swap]
    rw [hswap U, hπsw] at h2
    exact hU (h1.symm.trans h2)
  have hsw0 : μ₂ (sw ⁻¹' Δ_B) = 0 :=
    (swap_measurePreserving_μ₂.measure_preimage hΔ_B_meas.nullMeasurableSet).trans hμ₂_Δ_B
  exact measure_mono_null hsub (measure_union_null hμ₂_Δ_B hsw0)

private lemma swap_step_G_zero_of_μ₂ {B_N : Set (ℝ × ℝ)} (hB_N : MeasurableSet B_N)
    (hμ₂_Δ_sw : μ₂ (swapDiffSet B_N) = 0) :
    ∫⁻ t in Ioo (-2 : ℝ) 2, ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)),
      swapGFun B_N (x, t) = 0 := by
  have hΔ_sw_meas : MeasurableSet (swapDiffSet B_N) :=
    measurableSet_ne_iff (measurable_swapPair0 hB_N) (measurable_swapPair1 hB_N)
  have hΔ_sw_conj : ∀ (g : SU2) (U : Fin 2 → SU2),
      (fun j => g * U j * g⁻¹) ∈ swapDiffSet B_N ↔ U ∈ swapDiffSet B_N := by
    intro g U
    simp only [swapDiffSet, mem_ofPred_eq, swapPair0, swapPair1, trSU2_conj, trSU2_comm_conj]
  have hG_sw : Measurable (swapGFun B_N) := measurable_swapGFun hB_N
  rw [← lintegral_alpha_s_eq_zero_iff hG_sw]
  have hswap0 := (μ₂_conj_inv_eq_zero_iff (swapDiffSet B_N) hΔ_sw_meas hΔ_sw_conj).mp hμ₂_Δ_sw
  have hm_map : Measurable (fun p : ℝ × ℝ => (2 * Real.cos p.1, 2 - 4 * p.2 * Real.sin p.1 ^ 2)) := by
    fun_prop
  have hm_as : Measurable (fun α : ℝ => ∫⁻ s in Ioo 0 1, swapGFun B_N (2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2)) :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ => swapGFun B_N (2 * Real.cos p.1, 2 - 4 * p.2 * Real.sin p.1 ^ 2))
      (hG_sw.comp hm_map)
  have hm_c : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      (swapDiffSet B_N).indicator (fun _ => (1 : ℝ≥0∞)) (Ψ q.1.1 q.1.2 q.2)) :=
    ((measurable_const.indicator hΔ_sw_meas).comp continuous_Ψ.measurable).comp hm_c
  have hm_sw_α : Measurable (fun α : ℝ => ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
      (swapDiffSet B_N).indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α s ϑ)) :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm1)
  rw [lintegral_eq_zero_iff hm_as]
  have hae_α := (lintegral_eq_zero_iff hm_sw_α).mp hswap0
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_α] with α hα hα0
  change ∫⁻ s in Ioo 0 1, swapGFun B_N (2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2) = 0
  have hm_s1 : Measurable (fun s : ℝ => swapGFun B_N (2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2)) :=
    hG_sw.comp (by fun_prop)
  have hm_s2 : Measurable (fun s : ℝ => ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
      (swapDiffSet B_N).indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α s ϑ)) :=
    Measurable.lintegral_prod_right'
      (f := fun q : ℝ × ℝ => (swapDiffSet B_N).indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α q.1 q.2))
      (hm1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  rw [lintegral_eq_zero_iff hm_s1]
  have hae_s := (lintegral_eq_zero_iff hm_s2).mp hα0
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_s] with s hs hs0
  change swapGFun B_N (2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2) = 0
  set x := 2 * Real.cos α
  set t := 2 - 4 * s * Real.sin α ^ 2
  have hR_eq : swapRadius (x, t) = 2 * Real.sqrt (1 - s) := by
    dsimp [swapRadius, x, t]
    have hd : 4 - (2 * Real.cos α) ^ 2 = 4 * Real.sin α ^ 2 := by rw [Real.sin_sq]; ring
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
    have hfrac : (2 - 4 * s * Real.sin α ^ 2 + 2 - (2 * Real.cos α) ^ 2) / (4 - (2 * Real.cos α) ^ 2) = 1 - s := by
      rw [hd]; have : Real.sin α ≠ 0 := hsin_pos.ne'; field_simp; rw [Real.cos_sq']; ring
    rw [hfrac]
  have hR_pos : 0 < 2 * Real.sqrt (1 - s) := by
    have : 0 < 1 - s := sub_pos.mpr hs.2; positivity
  let S_y : Set ℝ := {y | ((x, t) ∈ B_N) ≠ ((y, t) ∈ B_N)}
  have hg_y : Measurable (S_y.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_ne_iff (measurable_const (a := (x, t)) hB_N)
      ((measurable_id.prodMk measurable_const) hB_N))
  have hG_eq : swapGFun B_N (x, t) =
      ∫⁻ y in Ioo (-(2 * Real.sqrt (1 - s))) (2 * Real.sqrt (1 - s)), S_y.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    dsimp [swapGFun]
    refine Eq.trans (lintegral_congr fun y => ?_) (lintegral_indicator measurableSet_Ioo _)
    by_cases hy : y ∈ Ioo (-(2 * Real.sqrt (1 - s))) (2 * Real.sqrt (1 - s))
    · rw [indicator_of_mem hy]
      by_cases hne : ((x, t) ∈ B_N) ≠ ((y, t) ∈ B_N)
      · have hm : ((x, t), y) ∈ swapMSet B_N := ⟨by rwa [hR_eq], hne⟩
        have hyS : y ∈ S_y := hne
        rw [indicator_of_mem hm, indicator_of_mem hyS]
      · have hm : ((x, t), y) ∉ swapMSet B_N := fun h => hne h.2
        have hyS : y ∉ S_y := hne
        rw [indicator_of_notMem hm, indicator_of_notMem hyS]
    · have hm : ((x, t), y) ∉ swapMSet B_N := fun h => hy (by have h1 := h.1; rwa [hR_eq] at h1)
      rw [indicator_of_notMem hm, indicator_of_notMem hy]
  rw [hG_eq, lintegral_cos_eq_zero_iff hR_pos hg_y]
  have hsub : Ioo 0 Real.pi ⊆ Ioo (-Real.pi) Real.pi :=
    Ioo_subset_Ioo (neg_lt_zero.mpr Real.pi_pos).le le_rfl
  have h0' : ∫⁻ ϑ in Ioo 0 Real.pi, (swapDiffSet B_N).indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α s ϑ) = 0 :=
    le_antisymm ((lintegral_mono_set hsub).trans hs0.le) bot_le
  rw [← h0']
  refine setLIntegral_congr_fun measurableSet_Ioo fun ϑ _ => ?_
  have hπ1 : swapPair0 (Ψ α s ϑ) = (x, t) := by
    simp only [swapPair0, trSU2_Ψ_zero, trSU2_comm_Ψ_mem ⟨hs.1.le, hs.2.le⟩, x, t]
  have hπ2 : swapPair1 (Ψ α s ϑ) = (2 * Real.sqrt (1 - s) * Real.cos ϑ, t) := by
    simp only [swapPair1, trSU2_Ψ_one ⟨hs.1.le, hs.2.le⟩, trSU2_comm_Ψ_mem ⟨hs.1.le, hs.2.le⟩, t]
  by_cases hne : ((x, t) ∈ B_N) ≠ ((2 * Real.sqrt (1 - s) * Real.cos ϑ, t) ∈ B_N)
  · have hm : Ψ α s ϑ ∈ swapDiffSet B_N := by simp only [swapDiffSet, mem_ofPred_eq, hπ1, hπ2]; exact hne
    have hyS : 2 * Real.sqrt (1 - s) * Real.cos ϑ ∈ S_y := hne
    rw [indicator_of_mem hyS, indicator_of_mem hm]
  · have hm : Ψ α s ϑ ∉ swapDiffSet B_N := by simp only [swapDiffSet, mem_ofPred_eq, hπ1, hπ2]; exact hne
    have hyS : 2 * Real.sqrt (1 - s) * Real.cos ϑ ∉ S_y := hne
    rw [indicator_of_notMem hyS, indicator_of_notMem hm]

private lemma swap_step_G_zero {N : Set (Fin 2 → SU2)} (hN : MeasurableSet N)
    (hconj : ∀ (g : SU2) (U : Fin 2 → SU2), (fun j => g * U j * g⁻¹) ∈ N ↔ U ∈ N)
    (hswap : ∀ U : Fin 2 → SU2, ![U 1, U 0] ∈ N ↔ U ∈ N)
    {A_N : Set (ℝ × ℝ)} (hA_N : MeasurableSet A_N)
    (hDiff_A_zero : (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
      {p : ℝ × ℝ × ℝ | (Ψ p.1 p.2.1 p.2.2 ∈ N) ≠ ((p.1, p.2.1) ∈ A_N)}.indicator
        (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ)) = 0) :
    ∫⁻ t in Ioo (-2 : ℝ) 2, ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)),
      swapGFun (traceSetB A_N) (x, t) = 0 :=
  swap_step_G_zero_of_μ₂ (measurableSet_traceSetB hA_N)
    (μ₂_swapDiffSet_eq_zero hN hconj hswap hA_N hDiff_A_zero)

private lemma swap_step_diff_AI_zero {N : Set (Fin 2 → SU2)} (hN : MeasurableSet N)
    (hconj : ∀ (g : SU2) (U : Fin 2 → SU2), (fun j => g * U j * g⁻¹) ∈ N ↔ U ∈ N)
    (hswap : ∀ U : Fin 2 → SU2, ![U 1, U 0] ∈ N ↔ U ∈ N)
    {A_N : Set (ℝ × ℝ)} (hA_N : MeasurableSet A_N)
    (hDiff_A_zero : (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
      {p : ℝ × ℝ × ℝ | (Ψ p.1 p.2.1 p.2.2 ∈ N) ≠ ((p.1, p.2.1) ∈ A_N)}.indicator
        (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ)) = 0) :
    (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1,
      {p : ℝ × ℝ | (p ∈ A_N) ≠ (2 - 4 * p.2 * Real.sin p.1 ^ 2 ∈ commSetI A_N)}.indicator
        (fun _ => (1 : ℝ≥0∞)) (α, s)) = 0 := by
  let B_N := traceSetB A_N
  have hB_N : MeasurableSet B_N := measurableSet_traceSetB hA_N
  let I_N := commSetI A_N
  have hI_N : MeasurableSet I_N := measurableSet_commSetI hA_N
  have hM_sw : MeasurableSet (swapMSet B_N) := measurableSet_swapMSet hB_N
  have hG_sw : Measurable (swapGFun B_N) := measurable_swapGFun hB_N
  have hG_sw_zero := swap_step_G_zero hN hconj hswap hA_N hDiff_A_zero
  have hBA_eq : ∀ α ∈ Ioo 0 Real.pi, ∀ s : ℝ,
      ((2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2) ∈ B_N) ↔ ((α, s) ∈ A_N) := by
    intro α hα s
    have h1 : Real.arccos ((2 * Real.cos α) / 2) = α := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.arccos_cos hα.1.le hα.2.le]
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
    have h2 : (2 - (2 - 4 * s * Real.sin α ^ 2)) / (4 - (2 * Real.cos α) ^ 2) = s := by
      have hd : 4 - (2 * Real.cos α) ^ 2 = 4 * Real.sin α ^ 2 := by rw [Real.sin_sq]; ring
      rw [hd]; have : Real.sin α ≠ 0 := hsin_pos.ne'; field_simp; ring
    simp only [B_N, traceSetB, mem_ofPred_eq, h1, h2]
  let Diff_BI : Set (ℝ × ℝ) := {q | (q ∈ B_N) ≠ (q.2 ∈ I_N)}
  have hDiff_BI : MeasurableSet Diff_BI := measurableSet_ne_iff hB_N (measurable_snd hI_N)
  have hDiff_BI_zero :
      ∫⁻ t in Ioo (-2 : ℝ) 2, ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)),
        Diff_BI.indicator (fun _ => (1 : ℝ≥0∞)) (x, t) = 0 := by
    let SubX : Set (ℝ × ℝ) := {q | q.2 ∈ Ioo (-Real.sqrt (q.1 + 2)) (Real.sqrt (q.1 + 2))}
    have hSubX : MeasurableSet SubX :=
      (isOpen_lt (by fun_prop) continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd (by fun_prop)).measurableSet
    have hm_t1 : Measurable (fun t : ℝ => ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)),
        Diff_BI.indicator (fun _ => (1 : ℝ≥0∞)) (x, t)) := by
      have hm_ind : Measurable (fun q : ℝ × ℝ =>
          SubX.indicator (fun q => Diff_BI.indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1)) q) :=
        ((measurable_const.indicator hDiff_BI).comp (measurable_snd.prodMk measurable_fst)).indicator hSubX
      have heq : (fun t : ℝ => ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)),
          Diff_BI.indicator (fun _ => (1 : ℝ≥0∞)) (x, t)) =
          (fun t : ℝ => ∫⁻ x, SubX.indicator (fun q => Diff_BI.indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1)) (t, x)) := by
        ext t; rw [← lintegral_indicator measurableSet_Ioo]; congr 1
      rw [heq]; exact Measurable.lintegral_prod_right' hm_ind
    have hm_t2 : Measurable (fun t : ℝ => ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)),
        swapGFun B_N (x, t)) := by
      have hm_ind : Measurable (fun q : ℝ × ℝ => SubX.indicator (fun q => swapGFun B_N (q.2, q.1)) q) :=
        (hG_sw.comp (measurable_snd.prodMk measurable_fst)).indicator hSubX
      have heq : (fun t : ℝ => ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)), swapGFun B_N (x, t)) =
          (fun t : ℝ => ∫⁻ x, SubX.indicator (fun q => swapGFun B_N (q.2, q.1)) (t, x)) := by
        ext t; rw [← lintegral_indicator measurableSet_Ioo]; congr 1
      rw [heq]; exact Measurable.lintegral_prod_right' hm_ind
    rw [lintegral_eq_zero_iff hm_t1]
    have hae_t := (lintegral_eq_zero_iff hm_t2).mp hG_sw_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_t] with t ht ht0
    change ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)),
      Diff_BI.indicator (fun _ => (1 : ℝ≥0∞)) (x, t) = 0
    set L := Real.sqrt (t + 2)
    have ht2 : 0 < t + 2 := by linarith [ht.1]
    have hL_pos : 0 < L := Real.sqrt_pos.mpr ht2
    have hL_lt2 : L < 2 := by
      calc L < Real.sqrt 4 := Real.sqrt_lt_sqrt ht2.le (by linarith [ht.2])
        _ = 2 := by norm_num
    have hae_x := (lintegral_eq_zero_iff (hG_sw.comp (measurable_id.prodMk measurable_const))).mp ht0
    have hex : ∀ n : ℕ, ∃ x ∈ Ioo (-L) L, |x| < 1 / ((n : ℝ) + 2) ∧ swapGFun B_N (x, t) = 0 := by
      intro n
      set r := min L (1 / ((n : ℝ) + 2))
      have hr_pos : 0 < r := lt_min hL_pos (by positivity)
      have hsub : Ioo (-r) r ⊆ Ioo (-L) L :=
        Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
      have hpos : 0 < volume (Ioo (-r) r) := by rw [Real.volume_Ioo]; simp; positivity
      have : NeZero (volume.restrict (Ioo (-r) r)) :=
        ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hpos.ne'⟩
      obtain ⟨x, hx_mem, hx0⟩ :=
        ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae_restrict_of_subset hsub hae_x)).exists
      exact ⟨x, hsub hx_mem, (abs_lt.mpr hx_mem).trans_le (min_le_right _ _), hx0⟩
    choose x_seq hx_mem hx_lt hx_zero using hex
    have hR_pos_x : ∀ x ∈ Ioo (-L) L, 0 < swapRadius (x, t) := by
      intro x hx
      have hx_sq : x ^ 2 < t + 2 := by
        have habs : |x| < L := abs_lt.mpr hx
        have : |x| ^ 2 < L ^ 2 := sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hL_pos]; exact habs)
        rwa [sq_abs, Real.sq_sqrt ht2.le] at this
      have h4x : 0 < 4 - x ^ 2 := by nlinarith [ht.2]
      dsimp [swapRadius]
      exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (div_pos (by linarith) h4x))
    have hagree : ∀ x₁ ∈ Ioo (-L) L, ∀ x₂ ∈ Ioo (-L) L,
        swapGFun B_N (x₁, t) = 0 → swapGFun B_N (x₂, t) = 0 → ((x₁, t) ∈ B_N ↔ (x₂, t) ∈ B_N) := by
      intro x₁ hx1 x₂ hx2 hz1 hz2
      set r := min (swapRadius (x₁, t)) (swapRadius (x₂, t))
      have hr : 0 < r := lt_min (hR_pos_x x₁ hx1) (hR_pos_x x₂ hx2)
      have hpos : 0 < volume (Ioo (-r) r) := by rw [Real.volume_Ioo]; simp; positivity
      have : NeZero (volume.restrict (Ioo (-r) r)) :=
        ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hpos.ne'⟩
      have hae1 := (lintegral_eq_zero_iff
        ((measurable_const.indicator hM_sw).comp (measurable_const.prodMk measurable_id))).mp hz1
      have hae2 := (lintegral_eq_zero_iff
        ((measurable_const.indicator hM_sw).comp (measurable_const.prodMk measurable_id))).mp hz2
      obtain ⟨y, hy_r, hy1, hy2⟩ :=
        ((ae_restrict_mem (s := Ioo (-r) r) measurableSet_Ioo).and
          ((ae_restrict_of_ae hae1).and (ae_restrict_of_ae hae2))).exists
      have hy_in1 : y ∈ Ioo (-swapRadius (x₁, t)) (swapRadius (x₁, t)) :=
        Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hy_r
      have hy_in2 : y ∈ Ioo (-swapRadius (x₂, t)) (swapRadius (x₂, t)) :=
        Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hy_r
      have hm1 : ¬ (((x₁, t), y) ∈ swapMSet B_N) := fun h => by
        change (swapMSet B_N).indicator (fun _ => (1 : ℝ≥0∞)) ((x₁, t), y) = 0 at hy1
        rw [indicator_of_mem h] at hy1; exact one_ne_zero hy1
      have hm2 : ¬ (((x₂, t), y) ∈ swapMSet B_N) := fun h => by
        change (swapMSet B_N).indicator (fun _ => (1 : ℝ≥0∞)) ((x₂, t), y) = 0 at hy2
        rw [indicator_of_mem h] at hy2; exact one_ne_zero hy2
      have he1 : ((x₁, t) ∈ B_N) ↔ ((y, t) ∈ B_N) := by
        simp only [swapMSet, mem_ofPred_eq, hy_in1, true_and, not_ne_iff] at hm1; exact eq_iff_iff.mp hm1
      have he2 : ((x₂, t) ∈ B_N) ↔ ((y, t) ∈ B_N) := by
        simp only [swapMSet, mem_ofPred_eq, hy_in2, true_and, not_ne_iff] at hm2; exact eq_iff_iff.mp hm2
      exact he1.trans he2.symm
    have hcov : Ioo (-L) L ⊆ ⋃ n : ℕ, Ioo (-swapRadius (x_seq n, t)) (swapRadius (x_seq n, t)) := by
      intro y ⟨hy1, hy2⟩
      have hay : |y| < L := abs_lt.mpr ⟨hy1, hy2⟩
      have hy_sq : y ^ 2 < t + 2 := by
        have : |y| ^ 2 < L ^ 2 := sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hL_pos]; exact hay)
        rwa [sq_abs, Real.sq_sqrt ht2.le] at this
      have hgap : 0 < (t + 2 - y ^ 2) := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Real.sqrt_pos.mpr hgap)
      refine mem_iUnion.mpr ⟨n, ?_⟩
      have hxn_lt : |x_seq n| < Real.sqrt (t + 2 - y ^ 2) := by
        calc |x_seq n| < 1 / ((n : ℝ) + 2) := hx_lt n
          _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
          _ < Real.sqrt (t + 2 - y ^ 2) := hn
      have hxn_sq : (x_seq n) ^ 2 < t + 2 - y ^ 2 := by
        have hsq : |x_seq n| ^ 2 < (Real.sqrt (t + 2 - y ^ 2)) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos (Real.sqrt_pos.mpr hgap)]; exact hxn_lt)
        rwa [sq_abs, Real.sq_sqrt hgap.le] at hsq
      have hxn_mem := hx_mem n
      have h4xn : 0 < 4 - (x_seq n) ^ 2 := by
        obtain ⟨h1, h2⟩ := abs_lt.mp ((abs_lt.mpr hxn_mem).trans hL_lt2)
        nlinarith
      have hR_gt : |y| < swapRadius (x_seq n, t) := by
        dsimp [swapRadius]
        have hlt_div : (|y| / 2) ^ 2 < (t + 2 - (x_seq n) ^ 2) / (4 - (x_seq n) ^ 2) := by
          rw [lt_div_iff₀ h4xn, div_pow, sq_abs]
          nlinarith [sq_nonneg (x_seq n * y), hxn_sq, ht.2]
        have := Real.lt_sqrt_of_sq_lt hlt_div
        linarith
      exact abs_lt.mp hR_gt
    have hm_d : Measurable (fun x : ℝ => Diff_BI.indicator (fun _ => (1 : ℝ≥0∞)) (x, t)) :=
      (measurable_const.indicator hDiff_BI).comp (measurable_id.prodMk measurable_const)
    by_cases hx0_in : (x_seq 0, t) ∈ B_N
    · have ht_in : t ∈ I_N := by
        simp only [I_N, commSetI, mem_ofPred_eq]
        have hR0 : 0 < swapRadius (x_seq 0, t) := hR_pos_x (x_seq 0) (hx_mem 0)
        set r := min L (swapRadius (x_seq 0, t))
        have hr : 0 < r := lt_min hL_pos hR0
        have hae0 := (lintegral_eq_zero_iff
          ((measurable_const.indicator hM_sw).comp (measurable_const.prodMk measurable_id))).mp (hx_zero 0)
        have h1 : ∫⁻ y in Ioo (-r) r, B_N.indicator (fun _ => (1 : ℝ≥0∞)) (y, t) = volume (Ioo (-r) r) := by
          rw [← setLIntegral_one]
          refine setLIntegral_congr_fun_ae measurableSet_Ioo (hae0.mono fun y hy0 hyr => ?_)
          have hy_R : y ∈ Ioo (-swapRadius (x_seq 0, t)) (swapRadius (x_seq 0, t)) :=
            Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hyr
          have hm : ¬ (((x_seq 0, t), y) ∈ swapMSet B_N) := fun h => by
            change (swapMSet B_N).indicator (fun _ => (1 : ℝ≥0∞)) ((x_seq 0, t), y) = 0 at hy0
            rw [indicator_of_mem h] at hy0; exact one_ne_zero hy0
          have hyB : (y, t) ∈ B_N := by
            by_contra hnot
            exact hm ⟨hy_R, by simp [hx0_in, hnot]⟩
          exact indicator_of_mem hyB _
        have hpos : 0 < volume (Ioo (-r) r) := by rw [Real.volume_Ioo]; simp; positivity
        exact hpos.trans_le (h1.symm.trans_le (lintegral_mono_set
          (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))))
      rw [lintegral_eq_zero_iff hm_d]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_x] with x hx hx_z
      have hxin : (x, t) ∈ B_N := (hagree (x_seq 0) (hx_mem 0) x hx (hx_zero 0) hx_z).mp hx0_in
      change Diff_BI.indicator (fun _ => (1 : ℝ≥0∞)) (x, t) = 0
      simp [Diff_BI, hxin, ht_in]
    · have ht_notin : t ∉ I_N := by
        simp only [I_N, commSetI, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero]
        have hn_zero : ∀ n : ℕ, ∫⁻ y in Ioo (-swapRadius (x_seq n, t)) (swapRadius (x_seq n, t)),
            B_N.indicator (fun _ => (1 : ℝ≥0∞)) (y, t) = 0 := by
          intro n
          have hxn_notin : (x_seq n, t) ∉ B_N :=
            mt (hagree (x_seq 0) (hx_mem 0) (x_seq n) (hx_mem n) (hx_zero 0) (hx_zero n)).mpr hx0_in
          rw [← hx_zero n]
          dsimp [swapGFun]
          refine Eq.trans (lintegral_indicator measurableSet_Ioo _).symm (lintegral_congr fun y => ?_)
          by_cases hy : y ∈ Ioo (-swapRadius (x_seq n, t)) (swapRadius (x_seq n, t))
          · rw [indicator_of_mem hy]
            by_cases hyB : (y, t) ∈ B_N
            · have hm : ((x_seq n, t), y) ∈ swapMSet B_N := ⟨hy, by simp [hxn_notin, hyB]⟩
              rw [indicator_of_mem hyB, indicator_of_mem hm]
            · have hm : ((x_seq n, t), y) ∉ swapMSet B_N := fun h => h.2 (by simp [hxn_notin, hyB])
              rw [indicator_of_notMem hyB, indicator_of_notMem hm]
          · have hm : ((x_seq n, t), y) ∉ swapMSet B_N := fun h => hy h.1
            rw [indicator_of_notMem hy, indicator_of_notMem hm]
        refine le_antisymm ?_ bot_le
        calc ∫⁻ y in Ioo (-L) L, B_N.indicator (fun _ => (1 : ℝ≥0∞)) (y, t)
          _ ≤ ∫⁻ y in ⋃ n : ℕ, Ioo (-swapRadius (x_seq n, t)) (swapRadius (x_seq n, t)),
              B_N.indicator (fun _ => (1 : ℝ≥0∞)) (y, t) := lintegral_mono_set hcov
          _ ≤ ∑' n : ℕ, ∫⁻ y in Ioo (-swapRadius (x_seq n, t)) (swapRadius (x_seq n, t)),
              B_N.indicator (fun _ => (1 : ℝ≥0∞)) (y, t) := lintegral_iUnion_le _ _
          _ = 0 := by simp [hn_zero]
      rw [lintegral_eq_zero_iff hm_d]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_x] with x hx hx_z
      have hxnotin : (x, t) ∉ B_N :=
        mt (hagree (x_seq 0) (hx_mem 0) x hx (hx_zero 0) hx_z).mpr hx0_in
      change Diff_BI.indicator (fun _ => (1 : ℝ≥0∞)) (x, t) = 0
      simp [Diff_BI, hxnotin, ht_notin]

  have h1 := (lintegral_alpha_s_eq_zero_iff (measurable_const.indicator hDiff_BI)).mpr hDiff_BI_zero
  rw [← h1]
  refine setLIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
  have hiff : (((α, s) ∈ A_N) ≠ (2 - 4 * s * Real.sin α ^ 2 ∈ I_N)) ↔
      ((2 * Real.cos α, 2 - 4 * s * Real.sin α ^ 2) ∈ Diff_BI) := by
    simp only [Diff_BI, mem_ofPred_eq, hBA_eq α hα s]
  by_cases h : ((α, s) ∈ A_N) ≠ (2 - 4 * s * Real.sin α ^ 2 ∈ I_N)
  · rw [indicator_of_mem h, indicator_of_mem (hiff.mp h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mpr h)]

-- Sub-lemma C: Squaring sweep on J_N ⊆ ℝ on Ioo 0 4
private lemma sq_sweep_zero_or_full {A_N : Set (ℝ × ℝ)} {I_N : Set ℝ}
    (hA_N : MeasurableSet A_N) (hI_N : MeasurableSet I_N)
    (hA_sq : ∀ α s : ℝ, (α, s) ∈ A_N → (2 * α, s) ∈ A_N)
    (hDiff_AI_zero : (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1,
      {p : ℝ × ℝ | (p ∈ A_N) ≠ (2 - 4 * p.2 * Real.sin p.1 ^ 2 ∈ I_N)}.indicator
        (fun _ => (1 : ℝ≥0∞)) (α, s)) = 0) :
    (∫⁻ u in Ioo (0 : ℝ) 4, {u : ℝ | 2 - u ∈ I_N}.indicator (fun _ => (1 : ℝ≥0∞)) u) = 0 ∨
      (∫⁻ u in Ioo (0 : ℝ) 4, {u : ℝ | 2 - u ∈ I_N}ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) u) = 0 := by
  let J_N : Set ℝ := {u | 2 - u ∈ I_N}
  have hJ_N : MeasurableSet J_N := hI_N.preimage (by fun_prop)
  let Diff_AI : Set (ℝ × ℝ) := {p | (p ∈ A_N) ≠ (2 - 4 * p.2 * Real.sin p.1 ^ 2 ∈ I_N)}
  have hDiff_AI : MeasurableSet Diff_AI :=
    measurableSet_ne_iff hA_N (hI_N.preimage (by fun_prop))
  let Bad_sq : Set (ℝ × ℝ) := {q | q.1 ∈ J_N ∧ (4 - q.2) * q.1 ∉ J_N}
  have hBad_sq : MeasurableSet Bad_sq :=
    (hJ_N.preimage measurable_fst).inter ((hJ_N.preimage (by fun_prop)).compl)
  have hBad_sq_zero :
      ∫⁻ u in Ioo (0 : ℝ) 4, ∫⁻ p in Ioo u 4, Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p) = 0 := by
    have hdouble_zero :
        ∫⁻ α in Ioo 0 (Real.pi / 2), ∫⁻ s in Ioo 0 1,
          Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (2 * α, s) = 0 := by
      let f_s : ℝ → ℝ≥0∞ := fun α => ∫⁻ s in Ioo 0 1, Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s)
      have hf_s : Measurable f_s := Measurable.lintegral_prod_right' (measurable_const.indicator hDiff_AI)
      have hrew : ∀ α : ℝ, (∫⁻ s in Ioo 0 1, Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (2 * α, s)) =
          f_s (2 * α + 0) := fun α => by simp [f_s]
      simp_rw [hrew]
      rw [← lintegral_affine_pos_eq_zero_iff (by norm_num : (0 : ℝ) < 2) hf_s,
        show (2 : ℝ) * 0 + 0 = 0 by ring, show (2 : ℝ) * (Real.pi / 2) + 0 = Real.pi by ring]
      exact hDiff_AI_zero
    have hhalf_zero :
        ∫⁻ α in Ioo 0 (Real.pi / 2), ∫⁻ s in Ioo 0 1,
          Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) = 0 := by
      refine le_antisymm ((lintegral_mono_set ?_).trans hDiff_AI_zero.le) bot_le
      exact Ioo_subset_Ioo_right (by linarith [Real.pi_pos])
    have has_bad_zero :
        ∫⁻ α in Ioo 0 (Real.pi / 2), ∫⁻ s in Ioo 0 1,
          Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (4 * Real.sin α ^ 2 * s, 4 * Real.sin α ^ 2) = 0 := by
      refine le_antisymm ?_ bot_le
      have hle : ∀ α s : ℝ,
          Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (4 * Real.sin α ^ 2 * s, 4 * Real.sin α ^ 2) ≤
            Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) +
              Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (2 * α, s) := by
        intro α s
        by_cases hb : (4 * Real.sin α ^ 2 * s, 4 * Real.sin α ^ 2) ∈ Bad_sq
        · have hb1 : 2 - 4 * Real.sin α ^ 2 * s ∈ I_N := hb.1
          have hb2 : 2 - (4 - 4 * Real.sin α ^ 2) * (4 * Real.sin α ^ 2 * s) ∉ I_N := hb.2
          have h2α : (4 - 4 * Real.sin α ^ 2) * (4 * Real.sin α ^ 2 * s) =
              4 * s * Real.sin (2 * α) ^ 2 := by
            rw [Real.sin_two_mul]
            calc (4 - 4 * Real.sin α ^ 2) * (4 * Real.sin α ^ 2 * s)
              _ = 4 * s * (4 * Real.sin α ^ 2 * (1 - Real.sin α ^ 2)) := by ring
              _ = 4 * s * (2 * Real.sin α * Real.cos α) ^ 2 := by rw [← Real.cos_sq']; ring
          rw [h2α] at hb2
          by_cases hd1 : (α, s) ∈ Diff_AI
          · rw [indicator_of_mem hb, indicator_of_mem hd1]; exact le_self_add
          · have hA1 : (α, s) ∈ A_N := by
              simp only [Diff_AI, mem_ofPred_eq, not_ne_iff] at hd1
              rw [show 2 - 4 * s * Real.sin α ^ 2 = 2 - 4 * Real.sin α ^ 2 * s by ring] at hd1
              exact hd1.mpr hb1
            have hA2 : (2 * α, s) ∈ A_N := hA_sq α s hA1
            have hd2 : (2 * α, s) ∈ Diff_AI := by
              simp only [Diff_AI, mem_ofPred_eq]; intro heq; exact hb2 (heq.mp hA2)
            rw [indicator_of_mem hb, indicator_of_mem hd2]; exact le_add_self
        · rw [indicator_of_notMem hb]; exact bot_le
      calc ∫⁻ α in Ioo 0 (Real.pi / 2), ∫⁻ s in Ioo 0 1,
            Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (4 * Real.sin α ^ 2 * s, 4 * Real.sin α ^ 2)
        _ ≤ ∫⁻ α in Ioo 0 (Real.pi / 2), ∫⁻ s in Ioo 0 1,
            (Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) +
              Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (2 * α, s)) :=
            lintegral_mono fun α => lintegral_mono fun s => hle α s
        _ = ∫⁻ α in Ioo 0 (Real.pi / 2),
            ((∫⁻ s in Ioo 0 1, Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s)) +
             (∫⁻ s in Ioo 0 1, Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (2 * α, s))) := by
            refine lintegral_congr fun α => lintegral_add_left ?_ _
            exact (measurable_const.indicator hDiff_AI).comp (measurable_const.prodMk measurable_id)
        _ = (∫⁻ α in Ioo 0 (Real.pi / 2), ∫⁻ s in Ioo 0 1, Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s)) +
            (∫⁻ α in Ioo 0 (Real.pi / 2), ∫⁻ s in Ioo 0 1, Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (2 * α, s)) := by
            refine lintegral_add_left ?_ _
            exact Measurable.lintegral_prod_right' (measurable_const.indicator hDiff_AI)
        _ = 0 := by rw [hhalf_zero, hdouble_zero, add_zero]
    let Tri : Set (ℝ × ℝ) := {q | q.2 < q.1}
    have hTri : MeasurableSet Tri := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let F_pu : ℝ × ℝ → ℝ≥0∞ := Tri.indicator (fun q => Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1))
    have hF_pu : Measurable F_pu :=
      ((measurable_const.indicator hBad_sq).comp (measurable_snd.prodMk measurable_fst)).indicator hTri
    let ψp : ℝ → ℝ≥0∞ := fun p => ∫⁻ u in Ioo (0 : ℝ) 4, F_pu (p, u)
    have hψp : Measurable ψp := Measurable.lintegral_prod_right' hF_pu
    have hψp_zero : ∫⁻ p in Ioo (0 : ℝ) 4, ψp p = 0 := by
      rw [lintegral_four_sin_sq_eq_zero_iff hψp,
        lintegral_eq_zero_iff (f := fun α => ψp (4 * Real.sin α ^ 2)) (hψp.comp (by fun_prop))]
      have hm_map : Measurable (fun q : ℝ × ℝ => (4 * Real.sin q.1 ^ 2 * q.2, 4 * Real.sin q.1 ^ 2)) := by
        fun_prop
      have hm_as : Measurable (fun α : ℝ => ∫⁻ s in Ioo 0 1,
          Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (4 * Real.sin α ^ 2 * s, 4 * Real.sin α ^ 2)) :=
        Measurable.lintegral_prod_right'
          (f := fun q : ℝ × ℝ => Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (4 * Real.sin q.1 ^ 2 * q.2, 4 * Real.sin q.1 ^ 2))
          ((measurable_const.indicator hBad_sq).comp hm_map)
      have hae_α := (lintegral_eq_zero_iff hm_as).mp has_bad_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_α] with α hα hα0
      change ψp (4 * Real.sin α ^ 2) = 0
      set p := 4 * Real.sin α ^ 2
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hα_pos : 0 < α := hα.1
      have hα_lt : α < Real.pi / 2 := hα.2
      have hp0 : 0 < p := by
        have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
        dsimp [p]; positivity
      have hp4 : p < 4 := by
        have hs1 : Real.sin α < 1 := by
          rw [← Real.sin_pi_div_two]
          exact Real.strictMonoOn_sin ⟨by linarith, hα_lt.le⟩ ⟨by linarith, le_rfl⟩ hα_lt
        have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
        dsimp [p]; nlinarith
      have h1 : ψp p = ∫⁻ u in Ioo 0 p, Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p) := by
        dsimp [ψp]
        let Sp : Set ℝ := {u | (p, u) ∈ Tri}
        have hSp : MeasurableSet Sp := hTri.preimage (by fun_prop)
        have hind_p : ∀ u : ℝ, F_pu (p, u) =
            Sp.indicator (fun u => Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p)) u := fun u => by
          by_cases h : (p, u) ∈ Tri <;> simp [F_pu, Sp, h]
        simp_rw [hind_p]
        rw [setLIntegral_indicator hSp]
        have hset : Ioo (0 : ℝ) 4 ∩ Sp = Ioo 0 p := by
          ext u; simp only [mem_inter_iff, mem_Ioo, Sp, Tri, mem_ofPred_eq]
          exact ⟨fun ⟨⟨h0, _⟩, hup⟩ => ⟨h0, hup⟩, fun ⟨h0, hup⟩ => ⟨⟨h0, hup.trans hp4⟩, hup⟩⟩
        rw [inter_comm, hset]
      have haff := lintegral_affine_pos_eq_zero_iff hp0 (u := 0) (v := 1) (b := 0)
        (g := fun u => Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p))
        ((measurable_const.indicator hBad_sq).comp (measurable_id.prodMk measurable_const))
      have h0p : Ioo 0 p = Ioo (p * 0 + 0) (p * 1 + 0) := by ring_nf
      rw [h1, h0p, haff]
      simp only [add_zero, Pi.zero_apply] at hα0 ⊢
      exact hα0
    dsimp [ψp] at hψp_zero
    rw [lintegral_lintegral_swap (f := fun p u => F_pu (p, u)) hF_pu.aemeasurable] at hψp_zero
    rw [← hψp_zero]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    let Su : Set ℝ := {p | (p, u) ∈ Tri}
    have hSu : MeasurableSet Su := hTri.preimage (by fun_prop)
    have hind_u : ∀ p : ℝ, F_pu (p, u) =
        Su.indicator (fun p => Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p)) p := fun p => by
      by_cases h : (p, u) ∈ Tri <;> simp [F_pu, Su, h]
    simp_rw [hind_u]
    rw [setLIntegral_indicator hSu]
    have hset : Ioo (0 : ℝ) 4 ∩ Su = Ioo u 4 := by
      ext p; simp only [mem_inter_iff, mem_Ioo, Su, Tri, mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, h4⟩, hup⟩ => ⟨hup, h4⟩, fun ⟨hup, h4⟩ => ⟨⟨hu.1.trans hup, h4⟩, hup⟩⟩
    rw [inter_comm, hset]

  by_cases hJ0 : (∫⁻ u in Ioo (0 : ℝ) 4, J_N.indicator (fun _ => (1 : ℝ≥0∞)) u) = 0
  · exact Or.inl hJ0
  · right
    have hm_u : Measurable (fun u : ℝ => ∫⁻ p in Ioo u 4, Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p)) := by
      let SubP : Set (ℝ × ℝ) := {q | q.2 ∈ Ioo q.1 4}
      have hSubP : MeasurableSet SubP :=
        (isOpen_lt continuous_fst continuous_snd).measurableSet.inter
          (isOpen_lt continuous_snd continuous_const).measurableSet
      have hm_ind : Measurable (fun q : ℝ × ℝ => SubP.indicator (Bad_sq.indicator (fun _ => (1 : ℝ≥0∞))) q) :=
        (measurable_const.indicator hBad_sq).indicator hSubP
      have heq : (fun u : ℝ => ∫⁻ p in Ioo u 4, Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p)) =
          (fun u : ℝ => ∫⁻ p, SubP.indicator (Bad_sq.indicator (fun _ => (1 : ℝ≥0∞))) (u, p)) := by
        ext u; rw [← lintegral_indicator measurableSet_Ioo]; congr 1
      rw [heq]; exact Measurable.lintegral_prod_right' hm_ind
    have hae_u := (lintegral_eq_zero_iff hm_u).mp hBad_sq_zero
    have hstep_u : ∀ u ∈ Ioo (0 : ℝ) 4, u ∈ J_N →
        (∫⁻ p in Ioo u 4, Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p) = 0) →
        ∫⁻ v in Ioo 0 (u * (4 - u)), J_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v = 0 := by
      intro u hu huJ hu0
      have haff := lintegral_affine_neg_eq_zero_iff (neg_lt_zero.mpr hu.1) (u := u) (v := 4)
        (b := 4 * u) (g := J_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hJ_N.compl)
      rw [show -u * 4 + 4 * u = (0 : ℝ) by ring, show -u * u + 4 * u = u * (4 - u) by ring] at haff
      rw [haff, ← hu0]
      refine setLIntegral_congr_fun measurableSet_Ioo fun p _ => ?_
      have hrew : -u * p + 4 * u = (4 - p) * u := by ring
      rw [hrew]
      by_cases h : (4 - p) * u ∈ J_N <;> simp [Bad_sq, huJ, h]
    let Kset : Set ℝ := {b ∈ Icc (0 : ℝ) 4 | ∫⁻ v in Ioo 0 b, J_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v = 0}
    have h0K : (0 : ℝ) ∈ Kset := by simp [Kset]
    have hKbdd : BddAbove Kset := ⟨4, fun b hb => hb.1.2⟩
    set B : ℝ := sSup Kset
    have hB_le4 : B ≤ 4 := csSup_le ⟨0, h0K⟩ (fun b hb => hb.1.2)
    have hB_pos : 0 < B := by
      have hpos_J : 0 < volume (Ioo (0 : ℝ) 4 ∩ J_N) := by
        rw [pos_iff_ne_zero]; intro hz; apply hJ0
        rw [setLIntegral_indicator hJ_N, setLIntegral_one, inter_comm, hz]
      have hae_int : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 4 ∩ J_N),
          ∫⁻ p in Ioo u 4, Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p) = 0 :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_u
      have : NeZero (volume.restrict (Ioo (0 : ℝ) 4 ∩ J_N)) :=
        ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hpos_J.ne'⟩
      obtain ⟨u₀, ⟨hu₀_I, hu₀_J⟩, hu₀_0⟩ :=
        ((ae_restrict_mem (measurableSet_Ioo.inter hJ_N)).and hae_int).exists
      set b₀ := u₀ * (4 - u₀)
      have hb₀_pos : 0 < b₀ := mul_pos hu₀_I.1 (sub_pos.mpr hu₀_I.2)
      have hb₀_le4 : b₀ ≤ 4 := by dsimp [b₀]; nlinarith [sq_nonneg (u₀ - 2)]
      have hb₀_K : b₀ ∈ Kset := ⟨⟨hb₀_pos.le, hb₀_le4⟩, hstep_u u₀ hu₀_I hu₀_J hu₀_0⟩
      exact hb₀_pos.trans_le (le_csSup hKbdd hb₀_K)
    have hB_in_K : B ∈ Kset := by
      refine ⟨⟨hB_pos.le, hB_le4⟩, ?_⟩
      have hex_b : ∀ n : ℕ, ∃ b ∈ Kset, B - 1 / ((n : ℝ) + 1) < b :=
        fun n => exists_lt_of_lt_csSup ⟨0, h0K⟩ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose b_seq hb_K hb_gt using hex_b
      have hcov : Ioo 0 B ⊆ ⋃ n : ℕ, Ioo 0 (b_seq n) := by
        intro v ⟨hv0, hvB⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hvB)
        exact mem_iUnion.mpr ⟨n, hv0, by linarith [hb_gt n]⟩
      refine le_antisymm ?_ bot_le
      calc ∫⁻ v in Ioo 0 B, J_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v
        _ ≤ ∫⁻ v in ⋃ n : ℕ, Ioo 0 (b_seq n), J_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v := lintegral_mono_set hcov
        _ ≤ ∑' n : ℕ, ∫⁻ v in Ioo 0 (b_seq n), J_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v := lintegral_iUnion_le _ _
        _ = 0 := by simp [fun n => (hb_K n).2]
    have hB_eq4 : B = 4 := by
      by_contra hne
      have hB_lt4 : B < 4 := lt_of_le_of_ne hB_le4 hne
      have hex_sub : ∀ l r : ℝ, 0 ≤ l → l < r → r ≤ B →
          ∃ u ∈ Ioo l r, u ∈ J_N ∧ ∫⁻ p in Ioo u 4, Bad_sq.indicator (fun _ => (1 : ℝ≥0∞)) (u, p) = 0 := by
        intro l r hl0 hlr hrB
        have hsub_B : Ioo l r ⊆ Ioo 0 B := Ioo_subset_Ioo hl0 hrB
        have hsub_4 : Ioo l r ⊆ Ioo 0 4 := hsub_B.trans (Ioo_subset_Ioo_right hB_le4)
        have hnull_c : ∫⁻ v in Ioo l r, J_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) v = 0 :=
          le_antisymm ((lintegral_mono_set hsub_B).trans hB_in_K.2.le) bot_le
        have hae_J : ∀ᵐ u ∂volume.restrict (Ioo l r), u ∈ J_N := by
          have hz := (lintegral_eq_zero_iff (measurable_const.indicator hJ_N.compl)).mp hnull_c
          filter_upwards [hz] with u hu
          by_contra hnot
          change J_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) u = 0 at hu
          rw [indicator_of_mem hnot] at hu; exact one_ne_zero hu
        have hpos : 0 < volume (Ioo l r) := by rw [Real.volume_Ioo]; simp [hlr]
        have : NeZero (volume.restrict (Ioo l r)) :=
          ⟨by rw [Ne, Measure.restrict_eq_zero]; exact hpos.ne'⟩
        obtain ⟨u, hu_lr, hu_J, hu_0⟩ :=
          ((ae_restrict_mem measurableSet_Ioo).and (hae_J.and (ae_restrict_of_ae_restrict_of_subset hsub_4 hae_u))).exists
        exact ⟨u, hu_lr, hu_J, hu_0⟩
      by_cases hB2 : B ≤ 2
      · obtain ⟨u₁, hu₁_lr, hu₁_J, hu₁_0⟩ :=
          hex_sub (2 * B / 3) B (by positivity) (by linarith) le_rfl
        have hu₁_I : u₁ ∈ Ioo (0 : ℝ) 4 := ⟨by linarith [hu₁_lr.1], by linarith [hu₁_lr.2]⟩
        set b₁ := u₁ * (4 - u₁)
        have hb₁_gt : B < b₁ := by
          have : 2 < 4 - u₁ := by linarith [hu₁_lr.2]
          dsimp [b₁]; nlinarith [hu₁_lr.1]
        have hb₁_le4 : b₁ ≤ 4 := by dsimp [b₁]; nlinarith [sq_nonneg (u₁ - 2)]
        have hb₁_K : b₁ ∈ Kset := ⟨⟨by linarith, hb₁_le4⟩, hstep_u u₁ hu₁_I hu₁_J hu₁_0⟩
        linarith [le_csSup hKbdd hb₁_K]
      · have hB2' : 2 < B := lt_of_not_ge hB2
        have h4B : 0 < 4 - B := by linarith
        set ε := min 1 (Real.sqrt (4 - B) / 2)
        have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (Real.sqrt_pos.mpr h4B) zero_lt_two)
        set l := 2 - ε
        set r := min B (2 + ε)
        have hl0 : 0 ≤ l := by dsimp [l]; linarith [min_le_left 1 (Real.sqrt (4 - B) / 2)]
        have hlr : l < r := lt_min (by dsimp [l]; linarith) (by dsimp [l]; linarith)
        obtain ⟨u₁, hu₁_lr, hu₁_J, hu₁_0⟩ := hex_sub l r hl0 hlr (min_le_left _ _)
        have hu₁_I : u₁ ∈ Ioo (0 : ℝ) 4 := ⟨by linarith [hu₁_lr.1], by linarith [hu₁_lr.2, min_le_left B (2 + ε)]⟩
        set b₁ := u₁ * (4 - u₁)
        have hb₁_gt : B < b₁ := by
          have hu_lo : 2 - ε < u₁ := hu₁_lr.1
          have hu_hi : u₁ < 2 + ε := hu₁_lr.2.trans_le (min_le_right _ _)
          have hsq_lt : (u₁ - 2) ^ 2 < ε ^ 2 := by nlinarith
          have hε_sq : ε ^ 2 ≤ (4 - B) / 4 := by
            have hle : ε ≤ Real.sqrt (4 - B) / 2 := min_le_right _ _
            have hsq : ε ^ 2 ≤ (Real.sqrt (4 - B) / 2) ^ 2 := by nlinarith
            rw [div_pow, Real.sq_sqrt h4B.le] at hsq
            linarith
          have hb1_eq : b₁ = 4 - (u₁ - 2) ^ 2 := by dsimp [b₁]; ring
          linarith
        have hb₁_le4 : b₁ ≤ 4 := by dsimp [b₁]; nlinarith [sq_nonneg (u₁ - 2)]
        have hb₁_K : b₁ ∈ Kset := ⟨⟨by linarith, hb₁_le4⟩, hstep_u u₁ hu₁_I hu₁_J hu₁_0⟩
        linarith [le_csSup hKbdd hb₁_K]
    rw [← hB_eq4]; exact hB_in_K.2

-- Sub-lemma D: Assemble μ₂ N = 0 ∨ μ₂ Nᶜ = 0!
private lemma zero_or_full_of_symmetries (N : Set (Fin 2 → SU2)) (hN : MeasurableSet N)
    (hconj : ∀ (g : SU2) (U : Fin 2 → SU2), (fun j => g * U j * g⁻¹) ∈ N ↔ U ∈ N)
    (hswap : ∀ U : Fin 2 → SU2, ![U 1, U 0] ∈ N ↔ U ∈ N)
    (hrot : ∀ α s ϑ : ℝ, Ψ α s (ϑ + α) ∈ N ↔ Ψ α s ϑ ∈ N)
    (hsq : ∀ α s ϑ : ℝ, Ψ α s ϑ ∈ N → Ψ (2 * α) s ϑ ∈ N) :
    μ₂ N = 0 ∨ μ₂ Nᶜ = 0 := by
  let A_N := circleSetA N
  have hA_N : MeasurableSet A_N := measurableSet_circleSetA hN
  have hA_sq : ∀ α s : ℝ, (α, s) ∈ A_N → (2 * α, s) ∈ A_N := fun α s => circleSetA_sq hsq
  have hDiff_A_zero := circleSetA_diff_zero hN hrot
  let I_N := commSetI A_N
  have hI_N : MeasurableSet I_N := measurableSet_commSetI hA_N
  have hDiff_AI_zero := swap_step_diff_AI_zero hN hconj hswap hA_N hDiff_A_zero
  let Diff_AI : Set (ℝ × ℝ) := {p | (p ∈ A_N) ≠ (2 - 4 * p.2 * Real.sin p.1 ^ 2 ∈ I_N)}
  have hDiff_AI : MeasurableSet Diff_AI := measurableSet_ne_iff hA_N (hI_N.preimage (by fun_prop))
  let Diff_A : Set (ℝ × ℝ × ℝ) := {p | (Ψ p.1 p.2.1 p.2.2 ∈ N) ≠ ((p.1, p.2.1) ∈ A_N)}
  have hDiff_A_meas : MeasurableSet Diff_A :=
    measurableSet_ne_iff (continuous_Ψ.measurable hN) ((measurable_fst.prodMk measurable_snd.fst) hA_N)
  let J_N : Set ℝ := {u | 2 - u ∈ I_N}
  have hJ_N : MeasurableSet J_N := hI_N.preimage (by fun_prop)
  rcases sq_sweep_zero_or_full hA_N hI_N hA_sq hDiff_AI_zero with hJ0 | hJc0
  · left
    have hI0 : ∫⁻ t in Ioo (-2 : ℝ) 2, I_N.indicator (fun _ => (1 : ℝ≥0∞)) t = 0 := by
      have haff := lintegral_affine_neg_eq_zero_iff (by norm_num : (-1 : ℝ) < 0)
        (u := -2) (v := 2) (b := 2) (g := J_N.indicator (fun _ => (1 : ℝ≥0∞)))
        (measurable_const.indicator hJ_N)
      rw [show (-1 : ℝ) * 2 + 2 = 0 by ring, show (-1 : ℝ) * (-2) + 2 = 4 by ring] at haff
      have h0' := haff.mp hJ0
      rw [← h0']
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      have : -1 * t + 2 = 2 - t := by ring
      rw [this]
      by_cases ht : t ∈ I_N <;> simp [J_N, ht, sub_sub_cancel]
    have hAI_in0 : ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1,
        I_N.indicator (fun _ => (1 : ℝ≥0∞)) (2 - 4 * s * Real.sin α ^ 2) = 0 := by
      let G : ℝ × ℝ → ℝ≥0∞ := fun q => I_N.indicator (fun _ => (1 : ℝ≥0∞)) q.2
      have h1 : ∫⁻ t in Ioo (-2 : ℝ) 2, ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)), G (x, t) = 0 := by
        have hm_I := (lintegral_eq_zero_iff (measurable_const.indicator hI_N)).mp hI0
        refine (lintegral_congr_ae (hm_I.mono fun t ht => ?_)).trans lintegral_zero
        have ht0 : I_N.indicator (fun _ => (1 : ℝ≥0∞)) t = 0 := ht
        dsimp [G]; simp_rw [ht0]; simp
      exact (lintegral_alpha_s_eq_zero_iff (G := G)
        ((measurable_const.indicator hI_N).comp measurable_snd)).mpr h1
    have hA0 : ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, A_N.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, A_N.indicator (fun _ => (1 : ℝ≥0∞)) (α, s)
        _ ≤ ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1,
            (Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) +
              I_N.indicator (fun _ => (1 : ℝ≥0∞)) (2 - 4 * s * Real.sin α ^ 2)) := by
            refine lintegral_mono fun α => lintegral_mono fun s => ?_
            by_cases hA : (α, s) ∈ A_N
            · by_cases hI : 2 - 4 * s * Real.sin α ^ 2 ∈ I_N
              · rw [indicator_of_mem hA, indicator_of_mem hI]; exact le_add_self
              · have hd : (α, s) ∈ Diff_AI := by simp [Diff_AI, hA, hI]
                rw [indicator_of_mem hA, indicator_of_mem hd]; exact le_self_add
            · rw [indicator_of_notMem hA]; exact bot_le
        _ = (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s)) +
            (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, I_N.indicator (fun _ => (1 : ℝ≥0∞)) (2 - 4 * s * Real.sin α ^ 2)) := by
            rw [← lintegral_add_left (Measurable.lintegral_prod_right' (measurable_const.indicator hDiff_AI))]
            refine lintegral_congr fun α => lintegral_add_left ?_ _
            exact (measurable_const.indicator hDiff_AI).comp (measurable_const.prodMk measurable_id)
        _ = 0 := by rw [hDiff_AI_zero, hAI_in0, add_zero]
    rw [μ₂_conj_inv_eq_zero_iff N hN hconj]
    have hm_A := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (measurable_const.indicator hA_N))).mp hA0
    refine (lintegral_congr_ae (hm_A.mono fun α hα => ?_)).trans lintegral_zero
    change ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, N.indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α s ϑ) = 0
    have hm_As := (lintegral_eq_zero_iff ((measurable_const.indicator hA_N).comp (measurable_const.prodMk measurable_id))).mp hα
    refine (lintegral_congr_ae (hm_As.mono fun s hs => ?_)).trans lintegral_zero
    change ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, N.indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α s ϑ) = 0
    by_contra hne
    have hmem : (α, s) ∈ A_N := pos_iff_ne_zero.mpr hne
    change A_N.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) = 0 at hs
    rw [indicator_of_mem hmem] at hs; exact one_ne_zero hs
  · right
    have hIc0 : ∫⁻ t in Ioo (-2 : ℝ) 2, I_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) t = 0 := by
      have haff := lintegral_affine_neg_eq_zero_iff (by norm_num : (-1 : ℝ) < 0)
        (u := -2) (v := 2) (b := 2) (g := J_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)))
        (measurable_const.indicator hJ_N.compl)
      rw [show (-1 : ℝ) * 2 + 2 = 0 by ring, show (-1 : ℝ) * (-2) + 2 = 4 by ring] at haff
      have h0' := haff.mp hJc0
      rw [← h0']
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      have : -1 * t + 2 = 2 - t := by ring
      rw [this]
      by_cases ht : t ∈ I_N <;> simp [J_N, ht, sub_sub_cancel]
    have hAIc_in0 : ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1,
        I_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (2 - 4 * s * Real.sin α ^ 2) = 0 := by
      let G : ℝ × ℝ → ℝ≥0∞ := fun q => I_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) q.2
      have h1 : ∫⁻ t in Ioo (-2 : ℝ) 2, ∫⁻ x in Ioo (-Real.sqrt (t + 2)) (Real.sqrt (t + 2)), G (x, t) = 0 := by
        have hm_I := (lintegral_eq_zero_iff (measurable_const.indicator hI_N.compl)).mp hIc0
        refine (lintegral_congr_ae (hm_I.mono fun t ht => ?_)).trans lintegral_zero
        have ht0 : I_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) t = 0 := ht
        dsimp [G]; simp_rw [ht0]; simp
      exact (lintegral_alpha_s_eq_zero_iff (G := G)
        ((measurable_const.indicator hI_N.compl).comp measurable_snd)).mpr h1
    have hAc0 : ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, A_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, A_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (α, s)
        _ ≤ ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1,
            (Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) +
              I_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (2 - 4 * s * Real.sin α ^ 2)) := by
            refine lintegral_mono fun α => lintegral_mono fun s => ?_
            by_cases hA : (α, s) ∈ A_N
            · simp [hA]
            · by_cases hI : 2 - 4 * s * Real.sin α ^ 2 ∈ I_N
              · have hd : (α, s) ∈ Diff_AI := by simp [Diff_AI, hA, hI]
                have hAc : (α, s) ∈ A_Nᶜ := hA
                rw [indicator_of_mem hAc, indicator_of_mem hd]; exact le_self_add
              · have hAc : (α, s) ∈ A_Nᶜ := hA
                have hIc : 2 - 4 * s * Real.sin α ^ 2 ∈ I_Nᶜ := hI
                rw [indicator_of_mem hAc, indicator_of_mem hIc]; exact le_add_self
        _ = (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, Diff_AI.indicator (fun _ => (1 : ℝ≥0∞)) (α, s)) +
            (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, I_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (2 - 4 * s * Real.sin α ^ 2)) := by
            rw [← lintegral_add_left (Measurable.lintegral_prod_right' (measurable_const.indicator hDiff_AI))]
            refine lintegral_congr fun α => lintegral_add_left ?_ _
            exact (measurable_const.indicator hDiff_AI).comp (measurable_const.prodMk measurable_id)
        _ = 0 := by rw [hDiff_AI_zero, hAIc_in0, add_zero]
    have hconj_c : ∀ (g : SU2) (U : Fin 2 → SU2), (fun j => g * U j * g⁻¹) ∈ Nᶜ ↔ U ∈ Nᶜ :=
      fun g U => not_congr (hconj g U)
    rw [μ₂_conj_inv_eq_zero_iff Nᶜ hN.compl hconj_c]
    have hAc_3 : ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
        A_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) = 0 := by
      have hm_A := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (measurable_const.indicator hA_N.compl))).mp hAc0
      refine (lintegral_congr_ae (hm_A.mono fun α hα => ?_)).trans lintegral_zero
      change ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, A_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) = 0
      have hm_As := (lintegral_eq_zero_iff ((measurable_const.indicator hA_N.compl).comp (measurable_const.prodMk measurable_id))).mp hα
      refine (lintegral_congr_ae (hm_As.mono fun s hs => ?_)).trans lintegral_zero
      change ∫⁻ ϑ in Ioo (-Real.pi) Real.pi, A_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) = 0
      have hs0 : A_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (α, s) = 0 := hs
      simp_rw [hs0]; simp
    refine le_antisymm ?_ bot_le
    calc ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
          Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (Ψ α s ϑ)
      _ ≤ ∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
          (Diff_A.indicator (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ) + A_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (α, s)) := by
          refine lintegral_mono fun α => lintegral_mono fun s => lintegral_mono fun ϑ => ?_
          by_cases hN_mem : Ψ α s ϑ ∈ N
          · simp [hN_mem]
          · have hNc : Ψ α s ϑ ∈ Nᶜ := hN_mem
            by_cases hA : (α, s) ∈ A_N
            · have hd : (α, s, ϑ) ∈ Diff_A := by simp [Diff_A, hN_mem, hA]
              rw [indicator_of_mem hNc, indicator_of_mem hd]; exact le_self_add
            · have hAc : (α, s) ∈ A_Nᶜ := hA
              rw [indicator_of_mem hNc, indicator_of_mem hAc]; exact le_add_self
      _ = (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
            Diff_A.indicator (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ)) +
          (∫⁻ α in Ioo 0 Real.pi, ∫⁻ s in Ioo 0 1, ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
            A_Nᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (α, s)) := by
          have hm_c : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) :=
            measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
          have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
              Diff_A.indicator (fun _ => (1 : ℝ≥0∞)) (q.1.1, q.1.2, q.2)) :=
            (measurable_const.indicator hDiff_A_meas).comp hm_c
          rw [← lintegral_add_left (Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm1))]
          refine lintegral_congr fun α => ?_
          have hm_α1 : Measurable (fun s : ℝ => ∫⁻ ϑ in Ioo (-Real.pi) Real.pi,
              Diff_A.indicator (fun _ => (1 : ℝ≥0∞)) (α, s, ϑ)) :=
            Measurable.lintegral_prod_right'
              (f := fun q : ℝ × ℝ => Diff_A.indicator (fun _ => (1 : ℝ≥0∞)) (α, q.1, q.2))
              (hm1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
          rw [← lintegral_add_left hm_α1]
          refine lintegral_congr fun s => lintegral_add_left ?_ _
          exact (measurable_const.indicator hDiff_A_meas).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      _ = 0 := by rw [hDiff_A_zero, hAc_3, add_zero]


private theorem h2_proof : OMA.R_wp_spectral_gap_conjecture_R1.H2 := by
  intro μ hHaar hProb
  have hμ : μ = μ₀ := @eq_μ₀ μ hHaar hProb
  subst hμ
  have : μ₀.IsHaarMeasure := hHaar
  have : IsProbabilityMeasure μ₀ := hProb
  let N : Set (Fin 2 → SU2) := {U | ¬ HasSpectralGap μ₀ U}
  have hN : MeasurableSet N := (measurableSet_hasSpectralGap μ₀).compl
  have hconj : ∀ (g : SU2) (U : Fin 2 → SU2), (fun j => g * U j * g⁻¹) ∈ N ↔ U ∈ N :=
    fun g U => not_congr (hasSpectralGap_conj_iff μ₀ g U)
  have hswap : ∀ U : Fin 2 → SU2, ![U 1, U 0] ∈ N ↔ U ∈ N :=
    fun U => not_congr (hasSpectralGap_swap_iff μ₀ U)
  have hrot : ∀ α s ϑ : ℝ, Ψ α s (ϑ + α) ∈ N ↔ Ψ α s ϑ ∈ N := by
    intro α s ϑ
    have h1 : HasSpectralGap μ₀ (Ψ α s (ϑ + α)) ↔
        HasSpectralGap μ₀ ![D_mat α, D_mat α * B_mat s ϑ] := by
      rw [← conj_twist_eq_Ψ α s ϑ]
      exact hasSpectralGap_conj_iff μ₀ (D_mat (-α / 2)) ![D_mat α, D_mat α * B_mat s ϑ]
    have h2 : HasSpectralGap μ₀ ![D_mat α, D_mat α * B_mat s ϑ] ↔
        HasSpectralGap μ₀ (Ψ α s ϑ) := by
      rw [Ψ_def]
      exact hasSpectralGap_twist_iff μ₀ (D_mat α) (B_mat s ϑ)
    exact not_congr (h1.trans h2)
  have hsq : ∀ α s ϑ : ℝ, Ψ α s ϑ ∈ N → Ψ (2 * α) s ϑ ∈ N := by
    intro α s ϑ hnot hgap2
    apply hnot
    rw [← sq_Ψ α s ϑ] at hgap2
    have hgap1 := hasSpectralGap_of_sq μ₀ (Ψ α s ϑ 0) (Ψ α s ϑ 1) hgap2
    have heta : ![Ψ α s ϑ 0, Ψ α s ϑ 1] = Ψ α s ϑ := by
      funext j; revert j; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    rwa [heta] at hgap1
  rcases zero_or_full_of_symmetries N hN hconj hswap hrot hsq with h0 | hc0
  · exact Or.inl (ae_iff.mpr h0)
  · refine Or.inr (ae_iff.mpr ?_)
    have heq : {U : Fin 2 → SU2 | ¬ ¬ HasSpectralGap μ₀ U} = Nᶜ := by
      ext U; simp [N]
    rw [heq]; exact hc0

end SpectralGapZeroOneLaw

theorem OMA.solution : OMA.R_wp_spectral_gap_conjecture_R1.H2 :=
  h2_proof
