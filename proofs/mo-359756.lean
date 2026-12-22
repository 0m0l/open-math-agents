import OMAStatements.S_mo_359756
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology MeasurableSpace
open scoped ENNReal NNReal

namespace OMA.P_mo_359756

/-- `X` is the range of a bounded linear left inverse of the canonical embedding into its
bidual. -/
def HasBidualRetract (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ P : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] X,
    Function.LeftInverse P (NormedSpace.inclusionInDoubleDual ℝ X)

section Transfer

variable {N X : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- double transpose -/
noncomputable def ddual (T : N →L[ℝ] X) :
    StrongDual ℝ (StrongDual ℝ N) →L[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
  (ContinuousLinearMap.compL ℝ (StrongDual ℝ X) (StrongDual ℝ N) ℝ).flip
    ((ContinuousLinearMap.compL ℝ N X ℝ).flip T)

lemma ddual_incl (T : N →L[ℝ] X) (n : N) :
    ddual T (NormedSpace.inclusionInDoubleDual ℝ N n) =
      NormedSpace.inclusionInDoubleDual ℝ X (T n) := by
  ext φ
  simp [ddual]

lemma HasBidualRetract.of_retract (T : N →L[ℝ] X) (S : X →L[ℝ] N) (hST : ∀ n, S (T n) = n)
    (hX : HasBidualRetract X) : HasBidualRetract N := by
  obtain ⟨P, hP⟩ := hX
  refine ⟨S.comp (P.comp (ddual T)), fun n => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ddual_incl, hP (T n), hST]

lemma HasBidualRetract.pi {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (h : ∀ i, HasBidualRetract (Y i)) : HasBidualRetract (∀ i, Y i) := by
  choose P hP using h
  refine ⟨ContinuousLinearMap.pi fun i =>
    (P i).comp (ddual (ContinuousLinearMap.proj (R := ℝ) (φ := Y) i)), fun y => ?_⟩
  funext i
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, ddual_incl,
    ContinuousLinearMap.proj_apply, hP i (y i)]

end Transfer

section Core

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [CountablyGenerated Ω] (μ : Measure Ω)
  [IsFiniteMeasure μ]

/-- The functional `f ↦ ∫_A f`. -/
noncomputable def Λ (A : Set Ω) : StrongDual ℝ (Lp ℝ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in A, f x ∂μ
      map_add' := fun f g => by
        rw [← integral_add (L1.integrable_coeFn f).integrableOn
          (L1.integrable_coeFn g).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_restrict_of_ae ((Lp.coeFn_smul c f).mono fun x hx => by
          simp [hx])) }
    1 (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [L1.norm_eq_integral_norm]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact setIntegral_le_integral (L1.integrable_coeFn f).norm
        (ae_of_all _ fun x => norm_nonneg _))

lemma Λ_apply (A : Set Ω) (f : Lp ℝ 1 μ) : Λ μ A f = ∫ x in A, f x ∂μ := rfl

lemma norm_Λ_le (A : Set Ω) : ‖Λ μ A‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma Λ_null {A : Set Ω} (hA : μ A = 0) : Λ μ A = 0 := by
  ext f
  rw [Λ_apply, Measure.restrict_eq_zero.mpr hA, integral_zero_measure]
  rfl

/-- The martingale approximations. -/
noncomputable def F (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) (k : ℕ) (ω : Ω) : ℝ :=
  ψ (Λ μ (countablePartitionSet k ω)) / μ.real (countablePartitionSet k ω)

lemma F_add (ψ₁ ψ₂ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) (k : ℕ) (ω : Ω) :
    F μ (ψ₁ + ψ₂) k ω = F μ ψ₁ k ω + F μ ψ₂ k ω := by
  simp [F, add_div]

lemma F_smul (c : ℝ) (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) (k : ℕ) (ω : Ω) :
    F μ (c • ψ) k ω = c * F μ ψ k ω := by
  simp [F, mul_div_assoc]

lemma measurable_F (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) (k : ℕ) :
    Measurable[countableFiltration Ω k] (F μ ψ k) := by
  have h := measurable_countablePartitionSet_subtype (α := Ω) k ⊤
  have : F μ ψ k = (fun s : countablePartition Ω k =>
      ψ (Λ μ (s : Set Ω)) / μ.real (s : Set Ω)) ∘
      (fun a ↦ (⟨countablePartitionSet k a, countablePartitionSet_mem k a⟩ :
        countablePartition Ω k)) := rfl
  rw [this]
  exact @Measurable.comp _ _ _ (countableFiltration Ω k) ⊤ _ _ _ measurable_from_top h

lemma stronglyAdapted_F (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) :
    StronglyAdapted (countableFiltration Ω) (F μ ψ) :=
  fun k => (measurable_F μ ψ k).stronglyMeasurable

lemma integrable_F (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) (k : ℕ) :
    Integrable (F μ ψ k) μ := by
  classical
  set Pf := (finite_countablePartition Ω k).toFinset
  refine Integrable.of_bound
    (((measurable_F μ ψ k).mono ((countableFiltration Ω).le k) le_rfl).aestronglyMeasurable)
    (∑ s ∈ Pf, ‖ψ (Λ μ s) / μ.real s‖) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun s => ‖ψ (Λ μ s) / μ.real s‖)
    (fun _ _ => norm_nonneg _)
    (by simpa [Pf] using countablePartitionSet_mem k ω)

omit [IsFiniteMeasure μ] in
lemma atom_dichotomy {k : ℕ} {A s : Set Ω} (hA : MeasurableSet[countableFiltration Ω k] A)
    (hs : s ∈ countablePartition Ω k) : s ⊆ A ∨ A ∩ s = ∅ := by
  obtain ⟨S, hS, rfl⟩ := (measurableSet_generateFrom_countablePartition_iff k A).mp hA
  by_cases h : s ∈ S
  · exact Or.inl (Set.subset_sUnion_of_mem h)
  · right
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t, ht, hxt⟩ hxs
    have hts : t ≠ s := fun e => h (e ▸ ht)
    exact Set.disjoint_left.mp (disjoint_countablePartition (hS ht) hs hts) hxt hxs

omit [IsFiniteMeasure μ] in
lemma integral_eq_sum_atoms (k : ℕ) {A : Set Ω} (hA : MeasurableSet A) {g : Ω → ℝ}
    (hg : Integrable g μ) :
    ∫ x in A, g x ∂μ = ∑ s ∈ (finite_countablePartition Ω k).toFinset, ∫ x in A ∩ s, g x ∂μ := by
  classical
  have hU : (⋃ s ∈ (finite_countablePartition Ω k).toFinset, A ∩ s) = A := by
    ext x
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨s, _, hx, _⟩; exact hx
    · intro hx
      exact ⟨countablePartitionSet k x, countablePartitionSet_mem k x, hx,
        mem_countablePartitionSet k x⟩
  conv_lhs => rw [← hU]
  refine integral_biUnion_finset _ (fun s hs => hA.inter
    (measurableSet_countablePartition k (by simpa using hs))) ?_ (fun s _ => hg.integrableOn)
  intro s hs t ht hst
  simp only [Function.onFun]
  exact (disjoint_countablePartition (by simpa using hs) (by simpa using ht) hst).mono
    Set.inter_subset_right Set.inter_subset_right

lemma Λ_eq_sum (k : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    Λ μ A = ∑ s ∈ (finite_countablePartition Ω k).toFinset, Λ μ (A ∩ s) := by
  ext f
  rw [ContinuousLinearMap.sum_apply, Λ_apply, integral_eq_sum_atoms μ k hA
    (L1.integrable_coeFn f)]
  rfl

lemma setIntegral_F_atom (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) {k : ℕ} {s : Set Ω}
    (hs : s ∈ countablePartition Ω k) :
    ∫ x in s, F μ ψ k x ∂μ = ψ (Λ μ s) := by
  have hsm : MeasurableSet s := measurableSet_countablePartition k hs
  rw [setIntegral_congr_fun hsm (g := fun _ => ψ (Λ μ s) / μ.real s) (fun x hx => by
    simp only [F, countablePartitionSet_of_mem hs hx]), setIntegral_const, smul_eq_mul]
  by_cases h0 : μ.real s = 0
  · have : μ s = 0 := (measureReal_eq_zero_iff (measure_ne_top μ s)).mp h0
    rw [h0, Λ_null μ this]
    simp
  · field_simp

lemma setIntegral_F (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) {k : ℕ} {A : Set Ω}
    (hA : MeasurableSet[countableFiltration Ω k] A) :
    ∫ x in A, F μ ψ k x ∂μ = ψ (Λ μ A) := by
  have hA' : MeasurableSet A := (countableFiltration Ω).le k _ hA
  rw [integral_eq_sum_atoms μ k hA' (integrable_F μ ψ k), Λ_eq_sum μ k hA', map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ∈ countablePartition Ω k := by simpa using hs
  rcases atom_dichotomy hA hs' with h | h
  · rw [Set.inter_eq_right.mpr h, setIntegral_F_atom μ ψ hs']
  · rw [h, Λ_null μ measure_empty]
    simp

lemma martingale_F (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) :
    Martingale (F μ ψ) (countableFiltration Ω) μ := by
  refine martingale_of_setIntegral_eq_succ (stronglyAdapted_F μ ψ) (integrable_F μ ψ)
    fun i s hs => ?_
  rw [setIntegral_F μ ψ hs,
    setIntegral_F μ ψ ((countableFiltration Ω).mono (Nat.le_succ i) _ hs)]

lemma integral_norm_F_le (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) (k : ℕ) :
    ∫ x, ‖F μ ψ k x‖ ∂μ ≤ 2 * ‖ψ‖ := by
  set A := {x | 0 ≤ F μ ψ k x}
  have hA : MeasurableSet[countableFiltration Ω k] A :=
    measurableSet_le measurable_const (measurable_F μ ψ k)
  have hA' : MeasurableSet A := (countableFiltration Ω).le k _ hA
  have hint := integrable_F μ ψ k
  rw [← integral_add_compl hA' hint.norm]
  rw [setIntegral_congr_fun hA' (g := fun x => F μ ψ k x) (fun x hx => by
      simp only [Real.norm_eq_abs]; exact abs_of_nonneg hx),
    setIntegral_congr_fun hA'.compl (g := fun x => -F μ ψ k x) (fun x hx => by
      simp only [Real.norm_eq_abs]
      exact abs_of_neg (lt_of_not_ge hx)),
    integral_neg, setIntegral_F μ ψ hA, setIntegral_F μ ψ hA.compl, ← sub_eq_add_neg,
    ← map_sub]
  calc ψ (Λ μ A - Λ μ Aᶜ) ≤ ‖ψ (Λ μ A - Λ μ Aᶜ)‖ := Real.le_norm_self _
    _ ≤ ‖ψ‖ * ‖Λ μ A - Λ μ Aᶜ‖ := ψ.le_opNorm _
    _ ≤ ‖ψ‖ * 2 := by
        gcongr
        calc ‖Λ μ A - Λ μ Aᶜ‖ ≤ ‖Λ μ A‖ + ‖Λ μ Aᶜ‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_Λ_le μ _) (norm_Λ_le μ _)
          _ = 2 := by norm_num
    _ = 2 * ‖ψ‖ := mul_comm _ _

lemma eLpNorm_F_le (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) (k : ℕ) :
    eLpNorm (F μ ψ k) 1 μ ≤ ((2 * ‖ψ‖₊ : ℝ≥0) : ℝ≥0∞) := by
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
    (integrable_F μ ψ k)]
  rw [show ((2 * ‖ψ‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * ‖ψ‖) by
    rw [← ENNReal.ofReal_coe_nnreal]; congr 1]
  exact ENNReal.ofReal_le_ofReal (integral_norm_F_le μ ψ k)

/-- The limit function. -/
noncomputable def G (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) : Ω → ℝ :=
  (countableFiltration Ω).limitProcess (F μ ψ) μ

lemma tendsto_G (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => F μ ψ k ω) atTop (𝓝 (G μ ψ ω)) :=
  (martingale_F μ ψ).submartingale.ae_tendsto_limitProcess (eLpNorm_F_le μ ψ)

lemma memLp_G (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) : MemLp (G μ ψ) 1 μ :=
  (martingale_F μ ψ).submartingale.memLp_limitProcess (eLpNorm_F_le μ ψ)

lemma G_ae_eq_of_tendsto (ψ : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ))) {g : Ω → ℝ}
    (hg : ∀ᵐ ω ∂μ, Tendsto (fun k => F μ ψ k ω) atTop (𝓝 (g ω))) : G μ ψ =ᵐ[μ] g := by
  filter_upwards [tendsto_G μ ψ, hg] with ω h1 h2
  exact tendsto_nhds_unique h1 h2

/-- The left inverse. -/
noncomputable def Pmap : StrongDual ℝ (StrongDual ℝ (Lp ℝ 1 μ)) →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_G μ ψ).toLp _
      map_add' := fun ψ₁ ψ₂ => by
        ext1
        filter_upwards [(memLp_G μ (ψ₁ + ψ₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_G μ ψ₁).toLp _) ((memLp_G μ ψ₂).toLp _),
          (memLp_G μ ψ₁).coeFn_toLp, (memLp_G μ ψ₂).coeFn_toLp,
          G_ae_eq_of_tendsto μ (ψ₁ + ψ₂) (g := fun ω => G μ ψ₁ ω + G μ ψ₂ ω)
            (by filter_upwards [tendsto_G μ ψ₁, tendsto_G μ ψ₂] with ω h1 h2
                simpa only [F_add] using h1.add h2)] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun c ψ => by
        ext1
        filter_upwards [(memLp_G μ (c • ψ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_G μ ψ).toLp _),
          (memLp_G μ ψ).coeFn_toLp,
          G_ae_eq_of_tendsto μ (c • ψ) (g := fun ω => c * G μ ψ ω)
            (by filter_upwards [tendsto_G μ ψ] with ω h1
                simpa only [F_smul] using h1.const_mul c)] with ω h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul] }
    2 (fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1)
        (fun k => ((stronglyAdapted_F μ ψ k).mono ((countableFiltration Ω).le k)).aestronglyMeasurable)
        (G μ ψ) (tendsto_G μ ψ)
      have hle : atTop.liminf (fun k => eLpNorm (F μ ψ k) 1 μ) ≤ ENNReal.ofReal (2 * ‖ψ‖) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
        rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
          (integrable_F μ ψ k)]
        exact ENNReal.ofReal_le_ofReal (integral_norm_F_le μ ψ k)
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hlim.trans hle))

lemma Pmap_incl (f : Lp ℝ 1 μ) :
    Pmap μ (NormedSpace.inclusionInDoubleDual ℝ _ f) = f := by
  set ℱ := countableFiltration Ω
  have hce : ∀ k, F μ (NormedSpace.inclusionInDoubleDual ℝ _ f) k =ᵐ[μ] μ[⇑f | ℱ k] := by
    intro k
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (L1.integrable_coeFn f)
      (fun s _ _ => (integrable_F μ _ k).integrableOn) (fun s hs _ => ?_)
      ((stronglyAdapted_F μ _ k).aestronglyMeasurable)
    rw [setIntegral_F μ _ hs, NormedSpace.dual_def, Λ_apply]
  have hsm : StronglyMeasurable[⨆ n, ℱ n] (⇑f) := by
    rw [iSup_countableFiltration]
    exact Lp.stronglyMeasurable f
  have hlev := (L1.integrable_coeFn f).tendsto_ae_condExp (ℱ := ℱ) hsm
  have hG : G μ (NormedSpace.inclusionInDoubleDual ℝ _ f) =ᵐ[μ] ⇑f := by
    refine G_ae_eq_of_tendsto μ _ ?_
    filter_upwards [ae_all_iff.mpr hce, hlev] with ω h1 h2
    simpa only [h1] using h2
  ext1
  exact (memLp_G μ _).coeFn_toLp.trans hG

theorem hasBidualRetract_L1 : HasBidualRetract (Lp ℝ 1 μ) :=
  ⟨Pmap μ, Pmap_incl μ⟩

end Core

section Weight

variable {α : Type*} [MeasurableSpace α] [CountablyGenerated α] (μ : Measure α) [SigmaFinite μ]

theorem hasBidualRetract_L1_sigmaFinite : HasBidualRetract (Lp ℝ 1 μ) := by
  obtain ⟨w, wpos, wmeas, wint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  set ν := μ.withDensity fun x => (w x : ℝ≥0∞)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (ne_top_of_lt wint)
  let S := withDensitySMulLI μ (E := ℝ) wmeas
  have hsurj : Function.Surjective S := by
    intro f
    have hmeas : AEStronglyMeasurable (fun x => (w x)⁻¹ • f x) ν :=
      ((wmeas.inv.coe_nnreal_real.stronglyMeasurable).smul
        (Lp.stronglyMeasurable f)).aestronglyMeasurable.congr (ae_of_all _ fun x => by
          simp [NNReal.smul_def])
    have hmem : MemLp (fun x => (w x)⁻¹ • f x) 1 ν := by
      rw [memLp_one_iff_integrable, integrable_withDensity_iff_integrable_smul wmeas]
      refine (L1.integrable_coeFn f).congr (ae_of_all _ fun x => ?_)
      simp only
      rw [smul_smul, mul_inv_cancel₀ (wpos x).ne', one_smul]
    refine ⟨hmem.toLp _, ?_⟩
    ext1
    rw [withDensitySMulLI_apply]
    filter_upwards [(memL1_smul_of_L1_withDensity wmeas (hmem.toLp _)).coeFn_toLp,
      (ae_withDensity_iff wmeas.coe_nnreal_ennreal).mp hmem.coeFn_toLp] with x h1 h2
    rw [h1, h2 (by simpa using (wpos x).ne'), smul_smul, mul_inv_cancel₀ (wpos x).ne', one_smul]
  let e := LinearIsometryEquiv.ofSurjective S hsurj
  refine HasBidualRetract.of_retract (e.symm : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 ν)
    (e : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ) (fun f => e.apply_symm_apply f) (hasBidualRetract_L1 ν)

end Weight

section Vector

variable {α : Type*} [MeasurableSpace α] [CountablyGenerated α] (μ : Measure α) [SigmaFinite μ]

lemma Lp_coeFn_finset_sum {E : Type*} [NormedAddCommGroup E] {ι : Type*} (s : Finset ι)
    (g : ι → Lp E 1 μ) : ⇑(∑ i ∈ s, g i) =ᵐ[μ] ∑ i ∈ s, ⇑(g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero E 1 μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Lp.coeFn_add _ _).trans (EventuallyEq.rfl.add ih)

theorem hasBidualRetract_L1_euclid (n : ℕ) :
    HasBidualRetract (Lp (EuclideanSpace ℝ (Fin n)) 1 μ) := by
  let Lsingle : Fin n → ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := fun i =>
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))
  let T : Lp (EuclideanSpace ℝ (Fin n)) 1 μ →L[ℝ] (Fin n → Lp ℝ 1 μ) :=
    ContinuousLinearMap.pi fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).compLpL 1 μ
  let S : (Fin n → Lp ℝ 1 μ) →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 1 μ :=
    ∑ i, ((Lsingle i).compLpL 1 μ).comp (ContinuousLinearMap.proj i)
  have hid : ∀ v : EuclideanSpace ℝ (Fin n), ∑ i, Lsingle i (EuclideanSpace.proj i v) = v := by
    intro v
    ext j
    simp only [Lsingle, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
      ]
    simp [Pi.single_apply]
  refine HasBidualRetract.of_retract T S (fun f => ?_)
    (HasBidualRetract.pi fun _ => hasBidualRetract_L1_sigmaFinite μ)
  have hS : S (T f) = ∑ i, (Lsingle i).compLpL 1 μ
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).compLpL 1 μ f) := by
    simp [S, T]
  rw [hS]
  ext1
  filter_upwards [Lp_coeFn_finset_sum μ Finset.univ (fun i => (Lsingle i).compLpL 1 μ
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).compLpL 1 μ f)),
    ae_all_iff.mpr (fun i => ContinuousLinearMap.coeFn_compLpL (Lsingle i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).compLpL 1 μ f)),
    ae_all_iff.mpr (fun i => ContinuousLinearMap.coeFn_compLpL
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) f)] with x h1 h2 h3
  rw [h1, Finset.sum_apply]
  simp only [h2, h3]
  exact hid (f x)

end Vector

lemma analytic_compact_zero (n : ℕ) (hn : 1 < n) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : ContDiff ℝ ⊤ φ) (hc : HasCompactSupport φ) : φ = 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport φ := by
    by_contra h
    push_neg at h
    have : tsupport φ = Set.univ := Set.eq_univ_of_forall h
    exact noncompact_univ (EuclideanSpace ℝ (Fin n)) (this ▸ hc)
  have := (hφ.analyticOnNhd (s := Set.univ)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) (notMem_tsupport_iff_eventuallyEq.mp hz)
  funext x
  exact this (Set.mem_univ x)

end OMA.P_mo_359756

open OMA.S_mo_359756

theorem OMA.solution : type_of% @OMA.S_mo_359756.main := by
  intro n hn N
  have hNtop : N = ⊤ := by
    refine eq_top_iff.mpr fun F _ => Submodule.subset_span ?_
    show ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → _
    intro φ hφ hc
    have h0 : φ = 0 := OMA.P_mo_359756.analytic_compact_zero n hn φ hφ hc
    subst h0
    simp
  have hmem : ∀ f, f ∈ N := fun f => by rw [hNtop]; exact Submodule.mem_top
  have hX : OMA.P_mo_359756.HasBidualRetract
      (Lp (EuclideanSpace ℝ (Fin n)) 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    OMA.P_mo_359756.hasBidualRetract_L1_euclid volume n
  let T : N →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    N.subtypeL
  let S : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℝ] N :=
    (ContinuousLinearMap.id ℝ _).codRestrict N hmem
  have hST : ∀ x, S (T x) = x := fun x => Subtype.ext rfl
  exact OMA.P_mo_359756.HasBidualRetract.of_retract T S hST hX
