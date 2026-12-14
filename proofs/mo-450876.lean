import OMAStatements.S_mo_450876
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Counterexample and Disproof for MathOverflow 450876

Acknowledging @mjsechrest2's team note suggesting the diagonal-clopen counterexample idea on
`[0, 1] × [0, 1]`. We combine a two-piece wrap-around shift on `[0, 1]`, a countable mixture map
`psi : (ℕ → ℕ) → couplings μ μ`, and a Baire-free inductive cylinder diagonalization.
-/

namespace DisproofMO450876

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

/-- The closed unit interval `[0, 1]` in `ℝ`. -/
def unitIntervalSet : Set ℝ := Set.Icc (0 : ℝ) 1

lemma isClosed_unitIntervalSet : IsClosed unitIntervalSet := isClosed_Icc

abbrev X : Type := ↥unitIntervalSet

/-- The diagonal of `X × X`. -/
def diagSet : Set (X × X) := Set.diagonal X

lemma isClosed_diagSet : IsClosed diagSet := isClosed_diagonal

private lemma measurableSet_diagSet : MeasurableSet diagSet := isClosed_diagSet.measurableSet

/-- Lebesgue measure restricted and pulled back to `X`. -/
noncomputable def mu0 : Measure X :=
  (volume.restrict unitIntervalSet).comap Subtype.val

lemma mu0_univ : mu0 Set.univ = 1 := by
  have hIcc : MeasurableSet unitIntervalSet := measurableSet_Icc
  have me := MeasurableEmbedding.subtype_coe hIcc
  rw [mu0, me.comap_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    Measure.restrict_apply' hIcc, Set.inter_self, unitIntervalSet, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one]

noncomputable instance instIsProbabilityMeasureMu0 : IsProbabilityMeasure mu0 := ⟨mu0_univ⟩

noncomputable def muProb : ProbabilityMeasure X := ⟨mu0, instIsProbabilityMeasureMu0⟩

/-- Two-piece wrap-around shift on `[0, 1]`. -/
noncomputable def wrapShift (δ x : ℝ) : ℝ := if x < 1 - δ then x + δ else x + δ - 1

lemma wrapShift_mem {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : x ∈ unitIntervalSet) :
    wrapShift δ x ∈ unitIntervalSet := by
  unfold wrapShift
  split_ifs
  · constructor <;> linarith [hx.1, hx.2]
  · constructor <;> linarith [hx.1, hx.2]

lemma wrapShift_ne {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : ℝ) :
    wrapShift δ x ≠ x := by
  unfold wrapShift
  split_ifs <;> linarith

lemma measurable_wrapShift (δ : ℝ) : Measurable (wrapShift δ) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add measurable_const)
    ((measurable_id.add measurable_const).sub measurable_const)

lemma measurePreserving_wrapShift {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    MeasurePreserving (wrapShift δ) (volume.restrict unitIntervalSet) (volume.restrict unitIntervalSet) := by
  refine ⟨measurable_wrapShift δ, ?_⟩
  rw [unitIntervalSet, ← Measure.restrict_congr_set Ico_ae_eq_Icc]
  have hs_union : Set.Ico (0 : ℝ) 1 = Set.Ico 0 (1 - δ) ∪ Set.Ico (1 - δ) 1 :=
    (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hs_disj : Disjoint (Set.Ico (0 : ℝ) (1 - δ)) (Set.Ico (1 - δ) 1) :=
    Set.disjoint_iff.mpr fun x ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩ => by linarith
  have hs_disj' : Disjoint (Set.Ico (0 : ℝ) δ) (Set.Ico δ 1) :=
    Set.disjoint_iff.mpr fun x ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩ => by linarith
  have h_ae1 : wrapShift δ =ᵐ[volume.restrict (Set.Ico (0 : ℝ) (1 - δ))] (· + δ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    unfold wrapShift
    rw [if_pos hx.2]
  have h_ae2 : wrapShift δ =ᵐ[volume.restrict (Set.Ico (1 - δ) 1)] (· + (δ - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    unfold wrapShift
    rw [if_neg (not_lt.mpr hx.1)]
    ring
  have hpre1 : (· + δ) ⁻¹' Set.Ico δ 1 = Set.Ico (0 : ℝ) (1 - δ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hpre2 : (· + (δ - 1)) ⁻¹' Set.Ico 0 δ = Set.Ico (1 - δ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hmap1 : (volume.restrict (Set.Ico (0 : ℝ) (1 - δ))).map (· + δ) =
      volume.restrict (Set.Ico δ 1) := by
    rw [← hpre1]
    exact ((measurePreserving_add_right volume δ).restrict_preimage measurableSet_Ico).map_eq
  have hmap2 : (volume.restrict (Set.Ico (1 - δ) 1)).map (· + (δ - 1)) =
      volume.restrict (Set.Ico 0 δ) := by
    rw [← hpre2]
    exact ((measurePreserving_add_right volume (δ - 1)).restrict_preimage measurableSet_Ico).map_eq
  calc
    (volume.restrict (Set.Ico (0 : ℝ) 1)).map (wrapShift δ)
      = (volume.restrict (Set.Ico 0 (1 - δ)) + volume.restrict (Set.Ico (1 - δ) 1)).map
          (wrapShift δ) := by
        rw [hs_union, Measure.restrict_union hs_disj measurableSet_Ico]
    _ = (volume.restrict (Set.Ico 0 (1 - δ))).map (wrapShift δ) +
          (volume.restrict (Set.Ico (1 - δ) 1)).map (wrapShift δ) :=
        Measure.map_add _ _ (measurable_wrapShift δ)
    _ = volume.restrict (Set.Ico 0 δ) + volume.restrict (Set.Ico δ 1) := by
        rw [Measure.map_congr h_ae1, Measure.map_congr h_ae2, hmap1, hmap2, add_comm]
    _ = volume.restrict (Set.Ico (0 : ℝ) 1) := by
        rw [← Measure.restrict_union hs_disj' measurableSet_Ico,
          Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]

/-- The sequence of fixed-point-free measure-preserving maps `T_n : X → X`. -/
noncomputable def shiftMap (n : ℕ) (x : X) : X :=
  ⟨wrapShift (1 / ((n : ℝ) + 2)) x.1,
    wrapShift_mem (by positivity) (by rw [div_lt_one (by positivity)]; linarith) x.2⟩

lemma shiftMap_ne (n : ℕ) (x : X) : shiftMap n x ≠ x := by
  intro h
  exact wrapShift_ne (by positivity) (by rw [div_lt_one (by positivity)]; linarith) x.1
    (congrArg Subtype.val h)

lemma measurable_shiftMap (n : ℕ) : Measurable (shiftMap n) :=
  ((measurable_wrapShift _).comp measurable_subtype_coe).subtype_mk

lemma measurePreserving_shiftMap (n : ℕ) : MeasurePreserving (shiftMap n) mu0 mu0 := by
  refine ⟨measurable_shiftMap n, ?_⟩
  have hIcc : MeasurableSet unitIntervalSet := measurableSet_Icc
  have me := MeasurableEmbedding.subtype_coe hIcc
  rw [← me.comap_map (mu0.map (shiftMap n)),
    Measure.map_map measurable_subtype_coe (measurable_shiftMap n)]
  have hcomp : (Subtype.val : X → ℝ) ∘ shiftMap n =
      wrapShift (1 / ((n : ℝ) + 2)) ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map (measurable_wrapShift _) measurable_subtype_coe,
    mu0, map_comap_subtype_coe hIcc (volume.restrict unitIntervalSet),
    Measure.restrict_restrict hIcc, Set.inter_self,
    (measurePreserving_wrapShift (by positivity) (by rw [div_lt_one (by positivity)]; linarith)).map_eq]

lemma ae_tendsto_shiftMap : ∀ᵐ x ∂mu0, Tendsto (fun n => shiftMap n x) atTop (𝓝 x) := by
  have hnull : mu0 {x : X | ¬ ((x : ℝ) < 1)} = 0 := by
    have hIcc : MeasurableSet unitIntervalSet := measurableSet_Icc
    refine measure_mono_null (t := (Subtype.val : X → ℝ) ⁻¹' {(1 : ℝ)}) ?_ ?_
    · intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      exact le_antisymm x.2.2 (le_of_not_gt hx)
    · rw [← Measure.map_apply measurable_subtype_coe (MeasurableSet.singleton (1 : ℝ)),
        mu0, map_comap_subtype_coe hIcc (volume.restrict unitIntervalSet)]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton (1 : ℝ)).le)
        zero_le
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hx1 : (x : ℝ) < 1 := not_not.mp hx
  rw [tendsto_subtype_rng, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hε (sub_pos.mpr hx1))
  refine ⟨N, fun n hn => ?_⟩
  have h_le : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by omega : N + 1 ≤ n + 2)
  have h_lt1 : 1 / ((n : ℝ) + 2) < 1 - (x : ℝ) :=
    h_le.trans_lt (hN.trans_le (min_le_right _ _))
  have h_ltε : 1 / ((n : ℝ) + 2) < ε :=
    h_le.trans_lt (hN.trans_le (min_le_left _ _))
  have h_val : (shiftMap n x : ℝ) = (x : ℝ) + 1 / ((n : ℝ) + 2) := by
    change wrapShift (1 / ((n : ℝ) + 2)) (x : ℝ) = _
    unfold wrapShift
    rw [if_pos (by linarith)]
  rw [Real.dist_eq, h_val, add_sub_cancel_left, abs_of_pos (by positivity)]
  exact h_ltε

/-- Couplings `piShift n` and `piId`. -/
noncomputable def gShift (n : ℕ) (x : X) : X × X := (x, shiftMap n x)

lemma measurable_gShift (n : ℕ) : Measurable (gShift n) :=
  measurable_id.prodMk (measurable_shiftMap n)

noncomputable def piShift (n : ℕ) : ProbabilityMeasure (X × X) :=
  muProb.map (measurable_gShift n).aemeasurable

def gId (x : X) : X × X := (x, x)

lemma measurable_gId : Measurable gId :=
  measurable_id.prodMk measurable_id

noncomputable def piId : ProbabilityMeasure (X × X) :=
  muProb.map measurable_gId.aemeasurable

lemma piShift_mem_couplings (n : ℕ) :
    piShift n ∈ OMA.S_mo_450876.couplings muProb muProb := by
  constructor
  · rw [piShift, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst (measurable_gShift n)]
    exact Measure.map_id
  · rw [piShift, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_snd (measurable_gShift n)]
    exact (measurePreserving_shiftMap n).map_eq

lemma piId_mem_couplings :
    piId ∈ OMA.S_mo_450876.couplings muProb muProb := by
  constructor
  · rw [piId, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst measurable_gId]
    exact Measure.map_id
  · rw [piId, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd measurable_gId]
    exact Measure.map_id

lemma piShift_diag (n : ℕ) : (piShift n : Measure (X × X)) diagSet = 0 := by
  rw [piShift, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_gShift n) isClosed_diagSet.measurableSet]
  have hpre : gShift n ⁻¹' diagSet = ∅ := by
    ext x
    simp only [Set.mem_preimage, gShift, diagSet, Set.mem_diagonal_iff, Set.mem_empty_iff_false,
      iff_false]
    exact (shiftMap_ne n x).symm
  rw [hpre, measure_empty]

lemma piId_diag : (piId : Measure (X × X)) diagSet = 1 := by
  rw [piId, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_gId isClosed_diagSet.measurableSet]
  have hpre : gId ⁻¹' diagSet = Set.univ := by
    ext x
    simp only [Set.mem_preimage, gId, diagSet, Set.mem_diagonal_iff, Set.mem_univ]
  rw [hpre, measure_univ]

lemma tendsto_piShift_prod : Tendsto piShift atTop (𝓝 piId) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  have h1 : ∀ n, ∫⁻ p, (f p : ℝ≥0∞) ∂(piShift n : Measure (X × X)) =
      ∫⁻ x, (f (gShift n x) : ℝ≥0∞) ∂mu0 := fun n =>
    lintegral_map f.measurable_coe_ennreal_comp (measurable_gShift n)
  have h2 : ∫⁻ p, (f p : ℝ≥0∞) ∂(piId : Measure (X × X)) =
      ∫⁻ x, (f (gId x) : ℝ≥0∞) ∂mu0 :=
    lintegral_map f.measurable_coe_ennreal_comp measurable_gId
  simp_rw [h1, h2]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => edist 0 f) ?_ ?_ ?_ ?_
  · exact fun n => f.measurable_coe_ennreal_comp.comp (measurable_gShift n)
  · exact fun n => ae_of_all _ fun x => f.apply_le_edist_zero (gShift n x)
  · rw [lintegral_const, measure_univ, mul_one]
    exact edist_ne_top 0 f
  · filter_upwards [ae_tendsto_shiftMap] with x hx
    have hg : Tendsto (fun n => gShift n x) atTop (𝓝 (gId x)) :=
      (tendsto_const_nhds (x := x)).prodMk_nhds hx
    exact (ENNReal.continuous_coe.continuousAt.comp
      f.continuous.continuousAt).tendsto.comp hg

/-- Geometric weights summing to `1` in `ℝ≥0∞` and `ℝ`. -/
lemma tsum_half_pow_ennreal : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
  rw [ENNReal.tsum_geometric_add_one]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_ofNat (n := 2),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_sub]
    norm_num
  rw [hsub, inv_inv]
  exact ENNReal.inv_mul_cancel (NeZero.ne 2) (by norm_num)

lemma summable_half_pow_real : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) := by
  have h := summable_geometric_two.mul_left (2 : ℝ)⁻¹
  simp_rw [one_div, ← pow_succ'] at h
  exact h

lemma tsum_half_pow_real : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)) = 1 := by
  have h := summable_geometric_two.hasSum.mul_left (2 : ℝ)⁻¹
  have h_eq : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) = fun k : ℕ => (2 : ℝ)⁻¹ * ((1 : ℝ) / 2) ^ k := by
    ext k
    rw [pow_succ', one_div]
  rw [h_eq, h.tsum_eq, tsum_geometric_two]
  norm_num

/-- Countable convex mixture of probability measures with weights `2^(-(k+1))`. -/
noncomputable def mixMeasure (p : ℕ → ProbabilityMeasure (X × X)) : Measure (X × X) :=
  Measure.sum (fun k => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • (p k : Measure (X × X)))

lemma isProbabilityMeasure_mix (p : ℕ → ProbabilityMeasure (X × X)) :
    IsProbabilityMeasure (mixMeasure p) := by
  refine ⟨?_⟩
  rw [mixMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact tsum_half_pow_ennreal

noncomputable def mix (p : ℕ → ProbabilityMeasure (X × X)) : ProbabilityMeasure (X × X) :=
  ⟨mixMeasure p, isProbabilityMeasure_mix p⟩

lemma mix_mem_couplings {p : ℕ → ProbabilityMeasure (X × X)}
    (hp : ∀ k, p k ∈ OMA.S_mo_450876.couplings muProb muProb) :
    mix p ∈ OMA.S_mo_450876.couplings muProb muProb := by
  constructor
  · ext1 s hs
    rw [Measure.map_apply measurable_fst hs,
      show (mix p : Measure (X × X)) = mixMeasure p from rfl, mixMeasure,
      Measure.sum_apply _ (measurable_fst hs)]
    have hterm : ∀ k, (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • (p k : Measure (X × X))) (Prod.fst ⁻¹' s) =
        ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) * (mu0 s) := by
      intro k
      rw [Measure.smul_apply, smul_eq_mul, ← Measure.map_apply measurable_fst hs, (hp k).1]
      rfl
    simp_rw [hterm, ENNReal.tsum_mul_right, tsum_half_pow_ennreal, one_mul]
    rfl
  · ext1 s hs
    rw [Measure.map_apply measurable_snd hs,
      show (mix p : Measure (X × X)) = mixMeasure p from rfl, mixMeasure,
      Measure.sum_apply _ (measurable_snd hs)]
    have hterm : ∀ k, (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • (p k : Measure (X × X))) (Prod.snd ⁻¹' s) =
        ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) * (mu0 s) := by
      intro k
      rw [Measure.smul_apply, smul_eq_mul, ← Measure.map_apply measurable_snd hs, (hp k).2]
      rfl
    simp_rw [hterm, ENNReal.tsum_mul_right, tsum_half_pow_ennreal, one_mul]
    rfl

lemma mix_diag (p : ℕ → ProbabilityMeasure (X × X)) :
    (mix p : Measure (X × X)) diagSet =
      ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) * (p k : Measure (X × X)) diagSet := by
  rw [show (mix p : Measure (X × X)) = mixMeasure p from rfl, mixMeasure,
    Measure.sum_apply _ isClosed_diagSet.measurableSet]
  rfl

lemma integral_mix (p : ℕ → ProbabilityMeasure (X × X)) (f : (X × X) →ᵇ ℝ) :
    ∫ x, f x ∂(mix p : Measure (X × X)) =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * ∫ x, f x ∂(p k : Measure (X × X)) := by
  have hint : Integrable f (mixMeasure p) := f.integrable (mix p : Measure (X × X))
  rw [show (mix p : Measure (X × X)) = mixMeasure p from rfl, mixMeasure, integral_sum_measure hint]
  refine tsum_congr fun k => ?_
  rw [integral_smul_measure]
  have hcoe : ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)).toReal = (2 : ℝ)⁻¹ ^ (k + 1) := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [hcoe, smul_eq_mul]

/-- Pure `ℝ`-sequence bounds for geometric mixtures, avoiding measure unfolding during `whnf`. -/
lemma summable_half_pow_mul (u : ℕ → ℝ) (M : ℝ) (hu : ∀ k, ‖u k‖ ≤ M) :
    Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * u k) := by
  refine Summable.of_norm_bounded (summable_half_pow_real.mul_right M) (fun k => ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hu k) (by positivity)

lemma norm_tsum_half_pow_sub_le (u v : ℕ → ℝ) (M C : ℝ)
    (hu : ∀ k, ‖u k‖ ≤ M) (hv : ∀ k, ‖v k‖ ≤ M) (hC : ∀ k, ‖u k - v k‖ ≤ C) :
    ‖(∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * u k) - (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * v k)‖ ≤ C := by
  have h1 : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * u k) := summable_half_pow_mul u M hu
  have h2 : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * v k) := summable_half_pow_mul v M hv
  rw [← h1.tsum_sub h2]
  have hsub : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * (u k - v k)) :=
    (h1.sub h2).congr fun k => (mul_sub _ _ _).symm
  have heq : (∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) * u k - (2 : ℝ)⁻¹ ^ (k + 1) * v k)) =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * (u k - v k) :=
    tsum_congr fun k => (mul_sub _ _ _).symm
  rw [heq]
  have hbd : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * C) :=
    summable_half_pow_real.mul_right C
  have hsub_norm : Summable (fun k : ℕ => ‖(2 : ℝ)⁻¹ ^ (k + 1) * (u k - v k)‖) := hsub.norm
  refine (norm_tsum_le_tsum_norm hsub_norm).trans ?_
  refine (Summable.tsum_le_tsum (fun k => ?_) hsub_norm hbd).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC k) (by positivity)
  · rw [tsum_mul_right, tsum_half_pow_real, one_mul]

lemma norm_tsum_half_pow_sub_tail_le (u v : ℕ → ℝ) (M : ℝ)
    (hu : ∀ k, ‖u k‖ ≤ M) (hv : ∀ k, ‖v k‖ ≤ M) (N : ℕ) (hagree : ∀ k < N, u k = v k) :
    ‖(∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * u k) - (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * v k)‖ ≤
      (2 * M) * (2 : ℝ)⁻¹ ^ N := by
  have h1 : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * u k) := summable_half_pow_mul u M hu
  have h2 : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * v k) := summable_half_pow_mul v M hv
  rw [← h1.tsum_sub h2]
  have hsub : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * (u k - v k)) :=
    (h1.sub h2).congr fun k => (mul_sub _ _ _).symm
  have heq : (∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) * u k - (2 : ℝ)⁻¹ ^ (k + 1) * v k)) =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * (u k - v k) :=
    tsum_congr fun k => (mul_sub _ _ _).symm
  rw [heq, ← hsub.sum_add_tsum_nat_add N]
  have hhead : (∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) * (u k - v k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hagree k (Finset.mem_range.mp hk), sub_self, mul_zero]
  rw [hhead, zero_add]
  have htail_bd : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + N + 1) * (2 * M)) := by
    have h_eq' : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + N + 1) * (2 * M)) =
        fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * ((2 : ℝ)⁻¹ ^ N * (2 * M)) := by
      ext k
      rw [show k + N + 1 = (k + 1) + N by omega, pow_add]
      ring
    rw [h_eq']
    exact summable_half_pow_real.mul_right _
  have htail_norm : Summable (fun k : ℕ => ‖(2 : ℝ)⁻¹ ^ (k + N + 1) * (u (k + N) - v (k + N))‖) :=
    (hsub.comp_injective (add_left_injective N)).norm
  refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
  refine (Summable.tsum_le_tsum (fun k => ?_) htail_norm htail_bd).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖u (k + N) - v (k + N)‖ ≤ ‖u (k + N)‖ + ‖v (k + N)‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hu (k + N)) (hv (k + N))
      _ = 2 * M := (two_mul M).symm
  · have h_eq' : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + N + 1) * (2 * M)) =
        fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * ((2 : ℝ)⁻¹ ^ N * (2 * M)) := by
      ext k
      rw [show k + N + 1 = (k + 1) + N by omega, pow_add]
      ring
    rw [h_eq', tsum_mul_right, tsum_half_pow_real, one_mul, mul_comm]

lemma dist_integral_mix_le (p1 p2 : ℕ → ProbabilityMeasure (X × X)) (f : (X × X) →ᵇ ℝ)
    (C : ℝ) (hC : ∀ k, ‖∫ x, f x ∂(p1 k : Measure (X × X)) - ∫ x, f x ∂(p2 k : Measure (X × X))‖ ≤ C) :
    ‖∫ x, f x ∂(mix p1 : Measure (X × X)) - ∫ x, f x ∂(mix p2 : Measure (X × X))‖ ≤ C := by
  rw [integral_mix p1 f, integral_mix p2 f]
  exact norm_tsum_half_pow_sub_le
    (fun k => ∫ x, f x ∂(p1 k : Measure (X × X)))
    (fun k => ∫ x, f x ∂(p2 k : Measure (X × X)))
    ‖f‖ C (fun k => f.norm_integral_le_norm _) (fun k => f.norm_integral_le_norm _) hC

lemma dist_integral_mix_eq_tail_le (p1 p2 : ℕ → ProbabilityMeasure (X × X)) (f : (X × X) →ᵇ ℝ)
    (N : ℕ) (hagree : ∀ k < N, p1 k = p2 k) :
    ‖∫ x, f x ∂(mix p1 : Measure (X × X)) - ∫ x, f x ∂(mix p2 : Measure (X × X))‖ ≤
      (2 * ‖f‖) * (2 : ℝ)⁻¹ ^ N := by
  rw [integral_mix p1 f, integral_mix p2 f]
  exact norm_tsum_half_pow_sub_tail_le
    (fun k => ∫ x, f x ∂(p1 k : Measure (X × X)))
    (fun k => ∫ x, f x ∂(p2 k : Measure (X × X)))
    ‖f‖ (fun k => f.norm_integral_le_norm _) (fun k => f.norm_integral_le_norm _)
    N (fun k hk => by rw [hagree k hk])

/-- The continuous map `psi : (ℕ → ℕ) → couplings μ μ`. -/
noncomputable def psi (a : ℕ → ℕ) : ProbabilityMeasure (X × X) :=
  mix (fun k => piShift (a k))

lemma psi_mem_couplings (a : ℕ → ℕ) :
    psi a ∈ OMA.S_mo_450876.couplings muProb muProb :=
  mix_mem_couplings (fun k => piShift_mem_couplings (a k))

lemma continuous_psi_prod : Continuous psi := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < 2 * ‖f‖ + 1 := by
    have := norm_nonneg f
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hN_mul : (2 * ‖f‖ + 1) * (2 : ℝ)⁻¹ ^ N < ε := (lt_div_iff₀' hC).mp hN
  have hU_open : IsOpen {b : ℕ → ℕ | ∀ k ∈ Finset.range N, b k = a k} := by
    have hset : {b : ℕ → ℕ | ∀ k ∈ Finset.range N, b k = a k} =
        ⋂ k ∈ Finset.range N, (fun b : ℕ → ℕ => b k) ⁻¹' {a k} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rw [hset]
    exact Finset.finite_toSet (Finset.range N) |>.isOpen_biInter fun k _ =>
      (isOpen_discrete {a k}).preimage (continuous_apply k)
  refine Filter.mem_of_superset (hU_open.mem_nhds fun k _ => rfl) fun b hb => ?_
  dsimp only [Set.mem_ofPred_eq]
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  have hle := dist_integral_mix_eq_tail_le (fun k => piShift (b k)) (fun k => piShift (a k)) f N
    (fun k hk => congrArg piShift (hb k (Finset.mem_range.mpr hk)))
  refine hle.trans_lt ?_
  calc
    (2 * ‖f‖) * (2 : ℝ)⁻¹ ^ N
      ≤ (2 * ‖f‖ + 1) * (2 : ℝ)⁻¹ ^ N :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ < ε := hN_mul

lemma tendsto_mix_tail (N : ℕ) (a : ℕ → ℕ) :
    Tendsto (fun n => mix (fun k => if k < N then piShift (a k) else piShift n)) atTop
      (𝓝 (mix (fun k => if k < N then piShift (a k) else piId))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hlim : Tendsto (fun n => ∫ x, f x ∂(piShift n : Measure (X × X))) atTop
      (𝓝 (∫ x, f x ∂(piId : Measure (X × X)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_piShift_prod f
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hlim ε hε
  refine ⟨M, fun n hn => ?_⟩
  have hMn := hM n hn
  rw [Real.dist_eq, ← Real.norm_eq_abs] at hMn ⊢
  refine (dist_integral_mix_le
    (fun k => if k < N then piShift (a k) else piShift n)
    (fun k => if k < N then piShift (a k) else piId) f
    ‖∫ x, f x ∂(piShift n : Measure (X × X)) - ∫ x, f x ∂(piId : Measure (X × X))‖
    fun k => ?_).trans_lt hMn
  by_cases hk : k < N
  · rw [if_pos hk, if_pos hk, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [if_neg hk, if_neg hk]

/-- Recursive cylinder sequence helper for Baire-free diagonalization. -/
private def cylSeq (step : ℕ → ℕ → (ℕ → ℕ) → ℕ × (ℕ → ℕ)) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (0, fun _ => 0)
  | n + 1 =>
    let prev := cylSeq step n
    step n prev.1 prev.2

/-- Baire-free inductive cylinder diagonalization. -/
lemma no_sigma_of_closed_and_nocyl (F : ℕ → Set (ℕ → ℕ))
    (hF_closed : ∀ m, IsClosed (F m))
    (hF_union : (⋃ m, F m) = Set.univ)
    (hF_no_cyl : ∀ (m N : ℕ) (a : ℕ → ℕ),
      ∃ b : ℕ → ℕ, (∀ k < N, b k = a k) ∧ b ∉ F m) : False := by
  have h_step_cyl : ∀ (m N : ℕ) (a : ℕ → ℕ),
      ∃ (M : ℕ) (b : ℕ → ℕ), N < M ∧ (∀ k < N, b k = a k) ∧
        (∀ c : ℕ → ℕ, (∀ k < M, c k = b k) → c ∉ F m) := by
    intro m N a
    obtain ⟨b, hb_eq, hb_not⟩ := hF_no_cyl m N a
    have hopen : IsOpen (F m)ᶜ := (hF_closed m).isOpen_compl
    obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp hopen b hb_not
    let M : ℕ := max (N + 1) (I.sup id + 1)
    refine ⟨M, b, lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _), hb_eq, fun c hc hcF => ?_⟩
    apply hIsub _ hcF
    intro k hk
    have hkM : k < M := lt_of_le_of_lt (Finset.le_sup (f := id) hk)
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    rw [hc k hkM]
    exact (hu k hk).2
  let step : ℕ → ℕ → (ℕ → ℕ) → ℕ × (ℕ → ℕ) := fun m N a =>
    let h := h_step_cyl m N a
    (h.choose, h.choose_spec.choose)
  let seq := cylSeq step
  have hN_lt : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n =>
    (h_step_cyl n (seq n).1 (seq n).2).choose_spec.choose_spec.1
  have h_le_N : ∀ n, n ≤ (seq n).1 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hN_lt n))
  have hv_agree_succ : ∀ n k, k < (seq n).1 → (seq (n + 1)).2 k = (seq n).2 k :=
    fun n k hk => (h_step_cyl n (seq n).1 (seq n).2).choose_spec.choose_spec.2.1 k hk
  have hv_agree_add : ∀ n d k, k < (seq n).1 → (seq (n + d)).2 k = (seq n).2 k := by
    intro n d k hk
    induction d with
    | zero => rfl
    | succ d ih =>
      have h_le : (seq n).1 ≤ (seq (n + d)).1 := by
        clear ih
        induction d with
        | zero => exact le_rfl
        | succ d ihd => exact le_trans ihd (Nat.le_of_lt (hN_lt (n + d)))
      rw [← Nat.add_assoc, hv_agree_succ (n + d) k (lt_of_lt_of_le hk h_le), ih]
  have hv_avoid : ∀ n c, (∀ k < (seq (n + 1)).1, c k = (seq (n + 1)).2 k) → c ∉ F n :=
    fun n => (h_step_cyl n (seq n).1 (seq n).2).choose_spec.choose_spec.2.2
  let a_star : ℕ → ℕ := fun k => (seq (k + 1)).2 k
  have ha_not : ∀ n, a_star ∉ F n := by
    intro n
    refine hv_avoid n a_star fun k hk => ?_
    rcases le_or_gt (k + 1) (n + 1) with hkn | hnk
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
      have h_lt : k < (seq (k + 1)).1 := lt_of_lt_of_le (Nat.lt_succ_self k) (h_le_N (k + 1))
      have h_eq := hv_agree_add (k + 1) d k h_lt
      rw [← hd] at h_eq
      exact h_eq.symm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hnk)
      have h_eq := hv_agree_add (n + 1) d k hk
      rw [← hd] at h_eq
      exact h_eq
  have ha_univ : a_star ∈ (⋃ m, F m) := by
    rw [hF_union]
    exact Set.mem_univ a_star
  rcases Set.mem_iUnion.mp ha_univ with ⟨m, hm⟩
  exact ha_not m hm

/-- No-cylinder lemma using `τ'`-compactness and weak-topology bridges. -/
lemma no_cyl_of_compact_and_bridges
    (τP' : TopologicalSpace (ProbabilityMeasure (X × X)))
    (hid : @Continuous (ProbabilityMeasure (X × X)) (ProbabilityMeasure (X × X))
      τP' (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance) id)
    (hdiag : @Continuous (ProbabilityMeasure (X × X)) ℝ≥0∞
      τP' inferInstance (fun π => (π : Measure (X × X)) diagSet))
    (S : Set (ProbabilityMeasure (X × X)))
    (hS : @IsCompact (ProbabilityMeasure (X × X)) τP' S) :
    ∀ (N : ℕ) (a : ℕ → ℕ), ∃ b : ℕ → ℕ, (∀ k < N, b k = a k) ∧ psi b ∉ S := by
  intro N a
  by_contra h_all
  push Not at h_all
  let bSeq : ℕ → (ℕ → ℕ) := fun n k => if k < N then a k else n
  let σ : ℕ → ProbabilityMeasure (X × X) := fun n => psi (bSeq n)
  have hσ_mem : ∀ n, σ n ∈ S := fun n =>
    h_all (bSeq n) fun k hk => if_pos hk
  have h_le_P : Filter.map σ Filter.atTop ≤ Filter.principal S := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall hσ_mem
  obtain ⟨σ_star, _, hclust⟩ :=
    @IsCompact.exists_mapClusterPt _ τP' S ℕ hS Filter.atTop _ σ h_le_P
  let limSeq : ℕ → ProbabilityMeasure (X × X) :=
    fun k => if k < N then piShift (a k) else piId
  let σ_lim : ProbabilityMeasure (X × X) := mix limSeq
  have h_tend_prod : @Filter.Tendsto ℕ (ProbabilityMeasure (X × X)) σ Filter.atTop
      (@nhds (ProbabilityMeasure (X × X))
        (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance)
        σ_lim) := by
    have hfn : σ = fun n => mix (fun k => if k < N then piShift (a k) else piShift n) := by
      funext n
      change mix (fun k => piShift (if k < N then a k else n)) =
        mix (fun k => if k < N then piShift (a k) else piShift n)
      congr 1
      funext k
      exact apply_ite piShift (k < N) (a k) n
    rw [hfn]
    exact tendsto_mix_tail N a
  have hclust_prod : (@nhds (ProbabilityMeasure (X × X))
      (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance)
      σ_star ⊓ Filter.map σ Filter.atTop).NeBot :=
    (@ClusterPt.neBot _ τP' _ _ hclust).mono
      (inf_le_inf_right _
        (@Continuous.tendsto _ _ τP'
          (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance)
          id hid σ_star))
  have h_eq : σ_star = σ_lim :=
    @tendsto_nhds_unique' _ _
      (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance)
      (@ProbabilityMeasure.t2Space (X × X) inferInstance instTopologicalSpaceProd inferInstance inferInstance)
      id
      (@nhds (ProbabilityMeasure (X × X))
        (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance)
        σ_star ⊓ Filter.map σ Filter.atTop)
      σ_star σ_lim hclust_prod
      (Filter.tendsto_inf_left (Filter.tendsto_id :
        @Filter.Tendsto _ _ id
          (@nhds (ProbabilityMeasure (X × X))
            (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance)
            σ_star)
          (@nhds (ProbabilityMeasure (X × X))
            (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance)
            σ_star)))
      (inf_le_right.trans h_tend_prod)
  have hclust_diag : MapClusterPt ((σ_star : Measure (X × X)) diagSet) Filter.atTop
      (fun n => (σ n : Measure (X × X)) diagSet) :=
    hclust.tendsto_comp (hdiag.tendsto σ_star)
  have h_zero_seq : (fun n => (σ n : Measure (X × X)) diagSet) = fun _ => 0 := by
    ext n
    rw [show (σ n : Measure (X × X)) diagSet = (psi (bSeq n) : Measure (X × X)) diagSet from rfl,
      psi, mix_diag]
    have hterm : ∀ k, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) *
        (piShift (bSeq n k) : Measure (X × X)) diagSet = 0 := fun k => by
      rw [piShift_diag, mul_zero]
    simp_rw [hterm, tsum_zero]
  have h_tend_zero : Filter.Tendsto (fun n => (σ n : Measure (X × X)) diagSet) Filter.atTop (𝓝 0) := by
    rw [h_zero_seq]
    exact tendsto_const_nhds
  have h_star_zero : (σ_star : Measure (X × X)) diagSet = 0 :=
    tendsto_nhds_unique' hclust_diag.neBot
      (Filter.tendsto_inf_left Filter.tendsto_id)
      (inf_le_right.trans h_tend_zero)
  have h_lim_pos : (2 : ℝ≥0∞)⁻¹ ^ (N + 1) ≤ (σ_lim : Measure (X × X)) diagSet := by
    rw [show (σ_lim : Measure (X × X)) diagSet = (mix limSeq : Measure (X × X)) diagSet from rfl,
      mix_diag]
    have hN_term : (2 : ℝ≥0∞)⁻¹ ^ (N + 1) =
        (2 : ℝ≥0∞)⁻¹ ^ (N + 1) * (limSeq N : Measure (X × X)) diagSet := by
      have hN_eq : limSeq N = piId := if_neg (lt_irrefl N)
      rw [hN_eq, piId_diag, mul_one]
    rw [hN_term]
    exact ENNReal.le_tsum N
  rw [← h_eq, h_star_zero] at h_lim_pos
  have h_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (N + 1) :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
  exact (lt_of_lt_of_le h_pos h_lim_pos).false

/-- Isolated continuity lemma for `π ↦ π(diagSet)` under `τ'`, keeping `let` local to `τ'`. -/
private lemma hdiag_of_tauPrime
    (τ' : TopologicalSpace (X × X))
    (hborel : @BorelSpace (X × X) τ' inferInstance)
    (hD_clopen : @IsClopen (X × X) τ' diagSet) :
    @Continuous (ProbabilityMeasure (X × X)) ℝ≥0∞
      (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance τ'
        (@BorelSpace.opensMeasurable (X × X) τ' inferInstance hborel))
      inferInstance (fun π => (π : Measure (X × X)) diagSet) := by
  classical
  have hD_meas : MeasurableSet diagSet := measurableSet_diagSet
  have hopen_meas : @OpensMeasurableSpace (X × X) τ' inferInstance :=
    @BorelSpace.opensMeasurable (X × X) τ' inferInstance hborel
  have hcont_ind : @Continuous (X × X) ℝ≥0 τ' inferInstance
      (fun p : X × X => if p ∈ diagSet then (1 : ℝ≥0) else 0) := by
    rw [@continuous_iff_isClosed (X × X) ℝ≥0 τ' inferInstance]
    intro s _
    by_cases h1 : (1 : ℝ≥0) ∈ s <;> by_cases h0 : (0 : ℝ≥0) ∈ s
    · have hpre : (fun p : X × X => if p ∈ diagSet then (1 : ℝ≥0) else 0) ⁻¹' s = Set.univ := by
        ext p
        by_cases hp : p ∈ diagSet
        · rw [Set.mem_preimage, if_pos hp]
          exact iff_of_true h1 trivial
        · rw [Set.mem_preimage, if_neg hp]
          exact iff_of_true h0 trivial
      rw [hpre]
      exact @isClosed_univ _ τ'
    · have hpre : (fun p : X × X => if p ∈ diagSet then (1 : ℝ≥0) else 0) ⁻¹' s = diagSet := by
        ext p
        by_cases hp : p ∈ diagSet
        · rw [Set.mem_preimage, if_pos hp]
          exact iff_of_true h1 hp
        · rw [Set.mem_preimage, if_neg hp]
          exact iff_of_false h0 hp
      rw [hpre]
      exact hD_clopen.1
    · have hpre : (fun p : X × X => if p ∈ diagSet then (1 : ℝ≥0) else 0) ⁻¹' s = diagSetᶜ := by
        ext p
        by_cases hp : p ∈ diagSet
        · rw [Set.mem_preimage, if_pos hp]
          exact iff_of_false h1 (not_not.mpr hp)
        · rw [Set.mem_preimage, if_neg hp]
          exact iff_of_true h0 hp
      rw [hpre]
      exact @IsOpen.isClosed_compl _ τ' _ hD_clopen.2
    · have hpre : (fun p : X × X => if p ∈ diagSet then (1 : ℝ≥0) else 0) ⁻¹' s = ∅ := by
        ext p
        by_cases hp : p ∈ diagSet
        · rw [Set.mem_preimage, if_pos hp]
          exact iff_of_false h1 id
        · rw [Set.mem_preimage, if_neg hp]
          exact iff_of_false h0 id
      rw [hpre]
      exact @isClosed_empty _ τ'
  have hbd : ∀ p q : X × X,
      dist (if p ∈ diagSet then (1 : ℝ≥0) else 0) (if q ∈ diagSet then (1 : ℝ≥0) else 0) ≤ 1 := by
    intro p q
    rw [NNReal.dist_eq]
    split_ifs <;> norm_num
  let diagInd : @BoundedContinuousFunction (X × X) ℝ≥0 τ' inferInstance :=
    @BoundedContinuousFunction.mk (X × X) ℝ≥0 τ' inferInstance
      (@ContinuousMap.mk (X × X) ℝ≥0 τ' inferInstance
        (fun p => if p ∈ diagSet then 1 else 0) hcont_ind)
      ⟨1, hbd⟩
  have hlint := @ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (X × X)
    τ' inferInstance hopen_meas diagInd
  have h_eq_fn :
      (fun π : ProbabilityMeasure (X × X) => ∫⁻ p, (diagInd p : ℝ≥0∞) ∂(π : Measure (X × X))) =
      fun (π : ProbabilityMeasure (X × X)) => (π : Measure (X × X)) diagSet := by
    funext π
    have hfun : (fun p : X × X => (diagInd p : ℝ≥0∞)) = diagSet.indicator 1 := by
      ext p
      by_cases hp : p ∈ diagSet
      · change ((if p ∈ diagSet then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ≥0∞) = _
        rw [if_pos hp, Set.indicator_of_mem hp]
        rfl
      · change ((if p ∈ diagSet then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ≥0∞) = _
        rw [if_neg hp, Set.indicator_of_notMem hp]
        rfl
    rw [hfun, lintegral_indicator_one hD_meas]
  rw [← h_eq_fn]
  exact hlint

/-- Existence of the refined Polish topology `τ'` on `X × X` and its induced consequences on
compact subsets of `ProbabilityMeasure (X × X)`. -/
lemma exists_tauPrime :
    ∃ (τ' : TopologicalSpace (X × X))
      (_ : τ' ≤ instTopologicalSpaceProd)
      (_ : @PolishSpace (X × X) τ')
      (hborel : @BorelSpace (X × X) τ' inferInstance),
      (∀ S : Set (ProbabilityMeasure (X × X)),
        @IsCompact (ProbabilityMeasure (X × X))
          (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance τ'
            (@BorelSpace.opensMeasurable (X × X) τ' inferInstance hborel)) S →
        @IsClosed (ProbabilityMeasure (X × X))
          (@ProbabilityMeasure.instTopologicalSpace (X × X) Prod.instMeasurableSpace
            instTopologicalSpaceProd inferInstance) S) ∧
      (∀ S : Set (ProbabilityMeasure (X × X)),
        @IsCompact (ProbabilityMeasure (X × X))
          (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance τ'
            (@BorelSpace.opensMeasurable (X × X) τ' inferInstance hborel)) S →
        ∀ (N : ℕ) (a : ℕ → ℕ), ∃ b : ℕ → ℕ, (∀ k < N, b k = a k) ∧ psi b ∉ S) := by
  classical
  have hX_polish : PolishSpace X := isClosed_unitIntervalSet.polishSpace
  have hXX_polish : PolishSpace (X × X) := inferInstance
  have hD_closed : IsClosed diagSet := isClosed_diagSet
  have hD_meas : MeasurableSet diagSet := hD_closed.measurableSet
  have hD_polish : PolishSpace diagSet := hD_closed.polishSpace
  have hDc_polish : PolishSpace ↥diagSetᶜ := hD_closed.isOpen_compl.polishSpace
  let f : diagSet ⊕ ↥diagSetᶜ ≃ X × X := Equiv.Set.sumCompl diagSet
  have hle : TopologicalSpace.coinduced f instTopologicalSpaceSum ≤ instTopologicalSpaceProd := by
    simp only [instTopologicalSpaceSum, coinduced_sup, coinduced_compose, sup_le_iff,
      ← continuous_iff_coinduced_le]
    exact ⟨continuous_subtype_val, continuous_subtype_val⟩
  have hpolish : @PolishSpace (X × X) (TopologicalSpace.coinduced f instTopologicalSpaceSum) := by
    rw [← f.induced_symm]
    exact f.symm.polishSpace_induced
  have hD_clopen : @IsClopen (X × X) (TopologicalSpace.coinduced f instTopologicalSpaceSum) diagSet := by
    refine ⟨hD_closed.mono hle, ?_⟩
    rw [isOpen_coinduced, isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have hpre : (f ∘ Sum.inl) ⁻¹' diagSet = Set.univ := by
        ext ⟨p, hp⟩
        exact iff_of_true hp trivial
      rw [← Set.preimage_comp, hpre]
      exact isOpen_univ
    · have hpre : (f ∘ Sum.inr) ⁻¹' diagSet = ∅ := by
        ext ⟨p, hp⟩
        exact iff_of_false hp id
      rw [← Set.preimage_comp, hpre]
      exact isOpen_empty
  have hborel : @BorelSpace (X × X) (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance := by
    have h1 : (inferInstance : MeasurableSpace (X × X)) ≤
        @borel (X × X) (TopologicalSpace.coinduced f instTopologicalSpaceSum) := by
      rw [BorelSpace.measurable_eq (α := X × X)]
      exact borel_anti hle
    have h2 : @borel (X × X) (TopologicalSpace.coinduced f instTopologicalSpaceSum) ≤
        (inferInstance : MeasurableSpace (X × X)) := by
      apply MeasurableSpace.generateFrom_le
      intro U hU
      change @IsOpen (X × X) (TopologicalSpace.coinduced f instTopologicalSpaceSum) U at hU
      rw [isOpen_coinduced, isOpen_sum_iff] at hU
      rcases hU with ⟨hU1, hU2⟩
      rw [isOpen_induced_iff] at hU1 hU2
      rcases hU1 with ⟨V1, hV1_open, hV1_eq⟩
      rcases hU2 with ⟨V2, hV2_open, hV2_eq⟩
      have hU_eq : U = (V1 ∩ diagSet) ∪ (V2 ∩ diagSetᶜ) := by
        ext p
        by_cases hp : p ∈ diagSet
        · have hv := Set.ext_iff.mp hV1_eq ⟨p, hp⟩
          simp only [Set.mem_preimage] at hv
          constructor
          · intro hpU
            exact Or.inl ⟨hv.mpr hpU, hp⟩
          · rintro (⟨hpV1, _⟩ | ⟨_, hpc⟩)
            · exact hv.mp hpV1
            · exact (hpc hp).elim
        · have hv := Set.ext_iff.mp hV2_eq ⟨p, hp⟩
          simp only [Set.mem_preimage] at hv
          constructor
          · intro hpU
            exact Or.inr ⟨hv.mpr hpU, hp⟩
          · rintro (⟨_, hpd⟩ | ⟨hpV2, _⟩)
            · exact (hp hpd).elim
            · exact hv.mp hpV2
      rw [hU_eq]
      exact (hV1_open.measurableSet.inter hD_meas).union (hV2_open.measurableSet.inter hD_meas.compl)
    exact @BorelSpace.mk (X × X) (TopologicalSpace.coinduced f instTopologicalSpaceSum)
      inferInstance (le_antisymm h1 h2)
  have hopen_meas : @OpensMeasurableSpace (X × X)
      (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance :=
    @BorelSpace.opensMeasurable (X × X)
      (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance hborel
  have hid : @Continuous (ProbabilityMeasure (X × X)) (ProbabilityMeasure (X × X))
      (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance
        (TopologicalSpace.coinduced f instTopologicalSpaceSum) hopen_meas)
      (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance)
      id := by
    rw [@ProbabilityMeasure.continuous_iff_forall_continuous_integral (X × X)
      inferInstance instTopologicalSpaceProd inferInstance
      (ProbabilityMeasure (X × X))
      (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance
        (TopologicalSpace.coinduced f instTopologicalSpaceSum) hopen_meas) id]
    intro g
    have hg_cont : @Continuous (X × X) ℝ
        (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance g :=
      @Continuous.comp (X × X) (X × X) ℝ
        (TopologicalSpace.coinduced f instTopologicalSpaceSum) instTopologicalSpaceProd inferInstance
        id g (@BoundedContinuousFunction.continuous (X × X) ℝ instTopologicalSpaceProd inferInstance g)
        (continuous_id_of_le hle)
    let g' : @BoundedContinuousFunction (X × X) ℝ
        (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance :=
      @BoundedContinuousFunction.mk (X × X) ℝ
        (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance
        (@ContinuousMap.mk (X × X) ℝ
          (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance
          g hg_cont)
        g.map_bounded'
    exact @ProbabilityMeasure.continuous_integral_boundedContinuousFunction (X × X)
      (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance hopen_meas g'
  have hdiag : @Continuous (ProbabilityMeasure (X × X)) ℝ≥0∞
      (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance
        (TopologicalSpace.coinduced f instTopologicalSpaceSum) hopen_meas)
      inferInstance (fun π => (π : Measure (X × X)) diagSet) :=
    hdiag_of_tauPrime (TopologicalSpace.coinduced f instTopologicalSpaceSum) hborel hD_clopen
  refine ⟨TopologicalSpace.coinduced f instTopologicalSpaceSum, hle, hpolish, hborel, ?_, ?_⟩
  · intro S hS
    have hcomp : IsCompact (id '' S) :=
      @IsCompact.image _ _
        (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance
          (TopologicalSpace.coinduced f instTopologicalSpaceSum)
          (@BorelSpace.opensMeasurable (X × X)
            (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance hborel))
        (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance instTopologicalSpaceProd inferInstance)
        S id hS hid
    rw [Set.image_id] at hcomp
    exact @IsCompact.isClosed (ProbabilityMeasure (X × X))
      (@ProbabilityMeasure.instTopologicalSpace (X × X) Prod.instMeasurableSpace
        instTopologicalSpaceProd inferInstance)
      (@ProbabilityMeasure.t2Space (X × X) inferInstance instTopologicalSpaceProd inferInstance inferInstance)
      S hcomp
  · intro S hS N a
    exact no_cyl_of_compact_and_bridges
      (@ProbabilityMeasure.instTopologicalSpace (X × X) inferInstance
        (TopologicalSpace.coinduced f instTopologicalSpaceSum)
        (@BorelSpace.opensMeasurable (X × X)
          (TopologicalSpace.coinduced f instTopologicalSpaceSum) inferInstance hborel))
      hid hdiag S hS N a

lemma isClosed_preimage_psi (S : Set (ProbabilityMeasure (X × X)))
    (hS : @IsClosed (ProbabilityMeasure (X × X))
      (@ProbabilityMeasure.instTopologicalSpace (X × X) Prod.instMeasurableSpace
        instTopologicalSpaceProd inferInstance) S) :
    IsClosed (psi ⁻¹' S) :=
  hS.preimage continuous_psi_prod

end DisproofMO450876

/-- Disproof of the target statement. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450876.main) := by
  intro hmain
  obtain ⟨τ', _, hpolish, hborel, hK_closed_of_comp, hK_nocyl_of_comp⟩ :=
    DisproofMO450876.exists_tauPrime
  have hsigma := hmain DisproofMO450876.unitIntervalSet DisproofMO450876.unitIntervalSet
    DisproofMO450876.isClosed_unitIntervalSet DisproofMO450876.isClosed_unitIntervalSet
    τ' (le_refl τ') hpolish hborel DisproofMO450876.muProb DisproofMO450876.muProb
  rcases hsigma with ⟨K, hK_comp, hK_union⟩
  refine DisproofMO450876.no_sigma_of_closed_and_nocyl (fun m => DisproofMO450876.psi ⁻¹' K m)
    (fun m => DisproofMO450876.isClosed_preimage_psi (K m) (hK_closed_of_comp (K m) (hK_comp m)))
    ?_ (fun m => hK_nocyl_of_comp (K m) (hK_comp m))
  ext a
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
  have ha : DisproofMO450876.psi a ∈
      OMA.S_mo_450876.couplings DisproofMO450876.muProb DisproofMO450876.muProb :=
    DisproofMO450876.psi_mem_couplings a
  rw [hK_union] at ha
  exact Set.mem_iUnion.mp ha
