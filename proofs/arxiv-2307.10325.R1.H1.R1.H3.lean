import OMAReductions.R_arxiv_2307_10325_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.FiniteDimensionalLaws

-- Extracted from the Brownian transport proof at github.com/artnoage/brownian-transport v1.0.

-- Torus/Brownian.lean
namespace SharpTorus
open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
def dyadicTime (p : ℕ × ℕ) : ℝ≥0 :=
  (p.2 : ℝ≥0) / (2 : ℝ≥0) ^ p.1
def dyadicFloor (n : ℕ) (t : ℝ≥0) : ℕ × ℕ :=
  (n, Nat.floor ((2 : ℝ) ^ n * (t : ℝ)))
lemma measurable_dyadicFloor (n : ℕ) : Measurable (dyadicFloor n) := by
  refine Measurable.prodMk measurable_const ?_
  exact Nat.measurable_floor.comp (measurable_const.mul NNReal.continuous_coe.measurable)
lemma coe_dyadicTime_dyadicFloor (n : ℕ) (t : ℝ≥0) :
    ((dyadicTime (dyadicFloor n t) : ℝ≥0) : ℝ) =
      (Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) : ℝ) / (2 : ℝ) ^ n := by
  simp [dyadicTime, dyadicFloor]
lemma dyadicTime_dyadicFloor_le (n : ℕ) (t : ℝ≥0) :
    ((dyadicTime (dyadicFloor n t) : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
  rw [coe_dyadicTime_dyadicFloor]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hpos]
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ) := by positivity
  simpa [mul_comm] using Nat.floor_le hnonneg
lemma sub_le_dyadicTime_dyadicFloor (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) - ((1 : ℝ) / 2) ^ n ≤ ((dyadicTime (dyadicFloor n t) : ℝ≥0) : ℝ) := by
  rw [coe_dyadicTime_dyadicFloor]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlt : (2 : ℝ) ^ n * (t : ℝ) < (Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiv : (t : ℝ) < (Nat.floor ((2 : ℝ) ^ n * (t : ℝ)) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by
    have := div_lt_div_of_pos_right hlt hpos
    rw [mul_div_cancel_left₀ _ hpos.ne', add_div] at this
    exact this
  have hpow : ((1 : ℝ) / 2) ^ n = 1 / (2 : ℝ) ^ n := by
    rw [one_div, inv_pow, one_div]
  linarith
lemma tendsto_dyadicTime_dyadicFloor (t : ℝ≥0) :
    Tendsto (fun n => dyadicTime (dyadicFloor n t)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => (t : ℝ) - ((1 : ℝ) / 2) ^ n) (h := fun _ => (t : ℝ)) ?_ tendsto_const_nhds
    (fun n => sub_le_dyadicTime_dyadicFloor n t) (fun n => dyadicTime_dyadicFloor_le n t)
  have hzero : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub hzero
def dyadicRecon (t : ℝ≥0) (f : ℕ × ℕ → ℝ) : ℝ :=
  (limsup (fun n => (f (dyadicFloor n t) : EReal)) atTop).toReal
lemma measurable_dyadicRecon :
    Measurable (fun p : ℝ≥0 × (ℕ × ℕ → ℝ) => dyadicRecon p.1 p.2) := by
  unfold dyadicRecon
  refine Measurable.ereal_toReal (Measurable.limsup fun n => ?_)
  refine measurable_coe_real_ereal.comp ?_
  have heval : Measurable (fun q : (ℕ × ℕ → ℝ) × (ℕ × ℕ) => q.1 q.2) :=
    measurable_from_prod_countable_left fun p => measurable_pi_apply p
  exact heval.comp (measurable_snd.prodMk ((measurable_dyadicFloor n).comp measurable_fst))
lemma dyadicRecon_eq_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    dyadicRecon t (fun p => g (dyadicTime p)) = g t := by
  unfold dyadicRecon
  have hlim : Tendsto (fun n => (g (dyadicTime (dyadicFloor n t)) : EReal)) atTop (𝓝 (g t : EReal)) :=
    (continuous_coe_real_ereal.tendsto (g t)).comp
      ((hg.tendsto t).comp (tendsto_dyadicTime_dyadicFloor t))
  rw [hlim.limsup_eq, EReal.toReal_coe]
abbrev PathCode (d : ℕ) := Vec d × (Fin d → ℕ × ℕ → ℝ)
abbrev SampleCode (d : ℕ) := (ℕ → Vec d) × (ℕ → Fin d → ℕ × ℕ → ℝ)
def codePath {d : ℕ} (c : PathCode d) (t : ℝ) : Vec d :=
  fun j => c.1 j + dyadicRecon t.toNNReal (c.2 j)
lemma measurable_dyadicRecon_comp {α : Type*} [MeasurableSpace α]
    {t : α → ℝ≥0} {f : α → ℕ × ℕ → ℝ} (ht : Measurable t) (hf : Measurable f) :
    Measurable (fun a => dyadicRecon (t a) (f a)) := by
  have h : (fun a => dyadicRecon (t a) (f a)) =
      (fun p : ℝ≥0 × (ℕ × ℕ → ℝ) => dyadicRecon p.1 p.2) ∘ fun a => (t a, f a) := rfl
  rw [h]
  exact measurable_dyadicRecon.comp (ht.prodMk hf)
lemma measurable_codePath {d : ℕ} :
    Measurable (fun p : ℝ × PathCode d => codePath p.2 p.1) := by
  unfold codePath
  refine measurable_pi_lambda _ fun j => ?_
  have h1 : Measurable (fun p : ℝ × PathCode d => p.2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have ht : Measurable (fun p : ℝ × PathCode d => p.1.toNNReal) :=
    continuous_real_toNNReal.measurable.comp measurable_fst
  have hf : Measurable (fun p : ℝ × PathCode d => p.2.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  exact h1.add (measurable_dyadicRecon_comp ht hf)
lemma measurable_codePath_of_code {d : ℕ} (c : PathCode d) : Measurable (codePath c) :=
  measurable_codePath.comp (measurable_id.prodMk measurable_const)
def codeSingleOccupation {d : ℕ} (c : PathCode d) : Measure (Vec d) :=
  Measure.map (codePath c) (volume.restrict (Set.Ici (0 : ℝ)))
def codeBallOccupation {d : ℕ} (n : ℕ) (c : SampleCode d) : Measure (Vec d) :=
  ∑ i ∈ Finset.range n, codeSingleOccupation (c.1 i, c.2 i)
def codeTorusOccupation {d : ℕ} (T : ℝ) (c : SampleCode d) : Measure (Vec d) :=
  Measure.map (fun (t : ℝ) j => Int.fract (codePath (c.1 0, c.2 0) t j))
    (volume.restrict (Set.Icc (0 : ℝ) T))
lemma measurable_codeSingleOccupation {d : ℕ} :
    Measurable (codeSingleOccupation (d := d)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hmeas_ind : Measurable
      (fun p : ℝ × PathCode d => s.indicator (1 : Vec d → ℝ≥0∞) (codePath p.2 p.1)) :=
    (measurable_const.indicator hs).comp measurable_codePath
  have heq : (fun c : PathCode d => codeSingleOccupation c s) =
      fun c => ∫⁻ t, s.indicator (1 : Vec d → ℝ≥0∞) (codePath c t)
        ∂(volume.restrict (Set.Ici (0 : ℝ))) := by
    ext c
    unfold codeSingleOccupation
    rw [Measure.map_apply (measurable_codePath_of_code c) hs,
      ← lintegral_indicator_one ((measurable_codePath_of_code c) hs)]
    refine lintegral_congr fun t => ?_
    by_cases ht : codePath c t ∈ s <;> simp [ht]
  rw [heq]
  exact hmeas_ind.lintegral_prod_left'
lemma measurable_codeBallOccupation {d : ℕ} (n : ℕ) :
    Measurable (codeBallOccupation (d := d) n) := by
  unfold codeBallOccupation
  refine Finset.measurable_sum (Finset.range n) fun i _ => ?_
  exact measurable_codeSingleOccupation.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
lemma measurable_codeTorusPath {d : ℕ} :
    Measurable (fun p : ℝ × SampleCode d => fun j : Fin d =>
      Int.fract (codePath (p.2.1 0, p.2.2 0) p.1 j)) := by
  refine measurable_pi_lambda _ fun j => ?_
  refine measurable_fract.comp ?_
  have hcode : Measurable (fun p : ℝ × SampleCode d =>
      (p.1, (p.2.1 0, p.2.2 0))) :=
    measurable_fst.prodMk
      (((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))
  exact (measurable_pi_apply j).comp (measurable_codePath.comp hcode)
lemma measurable_codeTorusOccupation {d : ℕ} (T : ℝ) :
    Measurable (codeTorusOccupation (d := d) T) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hmeas_ind : Measurable (fun p : ℝ × SampleCode d =>
      s.indicator (1 : Vec d → ℝ≥0∞) (fun j => Int.fract (codePath (p.2.1 0, p.2.2 0) p.1 j))) :=
    (measurable_const.indicator hs).comp measurable_codeTorusPath
  have heq : (fun c : SampleCode d => codeTorusOccupation T c s) =
      fun c => ∫⁻ t, s.indicator (1 : Vec d → ℝ≥0∞)
        (fun j => Int.fract (codePath (c.1 0, c.2 0) t j))
        ∂(volume.restrict (Set.Icc (0 : ℝ) T)) := by
    ext c
    unfold codeTorusOccupation
    have hm : Measurable (fun (t : ℝ) j => Int.fract (codePath (c.1 0, c.2 0) t j)) :=
      measurable_codeTorusPath.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
    refine lintegral_congr fun t => ?_
    by_cases ht : (fun j => Int.fract (codePath (c.1 0, c.2 0) t j)) ∈ s <;> simp [ht]
  rw [heq]
  exact hmeas_ind.lintegral_prod_left'
def sampleCode {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (ω : Ω) : SampleCode d :=
  (fun i => Y i ω, fun i j p => W i j (dyadicTime p) ω)
def pathCode {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (i : ℕ) (ω : Ω) : PathCode d :=
  (Y i ω, fun j p => W i j (dyadicTime p) ω)
section SampleProperties
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
lemma brownianSample_isProbabilityMeasure (hS : BrownianSample P W Y μ) :
    IsProbabilityMeasure P :=
  hS.2.2.2.2.1.isProbabilityMeasure
lemma brownianSample_aemeasurable_W_eval (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) (t : ℝ≥0) : AEMeasurable (W i j t) P :=
  (hS.1 i j).aemeasurable t
lemma brownianSample_aemeasurable_W_dyadic_coord (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) :
    AEMeasurable (fun ω (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  aemeasurable_pi_lambda _ fun p => brownianSample_aemeasurable_W_eval hS i j (dyadicTime p)
lemma brownianSample_aemeasurable_W_dyadic_path (hS : BrownianSample P W Y μ) (i : ℕ) :
    AEMeasurable (fun ω (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  aemeasurable_pi_lambda _ fun j => brownianSample_aemeasurable_W_dyadic_coord hS i j
lemma brownianSample_aemeasurable_W_dyadic_all (hS : BrownianSample P W Y μ) :
    AEMeasurable (fun ω (i : ℕ) (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  aemeasurable_pi_lambda _ fun i => brownianSample_aemeasurable_W_dyadic_path hS i
lemma brownianSample_aemeasurable_Y_all (hS : BrownianSample P W Y μ) :
    AEMeasurable (fun ω i => Y i ω) P :=
  aemeasurable_pi_lambda _ fun i => (hS.2.2.2.1 i).1
lemma brownianSample_aemeasurable_sampleCode (hS : BrownianSample P W Y μ) :
    AEMeasurable (sampleCode W Y) P :=
  (brownianSample_aemeasurable_Y_all hS).prodMk (brownianSample_aemeasurable_W_dyadic_all hS)
lemma brownianSample_aemeasurable_pathCode (hS : BrownianSample P W Y μ) (i : ℕ) :
    AEMeasurable (pathCode W Y i) P :=
  (hS.2.2.2.1 i).1.prodMk (brownianSample_aemeasurable_W_dyadic_path hS i)
lemma brownianSample_ae_continuous_all (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ i j, Continuous (fun t => W i j t ω) := by
  rw [MeasureTheory.ae_all_iff]
  intro i
  rw [MeasureTheory.ae_all_iff]
  intro j
  exact hS.2.1 i j
lemma brownianSample_ae_codePath_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ i t, codePath (pathCode W Y i ω) t = path W Y i ω t := by
  filter_upwards [brownianSample_ae_continuous_all hS] with ω hω i t
  ext j
  simp only [codePath, pathCode, path]
  rw [dyadicRecon_eq_of_continuous (hω i j)]
lemma brownianSample_ae_codeSingleOccupation_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ i, codeSingleOccupation (pathCode W Y i ω) =
      Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := by
  filter_upwards [brownianSample_ae_codePath_eq hS] with ω hω i
  unfold codeSingleOccupation
  congr 1
  funext t
  exact hω i t
lemma brownianSample_ae_codeBallOccupation_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ n, codeBallOccupation n (sampleCode W Y ω) = ballOccupation W Y n ω := by
  filter_upwards [brownianSample_ae_codeSingleOccupation_eq hS] with ω hω n
  unfold codeBallOccupation ballOccupation
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hω i
lemma brownianSample_ae_codeTorusOccupation_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ T, codeTorusOccupation T (sampleCode W Y ω) = torusOccupation W Y T ω := by
  filter_upwards [brownianSample_ae_codePath_eq hS] with ω hω T
  unfold codeTorusOccupation torusOccupation
  congr 1
  funext t j
  exact congrArg (fun x : Vec d => Int.fract (x j)) (hω 0 t)
def dyadicMotionVersion (hS : BrownianSample P W Y μ) : Motion d Ω :=
  fun i j t ω =>
    dyadicRecon t (((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) ω).2 i j)
def dyadicInitialVersion (hS : BrownianSample P W Y μ) : ℕ → Ω → Vec d :=
  fun i ω => ((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) ω).1 i
lemma measurable_dyadicMotionVersion_uncurry (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) :
    Measurable (fun p : ℝ≥0 × Ω => dyadicMotionVersion hS i j p.1 p.2) := by
  unfold dyadicMotionVersion
  have hmk := (brownianSample_aemeasurable_sampleCode hS).measurable_mk
  have hcoord : Measurable (fun ω : Ω =>
      ((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) ω).2 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_snd.comp hmk))
  exact measurable_dyadicRecon_comp measurable_fst (hcoord.comp measurable_snd)
lemma measurable_dyadicMotionVersion_eval (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) (t : ℝ≥0) :
    Measurable (dyadicMotionVersion hS i j t) := by
  have heq : dyadicMotionVersion hS i j t =
      (fun p : ℝ≥0 × Ω => dyadicMotionVersion hS i j p.1 p.2) ∘ fun ω => (t, ω) := rfl
  rw [heq]
  exact (measurable_dyadicMotionVersion_uncurry hS i j).comp
    (measurable_const.prodMk measurable_id)
lemma measurable_dyadicMotionVersion_path (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) :
    Measurable (fun ω t => dyadicMotionVersion hS i j t ω) :=
  measurable_pi_lambda _ fun t => measurable_dyadicMotionVersion_eval hS i j t
lemma measurable_dyadicInitialVersion (hS : BrownianSample P W Y μ) (i : ℕ) :
    Measurable (dyadicInitialVersion hS i) :=
  (measurable_pi_apply i).comp
    (measurable_fst.comp (brownianSample_aemeasurable_sampleCode hS).measurable_mk)
lemma measurable_path_dyadicVersion (hS : BrownianSample P W Y μ) (i : ℕ) :
    Measurable (fun p : ℝ × Ω =>
      path (dyadicMotionVersion hS) (dyadicInitialVersion hS) i p.2 p.1) := by
  have hmk := (brownianSample_aemeasurable_sampleCode hS).measurable_mk
  have hcode : Measurable (fun p : ℝ × Ω =>
      (p.1, (dyadicInitialVersion hS i p.2,
        ((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) p.2).2 i))) :=
    measurable_fst.prodMk
      (((measurable_dyadicInitialVersion hS i).comp measurable_snd).prodMk
        (((measurable_pi_apply i).comp (measurable_snd.comp hmk)).comp measurable_snd))
  exact measurable_codePath.comp hcode
lemma ae_dyadicVersion_eq (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, (∀ i j t, dyadicMotionVersion hS i j t ω = W i j t ω) ∧
      (∀ i, dyadicInitialVersion hS i ω = Y i ω) := by
  filter_upwards [(brownianSample_aemeasurable_sampleCode hS).ae_eq_mk,
    brownianSample_ae_continuous_all hS] with ω hmk hcont
  refine ⟨fun i j t => ?_, fun i => ?_⟩
  · unfold dyadicMotionVersion
    rw [← hmk]
    exact dyadicRecon_eq_of_continuous (hcont i j) t
  · unfold dyadicInitialVersion
    rw [← hmk]
    rfl
theorem dyadic_path_version (hS : BrownianSample P W Y μ) :
    ∃ (W' : Motion d Ω) (Y' : ℕ → Ω → Vec d),
      BrownianSample P W' Y' μ ∧
      (∀ i j, Measurable (fun p : ℝ≥0 × Ω => W' i j p.1 p.2)) ∧
      (∀ i, Measurable (Y' i)) ∧
      (∀ i, Measurable (fun p : ℝ × Ω => path W' Y' i p.2 p.1)) ∧
      (∀ᵐ ω ∂P, (∀ i j t, W' i j t ω = W i j t ω) ∧ (∀ i, Y' i ω = Y i ω)) := by
  refine ⟨dyadicMotionVersion hS, dyadicInitialVersion hS, ?_,
    measurable_dyadicMotionVersion_uncurry hS, measurable_dyadicInitialVersion hS,
    measurable_path_dyadicVersion hS, ae_dyadicVersion_eq hS⟩
  have hae := ae_dyadicVersion_eq hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨(hS.1 i j).toIsPreBrownianReal.congr fun t => ?_, ?_⟩
    · filter_upwards [hae] with ω hω using (hω.1 i j t).symm
    · filter_upwards [hae, hS.2.1 i j] with ω hω hcont
      have hfun : (fun t => dyadicMotionVersion hS i j t ω) = (fun t => W i j t ω) :=
        funext (hω.1 i j)
      rwa [hfun]
  · intro i j
    filter_upwards [hae, hS.2.1 i j] with ω hω hcont
    have hfun : (fun t => dyadicMotionVersion hS i j t ω) = (fun t => W i j t ω) :=
      funext (hω.1 i j)
    rwa [hfun]
  · refine hS.2.2.1.congr fun ij => ?_
    filter_upwards [hae] with ω hω
    funext t
    exact (hω.1 ij.1 ij.2 t).symm
  · intro i
    have hYi : Y i =ᵐ[P] dyadicInitialVersion hS i := by
      filter_upwards [hae] with ω hω using (hω.2 i).symm
    refine ⟨(measurable_dyadicInitialVersion hS i).aemeasurable, ?_⟩
    rw [← Measure.map_congr hYi, (hS.2.2.2.1 i).2]
  · refine hS.2.2.2.2.1.congr fun i => ?_
    filter_upwards [hae] with ω hω using (hω.2 i).symm
  · refine hS.2.2.2.2.2.congr ?_ ?_
    · filter_upwards [hae] with ω hω
      funext i
      exact (hω.2 i).symm
    · filter_upwards [hae] with ω hω
      funext i j t
      exact (hω.1 i j t).symm
lemma brownianSample_aemeasurable_W_path (hS : BrownianSample P W Y μ)
    (i : ℕ) (j : Fin d) : AEMeasurable (fun ω t => W i j t ω) P := by
  refine ⟨fun ω t => dyadicMotionVersion hS i j t ω,
    measurable_dyadicMotionVersion_path hS i j, ?_⟩
  filter_upwards [ae_dyadicVersion_eq hS] with ω hω
  funext t
  exact (hω.1 i j t).symm
lemma brownianSample_aemeasurable_W_all (hS : BrownianSample P W Y μ) :
    AEMeasurable (fun ω i j t => W i j t ω) P := by
  refine ⟨fun ω i j t => dyadicMotionVersion hS i j t ω,
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_dyadicMotionVersion_path hS i j, ?_⟩
  filter_upwards [ae_dyadicVersion_eq hS] with ω hω
  funext i j t
  exact (hω.1 i j t).symm
lemma brownianSample_aemeasurable_singleOccupation (hS : BrownianSample P W Y μ) (i : ℕ) :
    AEMeasurable (fun ω => Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) P := by
  refine (measurable_codeSingleOccupation.comp_aemeasurable
    (brownianSample_aemeasurable_pathCode hS i)).congr ?_
  filter_upwards [brownianSample_ae_codeSingleOccupation_eq hS] with ω hω using hω i
lemma brownianSample_aemeasurable_ballOccupation (hS : BrownianSample P W Y μ) (n : ℕ) :
    AEMeasurable (ballOccupation W Y n) P := by
  refine ((measurable_codeBallOccupation n).comp_aemeasurable
    (brownianSample_aemeasurable_sampleCode hS)).congr ?_
  filter_upwards [brownianSample_ae_codeBallOccupation_eq hS] with ω hω using hω n
lemma brownianSample_aemeasurable_torusOccupation (hS : BrownianSample P W Y μ) (T : ℝ) :
    AEMeasurable (torusOccupation W Y T) P := by
  refine ((measurable_codeTorusOccupation T).comp_aemeasurable
    (brownianSample_aemeasurable_sampleCode hS)).congr ?_
  filter_upwards [brownianSample_ae_codeTorusOccupation_eq hS] with ω hω using hω T
lemma brownianSample_lintegral_singleOccupation (hS : BrownianSample P W Y μ) (i : ℕ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))) ∂P =
      ∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ ω, f (path W Y i ω t) ∂P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let W' := dyadicMotionVersion hS
  let Y' := dyadicInitialVersion hS
  have hae := ae_dyadicVersion_eq hS
  have hpath_meas : Measurable (fun p : ℝ × Ω => path W' Y' i p.2 p.1) :=
    measurable_path_dyadicVersion hS i
  have h1 : ∫⁻ ω, (∫⁻ x, f x ∂(Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))) ∂P =
      ∫⁻ ω, (∫⁻ t in Set.Ici (0 : ℝ), f (path W' Y' i ω t)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hfun : path W Y i ω = path W' Y' i ω := by
      funext t j
      simp [path, W', Y', hω.1, hω.2]
    have hpath_ω : Measurable (path W' Y' i ω) :=
      hpath_meas.comp (measurable_id.prodMk measurable_const)
    rw [hfun, lintegral_map hf hpath_ω]
  have hcomp : Measurable (fun p : ℝ × Ω => f (path W' Y' i p.2 p.1)) := hf.comp hpath_meas
  rw [h1,
    ← lintegral_prod_symm' (μ := volume.restrict (Set.Ici (0 : ℝ))) (ν := P)
      (fun p : ℝ × Ω => f (path W' Y' i p.2 p.1)) hcomp,
    lintegral_prod _ hcomp.aemeasurable]
  refine lintegral_congr fun t => lintegral_congr_ae ?_
  filter_upwards [hae] with ω hω
  have hpt : path W' Y' i ω t = path W Y i ω t := by
    funext j
    simp [path, W', Y', hω.1, hω.2]
  rw [hpt]
lemma brownianSample_lintegral_ballOccupation (hS : BrownianSample P W Y μ) (n : ℕ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(ballOccupation W Y n ω)) ∂P =
      ∑ i ∈ Finset.range n, ∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ ω, f (path W Y i ω t) ∂P := by
  have hsum : ∀ ω, ∫⁻ x, f x ∂(ballOccupation W Y n ω) =
      ∑ i ∈ Finset.range n,
        ∫⁻ x, f x ∂(Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) := by
    intro ω
    unfold ballOccupation
    rw [lintegral_finsetSum_measure]
  simp_rw [hsum]
  rw [lintegral_finsetSum']
  · refine Finset.sum_congr rfl fun i _ => brownianSample_lintegral_singleOccupation hS i hf
  · intro i _
    exact (Measure.measurable_lintegral hf).comp_aemeasurable
      (brownianSample_aemeasurable_singleOccupation hS i)
lemma brownianSample_lintegral_torusOccupation (hS : BrownianSample P W Y μ) (T : ℝ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ∂P =
      ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ ω, f (fun j => Int.fract (path W Y 0 ω t j)) ∂P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let W' := dyadicMotionVersion hS
  let Y' := dyadicInitialVersion hS
  have hae := ae_dyadicVersion_eq hS
  have hpath_meas : Measurable (fun p : ℝ × Ω => fun j : Fin d =>
      Int.fract (path W' Y' 0 p.2 p.1 j)) := by
    refine measurable_pi_lambda _ fun j => measurable_fract.comp ?_
    exact (measurable_pi_apply j).comp (measurable_path_dyadicVersion hS 0)
  have h1 : ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ∂P =
      ∫⁻ ω, (∫⁻ t in Set.Icc (0 : ℝ) T, f (fun j => Int.fract (path W' Y' 0 ω t j))) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hfun : (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j)) =
        (fun (t : ℝ) j => Int.fract (path W' Y' 0 ω t j)) := by
      funext t j
      simp [path, W', Y', hω.1, hω.2]
    have hpath_ω : Measurable (fun (t : ℝ) j => Int.fract (path W' Y' 0 ω t j)) :=
      hpath_meas.comp (measurable_id.prodMk measurable_const)
    unfold torusOccupation
    rw [hfun, lintegral_map hf hpath_ω]
  have hcomp : Measurable (fun p : ℝ × Ω => f (fun j => Int.fract (path W' Y' 0 p.2 p.1 j))) :=
    hf.comp hpath_meas
  rw [h1,
    ← lintegral_prod_symm' (μ := volume.restrict (Set.Icc (0 : ℝ) T)) (ν := P)
      (fun p : ℝ × Ω => f (fun j => Int.fract (path W' Y' 0 p.2 p.1 j))) hcomp,
    lintegral_prod _ hcomp.aemeasurable]
  refine lintegral_congr fun t => lintegral_congr_ae ?_
  filter_upwards [hae] with ω hω
  have hpt : (fun j => Int.fract (path W' Y' 0 ω t j)) =
      (fun j => Int.fract (path W Y 0 ω t j)) := by
    funext j
    simp [path, W', Y', hω.1, hω.2]
  rw [hpt]
lemma brownianSample_lintegral_ballOccupation_apply (hS : BrownianSample P W Y μ) (n : ℕ)
    {s : Set (Vec d)} (hs : MeasurableSet s) :
    ∫⁻ ω, ballOccupation W Y n ω s ∂P =
      ∑ i ∈ Finset.range n, ∫⁻ t in Set.Ici (0 : ℝ), P.map (fun ω => path W Y i ω t) s := by
  have hind : Measurable (s.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hs
  have h1 : ∀ ω, ballOccupation W Y n ω s =
      ∫⁻ x, s.indicator (1 : Vec d → ℝ≥0∞) x ∂(ballOccupation W Y n ω) := by
    intro ω
    rw [lintegral_indicator_one hs]
  simp_rw [h1]
  rw [brownianSample_lintegral_ballOccupation hS n hind]
  refine Finset.sum_congr rfl fun i _ => lintegral_congr fun t => ?_
  have hmeas_pt : AEMeasurable (fun ω => path W Y i ω t) P :=
    aemeasurable_pi_lambda _ fun j =>
      ((measurable_pi_apply j).comp_aemeasurable (hS.2.2.2.1 i).1).add
        (brownianSample_aemeasurable_W_eval hS i j t.toNNReal)
  rw [← lintegral_indicator_one hs, lintegral_map' hind.aemeasurable hmeas_pt]
lemma brownianSample_lintegral_torusOccupation_apply (hS : BrownianSample P W Y μ) (T : ℝ)
    {s : Set (Vec d)} (hs : MeasurableSet s) :
    ∫⁻ ω, torusOccupation W Y T ω s ∂P =
      ∫⁻ t in Set.Icc (0 : ℝ) T, P.map (fun ω j => Int.fract (path W Y 0 ω t j)) s := by
  have hind : Measurable (s.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hs
  have h1 : ∀ ω, torusOccupation W Y T ω s =
      ∫⁻ x, s.indicator (1 : Vec d → ℝ≥0∞) x ∂(torusOccupation W Y T ω) := by
    intro ω
    rw [lintegral_indicator_one hs]
  simp_rw [h1]
  rw [brownianSample_lintegral_torusOccupation hS T hind]
  refine lintegral_congr fun t => ?_
  have hmeas_pt : AEMeasurable (fun ω j => Int.fract (path W Y 0 ω t j)) P :=
    aemeasurable_pi_lambda _ fun j =>
      measurable_fract.comp_aemeasurable
        (((measurable_pi_apply j).comp_aemeasurable (hS.2.2.2.1 0).1).add
          (brownianSample_aemeasurable_W_eval hS 0 j t.toNNReal))
  rw [← lintegral_indicator_one hs, lintegral_map' hind.aemeasurable hmeas_pt]
lemma brownianSample_iIndepFun_coord (hS : BrownianSample P W Y μ) (i : ℕ) :
    iIndepFun (fun j : Fin d => fun ω t => W i j t ω) P :=
  hS.2.2.1.precomp (g := fun j : Fin d => (i, j)) (fun _ _ h => (Prod.mk.inj h).2)
lemma brownianSample_iIndepFun_coord_eval (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ≥0) :
    iIndepFun (fun j : Fin d => fun ω => W i j t ω) P :=
  (brownianSample_iIndepFun_coord hS i).comp (fun _ f => f t) (fun _ => measurable_pi_apply t)
lemma brownianSample_iIndepFun_coord_sub (hS : BrownianSample P W Y μ) (i : ℕ) (s t : ℝ≥0) :
    iIndepFun (fun j : Fin d => fun ω => W i j t ω - W i j s ω) P :=
  (brownianSample_iIndepFun_coord hS i).comp (fun _ f => f t - f s)
    (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))
lemma brownianSample_iIndepFun_coord_restrict (hS : BrownianSample P W Y μ)
    (i : ℕ) (I : Finset ℝ≥0) :
    iIndepFun (fun j : Fin d => fun ω => I.restrict (W i j · ω)) P :=
  (brownianSample_iIndepFun_coord hS i).comp (fun _ f => I.restrict f)
    (fun _ => Finset.measurable_restrict I)
lemma brownianSample_iIndepFun_coord_dyadic (hS : BrownianSample P W Y μ) (i : ℕ) :
    iIndepFun (fun j : Fin d => fun ω (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  (brownianSample_iIndepFun_coord hS i).comp (fun _ f p => f (dyadicTime p))
    (fun _ => measurable_pi_lambda _ fun p => measurable_pi_apply (dyadicTime p))
lemma brownianSample_iIndepFun_motion_restrict (hS : BrownianSample P W Y μ) (I : Finset ℝ≥0) :
    iIndepFun (fun ij : ℕ × Fin d => fun ω => I.restrict (W ij.1 ij.2 · ω)) P :=
  hS.2.2.1.comp (fun _ f => I.restrict f) (fun _ => Finset.measurable_restrict I)
lemma brownianSample_iIndepFun_motion_dyadic (hS : BrownianSample P W Y μ) :
    iIndepFun (fun ij : ℕ × Fin d => fun ω (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω) P :=
  hS.2.2.1.comp (fun _ f p => f (dyadicTime p))
    (fun _ => measurable_pi_lambda _ fun p => measurable_pi_apply (dyadicTime p))
lemma brownianSample_indepFun_Y_W_restrict (hS : BrownianSample P W Y μ) (I : Finset ℝ≥0) :
    IndepFun (fun ω i => Y i ω) (fun ω i j => I.restrict (W i j · ω)) P := by
  have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (i : ℕ) (j : Fin d) => I.restrict (w i j)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      (Finset.measurable_restrict I).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
  exact hS.2.2.2.2.2.comp measurable_id hψ
lemma brownianSample_indepFun_Y_W_dyadic (hS : BrownianSample P W Y μ) :
    IndepFun (fun ω i => Y i ω) (fun ω i j (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P := by
  have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (i : ℕ) (j : Fin d) (p : ℕ × ℕ) =>
      w i j (dyadicTime p)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_pi_lambda _ fun p =>
        (measurable_pi_apply (dyadicTime p)).comp
          ((measurable_pi_apply j).comp (measurable_pi_apply i))
  exact hS.2.2.2.2.2.comp measurable_id hψ
lemma brownianSample_indepFun_Y_W_eval (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ≥0) :
    IndepFun (Y i) (fun ω j => W i j t ω) P := by
  have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (j : Fin d) => w i j t) :=
    measurable_pi_lambda _ fun j =>
      (measurable_pi_apply t).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  exact hS.2.2.2.2.2.comp (measurable_pi_apply i) hψ
lemma brownianSample_indepFun_Y_W_path_dyadic (hS : BrownianSample P W Y μ) (i : ℕ) :
    IndepFun (Y i) (fun ω (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P :=
  (brownianSample_indepFun_Y_W_dyadic hS).comp (measurable_pi_apply i) (measurable_pi_apply i)
lemma brownianSample_iIndepFun_W_dyadic_paths (hS : BrownianSample P W Y μ) :
    iIndepFun (fun i : ℕ => fun ω (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' (brownianSample_aemeasurable_W_dyadic_path hS)]
  have hcur : (MeasurableEquiv.curry ℕ (Fin d) (ℕ × ℕ → ℝ)) ∘
      (fun ω (ij : ℕ × Fin d) (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω) =
      (fun ω (i : ℕ) (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) := rfl
  have hmeas_pair : AEMeasurable
      (fun ω (ij : ℕ × Fin d) (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω) P :=
    aemeasurable_pi_lambda _ fun ij => brownianSample_aemeasurable_W_dyadic_coord hS ij.1 ij.2
  have _ : ∀ (i : ℕ) (j : Fin d),
      IsProbabilityMeasure (P.map (fun ω (p : ℕ × ℕ) => W i j (dyadicTime p) ω)) :=
    fun i j => Measure.isProbabilityMeasure_map (brownianSample_aemeasurable_W_dyadic_coord hS i j)
  have hmap_pair :
      P.map (fun ω (ij : ℕ × Fin d) (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω) =
        Measure.infinitePi
          (fun ij : ℕ × Fin d => P.map (fun ω (p : ℕ × ℕ) => W ij.1 ij.2 (dyadicTime p) ω)) :=
    (brownianSample_iIndepFun_motion_dyadic hS).map_fun_eq_infinitePi_map₀'
      (fun ij => brownianSample_aemeasurable_W_dyadic_coord hS ij.1 ij.2)
  rw [← hcur, ← AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.curry ℕ (Fin d) (ℕ × ℕ → ℝ)).measurable.aemeasurable hmeas_pair,
    hmap_pair,
    Measure.infinitePi_map_curry (fun i j => P.map (fun ω (p : ℕ × ℕ) => W i j (dyadicTime p) ω))]
  congr 1
  funext i
  exact ((brownianSample_iIndepFun_coord_dyadic hS i).map_fun_eq_infinitePi_map₀'
    (fun j => brownianSample_aemeasurable_W_dyadic_coord hS i j)).symm
lemma brownianSample_iIndepFun_pathCode (hS : BrownianSample P W Y μ) :
    iIndepFun (pathCode W Y) P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  rw [iIndepFun_iff_finset]
  intro s
  change iIndepFun (fun i : s => pathCode W Y i.1) P
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i : s => brownianSample_aemeasurable_pathCode hS i.1)]
  have _ : ∀ i : s, IsProbabilityMeasure (P.map (Y i)) :=
    fun i => Measure.isProbabilityMeasure_map (hS.2.2.2.1 i).1
  have _ : ∀ i : s,
      IsProbabilityMeasure (P.map (fun ω (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω)) :=
    fun i => Measure.isProbabilityMeasure_map (brownianSample_aemeasurable_W_dyadic_path hS i)
  apply (MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Fin d → ℕ × ℕ → ℝ) s).map_measurableEquiv_injective
  have hcomp :
      ⇑(MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Fin d → ℕ × ℕ → ℝ) s) ∘
        (fun ω (i : s) => pathCode W Y i ω) =
      fun ω => (fun (i : s) => Y i ω,
        fun (i : s) (j : Fin d) (p : ℕ × ℕ) => W i j (dyadicTime p) ω) := rfl
  have hmeas_s : AEMeasurable (fun ω (i : s) => pathCode W Y i.1 ω) P :=
    aemeasurable_pi_lambda _ fun i : s => brownianSample_aemeasurable_pathCode hS i.1
  rw [AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.arrowProdEquivProdArrow (Vec d) (Fin d → ℕ × ℕ → ℝ) s).measurable.aemeasurable
      hmeas_s,
    hcomp]
  have hind_s : IndepFun (fun ω (i : s) => Y i.1 ω)
      (fun ω (i : s) (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω) P :=
    (brownianSample_indepFun_Y_W_dyadic hS).comp
      (Finset.measurable_restrict s) (Finset.measurable_restrict s)
  rw [hind_s.map_prod_eq_prod_map_map
      (aemeasurable_pi_lambda _ fun i : s => (hS.2.2.2.1 i.1).1)
      (aemeasurable_pi_lambda _ fun i : s => brownianSample_aemeasurable_W_dyadic_path hS i.1)]
  have hY_s : P.map (fun ω (i : s) => Y i.1 ω) = Measure.pi (fun i : s => P.map (Y i.1)) :=
    (hS.2.2.2.2.1.restrict s).map_fun_eq_pi_map (fun i : s => (hS.2.2.2.1 i.1).1)
  have hW_s : P.map (fun ω (i : s) (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω) =
      Measure.pi (fun i : s => P.map (fun ω (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω)) :=
    ((brownianSample_iIndepFun_W_dyadic_paths hS).restrict s).map_fun_eq_pi_map
      (fun i : s => brownianSample_aemeasurable_W_dyadic_path hS i.1)
  rw [hY_s, hW_s]
  have hpair : ∀ i : s, P.map (pathCode W Y i.1) =
      (P.map (Y i.1)).prod (P.map (fun ω (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω)) :=
    fun i => (brownianSample_indepFun_Y_W_path_dyadic hS i.1).map_prod_eq_prod_map_map
      (hS.2.2.2.1 i.1).1 (brownianSample_aemeasurable_W_dyadic_path hS i.1)
  simp_rw [hpair]
  exact (measurePreserving_arrowProdEquivProdArrow (Vec d) (Fin d → ℕ × ℕ → ℝ) s
    (fun i : s => P.map (Y i.1))
    (fun i : s => P.map (fun ω (j : Fin d) (p : ℕ × ℕ) => W i.1 j (dyadicTime p) ω))).map_eq.symm
lemma brownianSample_iIndepFun_singleOccupation (hS : BrownianSample P W Y μ) :
    iIndepFun (fun i ω => Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) P := by
  have h1 : iIndepFun (fun i => codeSingleOccupation ∘ pathCode W Y i) P :=
    (brownianSample_iIndepFun_pathCode hS).comp (fun _ => codeSingleOccupation)
      (fun _ => measurable_codeSingleOccupation)
  refine h1.congr fun i => ?_
  filter_upwards [brownianSample_ae_codeSingleOccupation_eq hS] with ω hω using hω i
lemma isPreBrownianReal_map_dyadic_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P₁) (hB₂ : IsPreBrownianReal B₂ P₂) :
    P₁.map (fun ω (p : ℕ × ℕ) => B₁ (dyadicTime p) ω) =
      P₂.map (fun ω (p : ℕ × ℕ) => B₂ (dyadicTime p) ω) := by
  have : IsProbabilityMeasure P₁ := hB₁.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hB₂.isGaussianProcess.isProbabilityMeasure
  have h1 : AEMeasurable (fun ω (p : ℕ × ℕ) => B₁ (dyadicTime p) ω) P₁ :=
    aemeasurable_pi_lambda _ fun p => hB₁.aemeasurable (dyadicTime p)
  have h2 : AEMeasurable (fun ω (p : ℕ × ℕ) => B₂ (dyadicTime p) ω) P₂ :=
    aemeasurable_pi_lambda _ fun p => hB₂.aemeasurable (dyadicTime p)
  have hfin : ∀ I : Finset (ℕ × ℕ),
      P₁.map (fun ω => I.restrict (fun p => B₁ (dyadicTime p) ω)) =
        P₂.map (fun ω => I.restrict (fun p => B₂ (dyadicTime p) ω)) := by
    intro I
    classical
    let J : Finset ℝ≥0 := I.image dyadicTime
    let φ : (J → ℝ) → (I → ℝ) :=
      fun x p => x ⟨dyadicTime p.1, Finset.mem_image_of_mem dyadicTime p.2⟩
    have hφ : Measurable φ := measurable_pi_lambda _ fun p => measurable_pi_apply _
    have hcomp₁ : (fun ω => I.restrict (fun p => B₁ (dyadicTime p) ω)) =
        φ ∘ (fun ω => J.restrict (B₁ · ω)) := rfl
    have hcomp₂ : (fun ω => I.restrict (fun p => B₂ (dyadicTime p) ω)) =
        φ ∘ (fun ω => J.restrict (B₂ · ω)) := rfl
    rw [hcomp₁, hcomp₂,
      ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hB₁.hasLaw J).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hB₂.hasLaw J).aemeasurable,
      (hB₁.hasLaw J).map_eq, (hB₂.hasLaw J).map_eq]
  have hp1 := isProjectiveLimit_map h1
  have hp2 := isProjectiveLimit_map h2
  simp_rw [hfin] at hp1
  have _ : ∀ I : Finset (ℕ × ℕ),
      IsProbabilityMeasure (P₂.map (fun ω => I.restrict (fun p => B₂ (dyadicTime p) ω))) :=
    fun I => Measure.isProbabilityMeasure_map ((Finset.measurable_restrict I).comp_aemeasurable h2)
  exact hp1.unique hp2
lemma brownianSample_map_sampleCode_eq {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ) :
    P₁.map (sampleCode W₁ Y₁) = P₂.map (sampleCode W₂ Y₂) := by
  have : IsProbabilityMeasure P₁ := brownianSample_isProbabilityMeasure hS₁
  have : IsProbabilityMeasure P₂ := brownianSample_isProbabilityMeasure hS₂
  unfold sampleCode
  rw [(brownianSample_indepFun_Y_W_dyadic hS₁).map_prod_eq_prod_map_map
      (brownianSample_aemeasurable_Y_all hS₁) (brownianSample_aemeasurable_W_dyadic_all hS₁),
    (brownianSample_indepFun_Y_W_dyadic hS₂).map_prod_eq_prod_map_map
      (brownianSample_aemeasurable_Y_all hS₂) (brownianSample_aemeasurable_W_dyadic_all hS₂)]
  congr 1
  · rw [hS₁.2.2.2.2.1.map_fun_eq_infinitePi_map₀' (fun i => (hS₁.2.2.2.1 i).1),
      hS₂.2.2.2.2.1.map_fun_eq_infinitePi_map₀' (fun i => (hS₂.2.2.2.1 i).1)]
    congr 1
    funext i
    rw [(hS₁.2.2.2.1 i).2, (hS₂.2.2.2.1 i).2]
  · rw [(brownianSample_iIndepFun_W_dyadic_paths hS₁).map_fun_eq_infinitePi_map₀'
        (brownianSample_aemeasurable_W_dyadic_path hS₁),
      (brownianSample_iIndepFun_W_dyadic_paths hS₂).map_fun_eq_infinitePi_map₀'
        (brownianSample_aemeasurable_W_dyadic_path hS₂)]
    congr 1
    funext i
    rw [(brownianSample_iIndepFun_coord_dyadic hS₁ i).map_fun_eq_infinitePi_map₀'
        (fun j => brownianSample_aemeasurable_W_dyadic_coord hS₁ i j),
      (brownianSample_iIndepFun_coord_dyadic hS₂ i).map_fun_eq_infinitePi_map₀'
        (fun j => brownianSample_aemeasurable_W_dyadic_coord hS₂ i j)]
    congr 1
    funext j
    exact isPreBrownianReal_map_dyadic_eq
      (hS₁.1 i j).toIsPreBrownianReal (hS₂.1 i j).toIsPreBrownianReal
lemma brownianSample_map_ballOccupation_eq {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ) (n : ℕ) :
    P₁.map (ballOccupation W₁ Y₁ n) = P₂.map (ballOccupation W₂ Y₂ n) := by
  have h1 : P₁.map (ballOccupation W₁ Y₁ n) =
      (P₁.map (sampleCode W₁ Y₁)).map (codeBallOccupation n) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_codeBallOccupation n).aemeasurable
      (brownianSample_aemeasurable_sampleCode hS₁)]
    refine Measure.map_congr ?_
    filter_upwards [brownianSample_ae_codeBallOccupation_eq hS₁] with ω hω using (hω n).symm
  have h2 : P₂.map (ballOccupation W₂ Y₂ n) =
      (P₂.map (sampleCode W₂ Y₂)).map (codeBallOccupation n) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_codeBallOccupation n).aemeasurable
      (brownianSample_aemeasurable_sampleCode hS₂)]
    refine Measure.map_congr ?_
    filter_upwards [brownianSample_ae_codeBallOccupation_eq hS₂] with ω hω using (hω n).symm
  rw [h1, h2, brownianSample_map_sampleCode_eq hS₁ hS₂]
lemma brownianSample_map_torusOccupation_eq {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ) (T : ℝ) :
    P₁.map (torusOccupation W₁ Y₁ T) = P₂.map (torusOccupation W₂ Y₂ T) := by
  have h1 : P₁.map (torusOccupation W₁ Y₁ T) =
      (P₁.map (sampleCode W₁ Y₁)).map (codeTorusOccupation T) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_codeTorusOccupation T).aemeasurable
      (brownianSample_aemeasurable_sampleCode hS₁)]
    refine Measure.map_congr ?_
    filter_upwards [brownianSample_ae_codeTorusOccupation_eq hS₁] with ω hω using (hω T).symm
  have h2 : P₂.map (torusOccupation W₂ Y₂ T) =
      (P₂.map (sampleCode W₂ Y₂)).map (codeTorusOccupation T) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_codeTorusOccupation T).aemeasurable
      (brownianSample_aemeasurable_sampleCode hS₂)]
    refine Measure.map_congr ?_
    filter_upwards [brownianSample_ae_codeTorusOccupation_eq hS₂] with ω hω using (hω T).symm
  rw [h1, h2, brownianSample_map_sampleCode_eq hS₁ hS₂]
lemma brownianSample_integral_ballOccupation_eq {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ)
    (n : ℕ) {F : Measure (Vec d) → ℝ}
    (hF : AEStronglyMeasurable F (P₁.map (ballOccupation W₁ Y₁ n))) :
    ∫ ω, F (ballOccupation W₁ Y₁ n ω) ∂P₁ = ∫ ω, F (ballOccupation W₂ Y₂ n ω) ∂P₂ := by
  have hmap := brownianSample_map_ballOccupation_eq hS₁ hS₂ n
  rw [← integral_map (brownianSample_aemeasurable_ballOccupation hS₁ n) hF, hmap,
    integral_map (brownianSample_aemeasurable_ballOccupation hS₂ n) (hmap ▸ hF)]
lemma brownianSample_integral_torusOccupation_eq {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ) (hS₂ : BrownianSample P₂ W₂ Y₂ μ)
    (T : ℝ) {F : Measure (Vec d) → ℝ}
    (hF : AEStronglyMeasurable F (P₁.map (torusOccupation W₁ Y₁ T))) :
    ∫ ω, F (torusOccupation W₁ Y₁ T ω) ∂P₁ = ∫ ω, F (torusOccupation W₂ Y₂ T ω) ∂P₂ := by
  have hmap := brownianSample_map_torusOccupation_eq hS₁ hS₂ T
  rw [← integral_map (brownianSample_aemeasurable_torusOccupation hS₁ T) hF, hmap,
    integral_map (brownianSample_aemeasurable_torusOccupation hS₂ T) (hmap ▸ hF)]
lemma brownianSample_neg (hS : BrownianSample P W Y μ) :
    BrownianSample P (fun i j t ω => -W i j t ω) Y μ := by
  refine ⟨fun i j => (hS.1 i j).neg, ?_, ?_, hS.2.2.2.1, hS.2.2.2.2.1, ?_⟩
  · intro i j
    filter_upwards [hS.2.1 i j] with ω hω using hω.neg
  · exact hS.2.2.1.comp (fun _ f t => -f t)
      (fun _ => measurable_pi_lambda _ fun t => (measurable_pi_apply t).neg)
  · have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (i : ℕ) (j : Fin d) (t : ℝ≥0) =>
        -w i j t) :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        measurable_pi_lambda _ fun t =>
          measurable_neg.comp
            ((measurable_pi_apply t).comp
              ((measurable_pi_apply j).comp (measurable_pi_apply i)))
    exact hS.2.2.2.2.2.comp measurable_id hψ
lemma brownianSample_smul (hS : BrownianSample P W Y μ) {c : ℝ≥0} (hc : c ≠ 0) :
    BrownianSample P (fun i j t ω => (Real.sqrt (c : ℝ))⁻¹ * W i j (c * t) ω) Y μ := by
  refine ⟨fun i j => (hS.1 i j).smul hc, ?_, ?_, hS.2.2.2.1, hS.2.2.2.2.1, ?_⟩
  · intro i j
    filter_upwards [hS.2.1 i j] with ω hω
    exact continuous_const.mul (hω.comp (continuous_const.mul continuous_id))
  · exact hS.2.2.1.comp (fun _ f t => (Real.sqrt (c : ℝ))⁻¹ * f (c * t))
      (fun _ => measurable_pi_lambda _ fun t => measurable_const.mul (measurable_pi_apply (c * t)))
  · have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (i : ℕ) (j : Fin d) (t : ℝ≥0) =>
        (Real.sqrt (c : ℝ))⁻¹ * w i j (c * t)) :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
        measurable_pi_lambda _ fun t =>
          measurable_const.mul
            ((measurable_pi_apply (c * t)).comp
              ((measurable_pi_apply j).comp (measurable_pi_apply i)))
    exact hS.2.2.2.2.2.comp measurable_id hψ
lemma brownianSample_map_initial (hS : BrownianSample P W Y μ)
    {φ : Vec d → Vec d} (hφ : Measurable φ) :
    BrownianSample P W (fun i => φ ∘ Y i) (μ.map φ) := by
  refine ⟨hS.1, hS.2.1, hS.2.2.1, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hφ.comp_aemeasurable (hS.2.2.2.1 i).1, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hS.2.2.2.1 i).1,
      (hS.2.2.2.1 i).2]
  · exact hS.2.2.2.2.1.comp (fun _ => φ) (fun _ => hφ)
  · have hΦ : Measurable (fun (y : ℕ → Vec d) (i : ℕ) => φ (y i)) :=
      measurable_pi_lambda _ fun i => hφ.comp (measurable_pi_apply i)
    exact hS.2.2.2.2.2.comp hΦ measurable_id
end SampleProperties
end
end SharpTorus

-- Torus/Increments.lean
namespace SharpTorus
open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
lemma lintegral_pi_prod_fin :
    ∀ {d : ℕ} {α : Fin d → Type*} [∀ j, MeasurableSpace (α j)]
      (μ : ∀ j, Measure (α j)) [∀ j, SigmaFinite (μ j)]
      (f : ∀ j, α j → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ x, (∏ j : Fin d, f j (x j)) ∂Measure.pi μ = ∏ j : Fin d, ∫⁻ y, f j y ∂μ j
  | 0, α, _, μ, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      have h1 : (Set.univ : Set (∀ j : Fin 0, α j)) =
          Set.univ.pi (fun j : Fin 0 => (Set.univ : Set (α j))) := by
        ext x; simp
      rw [h1, Measure.pi_pi]
      simp
  | d + 1, α, _, μ, _, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove α 0
      have hmp := measurePreserving_piFinSuccAbove μ 0
      let g : α 0 × (∀ j : Fin d, α (Fin.succAbove 0 j)) → ℝ≥0∞ :=
        fun p => f 0 p.1 * ∏ j : Fin d, f (Fin.succAbove 0 j) (p.2 j)
      have hmeas : Measurable g := by
        refine ((hf 0).comp measurable_fst).mul ?_
        refine Finset.measurable_prod Finset.univ fun j _ => ?_
        exact (hf (Fin.succAbove 0 j)).comp ((measurable_pi_apply j).comp measurable_snd)
      have hcomp : ∀ x : ∀ j : Fin (d + 1), α j,
          (∏ j : Fin (d + 1), f j (x j)) = g (e x) := by
        intro x
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hcomp]
      rw [hmp.lintegral_comp hmeas]
      have hprod_meas : Measurable (fun q : ∀ j : Fin d, α (Fin.succAbove 0 j) =>
          ∏ j : Fin d, f (Fin.succAbove 0 j) (q j)) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
      change ∫⁻ p : α 0 × (∀ j : Fin d, α (Fin.succAbove 0 j)),
          f 0 p.1 * (∏ j : Fin d, f (Fin.succAbove 0 j) (p.2 j))
          ∂(μ 0).prod (Measure.pi fun j : Fin d => μ (Fin.succAbove 0 j)) = _
      rw [lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable,
        lintegral_pi_prod_fin (fun j : Fin d => μ (Fin.succAbove 0 j))
          (fun j : Fin d => f (Fin.succAbove 0 j)) (fun j : Fin d => hf (Fin.succAbove 0 j)),
        Fin.prod_univ_succ]
      rfl
def heatMeasure (d : ℕ) (v : ℝ≥0) : Measure (Vec d) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 v
instance isProbabilityMeasure_heatMeasure (d : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (heatMeasure d v) := by
  unfold heatMeasure
  infer_instance
def heatKernelENNReal (d : ℕ) (v : ℝ≥0) (x : Vec d) : ℝ≥0∞ :=
  ∏ j : Fin d, gaussianPDF 0 v (x j)
def heatKernelReal (d : ℕ) (v : ℝ≥0) (x : Vec d) : ℝ :=
  ∏ j : Fin d, gaussianPDFReal 0 v (x j)
lemma measurable_heatKernelENNReal (d : ℕ) (v : ℝ≥0) :
    Measurable (heatKernelENNReal d v) := by
  unfold heatKernelENNReal
  exact Finset.measurable_prod Finset.univ fun j _ =>
    (measurable_gaussianPDF 0 v).comp (measurable_pi_apply j)
lemma measurable_heatKernelReal (d : ℕ) (v : ℝ≥0) :
    Measurable (heatKernelReal d v) := by
  unfold heatKernelReal
  exact Finset.measurable_prod Finset.univ fun j _ =>
    (measurable_gaussianPDFReal 0 v).comp (measurable_pi_apply j)
lemma heatKernelReal_nonneg (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    0 ≤ heatKernelReal d v x :=
  Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg 0 v (x j)
lemma heatKernelENNReal_eq_ofReal (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    heatKernelENNReal d v x = ENNReal.ofReal (heatKernelReal d v x) := by
  unfold heatKernelENNReal heatKernelReal
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => gaussianPDFReal_nonneg 0 v (x j)]
  rfl
lemma heatKernelReal_symm (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    heatKernelReal d v (-x) = heatKernelReal d v x := by
  unfold heatKernelReal
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [gaussianPDFReal]
lemma heatKernelENNReal_symm (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    heatKernelENNReal d v (-x) = heatKernelENNReal d v x := by
  rw [heatKernelENNReal_eq_ofReal, heatKernelReal_symm, ← heatKernelENNReal_eq_ofReal]
lemma heatKernelReal_eq_exp {d : ℕ} (v : ℝ≥0) (x : Vec d) :
    heatKernelReal d v x =
      ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ d *
        Real.exp (-(euclideanNorm x) ^ 2 / (2 * (v : ℝ))) := by
  unfold heatKernelReal
  simp_rw [gaussianPDFReal, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  have hsum : ∑ j : Fin d, -(x j) ^ 2 / (2 * (v : ℝ)) =
      -(∑ j : Fin d, (x j) ^ 2) / (2 * (v : ℝ)) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hsum]
  have hnn : 0 ≤ ∑ j : Fin d, (x j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (x j)
  unfold euclideanNorm
  rw [Real.sq_sqrt hnn]
lemma heatMeasure_eq_withDensity {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) :
    heatMeasure d v = (volume : Measure (Vec d)).withDensity (heatKernelENNReal d v) := by
  unfold heatMeasure
  refine Measure.pi_eq (μ := fun _ : Fin d => gaussianReal 0 v) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hvol : (volume : Measure (Vec d)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) :=
    volume_pi
  have hind : ∀ x : Vec d, (Set.univ.pi s).indicator (heatKernelENNReal d v) x =
      ∏ j : Fin d, (s j).indicator (gaussianPDF 0 v) (x j) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      unfold heatKernelENNReal
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hx j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨j₀, hj₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ (gaussianPDF 0 v))
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  rw [hvol, lintegral_pi_prod_fin (fun _ => (volume : Measure ℝ))
      (fun j => (s j).indicator (gaussianPDF 0 v))
      (fun j => (measurable_gaussianPDF 0 v).indicator (hs j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lintegral_indicator (hs j), ← gaussianReal_apply 0 hv (s j)]
lemma heatMeasure_zero (d : ℕ) : heatMeasure d 0 = Measure.dirac 0 := by
  unfold heatMeasure
  simp_rw [gaussianReal_zero_var]
  refine Measure.pi_eq (μ := fun _ : Fin d => Measure.dirac (0 : ℝ)) fun s hs => ?_
  by_cases h0 : (0 : Vec d) ∈ Set.univ.pi s
  · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_mem h0]
    have hprod : ∏ j : Fin d, (Measure.dirac (0 : ℝ)) (s j) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have hj : (0 : ℝ) ∈ s j := h0 j (Set.mem_univ j)
      rw [Measure.dirac_apply' _ (hs j), Set.indicator_of_mem hj]
      rfl
    exact hprod.symm
  · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem h0]
    simp only [Set.mem_univ_pi, not_forall] at h0
    rcases h0 with ⟨j₀, hj₀⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [Measure.dirac_apply' _ (hs j₀), Set.indicator_of_notMem (show (0 : ℝ) ∉ s j₀ from hj₀)]
def heatOp {d : ℕ} (v : ℝ≥0) (f : Vec d → ℝ≥0∞) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ z, f (x + z) ∂heatMeasure d v
lemma measurable_heatOp {d : ℕ} (v : ℝ≥0) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (heatOp v f) := by
  unfold heatOp
  have hadd : Measurable (fun p : Vec d × Vec d => f (p.1 + p.2)) :=
    hf.comp (measurable_fst.add measurable_snd)
  exact hadd.lintegral_prod_right'
lemma heatOp_zero {d : ℕ} {f : Vec d → ℝ≥0∞} (hf : Measurable f) (x : Vec d) :
    heatOp 0 f x = f x := by
  unfold heatOp
  have hfx : Measurable (fun z : Vec d => f (x + z)) := hf.comp (measurable_const.add measurable_id)
  rw [heatMeasure_zero, lintegral_dirac' _ hfx, add_zero]
lemma heatOp_eq_lintegral_kernel {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) (x : Vec d) :
    heatOp v f x = ∫⁻ y, f y * heatKernelENNReal d v (y - x) := by
  unfold heatOp
  have hfx : Measurable (fun z : Vec d => f (x + z)) := hf.comp (measurable_const.add measurable_id)
  rw [heatMeasure_eq_withDensity hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernelENNReal d v) hfx]
  have hshift := lintegral_add_left_eq_self (μ := (volume : Measure (Vec d)))
    (fun y => f y * heatKernelENNReal d v (y - x)) x
  rw [← hshift]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, add_sub_cancel_left, mul_comm]
section VectorIncrements
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
theorem vector_increment_law (hS : BrownianSample P W Y μ) (i : ℕ) (s t : ℝ≥0) :
    P.map (fun ω (j : Fin d) => W i j t ω - W i j s ω) = heatMeasure d (nndist t.1 s.1) := by
  have hind := brownianSample_iIndepFun_coord_sub hS i s t
  have hmeas : ∀ j : Fin d, AEMeasurable (fun ω => W i j t ω - W i j s ω) P :=
    fun j => (brownianSample_aemeasurable_W_eval hS i j t).sub
      (brownianSample_aemeasurable_W_eval hS i j s)
  rw [hind.map_fun_eq_pi_map hmeas]
  unfold heatMeasure
  congr 1
  funext j
  exact ((hS.1 i j).toIsPreBrownianReal.hasLaw_sub t s).map_eq
lemma vector_increment_law_of_le (hS : BrownianSample P W Y μ) (i : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω (j : Fin d) => W i j t ω - W i j s ω) = heatMeasure d (t - s) := by
  rw [vector_increment_law hS i s t]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_sub hst, coe_nndist, Real.dist_eq]
  change |(t : ℝ) - (s : ℝ)| = (t : ℝ) - (s : ℝ)
  exact abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
lemma vector_eval_law (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ≥0) :
    P.map (fun ω (j : Fin d) => W i j t ω) = heatMeasure d t := by
  have hind := brownianSample_iIndepFun_coord_eval hS i t
  have hmeas : ∀ j : Fin d, AEMeasurable (fun ω => W i j t ω) P :=
    fun j => brownianSample_aemeasurable_W_eval hS i j t
  rw [hind.map_fun_eq_pi_map hmeas]
  unfold heatMeasure
  congr 1
  funext j
  exact ((hS.1 i j).toIsPreBrownianReal.hasLaw_eval t).map_eq
lemma lintegral_path_eval (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (path W Y i ω t) ∂P = ∫⁻ y, heatOp t.toNNReal f y ∂μ := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hY : AEMeasurable (Y i) P := (hS.2.2.2.1 i).1
  have hW : AEMeasurable (fun ω (j : Fin d) => W i j t.toNNReal ω) P :=
    aemeasurable_pi_lambda _ fun j => brownianSample_aemeasurable_W_eval hS i j t.toNNReal
  have hind := brownianSample_indepFun_Y_W_eval hS i t.toNNReal
  have hmap : P.map (fun ω => (Y i ω, fun j : Fin d => W i j t.toNNReal ω)) =
      μ.prod (heatMeasure d t.toNNReal) := by
    rw [hind.map_prod_eq_prod_map_map hY hW, (hS.2.2.2.1 i).2, vector_eval_law hS i t.toNNReal]
  have hmeas_add : Measurable (fun p : Vec d × Vec d => f (p.1 + p.2)) :=
    hf.comp (measurable_fst.add measurable_snd)
  change ∫⁻ ω, (fun p : Vec d × Vec d => f (p.1 + p.2))
      (Y i ω, fun j : Fin d => W i j t.toNNReal ω) ∂P = _
  rw [← lintegral_map' hmeas_add.aemeasurable (hY.prodMk hW), hmap,
    lintegral_prod _ hmeas_add.aemeasurable]
  rfl
lemma lintegral_path_eval_density (hS : BrownianSample P W Y μ) (i : ℕ)
    {t : ℝ} (ht : 0 < t) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (path W Y i ω t) ∂P =
      ∫⁻ y, (∫⁻ x, f x * heatKernelENNReal d t.toNNReal (x - y)) ∂μ := by
  rw [lintegral_path_eval hS i t hf]
  refine lintegral_congr fun y => ?_
  have hne : t.toNNReal ≠ 0 := by
    intro h0
    have : t ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith
  exact heatOp_eq_lintegral_kernel hne hf y
def vecIncr {d : ℕ} {Ω : Type} (W : Motion d Ω) (i : ℕ) {k : ℕ}
    (t : Fin (k + 1) → ℝ≥0) (m : Fin k) (ω : Ω) : Vec d :=
  fun j => W i j (t m.succ) ω - W i j (t m.castSucc) ω
lemma brownianSample_aemeasurable_vecIncr (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    (t : Fin (k + 1) → ℝ≥0) (m : Fin k) :
    AEMeasurable (vecIncr W i t m) P :=
  aemeasurable_pi_lambda _ fun j =>
    (brownianSample_aemeasurable_W_eval hS i j (t m.succ)).sub
      (brownianSample_aemeasurable_W_eval hS i j (t m.castSucc))
theorem brownianSample_iIndepFun_vecIncr (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    {t : Fin (k + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (vecIncr W i t) P := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  rcases dyadic_path_version hS with ⟨W', Y', hS', hW'_meas, _, _, hae⟩
  have hW'_eval : ∀ j (s : ℝ≥0), Measurable (W' i j s) := fun j s =>
    (hW'_meas i j).comp (measurable_const.prodMk measurable_id)
  let Δ : Fin d → Fin k → Ω → ℝ :=
    fun j m ω => W' i j (t m.succ) ω - W' i j (t m.castSucc) ω
  have hΔ_meas : ∀ j m, Measurable (Δ j m) :=
    fun j m => (hW'_eval j (t m.succ)).sub (hW'_eval j (t m.castSucc))
  have h1 : iIndepFun (fun (j : Fin d) (ω : Ω) (m : Fin k) => Δ j m ω) P :=
    (brownianSample_iIndepFun_coord hS' i).comp
      (fun (_ : Fin d) (f : ℝ≥0 → ℝ) (m : Fin k) => f (t m.succ) - f (t m.castSucc))
      (fun _ => measurable_pi_lambda _ fun m : Fin k =>
        (measurable_pi_apply (t m.succ)).sub (measurable_pi_apply (t m.castSucc)))
  have h2 : ∀ j : Fin d, iIndepFun (Δ j) P :=
    fun j => (hS'.1 i j).toIsPreBrownianReal.hasIndepIncrements k t ht
  have hpair : iIndepFun (fun (p : Fin d × Fin k) ω => Δ p.1 p.2 ω) P :=
    iIndepFun_uncurry' hΔ_meas h1 h2
  have hswap : iIndepFun (fun (p : Fin k × Fin d) ω => Δ p.2 p.1 ω) P :=
    hpair.precomp Prod.swap_injective
  have _ : ∀ (m : Fin k) (j : Fin d), IsProbabilityMeasure (P.map (Δ j m)) :=
    fun m j => Measure.isProbabilityMeasure_map (hΔ_meas j m).aemeasurable
  have hind_W' : iIndepFun (vecIncr W' i t) P := by
    change iIndepFun (fun (m : Fin k) (ω : Ω) (j : Fin d) => Δ j m ω) P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun m => measurable_pi_lambda _ fun j => hΔ_meas j m)]
    have hcur : ⇑(MeasurableEquiv.curry (Fin k) (Fin d) ℝ) ∘
        (fun ω (p : Fin k × Fin d) => Δ p.2 p.1 ω) =
        fun ω m j => Δ j m ω := rfl
    have hmeas_swap : Measurable (fun ω (p : Fin k × Fin d) => Δ p.2 p.1 ω) :=
      measurable_pi_lambda _ fun p => hΔ_meas p.2 p.1
    have hmap_swap : P.map (fun ω (p : Fin k × Fin d) => Δ p.2 p.1 ω) =
        Measure.infinitePi (fun p : Fin k × Fin d => P.map (Δ p.2 p.1)) :=
      hswap.map_fun_eq_infinitePi_map (fun p => hΔ_meas p.2 p.1)
    change P.map (fun ω (m : Fin k) (j : Fin d) => Δ j m ω) =
      Measure.infinitePi (fun m : Fin k => P.map (fun ω (j : Fin d) => Δ j m ω))
    rw [← hcur, ← Measure.map_map (MeasurableEquiv.curry (Fin k) (Fin d) ℝ).measurable hmeas_swap,
      hmap_swap, Measure.infinitePi_map_curry (fun m j => P.map (Δ j m))]
    congr 1
    funext m
    have hm_coord : iIndepFun (fun j : Fin d => Δ j m) P :=
      hswap.precomp (g := fun j : Fin d => (m, j)) (fun _ _ h => (Prod.mk.inj h).2)
    exact (hm_coord.map_fun_eq_infinitePi_map (fun j => hΔ_meas j m)).symm
  refine hind_W'.congr fun m => ?_
  filter_upwards [hae] with ω hω
  funext j
  simp [vecIncr, hω.1]
lemma brownianSample_indepFun_Y_vecIncr (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    (t : Fin (k + 1) → ℝ≥0) :
    IndepFun (Y i) (fun ω (m : Fin k) => vecIncr W i t m ω) P := by
  have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (m : Fin k) (j : Fin d) =>
      w i j (t m.succ) - w i j (t m.castSucc)) := by
    refine measurable_pi_lambda _ fun m => measurable_pi_lambda _ fun j => ?_
    have h1 : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) => w i j (t m.succ)) :=
      (measurable_pi_apply (t m.succ)).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
    have h2 : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) => w i j (t m.castSucc)) :=
      (measurable_pi_apply (t m.castSucc)).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
    exact h1.sub h2
  exact hS.2.2.2.2.2.comp (measurable_pi_apply i) hψ
theorem brownianSample_map_Y_vecIncr (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    {t : Fin (k + 1) → ℝ≥0} (ht : Monotone t) :
    P.map (fun ω => (Y i ω, fun m : Fin k => vecIncr W i t m ω)) =
      μ.prod (Measure.pi fun m : Fin k => heatMeasure d (t m.succ - t m.castSucc)) := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hY : AEMeasurable (Y i) P := (hS.2.2.2.1 i).1
  have hΔ : AEMeasurable (fun ω (m : Fin k) => vecIncr W i t m ω) P :=
    aemeasurable_pi_lambda _ fun m => brownianSample_aemeasurable_vecIncr hS i t m
  rw [(brownianSample_indepFun_Y_vecIncr hS i t).map_prod_eq_prod_map_map hY hΔ,
    (hS.2.2.2.1 i).2,
    (brownianSample_iIndepFun_vecIncr hS i ht).map_fun_eq_pi_map
      (fun m => brownianSample_aemeasurable_vecIncr hS i t m)]
  congr 1
  congr 1
  funext m
  exact vector_increment_law_of_le hS i (ht (Fin.castSucc_le_succ m))
end VectorIncrements
def orderedChain {d : ℕ} :
    (k : ℕ) → ℝ≥0 → (Fin k → ℝ≥0) → (Fin k → Vec d → ℝ≥0∞) → Vec d → ℝ≥0∞
  | 0, _, _, _, _ => 1
  | k + 1, t₀, t, F, x =>
      heatOp (t 0 - t₀)
        (fun x₀ => F 0 x₀ * orderedChain k (t 0) (fun m => t m.succ) (fun m => F m.succ) x₀) x
lemma measurable_orderedChain {d : ℕ} :
    ∀ (k : ℕ) (t₀ : ℝ≥0) (t : Fin k → ℝ≥0) (F : Fin k → Vec d → ℝ≥0∞),
      (∀ m, Measurable (F m)) → Measurable (orderedChain k t₀ t F)
  | 0, _, _, _, _ => measurable_const
  | k + 1, t₀, t, F, hF => by
      change Measurable (heatOp (t 0 - t₀)
        (fun x₀ => F 0 x₀ * orderedChain k (t 0) (fun m => t m.succ) (fun m => F m.succ) x₀))
      exact measurable_heatOp (t 0 - t₀)
        ((hF 0).mul (measurable_orderedChain k (t 0) (fun m => t m.succ) (fun m => F m.succ)
          (fun m => hF m.succ)))
def partialSum {d : ℕ} {k : ℕ} (x : Vec d) (z : Fin k → Vec d) (m : Fin k) : Vec d :=
  x + ∑ r ∈ Finset.univ.filter (fun r : Fin k => r ≤ m), z r
lemma partialSum_zero {d : ℕ} {k : ℕ} (x : Vec d) (z : Fin (k + 1) → Vec d) :
    partialSum x z 0 = x + z 0 := by
  unfold partialSum
  have hfilt : Finset.univ.filter (fun r : Fin (k + 1) => r ≤ 0) = {0} := by
    ext r
    simp
  rw [hfilt, Finset.sum_singleton]
lemma partialSum_succ {d : ℕ} {k : ℕ} (x : Vec d) (z : Fin (k + 1) → Vec d) (m : Fin k) :
    partialSum x z m.succ = partialSum (x + z 0) (fun r => z r.succ) m := by
  unfold partialSum
  rw [add_assoc]
  congr 1
  let s₀ : Finset (Fin (k + 1)) := Finset.univ.filter (fun r : Fin (k + 1) => r ≤ m.succ)
  let s₁ : Finset (Fin k) := Finset.univ.filter (fun r : Fin k => r ≤ m)
  have h0mem : (0 : Fin (k + 1)) ∈ s₀ := by
    simp [s₀]
  rw [← Finset.add_sum_erase s₀ z h0mem]
  congr 1
  symm
  refine Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [s₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Fin.succ_ne_zero r, Fin.succ_le_succ_iff.mpr hr⟩
  · intro a _ b _ h
    exact Fin.succ_injective _ h
  · intro r hr
    simp only [Finset.mem_coe, s₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and] at hr
    rcases Fin.eq_succ_of_ne_zero hr.1 with ⟨r', rfl⟩
    refine ⟨r', ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.succ_le_succ_iff.mp hr.2
  · intro _ _
    rfl
lemma measurable_partialSum {d : ℕ} {k : ℕ} (m : Fin k) :
    Measurable (fun p : Vec d × (Fin k → Vec d) => partialSum p.1 p.2 m) := by
  unfold partialSum
  refine measurable_fst.add ?_
  refine Finset.measurable_sum _ fun r _ => ?_
  exact (measurable_pi_apply r).comp measurable_snd
def consTime {k : ℕ} (t₀ : ℝ≥0) (t : Fin k → ℝ≥0) : Fin (k + 1) → ℝ≥0 :=
  Fin.cons (α := fun _ => ℝ≥0) t₀ t
lemma lintegral_pi_partialSum {d : ℕ} :
    ∀ (k : ℕ) (t₀ : ℝ≥0) (t : Fin k → ℝ≥0) (F : Fin k → Vec d → ℝ≥0∞),
      (∀ m, Measurable (F m)) →
      ∀ x : Vec d,
        ∫⁻ z, (∏ m : Fin k, F m (partialSum x z m))
          ∂Measure.pi (fun m : Fin k =>
            heatMeasure d (consTime t₀ t m.succ - consTime t₀ t m.castSucc)) =
          orderedChain k t₀ t F x
  | 0, _, _, _, _, _ => by
      simp only [orderedChain, Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      have h1 : (Set.univ : Set (Fin 0 → Vec d)) = Set.univ.pi (fun _ => Set.univ) := by
        ext z; simp
      rw [h1, Measure.pi_pi]
      simp
  | k + 1, t₀, t, F, hF, x => by
      let μs : Fin (k + 1) → Measure (Vec d) :=
        fun m => heatMeasure d (consTime t₀ t m.succ - consTime t₀ t m.castSucc)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Vec d) 0
      have hmp := measurePreserving_piFinSuccAbove μs 0
      let G : Vec d × (Fin k → Vec d) → ℝ≥0∞ := fun p =>
        F 0 (x + p.1) * ∏ m : Fin k, F m.succ (partialSum (x + p.1) p.2 m)
      have hG_meas : Measurable G := by
        refine ((hF 0).comp (measurable_const.add measurable_fst)).mul ?_
        refine Finset.measurable_prod Finset.univ fun m _ => ?_
        exact (hF m.succ).comp ((measurable_partialSum m).comp
          ((measurable_const.add measurable_fst).prodMk measurable_snd))
      have hcomp : ∀ z : Fin (k + 1) → Vec d,
          (∏ m : Fin (k + 1), F m (partialSum x z m)) = G (e z) := by
        intro z
        rw [Fin.prod_univ_succ, partialSum_zero]
        dsimp only [G, e, MeasurableEquiv.piFinSuccAbove_apply]
        congr 1
        refine Finset.prod_congr rfl fun m _ => ?_
        rw [partialSum_succ]
        rfl
      have hstep : ∀ m : Fin k,
          μs m.succ = heatMeasure d
            (consTime (t 0) (fun r => t r.succ) m.succ -
              consTime (t 0) (fun r => t r.succ) m.castSucc) := by
        intro m
        cases k with
        | zero => exact Fin.elim0 m
        | succ k' =>
            dsimp only [μs, consTime]
            cases m using Fin.cases with
            | zero => rfl
            | succ r => rfl
      simp_rw [hcomp]
      rw [hmp.lintegral_comp hG_meas, lintegral_prod _ hG_meas.aemeasurable]
      change ∫⁻ z₀, (∫⁻ zt, G (z₀, zt) ∂Measure.pi (fun m : Fin k => μs (Fin.succAbove 0 m)))
          ∂μs 0 =
        heatOp (t 0 - t₀)
          (fun x₀ => F 0 x₀ * orderedChain k (t 0) (fun m => t m.succ) (fun m => F m.succ) x₀) x
      unfold heatOp
      have hμ0 : μs 0 = heatMeasure d (t 0 - t₀) := by simp [μs, consTime]
      rw [hμ0]
      refine lintegral_congr fun z₀ => ?_
      have hpull : ∫⁻ zt, G (z₀, zt) ∂Measure.pi (fun m : Fin k => μs (Fin.succAbove 0 m)) =
          F 0 (x + z₀) *
            ∫⁻ zt, (∏ m : Fin k, F m.succ (partialSum (x + z₀) zt m))
              ∂Measure.pi (fun m : Fin k => μs (Fin.succAbove 0 m)) := by
        dsimp only [G]
        rw [lintegral_const_mul]
        refine Finset.measurable_prod Finset.univ fun m _ => ?_
        exact (hF m.succ).comp ((measurable_partialSum m).comp (measurable_const.prodMk measurable_id))
      rw [hpull]
      congr 1
      have hpi_eq : Measure.pi (fun m : Fin k => μs (Fin.succAbove 0 m)) =
          Measure.pi (fun m : Fin k =>
            heatMeasure d (consTime (t 0) (fun r => t r.succ) m.succ -
              consTime (t 0) (fun r => t r.succ) m.castSucc)) := by
        congr 1
        funext m
        simpa [Fin.succAbove_zero] using hstep m
      rw [hpi_eq]
      exact lintegral_pi_partialSum k (t 0) (fun r => t r.succ) (fun r => F r.succ)
        (fun r => hF r.succ) (x + z₀)
lemma telescope_vecIncr {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (i : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ω : Ω)
    (h0 : ∀ j : Fin d, W i j 0 ω = 0) (m : Fin k) :
    partialSum (Y i ω) (fun r => vecIncr W i (consTime 0 t) r ω) m =
      path W Y i ω (t m : ℝ) := by
  ext j
  simp only [partialSum, path, Real.toNNReal_coe, Pi.add_apply, Finset.sum_apply, vecIncr]
  congr 1
  have htel : ∀ n : ℕ, (hn : n < k) →
      ∑ r ∈ Finset.univ.filter (fun r : Fin k => r ≤ ⟨n, hn⟩),
        (W i j (consTime 0 t r.succ) ω - W i j (consTime 0 t r.castSucc) ω) =
        W i j (t ⟨n, hn⟩) ω := by
    intro n
    induction n with
    | zero =>
        intro hn
        have hfilt : Finset.univ.filter (fun r : Fin k => r ≤ ⟨0, hn⟩) = {⟨0, hn⟩} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
            Fin.le_def]
          omega
        rw [hfilt, Finset.sum_singleton]
        change W i j (t ⟨0, hn⟩) ω - W i j 0 ω = W i j (t ⟨0, hn⟩) ω
        rw [h0 j, sub_zero]
    | succ n ih =>
        intro hn
        have hn' : n < k := Nat.lt_of_succ_lt hn
        have hsplit : Finset.univ.filter (fun r : Fin k => r ≤ ⟨n + 1, hn⟩) =
            insert ⟨n + 1, hn⟩ (Finset.univ.filter (fun r : Fin k => r ≤ ⟨n, hn'⟩)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            Fin.le_def]
          omega
        have hnotmem : (⟨n + 1, hn⟩ : Fin k) ∉
            Finset.univ.filter (fun r : Fin k => r ≤ ⟨n, hn'⟩) := by
          simp [Fin.le_def]
        rw [hsplit, Finset.sum_insert hnotmem, ih hn']
        have hsucc : consTime 0 t (⟨n + 1, hn⟩ : Fin k).succ = t ⟨n + 1, hn⟩ := rfl
        have hcast : consTime 0 t (⟨n + 1, hn⟩ : Fin k).castSucc = t ⟨n, hn'⟩ := rfl
        rw [hsucc, hcast]
        ring
  exact htel m.1 m.2
lemma monotone_consTime_zero {k : ℕ} {t : Fin k → ℝ≥0} (ht : Monotone t) :
    Monotone (consTime 0 t) := by
  intro a b hab
  cases a using Fin.cases with
  | zero => simp [consTime]
  | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (by simp)
      | succ b' =>
          simp only [consTime, Fin.cons_succ]
          exact ht (Fin.succ_le_succ_iff.mp hab)
section OrderedFormulas
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
theorem ordered_k_time_formula (hS : BrownianSample P W Y μ) (i : ℕ) {k : ℕ}
    {t : Fin k → ℝ≥0} (ht : Monotone t) {F : Fin k → Vec d → ℝ≥0∞}
    (hF : ∀ m, Measurable (F m)) :
    ∫⁻ ω, (∏ m : Fin k, F m (path W Y i ω (t m : ℝ))) ∂P =
      ∫⁻ y, orderedChain k 0 t F y ∂μ := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have h0 : ∀ᵐ ω ∂P, ∀ j : Fin d, W i j 0 ω = 0 :=
    MeasureTheory.ae_all_iff.mpr fun j => (hS.1 i j).toIsPreBrownianReal.eval_zero_ae_eq_zero
  let Φ : Vec d × (Fin k → Vec d) → ℝ≥0∞ :=
    fun p => ∏ m : Fin k, F m (partialSum p.1 p.2 m)
  have hΦ_meas : Measurable Φ :=
    Finset.measurable_prod Finset.univ fun m _ => (hF m).comp (measurable_partialSum m)
  have hpair_meas : AEMeasurable
      (fun ω => (Y i ω, fun m : Fin k => vecIncr W i (consTime 0 t) m ω)) P :=
    (hS.2.2.2.1 i).1.prodMk
      (aemeasurable_pi_lambda _ fun m => brownianSample_aemeasurable_vecIncr hS i (consTime 0 t) m)
  have hae : (fun ω => ∏ m : Fin k, F m (path W Y i ω (t m : ℝ))) =ᵐ[P]
      fun ω => Φ (Y i ω, fun m : Fin k => vecIncr W i (consTime 0 t) m ω) := by
    filter_upwards [h0] with ω hω
    dsimp [Φ]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [telescope_vecIncr W Y i t ω hω m]
  rw [lintegral_congr_ae hae,
    ← lintegral_map' hΦ_meas.aemeasurable hpair_meas,
    brownianSample_map_Y_vecIncr hS i (monotone_consTime_zero ht),
    lintegral_prod _ hΦ_meas.aemeasurable]
  refine lintegral_congr fun y => ?_
  exact lintegral_pi_partialSum k 0 t F hF y
theorem ordered_two_time_heatOp (hS : BrownianSample P W Y μ) (i : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) {F₁ F₂ : Vec d → ℝ≥0∞}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) :
    ∫⁻ ω, F₁ (path W Y i ω (s : ℝ)) * F₂ (path W Y i ω (t : ℝ)) ∂P =
      ∫⁻ y, heatOp s (fun x₁ => F₁ x₁ * heatOp (t - s) F₂ x₁) y ∂μ := by
  let τ : Fin 2 → ℝ≥0 := ![s, t]
  have hτ : Monotone τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [τ]
  let F : Fin 2 → Vec d → ℝ≥0∞ := ![F₁, F₂]
  have hF : ∀ m : Fin 2, Measurable (F m) := by
    intro m
    fin_cases m
    · exact hF₁
    · exact hF₂
  have h := ordered_k_time_formula hS i hτ hF
  simpa [τ, F, Fin.prod_univ_two, orderedChain, heatOp] using h
theorem ordered_two_time_formula (hS : BrownianSample P W Y μ) (i : ℕ)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) {F₁ F₂ : Vec d → ℝ≥0∞}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) :
    ∫⁻ ω, F₁ (path W Y i ω (s : ℝ)) * F₂ (path W Y i ω (t : ℝ)) ∂P =
      ∫⁻ y, (∫⁻ x₁, F₁ x₁ *
        (∫⁻ x₂, F₂ x₂ * heatKernelENNReal d (t - s) (x₂ - x₁)) *
        heatKernelENNReal d s (x₁ - y)) ∂μ := by
  rw [ordered_two_time_heatOp hS i hst.le hF₁ hF₂]
  have hs0 : s ≠ 0 := hs.ne'
  have hts0 : t - s ≠ 0 := (tsub_pos_of_lt hst).ne'
  have hmul : Measurable (fun x₁ : Vec d => F₁ x₁ * heatOp (t - s) F₂ x₁) :=
    hF₁.mul (measurable_heatOp (t - s) hF₂)
  refine lintegral_congr fun y => ?_
  rw [heatOp_eq_lintegral_kernel hs0 hmul]
  refine lintegral_congr fun x₁ => ?_
  rw [heatOp_eq_lintegral_kernel hts0 hF₂]
end OrderedFormulas
def wrapCube {d : ℕ} (x : Vec d) : Vec d :=
  fun j => Int.fract (x j)
lemma measurable_wrapCube (d : ℕ) : Measurable (wrapCube (d := d)) :=
  measurable_pi_lambda _ fun j => measurable_fract.comp (measurable_pi_apply j)
lemma wrapCube_add_wrapCube {d : ℕ} (x z : Vec d) :
    wrapCube (wrapCube x + z) = wrapCube (x + z) := by
  funext j
  simp only [wrapCube, Pi.add_apply]
  have h1 : Int.fract (x j) + z j = (x j + z j) + (-(⌊x j⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; ring
  rw [h1]
  simpa [Int.cast_neg] using Int.fract_add_intCast (x j + z j) (-⌊x j⌋)
lemma wrapCube_mem_fundamentalCube {d : ℕ} (x : Vec d) :
    wrapCube x ∈ fundamentalCube d := by
  intro j
  exact ⟨Int.fract_nonneg (x j), Int.fract_lt_one (x j)⟩
lemma measurableSet_fundamentalCube (d : ℕ) : MeasurableSet (fundamentalCube d) := by
  have heq : fundamentalCube d = Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [fundamentalCube, Set.mem_Ico]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
lemma volume_restrict_fundamentalCube (d : ℕ) :
    (volume : Measure (Vec d)).restrict (fundamentalCube d) =
      Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
  have heq : fundamentalCube d = Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [fundamentalCube, Set.mem_Ico]
  rw [heq, volume_pi, Measure.restrict_pi_pi]
lemma volume_fundamentalCube (d : ℕ) :
    (volume : Measure (Vec d)) (fundamentalCube d) = 1 := by
  have heq : fundamentalCube d = Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [fundamentalCube, Set.mem_Ico]
  rw [heq, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]
lemma measurePreserving_fract_add (c : ℝ) :
    MeasurePreserving (fun x : ℝ => Int.fract (x + c))
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
  have hm : Measurable (fun x : ℝ => Int.fract (x + c)) :=
    measurable_fract.comp (measurable_id.add measurable_const)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  let a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hfract_shift : ∀ x : ℝ, Int.fract (x + c) = Int.fract (x + a) := by
    intro x
    have hc : x + c = (x + a) + (⌊c⌋ : ℝ) := by
      dsimp [a]; rw [Int.fract]; ring
    rw [hc, Int.fract_add_intCast]
  have hsplit : Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 - a) ∪ Set.Ico (1 - a) 1 := by
    ext x
    simp only [Set.mem_Ico, Set.mem_union]
    constructor
    · intro ⟨h0, h1⟩
      by_cases hx : x < 1 - a
      · exact Or.inl ⟨h0, hx⟩
      · exact Or.inr ⟨not_lt.mp hx, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 - a)) (Set.Ico (1 - a) 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have h1 : (fun x : ℝ => Int.fract (x + c)) ⁻¹' s ∩ Set.Ico (0 : ℝ) (1 - a) =
      (fun x : ℝ => x + a) ⁻¹' (s ∩ Set.Ico a 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · intro ⟨hxs, hx0, hx1⟩
      rw [hfract_shift x, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hxs
      exact ⟨hxs, by linarith, by linarith⟩
    · intro ⟨hxs, hxa0, hxa1⟩
      have hx0 : 0 ≤ x := by linarith
      have hx1 : x < 1 - a := by linarith
      rw [hfract_shift x, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact ⟨hxs, hx0, hx1⟩
  have h2 : (fun x : ℝ => Int.fract (x + c)) ⁻¹' s ∩ Set.Ico (1 - a) 1 =
      (fun x : ℝ => x + (a - 1)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) a) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · intro ⟨hxs, hx0, hx1⟩
      have hfr : Int.fract (x + a) = x + (a - 1) := by
        have hEq : x + a = (x + (a - 1)) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfract_shift x, hfr] at hxs
      exact ⟨hxs, by linarith, by linarith⟩
    · intro ⟨hxs, hxa0, hxa1⟩
      have hx0 : 1 - a ≤ x := by linarith
      have hx1 : x < 1 := by linarith
      have hfr : Int.fract (x + a) = x + (a - 1) := by
        have hEq : x + a = (x + (a - 1)) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [hEq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfract_shift x, hfr]
      exact ⟨hxs, hx0, hx1⟩
  have hsplit_s : s ∩ Set.Ico (0 : ℝ) 1 = (s ∩ Set.Ico a 1) ∪ (s ∩ Set.Ico (0 : ℝ) a) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union]
    constructor
    · intro ⟨hxs, hx0, hx1⟩
      by_cases hxa : x < a
      · exact Or.inr ⟨hxs, hx0, hxa⟩
      · exact Or.inl ⟨hxs, not_lt.mp hxa, hx1⟩
    · rintro (⟨hxs, h0, h1⟩ | ⟨hxs, h0, h1⟩) <;> exact ⟨hxs, by linarith, by linarith⟩
  have hdisj_s : Disjoint (s ∩ Set.Ico a 1) (s ∩ Set.Ico (0 : ℝ) a) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2.1, hx2.2.2]
  conv_lhs => rw [hsplit]
  rw [Set.inter_union_distrib_left,
    measure_union (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
      ((hm hs).inter measurableSet_Ico),
    h1, h2, measure_preimage_add_right, measure_preimage_add_right,
    ← measure_union hdisj_s (hs.inter measurableSet_Ico), ← hsplit_s]
lemma measurePreserving_wrapCube_add {d : ℕ} (z : Vec d) :
    MeasurePreserving (fun x : Vec d => wrapCube (x + z))
      ((volume : Measure (Vec d)).restrict (fundamentalCube d))
      ((volume : Measure (Vec d)).restrict (fundamentalCube d)) := by
  have hm : Measurable (fun x : Vec d => wrapCube (x + z)) :=
    (measurable_wrapCube d).comp (measurable_id.add measurable_const)
  refine ⟨hm, ?_⟩
  rw [volume_restrict_fundamentalCube d]
  have hcomp : (fun x : Vec d => wrapCube (x + z)) =
      fun x (j : Fin d) => Int.fract (x j + z j) := rfl
  rw [hcomp]
  have h1 : ∀ j : Fin d,
      Measure.map (fun r : ℝ => Int.fract (r + z j))
        ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) =
        (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) :=
    fun j => (measurePreserving_fract_add (z j)).map_eq
  have hpi := Measure.pi_map_pi
    (μ := fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
    (f := fun (j : Fin d) (r : ℝ) => Int.fract (r + z j))
    (fun j => (measurable_fract.comp (measurable_id.add measurable_const)).aemeasurable)
  rw [hpi]
  congr 1
  funext j
  exact h1 j
section TorusMoments
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
theorem torus_position_law
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (t : ℝ) :
    P.map (fun ω => wrapCube (path W Y 0 ω t)) =
      (volume : Measure (Vec d)).restrict (fundamentalCube d) := by
  ext s hs
  have hmeas_pt : AEMeasurable (fun ω => wrapCube (path W Y 0 ω t)) P :=
    (measurable_wrapCube d).comp_aemeasurable
      (aemeasurable_pi_lambda _ fun j =>
        ((measurable_pi_apply j).comp_aemeasurable (hS.2.2.2.1 0).1).add
          (brownianSample_aemeasurable_W_eval hS 0 j t.toNNReal))
  have hind : Measurable (s.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hs
  have hcomp_meas : Measurable (fun x : Vec d => s.indicator (1 : Vec d → ℝ≥0∞) (wrapCube x)) :=
    hind.comp (measurable_wrapCube d)
  rw [← lintegral_indicator_one hs, lintegral_map' hind.aemeasurable hmeas_pt,
    lintegral_path_eval hS 0 t hcomp_meas]
  unfold heatOp
  have hmeas_prod : Measurable (fun p : Vec d × Vec d =>
      s.indicator (1 : Vec d → ℝ≥0∞) (wrapCube (p.1 + p.2))) :=
    hcomp_meas.comp (measurable_fst.add measurable_snd)
  rw [← lintegral_prod _ hmeas_prod.aemeasurable, lintegral_prod_symm' _ hmeas_prod]
  have hinner : ∀ z : Vec d,
      ∫⁻ y in fundamentalCube d, s.indicator (1 : Vec d → ℝ≥0∞) (wrapCube (y + z)) =
        (volume : Measure (Vec d)).restrict (fundamentalCube d) s := by
    intro z
    have hmp := measurePreserving_wrapCube_add z
    rw [← lintegral_indicator_one hs, ← hmp.lintegral_comp hind]
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]
theorem torus_first_moment
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (T : ℝ) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ∂P =
      ENNReal.ofReal T * ∫⁻ x in fundamentalCube d, f x := by
  rw [brownianSample_lintegral_torusOccupation hS T hf]
  have hconst : ∀ t : ℝ,
      ∫⁻ ω, f (wrapCube (path W Y 0 ω t)) ∂P = ∫⁻ x in fundamentalCube d, f x := by
    intro t
    have hmeas_pt : AEMeasurable (fun ω => wrapCube (path W Y 0 ω t)) P :=
      (measurable_wrapCube d).comp_aemeasurable
        (aemeasurable_pi_lambda _ fun j =>
          ((measurable_pi_apply j).comp_aemeasurable (hS.2.2.2.1 0).1).add
            (brownianSample_aemeasurable_W_eval hS 0 j t.toNNReal))
    rw [← lintegral_map' hf.aemeasurable hmeas_pt, torus_position_law hS t]
  have heq : (fun t : ℝ => ∫⁻ ω, f (fun j => Int.fract (path W Y 0 ω t j)) ∂P) =
      fun _ => ∫⁻ x in fundamentalCube d, f x := funext hconst
  rw [heq, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, mul_comm]
theorem torus_first_moment_apply
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (T : ℝ) {s : Set (Vec d)} (hs : MeasurableSet s) :
    ∫⁻ ω, torusOccupation W Y T ω s ∂P =
      ENNReal.ofReal T * (volume : Measure (Vec d)) (s ∩ fundamentalCube d) := by
  have hind : Measurable (s.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hs
  have h1 : ∀ ω, torusOccupation W Y T ω s =
      ∫⁻ x, s.indicator (1 : Vec d → ℝ≥0∞) x ∂(torusOccupation W Y T ω) := by
    intro ω
    rw [lintegral_indicator_one hs]
  simp_rw [h1]
  rw [torus_first_moment hS T hind, lintegral_indicator_one hs, Measure.restrict_apply hs]
lemma torusOccupation_fundamentalCube
    {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (W : Motion d Ω) (Y : ℕ → Ω → Vec d) (T : ℝ) (ω : Ω)
    (hcont : ∀ j : Fin d, Continuous (fun t : ℝ≥0 => W 0 j t ω)) :
    torusOccupation W Y T ω (fundamentalCube d) = ENNReal.ofReal T := by
  unfold torusOccupation
  have hm : Measurable (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j)) :=
    measurable_pi_lambda _ fun j =>
      measurable_fract.comp
        (measurable_const.add ((hcont j).measurable.comp continuous_real_toNNReal.measurable))
  rw [Measure.map_apply hm (measurableSet_fundamentalCube d)]
  have hpre : (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j)) ⁻¹' fundamentalCube d = Set.univ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact wrapCube_mem_fundamentalCube (path W Y 0 ω t)
  rw [hpre, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
theorem torus_two_time_formula
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    {s t : ℝ≥0} (hst : s ≤ t) {F₁ F₂ : Vec d → ℝ≥0∞}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) :
    ∫⁻ ω, F₁ (wrapCube (path W Y 0 ω (s : ℝ))) * F₂ (wrapCube (path W Y 0 ω (t : ℝ))) ∂P =
      ∫⁻ x in fundamentalCube d, F₁ x * heatOp (t - s) (F₂ ∘ wrapCube) x := by
  have h := ordered_two_time_heatOp hS 0 hst
    (hF₁.comp (measurable_wrapCube d)) (hF₂.comp (measurable_wrapCube d))
  dsimp only [Function.comp_apply] at h
  rw [h]
  let g : Vec d → ℝ≥0∞ := fun x => F₁ x * heatOp (t - s) (F₂ ∘ wrapCube) x
  have hg : Measurable g :=
    hF₁.mul (measurable_heatOp (t - s) (hF₂.comp (measurable_wrapCube d)))
  have hwrap : ∀ x : Vec d,
      F₁ (wrapCube x) * heatOp (t - s) (F₂ ∘ wrapCube) x = g (wrapCube x) := by
    intro x
    dsimp only [g, heatOp]
    congr 1
    refine lintegral_congr fun z => ?_
    simp only [Function.comp_apply, wrapCube_add_wrapCube]
  have houter : ∀ y : Vec d,
      heatOp s (fun x₁ => F₁ (wrapCube x₁) * heatOp (t - s) (F₂ ∘ wrapCube) x₁) y =
        ∫⁻ z, g (wrapCube (y + z)) ∂heatMeasure d s := by
    intro y
    unfold heatOp
    refine lintegral_congr fun z => ?_
    exact hwrap (y + z)
  simp_rw [houter]
  have hmeas_prod : Measurable (fun p : Vec d × Vec d => g (wrapCube (p.1 + p.2))) :=
    (hg.comp (measurable_wrapCube d)).comp (measurable_fst.add measurable_snd)
  rw [← lintegral_prod _ hmeas_prod.aemeasurable, lintegral_prod_symm' _ hmeas_prod]
  have hinner : ∀ z : Vec d,
      ∫⁻ y in fundamentalCube d, g (wrapCube (y + z)) = ∫⁻ x in fundamentalCube d, g x := by
    intro z
    exact (measurePreserving_wrapCube_add z).lintegral_comp hg
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  rfl
theorem torus_second_moment_formula
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (T : ℝ) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ^ 2 ∂P =
      2 * ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ t in Set.Icc s T,
        ∫⁻ x in fundamentalCube d, f x * heatOp (t.toNNReal - s.toNNReal) (f ∘ wrapCube) x := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let W' := dyadicMotionVersion hS
  let Y' := dyadicInitialVersion hS
  have hae := ae_dyadicVersion_eq hS
  have hpath_meas : Measurable (fun p : ℝ × Ω => wrapCube (path W' Y' 0 p.2 p.1)) :=
    (measurable_wrapCube d).comp (measurable_path_dyadicVersion hS 0)
  have hf_meas : Measurable (fun p : ℝ × Ω => f (wrapCube (path W' Y' 0 p.2 p.1))) :=
    hf.comp hpath_meas
  let μT : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) T)
  have hsq : ∫⁻ ω, (∫⁻ x, f x ∂(torusOccupation W Y T ω)) ^ 2 ∂P =
      ∫⁻ ω, (∫⁻ p : ℝ × ℝ,
        f (wrapCube (path W' Y' 0 ω p.1)) * f (wrapCube (path W' Y' 0 ω p.2)) ∂μT.prod μT) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hfun : (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j)) =
        fun t => wrapCube (path W' Y' 0 ω t) := by
      funext t j
      simp [wrapCube, path, W', Y', hω.1, hω.2]
    have hω_meas : Measurable (fun t : ℝ => wrapCube (path W' Y' 0 ω t)) :=
      hpath_meas.comp (measurable_id.prodMk measurable_const)
    have hfw : Measurable (fun t : ℝ => f (wrapCube (path W' Y' 0 ω t))) := hf.comp hω_meas
    unfold torusOccupation
    rw [hfun, lintegral_map hf hω_meas, pow_two]
    exact (lintegral_prod_mul (μ := μT) (ν := μT) hfw.aemeasurable hfw.aemeasurable).symm
  have hjoint : Measurable (fun q : (ℝ × ℝ) × Ω =>
      f (wrapCube (path W' Y' 0 q.2 q.1.1)) * f (wrapCube (path W' Y' 0 q.2 q.1.2))) :=
    (hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [hsq, ← lintegral_prod_symm' (μ := μT.prod μT) (ν := P) _ hjoint,
    lintegral_prod _ hjoint.aemeasurable]
  let G : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ∫⁻ ω, f (wrapCube (path W Y 0 ω p.1)) * f (wrapCube (path W Y 0 ω p.2)) ∂P
  have hG_eq : ∀ p : ℝ × ℝ,
      ∫⁻ ω, f (wrapCube (path W' Y' 0 ω p.1)) * f (wrapCube (path W' Y' 0 ω p.2)) ∂P = G p := by
    intro p
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hp1 : path W' Y' 0 ω p.1 = path W Y 0 ω p.1 := by
      funext j; simp [path, W', Y', hω.1, hω.2]
    have hp2 : path W' Y' 0 ω p.2 = path W Y 0 ω p.2 := by
      funext j; simp [path, W', Y', hω.1, hω.2]
    rw [hp1, hp2]
  simp_rw [hG_eq]
  have hG_meas : Measurable G := by
    have heqG : G = fun p => ∫⁻ ω,
        f (wrapCube (path W' Y' 0 ω p.1)) * f (wrapCube (path W' Y' 0 ω p.2)) ∂P :=
      funext fun p => (hG_eq p).symm
    rw [heqG]
    exact hjoint.lintegral_prod_right'
  let U : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let L : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hU_meas : MeasurableSet U := measurableSet_le measurable_fst measurable_snd
  have hL_meas : MeasurableSet L := measurableSet_lt measurable_snd measurable_fst
  have hunion : U ∪ L = Set.univ := by
    ext p
    simp only [U, L, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt p.1 p.2
  have hdisj : Disjoint U L := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact not_lt.mpr (show p.1 ≤ p.2 from hp1) (show p.2 < p.1 from hp2)
  rw [← setLIntegral_univ, ← hunion, lintegral_union hL_meas hdisj]
  have hswap_eq : ∫⁻ p in L, G p ∂μT.prod μT = ∫⁻ p in U, G p ∂μT.prod μT := by
    have hdiag : (μT.prod μT) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hmeas_diag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.prod_apply hmeas_diag]
      have hzero : ∀ s : ℝ, μT (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
        intro s
        have hsing : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {s} := by
          ext t; simp [eq_comm]
        rw [hsing, Measure.restrict_apply (measurableSet_singleton s)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      simp_rw [hzero, lintegral_zero]
    have hsymm : ∀ p : ℝ × ℝ, G (Prod.swap p) = G p := by
      intro p
      dsimp only [G, Prod.swap]
      refine lintegral_congr fun ω => mul_comm _ _
    have hmp_swap := Measure.measurePreserving_swap (μ := μT) (ν := μT)
    let U' : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hU'_meas : MeasurableSet U' := measurableSet_lt measurable_fst measurable_snd
    have h1 : ∫⁻ p in L, G p ∂μT.prod μT = ∫⁻ p in U', G p ∂μT.prod μT := by
      rw [← lintegral_indicator hL_meas, ← lintegral_indicator hU'_meas,
        ← hmp_swap.lintegral_comp (hG_meas.indicator hU'_meas)]
      refine lintegral_congr fun p => ?_
      by_cases hp : p.2 < p.1
      · simp [L, U', hp, hsymm p]
      · simp [L, U', hp]
    rw [h1]
    refine setLIntegral_congr ?_
    have hdiff : U' =ᵐ[μT.prod μT] U := by
      refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hdiag) ?_
      intro p hp
      have hne : p.1 ≠ p.2 := hp
      exact propext ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hne⟩
    exact hdiff
  rw [hswap_eq, ← two_mul]
  congr 1
  rw [← lintegral_indicator hU_meas, lintegral_prod _ (hG_meas.indicator hU_meas).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hrestrict : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
      U.indicator G (s, t) =
        (Set.Ici s).indicator
          (fun t => ∫⁻ x in fundamentalCube d,
            f x * heatOp (t.toNNReal - s.toNNReal) (f ∘ wrapCube) x) t := by
    intro t ht
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hst), Set.indicator_of_mem (by simpa [U] using hst)]
      have hst_nn : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
      have hform := torus_two_time_formula hS hst_nn hf hf
      simpa [G, Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1] using hform
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici s from by simpa [Set.mem_Ici] using hst),
        Set.indicator_of_notMem (by simpa [U] using hst)]
  have h_eq1 : ∫⁻ t in Set.Icc (0 : ℝ) T, U.indicator G (s, t) =
      ∫⁻ t in Set.Icc (0 : ℝ) T, (Set.Ici s).indicator
        (fun t => ∫⁻ x in fundamentalCube d,
          f x * heatOp (t.toNNReal - s.toNNReal) (f ∘ wrapCube) x) t :=
    setLIntegral_congr_fun measurableSet_Icc hrestrict
  rw [h_eq1, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hinter : Set.Ici s ∩ Set.Icc (0 : ℝ) T = Set.Icc s T := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · intro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · intro ⟨h1, h2⟩; exact ⟨h1, le_trans hs.1 h1, h2⟩
  rw [hinter]
end TorusMoments
section Scaling
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
def scaleMotion (a : ℝ) (W : Motion d Ω) : Motion d Ω :=
  fun i j t ω => a⁻¹ * W i j (Real.toNNReal (a ^ 2) * t) ω
lemma brownianSample_scaleMotion (hS : BrownianSample P W Y μ) {a : ℝ} (ha : 0 < a) :
    BrownianSample P (scaleMotion a W) (fun i => (fun x : Vec d => a⁻¹ • x) ∘ Y i)
      (μ.map (fun x : Vec d => a⁻¹ • x)) := by
  let c : ℝ≥0 := Real.toNNReal (a ^ 2)
  have hc_coe : (c : ℝ) = a ^ 2 := Real.coe_toNNReal (a ^ 2) (sq_nonneg a)
  have hc : c ≠ 0 := by
    intro h0
    have : (c : ℝ) = 0 := congrArg NNReal.toReal h0
    linarith [sq_pos_of_pos ha]
  have hsqrt : Real.sqrt (c : ℝ) = a := by
    rw [hc_coe, Real.sqrt_sq ha.le]
  have hsmul := brownianSample_smul hS hc
  have hW_eq : (fun i j t ω => (Real.sqrt (c : ℝ))⁻¹ * W i j (c * t) ω) = scaleMotion a W := by
    funext i j t ω
    rw [hsqrt]
    rfl
  rw [hW_eq] at hsmul
  exact brownianSample_map_initial hsmul (measurable_const_smul a⁻¹)
omit [MeasurableSpace Ω] in
lemma singleOccupation_scale {a : ℝ} (ha : 0 < a) (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (i : ℕ) (ω : Ω)
    (hcont : ∀ j : Fin d, Continuous (fun t : ℝ≥0 => W i j t ω)) :
    Measure.map (path (scaleMotion a W) (fun k => (fun x : Vec d => a⁻¹ • x) ∘ Y k) i ω)
        (volume.restrict (Set.Ici (0 : ℝ))) =
      ENNReal.ofReal (a ^ 2)⁻¹ •
        Measure.map (fun x : Vec d => a⁻¹ • x)
          (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) := by
  let c : ℝ := a ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos ha
  have hmul_meas : Measurable (fun t : ℝ => c * t) := measurable_const.mul measurable_id
  have hpath_meas : Measurable (path W Y i ω) :=
    measurable_pi_lambda _ fun j =>
      measurable_const.add ((hcont j).measurable.comp continuous_real_toNNReal.measurable)
  have hcomp : path (scaleMotion a W) (fun k => (fun x : Vec d => a⁻¹ • x) ∘ Y k) i ω =
      (fun x : Vec d => a⁻¹ • x) ∘ path W Y i ω ∘ fun t : ℝ => c * t := by
    funext t j
    simp only [Function.comp_apply, path, scaleMotion, Pi.smul_apply, smul_eq_mul, c]
    have hnn : Real.toNNReal (a ^ 2) * t.toNNReal = (a ^ 2 * t).toNNReal :=
      (Real.toNNReal_mul (sq_nonneg a)).symm
    rw [hnn, mul_add]
  have hvol : Measure.map (fun t : ℝ => c * t) (volume.restrict (Set.Ici (0 : ℝ))) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Set.Ici (0 : ℝ)) := by
    ext s hs
    rw [Measure.map_apply hmul_meas hs,
      Measure.restrict_apply (hmul_meas hs),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hpre : (fun t : ℝ => c * t) ⁻¹' s ∩ Set.Ici (0 : ℝ) =
        (fun t : ℝ => c * t) ⁻¹' (s ∩ Set.Ici (0 : ℝ)) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, mul_nonneg hc_pos.le h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, nonneg_of_mul_nonneg_right h2 hc_pos⟩⟩
    rw [hpre, Real.volume_preimage_mul_left hc_pos.ne', abs_of_pos (inv_pos.mpr hc_pos)]
  rw [hcomp, ← Measure.map_map (measurable_const_smul a⁻¹) (hpath_meas.comp hmul_meas),
    ← Measure.map_map hpath_meas hmul_meas,
    hvol, Measure.map_smul, Measure.map_smul]
theorem ballOccupation_scale_law
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : Motion d Ω₁} {W₂ : Motion d Ω₂}
    {Y₁ : ℕ → Ω₁ → Vec d} {Y₂ : ℕ → Ω₂ → Vec d}
    (hS₁ : BrownianSample P₁ W₁ Y₁ μ)
    {a : ℝ} (ha : 0 < a)
    (hS₂ : BrownianSample P₂ W₂ Y₂ (μ.map (fun x : Vec d => a • x)))
    (n : ℕ) :
    P₂.map (ballOccupation W₂ Y₂ n) =
      P₁.map (fun ω =>
        ENNReal.ofReal (a ^ 2) • Measure.map (fun x : Vec d => a • x) (ballOccupation W₁ Y₁ n ω)) := by
  have hS_sc := brownianSample_scaleMotion hS₂ ha
  have hmap_id : (μ.map (fun x : Vec d => a • x)).map (fun x : Vec d => a⁻¹ • x) = μ := by
    rw [Measure.map_map (measurable_const_smul a⁻¹) (measurable_const_smul a)]
    have hcomp : (fun x : Vec d => a⁻¹ • x) ∘ (fun x : Vec d => a • x) = id := by
      funext x
      simp [ha.ne']
    rw [hcomp, Measure.map_id]
  rw [hmap_id] at hS_sc
  have heq_law := brownianSample_map_ballOccupation_eq hS_sc hS₁ n
  have hscale_ae : ∀ᵐ ω ∂P₂,
      ballOccupation (scaleMotion a W₂) (fun k => (fun x : Vec d => a⁻¹ • x) ∘ Y₂ k) n ω =
        ENNReal.ofReal (a ^ 2)⁻¹ •
          Measure.map (fun x : Vec d => a⁻¹ • x) (ballOccupation W₂ Y₂ n ω) := by
    filter_upwards [brownianSample_ae_continuous_all hS₂] with ω hω
    unfold ballOccupation
    have hmap_sum : Measure.map (fun x : Vec d => a⁻¹ • x)
        (∑ i ∈ Finset.range n, Measure.map (path W₂ Y₂ i ω) (volume.restrict (Set.Ici (0 : ℝ)))) =
        ∑ i ∈ Finset.range n, Measure.map (fun x : Vec d => a⁻¹ • x)
          (Measure.map (path W₂ Y₂ i ω) (volume.restrict (Set.Ici (0 : ℝ)))) := by
      ext s hs
      rw [Measure.map_apply (measurable_const_smul a⁻¹) hs, Measure.finsetSum_apply,
        Measure.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_apply (measurable_const_smul a⁻¹) hs]
    rw [hmap_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => singleOccupation_scale ha W₂ Y₂ i ω (hω i)
  let Φ : Measure (Vec d) → Measure (Vec d) :=
    fun ν => ENNReal.ofReal (a ^ 2) • Measure.map (fun x : Vec d => a • x) ν
  have hΦ_meas : Measurable Φ := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun ν : Measure (Vec d) => Φ ν s) =
        fun ν => ENNReal.ofReal (a ^ 2) * (Measure.map (fun x : Vec d => a • x) ν) s := by
      funext ν
      simp [Φ]
    rw [heq]
    exact measurable_const.mul ((Measure.measurable_coe hs).comp
      (Measure.measurable_map (fun x : Vec d => a • x) (measurable_const_smul a)))
  have hinv : ∀ ν : Measure (Vec d),
      Φ (ENNReal.ofReal (a ^ 2)⁻¹ • Measure.map (fun x : Vec d => a⁻¹ • x) ν) = ν := by
    intro ν
    dsimp [Φ]
    rw [Measure.map_smul, Measure.map_map (measurable_const_smul a) (measurable_const_smul a⁻¹),
      smul_smul, ← ENNReal.ofReal_mul (sq_nonneg a), mul_inv_cancel₀ (sq_pos_of_pos ha).ne',
      ENNReal.ofReal_one, one_smul]
    have hcomp : (fun x : Vec d => a • x) ∘ (fun x : Vec d => a⁻¹ • x) = id := by
      funext x
      simp [ha.ne']
    rw [hcomp, Measure.map_id]
  have hleft : P₂.map (ballOccupation W₂ Y₂ n) =
      (P₂.map (ballOccupation (scaleMotion a W₂)
        (fun k => (fun x : Vec d => a⁻¹ • x) ∘ Y₂ k) n)).map Φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS_sc n)]
    refine Measure.map_congr ?_
    filter_upwards [hscale_ae] with ω hω
    simp only [Function.comp_apply, hω, hinv]
  rw [hleft, heq_law,
    AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS₁ n)]
  rfl
end Scaling
end
end SharpTorus

-- Torus/HeatKernel.lean
namespace SharpTorus
open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
lemma heat_euclideanNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _
lemma euclideanNorm_sq {d : ℕ} (x : Vec d) :
    (euclideanNorm x) ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
  unfold euclideanNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (x j))
lemma euclideanNorm_pos_of_ne_zero {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    0 < euclideanNorm x := by
  unfold euclideanNorm
  refine Real.sqrt_pos.mpr ?_
  have hex : ∃ j : Fin d, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hex with ⟨j₀, hj₀⟩
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
lemma inv_sqrt_pow_eq_rpow {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ((Real.sqrt a)⁻¹) ^ d = a ^ (-(d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le, ← Real.rpow_natCast,
    ← Real.rpow_mul ha.le]
  congr 1
  ring
lemma heatKernelReal_eq_rpow_exp {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    heatKernelReal d v x =
      (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(euclideanNorm x) ^ 2 / (2 * (v : ℝ))) := by
  have hvpos : (0 : ℝ) < 2 * Real.pi * (v : ℝ) := by
    have : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    positivity
  rw [heatKernelReal_eq_exp v x, inv_sqrt_pow_eq_rpow hvpos d]
theorem heatKernelReal_le {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    heatKernelReal d v x ≤ (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) := by
  rw [heatKernelReal_eq_rpow_exp hv x]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hexp : Real.exp (-(euclideanNorm x) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hfac : 0 ≤ (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) := by positivity
  calc
    (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanNorm x) ^ 2 / (2 * (v : ℝ)))
        ≤ (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hexp hfac
    _ = (2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) := mul_one _
theorem heatKernelENNReal_le {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x : Vec d) :
    heatKernelENNReal d v x ≤ ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) := by
  rw [heatKernelENNReal_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (heatKernelReal_le hv x)
lemma two_pi_mul_rpow_neg_half (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (2 * Real.pi * t) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) :=
  Real.mul_rpow (by positivity) ht.le
theorem greenFunction_eq_ballCapacity_inv {d : ℕ} (hd : 2 < d) {x : Vec d} (hx : x ≠ 0) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), heatKernelReal d t.toNNReal x =
      (ballCapacity d)⁻¹ * (euclideanNorm x) ^ (2 - (d : ℝ)) := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have ha_pos : 0 < (d : ℝ) / 2 - 1 := by linarith
  have hnorm_pos : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  have hr_pos : 0 < (euclideanNorm x) ^ 2 / 2 := by positivity
  have hsub := integral_comp_rpow_Ioi
    (g := fun t : ℝ => heatKernelReal d t.toNNReal x) (p := -1) (by norm_num)
  rw [← hsub]
  have hcongr : ∫ u : ℝ in Set.Ioi (0 : ℝ),
      (|(-1 : ℝ)| * u ^ ((-1 : ℝ) - 1)) • heatKernelReal d (u ^ (-1 : ℝ)).toNNReal x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          u ^ (((d : ℝ) / 2 - 1) - 1) * Real.exp (-(((euclideanNorm x) ^ 2 / 2) * u)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    have hinv_pos : 0 < u ^ (-1 : ℝ) := Real.rpow_pos_of_pos hu_pos _
    have hinv_ne : (u ^ (-1 : ℝ)).toNNReal ≠ 0 := by
      intro h0
      have : u ^ (-1 : ℝ) ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith
    rw [smul_eq_mul, abs_neg, abs_one, one_mul, heatKernelReal_eq_rpow_exp hinv_ne x,
      Real.coe_toNNReal _ hinv_pos.le, two_pi_mul_rpow_neg_half d hinv_pos,
      ← Real.rpow_mul hu_pos.le]
    have hexp_arg : -(euclideanNorm x) ^ 2 / (2 * u ^ (-1 : ℝ)) =
        -(((euclideanNorm x) ^ 2 / 2) * u) := by
      rw [Real.rpow_neg_one]
      field_simp [hu_pos.ne']
    rw [hexp_arg]
    have hpow : u ^ ((-1 : ℝ) - 1) * u ^ ((-1 : ℝ) * (-(d : ℝ) / 2)) =
        u ^ (((d : ℝ) / 2 - 1) - 1) := by
      rw [← Real.rpow_add hu_pos]
      congr 1
      ring
    calc
      u ^ ((-1 : ℝ) - 1) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * u ^ ((-1 : ℝ) * (-(d : ℝ) / 2)) *
            Real.exp (-(((euclideanNorm x) ^ 2 / 2) * u)))
          = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
              (u ^ ((-1 : ℝ) - 1) * u ^ ((-1 : ℝ) * (-(d : ℝ) / 2))) *
              Real.exp (-(((euclideanNorm x) ^ 2 / 2) * u)) := by ring
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            (u ^ (((d : ℝ) / 2 - 1) - 1) * Real.exp (-(((euclideanNorm x) ^ 2 / 2) * u))) := by
            rw [hpow]; ring
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi ha_pos hr_pos]
  unfold ballCapacity
  rw [inv_div]
  have h1 : (1 / ((euclideanNorm x) ^ 2 / 2)) ^ ((d : ℝ) / 2 - 1) =
      (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (euclideanNorm x) ^ (2 - (d : ℝ)) := by
    have hdiv : 1 / ((euclideanNorm x) ^ 2 / 2) = 2 * ((euclideanNorm x) ^ 2)⁻¹ := by
      field_simp [hnorm_pos.ne']
    rw [hdiv, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (euclideanNorm x) 2, ← Real.rpow_neg hnorm_pos.le,
      ← Real.rpow_mul hnorm_pos.le]
    congr 1
    norm_num
    ring
  have h2 : (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) :=
    Real.mul_rpow (by positivity) (by positivity)
  have h2_combine : (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) = (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hsum : -(d : ℝ) / 2 + ((d : ℝ) / 2 - 1) = -1 := by ring
    rw [hsum, Real.rpow_neg_one]
  have hpi_neg : Real.pi ^ (-(d : ℝ) / 2) = (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity : (0 : ℝ) ≤ Real.pi)]
  rw [h1, h2, hpi_neg]
  calc
    (2 : ℝ) ^ (-(d : ℝ) / 2) * (Real.pi ^ ((d : ℝ) / 2))⁻¹ *
        ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (euclideanNorm x) ^ (2 - (d : ℝ)) *
          Real.Gamma ((d : ℝ) / 2 - 1))
        = ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1)) *
            (Real.pi ^ ((d : ℝ) / 2))⁻¹ * Real.Gamma ((d : ℝ) / 2 - 1) *
            (euclideanNorm x) ^ (2 - (d : ℝ)) := by ring
    _ = (2 : ℝ)⁻¹ * (Real.pi ^ ((d : ℝ) / 2))⁻¹ * Real.Gamma ((d : ℝ) / 2 - 1) *
          (euclideanNorm x) ^ (2 - (d : ℝ)) := by rw [h2_combine]
    _ = Real.Gamma ((d : ℝ) / 2 - 1) / (2 * Real.pi ^ ((d : ℝ) / 2)) *
          (euclideanNorm x) ^ (2 - (d : ℝ)) := by ring
lemma heatOp_le_const {d : ℕ} (v : ℝ≥0) {F : Vec d → ℝ≥0∞} {M : ℝ≥0∞}
    (hFM : ∀ y, F y ≤ M) (x : Vec d) :
    heatOp v F x ≤ M := by
  unfold heatOp
  calc
    ∫⁻ z, F (x + z) ∂heatMeasure d v ≤ ∫⁻ _, M ∂heatMeasure d v :=
      lintegral_mono fun z => hFM (x + z)
    _ = M := by rw [lintegral_const, measure_univ, mul_one]
lemma heatOp_le_lintegral {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) {F : Vec d → ℝ≥0∞}
    (hF : Measurable F) (x : Vec d) :
    heatOp v F x ≤
      ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * ∫⁻ y, F y := by
  rw [heatOp_eq_lintegral_kernel hv hF x]
  calc
    ∫⁻ y, F y * heatKernelENNReal d v (y - x)
        ≤ ∫⁻ y, F y * ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) :=
          lintegral_mono fun y => by gcongr; exact heatKernelENNReal_le hv (y - x)
    _ = (∫⁻ y, F y) * ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) :=
          lintegral_mul_const _ hF
    _ = ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * ∫⁻ y, F y := mul_comm _ _
theorem heatOp_le_min {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) {F : Vec d → ℝ≥0∞}
    (hF : Measurable F) {M : ℝ≥0∞} (hFM : ∀ y, F y ≤ M) (x : Vec d) :
    heatOp v F x ≤
      min M (ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * ∫⁻ y, F y) :=
  le_min (heatOp_le_const v hFM x) (heatOp_le_lintegral hv hF x)
theorem heatOp_indicator_le_min {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set (Vec d)} (hA : MeasurableSet A) (x : Vec d) :
    heatOp v (A.indicator 1) x ≤
      min 1 (ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * volume A) := by
  have h1 : ∀ y : Vec d, A.indicator (1 : Vec d → ℝ≥0∞) y ≤ 1 := fun y => by
    by_cases hy : y ∈ A <;> simp [hy]
  have hind : Measurable (A.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hA
  have h := heatOp_le_min hv hind h1 x
  rwa [lintegral_indicator_one hA] at h
theorem heatOp_indicator_le_min_of_volume_le {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ}
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (x : Vec d) :
    heatOp v (A.indicator 1) x ≤
      ENNReal.ofReal
        (min 1 (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hbase := heatOp_indicator_le_min hv hA x
  have hmin_eq :
      ENNReal.ofReal (min 1 (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2))) =
        min 1 (ENNReal.ofReal (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2))) := by
    rcases le_total 1 (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2)) with h | h
    · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right h, min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
  rw [hmin_eq]
  refine hbase.trans (min_le_min le_rfl ?_)
  calc
    ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * volume A
        ≤ ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2)) * ENNReal.ofReal (C * r ^ d) := by
          gcongr
    _ = ENNReal.ofReal ((2 * Real.pi * (v : ℝ)) ^ (-(d : ℝ) / 2) * (C * r ^ d)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal
          (C * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ d * (v : ℝ) ^ (-(d : ℝ) / 2)) := by
          congr 1
          rw [two_pi_mul_rpow_neg_half d hvpos]
          ring
lemma lintegral_Ioi_ofReal_rpow_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫⁻ t : ℝ in Set.Ioi c, ENNReal.ofReal (t ^ a) =
      ENNReal.ofReal (-c ^ (a + 1) / (a + 1)) := by
  rw [← integral_Ioi_rpow_of_lt ha hc,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hc)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Real.rpow_nonneg (hc.trans ht).le a
theorem lintegral_min_one_rpow_le {d : ℕ} (hd : 2 < d) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) ≤
      ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have ha : -(d : ℝ) / 2 < -1 := by linarith
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsplit : Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) (r ^ 2) ∪ Set.Ioi (r ^ 2) := by
    ext t
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
    constructor
    · intro ht
      by_cases hle : t ≤ r ^ 2
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (r ^ 2)) (Set.Ioi (r ^ 2)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_le.mpr ht2 ht1.2
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 : ∫⁻ t : ℝ in Set.Icc (0 : ℝ) (r ^ 2),
      ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) ≤ ENNReal.ofReal (r ^ 2) := by
    calc
      ∫⁻ t : ℝ in Set.Icc (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ∫⁻ _ : ℝ in Set.Icc (0 : ℝ) (r ^ 2), (1 : ℝ≥0∞) := by
            refine lintegral_mono fun t => ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = ENNReal.ofReal (r ^ 2) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, one_mul]
  have hpart2 : ∫⁻ t : ℝ in Set.Ioi (r ^ 2),
      ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) ≤
      ENNReal.ofReal ((2 * K / ((d : ℝ) - 2)) * r ^ 2) := by
    have hconst_nn : 0 ≤ K * r ^ d := by positivity
    have hrpow_meas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(d : ℝ) / 2))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    calc
      ∫⁻ t : ℝ in Set.Ioi (r ^ 2),
          ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ∫⁻ t : ℝ in Set.Ioi (r ^ 2),
              ENNReal.ofReal (K * r ^ d) * ENNReal.ofReal (t ^ (-(d : ℝ) / 2)) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t _ => ?_
            rw [← ENNReal.ofReal_mul hconst_nn]
            exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal (K * r ^ d) *
            ∫⁻ t : ℝ in Set.Ioi (r ^ 2), ENNReal.ofReal (t ^ (-(d : ℝ) / 2)) :=
            lintegral_const_mul _ hrpow_meas
      _ = ENNReal.ofReal (K * r ^ d) *
            ENNReal.ofReal (-(r ^ 2) ^ (-(d : ℝ) / 2 + 1) / (-(d : ℝ) / 2 + 1)) := by
            rw [lintegral_Ioi_ofReal_rpow_of_lt ha hr2]
      _ = ENNReal.ofReal ((2 * K / ((d : ℝ) - 2)) * r ^ 2) := by
            rw [← ENNReal.ofReal_mul hconst_nn]
            congr 1
            have hrpow : (r ^ 2) ^ (-(d : ℝ) / 2 + 1) = r ^ (2 - (d : ℝ)) := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
              congr 1
              norm_num
              ring
            have hrmul : r ^ d * r ^ (2 - (d : ℝ)) = r ^ 2 := by
              rw [← Real.rpow_natCast r d, ← Real.rpow_add hr]
              have hexp : (d : ℝ) + (2 - (d : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
              rw [hexp, Real.rpow_natCast]
            rw [hrpow]
            have hden : (d : ℝ) - 2 ≠ 0 := by linarith
            have hden2 : -(d : ℝ) / 2 + 1 ≠ 0 := by linarith
            have hfrac : (-1 : ℝ) / (-(d : ℝ) / 2 + 1) = 2 / ((d : ℝ) - 2) := by
              rw [div_eq_div_iff hden2 hden]
              ring
            calc
              K * r ^ d * (-r ^ (2 - (d : ℝ)) / (-(d : ℝ) / 2 + 1))
                  = K * (r ^ d * r ^ (2 - (d : ℝ))) * (-1 / (-(d : ℝ) / 2 + 1)) := by ring
              _ = K * r ^ 2 * (2 / ((d : ℝ) - 2)) := by rw [hrmul, hfrac]
              _ = (2 * K / ((d : ℝ) - 2)) * r ^ 2 := by ring
  calc
    (∫⁻ t : ℝ in Set.Icc (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))) +
      (∫⁻ t : ℝ in Set.Ioi (r ^ 2),
        ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))))
        ≤ ENNReal.ofReal (r ^ 2) + ENNReal.ofReal ((2 * K / ((d : ℝ) - 2)) * r ^ 2) :=
          add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) := by
          rw [← ENNReal.ofReal_add hr2.le (by positivity)]
          congr 1
          ring
theorem lintegral_min_one_vol_le {d : ℕ} (hd : 2 < d) {K V : ℝ} (hK : 0 < K) (hV : 0 < V) :
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * V * t ^ (-(d : ℝ) / 2))) ≤
      ENNReal.ofReal (((d : ℝ) / ((d : ℝ) - 2)) * (K * V) ^ ((2 : ℝ) / (d : ℝ))) := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hKV_pos : 0 < K * V := mul_pos hK hV
  let r : ℝ := (K * V) ^ ((1 : ℝ) / (d : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hKV_pos _
  have hr_pow_d : r ^ d = K * V := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_mul hKV_pos.le]
    have hmul : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel hd_pos.ne'
    rw [hmul, Real.rpow_one]
  have hr_sq : r ^ 2 = (K * V) ^ ((2 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hKV_pos.le]
    congr 1
    norm_num
    ring
  have h := lintegral_min_one_rpow_le hd (K := 1) zero_le_one hr_pos
  have h1 : ∀ t : ℝ, K * V * t ^ (-(d : ℝ) / 2) = 1 * r ^ d * t ^ (-(d : ℝ) / 2) := by
    intro t
    rw [one_mul, hr_pow_d]
  simp_rw [h1]
  refine h.trans_eq ?_
  congr 1
  rw [hr_sq]
  have hden : (d : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hden]
  ring
lemma integrableOn_min_one_rpow {d : ℕ} (hd : 2 < d) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) (Set.Ioi (0 : ℝ)) := by
  have hmeas : Measurable (fun t : ℝ => min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) :=
    measurable_const.min (measurable_const.mul (measurable_id.pow_const _))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) := Set.Ioi_subset_Ici_self
    calc
      ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) :=
            lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) :=
            lintegral_min_one_rpow_le hd hK hr
      _ < ⊤ := ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact le_min zero_le_one (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt ht) _))
theorem integral_min_one_rpow_le {d : ℕ} (hd : 2 < d) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)) ≤
      (1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2 := by
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have hrhs_nn : 0 ≤ (1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2 := by
    have : 0 < (d : ℝ) - 2 := by linarith
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_min_one_rpow hd hK hr)]
  · calc
      ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2)))
          ≤ ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) :=
            lintegral_mono_set Set.Ioi_subset_Ici_self
      _ ≤ ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) :=
            lintegral_min_one_rpow_le hd hK hr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact le_min zero_le_one (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt ht) _))
theorem lintegral_heatOp_indicator_le {d : ℕ} (hd : 2 < d)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) (x : Vec d) :
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatOp t.toNNReal (A.indicator 1) x ≤
      ENNReal.ofReal
        ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2) := by
  let K : ℝ := C * (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hK : 0 ≤ K := by positivity
  have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ici (0 : ℝ))),
      heatOp t.toNNReal (A.indicator 1) x ≤
        ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) := by
    have hzero : (volume.restrict (Set.Ici (0 : ℝ))) ({0} : Set ℝ) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Ici, compl_mem_ae_iff.mpr hzero] with t ht ht0
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have htnn : t.toNNReal ≠ 0 := by
      intro h0
      have : t ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith
    have hbound := heatOp_indicator_le_min_of_volume_le htnn hA hvol x
    rwa [Real.coe_toNNReal t ht_pos.le] at hbound
  calc
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatOp t.toNNReal (A.indicator 1) x
        ≤ ∫⁻ t : ℝ in Set.Ici (0 : ℝ), ENNReal.ofReal (min 1 (K * r ^ d * t ^ (-(d : ℝ) / 2))) :=
          lintegral_mono_ae hae
    _ ≤ ENNReal.ofReal ((1 + 2 * K / ((d : ℝ) - 2)) * r ^ 2) :=
          lintegral_min_one_rpow_le hd hK hr
lemma measurable_heatOp_uncurry {d : ℕ} {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun q : ℝ × Vec d => heatOp q.1.toNNReal f q.2) := by
  have hker_meas : Measurable (fun p : (ℝ × Vec d) × Vec d =>
      f p.2 * heatKernelENNReal d p.1.1.toNNReal (p.2 - p.1.2)) := by
    refine (hf.comp measurable_snd).mul ?_
    unfold heatKernelENNReal
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    have harg : Measurable (fun p : (ℝ × Vec d) × Vec d =>
        ((0 : ℝ), p.1.1.toNNReal, (p.2 - p.1.2) j)) :=
      measurable_const.prodMk
        ((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_pi_apply j).comp (measurable_snd.sub (measurable_snd.comp measurable_fst))))
    exact measurable_uncurry_gaussianPDF.comp harg
  have hpos_meas : Measurable (fun q : ℝ × Vec d =>
      ∫⁻ y : Vec d, f y * heatKernelENNReal d q.1.toNNReal (y - q.2)) :=
    hker_meas.lintegral_prod_right'
  have hzero_meas : Measurable (fun q : ℝ × Vec d => f q.2) := hf.comp measurable_snd
  have heq : (fun q : ℝ × Vec d => heatOp q.1.toNNReal f q.2) =
      fun q => if 0 < q.1 then
        ∫⁻ y : Vec d, f y * heatKernelENNReal d q.1.toNNReal (y - q.2)
      else f q.2 := by
    funext q
    by_cases hq : 0 < q.1
    · rw [if_pos hq]
      have hne : q.1.toNNReal ≠ 0 := by
        intro h0
        have : q.1 ≤ 0 := Real.toNNReal_eq_zero.mp h0
        linarith
      exact heatOp_eq_lintegral_kernel hne hf q.2
    · rw [if_neg hq]
      have h0 : q.1.toNNReal = 0 := Real.toNNReal_eq_zero.mpr (not_lt.mp hq)
      rw [h0, heatOp_zero hf q.2]
  rw [heq]
  exact Measurable.ite (measurable_fst measurableSet_Ioi) hpos_meas hzero_meas
section FreeOccupationBounds
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
theorem singleOccupation_second_moment_eq (hS : BrownianSample P W Y μ) (i : ℕ)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) ^ 2 ∂P =
      2 * ∫⁻ s : ℝ in Set.Ici (0 : ℝ),
        ∫⁻ y, heatOp s.toNNReal
          (fun x₁ => f x₁ * ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal f x₁) y ∂μ := by
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  let W' := dyadicMotionVersion hS
  let Y' := dyadicInitialVersion hS
  have hae := ae_dyadicVersion_eq hS
  have hpath_meas : Measurable (fun p : ℝ × Ω => path W' Y' i p.2 p.1) :=
    measurable_path_dyadicVersion hS i
  have hf_meas : Measurable (fun p : ℝ × Ω => f (path W' Y' i p.2 p.1)) :=
    hf.comp hpath_meas
  let μ0 : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
  have hsq : ∫⁻ ω, (∫⁻ x, f x ∂Measure.map (path W Y i ω) μ0) ^ 2 ∂P =
      ∫⁻ ω, (∫⁻ p : ℝ × ℝ, f (path W' Y' i ω p.1) * f (path W' Y' i ω p.2) ∂μ0.prod μ0) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hfun : path W Y i ω = path W' Y' i ω := by
      funext t j; simp [path, W', Y', hω.1, hω.2]
    have hω_meas : Measurable (path W' Y' i ω) :=
      hpath_meas.comp (measurable_id.prodMk measurable_const)
    have hfw : Measurable (fun t : ℝ => f (path W' Y' i ω t)) := hf.comp hω_meas
    rw [hfun, lintegral_map hf hω_meas, pow_two]
    exact (lintegral_prod_mul (μ := μ0) (ν := μ0) hfw.aemeasurable hfw.aemeasurable).symm
  have hjoint : Measurable (fun q : (ℝ × ℝ) × Ω =>
      f (path W' Y' i q.2 q.1.1) * f (path W' Y' i q.2 q.1.2)) :=
    (hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [hsq, ← lintegral_prod_symm' (μ := μ0.prod μ0) (ν := P) _ hjoint,
    lintegral_prod _ hjoint.aemeasurable]
  let G : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ∫⁻ ω, f (path W Y i ω p.1) * f (path W Y i ω p.2) ∂P
  have hG_eq : ∀ p : ℝ × ℝ,
      ∫⁻ ω, f (path W' Y' i ω p.1) * f (path W' Y' i ω p.2) ∂P = G p := by
    intro p
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    have hp1 : path W' Y' i ω p.1 = path W Y i ω p.1 := by
      funext j; simp [path, W', Y', hω.1, hω.2]
    have hp2 : path W' Y' i ω p.2 = path W Y i ω p.2 := by
      funext j; simp [path, W', Y', hω.1, hω.2]
    rw [hp1, hp2]
  simp_rw [hG_eq]
  have hG_meas : Measurable G := by
    have heqG : G = fun p => ∫⁻ ω, f (path W' Y' i ω p.1) * f (path W' Y' i ω p.2) ∂P :=
      funext fun p => (hG_eq p).symm
    rw [heqG]
    exact hjoint.lintegral_prod_right'
  let U : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let L : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hU_meas : MeasurableSet U := measurableSet_le measurable_fst measurable_snd
  have hL_meas : MeasurableSet L := measurableSet_lt measurable_snd measurable_fst
  have hunion : U ∪ L = Set.univ := by
    ext p
    simp only [U, L, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_or_gt p.1 p.2
  have hdisj : Disjoint U L := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact not_lt.mpr (show p.1 ≤ p.2 from hp1) (show p.2 < p.1 from hp2)
  rw [← setLIntegral_univ, ← hunion, lintegral_union hL_meas hdisj]
  have hswap_eq : ∫⁻ p in L, G p ∂μ0.prod μ0 = ∫⁻ p in U, G p ∂μ0.prod μ0 := by
    have hdiag : (μ0.prod μ0) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hmeas_diag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.prod_apply hmeas_diag]
      have hzero : ∀ s : ℝ, μ0 (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
        intro s
        have hsing : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {s} := by
          ext t; simp [eq_comm]
        rw [hsing, Measure.restrict_apply (measurableSet_singleton s)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      simp_rw [hzero, lintegral_zero]
    have hsymm : ∀ p : ℝ × ℝ, G (Prod.swap p) = G p := by
      intro p
      dsimp only [G, Prod.swap]
      refine lintegral_congr fun ω => mul_comm _ _
    have hmp_swap := Measure.measurePreserving_swap (μ := μ0) (ν := μ0)
    let U' : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hU'_meas : MeasurableSet U' := measurableSet_lt measurable_fst measurable_snd
    have h1 : ∫⁻ p in L, G p ∂μ0.prod μ0 = ∫⁻ p in U', G p ∂μ0.prod μ0 := by
      rw [← lintegral_indicator hL_meas, ← lintegral_indicator hU'_meas,
        ← hmp_swap.lintegral_comp (hG_meas.indicator hU'_meas)]
      refine lintegral_congr fun p => ?_
      by_cases hp : p.2 < p.1
      · simp [L, U', hp, hsymm p]
      · simp [L, U', hp]
    rw [h1]
    refine setLIntegral_congr ?_
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hdiag) ?_
    intro p hp
    have hne : p.1 ≠ p.2 := hp
    exact propext ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hne⟩
  rw [hswap_eq, ← two_mul]
  congr 1
  rw [← lintegral_indicator hU_meas, lintegral_prod _ (hG_meas.indicator hU_meas).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ici fun s hs => ?_
  have hrestrict : ∀ t : ℝ, t ∈ Set.Ici (0 : ℝ) →
      U.indicator G (s, t) =
        (Set.Ici s).indicator
          (fun t => ∫⁻ y, heatOp s.toNNReal
            (fun x₁ => f x₁ * heatOp (t.toNNReal - s.toNNReal) f x₁) y ∂μ) t := by
    intro t ht
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hst), Set.indicator_of_mem (by simpa [U] using hst)]
      have hst_nn : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
      have hform := ordered_two_time_heatOp hS i hst_nn hf hf
      simpa [G, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht] using hform
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici s from by simpa [Set.mem_Ici] using hst),
        Set.indicator_of_notMem (by simpa [U] using hst)]
  have h_eq1 : ∫⁻ t : ℝ in Set.Ici (0 : ℝ), U.indicator G (s, t) =
      ∫⁻ t : ℝ in Set.Ici s,
        ∫⁻ y, heatOp s.toNNReal
          (fun x₁ => f x₁ * heatOp (t.toNNReal - s.toNNReal) f x₁) y ∂μ := by
    rw [setLIntegral_congr_fun measurableSet_Ici hrestrict, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici]
    have hinter : Set.Ici s ∩ Set.Ici (0 : ℝ) = Set.Ici s :=
      Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr hs)
    rw [hinter]
  rw [h_eq1]
  have hshift_t : ∫⁻ t : ℝ in Set.Ici s,
      (∫⁻ y, heatOp s.toNNReal (fun x₁ => f x₁ * heatOp (t.toNNReal - s.toNNReal) f x₁) y ∂μ) =
      ∫⁻ u : ℝ in Set.Ici (0 : ℝ),
        ∫⁻ y, heatOp s.toNNReal (fun x₁ => f x₁ * heatOp u.toNNReal f x₁) y ∂μ := by
    have hshift := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun t => (Set.Ici s).indicator
        (fun t => ∫⁻ y, heatOp s.toNNReal
          (fun x₁ => f x₁ * heatOp (t.toNNReal - s.toNNReal) f x₁) y ∂μ) t) s
    rw [← lintegral_indicator measurableSet_Ici, ← hshift, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun u => ?_
    by_cases hu : 0 ≤ u
    · have hsu : s + u ∈ Set.Ici s := by simp [Set.mem_Ici, hu]
      rw [Set.indicator_of_mem hsu, Set.indicator_of_mem (Set.mem_Ici.mpr hu)]
      have hsub : (s + u).toNNReal - s.toNNReal = u.toNNReal := by
        have hs0 : 0 ≤ s := hs
        apply NNReal.eq
        have hle : s.toNNReal ≤ (s + u).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
        rw [NNReal.coe_sub hle, Real.coe_toNNReal (s + u) (by linarith),
          Real.coe_toNNReal s hs0, Real.coe_toNNReal u hu]
        ring
      rw [hsub]
    · have hsu : s + u ∉ Set.Ici s := by simp [Set.mem_Ici, hu]
      rw [Set.indicator_of_notMem hsu,
        Set.indicator_of_notMem (show u ∉ Set.Ici (0 : ℝ) from by simpa [Set.mem_Ici] using hu)]
  rw [hshift_t]
  have hinner_meas : Measurable (fun q : ℝ × (Vec d × Vec d) =>
      f (q.2.1 + q.2.2) * heatOp q.1.toNNReal f (q.2.1 + q.2.2)) := by
    have h1 : Measurable (fun q : ℝ × (Vec d × Vec d) => f (q.2.1 + q.2.2)) :=
      hf.comp ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))
    have h2 : Measurable (fun q : ℝ × (Vec d × Vec d) =>
        heatOp q.1.toNNReal f (q.2.1 + q.2.2)) :=
      (measurable_heatOp_uncurry hf).comp
        (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)))
    exact h1.mul h2
  have hprod_id : ∀ u : ℝ,
      ∫⁻ y, heatOp s.toNNReal (fun x₁ => f x₁ * heatOp u.toNNReal f x₁) y ∂μ =
        ∫⁻ p : Vec d × Vec d, f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2)
          ∂μ.prod (heatMeasure d s.toNNReal) := by
    intro u
    have hm_u : Measurable (fun p : Vec d × Vec d =>
        f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2)) :=
      hinner_meas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm_u.aemeasurable]
    rfl
  simp_rw [hprod_id]
  have hSfin_μ : SFinite μ := by
    have hY_prob : IsProbabilityMeasure μ := by
      rw [← (hS.2.2.2.1 0).2]
      exact Measure.isProbabilityMeasure_map (hS.2.2.2.1 0).1
    infer_instance
  rw [← lintegral_prod _ hinner_meas.aemeasurable,
    lintegral_prod_symm' (μ := μ0) (ν := μ.prod (heatMeasure d s.toNNReal)) _ hinner_meas]
  dsimp only [μ0]
  have hpull_u : ∀ p : Vec d × Vec d,
      (∫⁻ u : ℝ in Set.Ici (0 : ℝ), f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2)) =
        f (p.1 + p.2) * ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal f (p.1 + p.2) := fun p =>
    lintegral_const_mul _ ((measurable_heatOp_uncurry hf).comp (measurable_id.prodMk measurable_const))
  simp_rw [hpull_u]
  have houter_meas : Measurable (fun p : Vec d × Vec d =>
      f (p.1 + p.2) * ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal f (p.1 + p.2)) := by
    have h1 : Measurable (fun p : Vec d × Vec d =>
        ∫⁻ u : ℝ in Set.Ici (0 : ℝ), f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2)) :=
      hinner_meas.lintegral_prod_left'
    have hfun : (fun p : Vec d × Vec d =>
        f (p.1 + p.2) * ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal f (p.1 + p.2)) =
        fun p => ∫⁻ u : ℝ in Set.Ici (0 : ℝ), f (p.1 + p.2) * heatOp u.toNNReal f (p.1 + p.2) :=
      funext fun p => (hpull_u p).symm
    rw [hfun]
    exact h1
  rw [lintegral_prod _ houter_meas.aemeasurable]
  rfl
theorem singleOccupation_second_moment_le {d : ℕ} (hd : 2 < d)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
    (hS : BrownianSample P W Y μ) (i : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    ∫⁻ ω, (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A) ^ 2 ∂P ≤
      2 * ENNReal.ofReal
          ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2) *
        ∫⁻ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A ∂P := by
  let M : ℝ≥0∞ := ENNReal.ofReal
    ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2)
  have hind : Measurable (A.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hA
  have hlhs : ∀ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A =
      ∫⁻ x, A.indicator (1 : Vec d → ℝ≥0∞) x
        ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := fun ω =>
    (lintegral_indicator_one hA).symm
  simp_rw [hlhs]
  rw [singleOccupation_second_moment_eq hS i hind]
  have hstep : ∀ s : ℝ, ∀ y : Vec d,
      heatOp s.toNNReal
        (fun x₁ => A.indicator (1 : Vec d → ℝ≥0∞) x₁ *
          ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal (A.indicator 1) x₁) y ≤
        M * heatOp s.toNNReal (A.indicator 1) y := by
    intro s y
    unfold heatOp
    calc
      ∫⁻ z, A.indicator (1 : Vec d → ℝ≥0∞) (y + z) *
          (∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal (A.indicator 1) (y + z))
          ∂heatMeasure d s.toNNReal
          ≤ ∫⁻ z, M * A.indicator (1 : Vec d → ℝ≥0∞) (y + z) ∂heatMeasure d s.toNNReal := by
            refine lintegral_mono fun z => ?_
            rw [mul_comm M]
            gcongr
            exact lintegral_heatOp_indicator_le hd hA hC hr hvol (y + z)
      _ = M * ∫⁻ z, A.indicator (1 : Vec d → ℝ≥0∞) (y + z) ∂heatMeasure d s.toNNReal :=
            lintegral_const_mul _ (hind.comp (measurable_const.add measurable_id))
  have hmain : ∫⁻ s : ℝ in Set.Ici (0 : ℝ),
      (∫⁻ y, heatOp s.toNNReal
        (fun x₁ => A.indicator (1 : Vec d → ℝ≥0∞) x₁ *
          ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal (A.indicator 1) x₁) y ∂μ) ≤
      M * ∫⁻ s : ℝ in Set.Ici (0 : ℝ), ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ := by
    calc
      ∫⁻ s : ℝ in Set.Ici (0 : ℝ),
          (∫⁻ y, heatOp s.toNNReal
            (fun x₁ => A.indicator (1 : Vec d → ℝ≥0∞) x₁ *
              ∫⁻ u : ℝ in Set.Ici (0 : ℝ), heatOp u.toNNReal (A.indicator 1) x₁) y ∂μ)
          ≤ ∫⁻ s : ℝ in Set.Ici (0 : ℝ),
              M * ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ := by
            refine lintegral_mono fun s => ?_
            calc
              ∫⁻ y, heatOp s.toNNReal _ y ∂μ
                  ≤ ∫⁻ y, M * heatOp s.toNNReal (A.indicator 1) y ∂μ :=
                    lintegral_mono fun y => hstep s y
              _ = M * ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ :=
                    lintegral_const_mul _ (measurable_heatOp s.toNNReal hind)
      _ = M * ∫⁻ s : ℝ in Set.Ici (0 : ℝ), ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ := by
            refine lintegral_const_mul' M _ ?_
            exact ENNReal.ofReal_ne_top
  have hfirst : ∫⁻ s : ℝ in Set.Ici (0 : ℝ), ∫⁻ y, heatOp s.toNNReal (A.indicator 1) y ∂μ =
      ∫⁻ ω, (∫⁻ x, A.indicator (1 : Vec d → ℝ≥0∞) x
        ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) ∂P := by
    rw [brownianSample_lintegral_singleOccupation hS i hind]
    refine lintegral_congr fun s => ?_
    exact (lintegral_path_eval hS i s hind).symm
  rw [mul_assoc]
  gcongr
  exact hmain.trans_eq (congrArg (M * ·) hfirst)
end FreeOccupationBounds
end
end SharpTorus

-- Torus/LocalMass.lean
namespace SharpTorus
open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
lemma heat_continuous_euclideanNorm (d : ℕ) : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  exact (continuous_apply j).pow 2
lemma measurable_euclideanNorm (d : ℕ) : Measurable (euclideanNorm (d := d)) :=
  (heat_continuous_euclideanNorm d).measurable
lemma isOpen_unitBall (d : ℕ) : IsOpen (unitBall d) :=
  isOpen_lt (heat_continuous_euclideanNorm d) continuous_const
lemma measurableSet_unitBall (d : ℕ) : MeasurableSet (unitBall d) :=
  (isOpen_unitBall d).measurableSet
lemma abs_coord_le_euclideanNorm {d : ℕ} (x : Vec d) (j : Fin d) :
    |x j| ≤ euclideanNorm x := by
  have hsq : (x j) ^ 2 ≤ (euclideanNorm x) ^ 2 := by
    rw [euclideanNorm_sq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  have h1 : |x j| = Real.sqrt ((x j) ^ 2) := (Real.sqrt_sq_eq_abs (x j)).symm
  rw [h1]
  calc
    Real.sqrt ((x j) ^ 2) ≤ Real.sqrt ((euclideanNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = euclideanNorm x := Real.sqrt_sq (heat_euclideanNorm_nonneg x)
lemma unitBall_subset_cube (d : ℕ) :
    unitBall d ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1) := by
  intro x hx j _
  have habs : |x j| < 1 := lt_of_le_of_lt (abs_coord_le_euclideanNorm x j) hx
  rw [Set.mem_Icc]
  exact abs_le.mp habs.le
lemma volume_unitBall_le_two_pow (d : ℕ) :
    (volume : Measure (Vec d)) (unitBall d) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) := by
  calc
    (volume : Measure (Vec d)) (unitBall d)
        ≤ (volume : Measure (Vec d)) (Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1) :=
          measure_mono (unitBall_subset_cube d)
    _ = ∏ _j : Fin d, (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) := by
          rw [volume_pi, Measure.pi_pi]
    _ = ENNReal.ofReal ((2 : ℝ) ^ d) := by
          simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          rw [show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
lemma volume_unitBall_ne_top (d : ℕ) :
    (volume : Measure (Vec d)) (unitBall d) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_unitBall_le_two_pow d)
section BallLocalMass
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
lemma lintegral_singleOccupation_apply_le_of_volume_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (i : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    ∫⁻ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A ∂P ≤
      ENNReal.ofReal
        ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2) := by
  have hd2 : 2 < d := by omega
  have : IsProbabilityMeasure P := brownianSample_isProbabilityMeasure hS
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← (hS.2.2.2.1 0).2]
    exact Measure.isProbabilityMeasure_map (hS.2.2.2.1 0).1
  have hind : Measurable (A.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hA
  have h1 : ∀ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A =
      ∫⁻ x, A.indicator (1 : Vec d → ℝ≥0∞) x
        ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := fun ω =>
    (lintegral_indicator_one hA).symm
  simp_rw [h1]
  rw [brownianSample_lintegral_singleOccupation hS i hind]
  have h2 : ∀ t : ℝ, ∫⁻ ω, A.indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P =
      ∫⁻ y, heatOp t.toNNReal (A.indicator 1) y ∂μ := fun t =>
    lintegral_path_eval hS i t hind
  simp_rw [h2]
  have hmeas_hy : Measurable (fun q : ℝ × Vec d => heatOp q.1.toNNReal (A.indicator 1) q.2) :=
    measurable_heatOp_uncurry hind
  rw [← lintegral_prod (μ := volume.restrict (Set.Ici (0 : ℝ))) (ν := μ) _ hmeas_hy.aemeasurable,
    lintegral_prod_symm' (μ := volume.restrict (Set.Ici (0 : ℝ))) (ν := μ) _ hmeas_hy]
  let M : ℝ≥0∞ := ENNReal.ofReal
    ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2)
  calc
    ∫⁻ y, (∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatOp t.toNNReal (A.indicator 1) y) ∂μ
        ≤ ∫⁻ _y, M ∂μ := lintegral_mono fun y => lintegral_heatOp_indicator_le hd2 hA hC hr hvol y
    _ = M := by rw [lintegral_const, measure_univ, mul_one]
lemma lintegral_ballOccupation_apply_le_of_volume_le (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (n : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hvol : volume A ≤ ENNReal.ofReal (C * r ^ d)) :
    ∫⁻ ω, ballOccupation W Y n ω A ∂P ≤
      (n : ℝ≥0∞) * ENNReal.ofReal
        ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2) := by
  have hsum : ∀ ω, ballOccupation W Y n ω A =
      ∑ i ∈ Finset.range n,
        Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A := by
    intro ω
    unfold ballOccupation
    rw [Measure.finsetSum_apply]
  simp_rw [hsum]
  rw [lintegral_finsetSum']
  · let M : ℝ≥0∞ := ENNReal.ofReal
      ((1 + 2 * (C * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * r ^ 2)
    calc
      ∑ i ∈ Finset.range n,
          ∫⁻ ω, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) A ∂P
          ≤ ∑ _i ∈ Finset.range n, M :=
            Finset.sum_le_sum fun i _ =>
              lintegral_singleOccupation_apply_le_of_volume_le hd hS i hA hC hr hvol
      _ = (n : ℝ≥0∞) * M := by simp
  · intro i _
    exact (Measure.measurable_coe hA).comp_aemeasurable
      (brownianSample_aemeasurable_singleOccupation hS i)
lemma lintegral_ballOccupation_unitBall_lt_top (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (n : ℕ) :
    ∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P < ⊤ := by
  have hvol : (volume : Measure (Vec d)) (unitBall d) ≤ ENNReal.ofReal (1 * (2 : ℝ) ^ d) := by
    simpa only [one_mul] using volume_unitBall_le_two_pow d
  have hle := lintegral_ballOccupation_apply_le_of_volume_le hd hS n
    (measurableSet_unitBall d) zero_le_one (by norm_num : (0 : ℝ) < 2) hvol
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top)
theorem ae_ballOccupation_unitBall_ne_top_of_sample (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (n : ℕ) :
    ∀ᵐ ω ∂P, ballOccupation W Y n ω (unitBall d) ≠ ⊤ := by
  have hmeas : AEMeasurable (fun ω => ballOccupation W Y n ω (unitBall d)) P :=
    (Measure.measurable_coe (measurableSet_unitBall d)).comp_aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS n)
  filter_upwards [ae_lt_top' hmeas (lintegral_ballOccupation_unitBall_lt_top hd hS n).ne] with ω hω
  exact hω.ne
theorem ae_ballOccupation_unitBall_ne_top (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) :
    ∀ n : ℕ, ∀ᵐ ω ∂P, ballOccupation W Y n ω (unitBall d) ≠ ⊤ :=
  fun n => ae_ballOccupation_unitBall_ne_top_of_sample hd hS n
theorem ae_ballOccupation_apply_ne_top (hd : 3 ≤ d)
    (hS : BrownianSample P W Y μ) (n : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hvol : volume A ≠ ⊤) :
    ∀ᵐ ω ∂P, ballOccupation W Y n ω A ≠ ⊤ := by
  have hvol_le : volume A ≤ ENNReal.ofReal ((volume A).toReal * (1 : ℝ) ^ d) := by
    simp [ENNReal.ofReal_toReal hvol]
  have hle := lintegral_ballOccupation_apply_le_of_volume_le hd hS n hA
    ENNReal.toReal_nonneg zero_lt_one hvol_le
  have hlt : ∫⁻ ω, ballOccupation W Y n ω A ∂P < ⊤ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top)
  have hmeas : AEMeasurable (fun ω => ballOccupation W Y n ω A) P :=
    (Measure.measurable_coe hA).comp_aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS n)
  filter_upwards [ae_lt_top' hmeas hlt.ne] with ω hω
  exact hω.ne
end BallLocalMass
section TorusLocalMass
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
theorem ae_torusOccupation_fundamentalCube_eq_of_sample
    (hS : BrownianSample P W Y μ) (T : ℝ) :
    ∀ᵐ ω ∂P, torusOccupation W Y T ω (fundamentalCube d) = ENNReal.ofReal T := by
  filter_upwards [brownianSample_ae_continuous_all hS] with ω hω
  exact torusOccupation_fundamentalCube W Y T ω (hω 0)
theorem ae_torusOccupation_fundamentalCube_ne_top_of_sample
    (hS : BrownianSample P W Y μ) (T : ℝ) :
    ∀ᵐ ω ∂P, torusOccupation W Y T ω (fundamentalCube d) ≠ ⊤ := by
  filter_upwards [ae_torusOccupation_fundamentalCube_eq_of_sample hS T] with ω hω
  rw [hω]
  exact ENNReal.ofReal_ne_top
theorem ae_torusOccupation_fundamentalCube_ne_top
    (hS : BrownianSample P W Y ((volume : Measure (Vec d)).restrict (fundamentalCube d)))
    (T : ℝ) :
    ∀ᵐ ω ∂P, torusOccupation W Y T ω (fundamentalCube d) ≠ ⊤ :=
  ae_torusOccupation_fundamentalCube_ne_top_of_sample hS T
end TorusLocalMass
end
end SharpTorus

-- Torus/BallFirstMoment.lean
namespace SharpTorus
open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
def dotVec {d : ℕ} (x y : Vec d) : ℝ :=
  ∑ j : Fin d, x j * y j
lemma dotVec_self {d : ℕ} (x : Vec d) :
    dotVec x x = (euclideanNorm x) ^ 2 := by
  rw [euclideanNorm_sq]
  unfold dotVec
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
lemma dotVec_comm {d : ℕ} (x y : Vec d) :
    dotVec x y = dotVec y x := by
  unfold dotVec
  refine Finset.sum_congr rfl fun j _ => mul_comm (x j) (y j)
lemma dotVec_add_left {d : ℕ} (x y z : Vec d) :
    dotVec (x + y) z = dotVec x z + dotVec y z := by
  unfold dotVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring
lemma dotVec_sub_left {d : ℕ} (x y z : Vec d) :
    dotVec (x - y) z = dotVec x z - dotVec y z := by
  unfold dotVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring
lemma dotVec_sub_right {d : ℕ} (x y z : Vec d) :
    dotVec x (y - z) = dotVec x y - dotVec x z := by
  rw [dotVec_comm, dotVec_sub_left, dotVec_comm y x, dotVec_comm z x]
lemma dotVec_smul_left {d : ℕ} (c : ℝ) (x y : Vec d) :
    dotVec (c • x) y = c * dotVec x y := by
  unfold dotVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
lemma dotVec_smul_right {d : ℕ} (c : ℝ) (x y : Vec d) :
    dotVec x (c • y) = c * dotVec x y := by
  rw [dotVec_comm, dotVec_smul_left, dotVec_comm]
lemma euclideanNorm_smul {d : ℕ} (c : ℝ) (x : Vec d) :
    euclideanNorm (c • x) = |c| * euclideanNorm x := by
  unfold euclideanNorm
  have hsum : ∑ j : Fin d, ((c • x) j) ^ 2 = c ^ 2 * ∑ j : Fin d, (x j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
lemma euclideanNorm_sub_comm {d : ℕ} (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring
def householderMap {d : ℕ} (u : Vec d) : Vec d →ₗ[ℝ] Vec d where
  toFun x := fun j => x j - (2 * dotVec x u) * u j
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, dotVec_add_left]
    ring
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dotVec_smul_left]
    ring
lemma householderMap_apply {d : ℕ} (u x : Vec d) (j : Fin d) :
    householderMap u x j = x j - (2 * dotVec x u) * u j := rfl
lemma householderMap_dot_self {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) (x : Vec d) :
    dotVec (householderMap u x) u = -dotVec x u := by
  have hexp : ∀ j : Fin d,
      householderMap u x j * u j = x j * u j - 2 * dotVec x u * (u j * u j) := fun j => by
    rw [householderMap_apply]
    ring
  calc
    dotVec (householderMap u x) u = ∑ j : Fin d, householderMap u x j * u j := rfl
    _ = ∑ j : Fin d, (x j * u j - 2 * dotVec x u * (u j * u j)) :=
          Finset.sum_congr rfl fun j _ => hexp j
    _ = (∑ j : Fin d, x j * u j) - 2 * dotVec x u * ∑ j : Fin d, u j * u j := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = dotVec x u - 2 * dotVec x u * dotVec u u := rfl
    _ = -dotVec x u := by rw [hu]; ring
lemma householderMap_involutive {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) (x : Vec d) :
    householderMap u (householderMap u x) = x := by
  funext j
  rw [householderMap_apply, householderMap_dot_self hu, householderMap_apply]
  ring
lemma householderMap_comp_self {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) :
    (householderMap u).comp (householderMap u) = LinearMap.id := by
  ext x j
  simp only [LinearMap.comp_apply, LinearMap.id_apply, householderMap_involutive hu]
lemma householderMap_det_sq {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) :
    LinearMap.det (householderMap u) * LinearMap.det (householderMap u) = 1 := by
  rw [← LinearMap.det_comp, householderMap_comp_self hu, LinearMap.det_id]
lemma householderMap_norm {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) (x : Vec d) :
    euclideanNorm (householderMap u x) = euclideanNorm x := by
  unfold euclideanNorm
  congr 1
  have hexp : ∀ j : Fin d,
      (householderMap u x j) ^ 2 =
        (x j) ^ 2 - 4 * dotVec x u * (x j * u j) +
          4 * (dotVec x u) ^ 2 * (u j * u j) := fun j => by
    rw [householderMap_apply]
    ring
  calc
    ∑ j : Fin d, (householderMap u x j) ^ 2
        = ∑ j : Fin d, ((x j) ^ 2 - 4 * dotVec x u * (x j * u j) +
            4 * (dotVec x u) ^ 2 * (u j * u j)) :=
          Finset.sum_congr rfl fun j _ => hexp j
    _ = (∑ j : Fin d, (x j) ^ 2) - 4 * dotVec x u * (∑ j : Fin d, x j * u j) +
          4 * (dotVec x u) ^ 2 * (∑ j : Fin d, u j * u j) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (∑ j : Fin d, (x j) ^ 2) - 4 * dotVec x u * dotVec x u +
          4 * (dotVec x u) ^ 2 * dotVec u u := rfl
    _ = ∑ j : Fin d, (x j) ^ 2 := by rw [hu]; ring
lemma householderMap_continuous {d : ℕ} (u : Vec d) :
    Continuous (householderMap u) := by
  refine continuous_pi fun j => ?_
  have hdot : Continuous (fun x : Vec d => dotVec x u) := by
    unfold dotVec
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).mul continuous_const
  exact (continuous_apply j).sub ((continuous_const.mul hdot).mul continuous_const)
lemma householderMap_measurePreserving_volume {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) :
    MeasurePreserving (householderMap u) (volume : Measure (Vec d)) (volume : Measure (Vec d)) := by
  have hdet_sq := householderMap_det_sq hu
  have hdet_ne : LinearMap.det (householderMap u) ≠ 0 := by
    intro h0
    simp [h0] at hdet_sq
  have habs_det : |LinearMap.det (householderMap u)| = 1 := by
    have hsq : |LinearMap.det (householderMap u)| ^ 2 = 1 := by
      rw [sq_abs, sq, hdet_sq]
    nlinarith [abs_nonneg (LinearMap.det (householderMap u))]
  refine ⟨(householderMap_continuous u).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ne (volume : Measure (Vec d)),
    abs_inv, habs_det, inv_one, ENNReal.ofReal_one, one_smul]
lemma householderMap_measurePreserving_heatMeasure {d : ℕ} {u : Vec d} (hu : dotVec u u = 1) :
    MeasurePreserving (householderMap u) (heatMeasure d 1) (heatMeasure d 1) := by
  have hmeas : Measurable (householderMap u) := (householderMap_continuous u).measurable
  have hvol := householderMap_measurePreserving_volume hu
  have hkern : ∀ x : Vec d, heatKernelENNReal d 1 (householderMap u x) = heatKernelENNReal d 1 x := by
    intro x
    rw [heatKernelENNReal_eq_ofReal, heatKernelENNReal_eq_ofReal,
      heatKernelReal_eq_exp, heatKernelReal_eq_exp, householderMap_norm hu]
  refine ⟨hmeas, ?_⟩
  rw [heatMeasure_eq_withDensity one_ne_zero]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs,
    ← lintegral_indicator (hmeas hs), ← lintegral_indicator hs]
  have hind : ∀ x : Vec d,
      (householderMap u ⁻¹' s).indicator (heatKernelENNReal d 1) x =
        s.indicator (heatKernelENNReal d 1) (householderMap u x) := fun x => by
    by_cases hx : householderMap u x ∈ s
    · simp [Set.mem_preimage, hx, hkern x]
    · simp [Set.mem_preimage, hx]
  simp_rw [hind]
  exact hvol.lintegral_comp ((measurable_heatKernelENNReal d 1).indicator hs)
lemma exists_orth_map_eq {d : ℕ} {y z : Vec d} (hnorm : euclideanNorm y = euclideanNorm z) :
    ∃ T : Vec d →ₗ[ℝ] Vec d,
      MeasurePreserving T (heatMeasure d 1) (heatMeasure d 1) ∧
      (∀ x : Vec d, euclideanNorm (T x) = euclideanNorm x) ∧
      T y = z := by
  by_cases hyz : y = z
  · subst hyz
    exact ⟨LinearMap.id, MeasurePreserving.id _, fun _ => rfl, rfl⟩
  · let w : Vec d := y - z
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hyz
    have hnw_pos : 0 < euclideanNorm w := euclideanNorm_pos_of_ne_zero hw_ne
    let u : Vec d := (euclideanNorm w)⁻¹ • w
    have hu : dotVec u u = 1 := by
      dsimp only [u]
      rw [dotVec_smul_left, dotVec_smul_right, dotVec_self]
      field_simp [hnw_pos.ne']
    have hdot_yw : 2 * dotVec y w = (euclideanNorm w) ^ 2 := by
      have hww : (euclideanNorm w) ^ 2 = dotVec y y - 2 * dotVec y z + dotVec z z := by
        rw [← dotVec_self w]
        dsimp only [w]
        rw [dotVec_sub_left, dotVec_sub_right, dotVec_sub_right, dotVec_comm z y]
        ring
      have hyz_sq : dotVec z z = dotVec y y := by
        rw [dotVec_self, dotVec_self, hnorm]
      have hsub : dotVec y w = dotVec y y - dotVec y z := by
        dsimp only [w]
        exact dotVec_sub_right y y z
      linarith
    refine ⟨householderMap u, householderMap_measurePreserving_heatMeasure hu,
      householderMap_norm hu, ?_⟩
    funext j
    rw [householderMap_apply]
    have hdot_yu : 2 * dotVec y u = euclideanNorm w := by
      dsimp only [u]
      rw [dotVec_smul_right]
      have hmul : 2 * ((euclideanNorm w)⁻¹ * dotVec y w) =
          (euclideanNorm w)⁻¹ * (2 * dotVec y w) := by ring
      rw [hmul, hdot_yw]
      field_simp [hnw_pos.ne']
    rw [hdot_yu]
    dsimp only [u, w]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have hcancel : euclideanNorm w * ((euclideanNorm w)⁻¹ * (y j - z j)) = y j - z j := by
      field_simp [hnw_pos.ne']
    linarith
def unitProj {d : ℕ} (x : Vec d) : Vec d :=
  fun j => x j / euclideanNorm x
lemma measurable_unitProj (d : ℕ) : Measurable (unitProj (d := d)) := by
  refine measurable_pi_lambda _ fun j => ?_
  exact (measurable_pi_apply j).div (measurable_euclideanNorm d)
lemma ballInitial_eq_map_unitProj (d : ℕ) :
    ballInitial d = Measure.map (unitProj (d := d)) (heatMeasure d 1) := rfl
instance isProbabilityMeasure_ballInitial (d : ℕ) :
    IsProbabilityMeasure (ballInitial d) := by
  rw [ballInitial_eq_map_unitProj]
  exact Measure.isProbabilityMeasure_map (measurable_unitProj d).aemeasurable
lemma euclideanNorm_unitProj {d : ℕ} {x : Vec d} (hx : x ≠ 0) :
    euclideanNorm (unitProj x) = 1 := by
  have hpos : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  have hsum : ∑ j : Fin d, (unitProj x j) ^ 2 = 1 := by
    unfold unitProj
    simp_rw [div_pow]
    rw [← Finset.sum_div, ← euclideanNorm_sq, div_self (pow_ne_zero 2 hpos.ne')]
  unfold euclideanNorm
  rw [hsum, Real.sqrt_one]
lemma unitProj_linear_orth {d : ℕ} (T : Vec d →ₗ[ℝ] Vec d)
    (hnorm : ∀ x : Vec d, euclideanNorm (T x) = euclideanNorm x) (x : Vec d) :
    unitProj (T x) = T (unitProj x) := by
  have hup : unitProj x = (euclideanNorm x)⁻¹ • x := by
    funext j
    simp [unitProj, div_eq_inv_mul]
  have hupT : unitProj (T x) = (euclideanNorm (T x))⁻¹ • T x := by
    funext j
    simp [unitProj, div_eq_inv_mul]
  rw [hupT, hup, hnorm x, map_smul]
lemma heatMeasure_singleton_zero {d : ℕ} (hd : 0 < d) :
    heatMeasure d 1 ({0} : Set (Vec d)) = 0 := by
  rw [heatMeasure_eq_withDensity one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
  have hvol0 : (volume : Measure (Vec d)) ({0} : Set (Vec d)) = 0 := by
    have hpi : ({0} : Set (Vec d)) = Set.univ.pi (fun _ : Fin d => ({0} : Set ℝ)) := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_univ_pi]
      constructor
      · intro hx j; simp [hx]
      · intro hx; funext j; exact hx j
    rw [hpi, volume_pi, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) ?_
    simp
  exact setLIntegral_measure_zero _ _ hvol0
lemma heatMeasure_ae_ne_zero {d : ℕ} (hd : 0 < d) :
    ∀ᵐ x : Vec d ∂heatMeasure d 1, x ≠ 0 := by
  rw [ae_iff]
  have hset : {x : Vec d | ¬x ≠ 0} = ({0} : Set (Vec d)) := by
    ext x
    simp
  rw [hset]
  exact heatMeasure_singleton_zero hd
lemma ballInitial_ae_euclideanNorm_eq_one {d : ℕ} (hd : 0 < d) :
    ∀ᵐ x : Vec d ∂ballInitial d, euclideanNorm x = 1 := by
  rw [ballInitial_eq_map_unitProj, ae_map_iff (measurable_unitProj d).aemeasurable]
  · filter_upwards [heatMeasure_ae_ne_zero hd] with x hx
    exact euclideanNorm_unitProj hx
  · exact measurableSet_eq_fun (measurable_euclideanNorm d) measurable_const
def e0Vec (d : ℕ) (hd : 0 < d) : Vec d :=
  fun j => if j = ⟨0, hd⟩ then 1 else 0
lemma euclideanNorm_e0Vec (d : ℕ) (hd : 0 < d) :
    euclideanNorm (e0Vec d hd) = 1 := by
  unfold euclideanNorm e0Vec
  have hsum : ∑ j : Fin d, (if j = (⟨0, hd⟩ : Fin d) then (1 : ℝ) else 0) ^ 2 = 1 := by
    have hite : ∀ j : Fin d,
        (if j = (⟨0, hd⟩ : Fin d) then (1 : ℝ) else 0) ^ 2 =
          if j = (⟨0, hd⟩ : Fin d) then 1 else 0 := fun j => by
      split_ifs <;> norm_num
    simp_rw [hite]
    simp
  rw [hsum, Real.sqrt_one]
lemma euclideanNorm_smul_e0Vec {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    euclideanNorm (r • e0Vec d hd) = r := by
  rw [euclideanNorm_smul, abs_of_nonneg hr, euclideanNorm_e0Vec, mul_one]
lemma euclideanNorm_unitProj_sub_smul_e0Vec {d : ℕ} (hd : 0 < d) {x : Vec d} (hx : x ≠ 0)
    (r : ℝ) :
    (euclideanNorm (unitProj x - r • e0Vec d hd)) ^ 2 =
      1 - 2 * r * (x ⟨0, hd⟩ / euclideanNorm x) + r ^ 2 := by
  rw [← dotVec_self, dotVec_sub_left, dotVec_sub_right, dotVec_sub_right,
    dotVec_self, dotVec_self, euclideanNorm_unitProj hx,
    dotVec_comm (r • e0Vec d hd) (unitProj x),
    dotVec_smul_right, euclideanNorm_smul, euclideanNorm_e0Vec, mul_one, sq_abs]
  have hdot : dotVec (unitProj x) (e0Vec d hd) = x ⟨0, hd⟩ / euclideanNorm x := by
    unfold dotVec e0Vec unitProj
    have hite : ∀ j : Fin d,
        x j / euclideanNorm x * (if j = (⟨0, hd⟩ : Fin d) then (1 : ℝ) else 0) =
          if j = (⟨0, hd⟩ : Fin d) then x j / euclideanNorm x else 0 := fun j => by
      split_ifs <;> ring
    simp_rw [hite]
    simp
  rw [hdot]
  ring
lemma ballInitial_lintegral_radial_eq_axis {d : ℕ} (hd : 0 < d)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (y : Vec d) :
    ∫⁻ s : Vec d, F (euclideanNorm (y - s)) ∂ballInitial d =
      ∫⁻ x : Vec d,
        F (Real.sqrt (1 - 2 * euclideanNorm y * (x ⟨0, hd⟩ / euclideanNorm x) +
          (euclideanNorm y) ^ 2)) ∂heatMeasure d 1 := by
  have hmeas_y : Measurable (fun s : Vec d => F (euclideanNorm (y - s))) :=
    hF.comp ((measurable_euclideanNorm d).comp (measurable_const.sub measurable_id))
  rw [ballInitial_eq_map_unitProj, lintegral_map hmeas_y (measurable_unitProj d)]
  let r : ℝ := euclideanNorm y
  let z : Vec d := r • e0Vec d hd
  have hnorm_yz : euclideanNorm y = euclideanNorm z := by
    dsimp only [z, r]
    rw [euclideanNorm_smul_e0Vec hd (heat_euclideanNorm_nonneg y)]
  rcases exists_orth_map_eq hnorm_yz with ⟨T, hmp, hTnorm, hTy⟩
  have hcongr1 : ∀ x : Vec d,
      F (euclideanNorm (y - unitProj x)) = F (euclideanNorm (unitProj (T x) - z)) := by
    intro x
    congr 1
    rw [euclideanNorm_sub_comm, ← hTnorm (unitProj x - y), map_sub,
      ← unitProj_linear_orth T hTnorm x, hTy]
  simp_rw [hcongr1]
  have hmeas_z : Measurable (fun u : Vec d => F (euclideanNorm (unitProj u - z))) :=
    hF.comp ((measurable_euclideanNorm d).comp ((measurable_unitProj d).sub measurable_const))
  rw [hmp.lintegral_comp hmeas_z]
  refine lintegral_congr_ae ?_
  filter_upwards [heatMeasure_ae_ne_zero hd] with x hx
  congr 1
  have hsq := euclideanNorm_unitProj_sub_smul_e0Vec hd hx r
  rw [← hsq, Real.sqrt_sq (heat_euclideanNorm_nonneg _)]
def sliceConst (d' : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
    ∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1
lemma lintegral_volume_real_scale {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : ℝ, g z ∂(volume : Measure ℝ) =
      ENNReal.ofReal a * ∫⁻ s : ℝ, g (a * s) ∂(volume : Measure ℝ) := by
  have hmap : Measure.map (a • ·) (volume : Measure ℝ) =
      ENNReal.ofReal (a⁻¹) • (volume : Measure ℝ) := by
    rw [Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne']
    simp [Module.finrank_self, abs_of_pos (inv_pos.mpr ha)]
  have h1 : ∫⁻ s : ℝ, g (a * s) ∂(volume : Measure ℝ) =
      ENNReal.ofReal (a⁻¹) * ∫⁻ z : ℝ, g z ∂(volume : Measure ℝ) := by
    have hsmul : (fun s : ℝ => g (a * s)) = fun s : ℝ => g (a • s) := rfl
    rw [hsmul, ← lintegral_map hg (measurable_const_smul a), hmap, lintegral_smul_measure]
    rfl
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]
lemma lintegral_volume_vec_scale {d' : ℕ} {c : ℝ} (hc : 0 < c) {H : Vec d' → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ w : Vec d', H (c • w) ∂(volume : Measure (Vec d')) =
      ENNReal.ofReal ((c ^ d')⁻¹) * ∫⁻ v : Vec d', H v ∂(volume : Measure (Vec d')) := by
  have hfin : Module.finrank ℝ (Vec d') = d' := by
    simp [Vec]
  have hmap : Measure.map (c • ·) (volume : Measure (Vec d')) =
      ENNReal.ofReal ((c ^ d')⁻¹) • (volume : Measure (Vec d')) := by
    rw [Measure.map_addHaar_smul (volume : Measure (Vec d')) hc.ne', hfin,
      abs_of_pos (inv_pos.mpr (pow_pos hc d'))]
  rw [← lintegral_map hH (measurable_const_smul c), hmap, lintegral_smul_measure]
  rfl
lemma heatKernelENNReal_smul_sqrt_one_add_sq (d' : ℕ) (s : ℝ) (w : Vec d') :
    heatKernelENNReal d' 1 w * ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) =
      heatKernelENNReal d' 1 (Real.sqrt (1 + s ^ 2) • w) := by
  rw [heatKernelENNReal_eq_ofReal, heatKernelENNReal_eq_ofReal,
    ← ENNReal.ofReal_mul (heatKernelReal_nonneg d' 1 w)]
  congr 1
  rw [heatKernelReal_eq_exp, heatKernelReal_eq_exp, euclideanNorm_smul]
  have h1s : 0 ≤ 1 + s ^ 2 := by positivity
  have hsq : (|Real.sqrt (1 + s ^ 2)| * euclideanNorm w) ^ 2 =
      (1 + s ^ 2) * (euclideanNorm w) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt h1s]
  rw [hsq, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring
lemma heatMeasure_lintegral_coord_div_norm_real {d' : ℕ} (hd' : 1 ≤ d')
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Vec (d' + 1), f (x 0 / euclideanNorm x) ∂heatMeasure (d' + 1) 1 =
      sliceConst d' * ∫⁻ s : ℝ,
        f (s / Real.sqrt (1 + s ^ 2)) *
          ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2)) ∂(volume : Measure ℝ) := by
  let e : Vec (d' + 1) ≃ᵐ ℝ × Vec d' :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) 0
  have hmp : MeasurePreserving e (heatMeasure (d' + 1) 1)
      ((gaussianReal 0 1).prod (heatMeasure d' 1)) := by
    simpa only [heatMeasure, Fin.succAbove_zero] using
      measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) => gaussianReal 0 1) 0
  let G : ℝ × Vec d' → ℝ≥0∞ :=
    fun p => f (p.1 / Real.sqrt (p.1 ^ 2 + (euclideanNorm p.2) ^ 2))
  have hG_meas : Measurable G := by
    refine hf.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp ?_))
    exact (measurable_fst.pow_const 2).add
      (((measurable_euclideanNorm d').comp measurable_snd).pow_const 2)
  have hcomp : ∀ x : Vec (d' + 1), f (x 0 / euclideanNorm x) = G (e x) := by
    intro x
    dsimp only [G, e]
    congr 2
    unfold euclideanNorm
    congr 1
    rw [Fin.sum_univ_succ]
    congr 1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    rfl
  simp_rw [hcomp]
  rw [hmp.lintegral_comp hG_meas, lintegral_prod_symm _ hG_meas.aemeasurable]
  have hinner_w : ∀ w : Vec d', w ≠ 0 →
      (∫⁻ z : ℝ, G (z, w) ∂gaussianReal 0 1) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (euclideanNorm w) *
          ∫⁻ s : ℝ,
            ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2)) ∂(volume : Measure ℝ) := by
    intro w hw
    have hnw_pos : 0 < euclideanNorm w := euclideanNorm_pos_of_ne_zero hw
    have hGw_meas : Measurable (fun z : ℝ => G (z, w)) :=
      hG_meas.comp (measurable_id.prodMk measurable_const)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hGw_meas]
    simp only [Pi.mul_apply]
    have hprod_meas : Measurable (fun z : ℝ => gaussianPDF 0 1 z * G (z, w)) :=
      (measurable_gaussianPDF 0 1).mul hGw_meas
    rw [lintegral_volume_real_scale hnw_pos hprod_meas]
    have hcongr_s : ∀ s : ℝ,
        gaussianPDF 0 1 (euclideanNorm w * s) * G (euclideanNorm w * s, w) =
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
            (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2))) := by
      intro s
      have harg : (euclideanNorm w * s) /
          Real.sqrt ((euclideanNorm w * s) ^ 2 + (euclideanNorm w) ^ 2) =
            s / Real.sqrt (1 + s ^ 2) := by
        have hsum : (euclideanNorm w * s) ^ 2 + (euclideanNorm w) ^ 2 =
            (euclideanNorm w) ^ 2 * (1 + s ^ 2) := by ring
        rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnw_pos.le,
          mul_div_mul_left _ _ hnw_pos.ne']
      have hpdf : gaussianPDF 0 1 (euclideanNorm w * s) =
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
            ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) := by
        unfold gaussianPDF gaussianPDFReal
        simp only [sub_zero, NNReal.coe_one, mul_one]
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
      dsimp only [G]
      rw [harg, hpdf, mul_assoc]
    simp_rw [hcongr_s]
    rw [lintegral_const_mul _]
    · ring
    · refine (ENNReal.measurable_ofReal.comp ?_).mul
        (hf.comp (measurable_id.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_id.pow_const 2)))))
      exact Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)
  have hd'_pos : 0 < d' := Nat.lt_of_lt_of_le Nat.zero_lt_one hd'
  have hcongr_w :
      ∫⁻ w : Vec d', (∫⁻ z : ℝ, G (z, w) ∂gaussianReal 0 1) ∂heatMeasure d' 1 =
        ∫⁻ w : Vec d',
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (euclideanNorm w) *
            ∫⁻ s : ℝ,
              ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
                f (s / Real.sqrt (1 + s ^ 2)) ∂(volume : Measure ℝ) ∂heatMeasure d' 1 := by
    refine lintegral_congr_ae ?_
    filter_upwards [heatMeasure_ae_ne_zero hd'_pos] with w hw
    exact hinner_w w hw
  rw [hcongr_w]
  have hmeas_inner : Measurable (fun p : Vec d' × ℝ =>
      heatKernelENNReal d' 1 p.1 * ENNReal.ofReal (euclideanNorm p.1) *
        (ENNReal.ofReal (Real.exp (-(euclideanNorm p.1) ^ 2 * p.2 ^ 2 / 2)) *
          f (p.2 / Real.sqrt (1 + p.2 ^ 2)))) := by
    have h1 : Measurable (fun p : Vec d' × ℝ => heatKernelENNReal d' 1 p.1) :=
      (measurable_heatKernelENNReal d' 1).comp measurable_fst
    have h2 : Measurable (fun p : Vec d' × ℝ => ENNReal.ofReal (euclideanNorm p.1)) :=
      ENNReal.measurable_ofReal.comp ((measurable_euclideanNorm d').comp measurable_fst)
    have h3 : Measurable (fun p : Vec d' × ℝ =>
        ENNReal.ofReal (Real.exp (-(euclideanNorm p.1) ^ 2 * p.2 ^ 2 / 2))) := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      have hsq1 : Measurable (fun p : Vec d' × ℝ => -((euclideanNorm p.1) ^ 2)) :=
        (((measurable_euclideanNorm d').comp measurable_fst).pow_const 2).neg
      exact (hsq1.mul (measurable_snd.pow_const 2)).div_const 2
    have h4 : Measurable (fun p : Vec d' × ℝ => f (p.2 / Real.sqrt (1 + p.2 ^ 2))) :=
      hf.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp
        (measurable_const.add (measurable_snd.pow_const 2))))
    exact (h1.mul h2).mul (h3.mul h4)
  have hmeas_w : Measurable (fun w : Vec d' =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (euclideanNorm w) *
        ∫⁻ s : ℝ,
          ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
            f (s / Real.sqrt (1 + s ^ 2)) ∂(volume : Measure ℝ)) := by
    have hinner2 : Measurable (fun p : Vec d' × ℝ =>
        ENNReal.ofReal (Real.exp (-(euclideanNorm p.1) ^ 2 * p.2 ^ 2 / 2)) *
          f (p.2 / Real.sqrt (1 + p.2 ^ 2))) := by
      refine (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)).mul
        (hf.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_snd.pow_const 2)))))
      exact ((((measurable_euclideanNorm d').comp measurable_fst).pow_const 2).neg.mul
        (measurable_snd.pow_const 2)).div_const 2
    exact (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm d'))).mul
      hinner2.lintegral_prod_right'
  rw [heatMeasure_eq_withDensity one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernelENNReal d' 1) hmeas_w]
  simp only [Pi.mul_apply]
  have hpull : ∀ w : Vec d',
      heatKernelENNReal d' 1 w *
          (ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (euclideanNorm w) *
            ∫⁻ s : ℝ,
              ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
                f (s / Real.sqrt (1 + s ^ 2)) ∂(volume : Measure ℝ)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ∫⁻ s : ℝ,
            heatKernelENNReal d' 1 w * ENNReal.ofReal (euclideanNorm w) *
              (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
                f (s / Real.sqrt (1 + s ^ 2))) ∂(volume : Measure ℝ) := by
    intro w
    rw [lintegral_const_mul _]
    · ring
    · refine (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)).mul
        (hf.comp (measurable_id.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_id.pow_const 2)))))
      exact ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)
  simp_rw [hpull]
  rw [lintegral_const_mul _ hmeas_inner.lintegral_prod_right']
  rw [lintegral_lintegral_swap hmeas_inner.aemeasurable]
  have hswap_s : ∀ s : ℝ,
      (∫⁻ w : Vec d',
          heatKernelENNReal d' 1 w * ENNReal.ofReal (euclideanNorm w) *
            (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2))) ∂(volume : Measure (Vec d'))) =
        (∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1) *
          (f (s / Real.sqrt (1 + s ^ 2)) *
            ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2))) := by
    intro s
    let c : ℝ := Real.sqrt (1 + s ^ 2)
    have h1s_pos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hc_pos : 0 < c := Real.sqrt_pos.mpr h1s_pos
    have hrew : ∀ w : Vec d',
        heatKernelENNReal d' 1 w * ENNReal.ofReal (euclideanNorm w) *
            (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2))) =
          (f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal c⁻¹) *
            (heatKernelENNReal d' 1 (c • w) * ENNReal.ofReal (euclideanNorm (c • w))) := by
      intro w
      have hnorm_cw : euclideanNorm w = c⁻¹ * euclideanNorm (c • w) := by
        rw [euclideanNorm_smul, abs_of_pos hc_pos]
        field_simp [hc_pos.ne']
      have hker := heatKernelENNReal_smul_sqrt_one_add_sq d' s w
      calc
        heatKernelENNReal d' 1 w * ENNReal.ofReal (euclideanNorm w) *
            (ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2)) *
              f (s / Real.sqrt (1 + s ^ 2)))
            = f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal (euclideanNorm w) *
                (heatKernelENNReal d' 1 w *
                  ENNReal.ofReal (Real.exp (-(euclideanNorm w) ^ 2 * s ^ 2 / 2))) := by ring
        _ = f (s / Real.sqrt (1 + s ^ 2)) *
              (ENNReal.ofReal c⁻¹ * ENNReal.ofReal (euclideanNorm (c • w))) *
              heatKernelENNReal d' 1 (c • w) := by
              rw [hker, hnorm_cw, ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
        _ = (f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal c⁻¹) *
              (heatKernelENNReal d' 1 (c • w) * ENNReal.ofReal (euclideanNorm (c • w))) := by
              ring
    simp_rw [hrew]
    let H : Vec d' → ℝ≥0∞ := fun v => heatKernelENNReal d' 1 v * ENNReal.ofReal (euclideanNorm v)
    have hH_meas : Measurable H :=
      (measurable_heatKernelENNReal d' 1).mul
        (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm d'))
    have hH_cw_meas : Measurable (fun w : Vec d' => H (c • w)) :=
      hH_meas.comp (measurable_const_smul c)
    change (∫⁻ w : Vec d',
        (f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal c⁻¹) * H (c • w)
        ∂(volume : Measure (Vec d'))) = _
    rw [lintegral_const_mul _ hH_cw_meas, lintegral_volume_vec_scale hc_pos hH_meas]
    have hH_int : ∫⁻ v : Vec d', H v ∂(volume : Measure (Vec d')) =
        ∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1 := by
      have hmn : Measurable (fun v : Vec d' => ENNReal.ofReal (euclideanNorm v)) :=
        ENNReal.measurable_ofReal.comp (measurable_euclideanNorm d')
      rw [heatMeasure_eq_withDensity one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_heatKernelENNReal d' 1) hmn]
      rfl
    rw [hH_int]
    have hpow : ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((c ^ d')⁻¹) =
        ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2)) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
      congr 1
      have h1 : c⁻¹ * (c ^ d')⁻¹ = (c⁻¹) ^ (d' + 1) := by
        rw [pow_succ', inv_pow]
      rw [h1]
      exact inv_sqrt_pow_eq_rpow h1s_pos (d' + 1)
    calc
      f (s / Real.sqrt (1 + s ^ 2)) * ENNReal.ofReal c⁻¹ *
          (ENNReal.ofReal ((c ^ d')⁻¹) *
            ∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1)
          = (∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1) *
              (f (s / Real.sqrt (1 + s ^ 2)) *
                (ENNReal.ofReal c⁻¹ * ENNReal.ofReal ((c ^ d')⁻¹))) := by ring
      _ = (∫⁻ v : Vec d', ENNReal.ofReal (euclideanNorm v) ∂heatMeasure d' 1) *
            (f (s / Real.sqrt (1 + s ^ 2)) *
              ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2))) := by
            rw [hpow]
  simp_rw [hswap_s]
  have hmeas_s : Measurable (fun s : ℝ =>
      f (s / Real.sqrt (1 + s ^ 2)) *
        ENNReal.ofReal ((1 + s ^ 2) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2))) := by
    refine (hf.comp (measurable_id.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.add (measurable_id.pow_const 2))))).mul ?_
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.add (measurable_id.pow_const 2)).pow_const _)
  rw [lintegral_const_mul _ hmeas_s, ← mul_assoc]
  rfl
def tanProj (u : ℝ) : ℝ :=
  u / Real.sqrt (1 - u ^ 2)
def invTanProj (s : ℝ) : ℝ :=
  s / Real.sqrt (1 + s ^ 2)
lemma one_sub_sq_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < 1 - u ^ 2 := by
  have h1 : -1 < u := hu.1
  have h2 : u < 1 := hu.2
  nlinarith
lemma one_add_tanProj_sq {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    1 + (tanProj u) ^ 2 = (1 - u ^ 2)⁻¹ := by
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  unfold tanProj
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring
lemma invTanProj_tanProj {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    invTanProj (tanProj u) = u := by
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hpos
  unfold invTanProj
  rw [one_add_tanProj_sq hu, Real.sqrt_inv]
  unfold tanProj
  field_simp [hsqrt_pos.ne']
lemma invTanProj_mem_Ioo (s : ℝ) :
    invTanProj s ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr h1s
  have habs_lt : |s| < Real.sqrt (1 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  have hlt1 : |invTanProj s| < 1 := by
    unfold invTanProj
    rw [abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos]
    exact habs_lt
  exact abs_lt.mp hlt1
lemma tanProj_invTanProj (s : ℝ) :
    tanProj (invTanProj s) = s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr h1s
  unfold tanProj invTanProj
  have h1sub : 1 - (s / Real.sqrt (1 + s ^ 2)) ^ 2 = (1 + s ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt h1s.le]
    field_simp [h1s.ne']
    ring
  rw [h1sub, Real.sqrt_inv]
  field_simp [hsqrt_pos.ne']
lemma tanProj_image_Ioo :
    tanProj '' Set.Ioo (-1 : ℝ) 1 = Set.univ := by
  ext s
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  exact ⟨invTanProj s, invTanProj_mem_Ioo s, tanProj_invTanProj s⟩
lemma tanProj_injOn :
    Set.InjOn tanProj (Set.Ioo (-1 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ h
  rw [← invTanProj_tanProj hu₁, ← invTanProj_tanProj hu₂, h]
lemma hasDerivAt_tanProj {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt tanProj ((1 - u ^ 2) ^ (-(3 : ℝ) / 2)) u := by
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hpos
  have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * u) u := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    have h := (hasDerivAt_const u (1 : ℝ)).sub hsq
    rw [show (0 : ℝ) - 2 * u = -2 * u by ring] at h
    exact h
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u :=
    hbase.sqrt hpos.ne'
  have hdiv : HasDerivAt (fun t : ℝ => t / Real.sqrt (1 - t ^ 2))
      ((1 * Real.sqrt (1 - u ^ 2) - u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) /
        (Real.sqrt (1 - u ^ 2)) ^ 2) u :=
    (hasDerivAt_id u).div hsqrt hsqrt_pos.ne'
  have hval :
      (1 * Real.sqrt (1 - u ^ 2) - u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) /
        (Real.sqrt (1 - u ^ 2)) ^ 2 = (1 - u ^ 2) ^ (-(3 : ℝ) / 2) := by
    have hpow : (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = (1 - u ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - u ^ 2)]
      rw [← Real.rpow_add hpos]
      congr 1
      norm_num
    have hinv : ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2))⁻¹ = (1 - u ^ 2) ^ (-(3 : ℝ) / 2) := by
      rw [hpow, ← Real.rpow_neg hpos.le]
      congr 1
      ring
    rw [← hinv, Real.sq_sqrt hpos.le]
    have h1 : 1 * Real.sqrt (1 - u ^ 2) - u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) =
        1 / Real.sqrt (1 - u ^ 2) := by
      have hsq : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1 - u ^ 2 :=
        Real.mul_self_sqrt hpos.le
      rw [eq_div_iff hsqrt_pos.ne']
      calc
        (1 * Real.sqrt (1 - u ^ 2) - u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) *
            Real.sqrt (1 - u ^ 2)
            = Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) +
                u ^ 2 * (Real.sqrt (1 - u ^ 2) / Real.sqrt (1 - u ^ 2)) := by ring
        _ = (1 - u ^ 2) + u ^ 2 * 1 := by rw [hsq, div_self hsqrt_pos.ne']
        _ = 1 := by ring
    rw [h1, div_div, mul_comm (Real.sqrt (1 - u ^ 2)), one_div]
  unfold tanProj
  rw [← hval]
  exact hdiv
theorem heatMeasure_lintegral_coord_div_norm {d' : ℕ} (hd' : 1 ≤ d')
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Vec (d' + 1), f (x 0 / euclideanNorm x) ∂heatMeasure (d' + 1) 1 =
      sliceConst d' * ∫⁻ u : ℝ in Set.Ioo (-1 : ℝ) 1,
        f u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
  rw [heatMeasure_lintegral_coord_div_norm_real hd' hf]
  congr 1
  rw [← setLIntegral_univ, ← tanProj_image_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun u hu => (hasDerivAt_tanProj hu).hasDerivWithinAt) tanProj_injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_mem_Ioo hu
  have hderiv_pos : 0 < (1 - u ^ 2) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
  rw [abs_of_pos hderiv_pos]
  have hinv_eq : tanProj u / Real.sqrt (1 + (tanProj u) ^ 2) = u := invTanProj_tanProj hu
  rw [hinv_eq, one_add_tanProj_sq hu]
  have hpow1 : ((1 - u ^ 2)⁻¹) ^ (-(((d' + 1 : ℕ) : ℝ)) / 2) =
      (1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2) := by
    rw [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
    congr 1
    ring
  rw [hpow1]
  have hcomb :
      ENNReal.ofReal ((1 - u ^ 2) ^ (-(3 : ℝ) / 2)) *
          (f u * ENNReal.ofReal ((1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2))) =
        f u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
    calc
      ENNReal.ofReal ((1 - u ^ 2) ^ (-(3 : ℝ) / 2)) *
          (f u * ENNReal.ofReal ((1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2)))
          = f u * (ENNReal.ofReal ((1 - u ^ 2) ^ (-(3 : ℝ) / 2)) *
              ENNReal.ofReal ((1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2))) := by ring
      _ = f u * ENNReal.ofReal
            ((1 - u ^ 2) ^ (-(3 : ℝ) / 2) * (1 - u ^ 2) ^ ((((d' + 1 : ℕ) : ℝ)) / 2)) := by
            rw [← ENNReal.ofReal_mul hderiv_pos.le]
      _ = f u * ENNReal.ofReal ((1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
            rw [← Real.rpow_add hpos]
            congr 2
            push_cast
            ring
  exact hcomb
def chordRad (r v : ℝ) : ℝ :=
  Real.sqrt (1 - r ^ 2 * (1 - v ^ 2))
def chordLen (r v : ℝ) : ℝ :=
  chordRad r v - r * v
def chordMap (r v : ℝ) : ℝ :=
  r + v * chordLen r v
lemma chordRad_arg_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    0 < 1 - r ^ 2 * (1 - v ^ 2) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hrv : 0 ≤ r ^ 2 * v ^ 2 := by positivity
  nlinarith
lemma chordRad_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    0 < chordRad r v :=
  Real.sqrt_pos.mpr (chordRad_arg_pos hr0 hr1 v)
lemma chordRad_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    (chordRad r v) ^ 2 = 1 - r ^ 2 * (1 - v ^ 2) :=
  Real.sq_sqrt (chordRad_arg_pos hr0 hr1 v).le
lemma chordLen_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    0 < chordLen r v := by
  have hS_pos : 0 < chordRad r v := chordRad_pos hr0 hr1 v
  have hS_sq : (chordRad r v) ^ 2 = 1 - r ^ 2 + r ^ 2 * v ^ 2 := by
    rw [chordRad_sq hr0 hr1 v]
    ring
  have hlt : (r * v) ^ 2 < (chordRad r v) ^ 2 := by
    have hr2 : r ^ 2 < 1 := by nlinarith
    nlinarith
  have habs : |r * v| < chordRad r v := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hS_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  unfold chordLen
  linarith [(abs_lt.mp habs).2]
lemma chordMap_neg_one (r : ℝ) :
    chordMap r (-1) = -1 := by
  unfold chordMap chordLen chordRad
  norm_num
lemma chordMap_one (r : ℝ) :
    chordMap r 1 = 1 := by
  unfold chordMap chordLen chordRad
  norm_num
lemma chordMap_sq_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    1 - 2 * r * chordMap r v + r ^ 2 = (chordLen r v) ^ 2 := by
  have hS_sq := chordRad_sq hr0 hr1 v
  unfold chordMap chordLen
  nlinarith
lemma chordMap_one_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    1 - (chordMap r v) ^ 2 = (chordLen r v) ^ 2 * (1 - v ^ 2) := by
  have hS_sq := chordRad_sq hr0 hr1 v
  unfold chordMap chordLen
  nlinarith
lemma chordMap_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {v : ℝ}
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    chordMap r v ∈ Set.Icc (-1 : ℝ) 1 := by
  have hv2 : 0 ≤ 1 - v ^ 2 := by
    have h1 := hv.1
    have h2 := hv.2
    nlinarith
  have hu2 : 0 ≤ 1 - (chordMap r v) ^ 2 := by
    rw [chordMap_one_sub_sq hr0 hr1 v]
    exact mul_nonneg (sq_nonneg _) hv2
  constructor <;> nlinarith
lemma hasDerivAt_chordMap {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : ℝ) :
    HasDerivAt (chordMap r) ((chordLen r v) ^ 2 / chordRad r v) v := by
  have harg_pos := chordRad_arg_pos hr0 hr1 v
  have hS_pos := chordRad_pos hr0 hr1 v
  have harg : HasDerivAt (fun t : ℝ => 1 - r ^ 2 * (1 - t ^ 2)) (2 * r ^ 2 * v) v := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * v) v := by
      simpa using hasDerivAt_pow 2 v
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * v) v := by
      have h := (hasDerivAt_const v (1 : ℝ)).sub hsq
      rw [show (0 : ℝ) - 2 * v = -2 * v by ring] at h
      exact h
    have h2 : HasDerivAt (fun t : ℝ => r ^ 2 * (1 - t ^ 2)) (r ^ 2 * (-2 * v)) v :=
      h1.const_mul (r ^ 2)
    have h3 := (hasDerivAt_const v (1 : ℝ)).sub h2
    rw [show (0 : ℝ) - r ^ 2 * (-2 * v) = 2 * r ^ 2 * v by ring] at h3
    exact h3
  have hS : HasDerivAt (chordRad r) ((r ^ 2 * v) / chordRad r v) v := by
    have h := harg.sqrt harg_pos.ne'
    have hval : 2 * r ^ 2 * v / (2 * Real.sqrt (1 - r ^ 2 * (1 - v ^ 2))) =
        (r ^ 2 * v) / chordRad r v := by
      unfold chordRad
      field_simp [hS_pos.ne']
    rw [hval] at h
    exact h
  have hL : HasDerivAt (chordLen r) ((r ^ 2 * v) / chordRad r v - r) v := by
    have hr : HasDerivAt (fun t : ℝ => r * t) r v := by
      have h := (hasDerivAt_id v).const_mul r
      rw [mul_one] at h
      exact h
    exact hS.sub hr
  have hM : HasDerivAt (chordMap r)
      (0 + (1 * chordLen r v + v * ((r ^ 2 * v) / chordRad r v - r))) v :=
    (hasDerivAt_const v r).add ((hasDerivAt_id v).mul hL)
  have hval : 0 + (1 * chordLen r v + v * ((r ^ 2 * v) / chordRad r v - r)) =
      (chordLen r v) ^ 2 / chordRad r v := by
    unfold chordLen
    rw [eq_div_iff hS_pos.ne']
    calc
      (0 + (1 * (chordRad r v - r * v) + v * (r ^ 2 * v / chordRad r v - r))) * chordRad r v
          = (chordRad r v) ^ 2 - 2 * r * v * chordRad r v +
              r ^ 2 * v ^ 2 * (chordRad r v / chordRad r v) := by ring
      _ = (chordRad r v) ^ 2 - 2 * r * v * chordRad r v + r ^ 2 * v ^ 2 * 1 := by
            rw [div_self hS_pos.ne']
      _ = (chordRad r v - r * v) ^ 2 := by ring
  rw [hval] at hM
  exact hM
lemma continuous_chordRad {r : ℝ} : Continuous (chordRad r) := by
  unfold chordRad
  exact Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))))
lemma continuous_chordLen {r : ℝ} : Continuous (chordLen r) :=
  continuous_chordRad.sub (continuous_const.mul continuous_id)
lemma chordRad_neg (r v : ℝ) : chordRad r (-v) = chordRad r v := by
  unfold chordRad
  ring_nf
theorem integral_chord_identity {d' : ℕ} (hd' : 2 ≤ d') {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ u in (-1 : ℝ)..1,
        (1 - 2 * r * u + r ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2) *
          (1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) =
      ∫ v in (-1 : ℝ)..1, (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
  have hd'_real : (2 : ℝ) ≤ (d' : ℝ) := Nat.ofNat_le_cast.mpr hd'
  have halpha_nn : 0 ≤ ((d' : ℝ) - 2) / 2 := by linarith
  let g : ℝ → ℝ := fun u =>
    (1 - 2 * r * u + r ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2) *
      (1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)
  let f' : ℝ → ℝ := fun v => (chordLen r v) ^ 2 / chordRad r v
  have hf'_cont : ContinuousOn f' (Set.uIcc (-1 : ℝ) 1) := by
    refine ((continuous_chordLen.pow 2).div continuous_chordRad fun v =>
      (chordRad_pos hr0 hr1 v).ne').continuousOn
  have hg_cont : ContinuousOn g (chordMap r '' Set.uIcc (-1 : ℝ) 1) := by
    have hsub : chordMap r '' Set.uIcc (-1 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := by
      rintro _ ⟨v, hv, rfl⟩
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      exact chordMap_mem_Icc hr0 hr1 hv
    refine ContinuousOn.mono ?_ hsub
    refine ContinuousOn.mul ?_ ?_
    · refine ((continuous_const.sub (continuous_const.mul continuous_id)).add
        continuous_const).continuousOn.rpow_const fun u hu => Or.inl ?_
      have hu1 : u ≤ 1 := hu.2
      have hpos : 0 < 1 - 2 * r * u + r ^ 2 := by nlinarith
      exact hpos.ne'
    · refine (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
        fun _ _ => Or.inr halpha_nn
  have hsub_eq := intervalIntegral.integral_comp_mul_deriv'
    (a := (-1 : ℝ)) (b := 1) (f := chordMap r) (f' := f') (g := g)
    (fun v _ => hasDerivAt_chordMap hr0 hr1 v) hf'_cont hg_cont
  rw [chordMap_neg_one, chordMap_one] at hsub_eq
  rw [← hsub_eq]
  have hintegrand : ∀ v : ℝ, v ∈ Set.Icc (-1 : ℝ) 1 →
      (g ∘ chordMap r) v * f' v =
        (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) -
          (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
    intro v hv
    have hv2 : 0 ≤ 1 - v ^ 2 := by
      have h1 := hv.1
      have h2 := hv.2
      nlinarith
    have hL_pos : 0 < chordLen r v := chordLen_pos hr0 hr1 v
    have hS_pos : 0 < chordRad r v := chordRad_pos hr0 hr1 v
    dsimp only [Function.comp_apply, g, f']
    rw [chordMap_sq_sub hr0 hr1 v, chordMap_one_sub_sq hr0 hr1 v]
    rw [Real.mul_rpow (sq_nonneg _) hv2]
    have hpow1 : ((chordLen r v) ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2) =
        (chordLen r v) ^ (1 - (d' : ℝ)) := by
      rw [← Real.rpow_natCast (chordLen r v) 2, ← Real.rpow_mul hL_pos.le]
      congr 1
      push_cast
      ring
    have hpow2 : ((chordLen r v) ^ 2) ^ (((d' : ℝ) - 2) / 2) =
        (chordLen r v) ^ ((d' : ℝ) - 2) := by
      rw [← Real.rpow_natCast (chordLen r v) 2, ← Real.rpow_mul hL_pos.le]
      congr 1
      norm_num
      ring
    have hpow_comb :
        (chordLen r v) ^ (1 - (d' : ℝ)) * (chordLen r v) ^ ((d' : ℝ) - 2) *
            (chordLen r v) ^ 2 = chordLen r v := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_natCast (chordLen r v) 2,
        ← Real.rpow_add hL_pos]
      have hexp : 1 - (d' : ℝ) + ((d' : ℝ) - 2) + (2 : ℕ) = 1 := by
        push_cast
        ring
      rw [hexp, Real.rpow_one]
    rw [hpow1, hpow2]
    calc
      (chordLen r v) ^ (1 - (d' : ℝ)) *
          ((chordLen r v) ^ ((d' : ℝ) - 2) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) *
          ((chordLen r v) ^ 2 / chordRad r v)
          = ((chordLen r v) ^ (1 - (d' : ℝ)) * (chordLen r v) ^ ((d' : ℝ) - 2) *
              (chordLen r v) ^ 2) / chordRad r v * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
              ring
      _ = (chordLen r v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
            rw [hpow_comb]
      _ = (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) -
            (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) := by
            unfold chordLen
            rw [sub_div, div_self hS_pos.ne']
            ring
  have hcongr :
      (∫ v in (-1 : ℝ)..1, (g ∘ chordMap r) v * f' v) =
        ∫ v in (-1 : ℝ)..1,
          ((1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2) -
            (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    exact hintegrand v hv
  rw [hcongr]
  have hint1 : IntervalIntegrable (fun v : ℝ => (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2))
      volume (-1 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
      fun _ _ => Or.inr halpha_nn
  have hint2 : IntervalIntegrable
      (fun v : ℝ => (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2))
      volume (-1 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ ?_
    · exact ((continuous_const.mul continuous_id).div continuous_chordRad fun v =>
        (chordRad_pos hr0 hr1 v).ne').continuousOn
    · exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
        fun _ _ => Or.inr halpha_nn
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hodd_zero :
      (∫ v in (-1 : ℝ)..1,
          (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) = 0 := by
    let h : ℝ → ℝ := fun v => (r * v / chordRad r v) * (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)
    have hcomp_neg : (∫ v in (-1 : ℝ)..1, h (-v)) = ∫ v in (-1 : ℝ)..1, h v := by
      have h0 := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (f := h)
      simp only [neg_neg] at h0
      exact h0
    have hneg : ∀ v : ℝ, h (-v) = -h v := fun v => by
      dsimp only [h]
      rw [chordRad_neg, neg_sq]
      ring
    have h1 : (∫ v in (-1 : ℝ)..1, h (-v)) = -(∫ v in (-1 : ℝ)..1, h v) := by
      simp_rw [hneg]
      exact intervalIntegral.integral_neg
    linarith
  rw [hodd_zero, sub_zero]
lemma lintegral_Ioo_chord_identity {d' : ℕ} (hd' : 2 ≤ d') {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ u : ℝ in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((1 - 2 * r * u + r ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2)) *
        ENNReal.ofReal ((1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)) =
      ∫⁻ v : ℝ in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) := by
  have hd'_real : (2 : ℝ) ≤ (d' : ℝ) := Nat.ofNat_le_cast.mpr hd'
  have halpha_nn : 0 ≤ ((d' : ℝ) - 2) / 2 := by linarith
  let g : ℝ → ℝ := fun u =>
    (1 - 2 * r * u + r ^ 2) ^ (1 - (((d' + 1 : ℕ) : ℝ)) / 2) *
      (1 - u ^ 2) ^ (((d' : ℝ) - 2) / 2)
  let h : ℝ → ℝ := fun v => (1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · refine ((continuous_const.sub (continuous_const.mul continuous_id)).add
        continuous_const).continuousOn.rpow_const fun u hu => Or.inl ?_
      have hu1 : u ≤ 1 := hu.2
      exact (by nlinarith : (0 : ℝ) < 1 - 2 * r * u + r ^ 2).ne'
    · exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
        fun _ _ => Or.inr halpha_nn
  have hh_cont : ContinuousOn h (Set.Icc (-1 : ℝ) 1) :=
    (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
      fun _ _ => Or.inr halpha_nn
  have hg_int : IntegrableOn g (Set.Ioc (-1 : ℝ) 1) :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh_int : IntegrableOn h (Set.Ioc (-1 : ℝ) 1) :=
    hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu1 : u ≤ 1 := hu.2
    have hu_sq : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hq_pos : 0 < 1 - 2 * r * u + r ^ 2 := by nlinarith
    exact mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg hu_sq _)
  have hh_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv_sq : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    exact Real.rpow_nonneg hv_sq _
  have hreal_eq : (∫ u in Set.Ioc (-1 : ℝ) 1, g u) = ∫ v in Set.Ioc (-1 : ℝ) 1, h v := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact integral_chord_identity hd' hr0 hr1
  have hIoc_eq :
      ∫⁻ u in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (g u) =
        ∫⁻ v in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (h v) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
      ← ofReal_integral_eq_lintegral_ofReal hh_int hh_nn, hreal_eq]
  have hIoo_eq :
      ∫⁻ u in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (g u) =
        ∫⁻ v in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (h v) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hIoc_eq
  rw [← hIoo_eq]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hq_pos : 0 < 1 - 2 * r * u + r ^ 2 := by nlinarith [hu.1, hu.2]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hq_pos.le _)]
lemma ballCapacity_pos {d : ℕ} (hd : 2 < d) : 0 < ballCapacity d := by
  unfold ballCapacity
  have hd_real : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  have hhalf : 0 < (d : ℝ) / 2 - 1 := by linarith
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos hhalf
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity
lemma lintegral_Ici_heatKernelENNReal {d : ℕ} (hd : 2 < d) {z : Vec d} (hz : z ≠ 0) :
    ∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatKernelENNReal d t.toNNReal z =
      ENNReal.ofReal ((ballCapacity d)⁻¹ * (euclideanNorm z) ^ (2 - (d : ℝ))) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hint_eq := greenFunction_eq_ballCapacity_inv hd hz
  have hpos : 0 < (ballCapacity d)⁻¹ * (euclideanNorm z) ^ (2 - (d : ℝ)) := by
    have hcap := ballCapacity_pos hd
    have hnz := euclideanNorm_pos_of_ne_zero hz
    positivity
  have hint : IntegrableOn (fun t : ℝ => heatKernelReal d t.toNNReal z) (Set.Ioi (0 : ℝ)) := by
    by_contra hnot
    have h0 : (∫ t : ℝ in Set.Ioi (0 : ℝ), heatKernelReal d t.toNNReal z) = 0 :=
      integral_undef hnot
    rw [hint_eq] at h0
    exact hpos.ne' h0
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t : ℝ => heatKernelReal d t.toNNReal z) :=
    Filter.Eventually.of_forall fun t => heatKernelReal_nonneg d t.toNNReal z
  have hconv : ∫⁻ t : ℝ in Set.Ioi (0 : ℝ), ENNReal.ofReal (heatKernelReal d t.toNNReal z) =
      ENNReal.ofReal (∫ t : ℝ in Set.Ioi (0 : ℝ), heatKernelReal d t.toNNReal z) :=
    (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  simp_rw [heatKernelENNReal_eq_ofReal]
  rw [hconv, hint_eq]
theorem ballInitial_lintegral_newtonian {d : ℕ} (hd : 3 ≤ d) {y : Vec d} (hy : y ∈ unitBall d) :
    ∫⁻ x : Vec d, ENNReal.ofReal ((euclideanNorm (y - x)) ^ (2 - (d : ℝ))) ∂ballInitial d = 1 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hd'2 : 2 ≤ d' := by omega
  have hd'1 : 1 ≤ d' := by omega
  have hd_pos : 0 < d' + 1 := Nat.succ_pos d'
  let F : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (a ^ (2 - ((d' + 1 : ℕ) : ℝ)))
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  change ∫⁻ x : Vec (d' + 1), F (euclideanNorm (y - x)) ∂ballInitial (d' + 1) = 1
  rw [ballInitial_lintegral_radial_eq_axis hd_pos hF_meas y]
  let r : ℝ := euclideanNorm y
  have hr0 : 0 ≤ r := heat_euclideanNorm_nonneg y
  have hr1 : r < 1 := hy
  let f : ℝ → ℝ≥0∞ := fun u =>
    ENNReal.ofReal ((1 - 2 * r * u + r ^ 2) ^ (1 - ((d' + 1 : ℕ) : ℝ) / 2))
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub (measurable_const.mul measurable_id)).add
        measurable_const)).pow_const _)
  have hcongr_x :
      ∫⁻ x : Vec (d' + 1),
          F (Real.sqrt (1 - 2 * r * (x 0 / euclideanNorm x) + r ^ 2)) ∂heatMeasure (d' + 1) 1 =
        ∫⁻ x : Vec (d' + 1), f (x 0 / euclideanNorm x) ∂heatMeasure (d' + 1) 1 := by
    refine lintegral_congr_ae ?_
    filter_upwards [heatMeasure_ae_ne_zero hd_pos] with x hx
    have habs : |x 0 / euclideanNorm x| ≤ 1 := by
      have hpos : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact abs_coord_le_euclideanNorm x 0
    have hq_nn : 0 ≤ 1 - 2 * r * (x 0 / euclideanNorm x) + r ^ 2 := by
      have hle : x 0 / euclideanNorm x ≤ 1 := (abs_le.mp habs).2
      nlinarith
    dsimp only [F, f]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_nn]
    congr 1
    ring
  change ∫⁻ x : Vec (d' + 1),
      F (Real.sqrt (1 - 2 * r * (x 0 / euclideanNorm x) + r ^ 2)) ∂heatMeasure (d' + 1) 1 = 1
  rw [hcongr_x, heatMeasure_lintegral_coord_div_norm hd'1 hf_meas]
  dsimp only [f]
  rw [lintegral_Ioo_chord_identity hd'2 hr0 hr1]
  have h1 : sliceConst d' *
      ∫⁻ v : ℝ in Set.Ioo (-1 : ℝ) 1,
        (1 : ℝ≥0∞) * ENNReal.ofReal ((1 - v ^ 2) ^ (((d' : ℝ) - 2) / 2)) =
      ∫⁻ _x : Vec (d' + 1), (1 : ℝ≥0∞) ∂heatMeasure (d' + 1) 1 :=
    (heatMeasure_lintegral_coord_div_norm hd'1 (f := fun _ => (1 : ℝ≥0∞)) measurable_const).symm
  simp only [one_mul] at h1
  rw [h1, lintegral_const, measure_univ, mul_one]
theorem sphere_equilibrium_potential {d : ℕ} (hd : 3 ≤ d) {y : Vec d} (hy : y ∈ unitBall d) :
    ∫⁻ x : Vec d,
        (∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x))
        ∂ballInitial d =
      ENNReal.ofReal ((ballCapacity d)⁻¹) := by
  have hd2 : 2 < d := Nat.lt_of_lt_of_le (by norm_num) hd
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le (by norm_num) hd
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  have hcongr :
      ∫⁻ x : Vec d,
          (∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x))
          ∂ballInitial d =
        ∫⁻ x : Vec d,
          ENNReal.ofReal ((ballCapacity d)⁻¹) *
            ENNReal.ofReal ((euclideanNorm (y - x)) ^ (2 - (d : ℝ)))
          ∂ballInitial d := by
    refine lintegral_congr_ae ?_
    filter_upwards [ballInitial_ae_euclideanNorm_eq_one hd_pos] with x hx
    have hne : y - x ≠ 0 := by
      intro h0
      have hyx : y = x := sub_eq_zero.mp h0
      have hlt : euclideanNorm y < 1 := hy
      rw [hyx, hx] at hlt
      exact lt_irrefl 1 hlt
    rw [lintegral_Ici_heatKernelENNReal hd2 hne, ENNReal.ofReal_mul (inv_nonneg.mpr hcap_pos.le)]
  rw [hcongr]
  have hmeas_newt : Measurable (fun x : Vec d =>
      ENNReal.ofReal ((euclideanNorm (y - x)) ^ (2 - (d : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_euclideanNorm d).comp (measurable_const.sub measurable_id)).pow_const _)
  rw [lintegral_const_mul _ hmeas_newt, ballInitial_lintegral_newtonian hd hy, mul_one]
section BallFirstMoment
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
theorem singleOccupation_first_moment_lintegral (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (i : ℕ)
    {F : Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω,
        (∫⁻ y in unitBall d, F y ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))
        ∂P =
      ENNReal.ofReal ((ballCapacity d)⁻¹) * ∫⁻ y in unitBall d, F y ∂(volume : Measure (Vec d)) := by
  let G : Vec d → ℝ≥0∞ := (unitBall d).indicator F
  have hG_meas : Measurable G := hF.indicator (measurableSet_unitBall d)
  have h1 : ∀ ω,
      (∫⁻ y in unitBall d, F y ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) =
        ∫⁻ y, G y ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := fun ω =>
    (lintegral_indicator (measurableSet_unitBall d) F).symm
  simp_rw [h1]
  rw [brownianSample_lintegral_singleOccupation hS i hG_meas]
  have h2 : ∀ t : ℝ, ∫⁻ ω, G (path W Y i ω t) ∂P =
      ∫⁻ x, heatOp t.toNNReal G x ∂ballInitial d := fun t =>
    lintegral_path_eval hS i t hG_meas
  simp_rw [h2]
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hkern_eq : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) →
      (∫⁻ x, heatOp t.toNNReal G x ∂ballInitial d) =
        ∫⁻ x, (∫⁻ y, G y * heatKernelENNReal d t.toNNReal (y - x) ∂(volume : Measure (Vec d)))
          ∂ballInitial d := by
    intro t ht
    have ht_ne : t.toNNReal ≠ 0 := by
      intro h0
      have : t ≤ 0 := Real.toNNReal_eq_zero.mp h0
      linarith [Set.mem_Ioi.mp ht]
    refine lintegral_congr fun x => heatOp_eq_lintegral_kernel ht_ne hG_meas x
  rw [setLIntegral_congr_fun measurableSet_Ioi hkern_eq]
  have hjoint_meas : Measurable (fun p : (ℝ × Vec d) × Vec d =>
      G p.2 * heatKernelENNReal d p.1.1.toNNReal (p.2 - p.1.2)) := by
    refine (hG_meas.comp measurable_snd).mul ?_
    unfold heatKernelENNReal
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    have harg : Measurable (fun p : (ℝ × Vec d) × Vec d =>
        ((0 : ℝ), p.1.1.toNNReal, (p.2 - p.1.2) j)) :=
      measurable_const.prodMk
        ((continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_pi_apply j).comp (measurable_snd.sub (measurable_snd.comp measurable_fst))))
    exact measurable_uncurry_gaussianPDF.comp harg
  have hmeas_tx : Measurable (fun q : ℝ × Vec d =>
      ∫⁻ y : Vec d, G y * heatKernelENNReal d q.1.toNNReal (y - q.2)
        ∂(volume : Measure (Vec d))) :=
    hjoint_meas.lintegral_prod_right'
  rw [← lintegral_prod (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := ballInitial d) _
    hmeas_tx.aemeasurable]
  rw [← lintegral_prod (μ := (volume.restrict (Set.Ioi (0 : ℝ))).prod (ballInitial d))
    (ν := (volume : Measure (Vec d))) _ hjoint_meas.aemeasurable]
  rw [lintegral_prod_symm _ hjoint_meas.aemeasurable]
  have hy_eval : ∀ y : Vec d,
      (∫⁻ q : ℝ × Vec d, G y * heatKernelENNReal d q.1.toNNReal (y - q.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (ballInitial d))) =
        ENNReal.ofReal ((ballCapacity d)⁻¹) * G y := by
    intro y
    have hmeas_q : Measurable (fun q : ℝ × Vec d =>
        heatKernelENNReal d q.1.toNNReal (y - q.2)) := by
      unfold heatKernelENNReal
      refine Finset.measurable_prod Finset.univ fun j _ => ?_
      have harg : Measurable (fun q : ℝ × Vec d => ((0 : ℝ), q.1.toNNReal, (y - q.2) j)) :=
        measurable_const.prodMk
          ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp (measurable_const.sub measurable_snd)))
      exact measurable_uncurry_gaussianPDF.comp harg
    rw [lintegral_const_mul _ hmeas_q]
    by_cases hy : y ∈ unitBall d
    · rw [lintegral_prod_symm _ hmeas_q.aemeasurable]
      have hIoi : ∀ x : Vec d,
          (∫⁻ t : ℝ in Set.Ioi (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x)) =
            ∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatKernelENNReal d t.toNNReal (y - x) := fun x => by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
      simp_rw [hIoi]
      rw [sphere_equilibrium_potential hd hy, mul_comm]
    · have hG0 : G y = 0 := Set.indicator_of_notMem hy F
      rw [hG0, zero_mul, mul_zero]
  simp_rw [hy_eval]
  rw [lintegral_const_mul _ hG_meas, lintegral_indicator (measurableSet_unitBall d) F]
theorem ballOccupation_first_moment_lintegral (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    {F : Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∫⁻ y in unitBall d, F y ∂ballOccupation W Y n ω) ∂P =
      ENNReal.ofReal ((n : ℝ) / ballCapacity d) *
        ∫⁻ y in unitBall d, F y ∂(volume : Measure (Vec d)) := by
  have hd2 : 2 < d := Nat.lt_of_lt_of_le (by norm_num) hd
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  have hsum : ∀ ω,
      (∫⁻ y in unitBall d, F y ∂ballOccupation W Y n ω) =
        ∑ i ∈ Finset.range n,
          ∫⁻ y in unitBall d, F y
            ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := by
    intro ω
    rw [← lintegral_indicator (measurableSet_unitBall d) F]
    unfold ballOccupation
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact lintegral_indicator (measurableSet_unitBall d) F
  simp_rw [hsum]
  rw [lintegral_finsetSum']
  · simp_rw [singleOccupation_first_moment_lintegral hd hS _ hF]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), div_eq_mul_inv]
  · intro i _
    have hind : Measurable ((unitBall d).indicator F) :=
      hF.indicator (measurableSet_unitBall d)
    have heq : (fun ω =>
        ∫⁻ y in unitBall d, F y
          ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) =
        fun ω => ∫⁻ y, (unitBall d).indicator F y
          ∂Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))) := by
      funext ω
      exact (lintegral_indicator (measurableSet_unitBall d) F).symm
    rw [heq]
    exact (Measure.measurable_lintegral hind).comp_aemeasurable
      (brownianSample_aemeasurable_singleOccupation hS i)
theorem ballOccupation_first_moment_apply (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAsub : A ⊆ unitBall d) :
    ∫⁻ ω, ballOccupation W Y n ω A ∂P =
      ENNReal.ofReal ((n : ℝ) / ballCapacity d) * volume A := by
  have h := ballOccupation_first_moment_lintegral hd hS n (F := A.indicator 1)
    (measurable_const.indicator hA)
  have hLHS : ∀ ω,
      (∫⁻ y in unitBall d, A.indicator (1 : Vec d → ℝ≥0∞) y ∂ballOccupation W Y n ω) =
        ballOccupation W Y n ω A := by
    intro ω
    rw [lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_self_of_subset_left hAsub]
    simp only [Pi.one_apply, setLIntegral_one]
  have hRHS :
      (∫⁻ y in unitBall d, A.indicator (1 : Vec d → ℝ≥0∞) y ∂(volume : Measure (Vec d))) =
        volume A := by
    rw [lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_self_of_subset_left hAsub]
    simp only [Pi.one_apply, setLIntegral_one]
  simp_rw [hLHS] at h
  rwa [hRHS] at h
theorem ballOccupation_first_moment_unitBall (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    ∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P =
      ENNReal.ofReal ((n : ℝ) / ballCapacity d) * volume (unitBall d) :=
  ballOccupation_first_moment_apply hd hS n (measurableSet_unitBall d) subset_rfl
theorem ballOccupation_first_moment_toReal (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAsub : A ⊆ unitBall d) :
    ∫ ω, (ballOccupation W Y n ω A).toReal ∂P =
      ((n : ℝ) / ballCapacity d) * (volume A).toReal := by
  have hd2 : 2 < d := Nat.lt_of_lt_of_le (by norm_num) hd
  have hcap_pos : 0 < ballCapacity d := ballCapacity_pos hd2
  have hvol_ne : (volume : Measure (Vec d)) A ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_unitBall_ne_top d) (measure_mono hAsub)
  have hmeas : AEMeasurable (fun ω => ballOccupation W Y n ω A) P :=
    (Measure.measurable_coe hA).comp_aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS n)
  have hfin : ∀ᵐ ω ∂P, ballOccupation W Y n ω A < ⊤ := by
    filter_upwards [ae_ballOccupation_apply_ne_top hd hS n hA hvol_ne] with ω hω
    exact lt_top_iff_ne_top.mpr hω
  rw [integral_toReal hmeas hfin, ballOccupation_first_moment_apply hd hS n hA hAsub,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg n) hcap_pos.le)]
theorem ballOccupation_first_moment_unitBall_toReal (hd : 3 ≤ d)
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    ∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P =
      ((n : ℝ) / ballCapacity d) * (volume (unitBall d)).toReal :=
  ballOccupation_first_moment_toReal hd hS n (measurableSet_unitBall d) subset_rfl
end BallFirstMoment
end
end SharpTorus

open SharpTorus MeasureTheory OMA.S_arxiv_2307_10325

theorem OMA.solution : OMA.R_arxiv_2307_10325_R1_H1_R1.H3 := by
  intro d hd
  have hn : (unitBall d).Nonempty := ⟨0, by simp [unitBall, euclideanNorm]⟩
  have hv := ((isOpen_unitBall d).measure_pos volume hn).ne'
  have hvpos := ENNReal.toReal_pos hv (volume_unitBall_ne_top d)
  have hc := ballCapacity_pos (show 2 < d by omega)
  refine ⟨(volume (unitBall d)).toReal / ballCapacity d, div_pos hvpos hc, ?_⟩
  intro Ω _ P _ W Y hs n
  rw [ballOccupation_first_moment_unitBall_toReal hd hs n]
  ring
