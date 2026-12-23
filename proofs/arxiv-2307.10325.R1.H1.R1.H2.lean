import OMAReductions.R_arxiv_2307_10325_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Order.UpperLower
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
namespace SharpTorus

-- MODULE Transport
open OMA.S_arxiv_2307_10325
open MeasureTheory
open Filter
open scoped ENNReal NNReal
noncomputable section
lemma euclideanNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclideanNorm x := by
  unfold euclideanNorm
  exact Real.sqrt_nonneg _
lemma transportCost_nonneg {d : ℕ} (p : ℝ) {dist : Vec d → Vec d → ℝ}
    (hdist : ∀ x y, 0 ≤ dist x y) (μ ν : Measure (Vec d)) :
    0 ≤ transportCost p dist μ ν := by
  unfold transportCost
  apply Real.sInf_nonneg
  rintro r ⟨π, _hfst, _hsnd, rfl⟩
  exact integral_nonneg fun z => Real.rpow_nonneg (hdist z.1 z.2) p
lemma transportCost_le_of_coupling {d : ℕ} (p : ℝ) {dist : Vec d → Vec d → ℝ}
    {μ ν : Measure (Vec d)} {π : Measure (Vec d × Vec d)}
    (hdist : ∀ x y, 0 ≤ dist x y)
    (hfst : Measure.map Prod.fst π = μ)
    (hsnd : Measure.map Prod.snd π = ν) :
    transportCost p dist μ ν ≤ ∫ z, dist z.1 z.2 ^ p ∂π := by
  unfold transportCost
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    rintro r ⟨ρ, _hρfst, _hρsnd, rfl⟩
    exact integral_nonneg fun z => Real.rpow_nonneg (hdist z.1 z.2) p
  · exact ⟨π, hfst, hsnd, rfl⟩
lemma finite_prod_coupling_marginals {d : ℕ} (μ ν : Measure (Vec d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    ∃ π : Measure (Vec d × Vec d),
      Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν := by
  by_cases h0 : ν Set.univ = 0
  · have hμ0 : μ Set.univ = 0 := hmass.trans h0
    have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    have hν : ν = 0 := Measure.measure_univ_eq_zero.mp h0
    refine ⟨0, ?_, ?_⟩
    · rw [hμ]
      simp
    · rw [hν]
      simp
  · refine ⟨(ν Set.univ)⁻¹ • (μ.prod ν), ?_, ?_⟩
    · calc
        Measure.map Prod.fst ((ν Set.univ)⁻¹ • (μ.prod ν))
            = (ν Set.univ)⁻¹ • Measure.map Prod.fst (μ.prod ν) := by
                rw [Measure.map_smul]
        _ = (ν Set.univ)⁻¹ • ((ν Set.univ) • μ) := by
                rw [Measure.map_fst_prod]
        _ = ((ν Set.univ)⁻¹ * ν Set.univ) • μ := by
                rw [← smul_smul]
        _ = (1 : ℝ≥0∞) • μ := by
                rw [ENNReal.inv_mul_cancel h0 (measure_ne_top ν Set.univ)]
        _ = μ := by rw [one_smul]
    · calc
        Measure.map Prod.snd ((ν Set.univ)⁻¹ • (μ.prod ν))
            = (ν Set.univ)⁻¹ • Measure.map Prod.snd (μ.prod ν) := by
                rw [Measure.map_smul]
        _ = (ν Set.univ)⁻¹ • ((μ Set.univ) • ν) := by
                rw [Measure.map_snd_prod]
        _ = (ν Set.univ)⁻¹ • ((ν Set.univ) • ν) := by
                rw [hmass]
        _ = ((ν Set.univ)⁻¹ * ν Set.univ) • ν := by
                rw [← smul_smul]
        _ = (1 : ℝ≥0∞) • ν := by
                rw [ENNReal.inv_mul_cancel h0 (measure_ne_top ν Set.univ)]
        _ = ν := by rw [one_smul]
lemma uniformCost_nonneg {d : ℕ} (p : ℝ) {dist : Vec d → Vec d → ℝ}
    (hdist : ∀ x y, 0 ≤ dist x y) (S : Set (Vec d)) (μ : Measure (Vec d)) :
    0 ≤ uniformCost p dist S μ := by
  unfold uniformCost
  exact transportCost_nonneg p hdist _ _
end

-- MODULE Residual
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
variable {d : ℕ} {S : Set (Vec d)} {μ ν : Measure (Vec d)}
  {π : Measure (Vec d × Vec d)} {dist : Vec d → Vec d → ℝ} {D p : ℝ}
theorem subplan_distance_bound (hs : MeasurableSet S)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (h₁ : π.fst ≤ μ) (h₂ : π.snd ≤ ν)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    ∀ᵐ z ∂π, dist z.1 z.2 ≤ D := by
  have hx : ∀ᵐ z ∂π, z.1 ∈ S :=
    (ae_map_iff measurable_fst.aemeasurable hs).mp (ae_mono h₁ hμ)
  have hy : ∀ᵐ z ∂π, z.2 ∈ S :=
    (ae_map_iff measurable_snd.aemeasurable hs).mp (ae_mono h₂ hν)
  filter_upwards [hx, hy] with z h1 h2 using hb z.1 h1 z.2 h2
theorem subplan_cost_integrable [IsFiniteMeasure π]
    (hd : ∀ x y, 0 ≤ dist x y) (hp : 0 ≤ p)
    (hm : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    (hb : ∀ᵐ z ∂π, dist z.1 z.2 ≤ D) :
    Integrable (fun z ↦ dist z.1 z.2 ^ p) π := by
  refine (integrable_const (D ^ p)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hb] with z hz
  change ‖dist z.1 z.2 ^ p‖ ≤ D ^ p
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hd _ _) _)]
  exact Real.rpow_le_rpow (hd _ _) hz hp
theorem residual_coupling [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (heq : μ Set.univ = ν Set.univ) (h₁ : π.fst ≤ μ) (h₂ : π.snd ≤ ν) :
    ∃ ξ : Measure (Vec d × Vec d), IsFiniteMeasure ξ ∧
      ξ.fst ≤ μ ∧ ξ.snd ≤ ν ∧ (π + ξ).fst = μ ∧ (π + ξ).snd = ν ∧
      ξ Set.univ = μ Set.univ - π Set.univ := by
  have hr : (μ - π.fst) Set.univ = μ Set.univ - π Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ h₁, Measure.fst_apply MeasurableSet.univ]
    simp
  have hr' : (ν - π.snd) Set.univ = ν Set.univ - π Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ h₂, Measure.snd_apply MeasurableSet.univ]
    simp
  let : IsFiniteMeasure (μ - π.fst) := isFiniteMeasure_of_le μ Measure.sub_le
  let : IsFiniteMeasure (ν - π.snd) := isFiniteMeasure_of_le ν Measure.sub_le
  obtain ⟨ξ, hx, hy⟩ :=
    finite_prod_coupling_marginals (μ - π.fst) (ν - π.snd) (by rw [hr, hr', heq])
  change ξ.fst = _ at hx
  change ξ.snd = _ at hy
  have hmass : ξ Set.univ = (μ - π.fst) Set.univ := by
    rw [← hx, Measure.fst_apply MeasurableSet.univ]
    simp
  refine ⟨ξ, ⟨hmass.trans_lt (measure_lt_top _ _)⟩, hx.trans_le Measure.sub_le,
    hy.trans_le Measure.sub_le, ?_, ?_, hmass.trans hr⟩
  · rw [Measure.fst_add, hx, add_comm, Measure.sub_add_cancel_of_le h₁]
  · rw [Measure.snd_add, hy, add_comm, Measure.sub_add_cancel_of_le h₂]
theorem transportCost_le_subplan [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (heq : μ Set.univ = ν Set.univ) (h₁ : π.fst ≤ μ) (h₂ : π.snd ≤ ν)
    (hd : ∀ x y, 0 ≤ dist x y) (hp : 0 ≤ p)
    (hm : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    (hs : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    transportCost p dist μ ν ≤ (∫ z, dist z.1 z.2 ^ p ∂π) +
      D ^ p * (μ Set.univ - π Set.univ).toReal := by
  obtain ⟨ξ, hfin, hx, hy, ha, hb', hmass⟩ := residual_coupling heq h₁ h₂
  have hi := subplan_cost_integrable hd hp hm (subplan_distance_bound hs hμ hν h₁ h₂ hb)
  have hξ := subplan_distance_bound hs hμ hν hx hy hb
  have hi' := subplan_cost_integrable hd hp hm hξ
  refine (transportCost_le_of_coupling p hd ha hb').trans ?_
  rw [integral_add_measure hi hi']
  apply add_le_add_right
  calc
    _ ≤ ∫ _ : Vec d × Vec d, D ^ p ∂ξ :=
      integral_mono_ae hi' (integrable_const _) (hξ.mono fun z hz ↦
        Real.rpow_le_rpow (hd _ _) hz hp)
    _ = _ := by rw [integral_const, measureReal_def, hmass, smul_eq_mul, mul_comm]

-- MODULE Cube
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
variable {d : ℕ}
theorem norm_identification (x : Vec d) :
    euclideanNorm x = ‖WithLp.toLp 2 x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x)), EuclideanSpace.real_norm_sq_eq]
  rfl
theorem coordinate_bound (x : Vec d) (i : Fin d) : |x i| ≤ euclideanNorm x := by
  rw [norm_identification, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i
theorem continuous_euclideanNorm : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm
  fun_prop
def box (x : Vec d) (R : ℝ) : Set (Vec d) :=
  Set.pi Set.univ (fun i ↦ Set.Ico (x i) (x i + R))
theorem mem_box {x y : Vec d} {R : ℝ} :
    y ∈ box x R ↔ ∀ i, x i ≤ y i ∧ y i < x i + R := by
  simp [box, Set.mem_pi]
theorem box_measurable (x : Vec d) (R : ℝ) : MeasurableSet (box x R) :=
  MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Ico
theorem box_volume (x : Vec d) (R : ℝ) :
    volume (box x R) = (ENNReal.ofReal R) ^ d := by
  unfold box
  rw [Real.volume_pi_Ico]
  simp

-- MODULE Brownian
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
def dyadicMotionVersion (hS : BrownianSample P W Y μ) : Motion d Ω :=
  fun i j t ω =>
    dyadicRecon t (((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) ω).2 i j)
def dyadicInitialVersion (hS : BrownianSample P W Y μ) : ℕ → Ω → Vec d :=
  fun i ω => ((brownianSample_aemeasurable_sampleCode hS).mk (sampleCode W Y) ω).1 i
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
lemma brownianSample_iIndepFun_coord (hS : BrownianSample P W Y μ) (i : ℕ) :
    iIndepFun (fun j : Fin d => fun ω t => W i j t ω) P :=
  hS.2.2.1.precomp (g := fun j : Fin d => (i, j)) (fun _ _ h => (Prod.mk.inj h).2)
lemma brownianSample_iIndepFun_coord_eval (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ≥0) :
    iIndepFun (fun j : Fin d => fun ω => W i j t ω) P :=
  (brownianSample_iIndepFun_coord hS i).comp (fun _ f => f t) (fun _ => measurable_pi_apply t)
lemma brownianSample_indepFun_Y_W_eval (hS : BrownianSample P W Y μ) (i : ℕ) (t : ℝ≥0) :
    IndepFun (Y i) (fun ω j => W i j t ω) P := by
  have hψ : Measurable (fun (w : ℕ → Fin d → ℝ≥0 → ℝ) (j : Fin d) => w i j t) :=
    measurable_pi_lambda _ fun j =>
      (measurable_pi_apply t).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  exact hS.2.2.2.2.2.comp (measurable_pi_apply i) hψ
end SampleProperties
end

-- MODULE Increments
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
lemma heatKernelENNReal_eq_ofReal (d : ℕ) (v : ℝ≥0) (x : Vec d) :
    heatKernelENNReal d v x = ENNReal.ofReal (heatKernelReal d v x) := by
  unfold heatKernelENNReal heatKernelReal
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => gaussianPDFReal_nonneg 0 v (x j)]
  rfl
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
end VectorIncrements
section OrderedFormulas
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
end OrderedFormulas
section TorusMoments
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
end TorusMoments
section Scaling
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
end Scaling
end

-- MODULE HeatKernel
open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2307_10325
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
lemma heat_euclideanNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _
lemma euclideanNorm_sq {d : ℕ} (x : Vec d) :
    (euclideanNorm x) ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
  unfold euclideanNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (x j))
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
end FreeOccupationBounds
end

-- MODULE LocalMass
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
end BallLocalMass
section TorusLocalMass
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
end TorusLocalMass
end

-- MODULE Charge
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section
variable {d : ℕ} {R p : ℝ} {S : Set (Vec d)}
def euclid (x y : Vec d) : ℝ := euclideanNorm (x - y)
end

-- MODULE Tests
open MeasureTheory TopologicalSpace Metric Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [m : MeasurableSpace X]
  [BorelSpace X]
def closedTest (s : Finset (countableBasis X)) : Set X :=
  (⋃ U ∈ s, (U : Set X))ᶜ
omit m [BorelSpace X] in
theorem closedTest_closed (s : Finset (countableBasis X)) : IsClosed (closedTest s) :=
  (isOpen_biUnion (fun U _ ↦ isOpen_of_mem_countableBasis U.property)).isClosed_compl
omit m [BorelSpace X] in
theorem closedTest_pi : IsPiSystem (Set.range (closedTest (X := X))) := by
  classical
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  exact ⟨s ∪ t, by unfold closedTest; rw [Finset.set_biUnion_union, Set.compl_union]⟩
theorem closedTest_gen :
    m = MeasurableSpace.generateFrom (Set.range (closedTest (X := X))) := by
  apply le_antisymm
  · rw [‹BorelSpace X›.measurable_eq, (isBasis_countableBasis X).borel_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    intro s hs
    have H := MeasurableSpace.measurableSet_generateFrom
      (Set.mem_range_self (f := closedTest (X := X)) {⟨s, hs⟩})
    simpa [closedTest] using H.compl
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, rfl⟩
    exact (closedTest_closed s).measurableSet
def testFun (s : Finset (countableBasis X)) (n : ℕ) : X →ᵇ ℝ≥0 :=
  thickenedIndicator (δ := 1 / ((n : ℝ) + 1)) (by positivity) (closedTest s)
def testCode (μ : Measure X) : Finset (countableBasis X) → ℕ → ℝ≥0∞ :=
  fun s n ↦ ∫⁻ x, testFun s n x ∂μ
theorem measurable_testCode : Measurable (testCode (X := X)) := by
  refine measurable_pi_lambda _ fun s ↦ measurable_pi_lambda _ fun n ↦ ?_
  exact Measure.measurable_lintegral (testFun s n).continuous.measurable.coe_nnreal_ennreal
theorem continuous_testCode : Continuous (fun μ : FiniteMeasure X ↦ testCode (μ : Measure X)) :=
  continuous_pi fun s ↦ continuous_pi fun n ↦
    FiniteMeasure.continuous_lintegral_boundedContinuousFunction (testFun s n)
theorem testCode_injective {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : testCode μ = testCode ν) : μ = ν := by
  have he (s : Finset (countableBasis X)) : μ (closedTest s) = ν (closedTest s) := by
    have ht (ξ : Measure X) [IsFiniteMeasure ξ] :
        Tendsto (testCode ξ s) atTop (𝓝 (ξ (closedTest s))) :=
      tendsto_lintegral_thickenedIndicator_of_isClosed ξ (closedTest_closed s)
        (fun _ ↦ Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique (ht μ) (by rw [h]; exact ht ν)
  apply ext_of_generate_finite _ closedTest_gen closedTest_pi
  · rintro _ ⟨s, rfl⟩
    exact he s
  · simpa [closedTest] using he ∅
end

-- MODULE Projection
open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {K : Set X} {c : X × X → ℝ}
def endpointCodes (π : FiniteMeasure (X × X)) :=
  (testCode (π : Measure (X × X)).fst, testCode (π : Measure (X × X)).snd)
theorem continuous_endpointCodes : Continuous (endpointCodes (X := X)) :=
  (continuous_testCode.comp (FiniteMeasure.continuous_map continuous_fst)).prodMk
    (continuous_testCode.comp (FiniteMeasure.continuous_map continuous_snd))
omit [SecondCountableTopology X] [BorelSpace X] in
theorem bounded_cost_representative (hK : IsCompact K) (hc : Continuous c)
    (hn : ∀ x, 0 ≤ c x) : ∃ f : X × X →ᵇ ℝ,
      ∀ π : FiniteMeasure (X × X), π (K ×ˢ K)ᶜ = 0 →
        (∫ x, c x ∂(π : Measure (X × X))) = ∫ x, f x ∂(π : Measure (X × X)) := by
  obtain ⟨B,hB⟩ := (hK.prod hK).bddAbove_image hc.continuousOn
  let f : X × X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min (c x) (max B 0), hc.min continuous_const⟩ (max B 0) (by
      intro x y
      change dist (min (c x) (max B 0)) (min (c y) (max B 0)) ≤ max B 0
      rw [Real.dist_eq]
      have h₁ := le_min (hn x) (le_max_right B 0)
      have h₂ := le_min (hn y) (le_max_right B 0)
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ h₂).trans (min_le_right _ _),
        (sub_le_self _ h₁).trans (min_le_right _ _)⟩)
  have he (π : FiniteMeasure (X × X)) (hs : π (K ×ˢ K)ᶜ = 0) :
      (∫ x, c x ∂(π : Measure (X × X))) = ∫ x, f x ∂(π : Measure (X × X)) := by
    have hh : ∀ᵐ x ∂(π : Measure (X × X)), x ∈ K ×ˢ K :=
      ae_iff.mpr ((π.null_iff_toMeasure_null _).mp hs)
    apply integral_congr_ae
    filter_upwards [hh] with x hx using
      (min_eq_left ((hB (Set.mem_image_of_mem c hx)).trans (le_max_left B 0))).symm
  exact ⟨f, he⟩
theorem compact_transport_sublevel (hK : IsCompact K) (hc : Continuous c)
    (hn : ∀ x, 0 ≤ c x) (q : ℝ) (N : ℝ≥0) :
    IsCompact {π : FiniteMeasure (X × X) |
      (π.mass ≤ N ∧ π (K ×ˢ K)ᶜ = 0) ∧ (∫ x, c x ∂(π : Measure (X × X))) ≤ q} := by
  obtain ⟨f, he⟩ := bounded_cost_representative hK hc hn
  have H := (isCompact_setOfPred_finiteMeasure_le_of_isCompact N (hK.prod hK)).inter_right
    (isClosed_le (FiniteMeasure.continuous_integral_boundedContinuousFunction f)
      (continuous_const (y := q)))
  convert H using 1
  ext π
  exact and_congr_right fun h ↦ by rw [he π h.2]; rfl
variable {A : Type*} [MeasurableSpace A] {μ ν : A → Measure X}
theorem measurable_capped_feasibility (hK : IsCompact K) (hc : Continuous c)
    (hn : ∀ x, 0 ≤ c x) (hm : Measurable μ) (hn' : Measurable ν)
    (hf : ∀ a, IsFiniteMeasure (μ a)) (hg : ∀ a, IsFiniteMeasure (ν a))
    (q : ℝ) (N : ℝ≥0) :
    MeasurableSet {a | ∃ π : FiniteMeasure (X × X),
      (π.mass ≤ N ∧ π (K ×ˢ K)ᶜ = 0) ∧ (∫ x, c x ∂(π : Measure (X × X))) ≤ q ∧
      (π : Measure (X × X)).fst = μ a ∧ (π : Measure (X × X)).snd = ν a} := by
  have h := ((compact_transport_sublevel hK hc hn q N).image continuous_endpointCodes).isClosed
  have hh := ((measurable_testCode.comp hm).prodMk (measurable_testCode.comp hn')) h.measurableSet
  convert hh using 1
  ext a
  constructor
  · rintro ⟨π, hπ, hcost, hs, hd⟩
    exact ⟨π, ⟨hπ, hcost⟩, Prod.ext (congrArg testCode hs) (congrArg testCode hd)⟩
  · rintro ⟨π, ⟨hπ, hcost⟩, he⟩
    exact ⟨π, hπ, hcost, testCode_injective (congrArg Prod.fst he),
      testCode_injective (congrArg Prod.snd he)⟩
theorem measurable_feasibility (hK : IsCompact K) (hc : Continuous c)
    (hn : ∀ x, 0 ≤ c x) (hm : Measurable μ) (hn' : Measurable ν)
    (hf : ∀ a, IsFiniteMeasure (μ a)) (hg : ∀ a, IsFiniteMeasure (ν a)) (r : ℝ) :
    MeasurableSet {a | ∃ π : Measure (X × X), IsFiniteMeasure π ∧ π (K ×ˢ K)ᶜ = 0 ∧
      (∫ x, c x ∂π) < r ∧ π.fst = μ a ∧ π.snd = ν a} := by
  have H := MeasurableSet.iUnion fun n : ℕ ↦ MeasurableSet.iUnion fun q : {q : ℚ // (q : ℝ) < r} ↦
    measurable_capped_feasibility hK hc hn hm hn' hf hg (q.1 : ℝ) (n : ℝ≥0)
  convert H using 1
  ext a
  simp only [Set.mem_ofPred, Set.mem_iUnion]
  constructor
  · rintro ⟨π, hπ, hk, hr, hs, hd⟩
    let P : FiniteMeasure (X × X) := ⟨π, hπ⟩
    obtain ⟨n, hn⟩ := exists_nat_gt P.mass
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
    exact ⟨n, ⟨q, hqr⟩, P, ⟨hn.le, (P.null_iff_toMeasure_null _).mpr hk⟩, hq.le, hs, hd⟩
  · rintro ⟨n, q, π, ⟨_, hk⟩, hq, hs, hd⟩
    exact ⟨π, inferInstance, (π.null_iff_toMeasure_null _).mp hk, hq.trans_lt q.2, hs, hd⟩
end

-- MODULE Cost
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section
variable {d : ℕ} {S K : Set (Vec d)} {p : ℝ} {dist : Vec d → Vec d → ℝ}
  {A : Type*} [MeasurableSpace A] {μ ν : A → Measure (Vec d)}
theorem measurable_transportCost (hK : IsCompact K) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y)
    (hm : Measurable μ) (hn' : Measurable ν)
    (hf : ∀ a, IsFiniteMeasure (μ a)) (hg : ∀ a, IsFiniteMeasure (ν a))
    (hμ : ∀ a, ∀ᵐ x ∂μ a, x ∈ K) (hν : ∀ a, ∀ᵐ x ∂ν a, x ∈ K)
    (he : ∀ a, μ a Set.univ = ν a Set.univ) :
    Measurable (fun a ↦ transportCost p dist (μ a) (ν a)) := by
  let c (z : Vec d × Vec d) := dist z.1 z.2 ^ p
  have hc' : Continuous c := hc.rpow_const (fun _ ↦ Or.inr hp.le)
  refine measurable_of_Iio fun r ↦ ?_
  have h := measurable_feasibility hK hc' (fun z ↦ Real.rpow_nonneg (hn z.1 z.2) p)
    hm hn' hf hg r
  convert h using 1
  ext a
  change transportCost p dist (μ a) (ν a) < r ↔ _
  constructor
  · intro hlt
    obtain ⟨ξ, h₁, h₂⟩ := finite_prod_coupling_marginals (μ a) (ν a) (he a)
    unfold transportCost at hlt
    obtain ⟨_, ⟨π, hπ, hπ', rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (by exact ⟨_, ξ, h₁, h₂, rfl⟩) hlt
    have hu : π Set.univ = μ a Set.univ := by
      rw [← hπ, Measure.map_apply measurable_fst MeasurableSet.univ]
      rfl
    have hx : ∀ᵐ x ∂π, x.1 ∈ K := (ae_map_iff measurable_fst.aemeasurable hK.measurableSet).mp
      (hπ.symm ▸ hμ a)
    have hy : ∀ᵐ x ∂π, x.2 ∈ K := (ae_map_iff measurable_snd.aemeasurable hK.measurableSet).mp
      (hπ'.symm ▸ hν a)
    exact ⟨π, ⟨hu.trans_lt (measure_lt_top _ _)⟩, ae_iff.mp (hx.and hy), hr, hπ, hπ'⟩
  · rintro ⟨π, _, _, hr, h₁, h₂⟩
    exact (transportCost_le_of_coupling p hn h₁ h₂).trans_lt hr
open Classical in
def finiteRestriction (S : Set (Vec d)) (m : Measure (Vec d)) : Measure (Vec d) :=
  if m S = ∞ then 0 else m.restrict S
theorem finiteRestriction_measurable (hs : MeasurableSet S) :
    Measurable (finiteRestriction S) := by
  unfold finiteRestriction
  refine Measurable.ite (measurableSet_eq_fun (Measure.measurable_coe hs) measurable_const)
    measurable_const (Measure.measurable_of_measurable_coe _ fun s h ↦ ?_)
  simp_rw [Measure.restrict_apply h]
  exact Measure.measurable_coe (h.inter hs)
theorem finiteRestriction_finite (S : Set (Vec d)) (m : Measure (Vec d)) :
    IsFiniteMeasure (finiteRestriction S m) := by
  unfold finiteRestriction
  split
  · infer_instance
  · rename_i h
    exact ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
theorem measurable_uniform_version (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hpos : volume S ≠ 0) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y) :
    ∃ F : Measure (Vec d) → ℝ, Measurable F ∧
      ∀ m : Measure (Vec d), m S ≠ ∞ → F m = uniformCost p dist S m := by
  let α := finiteRestriction S
  let β (m : Measure (Vec d)) := (α m Set.univ / volume S) • volume.restrict S
  have ha : Measurable α := finiteRestriction_measurable hs
  have hb : Measurable β :=
    (((Measure.measurable_coe MeasurableSet.univ).comp ha).div_const _).smul_measure _
  have hf : ∀ m, IsFiniteMeasure (α m) := finiteRestriction_finite S
  have hv : volume S ≠ ∞ := measure_ne_top_of_subset hsub hK.measure_lt_top.ne
  have he (m) : α m Set.univ = β m Set.univ := by
    simp only [β, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.div_mul_cancel hpos hv]
  have hg (m) : IsFiniteMeasure (β m) := ⟨(he m).symm.trans_lt (measure_lt_top _ _)⟩
  have hx (m) : ∀ᵐ x ∂α m, x ∈ K := by
    unfold α finiteRestriction
    split
    · simp
    · exact (ae_restrict_mem hs).mono fun _ h ↦ hsub h
  have hy (m) : ∀ᵐ x ∂β m, x ∈ K := by
    apply Measure.ae_smul_measure
    exact (ae_restrict_mem hs).mono fun _ h ↦ hsub h
  refine ⟨_, measurable_transportCost hK hp hc hn ha hb hf hg hx hy he, ?_⟩
  intro m hm
  simp only [β, α, finiteRestriction, if_neg hm, Measure.restrict_apply_univ, uniformCost]
end

-- MODULE Minimum
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology
noncomputable section
variable {d : ℕ} {K : Set (Vec d)} {p : ℝ} {dist : Vec d → Vec d → ℝ}
  {μ ν : Measure (Vec d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {N : ℝ≥0}
def planCap (K : Set (Vec d)) (N : ℝ≥0) : Set (FiniteMeasure (Vec d × Vec d)) :=
  {π | π.mass ≤ N ∧ π (K ×ˢ K)ᶜ = 0}
omit [IsFiniteMeasure ν] in
theorem finite_plan_of_marginals (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K) (hN : μ.real Set.univ ≤ N)
    {π : Measure (Vec d × Vec d)} (hs : π.fst = μ) (hd : π.snd = ν) :
    ∃ ξ ∈ planCap K N, (ξ : Measure (Vec d × Vec d)) = π := by
  have hu : π Set.univ = μ Set.univ := by rw [← hs, Measure.fst_apply .univ]; rfl
  have hx : ∀ᵐ x ∂π, x.1 ∈ K := (ae_map_iff measurable_fst.aemeasurable hK.measurableSet).mp
    (ae_mono hs.le hμ)
  have hy : ∀ᵐ x ∂π, x.2 ∈ K := (ae_map_iff measurable_snd.aemeasurable hK.measurableSet).mp
    (ae_mono hd.le hν)
  let ξ : FiniteMeasure (Vec d × Vec d) := ⟨π, ⟨hu.trans_lt (measure_lt_top _ _)⟩⟩
  refine ⟨ξ, ⟨?_, (ξ.null_iff_toMeasure_null _).mpr (ae_iff.mp (hx.and hy))⟩, rfl⟩
  change (π Set.univ).toNNReal ≤ N
  rw [hu]
  exact NNReal.coe_le_coe.mp hN
def objective (dist : Vec d → Vec d → ℝ) (p : ℝ) (π : FiniteMeasure (Vec d × Vec d)) :=
  ∫ z, dist z.1 z.2 ^ p ∂(π : Measure (Vec d × Vec d))
theorem objective_continuous (hK : IsCompact K) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y) :
    ContinuousOn (objective dist p) (planCap K N) := by
  obtain ⟨f, he⟩ := bounded_cost_representative hK
    (c := fun z ↦ dist z.1 z.2 ^ p) (hc.rpow_const (fun _ ↦ Or.inr hp.le))
    (fun z ↦ Real.rpow_nonneg (hn z.1 z.2) _)
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction f).continuousOn.congr
    (fun π h ↦ he π h.2)
theorem minimum_transportCost (hK : IsCompact K) (hp : 0 < p)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2)) (hn : ∀ x y, 0 ≤ dist x y)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K)
    (he : μ Set.univ = ν Set.univ) (hN : μ.real Set.univ ≤ N) :
    ∃ π ∈ planCap K N, (π : Measure (Vec d × Vec d)).fst = μ ∧
      (π : Measure (Vec d × Vec d)).snd = ν ∧ objective dist p π = transportCost p dist μ ν := by
  have hcompact : IsCompact (planCap K N) :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact N (hK.prod hK)
  let C := planCap K N ∩ endpointCodes ⁻¹' {(testCode μ, testCode ν)}
  have hC : IsCompact C := hcompact.inter_right (isClosed_singleton.preimage continuous_endpointCodes)
  have hmem {π : Measure (Vec d × Vec d)} (h₁ : π.fst = μ) (h₂ : π.snd = ν) :
      ∃ ξ ∈ C, (ξ : Measure (Vec d × Vec d)) = π := by
    obtain ⟨ξ, hm, rfl⟩ := finite_plan_of_marginals hK hμ hν hN h₁ h₂
    exact ⟨ξ, ⟨hm, Prod.ext (congrArg testCode h₁) (congrArg testCode h₂)⟩, rfl⟩
  obtain ⟨ρ, hs, hd⟩ := finite_prod_coupling_marginals μ ν he
  obtain ⟨ξ, hm, _⟩ := hmem hs hd
  obtain ⟨π, hπ, hmin⟩ := hC.exists_isMinOn ⟨ξ, hm⟩
    ((objective_continuous hK hp hc hn).mono Set.inter_subset_left)
  have heq : endpointCodes π = (testCode μ, testCode ν) := hπ.2
  have hfst : (π : Measure (Vec d × Vec d)).fst = μ :=
    testCode_injective (congrArg Prod.fst heq)
  have hsnd : (π : Measure (Vec d × Vec d)).snd = ν :=
    testCode_injective (congrArg Prod.snd heq)
  refine ⟨π, hπ.1, hfst, hsnd, le_antisymm ?_
    (transportCost_le_of_coupling p hn hfst hsnd)⟩
  unfold transportCost
  refine le_csInf ⟨_, ρ, hs, hd, rfl⟩ ?_
  rintro _ ⟨σ, h₁, h₂, rfl⟩
  obtain ⟨ψ, hψ, rfl⟩ := hmem h₁ h₂
  exact hmin hψ
end

-- MODULE Volume
open MeasureTheory OMA.S_arxiv_2307_10325 Filter
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
def lengthAt (d : ℕ) (x : ℝ) := x ^ (1 / ((d : ℝ) - 2))
end

-- MODULE Ticks
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section
def tick (δ t : ℝ) : ℝ := (⌊t / δ⌋₊ : ℝ) * δ
theorem tick_measurable (δ : ℝ) : Measurable (tick δ) := by
  unfold tick
  fun_prop
theorem tick_properties {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 ≤ tick δ t ∧ tick δ t ≤ t ∧ t - tick δ t ≤ δ := by
  unfold tick
  have ha := Nat.floor_le (div_nonneg ht hδ.le)
  have hb := Nat.lt_floor_add_one (t / δ)
  exact ⟨by positivity, (le_div_iff₀ hδ).mp ha, by linarith [(div_lt_iff₀ hδ).mp hb]⟩
theorem gaussian_square (v : ℝ≥0) :
    (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 v) = ENNReal.ofReal (v : ℝ) := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simp only [sub_zero] at hv
  have hi : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall sq_nonneg), hv]
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
theorem increment_square (hS : BrownianSample P W Y μ) (i : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ ω, ENNReal.ofReal (euclideanNorm (path W Y i ω t - path W Y i ω s) ^ 2) ∂P) =
      ENNReal.ofReal ((d : ℝ) * (t - s)) := by
  let X (j : Fin d) (ω : Ω) := W i j t.toNNReal ω - W i j s.toNNReal ω
  have he (ω : Ω) : euclideanNorm (path W Y i ω t - path W Y i ω s) ^ 2 =
      ∑ j : Fin d, X j ω ^ 2 := by
    unfold euclideanNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [X, path, Pi.sub_apply, add_sub_add_left_eq_sub]
  have hX (j : Fin d) : AEMeasurable (X j) P :=
    (brownianSample_aemeasurable_W_eval hS i j _).sub
      (brownianSample_aemeasurable_W_eval hS i j _)
  have hev (j : Fin d) : (∫⁻ ω, ENNReal.ofReal (X j ω ^ 2) ∂P) = ENNReal.ofReal (t-s) := by
    have hl := (hS.1 i j).toIsPreBrownianReal.hasLaw_sub t.toNNReal s.toNNReal
    have hmap : P.map (X j) = _ := hl.map_eq
    have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) := by fun_prop
    rw [← lintegral_map' hm.aemeasurable (hX j), hmap, gaussian_square, coe_nndist]
    change ENNReal.ofReal (dist (t.toNNReal : ℝ) (s.toNNReal : ℝ)) = _
    rw [Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
  simp_rw [he, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  rw [lintegral_finsetSum' _ (fun j _ ↦ ((hX j).pow_const 2).ennreal_ofReal)]
  simp only [hev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
end

-- MODULE Caught
open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
  {A : Set (Vec d)} {r α H : ℝ}
def inRange (A : Set (Vec d)) (r : ℝ) :=
  {z : Vec d × Vec d | z.1 ∈ A ∧ euclideanNorm (z.1-z.2) < r}
def caught (A : Set (Vec d)) (r α H : ℝ) (X : ℝ → Vec d) :=
  ∫⁻ t in Set.Icc (0 : ℝ) H, (inRange A r).indicator (1 : Vec d × Vec d → ℝ≥0∞)
    (X t, X (tick (α * r ^ 2) t))
theorem measurableSet_inRange (hA : MeasurableSet A) (r : ℝ) :
    MeasurableSet (inRange A r) :=
  (measurable_fst hA).inter (measurableSet_lt
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)).measurable measurable_const)
theorem caught_at_time (hS : BrownianSample P W Y μ) (i : ℕ)
    (hr : 0 < r) (ha : 0 < α) (A : Set (Vec d)) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ ω, A.indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P) ≤
    (∫⁻ ω, (inRange A r).indicator (1 : Vec d × Vec d → ℝ≥0∞)
      (path W Y i ω t, path W Y i ω (tick (α*r^2) t)) ∂P) + ENNReal.ofReal (d * α) := by
  let s := tick (α*r^2) t
  obtain ⟨hs,hst,hδ⟩ := tick_properties (show 0 < α*r^2 by positivity) ht
  let Z (ω) := euclideanNorm (path W Y i ω t - path W Y i ω s)
  have hm (u : ℝ) : AEMeasurable (fun ω ↦ path W Y i ω u) P :=
    aemeasurable_pi_lambda _ fun j ↦ (((measurable_pi_apply j).comp_aemeasurable
      (hS.2.2.2.1 i).1).add (brownianSample_aemeasurable_W_eval hS i j _))
  have hz : AEMeasurable Z P := continuous_euclideanNorm.measurable.comp_aemeasurable
    ((hm t).sub (hm s))
  let C := ENNReal.ofReal ((r ^ 2)⁻¹)
  have hC : (∫⁻ ω, C * ENNReal.ofReal (Z ω ^ 2) ∂P) ≤ ENNReal.ofReal (d * α) := by
    unfold C Z s
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, increment_square hS i hs hst,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [inv_mul_le_iff₀ (by positivity : 0 < r^2)]
      nlinarith [mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) d)])
  refine le_trans ?_ (add_le_add le_rfl hC)
  have hzg : AEMeasurable (fun ω ↦ C * ENNReal.ofReal (Z ω ^ 2)) P :=
    aemeasurable_const.mul (hz.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_right' _ hzg]
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases hx : path W Y i ω t ∈ A
  · rw [Set.indicator_of_mem hx]
    by_cases hw : Z ω < r
    · rw [Set.indicator_of_mem (show (path W Y i ω t, path W Y i ω s) ∈ inRange A r from ⟨hx,hw⟩)]
      exact le_self_add
    · apply le_add_left
      change 1 ≤ C * _
      unfold C
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.one_le_ofReal.mpr (by
        rw [one_le_inv_mul₀ (by positivity : 0 < r^2)]
        exact pow_le_pow_left₀ hr.le (le_of_not_gt hw) _)
  · rw [Set.indicator_of_notMem hx]
    exact bot_le
theorem path_version_eq (hS : BrownianSample P W Y μ) (i : ℕ) :
    ∀ᵐ ω ∂P, path (dyadicMotionVersion hS) (dyadicInitialVersion hS) i ω = path W Y i ω := by
  filter_upwards [ae_dyadicVersion_eq hS] with ω hw
  funext t j
  simp only [path, hw.1, hw.2]
theorem caught_expectation (hS : BrownianSample P W Y μ) (i : ℕ) (hA : MeasurableSet A)
    (r α H : ℝ) :
    AEMeasurable (fun ω ↦ caught A r α H (path W Y i ω)) P ∧
    (∫⁻ ω, caught A r α H (path W Y i ω) ∂P) =
      ∫⁻ t in Set.Icc (0 : ℝ) H, ∫⁻ ω, (inRange A r).indicator (1 : Vec d × Vec d → ℝ≥0∞)
        (path W Y i ω t, path W Y i ω (tick (α*r^2) t)) ∂P := by
  have := brownianSample_isProbabilityMeasure hS
  let X := path (dyadicMotionVersion hS) (dyadicInitialVersion hS) i
  let F (z : ℝ × Ω) := (inRange A r).indicator (1 : Vec d × Vec d → ℝ≥0∞)
    (X z.2 z.1, X z.2 (tick (α*r^2) z.1))
  have hm : Measurable F := (measurable_const.indicator (measurableSet_inRange hA r)).comp
    ((measurable_path_dyadicVersion hS i).prodMk ((measurable_path_dyadicVersion hS i).comp
      (((tick_measurable _).comp measurable_fst).prodMk measurable_snd)))
  have he : (fun ω ↦ ∫⁻ t in Set.Icc (0 : ℝ) H, F (t,ω)) =ᵐ[P]
      fun ω ↦ caught A r α H (path W Y i ω) := by
    filter_upwards [path_version_eq hS i] with ω hw
    simp only [caught,F,X,hw]
  refine ⟨hm.lintegral_prod_left'.aemeasurable.congr he, ?_⟩
  rw [← lintegral_congr_ae he, ← lintegral_prod_symm' F hm, lintegral_prod F hm.aemeasurable]
  refine lintegral_congr fun t ↦ lintegral_congr_ae ?_
  filter_upwards [path_version_eq hS i] with ω hw
  simp only [F,X,hw]
theorem caught_loss (hS : BrownianSample P W Y μ) (i : ℕ)
    (hr : 0 < r) (ha : 0 < α) (hA : MeasurableSet A) (H : ℝ) :
    (∫⁻ t in Set.Icc (0 : ℝ) H, ∫⁻ ω, A.indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P) ≤
    (∫⁻ ω, caught A r α H (path W Y i ω) ∂P) + ENNReal.ofReal (d * α * H) := by
  rw [(caught_expectation hS i hA r α H).2, ENNReal.ofReal_mul (by positivity)]
  have he : (∫⁻ _ : ℝ in Set.Icc (0 : ℝ) H, ENNReal.ofReal (d * α)) =
      ENNReal.ofReal (d * α) * ENNReal.ofReal H := by simp [Real.volume_Icc]
  rw [← he, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using
    caught_at_time hS i hr ha A ht.1
end

-- MODULE Tubes
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal
noncomputable section
variable {d : ℕ}
structure Tubes (S : Set (Vec d)) (φ : Vec d → Vec d) (dist : Vec d → Vec d → ℝ) where
  region : Vec d → ℝ → Set (Vec d)
  meas : ∀ a r, MeasurableSet (region a r)
  count : ∀ a r, 0 < r → (volume.restrict S) (region a (2*r)) ≤ ENNReal.ofReal ((4*r)^d)
  cover : ∀ a x r, euclideanNorm (x-a) < r → φ x ∈ region a r
  enlarge : ∀ a r x y, x ∈ S → y ∈ S → x ∈ region a r → dist x y < r → y ∈ region a (2*r)
def plainTubes (S : Set (Vec d)) : Tubes S id euclid where
  region a r := box (fun i ↦ a i - r) (2*r)
  meas _ _ := box_measurable _ _
  count a r hr := by
    refine le_trans (Measure.restrict_le_self _ ) ?_
    rw [box_volume, ← ENNReal.ofReal_pow (by positivity)]
    norm_num [show 2 * (2*r) = 4*r by ring]
  cover a x r hx := by
    apply mem_box.mpr
    intro i
    have hu : |x i - a i| < r := (coordinate_bound (x-a) i).trans_lt hx
    dsimp
    constructor <;> linarith [(abs_lt.mp hu).1, (abs_lt.mp hu).2]
  enlarge a r x y _ _ hx hy := by
    apply mem_box.mpr
    intro i
    have hu : |x i - y i| < r := (coordinate_bound (x-y) i).trans_lt hy
    specialize hx i (Set.mem_univ _)
    change a i - r ≤ x i ∧ x i < a i - r + 2*r at hx
    constructor <;> linarith [(abs_lt.mp hu).1, (abs_lt.mp hu).2]
end

-- MODULE Snapshot
open MeasureTheory OMA.S_arxiv_2307_10325 Filter
open scoped ENNReal
noncomputable section
variable {d n i : ℕ} {S : Set (Vec d)} {φ : Vec d → Vec d} {dist : Vec d → Vec d → ℝ}
  {α r H : ℝ} {X : ℕ → ℝ → Vec d}
def snapshots (X : ℕ → ℝ → Vec d) (n : ℕ) (H δ : ℝ)
    (j : Fin n × Fin (⌊H / δ⌋₊ + 1)) := X j.1 (j.2 * δ)
def Tubes.forest (U : Tubes S φ dist) (X : ℕ → ℝ → Vec d) (n : ℕ) (H δ u : ℝ) :=
  ⋃ j, U.region (snapshots X n H δ j) u
theorem Tubes.measurable_forest (U : Tubes S φ dist) {δ u : ℝ} :
    MeasurableSet (U.forest X n H δ u) :=
  MeasurableSet.iUnion fun _ ↦ U.meas _ _
theorem Tubes.forest_count (U : Tubes S φ dist) {δ : ℝ} (hr : 0 < r)
    (h : (n : ℝ) * ((⌊H / δ⌋₊ : ℝ) + 1) * (4*r)^d ≤ (volume S).toReal / 8) :
    volume.restrict S (U.forest X n H δ (2*r)) ≤ ENNReal.ofReal ((volume S).toReal / 8) := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ U.count (snapshots X n H δ i) _ hr).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_mul (show 0 ≤ (n : ℝ) * ((⌊H / δ⌋₊ : ℝ) + 1) by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
  simp [nsmul_eq_mul]
theorem Tubes.forest_enlarge (U : Tubes S φ dist) {δ : ℝ} (x y : Vec d)
    (hx : x ∈ S) (hy : y ∈ S) (hu : x ∈ U.forest X n H δ r) (hd : dist x y < r) :
    y ∈ U.forest X n H δ (2*r) := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
  exact Set.mem_iUnion.mpr ⟨j, U.enlarge _ _ _ _ hx hy hj hd⟩
theorem Tubes.caught_le (U : Tubes S φ dist) (hS : MeasurableSet S) (hφ : Measurable φ)
    (hr : 0 < r) (ha : 0 < α) (hi : i < n) (hm : Measurable (X i))
    {I : Set ℝ} (hI : Set.Icc (0 : ℝ) H ⊆ I) :
    caught (φ ⁻¹' S) r α H (X i) ≤
      ((volume.restrict I).map (φ ∘ X i)).restrict S (U.forest X n H (α*r^2) r) := by
  let δ := α * r ^ 2
  have hδ : 0 < δ := by unfold δ; positivity
  let A := U.forest X n H δ r
  have hA : MeasurableSet A := U.measurable_forest
  have hF : Measurable ((A ∩ S).indicator (1 : Vec d → ℝ≥0∞)) :=
    measurable_const.indicator (hA.inter hS)
  rw [Measure.restrict_apply hA, ← lintegral_indicator_one (hA.inter hS),
    lintegral_map hF (hφ.comp hm)]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hI le_rfl) (fun _ ↦ le_rfl))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  dsimp only [Function.comp_apply]
  by_cases hh : (X i t, X i (tick δ t)) ∈ inRange (φ ⁻¹' S) r
  · have hj : ⌊t / δ⌋₊ < ⌊H / δ⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hδ.le))
    have hmem : φ (X i t) ∈ A ∩ S := ⟨Set.mem_iUnion.mpr
      ⟨(⟨i,hi⟩,⟨⌊t/δ⌋₊,hj⟩), U.cover _ _ _ hh.2⟩, hh.1⟩
    rw [Set.indicator_of_mem hh, Set.indicator_of_mem hmem]
    exact le_rfl
  · rw [Set.indicator_of_notMem hh]
    exact bot_le
end

-- MODULE LowerCost
open MeasureTheory OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ} {S K A B : Set (Vec d)} {μ : Measure (Vec d)}
  {dist : Vec d → Vec d → ℝ} {p r : ℝ}
theorem lower_cost
    (hK : IsCompact K) (hs : MeasurableSet S) (hsub : S ⊆ K)
    (hv : volume S ≠ 0) (hf : μ S ≠ ∞)
    (hp : 0 < p) (hr : 0 < r)
    (hc : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2))
    (hn : ∀ x y, 0 ≤ dist x y)
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hvol : volume.restrict S B ≤
      ENNReal.ofReal ((volume S).toReal / 8))
    (h : ∀ x y, x ∈ S → y ∈ S → x ∈ A → dist x y < r → y ∈ B) :
    ENNReal.ofReal (r ^ p) * (μ.restrict S) A ≤
      ENNReal.ofReal (uniformCost p dist S μ) +
        ENNReal.ofReal (r ^ p) * (μ S / 8) := by
  have hvolTop : volume S ≠ ∞ :=
    measure_ne_top_of_subset hsub hK.measure_lt_top.ne
  let α : Measure (Vec d) := μ.restrict S
  let ν : Measure (Vec d) := (μ S / volume S) • volume.restrict S
  let : IsFiniteMeasure α :=
    ⟨by dsimp [α]; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
  let : IsFiniteMeasure ν := by
    have hrest : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvolTop⟩
    have hlam : μ S / volume S ≠ ∞ := ENNReal.div_ne_top hf hv
    exact Measure.smul_finite (volume.restrict S) hlam
  have hαS : ∀ᵐ x ∂α, x ∈ S := by
    dsimp [α]
    exact ae_restrict_mem hs
  have hνS : ∀ᵐ y ∂ν, y ∈ S := by
    dsimp [ν]
    exact Measure.ae_smul_measure (ae_restrict_mem hs) _
  have hmass : α Set.univ = ν Set.univ := by
    rw [show α Set.univ = μ S by simp [α]]
    rw [show ν Set.univ = (μ S / volume S) * volume S by
      simp [ν, Measure.smul_apply]]
    exact (ENNReal.div_mul_cancel hv hvolTop).symm
  let N : ℝ≥0 := ⟨(μ S).toReal, ENNReal.toReal_nonneg⟩
  have hN : α.real Set.univ ≤ N := by
    have hαu : α.real Set.univ = (μ S).toReal := by
      simp [α, Measure.real]
    rw [hαu]
    change (μ S).toReal ≤ ((⟨(μ S).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ)
    exact le_rfl
  obtain ⟨π, hπcap, hπfst, hπsnd, hπobj⟩ :=
    minimum_transportCost (K := K) (p := p) (dist := dist)
      (μ := α) (ν := ν) (N := N) hK hp hc hn
      (hαS.mono fun x hx => hsub hx)
      (hνS.mono fun y hy => hsub hy) hmass hN
  have hπsupp : (π : Measure (Vec d × Vec d)) (K ×ˢ K)ᶜ = 0 :=
    (π.null_iff_toMeasure_null (K ×ˢ K)ᶜ).mp hπcap.2
  have hcont : Continuous (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p) :=
    hc.rpow_const (fun _ => Or.inr hp.le)
  have hcost_meas : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p) :=
    hcont.measurable
  have hint_cost : Integrable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p)
      (π : Measure (Vec d × Vec d)) := by
    obtain ⟨Bnd, hBnd⟩ := (hK.prod hK).bddAbove_image hc.continuousOn
    have hbound : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)),
        dist z.1 z.2 ≤ max Bnd 0 := by
      have hae : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)), z ∈ K ×ˢ K :=
        ae_iff.mpr hπsupp
      filter_upwards [hae] with z hz
      exact (hBnd (Set.mem_image_of_mem
        (fun w : Vec d × Vec d => dist w.1 w.2) hz)).trans (le_max_left Bnd 0)
    exact subplan_cost_integrable hn hp.le hcost_meas hbound
  have hobj_int : ∫ z, dist z.1 z.2 ^ p ∂(π : Measure (Vec d × Vec d)) =
      uniformCost p dist S μ := by
    change ∫ z, dist z.1 z.2 ^ p ∂(π : Measure (Vec d × Vec d)) =
      transportCost p dist α ν
    rw [← hπobj]
    rfl
  have hofReal_int : ENNReal.ofReal (uniformCost p dist S μ) =
      ∫⁻ z : Vec d × Vec d,
        ENNReal.ofReal (dist z.1 z.2 ^ p) ∂(π : Measure (Vec d × Vec d)) := by
    rw [← hobj_int]
    exact ofReal_integral_eq_lintegral_ofReal hint_cost
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hn z.1 z.2) p)
  let E : Set (Vec d × Vec d) := A ×ˢ Bᶜ
  have hEmeas : MeasurableSet E := ha.prod hb.compl
  have hmapfst : Measure.map Prod.fst (π : Measure (Vec d × Vec d)) = α := by
    simpa [Measure.fst] using hπfst
  have hmapsnd : Measure.map Prod.snd (π : Measure (Vec d × Vec d)) = ν := by
    simpa [Measure.snd] using hπsnd
  have hsrcS : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)), z.1 ∈ S :=
    (ae_map_iff measurable_fst.aemeasurable hs).mp (by rw [hmapfst]; exact hαS)
  have htgtS : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)), z.2 ∈ S :=
    (ae_map_iff measurable_snd.aemeasurable hs).mp (by rw [hmapsnd]; exact hνS)
  have hE_ae : ∀ᵐ z ∂(π : Measure (Vec d × Vec d)),
      z ∈ E → ENNReal.ofReal (r ^ p) ≤
        ENNReal.ofReal (dist z.1 z.2 ^ p) := by
    filter_upwards [hsrcS, htgtS] with z hz1 hz2 hzE
    have hge : r ≤ dist z.1 z.2 := by
      by_contra hlt
      rw [not_le] at hlt
      exact hzE.2 (h z.1 z.2 hz1 hz2 hzE.1 hlt)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hge hp.le)
  have hRE : ENNReal.ofReal (r ^ p) * (π : Measure (Vec d × Vec d)) E ≤
      ENNReal.ofReal (uniformCost p dist S μ) := by
    have hg : AEMeasurable (fun z : Vec d × Vec d =>
        ENNReal.ofReal (dist z.1 z.2 ^ p))
        ((π : Measure (Vec d × Vec d)).restrict E) :=
      (ENNReal.measurable_ofReal.comp hcost_meas).aemeasurable
    calc
      ENNReal.ofReal (r ^ p) * (π : Measure (Vec d × Vec d)) E
        = ∫⁻ z in E, ENNReal.ofReal (r ^ p)
            ∂(π : Measure (Vec d × Vec d)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in E, ENNReal.ofReal (dist z.1 z.2 ^ p)
            ∂(π : Measure (Vec d × Vec d)) :=
          setLIntegral_mono_ae hg hE_ae
      _ ≤ ∫⁻ z : Vec d × Vec d, ENNReal.ofReal (dist z.1 z.2 ^ p)
            ∂(π : Measure (Vec d × Vec d)) :=
          setLIntegral_le_lintegral E _
      _ = ENNReal.ofReal (uniformCost p dist S μ) := hofReal_int.symm
  have hαA_le : α A ≤ ν B + (π : Measure (Vec d × Vec d)) E := by
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (Vec d)) := by
      ext z
      simp
    have h1 : α A = (π : Measure (Vec d × Vec d))
        (A ×ˢ (Set.univ : Set (Vec d))) := by
      rw [← hπfst, Measure.fst_apply ha, hpre]
    have hunion : A ×ˢ (Set.univ : Set (Vec d)) =
        (A ×ˢ B) ∪ (A ×ˢ Bᶜ) := by
      ext z
      simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_compl_iff]
      tauto
    have hdisj : Disjoint (A ×ˢ B) (A ×ˢ Bᶜ) := by
      refine Set.disjoint_left.mpr ?_
      rintro z ⟨_, hzB⟩ ⟨_, hzBc⟩
      exact hzBc hzB
    have hmeas1 : MeasurableSet (A ×ˢ B) := ha.prod hb
    have hmeas2 : MeasurableSet (A ×ˢ Bᶜ) := ha.prod hb.compl
    have hsplit : α A ≤ (π : Measure (Vec d × Vec d)) (A ×ˢ B) +
        (π : Measure (Vec d × Vec d)) E := by
      rw [h1, hunion, measure_union hdisj hmeas2]
    have hAB_le : (π : Measure (Vec d × Vec d)) (A ×ˢ B) ≤ ν B := by
      have hsubAB : A ×ˢ B ⊆ Prod.snd ⁻¹' B := by
        intro z hz
        exact hz.2
      have hle := measure_mono hsubAB (μ := (π : Measure (Vec d × Vec d)))
      have hval : (π : Measure (Vec d × Vec d)) (Prod.snd ⁻¹' B) = ν B := by
        rw [← Measure.snd_apply hb, hπsnd]
      rw [hval] at hle
      exact hle
    calc α A ≤ (π : Measure (Vec d × Vec d)) (A ×ˢ B) +
          (π : Measure (Vec d × Vec d)) E := hsplit
      _ ≤ ν B + (π : Measure (Vec d × Vec d)) E :=
          add_le_add hAB_le le_rfl
  have hvol_div8 : ENNReal.ofReal ((volume S).toReal / 8) = volume S / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8),
      ENNReal.ofReal_toReal hvolTop]
    norm_num
  have hcoef : (μ S / volume S) * (volume S / 8) = μ S / 8 := by
    rw [ENNReal.div_eq_inv_mul (a := volume S) (b := (8 : ℝ≥0∞))]
    rw [mul_comm ((8 : ℝ≥0∞)⁻¹) (volume S), ← mul_assoc]
    rw [ENNReal.div_mul_cancel hv hvolTop]
    rw [mul_comm (μ S), ← ENNReal.div_eq_inv_mul]
  have hνB_le : ν B ≤ μ S / 8 := by
    have hνB_eq : ν B = (μ S / volume S) * (volume.restrict S B) := by
      simp [ν]
    rw [hνB_eq]
    calc (μ S / volume S) * (volume.restrict S B)
        ≤ (μ S / volume S) * ENNReal.ofReal ((volume S).toReal / 8) := by
          gcongr
      _ = (μ S / volume S) * (volume S / 8) := by rw [hvol_div8]
      _ = μ S / 8 := hcoef
  calc
    ENNReal.ofReal (r ^ p) * (μ.restrict S) A
      = ENNReal.ofReal (r ^ p) * α A := rfl
    _ ≤ ENNReal.ofReal (r ^ p) * (ν B + (π : Measure (Vec d × Vec d)) E) :=
        by gcongr
    _ = ENNReal.ofReal (r ^ p) * ν B +
        ENNReal.ofReal (r ^ p) * (π : Measure (Vec d × Vec d)) E :=
        mul_add _ _ _
    _ = ENNReal.ofReal (r ^ p) * (π : Measure (Vec d × Vec d)) E +
        ENNReal.ofReal (r ^ p) * ν B := add_comm _ _
    _ ≤ ENNReal.ofReal (uniformCost p dist S μ) +
        ENNReal.ofReal (r ^ p) * (μ S / 8) :=
        add_le_add hRE (by gcongr)
end

end SharpTorus


namespace HermesFloor

open SharpTorus MeasureTheory Filter OMA.S_arxiv_2307_10325
open scoped ENNReal NNReal Topology

noncomputable section

def hermesDist {d : ℕ} (x y : Vec d) : ℝ := euclideanNorm (x - y)

universe u

def TargetH2 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∃ k : ℝ, 0 < k ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
        BrownianSample P W Y (ballInitial d) →
        ∀ᶠ n : ℕ in atTop,
          k * ((∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P) / (n : ℝ)) ≤
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation W Y n ω) ∂P) /
            (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal)

/-- Law-determined expected occupation mass of one path in the unit ball. -/
def aE (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Set.Ici (0 : ℝ),
    ∫⁻ y : Vec d, heatOp t.toNNReal ((unitBall d).indicator 1) y
      ∂(ballInitial d)

instance ballInitial_isProbability (d : ℕ) : IsProbabilityMeasure (ballInitial d) := by
  rw [ballInitial]
  have hunit : Measurable (fun x : Vec d => fun j : Fin d => x j / euclideanNorm x) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply j).div (measurable_euclideanNorm d)
  exact Measure.isProbabilityMeasure_map hunit.aemeasurable

lemma singleOccupation_mass_lintegral_eq_aE {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hS : BrownianSample P W Y (ballInitial d)) (i : ℕ) :
    ∫⁻ ω, (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))
      (unitBall d) ∂P = aE d := by
  let G : Vec d → ℝ≥0∞ := (unitBall d).indicator 1
  have hG : Measurable G := measurable_const.indicator (measurableSet_unitBall d)
  have h1 : ∀ ω, (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))
      (unitBall d) =
      ∫⁻ x, G x ∂(Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))) :=
    fun ω => (lintegral_indicator_one (measurableSet_unitBall d)).symm
  simp_rw [h1]
  rw [brownianSample_lintegral_singleOccupation hS i hG]
  have h2 : ∀ t : ℝ, ∫⁻ ω, G (path W Y i ω t) ∂P =
      ∫⁻ y : Vec d, heatOp t.toNNReal G y ∂(ballInitial d) :=
    fun t => lintegral_path_eval hS i t hG
  simp_rw [h2]
  rfl

lemma aE_lt_top {d : ℕ} (hd : 3 ≤ d) : aE d < ⊤ := by
  let A : Set (Vec d) := unitBall d
  let G : Vec d → ℝ≥0∞ := A.indicator 1
  have hA : MeasurableSet A := measurableSet_unitBall d
  have hG : Measurable G := measurable_const.indicator hA
  have hvol : (volume : Measure (Vec d)) A ≤ ENNReal.ofReal (1 * (2 : ℝ) ^ d) := by
    simpa only [one_mul] using volume_unitBall_le_two_pow d
  let M : ℝ≥0∞ := ENNReal.ofReal
    ((1 + 2 * (1 * (2 * Real.pi) ^ (-(d : ℝ) / 2)) / ((d : ℝ) - 2)) * (2 : ℝ) ^ 2)
  have hmeas_hy : Measurable (fun q : ℝ × Vec d => heatOp q.1.toNNReal G q.2) :=
    measurable_heatOp_uncurry hG
  have hswap : aE d = ∫⁻ y : Vec d,
      (∫⁻ t : ℝ in Set.Ici (0 : ℝ), heatOp t.toNNReal (A.indicator 1) y)
        ∂(ballInitial d) := by
    unfold aE
    rw [← lintegral_prod (μ := volume.restrict (Set.Ici (0 : ℝ)))
        (ν := ballInitial d) _ hmeas_hy.aemeasurable,
      lintegral_prod_symm' (μ := volume.restrict (Set.Ici (0 : ℝ)))
        (ν := ballInitial d) _ hmeas_hy]
  have hprob := ballInitial_isProbability d
  calc
    aE d = ∫⁻ y : Vec d, (∫⁻ t : ℝ in Set.Ici (0 : ℝ),
        heatOp t.toNNReal G y) ∂(ballInitial d) := hswap
    _ ≤ ∫⁻ _y : Vec d, M ∂(ballInitial d) := by
      refine lintegral_mono fun y => ?_
      exact lintegral_heatOp_indicator_le (by omega : 2 < d) hA zero_le_one
        (by norm_num : (0 : ℝ) < 2) hvol y
    _ = M := by
      rw [lintegral_const, hprob.measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Finite-horizon deterministic expected occupation of the unit ball for one path. -/
def gFun (d : ℕ) (H : ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Set.Icc (0 : ℝ) H,
    ∫⁻ y : Vec d, heatOp t.toNNReal ((unitBall d).indicator 1) y
      ∂(ballInitial d)

lemma measurable_heat_ball_time (d : ℕ) :
    Measurable (fun t : ℝ => ∫⁻ y : Vec d,
      heatOp t.toNNReal ((unitBall d).indicator 1) y ∂(ballInitial d)) := by
  have hG : Measurable ((unitBall d).indicator (1 : Vec d → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_unitBall d)
  have hq : Measurable (fun q : ℝ × Vec d =>
      heatOp q.1.toNNReal ((unitBall d).indicator 1) q.2) :=
    measurable_heatOp_uncurry hG
  exact hq.lintegral_prod_right' (ν := ballInitial d)

lemma gFun_mono (d : ℕ) {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) :
    gFun d H₁ ≤ gFun d H₂ := by
  unfold gFun
  refine lintegral_mono_set ?_
  exact Set.Icc_subset_Icc_right h

lemma aE_eq_iSup_gFun (d : ℕ) : aE d = ⨆ n : ℕ, gFun d n := by
  let f : ℝ → ℝ≥0∞ := fun t => ∫⁻ y : Vec d,
    heatOp t.toNNReal ((unitBall d).indicator 1) y ∂(ballInitial d)
  have hf : Measurable f := measurable_heat_ball_time d
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Icc (0 : ℝ) (n : ℝ)).indicator f
  have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
    hf.indicator measurableSet_Icc
  have hfn_mono : Monotone fn := by
    intro m n hmn t
    dsimp only [fn]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (m : ℝ)
    · have ht' : t ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
        ⟨ht.1, ht.2.trans (by exact_mod_cast hmn)⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · rw [Set.indicator_of_notMem ht]
      exact bot_le
  have hsup : (fun t : ℝ => (Set.Ici (0 : ℝ)).indicator f t) =
      fun t : ℝ => ⨆ n : ℕ, fn n t := by
    funext t
    by_cases ht0 : 0 ≤ t
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      have hmem : t ∈ Set.Icc (0 : ℝ) (n : ℝ) := ⟨ht0, hn⟩
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht0)]
      refine le_antisymm ?_ ?_
      · have hval : fn n t = f t := by
          dsimp only [fn]
          rw [Set.indicator_of_mem hmem]
        rw [← hval]
        exact le_iSup (fun m : ℕ => fn m t) n
      · refine iSup_le fun m => ?_
        dsimp only [fn]
        by_cases hm : t ∈ Set.Icc (0 : ℝ) (m : ℝ)
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm]; exact bot_le
    · have hnot : t ∉ Set.Ici (0 : ℝ) := ht0
      rw [Set.indicator_of_notMem hnot]
      refine le_antisymm bot_le (iSup_le fun m => ?_)
      dsimp only [fn]
      have hnotI : t ∉ Set.Icc (0 : ℝ) (m : ℝ) := fun h => hnot h.1
      rw [Set.indicator_of_notMem hnotI]
  calc
    aE d = ∫⁻ t : ℝ, (Set.Ici (0 : ℝ)).indicator f t := by
      unfold aE
      rw [← lintegral_indicator measurableSet_Ici]
    _ = ∫⁻ t : ℝ, ⨆ n : ℕ, fn n t := by rw [hsup]
    _ = ⨆ n : ℕ, ∫⁻ t : ℝ, fn n t := lintegral_iSup hfn_meas hfn_mono
    _ = ⨆ n : ℕ, gFun d n := by
      congr 1
      funext n
      dsimp only [fn, gFun, f]
      rw [lintegral_indicator measurableSet_Icc]

lemma exists_capture_horizon {d : ℕ} (hd : 3 ≤ d) (hpos : 0 < (aE d).toReal) :
    ∃ H : ℝ, 1 ≤ H ∧
      ENNReal.ofReal ((aE d).toReal / 2) ≤ gFun d H := by
  have hfin := aE_lt_top hd
  have hof : ENNReal.ofReal (aE d).toReal = aE d := ENNReal.ofReal_toReal hfin.ne
  have hlt : ENNReal.ofReal ((aE d).toReal / 2) < aE d := by
    calc
      ENNReal.ofReal ((aE d).toReal / 2) < ENNReal.ofReal (aE d).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
      _ = aE d := hof
  have hlt' : ENNReal.ofReal ((aE d).toReal / 2) < ⨆ n : ℕ, gFun d n := by
    rw [← aE_eq_iSup_gFun]
    exact hlt
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt'
  refine ⟨max 1 (n : ℝ), le_max_left _ _, ?_⟩
  refine hn.le.trans (gFun_mono d ?_)
  exact le_max_right _ _

def hermesTracks {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (ω : Ω) (i : ℕ) : ℝ → Vec d :=
  path W Y i ω

lemma hermesTracks_measurable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
    (hS : BrownianSample P W Y μ) :
    ∀ᵐ ω ∂P, ∀ i, Measurable (hermesTracks W Y ω i) := by
  filter_upwards [ae_all_iff.mpr (path_version_eq hS)] with ω hw
  intro i
  rw [hermesTracks, ← hw i]
  exact (measurable_path_dyadicVersion hS i).comp (measurable_id.prodMk measurable_const)

def hermesBallCatch {d : ℕ} {Ω : Type} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (n : ℕ) (r α H : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, caught (unitBall d) r α H (path W Y i ω)

lemma hermes_expected_capture {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
    {A : Set (Vec d)} {r α H V : ℝ}
    (hS : BrownianSample P W Y μ) (i : ℕ)
    (hr : 0 < r) (ha : 0 < α) (hA : MeasurableSet A) (hv : 0 ≤ V)
    (hh : ENNReal.ofReal (V / 2) ≤ ∫⁻ t in Set.Icc (0 : ℝ) H,
      ∫⁻ ω, A.indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P)
    (hl : (d : ℝ) * α * H ≤ V / 4) :
    ENNReal.ofReal (V / 4) ≤ ∫⁻ ω, caught A r α H (path W Y i ω) ∂P := by
  apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := V / 4))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show V / 4 + V / 4 = V / 2 by ring]
  exact hh.trans ((caught_loss hS i hr ha hA H).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hl)))

lemma hermes_ball_capture {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
    {H V r α : ℝ}
    (hS : BrownianSample P W Y μ) (hr : 0 < r) (ha : 0 < α) (hv : 0 ≤ V)
    (hh : ∀ i, ENNReal.ofReal (V / 2) ≤ ∫⁻ t in Set.Icc (0 : ℝ) H,
      ∫⁻ ω, (unitBall d).indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P)
    (hl : (d : ℝ) * α * H ≤ V / 4) (n : ℕ) :
    ENNReal.ofReal ((n : ℝ) * (V / 4)) ≤
      ∫⁻ ω, hermesBallCatch W Y n r α H ω ∂P := by
  unfold hermesBallCatch
  rw [lintegral_finsetSum' _ (fun i _ =>
    (caught_expectation hS i (measurableSet_unitBall d) r α H).1)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ =>
    hermes_expected_capture hS i hr ha (measurableSet_unitBall d) hv (hh i) hl)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp

lemma hermes_ballCatch_le {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d} {μ : Measure (Vec d)}
    {H r α : ℝ}
    (hS : BrownianSample P W Y μ) (hr : 0 < r) (ha : 0 < α) (n : ℕ) :
    ∀ᵐ ω ∂P, hermesBallCatch W Y n r α H ω ≤
      (ballOccupation W Y n ω).restrict (unitBall d)
        ((plainTubes (unitBall d)).forest (hermesTracks W Y ω) n H (α * r ^ 2) r) := by
  filter_upwards [hermesTracks_measurable hS] with ω hw
  rw [Measure.restrict_apply (Tubes.measurable_forest _), ballOccupation,
    Measure.finsetSum_apply]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := (plainTubes (unitBall d)).caught_le (measurableSet_unitBall d) measurable_id
    hr ha (Finset.mem_range.mp hi) (hw i)
    (show Set.Icc (0 : ℝ) H ⊆ Set.Ici 0 from Set.Icc_subset_Ici_self)
  rw [Measure.restrict_apply (Tubes.measurable_forest _)] at h
  exact h

lemma hermes_lengthAt_pow_sub_two {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 0 < x) :
    lengthAt d x ^ (d - 2) = x := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
  unfold lengthAt
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, hcast, one_div_mul_cancel hd2_pos.ne',
    Real.rpow_one]


theorem hermes_grid_size {d : ℕ} (hd : 3 ≤ d) {α C V : ℝ} (ha : 0 < α) (hC : 0 < C) (hV : 0 < V) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} {L H : ℝ}, 1 ≤ L → 1 ≤ H → (n : ℝ) * H ≤ C * L ^ (d - 2) →
        (n : ℝ) * ((⌊H / (α * (c / L) ^ 2)⌋₊ : ℝ) + 1) * (4 * (c / L)) ^ d ≤ V / 8 := by
  let c : ℝ := min 1 (min α⁻¹ ((α * V) / (16 * (4 : ℝ) ^ d * C)))
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact lt_min zero_lt_one (lt_min (inv_pos.mpr ha) (by positivity))
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_le_inv : c ≤ α⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_target : c ≤ (α * V) / (16 * (4 : ℝ) ^ d * C) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc_pos, ?_⟩
  intro n L H hL1 hH1 hnH
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hcL_pos : 0 < c / L := div_pos hc_pos hL_pos
  have hden_pos : 0 < α * (c / L) ^ 2 := mul_pos ha (sq_pos_of_pos hcL_pos)
  have hac2_le_one : α * c ^ 2 ≤ 1 := by
    have hc2_le : c ^ 2 ≤ c := by nlinarith
    have hac_le : α * c ≤ 1 := by
      calc
        α * c ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left hc_le_inv ha.le
        _ = 1 := mul_inv_cancel₀ ha.ne'
    calc
      α * c ^ 2 ≤ α * c := mul_le_mul_of_nonneg_left hc2_le ha.le
      _ ≤ 1 := hac_le
  have hden_le_H : α * (c / L) ^ 2 ≤ H := by
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hdiv_le : α * (c / L) ^ 2 ≤ α * c ^ 2 := by
      rw [div_pow, ← mul_div_assoc]
      exact div_le_self (by positivity) hL2
    linarith
  have hone_le_q : 1 ≤ H / (α * (c / L) ^ 2) := (one_le_div hden_pos).mpr hden_le_H
  have hfloor_le : (⌊H / (α * (c / L) ^ 2)⌋₊ : ℝ) + 1 ≤ 2 * (H / (α * (c / L) ^ 2)) := by
    have hf := Nat.floor_le (le_trans zero_le_one hone_le_q)
    linarith
  have hd_split : d = (d - 2) + 2 := by omega
  have hpow_split : (4 * (c / L)) ^ d = (4 : ℝ) ^ d * (c / L) ^ (d - 2) * (c / L) ^ 2 := by
    rw [mul_pow]
    conv_lhs => arg 2; rw [hd_split, pow_add]
    rw [mul_assoc]
  have hstep1 :
      (n : ℝ) * ((⌊H / (α * (c / L) ^ 2)⌋₊ : ℝ) + 1) * (4 * (c / L)) ^ d ≤
        (n : ℝ) * (2 * (H / (α * (c / L) ^ 2))) * (4 * (c / L)) ^ d := by
    have h4_nn : 0 ≤ (4 * (c / L)) ^ d := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfloor_le (Nat.cast_nonneg n)) h4_nn
  have hcancel :
      (n : ℝ) * (2 * (H / (α * (c / L) ^ 2))) * (4 * (c / L)) ^ d =
        ((n : ℝ) * H) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := by
    rw [hpow_split, div_pow c L (d - 2)]
    have hcL2_ne : (c / L) ^ 2 ≠ 0 := (sq_pos_of_pos hcL_pos).ne'
    have hL_ne : L ^ (d - 2) ≠ 0 := (pow_pos hL_pos (d - 2)).ne'
    field_simp [ha.ne', hcL2_ne, hL_ne]
  have hstep2 :
      ((n : ℝ) * H) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) ≤
        (C * L ^ (d - 2)) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := by
    have hfac_nn : 0 ≤ (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := by positivity
    rw [mul_assoc ((n : ℝ) * H), mul_assoc (C * L ^ (d - 2))]
    exact mul_le_mul_of_nonneg_right hnH hfac_nn
  have hcancel_L :
      (C * L ^ (d - 2)) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) =
        (2 * (4 : ℝ) ^ d * C / α) * c ^ (d - 2) := by
    have hL_ne : L ^ (d - 2) ≠ 0 := (pow_pos hL_pos (d - 2)).ne'
    field_simp [ha.ne', hL_ne]
  have hc_pow_le : c ^ (d - 2) ≤ c := by
    have h1 : c ^ (d - 2) ≤ c ^ 1 := pow_le_pow_of_le_one hc_pos.le hc_le_one (by omega)
    simpa only [pow_one] using h1
  have hstep3 : (2 * (4 : ℝ) ^ d * C / α) * c ^ (d - 2) ≤ V / 8 := by
    calc
      (2 * (4 : ℝ) ^ d * C / α) * c ^ (d - 2)
          ≤ (2 * (4 : ℝ) ^ d * C / α) * c :=
            mul_le_mul_of_nonneg_left hc_pow_le (by positivity)
      _ ≤ (2 * (4 : ℝ) ^ d * C / α) * ((α * V) / (16 * (4 : ℝ) ^ d * C)) :=
            mul_le_mul_of_nonneg_left hc_le_target (by positivity)
      _ = V / 8 := by
            have h4_ne : (4 : ℝ) ^ d ≠ 0 := by positivity
            field_simp [ha.ne', hC.ne', h4_ne]
            ring
  calc
    (n : ℝ) * ((⌊H / (α * (c / L) ^ 2)⌋₊ : ℝ) + 1) * (4 * (c / L)) ^ d
        ≤ (n : ℝ) * (2 * (H / (α * (c / L) ^ 2))) * (4 * (c / L)) ^ d := hstep1
    _ = ((n : ℝ) * H) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := hcancel
    _ ≤ (C * L ^ (d - 2)) * (2 * (4 : ℝ) ^ d / α) * (c ^ (d - 2) / L ^ (d - 2)) := hstep2
    _ = (2 * (4 : ℝ) ^ d * C / α) * c ^ (d - 2) := hcancel_L
    _ ≤ V / 8 := hstep3



lemma ballOccupation_mass_lintegral_eq {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    ∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P = (n : ℝ≥0∞) * aE d := by
  have hsum : ∀ ω, ballOccupation W Y n ω (unitBall d) =
      ∑ i ∈ Finset.range n, (Measure.map (path W Y i ω)
        (volume.restrict (Set.Ici (0 : ℝ)))) (unitBall d) := by
    intro ω
    unfold ballOccupation
    rw [Measure.finsetSum_apply]
  simp_rw [hsum]
  rw [lintegral_finsetSum']
  · have hcongr : (∑ i ∈ Finset.range n,
        ∫⁻ ω, (Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ))))
          (unitBall d) ∂P) = ∑ _i ∈ Finset.range n, aE d := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact singleOccupation_mass_lintegral_eq_aE hS i
    rw [hcongr]
    simp
  · intro i _
    exact (Measure.measurable_coe (measurableSet_unitBall d)).comp_aemeasurable
      (brownianSample_aemeasurable_singleOccupation hS i)

lemma ballOccupation_mass_integral_eq {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    ∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P =
      (n : ℝ) * (aE d).toReal := by
  have hmeas : AEMeasurable (fun ω => ballOccupation W Y n ω (unitBall d)) P :=
    (Measure.measurable_coe (measurableSet_unitBall d)).comp_aemeasurable
      (brownianSample_aemeasurable_ballOccupation hS n)
  have hlin := ballOccupation_mass_lintegral_eq hS n
  have hne := lintegral_ballOccupation_unitBall_lt_top hd hS n
  have hfin : ∀ᵐ ω ∂P, ballOccupation W Y n ω (unitBall d) < ⊤ := by
    filter_upwards [ae_lt_top' hmeas hne.ne] with ω hω
    exact hω
  rw [integral_toReal hmeas hfin, hlin, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]

lemma hermes_volume_unitBall_pos (d : ℕ) :
    0 < (volume : Measure (Vec d)) (unitBall d) := by
  have hne : (unitBall d).Nonempty := ⟨0, by simp [unitBall, euclideanNorm]⟩
  exact (isOpen_unitBall d).measure_pos volume hne

lemma hermes_euclid_nonneg {d : ℕ} (x y : Vec d) : 0 ≤ hermesDist x y := by
  dsimp only [hermesDist]
  exact euclideanNorm_nonneg (x - y)

lemma euclideanNorm_sub_le_two {d : ℕ} {x y : Vec d}
    (hx : euclideanNorm x < 1) (hy : euclideanNorm y < 1) :
    euclideanNorm (x - y) ≤ 2 := by
  have htri : euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
    rw [norm_identification, norm_identification, norm_identification]
    have hsub : WithLp.toLp 2 (x - y) =
        WithLp.toLp 2 x - WithLp.toLp 2 y := by
      ext j; rfl
    rw [hsub]
    exact norm_sub_le _ _
  linarith

lemma hermes_uniformCost_local_diameter {d : ℕ} {S : Set (Vec d)}
    {μ : Measure (Vec d)} {dist : Vec d → Vec d → ℝ} {D p : ℝ}
    (hfin : μ S ≠ ∞) (hS : MeasurableSet S)
    (hv : volume S ≠ 0) (ht : volume S ≠ ∞)
    (hn : ∀ x y, 0 ≤ dist x y) (hp : 0 < p)
    (hc : Measurable (fun z : Vec d × Vec d ↦ dist z.1 z.2 ^ p))
    (hD : 0 ≤ D)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    uniformCost p dist S μ ≤ D ^ p * (μ S).toReal := by
  have _ : 0 ≤ D ^ p := Real.rpow_nonneg hD p
  let m : ℝ≥0∞ := μ S / volume S
  let ν : Measure (Vec d) := m • volume.restrict S
  let : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  let : IsFiniteMeasure ν := by
    have hrest : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr ht⟩
    have hm : m ≠ ∞ := ENNReal.div_ne_top hfin hv
    exact Measure.smul_finite (volume.restrict S) hm
  have hmass : (μ.restrict S) Set.univ = ν Set.univ := by
    rw [show (μ.restrict S) Set.univ = μ S by simp]
    rw [show ν Set.univ = (μ S / volume S) * volume S by
      simp [ν, m, Measure.smul_apply]]
    exact (ENNReal.div_mul_cancel hv ht).symm
  have hνS : ∀ᵐ y ∂ν, y ∈ S := by
    dsimp [ν]
    exact Measure.ae_smul_measure (ae_restrict_mem hS) _
  have H := transportCost_le_subplan (π := (0 : Measure (Vec d × Vec d)))
    (μ := μ.restrict S) (ν := ν)
    (dist := dist) (p := p) (D := D) hmass
    (by simp; exact bot_le) (by simp; exact bot_le)
    hn hp.le hc hS (ae_restrict_mem hS) hνS hb
  simpa [uniformCost, m, ν] using H

lemma hermes_uniformCost_unitBall_le {d : ℕ} {p : ℝ} (hp : 0 < p)
    {μ : Measure (Vec d)} (hfin : μ (unitBall d) ≠ ∞) :
    uniformCost p hermesDist (unitBall d) μ ≤ (2 : ℝ) ^ p * (μ (unitBall d)).toReal := by
  refine hermes_uniformCost_local_diameter (S := unitBall d) (dist := hermesDist)
    hfin (measurableSet_unitBall d) (hermes_volume_unitBall_pos d).ne'
    (volume_unitBall_ne_top d) hermes_euclid_nonneg hp ?_ (by norm_num) ?_
  · exact ((continuous_euclideanNorm.comp
      (continuous_fst.sub continuous_snd)).measurable.pow_const p)
  · intro x hx y hy
    exact euclideanNorm_sub_le_two hx hy

lemma hermes_integrable_uniformCost {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hS : BrownianSample P W Y (ballInitial d)) (n : ℕ) :
    Integrable (fun ω => uniformCost p hermesDist (unitBall d) (ballOccupation W Y n ω)) P := by
  let S : Set (Vec d) := unitBall d
  have hSmeas : MeasurableSet S := measurableSet_unitBall d
  have hne := ae_ballOccupation_unitBall_ne_top hd hS n
  have hbig : ∀ᵐ ω ∂P, (ballOccupation W Y n ω) S ≠ ⊤ := hne
  have hmeasμ : AEMeasurable (ballOccupation W Y n) P :=
    brownianSample_aemeasurable_ballOccupation hS n
  obtain ⟨F, hF, he⟩ := measurable_uniform_version (K := Set.univ.pi fun _ : Fin d =>
      Set.Icc (-1 : ℝ) 1) (S := S) (dist := hermesDist)
    (isCompact_univ_pi fun _ => isCompact_Icc) hSmeas
    (fun x hx => by
      intro i _
      have hxi := abs_lt.mp (lt_of_le_of_lt (abs_coord_le_euclideanNorm x i) hx)
      exact ⟨by linarith, by linarith⟩)
    (hermes_volume_unitBall_pos d).ne' hp
    (continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd))
    hermes_euclid_nonneg
  have hg : AEStronglyMeasurable
      (fun ω => uniformCost p hermesDist S (ballOccupation W Y n ω)) P :=
    (hF.comp_aemeasurable hmeasμ).aestronglyMeasurable.congr
      (hbig.mono fun ω hω => (he _ hω))
  have hmass_int : Integrable
      (fun ω => (ballOccupation W Y n ω S).toReal) P :=
    integrable_toReal_of_lintegral_ne_top
      ((Measure.measurable_coe hSmeas).comp_aemeasurable hmeasμ)
      (lintegral_ballOccupation_unitBall_lt_top hd hS n).ne
  have hdom : Integrable
      (fun ω => (2 : ℝ) ^ p * (ballOccupation W Y n ω S).toReal) P :=
    hmass_int.const_mul _
  refine hdom.mono' hg ?_
  filter_upwards [hbig] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (uniformCost_nonneg p hermes_euclid_nonneg S _)]
  exact hermes_uniformCost_unitBall_le (d := d) hp hω

lemma hermes_capacity_pos {d : ℕ} (hd : 3 ≤ d) : 0 < ballCapacity d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold ballCapacity
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by linarith))

lemma hermes_unitBall_subset_cube (d : ℕ) :
    unitBall d ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1) := by
  intro x hx j _
  have habs : |x j| < 1 := lt_of_le_of_lt (abs_coord_le_euclideanNorm x j) hx
  rw [Set.mem_Icc]
  exact abs_le.mp habs.le

lemma hermes_euclid_continuous_pair {d : ℕ} :
    Continuous (fun z : Vec d × Vec d => hermesDist z.1 z.2) := by
  dsimp only [hermesDist]
  exact continuous_euclideanNorm.comp (continuous_fst.sub continuous_snd)

lemma floor_sample {d : ℕ} {p : ℝ} (hd : 3 ≤ d) (hp : 0 < p)
    {a0 H α c : ℝ} (ha0 : 0 < a0) (haE : ENNReal.ofReal a0 = aE d)
    (hH1 : 1 ≤ H) (hαpos : 0 < α) (hαle1 : α ≤ 1)
    (hαH : (d : ℝ) * α * H ≤ a0 / 4) (hcpos : 0 < c)
    (hHH : ENNReal.ofReal (a0 / 2) ≤ gFun d H)
    (hgrid : ∀ {n : ℕ}, 1 ≤ n → 1 ≤ lengthAt d ((n : ℝ) / ballCapacity d) →
      (n : ℝ) * ((⌊H / (α * (c / lengthAt d ((n : ℝ) / ballCapacity d)) ^ 2)⌋₊ : ℝ) + 1) *
        (4 * (c / lengthAt d ((n : ℝ) / ballCapacity d))) ^ d ≤
        (volume (unitBall d)).toReal / 8)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : Motion d Ω} {Y : ℕ → Ω → Vec d}
    (hS : BrownianSample P W Y (ballInitial d)) :
    ∀ᶠ n : ℕ in atTop,
      (c ^ p * ballCapacity d / (8 * (volume (unitBall d)).toReal)) *
          ((∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P) / (n : ℝ)) ≤
        (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation W Y n ω) ∂P) /
          (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal) := by
  have _ : 1 ≤ H := hH1
  have _ : α ≤ 1 := hαle1
  let S : Set (Vec d) := unitBall d
  let V : ℝ := (volume (unitBall d)).toReal
  let a0' : ℝ := a0
  have hcap := hermes_capacity_pos hd
  have hVpos : 0 < V := ENNReal.toReal_pos (hermes_volume_unitBall_pos d).ne'
    (volume_unitBall_ne_top d)
  have hGmeas : Measurable ((unitBall d).indicator (1 : Vec d → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_unitBall d)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (ballCapacity d)), eventually_gt_atTop (0 : ℕ)] with n hn hnat
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnreal_pos : 0 < (n : ℝ) := lt_of_lt_of_le hcap hn
  have hnreal_ne : (n : ℝ) ≠ 0 := hnreal_pos.ne'
  have hdivpos : 0 < (n : ℝ) / ballCapacity d := div_pos hnreal_pos hcap
  let L : ℝ := lengthAt d ((n : ℝ) / ballCapacity d)
  have hL1 : 1 ≤ L := Real.one_le_rpow ((one_le_div hcap).mpr hn)
    (one_div_nonneg.mpr (by linarith))
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let r : ℝ := c / L
  have hrpos : 0 < r := div_pos hcpos hLpos
  have hpath : ∀ i : ℕ, (∫⁻ t in Set.Icc (0 : ℝ) H,
      ∫⁻ ω, (unitBall d).indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P) =
      gFun d H := by
    intro i
    calc
      (∫⁻ t in Set.Icc (0 : ℝ) H,
          ∫⁻ ω, (unitBall d).indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P)
          = ∫⁻ t in Set.Icc (0 : ℝ) H,
              ∫⁻ y : Vec d, heatOp t.toNNReal ((unitBall d).indicator 1) y
                ∂(ballInitial d) := by
            refine setLIntegral_congr_fun measurableSet_Icc fun t _ht => ?_
            exact lintegral_path_eval hS i t hGmeas
      _ = gFun d H := rfl
  have hh : ∀ i : ℕ, ENNReal.ofReal (a0 / 2) ≤ ∫⁻ t in Set.Icc (0 : ℝ) H,
      ∫⁻ ω, (unitBall d).indicator (1 : Vec d → ℝ≥0∞) (path W Y i ω t) ∂P := by
    intro i
    rw [hpath i]
    exact hHH
  have hcapt := hermes_ball_capture (d := d) (H := H) (V := a0) (r := r) (α := α)
    hS hrpos hαpos (le_of_lt ha0) hh hαH n
  have hBcap := hermes_ballCatch_le (d := d) (H := H) (r := r) (α := α) hS hrpos hαpos n
  have hfin_ae := ae_ballOccupation_unitBall_ne_top hd hS n
  have hg := hgrid (n := n) (by omega) hL1
  have hpoint : ∀ᵐ ω ∂P,
      ENNReal.ofReal (r ^ p) * hermesBallCatch W Y n r α H ω ≤
        ENNReal.ofReal (uniformCost p hermesDist (unitBall d) (ballOccupation W Y n ω)) +
        ENNReal.ofReal (r ^ p) * (ballOccupation W Y n ω (unitBall d) / 8) := by
    filter_upwards [hBcap, hfin_ae] with ω hcω hfinω
    have hforest_vol := (plainTubes (unitBall d)).forest_count
      (X := hermesTracks W Y ω) (n := n) (H := H) (δ := α * r ^ 2) hrpos hg
    have hlc := lower_cost
      (K := Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1)
      (S := unitBall d) (μ := ballOccupation W Y n ω)
      (dist := hermesDist) (p := p) (r := r)
      (A := (plainTubes (unitBall d)).forest (hermesTracks W Y ω) n H (α * r ^ 2) r)
      (B := (plainTubes (unitBall d)).forest (hermesTracks W Y ω) n H (α * r ^ 2) (2 * r))
      (isCompact_univ_pi fun _ => isCompact_Icc) (measurableSet_unitBall d)
      (hermes_unitBall_subset_cube d) (hermes_volume_unitBall_pos d).ne' hfinω hp hrpos
      hermes_euclid_continuous_pair hermes_euclid_nonneg
      (Tubes.measurable_forest (plainTubes (unitBall d)) (X := hermesTracks W Y ω)
        (n := n) (H := H) (δ := α * r ^ 2) (u := r))
      (Tubes.measurable_forest (plainTubes (unitBall d)) (X := hermesTracks W Y ω)
        (n := n) (H := H) (δ := α * r ^ 2) (u := 2 * r))
      hforest_vol (by
        intro x y hx hy hxA hdist
        exact (plainTubes (unitBall d)).forest_enlarge (X := hermesTracks W Y ω)
          (n := n) (H := H) (r := r) (δ := α * r ^ 2) x y hx hy hxA hdist)
    have h1 : ENNReal.ofReal (r ^ p) * hermesBallCatch W Y n r α H ω ≤
        ENNReal.ofReal (r ^ p) *
          ((ballOccupation W Y n ω).restrict (unitBall d)
            ((plainTubes (unitBall d)).forest (hermesTracks W Y ω) n H (α * r ^ 2) r)) := by
      gcongr
    exact h1.trans hlc
  have hlinmono := lintegral_mono_ae hpoint
  have hcapt' : ENNReal.ofReal ((n : ℝ) * a0 / 4) ≤
      ∫⁻ ω, hermesBallCatch W Y n r α H ω ∂P := by
    have hring : (n : ℝ) * a0 / 4 = (n : ℝ) * (a0 / 4) := by ring
    rw [hring]
    exact hcapt
  have hleft : ENNReal.ofReal (r ^ p * ((n : ℝ) * a0 / 4)) ≤
      ∫⁻ ω, ENNReal.ofReal (r ^ p) * hermesBallCatch W Y n r α H ω ∂P := by
    calc
      ENNReal.ofReal (r ^ p * ((n : ℝ) * a0 / 4)) =
          ENNReal.ofReal (r ^ p) * ENNReal.ofReal ((n : ℝ) * a0 / 4) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hrpos.le _)]
      _ ≤ ENNReal.ofReal (r ^ p) *
            (∫⁻ ω, hermesBallCatch W Y n r α H ω ∂P) := by
            simpa only [mul_comm] using mul_le_mul_left hcapt' (ENNReal.ofReal (r ^ p))
      _ = ∫⁻ ω, ENNReal.ofReal (r ^ p) * hermesBallCatch W Y n r α H ω ∂P := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hcost_int := hermes_integrable_uniformCost (d := d) hd hp hS n
  have hcost_nonneg : 0 ≤ ∫ ω, uniformCost p hermesDist (unitBall d)
      (ballOccupation W Y n ω) ∂P :=
    integral_nonneg fun ω => uniformCost_nonneg p hermes_euclid_nonneg (unitBall d) _
  have hof0 : ENNReal.ofReal a0 = aE d := haE
  have hlin_mass : ∫⁻ ω, ballOccupation W Y n ω (unitBall d) ∂P =
      ENNReal.ofReal ((n : ℝ) * a0) := by
    rw [ballOccupation_mass_lintegral_eq hS n, ← hof0, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  have hdivmass : ∫⁻ ω, ballOccupation W Y n ω (unitBall d) / 8 ∂P =
      ENNReal.ofReal (((n : ℝ) * a0) / 8) := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by norm_num), hlin_mass]
    rw [ENNReal.ofReal_mul' (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 8))]
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  have hright : (∫⁻ ω,
      ENNReal.ofReal (uniformCost p hermesDist (unitBall d) (ballOccupation W Y n ω)) +
      ENNReal.ofReal (r ^ p) * (ballOccupation W Y n ω (unitBall d) / 8) ∂P) =
      ENNReal.ofReal (∫ ω, uniformCost p hermesDist (unitBall d)
        (ballOccupation W Y n ω) ∂P) +
      ENNReal.ofReal (r ^ p) * ENNReal.ofReal (((n : ℝ) * a0) / 8) := by
    rw [lintegral_add_left' hcost_int.aemeasurable.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hcost_int
        (Eventually.of_forall fun ω =>
          uniformCost_nonneg p hermes_euclid_nonneg (unitBall d) _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hdivmass]
  have hcomb := (hleft.trans hlinmono).trans_eq hright
  have hterm_nonneg : 0 ≤ r ^ p * ((n : ℝ) * a0 / 8) := by
    have := Real.rpow_nonneg hrpos.le p
    positivity
  have hof_comb : ENNReal.ofReal (r ^ p * ((n : ℝ) * a0 / 4)) ≤
      ENNReal.ofReal ((∫ ω, uniformCost p hermesDist (unitBall d)
        (ballOccupation W Y n ω) ∂P) + r ^ p * ((n : ℝ) * a0 / 8)) := by
    have hR : ENNReal.ofReal ((∫ ω, uniformCost p hermesDist (unitBall d)
        (ballOccupation W Y n ω) ∂P) + r ^ p * ((n : ℝ) * a0 / 8)) =
        ENNReal.ofReal (∫ ω, uniformCost p hermesDist (unitBall d)
          (ballOccupation W Y n ω) ∂P) +
          ENNReal.ofReal (r ^ p) * ENNReal.ofReal ((n : ℝ) * a0 / 8) := by
      rw [ENNReal.ofReal_add hcost_nonneg hterm_nonneg, ENNReal.ofReal_mul
        (Real.rpow_nonneg hrpos.le p)]
    rw [hR]
    exact hcomb
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg hcost_nonneg hterm_nonneg)).mp hof_comb
  have hcost_floor : r ^ p * ((n : ℝ) * a0 / 8) ≤
      ∫ ω, uniformCost p hermesDist (unitBall d) (ballOccupation W Y n ω) ∂P := by
    linarith
  -- final algebra
  have hpowL : L ^ (d - 2) = (n : ℝ) / ballCapacity d :=
    hermes_lengthAt_pow_sub_two hd hdivpos
  have hLp : L ^ p = ((n : ℝ) / ballCapacity d) ^ (p / ((d : ℝ) - 2)) := by
    dsimp only [L]
    unfold lengthAt
    rw [← Real.rpow_mul hdivpos.le]
    congr 1
    field_simp
  have hrp : r ^ p = c ^ p / ((n : ℝ) / ballCapacity d) ^ (p / ((d : ℝ) - 2)) := by
    dsimp only [r]
    rw [Real.div_rpow hcpos.le hLpos.le, hLp]
  have hexp : ((n : ℝ) / ballCapacity d) ^ exponent d p =
      ((n : ℝ) / ballCapacity d) /
        ((n : ℝ) / ballCapacity d) ^ (p / ((d : ℝ) - 2)) := by
    unfold exponent
    rw [show 1 - p / ((d : ℝ) - 2) = 1 + (-(p / ((d : ℝ) - 2))) by ring,
      Real.rpow_add hdivpos, Real.rpow_one, Real.rpow_neg hdivpos.le]
    simp only [div_eq_mul_inv]
  have hscaled : r ^ p * ((n : ℝ) * a0 / 8) =
      c ^ p * ballCapacity d * a0 / 8 *
        (((n : ℝ) / ballCapacity d) ^ exponent d p) := by
    rw [hrp, hexp]
    field_simp [hcap.ne', hdivpos.ne', (Real.rpow_pos_of_pos hdivpos _).ne']
  have hIne : (c ^ p * ballCapacity d / (8 * V)) *
        ((∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P) / (n : ℝ)) ≤
      (∫ ω, uniformCost p hermesDist (unitBall d) (ballOccupation W Y n ω) ∂P) /
        (((n : ℝ) / ballCapacity d) ^ exponent d p * V) := by
    have hmass_int := ballOccupation_mass_integral_eq hd hS n
    have htoReal : (aE d).toReal = a0 := by
      rw [← haE, ENNReal.toReal_ofReal (le_of_lt ha0)]
    have hleft_eq : (∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P) / (n : ℝ) =
        a0 := by
      rw [hmass_int, htoReal]
      field_simp [hnreal_ne]
    rw [hleft_eq]
    have hdenpos : 0 < ((n : ℝ) / ballCapacity d) ^ exponent d p * V := by
      have hpowpos : 0 < ((n : ℝ) / ballCapacity d) ^ exponent d p :=
        Real.rpow_pos_of_pos hdivpos _
      exact mul_pos hpowpos hVpos
    rw [le_div_iff₀ hdenpos]
    have := hcost_floor.trans_eq rfl
    calc
      (c ^ p * ballCapacity d / (8 * V)) * a0 *
          (((n : ℝ) / ballCapacity d) ^ exponent d p * V)
          = (c ^ p * ballCapacity d * a0 / 8) *
              (((n : ℝ) / ballCapacity d) ^ exponent d p) := by
            field_simp [hVpos.ne']
      _ = r ^ p * ((n : ℝ) * a0 / 8) := hscaled.symm
      _ ≤ _ := hcost_floor
  have hD : hermesDist (d := d) = (fun x y : Vec d => euclideanNorm (x - y)) := rfl
  rw [hD] at hIne
  simpa [S, V, a0'] using hIne

theorem hermes_H2 : TargetH2 := by
  intro d p hp hd
  have hd3 : 3 ≤ d := by
    rcases hd with ⟨h, _⟩ | h
    · omega
    · omega
  have hcap := hermes_capacity_pos hd3
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let a0 : ℝ := (aE d).toReal
  have haE : ENNReal.ofReal a0 = aE d := ENNReal.ofReal_toReal (aE_lt_top hd3).ne
  have hVpos : 0 < (volume (unitBall d)).toReal :=
    ENNReal.toReal_pos (hermes_volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)
  by_cases ha : 0 < a0
  · obtain ⟨H, hH1, hHH⟩ := exists_capture_horizon hd3 ha
    have hHpos : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH1
    let α : ℝ := min 1 (a0 / (8 * (d : ℝ) * H))
    have hαpos : 0 < α := by
      dsimp only [α]
      refine lt_min zero_lt_one ?_
      refine div_pos ha ?_
      exact mul_pos (mul_pos (by norm_num) hdpos) hHpos
    have hαle1 : α ≤ 1 := min_le_left _ _
    have hαle : α ≤ a0 / (8 * (d : ℝ) * H) := min_le_right _ _
    have hαH : (d : ℝ) * α * H ≤ a0 / 4 := by
      have h1 : (d : ℝ) * α ≤ (d : ℝ) * (a0 / (8 * (d : ℝ) * H)) :=
        mul_le_mul_of_nonneg_left hαle hdpos.le
      have h2 : (d : ℝ) * α * H ≤ (d : ℝ) * (a0 / (8 * (d : ℝ) * H)) * H :=
        mul_le_mul_of_nonneg_right h1 hHpos.le
      have hsimp : (d : ℝ) * (a0 / (8 * (d : ℝ) * H)) * H = a0 / 8 := by
        field_simp [hdpos.ne', hHpos.ne']
      rw [hsimp] at h2
      linarith
    let C : ℝ := ballCapacity d * H
    have hCpos : 0 < C := mul_pos hcap hHpos
    obtain ⟨c, hcpos, hgrid0⟩ := hermes_grid_size hd3 hαpos hCpos hVpos
    have hgrid : ∀ {n : ℕ}, 1 ≤ n → 1 ≤ lengthAt d ((n : ℝ) / ballCapacity d) →
        (n : ℝ) * ((⌊H / (α * (c / lengthAt d ((n : ℝ) / ballCapacity d)) ^ 2)⌋₊ : ℝ) + 1) *
          (4 * (c / lengthAt d ((n : ℝ) / ballCapacity d))) ^ d ≤
          (volume (unitBall d)).toReal / 8 := by
      intro n hn1 hL1
      refine hgrid0 (L := lengthAt d ((n : ℝ) / ballCapacity d)) (H := H) hL1 hH1 ?_
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hdivpos : 0 < (n : ℝ) / ballCapacity d := div_pos hnpos hcap
      rw [hermes_lengthAt_pow_sub_two hd3 hdivpos]
      dsimp only [C]
      rw [show ballCapacity d * H * ((n : ℝ) / ballCapacity d) = (n : ℝ) * H by
        field_simp [hcap.ne']]
    have hkpos : 0 < c ^ p * ballCapacity d / (8 * (volume (unitBall d)).toReal) := by
      have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hcpos p
      exact div_pos (mul_pos hcp hcap) (mul_pos (by norm_num) hVpos)
    refine ⟨c ^ p * ballCapacity d / (8 * (volume (unitBall d)).toReal), hkpos, ?_⟩
    intro Ω _ P _ W Y hs
    exact floor_sample (d := d) (p := p) hd3 hp ha haE hH1 hαpos hαle1 hαH
      hcpos hHH hgrid (Ω := Ω) (P := P) (W := W) (Y := Y) hs
  · have hzero : a0 = 0 := le_antisymm (le_of_not_gt ha) ENNReal.toReal_nonneg
    refine ⟨1, one_pos, ?_⟩
    intro Ω _ P _ W Y hs
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hleft : (∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P) /
        (n : ℝ) = 0 := by
      have hto : (aE d).toReal = a0 := rfl
      rw [ballOccupation_mass_integral_eq hd3 hs n, hto, hzero, mul_zero, zero_div]
    have hright_nonneg : 0 ≤
        (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
          (ballOccupation W Y n ω) ∂P) /
          (((n : ℝ) / ballCapacity d) ^ exponent d p *
            (volume (unitBall d)).toReal) := by
      refine div_nonneg ?_ ?_
      · exact integral_nonneg fun ω => uniformCost_nonneg p
          (fun x y => euclideanNorm_nonneg (x - y)) (unitBall d) _
      · exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) hcap.le) _)
          ENNReal.toReal_nonneg
    rw [one_mul, hleft]
    exact hright_nonneg

end
end HermesFloor

open SharpTorus MeasureTheory OMA.S_arxiv_2307_10325

theorem OMA.solution : OMA.R_arxiv_2307_10325_R1_H1_R1.H2 := HermesFloor.hermes_H2
