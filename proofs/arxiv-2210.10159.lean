import OMAStatements.S_arxiv_2210_10159
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators NNReal ENNReal

namespace DisproofArxiv221010159

open OMA.S_arxiv_2210_10159

noncomputable section

local instance : MeasurableSpace SnakePath := borel SnakePath
local instance : BorelSpace SnakePath := ⟨rfl⟩

/-- A probability measure `μ` on `SnakePath` has centered Gaussian finite-dimensional
characteristic functions with covariance kernel `K`. -/
def IsCenteredGaussianPath (μ : Measure SnakePath)
    (K : SnakeTime → SnakeTime → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  ∀ (k : ℕ) (time : Fin k → SnakeTime) (coef : Fin k → ℝ),
    (∫ h, Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ)) ∂μ) =
    Complex.exp (↑(- (∑ i, ∑ j, coef i * coef j * K (time i) (time j)) / 2) : ℂ)

/-- Rational times in `[0, 1]`. -/
def RatSnakeTime : Type := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}

instance : Countable RatSnakeTime := Subtype.countable

def RatSnakeTime.toSnakeTime (q : RatSnakeTime) : SnakeTime :=
  ⟨(q.1 : ℝ), q.2⟩

lemma denseRange_ratSnakeTime : DenseRange RatSnakeTime.toSnakeTime := by
  intro x
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show max (0 : ℝ) ((x : ℝ) - ε) < min 1 ((x : ℝ) + ε) by
      have hx0 : (0 : ℝ) ≤ x := x.2.1
      have hx1 : (x : ℝ) ≤ 1 := x.2.2
      simp only [lt_min_iff, max_lt_iff]
      constructor <;> constructor <;> linarith)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans (le_max_left _ _) (le_of_lt hq1)
  have hq1' : (q : ℝ) ≤ 1 := le_trans (le_of_lt hq2) (min_le_left _ _)
  refine ⟨⟨q, hq0, hq1'⟩, ?_⟩
  change |((x : ℝ) - (q : ℝ))| < ε
  rw [abs_lt]
  have h1 : (x : ℝ) - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
  have h2 : (q : ℝ) < (x : ℝ) + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
  constructor <;> linarith

lemma continuous_exp_linComb {k : ℕ} (time : Fin k → SnakeTime) (coef : Fin k → ℝ) :
    Continuous (fun h : SnakePath => Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ))) := by
  have hlin : Continuous (fun h : SnakePath => ∑ i, coef i * h (time i)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval_const (time i))
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlin))

/-- Evaluation of a `SnakePath` at a finite tuple of points, valued in `EuclideanSpace ℝ (Fin k)`. -/
def evalFin {k : ℕ} (time : Fin k → SnakeTime) (h : SnakePath) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i => h (time i))

lemma continuous_evalFin {k : ℕ} (time : Fin k → SnakeTime) :
    Continuous (evalFin time) := by
  unfold evalFin
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    (continuous_pi fun i => continuous_eval_const (time i))

lemma measurable_evalFin {k : ℕ} (time : Fin k → SnakeTime) :
    Measurable (evalFin time) :=
  (continuous_evalFin time).measurable

/-- Two finite Borel measures on `SnakePath` with the same finite-dimensional characteristic
functions are equal. -/
lemma snakePath_measure_ext_of_charFun {μ ν : Measure SnakePath}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ (k : ℕ) (time : Fin k → SnakeTime) (coef : Fin k → ℝ),
      (∫ h, Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ)) ∂μ) =
      (∫ h, Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ)) ∂ν)) :
    μ = ν := by
  have hfin : ∀ (k : ℕ) (time : Fin k → SnakeTime),
      μ.map (evalFin time) = ν.map (evalFin time) := by
    intro k time
    have : IsFiniteMeasure (μ.map (evalFin time)) := Measure.isFiniteMeasure_map μ _
    have : IsFiniteMeasure (ν.map (evalFin time)) := Measure.isFiniteMeasure_map ν _
    refine Measure.ext_of_charFun (funext fun x => ?_)
    rw [charFun_apply, charFun_apply,
      integral_map (measurable_evalFin time).aemeasurable (by fun_prop),
      integral_map (measurable_evalFin time).aemeasurable (by fun_prop)]
    have hinner : ∀ h : SnakePath,
        Complex.exp (↑(@inner ℝ (EuclideanSpace ℝ (Fin k)) _ (evalFin time h) x) * Complex.I) =
        Complex.exp (Complex.I * (↑(∑ i : Fin k, x i * h (time i)) : ℂ)) := by
      intro h
      congr 1
      rw [mul_comm]
      have : @inner ℝ (EuclideanSpace ℝ (Fin k)) _ (evalFin time h) x =
          ∑ i : Fin k, x i * h (time i) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [evalFin]
      rw [this]
    simp_rw [hinner]
    exact hchar k time (fun i => x i)
  let C : Set (Set SnakePath) :=
    {S | ∃ (k : ℕ) (time : Fin k → SnakeTime) (A : Set (EuclideanSpace ℝ (Fin k))),
      MeasurableSet A ∧ S = evalFin time ⁻¹' A}
  have hpi : IsPiSystem C := by
    rintro S₁ ⟨k₁, t₁, A₁, hA₁, rfl⟩ S₂ ⟨k₂, t₂, A₂, hA₂, rfl⟩ _
    refine ⟨k₁ + k₂, Fin.append t₁ t₂,
      {v | WithLp.toLp 2 (fun i : Fin k₁ => v (Fin.castAdd k₂ i)) ∈ A₁ ∧
           WithLp.toLp 2 (fun j : Fin k₂ => v (Fin.natAdd k₁ j)) ∈ A₂},
      ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · exact hA₁.preimage ((PiLp.continuous_toLp 2 (fun _ : Fin k₁ => ℝ)).comp
          (continuous_pi fun i => PiLp.continuous_apply 2 _ _)).measurable
      · exact hA₂.preimage ((PiLp.continuous_toLp 2 (fun _ : Fin k₂ => ℝ)).comp
          (continuous_pi fun j => PiLp.continuous_apply 2 _ _)).measurable
    · ext h
      simp [evalFin, Fin.append_left, Fin.append_right]
  have hgen : (inferInstance : MeasurableSpace SnakePath) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · rw [BorelSpace.measurable_eq (α := SnakePath)]
      refine MeasurableSpace.generateFrom_le fun U hU => ?_
      have hUopen : IsOpen U := hU
      have hcov : ∃ (S : Set (SnakePath × ℝ)), S.Countable ∧
          (∀ p ∈ S, 0 ≤ p.2) ∧ U = ⋃ p ∈ S, Metric.closedBall p.1 p.2 := by
        obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense SnakePath
        let S : Set (SnakePath × ℝ) :=
          {p | p.1 ∈ D ∧ (∃ q : ℚ, p.2 = q ∧ 0 < q) ∧ Metric.closedBall p.1 p.2 ⊆ U}
        refine ⟨S, ?_, ?_, ?_⟩
        · have hsub : S ⊆ D ×ˢ (Set.range (fun q : ℚ => (q : ℝ))) := by
            rintro ⟨x, r⟩ ⟨hx, ⟨q, rfl, _⟩, _⟩
            exact ⟨hx, q, rfl⟩
          exact (hDc.prod (Set.countable_range _)).mono hsub
        · rintro ⟨x, r⟩ ⟨_, ⟨q, rfl, hq⟩, _⟩
          change (0 : ℝ) ≤ (q : ℝ)
          exact le_of_lt (by exact_mod_cast hq)
        · ext x
          simp only [Set.mem_iUnion]
          constructor
          · intro hx
            obtain ⟨r, hrpos, hrU⟩ := Metric.isOpen_iff.mp hUopen x hx
            obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (by linarith : (0 : ℝ) < r / 3)
            obtain ⟨d, hdx, hdD⟩ := Metric.dense_iff.mp hDd x (q : ℝ) (by exact_mod_cast hq0)
            rw [Metric.mem_ball] at hdx
            refine ⟨(d, q), ⟨hdD, ⟨q, rfl, by exact_mod_cast hq0⟩, ?_⟩, ?_⟩
            · intro y hy
              apply hrU
              rw [Metric.mem_ball]
              calc dist y x ≤ dist y d + dist d x := dist_triangle y d x
                _ ≤ q + q := by linarith [Metric.mem_closedBall.mp hy, dist_comm d x ▸ hdx]
                _ < r := by linarith
            · rw [Metric.mem_closedBall, dist_comm]
              exact le_of_lt hdx
          · rintro ⟨⟨d, r⟩, ⟨_, _, hsub⟩, hx⟩
            exact hsub hx
      obtain ⟨S, hSc, hSnn, rfl⟩ := hcov
      refine MeasurableSet.biUnion hSc fun p hp => ?_
      have hball : Metric.closedBall p.1 p.2 =
          ⋂ q : RatSnakeTime, {h : SnakePath | |h q.toSnakeTime - p.1 q.toSnakeTime| ≤ p.2} := by
        ext h
        simp only [Metric.mem_closedBall, Set.mem_iInter, Set.mem_ofPred_eq]
        rw [ContinuousMap.dist_le (hSnn p hp)]
        constructor
        · intro hle q
          exact hle q.toSnakeTime
        · intro hq t
          have hcl : IsClosed {u : SnakeTime | dist (h u) (p.1 u) ≤ p.2} :=
            isClosed_le (h.continuous.dist p.1.continuous) continuous_const
          have hmem : t ∈ closure (Set.range RatSnakeTime.toSnakeTime) :=
            denseRange_ratSnakeTime t
          have hsub : Set.range RatSnakeTime.toSnakeTime ⊆ {u : SnakeTime | dist (h u) (p.1 u) ≤ p.2} := by
            rintro _ ⟨q, rfl⟩
            exact hq q
          exact hcl.closure_subset_iff.mpr hsub hmem
      rw [hball]
      refine MeasurableSet.iInter fun q => MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨1, fun _ => q.toSnakeTime,
        {v : EuclideanSpace ℝ (Fin 1) | |v 0 - p.1 q.toSnakeTime| ≤ p.2}, ?_, ?_⟩
      · exact isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).sub
          continuous_const).abs continuous_const |>.measurableSet
      · ext h
        simp [evalFin]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro S ⟨k, time, A, hA, rfl⟩
      exact hA.preimage (measurable_evalFin time)
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ => (Set.univ : Set SnakePath)) hgen hpi
    (Set.iUnion_const _) ?_ (by intro _; exact measure_ne_top μ _) ?_
  · intro _
    exact ⟨0, Fin.elim0, Set.univ, MeasurableSet.univ, rfl⟩
  · rintro S ⟨k, time, A, hA, rfl⟩
    have := congr_arg (fun m => m A) (hfin k time)
    rwa [Measure.map_apply (measurable_evalFin time) hA,
         Measure.map_apply (measurable_evalFin time) hA] at this

/-- Every centered Gaussian measure on `SnakePath` assigns positive mass to `Metric.ball 0 r`. -/
lemma centered_gaussian_ball_zero_pos {μ : Measure SnakePath} {K : SnakeTime → SnakeTime → ℝ}
    (hμ : IsCenteredGaussianPath μ K) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.ball 0 r) := by
  have : IsProbabilityMeasure μ := hμ.1
  let φ : SnakePath × SnakePath → SnakePath :=
    fun p => ((Real.sqrt 2)⁻¹ : ℝ) • (p.1 - p.2)
  have hφ_cont : Continuous φ := by
    change Continuous (fun p : SnakePath × SnakePath => ((Real.sqrt 2)⁻¹ : ℝ) • (p.1 - p.2))
    fun_prop
  let ν : Measure SnakePath := (μ.prod μ).map φ
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hφ_cont.measurable.aemeasurable
  have hν_eq : ν = μ := by
    refine snakePath_measure_ext_of_charFun fun k time coef => ?_
    rw [integral_map hφ_cont.measurable.aemeasurable
        (continuous_exp_linComb time coef).aestronglyMeasurable]
    let f1 : SnakePath → ℂ := fun h =>
      Complex.exp (Complex.I * (↑(∑ i, ((Real.sqrt 2)⁻¹ * coef i) * h (time i)) : ℂ))
    let f2 : SnakePath → ℂ := fun h =>
      Complex.exp (Complex.I * (↑(∑ i, (-(Real.sqrt 2)⁻¹ * coef i) * h (time i)) : ℂ))
    have hsplit : ∀ p : SnakePath × SnakePath,
        Complex.exp (Complex.I * (↑(∑ i, coef i * φ p (time i)) : ℂ)) = f1 p.1 * f2 p.2 := by
      intro p
      dsimp only [f1, f2]
      rw [← Complex.exp_add]
      congr 1
      have : (∑ i, coef i * φ p (time i)) =
          (∑ i, ((Real.sqrt 2)⁻¹ * coef i) * p.1 (time i)) +
          (∑ i, (-(Real.sqrt 2)⁻¹ * coef i) * p.2 (time i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [φ, ContinuousMap.coe_smul, ContinuousMap.coe_sub, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul]
        ring
      rw [this]
      push_cast
      ring
    simp_rw [hsplit]
    rw [MeasureTheory.integral_prod_mul f1 f2]
    dsimp only [f1, f2]
    rw [hμ.2 k time (fun i => (Real.sqrt 2)⁻¹ * coef i),
        hμ.2 k time (fun i => -(Real.sqrt 2)⁻¹ * coef i), hμ.2 k time coef, ← Complex.exp_add]
    congr 1
    have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsum1 : (∑ i, ∑ j, ((Real.sqrt 2)⁻¹ * coef i) * ((Real.sqrt 2)⁻¹ * coef j) *
        K (time i) (time j)) =
        (1 / 2 : ℝ) * (∑ i, ∑ j, coef i * coef j * K (time i) (time j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((Real.sqrt 2)⁻¹ * coef i) * ((Real.sqrt 2)⁻¹ * coef j) =
          ((Real.sqrt 2)⁻¹) ^ 2 * (coef i * coef j) := by ring
      rw [this, hsq]
      ring
    have hsum2 : (∑ i, ∑ j, (-(Real.sqrt 2)⁻¹ * coef i) * (-(Real.sqrt 2)⁻¹ * coef j) *
        K (time i) (time j)) =
        (1 / 2 : ℝ) * (∑ i, ∑ j, coef i * coef j * K (time i) (time j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (-(Real.sqrt 2)⁻¹ * coef i) * (-(Real.sqrt 2)⁻¹ * coef j) =
          ((Real.sqrt 2)⁻¹) ^ 2 * (coef i * coef j) := by ring
      rw [this, hsq]
      ring
    rw [hsum1, hsum2]
    push_cast
    ring
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense SnakePath
  have hcov : (Set.univ : Set SnakePath) = ⋃ d ∈ D, Metric.ball d (r / 2) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨d, hdx, hdD⟩ := Metric.dense_iff.mp hDd x (r / 2) (by linarith)
    rw [Metric.mem_ball] at hdx
    exact ⟨d, hdD, by rwa [Metric.mem_ball, dist_comm]⟩
  have hpos_ex : ∃ d ∈ D, 0 < μ (Metric.ball d (r / 2)) := by
    by_contra h
    push Not at h
    have h0 : μ Set.univ = 0 := by
      rw [hcov]
      exact measure_biUnion_null_iff hDc |>.mpr fun d hd => le_antisymm (h d hd) zero_le
    simp at h0
  obtain ⟨x₀, _, hx₀⟩ := hpos_ex
  have hsub : Metric.ball x₀ (r / 2) ×ˢ Metric.ball x₀ (r / 2) ⊆ φ ⁻¹' Metric.ball 0 r := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, φ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hxy : ‖x - y‖ < r := by
      rw [← dist_eq_norm]
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
        _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hx)
            (by rw [dist_comm]; exact Metric.mem_ball.mp hy)
        _ = r := by ring
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt
    nlinarith [norm_nonneg (x - y)]
  calc (0 : ℝ≥0∞)
      < μ (Metric.ball x₀ (r / 2)) * μ (Metric.ball x₀ (r / 2)) :=
        ENNReal.mul_pos hx₀.ne' hx₀.ne'
    _ = (μ.prod μ) (Metric.ball x₀ (r / 2) ×ˢ Metric.ball x₀ (r / 2)) :=
        (Measure.prod_prod _ _).symm
    _ ≤ (μ.prod μ) (φ ⁻¹' Metric.ball 0 r) := measure_mono hsub
    _ = ν (Metric.ball 0 r) := (Measure.map_apply hφ_cont.measurable Metric.isOpen_ball.measurableSet).symm
    _ = μ (Metric.ball 0 r) := by rw [hν_eq]

/-- Quadratic form of a centered Gaussian covariance kernel is nonnegative. -/
lemma centered_gaussian_quad_nonneg {μ : Measure SnakePath} {K : SnakeTime → SnakeTime → ℝ}
    (hμ : IsCenteredGaussianPath μ K) (k : ℕ) (time : Fin k → SnakeTime) (coef : Fin k → ℝ) :
    0 ≤ ∑ i, ∑ j, coef i * coef j * K (time i) (time j) := by
  have : IsProbabilityMeasure μ := hμ.1
  have h1 : ‖∫ h, Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ)) ∂μ‖ ≤ 1 := by
    calc ‖∫ h, Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ)) ∂μ‖
        ≤ ∫ h, ‖Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ _h, (1 : ℝ) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
          dsimp only
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      _ = 1 := by simp
  rw [hμ.2 k time coef] at h1
  have hnorm : ‖Complex.exp (↑(- (∑ i, ∑ j, coef i * coef j * K (time i) (time j)) / 2) : ℂ)‖ =
      Real.exp (- (∑ i, ∑ j, coef i * coef j * K (time i) (time j)) / 2) := by
    rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hnorm, Real.exp_le_one_iff] at h1
  linarith

/-- Finite-dimensional Cameron–Martin shift: any centered Gaussian measure on `SnakePath`
assigns positive mass to `Metric.ball h₀ r` whenever `h₀` is a finite linear combination
of kernel sections `t ↦ K t (s j)`. -/
lemma centered_gaussian_cameron_martin_pos {μ : Measure SnakePath}
    {K : SnakeTime → SnakeTime → ℝ}
    (hμ : IsCenteredGaussianPath μ K)
    (hKsym : ∀ u v, K u v = K v u)
    {m : ℕ} (s : Fin m → SnakeTime) (a : Fin m → ℝ)
    (h₀ : SnakePath) (hh₀ : ∀ t : SnakeTime, h₀ t = ∑ j : Fin m, a j * K t (s j))
    {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.ball h₀ r) := by
  have : IsProbabilityMeasure μ := hμ.1
  let Z : SnakePath → ℝ := fun h => ∑ j : Fin m, a j * h (s j)
  have hZ_cont : Continuous Z :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_eval_const (s j))
  let vZ : ℝ := ∑ j : Fin m, ∑ l : Fin m, a j * a l * K (s j) (s l)
  have hvZ_nonneg : 0 ≤ vZ := centered_gaussian_quad_nonneg hμ m s a
  have hZ_law : μ.map Z = gaussianReal 0 vZ.toNNReal := by
    have : IsFiniteMeasure (μ.map Z) := Measure.isFiniteMeasure_map μ _
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map hZ_cont.measurable.aemeasurable (by fun_prop),
        charFun_gaussianReal]
    have hmul : ∀ h : SnakePath,
        Complex.exp ((t : ℂ) * (Z h : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (↑(∑ j : Fin m, (t * a j) * h (s j)) : ℂ)) := by
      intro h
      congr 1
      have : t * Z h = ∑ j : Fin m, (t * a j) * h (s j) := by
        dsimp only [Z]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [← Complex.ofReal_mul, this]
      ring
    simp_rw [hmul]
    rw [hμ.2 m s (fun j => t * a j)]
    congr 1
    have hquad : (∑ j : Fin m, ∑ l : Fin m, (t * a j) * (t * a l) * K (s j) (s l)) =
        t ^ 2 * vZ := by
      dsimp only [vZ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hquad]
    have hcoe : ((vZ.toNNReal : ℝ) : ℂ) = (vZ : ℂ) := by
      exact_mod_cast Real.coe_toNNReal vZ hvZ_nonneg
    rw [hcoe]
    push_cast
    ring
  let w : SnakePath → ℝ := fun h => Real.exp (Z h - vZ / 2)
  have hw_cont : Continuous w := Real.continuous_exp.comp (hZ_cont.sub continuous_const)
  have hw_int : Integrable w μ := by
    have h1 : Integrable (fun x : ℝ => Real.exp (1 * x)) (μ.map Z) := by
      rw [hZ_law]
      exact integrable_exp_mul_gaussianReal 1
    have h2 : Integrable (fun h => Real.exp (1 * Z h)) μ :=
      (integrable_map_measure h1.aestronglyMeasurable hZ_cont.measurable.aemeasurable).mp h1
    have h3 : w = fun h => Real.exp (-vZ / 2) * Real.exp (1 * Z h) := by
      ext h
      simp only [w, one_mul, ← Real.exp_add]
      ring_nf
    rw [h3]
    exact h2.const_mul _
  have hw_integral : ∫ h, w h ∂μ = 1 := by
    have h3 : w = fun h => Real.exp (-vZ / 2) * Real.exp (1 * Z h) := by
      ext h
      simp only [w, one_mul, ← Real.exp_add]
      ring_nf
    rw [h3, integral_const_mul]
    have hmgf := mgf_gaussianReal hZ_law 1
    simp only [mgf] at hmgf
    rw [hmgf, Real.coe_toNNReal vZ hvZ_nonneg]
    rw [← Real.exp_add]
    have : -vZ / 2 + (0 * 1 + vZ * 1 ^ 2 / 2) = 0 := by ring
    rw [this, Real.exp_zero]
  let ν : Measure SnakePath := μ.withDensity (fun h => ENNReal.ofReal (w h))
  have : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int (Filter.Eventually.of_forall fun h => le_of_lt (Real.exp_pos _))]
    rw [hw_integral, ENNReal.ofReal_one]
  have hshift_cont : Continuous (fun h : SnakePath => h + h₀) := continuous_id.add continuous_const
  have : IsProbabilityMeasure (μ.map (fun h : SnakePath => h + h₀)) :=
    Measure.isProbabilityMeasure_map hshift_cont.measurable.aemeasurable
  have hν_eq : ν = μ.map (fun h : SnakePath => h + h₀) := by
    refine snakePath_measure_ext_of_charFun fun k time coef => ?_
    dsimp only [ν]
    have hw_meas : Measurable (fun h => ENNReal.ofReal (w h)) :=
      ENNReal.continuous_ofReal.measurable.comp hw_cont.measurable
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        integral_map hshift_cont.measurable.aemeasurable
          (continuous_exp_linComb time coef).aestronglyMeasurable]
    let L : SnakePath → ℝ := fun h => ∑ i : Fin k, coef i * h (time i)
    let vL : ℝ := ∑ i : Fin k, ∑ j : Fin k, coef i * coef j * K (time i) (time j)
    let cLZ : ℝ := ∑ i : Fin k, ∑ j : Fin m, coef i * a j * K (time i) (s j)
    have hLh₀ : L h₀ = cLZ := by
      simp only [L, cLZ, hh₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hRHS : (∫ h, Complex.exp (Complex.I * (↑(∑ i, coef i * (h + h₀) (time i)) : ℂ)) ∂μ) =
        Complex.exp (Complex.I * (cLZ : ℂ) - (vL : ℂ) / 2) := by
      have hsplit : ∀ h : SnakePath,
          Complex.exp (Complex.I * (↑(∑ i, coef i * (h + h₀) (time i)) : ℂ)) =
          Complex.exp (Complex.I * (cLZ : ℂ)) *
          Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ)) := by
        intro h
        rw [← Complex.exp_add]
        congr 1
        have : (∑ i, coef i * (h + h₀) (time i)) = cLZ + ∑ i, coef i * h (time i) := by
          rw [← hLh₀]
          simp only [L, ContinuousMap.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_comm]
        rw [this]
        push_cast
        ring
      simp_rw [hsplit]
      rw [integral_const_mul, hμ.2 k time coef, ← Complex.exp_add]
      congr 1
      dsimp only [vL]
      push_cast
      ring
    rw [hRHS]
    have hLHS_rew : ∀ h : SnakePath,
        (ENNReal.ofReal (w h)).toReal • Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ)) =
        Complex.exp (Complex.I * (L h : ℂ)) * Complex.exp ((Z h - vZ / 2 : ℝ) : ℂ) := by
      intro h
      rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _)), Complex.real_smul, Complex.ofReal_exp]
      ring
    simp_rw [hLHS_rew]
    have hcomb_char : ∀ u v : ℝ,
        (∫ h, Complex.exp (Complex.I * (↑(u * L h + v * Z h) : ℂ)) ∂μ) =
        Complex.exp ((↑(-(u ^ 2 * vL + 2 * u * v * cLZ + v ^ 2 * vZ) / 2 : ℝ)) : ℂ) := by
      intro u v
      let time' : Fin (k + m) → SnakeTime := Fin.append time s
      let coef' : Fin (k + m) → ℝ := Fin.append (fun i => u * coef i) (fun j => v * a j)
      have hlin : ∀ h : SnakePath,
          u * L h + v * Z h = ∑ p : Fin (k + m), coef' p * h (time' p) := by
        intro h
        rw [Fin.sum_univ_add]
        simp only [time', coef', Fin.append_left, Fin.append_right, L, Z, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
      have hquad : (∑ p : Fin (k + m), ∑ q : Fin (k + m),
          coef' p * coef' q * K (time' p) (time' q)) =
          u ^ 2 * vL + 2 * u * v * cLZ + v ^ 2 * vZ := by
        rw [Fin.sum_univ_add]
        simp_rw [Fin.sum_univ_add]
        simp only [time', coef', Fin.append_left, Fin.append_right]
        have h11 : (∑ i : Fin k, ∑ j : Fin k, (u * coef i) * (u * coef j) * K (time i) (time j)) =
            u ^ 2 * vL := by
          dsimp only [vL]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have h12 : (∑ i : Fin k, ∑ j : Fin m, (u * coef i) * (v * a j) * K (time i) (s j)) =
            u * v * cLZ := by
          dsimp only [cLZ]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have h21 : (∑ j : Fin m, ∑ i : Fin k, (v * a j) * (u * coef i) * K (s j) (time i)) =
            u * v * cLZ := by
          rw [Finset.sum_comm]
          dsimp only [cLZ]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [hKsym (s j) (time i)]; ring
        have h22 : (∑ i : Fin m, ∑ j : Fin m, (v * a i) * (v * a j) * K (s i) (s j)) =
            v ^ 2 * vZ := by
          dsimp only [vZ]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h11, h12, h21, h22]
        ring
      simp_rw [hlin]
      rw [hμ.2 (k + m) time' coef', hquad]
    have hquad_nn : ∀ u v : ℝ, 0 ≤ u ^ 2 * vL + 2 * u * v * cLZ + v ^ 2 * vZ := by
      intro u v
      have h1 : ‖∫ h, Complex.exp (Complex.I * (↑(u * L h + v * Z h) : ℂ)) ∂μ‖ ≤ 1 := by
        calc ‖∫ h, Complex.exp (Complex.I * (↑(u * L h + v * Z h) : ℂ)) ∂μ‖
            ≤ ∫ h, ‖Complex.exp (Complex.I * (↑(u * L h + v * Z h) : ℂ))‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ = ∫ _h, (1 : ℝ) ∂μ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
              dsimp only
              rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
          _ = 1 := by simp
      rw [hcomb_char u v] at h1
      have hnorm : ‖Complex.exp ((↑(-(u ^ 2 * vL + 2 * u * v * cLZ + v ^ 2 * vZ) / 2 : ℝ)) : ℂ)‖ =
          Real.exp (-(u ^ 2 * vL + 2 * u * v * cLZ + v ^ 2 * vZ) / 2) := by
        rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [hnorm, Real.exp_le_one_iff] at h1
      linarith
    rcases eq_or_lt_of_le hvZ_nonneg with hvZ0 | hvZ_pos
    · have hcLZ0 : cLZ = 0 := by
        by_contra hne
        have h := hquad_nn 1 (-(vL + 1) / (2 * cLZ))
        rw [← hvZ0] at h
        have h2 : 2 * 1 * (-(vL + 1) / (2 * cLZ)) * cLZ = -(vL + 1) := by
          field_simp [hne]
        linarith
      have hZ0 : ∀ᵐ h ∂μ, Z h = 0 := by
        have hdirac : μ.map Z = Measure.dirac 0 := by
          rw [hZ_law, ← hvZ0, Real.toNNReal_zero, gaussianReal_zero_var]
        have hnull : (μ.map Z) ({0}ᶜ : Set ℝ) = 0 := by
          rw [hdirac, Measure.dirac_apply' _ (MeasurableSet.compl (measurableSet_singleton 0))]
          simp
        rw [Measure.map_apply hZ_cont.measurable (MeasurableSet.compl (measurableSet_singleton 0))] at hnull
        exact ae_iff.mpr hnull
      have heq_ae : (fun h => Complex.exp (Complex.I * (L h : ℂ)) *
          Complex.exp ((Z h - vZ / 2 : ℝ) : ℂ)) =ᵐ[μ]
          (fun h => Complex.exp (Complex.I * (L h : ℂ))) := by
        filter_upwards [hZ0] with h hh
        rw [hh, ← hvZ0]
        simp
      rw [integral_congr_ae heq_ae, hμ.2 k time coef, hcLZ0]
      congr 1
      dsimp only [vL]
      push_cast
      ring
    · let α : ℝ := cLZ / vZ
      let R : SnakePath → ℝ := fun h => L h - α * Z h
      let vR : ℝ := vL - α ^ 2 * vZ
      have hvR_nn : 0 ≤ vR := by
        have h := hquad_nn 1 (-α)
        have : 1 ^ 2 * vL + 2 * 1 * (-α) * cLZ + (-α) ^ 2 * vZ = vR := by
          simp only [vR, α]
          field_simp [hvZ_pos.ne']
          ring
        linarith
      have hL_cont : Continuous L :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval_const (time i))
      have hR_cont : Continuous R := hL_cont.sub (continuous_const.mul hZ_cont)
      let RZ : SnakePath → EuclideanSpace ℝ (Fin 2) := fun h => WithLp.toLp 2 ![R h, Z h]
      let toE2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => WithLp.toLp 2 ![p.1, p.2]
      have hRZ_cont : Continuous RZ :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (continuous_pi fun i => by fin_cases i <;> [exact hR_cont; exact hZ_cont])
      have htoE2_cont : Continuous toE2 :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      let μRZ : Measure (ℝ × ℝ) := (gaussianReal 0 vR.toNNReal).prod (gaussianReal 0 vZ.toNNReal)
      have hmap_eq : μ.map RZ = μRZ.map toE2 := by
        have : IsFiniteMeasure (μ.map RZ) := Measure.isFiniteMeasure_map μ _
        have : IsFiniteMeasure (μRZ.map toE2) := Measure.isFiniteMeasure_map μRZ _
        refine Measure.ext_of_charFun (funext fun x => ?_)
        rw [charFun_apply, charFun_apply,
            integral_map hRZ_cont.measurable.aemeasurable (by fun_prop),
            integral_map htoE2_cont.measurable.aemeasurable (by fun_prop)]
        have hinner1 : ∀ h : SnakePath,
            @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (RZ h) x = x 0 * R h + x 1 * Z h := by
          intro h
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp [RZ]
        have hinner2 : ∀ p : ℝ × ℝ,
            @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (toE2 p) x = x 0 * p.1 + x 1 * p.2 := by
          intro p
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp [toE2]
        simp_rw [hinner1, hinner2]
        have hLHS_char : (∫ h, Complex.exp (↑(x 0 * R h + x 1 * Z h) * Complex.I) ∂μ) =
            Complex.exp ((↑(-(x 0 ^ 2 * vR + x 1 ^ 2 * vZ) / 2 : ℝ)) : ℂ) := by
          have hlin : ∀ h, x 0 * R h + x 1 * Z h = x 0 * L h + (x 1 - x 0 * α) * Z h := by
            intro h; simp only [R]; ring
          have hI : ∀ h, Complex.exp (↑(x 0 * R h + x 1 * Z h) * Complex.I) =
              Complex.exp (Complex.I * (↑(x 0 * L h + (x 1 - x 0 * α) * Z h) : ℂ)) := by
            intro h; rw [hlin h, mul_comm]
          simp_rw [hI]
          rw [hcomb_char (x 0) (x 1 - x 0 * α)]
          congr 2
          have : x 0 ^ 2 * vL + 2 * x 0 * (x 1 - x 0 * α) * cLZ + (x 1 - x 0 * α) ^ 2 * vZ =
              x 0 ^ 2 * vR + x 1 ^ 2 * vZ := by
            simp only [vR, α]
            field_simp [hvZ_pos.ne']
            ring
          rw [this]
        have hRHS_char : (∫ p : ℝ × ℝ, Complex.exp (↑(x 0 * p.1 + x 1 * p.2) * Complex.I) ∂μRZ) =
            Complex.exp ((↑(-(x 0 ^ 2 * vR + x 1 ^ 2 * vZ) / 2 : ℝ)) : ℂ) := by
          let g1 : ℝ → ℂ := fun y => Complex.exp ((x 0 : ℂ) * (y : ℂ) * Complex.I)
          let g2 : ℝ → ℂ := fun y => Complex.exp ((x 1 : ℂ) * (y : ℂ) * Complex.I)
          have hsp : ∀ p : ℝ × ℝ,
              Complex.exp (↑(x 0 * p.1 + x 1 * p.2) * Complex.I) = g1 p.1 * g2 p.2 := by
            intro p
            dsimp only [g1, g2]
            rw [← Complex.exp_add]
            congr 1; push_cast; ring
          simp_rw [hsp]
          rw [MeasureTheory.integral_prod_mul g1 g2]
          dsimp only [g1, g2]
          have h1 := charFun_gaussianReal (μ := (0 : ℝ)) (v := vR.toNNReal) (x 0)
          have h2 := charFun_gaussianReal (μ := (0 : ℝ)) (v := vZ.toNNReal) (x 1)
          rw [charFun_apply_real] at h1 h2
          rw [h1, h2, ← Complex.exp_add]
          congr 1
          have hcoe1 : ((vR.toNNReal : ℝ) : ℂ) = (vR : ℂ) := by
            exact_mod_cast Real.coe_toNNReal vR hvR_nn
          have hcoe2 : ((vZ.toNNReal : ℝ) : ℂ) = (vZ : ℂ) := by
            exact_mod_cast Real.coe_toNNReal vZ hvZ_nonneg
          rw [hcoe1, hcoe2]
          push_cast
          ring
        rw [hLHS_char, hRHS_char]
      let fromE2 : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v => (v 0, v 1)
      have hfromE2_cont : Continuous fromE2 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).prodMk
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
      have hprod_law : μ.map (fun h => (R h, Z h)) = μRZ := by
        have h1 : (fun h => (R h, Z h)) = fromE2 ∘ RZ := by ext h <;> rfl
        have h2 : (id : ℝ × ℝ → ℝ × ℝ) = fromE2 ∘ toE2 := by ext ⟨a, b⟩ <;> rfl
        rw [h1, ← Measure.map_map hfromE2_cont.measurable hRZ_cont.measurable, hmap_eq,
            Measure.map_map hfromE2_cont.measurable htoE2_cont.measurable, ← h2, Measure.map_id]
      let F : ℝ × ℝ → ℂ := fun p =>
        Complex.exp (Complex.I * (p.1 : ℂ)) *
        Complex.exp (((1 : ℂ) + Complex.I * (α : ℂ)) * (p.2 : ℂ) - (vZ : ℂ) / 2)
      have hF_cont : Continuous F := by fun_prop
      have hcomp : ∀ h, Complex.exp (Complex.I * (L h : ℂ)) *
          Complex.exp ((Z h - vZ / 2 : ℝ) : ℂ) = F (R h, Z h) := by
        intro h
        simp only [F, ← Complex.exp_add]
        congr 1
        have : L h = R h + α * Z h := by simp only [R]; ring
        rw [this]
        push_cast
        ring
      simp_rw [hcomp]
      rw [← integral_map (hR_cont.prodMk hZ_cont).measurable.aemeasurable
          hF_cont.aestronglyMeasurable, hprod_law]
      dsimp only [F, μRZ]
      rw [MeasureTheory.integral_prod_mul
          (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
          (fun y : ℝ => Complex.exp (((1 : ℂ) + Complex.I * (α : ℂ)) * (y : ℂ) - (vZ : ℂ) / 2))]
      have hfac1 : (∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) ∂gaussianReal 0 vR.toNNReal) =
          Complex.exp (-(vR : ℂ) / 2) := by
        have h := complexMGF_id_gaussianReal (μ := (0 : ℝ)) (v := vR.toNNReal) Complex.I
        simp only [complexMGF, id_eq] at h
        rw [h, Real.coe_toNNReal vR hvR_nn]
        congr 1
        simp [Complex.I_sq]
      have hfac2 : (∫ y : ℝ, Complex.exp (((1 : ℂ) + Complex.I * (α : ℂ)) * (y : ℂ) - (vZ : ℂ) / 2)
          ∂gaussianReal 0 vZ.toNNReal) =
          Complex.exp ((vZ : ℂ) * ((1 : ℂ) + Complex.I * (α : ℂ)) ^ 2 / 2 - (vZ : ℂ) / 2) := by
        have hsp : ∀ y : ℝ,
            Complex.exp (((1 : ℂ) + Complex.I * (α : ℂ)) * (y : ℂ) - (vZ : ℂ) / 2) =
            Complex.exp (-(vZ : ℂ) / 2) *
            Complex.exp (((1 : ℂ) + Complex.I * (α : ℂ)) * (y : ℂ)) := by
          intro y; rw [← Complex.exp_add]; congr 1; ring
        simp_rw [hsp]
        rw [integral_const_mul]
        have h := complexMGF_id_gaussianReal (μ := (0 : ℝ)) (v := vZ.toNNReal)
          ((1 : ℂ) + Complex.I * (α : ℂ))
        simp only [complexMGF, id_eq] at h
        rw [h, Real.coe_toNNReal vZ hvZ_nonneg, ← Complex.exp_add]
        congr 1
        simp only [Complex.ofReal_zero, mul_zero, zero_add]
        ring
      rw [hfac1, hfac2, ← Complex.exp_add]
      congr 1
      have hαvZ : (α : ℂ) * (vZ : ℂ) = (cLZ : ℂ) := by
        have : α * vZ = cLZ := div_mul_cancel₀ cLZ hvZ_pos.ne'
        exact_mod_cast this
      have hvR_eq : (vR : ℂ) = (vL : ℂ) - (α : ℂ) ^ 2 * (vZ : ℂ) := by
        simp only [vR]; push_cast; ring
      rw [hvR_eq]
      have hsq : ((1 : ℂ) + Complex.I * (α : ℂ)) ^ 2 = 1 + 2 * Complex.I * (α : ℂ) - (α : ℂ) ^ 2 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hsq]
      linear_combination Complex.I * hαvZ
  by_contra hnot
  have hzero : μ (Metric.ball h₀ r) = 0 := le_antisymm (not_lt.mp hnot) zero_le
  have hνzero : ν (Metric.ball h₀ r) = 0 := by
    rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
    exact setLIntegral_measure_zero _ _ hzero
  rw [hν_eq, Measure.map_apply hshift_cont.measurable Metric.isOpen_ball.measurableSet] at hνzero
  have hpre : (fun h : SnakePath => h + h₀) ⁻¹' Metric.ball h₀ r = Metric.ball 0 r := by
    ext h
    simp [Metric.mem_ball, dist_eq_norm]
  rw [hpre] at hνzero
  exact (centered_gaussian_ball_zero_pos hμ hr).ne' hνzero

/-! ### Section 2: Step 1 (`P(E_ε) > 0`) -/

/-- The Borel σ-algebra on `SnakePath` is generated by evaluations at rational times. -/
lemma measurable_snakePath_of_rat {α : Type*} [MeasurableSpace α] (f : α → SnakePath)
    (hf : ∀ q : RatSnakeTime, Measurable (fun a => f a q.toSnakeTime)) :
    Measurable f := by
  have hgen : (inferInstance : MeasurableSpace SnakePath) =
      MeasurableSpace.generateFrom
        {S | ∃ (q : RatSnakeTime) (A : Set ℝ), MeasurableSet A ∧ S = (fun h : SnakePath => h q.toSnakeTime) ⁻¹' A} := by
    refine le_antisymm ?_ ?_
    · rw [BorelSpace.measurable_eq (α := SnakePath)]
      refine MeasurableSpace.generateFrom_le fun U hU => ?_
      have hUopen : IsOpen U := hU
      obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense SnakePath
      let S : Set (SnakePath × ℝ) :=
        {p | p.1 ∈ D ∧ (∃ q : ℚ, p.2 = q ∧ 0 < q) ∧ Metric.closedBall p.1 p.2 ⊆ U}
      have hSc : S.Countable := by
        have hsub : S ⊆ D ×ˢ (Set.range (fun q : ℚ => (q : ℝ))) := by
          rintro ⟨x, r⟩ ⟨hx, ⟨q, rfl, _⟩, _⟩; exact ⟨hx, q, rfl⟩
        exact (hDc.prod (Set.countable_range _)).mono hsub
      have hUeq : U = ⋃ p ∈ S, Metric.closedBall p.1 p.2 := by
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · intro hx
          obtain ⟨r, hrpos, hrU⟩ := Metric.isOpen_iff.mp hUopen x hx
          obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (by linarith : (0 : ℝ) < r / 3)
          obtain ⟨d, hdx, hdD⟩ := Metric.dense_iff.mp hDd x (q : ℝ) (by exact_mod_cast hq0)
          rw [Metric.mem_ball] at hdx
          refine ⟨(d, q), ⟨hdD, ⟨q, rfl, by exact_mod_cast hq0⟩, ?_⟩, ?_⟩
          · intro y hy
            apply hrU
            rw [Metric.mem_ball]
            calc dist y x ≤ dist y d + dist d x := dist_triangle y d x
              _ ≤ q + q := by linarith [Metric.mem_closedBall.mp hy, dist_comm d x ▸ hdx]
              _ < r := by linarith
          · rw [Metric.mem_closedBall, dist_comm]; exact le_of_lt hdx
        · rintro ⟨⟨d, r⟩, ⟨_, _, hsub⟩, hx⟩; exact hsub hx
      rw [hUeq]
      refine MeasurableSet.biUnion hSc fun p hp => ?_
      have hpnn : 0 ≤ p.2 := by
        rcases hp with ⟨_, ⟨q, hq, hqpos⟩, _⟩
        rw [hq]; exact le_of_lt (by exact_mod_cast hqpos)
      have hball : Metric.closedBall p.1 p.2 =
          ⋂ q : RatSnakeTime, (fun h : SnakePath => h q.toSnakeTime) ⁻¹'
            {y : ℝ | |y - p.1 q.toSnakeTime| ≤ p.2} := by
        ext h
        simp only [Metric.mem_closedBall, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
        rw [ContinuousMap.dist_le hpnn]
        constructor
        · intro hle q; exact hle q.toSnakeTime
        · intro hq t
          have hcl : IsClosed {u : SnakeTime | dist (h u) (p.1 u) ≤ p.2} :=
            isClosed_le (h.continuous.dist p.1.continuous) continuous_const
          have hsub : Set.range RatSnakeTime.toSnakeTime ⊆ {u : SnakeTime | dist (h u) (p.1 u) ≤ p.2} := by
            rintro _ ⟨q, rfl⟩; exact hq q
          exact hcl.closure_subset_iff.mpr hsub (denseRange_ratSnakeTime t)
      rw [hball]
      refine MeasurableSet.iInter fun q => MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨q, {y : ℝ | |y - p.1 q.toSnakeTime| ≤ p.2}, ?_, rfl⟩
      exact (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
    · refine MeasurableSpace.generateFrom_le ?_
      rintro S ⟨q, A, hA, rfl⟩
      exact hA.preimage (continuous_eval_const q.toSnakeTime).measurable
  rw [measurable_iff_comap_le]
  refine le_trans (MeasurableSpace.comap_mono hgen.le) ?_
  refine MeasurableSpace.comap_le_iff_le_map.mpr (MeasurableSpace.generateFrom_le ?_)
  rintro S ⟨q, A, hA, rfl⟩
  exact hA.preimage (hf q)

/-- Convert a real Brownian motion on `ℝ≥0` to an a.e. measurable `SnakePath`-valued random variable
with centered Gaussian law and covariance `min s t`. -/
lemma brownian_ball_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {m : ℕ} (s : Fin m → SnakeTime) (a : Fin m → ℝ)
    (h₀ : SnakePath) (hh₀ : ∀ t : SnakeTime, h₀ t = ∑ j : Fin m, a j * min (t : ℝ) (s j : ℝ))
    {r : ℝ} (hr : 0 < r) :
    0 < P {ω | ∀ q : RatSnakeTime,
      |B (Real.toNNReal (q.toSnakeTime : ℝ)) ω - h₀ q.toSnakeTime| ≤ r} := by
  classical
  -- Build a measurable `SnakePath`-valued modification `X` of `B|_{[0,1]}`.
  have hBmeas : ∀ q : RatSnakeTime, ∃ g : Ω → ℝ, Measurable g ∧
      (fun ω => B (Real.toNNReal (q.toSnakeTime : ℝ)) ω) =ᵐ[P] g := fun q =>
    ⟨(hB.aemeasurable _).mk _, (hB.aemeasurable _).measurable_mk, (hB.aemeasurable _).ae_eq_mk⟩
  choose g hg_meas hg_ae using hBmeas
  have hgood_ae : ∀ᵐ ω ∂P, Continuous (B · ω) ∧
      ∀ q : RatSnakeTime, B (Real.toNNReal (q.toSnakeTime : ℝ)) ω = g q ω :=
    hB.cont.and (ae_all_iff.mpr hg_ae)
  obtain ⟨S, hSsub, hSmeas, hSae⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood_ae)
  let G : Set Ω := Sᶜ
  have hGmeas : MeasurableSet G := hSmeas.compl
  have hGprob : P G = 1 := by
    have : P Gᶜ = 0 := by simp [G, hSae]
    rw [measure_compl hGmeas (measure_ne_top P G)] at this
    have h1 : P Set.univ = 1 := measure_univ
    rw [h1] at this
    exact (tsub_eq_zero_iff_le.mp this).antisymm' (by rw [← h1]; exact measure_mono (Set.subset_univ _))
  have hGgood : ∀ ω ∈ G, Continuous (B · ω) ∧
      ∀ q : RatSnakeTime, B (Real.toNNReal (q.toSnakeTime : ℝ)) ω = g q ω := by
    intro ω hω
    by_contra hbad
    exact hω (hSsub hbad)
  let X : Ω → SnakePath := fun ω =>
    if hω : ω ∈ G then
      ⟨fun t : SnakeTime => B (Real.toNNReal (t : ℝ)) ω,
        (hGgood ω hω).1.comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
    else 0
  have hX_meas : Measurable X := by
    refine measurable_snakePath_of_rat X fun q => ?_
    have heq : (fun ω => X ω q.toSnakeTime) = fun ω => if ω ∈ G then g q ω else 0 := by
      ext ω
      by_cases hω : ω ∈ G
      · simp only [X, dif_pos hω, if_pos hω, ContinuousMap.coe_mk]
        exact (hGgood ω hω).2 q
      · simp only [X, dif_neg hω, if_neg hω, ContinuousMap.coe_zero, Pi.zero_apply]
    rw [heq]
    exact Measurable.ite hGmeas (hg_meas q) measurable_const
  -- Show `P.map X` is centered Gaussian with covariance `min s t`.
  have hμ : IsCenteredGaussianPath (P.map X) (fun u v => min (u : ℝ) (v : ℝ)) := by
    refine ⟨Measure.isProbabilityMeasure_map hX_meas.aemeasurable, fun k time coef => ?_⟩
    rw [integral_map hX_meas.aemeasurable (continuous_exp_linComb time coef).aestronglyMeasurable]
    have hXae : ∀ᵐ ω ∂P, ∀ i : Fin k, X ω (time i) = B (Real.toNNReal (time i : ℝ)) ω := by
      have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
        rw [ae_iff]; simp [G, hSae]
      filter_upwards [hGae] with ω hω i
      simp only [X, dif_pos hω, ContinuousMap.coe_mk]
    let Y : Ω → ℝ := fun ω => ∑ i : Fin k, coef i * B (Real.toNNReal (time i : ℝ)) ω
    have hY_eq : (fun ω => Complex.exp (Complex.I * (↑(∑ i, coef i * X ω (time i)) : ℂ))) =ᵐ[P]
        (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) := by
      filter_upwards [hXae] with ω hω
      congr 2; exact_mod_cast Finset.sum_congr rfl fun i _ => by rw [hω i]
    rw [integral_congr_ae hY_eq]
    -- Show `Y` has Gaussian law using `IsPreBrownianReal.isGaussianProcess`.
    let I : Finset ℝ≥0 := Finset.univ.image (fun i : Fin k => Real.toNNReal (time i : ℝ))
    let L : (I → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => ∑ i : Fin k, coef i * v ⟨Real.toNNReal (time i : ℝ),
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
    have hY_gauss : HasGaussianLaw Y P := by
      have hY_def : Y = L ∘ (fun ω => I.restrict (B · ω)) := by
        ext ω; rfl
      rw [hY_def]
      exact (hB.isGaussianProcess.hasGaussianLaw I).map L
    have hchar := hY_gauss.charFun_map_eq (1 : ℝ)
    rw [charFun_apply_real, integral_map hY_gauss.aemeasurable (by fun_prop)] at hchar
    simp only [Complex.ofReal_one, one_mul] at hchar
    have hLHS_rew : ∀ ω, Complex.exp ((Y ω : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (Y ω : ℂ)) := fun ω => by rw [mul_comm]
    simp_rw [hLHS_rew] at hchar
    rw [hchar]
    -- Compute mean and variance of `Y`.
    have hmean : P[fun ω => @inner ℝ ℝ _ (1 : ℝ) (Y ω)] = 0 := by
      have h1 : (fun ω => @inner ℝ ℝ _ (1 : ℝ) (Y ω)) = Y := by
        ext ω; change Y ω * 1 = Y ω; ring
      rw [h1]
      dsimp only [Y]
      rw [integral_finsetSum _ fun i _ => (hB.integrable_eval _).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, hB.integral_eval, mul_zero]
    have hvar : Var[fun ω => @inner ℝ ℝ _ (1 : ℝ) (Y ω); P] =
        ∑ i : Fin k, ∑ j : Fin k, coef i * coef j * min (time i : ℝ) (time j : ℝ) := by
      have h1 : (fun ω => @inner ℝ ℝ _ (1 : ℝ) (Y ω)) = Y := by
        ext ω; change Y ω * 1 = Y ω; ring
      rw [h1]
      have hmem : ∀ i : Fin k, MemLp (fun ω => coef i * B (Real.toNNReal (time i : ℝ)) ω) 2 P :=
        fun i => ((hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two).const_mul _
      rw [variance_fun_sum hmem]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval]
      have hi : ((Real.toNNReal (time i : ℝ) : ℝ≥0) : ℝ) = (time i : ℝ) :=
        Real.coe_toNNReal _ (time i).2.1
      have hj : ((Real.toNNReal (time j : ℝ) : ℝ≥0) : ℝ) = (time j : ℝ) :=
        Real.coe_toNNReal _ (time j).2.1
      rw [NNReal.coe_min, hi, hj]
      ring
    rw [hmean, hvar]
    congr 1
    simp only [Complex.ofReal_zero, zero_mul, zero_sub]
    push_cast
    ring
  -- Apply `centered_gaussian_cameron_martin_pos` to `P.map X`.
  have hpos := centered_gaussian_cameron_martin_pos hμ (fun u v => min_comm _ _) s a h₀ hh₀ hr
  rw [Measure.map_apply hX_meas Metric.isOpen_ball.measurableSet] at hpos
  have hsub : (X ⁻¹' Metric.ball h₀ r) ∩ G ⊆
      {ω | ∀ q : RatSnakeTime, |B (Real.toNNReal (q.toSnakeTime : ℝ)) ω - h₀ q.toSnakeTime| ≤ r} := by
    intro ω ⟨hωX, hωG⟩ q
    have hdist : dist (X ω) h₀ < r := hωX
    have hpt : |X ω q.toSnakeTime - h₀ q.toSnakeTime| ≤ dist (X ω) h₀ :=
      Real.dist_eq (X ω q.toSnakeTime) (h₀ q.toSnakeTime) ▸ ContinuousMap.dist_apply_le_dist q.toSnakeTime
    have hXq : X ω q.toSnakeTime = B (Real.toNNReal (q.toSnakeTime : ℝ)) ω := by
      simp only [X, dif_pos hωG, ContinuousMap.coe_mk]
    rw [← hXq]
    exact le_of_lt (lt_of_le_of_lt hpt hdist)
  have hmeas_eq : P ((X ⁻¹' Metric.ball h₀ r) ∩ G) = P (X ⁻¹' Metric.ball h₀ r) := by
    have hGae : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; simp [G, hSae]
    exact measure_congr (by
      filter_upwards [hGae] with ω hω
      exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩)
  calc (0 : ℝ≥0∞)
      < P (X ⁻¹' Metric.ball h₀ r) := hpos
    _ = P ((X ⁻¹' Metric.ball h₀ r) ∩ G) := hmeas_eq.symm
    _ ≤ P {ω | ∀ q : RatSnakeTime,
          |B (Real.toNNReal (q.toSnakeTime : ℝ)) ω - h₀ q.toSnakeTime| ≤ r} := measure_mono hsub

/-- Target 4-piece piecewise-linear excursion path `e₀` built directly as a linear combination
of `t ↦ min t s_j`. -/
def targetExcursionPath (ε : ℝ) (_hε0 : 0 < ε) (_hε : ε < 1 / 200) : SnakePath :=
  let m₁ : ℝ := ε ^ 2
  let η : ℝ := ε ^ 4
  let δ₁ : ℝ := ε / 16
  let a₀ : ℝ := δ₁ / m₁
  let a₁ : ℝ := (1 - δ₁) / η
  let a₂ : ℝ := -1 / η
  ⟨fun t : SnakeTime =>
      (a₀ - a₁) * min (t : ℝ) m₁ + a₁ * min (t : ℝ) (m₁ + η) +
      (-a₂) * min (t : ℝ) (1 - η) + a₂ * min (t : ℝ) 1,
    by
      have hc : Continuous (fun t : SnakeTime => (t : ℝ)) := continuous_subtype_val
      fun_prop⟩

lemma targetExcursionPath_bounds (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 200) :
    let e₀ := targetExcursionPath ε hε0 hε
    (∀ t : SnakeTime, 0 ≤ e₀ t) ∧
    (e₀ ⟨1, by norm_num, by norm_num⟩ = 0) ∧
    (∀ t : SnakeTime, (t : ℝ) ≤ ε ^ 2 → e₀ t ≤ ε / 16) ∧
    (∀ t : SnakeTime, ε ^ 2 + ε ^ 4 ≤ (t : ℝ) → (t : ℝ) ≤ 1 - ε ^ 4 → e₀ t = 1) := by
  have hm₁ : 0 < ε ^ 2 := by positivity
  have hη : 0 < ε ^ 4 := by positivity
  have hε2 : ε ^ 2 < 1 / 40000 := by nlinarith
  have hε4 : ε ^ 4 < 1 / 40000 := by
    have : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hmη : ε ^ 2 + ε ^ 4 < 1 - ε ^ 4 := by linarith
  have h1η : 1 - ε ^ 4 < 1 := by linarith
  have hδ1 : ε / 16 < 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    change 0 ≤ (ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4) * min (t : ℝ) (ε ^ 2) +
        (1 - ε / 16) / ε ^ 4 * min (t : ℝ) (ε ^ 2 + ε ^ 4) +
        -(-1 / ε ^ 4) * min (t : ℝ) (1 - ε ^ 4) + (-1 / ε ^ 4) * min (t : ℝ) 1
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rw [min_eq_left ht1]
    by_cases h1 : (t : ℝ) ≤ ε ^ 2
    · rw [min_eq_left h1, min_eq_left (by linarith), min_eq_left (by linarith)]
      have : (ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4) * (t : ℝ) +
          (1 - ε / 16) / ε ^ 4 * (t : ℝ) + -(-1 / ε ^ 4) * (t : ℝ) + -1 / ε ^ 4 * (t : ℝ) =
          (ε / 16 / ε ^ 2) * (t : ℝ) := by ring
      rw [this]; positivity
    · push Not at h1
      rw [min_eq_right (le_of_lt h1)]
      by_cases h2 : (t : ℝ) ≤ ε ^ 2 + ε ^ 4
      · rw [min_eq_left h2, min_eq_left (by linarith)]
        have : (ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4) * ε ^ 2 +
            (1 - ε / 16) / ε ^ 4 * (t : ℝ) + -(-1 / ε ^ 4) * (t : ℝ) + -1 / ε ^ 4 * (t : ℝ) =
            ε / 16 + (1 - ε / 16) / ε ^ 4 * ((t : ℝ) - ε ^ 2) := by
          field_simp [hm₁.ne', hη.ne']; ring
        rw [this]
        have : 0 ≤ (1 - ε / 16) / ε ^ 4 * ((t : ℝ) - ε ^ 2) := by
          apply mul_nonneg (div_nonneg (by linarith) (le_of_lt hη)) (by linarith)
        linarith
      · push Not at h2
        rw [min_eq_right (le_of_lt h2)]
        by_cases h3 : (t : ℝ) ≤ 1 - ε ^ 4
        · rw [min_eq_left h3]
          have : (ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4) * ε ^ 2 +
              (1 - ε / 16) / ε ^ 4 * (ε ^ 2 + ε ^ 4) +
              -(-1 / ε ^ 4) * (t : ℝ) + -1 / ε ^ 4 * (t : ℝ) = 1 := by
            field_simp [hm₁.ne', hη.ne']; ring
          rw [this]; norm_num
        · push Not at h3
          rw [min_eq_right (le_of_lt h3)]
          have : (ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4) * ε ^ 2 +
              (1 - ε / 16) / ε ^ 4 * (ε ^ 2 + ε ^ 4) +
              -(-1 / ε ^ 4) * (1 - ε ^ 4) + -1 / ε ^ 4 * (t : ℝ) =
              (1 - (t : ℝ)) / ε ^ 4 := by
            field_simp [hm₁.ne', hη.ne']; ring
          rw [this]
          exact div_nonneg (by linarith) (le_of_lt hη)
  · change (ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4) * min (1 : ℝ) (ε ^ 2) +
        (1 - ε / 16) / ε ^ 4 * min (1 : ℝ) (ε ^ 2 + ε ^ 4) +
        -(-1 / ε ^ 4) * min (1 : ℝ) (1 - ε ^ 4) + (-1 / ε ^ 4) * min (1 : ℝ) 1 = 0
    rw [min_eq_right (by linarith), min_eq_right (by linarith),
        min_eq_right (le_of_lt h1η), min_self]
    field_simp [hm₁.ne', hη.ne']; ring
  · intro t ht
    change (ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4) * min (t : ℝ) (ε ^ 2) +
        (1 - ε / 16) / ε ^ 4 * min (t : ℝ) (ε ^ 2 + ε ^ 4) +
        -(-1 / ε ^ 4) * min (t : ℝ) (1 - ε ^ 4) + (-1 / ε ^ 4) * min (t : ℝ) 1 ≤ ε / 16
    rw [min_eq_left ht, min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left t.2.2]
    have : (ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4) * (t : ℝ) +
        (1 - ε / 16) / ε ^ 4 * (t : ℝ) + -(-1 / ε ^ 4) * (t : ℝ) + -1 / ε ^ 4 * (t : ℝ) =
        (ε / 16 / ε ^ 2) * (t : ℝ) := by ring
    rw [this]
    calc (ε / 16 / ε ^ 2) * (t : ℝ) ≤ (ε / 16 / ε ^ 2) * ε ^ 2 :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = ε / 16 := div_mul_cancel₀ _ hm₁.ne'
  · intro t ht1 ht2
    change (ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4) * min (t : ℝ) (ε ^ 2) +
        (1 - ε / 16) / ε ^ 4 * min (t : ℝ) (ε ^ 2 + ε ^ 4) +
        -(-1 / ε ^ 4) * min (t : ℝ) (1 - ε ^ 4) + (-1 / ε ^ 4) * min (t : ℝ) 1 = 1
    rw [min_eq_right (by linarith), min_eq_right ht1, min_eq_left ht2, min_eq_left t.2.2]
    field_simp [hm₁.ne', hη.ne']; ring

/-- From `IsNormalizedExcursion`, the excursion puts positive probability on the `γ`-ball
around `targetExcursionPath`. -/
lemma excursion_ball_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {excursion : Ω → SnakePath} (hexc : IsNormalizedExcursion P excursion)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 200) :
    0 < P (excursion ⁻¹' Metric.ball (targetExcursionPath ε hε0 hε) (ε / 16)) := by
  obtain ⟨noise, hBM, hindep, hae⟩ := hexc
  let e₀ := targetExcursionPath ε hε0 hε
  let γ : ℝ := ε / 16
  have hγ : 0 < γ := by positivity
  have he₀_b := targetExcursionPath_bounds ε hε0 hε
  -- Define measurable bridge sets in `ℝ≥0 → ℝ` using rational coordinates.
  let W : SnakePath → Set (ℝ≥0 → ℝ) := fun g =>
    {x | ∀ q : RatSnakeTime,
      |x (Real.toNNReal (q.toSnakeTime : ℝ)) - (q.toSnakeTime : ℝ) * x 1 - g q.toSnakeTime| ≤ γ / 4}
  have hW_meas : ∀ g : SnakePath, MeasurableSet (W g) := by
    intro g
    have hrew : W g = ⋂ q : RatSnakeTime,
        {x : ℝ≥0 → ℝ | |x (Real.toNNReal (q.toSnakeTime : ℝ)) - (q.toSnakeTime : ℝ) * x 1 - g q.toSnakeTime| ≤ γ / 4} := by
      ext x; simp [W]
    rw [hrew]
    refine MeasurableSet.iInter fun q => ?_
    exact measurableSet_le
      (((measurable_pi_apply (Real.toNNReal (q.toSnakeTime : ℝ))).sub
        (measurable_const.mul (measurable_pi_apply (1 : ℝ≥0)))).sub measurable_const).abs
      measurable_const
  -- Each bridge event has positive probability.
  have hbridge_pos : ∀ (i : Fin 3) (g : SnakePath),
      (∃ (m : ℕ) (s : Fin m → SnakeTime) (a : Fin m → ℝ),
        ∀ t : SnakeTime, g t = ∑ j : Fin m, a j * min (t : ℝ) (s j : ℝ)) →
      g ⟨1, by norm_num, by norm_num⟩ = 0 →
      0 < P ((fun ω t => noise i t ω) ⁻¹' W g) := by
    intro i g ⟨m, s, a, hg⟩ hg1
    have hpos := brownian_ball_pos (hBM i) s a g hg (by linarith : 0 < γ / 8)
    refine lt_of_lt_of_le hpos (measure_mono fun ω hω q => ?_)
    have h1 := hω ⟨1, by norm_num, by norm_num⟩
    have hq := hω q
    simp only [RatSnakeTime.toSnakeTime, Rat.cast_one, Real.toNNReal_one] at h1
    rw [hg1, sub_zero] at h1
    have hq0 : 0 ≤ (q.toSnakeTime : ℝ) := q.2.1
    have hq1 : (q.toSnakeTime : ℝ) ≤ 1 := q.2.2
    have htri : |noise i (Real.toNNReal (q.toSnakeTime : ℝ)) ω - (q.toSnakeTime : ℝ) * noise i 1 ω - g q.toSnakeTime| ≤
        |noise i (Real.toNNReal (q.toSnakeTime : ℝ)) ω - g q.toSnakeTime| +
        |(q.toSnakeTime : ℝ) * noise i 1 ω| := by
      have : noise i (Real.toNNReal (q.toSnakeTime : ℝ)) ω - (q.toSnakeTime : ℝ) * noise i 1 ω - g q.toSnakeTime =
          (noise i (Real.toNNReal (q.toSnakeTime : ℝ)) ω - g q.toSnakeTime) +
          (-((q.toSnakeTime : ℝ) * noise i 1 ω)) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_nonneg hq0] at htri
    have : (q.toSnakeTime : ℝ) * |noise i 1 ω| ≤ 1 * (γ / 8) :=
      mul_le_mul hq1 h1 (abs_nonneg _) zero_le_one
    linarith
  have hε2 : ε ^ 2 < 1 / 40000 := by nlinarith
  have hε4 : ε ^ 4 < 1 / 40000 := by
    have : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hm₁_mem : ε ^ 2 ∈ SnakeTime := ⟨by positivity, by linarith⟩
  have hmη_mem : ε ^ 2 + ε ^ 4 ∈ SnakeTime := ⟨by positivity, by linarith⟩
  have h1η_mem : 1 - ε ^ 4 ∈ SnakeTime := ⟨by linarith, by nlinarith [sq_nonneg ε]⟩
  have h1_mem : (1 : ℝ) ∈ SnakeTime := ⟨by norm_num, by norm_num⟩
  have he₀_lin : ∃ (m : ℕ) (s : Fin m → SnakeTime) (a : Fin m → ℝ),
      ∀ t : SnakeTime, e₀ t = ∑ j : Fin m, a j * min (t : ℝ) (s j : ℝ) := by
    refine ⟨4, ![⟨ε ^ 2, hm₁_mem⟩, ⟨ε ^ 2 + ε ^ 4, hmη_mem⟩, ⟨1 - ε ^ 4, h1η_mem⟩, ⟨1, h1_mem⟩],
      ![ε / 16 / ε ^ 2 - (1 - ε / 16) / ε ^ 4, (1 - ε / 16) / ε ^ 4, -(-1 / ε ^ 4), -1 / ε ^ 4],
      fun t => ?_⟩
    simp [e₀, targetExcursionPath, Fin.sum_univ_four]
  have h0_lin : ∃ (m : ℕ) (s : Fin m → SnakeTime) (a : Fin m → ℝ),
      ∀ t : SnakeTime, (0 : SnakePath) t = ∑ j : Fin m, a j * min (t : ℝ) (s j : ℝ) :=
    ⟨0, Fin.elim0, Fin.elim0, fun _ => by simp⟩
  let targets : Fin 3 → SnakePath := ![e₀, 0, 0]
  have hpos_i : ∀ i : Fin 3, 0 < P ((fun ω t => noise i t ω) ⁻¹' W (targets i)) := by
    intro i
    fin_cases i
    · exact hbridge_pos 0 e₀ he₀_lin he₀_b.2.1
    · exact hbridge_pos 1 0 h0_lin rfl
    · exact hbridge_pos 2 0 h0_lin rfl
  -- Use `iIndepFun` to get positive probability for the intersection.
  have hinter_pos : 0 < P (⋂ i : Fin 3, (fun ω t => noise i t ω) ⁻¹' W (targets i)) := by
    have hprod := hindep.measure_inter_preimage_eq_mul Finset.univ (fun i _ => hW_meas (targets i))
    simp only [Finset.mem_univ, Set.iInter_true] at hprod
    rw [hprod, Fin.prod_univ_three]
    exact ENNReal.mul_pos (ENNReal.mul_pos (hpos_i 0).ne' (hpos_i 1).ne').ne' (hpos_i 2).ne'
  -- Intersect with full-measure continuity + excursion formula event.
  have hae_all : ∀ᵐ ω ∂P,
      (∀ t : SnakeTime, excursion ω t = Real.sqrt (∑ i : Fin 3,
        (noise i (Real.toNNReal (t : ℝ)) ω - (t : ℝ) * noise i 1 ω) ^ 2)) ∧
      (∀ i : Fin 3, Continuous (noise i · ω)) :=
    hae.and (ae_all_iff.mpr fun i => (hBM i).cont)
  have hsub_ae : (⋂ i : Fin 3, (fun ω t => noise i t ω) ⁻¹' W (targets i)) ∩
      {ω | (∀ t : SnakeTime, excursion ω t = Real.sqrt (∑ i : Fin 3,
        (noise i (Real.toNNReal (t : ℝ)) ω - (t : ℝ) * noise i 1 ω) ^ 2)) ∧
        (∀ i : Fin 3, Continuous (noise i · ω))} ⊆
      excursion ⁻¹' Metric.ball e₀ γ := by
    intro ω ⟨hωW, hωexc, hωcont⟩
    rw [Set.mem_preimage, Metric.mem_ball]
    -- First extend the rational bridge bounds to all `t : SnakeTime` by continuity.
    have hbridge_all : ∀ (i : Fin 3) (t : SnakeTime),
        |noise i (Real.toNNReal (t : ℝ)) ω - (t : ℝ) * noise i 1 ω - targets i t| ≤ γ / 4 := by
      intro i t
      have hcl : IsClosed {u : SnakeTime |
          |noise i (Real.toNNReal (u : ℝ)) ω - (u : ℝ) * noise i 1 ω - targets i u| ≤ γ / 4} := by
        refine isClosed_le ?_ continuous_const
        have h1 : Continuous (fun u : SnakeTime => noise i (Real.toNNReal (u : ℝ)) ω) :=
          (hωcont i).comp (continuous_real_toNNReal.comp continuous_subtype_val)
        have h2 : Continuous (fun u : SnakeTime => (u : ℝ) * noise i 1 ω) :=
          continuous_subtype_val.mul continuous_const
        exact ((h1.sub h2).sub (targets i).continuous).abs
      have hsub : Set.range RatSnakeTime.toSnakeTime ⊆
          {u : SnakeTime | |noise i (Real.toNNReal (u : ℝ)) ω - (u : ℝ) * noise i 1 ω - targets i u| ≤ γ / 4} := by
        rintro _ ⟨q, rfl⟩
        exact Set.mem_iInter.mp hωW i q
      exact hcl.closure_subset_iff.mpr hsub (denseRange_ratSnakeTime t)
    -- Bound `dist (excursion ω) e₀ ≤ 3 * γ / 4 < γ`.
    have hle : dist (excursion ω) e₀ ≤ 3 * γ / 4 := by
      rw [ContinuousMap.dist_le (by linarith)]
      intro t
      rw [Real.dist_eq, hωexc t, Fin.sum_univ_three]
      set b0 := noise 0 (Real.toNNReal (t : ℝ)) ω - (t : ℝ) * noise 0 1 ω
      set b1 := noise 1 (Real.toNNReal (t : ℝ)) ω - (t : ℝ) * noise 1 1 ω
      set b2 := noise 2 (Real.toNNReal (t : ℝ)) ω - (t : ℝ) * noise 2 1 ω
      have hb0 : |b0 - e₀ t| ≤ γ / 4 := hbridge_all 0 t
      have hb1 : |b1| ≤ γ / 4 := by simpa [targets] using hbridge_all 1 t
      have hb2 : |b2| ≤ γ / 4 := by simpa [targets] using hbridge_all 2 t
      have he0nn : 0 ≤ e₀ t := he₀_b.1 t
      have hupper : Real.sqrt (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) ≤ |b0| + |b1| + |b2| := by
        rw [Real.sqrt_le_left (by positivity)]
        have h1 : b0 ^ 2 = |b0| ^ 2 := (sq_abs b0).symm
        have h2 : b1 ^ 2 = |b1| ^ 2 := (sq_abs b1).symm
        have h3 : b2 ^ 2 = |b2| ^ 2 := (sq_abs b2).symm
        rw [h1, h2, h3]
        nlinarith [abs_nonneg b0, abs_nonneg b1, abs_nonneg b2]
      have hlower : |b0| ≤ Real.sqrt (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b1, sq_nonneg b2])
      have hb0_abs : |b0| ≤ e₀ t + γ / 4 := by
        have := abs_sub_abs_le_abs_sub b0 (e₀ t)
        rw [abs_of_nonneg he0nn] at this; linarith
      have hb0_low : e₀ t - γ / 4 ≤ |b0| := by
        linarith [(abs_le.mp hb0).1, le_abs_self b0]
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hmeas_eq : P ((⋂ i : Fin 3, (fun ω t => noise i t ω) ⁻¹' W (targets i)) ∩
      {ω | (∀ t : SnakeTime, excursion ω t = Real.sqrt (∑ i : Fin 3,
        (noise i (Real.toNNReal (t : ℝ)) ω - (t : ℝ) * noise i 1 ω) ^ 2)) ∧
        (∀ i : Fin 3, Continuous (noise i · ω))}) =
      P (⋂ i : Fin 3, (fun ω t => noise i t ω) ⁻¹' W (targets i)) :=
    measure_congr (by
      filter_upwards [hae_all] with ω hω
      exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩)
  calc (0 : ℝ≥0∞)
      < P (⋂ i : Fin 3, (fun ω t => noise i t ω) ⁻¹' W (targets i)) := hinter_pos
    _ = P ((⋂ i : Fin 3, (fun ω t => noise i t ω) ⁻¹' W (targets i)) ∩ _) := hmeas_eq.symm
    _ ≤ P (excursion ⁻¹' Metric.ball e₀ γ) := measure_mono hsub_ae

/-- `headCovariance e` is symmetric. -/
lemma headCovariance_symm (e : SnakePath) (s t : SnakeTime) :
    headCovariance e s t = headCovariance e t s := by
  simp only [headCovariance, min_comm, max_comm]

/-- `headCovariance e` is jointly continuous in `(s, t)`. -/
lemma continuous_headCovariance (e : SnakePath) :
    Continuous (fun p : SnakeTime × SnakeTime => headCovariance e p.1 p.2) := by
  have hunif := CompactSpace.uniformContinuous_of_continuous e.continuous
  rw [Metric.continuous_iff]
  intro ⟨s₁, t₁⟩ ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 4) (by linarith)
  refine ⟨δ, hδpos, fun ⟨s₂, t₂⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hmin : dist (min s₂ t₂) (min s₁ t₁) < δ := by
    change |(min (s₂ : ℝ) (t₂ : ℝ)) - (min (s₁ : ℝ) (t₁ : ℝ))| < δ
    have hs : |(s₂ : ℝ) - (s₁ : ℝ)| < δ := hdist.1
    have ht : |(t₂ : ℝ) - (t₁ : ℝ)| < δ := hdist.2
    rw [abs_lt] at hs ht ⊢
    rcases min_cases (s₁ : ℝ) (t₁ : ℝ) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases min_cases (s₂ : ℝ) (t₂ : ℝ) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rw [h1, h2] <;> constructor <;> linarith
  have hmax : dist (max s₂ t₂) (max s₁ t₁) < δ := by
    change |(max (s₂ : ℝ) (t₂ : ℝ)) - (max (s₁ : ℝ) (t₁ : ℝ))| < δ
    have hs : |(s₂ : ℝ) - (s₁ : ℝ)| < δ := hdist.1
    have ht : |(t₂ : ℝ) - (t₁ : ℝ)| < δ := hdist.2
    rw [abs_lt] at hs ht ⊢
    rcases max_cases (s₁ : ℝ) (t₁ : ℝ) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases max_cases (s₂ : ℝ) (t₂ : ℝ) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rw [h1, h2] <;> constructor <;> linarith
  -- Compare `sInf (e '' I₁)` and `sInf (e '' I₂)` by clamping points.
  have hbound : ∀ (a₁ b₁ a₂ b₂ : SnakeTime), a₁ ≤ b₁ → a₂ ≤ b₂ →
      dist a₂ a₁ < δ → dist b₂ b₁ < δ →
      sInf (e '' Set.Icc a₂ b₂) ≤ sInf (e '' Set.Icc a₁ b₁) + ε / 4 := by
    intro a₁ b₁ a₂ b₂ hab₁ hab₂ ha hb
    have hne₁ : (e '' Set.Icc a₁ b₁).Nonempty := ⟨e a₁, a₁, ⟨le_rfl, hab₁⟩, rfl⟩
    have hbdd₂ : BddBelow (e '' Set.Icc a₂ b₂) :=
      (isCompact_Icc.image e.continuous).bddBelow
    have hle : sInf (e '' Set.Icc a₂ b₂) - ε / 4 ≤ sInf (e '' Set.Icc a₁ b₁) := by
      refine le_csInf hne₁ ?_
      rintro _ ⟨x, ⟨hax, hxb⟩, rfl⟩
      let y : SnakeTime := max a₂ (min b₂ x)
      have hy : y ∈ Set.Icc a₂ b₂ := ⟨le_max_left _ _, max_le hab₂ (min_le_left _ _)⟩
      have hxy : dist y x < δ := by
        change |(max (a₂ : ℝ) (min (b₂ : ℝ) (x : ℝ))) - (x : ℝ)| < δ
        have ha' : |(a₂ : ℝ) - (a₁ : ℝ)| < δ := ha
        have hb' : |(b₂ : ℝ) - (b₁ : ℝ)| < δ := hb
        rw [abs_lt] at ha' hb' ⊢
        have hax' : (a₁ : ℝ) ≤ (x : ℝ) := hax
        have hxb' : (x : ℝ) ≤ (b₁ : ℝ) := hxb
        have hab₂' : (a₂ : ℝ) ≤ (b₂ : ℝ) := hab₂
        constructor
        · by_cases h : (b₂ : ℝ) ≤ (x : ℝ)
          · rw [min_eq_left h, max_eq_right hab₂']; linarith
          · rw [min_eq_right (le_of_lt (not_le.mp h))]
            exact lt_of_lt_of_le (by linarith) (sub_le_sub_right (le_max_right _ _) _)
        · by_cases h : (b₂ : ℝ) ≤ (x : ℝ)
          · rw [min_eq_left h, max_eq_right hab₂']; linarith
          · rw [min_eq_right (le_of_lt (not_le.mp h))]
            rw [sub_lt_iff_lt_add, max_lt_iff]
            exact ⟨by linarith, by linarith⟩
      have hey : |e y - e x| < ε / 4 := hδ hxy
      have hinf : sInf (e '' Set.Icc a₂ b₂) ≤ e y := csInf_le hbdd₂ ⟨y, hy, rfl⟩
      linarith [(abs_lt.mp hey).2]
    linarith
  have h1 := hbound (min s₁ t₁) (max s₁ t₁) (min s₂ t₂) (max s₂ t₂)
    (min_le_max) (min_le_max) hmin hmax
  have h2 := hbound (min s₂ t₂) (max s₂ t₂) (min s₁ t₁) (max s₁ t₁)
    (min_le_max) (min_le_max) (by rwa [dist_comm]) (by rwa [dist_comm])
  change |2 * sInf (e '' Set.Icc (min s₂ t₂) (max s₂ t₂)) -
      2 * sInf (e '' Set.Icc (min s₁ t₁) (max s₁ t₁))| < ε
  rw [abs_lt]
  constructor <;> linarith

/-- Extend the centered Gaussian characteristic function identity from rational `(time, coef)`
to all real `(time, coef)` by dominated convergence. -/
lemma isCenteredGaussianPath_of_rat (μ : Measure SnakePath) [IsProbabilityMeasure μ] (e : SnakePath)
    (he : ∀ (k : ℕ) (time : Fin k → RatSnakeTime) (coef : Fin k → ℚ),
      (∫ h, Complex.exp (Complex.I * (↑(∑ i, (coef i : ℝ) * h (time i).toSnakeTime) : ℂ)) ∂μ) =
      Complex.exp (↑(- (∑ i, ∑ j, (coef i : ℝ) * (coef j : ℝ) *
        headCovariance e (time i).toSnakeTime (time j).toSnakeTime) / 2) : ℂ)) :
    IsCenteredGaussianPath μ (headCovariance e) := by
  refine ⟨inferInstance, fun k time coef => ?_⟩
  have hseq_t : ∀ i : Fin k, ∃ u : ℕ → RatSnakeTime,
      Tendsto (fun n => (u n).toSnakeTime) atTop (𝓝 (time i)) := by
    intro i
    have hmem : time i ∈ closure (Set.range RatSnakeTime.toSnakeTime) := denseRange_ratSnakeTime (time i)
    rw [mem_closure_iff_seq_limit] at hmem
    obtain ⟨y, hy_mem, hy_lim⟩ := hmem
    choose u hu using hy_mem
    exact ⟨u, by simpa [hu] using hy_lim⟩
  have hseq_c : ∀ i : Fin k, ∃ c : ℕ → ℚ, Tendsto (fun n => (c n : ℝ)) atTop (𝓝 (coef i)) := by
    intro i
    have hmem : coef i ∈ closure (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast (coef i)
    rw [mem_closure_iff_seq_limit] at hmem
    obtain ⟨y, hy_mem, hy_lim⟩ := hmem
    choose c hc using hy_mem
    exact ⟨c, by simpa [hc] using hy_lim⟩
  choose u hu using hseq_t
  choose c hc using hseq_c
  have hLHS_lim : Tendsto (fun n =>
      ∫ h, Complex.exp (Complex.I * (↑(∑ i, (c i n : ℝ) * h (u i n).toSnakeTime) : ℂ)) ∂μ)
      atTop
      (𝓝 (∫ h, Complex.exp (Complex.I * (↑(∑ i, coef i * h (time i)) : ℂ)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro n
      exact (continuous_exp_linComb (fun i => (u i n).toSnakeTime) (fun i => (c i n : ℝ))).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun h => ?_
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · refine Filter.Eventually.of_forall fun h => ?_
      refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
      refine tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
      refine tendsto_finsetSum _ fun i _ => ?_
      exact (hc i).mul (h.continuous.continuousAt.tendsto.comp (hu i))
  have hcov_e : Continuous (fun p : SnakeTime × SnakeTime => headCovariance e p.1 p.2) :=
    continuous_headCovariance e
  let S : ℕ → ℝ := fun n =>
    - (∑ i, ∑ j, (c i n : ℝ) * (c j n : ℝ) *
      headCovariance e (u i n).toSnakeTime (u j n).toSnakeTime) / 2
  let S₀ : ℝ :=
    - (∑ i, ∑ j, coef i * coef j * headCovariance e (time i) (time j)) / 2
  have hsum_lim : Tendsto S atTop (𝓝 S₀) := by
    refine (Tendsto.neg ?_).div_const 2
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have hcov_lim : Tendsto (fun n => headCovariance e (u i n).toSnakeTime (u j n).toSnakeTime)
        atTop (𝓝 (headCovariance e (time i) (time j))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp hcov_e (time i, time j) ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hu i) δ hδ
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hu j) δ hδ
      refine ⟨max N₁ N₂, fun n hn => hcont ((u i n).toSnakeTime, (u j n).toSnakeTime) ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hN₁ n (le_of_max_le_left hn), hN₂ n (le_of_max_le_right hn)⟩
    exact ((hc i).mul (hc j)).mul hcov_lim
  have hRHS_lim : Tendsto (fun n => Complex.exp ((S n : ℝ) : ℂ)) atTop
      (𝓝 (Complex.exp ((S₀ : ℝ) : ℂ))) :=
    (Complex.continuous_exp.tendsto (S₀ : ℂ)).comp
      ((Complex.continuous_ofReal.tendsto S₀).comp hsum_lim)
  have heq_n : ∀ n,
      (∫ h, Complex.exp (Complex.I * (↑(∑ i, (c i n : ℝ) * h (u i n).toSnakeTime) : ℂ)) ∂μ) =
      Complex.exp (↑(- (∑ i, ∑ j, (c i n : ℝ) * (c j n : ℝ) *
        headCovariance e (u i n).toSnakeTime (u j n).toSnakeTime) / 2) : ℂ) :=
    fun n => he k (fun i => u i n) (fun i => c i n)
  simp_rw [heq_n] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-- The conditional distribution `condDistrib head excursion P` is a.e. centered Gaussian
with covariance `headCovariance e`. -/
lemma condDistrib_isCenteredGaussianPath {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {excursion head : Ω → SnakePath}
    (hexcm : Measurable excursion) (hheadm : Measurable head)
    (hhead : IsSnakeHead P excursion head) :
    ∀ᵐ e ∂(P.map excursion),
      IsCenteredGaussianPath (condDistrib head excursion P e) (headCovariance e) := by
  let κ := condDistrib head excursion P
  -- First prove the charFun identity for each fixed rational `(k, time, coef)` a.e. in `e`.
  have hrat_ae : ∀ (k : ℕ) (time : Fin k → RatSnakeTime) (coef : Fin k → ℚ),
      ∀ᵐ e ∂(P.map excursion),
        (∫ h, Complex.exp (Complex.I * (↑(∑ i, (coef i : ℝ) * h (time i).toSnakeTime) : ℂ)) ∂(κ e)) =
        Complex.exp (↑(- (∑ i, ∑ j, (coef i : ℝ) * (coef j : ℝ) *
          headCovariance e (time i).toSnakeTime (time j).toSnakeTime) / 2) : ℂ) := by
    intro k time coef
    let φ : SnakePath → ℂ := fun h =>
      Complex.exp (Complex.I * (↑(∑ i, (coef i : ℝ) * h (time i).toSnakeTime) : ℂ))
    let ψ : SnakePath → ℂ := fun e =>
      Complex.exp (↑(- (∑ i, ∑ j, (coef i : ℝ) * (coef j : ℝ) *
        headCovariance e (time i).toSnakeTime (time j).toSnakeTime) / 2) : ℂ)
    have hφ_cont : Continuous φ := continuous_exp_linComb (fun i => (time i).toSnakeTime) (fun i => (coef i : ℝ))
    have hφ_int : Integrable (fun ω => φ (head ω)) P := by
      refine Integrable.of_bound (hφ_cont.measurable.comp hheadm).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      dsimp only [φ]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    -- Show `ψ` is measurable and integrable under `P.map excursion`.
    have hψ_cont : Continuous ψ := by
      have hcov_cont : ∀ i j : Fin k,
          Continuous (fun e : SnakePath => headCovariance e (time i).toSnakeTime (time j).toSnakeTime) := by
        intro i j
        -- `e ↦ sInf (e '' I)` is 1-Lipschitz in sup norm!
        rw [Metric.continuous_iff]
        intro e₁ r hr
        refine ⟨r / 4, by linarith, fun e₂ hdist => ?_⟩
        set I := Set.Icc (min (time i).toSnakeTime (time j).toSnakeTime)
          (max (time i).toSnakeTime (time j).toSnakeTime)
        have hne : I.Nonempty := ⟨min _ _, le_rfl, min_le_max⟩
        have hbdd1 : BddBelow (e₁ '' I) := (isCompact_Icc.image e₁.continuous).bddBelow
        have hbdd2 : BddBelow (e₂ '' I) := (isCompact_Icc.image e₂.continuous).bddBelow
        have hle12 : sInf (e₂ '' I) ≤ sInf (e₁ '' I) + r / 4 := by
          have : sInf (e₂ '' I) - r / 4 ≤ sInf (e₁ '' I) := by
            refine le_csInf (hne.image e₁) ?_
            rintro _ ⟨u, hu, rfl⟩
            have hpt : |e₂ u - e₁ u| < r / 4 :=
              lt_of_le_of_lt (Real.dist_eq (e₂ u) (e₁ u) ▸ ContinuousMap.dist_apply_le_dist u) hdist
            have hinf : sInf (e₂ '' I) ≤ e₂ u := csInf_le hbdd2 ⟨u, hu, rfl⟩
            linarith [(abs_lt.mp hpt).2]
          linarith
        have hle21 : sInf (e₁ '' I) ≤ sInf (e₂ '' I) + r / 4 := by
          have : sInf (e₁ '' I) - r / 4 ≤ sInf (e₂ '' I) := by
            refine le_csInf (hne.image e₂) ?_
            rintro _ ⟨u, hu, rfl⟩
            have hpt : |e₂ u - e₁ u| < r / 4 :=
              lt_of_le_of_lt (Real.dist_eq (e₂ u) (e₁ u) ▸ ContinuousMap.dist_apply_le_dist u) hdist
            have hinf : sInf (e₁ '' I) ≤ e₁ u := csInf_le hbdd1 ⟨u, hu, rfl⟩
            linarith [(abs_lt.mp hpt).1]
          linarith
        change |2 * sInf (e₂ '' I) - 2 * sInf (e₁ '' I)| < r
        rw [abs_lt]; constructor <;> linarith
      have hsum_cont : Continuous (fun e : SnakePath =>
          - (∑ i, ∑ j, (coef i : ℝ) * (coef j : ℝ) *
            headCovariance e (time i).toSnakeTime (time j).toSnakeTime) / 2) := by
        refine (Continuous.neg ?_).div_const 2
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hcov_cont i j)
      exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp hsum_cont)
    have hφ_prod_int : Integrable (fun p : SnakePath × SnakePath => φ p.2)
        (P.map fun ω => (excursion ω, head ω)) := by
      refine Integrable.of_bound (hφ_cont.comp continuous_snd).aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun p => ?_
      dsimp only [φ]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hκ_int : Integrable (fun e => ∫ h, φ h ∂(κ e)) (P.map excursion) :=
      hφ_prod_int.integral_condDistrib_map hheadm.aemeasurable
    -- Check `ψ` is bounded by 1 a.e. under `P.map excursion`? Even better: `ψ` is integrable on `P.map excursion`
    -- because `∫ ω in A, ψ (excursion ω) ∂P = ∫ ω in A, φ (head ω) ∂P` on all measurable `A`!
    -- Wait: `ψ e = exp(-Q(e)/2)` is real and positive; if we show `ψ ∘ excursion` is integrable, or even simpler:
    -- `excursion ω ≥ 0`? Not needed! We can check `Integrable ψ (P.map excursion)` directly from `hhead` or bound `‖ψ e‖ ≤ 1`?
    -- Wait: `headCovariance e s t` could be negative if `e` takes negative values, EXCEPT `IsNormalizedExcursion` gives `e ≥ 0` a.s., OR
    -- even simpler: `ψ` is `Integrable`? Wait: `IsSnakeHead` has `∫ ω in event, ψ (excursion ω) ∂P` which for `event = Set.univ` equals `∫ ω, φ (head ω) ∂P` (so `ψ ∘ excursion` is integrable if nonzero, or we restrict to `{e | ‖ψ e‖ ≤ n}`!).
    -- YES! Testing on `A ∩ {e | ‖ψ e‖ ≤ n}` makes `ψ` bounded by `n`, hence integrable on `P.map excursion`!
    have hψ_bdd_eq : ∀ n : ℕ,
        ∀ᵐ e ∂(P.map excursion), ‖ψ e‖ ≤ (n : ℝ) → (∫ h, φ h ∂(κ e)) = ψ e := by
      intro n
      let S_n : Set SnakePath := {e | ‖ψ e‖ ≤ (n : ℝ)}
      have hSn_meas : MeasurableSet S_n :=
        (isClosed_le hψ_cont.norm continuous_const).measurableSet
      have hψ_int_n : Integrable (Set.indicator S_n ψ) (P.map excursion) := by
        refine Integrable.of_bound (hψ_cont.measurable.indicator hSn_meas).aestronglyMeasurable n ?_
        refine Filter.Eventually.of_forall fun e => ?_
        by_cases he : e ∈ S_n
        · rw [Set.indicator_of_mem he]; exact he
        · rw [Set.indicator_of_notMem he, norm_zero]; positivity
      have hκ_int_n : Integrable (Set.indicator S_n (fun e => ∫ h, φ h ∂(κ e))) (P.map excursion) :=
        hκ_int.indicator hSn_meas
      have heq_ae : Set.indicator S_n (fun e => ∫ h, φ h ∂(κ e)) =ᵐ[P.map excursion]
          Set.indicator S_n ψ := by
        refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := P.map excursion) ?_ ?_ ?_
        · intro s _ _; exact hκ_int_n.integrableOn
        · intro s _ _; exact hψ_int_n.integrableOn
        · intro A hA _
          rw [integral_indicator hSn_meas, integral_indicator hSn_meas,
              Measure.restrict_restrict hSn_meas]
          have hAS : MeasurableSet (S_n ∩ A) := hSn_meas.inter hA
          have hLHS : (∫ e in S_n ∩ A, (∫ h, φ h ∂(κ e)) ∂(P.map excursion)) =
              ∫ ω in excursion ⁻¹' (S_n ∩ A), φ (head ω) ∂P := by
            let F : SnakePath × SnakePath → ℂ := fun p => Set.indicator (S_n ∩ A) (fun _ => φ p.2) p.1
            have hF_meas : Measurable F :=
              (hφ_cont.measurable.comp measurable_snd).indicator (hAS.preimage measurable_fst)
            have hF_int_prod : Integrable F ((P.map excursion) ⊗ₘ κ) := by
              rw [compProd_map_condDistrib hheadm.aemeasurable]
              refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 ?_
              refine Filter.Eventually.of_forall fun p => ?_
              by_cases hp : p.1 ∈ S_n ∩ A
              · simp only [F, Set.indicator_of_mem hp, φ]
                rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
              · simp [F, Set.indicator_of_notMem hp]
            have h1 := Measure.integral_compProd hF_int_prod
            rw [compProd_map_condDistrib hheadm.aemeasurable] at h1
            rw [integral_map (hexcm.prodMk hheadm).aemeasurable hF_meas.aestronglyMeasurable] at h1
            have h2 : (∫ ω, F (excursion ω, head ω) ∂P) =
                ∫ ω in excursion ⁻¹' (S_n ∩ A), φ (head ω) ∂P := by
              rw [← integral_indicator (hAS.preimage hexcm)]
              refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
              by_cases hω : excursion ω ∈ S_n ∩ A
              · have hω' : ω ∈ excursion ⁻¹' (S_n ∩ A) := hω
                simp only [F, Set.indicator_of_mem hω, Set.indicator_of_mem hω']
              · have hω' : ω ∉ excursion ⁻¹' (S_n ∩ A) := hω
                simp only [F, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
            have h3 : (∫ e, (∫ h, F (e, h) ∂(κ e)) ∂(P.map excursion)) =
                ∫ e in S_n ∩ A, (∫ h, φ h ∂(κ e)) ∂(P.map excursion) := by
              rw [← integral_indicator hAS]
              refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
              by_cases he : e ∈ S_n ∩ A
              · simp [F, he]
              · simp [F, he]
            rw [← h3, ← h1, h2]
          rw [hLHS]
          have hcomap : @MeasurableSet Ω (MeasurableSpace.comap excursion (borel SnakePath))
              (excursion ⁻¹' (S_n ∩ A)) := ⟨S_n ∩ A, hAS, rfl⟩
          rw [hhead k (fun i => (time i).toSnakeTime) (fun i => (coef i : ℝ)) _ hcomap]
          rw [← setIntegral_map hAS hψ_cont.aestronglyMeasurable hexcm.aemeasurable]
      filter_upwards [heq_ae] with e he hmem
      have h1 : e ∈ S_n := hmem
      simpa [Set.indicator_of_mem h1] using he
    have hall_n : ∀ᵐ e ∂(P.map excursion), ∀ n : ℕ, ‖ψ e‖ ≤ (n : ℝ) → (∫ h, φ h ∂(κ e)) = ψ e :=
      ae_all_iff.mpr hψ_bdd_eq
    filter_upwards [hall_n] with e he
    obtain ⟨n, hn⟩ := exists_nat_ge ‖ψ e‖
    exact he n hn
  -- Intersect over all countable `(k, time, coef)`.
  have hall_rat : ∀ᵐ e ∂(P.map excursion),
      ∀ (k : ℕ) (time : Fin k → RatSnakeTime) (coef : Fin k → ℚ),
        (∫ h, Complex.exp (Complex.I * (↑(∑ i, (coef i : ℝ) * h (time i).toSnakeTime) : ℂ)) ∂(κ e)) =
        Complex.exp (↑(- (∑ i, ∑ j, (coef i : ℝ) * (coef j : ℝ) *
          headCovariance e (time i).toSnakeTime (time j).toSnakeTime) / 2) : ℂ) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro time
    rw [ae_all_iff]
    intro coef
    exact hrat_ae k time coef
  filter_upwards [hall_rat] with e he
  exact isCenteredGaussianPath_of_rat (κ e) e he

/-- Target event set `S_ε` in `SnakePath` for Step 1. -/
def headEventSet (ε : ℝ) : Set SnakePath :=
  {h | (∀ u : SnakeTime, (u : ℝ) ≤ ε ^ 2 → h u ∈ Set.Icc (-ε) ε) ∧
       (∀ u : SnakeTime, -ε ≤ h u) ∧
       (∀ u : SnakeTime, ε ^ 2 + ε ^ 4 ≤ (u : ℝ) → (u : ℝ) ≤ 1 - ε ^ 4 → 3 ≤ h u)}

lemma isClosed_headEventSet (ε : ℝ) : IsClosed (headEventSet ε) := by
  have h1 : IsClosed {h : SnakePath | ∀ u : SnakeTime, (u : ℝ) ≤ ε ^ 2 → h u ∈ Set.Icc (-ε) ε} := by
    have : {h : SnakePath | ∀ u : SnakeTime, (u : ℝ) ≤ ε ^ 2 → h u ∈ Set.Icc (-ε) ε} =
        ⋂ u : SnakeTime, ⋂ (_ : (u : ℝ) ≤ ε ^ 2), (fun h : SnakePath => h u) ⁻¹' Set.Icc (-ε) ε := by
      ext h; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_Icc.preimage (continuous_eval_const u)
  have h2 : IsClosed {h : SnakePath | ∀ u : SnakeTime, -ε ≤ h u} := by
    have : {h : SnakePath | ∀ u : SnakeTime, -ε ≤ h u} =
        ⋂ u : SnakeTime, (fun h : SnakePath => h u) ⁻¹' Set.Ici (-ε) := by
      ext h; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_Ici.preimage (continuous_eval_const u)
  have h3 : IsClosed {h : SnakePath | ∀ u : SnakeTime, ε ^ 2 + ε ^ 4 ≤ (u : ℝ) → (u : ℝ) ≤ 1 - ε ^ 4 → 3 ≤ h u} := by
    have : {h : SnakePath | ∀ u : SnakeTime, ε ^ 2 + ε ^ 4 ≤ (u : ℝ) → (u : ℝ) ≤ 1 - ε ^ 4 → 3 ≤ h u} =
        ⋂ u : SnakeTime, ⋂ (_ : ε ^ 2 + ε ^ 4 ≤ (u : ℝ)), ⋂ (_ : (u : ℝ) ≤ 1 - ε ^ 4),
          (fun h : SnakePath => h u) ⁻¹' Set.Ici 3 := by
      ext h; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_Ici.preimage (continuous_eval_const u)
  exact h1.inter (h2.inter h3)

/-- Step 1: `P (head ⁻¹' headEventSet ε) > 0`. -/
lemma step1_prob_E_pos {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {excursion head : Ω → SnakePath}
    (hexcm : Measurable excursion) (hheadm : Measurable head)
    (hexc : IsNormalizedExcursion P excursion) (hhead : IsSnakeHead P excursion head)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 200) :
    0 < P (head ⁻¹' headEventSet ε) := by
  let κ := condDistrib head excursion P
  let e₀ := targetExcursionPath ε hε0 hε
  let U : Set SnakePath := Metric.ball e₀ (ε / 16)
  have hU_meas : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hS_meas : MeasurableSet (headEventSet ε) := (isClosed_headEventSet ε).measurableSet
  have hU_pos : 0 < (P.map excursion) U := by
    rw [Measure.map_apply hexcm hU_meas]
    exact excursion_ball_pos hexc ε hε0 hε
  have hκ_gauss := condDistrib_isCenteredGaussianPath hexcm hheadm hhead
  have he₀_b := targetExcursionPath_bounds ε hε0 hε
  let half : SnakeTime := ⟨1 / 2, by norm_num, by norm_num⟩
  -- For a.e. `e ∈ U`, `κ e (headEventSet ε) > 0`.
  have hκ_pos_ae : ∀ᵐ e ∂((P.map excursion).restrict U), 0 < κ e (headEventSet ε) := by
    have h1 := ae_restrict_of_ae (s := U) hκ_gauss
    have h2 : ∀ᵐ e ∂((P.map excursion).restrict U), e ∈ U := ae_restrict_mem hU_meas
    filter_upwards [h1, h2] with e he_gauss heU
    let h_e : SnakePath :=
      ⟨fun u : SnakeTime => 2 * headCovariance e u half,
        continuous_const.mul ((continuous_headCovariance e).comp (continuous_id.prodMk continuous_const))⟩
    have hball_pos : 0 < κ e (Metric.ball h_e (ε / 2)) :=
      centered_gaussian_cameron_martin_pos he_gauss (headCovariance_symm e)
        (m := 1) (fun _ => half) (fun _ => 2) h_e (fun u => by simp [h_e]) (by linarith)
    refine lt_of_lt_of_le hball_pos (measure_mono fun h hh => ?_)
    have hh_pt : ∀ u : SnakeTime, |h u - h_e u| < ε / 2 := fun u =>
      lt_of_le_of_lt (Real.dist_eq (h u) (h_e u) ▸ ContinuousMap.dist_apply_le_dist u) hh
    have he_pt : ∀ u : SnakeTime, |e u - e₀ u| < ε / 16 := fun u =>
      lt_of_le_of_lt (Real.dist_eq (e u) (e₀ u) ▸ ContinuousMap.dist_apply_le_dist u) heU
    have he_low : ∀ u : SnakeTime, -(ε / 16) ≤ e u := fun u => by
      have := (abs_lt.mp (he_pt u)).1
      linarith [he₀_b.1 u]
    have hh_e_low : ∀ u : SnakeTime, -(ε / 4) ≤ h_e u := by
      intro u
      change -(ε / 4) ≤ 2 * (2 * sInf (e '' Set.Icc (min u half) (max u half)))
      have hne : (e '' Set.Icc (min u half) (max u half)).Nonempty :=
        ⟨e (min u half), min u half, ⟨le_rfl, min_le_max⟩, rfl⟩
      have hinf : -(ε / 16) ≤ sInf (e '' Set.Icc (min u half) (max u half)) :=
        le_csInf hne (by rintro _ ⟨v, _, rfl⟩; exact he_low v)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      have hlow : -ε ≤ h u := by linarith [(abs_lt.mp (hh_pt u)).1, hh_e_low u]
      have hup : h u ≤ ε := by
        have hbdd : BddBelow (e '' Set.Icc (min u half) (max u half)) :=
          (isCompact_Icc.image e.continuous).bddBelow
        have hu_mem : u ∈ Set.Icc (min u half) (max u half) := ⟨min_le_left _ _, le_max_left _ _⟩
        have hinf : sInf (e '' Set.Icc (min u half) (max u half)) ≤ e u :=
          csInf_le hbdd ⟨u, hu_mem, rfl⟩
        have heu : e u < ε / 8 := by linarith [(abs_lt.mp (he_pt u)).2, he₀_b.2.2.1 u hu]
        have hheu : h_e u < ε / 2 := by
          change 2 * (2 * sInf (e '' Set.Icc (min u half) (max u half))) < ε / 2
          linarith
        linarith [(abs_lt.mp (hh_pt u)).2]
      exact ⟨hlow, hup⟩
    · intro u
      linarith [(abs_lt.mp (hh_pt u)).1, hh_e_low u]
    · intro u hu1 hu2
      have hε2 : ε ^ 2 < 1 / 40000 := by nlinarith
      have hε4 : ε ^ 4 < 1 / 40000 := by
        have : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
        rw [this]; nlinarith
      have hhalf1 : ε ^ 2 + ε ^ 4 ≤ (half : ℝ) := by
        change ε ^ 2 + ε ^ 4 ≤ 1 / 2; linarith
      have hhalf2 : (half : ℝ) ≤ 1 - ε ^ 4 := by
        change (1 / 2 : ℝ) ≤ 1 - ε ^ 4; linarith
      have hne : (e '' Set.Icc (min u half) (max u half)).Nonempty :=
        ⟨e (min u half), min u half, ⟨le_rfl, min_le_max⟩, rfl⟩
      have hinf : 1 - ε / 16 ≤ sInf (e '' Set.Icc (min u half) (max u half)) := by
        refine le_csInf hne ?_
        rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
        have hv1' : ε ^ 2 + ε ^ 4 ≤ (v : ℝ) := le_trans (le_min hu1 hhalf1) hv1
        have hv2' : (v : ℝ) ≤ 1 - ε ^ 4 := le_trans hv2 (max_le hu2 hhalf2)
        have he0v : e₀ v = 1 := he₀_b.2.2.2 v hv1' hv2'
        linarith [(abs_lt.mp (he_pt v)).1]
      have hheu : 4 - ε / 4 ≤ h_e u := by
        change 4 - ε / 4 ≤ 2 * (2 * sInf (e '' Set.Icc (min u half) (max u half)))
        linarith
      linarith [(abs_lt.mp (hh_pt u)).1]
  -- Integrate `κ e (headEventSet ε)` over `P.map excursion`.
  have hlaw : P (head ⁻¹' headEventSet ε) = ∫⁻ e, κ e (headEventSet ε) ∂(P.map excursion) := by
    have hcomp := condDistrib_comp_map (μ := P) hexcm.aemeasurable hheadm.aemeasurable
    have h1 := congr_arg (fun m => m (headEventSet ε)) hcomp
    rw [Measure.map_apply hheadm hS_meas, Measure.bind_apply hS_meas (Kernel.aemeasurable _)] at h1
    exact h1.symm
  rw [hlaw]
  calc (0 : ℝ≥0∞)
      < ∫⁻ e in U, κ e (headEventSet ε) ∂(P.map excursion) := by
        rw [lintegral_pos_iff_support (Kernel.measurable_coe κ hS_meas)]
        have hsupp_ae : ∀ᵐ e ∂((P.map excursion).restrict U),
            e ∈ Function.support (fun e => κ e (headEventSet ε)) := by
          filter_upwards [hκ_pos_ae] with e he
          exact ne_of_gt he
        have hmeas_eq : ((P.map excursion).restrict U) (Function.support (fun e => κ e (headEventSet ε))) =
            ((P.map excursion).restrict U) Set.univ :=
          measure_congr (by
            filter_upwards [hsupp_ae] with e he
            exact propext ⟨fun _ => trivial, fun _ => he⟩)
        rw [hmeas_eq, Measure.restrict_apply_univ]
        exact hU_pos
    _ ≤ ∫⁻ e, κ e (headEventSet ε) ∂(P.map excursion) := setLIntegral_le_lintegral U _

/-! ### Section 3: Step 2 (`∃ s : ℝ≥0, 0 < s ∧ P(A_s) > 0`) -/

/-- Almost surely `head ω 0 = 0`. -/
lemma head_zero_ae {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {excursion head : Ω → SnakePath}
    (hheadm : Measurable head)
    (hexc : IsNormalizedExcursion P excursion) (hhead : IsSnakeHead P excursion head) :
    ∀ᵐ ω ∂P, head ω ⟨0, by norm_num, by norm_num⟩ = 0 := by
  let t0 : SnakeTime := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨noise, hBM, _, hae⟩ := hexc
  have hexc0 : ∀ᵐ ω ∂P, excursion ω t0 = 0 := by
    have h0 : ∀ᵐ ω ∂P, ∀ i : Fin 3, noise i 0 ω = 0 :=
      ae_all_iff.mpr fun i => (hBM i).eval_zero_ae_eq_zero
    filter_upwards [hae, h0] with ω hω hω0
    rw [hω t0]
    simp [t0, hω0]
  have hcov0 : ∀ᵐ ω ∂P, headCovariance (excursion ω) t0 t0 = 0 := by
    filter_upwards [hexc0] with ω hω
    simp [headCovariance, hω]
  have hmeas0 : Measurable (fun ω => head ω t0) := (continuous_eval_const t0).measurable.comp hheadm
  have hlaw : P.map (fun ω => head ω t0) = Measure.dirac 0 := by
    have : IsFiniteMeasure (P.map (fun ω => head ω t0)) := Measure.isFiniteMeasure_map P _
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, charFun_apply_real,
        integral_map hmeas0.aemeasurable (by fun_prop), integral_dirac]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    have hrew : ∀ ω, Complex.exp ((t : ℂ) * (head ω t0 : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (↑(∑ _i : Fin 1, t * head ω t0) : ℂ)) := by
      intro ω; simp [mul_comm]
    simp_rw [hrew]
    have h := hhead 1 (fun _ => t0) (fun _ => t) Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    rw [h]
    have h1 : (fun ω => Complex.exp (↑(- (∑ _i : Fin 1, ∑ _j : Fin 1,
        t * t * headCovariance (excursion ω) t0 t0) / 2) : ℂ)) =ᵐ[P] fun _ => (1 : ℂ) := by
      filter_upwards [hcov0] with ω hω
      simp [hω]
    rw [integral_congr_ae h1]
    simp
  have hnull : (P.map (fun ω => head ω t0)) ({0}ᶜ : Set ℝ) = 0 := by
    rw [hlaw, Measure.dirac_apply' _ (MeasurableSet.compl (measurableSet_singleton 0))]
    simp
  rw [Measure.map_apply hmeas0 (MeasurableSet.compl (measurableSet_singleton 0))] at hnull
  exact ae_iff.mpr hnull

/-- The total mass of `translatedOccupation h` is `1`, and `F` is integrable with `∫ F = 1`,
`0 ≤ ∫_{(-∞, u]} F ≤ 1`, and `u ↦ ∫_{(-∞, u]} F` is continuous. -/
lemma translatedOccupation_mass_props (h : SnakePath) (F : ℝ → ℝ)
    (hFcont : Continuous F) (hFnn : ∀ t, 0 ≤ F t)
    (hdens : volume.withDensity (fun t => ENNReal.ofReal (F t)) = translatedOccupation h) :
    Integrable F volume ∧
    (∀ u : ℝ, 0 ≤ ∫ t in Set.Iic u, F t ∧ ∫ t in Set.Iic u, F t ≤ 1) ∧
    Continuous (fun u : ℝ => ∫ t in Set.Iic u, F t) := by
  have hsub_meas : ∀ S : Set ℝ, MeasurableSet S →
      (Measure.comap (fun t : SnakeTime => (t : ℝ)) volume) ((fun t : SnakeTime => (t : ℝ)) ⁻¹' S) =
      volume (S ∩ Set.Icc (0 : ℝ) 1) := by
    intro S hS
    rw [Measure.comap_apply _ Subtype.val_injective
        (fun s hs => MeasurableEmbedding.subtype_coe measurableSet_Icc |>.measurableSet_image.mpr hs)
        _ (hS.preimage continuous_subtype_val.measurable)]
    congr 1
    ext x
    simp [and_comm]
  have hmeas_shift : Measurable (fun t : SnakeTime => h t - sInf (Set.range h)) :=
    (h.continuous.sub continuous_const).measurable
  have huniv : translatedOccupation h Set.univ = 1 := by
    rw [translatedOccupation, Measure.map_apply hmeas_shift MeasurableSet.univ]
    have hpre : (fun t : SnakeTime => h t - sInf (Set.range h)) ⁻¹' Set.univ =
        (fun t : SnakeTime => (t : ℝ)) ⁻¹' Set.univ := rfl
    rw [hpre, hsub_meas Set.univ MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num
  have hlint_univ : ∫⁻ t, ENNReal.ofReal (F t) ∂volume = 1 := by
    have h1 := congr_arg (fun m => m Set.univ) hdens
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, huniv] at h1
    exact h1
  have hFint : Integrable F volume := by
    refine ⟨hFcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t => ‖F t‖ₑ) = fun t => ENNReal.ofReal (F t) := by
      ext t; rw [Real.enorm_eq_ofReal (hFnn t)]
    rw [heq, hlint_univ]
    exact ENNReal.one_lt_top
  have hint_univ : ∫ t, F t ∂volume = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hFint (Filter.Eventually.of_forall hFnn)
    rw [hlint_univ] at h1
    have hnn : 0 ≤ ∫ t, F t ∂volume := integral_nonneg hFnn
    exact (ENNReal.ofReal_eq_one.mp h1)
  have hmass_bounds : ∀ u : ℝ, 0 ≤ ∫ t in Set.Iic u, F t ∧ ∫ t in Set.Iic u, F t ≤ 1 := by
    intro u
    refine ⟨setIntegral_nonneg measurableSet_Iic (fun t _ => hFnn t), ?_⟩
    rw [← hint_univ]
    exact setIntegral_le_integral hFint (Filter.Eventually.of_forall hFnn)
  have hmass_cont : Continuous (fun u : ℝ => ∫ t in Set.Iic u, F t) := by
    rw [continuous_iff_continuousAt]
    intro u
    -- For `v` near `u`, `|(∫_{Iic v} F) - (∫_{Iic u} F)| = |∫_{u}^{v} F|`.
    have hdiff : ∀ v : ℝ, (∫ t in Set.Iic v, F t) - (∫ t in Set.Iic u, F t) =
        ∫ t in u..v, F t := by
      intro v
      rcases le_total u v with huv | hvu
      · rw [intervalIntegral.integral_of_le huv]
        have hdisj : Disjoint (Set.Iic u) (Set.Ioc u v) := Set.Iic_disjoint_Ioc le_rfl
        have hunion : Set.Iic u ∪ Set.Ioc u v = Set.Iic v := Set.Iic_union_Ioc_eq_Iic huv
        have hadd := setIntegral_union hdisj measurableSet_Ioc hFint.integrableOn hFint.integrableOn
        rw [hunion] at hadd
        linarith
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hvu]
        have hdisj : Disjoint (Set.Iic v) (Set.Ioc v u) := Set.Iic_disjoint_Ioc le_rfl
        have hunion : Set.Iic v ∪ Set.Ioc v u = Set.Iic u := Set.Iic_union_Ioc_eq_Iic hvu
        have hadd := setIntegral_union hdisj measurableSet_Ioc hFint.integrableOn hFint.integrableOn
        rw [hunion] at hadd
        linarith
    have hcont_int : Continuous (fun v : ℝ => ∫ t in u..v, F t) :=
      intervalIntegral.continuous_primitive (fun a b => hFcont.intervalIntegrable a b) u
    have heq : (fun v : ℝ => ∫ t in Set.Iic v, F t) =
        fun v => (∫ t in Set.Iic u, F t) + ∫ t in u..v, F t := by
      ext v; linarith [hdiff v]
    rw [heq]
    exact (continuous_const.add hcont_int).continuousAt
  exact ⟨hFint, hmass_bounds, hmass_cont⟩

/-- On `headEventSet ε` with `head 0 = 0`, the density `F` satisfies `∫_0^{2ε} F ≥ ε²`
and `∫_{2ε}^{3ε} F ≤ 2ε⁴`. -/
lemma occupation_integral_bounds (h : SnakePath) (F : ℝ → ℝ) (ε : ℝ)
    (hε0 : 0 < ε) (hε : ε < 1 / 200)
    (hE : h ∈ headEventSet ε)
    (h0 : h ⟨0, by norm_num, by norm_num⟩ = 0)
    (hFcont : Continuous F) (hFnn : ∀ t, 0 ≤ F t)
    (hdens : volume.withDensity (fun t => ENNReal.ofReal (F t)) = translatedOccupation h) :
    ε ^ 2 ≤ (∫ t in (0 : ℝ)..(2 * ε), F t) ∧
    (∫ t in (2 * ε)..(3 * ε), F t) ≤ 2 * ε ^ 4 := by
  have hε2 : ε ^ 2 < 1 / 40000 := by nlinarith
  have hε4 : ε ^ 4 < 1 / 40000 := by
    have : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  let M : ℝ := sInf (Set.range h)
  have hbdd : BddBelow (Set.range h) :=
    (isCompact_univ.image h.continuous).bddBelow.mono (by simp)
  have hM_le0 : M ≤ 0 := by
    have : M ≤ h ⟨0, by norm_num, by norm_num⟩ := csInf_le hbdd ⟨_, rfl⟩
    linarith
  have hM_ge : -ε ≤ M := le_csInf (Set.range_nonempty h) (by rintro _ ⟨u, rfl⟩; exact hE.2.1 u)
  have hsub_meas : ∀ S : Set ℝ, MeasurableSet S →
      (Measure.comap (fun t : SnakeTime => (t : ℝ)) volume) ((fun t : SnakeTime => (t : ℝ)) ⁻¹' S) =
      volume (S ∩ Set.Icc (0 : ℝ) 1) := by
    intro S hS
    rw [Measure.comap_apply _ Subtype.val_injective
        (fun s hs => MeasurableEmbedding.subtype_coe measurableSet_Icc |>.measurableSet_image.mpr hs)
        _ (hS.preimage continuous_subtype_val.measurable)]
    congr 1; ext x; simp [and_comm]
  have hFint := (translatedOccupation_mass_props h F hFcont hFnn hdens).1
  constructor
  · -- Lower bound: `∫_0^{2ε} F ≥ ε²`.
    have hmeas_shift : Measurable (fun t : SnakeTime => h t - sInf (Set.range h)) :=
      (h.continuous.sub continuous_const).measurable
    have h1 := congr_arg (fun m => m (Set.Icc (0 : ℝ) (2 * ε))) hdens
    rw [withDensity_apply _ measurableSet_Icc, translatedOccupation,
        Measure.map_apply hmeas_shift measurableSet_Icc] at h1
    have hsub : (fun t : SnakeTime => (t : ℝ)) ⁻¹' Set.Icc (0 : ℝ) (ε ^ 2) ⊆
        (fun t : SnakeTime => h t - M) ⁻¹' Set.Icc (0 : ℝ) (2 * ε) := by
      intro u hu
      have hu' : (u : ℝ) ≤ ε ^ 2 := hu.2
      have hhu := hE.1 u hu'
      have hgeM : M ≤ h u := csInf_le hbdd ⟨u, rfl⟩
      exact ⟨by linarith, by linarith [hhu.2]⟩
    have hle_enn : ENNReal.ofReal (ε ^ 2) ≤ ∫⁻ t in Set.Icc (0 : ℝ) (2 * ε), ENNReal.ofReal (F t) := by
      rw [h1]
      calc ENNReal.ofReal (ε ^ 2)
          = volume (Set.Icc (0 : ℝ) (ε ^ 2) ∩ Set.Icc (0 : ℝ) 1) := by
            rw [Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl (by linarith)),
                Real.volume_Icc, sub_zero]
        _ = (Measure.comap (fun t : SnakeTime => (t : ℝ)) volume)
              ((fun t : SnakeTime => (t : ℝ)) ⁻¹' Set.Icc (0 : ℝ) (ε ^ 2)) :=
            (hsub_meas _ measurableSet_Icc).symm
        _ ≤ (Measure.comap (fun t : SnakeTime => (t : ℝ)) volume)
              ((fun t : SnakeTime => h t - M) ⁻¹' Set.Icc (0 : ℝ) (2 * ε)) :=
            measure_mono hsub
    rw [← ofReal_integral_eq_lintegral_ofReal hFint.integrableOn (Filter.Eventually.of_forall hFnn)] at hle_enn
    have hle_real := (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Icc (fun t _ => hFnn t))).mp hle_enn
    rw [intervalIntegral.integral_of_le (by linarith),
        ← integral_Icc_eq_integral_Ioc]
    exact hle_real
  · -- Upper bound: `∫_{2ε}^{3ε} F ≤ 2ε⁴`.
    have hmeas_shift : Measurable (fun t : SnakeTime => h t - sInf (Set.range h)) :=
      (h.continuous.sub continuous_const).measurable
    have h1 := congr_arg (fun m => m (Set.Ioo (2 * ε) (3 * ε))) hdens
    rw [withDensity_apply _ measurableSet_Ioo, translatedOccupation,
        Measure.map_apply hmeas_shift measurableSet_Ioo] at h1
    have hsub : (fun t : SnakeTime => h t - M) ⁻¹' Set.Ioo (2 * ε) (3 * ε) ⊆
        (fun t : SnakeTime => (t : ℝ)) ⁻¹' (Set.Icc (ε ^ 2) (ε ^ 2 + ε ^ 4) ∪ Set.Icc (1 - ε ^ 4) 1) := by
      intro u hu
      have hu1 : 2 * ε < h u - M := hu.1
      have hu2 : h u - M < 3 * ε := hu.2
      by_cases hleft : (u : ℝ) ≤ ε ^ 2
      · exfalso
        have hhu := hE.1 u hleft
        linarith [hhu.2]
      · by_cases hmid : (u : ℝ) ≤ ε ^ 2 + ε ^ 4
        · left; exact ⟨le_of_lt (not_le.mp hleft), hmid⟩
        · by_cases hright : (u : ℝ) ≤ 1 - ε ^ 4
          · exfalso
            have hhu := hE.2.2 u (le_of_lt (not_le.mp hmid)) hright
            linarith
          · right; exact ⟨le_of_lt (not_le.mp hright), u.2.2⟩
    have hle_enn : ∫⁻ t in Set.Ioo (2 * ε) (3 * ε), ENNReal.ofReal (F t) ≤ ENNReal.ofReal (2 * ε ^ 4) := by
      rw [h1]
      calc (Measure.comap (fun t : SnakeTime => (t : ℝ)) volume)
              ((fun t : SnakeTime => h t - M) ⁻¹' Set.Ioo (2 * ε) (3 * ε))
          ≤ (Measure.comap (fun t : SnakeTime => (t : ℝ)) volume)
              ((fun t : SnakeTime => (t : ℝ)) ⁻¹' (Set.Icc (ε ^ 2) (ε ^ 2 + ε ^ 4) ∪ Set.Icc (1 - ε ^ 4) 1)) :=
            measure_mono hsub
        _ = volume ((Set.Icc (ε ^ 2) (ε ^ 2 + ε ^ 4) ∪ Set.Icc (1 - ε ^ 4) 1) ∩ Set.Icc (0 : ℝ) 1) :=
            hsub_meas _ (measurableSet_Icc.union measurableSet_Icc)
        _ ≤ volume (Set.Icc (ε ^ 2) (ε ^ 2 + ε ^ 4) ∪ Set.Icc (1 - ε ^ 4) 1) :=
            measure_mono Set.inter_subset_left
        _ ≤ volume (Set.Icc (ε ^ 2) (ε ^ 2 + ε ^ 4)) + volume (Set.Icc (1 - ε ^ 4) 1) :=
            measure_union_le _ _
        _ = ENNReal.ofReal (ε ^ 4) + ENNReal.ofReal (ε ^ 4) := by
            rw [Real.volume_Icc, Real.volume_Icc]
            congr 1 <;> ring_nf
        _ = ENNReal.ofReal (2 * ε ^ 4) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hFint.integrableOn (Filter.Eventually.of_forall hFnn)] at hle_enn
    have hle_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact hle_real

/-- 1D calculus lemma: from `∫_0^{2ε} F ≥ ε²` and `∫_{2ε}^{3ε} F ≤ 2ε⁴` with `F ∈ C¹`, `F ≥ 0`,
there exists a rational `q ∈ (0, 7ε)` with `0 < F q < ε` and `-1/4 < deriv F q < -1/16`. -/
lemma exists_good_rational_of_integrals (F : ℝ → ℝ) (ε : ℝ)
    (hε0 : 0 < ε) (hε : ε < 1 / 200)
    (hFc1 : ContDiff ℝ 1 F) (hFnn : ∀ t, 0 ≤ F t)
    (hint1 : ε ^ 2 ≤ ∫ t in (0 : ℝ)..(2 * ε), F t)
    (hint2 : (∫ t in (2 * ε)..(3 * ε), F t) ≤ 2 * ε ^ 4) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 7 * ε ∧
      0 < F q ∧ F q < ε ∧ -1 / 4 < deriv F q ∧ deriv F q < -1 / 16 := by
  have hFcont : Continuous F := hFc1.continuous
  have hFdiff : Differentiable ℝ F := hFc1.differentiable one_ne_zero
  have hF'cont : Continuous (deriv F) := hFc1.continuous_deriv le_rfl
  -- Step A: `∃ a ∈ [0, 2ε], ε / 2 ≤ F a`.
  have ha_ex : ∃ a ∈ Set.Icc (0 : ℝ) (2 * ε), ε / 2 ≤ F a := by
    by_contra h
    push Not at h
    -- Since `F` is continuous on compact `[0, 2ε]` and `< ε/2`, its max is `< ε/2`.
    obtain ⟨m, hm_mem, hm_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * ε)).exists_isMaxOn ⟨0, le_rfl, by linarith⟩ hFcont.continuousOn
    have hm_lt : F m < ε / 2 := h m hm_mem
    have hle : (∫ t in (0 : ℝ)..(2 * ε), F t) ≤ ∫ _t in (0 : ℝ)..(2 * ε), F m := by
      refine intervalIntegral.integral_mono_on (by linarith) (hFcont.intervalIntegrable _ _)
        intervalIntegrable_const (fun t ht => hm_max ht)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    nlinarith
  obtain ⟨a, ha_mem, ha_ge⟩ := ha_ex
  -- Step B: `∃ b ∈ [2ε, 3ε], F b ≤ 2 * ε ^ 3`.
  have hb_ex : ∃ b ∈ Set.Icc (2 * ε) (3 * ε), F b ≤ 2 * ε ^ 3 := by
    by_contra h
    push Not at h
    obtain ⟨m, hm_mem, hm_min⟩ := (isCompact_Icc (a := 2 * ε) (b := 3 * ε)).exists_isMinOn ⟨2 * ε, le_rfl, by linarith⟩ hFcont.continuousOn
    have hm_gt : 2 * ε ^ 3 < F m := h m hm_mem
    have hle : (∫ _t in (2 * ε)..(3 * ε), F m) ≤ ∫ t in (2 * ε)..(3 * ε), F t := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hFcont.intervalIntegrable _ _) (fun t ht => hm_min ht)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    nlinarith
  obtain ⟨b, hb_mem, hb_le⟩ := hb_ex
  have hab : a < b := by
    rcases lt_or_eq_of_le (le_trans ha_mem.2 hb_mem.1) with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at ha_ge
      nlinarith [sq_nonneg ε]
  -- Step C: `x₀ = sSup {x ∈ [a, b] | ε / 2 ≤ F x}` satisfies `x₀ ∈ [a, b)`, `F x₀ = ε / 2`,
  -- and `∀ x ∈ (x₀, b], F x < ε / 2`.
  let S : Set ℝ := {x ∈ Set.Icc a b | ε / 2 ≤ F x}
  have hSne : S.Nonempty := ⟨a, ⟨le_rfl, le_of_lt hab⟩, ha_ge⟩
  have hSbdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  have hScl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hFcont)
  let x₀ : ℝ := sSup S
  have hx₀_mem : x₀ ∈ S := hScl.csSup_mem hSne hSbdd
  have hx₀_lt_b : x₀ < b := by
    rcases lt_or_eq_of_le hx₀_mem.1.2 with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at hx₀_mem; nlinarith [sq_nonneg ε, hx₀_mem.2]
  have hx₀_after : ∀ x ∈ Set.Ioc x₀ b, F x < ε / 2 := by
    intro x hx
    by_contra hge
    push Not at hge
    have hxS : x ∈ S := ⟨⟨le_trans hx₀_mem.1.1 (le_of_lt hx.1), hx.2⟩, hge⟩
    exact not_le.mpr hx.1 (le_csSup hSbdd hxS)
  have hx₀_val : F x₀ = ε / 2 := by
    refine le_antisymm ?_ hx₀_mem.2
    -- Approach `x₀` from the right inside `(x₀, b]`.
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hFcont.continuousAt (F x₀ - ε / 2) (by linarith)
    let x := min b (x₀ + δ / 2)
    have hx_mem : x ∈ Set.Ioc x₀ b := ⟨lt_min hx₀_lt_b (by linarith), min_le_left _ _⟩
    have hx_dist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx_mem.1)]
      linarith [min_le_right b (x₀ + δ / 2)]
    have hFx := hδ hx_dist
    rw [Real.dist_eq] at hFx
    linarith [(abs_lt.mp hFx).1, hx₀_after x hx_mem]
  -- Step D: MVT on `[x₀, b]` gives `c ∈ (x₀, b)` with `F c < ε / 2` and `deriv F c < -1 / 8`.
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_deriv_eq_slope F hx₀_lt_b hFcont.continuousOn
    (fun x _ => hFdiff.differentiableAt.differentiableWithinAt)
  have hFc_lt : F c < ε / 2 := hx₀_after c ⟨hc_mem.1, le_of_lt hc_mem.2⟩
  have hF'c_lt : deriv F c < -1 / 8 := by
    rw [hc_slope, hx₀_val]
    have hden_pos : 0 < b - x₀ := by linarith
    have hden_le : b - x₀ ≤ 3 * ε := by linarith [ha_mem.1, hx₀_mem.1.1, hb_mem.2]
    have hnum_neg : F b - ε / 2 ≤ 2 * ε ^ 3 - ε / 2 := by linarith
    rw [div_lt_iff₀ hden_pos]
    nlinarith [sq_nonneg ε]
  -- Step E: On `[c, c + 4ε]`, there exists `d ∈ (c, c + 4ε]` with `deriv F d > -1 / 8`.
  have hd_ex : ∃ d ∈ Set.Ioc c (c + 4 * ε), -1 / 8 < deriv F d := by
    by_contra h
    push Not at h
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_deriv_eq_slope F (by linarith : c < c + 4 * ε)
      hFcont.continuousOn (fun x _ => hFdiff.differentiableAt.differentiableWithinAt)
    have hξ_le : deriv F ξ ≤ -1 / 8 := h ξ ⟨hξ_mem.1, le_of_lt hξ_mem.2⟩
    rw [hξ_slope] at hξ_le
    have hdiff_le : F (c + 4 * ε) - F c ≤ (-1 / 8) * (4 * ε) := by
      have hpos : 0 < c + 4 * ε - c := by linarith
      have := (div_le_iff₀ hpos).mp hξ_le
      linarith
    linarith [hFnn (c + 4 * ε)]
  obtain ⟨d, hd_mem, hd_gt⟩ := hd_ex
  -- Step F: `s₀ = sInf {x ∈ [c, d] | -1/8 ≤ deriv F x}` satisfies `s₀ ∈ (0, 7ε)`,
  -- `deriv F s₀ = -1/8`, `0 < F s₀ < ε / 2`.
  let T : Set ℝ := {x ∈ Set.Icc c d | -1 / 8 ≤ deriv F x}
  have hTne : T.Nonempty := ⟨d, ⟨le_of_lt hd_mem.1, le_rfl⟩, le_of_lt hd_gt⟩
  have hTbdd : BddBelow T := ⟨c, fun x hx => hx.1.1⟩
  have hTcl : IsClosed T := isClosed_Icc.inter (isClosed_le continuous_const hF'cont)
  let s₀ : ℝ := sInf T
  have hs₀_mem : s₀ ∈ T := hTcl.csInf_mem hTne hTbdd
  have hc_lt_s₀ : c < s₀ := by
    rcases lt_or_eq_of_le hs₀_mem.1.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq] at hs₀_mem; linarith [hs₀_mem.2]
  have hs₀_before : ∀ x ∈ Set.Ico c s₀, deriv F x < -1 / 8 := by
    intro x hx
    by_contra hge
    push Not at hge
    have hxT : x ∈ T := ⟨⟨hx.1, le_trans (le_of_lt hx.2) hs₀_mem.1.2⟩, hge⟩
    exact not_le.mpr hx.2 (csInf_le hTbdd hxT)
  have hF's₀ : deriv F s₀ = -1 / 8 := by
    refine le_antisymm ?_ hs₀_mem.2
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hF'cont.continuousAt
      (deriv F s₀ - (-1 / 8)) (by linarith)
    let x := max c (s₀ - δ / 2)
    have hx_mem : x ∈ Set.Ico c s₀ := ⟨le_max_left _ _, max_lt hc_lt_s₀ (by linarith)⟩
    have hx_dist : dist x s₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_mem.2)]
      linarith [le_max_right c (s₀ - δ / 2)]
    have hF'x := hδ hx_dist
    rw [Real.dist_eq] at hF'x
    linarith [(abs_lt.mp hF'x).1, hs₀_before x hx_mem]
  have hFs₀_lt : F s₀ < ε / 2 := by
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_deriv_eq_slope F hc_lt_s₀
      hFcont.continuousOn (fun x _ => hFdiff.differentiableAt.differentiableWithinAt)
    have hξ_neg : deriv F ξ < 0 := by linarith [hs₀_before ξ ⟨le_of_lt hξ_mem.1, hξ_mem.2⟩]
    rw [hξ_slope, div_lt_iff₀ (by linarith : 0 < s₀ - c)] at hξ_neg
    linarith
  have hFs₀_pos : 0 < F s₀ := by
    -- Since `deriv F s₀ = -1/8 < 0`, `F (s₀ + δ) < F s₀` for small `δ > 0`, and `0 ≤ F (s₀ + δ)`.
    have hderiv := (hFdiff.differentiableAt (x := s₀)).hasDerivAt
    rw [hF's₀, hasDerivAt_iff_tendsto_slope_zero] at hderiv
    rw [Metric.tendsto_nhds] at hderiv
    have hev := hderiv (1 / 16) (by norm_num)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδpos, hδ⟩ := hev
    have hpt := hδ (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      (by simp; linarith)
    rw [Real.dist_eq, smul_eq_mul] at hpt
    have hslope_lt : (δ / 2)⁻¹ * (F (s₀ + δ / 2) - F s₀) < -1 / 16 := by linarith [(abs_lt.mp hpt).2]
    have hlt : F (s₀ + δ / 2) - F s₀ < 0 := by
      have hpos : 0 < δ / 2 := by linarith
      have : F (s₀ + δ / 2) - F s₀ < (-1 / 16) * (δ / 2) := by
        calc F (s₀ + δ / 2) - F s₀ = (δ / 2) * ((δ / 2)⁻¹ * (F (s₀ + δ / 2) - F s₀)) := by
              field_simp [hpos.ne']
          _ < (δ / 2) * (-1 / 16) := mul_lt_mul_of_pos_left hslope_lt hpos
          _ = (-1 / 16) * (δ / 2) := by ring
      linarith
    linarith [hFnn (s₀ + δ / 2)]
  have hs₀_pos : 0 < s₀ := by linarith [ha_mem.1, hx₀_mem.1.1, hc_mem.1]
  have hs₀_lt : s₀ < 7 * ε := by linarith [hc_mem.2, hb_mem.2, hd_mem.2, hs₀_mem.1.2]
  -- Step G: Continuity of `F` and `deriv F` at `s₀` gives a rational `q ∈ (0, 7ε)`.
  have hopen : IsOpen {x : ℝ | 0 < x ∧ x < 7 * ε ∧ 0 < F x ∧ F x < ε ∧
      -1 / 4 < deriv F x ∧ deriv F x < -1 / 16} := by
    refine (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_id continuous_const).inter
      ((isOpen_lt continuous_const hFcont).inter
      ((isOpen_lt hFcont continuous_const).inter
      ((isOpen_lt continuous_const hF'cont).inter
       (isOpen_lt hF'cont continuous_const)))))
  have hs₀_in : s₀ ∈ {x : ℝ | 0 < x ∧ x < 7 * ε ∧ 0 < F x ∧ F x < ε ∧
      -1 / 4 < deriv F x ∧ deriv F x < -1 / 16} :=
    ⟨hs₀_pos, hs₀_lt, hFs₀_pos, by linarith, by linarith, by linarith⟩
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hopen s₀ hs₀_in
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : s₀ < s₀ + r)
  have hq_in : (q : ℝ) ∈ Metric.ball s₀ r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  exact ⟨q, hrsub hq_in⟩

/-- Step 2: There exists a deterministic `s : ℝ≥0` with `0 < s` and `P(A_s) > 0`. -/
lemma step2_exists_s_pos {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {excursion head : Ω → SnakePath} {f : ℝ → Ω → ℝ}
    (hexcm : Measurable excursion) (hheadm : Measurable head)
    (hexc : IsNormalizedExcursion P excursion) (hhead : IsSnakeHead P excursion head)
    (hdens : ∀ᵐ ω ∂P, ContDiff ℝ 1 (fun t => f t ω) ∧ (∀ t, 0 ≤ f t ω) ∧
      (volume.withDensity (fun t => ENNReal.ofReal (f t ω))) = translatedOccupation (head ω))
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 200) :
    ∃ s : ℝ≥0, 0 < s ∧
      0 < P {ω | 0 < f (s : ℝ) ω ∧ f (s : ℝ) ω < ε ∧
        -1 / 4 < densityDerivative f (s : ℝ) ω ∧ densityDerivative f (s : ℝ) ω < -1 / 16} := by
  have hE_pos := step1_prob_E_pos hexcm hheadm hexc hhead ε hε0 hε
  have h0_ae := head_zero_ae hheadm hexc hhead
  let A : ℚ → Set Ω := fun q =>
    {ω | 0 < (q : ℝ) ∧ 0 < f (q : ℝ) ω ∧ f (q : ℝ) ω < ε ∧
      -1 / 4 < densityDerivative f (q : ℝ) ω ∧ densityDerivative f (q : ℝ) ω < -1 / 16}
  have hsub_ae : ∀ᵐ ω ∂P, ω ∈ head ⁻¹' headEventSet ε → ω ∈ ⋃ q : ℚ, A q := by
    filter_upwards [h0_ae, hdens] with ω hω0 ⟨hFc1, hFnn, hωdens⟩ hωE
    have ⟨hint1, hint2⟩ := occupation_integral_bounds (head ω) (fun t => f t ω) ε hε0 hε
      hωE hω0 hFc1.continuous hFnn hωdens
    obtain ⟨q, hq0, _, h1, h2, h3, h4⟩ := exists_good_rational_of_integrals
      (fun t => f t ω) ε hε0 hε hFc1 hFnn hint1 hint2
    exact Set.mem_iUnion.mpr ⟨q, hq0, h1, h2, h3, h4⟩
  have hunion_pos : 0 < P (⋃ q : ℚ, A q) := by
    have hle : P (head ⁻¹' headEventSet ε) ≤ P (⋃ q : ℚ, A q) := by
      have : (head ⁻¹' headEventSet ε) ≤ᵐ[P] (⋃ q : ℚ, A q) := hsub_ae
      exact measure_mono_ae this
    exact lt_of_lt_of_le hE_pos hle
  have hex_q : ∃ q : ℚ, 0 < P (A q) := by
    by_contra h
    push Not at h
    have h0 : P (⋃ q : ℚ, A q) = 0 :=
      measure_iUnion_null fun q => le_antisymm (h q) zero_le
    exact hunion_pos.ne' h0
  obtain ⟨q, hq_pos⟩ := hex_q
  have hq0 : 0 < (q : ℝ) := by
    by_contra hle
    have hempty : A q = ∅ := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hle h.1
    rw [hempty, measure_empty] at hq_pos
    exact lt_irrefl _ hq_pos
  refine ⟨Real.toNNReal (q : ℝ), Real.toNNReal_pos.mpr hq0, ?_⟩
  rw [Real.coe_toNNReal _ (le_of_lt hq0)]
  refine lt_of_lt_of_le hq_pos (measure_mono fun ω hω => hω.2)

/-! ### Section 4: Step 3 (Discrete stopped-martingale `L²` + Chebyshev contradiction) -/

/-- Grid refinement identity: `partitionPoint s t (m * N) (j * N + r) = partitionPoint u_j u_{j+1} N r`. -/
lemma partitionPoint_refine (s t : ℝ≥0) (m N j r : ℕ) (hm : 0 < m) (hN : 0 < N) :
    partitionPoint s t (m * N) (j * N + r) =
    partitionPoint (partitionPoint s t m j) (partitionPoint s t m (j + 1)) N r := by
  apply NNReal.eq
  simp only [partitionPoint, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsub : ((s + (j + 1 : ℕ) / (m : ℝ≥0) * (t - s)) - (s + (j : ℕ) / (m : ℝ≥0) * (t - s)) : ℝ≥0) =
      (1 : ℝ≥0) / (m : ℝ≥0) * (t - s) := by
    apply NNReal.eq
    have hle : s + (j : ℕ) / (m : ℝ≥0) * (t - s) ≤ s + (j + 1 : ℕ) / (m : ℝ≥0) * (t - s) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) zero_le
    rw [NNReal.coe_sub hle]
    push_cast
    field_simp [hm']
    ring
  rw [hsub]
  push_cast
  field_simp [hm', hN']
  ring

lemma partitionPoint_mono {s t : ℝ≥0} {n i j : ℕ} (hij : i ≤ j) :
    partitionPoint s t n i ≤ partitionPoint s t n j := by
  simp only [partitionPoint]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le

lemma partitionPoint_strictMono {s t : ℝ≥0} (hst : s < t) {n i j : ℕ} (hn : 0 < n) (hij : i < j) :
    partitionPoint s t n i < partitionPoint s t n j := by
  simp only [partitionPoint]
  apply add_lt_add_of_le_of_lt le_rfl
  have hts : 0 < t - s := tsub_pos_of_lt hst
  refine mul_lt_mul_of_pos_right ?_ hts
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hn)

lemma partitionPoint_zero (s t : ℝ≥0) (n : ℕ) : partitionPoint s t n 0 = s := by
  simp [partitionPoint]

lemma partitionPoint_self {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (hn : 0 < n) :
    partitionPoint s t n n = t := by
  apply NNReal.eq
  simp only [partitionPoint, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_sub hst]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn']
  ring

lemma partitionPoint_sub_succ {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((partitionPoint s t n (k + 1) : ℝ) - (partitionPoint s t n k : ℝ)) =
    ((t : ℝ) - (s : ℝ)) / (n : ℝ) := by
  simp only [partitionPoint, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_sub hst]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp [hn']
  ring

/-- Step 3: Derive a contradiction from `HasDiffusion` and `0 < P(A_s)`. -/
lemma step3_contradiction {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {head : Ω → SnakePath} {f : ℝ → Ω → ℝ} {g : ℝ × ℝ × ℝ → ℝ}
    (hdens : ∀ᵐ ω ∂P, ContDiff ℝ 1 (fun t => f t ω) ∧ (∀ t, 0 ≤ f t ω) ∧
      (volume.withDensity (fun t => ENNReal.ofReal (f t ω))) = translatedOccupation (head ω))
    (hgcont : Continuous g)
    (hdiff : HasDiffusion P g f)
    (M₀ : ℝ) (hM₀pos : 0 < M₀)
    (hg_bdd : ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Set.Icc (-1 : ℝ) 1 → p.2.1 ∈ Set.Icc (0 : ℝ) 2 →
      p.2.2 ∈ Set.Icc (0 : ℝ) 1 → |g p| ≤ M₀)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1 / 200) (hε2 : ε < 1 / (6000 * M₀)) (hε3 : ε < 1 / 256000)
    (s : ℝ≥0) (hs0 : 0 < s)
    (hAs_pos : 0 < P {ω | 0 < f (s : ℝ) ω ∧ f (s : ℝ) ω < ε ∧
      -1 / 4 < densityDerivative f (s : ℝ) ω ∧ densityDerivative f (s : ℝ) ω < -1 / 16}) :
    False := by
  classical
  obtain ⟨F, B, hB, hB_ad, hB_indep, hf_ad, hf'_ad, htendsto⟩ := hdiff
  let Δ : ℝ≥0 := Real.toNNReal (40 * ε)
  have hΔ_coe : (Δ : ℝ) = 40 * ε := Real.coe_toNNReal _ (by positivity)
  have hΔ_pos : (0 : ℝ≥0) < Δ := Real.toNNReal_pos.mpr (by positivity)
  let t : ℝ≥0 := s + Δ
  have hst : s < t := lt_add_of_pos_right s hΔ_pos
  have hst_le : s ≤ t := le_of_lt hst
  have ht_sub : (t : ℝ) - (s : ℝ) = 40 * ε := by
    simp only [t, NNReal.coe_add, hΔ_coe]; ring
  let A_s : Set Ω := {ω | 0 < f (s : ℝ) ω ∧ f (s : ℝ) ω < ε ∧
    -1 / 4 < densityDerivative f (s : ℝ) ω ∧ densityDerivative f (s : ℝ) ω < -1 / 16}
  have hAs_measF : MeasurableSet[F s] A_s := by
    have h1 : Measurable[F s] (fun ω => f (s : ℝ) ω) := (hf_ad s)
    have h2 : Measurable[F s] (fun ω => densityDerivative f (s : ℝ) ω) := (hf'_ad s)
    exact (measurableSet_lt measurable_const h1).inter
      ((measurableSet_lt h1 measurable_const).inter
      ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const)))
  have hAs_meas : MeasurableSet A_s := F.le s _ hAs_measF
  let G_dens : Set Ω := {ω | ContDiff ℝ 1 (fun u => f u ω) ∧ (∀ u, 0 ≤ f u ω) ∧
    (volume.withDensity (fun u => ENNReal.ofReal (f u ω))) = translatedOccupation (head ω)}
  -- Step 3a: Choose `m ≥ 1` so `P(B_m) ≥ P(A_s) / 2` by uniform continuity of `f, f'` on `[s, t]`.
  let B_set : ℕ → Set Ω := fun m =>
    A_s ∩ G_dens ∩ {ω | ∀ u ∈ Set.Icc (s : ℝ) (t : ℝ), ∀ v ∈ Set.Icc (s : ℝ) (t : ℝ),
      |u - v| ≤ (Δ : ℝ) / (m + 1 : ℝ) →
      |f u ω - f v ω| < ε / 2 ∧ |densityDerivative f u ω - densityDerivative f v ω| < 1 / 256}
  have hB_mono : Monotone B_set := by
    intro m₁ m₂ hm ω ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, fun u hu v hv huv => h3 u hu v hv ?_⟩
    exact le_trans huv (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hm 1))
  have hB_cover : A_s ∩ G_dens ⊆ ⋃ m : ℕ, B_set m := by
    intro ω ⟨hωA, hωG⟩
    have hFc1 : ContDiff ℝ 1 (fun u => f u ω) := hωG.1
    have hf_uc := (isCompact_Icc (a := (s : ℝ)) (b := (t : ℝ))).uniformContinuousOn_of_continuous
      hFc1.continuous.continuousOn
    have hf'_uc := (isCompact_Icc (a := (s : ℝ)) (b := (t : ℝ))).uniformContinuousOn_of_continuous
      (hFc1.continuous_deriv le_rfl).continuousOn
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff.mp hf'_uc (1 / 256) (by norm_num)
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨m, hm⟩ := exists_nat_gt ((Δ : ℝ) / δ)
    refine Set.mem_iUnion.mpr ⟨m, ⟨hωA, hωG⟩, fun u hu v hv huv => ?_⟩
    have hlt_δ : |u - v| < δ := by
      have hm1 : (Δ : ℝ) / δ < (m + 1 : ℝ) := by linarith
      have hdiv : (Δ : ℝ) / (m + 1 : ℝ) < δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
        have := (div_lt_iff₀ hδ).mp hm1
        linarith
      exact lt_of_le_of_lt huv hdiv
    exact ⟨h1 u hu v hv (lt_of_lt_of_le hlt_δ (min_le_left _ _)),
           h2 u hu v hv (lt_of_lt_of_le hlt_δ (min_le_right _ _))⟩
  have hP_AsG : P (A_s ∩ G_dens) = P A_s :=
    measure_congr (by filter_upwards [hdens] with ω hω; exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩)
  have hP_union : P A_s ≤ P (⋃ m : ℕ, B_set m) := by
    rw [← hP_AsG]; exact measure_mono hB_cover
  have hAs_lt_top : P A_s < ⊤ := measure_lt_top P A_s
  have hhalf_lt : P A_s / 2 < P (⋃ m : ℕ, B_set m) := by
    refine lt_of_lt_of_le ?_ hP_union
    exact ENNReal.half_lt_self hAs_pos.ne' hAs_lt_top.ne
  have htend_B := tendsto_measure_iUnion_atTop (μ := P) hB_mono
  have hev_B := (tendsto_order.mp htend_B).1 (P A_s / 2) hhalf_lt
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hev_B
  let m : ℕ := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos m₀
  let B_m : Set Ω := B_set m₀
  have hBm_ge : P A_s / 2 < P B_m := hm₀ m₀ le_rfl
  -- Step 3b: Grid `u j = partitionPoint s t m j` and discrete stopping time `τ`.
  let u : ℕ → ℝ≥0 := fun j => partitionPoint s t m j
  let notStopped : ℕ → Ω → Prop := fun j ω =>
    ∀ i ≤ j, f (u i : ℝ) ω < 2 * ε ∧
      |densityDerivative f (u i : ℝ) ω - densityDerivative f (s : ℝ) ω| < 1 / 32
  have hnotStopped_ex : ∀ ω ∈ B_m, ∃ j < m, ¬ notStopped j ω := by
    intro ω hω
    by_contra h
    push Not at h
    -- If `notStopped (m - 1) ω`, then `f' x ω < -7 / 256` on all of `[s, t]`, contradicting `f t ω ≥ 0`.
    have hns : notStopped (m - 1) ω := h (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
    have hderiv_lt : ∀ x ∈ Set.Icc (s : ℝ) (t : ℝ), densityDerivative f x ω < -7 / 256 := by
      intro x hx
      -- Find `i < m` with `u i ≤ x ≤ u (i + 1)`.
      have hi_ex : ∃ i < m, (u i : ℝ) ≤ x ∧ x ≤ (u (i + 1) : ℝ) := by
        let S_x : Finset ℕ := (Finset.range m).filter (fun i => (u i : ℝ) ≤ x)
        have h0_mem : 0 ∈ S_x := by
          simp only [S_x, Finset.mem_filter, Finset.mem_range]
          exact ⟨hm_pos, by simp [u, partitionPoint_zero, hx.1]⟩
        let i := S_x.max' ⟨0, h0_mem⟩
        have hi_mem : i ∈ S_x := Finset.max'_mem S_x ⟨0, h0_mem⟩
        simp only [S_x, Finset.mem_filter, Finset.mem_range] at hi_mem
        refine ⟨i, hi_mem.1, hi_mem.2, ?_⟩
        by_cases hlast : i + 1 = m
        · rw [hlast]; simp only [u, partitionPoint_self hst_le hm_pos]; exact hx.2
        · by_contra hgt
          push Not at hgt
          have hi1_mem : i + 1 ∈ S_x := by
            simp only [S_x, Finset.mem_filter, Finset.mem_range]
            exact ⟨Nat.lt_of_le_of_ne hi_mem.1 hlast, le_of_lt hgt⟩
          exact Nat.not_succ_le_self i (Finset.le_max' S_x (i + 1) hi1_mem)
      obtain ⟨i, hi_lt, hxu1, hxu2⟩ := hi_ex
      have hdist : |x - (u i : ℝ)| ≤ (Δ : ℝ) / (m : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        have hstep := partitionPoint_sub_succ hst_le hm_pos i
        have hsub_eq : (u (i + 1) : ℝ) - (u i : ℝ) = (Δ : ℝ) / (m : ℝ) := by
          dsimp only [u]; rw [hstep, ht_sub, hΔ_coe]
        linarith
      have hui_mem : (u i : ℝ) ∈ Set.Icc (s : ℝ) (t : ℝ) := by
        refine ⟨?_, ?_⟩
        · have : s ≤ u i := by rw [← partitionPoint_zero s t m]; exact partitionPoint_mono (Nat.zero_le i)
          exact_mod_cast this
        · have : u i ≤ t := by rw [← partitionPoint_self hst_le hm_pos]; exact partitionPoint_mono (le_of_lt hi_lt)
          exact_mod_cast this
      have hdist' : |x - (u i : ℝ)| ≤ (Δ : ℝ) / ((m₀ : ℝ) + 1) := by simpa [m] using hdist
      have hosc := (hω.2 x hx (u i : ℝ) hui_mem hdist').2
      have hns_i := (hns i (Nat.le_sub_one_of_lt hi_lt)).2
      have hs_lt : densityDerivative f (s : ℝ) ω < -1 / 16 := hω.1.1.2.2.2
      linarith [(abs_lt.mp hosc).2, (abs_lt.mp hns_i).2]
    have hFc1 : ContDiff ℝ 1 (fun x => f x ω) := hω.1.2.1
    have hFdiff : Differentiable ℝ (fun x => f x ω) := hFc1.differentiable one_ne_zero
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_deriv_eq_slope (fun x => f x ω)
      (show (s : ℝ) < (t : ℝ) from hst) hFc1.continuous.continuousOn
      (fun x _ => hFdiff.differentiableAt.differentiableWithinAt)
    have hξ_lt : densityDerivative f ξ ω < -7 / 256 := hderiv_lt ξ ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
    change deriv (fun x => f x ω) ξ < -7 / 256 at hξ_lt
    rw [hξ_slope, div_lt_iff₀ (by linarith : 0 < (t : ℝ) - (s : ℝ)), ht_sub] at hξ_lt
    have hfs : f (s : ℝ) ω < ε := hω.1.1.2.1
    have hft : 0 ≤ f (t : ℝ) ω := hω.1.2.2.1 (t : ℝ)
    linarith
  let τ : Ω → ℕ := fun ω => if h : ∃ j < m, ¬ notStopped j ω then Nat.find h else m
  -- Properties of `τ` on `B_m`.
  let I_int : ℕ → Ω → ℝ := fun j ω =>
    densityDerivative f (u (j + 1) : ℝ) ω - densityDerivative f (u j : ℝ) ω -
      driftIntegral g f (u j) (u (j + 1)) ω
  have hBm_props : ∀ ω ∈ B_m,
      1 ≤ τ ω ∧ τ ω < m ∧
      (∀ j < m, j < τ ω ↔ notStopped j ω) ∧
      (∀ x ∈ Set.Icc (s : ℝ) (u (τ ω) : ℝ), f x ω < 2 * ε) ∧
      (1 / 128 < |∑ j ∈ Finset.range m, if j < τ ω then I_int j ω else 0|) := by
    intro ω hω
    have hex := hnotStopped_ex ω hω
    have hτ_def : τ ω = Nat.find hex := dif_pos hex
    have hτ_spec : τ ω < m ∧ ¬ notStopped (τ ω) ω := by
      rw [hτ_def]; exact Nat.find_spec hex
    have hτ_min : ∀ j < τ ω, notStopped j ω := by
      intro j hj
      rw [hτ_def] at hj
      have hnot := Nat.find_min hex hj
      push Not at hnot
      exact hnot (lt_trans hj (hτ_def ▸ hτ_spec.1))
    have hns0 : notStopped 0 ω := by
      intro i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      simp only [u, partitionPoint_zero, sub_self, abs_zero]
      exact ⟨by linarith [hω.1.1.2.1], by norm_num⟩
    have hτ_ge1 : 1 ≤ τ ω := by
      by_contra h0
      have hτ0 : τ ω = 0 := Nat.eq_zero_of_not_pos (by omega)
      rw [hτ0] at hτ_spec
      exact hτ_spec.2 hns0
    have hiff : ∀ j < m, j < τ ω ↔ notStopped j ω := by
      intro j _
      constructor
      · exact hτ_min j
      · intro hnsj
        by_contra hge
        push Not at hge
        exact hτ_spec.2 (fun i hi => hnsj i (le_trans hi hge))
    -- On `[s, u (τ ω)]`, `f' x ω < -7/256`, `f' x ω ∈ [-1, 1]`, `f x ω ∈ [0, ε] ⊆ [0, 2]`, `massTo ∈ [0, 1]`.
    have hderiv_seg : ∀ x ∈ Set.Icc (s : ℝ) (u (τ ω) : ℝ),
        densityDerivative f x ω < -7 / 256 ∧ |densityDerivative f x ω| ≤ 1 := by
      intro x hx
      have hi_ex : ∃ i < τ ω, (u i : ℝ) ≤ x ∧ x ≤ (u (i + 1) : ℝ) := by
        let S_x : Finset ℕ := (Finset.range (τ ω)).filter (fun i => (u i : ℝ) ≤ x)
        have h0_mem : 0 ∈ S_x := by
          simp only [S_x, Finset.mem_filter, Finset.mem_range]
          exact ⟨hτ_ge1, by simp [u, partitionPoint_zero, hx.1]⟩
        let i := S_x.max' ⟨0, h0_mem⟩
        have hi_mem : i ∈ S_x := Finset.max'_mem S_x ⟨0, h0_mem⟩
        simp only [S_x, Finset.mem_filter, Finset.mem_range] at hi_mem
        refine ⟨i, hi_mem.1, hi_mem.2, ?_⟩
        by_cases hlast : i + 1 = τ ω
        · rw [hlast]; exact hx.2
        · by_contra hgt
          push Not at hgt
          have hi1_mem : i + 1 ∈ S_x := by
            simp only [S_x, Finset.mem_filter, Finset.mem_range]
            exact ⟨Nat.lt_of_le_of_ne hi_mem.1 hlast, le_of_lt hgt⟩
          exact Nat.not_succ_le_self i (Finset.le_max' S_x (i + 1) hi1_mem)
      obtain ⟨i, hi_lt, hxu1, hxu2⟩ := hi_ex
      have hx_st : x ∈ Set.Icc (s : ℝ) (t : ℝ) := by
        refine ⟨hx.1, le_trans hx.2 ?_⟩
        have : u (τ ω) ≤ t := by rw [← partitionPoint_self hst_le hm_pos]; exact partitionPoint_mono (le_of_lt hτ_spec.1)
        exact_mod_cast this
      have hui_st : (u i : ℝ) ∈ Set.Icc (s : ℝ) (t : ℝ) := by
        refine ⟨?_, ?_⟩
        · have : s ≤ u i := by rw [← partitionPoint_zero s t m]; exact partitionPoint_mono (Nat.zero_le i)
          exact_mod_cast this
        · have : u i ≤ t := by rw [← partitionPoint_self hst_le hm_pos]; exact partitionPoint_mono (le_of_lt (lt_trans hi_lt hτ_spec.1))
          exact_mod_cast this
      have hdist : |x - (u i : ℝ)| ≤ (Δ : ℝ) / (m : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        have hstep := partitionPoint_sub_succ hst_le hm_pos i
        have hsub_eq : (u (i + 1) : ℝ) - (u i : ℝ) = (Δ : ℝ) / (m : ℝ) := by
          dsimp only [u]; rw [hstep, ht_sub, hΔ_coe]
        linarith
      have hdist' : |x - (u i : ℝ)| ≤ (Δ : ℝ) / ((m₀ : ℝ) + 1) := by simpa [m] using hdist
      have hosc := (hω.2 x hx_st (u i : ℝ) hui_st hdist').2
      have hns_i := (hτ_min i hi_lt i le_rfl).2
      have hs1 : -1 / 4 < densityDerivative f (s : ℝ) ω := hω.1.1.2.2.1
      have hs2 : densityDerivative f (s : ℝ) ω < -1 / 16 := hω.1.1.2.2.2
      refine ⟨by linarith [(abs_lt.mp hosc).2, (abs_lt.mp hns_i).2], ?_⟩
      rw [abs_le]
      constructor <;> linarith [(abs_lt.mp hosc).1, (abs_lt.mp hosc).2,
        (abs_lt.mp hns_i).1, (abs_lt.mp hns_i).2]
    have hf_seg : ∀ x ∈ Set.Icc (s : ℝ) (u (τ ω) : ℝ), f x ω < 2 * ε := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hsx
      · linarith [hω.1.1.2.1]
      · have hFc1 : ContDiff ℝ 1 (fun y => f y ω) := hω.1.2.1
        have hFdiff : Differentiable ℝ (fun y => f y ω) := hFc1.differentiable one_ne_zero
        obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_deriv_eq_slope (fun y => f y ω) hsx
          hFc1.continuous.continuousOn (fun y _ => hFdiff.differentiableAt.differentiableWithinAt)
        have hξ_lt : deriv (fun y => f y ω) ξ < -7 / 256 :=
          (hderiv_seg ξ ⟨le_of_lt hξ_mem.1, le_trans (le_of_lt hξ_mem.2) hx.2⟩).1
        rw [hξ_slope, div_lt_iff₀ (by linarith : 0 < x - (s : ℝ))] at hξ_lt
        linarith [hω.1.1.2.1]
    -- Show `|f' (u (τ ω)) - f' s| ≥ 1/32`.
    have hjump : 1 / 32 ≤ |densityDerivative f (u (τ ω) : ℝ) ω - densityDerivative f (s : ℝ) ω| := by
      by_contra hlt
      push Not at hlt
      apply hτ_spec.2
      intro i hi
      rcases lt_or_eq_of_le hi with hilt | rfl
      · exact hτ_min (τ ω - 1) (Nat.sub_lt hτ_ge1 Nat.one_pos) i (Nat.le_sub_one_of_lt hilt)
      · exact ⟨hf_seg (u (τ ω) : ℝ) ⟨by
          have : s ≤ u (τ ω) := by rw [← partitionPoint_zero s t m]; exact partitionPoint_mono (Nat.zero_le _)
          exact_mod_cast this, le_rfl⟩, hlt⟩
    -- Telescope `∑_{j < m} if j < τ ω then I_int j ω else 0` to `f'(u(τ ω)) - f'(s) - driftIntegral s (u(τ ω))`.
    have hFc1 : ContDiff ℝ 1 (fun y => f y ω) := hω.1.2.1
    have hmass_props := translatedOccupation_mass_props (head ω) (fun y => f y ω)
      hFc1.continuous hω.1.2.2.1 hω.1.2.2.2
    have hg_comp_cont : Continuous (fun y : ℝ => g (densityDerivative f y ω, f y ω, massTo f y ω)) :=
      hgcont.comp ((hFc1.continuous_deriv le_rfl).prodMk (hFc1.continuous.prodMk hmass_props.2.2))
    have hsum_eq : (∑ j ∈ Finset.range m, if j < τ ω then I_int j ω else 0) =
        densityDerivative f (u (τ ω) : ℝ) ω - densityDerivative f (s : ℝ) ω -
        driftIntegral g f s (u (τ ω)) ω := by
      have hfilter : (∑ j ∈ Finset.range m, if j < τ ω then I_int j ω else 0) =
          ∑ j ∈ Finset.range (τ ω), I_int j ω := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨lt_trans h hτ_spec.1, h⟩⟩
      rw [hfilter]
      have htele : ∀ k : ℕ, (∑ j ∈ Finset.range k, I_int j ω) =
          densityDerivative f (u k : ℝ) ω - densityDerivative f (s : ℝ) ω -
          driftIntegral g f s (u k) ω := by
        intro k
        induction k with
        | zero => simp [u, partitionPoint_zero, driftIntegral]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [I_int, driftIntegral]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hg_comp_cont.intervalIntegrable (μ := volume) (s : ℝ) (u k : ℝ))
            (hg_comp_cont.intervalIntegrable (μ := volume) (u k : ℝ) (u (k + 1) : ℝ))
          linarith
      exact htele (τ ω)
    -- Bound `|driftIntegral g f s (u (τ ω)) ω| ≤ M₀ * (40 * ε) < 1 / 128`.
    have hdrift_le : |driftIntegral g f s (u (τ ω)) ω| ≤ M₀ * (40 * ε) := by
      have hsu : (s : ℝ) ≤ (u (τ ω) : ℝ) := by
        have : s ≤ u (τ ω) := by rw [← partitionPoint_zero s t m]; exact partitionPoint_mono (Nat.zero_le _)
        exact_mod_cast this
      have hut : (u (τ ω) : ℝ) ≤ (t : ℝ) := by
        have : u (τ ω) ≤ t := by rw [← partitionPoint_self hst_le hm_pos]; exact partitionPoint_mono (le_of_lt hτ_spec.1)
        exact_mod_cast this
      have h1 : |driftIntegral g f s (u (τ ω)) ω| ≤ M₀ * |(u (τ ω) : ℝ) - (s : ℝ)| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀) fun x hx => ?_
        rw [Set.uIoc_of_le hsu] at hx
        have hx' : x ∈ Set.Icc (s : ℝ) (u (τ ω) : ℝ) := ⟨le_of_lt hx.1, hx.2⟩
        have h1' := abs_le.mp (hderiv_seg x hx').2
        have h2' : f x ω ∈ Set.Icc (0 : ℝ) 2 := ⟨hω.1.2.2.1 x, by linarith [hf_seg x hx']⟩
        have h3' : massTo f x ω ∈ Set.Icc (0 : ℝ) 1 := hmass_props.2.1 x
        simpa [Real.norm_eq_abs] using hg_bdd (densityDerivative f x ω, f x ω, massTo f x ω) h1' h2' h3'
      rw [abs_of_nonneg (by linarith : 0 ≤ (u (τ ω) : ℝ) - (s : ℝ))] at h1
      calc |driftIntegral g f s (u (τ ω)) ω|
          ≤ M₀ * ((u (τ ω) : ℝ) - (s : ℝ)) := h1
        _ ≤ M₀ * ((t : ℝ) - (s : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hM₀pos)
        _ = M₀ * (40 * ε) := by rw [ht_sub]
    have hdrift_lt : |driftIntegral g f s (u (τ ω)) ω| < 1 / 128 := by
      have hMε : M₀ * ε < 1 / 6000 := by
        have hpos : 0 < 6000 * M₀ := by positivity
        have := (lt_div_iff₀ hpos).mp hε2
        linarith
      linarith
    refine ⟨hτ_ge1, hτ_spec.1, hiff, hf_seg, ?_⟩
    rw [hsum_eq]
    have htri := abs_sub_abs_le_abs_sub
      (densityDerivative f (u (τ ω) : ℝ) ω - densityDerivative f (s : ℝ) ω)
      (driftIntegral g f s (u (τ ω)) ω)
    linarith
  -- Step 3c: Define `W N` and prove `∫ (W N)^2 ≤ 320 * ε^2 * P.real A_s` for all `N ≥ 1`.
  let W : ℕ → Ω → ℝ := fun N ω =>
    ∑ k ∈ Finset.range (m * N),
      (if ω ∈ A_s ∧ notStopped (k / N) ω ∧ f (partitionPoint s t (m * N) k : ℝ) ω < 2 * ε
       then 2 * Real.sqrt (f (partitionPoint s t (m * N) k : ℝ) ω) else 0) *
      (B (partitionPoint s t (m * N) (k + 1)) ω - B (partitionPoint s t (m * N) k) ω)
  have hL2 : ∀ N : ℕ, 0 < N →
      (∫ ω, (W N ω) ^ 2 ∂P) ≤ 320 * ε ^ 2 * P.real A_s := by
    intro N hN
    let v : ℕ → ℝ≥0 := fun k => partitionPoint s t (m * N) k
    let X : ℕ → Ω → ℝ := fun k ω =>
      if ω ∈ A_s ∧ notStopped (k / N) ω ∧ f (v k : ℝ) ω < 2 * ε
      then 2 * Real.sqrt (f (v k : ℝ) ω) else 0
    let ΔB : ℕ → Ω → ℝ := fun k ω => B (v (k + 1)) ω - B (v k) ω
    have hX_measF : ∀ k : ℕ, Measurable[F (v k)] (X k) := by
      intro k
      have hsv : s ≤ v k := by rw [← partitionPoint_zero s t (m * N)]; exact partitionPoint_mono (Nat.zero_le k)
      have hAsF : MeasurableSet[F (v k)] A_s := F.mono hsv _ hAs_measF
      have hnsF : MeasurableSet[F (v k)] {ω | notStopped (k / N) ω} := by
        have hrew : {ω | notStopped (k / N) ω} =
            ⋂ i ∈ Finset.range (k / N + 1),
              ({ω | f (u i : ℝ) ω < 2 * ε} ∩
               {ω | |densityDerivative f (u i : ℝ) ω - densityDerivative f (s : ℝ) ω| < 1 / 32}) := by
          ext ω; simp [notStopped]
        rw [hrew]
        refine MeasurableSet.biInter (Finset.countable_toSet _) fun i hi => ?_
        have hi_le : i ≤ k / N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hui_le : u i ≤ v k := by
          have h1 : u i = v (i * N) := by
            have := partitionPoint_refine s t m N i 0 hm_pos hN
            simpa [u, v, partitionPoint_zero] using this.symm
          rw [h1]
          exact partitionPoint_mono (le_trans (Nat.mul_le_mul_right N hi_le) (Nat.div_mul_le_self k N))
        have hf_i : Measurable[F (v k)] (fun ω => f (u i : ℝ) ω) :=
          (hf_ad (u i)).mono (F.mono hui_le) le_rfl
        have hf'_i : Measurable[F (v k)] (fun ω => densityDerivative f (u i : ℝ) ω) :=
          (hf'_ad (u i)).mono (F.mono hui_le) le_rfl
        have hf'_s : Measurable[F (v k)] (fun ω => densityDerivative f (s : ℝ) ω) :=
          (hf'_ad s).mono (F.mono hsv) le_rfl
        let : MeasurableSpace Ω := F (v k)
        exact (measurableSet_lt hf_i measurable_const).inter
          (measurableSet_lt (hf'_i.sub hf'_s).abs measurable_const)
      have hfvF : Measurable[F (v k)] (fun ω => f (v k : ℝ) ω) := (hf_ad (v k))
      have hsetF : MeasurableSet[F (v k)] {ω | ω ∈ A_s ∧ notStopped (k / N) ω ∧ f (v k : ℝ) ω < 2 * ε} :=
        hAsF.inter (hnsF.inter (measurableSet_lt hfvF measurable_const))
      exact Measurable.ite hsetF (measurable_const.mul (Real.continuous_sqrt.measurable.comp hfvF)) measurable_const
    have hX_bdd : ∀ k ω, |X k ω| ≤ 2 * Real.sqrt (2 * ε) := by
      intro k ω
      by_cases h : ω ∈ A_s ∧ notStopped (k / N) ω ∧ f (v k : ℝ) ω < 2 * ε
      · simp only [X, if_pos h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_lt h.2.2)) (by norm_num)
      · simp only [X, if_neg h, abs_zero]; positivity
    have hX_sq_le : ∀ k ω, (X k ω) ^ 2 ≤ Set.indicator A_s (fun _ => 8 * ε) ω := by
      intro k ω
      by_cases h : ω ∈ A_s ∧ notStopped (k / N) ω ∧ f (v k : ℝ) ω < 2 * ε
      · simp only [X, if_pos h, Set.indicator_of_mem h.1]
        have hsq : (2 * Real.sqrt (f (v k : ℝ) ω)) ^ 2 = 4 * (Real.sqrt (f (v k : ℝ) ω)) ^ 2 := by ring
        rw [hsq]
        have hle : (Real.sqrt (f (v k : ℝ) ω)) ^ 2 ≤ 2 * ε := by
          by_cases hnn : 0 ≤ f (v k : ℝ) ω
          · rw [Real.sq_sqrt hnn]; exact le_of_lt h.2.2
          · rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt (not_le.mp hnn))]; nlinarith
        linarith
      · simp only [X, if_neg h]
        by_cases hA : ω ∈ A_s
        · simp only [Set.indicator_of_mem hA]
          nlinarith
        · simp [Set.indicator_of_notMem hA]
    have hΔB_law : ∀ k : ℕ, HasLaw (ΔB k) (gaussianReal 0 (Real.toNNReal ((Δ : ℝ) / (m * N : ℝ)))) P := by
      intro k
      have h := hB.hasLaw_sub (v (k + 1)) (v k)
      have hnn : nndist (v (k + 1) : ℝ) (v k : ℝ) = Real.toNNReal ((Δ : ℝ) / (m * N : ℝ)) := by
        apply NNReal.eq
        rw [coe_nndist, Real.dist_eq]
        have hstep := partitionPoint_sub_succ hst_le (Nat.mul_pos hm_pos hN) k
        have hsub : (v (k + 1) : ℝ) - (v k : ℝ) = (Δ : ℝ) / (m * N : ℝ) := by
          dsimp only [v]; rw [hstep, ht_sub, hΔ_coe, Nat.cast_mul]
        rw [hsub, abs_of_pos (by positivity), eq_comm, Real.coe_toNNReal _ (by positivity)]
      change HasLaw (ΔB k) (gaussianReal 0 (nndist (v (k + 1) : ℝ) (v k : ℝ))) P at h
      rw [hnn] at h
      exact h
    have hΔB_mean : ∀ k : ℕ, ∫ ω, ΔB k ω ∂P = 0 := fun k => by
      rw [(hΔB_law k).integral_eq, integral_id_gaussianReal]
    have hΔB_sq : ∀ k : ℕ, ∫ ω, (ΔB k ω) ^ 2 ∂P = (Δ : ℝ) / (m * N : ℝ) := by
      intro k
      have hlaw := hΔB_law k
      have h1 := hlaw.variance_eq
      rw [variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)] at h1
      have h2 := variance_eq_integral hlaw.aemeasurable
      rw [hΔB_mean k] at h2
      simp only [sub_zero] at h2
      linarith
    have hΔB_memLp : ∀ k : ℕ, MemLp (ΔB k) 2 P := fun k =>
      (hΔB_law k).hasGaussianLaw.memLp_two
    have hΔB_measF : ∀ k : ℕ, Measurable[F (v (k + 1))] (ΔB k) := fun k =>
      (hB_ad (v (k + 1))).sub
        ((hB_ad (v k)).mono (F.mono (partitionPoint_mono (Nat.le_succ k))) le_rfl)
    have hprod_int : ∀ j k : ℕ, Integrable (fun ω => (X j ω * ΔB j ω) * (X k ω * ΔB k ω)) P := by
      intro j k
      have hmem : ∀ i : ℕ, MemLp (fun ω => X i ω * ΔB i ω) 2 P := fun i =>
        ((hΔB_memLp i).norm.const_mul (2 * Real.sqrt (2 * ε))).mono'
          (((hX_measF i).mono (F.le _) le_rfl).aestronglyMeasurable.mul (hΔB_memLp i).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hX_bdd i ω) (abs_nonneg _))
      exact (hmem j).integrable_mul (hmem k)
    have hcross : ∀ j k : ℕ, j < k →
        ∫ ω, (X j ω * ΔB j ω) * (X k ω * ΔB k ω) ∂P = 0 := by
      intro j k hjk
      have hvjk : v (j + 1) ≤ v k := partitionPoint_mono hjk
      have hpast_meas : Measurable[F (v k)] (fun ω => X j ω * ΔB j ω * X k ω) :=
        (((hX_measF j).mono (F.mono (partitionPoint_mono (le_of_lt hjk))) le_rfl).mul
          ((hΔB_measF j).mono (F.mono hvjk) le_rfl)).mul (hX_measF k)
      have hind := hB_indep (v k) (v (k + 1)) (partitionPoint_mono (Nat.le_succ k))
      have hindFun : IndepFun (fun ω => X j ω * ΔB j ω * X k ω) (ΔB k) P :=
        indep_of_indep_of_le_left hind (measurable_iff_comap_le.mp hpast_meas)
      have hrew : (fun ω => (X j ω * ΔB j ω) * (X k ω * ΔB k ω)) =
          fun ω => (X j ω * ΔB j ω * X k ω) * ΔB k ω := by ext ω; ring
      rw [hrew, hindFun.integral_fun_mul_eq_mul_integral
            (hpast_meas.mono (F.le _) le_rfl).aestronglyMeasurable
            (hΔB_law k).aemeasurable.aestronglyMeasurable,
          hΔB_mean k, mul_zero]
    have hdiag : ∀ k : ℕ,
        ∫ ω, (X k ω * ΔB k ω) ^ 2 ∂P ≤ 8 * ε * P.real A_s * ((Δ : ℝ) / (m * N : ℝ)) := by
      intro k
      have hind := hB_indep (v k) (v (k + 1)) (partitionPoint_mono (Nat.le_succ k))
      have hXsq_measF : Measurable[F (v k)] (fun ω => (X k ω) ^ 2) := (hX_measF k).pow_const 2
      have hΔsq_comap : MeasurableSpace.comap (fun ω => (ΔB k ω) ^ 2) inferInstance ≤
          MeasurableSpace.comap (ΔB k) inferInstance := by
        change MeasurableSpace.comap ((fun x : ℝ => x ^ 2) ∘ ΔB k) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp (measurable_id.pow_const 2))
      have hindFun : IndepFun (fun ω => (X k ω) ^ 2) (fun ω => (ΔB k ω) ^ 2) P :=
        indep_of_indep_of_le_right (indep_of_indep_of_le_left hind (measurable_iff_comap_le.mp hXsq_measF)) hΔsq_comap
      have hrew : (fun ω => (X k ω * ΔB k ω) ^ 2) = fun ω => (X k ω) ^ 2 * (ΔB k ω) ^ 2 := by
        ext ω; ring
      rw [hrew, hindFun.integral_fun_mul_eq_mul_integral
            (hXsq_measF.mono (F.le _) le_rfl).aestronglyMeasurable
            ((hΔB_law k).aemeasurable.pow_const 2).aestronglyMeasurable,
          hΔB_sq k]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hXsq_int : Integrable (fun ω => (X k ω) ^ 2) P :=
        Integrable.of_bound (hXsq_measF.mono (F.le _) le_rfl).aestronglyMeasurable
          ((2 * Real.sqrt (2 * ε)) ^ 2)
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (X k ω), hX_bdd k ω]) (hX_bdd k ω))
      have hind_int : Integrable (Set.indicator A_s (fun _ => 8 * ε)) P :=
        (integrable_const (8 * ε)).indicator hAs_meas
      calc ∫ ω, (X k ω) ^ 2 ∂P
          ≤ ∫ ω, Set.indicator A_s (fun _ => 8 * ε) ω ∂P :=
            integral_mono hXsq_int hind_int (hX_sq_le k)
        _ = 8 * ε * P.real A_s := by
            rw [integral_indicator hAs_meas, setIntegral_const, smul_eq_mul, mul_comm]
    -- Expand `(W N ω)^2 = ∑ k, ∑ j, (X k * ΔB k) * (X j * ΔB j)`.
    have hexpand : (fun ω => (W N ω) ^ 2) =
        fun ω => ∑ k ∈ Finset.range (m * N), ∑ j ∈ Finset.range (m * N),
          (X k ω * ΔB k ω) * (X j ω * ΔB j ω) := by
      ext ω
      simp only [W, X, ΔB, v, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hexpand, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hprod_int k j]
    have hterm : ∀ k ∈ Finset.range (m * N),
        (∫ ω, ∑ j ∈ Finset.range (m * N), (X k ω * ΔB k ω) * (X j ω * ΔB j ω) ∂P) =
        ∫ ω, (X k ω * ΔB k ω) ^ 2 ∂P := by
      intro k hk
      rw [integral_finsetSum _ fun j _ => hprod_int k j]
      rw [Finset.sum_eq_single k]
      · simp only [sq]
      · intro j _ hjk
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact hcross j k hlt |> fun h => by
            have : (fun ω => (X k ω * ΔB k ω) * (X j ω * ΔB j ω)) =
                fun ω => (X j ω * ΔB j ω) * (X k ω * ΔB k ω) := by ext ω; ring
            rw [this, h]
        · exact hcross k j hgt
      · intro hk'; exact absurd hk hk'
    rw [Finset.sum_congr rfl hterm]
    calc ∑ k ∈ Finset.range (m * N), ∫ ω, (X k ω * ΔB k ω) ^ 2 ∂P
        ≤ ∑ _k ∈ Finset.range (m * N), (8 * ε * P.real A_s * ((Δ : ℝ) / (m * N : ℝ))) :=
          Finset.sum_le_sum fun k _ => hdiag k
      _ = (m * N : ℝ) * (8 * ε * P.real A_s * ((Δ : ℝ) / (m * N : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 320 * ε ^ 2 * P.real A_s := by
          have hmN : (m * N : ℝ) ≠ 0 := by positivity
          rw [hΔ_coe]
          field_simp [hmN]
          ring
  -- Step 3d: On `B_m`, `W N ω` matches `∑_{j < τ ω} diffusionSum f B (u j) (u (j+1)) N ω`.
  have hW_eq_on_Bm : ∀ (N : ℕ), 0 < N → ∀ ω ∈ B_m,
      W N ω = ∑ j ∈ Finset.range m, if j < τ ω then diffusionSum f B (u j) (u (j + 1)) N ω else 0 := by
    intro N hN ω hω
    have hp := hBm_props ω hω
    -- Reindex `Finset.range (m * N)` as `j ∈ range m, r ∈ range N` with `k = j * N + r`.
    have hreindex : ∀ (F_k : ℕ → ℝ),
        ∑ k ∈ Finset.range (m * N), F_k k =
        ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range N, F_k (j * N + r) := by
      intro F_k
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    dsimp only [W]
    rw [hreindex]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    by_cases hlt : j < τ ω
    · rw [if_pos hlt]
      dsimp only [diffusionSum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_lt : r < N := Finset.mem_range.mp hr
      have hdiv : (j * N + r) / N = j := by
        rw [mul_comm j N, Nat.mul_add_div hN, Nat.div_eq_of_lt hr_lt, add_zero]
      have hpt : partitionPoint s t (m * N) (j * N + r) = partitionPoint (u j) (u (j + 1)) N r :=
        partitionPoint_refine s t m N j r hm_pos hN
      have hpt1 : partitionPoint s t (m * N) (j * N + r + 1) =
          partitionPoint (u j) (u (j + 1)) N (r + 1) := by
        have := partitionPoint_refine s t m N j (r + 1) hm_pos hN
        simpa [Nat.add_assoc] using this
      have hmem_seg : (partitionPoint s t (m * N) (j * N + r) : ℝ) ∈ Set.Icc (s : ℝ) (u (τ ω) : ℝ) := by
        refine ⟨?_, ?_⟩
        · have h0 : partitionPoint s t (m * N) 0 ≤ partitionPoint s t (m * N) (j * N + r) :=
            partitionPoint_mono (Nat.zero_le _)
          rw [partitionPoint_zero] at h0
          exact_mod_cast h0
        · rw [hpt]
          have h1 : partitionPoint (u j) (u (j + 1)) N r ≤ u (j + 1) := by
            have hle_u : u j ≤ u (j + 1) := partitionPoint_mono (Nat.le_succ j)
            have h1' : partitionPoint (u j) (u (j + 1)) N r ≤ partitionPoint (u j) (u (j + 1)) N N :=
              partitionPoint_mono (le_of_lt hr_lt)
            rwa [partitionPoint_self hle_u hN] at h1'
          have h2 : u (j + 1) ≤ u (τ ω) := partitionPoint_mono hlt
          exact_mod_cast le_trans h1 h2
      have hcond : ω ∈ A_s ∧ notStopped ((j * N + r) / N) ω ∧
          f (partitionPoint s t (m * N) (j * N + r) : ℝ) ω < 2 * ε :=
        ⟨hω.1.1, by rw [hdiv]; exact (hp.2.2.1 j hj_lt).mp hlt, hp.2.2.2.1 _ hmem_seg⟩
      rw [if_pos hcond, hpt, hpt1]
    · rw [if_neg hlt]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_lt : r < N := Finset.mem_range.mp hr
      have hdiv : (j * N + r) / N = j := by
        rw [mul_comm j N, Nat.mul_add_div hN, Nat.div_eq_of_lt hr_lt, add_zero]
      have hnot : ¬ (ω ∈ A_s ∧ notStopped ((j * N + r) / N) ω ∧
          f (partitionPoint s t (m * N) (j * N + r) : ℝ) ω < 2 * ε) := by
        intro hc
        rw [hdiv] at hc
        exact hlt ((hp.2.2.1 j hj_lt).mpr hc.2.1)
      rw [if_neg hnot, zero_mul]
  -- Step 3e: Use `htendsto` on the `m` intervals `[u j, u (j+1)]` to pick `N ≥ 1`.
  have hconv : ∀ j ∈ Finset.range m,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        P {ω | (1 / (256 * (m : ℝ))) ≤ |diffusionSum f B (u j) (u (j + 1)) N ω - I_int j ω|} <
          P A_s / (4 * (m : ℝ≥0∞)) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have huj_pos : 0 < u j := by
      have : s ≤ u j := by rw [← partitionPoint_zero s t m]; exact partitionPoint_mono (Nat.zero_le j)
      exact lt_of_lt_of_le hs0 this
    have huj_lt : u j < u (j + 1) := partitionPoint_strictMono hst hm_pos (Nat.lt_succ_self j)
    have ht := htendsto (u j) (u (j + 1)) huj_pos huj_lt
    rw [tendstoInMeasure_iff_dist] at ht
    have h1 := ht (1 / (256 * (m : ℝ))) (by positivity)
    have hpos_rhs : (0 : ℝ≥0∞) < P A_s / (4 * (m : ℝ≥0∞)) :=
      ENNReal.div_pos hAs_pos.ne' (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top m))
    have hev := (tendsto_order.mp h1).2 _ hpos_rhs
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N₀, fun N hN => ?_⟩
    have h := hN₀ N hN
    convert h using 2
    ext ω
    simp only [Real.dist_eq, I_int]
  choose N_of hN_of using hconv
  let N : ℕ := max 1 (Finset.sup (Finset.range m).attach fun j => N_of j.1 j.2)
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  -- Bad set where some interval error is `≥ 1 / (256 * m)`.
  let Bad : Set Ω := ⋃ j ∈ Finset.range m,
    {ω | (1 / (256 * (m : ℝ))) ≤ |diffusionSum f B (u j) (u (j + 1)) N ω - I_int j ω|}
  have hBad_real : P.real Bad < P.real A_s / 4 := by
    have hle_enn : P Bad ≤ ∑ j ∈ Finset.range m,
        P {ω | (1 / (256 * (m : ℝ))) ≤ |diffusionSum f B (u j) (u (j + 1)) N ω - I_int j ω|} :=
      measure_biUnion_finset_le _ _
    have hle_real : P.real Bad ≤ ∑ j ∈ Finset.range m,
        P.real {ω | (1 / (256 * (m : ℝ))) ≤ |diffusionSum f B (u j) (u (j + 1)) N ω - I_int j ω|} := by
      have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ => measure_ne_top P _) hle_enn
      rw [ENNReal.toReal_sum fun j _ => measure_ne_top P _] at h1
      exact h1
    have hlt_sum : ∑ j ∈ Finset.range m,
        P.real {ω | (1 / (256 * (m : ℝ))) ≤ |diffusionSum f B (u j) (u (j + 1)) N ω - I_int j ω|} <
        ∑ _j ∈ Finset.range m, (P.real A_s / (4 * (m : ℝ))) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm_pos.ne') fun j hj => ?_
      have h_enn := hN_of j hj N (le_trans
        (Finset.le_sup (f := fun x : {x // x ∈ Finset.range m} => N_of x.1 x.2)
          (Finset.mem_attach _ ⟨j, hj⟩)) (le_max_right _ _))
      have htop : P A_s / (4 * (m : ℝ≥0∞)) ≠ ⊤ :=
        ENNReal.div_ne_top hAs_lt_top.ne (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm_pos.ne'))
      have h_r := ENNReal.toReal_strict_mono htop h_enn
      simpa [Measure.real, ENNReal.toReal_div, ENNReal.toReal_mul] using h_r
    have hsum_eq : ∑ _j ∈ Finset.range m, (P.real A_s / (4 * (m : ℝ))) = P.real A_s / 4 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hm']
    linarith
  -- On `B_m \ Bad`, `|W N ω| ≥ 1 / 256`.
  have hsub_large : B_m \ Bad ⊆ {ω | (1 / 256 : ℝ) ≤ |W N ω|} := by
    intro ω ⟨hωB, hωGood⟩
    have hp := hBm_props ω hωB
    change (1 / 256 : ℝ) ≤ |W N ω|
    rw [hW_eq_on_Bm N hN_pos ω hωB]
    have hdiff_lt : |((∑ j ∈ Finset.range m, if j < τ ω then diffusionSum f B (u j) (u (j + 1)) N ω else 0) -
        (∑ j ∈ Finset.range m, if j < τ ω then I_int j ω else 0))| < 1 / 256 := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.range m, ((if j < τ ω then diffusionSum f B (u j) (u (j + 1)) N ω else 0) -
              (if j < τ ω then I_int j ω else 0))|
          ≤ ∑ j ∈ Finset.range m, |(if j < τ ω then diffusionSum f B (u j) (u (j + 1)) N ω else 0) -
              (if j < τ ω then I_int j ω else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _j ∈ Finset.range m, (1 / (256 * (m : ℝ))) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm_pos.ne') fun j hj => ?_
            have hnotBad : |diffusionSum f B (u j) (u (j + 1)) N ω - I_int j ω| < 1 / (256 * (m : ℝ)) := by
              by_contra hge
              push Not at hge
              exact hωGood (Set.mem_biUnion hj hge)
            by_cases hlt : j < τ ω
            · simpa [if_pos hlt] using hnotBad
            · simp only [if_neg hlt, sub_self, abs_zero]; positivity
        _ = 1 / 256 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
            field_simp [hm']
    have htri := abs_sub_abs_le_abs_sub
      (∑ j ∈ Finset.range m, if j < τ ω then I_int j ω else 0)
      (∑ j ∈ Finset.range m, if j < τ ω then diffusionSum f B (u j) (u (j + 1)) N ω else 0)
    rw [abs_sub_comm] at htri
    linarith [hp.2.2.2.2]
  have hlarge_real : P.real A_s / 4 < P.real {ω | (1 / 256 : ℝ) ≤ |W N ω|} := by
    have hAs_real : 0 < P.real A_s := ENNReal.toReal_pos hAs_pos.ne' hAs_lt_top.ne
    have hB_real : P.real A_s / 2 < P.real B_m := by
      have h := ENNReal.toReal_strict_mono (measure_ne_top P B_m) hBm_ge
      simpa [Measure.real, ENNReal.toReal_div] using h
    have hdiff_enn : P B_m - P Bad ≤ P {ω | (1 / 256 : ℝ) ≤ |W N ω|} :=
      le_trans le_measure_sdiff (measure_mono hsub_large)
    have hBad_le_B : P Bad ≤ P B_m := by
      rw [← ENNReal.toReal_le_toReal (measure_ne_top P Bad) (measure_ne_top P B_m)]
      change P.real Bad ≤ P.real B_m
      linarith
    have hdiff_real := ENNReal.toReal_mono (measure_ne_top P _) hdiff_enn
    rw [ENNReal.toReal_sub_of_le hBad_le_B (measure_ne_top P B_m)] at hdiff_real
    change P.real B_m - P.real Bad ≤ P.real {ω | (1 / 256 : ℝ) ≤ |W N ω|} at hdiff_real
    linarith
  -- Step 3f: Chebyshev / Markov inequality on `(W N)^2` gives a contradiction!
  have hW_int : Integrable (fun ω => (W N ω) ^ 2) P := by
    let v : ℕ → ℝ≥0 := fun k => partitionPoint s t (m * N) k
    have hmem : ∀ k : ℕ, MemLp (fun ω =>
        (if ω ∈ A_s ∧ notStopped (k / N) ω ∧ f (v k : ℝ) ω < 2 * ε
         then 2 * Real.sqrt (f (v k : ℝ) ω) else 0) *
        (B (v (k + 1)) ω - B (v k) ω)) 2 P := by
      intro k
      have hX_m : Measurable (fun ω =>
          if ω ∈ A_s ∧ notStopped (k / N) ω ∧ f (v k : ℝ) ω < 2 * ε
          then 2 * Real.sqrt (f (v k : ℝ) ω) else 0) := by
        have hsv : s ≤ v k := by rw [← partitionPoint_zero s t (m * N)]; exact partitionPoint_mono (Nat.zero_le k)
        have hnsF : MeasurableSet {ω | notStopped (k / N) ω} := by
          have hrew : {ω | notStopped (k / N) ω} =
              ⋂ i ∈ Finset.range (k / N + 1),
                ({ω | f (u i : ℝ) ω < 2 * ε} ∩
                 {ω | |densityDerivative f (u i : ℝ) ω - densityDerivative f (s : ℝ) ω| < 1 / 32}) := by
            ext ω; simp [notStopped]
          rw [hrew]
          refine MeasurableSet.biInter (Finset.countable_toSet _) fun i _ => ?_
          exact (measurableSet_lt ((hf_ad (u i)).mono (F.le _) le_rfl) measurable_const).inter
            (measurableSet_lt (((hf'_ad (u i)).mono (F.le _) le_rfl).sub
              ((hf'_ad s).mono (F.le _) le_rfl)).abs measurable_const)
        have hfv : Measurable (fun ω => f (v k : ℝ) ω) := (hf_ad (v k)).mono (F.le _) le_rfl
        exact Measurable.ite (hAs_meas.inter (hnsF.inter (measurableSet_lt hfv measurable_const)))
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp hfv)) measurable_const
      have hΔm : MemLp (fun ω => B (v (k + 1)) ω - B (v k) ω) 2 P :=
        (hB.hasLaw_sub (v (k + 1)) (v k)).hasGaussianLaw.memLp_two
      refine (hΔm.norm.const_mul (2 * Real.sqrt (2 * ε))).mono'
        (hX_m.aestronglyMeasurable.mul hΔm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases h : ω ∈ A_s ∧ notStopped (k / N) ω ∧ f (v k : ℝ) ω < 2 * ε
      · simp only [if_pos h, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_lt h.2.2)) (by norm_num)
      · simp only [if_neg h, abs_zero]; positivity
    have hW_mem : MemLp (W N) 2 P := memLp_finsetSum _ fun k _ => hmem k
    exact hW_mem.integrable_sq
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => sq_nonneg (W N ω)) hW_int ((1 / 256 : ℝ) ^ 2)
  have hsub_sq : {ω | (1 / 256 : ℝ) ≤ |W N ω|} ⊆ {ω | (1 / 256 : ℝ) ^ 2 ≤ (W N ω) ^ 2} := by
    intro ω hω
    change (1 / 256 : ℝ) ≤ |W N ω| at hω
    change (1 / 256 : ℝ) ^ 2 ≤ (W N ω) ^ 2
    rw [← sq_abs (W N ω)]
    exact pow_le_pow_left₀ (by norm_num) hω 2
  have hP_large_real : P.real A_s / 4 < P.real {ω | (1 / 256 : ℝ) ^ 2 ≤ (W N ω) ^ 2} :=
    lt_of_lt_of_le hlarge_real (measureReal_mono hsub_sq)
  have hL2_N := hL2 N hN_pos
  have hAs_real_pos : 0 < P.real A_s := ENNReal.toReal_pos hAs_pos.ne' hAs_lt_top.ne
  have hbound : (1 / 256 : ℝ) ^ 2 * (P.real A_s / 4) < 320 * ε ^ 2 * P.real A_s := by
    calc (1 / 256 : ℝ) ^ 2 * (P.real A_s / 4)
        < (1 / 256 : ℝ) ^ 2 * P.real {ω | (1 / 256 : ℝ) ^ 2 ≤ (W N ω) ^ 2} :=
          mul_lt_mul_of_pos_left hP_large_real (by norm_num)
      _ ≤ ∫ ω, (W N ω) ^ 2 ∂P := hmarkov
      _ ≤ 320 * ε ^ 2 * P.real A_s := hL2_N
  have hε_sq : 320 * ε ^ 2 < (1 / 256 : ℝ) ^ 2 / 4 := by
    have : ε ^ 2 < (1 / 256000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  nlinarith

end

end DisproofArxiv221010159

/-! ### Section 5: Final Disproof Theorem -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_10159.main) := by
  rintro ⟨Ω, mΩ, P, hP, excursion, head, f, g, hexcm, hheadm, _hfm, hexc, hhead, hdens, hgcont, hdiff⟩
  let : MeasurableSpace Ω := mΩ
  let : MeasurableSpace OMA.S_arxiv_2210_10159.SnakePath :=
    borel OMA.S_arxiv_2210_10159.SnakePath
  have : BorelSpace OMA.S_arxiv_2210_10159.SnakePath := ⟨rfl⟩
  have : IsProbabilityMeasure P := hP
  -- Bound `|g|` on the compact box `[-1, 1] × [0, 2] × [0, 1]`.
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_ne : K.Nonempty := ⟨(0, 0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨p₀, _, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hgcont.abs.continuousOn
  let M₀ : ℝ := max 1 |g p₀|
  have hM₀pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_bdd : ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Set.Icc (-1 : ℝ) 1 → p.2.1 ∈ Set.Icc (0 : ℝ) 2 →
      p.2.2 ∈ Set.Icc (0 : ℝ) 1 → |g p| ≤ M₀ := fun p h1 h2 h3 =>
    le_trans (hp₀_max ⟨h1, h2, h3⟩) (le_max_right _ _)
  -- Choose `ε > 0` small enough for all three steps.
  let ε : ℝ := min (1 / 400) (min (1 / (12000 * M₀)) (1 / 512000))
  have hε0 : 0 < ε := by
    simp only [ε, lt_min_iff]
    exact ⟨by norm_num, by positivity, by norm_num⟩
  have hε1 : ε < 1 / 200 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε2 : ε < 1 / (6000 * M₀) := by
    have h1 : ε ≤ 1 / (12000 * M₀) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : 1 / (12000 * M₀) < 1 / (6000 * M₀) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    exact lt_of_le_of_lt h1 h2
  have hε3 : ε < 1 / 256000 :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
  -- Step 2 (using Step 1): obtain `s > 0` with `P(A_s) > 0`.
  obtain ⟨s, hs0, hAs_pos⟩ := DisproofArxiv221010159.step2_exists_s_pos
    hexcm hheadm hexc hhead hdens ε hε0 hε1
  -- Step 3: derive contradiction.
  exact DisproofArxiv221010159.step3_contradiction
    hdens hgcont hdiff M₀ hM₀pos hg_bdd ε hε0 hε1 hε2 hε3 s hs0 hAs_pos

