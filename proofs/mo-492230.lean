import OMAStatements.S_mo_492230
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MO492230

/-- Rounding each endpoint angle by at most ε changes the weighted score
by at most twice ε times the total edge weight. -/
theorem abs_score_sub_le {V E : Type*} [Fintype E]
    (source target : E → V) (w phase : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (θ ψ : V → ℝ) (ε : ℝ) (hε : ∀ v, |θ v - ψ v| ≤ ε) :
    |(∑ e, w e * Real.cos (phase e - θ (source e) + θ (target e))) -
      (∑ e, w e * Real.cos (phase e - ψ (source e) + ψ (target e)))| ≤
      (∑ e, w e) * (2 * ε) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw e)]
  apply mul_le_mul_of_nonneg_left _ (hw e)
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [show (phase e - θ (source e) + θ (target e)) -
      (phase e - ψ (source e) + ψ (target e)) =
      -(θ (source e) - ψ (source e)) + (θ (target e) - ψ (target e)) by ring]
  calc
    _ ≤ |-(θ (source e) - ψ (source e))| + |θ (target e) - ψ (target e)| := abs_add_le _ _
    _ ≤ 2 * ε := by
      rw [abs_neg, two_mul]
      exact add_le_add (hε _) (hε _)

noncomputable def unitPhase (z : ℂ) : ℂ := Complex.exp (z.arg * Complex.I)

private theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  simp [unitPhase, Complex.norm_exp, Complex.mul_re]

/-- The angular perturbation bound also covers a zero rounded inner product. -/
theorem norm_mul_phase_error_le (z w : ℂ) :
    ‖z‖ * ‖unitPhase z - unitPhase w‖ ≤ 2 * ‖z - w‖ := by
  have polar (v : ℂ) : (‖v‖ : ℂ) * unitPhase v = v :=
    Complex.norm_mul_exp_arg_mul_I v
  have he : (‖z‖ : ℂ) * (unitPhase z - unitPhase w) =
      (z - w) + ((‖w‖ : ℂ) - (‖z‖ : ℂ)) * unitPhase w := by
    rw [mul_sub, polar z, sub_mul, polar w]
    ring
  calc
    _ = ‖(‖z‖ : ℂ) * (unitPhase z - unitPhase w)‖ := by simp
    _ ≤ ‖z - w‖ + ‖((‖w‖ : ℂ) - (‖z‖ : ℂ)) * unitPhase w‖ := by
      rw [he]
      exact norm_add_le _ _
    _ ≤ 2 * ‖z - w‖ := by
      rw [norm_mul, norm_unitPhase, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, two_mul]
      exact add_le_add (le_refl _) ((abs_sub_comm _ _).le.trans (abs_norm_sub_norm_le z w))

/-- For a fixed offset, a cosine term changes by at most the chord length
between the unit phases. -/
theorem abs_cos_arg_add_sub_le (z w : ℂ) (offset : ℝ) :
    |Real.cos (z.arg + offset) - Real.cos (w.arg + offset)| ≤
      ‖unitPhase z - unitPhase w‖ := by
  let c := Complex.exp ((offset : ℂ) * Complex.I)
  have hc : ‖c‖ = 1 := by simp [c, Complex.norm_exp, Complex.mul_re]
  have h (v : ℂ) : (unitPhase v * c).re = Real.cos (v.arg + offset) := by
    dsimp only [unitPhase, c]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
  rw [← h z, ← h w, ← Complex.sub_re, ← sub_mul]
  simpa only [norm_mul, hc, mul_one] using Complex.abs_re_le_norm ((unitPhase z - unitPhase w) * c)

end MO492230

namespace MO492230

open OMA.S_mo_492230 Finset
open scoped NNReal

private theorem score_upper {n : ℕ} (w φ : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (θ : Fin n → ℝ) : score w φ θ ≤ ∑ e, w e := by
  unfold score
  exact sum_le_sum fun e _ => mul_le_of_le_one_right (hw e) (Real.cos_le_one _)

private theorem score_set_bdd {n : ℕ} (w φ : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    BddAbove {v | ∃ θ : Fin n → ℝ, inBox θ ∧ score w φ θ = v} :=
  ⟨∑ e, w e, fun _ ⟨θ, _, hv⟩ => hv ▸ score_upper w φ hw θ⟩

private theorem score_set_nonempty {n : ℕ} (w φ : Edge n → ℝ) :
    {v | ∃ θ : Fin n → ℝ, inBox θ ∧ score w φ θ = v}.Nonempty :=
  ⟨_, fun _ => 0, fun _ => ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩

private theorem score_le_best {n : ℕ} (w φ : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (θ : Fin n → ℝ) (hθ : inBox θ) : score w φ θ ≤ best w φ :=
  le_csSup (score_set_bdd w φ hw) ⟨θ, hθ, rfl⟩

private theorem abs_score_gram_sub_le {n : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (z y : Edge n → ℂ) (θ : Fin n → ℝ) :
    |score w (fun e => (z e).arg) θ - score w (fun e => (y e).arg) θ| ≤
      ∑ e, w e * ‖unitPhase (z e) - unitPhase (y e)‖ := by
  unfold score
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw e)]
  apply mul_le_mul_of_nonneg_left _ (hw e)
  simpa only [sub_eq_add_neg, add_assoc] using
    abs_cos_arg_add_sub_le (z e) (y e) (-θ e.val.1 + θ e.val.2)

/-- Passing from pointwise scores to the optimum preserves the phase bound. -/
theorem abs_best_gram_sub_le {n : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (z y : Edge n → ℂ) :
    |best w (fun e => (z e).arg) - best w (fun e => (y e).arg)| ≤
      ∑ e, w e * ‖unitPhase (z e) - unitPhase (y e)‖ := by
  let φ : Edge n → ℝ := fun e => (z e).arg
  let ψ : Edge n → ℝ := fun e => (y e).arg
  let d := ∑ e, w e * ‖unitPhase (z e) - unitPhase (y e)‖
  change |best w φ - best w ψ| ≤ d
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (score_set_nonempty w φ)
    rintro _ ⟨θ, hθ, rfl⟩
    exact (sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_score_gram_sub_le w hw z y θ))).trans
      (add_le_add_right (score_le_best w ψ hw θ hθ) d)
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (score_set_nonempty w ψ)
    rintro _ ⟨θ, hθ, rfl⟩
    have h := (neg_le_abs _).trans (abs_score_gram_sub_le w hw z y θ)
    change -(score w φ θ - score w ψ θ) ≤ d at h
    linarith only [h, score_le_best w φ hw θ hθ]

private theorem meshAngle_mem_box {K : ℕ} (hK : 0 < K) (j : Fin (K+1)) :
    meshAngle K j ∈ Set.Icc (-Real.pi) Real.pi := by
  have hp := Real.pi_pos
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hj : (j.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  constructor
  · unfold meshAngle
    have := div_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi)
      (Nat.cast_nonneg j.val)) hk.le
    linarith
  · unfold meshAngle
    have h := (div_le_iff₀ hk).mpr (mul_le_mul_of_nonneg_left hj
      (by positivity : 0 ≤ 2 * Real.pi))
    linarith

private theorem round_meshAngle {K : ℕ} (hK : 0 < K) (x : ℝ)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    ∃ j : Fin (K+1), |x - meshAngle K j| ≤ Real.pi / K := by
  let t : ℝ := (x + Real.pi) * K / (2 * Real.pi)
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hp : 0 < 2 * Real.pi := by positivity
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (by linarith [hx.1]) hk.le) hp.le
  have ht1 : t ≤ K := (div_le_iff₀ hp).mpr (by
    convert mul_le_mul_of_nonneg_right (show x + Real.pi ≤ 2 * Real.pi by linarith [hx.2])
      hk.le using 1; ring)
  have hr0 : 0 ≤ round t := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by linarith)
  have hr1 : round t ≤ K := by
    have hr := round_le_add_half t
    have hlt : ((round t : ℤ) : ℝ) < ((K : ℤ) + 1 : ℤ) := by
      push_cast
      linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast hlt)
  let j : Fin (K+1) :=
    ⟨(round t).toNat, Nat.lt_succ_of_le (by exact_mod_cast (Int.toNat_le.mpr hr1))⟩
  have hj : (j.val : ℝ) = round t := by
    exact_mod_cast Int.toNat_of_nonneg hr0
  refine ⟨j, ?_⟩
  have hi : x - meshAngle K j = (2 * Real.pi / K) * (t - round t) := by
    generalize round t = r at hj ⊢
    unfold meshAngle t
    rw [hj]
    field_simp; ring
  rw [hi, abs_mul, abs_of_nonneg (div_nonneg hp.le hk.le)]
  calc
    _ ≤ (2 * Real.pi / K) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (abs_sub_round t) (div_nonneg hp.le hk.le)
    _ = _ := by ring

/-- The box optimum exceeds the uniform-grid optimum by at most
the phase rounding allowance times the total weight. -/
theorem best_sub_meshBest_le {n K : ℕ} (hK : 0 < K) (w φ : Edge n → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    0 ≤ best w φ - meshBest K w φ ∧
      best w φ - meshBest K w φ ≤ (∑ e, w e) * (2 * Real.pi / K) := by
  constructor
  · apply sub_nonneg.mpr
    unfold meshBest
    apply Finset.sup'_le
    intro g _
    exact score_le_best w φ hw _ (fun i => meshAngle_mem_box hK (g i))
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (score_set_nonempty w φ)
    rintro _ ⟨θ, hθ, rfl⟩
    choose g hg using fun i => round_meshAngle hK (θ i) (hθ i)
    have hm : score w φ (fun i => meshAngle K (g i)) ≤ meshBest K w φ :=
      Finset.le_sup' (fun g : Fin n → Fin (K+1) => score w φ (fun i => meshAngle K (g i)))
        (Finset.mem_univ g)
    have hh := abs_score_sub_le (fun e : Edge n => e.val.1) (fun e : Edge n => e.val.2)
      w φ hw θ (fun i => meshAngle K (g i)) (Real.pi / K) hg
    change |score w φ θ - score w φ (fun i => meshAngle K (g i))| ≤ _ at hh
    rw [← mul_div_assoc] at hh
    linarith only [hm, (le_abs_self _).trans hh]

/-- Deterministic bound combining Gram perturbations and the angular grid. -/
theorem abs_best_sub_meshBest_le {n K : ℕ} (hK : 0 < K) (w : Edge n → ℝ)
    (hw : ∀ e, 0 ≤ w e) (z y : Edge n → ℂ) (hz : ∀ e, z e ≠ 0) :
    |best w (fun e => (z e).arg) - meshBest K w (fun e => (y e).arg)| ≤
      (∑ e, w e * (2 * ‖z e - y e‖ / ‖z e‖)) +
        (∑ e, w e) * (2 * Real.pi / K) := by
  let a := best w (fun e => (z e).arg)
  let b := best w (fun e => (y e).arg)
  let c := meshBest K w (fun e => (y e).arg)
  change |a - c| ≤ _
  obtain ⟨hb0, hb⟩ := best_sub_meshBest_le hK w (fun e => (y e).arg) hw
  change 0 ≤ b - c at hb0
  change b - c ≤ _ at hb
  calc
    |a - c| = |(a - b) + (b - c)| := by congr 1; ring
    _ ≤ |a - b| + |b - c| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hb0]
      refine add_le_add ((abs_best_gram_sub_le w hw z y).trans ?_) hb
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e)
      apply (le_div_iff₀ (norm_pos_iff.mpr (hz e))).mpr
      rw [mul_comm]
      exact norm_mul_phase_error_le _ _

/-- If each row changes by at most δ and the rows have norms bounded by one,
each Gram entry changes by at most twice δ. -/
theorem norm_gram_sub_le {J : Type*} [Fintype J] (x y x' y' : EuclideanSpace ℂ J)
    (hx : ‖x‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) (δ : ℝ)
    (hxx' : ‖x - x'‖ ≤ δ) (hyy' : ‖y - y'‖ ≤ δ) :
    ‖inner ℂ y x - inner ℂ y' x'‖ ≤ 2 * δ := by
  have he : inner ℂ y x - inner ℂ y' x' =
      inner ℂ (y - y') x + inner ℂ y' (x - x') := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ ‖inner ℂ (y - y') x‖ + ‖inner ℂ y' (x - x')‖ := norm_add_le _ _
    _ ≤ ‖y - y'‖ * ‖x‖ + ‖y'‖ * ‖x - x'‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ 2 * δ := by
      rw [two_mul]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hyy')
        ((mul_le_of_le_one_left (norm_nonneg _) hy').trans hxx')

theorem continuous_best {n : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Continuous (best w) := by
  let W : ℝ≥0 := ⟨∑ e, w e, sum_nonneg fun e _ => hw e⟩
  apply (LipschitzWith.of_dist_le_mul (K := W) (f := best w) ?_).continuous
  intro φ ψ
  rw [Real.dist_eq]
  have hscore (a b : Edge n → ℝ) (θ : Fin n → ℝ) :
      score w a θ - score w b θ ≤ (W : ℝ) * ‖a - b‖ := by
    unfold score
    rw [← sum_sub_distrib, show (W : ℝ) = ∑ e, w e from rfl, sum_mul]
    apply sum_le_sum
    intro e _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hw e)
    refine (le_abs_self _).trans ((Real.abs_cos_sub_cos_le _ _).trans ?_)
    have he : a e - θ e.val.1 + θ e.val.2 - (b e - θ e.val.1 + θ e.val.2)
        = (a - b) e := by change _ = a e - b e; ring
    rw [he, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (a - b) e
  have hbest (a b : Edge n → ℝ) :
      best w a - best w b ≤ (W : ℝ) * ‖a - b‖ := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le (score_set_nonempty w a)
    rintro _ ⟨θ, hθ, rfl⟩
    exact (sub_le_iff_le_add.mp (hscore a b θ)).trans
      (add_le_add_right (score_le_best w b hw θ hθ) _)
  rw [abs_sub_le_iff]
  exact ⟨by simpa only [dist_eq_norm] using hbest φ ψ,
    by simpa only [dist_eq_norm, norm_sub_rev] using hbest ψ φ⟩

end MO492230

namespace MO492230

open Finset

private noncomputable def ray (a : ℝ) : ℂ := Complex.exp (Complex.I * (a : ℂ))

private theorem norm_ray (a : ℝ) : ‖ray a‖ = 1 := by
  simp [ray, Complex.norm_exp, Complex.mul_re]

private theorem norm_ray_sub_le (a b : ℝ) : ‖ray a - ray b‖ ≤ |a - b| := by
  have he : ray a - ray b = ray b * (ray (a - b) - 1) := by
    rw [mul_sub, mul_one]
    have hm : ray b * ray (a - b) = ray a := by
      unfold ray
      rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
      rw [show b + (a - b) = a by ring]
    rw [hm]
  rw [he, norm_mul, norm_ray, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem sq_sqrt_diff_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ |x-y| := by
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  by_cases h : x ≤ y
  · have hs := Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hs)]
  · have hs := Real.sqrt_le_sqrt (le_of_not_ge h)
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    nlinarith [mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr hs)]

noncomputable def polarRow {I : Type*} [Fintype I] (p a : I → ℝ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => (Real.sqrt (p i) : ℂ) * ray (a i))

theorem norm_polarRow {I : Type*} [Fintype I] (p a : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : ‖polarRow p a‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hterm (i : I) : ‖polarRow p a i‖ ^ 2 = p i := by
    change ‖(Real.sqrt (p i) : ℂ) * ray (a i)‖ ^ 2 = p i
    rw [norm_mul, norm_ray, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp i)]
  simp_rw [hterm]
  rw [hs, Real.sqrt_one]

/-- Changing the masses by at most η and the angles by at most ε perturbs
a normalized row by at most √(card I · η) + ε. -/
theorem norm_polarRow_sub_le {I : Type*} [Fintype I] (p q a b : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    {η ε : ℝ} (hε : 0 ≤ ε) (hm : ∀ i, |p i - q i| ≤ η)
    (ha : ∀ i, |a i - b i| ≤ ε) :
    ‖polarRow p a - polarRow q b‖ ≤ Real.sqrt (Fintype.card I * η) + ε := by
  have h₁ : ‖polarRow p a - polarRow q a‖ ≤ Real.sqrt (Fintype.card I * η) := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _ : I, η := by
        apply sum_le_sum
        intro i _
        change ‖(Real.sqrt (p i) : ℂ) * ray (a i) - (Real.sqrt (q i) : ℂ) * ray (a i)‖ ^ 2 ≤ η
        rw [← sub_mul, norm_mul, norm_ray, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        exact (sq_sqrt_diff_le (hp i) (hq i)).trans (hm i)
      _ = _ := by simp
  have h₂ : ‖polarRow q a - polarRow q b‖ ≤ ε := by
    apply (sq_le_sq₀ (norm_nonneg _) hε).mp
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ i, q i * ε^2 := by
        apply sum_le_sum
        intro i _
        change ‖(Real.sqrt (q i) : ℂ) * ray (a i) - (Real.sqrt (q i) : ℂ) * ray (b i)‖ ^ 2 ≤ _
        rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq i)]
        exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) hε).mpr ((norm_ray_sub_le _ _).trans (ha i))) (hq i)
      _ = _ := by rw [← sum_mul, hs, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (polarRow q a) _).trans (add_le_add h₁ h₂)

theorem sorted_real_mergeSort (xs : List ℝ) : xs.mergeSort.Pairwise (· ≤ ·) := by
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun (a b : ℝ) => decide (a ≤ b))
    (fun a b c => by simp only [decide_eq_true_eq]; exact le_trans)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) xs

/-- A monotone rounding map commutes with sorting, including ties. -/
theorem mergeSort_map_monotone (f : ℝ → ℝ) (hf : Monotone f) (xs : List ℝ) :
    (xs.mergeSort.map f) = (xs.map f).mergeSort := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ hab hba => le_antisymm hab hba) ?_ (sorted_real_mergeSort _) ?_
  · rw [List.pairwise_map]
    exact (sorted_real_mergeSort xs).imp (fun h => hf h)
  · exact ((List.mergeSort_perm xs _).map f).trans (List.mergeSort_perm (xs.map f) _).symm

/-- Adjacent differences of cuts indexed from 0 to d. -/
def spacing {d : ℕ} (c : Fin (d+1) → ℝ) (i : Fin d) : ℝ :=
  c i.succ - c i.castSucc

theorem sum_spacing {d : ℕ} (c : Fin (d+1) → ℝ) :
    ∑ i, spacing c i = c (Fin.last d) - c 0 := by
  let v : ℕ → ℝ := fun i => if h : i < d+1 then c ⟨i, h⟩ else 0
  calc
    _ = ∑ i : Fin d, (v (i.val+1) - v i.val) := by
      apply sum_congr rfl
      intro i _
      have h₀ : i.val < d+1 := Nat.lt_succ_of_lt i.isLt
      have h₁ : i.val + 1 < d+1 := Nat.succ_lt_succ i.isLt
      simp only [spacing, v, dif_pos h₀, dif_pos h₁]
      rfl
    _ = v d - v 0 := by rw [Fin.sum_univ_eq_sum_range (fun i => v (i+1) - v i), sum_range_sub]
    _ = _ := by simp [v, Fin.last]

/-- Simultaneous perturbation of all cuts changes any one gap by at most twice
the maximum perturbation of a cut. -/
theorem abs_spacing_sub_le {d : ℕ} (c c' : Fin (d+1) → ℝ) {η : ℝ}
    (h : ∀ i, |c i - c' i| ≤ η) (i : Fin d) :
    |spacing c i - spacing c' i| ≤ 2 * η := by
  rw [show spacing c i - spacing c' i =
      (c i.succ - c' i.succ) + -(c i.castSucc - c' i.castSucc) by unfold spacing; ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg, two_mul]; exact add_le_add (h _) (h _))

/-- For sorted cuts with fixed endpoints, binwise rounding preserves the
unit row norm and gives the prescribed Euclidean row error. -/
theorem norm_rounded_row_sub_le {d J : ℕ} (hJ : 0 < J)
    (c c' : Fin (d+1) → ℝ) (a b : Fin d → ℝ)
    (hc : Monotone c) (hc' : Monotone c')
    (h₀' : c' 0 = 0) (h₁' : c' (Fin.last d) = 1)
    (hcuts : ∀ i, |c i - c' i| ≤ 1 / (2 * J))
    (hangles : ∀ i, |a i - b i| ≤ Real.pi / J) :
    ‖polarRow (spacing c) a - polarRow (spacing c') b‖ ≤
      Real.sqrt ((d : ℝ) / J) + Real.pi / J := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hnonneg (v : Fin (d+1) → ℝ) (hv : Monotone v) (i : Fin d) : 0 ≤ spacing v i :=
    sub_nonneg.mpr (hv (by change i.val ≤ i.val + 1; omega))
  have hsum : ∑ i, spacing c' i = 1 := by rw [sum_spacing, h₀', h₁', sub_zero]
  have hgap (i : Fin d) : |spacing c i - spacing c' i| ≤ 1 / (J : ℝ) := by
    convert abs_spacing_sub_le c c' hcuts i using 1
    field_simp
  simpa only [Fintype.card_fin, mul_one_div] using
    norm_polarRow_sub_le _ _ _ _ (hnonneg c hc) (hnonneg c' hc') hsum
      (div_nonneg Real.pi_pos.le hj.le) hgap hangles

/-- Midpoint of the bin containing x. The extension to the real line is used
only for the monotonicity needed to commute the map with sorting. -/
noncomputable def midpointRound (J : ℕ) (x : ℝ) : ℝ :=
  ((⌊(J : ℝ) * x⌋₊ : ℝ) + 1 / 2) / J

theorem midpointRound_monotone (J : ℕ) : Monotone (midpointRound J) := by
  intro x y hxy
  unfold midpointRound
  have hf := Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg J))
  have hreal : (⌊(J : ℝ) * x⌋₊ : ℝ) ≤ (⌊(J : ℝ) * y⌋₊ : ℝ) := by exact_mod_cast hf
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg J)

theorem midpointRound_bin {J : ℕ} (hJ : 0 < J) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ⌊(J : ℝ) * x⌋₊ < J := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  apply (Nat.floor_lt (mul_nonneg hj.le hx.1)).mpr
  simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 hj

theorem abs_sub_midpointRound_le {J : ℕ} (hJ : 0 < J) {x : ℝ} (hx : 0 ≤ x) :
    |x - midpointRound J x| ≤ 1 / (2 * J) := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  let k := ⌊(J : ℝ) * x⌋₊
  have hl : (k : ℝ) ≤ J * x := Nat.floor_le (mul_nonneg hj.le hx)
  have hu : (J : ℝ) * x < k + 1 := Nat.lt_floor_add_one _
  have he : x - midpointRound J x = ((J : ℝ) * x - (k + 1 / 2)) / J := by
    change x - ((k : ℝ) + 1 / 2) / J = _
    field_simp
  rw [he, abs_div, abs_of_nonneg hj.le, show 1 / (2 * (J : ℝ)) = (1 / 2) / J by ring]
  apply div_le_div_of_nonneg_right _ hj.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_angle_sub_midpointRound_le {J : ℕ} (hJ : 0 < J) {x : ℝ} (hx : 0 ≤ x) :
    |2 * Real.pi * x - 2 * Real.pi * midpointRound J x| ≤ Real.pi / J := by
  have hp := Real.pi_pos
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    _ ≤ 2 * Real.pi * (1 / (2 * J)) :=
      mul_le_mul_of_nonneg_left (abs_sub_midpointRound_le hJ hx) (by positivity)
    _ = _ := by field_simp

end MO492230

namespace MO492230

open OMA.S_mo_492230

/-- The bin used by the statement when a uniform coordinate is rounded. -/
noncomputable def binIndex {J : ℕ} (hJ : 0 < J) (x : ℝ) (hx : x ∈ Set.Ico 0 1) : Fin J :=
  ⟨⌊(J : ℝ) * x⌋₊, midpointRound_bin hJ hx⟩

/-- The statement's rounded internal cuts are the sorted original cuts
with the same midpoint map applied to each one. -/
theorem cuts_binIndex {m J : ℕ} (hJ : 0 < J) (x : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    cuts (fun i => binIndex hJ (x i) (hx i)) =
      0 :: ((List.ofFn x).mergeSort.map (midpointRound J)) ++ [1] := by
  rw [mergeSort_map_monotone _ (midpointRound_monotone _)]
  simp only [cuts, List.map_ofFn]
  rfl

/-- Every entry of the padded cut list changes by at most half a bin. -/
theorem abs_cut_sub_binned_le {m J : ℕ} (hJ : 0 < J) (x : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) (k : ℕ) :
    |((0 :: (List.ofFn x).mergeSort ++ [1])[k]?).getD 0 -
      ((cuts (fun i => binIndex hJ (x i) (hx i)))[k]?).getD 0| ≤ 1 / (2 * J) := by
  rw [cuts_binIndex]
  let xs := (List.ofFn x).mergeSort
  change |((0 :: xs ++ [1])[k]?).getD 0 - ((0 :: xs.map (midpointRound J) ++ [1])[k]?).getD 0| ≤ _
  cases k with
  | zero => simp
  | succ k =>
    change |((xs ++ [1])[k]?).getD 0 - ((xs.map (midpointRound J) ++ [1])[k]?).getD 0| ≤ _
    by_cases hk : k < xs.length
    · have hkm : k < (xs.map (midpointRound J)).length := by simpa using hk
      rw [List.getElem?_append_left hk, List.getElem?_append_left hkm,
        List.getElem?_map, List.getElem?_eq_getElem hk]
      change |xs[k] - midpointRound J xs[k]| ≤ _
      apply abs_sub_midpointRound_le hJ
      have hm : xs[k] ∈ List.ofFn x :=
        (List.mem_mergeSort).mp (List.getElem_mem hk)
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      rw [← hi]
      exact (hx i).1
    · have hkm : (xs.map (midpointRound J)).length ≤ k := by simpa using Nat.le_of_not_gt hk
      rw [List.getElem?_append_right (Nat.le_of_not_gt hk), List.getElem?_append_right hkm,
        List.length_map, sub_self, abs_zero]
      positivity

private def paddedCut {m : ℕ} (xs : List ℝ) (i : Fin (m+2)) : ℝ :=
  ((0 :: xs ++ [1])[i.val]?).getD 0

private theorem paddedCut_first {m : ℕ} (xs : List ℝ) :
    paddedCut xs (0 : Fin (m+2)) = 0 := rfl

private theorem paddedCut_last {m : ℕ} (xs : List ℝ) (hlen : xs.length = m) :
    paddedCut xs (Fin.last (m+1)) = 1 := by
  change ((xs ++ [1])[m]?).getD 0 = 1
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

private theorem paddedCut_mono {m : ℕ} (xs : List ℝ) (hlen : xs.length = m)
    (hxs : xs.Pairwise (· ≤ ·)) (hmem : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (paddedCut (m := m) xs) := by
  let ys : List ℝ := 0 :: xs ++ [1]
  have hlen' : ys.length = m+2 := by simp [ys, hlen]
  have hs : ys.Pairwise (· ≤ ·) := by
    change (0 :: (xs ++ [1])).Pairwise (· ≤ ·)
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, hxs, by simp, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hmem x hx).1
      · simpa using List.mem_singleton.mp hx ▸ (zero_le_one : (0 : ℝ) ≤ 1)
    · intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact (hmem x hx).2
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  change (ys[i.val]?).getD 0 ≤ (ys[j.val]?).getD 0
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  exact List.pairwise_iff_getElem.mp hs _ _ (by omega) (by omega) hij

private theorem real_mid_nonneg_le_one {J : ℕ} (hJ : 0 < J) (i : Fin J) :
    mid i ∈ Set.Icc (0 : ℝ) 1 := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hi : (i.val : ℝ) + 1 ≤ J := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  constructor
  · exact div_nonneg (by positivity) hj.le
  · unfold mid
    exact (div_le_iff₀ hj).mpr (by linarith)

noncomputable def idealRow {m : ℕ} (x : Fin m → ℝ) (θ : Fin (m+1) → ℝ) :
    EuclideanSpace ℂ (Fin (m+1)) :=
  polarRow (spacing (paddedCut (List.ofFn x).mergeSort)) (fun i => 2 * Real.pi * θ i)

theorem norm_idealRow {m : ℕ} (x : Fin m → ℝ) (θ : Fin (m+1) → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) : ‖idealRow x θ‖ = 1 := by
  let xs := (List.ofFn x).mergeSort
  let c : Fin (m+2) → ℝ := paddedCut xs
  have hl : xs.length = m := by simp [xs]
  have hm : Monotone c := paddedCut_mono xs hl (sorted_real_mergeSort _) (by
    intro x' hx'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_mergeSort.mp hx')
    exact ⟨(hx i).1, (hx i).2.le⟩)
  apply norm_polarRow _ _
  · intro i
    exact sub_nonneg.mpr (hm (show i.val ≤ i.val+1 by omega))
  · change ∑ i, spacing c i = 1
    rw [sum_spacing]
    change paddedCut xs (Fin.last (m+1)) - paddedCut xs (0 : Fin (m+2)) = 1
    rw [paddedCut_first, paddedCut_last _ hl, sub_zero]

private theorem gridRow_polar {m J : ℕ} (a : Fin m → Fin J) (b : Fin (m+1) → Fin J) :
    WithLp.toLp 2 (gridRow a b) =
      polarRow (spacing (paddedCut (List.ofFn fun i => mid (a i)).mergeSort))
        (fun i => 2 * Real.pi * mid (b i)) := by
  apply PiLp.ext
  intro i
  change gridRow a b i = _
  unfold gridRow polarRow ray spacing paddedCut
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [mul_comm Complex.I]
  rfl

theorem norm_gridRow {m J : ℕ} (hJ : 0 < J) (a : Fin m → Fin J) (b : Fin (m+1) → Fin J) :
    ‖(WithLp.toLp 2 (gridRow a b) : EuclideanSpace ℂ (Fin (m+1)))‖ = 1 := by
  rw [gridRow_polar]
  let ys := (List.ofFn fun i => mid (a i)).mergeSort
  let c : Fin (m+2) → ℝ := paddedCut ys
  have hr : ys.length = m := by simp [ys]
  have hm : Monotone c := paddedCut_mono ys hr (sorted_real_mergeSort _) (by
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_mergeSort.mp hy)
    exact real_mid_nonneg_le_one hJ (a i))
  apply norm_polarRow _ _
  · intro i
    exact sub_nonneg.mpr (hm (show i.val ≤ i.val+1 by omega))
  · change ∑ i, spacing c i = 1
    rw [sum_spacing]
    change paddedCut ys (Fin.last (m+1)) - paddedCut ys (0 : Fin (m+2)) = 1
    rw [paddedCut_first, paddedCut_last _ hr, sub_zero]

/-- The uniform coordinates and their exact statement grid rows are coupled
with the advertised Euclidean error. -/
theorem gridRow_coupling {m J : ℕ} (hJ : 0 < J) (x : Fin m → ℝ)
    (θ : Fin (m+1) → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1) (hθ : ∀ i, θ i ∈ Set.Ico 0 1) :
    let a := fun i => binIndex hJ (x i) (hx i)
    let b := fun i => binIndex hJ (θ i) (hθ i)
    ‖idealRow x θ - WithLp.toLp 2 (gridRow a b)‖ ≤
      Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J := by
  dsimp only
  let a := fun i => binIndex hJ (x i) (hx i)
  let b := fun i => binIndex hJ (θ i) (hθ i)
  let xs := (List.ofFn x).mergeSort
  let ys := (List.ofFn fun i => mid (a i)).mergeSort
  have hl : xs.length = m := by simp [xs]
  have hr : ys.length = m := by simp [ys]
  have hxs : Monotone (paddedCut (m := m) xs) :=
    paddedCut_mono xs hl (sorted_real_mergeSort _) (by
      intro x' hx'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_mergeSort.mp hx')
      exact ⟨(hx i).1, (hx i).2.le⟩)
  have hys : Monotone (paddedCut (m := m) ys) :=
    paddedCut_mono ys hr (sorted_real_mergeSort _) (by
      intro y' hy'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_mergeSort.mp hy')
      exact real_mid_nonneg_le_one hJ (a i))
  change ‖idealRow x θ - WithLp.toLp 2 (gridRow a b)‖ ≤ _
  rw [gridRow_polar]
  exact norm_rounded_row_sub_le hJ _ _ _ _ hxs hys
    (paddedCut_first _) (paddedCut_last _ hr)
    (fun i => abs_cut_sub_binned_le hJ x hx i.val)
    (fun i => abs_angle_sub_midpointRound_le hJ (hθ i).1)

/-- Each rounded bin has the same mass under uniform Lebesgue measure. -/
theorem volume_bin {J : ℕ} (hJ : 0 < J) (j : Fin J) :
    MeasureTheory.volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ ⌊(J : ℝ) * x⌋₊ = j.val} =
      ENNReal.ofReal (1 / (J : ℝ)) := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hj1 : (j.val : ℝ) + 1 ≤ J := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have he : {x : ℝ | x ∈ Set.Ico 0 1 ∧ ⌊(J : ℝ) * x⌋₊ = j.val} =
      Set.Ico ((j.val : ℝ) / J) (((j.val : ℝ) + 1) / J) := by
    ext x
    constructor
    · rintro ⟨hx, hfloor⟩
      obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff (mul_nonneg hj.le hx.1)).mp hfloor
      exact ⟨(div_le_iff₀ hj).mpr (by rwa [mul_comm]),
        (lt_div_iff₀ hj).mpr (by rwa [mul_comm])⟩
    · rintro ⟨hl, hu⟩
      have h0 := (div_nonneg (Nat.cast_nonneg j.val) hj.le).trans hl
      have h1 : x < 1 := hu.trans_le ((div_le_iff₀ hj).mpr (by simpa only [one_mul] using hj1))
      exact ⟨⟨h0, h1⟩, (Nat.floor_eq_iff (mul_nonneg hj.le h0)).mpr
        ⟨by rw [mul_comm]; exact (div_le_iff₀ hj).mp hl,
         by rw [mul_comm]; exact (lt_div_iff₀ hj).mp hu⟩⟩
  rw [he, Real.volume_Ico]
  congr 1
  ring

/-- Pointwise estimate before averaging over the uniform coordinates. -/
theorem ideal_score_grid_error {n m J K : ℕ} (hJ : 0 < J) (hK : 0 < K)
    (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (x : Fin n → Fin m → ℝ) (θ : Fin n → Fin (m+1) → ℝ)
    (hx : ∀ i j, x i j ∈ Set.Ico 0 1) (hθ : ∀ i j, θ i j ∈ Set.Ico 0 1) :
    let a := fun i j => binIndex hJ (x i j) (hx i j)
    let b := fun i j => binIndex hJ (θ i j) (hθ i j)
    let u := fun i => idealRow (x i) (θ i)
    let z := fun e : Edge n => inner ℂ (u e.val.2) (u e.val.1)
    (∀ e, z e ≠ 0) →
      |best w (gramPhase fun i j => u i j) -
        meshBest K w (gramPhase fun i => gridRow (a i) (b i))| ≤
        (∑ e, w e * (4 * (Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J) / ‖z e‖)) +
          (∑ e, w e) * (2 * Real.pi / K) := by
  dsimp only
  intro hz
  let a := fun i j => binIndex hJ (x i j) (hx i j)
  let b := fun i j => binIndex hJ (θ i j) (hθ i j)
  let u := fun i => idealRow (x i) (θ i)
  let v : Fin n → EuclideanSpace ℂ (Fin (m+1)) :=
    fun i => WithLp.toLp 2 (gridRow (a i) (b i))
  let z := fun e : Edge n => inner ℂ (u e.val.2) (u e.val.1)
  let y := fun e : Edge n => inner ℂ (v e.val.2) (v e.val.1)
  let δ := Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J
  have hφ (s : Fin n → EuclideanSpace ℂ (Fin (m+1))) :
      gramPhase (fun i j => s i j) = fun e => (inner ℂ (s e.val.2) (s e.val.1)).arg := by
    funext e
    unfold gramPhase
    rw [PiLp.inner_apply]
    rfl
  change |best w (gramPhase fun i j => u i j) -
    meshBest K w (gramPhase fun i j => v i j)| ≤ _
  rw [hφ u, hφ v]
  refine (abs_best_sub_meshBest_le hK w hw z y hz).trans (add_le_add ?_ le_rfl)
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hw e)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have he : ‖z e - y e‖ ≤ 2 * δ :=
    norm_gram_sub_le _ _ _ _ ((norm_idealRow _ _ (hx _)).le)
      ((norm_gridRow hJ _ _).le) δ (gridRow_coupling hJ _ _ (hx _) (hθ _))
      (gridRow_coupling hJ _ _ (hx _) (hθ _))
  change 2 * ‖z e - y e‖ ≤ 4 * δ
  linarith only [he]

end MO492230

namespace MO492230

open OMA.S_mo_492230 MeasureTheory Finset
open scoped ENNReal

noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Ico]

/-- A measurable total version of binIndex. Modulo only affects arguments
outside the unit interval. -/
noncomputable def roundBin {J : ℕ} (hJ : 0 < J) (x : ℝ) : Fin J :=
  ⟨⌊(J : ℝ) * x⌋₊ % J, Nat.mod_lt _ hJ⟩

theorem measurable_roundBin {J : ℕ} (hJ : 0 < J) : Measurable (roundBin hJ) := by
  let f : ℕ → Fin J := fun k => ⟨k % J, Nat.mod_lt _ hJ⟩
  exact (measurable_of_countable f).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

theorem roundBin_eq_binIndex {J : ℕ} (hJ : 0 < J) (x : ℝ) (hx : x ∈ Set.Ico 0 1) :
    roundBin hJ x = binIndex hJ x hx :=
  Fin.ext (Nat.mod_eq_of_lt (midpointRound_bin hJ hx))

theorem unitLaw_roundBin_singleton {J : ℕ} (hJ : 0 < J) (j : Fin J) :
    (unitLaw.map (roundBin hJ)) {j} = ENNReal.ofReal (1 / (J : ℝ)) := by
  rw [Measure.map_apply (measurable_roundBin hJ) (measurableSet_singleton _),
    unitLaw, Measure.restrict_apply ((measurable_roundBin hJ) (measurableSet_singleton _))]
  have heq : (roundBin hJ ⁻¹' {j}) ∩ Set.Ico (0 : ℝ) 1 =
      {x : ℝ | x ∈ Set.Ico 0 1 ∧ ⌊(J : ℝ) * x⌋₊ = j.val} := by
    ext x
    constructor
    · intro h
      obtain ⟨he, hx⟩ := h
      rw [Set.mem_preimage, Set.mem_singleton_iff, roundBin_eq_binIndex hJ x hx] at he
      exact ⟨hx, congrArg Fin.val he⟩
    · rintro ⟨hx, he⟩
      refine ⟨?_, hx⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, roundBin_eq_binIndex hJ x hx]
      exact Fin.ext he
  rw [heq, volume_bin hJ j]

abbrev UniformCoordinates (n m : ℕ) :=
  (Fin n → Fin m → ℝ) × (Fin n → Fin (m+1) → ℝ)

noncomputable def uniformCoordinatesLaw (n m : ℕ) : Measure (UniformCoordinates n m) :=
  (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => unitLaw).prod
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (m+1) => unitLaw)

noncomputable def roundCoordinates {n m J : ℕ} (hJ : 0 < J) (u : UniformCoordinates n m) :
    Grids n m J :=
  (fun i j => roundBin hJ (u.1 i j), fun i j => roundBin hJ (u.2 i j))

private theorem measurable_roundRows {n k J : ℕ} (hJ : 0 < J) :
    Measurable (fun (u : Fin n → Fin k → ℝ) i j => roundBin hJ (u i j)) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (measurable_roundBin hJ).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

theorem measurable_roundCoordinates {n m J : ℕ} (hJ : 0 < J) :
    Measurable (roundCoordinates (n := n) (m := m) hJ) :=
  (measurable_roundRows hJ).prodMap (measurable_roundRows hJ)

private theorem roundRows_map {n k J : ℕ} (hJ : 0 < J) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin k => unitLaw).map
      (fun (u : Fin n → Fin k → ℝ) i j => roundBin hJ (u i j)) =
      Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin k => unitLaw.map (roundBin hJ) := by
  let f : Fin n → (Fin k → ℝ) → (Fin k → Fin J) := fun _ u j => roundBin hJ (u j)
  have hf (i : Fin n) : AEMeasurable (f i) (Measure.pi fun _ : Fin k => unitLaw) :=
    (measurable_pi_lambda _ fun j => (measurable_roundBin hJ).comp (measurable_pi_apply j)).aemeasurable
  calc
    _ = Measure.pi (fun i => (Measure.pi fun _ : Fin k => unitLaw).map (f i)) :=
      Measure.pi_map_pi hf
    _ = _ := by
      apply congrArg Measure.pi
      funext i
      exact Measure.pi_map_pi (μ := fun _ : Fin k => unitLaw)
        (f := fun _ => roundBin hJ) (fun _ => (measurable_roundBin hJ).aemeasurable)

/-- Rounding the independent unit coordinates has the uniform law on Grids. -/
theorem roundCoordinates_map {n m J : ℕ} (hJ : 0 < J) :
    (uniformCoordinatesLaw n m).map (roundCoordinates hJ) =
      (Fintype.card (Grids n m J) : ℝ≥0∞)⁻¹ • Measure.count := by
  let ν := Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => unitLaw.map (roundBin hJ)
  let ξ := Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin (m+1) => unitLaw.map (roundBin hJ)
  let c := ENNReal.ofReal (1 / (J : ℝ))
  have hm : (uniformCoordinatesLaw n m).map (roundCoordinates hJ) = ν.prod ξ := by
    change (uniformCoordinatesLaw n m).map (Prod.map
      (fun (u : Fin n → Fin m → ℝ) i j => roundBin hJ (u i j))
      (fun (u : Fin n → Fin (m+1) → ℝ) i j => roundBin hJ (u i j))) = _
    rw [uniformCoordinatesLaw, ← Measure.map_prod_map _ _ (measurable_roundRows hJ)
      (measurable_roundRows hJ), roundRows_map, roundRows_map]
  have hsingle (a : Grids n m J) : (ν.prod ξ) {a} = (c^m)^n * (c^(m+1))^n := by
    rcases a with ⟨a, b⟩
    change (ν.prod ξ) {(a,b)} = _
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp [ν, ξ, c, Measure.pi_singleton, unitLaw_roundBin_singleton hJ]
  have hup : IsProbabilityMeasure (ν.prod ξ) := by
    rw [← hm]
    unfold uniformCoordinatesLaw
    exact Measure.isProbabilityMeasure_map (measurable_roundCoordinates hJ).aemeasurable
  have hc : (Fintype.card (Grids n m J) : ℝ≥0∞) * ((c^m)^n * (c^(m+1))^n) = 1 := by
    have hs := sum_measure_singleton (μ := ν.prod ξ) (s := (univ : Finset (Grids n m J)))
    simpa [hsingle, measure_univ] using hs
  have hn : Nonempty (Grids n m J) :=
    ⟨⟨fun _ _ => ⟨0, hJ⟩, fun _ _ => ⟨0, hJ⟩⟩⟩
  have hcard : (Fintype.card (Grids n m J) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hi := congrArg (fun q : ℝ≥0∞ => (Fintype.card (Grids n m J) : ℝ≥0∞)⁻¹ * q) hc
  rw [← mul_assoc, ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _), one_mul, mul_one] at hi
  rw [hm]
  apply Measure.ext_of_singleton
  intro a
  simpa [hsingle, Measure.smul_apply] using hi

theorem integral_roundCoordinates {n m J : ℕ} (hJ : 0 < J) (f : Grids n m J → ℝ) :
    ∫ u, f (roundCoordinates hJ u) ∂uniformCoordinatesLaw n m =
      (∑ g, f g) / (Fintype.card (Grids n m J) : ℝ) := by
  rw [← integral_map (measurable_roundCoordinates hJ).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, roundCoordinates_map hJ]
  rw [integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp [div_eq_mul_inv, mul_comm]

theorem ae_uniformCoordinates_mem {n m : ℕ} :
    ∀ᵐ u ∂uniformCoordinatesLaw n m,
      (∀ i j, u.1 i j ∈ Set.Ico 0 1) ∧ (∀ i j, u.2 i j ∈ Set.Ico 0 1) := by
  have hrows (k : ℕ) :
      ∀ᵐ u ∂Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin k => unitLaw),
        ∀ i j, u i j ∈ Set.Ico 0 1 := by
    rw [ae_all_iff]
    intro i
    have h : ∀ᵐ (v : Fin k → ℝ) ∂Measure.pi (fun _ : Fin k => unitLaw),
        ∀ j, v j ∈ Set.Ico 0 1 := by
      rw [ae_all_iff]
      intro j
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => unitLaw) j).ae
        (ae_restrict_mem (μ := volume) measurableSet_Ico)
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => Measure.pi fun _ : Fin k => unitLaw) i).ae h
  exact (Measure.quasiMeasurePreserving_fst.ae (hrows m)).and
    (Measure.quasiMeasurePreserving_snd.ae (hrows (m+1)))

noncomputable def idealScore {n m : ℕ} (w : Edge n → ℝ) (u : UniformCoordinates n m) : ℝ :=
  best w (gramPhase fun i j => idealRow (u.1 i) (u.2 i) j)

noncomputable def roundedScore {n m J : ℕ} (hJ : 0 < J) (K : ℕ) (w : Edge n → ℝ)
    (u : UniformCoordinates n m) : ℝ :=
  meshBest K w (gramPhase fun i => gridRow ((roundCoordinates hJ u).1 i)
    ((roundCoordinates hJ u).2 i))

theorem integral_roundedScore {n m J : ℕ} (hJ : 0 < J) (K : ℕ) (w : Edge n → ℝ) :
    ∫ u, roundedScore (m := m) hJ K w u ∂uniformCoordinatesLaw n m = quadrature m J K w :=
  integral_roundCoordinates hJ
    (fun g => meshBest K w (gramPhase fun i => gridRow (g.1 i) (g.2 i)))

noncomputable def idealGram {n m : ℕ} (u : UniformCoordinates n m) (e : Edge n) : ℂ :=
  inner ℂ (idealRow (u.1 e.val.2) (u.2 e.val.2)) (idealRow (u.1 e.val.1) (u.2 e.val.1))

noncomputable def idealGramInv {n m : ℕ} (e : Edge n) (u : UniformCoordinates n m) : ℝ :=
  ‖idealGram u e‖⁻¹

/-- All deterministic and finite averaging steps, assuming the inverse moment estimate. -/
theorem ideal_expectation_grid_error {n m J K : ℕ} (hJ : 0 < J) (hK : 0 < K)
    (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hi : Integrable (idealScore (m := m) w) (uniformCoordinatesLaw n m))
    (hz : ∀ᵐ u ∂uniformCoordinatesLaw n m, ∀ e, idealGram u e ≠ 0)
    (hv : ∀ e : Edge n, Integrable (idealGramInv (m := m) e) (uniformCoordinatesLaw n m))
    (hmean : ∀ e : Edge n, ∫ u, idealGramInv e u ∂uniformCoordinatesLaw n m ≤
      2 * Real.sqrt (m+1 : ℕ)) :
    |(∫ u, idealScore w u ∂uniformCoordinatesLaw n m) - quadrature m J K w| ≤
      (∑ e, w e) * (8 * Real.sqrt (m+1 : ℕ) *
        (Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J) + 2 * Real.pi / K) := by
  let μ := uniformCoordinatesLaw n m
  let δ := Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J
  let gap := (∑ e, w e) * (2 * Real.pi / K)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hμ : IsProbabilityMeasure μ := by unfold μ uniformCoordinatesLaw; infer_instance
  have hr : Integrable (roundedScore (m := m) hJ K w) μ := by
    let f : Grids n m J → ℝ := fun g => meshBest K w (gramPhase fun i => gridRow (g.1 i) (g.2 i))
    let _ := Measure.isProbabilityMeasure_map
      (μ := μ) (measurable_roundCoordinates (n := n) (m := m) hJ).aemeasurable
    have hf : Integrable f (μ.map (roundCoordinates hJ)) := Integrable.of_finite
    exact hf.comp_measurable (measurable_roundCoordinates hJ)
  have hb : ∀ᵐ u ∂μ, |idealScore w u - roundedScore hJ K w u| ≤
      (∑ e, (w e * (4 * δ)) * idealGramInv e u) + gap := by
    filter_upwards [ae_uniformCoordinates_mem (n := n) (m := m), hz] with u hu hne
    obtain ⟨hx, hθ⟩ := hu
    have h := ideal_score_grid_error hJ hK w hw u.1 u.2 hx hθ hne
    have ha : (fun i j => binIndex hJ (u.1 i j) (hx i j)) = (roundCoordinates hJ u).1 := by
      funext i j
      exact (roundBin_eq_binIndex hJ _ (hx i j)).symm
    have hb' : (fun i j => binIndex hJ (u.2 i j) (hθ i j)) = (roundCoordinates hJ u).2 := by
      funext i j
      exact (roundBin_eq_binIndex hJ _ (hθ i j)).symm
    dsimp only at h
    simp only [congrFun ha, congrFun hb'] at h
    simpa only [idealScore, roundedScore, idealGramInv, idealGram, δ, gap, div_eq_mul_inv, mul_assoc]
      using h
  have hterm (e : Edge n) :
      Integrable (fun u => (w e * (4 * δ)) * idealGramInv e u) μ :=
    (hv e).const_mul _
  have hs : Integrable (fun u => ∑ e, (w e * (4 * δ)) * idealGramInv e u) μ :=
    integrable_finsetSum _ (fun e _ => hterm e)
  rw [← integral_roundedScore hJ K w, ← integral_sub hi hr]
  calc
    _ ≤ ∫ u, |idealScore w u - roundedScore hJ K w u| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun u => idealScore w u - roundedScore hJ K w u)
    _ ≤ ∫ u, (∑ e, (w e * (4 * δ)) * idealGramInv e u) + gap ∂μ :=
      integral_mono_ae (hi.sub hr).abs (hs.add (integrable_const gap)) hb
    _ = (∑ e, (w e * (4 * δ)) * ∫ u, idealGramInv e u ∂μ) + gap := by
      rw [integral_add hs (integrable_const gap), integral_finsetSum _ (fun e _ => hterm e)]
      simp only [integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ ≤ _ := by
      have hh := sum_le_sum (s := (univ : Finset (Edge n))) (fun e _ =>
        mul_le_mul_of_nonneg_left (hmean e) (mul_nonneg (hw e) (by positivity : 0 ≤ 4 * δ)))
      refine (add_le_add hh le_rfl).trans_eq ?_
      simp_rw [mul_assoc, ← sum_mul]
      unfold gap δ
      ring

end MO492230

namespace MO492230

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable def gaussianCoordinate : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (1/2)).prod (gaussianReal 0 (1/2))

private noncomputable def gaussianDensity (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(z.1^2 + z.2^2)) / Real.pi)

private theorem measurable_gaussianDensity : Measurable gaussianDensity := by
  unfold gaussianDensity
  fun_prop

theorem gaussianCoordinate_density : gaussianCoordinate = volume.withDensity gaussianDensity := by
  have hv : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  have hm : Measurable (gaussianPDF 0 (1/2)) :=
    (measurable_gaussianPDFReal _ _).ennreal_ofReal
  rw [gaussianCoordinate, gaussianReal_of_var_ne_zero _ hv, prod_withDensity hm hm]
  congr 1
  funext z
  have hpdf (x : ℝ) : gaussianPDF 0 (1/2) x =
      ENNReal.ofReal (Real.exp (-x^2) / Real.sqrt Real.pi) := by
    rw [gaussianPDF_def]
    apply congrArg ENNReal.ofReal
    unfold gaussianPDFReal
    have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hc, sub_zero, show 2 * Real.pi * (1/2) = Real.pi by ring,
      show 2 * (1/2 : ℝ) = 1 by norm_num, div_one]
    ring
  rw [hpdf, hpdf, ← ENNReal.ofReal_mul (by positivity)]
  unfold gaussianDensity
  congr 1
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_add]
  ring_nf

noncomputable def radiusLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun r => ENNReal.ofReal (2*r*Real.exp (-(r^2))))

noncomputable def angleLaw : Measure ℝ :=
  (volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity (fun _ =>
    ENNReal.ofReal (1 / (2 * Real.pi)))

instance : SigmaFinite radiusLaw := by unfold radiusLaw; infer_instance

instance : SigmaFinite angleLaw := by unfold angleLaw; infer_instance

private theorem measurable_polarCoord : Measurable (polarCoord : ℝ × ℝ → ℝ × ℝ) := by
  change Measurable (fun z : ℝ × ℝ =>
    (Real.sqrt (z.1^2 + z.2^2), Complex.arg (Complex.equivRealProd.symm z)))
  apply Measurable.prodMk (by fun_prop)
  exact Complex.measurable_arg.comp Complex.measurableEquivRealProd.symm.measurable

/-- A circular Gaussian splits into independent radius and angle in polar coordinates. -/
theorem gaussianCoordinate_map_polar :
    gaussianCoordinate.map polarCoord = radiusLaw.prod angleLaw := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hg : Measurable (fun z : ℝ × ℝ => f (polarCoord z)) := hf.comp measurable_polarCoord
  rw [lintegral_map hf measurable_polarCoord, gaussianCoordinate_density,
    lintegral_withDensity_eq_lintegral_mul _ measurable_gaussianDensity hg]
  rw [← lintegral_comp_polarCoord_symm]
  unfold radiusLaw angleLaw
  rw [prod_withDensity (by fun_prop) measurable_const, Measure.prod_restrict,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  have hr : 0 < p.1 := hp.1
  change ENNReal.ofReal p.1 *
    (gaussianDensity (polarCoord.symm p) * f (polarCoord (polarCoord.symm p))) = _
  rw [polarCoord.right_inv hp]
  have hsq : (polarCoord.symm p).1^2 + (polarCoord.symm p).2^2 = p.1^2 := by
    simp only [polarCoord_symm_apply]
    calc
      _ = p.1^2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [gaussianDensity, hsq]
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * p.1 * Real.exp (-(p.1^2)))]
  congr 2
  field_simp

theorem ae_exp_positive : ∀ᵐ x ∂expMeasure 1, x ∈ Ioi (0 : ℝ) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hc : (expMeasure 1).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
    norm_num
  have hz : expMeasure 1 (Iic 0) = 0 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp (by
      simpa only [Measure.real, ENNReal.toReal_zero] using hc)
  rw [ae_iff]
  change expMeasure 1 (Ioi (0 : ℝ))ᶜ = 0
  rwa [compl_Ioi]

theorem exp_one_density_positive :
    expMeasure 1 = (volume.restrict (Ioi 0)).withDensity (fun r => ENNReal.ofReal (Real.exp (-r))) := by
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem ae_exp_positive]
  rw [expMeasure, gammaMeasure, restrict_withDensity measurableSet_Ioi]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  rw [gammaPDF_of_nonneg (le_of_lt hr)]
  simp

/-- Squaring the Gaussian radius gives the unit exponential law. -/
theorem radiusLaw_map_square : radiusLaw.map (fun r : ℝ => r^2) = expMeasure 1 := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hsq : Measurable (fun r : ℝ => r^2) := by fun_prop
  have hg : Measurable (fun r : ℝ => f (r^2)) := hf.comp hsq
  rw [lintegral_map hf hsq, radiusLaw, exp_one_density_positive,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  have hi : (fun r : ℝ => r^2) '' Ioi 0 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < r^2
      exact pow_pos (show 0 < r from hr) _
    · intro hz
      exact ⟨Real.sqrt z, Real.sqrt_pos.mpr hz, Real.sq_sqrt (le_of_lt hz)⟩
  have hder (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun x : ℝ => x^2) (2*r) (Ioi 0) r := by
    have hd := (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi (0 : ℝ))
    norm_num at hd
    exact hd
  have hinj : InjOn (fun r : ℝ => r^2) (Ioi 0) := by
    intro x hx y hy he
    exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp he
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj
    (fun r => ENNReal.ofReal (Real.exp (-r)) * f r)
  rw [hi] at hchange
  simp only [Pi.mul_apply]
  rw [hchange]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hn : 0 < 2 * r := mul_pos two_pos hr
  dsimp only
  rw [abs_of_pos hn, ← mul_assoc, ← ENNReal.ofReal_mul hn.le]

noncomputable def unitAngle (θ : ℝ) : ℝ := (θ + Real.pi) / (2 * Real.pi)

private theorem measurable_unitAngle : Measurable unitAngle := by unfold unitAngle; fun_prop

theorem angleLaw_map_unitAngle :
    angleLaw.map unitAngle = volume.restrict (Ico 0 1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hc : 0 < 2 * Real.pi := by positivity
  have hf' : Measurable (fun θ => f (unitAngle θ)) := hf.comp measurable_unitAngle
  rw [lintegral_map hf measurable_unitAngle, angleLaw,
    lintegral_withDensity_eq_lintegral_mul _ measurable_const hf']
  have himage : unitAngle '' Ioo (-Real.pi) Real.pi = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      change 0 < (θ + Real.pi) / (2 * Real.pi) ∧ (θ + Real.pi) / (2 * Real.pi) < 1
      exact ⟨div_pos (by linarith [hθ.1]) hc, (div_lt_iff₀ hc).mpr (by linarith [hθ.2])⟩
    · intro hx
      refine ⟨2 * Real.pi * x - Real.pi, ⟨?_, ?_⟩, ?_⟩
      · have h := mul_pos hc hx.1
        change -Real.pi < 2 * Real.pi * x - Real.pi
        linarith
      · have h := mul_lt_mul_of_pos_left hx.2 hc
        change 2 * Real.pi * x - Real.pi < Real.pi
        linarith
      · unfold unitAngle
        rw [sub_add_cancel, mul_comm, mul_div_cancel_right₀ _ hc.ne']
  have hder (x : ℝ) : HasDerivWithinAt unitAngle (1 / (2 * Real.pi)) (Ioo (-Real.pi) Real.pi) x :=
    (((hasDerivAt_id x).add_const Real.pi).div_const (2 * Real.pi)).hasDerivWithinAt
  have hinj : Function.Injective unitAngle := by
    intro x y he
    unfold unitAngle at he
    have hh := congrArg (fun z : ℝ => z * (2 * Real.pi)) he
    simp only [div_mul_cancel₀ _ hc.ne'] at hh
    exact add_right_cancel hh
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo (fun x _ => hder x) hinj.injOn f
  rw [himage] at hchange
  rw [← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ico, hchange]
  simp only [Pi.mul_apply, abs_of_nonneg (one_div_nonneg.mpr hc.le)]

noncomputable def gaussianEnergyAngle (z : ℝ × ℝ) : ℝ × ℝ :=
  Prod.map (fun r : ℝ => r^2) unitAngle (polarCoord z)

/-- The squared radius and the angle in unit coordinates are independent. -/
theorem gaussianCoordinate_map_energyAngle :
    gaussianCoordinate.map gaussianEnergyAngle =
      (expMeasure 1).prod (volume.restrict (Ico 0 1)) := by
  have hs : Measurable (fun r : ℝ => r^2) := by fun_prop
  change gaussianCoordinate.map (Prod.map (fun r : ℝ => r^2) unitAngle ∘
    (polarCoord : ℝ × ℝ → ℝ × ℝ)) = _
  rw [← Measure.map_map (hs.prodMap measurable_unitAngle) measurable_polarCoord,
    gaussianCoordinate_map_polar, ← Measure.map_prod_map _ _ hs measurable_unitAngle,
    radiusLaw_map_square, angleLaw_map_unitAngle]

theorem gaussianCoordinate_ae_source :
    ∀ᵐ z ∂gaussianCoordinate, z ∈ polarCoord.source := by
  have h : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∈ polarCoord.source := by
    filter_upwards [polarCoord_source_ae_eq_univ] with z hz
    change polarCoord.source z
    rw [hz]
    exact mem_univ z
  rw [gaussianCoordinate_density]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- Shifting angles to the unit interval adds π to the phase. The resulting
minus sign is common to all coordinates and cancels in Gram entries. -/
theorem gaussianEnergyAngle_reconstruct {z : ℝ × ℝ} (hz : z ∈ polarCoord.source) :
    Complex.equivRealProd.symm z =
      -(Real.sqrt (gaussianEnergyAngle z).1 : ℂ) *
        Complex.exp ((2 * Real.pi * (gaussianEnergyAngle z).2 : ℝ) * Complex.I) := by
  let p := polarCoord z
  have hp := polarCoord.map_source hz
  have hr : 0 < p.1 := hp.1
  have ht : 2 * Real.pi * unitAngle p.2 = p.2 + Real.pi := by
    unfold unitAngle
    field_simp
  have he : Complex.exp (((p.2 + Real.pi : ℝ) : ℂ) * Complex.I) =
      -(Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  change Complex.equivRealProd.symm z =
    -(Real.sqrt (p.1^2) : ℂ) * Complex.exp ((2 * Real.pi * unitAngle p.2 : ℝ) * Complex.I)
  rw [Real.sqrt_sq hr.le, ht, he, neg_mul_neg]
  have h := polarCoord.left_inv hz
  rw [← h]
  change Complex.measurableEquivRealProd.symm (polarCoord.symm p) = _
  rw [Complex.measurableEquivRealProd_symm_polarCoord_symm_apply,
    Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

theorem measurable_gaussianEnergyAngle : Measurable gaussianEnergyAngle :=
  (Measurable.prodMap (by fun_prop : Measurable (fun r : ℝ => r^2)) measurable_unitAngle).comp
    measurable_polarCoord

/-- A row of independent Gaussian coordinates yields independent exponential
energies and independent uniform angles, with the two families independent. -/
theorem gaussianRow_map_energyAngle (d : ℕ) :
    (Measure.pi fun _ : Fin d => gaussianCoordinate).map
      (fun z : Fin d → ℝ × ℝ =>
        (fun i => (gaussianEnergyAngle (z i)).1, fun i => (gaussianEnergyAngle (z i)).2)) =
      (Measure.pi fun _ : Fin d => expMeasure 1).prod
        (Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Ico 0 1)) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have : IsProbabilityMeasure gaussianCoordinate := by unfold gaussianCoordinate; infer_instance
  let _ := Measure.isProbabilityMeasure_map (μ := gaussianCoordinate) measurable_gaussianEnergyAngle.aemeasurable
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  let f : (Fin d → ℝ × ℝ) → (Fin d → ℝ × ℝ) := fun z i => gaussianEnergyAngle (z i)
  have hf : Measurable f :=
    measurable_pi_lambda _ fun i => measurable_gaussianEnergyAngle.comp (measurable_pi_apply i)
  have hm : (Measure.pi fun _ : Fin d => gaussianCoordinate).map f =
      Measure.pi fun _ : Fin d => (expMeasure 1).prod (volume.restrict (Ico 0 1)) := by
    calc
      _ = Measure.pi (fun _ : Fin d => gaussianCoordinate.map gaussianEnergyAngle) :=
        Measure.pi_map_pi (μ := fun _ : Fin d => gaussianCoordinate)
          (f := fun _ => gaussianEnergyAngle) (fun _ => measurable_gaussianEnergyAngle.aemeasurable)
      _ = _ := by simp_rw [gaussianCoordinate_map_energyAngle]
  change (Measure.pi fun _ : Fin d => gaussianCoordinate).map ((e : _ → _) ∘ f) = _
  rw [← Measure.map_map e.measurable hf, hm]
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => expMeasure 1) (fun _ => volume.restrict (Ico 0 1))).map_eq

end MO492230

namespace MO492230

open MeasureTheory Set
open scoped ENNReal

private theorem inverse_square_integral {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => 1 / t^2) (Ioi r) ∧
      (∫ t in Ioi r, 1 / t^2) = 1 / r := by
  have he (t : ℝ) (ht : t ∈ Ioi r) : t ^ (-2 : ℝ) = 1 / t^2 := by
    rw [Real.rpow_neg (hr.trans ht).le, one_div]
    norm_num
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).congr_fun he measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt (by norm_num) hr]
    norm_num [Real.rpow_neg hr.le, one_div]

/-- A quadratic small-ball bound gives the inverse-moment bound by splitting
the layer-cake integral at the square root of the coefficient. -/
theorem inverse_moment_of_small_ball {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D) {f : X → ℝ} (hf : Measurable f)
    (hsmall : ∀ s : ℝ, 0 ≤ s → μ {x | f x ≤ s} ≤ ENNReal.ofReal (D * s^2)) :
    (∀ᵐ x ∂μ, 0 < f x) ∧ Integrable (fun x => (f x)⁻¹) μ ∧
      (∫ x, (f x)⁻¹ ∂μ) ≤ 2 * Real.sqrt D := by
  let r := Real.sqrt D
  have hr : 0 < r := Real.sqrt_pos.mpr hD
  have hr2 : r^2 = D := Real.sq_sqrt hD.le
  let g := fun x => (f x)⁻¹
  have hm : Measurable g := hf.inv
  have hpos : ∀ᵐ x ∂μ, 0 < f x := by
    rw [ae_iff]
    simpa only [not_lt, zero_pow (by decide : 2 ≠ 0), mul_zero, ENNReal.ofReal_zero,
      le_zero_iff] using hsmall 0 le_rfl
  have hnonneg : 0 ≤ᵐ[μ] g := hpos.mono (fun _ hx => (inv_pos.mpr hx).le)
  have htail (t : ℝ) (ht : 0 < t) :
      μ {x | t < g x} ≤ ENNReal.ofReal (D * (1 / t^2)) := by
    have hu : μ {x | t < g x} ≤ μ {x | f x ≤ t⁻¹} := by
      apply measure_mono_ae
      filter_upwards [hpos] with x hx htg
      exact ((lt_inv_comm₀ ht hx).mp htg).le
    apply hu.trans
    simpa only [inv_pow, one_div] using hsmall t⁻¹ (inv_nonneg.mpr ht.le)
  have hor : Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t r with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact hr.trans ht
  have hhead : (∫⁻ t in Ioc 0 r, μ {x | t < g x}) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ _ in Ioc 0 r, (1 : ℝ≥0∞) := lintegral_mono fun _ => by
        simpa only [measure_univ] using (measure_mono (subset_univ _) : μ _ ≤ μ univ)
      _ = _ := by rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hpow := inverse_square_integral hr
  have hrem : (∫⁻ t in Ioi r, μ {x | t < g x}) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ t in Ioi r, ENNReal.ofReal (D * (1 / t^2)) :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => htail t (hr.trans ht)))
      _ = ENNReal.ofReal (∫ t in Ioi r, D * (1 / t^2)) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal (hpow.1.const_mul D)
          (Filter.Eventually.of_forall (fun t => mul_nonneg hD.le (by positivity)))
      _ = _ := by
        rw [integral_const_mul, hpow.2, ← hr2]
        congr 1
        field_simp
  have hh : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal (2*r) := by
    rw [lintegral_eq_lintegral_meas_lt μ hnonneg hm.aemeasurable, hor,
      lintegral_union measurableSet_Ioi (disjoint_left.mpr fun _ ht hu => not_lt_of_ge ht.2 hu),
      two_mul, ENNReal.ofReal_add hr.le hr.le]
    exact add_le_add hhead hrem
  have hi : Integrable g μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnonneg).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hpos, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

open ProbabilityTheory

private theorem exp_one_Iic_le (x : ℝ) (hx : 0 ≤ x) :
    expMeasure 1 (Iic x) ≤ ENNReal.ofReal x := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [← Measure.real_def, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, if_pos hx,
    one_mul, ENNReal.toReal_ofReal hx]
  linarith [Real.add_one_le_exp (-x)]

private theorem ae_exp_one_pos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  rw [ae_iff]
  have hz : expMeasure 1 (Iic 0) = 0 :=
    le_antisymm (by simpa only [ENNReal.ofReal_zero] using exp_one_Iic_le 0 le_rfl) (by positivity)
  simp only [not_lt]
  change expMeasure 1 (Iic 0) = 0
  exact hz

/-- The first coordinate of normalized exponential masses has a quadratic
small-ball bound after taking its square root. Only the mean of the sum
of the other masses is needed. -/
theorem normalized_exp_small_ball {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {D : ℝ} (hD : 1 ≤ D) {T : X → ℝ} (hm : Measurable T)
    (hi : Integrable T μ) (hn : 0 ≤ᵐ[μ] T) (hmean : (∫ x, T x ∂μ) ≤ D - 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (expMeasure 1).prod μ {p | Real.sqrt (p.1 / (p.1 + T p.2)) ≤ s} ≤
      ENNReal.ofReal (D * s^2) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  by_cases hlarge : 1 ≤ D * s^2
  · exact (measure_mono (subset_univ _)).trans (by simpa using ENNReal.ofReal_le_ofReal hlarge)
  have hs2 : s^2 < 1 := by
    have hh := mul_le_mul_of_nonneg_right hD (sq_nonneg s)
    linarith
  let a := s^2 / (1 - s^2)
  have ha : 0 ≤ a := div_nonneg (sq_nonneg s) (sub_nonneg.mpr hs2.le)
  have hind :
      (expMeasure 1).prod μ {p | Real.sqrt (p.1 / (p.1 + T p.2)) ≤ s} ≤
        (expMeasure 1).prod μ {p | p.1 ≤ a * T p.2} := by
    apply measure_mono_ae
    have hp := (Measure.quasiMeasurePreserving_fst (ν := μ)).ae ae_exp_one_pos
    have ht := (Measure.quasiMeasurePreserving_snd (μ := expMeasure 1)).ae hn
    filter_upwards [hp, ht] with p hp ht h
    change 0 < p.1 at hp
    change 0 ≤ T p.2 at ht
    change Real.sqrt (p.1 / (p.1 + T p.2)) ≤ s at h
    have hsum := add_pos_of_pos_of_nonneg hp ht
    have h' := (div_le_iff₀ hsum).mp ((Real.sqrt_le_left hs).mp h)
    change p.1 ≤ a * T p.2
    unfold a
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sub_pos.mpr hs2)).mpr (by nlinarith only [h'])
  refine hind.trans ?_
  have hset : MeasurableSet {p : ℝ × X | p.1 ≤ a * T p.2} := by
    exact measurableSet_le measurable_fst (measurable_const.mul (hm.comp measurable_snd))
  rw [Measure.prod_apply_symm hset]
  change (∫⁻ x, expMeasure 1 (Iic (a * T x)) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (a * T x) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hn] with x hx
      exact exp_one_Iic_le (a * T x) (mul_nonneg ha hx)
    _ = ENNReal.ofReal (a * ∫ x, T x ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul a)
        (hn.mono fun _ hx => mul_nonneg ha hx), integral_const_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_of_nonneg_left hmean ha).trans
      unfold a
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sub_pos.mpr hs2)).mpr
      have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) (sq_nonneg s)
      nlinarith only [hh]

theorem normalized_exp_inverse_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {D : ℝ} (hD : 1 ≤ D) {T : X → ℝ} (hm : Measurable T)
    (hi : Integrable T μ) (hn : 0 ≤ᵐ[μ] T) (hmean : (∫ x, T x ∂μ) ≤ D - 1) :
    let ν := (expMeasure 1).prod μ
    let r := fun p : ℝ × X => Real.sqrt (p.1 / (p.1 + T p.2))
    (∀ᵐ p ∂ν, 0 < r p) ∧ Integrable (fun p => (r p)⁻¹) ν ∧
      (∫ p, (r p)⁻¹ ∂ν) ≤ 2 * Real.sqrt D := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact inverse_moment_of_small_ball _ (zero_lt_one.trans_le hD)
    ((measurable_fst.div (measurable_fst.add (hm.comp measurable_snd))).sqrt)
    (normalized_exp_small_ball μ hD hm hi hn hmean)

private theorem exp_one_moment :
    Integrable (fun x : ℝ => x) (expMeasure 1) ∧ (∫ x, x ∂expMeasure 1) = 1 := by
  have hint : (∫⁻ x, ENNReal.ofReal x ∂expMeasure 1) = 1 := by
    have hp : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal x) := measurable_id.ennreal_ofReal
    rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hp hm]
    calc
      _ = ∫⁻ x, gammaPDF 2 1 x := by
        apply lintegral_congr
        intro x
        change gammaPDF 1 1 x * ENNReal.ofReal x = gammaPDF 2 1 x
        by_cases hx : 0 ≤ x
        · have hg : Real.Gamma 2 = 1 := by
            rw [← one_add_one_eq_two, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
          rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx]
          simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
            mul_one, one_mul, hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        · rw [gammaPDF_of_neg (lt_of_not_ge hx), gammaPDF_of_neg (lt_of_not_ge hx), zero_mul]
      _ = 1 := lintegral_gammaPDF_eq_one (by norm_num) zero_lt_one
  have hn := ae_exp_one_pos.mono (fun _ hx => le_of_lt hx)
  have hi : Integrable (fun x : ℝ => x) (expMeasure 1) :=
    ⟨measurable_id.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (by simp [hint])⟩
  refine ⟨hi, ?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  rw [hint] at he
  have hp := integral_nonneg_of_ae hn
  simpa only [ENNReal.toReal_ofReal hp, ENNReal.toReal_one] using congrArg ENNReal.toReal he

/-- In dimension m+1 the squared first coordinate of normalized exponential
masses is E/(E+T), with T the sum of the other m independent masses. -/
theorem normalized_exp_product_inverse_moment (m : ℕ) :
    let μ := (expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)
    let r := fun p : ℝ × (Fin m → ℝ) => Real.sqrt (p.1 / (p.1 + ∑ j, p.2 j))
    (∀ᵐ p ∂μ, 0 < r p) ∧ Integrable (fun p => (r p)⁻¹) μ ∧
      (∫ p, (r p)⁻¹ ∂μ) ≤ 2 * Real.sqrt (m+1 : ℕ) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ => expMeasure 1
  let T (v : Fin m → ℝ) := ∑ j, v j
  have hm : Measurable T := Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  have hi (j : Fin m) : Integrable (fun v => v j) μ :=
    (measurePreserving_eval (fun _ : Fin m => expMeasure 1) j).integrable_comp_of_integrable
      exp_one_moment.1
  have hpos : ∀ᵐ v ∂μ, ∀ j, 0 ≤ v j := by
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => expMeasure 1) j).ae
      (ae_exp_one_pos.mono fun _ hx => hx.le)
  have hn : 0 ≤ᵐ[μ] T := hpos.mono fun _ h => Finset.sum_nonneg fun j _ => h j
  have hmean : (∫ v, T v ∂μ) = m := by
    unfold T
    rw [integral_finsetSum _ (fun j _ => hi j)]
    have he (j : Fin m) : (∫ v, v j ∂μ) = 1 := by
      have h := measurePreserving_eval (fun _ : Fin m => expMeasure 1) j
      change (∫ v, (id : ℝ → ℝ) (Function.eval j v) ∂μ) = 1
      rw [← integral_map h.measurable.aemeasurable measurable_id.aestronglyMeasurable, h.map_eq]
      exact exp_one_moment.2
    simp [he]
  apply normalized_exp_inverse_moment μ (D := (m+1 : ℕ)) (by exact_mod_cast Nat.succ_pos m) hm
    (integrable_finsetSum _ (fun j _ => hi j)) hn
  rw [hmean]
  push_cast
  linarith

end MO492230

namespace MO492230

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

abbrev ComplexRow (d : ℕ) := EuclideanSpace ℂ (Fin d)

noncomputable def packRow {d : ℕ} (x : Fin d → ℝ × ℝ) : ComplexRow d :=
  WithLp.toLp 2 (fun j => Complex.equivRealProd.symm (x j))

private theorem measurable_packRow {d : ℕ} : Measurable (@packRow d) := by
  refine (MeasurableEquiv.toLp 2 _).measurable.comp
    (measurable_pi_lambda _ fun j =>
      Complex.measurableEquivRealProd.symm.measurable.comp (measurable_pi_apply j))

private def flattenRow {d : ℕ} (x : Fin d → ℝ × ℝ) (i : Σ _ : Fin d, Fin 2) : ℝ :=
  ![(x i.1).1, (x i.1).2] i.2

private theorem measurable_flattenRow {d : ℕ} : Measurable (@flattenRow d) := by
  apply measurable_pi_lambda
  intro i
  obtain ⟨j, k⟩ := i
  fin_cases k
  · exact measurable_fst.comp (measurable_pi_apply j)
  · exact measurable_snd.comp (measurable_pi_apply j)

private theorem flattenRow_map {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin d => μ.prod μ).map flattenRow =
      Measure.pi fun _ : Σ _ : Fin d, Fin 2 => μ := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply measurable_flattenRow (MeasurableSet.univ_pi hs)]
  have he : flattenRow ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin d => s ⟨i, 0⟩ ×ˢ s ⟨i, 1⟩) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Sigma.forall, Set.mem_prod]
    constructor
    · exact fun h i => ⟨h i 0, h i 1⟩
    · intro h i j
      fin_cases j
      · exact (h i).1
      · exact (h i).2
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.prod_prod, Fin.prod_univ_two]

private noncomputable def rowBasis (d : ℕ) : OrthonormalBasis (Σ _ : Fin d, Fin 2) ℝ (ComplexRow d) :=
  Pi.orthonormalBasis (fun _ => Complex.orthonormalBasisOneI)

private theorem packRow_eq_basis_sum {d : ℕ} (x : Fin d → ℝ × ℝ) :
    packRow x = ∑ i, flattenRow x i • rowBasis d i := by
  rw [(rowBasis d).sum_repr_symm (WithLp.toLp 2 (flattenRow x))]
  apply (rowBasis d).repr.injective
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  rintro ⟨i, j⟩
  change Complex.orthonormalBasisOneI.repr (Complex.equivRealProd.symm (x i)) j = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases j <;> rfl

private theorem map_pack_std (d : ℕ) :
    (Measure.pi fun _ : Fin d => (gaussianReal 0 1).prod (gaussianReal 0 1)).map packRow =
      stdGaussian (ComplexRow d) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis (rowBasis d), ← flattenRow_map]
  have hs : Measurable (fun x : (Σ _ : Fin d, Fin 2) → ℝ => ∑ i, x i • rowBasis d i) := by
    fun_prop
  rw [Measure.map_map hs measurable_flattenRow]
  congr 1
  funext x
  exact packRow_eq_basis_sum x

private noncomputable def halfScale : ℝ := Real.sqrt (1/2)

private theorem halfScale_pos : 0 < halfScale := by unfold halfScale; positivity

private theorem gaussianReal_map_halfScale :
    (gaussianReal 0 1).map (fun x => halfScale * x) = gaussianReal 0 (1/2) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  change halfScale ^ 2 = ↑(1/2 : ℝ≥0)
  rw [halfScale, Real.sq_sqrt (by norm_num)]
  norm_num

noncomputable def gaussianRowLaw (d : ℕ) : Measure (ComplexRow d) :=
  (Measure.pi fun _ : Fin d => gaussianCoordinate).map packRow

theorem gaussianRowLaw_eq_scaledStd (d : ℕ) :
    gaussianRowLaw d = (stdGaussian (ComplexRow d)).map (fun x => halfScale • x) := by
  let s : ℝ → ℝ := fun x => halfScale * x
  let S : ℝ × ℝ → ℝ × ℝ := Prod.map s s
  have hs : Measurable s := by unfold s; fun_prop
  have hm : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map S = gaussianCoordinate := by
    change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map s s) = _
    rw [← Measure.map_prod_map _ _ hs hs]
    have h : (gaussianReal 0 1).map s = gaussianReal 0 (1/2) := gaussianReal_map_halfScale
    rw [h]
    rfl
  have hpi : (Measure.pi fun _ : Fin d => (gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun x i => S (x i)) = Measure.pi fun _ : Fin d => gaussianCoordinate := by
    rw [← hm]
    exact Measure.pi_map_pi (μ := fun _ : Fin d => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (f := fun _ => S) (fun _ => (hs.prodMap hs).aemeasurable)
  have hS : Measurable (fun (x : Fin d → ℝ × ℝ) i => S (x i)) :=
    measurable_pi_lambda _ fun j => (hs.prodMap hs).comp (measurable_pi_apply j)
  rw [gaussianRowLaw, ← hpi, ← map_pack_std, Measure.map_map measurable_packRow hS,
    Measure.map_map (by fun_prop) measurable_packRow]
  congr 1
  funext x
  apply PiLp.ext
  intro j
  change (Complex.equivRealProd.symm (halfScale * (x j).1, halfScale * (x j).2)) =
    halfScale • (Complex.equivRealProd.symm (x j))
  simp [Complex.equivRealProd_symm_apply, Complex.real_smul]
  ring

private noncomputable def realIsometry {d : ℕ} (U : ComplexRow d ≃ₗᵢ[ℂ] ComplexRow d) :
    ComplexRow d ≃ₗᵢ[ℝ] ComplexRow d where
  toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
  norm_map' := U.norm_map

/-- The row law is invariant under every complex-linear isometric change of basis. -/
theorem gaussianRowLaw_map_isometry {d : ℕ} (U : ComplexRow d ≃ₗᵢ[ℂ] ComplexRow d) :
    (gaussianRowLaw d).map U = gaussianRowLaw d := by
  let V := realIsometry U
  change (gaussianRowLaw d).map V = _
  rw [gaussianRowLaw_eq_scaledStd, Measure.map_map V.continuous.measurable (by fun_prop)]
  have he : V ∘ (fun x : ComplexRow d => halfScale • x) =
      (fun x : ComplexRow d => halfScale • x) ∘ V := by
    funext x
    exact V.map_smul halfScale x
  rw [he, ← Measure.map_map (by fun_prop) V.continuous.measurable, stdGaussian_map]

noncomputable def normalizeRow {d : ℕ} (x : ComplexRow d) : ComplexRow d :=
  ‖x‖⁻¹ • x

theorem measurable_normalizeRow {d : ℕ} : Measurable (@normalizeRow d) := by
  unfold normalizeRow
  fun_prop

theorem norm_normalizeRow {d : ℕ} {x : ComplexRow d} (hx : x ≠ 0) : ‖normalizeRow x‖ = 1 := by
  rw [normalizeRow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem normalizeRow_isometry {d : ℕ} (U : ComplexRow d ≃ₗᵢ[ℂ] ComplexRow d)
    (x : ComplexRow d) : normalizeRow (U x) = U (normalizeRow x) := by
  change normalizeRow (realIsometry U x) = realIsometry U (normalizeRow x)
  rw [normalizeRow, normalizeRow, (realIsometry U).norm_map, map_smul]

private theorem exists_basis_head {m : ℕ} (u : ComplexRow (m+1)) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (m+1)) ℂ (ComplexRow (m+1)), b 0 = u := by
  let s : Set (Fin (m+1)) := {0}
  have hw : Orthonormal ℂ (s.domRestrict (fun _ => u)) := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    simp [s, hij, inner_self_eq_norm_sq_to_K, hu]
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (mem_singleton _)⟩

/-- A fixed unit direction has the same normalized Gaussian projection
law as the first coordinate. -/
theorem gaussianRow_projection_law {m : ℕ} (u : ComplexRow (m+1)) (hu : ‖u‖ = 1) :
    (gaussianRowLaw (m+1)).map (fun x => ‖inner ℂ u (normalizeRow x)‖) =
      (gaussianRowLaw (m+1)).map (fun x => ‖normalizeRow x 0‖) := by
  obtain ⟨b, hb⟩ := exists_basis_head u hu
  have he : (fun x => ‖inner ℂ u (normalizeRow x)‖) =
      (fun x => ‖normalizeRow x 0‖) ∘ b.repr := by
    funext x
    change ‖inner ℂ u (normalizeRow x)‖ = ‖normalizeRow (b.repr x) 0‖
    rw [normalizeRow_isometry, b.repr_apply_apply, hb]
  have hm : Measurable (fun (x : ComplexRow (m+1)) => ‖normalizeRow x 0‖) :=
    ((PiLp.continuous_apply 2 _ 0).measurable.comp measurable_normalizeRow).norm
  rw [he, ← Measure.map_map hm b.repr.continuous.measurable, gaussianRowLaw_map_isometry]

private noncomputable def energies {d : ℕ} (x : ComplexRow d) (i : Fin d) : ℝ := ‖x i‖ ^ 2

private theorem measurable_energies {d : ℕ} : Measurable (@energies d) :=
  measurable_pi_lambda _ fun i => ((PiLp.continuous_apply 2 _ i).measurable.norm).pow_const _

private theorem energyAngle_fst_eq (z : ℝ × ℝ) :
    (gaussianEnergyAngle z).1 = ‖Complex.equivRealProd.symm z‖ ^ 2 := by
  change (Real.sqrt (z.1^2 + z.2^2))^2 = _
  rw [Real.sq_sqrt (by positivity), Complex.sq_norm]
  rcases z with ⟨x, y⟩
  simp [Complex.normSq_apply, pow_two]

theorem gaussianRowLaw_map_energies (d : ℕ) :
    (gaussianRowLaw d).map energies = Measure.pi fun _ : Fin d => expMeasure 1 := by
  let f := fun z : Fin d → ℝ × ℝ =>
    (fun i => (gaussianEnergyAngle (z i)).1, fun i => (gaussianEnergyAngle (z i)).2)
  have hf : Measurable f := by
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ fun i =>
        measurable_gaussianEnergyAngle.fst.comp (measurable_pi_apply i)
    · exact measurable_pi_lambda _ fun i =>
        measurable_gaussianEnergyAngle.snd.comp (measurable_pi_apply i)
  have he : (@energies d) ∘ packRow = Prod.fst ∘ f := by
    funext z i
    exact (energyAngle_fst_eq (z i)).symm
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ico 0 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  rw [gaussianRowLaw, Measure.map_map measurable_energies measurable_packRow, he,
    ← Measure.map_map measurable_fst hf]
  change ((Measure.pi fun _ : Fin d => gaussianCoordinate).map f).map Prod.fst = _
  rw [show (Measure.pi fun _ : Fin d => gaussianCoordinate).map f = _ from gaussianRow_map_energyAngle d,
    Measure.map_fst_prod, measure_univ, one_smul]

private theorem normalized_head_eq_energy_ratio {m : ℕ} (x : ComplexRow (m+1)) :
    ‖normalizeRow x 0‖ = Real.sqrt (energies x 0 / ∑ j, energies x j) := by
  rw [show (∑ j, energies x j) = ‖x‖^2 from (EuclideanSpace.norm_sq_eq x).symm,
    energies, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  change ‖(‖x‖⁻¹ : ℝ) • x 0‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    div_eq_mul_inv, mul_comm]

noncomputable def exponentialHeadRatio {m : ℕ} (p : ℝ × (Fin m → ℝ)) : ℝ :=
  Real.sqrt (p.1 / (p.1 + ∑ j, p.2 j))

theorem gaussianRow_head_law (m : ℕ) :
    (gaussianRowLaw (m+1)).map (fun x => ‖normalizeRow x 0‖) =
      ((expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)).map
        exponentialHeadRatio := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (0 : Fin (m+1))
  have hr : Measurable (@exponentialHeadRatio m) := by
    unfold exponentialHeadRatio
    exact (measurable_fst.div (measurable_fst.add
      (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd))).sqrt
  have heq : (fun x : ComplexRow (m+1) => ‖normalizeRow x 0‖) =
      exponentialHeadRatio ∘ (e : _ → _) ∘ energies := by
    funext x
    rw [normalized_head_eq_energy_ratio]
    change Real.sqrt (energies x 0 / ∑ j, energies x j) =
      Real.sqrt (energies x 0 / (energies x 0 + ∑ j : Fin m, energies x j.succ))
    rw [Fin.sum_univ_succ]
  rw [heq, ← Measure.map_map hr (e.measurable.comp measurable_energies),
    ← Measure.map_map e.measurable measurable_energies, gaussianRowLaw_map_energies]
  have he := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m+1) => expMeasure 1) 0).map_eq
  change ((Measure.pi (fun _ : Fin (m+1) => expMeasure 1)).map e).map exponentialHeadRatio = _
  rw [he]

instance (d : ℕ) : IsProbabilityMeasure (gaussianRowLaw d) := by
  have : IsProbabilityMeasure gaussianCoordinate := by unfold gaussianCoordinate; infer_instance
  exact Measure.isProbabilityMeasure_map measurable_packRow.aemeasurable

private theorem ae_gaussianRow_ne_zero (m : ℕ) :
    ∀ᵐ x ∂gaussianRowLaw (m+1), x ≠ 0 := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have he : ∀ᵐ e ∂(gaussianRowLaw (m+1)).map energies, 0 < e 0 := by
    rw [gaussianRowLaw_map_energies]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (m+1) => expMeasure 1) 0).ae
      ae_exp_positive
  rw [ae_map_iff measurable_energies.aemeasurable (measurableSet_lt measurable_const
    (measurable_pi_apply 0))] at he
  filter_upwards [he] with x hx hzero
  subst x
  simp [energies] at hx

noncomputable def gaussianGramMagnitude {d : ℕ} (p : ComplexRow d × ComplexRow d) : ℝ :=
  ‖inner ℂ (normalizeRow p.1) (normalizeRow p.2)‖

theorem measurable_gaussianGramMagnitude {d : ℕ} : Measurable (@gaussianGramMagnitude d) := by
  unfold gaussianGramMagnitude
  exact ((measurable_normalizeRow.comp measurable_fst).inner
    (measurable_normalizeRow.comp measurable_snd)).norm

/-- After conditioning on the first row, rotation gives the first-coordinate
law for the Gram magnitude. -/
theorem gaussianGramMagnitude_law (m : ℕ) :
    ((gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))).map gaussianGramMagnitude =
      ((expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)).map
        exponentialHeadRatio := by
  let μ := gaussianRowLaw (m+1)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_gaussianGramMagnitude, ← gaussianRow_head_law m]
  have hprod := lintegral_prod (μ := μ) (ν := μ) (fun p => f (gaussianGramMagnitude p))
    (hf.comp measurable_gaussianGramMagnitude).aemeasurable
  rw [hprod]
  calc
    _ = ∫⁻ _x, (∫⁻ t, f t ∂μ.map (fun x => ‖normalizeRow x 0‖)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_gaussianRow_ne_zero m] with x hx
      have hm : Measurable (fun (y : ComplexRow (m+1)) => ‖inner ℂ (normalizeRow x) (normalizeRow y)‖) :=
        (measurable_normalizeRow.const_inner (𝕜 := ℂ) (c := normalizeRow x)).norm
      change (∫⁻ y, f ‖inner ℂ (normalizeRow x) (normalizeRow y)‖ ∂μ) = _
      rw [← lintegral_map hf hm, gaussianRow_projection_law _ (norm_normalizeRow hx)]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem gaussianGram_inverse_moment (m : ℕ) :
    let μ := (gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))
    (∀ᵐ p ∂μ, 0 < gaussianGramMagnitude p) ∧
      Integrable (fun p => (gaussianGramMagnitude p)⁻¹) μ ∧
      (∫ p, (gaussianGramMagnitude p)⁻¹ ∂μ) ≤ 2 * Real.sqrt (m+1 : ℕ) := by
  let μ := (gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))
  let ν := (expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1)
  have he : μ.map gaussianGramMagnitude = ν.map exponentialHeadRatio :=
    gaussianGramMagnitude_law m
  have hr : Measurable (@exponentialHeadRatio m) := by
    unfold exponentialHeadRatio
    exact (measurable_fst.div (measurable_fst.add
      (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd))).sqrt
  have hi : Measurable (fun x : ℝ => x⁻¹) := measurable_id.inv
  obtain ⟨hp, hint, hmean⟩ := normalized_exp_product_inverse_moment m
  change (∀ᵐ p ∂ν, 0 < exponentialHeadRatio p) at hp
  change Integrable (fun p => (exponentialHeadRatio p)⁻¹) ν at hint
  change (∫ p, (exponentialHeadRatio p)⁻¹ ∂ν) ≤ _ at hmean
  have hpos : ∀ᵐ x ∂ν.map exponentialHeadRatio, 0 < x :=
    (ae_map_iff hr.aemeasurable (measurableSet_lt measurable_const measurable_id)).mpr hp
  have hν : Integrable (fun x : ℝ => x⁻¹) (ν.map exponentialHeadRatio) :=
    (integrable_map_measure hi.aestronglyMeasurable hr.aemeasurable).mpr hint
  refine ⟨?_, ?_, ?_⟩
  · exact (ae_map_iff measurable_gaussianGramMagnitude.aemeasurable
      (measurableSet_lt measurable_const measurable_id)).mp (he ▸ hpos)
  · exact (integrable_map_measure hi.aestronglyMeasurable
      measurable_gaussianGramMagnitude.aemeasurable).mp (he ▸ hν)
  · change (∫ p, (gaussianGramMagnitude p)⁻¹ ∂μ) ≤ _
    rw [← integral_map measurable_gaussianGramMagnitude.aemeasurable hi.aestronglyMeasurable,
      he, integral_map hr.aemeasurable hi.aestronglyMeasurable]
    exact hmean

end MO492230

namespace MO492230

open MeasureTheory Set Finset
open scoped ENNReal

private def prefixMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if j ≤ i then 1 else 0

private theorem det_prefixMatrix (d : ℕ) : (prefixMatrix d).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [prefixMatrix]
  · intro i j hij
    change i < j at hij
    simp [prefixMatrix, not_le.mpr hij]

private noncomputable def prefixEquiv (d : ℕ) : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  (prefixMatrix d).toLinearEquiv' (Matrix.invertibleOfIsUnitDet (prefixMatrix d) (by rw [det_prefixMatrix]; exact isUnit_one))

theorem prefixEquiv_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    prefixEquiv d x i = ∑ j ∈ univ.filter (fun j => j ≤ i), x j := by
  change ((prefixMatrix d).mulVec x) i = _
  rw [Matrix.mulVec, dotProduct, sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ≤ i <;> simp [prefixMatrix, hj]

private theorem prefixEquiv_zero {m : ℕ} (x : Fin (m+1) → ℝ) :
    prefixEquiv (m+1) x 0 = x 0 := by
  rw [prefixEquiv_apply]
  have h : univ.filter (fun j : Fin (m+1) => j ≤ 0) = {0} := by
    ext j
    simp
  rw [h, sum_singleton]

private theorem prefixEquiv_last {m : ℕ} (x : Fin (m+1) → ℝ) :
    prefixEquiv (m+1) x (Fin.last m) = ∑ j, x j := by
  simp [prefixEquiv_apply, Fin.le_last]

private theorem prefixEquiv_step {m : ℕ} (x : Fin (m+1) → ℝ) (i : Fin m) :
    prefixEquiv (m+1) x i.succ = prefixEquiv (m+1) x i.castSucc + x i.succ := by
  rw [prefixEquiv_apply, prefixEquiv_apply]
  have he : univ.filter (fun j : Fin (m+1) => j ≤ i.succ) =
      insert i.succ (univ.filter (fun j => j ≤ i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      by_cases he : j = i.succ
      · exact Or.inl he
      · right
        have hlt : j < i.succ := lt_of_le_of_ne hj he
        change j.val ≤ i.val
        change j.val < i.val + 1 at hlt
        omega
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.trans (by change i.val ≤ i.val + 1; omega)
  rw [he, sum_insert]
  · exact add_comm _ _
  · simp

private def positiveEnergies (m : ℕ) : Set (Fin (m+1) → ℝ) :=
  {x | ∀ i, 0 < x i}

private def cumulativeCone (m : ℕ) : Set (Fin (m+1) → ℝ) :=
  {y | 0 < y 0 ∧ StrictMono y}

theorem prefixEquiv_image_positive (m : ℕ) :
    prefixEquiv (m+1) '' positiveEnergies m = cumulativeCone m := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by rw [prefixEquiv_zero]; exact hx 0, ?_⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    rw [prefixEquiv_step]
    exact lt_add_of_pos_right _ (hx i.succ)
  · intro hy
    let x := (prefixEquiv (m+1)).symm y
    have he : prefixEquiv (m+1) x = y := (prefixEquiv (m+1)).apply_symm_apply _
    refine ⟨x, ?_, he⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := (congrFun he 0)
      rw [prefixEquiv_zero] at h
      rw [h]
      exact hy.1
    · have h := prefixEquiv_step x j
      rw [he] at h
      have hh := hy.2 (show j.castSucc < j.succ by change j.val < j.val+1; omega)
      linarith

private theorem measurableSet_positiveEnergies (m : ℕ) : MeasurableSet (positiveEnergies m) := by
  have he : positiveEnergies m = ⋂ i : Fin (m+1),
      (fun x : Fin (m+1) → ℝ => x i) ⁻¹' Ioi 0 := by
    ext x
    simp [positiveEnergies]
  rw [he]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioi

theorem lintegral_cumulativeCone (m : ℕ) (f : (Fin (m+1) → ℝ) → ℝ≥0∞) :
    (∫⁻ y in cumulativeCone m, f y) =
      ∫⁻ x in positiveEnergies m, f (prefixEquiv (m+1) x) := by
  let L : (Fin (m+1) → ℝ) →L[ℝ] (Fin (m+1) → ℝ) :=
    (prefixEquiv (m+1)).toLinearMap.toContinuousLinearMap
  have hder (x : Fin (m+1) → ℝ) (hx : x ∈ positiveEnergies m) :
      HasFDerivWithinAt (prefixEquiv (m+1)) L (positiveEnergies m) x :=
    L.hasFDerivAt.hasFDerivWithinAt
  have hd : L.det = 1 := by
    change LinearMap.det (prefixMatrix (m+1)).toLin' = 1
    rw [LinearMap.det_toLin', det_prefixMatrix]
  rw [← prefixEquiv_image_positive,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_positiveEnergies m) hder
      (prefixEquiv (m+1)).injective.injOn]
  simp [hd]

/-- The order chamber, before adjoining the fixed boundary cuts. -/
def cutChamber (m : ℕ) (r : ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ i, u i ∈ Ioo 0 r) ∧ StrictMono u}

theorem measurableSet_cutChamber (m : ℕ) (r : ℝ) : MeasurableSet (cutChamber m r) := by
  have he : cutChamber m r =
      (⋂ i : Fin m, (fun u : Fin m → ℝ => u i) ⁻¹' Ioo 0 r) ∩
        (⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i < j, {u | u i < u j}) := by
    ext u
    simp [cutChamber, StrictMono]
  rw [he]
  refine (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioo).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem snoc_mem_cumulativeCone {m : ℕ} (u : Fin m → ℝ) (r : ℝ) :
    Fin.snoc u r ∈ cumulativeCone m ↔ 0 < r ∧ u ∈ cutChamber m r := by
  constructor
  · intro h
    obtain ⟨h0, hmono⟩ := h
    have hpos (i : Fin (m+1)) : 0 < (Fin.snoc u r : Fin (m+1) → ℝ) i :=
      h0.trans_le (hmono.monotone (Fin.zero_le _))
    refine ⟨by simpa using hpos (Fin.last m), ⟨fun i => ?_, ?_⟩⟩
    · exact ⟨by simpa using hpos i.castSucc,
        by simpa using hmono (Fin.castSucc_lt_last i)⟩
    · intro i j hij
      simpa using hmono (show i.castSucc < j.castSucc from hij)
  · rintro ⟨hr, hpos, hm⟩
    have hpositive (i : Fin (m+1)) : 0 < (Fin.snoc u r : Fin (m+1) → ℝ) i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hr
      · simpa using (hpos j).1
    refine ⟨hpositive 0, ?_⟩
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · refine Fin.lastCases ?_ (fun l _ => ?_) i
      · exact fun h => (lt_irrefl _ h).elim
      · simpa using (hpos l).2
    · refine Fin.lastCases ?_ (fun l h => ?_) i
      · intro h
        exact (not_lt_of_ge (Fin.le_last _) h).elim
      · simpa using hm (show l < k from h)

private theorem smul_image_cutChamber {m : ℕ} {r : ℝ} (hr : 0 < r) :
    (fun u : Fin m → ℝ => r • u) '' cutChamber m 1 = cutChamber m r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hpos, hmono⟩ := hu
    refine ⟨fun i => ⟨mul_pos hr (hpos i).1, ?_⟩, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using
        mul_lt_mul_of_pos_left (hpos i).2 hr
    · intro i j hij
      exact mul_lt_mul_of_pos_left (hmono hij) hr
  · rintro ⟨hpos, hmono⟩
    refine ⟨r⁻¹ • y, ⟨fun i => ⟨mul_pos (inv_pos.mpr hr) (hpos i).1, ?_⟩, ?_⟩, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hr.ne'] using
        mul_lt_mul_of_pos_left (hpos i).2 (inv_pos.mpr hr)
    · intro i j hij
      exact mul_lt_mul_of_pos_left (hmono hij) (inv_pos.mpr hr)
    · change r • (r⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- At fixed total energy r, the m internal cumulative energies scale by r,
with Jacobian factor r^m. -/
theorem lintegral_cutChamber_scale {m : ℕ} {r : ℝ} (hr : 0 < r)
    (f : (Fin m → ℝ) → ℝ≥0∞) :
    (∫⁻ y in cutChamber m r, f y) =
      ∫⁻ u in cutChamber m 1, ENNReal.ofReal (r^m) * f (r • u) := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := r • ContinuousLinearMap.id ℝ _
  have hder (x : Fin m → ℝ) (hx : x ∈ cutChamber m 1) :
      HasFDerivWithinAt (fun u : Fin m → ℝ => r • u) L (cutChamber m 1) x :=
    L.hasFDerivAt.hasFDerivWithinAt
  have hinj : Function.Injective (fun u : Fin m → ℝ => r • u) :=
    smul_right_injective (Fin m → ℝ) hr.ne'
  have hd : L.det = r^m := by
    change LinearMap.det (r • (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] _)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    simp
  rw [← smul_image_cutChamber hr,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_cutChamber m 1)
      hder hinj.injOn]
  simp [hd, abs_of_nonneg (pow_nonneg hr.le _)]

private theorem measurableSet_cumulativeCone (m : ℕ) : MeasurableSet (cumulativeCone m) := by
  have he : cumulativeCone m = ((fun y : Fin (m+1) → ℝ => y 0) ⁻¹' Ioi 0) ∩
      (⋂ i : Fin (m+1), ⋂ j : Fin (m+1), ⋂ _ : i < j, {y | y i < y j}) := by
    ext z
    simp [cumulativeCone, StrictMono]
  rw [he]
  refine (measurable_pi_apply 0 measurableSet_Ioi).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private theorem lintegral_cumulativeCone_slices (m : ℕ)
    (f : (Fin (m+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in cumulativeCone m, f y) =
      ∫⁻ r in Ioi 0, ∫⁻ u in cutChamber m r, f (Fin.snoc u r) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).symm _
  have hes (p : ℝ × (Fin m → ℝ)) : e p = Fin.snoc p.2 p.1 := by
    simp [e, Fin.insertNthEquiv]
  let g := (cumulativeCone m).indicator f
  have hg : Measurable g := hf.indicator (measurableSet_cumulativeCone m)
  rw [← lintegral_indicator (measurableSet_cumulativeCone m), ← he.lintegral_comp hg]
  rw [lintegral_prod (fun p => g (e p)) (hg.comp he.measurable).aemeasurable]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr), ← lintegral_indicator (measurableSet_cutChamber m r)]
    apply lintegral_congr
    intro u
    rw [hes]
    change (cumulativeCone m).indicator f (Fin.snoc u r) = _
    by_cases hu : u ∈ cutChamber m r
    · rw [indicator_of_mem ((snoc_mem_cumulativeCone u r).mpr ⟨hr, hu⟩),
        indicator_of_mem hu]
    · rw [indicator_of_notMem (fun h => hu ((snoc_mem_cumulativeCone u r).mp h).2),
        indicator_of_notMem hu]
  · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
    calc
      _ = ∫⁻ _ : Fin m → ℝ, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro u
        rw [hes]
        exact indicator_of_notMem (fun h => hr ((snoc_mem_cumulativeCone u r).mp h).1) _
      _ = _ := lintegral_zero

private noncomputable def relativeCuts {m : ℕ} (y : Fin (m+1) → ℝ) : Fin m → ℝ :=
  fun i => y i.castSucc / y (Fin.last m)

/-- The normalized cumulative cuts have constant density on the order chamber
for any density in the original positive orthant depending only on the total. -/
theorem lintegral_relativeCuts (m : ℕ) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in positiveEnergies m, w (∑ j, x j) * f (relativeCuts (prefixEquiv (m+1) x))) =
      (∫⁻ r in Ioi 0, ENNReal.ofReal (r^m) * w r) *
        (∫⁻ u in cutChamber m 1, f u) := by
  let g := fun y : Fin (m+1) → ℝ => w (y (Fin.last m)) * f (relativeCuts y)
  have hg : Measurable g := by
    apply (hw.comp (measurable_pi_apply _)).mul
    exact hf.comp (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply i.castSucc).div (measurable_pi_apply (Fin.last m)))
  calc
    _ = ∫⁻ y in cumulativeCone m, g y := by
      rw [lintegral_cumulativeCone]
      apply setLIntegral_congr_fun (measurableSet_positiveEnergies m)
      intro x _
      dsimp only [g]
      rw [prefixEquiv_last]
    _ = ∫⁻ r in Ioi 0, ∫⁻ u in cutChamber m r, g (Fin.snoc u r) :=
      lintegral_cumulativeCone_slices m g hg
    _ = ∫⁻ r in Ioi 0, (ENNReal.ofReal (r^m) * w r) *
          (∫⁻ u in cutChamber m 1, f u) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr' : 0 < r := hr
      dsimp only
      rw [lintegral_cutChamber_scale hr']
      rw [← lintegral_const_mul _ hf]
      apply lintegral_congr
      intro u
      dsimp only [g]
      rw [Fin.snoc_last, mul_assoc]
      have he : relativeCuts (Fin.snoc (r • u) r) = u := by
        funext i
        simp [relativeCuts, mul_div_cancel_left₀ _ hr'.ne']
      rw [he]
    _ = _ := lintegral_mul_const _
      (show Measurable (fun r : ℝ => ENNReal.ofReal (r^m) * w r) from
        ((measurable_id.pow_const _).ennreal_ofReal).mul hw)

/-- Product integrals for a finite collection of nonnegative measurable functions. -/
private theorem lintegral_piFactors {m : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (f : Fin m → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : Fin m => μ)) =
      ∏ i, ∫⁻ t, f i t ∂μ := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm
    have he : MeasurePreserving e (μ.prod (Measure.pi fun _ : Fin m => μ))
        (Measure.pi fun _ : Fin (m+1) => μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0).symm _
    rw [← he.lintegral_comp_emb e.measurableEmbedding (fun x => ∏ i, f i (x i))]
    have hs (p : ℝ × (Fin m → ℝ)) :
        (∏ i, f i (e p i)) = f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) := by
      rw [Fin.prod_univ_succ]
      simp [e, Fin.insertNthEquiv]
    simp_rw [hs]
    have hprod : Measurable (fun x : Fin m → ℝ => ∏ i : Fin m, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    have hF : Measurable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ i, f i.succ (p.2 i)) :=
      ((hf 0).comp measurable_fst).mul (hprod.comp measurable_snd)
    rw [lintegral_prod _ hF.aemeasurable]
    simp_rw [lintegral_const_mul _ hprod, ih (fun i => f i.succ) (fun i => hf i.succ)]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-- The product density of a finite sample from a common scalar measure. -/
theorem pi_withDensity_fin (m : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) [SigmaFinite (μ.withDensity w)] :
    (Measure.pi fun _ : Fin m => μ.withDensity w) =
      (Measure.pi fun _ : Fin m => μ).withDensity (fun x => ∏ i, w (x i)) := by
  apply Measure.pi_eq
  intro s hs
  have he (x : Fin m → ℝ) : (Set.univ.pi s).indicator (fun y => ∏ i, w (y i)) x =
      ∏ i, (s i).indicator w (x i) := by
    by_cases h : x ∈ Set.univ.pi s
    · rw [indicator_of_mem h]
      apply Finset.prod_congr rfl
      intro i _
      rw [indicator_of_mem (Set.mem_univ_pi.mp h i)]
    · rw [indicator_of_notMem h]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        simpa only [Set.mem_univ_pi, not_forall] using h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [he, lintegral_piFactors μ _ (fun i => hw.indicator (hs i)),
    lintegral_indicator (hs _), ← withDensity_apply _ (hs _)]

open ProbabilityTheory

noncomputable def normalizedExpCuts {m : ℕ} (x : Fin (m+1) → ℝ) : Fin m → ℝ :=
  relativeCuts (prefixEquiv (m+1) x)

theorem measurable_normalizedExpCuts {m : ℕ} : Measurable (@normalizedExpCuts m) := by
  let L : (Fin (m+1) → ℝ) →L[ℝ] (Fin (m+1) → ℝ) :=
    (prefixEquiv (m+1)).toLinearMap.toContinuousLinearMap
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply i.castSucc).comp L.continuous.measurable).div
    ((measurable_pi_apply (Fin.last m)).comp L.continuous.measurable)

private theorem exp_product_density (m : ℕ) :
    (Measure.pi fun _ : Fin (m+1) => expMeasure 1) =
      (volume.restrict (positiveEnergies m)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-(∑ j, x j)))) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let w := fun r : ℝ => ENNReal.ofReal (Real.exp (-r))
  have hw : Measurable w := by unfold w; fun_prop
  have : SigmaFinite (ν.withDensity w) := SigmaFinite.withDensity_of_ne_top'
    (fun _ => ENNReal.ofReal_ne_top)
  have he : expMeasure 1 = ν.withDensity w := exp_one_density_positive
  simp_rw [he]
  rw [pi_withDensity_fin _ ν w hw]
  have hν : (Measure.pi fun _ : Fin (m+1) => ν) = volume.restrict (positiveEnergies m) := by
    change (Measure.pi fun _ : Fin (m+1) => volume.restrict (Ioi 0)) = _
    rw [← Measure.restrict_pi_pi (fun _ : Fin (m+1) => (volume : Measure ℝ))]
    congr 1
    ext x
    simp [positiveEnergies]
  rw [hν]
  congr 1
  funext x
  change (∏ j, ENNReal.ofReal (Real.exp (-x j))) = _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

private theorem radial_factor (m : ℕ) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^m) * ENNReal.ofReal (Real.exp (-r))) =
      (m.factorial : ℝ≥0∞) := by
  have hi : IntegrableOn (fun r : ℝ => r^m * Real.exp (-r)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        zero_lt_one)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun r => r^m * Real.exp (-r)) :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun r hr =>
      mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^m * Real.exp (-r)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact (ENNReal.ofReal_mul (pow_nonneg (le_of_lt hr) _) ).symm
    _ = ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r^m * Real.exp (-r)) :=
      (ofReal_integral_eq_lintegral_ofReal hi hnonneg).symm
    _ = _ := by
      have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (m : ℝ)+1) (r := 1) (by positivity) zero_lt_one
      simp only [add_sub_cancel_right, Real.rpow_natCast, one_mul, div_one, Real.one_rpow, one_mul,
        Real.Gamma_nat_eq_factorial] at hh
      rw [hh, ENNReal.ofReal_natCast]

/-- Normalized cumulative exponential cuts have factorial times Lebesgue
measure on the strict ordering chamber. -/
theorem normalizedExpCuts_law (m : ℕ) :
    (Measure.pi fun _ : Fin (m+1) => expMeasure 1).map normalizedExpCuts =
      (m.factorial : ℝ≥0∞) • volume.restrict (cutChamber m 1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hg : Measurable (fun x : Fin (m+1) → ℝ => f (normalizedExpCuts x)) :=
    hf.comp measurable_normalizedExpCuts
  have hd : Measurable (fun x : Fin (m+1) → ℝ =>
      ENNReal.ofReal (Real.exp (-(∑ j, x j)))) := by fun_prop
  rw [lintegral_map hf measurable_normalizedExpCuts, exp_product_density,
    lintegral_withDensity_eq_lintegral_mul _ hd hg, lintegral_smul_measure]
  change (∫⁻ x in positiveEnergies m, ENNReal.ofReal (Real.exp (-(∑ j, x j))) *
      f (relativeCuts (prefixEquiv (m+1) x))) = _
  rw [lintegral_relativeCuts m (fun r => ENNReal.ofReal (Real.exp (-r))) (by fun_prop) f hf,
    radial_factor]
  rfl

end MO492230

namespace MO492230

open MeasureTheory Set
open scoped ENNReal

noncomputable def sortedCuts {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ := x ∘ Tuple.sort x

theorem ofFn_sortedCuts {m : ℕ} (x : Fin m → ℝ) :
    List.ofFn (sortedCuts x) = (List.ofFn x).mergeSort := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
  · exact (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
  · exact sorted_real_mergeSort _
  · exact ((Tuple.sort x).ofFn_comp_perm x).trans (List.mergeSort_perm _ _).symm

private theorem measurable_permCoordinates {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Measurable (fun x : Fin m → ℝ => x ∘ σ) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)

theorem measurable_sortedCuts {m : ℕ} : Measurable (@sortedCuts m) := by
  intro s hs
  have he : sortedCuts ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin m),
        {x : Fin m → ℝ | Monotone (x ∘ σ)} ∩ (fun x : Fin m → ℝ => x ∘ σ) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨Tuple.sort x, Tuple.monotone_sort x, h⟩
    · rintro ⟨σ, hm, hs⟩
      change x ∘ Tuple.sort x ∈ s
      exact Tuple.unique_monotone hm (Tuple.monotone_sort x) ▸ hs
  rw [he]
  apply MeasurableSet.iUnion
  intro σ
  refine MeasurableSet.inter ?_ (measurable_permCoordinates σ hs)
  have he' : {x : Fin m → ℝ | Monotone (x ∘ σ)} =
      ⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i ≤ j, {x : Fin m → ℝ | x (σ i) ≤ x (σ j)} := by
    ext x
    simp [Monotone, Function.comp_apply]
  rw [he']
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le
      (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))

private theorem ae_unitLaw_open : ∀ᵐ x ∂unitLaw, x ∈ Ioo (0 : ℝ) 1 := by
  rw [unitLaw, ← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ico]
  exact ae_restrict_mem measurableSet_Ioo

private theorem ae_unitCoordinates_open (m : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unitLaw), ∀ i, x i ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => unitLaw) i).ae ae_unitLaw_open

private instance : NullSingletonClass unitLaw := by
  unfold unitLaw
  infer_instance

private theorem ae_coordinates_ne {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unitLaw), x i ≠ x j := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) j
    have he : MeasurePreserving e (Measure.pi fun _ : Fin (m+1) => unitLaw)
        (unitLaw.prod (Measure.pi fun _ : Fin m => unitLaw)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => unitLaw) j
    have ha : ∀ᵐ p ∂(unitLaw.prod (Measure.pi fun _ : Fin m => unitLaw)), p.2 k ≠ p.1 := by
      rw [ae_iff]
      simp only [not_not]
      have hs : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.2 k = p.1} :=
        measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd) measurable_fst
      rw [Measure.prod_apply hs]
      have hz (x : ℝ) : (Measure.pi fun _ : Fin m => unitLaw) {y | y k = x} = 0 :=
        Measure.pi_hyperplane (fun _ : Fin m => unitLaw) k x
      change (∫⁻ x, (Measure.pi fun _ : Fin m => unitLaw) {y | y k = x} ∂unitLaw) = 0
      simp only [hz, lintegral_zero]
    exact he.quasiMeasurePreserving.ae ha

private theorem ae_injective_unitCoordinates (m : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unitLaw), Function.Injective x := by
  have hn : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unitLaw), ∀ i j, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
    · exact (ae_coordinates_ne h).mono fun _ hn _ => hn
  exact hn.mono fun _ hx i j h => by
    by_contra hn
    exact hx i j hn h

private theorem measurablePreserving_perm_unitCoordinates {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun x : Fin m → ℝ => x ∘ σ)
      (Measure.pi fun _ : Fin m => unitLaw) (Measure.pi fun _ : Fin m => unitLaw) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin m => unitLaw) σ.symm
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm : _ → _) =
      (fun x : Fin m → ℝ => x ∘ σ) := by
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [← he]
  exact h

private theorem sort_strict_of_injective {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) :
    StrictMono (sortedCuts x) := by
  exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

private theorem sort_perm_unique_strict {m : ℕ} {x : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hs : StrictMono (x ∘ σ)) : σ = Tuple.sort x :=
  Tuple.eq_sort_iff.mpr ⟨hs.monotone, fun _ _ h he => (hs h).ne he |>.elim⟩

/-- Sorting uniform coordinates gives factorial times Lebesgue measure
on the strict order chamber. -/
theorem sortedCuts_law (m : ℕ) :
    (Measure.pi fun _ : Fin m => unitLaw).map sortedCuts =
      (m.factorial : ℝ≥0∞) • volume.restrict (cutChamber m 1) := by
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => unitLaw
  ext s hs
  rw [Measure.map_apply measurable_sortedCuts hs, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hs]
  let V := s ∩ cutChamber m 1
  let A := fun σ : Equiv.Perm (Fin m) => (fun x : Fin m → ℝ => x ∘ σ) ⁻¹' V
  have hV : MeasurableSet V := hs.inter (measurableSet_cutChamber m 1)
  have hA (σ : Equiv.Perm (Fin m)) : MeasurableSet (A σ) :=
    measurable_permCoordinates σ hV
  have hd : Pairwise (fun σ τ => Disjoint (A σ) (A τ)) := by
    intro σ τ hστ
    rw [Set.disjoint_left]
    intro x hσ hτ
    change x ∘ σ ∈ V at hσ
    change x ∘ τ ∈ V at hτ
    exact hστ ((sort_perm_unique_strict hσ.2.2).trans (sort_perm_unique_strict hτ.2.2).symm)
  have he : (sortedCuts ⁻¹' s) =ᵐ[μ] ⋃ σ, A σ := by
    filter_upwards [ae_injective_unitCoordinates m, ae_unitCoordinates_open m] with x hxi hx
    apply propext
    change sortedCuts x ∈ s ↔ x ∈ ⋃ σ, A σ
    rw [Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨Tuple.sort x, h, ⟨fun i => hx _, sort_strict_of_injective hxi⟩⟩
    · rintro ⟨σ, hσ⟩
      change x ∘ σ ∈ V at hσ
      change x ∘ Tuple.sort x ∈ s
      exact (Tuple.unique_monotone hσ.2.2.monotone (Tuple.monotone_sort x)) ▸ hσ.1
  change μ (sortedCuts ⁻¹' s) = _
  rw [measure_congr he, measure_iUnion hd hA]
  have hcalc (σ : Equiv.Perm (Fin m)) : μ (A σ) = volume V := by
    rw [(measurablePreserving_perm_unitCoordinates σ).measure_preimage hV.nullMeasurableSet]
    unfold unitLaw
    rw [← Measure.restrict_pi_pi (fun _ : Fin m => (volume : Measure ℝ)),
      Measure.restrict_apply hV]
    change volume (V ∩ Set.univ.pi (fun _ : Fin m => Ico (0 : ℝ) 1)) = volume V
    rw [inter_eq_left.mpr]
    intro x hx
    apply Set.mem_univ_pi.mpr
    intro i
    exact ⟨(hx.2.1 i).1.le, (hx.2.1 i).2⟩
  simp_rw [hcalc]
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

def spacingsOfCuts {m : ℕ} (x : Fin m → ℝ) (i : Fin (m+1)) : ℝ :=
  spacing (paddedCut (List.ofFn x)) i

private theorem paddedCut_internal {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    paddedCut (List.ofFn x) i.castSucc.succ = x i := by
  change (((List.ofFn x) ++ [1])[i.val]?).getD 0 = x i
  have hi : i.val < (List.ofFn x).length := by simp
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, List.getElem_ofFn]
  rfl

private theorem measurable_paddedCut {m : ℕ} (i : Fin (m+2)) :
    Measurable (fun x : Fin m → ℝ => paddedCut (List.ofFn x) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [paddedCut_first] using measurable_const
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · have he (x : Fin m → ℝ) : paddedCut (List.ofFn x) (Fin.last m).succ = 1 :=
        paddedCut_last _ (by simp)
      simp only [he]
      exact measurable_const
    · simpa only [paddedCut_internal] using measurable_pi_apply k

theorem measurable_spacingsOfCuts {m : ℕ} : Measurable (@spacingsOfCuts m) :=
  measurable_pi_lambda _ fun i => (measurable_paddedCut i.succ).sub (measurable_paddedCut i.castSucc)

noncomputable def normalizedEnergies {m : ℕ} (x : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ :=
  x i / ∑ j, x j

theorem measurable_normalizedEnergies {m : ℕ} : Measurable (@normalizedEnergies m) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).div (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)

private theorem paddedCut_normalizedExpCuts {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : (∑ j, x j) ≠ 0) (i : Fin (m+1)) :
    paddedCut (List.ofFn (normalizedExpCuts x)) i.succ =
      prefixEquiv (m+1) x i / ∑ j, x j := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show (Fin.last m).succ = Fin.last (m+1) from rfl, paddedCut_last _ (by simp),
      prefixEquiv_last, div_self hx]
  · rw [paddedCut_internal]
    change prefixEquiv (m+1) x j.castSucc / prefixEquiv (m+1) x (Fin.last m) = _
    rw [prefixEquiv_last]

theorem spacings_normalizedExpCuts {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : (∑ j, x j) ≠ 0) :
    spacingsOfCuts (normalizedExpCuts x) = normalizedEnergies x := by
  funext i
  unfold spacingsOfCuts spacing normalizedEnergies
  rw [paddedCut_normalizedExpCuts _ hx]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [show (0 : Fin (m+1)).castSucc = 0 from rfl, paddedCut_first, sub_zero, prefixEquiv_zero]
  · rw [show j.succ.castSucc = j.castSucc.succ from rfl,
      paddedCut_normalizedExpCuts _ hx, prefixEquiv_step, add_div, add_sub_cancel_left]

/-- The spacings of independent uniform cuts are distributed as the
normalized independent exponential energies. -/
theorem uniformSpacings_law (m : ℕ) :
    (Measure.pi fun _ : Fin m => unitLaw).map (spacingsOfCuts ∘ sortedCuts) =
      (Measure.pi fun _ : Fin (m+1) => ProbabilityTheory.expMeasure 1).map normalizedEnergies := by
  let μ := Measure.pi fun _ : Fin (m+1) => ProbabilityTheory.expMeasure 1
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [← Measure.map_map measurable_spacingsOfCuts measurable_sortedCuts, sortedCuts_law,
    ← normalizedExpCuts_law, Measure.map_map measurable_spacingsOfCuts measurable_normalizedExpCuts]
  apply Measure.map_congr
  have hpos : ∀ᵐ x ∂μ, ∀ i, 0 < x i := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (m+1) =>
      ProbabilityTheory.expMeasure 1) i).ae ae_exp_positive
  filter_upwards [hpos] with x hx
  exact spacings_normalizedExpCuts _ (ne_of_gt (Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty))

end MO492230
namespace MO492230

open MeasureTheory ProbabilityTheory Set

private theorem measurable_polarRow {d : ℕ} :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => polarRow p.1 p.2) := by
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  intro i
  have ha : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hθ : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ray (p.2 i)) := by
    unfold ray
    fun_prop
  exact (Complex.measurable_ofReal.comp ha.sqrt).mul hθ

private noncomputable def polarTurns {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) : ComplexRow d :=
  polarRow p.1 (fun i => 2 * Real.pi * p.2 i)

private theorem measurable_polarTurns {d : ℕ} : Measurable (@polarTurns d) := by
  let f : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun p => (p.1, fun i => 2 * Real.pi * p.2 i)
  have hf : Measurable f := measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
    measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  exact measurable_polarRow.comp hf

private theorem idealRow_eq_polarTurns {m : ℕ} (x : Fin m → ℝ) (θ : Fin (m+1) → ℝ) :
    idealRow x θ = polarTurns (spacingsOfCuts (sortedCuts x), θ) := by
  unfold idealRow polarTurns spacingsOfCuts
  rw [ofFn_sortedCuts]

theorem measurable_idealRow {m : ℕ} :
    Measurable (fun p : (Fin m → ℝ) × (Fin (m+1) → ℝ) => idealRow p.1 p.2) := by
  simp_rw [idealRow_eq_polarTurns]
  exact measurable_polarTurns.comp
    ((measurable_spacingsOfCuts.comp (measurable_sortedCuts.comp measurable_fst)).prodMk measurable_snd)

private noncomputable def rowEnergyAngle {d : ℕ} (z : Fin d → ℝ × ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => (gaussianEnergyAngle (z i)).1, fun i => (gaussianEnergyAngle (z i)).2)

private theorem measurable_rowEnergyAngle {d : ℕ} : Measurable (@rowEnergyAngle d) := by
  exact (measurable_pi_lambda _ fun i => measurable_gaussianEnergyAngle.fst.comp (measurable_pi_apply i)).prodMk
    (measurable_pi_lambda _ fun i => measurable_gaussianEnergyAngle.snd.comp (measurable_pi_apply i))

private theorem ae_gaussianRow_source (d : ℕ) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin d => gaussianCoordinate), ∀ i, z i ∈ polarCoord.source := by
  have : IsProbabilityMeasure gaussianCoordinate := by unfold gaussianCoordinate; infer_instance
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => gaussianCoordinate) i).ae
    gaussianCoordinate_ae_source

private theorem neg_normalize_packRow_eq_polarTurns {m : ℕ} (z : Fin (m+1) → ℝ × ℝ)
    (hz : ∀ i, z i ∈ polarCoord.source) :
    -normalizeRow (packRow z) =
      polarTurns (normalizedEnergies (rowEnergyAngle z).1, (rowEnergyAngle z).2) := by
  have hen : (rowEnergyAngle z).1 = energies (packRow z) :=
    funext fun i => energyAngle_fst_eq (z i)
  have hsum : (∑ j, (rowEnergyAngle z).1 j) = ‖packRow z‖ ^ 2 := by
    rw [hen]
    exact (EuclideanSpace.norm_sq_eq _).symm
  apply PiLp.ext
  intro i
  change -(‖packRow z‖⁻¹ • Complex.equivRealProd.symm (z i)) =
    (Real.sqrt ((rowEnergyAngle z).1 i / ∑ j, (rowEnergyAngle z).1 j) : ℂ) *
      ray (2 * Real.pi * (rowEnergyAngle z).2 i)
  rw [hsum, Real.sqrt_div (by rw [hen]; exact sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), gaussianEnergyAngle_reconstruct (hz i)]
  unfold ray rowEnergyAngle
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div, div_eq_mul_inv,
    mul_comm Complex.I]
  ring

/-- An ideal row built from uniform cuts has the same law as the negative
of a normalized Gaussian row. The common sign disappears in inner products. -/
theorem idealRow_law (m : ℕ) :
    ((Measure.pi fun _ : Fin m => unitLaw).prod
      (Measure.pi fun _ : Fin (m+1) => unitLaw)).map (fun p => idealRow p.1 p.2) =
      (gaussianRowLaw (m+1)).map (fun x => -normalizeRow x) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let L : Measure (Fin (m+1) → ℝ × ℝ) := Measure.pi fun _ => gaussianCoordinate
  let f : (Fin m → ℝ) × (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ) × (Fin (m+1) → ℝ) :=
    Prod.map (spacingsOfCuts ∘ sortedCuts) id
  let g : (Fin (m+1) → ℝ) × (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ) × (Fin (m+1) → ℝ) :=
    Prod.map normalizedEnergies id
  have hf : Measurable f := (measurable_spacingsOfCuts.comp measurable_sortedCuts).prodMap measurable_id
  have hg : Measurable g := measurable_normalizedEnergies.prodMap measurable_id
  have hleft : (fun p : (Fin m → ℝ) × (Fin (m+1) → ℝ) => idealRow p.1 p.2) =
      polarTurns ∘ f := funext fun p => idealRow_eq_polarTurns p.1 p.2
  rw [hleft, ← Measure.map_map measurable_polarTurns hf]
  have hmap : ((Measure.pi fun _ : Fin m => unitLaw).prod
      (Measure.pi fun _ : Fin (m+1) => unitLaw)).map f = (L.map rowEnergyAngle).map g := by
    unfold f g
    rw [← Measure.map_prod_map _ _ (measurable_spacingsOfCuts.comp measurable_sortedCuts) measurable_id,
      uniformSpacings_law]
    have h := gaussianRow_map_energyAngle (m+1)
    change L.map rowEnergyAngle = _ at h
    rw [h]
    change _ = ((Measure.pi fun _ : Fin (m+1) => expMeasure 1).prod
      (Measure.pi fun _ : Fin (m+1) => unitLaw)).map (Prod.map normalizedEnergies id)
    rw [← Measure.map_prod_map _ _ measurable_normalizedEnergies measurable_id]
  rw [hmap, Measure.map_map measurable_polarTurns hg,
    Measure.map_map (measurable_polarTurns.comp hg) measurable_rowEnergyAngle]
  have hm : Measurable (fun x : ComplexRow (m+1) => -normalizeRow x) :=
    measurable_normalizeRow.neg
  rw [gaussianRowLaw, Measure.map_map hm measurable_packRow]
  apply Measure.map_congr
  filter_upwards [ae_gaussianRow_source (m+1)] with z hz
  exact (neg_normalize_packRow_eq_polarTurns z hz).symm

noncomputable def idealRows {n m : ℕ} (u : UniformCoordinates n m) : Fin n → ComplexRow (m+1) :=
  fun i => idealRow (u.1 i) (u.2 i)

theorem measurable_idealRows {n m : ℕ} : Measurable (@idealRows n m) := by
  unfold idealRows
  refine measurable_pi_lambda _ fun i => ?_
  let p : UniformCoordinates n m → (Fin m → ℝ) × (Fin (m+1) → ℝ) :=
    fun u => (u.1 i, u.2 i)
  have hp : Measurable p :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have h : Measurable ((fun x : (Fin m → ℝ) × (Fin (m+1) → ℝ) => idealRow x.1 x.2) ∘ p) :=
    measurable_idealRow.comp hp
  exact h

private theorem idealRows_law (n m : ℕ) :
    (uniformCoordinatesLaw n m).map idealRows =
      Measure.pi fun _ : Fin n => (gaussianRowLaw (m+1)).map (fun x => -normalizeRow x) := by
  let e := (MeasurableEquiv.arrowProdEquivProdArrow (Fin m → ℝ) (Fin (m+1) → ℝ) (Fin n)).symm
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ => unitLaw
  let ν : Measure (Fin (m+1) → ℝ) := Measure.pi fun _ => unitLaw
  have he : (uniformCoordinatesLaw n m).map e =
      Measure.pi fun _ : Fin n => μ.prod ν :=
    ((measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => μ) (fun _ => ν)).symm _).map_eq
  let f : (Fin n → (Fin m → ℝ) × (Fin (m+1) → ℝ)) → (Fin n → ComplexRow (m+1)) :=
    fun p i => idealRow (p i).1 (p i).2
  have hf : Measurable f :=
    measurable_pi_lambda _ fun i => measurable_idealRow.comp (measurable_pi_apply i)
  change (uniformCoordinatesLaw n m).map (f ∘ e) = _
  rw [← Measure.map_map hf e.measurable, he]
  have hm : (Measure.pi fun _ : Fin n => μ.prod ν).map f =
      Measure.pi fun _ : Fin n => (μ.prod ν).map (fun p => idealRow p.1 p.2) :=
    Measure.pi_map_pi (μ := fun _ : Fin n => μ.prod ν)
      (f := fun _ => fun p => idealRow p.1 p.2) (fun _ => measurable_idealRow.aemeasurable)
  rw [hm]
  apply congrArg Measure.pi
  funext _
  exact idealRow_law m

private theorem coordinatePair_law {d : ℕ} {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] {i j : Fin d} (h : j ≠ i) :
    (Measure.pi fun _ : Fin d => μ).map (fun x => (x i, x j)) = μ.prod μ := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => T) i
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => μ) i).map_eq
    let f : T × (Fin d → T) → T × T := Prod.map id (Function.eval k)
    have hf : Measurable f := measurable_id.prodMap (measurable_pi_apply k)
    change (Measure.pi fun _ : Fin (d+1) => μ).map (f ∘ e) = _
    rw [← Measure.map_map hf e.measurable, he]
    change (μ.prod (Measure.pi fun _ : Fin d => μ)).map
      (Prod.map id (Function.eval k)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply k),
      Measure.map_id, Measure.pi_map_eval]
    simp

open OMA.S_mo_492230

theorem idealGramMagnitude_law {n m : ℕ} (e : Edge n) :
    (uniformCoordinatesLaw n m).map (fun u => ‖idealGram u e‖) =
      ((gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))).map gaussianGramMagnitude := by
  let G := gaussianRowLaw (m+1)
  let a : ComplexRow (m+1) → ComplexRow (m+1) := fun x => -normalizeRow x
  let ν := G.map a
  let p : (Fin n → ComplexRow (m+1)) → ComplexRow (m+1) × ComplexRow (m+1) :=
    fun x => (x e.val.2, x e.val.1)
  let q : ComplexRow (m+1) × ComplexRow (m+1) → ℝ := fun xy => ‖inner ℂ xy.1 xy.2‖
  have ha : Measurable a := measurable_normalizeRow.neg
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map ha.aemeasurable
  have hp : Measurable p := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hq : Measurable q := (measurable_fst.inner (𝕜 := ℂ) measurable_snd).norm
  change (uniformCoordinatesLaw n m).map ((q ∘ p) ∘ idealRows) = _
  rw [← Measure.map_map (hq.comp hp) measurable_idealRows, idealRows_law,
    ← Measure.map_map hq hp]
  change ((Measure.pi fun _ : Fin n => ν).map p).map q = _
  rw [show (Measure.pi fun _ : Fin n => ν).map p = ν.prod ν from
    coordinatePair_law ν (ne_of_lt e.prop)]
  change ((G.map a).prod (G.map a)).map q = _
  rw [Measure.map_prod_map _ _ ha ha, Measure.map_map hq (ha.prodMap ha)]
  congr 1
  funext xy
  change ‖inner ℂ (-normalizeRow xy.1) (-normalizeRow xy.2)‖ = _
  rw [inner_neg_left, inner_neg_right, neg_neg]
  rfl

theorem idealGram_inverse_moment {n m : ℕ} (e : Edge n) :
    (∀ᵐ u ∂uniformCoordinatesLaw n m, idealGram u e ≠ 0) ∧
      Integrable (idealGramInv (m := m) e) (uniformCoordinatesLaw n m) ∧
      (∫ u, idealGramInv e u ∂uniformCoordinatesLaw n m) ≤
        2 * Real.sqrt (m+1 : ℕ) := by
  let μ := uniformCoordinatesLaw n m
  let ν := (gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))
  let f : UniformCoordinates n m → ℝ := fun u => ‖idealGram u e‖
  have hrows : Measurable (@idealRows n m) := measurable_idealRows
  have hleft := (measurable_pi_apply e.val.2).comp hrows
  have hright := (measurable_pi_apply e.val.1).comp hrows
  have hf : Measurable f := (hleft.inner (𝕜 := ℂ) hright).norm
  have hg : Measurable (@gaussianGramMagnitude (m+1)) := measurable_gaussianGramMagnitude
  have hmap : μ.map f = ν.map gaussianGramMagnitude := idealGramMagnitude_law e
  have hi : Measurable (fun x : ℝ => x⁻¹) := measurable_id.inv
  have hset : MeasurableSet {x : ℝ | 0 < x} := measurableSet_lt measurable_const measurable_id
  obtain ⟨hp, hint, hmean⟩ := gaussianGram_inverse_moment m
  have hpos : ∀ᵐ x ∂ν.map gaussianGramMagnitude, 0 < x :=
    (ae_map_iff hg.aemeasurable hset).mpr hp
  have hint' : Integrable (fun x : ℝ => x⁻¹) (ν.map gaussianGramMagnitude) :=
    (integrable_map_measure hi.aestronglyMeasurable hg.aemeasurable).mpr hint
  refine ⟨?_, ?_, ?_⟩
  · have hh : ∀ᵐ u ∂μ, 0 < f u := (ae_map_iff hf.aemeasurable hset).mp (hmap ▸ hpos)
    filter_upwards [hh] with u hu
    exact norm_pos_iff.mp hu
  · exact (integrable_map_measure hi.aestronglyMeasurable hf.aemeasurable).mp (hmap ▸ hint')
  · change (∫ u, (f u)⁻¹ ∂μ) ≤ _
    rw [← integral_map hf.aemeasurable hi.aestronglyMeasurable, hmap,
      integral_map hg.aemeasurable hi.aestronglyMeasurable]
    exact hmean

end MO492230
namespace MO492230
open MeasureTheory ProbabilityTheory OMA.S_mo_492230

private noncomputable def rowScore {n d : ℕ} (w : Edge n → ℝ)
    (x : Fin n → ComplexRow d) : ℝ :=
  best w (fun e => (inner ℂ (x e.val.2) (x e.val.1)).arg)

private theorem measurable_rowScore {n d : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Measurable (@rowScore n d w) := by
  apply (continuous_best w hw).measurable.comp
  exact measurable_pi_lambda _ fun e =>
    Complex.measurable_arg.comp ((measurable_pi_apply e.val.2).inner
      (𝕜 := ℂ) (measurable_pi_apply e.val.1))

private theorem rowScore_eq {n d : ℕ} (w : Edge n → ℝ) (x : Fin n → ComplexRow d) :
    rowScore w x = best w (gramPhase fun i j => x i j) := rfl

private theorem rowScore_normalize {n d : ℕ} (w : Edge n → ℝ) (x : Fin n → ComplexRow d)
    (hx : ∀ i, x i ≠ 0) : rowScore w (fun i => -normalizeRow (x i)) = rowScore w x := by
  unfold rowScore
  congr 1
  funext e
  rw [inner_neg_left, inner_neg_right, neg_neg]
  let r : ℝ := ‖x e.val.2‖⁻¹
  let s : ℝ := ‖x e.val.1‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (hx _))
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr (hx _))
  change (inner ℂ (r • x e.val.2) (s • x e.val.1)).arg = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, inner_smul_right]
  let z := inner ℂ (x e.val.2) (x e.val.1)
  change (((starRingEnd ℂ) (r : ℂ)) * ((s : ℂ) * z)).arg = z.arg
  rw [show (starRingEnd ℂ) (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r,
    ← mul_assoc, ← Complex.ofReal_mul]
  exact Complex.arg_real_mul _ (mul_pos hr hs)

private theorem expectedOpt_eq_ideal {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    expectedOpt (m+1) w = ∫ u, idealScore w u ∂uniformCoordinatesLaw n m := by
  let G := gaussianRowLaw (m+1)
  let μ : Measure (Fin n → ComplexRow (m+1)) := Measure.pi fun _ => G
  let a : ComplexRow (m+1) → ComplexRow (m+1) := fun x => -normalizeRow x
  let A : (Fin n → ComplexRow (m+1)) → Fin n → ComplexRow (m+1) := fun x i => a (x i)
  let P : Sample n (m+1) → Fin n → ComplexRow (m+1) := fun s i => packRow (s i)
  have ha : Measurable a := measurable_normalizeRow.neg
  have hA : Measurable A := measurable_pi_lambda _ fun i => ha.comp (measurable_pi_apply i)
  have hP : Measurable P := measurable_pi_lambda _ fun i =>
    measurable_packRow.comp (measurable_pi_apply i)
  have hscore : Measurable (@rowScore n (m+1) w) := measurable_rowScore w hw
  have hμ : (law n (m+1)).map P = μ :=
    Measure.pi_map_pi (f := fun _ : Fin n => packRow) (fun _ => measurable_packRow.aemeasurable)
  have hν : (uniformCoordinatesLaw n m).map idealRows = μ.map A := by
    rw [idealRows_law]
    exact (Measure.pi_map_pi (μ := fun _ : Fin n => G)
      (f := fun _ => a) (fun _ => ha.aemeasurable)).symm
  have hnonzero : ∀ᵐ x ∂μ, ∀ i, x i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => G) i).quasiMeasurePreserving.ae (ae_gaussianRow_ne_zero m)
  have hraw (s : Sample n (m+1)) :
      best w (gramPhase fun i j => (⟨(s i j).1, (s i j).2⟩ : ℂ)) = rowScore w (P s) := by
    rw [rowScore_eq]
    rfl
  have hideal (u : UniformCoordinates n m) : idealScore w u = rowScore w (idealRows u) :=
    (rowScore_eq w (idealRows u)).symm
  simp only [expectedOpt, hraw, hideal]
  rw [← integral_map hP.aemeasurable hscore.aestronglyMeasurable, hμ,
    ← integral_map measurable_idealRows.aemeasurable hscore.aestronglyMeasurable,
    hν, integral_map hA.aemeasurable hscore.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hnonzero] with x hx
  exact (rowScore_normalize w x hx).symm

end MO492230
namespace MO492230
open MeasureTheory ProbabilityTheory OMA.S_mo_492230

private theorem abs_best_le {n : ℕ} (w φ : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    |best w φ| ≤ ∑ e, w e := by
  apply abs_le.mpr
  constructor
  · have hθ : inBox (fun _ : Fin n => 0) :=
      fun _ => ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
    refine le_trans ?_ (score_le_best w φ hw _ hθ)
    unfold score
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [← mul_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (hw e)
  · apply csSup_le (score_set_nonempty w φ)
    rintro _ ⟨θ, _, rfl⟩
    exact score_upper w φ hw θ

private theorem idealScore_integrable {n m : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Integrable (idealScore (m := m) w) (uniformCoordinatesLaw n m) := by
  have he (u : UniformCoordinates n m) : idealScore w u = rowScore w (idealRows u) :=
    (rowScore_eq w (idealRows u)).symm
  have hm : Measurable (idealScore (m := m) w) := by
    rw [show idealScore (m := m) w = rowScore w ∘ idealRows from funext he]
    exact (measurable_rowScore w hw).comp measurable_idealRows
  have : IsProbabilityMeasure (uniformCoordinatesLaw n m) := by
    unfold uniformCoordinatesLaw
    infer_instance
  refine Integrable.mono' (integrable_const (∑ e, w e)) hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun u => abs_best_le w _ hw

theorem quadrature_error : type_of% @OMA.S_mo_492230.main := by
  intro n m J K hJ hK w hw
  rw [expectedOpt_eq_ideal w hw]
  apply ideal_expectation_grid_error hJ hK w hw (idealScore_integrable w hw)
  · rw [ae_all_iff]
    exact fun e => (idealGram_inverse_moment (m := m) e).1
  · exact fun e => (idealGram_inverse_moment (m := m) e).2.1
  · exact fun e => (idealGram_inverse_moment (m := m) e).2.2

end MO492230

theorem OMA.solution : type_of% @OMA.S_mo_492230.main := MO492230.quadrature_error

