import OMAStatements.S_mo_278904
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/- InterpolateSlices -/
section

namespace OMA.S_mo_278904

/-- Threshold split: below M use the fourth moment, above M use the sixth.
This pointwise form is the only interpolation step needed on each frozen slice. -/
theorem threshold_pointwise {p M x : ℝ} (hp4 : 4 < p) (hp6 : p < 6)
    (hM : 0 < M) (hx : 0 ≤ x) :
    x ^ p ≤ M ^ (p - 4) * x ^ (4 : ℝ) + M ^ (p - 6) * x ^ (6 : ℝ) := by
  have hp : 0 < p := by linarith
  by_cases hx0 : x = 0
  · simp [hx0, Real.zero_rpow (ne_of_gt hp)]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  by_cases hsmall : x ≤ M
  · have hexp : 0 ≤ p - 4 := by linarith
    have hpow : x ^ (p - 4) ≤ M ^ (p - 4) := Real.rpow_le_rpow hx hsmall hexp
    have hfactor : x ^ p = x ^ (4 : ℝ) * x ^ (p - 4) := by
      calc
        x ^ p = x ^ (4 + (p - 4)) := congrArg (fun e : ℝ => x ^ e) (by ring : p = 4 + (p - 4))
        _ = x ^ (4 : ℝ) * x ^ (p - 4) := by simpa using (Real.rpow_add hxpos (4 : ℝ) (p - 4))
    rw [hfactor]
    have hnonneg : 0 ≤ x ^ (4 : ℝ) := by positivity
    calc
      x ^ (4 : ℝ) * x ^ (p - 4) ≤ x ^ (4 : ℝ) * M ^ (p - 4) := mul_le_mul_of_nonneg_left hpow hnonneg
      _ = M ^ (p - 4) * x ^ (4 : ℝ) := by ring
      _ ≤ M ^ (p - 4) * x ^ (4 : ℝ) + M ^ (p - 6) * x ^ (6 : ℝ) := le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hM.le _) (by positivity))
  · have hbig : M < x := lt_of_not_ge hsmall
    have hexp : p - 6 ≤ 0 := by linarith
    have hpow : x ^ (p - 6) ≤ M ^ (p - 6) := Real.rpow_le_rpow_of_nonpos hM (le_of_lt hbig) hexp
    have hfactor : x ^ p = x ^ (6 : ℝ) * x ^ (p - 6) := by
      calc
        x ^ p = x ^ (6 + (p - 6)) := congrArg (fun e : ℝ => x ^ e) (by ring : p = 6 + (p - 6))
        _ = x ^ (6 : ℝ) * x ^ (p - 6) := by simpa using (Real.rpow_add hxpos (6 : ℝ) (p - 6))
    rw [hfactor]
    have hnonneg : 0 ≤ x ^ (6 : ℝ) := by positivity
    calc
      x ^ (6 : ℝ) * x ^ (p - 6) ≤ x ^ (6 : ℝ) * M ^ (p - 6) := mul_le_mul_of_nonneg_left hpow hnonneg
      _ = M ^ (p - 6) * x ^ (6 : ℝ) := by ring
      _ ≤ M ^ (p - 4) * x ^ (4 : ℝ) + M ^ (p - 6) * x ^ (6 : ℝ) := le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hM.le _) (by positivity))

open MeasureTheory

end OMA.S_mo_278904
end

/- Slices -/
section

open MeasureTheory Set
namespace OMA.S_mo_278904

theorem continuous_weyl (N : ℕ) :
    Continuous (fun z : ℝ × ℝ => weylSum N z.1 z.2) := by
  unfold weylSum
  fun_prop

theorem continuous_magnitude (N : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun z : ℝ × ℝ => ‖weylSum N z.1 z.2‖ ^ p) :=
  (continuous_weyl N).norm.rpow_const (fun _ => Or.inr hp)

theorem moment_swap (N : ℕ) (p r : ℝ) (hp : 0 ≤ p) :
    moment p r N = ∫ y in 0..(N : ℝ) ^ (r-2),
      ∫ x in 0..2*Real.pi, ‖weylSum N x y‖ ^ p := by
  unfold moment
  apply intervalIntegral_intervalIntegral_swap
  exact ((continuous_magnitude N hp).continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem slice_jensen (N : ℕ) (y p : ℝ) (hp : 2 ≤ p) :
    ((2*Real.pi)⁻¹ * (∫ x in 0..2*Real.pi, ‖weylSum N x y‖ ^ (2 : ℕ))) ^ (p/2) ≤
    (2*Real.pi)⁻¹ * ∫ x in 0..2*Real.pi, ‖weylSum N x y‖ ^ p := by
  let T := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let f := fun x : ℝ => ‖weylSum N x y‖ ^ (2 : ℕ)
  have hf : Continuous f := ((continuous_weyl N).comp (continuous_id.prodMk continuous_const)).norm.pow 2
  have hk : 1 ≤ p/2 := by linarith
  have hg : Continuous (fun u : ℝ => u ^ (p/2)) := Real.continuous_rpow_const (by linarith)
  have hh := (convexOn_rpow hk).map_set_average_le (μ := volume) (t := Ioc 0 T) (f := f)
    hg.continuousOn isClosed_Ici (by simp [Real.volume_Ioc, hT]) (by simp [Real.volume_Ioc])
    (Filter.Eventually.of_forall fun x => (show f x ≥ 0 from sq_nonneg ‖weylSum N x y‖)) (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hg.comp hf).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hpow (x : ℝ) : f x ^ (p/2) = ‖weylSum N x y‖ ^ p := by
    dsimp [f]
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  simp only [setAverage_eq, smul_eq_mul, Real.volume_real_Ioc_of_le hT.le, sub_zero, hpow] at hh
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
  exact hh

end OMA.S_mo_278904
end

/- Coherence -/
section

open scoped BigOperators
open MeasureTheory

namespace OMA.S_mo_278904.Coherence

/-- Every summand has real part at least one half on the coherent rectangle. -/
theorem summand_re_ge_half {N n : ℕ} {x y : ℝ}
    (hN : 0 < N) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ 1 / (4 * (N : ℝ))) (hy : y ≤ 1 / (4 * (N : ℝ) ^ 2))
    (hn : n ∈ Finset.Icc 1 N) :
    (Complex.exp (Complex.I * (((n : ℝ) * x + (n : ℝ) ^ 2 * y : ℝ) : ℂ))).re ≥ 1 / 2 := by
  let θ : ℝ := (n : ℝ) * x + (n : ℝ) ^ 2 * y
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hnx : (n : ℝ) * x ≤ (N : ℝ) * x := mul_le_mul_of_nonneg_right hnN hx0
  have hn2 : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith [hn0, hnN]
  have hny : (n : ℝ) ^ 2 * y ≤ (N : ℝ) ^ 2 * y := mul_le_mul_of_nonneg_right hn2 hy0
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have htheta0 : 0 ≤ θ := by dsimp [θ]; positivity
  have htheta : θ ≤ 1 / 2 := by
    dsimp [θ]
    calc
      (n : ℝ) * x + (n : ℝ) ^ 2 * y ≤ (N : ℝ) * x + (N : ℝ) ^ 2 * y := add_le_add hnx hny
      _ ≤ (N : ℝ) * (1 / (4 * (N : ℝ))) + (N : ℝ) ^ 2 * (1 / (4 * (N : ℝ) ^ 2)) := add_le_add
        (mul_le_mul_of_nonneg_left hx hNpos.le) (mul_le_mul_of_nonneg_left hy (sq_nonneg (N : ℝ)))
      _ = 1 / 2 := by field_simp; ring
  have hthird : (1 / 2 : ℝ) ≤ Real.pi / 3 := by
    have := Real.pi_gt_three
    linarith
  have hcosθ : Real.cos θ ≥ Real.cos (Real.pi / 3) := by
    exact Real.cos_le_cos_of_nonneg_of_le_pi htheta0 (by nlinarith [Real.pi_pos]) (le_trans htheta hthird)
  rw [Real.cos_pi_div_three] at hcosθ
  have hz : Complex.I * ((θ : ℝ) : ℂ) = ((θ : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [hz, Complex.exp_ofReal_mul_I_re]
  simpa using hcosθ


/-- The norm of the Weyl sum stays at least half its length throughout the box. -/
theorem norm_weylSum_box_lower {N : ℕ} {x y : ℝ}
    (hN : 0 < N) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ 1 / (4 * (N : ℝ))) (hy : y ≤ 1 / (4 * (N : ℝ) ^ 2)) :
    (N : ℝ) / 2 ≤ ‖OMA.S_mo_278904.weylSum N x y‖ := by
  have hconst : (∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ)) = (N : ℝ) / 2 := by simp; ring
  have hterms : (∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 N,
        (Complex.exp (Complex.I * (((n : ℝ) * x + (n : ℝ) ^ 2 * y : ℝ) : ℂ))).re := by
    apply Finset.sum_le_sum
    intro n hn
    exact summand_re_ge_half hN hx0 hy0 hx hy hn
  have hreal : (N : ℝ) / 2 ≤ (OMA.S_mo_278904.weylSum N x y).re := by
    rw [OMA.S_mo_278904.weylSum, Complex.re_sum]
    exact hconst ▸ hterms
  exact hreal.trans (Complex.re_le_norm _)


set_option maxHeartbeats 1000000 in
/-- Integrate the coherent-box pointwise estimate, leaving only the elementary
containment of the box in the moment's domain as hypotheses. -/
theorem moment_coherent_box_lower {N : ℕ} {p r : ℝ}
    (hN : 0 < N) (hp : 0 ≤ p)
    (hX : 1 / (4 * (N : ℝ)) ≤ 2 * Real.pi)
    (hYcontain : 1 / (4 * (N : ℝ) ^ 2) ≤ (N : ℝ) ^ (r - 2)) :
    (1 / (4 * (N : ℝ))) * (1 / (4 * (N : ℝ) ^ 2)) * ((N : ℝ) / 2) ^ p
      ≤ OMA.S_mo_278904.moment p r N := by
  let a : ℝ := 1 / (4 * (N : ℝ))
  let b : ℝ := 1 / (4 * (N : ℝ) ^ 2)
  let T : ℝ := 2 * Real.pi
  let Y : ℝ := (N : ℝ) ^ (r - 2)
  let f : ℝ → ℝ → ℝ := fun x y => ‖OMA.S_mo_278904.weylSum N x y‖ ^ p
  let g : ℝ → ℝ := fun y => ∫ x in 0..T, f x y
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hab : a ≤ T := by simpa [a, T] using hX
  have hby : b ≤ Y := by simpa [b, Y] using hYcontain
  have hmag : Continuous (fun z : ℝ × ℝ => f z.1 z.2) := by
    dsimp [f]
    exact OMA.S_mo_278904.continuous_magnitude N hp
  have hg : Continuous g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by
        convert hmag.comp continuous_swap using 1
        funext z
        cases z
        rfl
  ) 0 T
  have hfx (y : ℝ) : Continuous (fun x : ℝ => f x y) := by
    change Continuous (fun x : ℝ => ‖OMA.S_mo_278904.weylSum N x y‖ ^ p)
    exact ((OMA.S_mo_278904.continuous_weyl N).comp
      (continuous_id.prodMk continuous_const)).norm.rpow_const (fun _ => Or.inr hp)
  have hfi (y : ℝ) (u v : ℝ) : IntervalIntegrable (fun x : ℝ => f x y) volume u v :=
    (hfx y).intervalIntegrable u v
  have hgi (u v : ℝ) : IntervalIntegrable g volume u v := hg.intervalIntegrable u v
  have hc : 0 ≤ ((N : ℝ) / 2) ^ p := Real.rpow_nonneg (by positivity) p
  have hpoint (x y : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ a)
      (hy0 : 0 ≤ y) (hyb : y ≤ b) : ((N : ℝ) / 2) ^ p ≤ f x y := by
    have hn := norm_weylSum_box_lower hN hx0 hy0 (by simpa [a] using hxa) (by simpa [b] using hyb)
    dsimp [f]
    exact Real.rpow_le_rpow (by positivity) hn hp
  have hinner (y : ℝ) (hy0 : 0 ≤ y) (hyb : y ≤ b) :
      a * ((N : ℝ) / 2) ^ p ≤ g y := by
    have hsmall : a * ((N : ℝ) / 2) ^ p ≤ ∫ x in 0..a, f x y := by
      have hm := intervalIntegral.integral_mono_on
        (f := fun _ : ℝ => ((N : ℝ) / 2) ^ p) (g := fun x => f x y)
        ha.le (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := a)) (hfi y 0 a)
        (by intro x hx; exact hpoint x y hx.1 hx.2 hy0 hyb)
      simpa [intervalIntegral.integral_const, ha.le, sub_zero, mul_comm] using hm
    have hlarge : (∫ x in 0..a, f x y) ≤ g y := by
      dsimp [g]
      exact intervalIntegral.integral_mono_interval le_rfl ha.le hab
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) p) (hfi y 0 T)
    exact hsmall.trans hlarge
  have hgnonneg (y : ℝ) : 0 ≤ g y := by
    dsimp [g]
    have h := intervalIntegral.integral_mono_on
      (f := fun _ : ℝ => (0 : ℝ)) (g := fun x => f x y)
      hT.le (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := T)) (hfi y 0 T)
      (by intro x hx; dsimp [f]; positivity)
    simpa using h
  have hbox : b * (a * ((N : ℝ) / 2) ^ p) ≤ ∫ y in 0..b, g y := by
    have h := intervalIntegral.integral_mono_on
      (f := fun _ : ℝ => a * ((N : ℝ) / 2) ^ p) (g := g)
      hb.le (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := b)) (hgi 0 b)
      (by intro y hy; exact hinner y hy.1 hy.2)
    simpa [intervalIntegral.integral_const, hb.le, sub_zero, mul_comm, mul_left_comm, mul_assoc] using h
  have houter : (∫ y in 0..b, g y) ≤ ∫ y in 0..Y, g y :=
    intervalIntegral.integral_mono_interval le_rfl hb.le hby
      (Filter.Eventually.of_forall hgnonneg) (hgi 0 Y)
  have hswap := OMA.S_mo_278904.moment_swap N p r hp
  calc
    (1 / (4 * (N : ℝ))) * (1 / (4 * (N : ℝ) ^ 2)) * ((N : ℝ) / 2) ^ p
        = b * (a * ((N : ℝ) / 2) ^ p) := by simp [a, b]; ring
    _ ≤ ∫ y in 0..Y, g y := hbox.trans houter
    _ = OMA.S_mo_278904.moment p r N := by
      rw [hswap]



/-- In the requested range, every positive integer's coherent rectangle lies
inside the integration strip, so the explicit containment premises above are automatic. -/
theorem moment_coherent_box_lower_of_range {N : ℕ} {p r : ℝ}
    (hN : 1 ≤ N) (hr : 1 < r) (hp : 0 ≤ p) :
    (1 / (4 * (N : ℝ))) * (1 / (4 * (N : ℝ) ^ 2)) * ((N : ℝ) / 2) ^ p
      ≤ OMA.S_mo_278904.moment p r N := by
  have hNpos : 0 < N := by omega
  have hNr : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hX : 1 / (4 * (N : ℝ)) ≤ 2 * Real.pi := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * (N : ℝ))]
    nlinarith [Real.pi_gt_three]
  have hsmall : 1 / (4 * (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * (N : ℝ) ^ 2) (by positivity : 0 < (N : ℝ))).2
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have hexp : (-1 : ℝ) ≤ r - 2 := by linarith
  have hpow : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (r - 2) :=
    Real.rpow_le_rpow_of_exponent_le hNr hexp
  have hY : 1 / (4 * (N : ℝ) ^ 2) ≤ (N : ℝ) ^ (r - 2) := by
    calc
      1 / (4 * (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) := hsmall
      _ = (N : ℝ) ^ (-1 : ℝ) := by simp [Real.rpow_neg_one]
      _ ≤ (N : ℝ) ^ (r - 2) := hpow
  exact moment_coherent_box_lower hNpos hp hX hY


/-- The coherent box yields the first sharp-scale lower bound, with an explicit
positive constant depending only on p. -/
theorem moment_lower_pminus3 {N : ℕ} {p r : ℝ}
    (hN : 1 ≤ N) (hr : 1 < r) (hp : 0 ≤ p) :
    (N : ℝ) ^ (p - 3) / (16 * (2 : ℝ) ^ p)
      ≤ OMA.S_mo_278904.moment p r N := by
  have hcoef : (N : ℝ) ^ (p - 3) / (16 * (2 : ℝ) ^ p) =
      (1 / (4 * (N : ℝ))) * (1 / (4 * (N : ℝ) ^ 2)) * ((N : ℝ) / 2) ^ p := by
    rw [Real.div_rpow (by positivity : 0 ≤ (N : ℝ)) (by norm_num : 0 ≤ (2 : ℝ))]
    rw [Real.rpow_sub (by positivity : 0 < (N : ℝ)) p 3]
    field_simp
    norm_num
    ring
  calc
    (N : ℝ) ^ (p - 3) / (16 * (2 : ℝ) ^ p) =
        (1 / (4 * (N : ℝ))) * (1 / (4 * (N : ℝ) ^ 2)) * ((N : ℝ) / 2) ^ p := hcoef
    _ ≤ OMA.S_mo_278904.moment p r N := moment_coherent_box_lower_of_range hN hr hp

end OMA.S_mo_278904.Coherence
end

/- Orthogonality -/
section

open scoped BigOperators

namespace OMA.S_mo_278904

/-! Small exact Fourier facts used by the `L²` lower bound. -/

theorem integral_character_zero (k : ℤ) (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((k : ℝ) * x))) = 0 := by
  have hc : Complex.I * (k : ℝ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
  have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi)
    (c := Complex.I * (k : ℝ)) hc
  have h' : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((k : ℝ) * x))) =
      (Complex.exp (Complex.I * (k : ℝ) * (2 * Real.pi)) -
        Complex.exp (Complex.I * (k : ℝ) * 0)) / (Complex.I * (k : ℝ)) := by
    convert h using 1 <;> congr 1 <;> push_cast <;> ring_nf
  rw [h']
  have hperiod : Complex.exp (Complex.I * (k : ℝ) * (2 * Real.pi)) = 1 := by
    have hz : Complex.I * (k : ℝ) * (2 * Real.pi) = ((k : ℝ) * (2 * Real.pi)) * Complex.I := by
      push_cast
      ring
    rw [hz, Complex.exp_mul_I]
    have hcos : Complex.cos ((k : ℂ) * (2 * Real.pi)) = 1 := by
      simpa using Complex.cos_int_mul_two_pi k
    have hsin : Complex.sin ((k : ℂ) * (2 * Real.pi)) = 0 := by
      have hs := Complex.sin_int_mul_pi (2 * k)
      convert hs using 1 <;> push_cast <;> ring_nf
    push_cast at hcos hsin ⊢
    rw [hcos, hsin]
    simp
  push_cast at hperiod ⊢
  simp [hperiod, hc]


end OMA.S_mo_278904
end

/- MeanSquare -/
section

open MeasureTheory
open scoped ComplexConjugate
namespace OMA.S_mo_278904

private noncomputable def term (n : ℕ) (x y : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((n : ℝ) * x + (n : ℝ) ^ 2 * y : ℝ) : ℂ))

private theorem term_pair (n m : ℕ) (x y : ℝ) :
    term n x y * conj (term m x y) =
    Complex.exp (Complex.I * (((n : ℝ)^2 - (m : ℝ)^2) * y)) *
    Complex.exp (Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * x) := by
  unfold term
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem moment_pair (n m : ℕ) (y : ℝ) :
    (∫ x in 0..2*Real.pi, term n x y * conj (term m x y)) =
      if n = m then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  simp_rw [term_pair, intervalIntegral.integral_const_mul]
  split_ifs with h
  · subst m
    simp
  · have hh := integral_character_zero ((n : ℤ) - m) (by exact sub_ne_zero.mpr (by exact_mod_cast h))
    simp only [← mul_assoc] at hh
    rw [hh, mul_zero]

theorem slice_mean_square (N : ℕ) (y : ℝ) :
    (∫ x in 0..2*Real.pi, ‖weylSum N x y‖ ^ (2 : ℕ)) = 2 * Real.pi * N := by
  classical
  let s := Finset.Icc 1 N
  have hprod (x : ℝ) : ((‖weylSum N x y‖ ^ (2 : ℕ) : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, term n x y * conj (term m x y) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    change (∑ n ∈ s, term n x y) * conj (∑ n ∈ s, term n x y) = _
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  have hc (n m : ℕ) : Continuous (fun x => term n x y * conj (term m x y)) := by
    unfold term
    fun_prop
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hprod]
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (continuous_finsetSum s (fun m _ => hc n m)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun m _ => (hc _ m).intervalIntegrable _ _), moment_pair]
  simp [s, mul_comm]
  calc
    _ = ∑ _n ∈ Finset.Icc 1 N, (Real.pi : ℂ) * 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      simp [Finset.mem_Icc.mp hn]
    _ = _ := by simp

theorem slice_lower (N : ℕ) (p y : ℝ) (hp : 2 ≤ p) :
    2*Real.pi * (N : ℝ) ^ (p/2) ≤ ∫ x in 0..2*Real.pi, ‖weylSum N x y‖ ^ p := by
  have hT : 0 < 2*Real.pi := by positivity
  have h := slice_jensen N y p hp
  rw [slice_mean_square, inv_mul_cancel_left₀ hT.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hT.le).trans_eq (mul_inv_cancel_left₀ hT.ne' _)

theorem continuous_slice (N : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    Continuous (fun y : ℝ => ∫ x in 0..2*Real.pi, ‖weylSum N x y‖ ^ p) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun z : ℝ × ℝ => ‖weylSum N z.2 z.1‖ ^ p)
  apply Continuous.rpow_const _ (fun _ => Or.inr hp)
  apply Continuous.norm
  unfold weylSum
  fun_prop

theorem integrate_slice_lower (N : ℕ) (p H : ℝ) (hH : 0 ≤ H) (hp : 2 ≤ p) :
    H * (2*Real.pi * (N : ℝ)^(p/2)) ≤
    ∫ y in 0..H, ∫ x in 0..2*Real.pi, ‖weylSum N x y‖ ^ p := by
  let c : ℝ := 2*Real.pi * (N : ℝ)^(p/2)
  let f := fun y : ℝ => ∫ x in 0..2*Real.pi, ‖weylSum N x y‖ ^ p
  have hfi : IntervalIntegrable f volume 0 H :=
    (continuous_slice N p (by linarith)).intervalIntegrable 0 H
  have hci : IntervalIntegrable (fun _ : ℝ => c) volume 0 H := intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on hH hci hfi (fun y _ => slice_lower N p y hp)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hm

theorem background_lower (N : ℕ) (hN : 0 < N) (p r : ℝ) (hp : 2 ≤ p) :
    2*Real.pi * (N : ℝ) ^ (p/2+r-2) ≤ moment p r N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [moment_swap N p r (by linarith)]
  calc
    _ = (N : ℝ)^(r-2) * (2*Real.pi * (N : ℝ)^(p/2)) := by
      rw [show p/2+r-2 = p/2+(r-2) by ring, Real.rpow_add hn]
      ring
    _ ≤ _ := integrate_slice_lower N p _ (Real.rpow_nonneg hn.le _) hp

end OMA.S_mo_278904
end

/- ExactLower -/
section

namespace OMA.S_mo_278904

/-- The lower half of the accepted sharp estimate, uniformly in N. -/
theorem exact_lower {p r : ℝ} (hp : 2 ≤ p) (hr : 1 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → c * scale p r N ≤ moment p r N := by
  let A : ℝ := (16 * (2:ℝ)^p)⁻¹
  let B : ℝ := 2 * Real.pi
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B := by dsimp [B]; positivity
  refine ⟨min A B / 2, by positivity, ?_⟩
  intro N hN
  have h1 := Coherence.moment_lower_pminus3 hN hr (by linarith : 0 ≤ p)
  have h2 := background_lower N hN p r hp
  have h1' : min A B * (N:ℝ)^(p-3) ≤ moment p r N := by
    calc
      _ ≤ A * (N:ℝ)^(p-3) :=
        mul_le_mul_of_nonneg_right (min_le_left ..) (Real.rpow_nonneg (by positivity) _)
      _ = _ := by dsimp [A]; rw [← div_eq_inv_mul]
      _ ≤ _ := h1
  have h2' : min A B * (N:ℝ)^(p/2+r-2) ≤ moment p r N :=
    (mul_le_mul_of_nonneg_right (min_le_right A B) (Real.rpow_nonneg (by positivity) _)).trans h2
  unfold scale
  nlinarith [add_le_add h1' h2']

end OMA.S_mo_278904
end

/- ArcCover -/
section

namespace ShortStrip

noncomputable def centers (q : ℕ) (H : ℝ) : Finset ℤ :=
  Finset.Icc (-1) ⌊(q : ℝ)*H+1⌋

theorem centers_card (q : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ((centers q H).card : ℝ) ≤ q*H+3 := by
  have hn : 0 ≤ ⌊(q : ℝ)*H+1⌋ := Int.floor_nonneg.mpr (by positivity)
  have hcard := Int.card_Icc_of_le (a := (-1 : ℤ)) (b := ⌊(q:ℝ)*H+1⌋) (by omega)
  have hr := congrArg (fun z : ℤ => (z : ℝ)) hcard
  push_cast at hr
  unfold centers
  linarith [Int.floor_le ((q:ℝ)*H+1)]

theorem reduced_arc_cover {N : ℕ} (hN : 0 < N) {t H : ℝ} (ht : t ∈ Set.Icc 0 H) :
    ∃ q ∈ Finset.Icc 1 N, ∃ a ∈ centers q H,
      a.natAbs.Coprime q ∧ |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*N) := by
  obtain ⟨v, hv, hvN⟩ := Real.exists_rat_abs_sub_le_and_den_le t hN
  have hq : 0 < (v.den : ℝ) := by exact_mod_cast v.den_pos
  have hNr : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Rat.cast_def] at hv
  have h1 : 1/(((N:ℝ)+1)*v.den) ≤ 1/(v.den : ℝ) := by
    apply one_div_le_one_div_of_le hq
    nlinarith
  have h2 := abs_le.mp (hv.trans h1)
  have hal : -(1:ℝ) ≤ (v.num:ℝ) := by
    have hh : -(1/(v.den : ℝ)) ≤ (v.num:ℝ)/v.den := by linarith [ht.1, h2.2]
    have := (le_div_iff₀ hq).mp hh
    field_simp at this
    linarith
  have hau : (v.num:ℝ) ≤ (v.den:ℝ)*H+1 := by
    have hh : (v.num:ℝ)/v.den ≤ H+1/(v.den:ℝ) := by linarith [ht.2,h2.1]
    have := (div_le_iff₀ hq).mp hh
    field_simp at this
    nlinarith
  refine ⟨v.den, Finset.mem_Icc.mpr ⟨v.den_pos,hvN⟩,v.num,
    Finset.mem_Icc.mpr ⟨by exact_mod_cast hal,Int.le_floor.mpr hau⟩,v.reduced,hv.trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- A pointwise arc estimate can be summed over the finite cover, including all ties. -/
theorem dominate_by_arcs {N : ℕ} (hN : 0 < N) {t H : ℝ} (ht : t ∈ Set.Icc 0 H)
    (F : ℝ) (w : ℕ → ℤ → ℝ) (hw : ∀ q a, 0 ≤ w q a)
    (h : ∀ q ∈ Finset.Icc 1 N, ∀ a ∈ centers q H, a.natAbs.Coprime q →
      |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*N) → F ≤ w q a) :
    F ≤ ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ centers q H, w q a := by
  obtain ⟨q,hq,a,ha,hcop,hclose⟩ := reduced_arc_cover hN ht
  exact (h q hq a ha hcop hclose).trans <| (Finset.single_le_sum (fun b _ => hw q b) ha).trans
    (Finset.single_le_sum (f := fun j => ∑ b ∈ centers j H, w j b)
      (fun j _ => Finset.sum_nonneg (fun b _ => hw j b)) hq)

end ShortStrip
end

/- ArcMass -/
section

open MeasureTheory

namespace OMA.S_mo_278904

theorem arc_mass_center_zero (N p : ℝ) (hN : 0 < N) (hp : 4 < p) :
    (∫ t : ℝ, (1 + N ^ 2 * |t|) ^ (1 - p / 2)) =
      2 / (N ^ 2 * (p / 2 - 2)) := by
  have ha : 1 - p / 2 < -1 := by linarith
  rw [integral_comp_abs (f := fun x : ℝ => (1 + N ^ 2 * x) ^ (1 - p / 2))]
  rw [integral_comp_mul_left_Ioi (a := 0) (b := N ^ 2)
    (g := fun x : ℝ => (1 + x) ^ (1 - p / 2)) (by positivity)]
  let f : ℝ → ℝ := fun x => x + 1
  have hmp : MeasurePreserving f (volume : Measure ℝ) volume := by
    refine ⟨(Homeomorph.addRight (1 : ℝ)).measurable, ?_⟩
    exact map_add_right_eq_self volume (1 : ℝ)
  have hemb : MeasurableEmbedding f :=
    (Homeomorph.addRight (1 : ℝ)).isClosedEmbedding.measurableEmbedding
  have htrans := hmp.setIntegral_preimage_emb hemb (fun x : ℝ => x ^ (1 - p / 2)) (Set.Ioi (1 : ℝ))
  have hset : f ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    simp [f, Set.mem_Ioi]
  have htrans' : (∫ x in Set.Ioi (0 : ℝ), (x + 1) ^ (1 - p / 2)) =
      ∫ x in Set.Ioi (1 : ℝ), x ^ (1 - p / 2) := by
    simpa only [hset, f] using htrans
  rw [show (fun x : ℝ => (1 + x) ^ (1 - p / 2)) =
      (fun x => (x + 1) ^ (1 - p / 2)) by funext x; rw [add_comm]]
  rw [show (N ^ 2 * 0 : ℝ) = 0 by ring, htrans',
    integral_Ioi_rpow_of_lt ha (by norm_num : (0 : ℝ) < 1)]
  simp only [smul_eq_mul, Real.one_rpow]
  rw [show (1 - p / 2 + 1 : ℝ) = -(p / 2 - 2) by ring]
  simp only [div_neg]
  field_simp

theorem arc_mass (N p center : ℝ) (hN : 0 < N) (hp : 4 < p) :
    (∫ t : ℝ, (1 + N ^ 2 * |t - center|) ^ (1 - p / 2)) =
      2 / (N ^ 2 * (p / 2 - 2)) := by
  let f : ℝ → ℝ := fun x => x + center
  have hmp : MeasurePreserving f (volume : Measure ℝ) volume := by
    refine ⟨(Homeomorph.addRight center).measurable, ?_⟩
    exact map_add_right_eq_self volume center
  have hemb : MeasurableEmbedding f :=
    (Homeomorph.addRight center).isClosedEmbedding.measurableEmbedding
  have hshift := hmp.setIntegral_preimage_emb hemb
    (fun y : ℝ => (1 + N ^ 2 * |y - center|) ^ (1 - p / 2)) Set.univ
  have hshift' : (∫ x : ℝ, (1 + N ^ 2 * |x|) ^ (1 - p / 2)) =
      ∫ x : ℝ, (1 + N ^ 2 * |x - center|) ^ (1 - p / 2) := by
    simpa [f, add_sub_cancel_right] using hshift
  rw [← hshift']
  exact arc_mass_center_zero N p hN hp

end OMA.S_mo_278904

end

/- ArcAggregation -/
section

open MeasureTheory
namespace ShortStrip

noncomputable def profile (N : ℕ) (p c t : ℝ) : ℝ :=
  (1+(N:ℝ)^2*|t-c|)^(1-p/2)

theorem profile_nonneg (N : ℕ) (p c t : ℝ) : 0 ≤ profile N p c t := by
  exact Real.rpow_nonneg (by positivity) _

theorem profile_cont (N : ℕ) (p c : ℝ) : Continuous (profile N p c) := by
  unfold profile
  apply Continuous.rpow_const _ (fun x => Or.inl (by positivity))
  fun_prop

theorem profile_interval_bound {N : ℕ} (hn : 0 < N) {p : ℝ} (hp : 4 < p) (c : ℝ)
    {H : ℝ} (hH : 0 ≤ H) :
    (∫ t in 0..H, profile N p c t) ≤ 2 / ((N:ℝ)^2 * (p/2-2)) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hm := OMA.S_mo_278904.arc_mass (N:ℝ) p c hn' hp
  change (∫ t, profile N p c t) = _ at hm
  have hi : Integrable (profile N p c) := by
    by_contra h
    rw [integral_undef h] at hm
    have hd : 0 < p/2-2 := by linarith
    have : 0 < 2 / ((N:ℝ)^2 * (p/2-2)) := by positivity
    linarith
  rw [intervalIntegral.integral_of_le hH, ← hm]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall (profile_nonneg N p c))

/-- Integrating a fixed-time rational-arc bound over a short strip. -/
theorem integrate_arcs {N : ℕ} (hn : 0 < N) {p H : ℝ} (hp : 4 < p) (hH : 0 ≤ H)
    (F : ℝ → ℝ) (hc : Continuous F) (A : ℕ → ℝ) (hA : ∀ q, 0 ≤ A q)
    (h : ∀ t ∈ Set.Icc 0 H, ∀ q ∈ Finset.Icc 1 N, ∀ a ∈ centers q H,
      a.natAbs.Coprime q → |t-(a:ℝ)/q| ≤ 1/((q:ℝ)*N) →
      F t ≤ A q * profile N p ((a:ℝ)/q) t) :
    (∫ t in 0..H, F t) ≤ (2/((N:ℝ)^2*(p/2-2))) *
      ∑ q ∈ Finset.Icc 1 N, (q*H+3) * A q := by
  let Q := Finset.Icc 1 N
  let m := 2/((N:ℝ)^2*(p/2-2))
  have hm : 0 ≤ m := by
    have hd : 0 ≤ p/2-2 := by linarith
    exact div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hd)
  let w := fun (q : ℕ) (a : ℤ) (t : ℝ) => A q * profile N p ((a:ℝ)/q) t
  have wc (q a) : Continuous (w q a) := continuous_const.mul (profile_cont N p _)
  have wsc (q) : Continuous (fun t => ∑ a ∈ centers q H, w q a t) :=
    continuous_finsetSum _ (fun a _ => wc q a)
  have hmaj (t) (ht : t ∈ Set.Icc 0 H) :
      F t ≤ ∑ q ∈ Q, ∑ a ∈ centers q H, w q a t :=
    dominate_by_arcs hn ht (F t) _ (fun q a => mul_nonneg (hA q) (profile_nonneg ..)) (h t ht)
  have per (q : ℕ) : (∫ t in 0..H, ∑ a ∈ centers q H, w q a t) ≤ m * ((q:ℝ)*H+3) * A q := by
    rw [intervalIntegral.integral_finsetSum (fun a _ => (wc q a).intervalIntegrable _ _)]
    calc
      _ ≤ ∑ _a ∈ centers q H, A q * m := by
        apply Finset.sum_le_sum
        intro a _
        unfold w
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (profile_interval_bound hn hp _ hH) (hA q)
      _ = (centers q H).card * (A q * m) := by simp
      _ ≤ ((q:ℝ)*H+3) * (A q * m) := mul_le_mul_of_nonneg_right (centers_card q hH) (mul_nonneg (hA q) hm)
      _ = _ := by ring
  calc
    _ ≤ ∫ t in 0..H, ∑ q ∈ Q, ∑ a ∈ centers q H, w q a t :=
      intervalIntegral.integral_mono_on hH (hc.intervalIntegrable _ _)
        ((continuous_finsetSum Q (fun q _ => wsc q)).intervalIntegrable _ _) hmaj
    _ = ∑ q ∈ Q, ∫ t in 0..H, ∑ a ∈ centers q H, w q a t :=
      intervalIntegral.integral_finsetSum (fun q _ => (wsc q).intervalIntegrable _ _)
    _ ≤ ∑ q ∈ Q, m * ((q:ℝ)*H+3) * A q := Finset.sum_le_sum (fun q _ => per q)
    _ = _ := by simp only [Finset.mul_sum, mul_assoc, m, Q]

end ShortStrip
end

/- Normalization -/
section

namespace OMA.S_mo_278904

noncomputable def timeSlice (N : ℕ) (p t : ℝ) : ℝ :=
  ∫ x in 0..2*Real.pi, ‖weylSum N x (2*Real.pi*t)‖ ^ p

theorem continuous_timeSlice (N : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (timeSlice N p) :=
  (continuous_slice N p hp).comp (continuous_const.mul continuous_id)

theorem moment_normalized (N : ℕ) (p r : ℝ) (hp : 0 ≤ p) :
    moment p r N = (2*Real.pi) * ∫ t in 0..((N:ℝ)^(r-2)/(2*Real.pi)), timeSlice N p t := by
  rw [moment_swap N p r hp]
  let T := 2*Real.pi
  have hT : T ≠ 0 := by dsimp [T]; positivity
  let F := fun y : ℝ => ∫ x in 0..2*Real.pi, ‖weylSum N x y‖ ^ p
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := (0:ℝ)) (b := (N:ℝ)^(r-2)/T) F T
  have hdiv : T * ((N:ℝ)^(r-2)/T) = (N:ℝ)^(r-2) := by field_simp
  change (∫ y in 0..(N:ℝ)^(r-2), F y) = T * ∫ t in 0..((N:ℝ)^(r-2)/T), F (T*t)
  simpa only [smul_eq_mul, mul_zero, hdiv] using h.symm

end OMA.S_mo_278904
end

/- Denominators -/
section

namespace ShortStrip

/-- The endpoint denominator sum is bounded by the harmonic logarithm. -/
theorem endpoint_inverse_sum (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹) ≤ 1 + Real.log N := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    (harmonic_le_one_add_log N)

/-- The p=6 first denominator sum is uniformly bounded by telescoping. -/
theorem endpoint_square_sum (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, ((q : ℝ) ^ 2)⁻¹) ≤ 2 := by
  by_cases hN : N = 0
  · simp [hN]
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have ht := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := N) (by decide) hN1
  have hrw : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hrw, Finset.sum_insert]
  · norm_num at ht ⊢
    nlinarith [inv_nonneg.mpr (show (0 : ℝ) ≤ N by positivity)]
  · simp

/-- For every exponent strictly between -1 and 0, the partial power sum has
    the expected power growth. The constant is explicit and depends on the exponent. -/
theorem negative_power_sum_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-s)) ≤
      (1 + 1 / (1 - s)) * (N : ℝ) ^ (1 - s) := by
  by_cases hN : N = 0
  · simp [hN, Real.zero_rpow (by linarith : 1 - s ≠ 0)]
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (↑(1 : ℕ)) (↑N)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono (by
      intro x hx
      exact lt_of_lt_of_le (by norm_num) hx.1)
  have hsum :
      (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-s)) =
      1 + ∑ q ∈ Finset.Ioc 1 N, (q : ℝ) ^ (-s) := by
    have hset : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hset, Finset.sum_insert]
    · simp [Real.one_rpow]
    · simp
  rw [hsum]
  have hi := hanti.sum_le_integral_Ico (a := (1 : ℕ)) (b := N) hN1
  have hshift : (∑ q ∈ Finset.Ioc 1 N, (q : ℝ) ^ (-s)) =
      ∑ q ∈ Finset.Ico 1 N, ((q + 1 : ℕ) : ℝ) ^ (-s) := by
    have hset : Finset.Ioc 1 N = Finset.Ico 2 (N + 1) := by
      ext q
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hset, ← Finset.sum_Ico_add' (fun q : ℕ => (q : ℝ) ^ (-s)) 1 N 1]
  have hexp : -s ≠ -1 := by linarith
  have hint := integral_rpow (a := (1 : ℝ)) (b := (N : ℝ)) (Or.inl (by linarith : -1 < -s))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
  have hrpowN : 1 ≤ (N : ℝ) ^ (1 - s) := by
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by linarith)
  calc
    1 + ∑ q ∈ Finset.Ioc 1 N, (q : ℝ) ^ (-s)
        ≤ 1 + ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-s) := by
          rw [hshift]
          simpa [add_comm] using add_le_add_left hi 1
    _ = 1 + (((N : ℝ) ^ (1 - s) - 1) / (1 - s)) := by
      rw [hint, show -s + 1 = 1 - s by ring, Real.one_rpow]
    _ ≤ (1 + 1 / (1 - s)) * (N : ℝ) ^ (1 - s) := by
      have hd : 0 < 1 - s := by linarith
      field_simp [ne_of_gt hd]
      nlinarith [hrpowN]

/-- The range 4<p<6 is exactly the negative-power sum with s=p/2-2. -/
theorem interior_denominator_sum_bound {p : ℝ} (hp4 : 4 < p) (hp6 : p < 6) (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (2 - p / 2)) ≤
      (1 + 1 / (3 - p / 2)) * (N : ℝ) ^ (3 - p / 2) := by
  have hs0 : 0 < p / 2 - 2 := by linarith
  have hs1 : p / 2 - 2 < 1 := by linarith
  have h := negative_power_sum_bound hs0 hs1 N
  convert h using 1 <;> congr 2 <;> ring

/-- A convergent power sum is bounded by its complete series independently of the cutoff. -/
theorem summable_power_sum_bound {s : ℝ} (hs : 1 < s) (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-s)) ≤
      ∑' q : ℕ, (q : ℝ) ^ (-s) := by
  have hsum : Summable (fun q : ℕ => (q : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact hsum.sum_le_tsum (Finset.Icc 1 N) (by
    intro q hq
    exact Real.rpow_nonneg (by positivity) _)

/-- The first arc denominator sum is uniformly bounded for every p>4. -/
theorem first_denominator_sum_bound {p : ℝ} (hp4 : 4 < p) (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (1 - p / 2)) ≤
      ∑' q : ℕ, (q : ℝ) ^ (1 - p / 2) := by
  have hs : 1 < p / 2 - 1 := by linarith
  convert summable_power_sum_bound hs N using 1 <;> congr 2 <;> ring

/-- Algebraic aggregation of the arc sums for 4<p<6. -/
theorem interior_arc_aggregation {p r : ℝ} (hp4 : 4 < p) (hp6 : p < 6)
    (hr : r < 2) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (p - 3) *
      ((∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (1 - p / 2)) +
        (N : ℝ) ^ (r - 2) *
          (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (2 - p / 2))) ≤
      (∑' q : ℕ, (q : ℝ) ^ (1 - p / 2)) * (N : ℝ) ^ (p - 3) +
        (1 + 1 / (3 - p / 2)) * (N : ℝ) ^ (p / 2 + r - 2) := by
  have hfirst := first_denominator_sum_bound hp4 N
  have hsecond := interior_denominator_sum_bound hp4 hp6 N
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNpow : 0 ≤ (N : ℝ) ^ (p - 3) := Real.rpow_nonneg (by positivity) _
  have hStrip : 0 ≤ (N : ℝ) ^ (r - 2) := Real.rpow_nonneg (by positivity) _
  have hsecondTerm :
      (N : ℝ) ^ (p - 3) * ((N : ℝ) ^ (r - 2) *
        ((1 + 1 / (3 - p / 2)) * (N : ℝ) ^ (3 - p / 2))) =
      (1 + 1 / (3 - p / 2)) * (N : ℝ) ^ (p / 2 + r - 2) := by
    calc
      _ = (1 + 1 / (3 - p / 2)) *
          (((N : ℝ) ^ (p - 3) * (N : ℝ) ^ (r - 2)) *
            (N : ℝ) ^ (3 - p / 2)) := by ring
      _ = (1 + 1 / (3 - p / 2)) *
          ((N : ℝ) ^ (p - 3 + (r - 2)) * (N : ℝ) ^ (3 - p / 2)) := by
            rw [← Real.rpow_add hNpos]
      _ = (1 + 1 / (3 - p / 2)) * (N : ℝ) ^ (p / 2 + r - 2) := by
            rw [← Real.rpow_add hNpos]
            congr 1 <;> ring
  calc
    _ ≤ (N : ℝ) ^ (p - 3) *
        ((∑' q : ℕ, (q : ℝ) ^ (1 - p / 2)) +
          (N : ℝ) ^ (r - 2) *
            ((1 + 1 / (3 - p / 2)) * (N : ℝ) ^ (3 - p / 2))) := by
      apply mul_le_mul_of_nonneg_left _ hNpow
      exact add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hStrip)
    _ = (∑' q : ℕ, (q : ℝ) ^ (1 - p / 2)) * (N : ℝ) ^ (p - 3) +
        (N : ℝ) ^ (p - 3) * ((N : ℝ) ^ (r - 2) *
          ((1 + 1 / (3 - p / 2)) * (N : ℝ) ^ (3 - p / 2))) := by ring
    _ = _ := by rw [hsecondTerm]

/-- Uniform endpoint logarithm absorption, used for the p=6 arc sum. -/
theorem endpoint_log_absorb {x r : ℝ} (hx : 0 < x) (hr : r < 2) :
    x ^ (r - 2) * Real.log x ≤ 1 / (2 - r) := by
  have hd : 0 < 2 - r := sub_pos.mpr hr
  have h := Real.log_le_rpow_div hx.le hd
  calc
    x ^ (r - 2) * Real.log x ≤ x ^ (r - 2) * (x ^ (2 - r) / (2 - r)) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le _)
    _ = 1 / (2 - r) := by
      rw [← mul_div_assoc, ← Real.rpow_add hx, sub_add_sub_cancel, sub_self, Real.rpow_zero]

/-- Endpoint arc aggregation: the logarithmic harmonic factor is absorbed by r<2. -/
theorem endpoint_arc_aggregation {r : ℝ} (hr : r < 2) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ 3 *
      ((∑ q ∈ Finset.Icc 1 N, ((q : ℝ) ^ 2)⁻¹) +
        (N : ℝ) ^ (r - 2) *
          (∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹)) ≤
      (3 + 1 / (2 - r)) * (N : ℝ) ^ 3 := by
  have hsecond := endpoint_inverse_sum N
  have hsq := endpoint_square_sum N
  have hsuminv := hsecond
  have hlog := endpoint_log_absorb (x := (N : ℝ)) (by exact_mod_cast Nat.zero_lt_of_lt hN) hr
  have hNpow : 0 ≤ (N : ℝ) ^ 3 := by positivity
  have hstrip : 0 ≤ (N : ℝ) ^ (r - 2) := Real.rpow_nonneg (by positivity) _
  have hstriple : (N : ℝ) ^ (r - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
  have hlogN : Real.log (N : ℝ) = Real.log N := rfl
  have hterm : (N : ℝ) ^ (r - 2) * (1 + Real.log (N : ℝ)) ≤ 1 + 1 / (2 - r) := by
    rw [← hlogN]
    calc
      _ = (N : ℝ) ^ (r - 2) + (N : ℝ) ^ (r - 2) * Real.log N := by ring
      _ ≤ 1 + 1 / (2 - r) := add_le_add hstriple hlog
  have hinside :
      (∑ q ∈ Finset.Icc 1 N, ((q : ℝ) ^ 2)⁻¹) +
        (N : ℝ) ^ (r - 2) * (∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹) ≤
      3 + 1 / (2 - r) := by
    calc
      _ ≤ 2 + (N : ℝ) ^ (r - 2) * (1 + Real.log N) := by
        gcongr
      _ ≤ _ := by linarith [hterm]
  calc
    _ ≤ (N : ℝ) ^ 3 * (3 + 1 / (2 - r)) := mul_le_mul_of_nonneg_left hinside hNpow
    _ = (3 + 1 / (2 - r)) * (N : ℝ) ^ 3 := by ring

/-- Exact normalization of the weighted arc sum used after integrating in the
    approximation parameter. -/
theorem integrate_arcs_factorization {p r : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hp : 4 < p) :
    (2 / ((N : ℝ) ^ 2 * (p / 2 - 2))) *
      (∑ q ∈ Finset.Icc 1 N,
        ((q : ℝ) * ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) + 3) *
          ((N : ℝ) ^ (p - 1) * (q : ℝ) ^ (1 - p / 2))) =
      (2 / (p / 2 - 2)) * (N : ℝ) ^ (p - 3) *
        (3 * (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (1 - p / 2)) +
          ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) *
            (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (2 - p / 2))) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hd : 0 < p / 2 - 2 := by linarith
  have hsum :
      (∑ q ∈ Finset.Icc 1 N,
        ((q : ℝ) * ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) + 3) *
          ((N : ℝ) ^ (p - 1) * (q : ℝ) ^ (1 - p / 2))) =
      3 * (N : ℝ) ^ (p - 1) *
          (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (1 - p / 2)) +
        ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) * (N : ℝ) ^ (p - 1) *
          (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (2 - p / 2)) := by
    calc
      _ = ∑ q ∈ Finset.Icc 1 N,
          (3 * (N : ℝ) ^ (p - 1) * (q : ℝ) ^ (1 - p / 2) +
            ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) * (N : ℝ) ^ (p - 1) *
              (q : ℝ) ^ (2 - p / 2)) := by
            apply Finset.sum_congr rfl
            intro q hq
            have hqpos : 0 < (q : ℝ) := by
              have := (Finset.mem_Icc.mp hq).1
              exact_mod_cast this
            have hterm : (q : ℝ) * (q : ℝ) ^ (1 - p / 2) =
                (q : ℝ) ^ (2 - p / 2) := by
              calc
                _ = (q : ℝ) ^ 1 * (q : ℝ) ^ (1 - p / 2) := by rw [Real.rpow_one]
                _ = (q : ℝ) ^ (1 + (1 - p / 2)) := (Real.rpow_add hqpos _ _).symm
                _ = _ := by congr 1 <;> ring
            calc
              _ = (q : ℝ) * ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) *
                    ((N : ℝ) ^ (p - 1) * (q : ℝ) ^ (1 - p / 2)) +
                  3 * ((N : ℝ) ^ (p - 1) * (q : ℝ) ^ (1 - p / 2)) := by ring
              _ = ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) * (N : ℝ) ^ (p - 1) *
                    ((q : ℝ) * (q : ℝ) ^ (1 - p / 2)) +
                  3 * (N : ℝ) ^ (p - 1) * (q : ℝ) ^ (1 - p / 2) := by ring
              _ = _ := by rw [hterm]; ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpow : (N : ℝ) ^ (p - 3) * (N : ℝ) ^ 2 = (N : ℝ) ^ (p - 1) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]
    congr 1 <;> ring
  have hnorm : (2 / ((N : ℝ) ^ 2 * (p / 2 - 2))) * (N : ℝ) ^ (p - 1) =
      (2 / (p / 2 - 2)) * (N : ℝ) ^ (p - 3) := by
    rw [← hpow]
    field_simp [ne_of_gt hd, ne_of_gt hNpos]
  calc
    _ = (2 / ((N : ℝ) ^ 2 * (p / 2 - 2))) *
        (3 * (N : ℝ) ^ (p - 1) *
            (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (1 - p / 2)) +
          ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) * (N : ℝ) ^ (p - 1) *
            (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (2 - p / 2))) := by rw [hsum]
    _ = ((2 / ((N : ℝ) ^ 2 * (p / 2 - 2))) * (N : ℝ) ^ (p - 1)) *
        (3 * (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (1 - p / 2)) +
          ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) *
            (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (2 - p / 2))) := by ring
    _ = _ := by rw [hnorm]

/-- The precise weighted arc sum is bounded by a constant multiple of the OMA
    scale for all 4<p≤6 and 1<r<2. -/
theorem integrate_arcs_scale_bound {p r : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (hp4 : 4 < p) (hp6 : p ≤ 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (2 / ((N : ℝ) ^ 2 * (p / 2 - 2))) *
        (∑ q ∈ Finset.Icc 1 N,
          ((q : ℝ) * ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) + 3) *
            ((N : ℝ) ^ (p - 1) * (q : ℝ) ^ (1 - p / 2))) ≤
        C * OMA.S_mo_278904.scale p r N := by
  have hpden : 0 < p / 2 - 2 := by linarith
  have hApos : 0 < 2 / (p / 2 - 2) := by positivity
  have hpi : 0 ≤ 1 / (2 * Real.pi) ∧ 1 / (2 * Real.pi) ≤ 1 := by
    constructor
    · positivity
    · have hden : 1 ≤ 2 * Real.pi := by nlinarith [Real.two_le_pi]
      simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden)
  by_cases hp6strict : p < 6
  · let T : ℝ := ∑' q : ℕ, (q : ℝ) ^ (1 - p / 2)
    let D : ℝ := 1 + 1 / (3 - p / 2)
    let A : ℝ := 2 / (p / 2 - 2)
    refine ⟨3 * A * (T + D), ?_, ?_⟩
    · have hTnonneg : 0 ≤ T := by
        dsimp [T]
        exact tsum_nonneg (fun q => Real.rpow_nonneg (by positivity) _)
      have hDpos : 0 < D := by
        dsimp [D]
        have hden : 0 < 3 - p / 2 := by linarith
        positivity
      have hApos' : 0 < A := by dsimp [A]; exact hApos
      positivity
    · intro N hN
      let U : ℝ := ∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (1 - p / 2)
      let V : ℝ := ∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (2 - p / 2)
      have hagg := interior_arc_aggregation hp4 hp6strict hr2 hN
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
      have hfactor := integrate_arcs_factorization (r := r) hN hp4
      have hU : U ≤ T := by dsimp [U, T]; exact first_denominator_sum_bound hp4 N
      have hV : V ≤ D * (N : ℝ) ^ (3 - p / 2) := by
        dsimp [V, D]
        exact interior_denominator_sum_bound hp4 hp6strict N
      have hUpos : 0 ≤ U := by dsimp [U]; positivity
      have hVpos : 0 ≤ V := by dsimp [V]; positivity
      have hstrip : 0 ≤ (N : ℝ) ^ (r - 2) := Real.rpow_nonneg (by positivity) _
      have hweight : 3 * U + ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) * V ≤
          3 * (U + (N : ℝ) ^ (r - 2) * V) := by
        have hcstrip : (N : ℝ) ^ (r - 2) / (2 * Real.pi) ≤ (N : ℝ) ^ (r - 2) := by
          calc
            _ = (N : ℝ) ^ (r - 2) * (1 / (2 * Real.pi)) := by ring
            _ ≤ (N : ℝ) ^ (r - 2) * 1 := mul_le_mul_of_nonneg_left hpi.2 hstrip
            _ = _ := by ring
        have hmul := mul_le_mul_of_nonneg_right hcstrip hVpos
        nlinarith [hmul]
      have hagg' : (N : ℝ) ^ (p - 3) * (U + (N : ℝ) ^ (r - 2) * V) ≤
          T * (N : ℝ) ^ (p - 3) + D * (N : ℝ) ^ (p / 2 + r - 2) := by
        simpa [U, V, T, D] using hagg
      have hTpos : 0 ≤ T := by dsimp [T]; positivity
      have hDpos : 0 ≤ D := by
        dsimp [D]
        have hden : 0 < 3 - p / 2 := by linarith
        positivity
      have hpow1 : 0 ≤ (N : ℝ) ^ (p - 3) := by positivity
      have hpow2 : 0 ≤ (N : ℝ) ^ (p / 2 + r - 2) := by positivity
      have haggscale : T * (N : ℝ) ^ (p - 3) + D * (N : ℝ) ^ (p / 2 + r - 2) ≤
          (T + D) * OMA.S_mo_278904.scale p r N := by
        rw [OMA.S_mo_278904.scale]
        nlinarith [mul_nonneg hTpos hpow2, mul_nonneg hDpos hpow1,
          mul_nonneg hDpos hpow2]
      have hpositive : 0 ≤ (2 / (p / 2 - 2)) * (N : ℝ) ^ (p - 3) := by positivity
      calc
        _ = A * (N : ℝ) ^ (p - 3) * (3 * U +
              ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) * V) := by
            dsimp [A, U, V]
            rw [hfactor]
        _ ≤ A * (N : ℝ) ^ (p - 3) * (3 * (U + (N : ℝ) ^ (r - 2) * V)) :=
            mul_le_mul_of_nonneg_left hweight (by positivity)
        _ = 3 * A * ((N : ℝ) ^ (p - 3) *
              (U + (N : ℝ) ^ (r - 2) * V)) := by ring
        _ ≤ 3 * A * (T * (N : ℝ) ^ (p - 3) + D * (N : ℝ) ^ (p / 2 + r - 2)) :=
            mul_le_mul_of_nonneg_left hagg' (by positivity)
        _ ≤ 3 * A * ((T + D) * OMA.S_mo_278904.scale p r N) :=
            mul_le_mul_of_nonneg_left haggscale (by positivity)
        _ = (3 * A * (T + D)) * OMA.S_mo_278904.scale p r N := by ring
  · have hp6eq : p = 6 := by linarith
    let A : ℝ := 2 / (p / 2 - 2)
    let D : ℝ := 3 + 1 / (2 - r)
    refine ⟨3 * A * D, ?_, ?_⟩
    · have hden : 0 < 2 - r := by linarith
      have hApos' : 0 < A := by dsimp [A]; positivity
      have hDpos : 0 < D := by dsimp [D]; positivity
      positivity
    · intro N hN
      let U : ℝ := ∑ q ∈ Finset.Icc 1 N, ((q : ℝ) ^ 2)⁻¹
      let V : ℝ := ∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
      have hfactor := integrate_arcs_factorization (r := r) hN hp4
      have hsum1 : (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ ((1 : ℝ) - (6 : ℝ) / 2)) = U := by
        dsimp [U]
        rw [show (1 : ℝ) - (6 : ℝ) / 2 = (-2 : ℝ) by norm_num]
        apply Finset.sum_congr rfl
        intro q hq
        have hneg : (q : ℝ) ^ (-2 : ℝ) = ((q : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
        have hcast := congrArg (fun x : ℝ => x⁻¹) (Real.rpow_natCast (q : ℝ) 2)
        exact hneg.trans hcast
      have hsum2 : (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ ((2 : ℝ) - (6 : ℝ) / 2)) = V := by
        dsimp [V]
        rw [show (2 : ℝ) - (6 : ℝ) / 2 = (-1 : ℝ) by norm_num]
        apply Finset.sum_congr rfl
        intro q hq
        rw [Real.rpow_neg_one]
      have hsq : U ≤ 2 := by dsimp [U]; exact endpoint_square_sum N
      have hharm : V ≤ 1 + Real.log N := by dsimp [V]; exact endpoint_inverse_sum N
      have hagg := endpoint_arc_aggregation hr2 hN
      have hstrip : 0 ≤ (N : ℝ) ^ (r - 2) := Real.rpow_nonneg (by positivity) _
      have hweight : 3 * U + ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) * V ≤
          3 * (U + (N : ℝ) ^ (r - 2) * V) := by
        have hVpos : 0 ≤ V := by dsimp [V]; positivity
        have hcstrip : (N : ℝ) ^ (r - 2) / (2 * Real.pi) ≤ (N : ℝ) ^ (r - 2) := by
          calc
            _ = (N : ℝ) ^ (r - 2) * (1 / (2 * Real.pi)) := by ring
            _ ≤ (N : ℝ) ^ (r - 2) * 1 := mul_le_mul_of_nonneg_left hpi.2 hstrip
            _ = _ := by ring
        have hmul := mul_le_mul_of_nonneg_right hcstrip hVpos
        nlinarith [hmul]
      have hN3pos : 0 ≤ (N : ℝ) ^ 3 := by positivity
      have hagg' : (N : ℝ) ^ 3 * (U + (N : ℝ) ^ (r - 2) * V) ≤ D * (N : ℝ) ^ 3 := by
        dsimp [U, V, D]
        exact hagg
      have hscale : (N : ℝ) ^ 3 ≤ OMA.S_mo_278904.scale 6 r N := by
        rw [OMA.S_mo_278904.scale]
        have hpw : (6 : ℝ) / 2 + r - 2 = r + 1 := by ring
        rw [hpw]
        have hpos : 0 ≤ (N : ℝ) ^ (r + 1) := Real.rpow_nonneg (by positivity) _
        norm_num
        exact hpos
      have hcoeffN : (2 / ((6 : ℝ) / 2 - 2)) * (N : ℝ) ^ ((6 : ℝ) - 3) =
          A * (N : ℝ) ^ 3 := by
        dsimp [A]
        rw [hp6eq]
        norm_num
      calc
        _ = A * (N : ℝ) ^ 3 * (3 * U +
              ((N : ℝ) ^ (r - 2) / (2 * Real.pi)) * V) := by
            rw [hfactor, hp6eq, hsum1, hsum2, hcoeffN]
        _ ≤ A * (N : ℝ) ^ 3 * (3 * (U + (N : ℝ) ^ (r - 2) * V)) :=
            mul_le_mul_of_nonneg_left hweight (by positivity)
        _ = 3 * A * ((N : ℝ) ^ 3 *
              (U + (N : ℝ) ^ (r - 2) * V)) := by ring
        _ ≤ 3 * A * (D * (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hagg' (by positivity)
        _ = (3 * A * D) * (N : ℝ) ^ 3 := by ring
        _ ≤ (3 * A * D) * OMA.S_mo_278904.scale p r N := by
            rw [hp6eq]
            have hpos : 0 ≤ 3 * A * D := by positivity
            exact mul_le_mul_of_nonneg_left hscale hpos

end ShortStrip
end

/- ConditionalSharp -/
section

open ShortStrip
namespace OMA.S_mo_278904

/-- The remaining analytic input, explicitly quantified uniformly in the modulus and N. -/
def FixedTimeBound (p : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ (t : ℝ) (q : ℕ), q ∈ Finset.Icc 1 N →
    ∀ a : ℤ, a.natAbs.Coprime q → |t-(a:ℝ)/q| ≤ 1/((q:ℝ)*N) →
      timeSlice N p t ≤ K * ((N:ℝ)^(p-1)*(q:ℝ)^(1-p/2)) * profile N p ((a:ℝ)/q) t

theorem sharp_of_fixed_time {p r : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (hp4 : 4 < p) (hp6 : p ≤ 6) (h : FixedTimeBound p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * scale p r N ≤ moment p r N ∧ moment p r N ≤ C * scale p r N := by
  obtain ⟨K, hK, hk⟩ := h
  obtain ⟨D, hD, hd⟩ := integrate_arcs_scale_bound hr1 hr2 hp4 hp6
  obtain ⟨c, hc, hl⟩ := exact_lower (by linarith : 2 ≤ p) hr1
  refine ⟨c, (2*Real.pi)*(K*D), hc, by positivity, 1, ?_⟩
  intro N hn
  refine ⟨hl N hn, ?_⟩
  let H : ℝ := (N:ℝ)^(r-2)/(2*Real.pi)
  let B := fun (q : ℕ) => (N:ℝ)^(p-1)*(q:ℝ)^(1-p/2)
  let m : ℝ := 2/((N:ℝ)^2*(p/2-2))
  have hi := integrate_arcs (N := N) (by omega) hp4 (show 0 ≤ H by dsimp [H]; positivity)
    (timeSlice N p) (continuous_timeSlice N (by linarith))
    (fun q => K * B q) (fun q => by dsimp [B]; positivity)
    (fun t _ q hq a _ ha hb => hk N hn t q hq a ha hb)
  have he : (∑ q ∈ Finset.Icc 1 N, ((q:ℝ)*H+3)*(K*B q)) =
      K*∑ q ∈ Finset.Icc 1 N, ((q:ℝ)*H+3)*B q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  change (∫ t in 0..H, timeSlice N p t) ≤ m*_ at hi
  rw [he, mul_left_comm] at hi
  have hu := hi.trans (mul_le_mul_of_nonneg_left (hd N hn) hK.le)
  rw [moment_normalized N p r (by linarith)]
  calc
    _ ≤ (2*Real.pi)*(K*(D*scale p r N)) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

end OMA.S_mo_278904
end

/- SliceScaling -/
section

open ShortStrip MeasureTheory
namespace OMA.S_mo_278904

theorem threshold_scaling {N q B : ℝ} (hn : 0<N) (hq : 0<q) (hb : 0<B)
    (p s : ℝ) :
    (N*q^(-(1/2):ℝ)*B^(-(1/2):ℝ))^(p-s) *
      (N^(s-1)*q^(1-s/2)*B^(1-s/2)) = N^(p-1)*q^(1-p/2)*B^(1-p/2) := by
  have hq' := Real.rpow_pos_of_pos hq (-(1/2):ℝ)
  have hb' := Real.rpow_pos_of_pos hb (-(1/2):ℝ)
  rw [Real.mul_rpow (mul_pos hn hq').le hb'.le,Real.mul_rpow hn.le hq'.le,
      ←Real.rpow_mul hq.le,←Real.rpow_mul hb.le]
  calc
    _ = (N^(p-s)*N^(s-1)) * (q^(-(1/2)*(p-s))*q^(1-s/2)) *
      (B^(-(1/2)*(p-s))*B^(1-s/2)) := by ring
    _ = _ := by
      rw [←Real.rpow_add hn,←Real.rpow_add hq,←Real.rpow_add hb]
      rw [show p-s+(s-1)=p-1 by ring,show -(1/2)*(p-s)+(1-s/2)=1-p/2 by ring]

theorem fixed_time_from_threshold {p : ℝ} (hp : 4<p) (h4 : FixedTimeBound 4) (h6 : FixedTimeBound 6)
    (hpoint : ∀ M x : ℝ, 0 < M → 0 ≤ x →
      x^p ≤ M^(p-4)*x^(4:ℝ)+M^(p-6)*x^(6:ℝ)) : FixedTimeBound p := by
  obtain ⟨K,hK,four⟩ := h4
  obtain ⟨D,hD,six⟩ := h6
  refine ⟨K+D,add_pos hK hD,?_⟩
  intro N hn t q hq a hc harc
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hQ : 0 < (q:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
  let B := 1+(N:ℝ)^2*|t-(a:ℝ)/q|
  have hB : 0 < B := by dsimp [B]; positivity
  let M := (N:ℝ)*(q:ℝ)^(-(1/2):ℝ)*B^(-(1/2):ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  let F := fun x : ℝ => ‖weylSum N x (2*Real.pi*t)‖
  have hF : Continuous F := ((continuous_weyl N).comp (continuous_id.prodMk continuous_const)).norm
  let T := 2*Real.pi
  have hI (s : ℝ) (hs : 0 ≤ s) : IntervalIntegrable (fun x => F x^s) volume 0 T :=
    (hF.rpow_const (fun _ => Or.inr hs)).intervalIntegrable _ _
  have hI4 := (hI 4 (by norm_num)).const_mul (M^(p-4))
  have hI6 := (hI 6 (by norm_num)).const_mul (M^(p-6))
  have hmono := intervalIntegral.integral_mono_on (by dsimp [T]; positivity : 0 ≤ T)
    (hI p (by linarith)) (hI4.add hI6) (fun x _ => hpoint M (F x) hM (norm_nonneg _))
  change (∫ x in 0..T, F x^p) ≤ ∫ x in 0..T, M^(p-4)*F x^(4:ℝ)+M^(p-6)*F x^(6:ℝ) at hmono
  rw [intervalIntegral.integral_add hI4 hI6,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
  let W := fun s : ℝ => (N:ℝ)^(s-1)*(q:ℝ)^(1-s/2)*B^(1-s/2)
  have bound (s V : ℝ) (hs : timeSlice N s t ≤ V*((N:ℝ)^(s-1)*(q:ℝ)^(1-s/2))*profile N s ((a:ℝ)/q) t) :
      M^(p-s)*(∫ x in 0..T, F x^s) ≤ V*W p := by
    have h' : (∫ x in 0..T, F x^s) ≤ V*W s := by simpa only [timeSlice,F,T,W,B,profile,mul_assoc] using hs
    calc
      _ ≤ M^(p-s)*(V*W s) := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hM.le _)
      _ = V*(M^(p-s)*W s) := by ring
      _ = V*W p := congrArg (V * ·) (threshold_scaling hN hQ hB p s)
  have hu := hmono.trans (add_le_add (bound 4 K (four N hn t q hq a hc harc))
    (bound 6 D (six N hn t q hq a hc harc)))
  rw [←add_mul] at hu
  simpa only [timeSlice,F,T,W,B,profile,mul_assoc] using hu

end OMA.S_mo_278904
end

/- GaussianLattice -/
section

open Real HurwitzKernelBounds
namespace ShortStrip

/-- All translated Gaussian lattice tails, uniformly in the real translate. -/
theorem lattice_gaussian_uniform (u t d : ℝ) (hd : 0 < d) (ht : d ≤ t) :
    ∑' m : ℤ, Real.exp (-Real.pi * ((m:ℝ)+u)^2 * t) ≤
      2 / (1 - Real.exp (-Real.pi*d)) := by
  have ht' : 0 < t := hd.trans_le ht
  let a := Int.fract u
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have shift : (∑' m : ℤ, Real.exp (-Real.pi * ((m:ℝ)+u)^2 * t)) =
      ∑' m : ℤ, f_int 0 a t m := by
    calc
      _ = ∑' m : ℤ, f_int 0 a t (m+⌊u⌋) := by
        apply tsum_congr
        intro m
        unfold f_int
        rw [pow_zero, one_mul, Int.cast_add]
        have hr : (m:ℝ)+u = (m:ℝ)+(⌊u⌋:ℝ)+a := by
          change (m:ℝ)+u = (m:ℝ)+(⌊u⌋:ℝ)+(u-(⌊u⌋:ℝ))
          ring
        rw [← hr]
      _ = _ := (Equiv.addRight ⌊u⌋).tsum_eq _
  rw [shift]
  change F_int 0 (a : UnitAddCircle) t ≤ _
  rw [F_int_eq_of_mem_Icc 0 ha ht']
  have per (b : ℝ) (hb : 0 ≤ b) : F_nat 0 b t ≤ 1/(1-Real.exp (-Real.pi*d)) := by
    have hden : 0 < 1 - Real.exp (-Real.pi*d) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    have hdt : Real.exp (-Real.pi*t) ≤ Real.exp (-Real.pi*d) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith [Real.pi_pos]))
    have hnum : Real.exp (-Real.pi*b^2*t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg b)) ht'.le])
    exact (le_abs_self _).trans ((F_nat_zero_le hb ht').trans
      (div_le_div₀ (by norm_num) hnum hden (by linarith)))
  exact (add_le_add (per a ha.1) (per (1-a) (sub_nonneg.mpr ha.2))).trans_eq (by ring)

end ShortStrip
end

/- ThetaKernel -/
section

open Complex
namespace ShortStrip

/-- The smoothed Fourier kernel, with the negative sign convention in the linear phase. -/
noncomputable def theta (A : ℂ) (v : ℝ) : ℂ := ∑' n : ℤ, Complex.exp
    (-Real.pi * A * n^2 + 2 * Real.pi * (-Complex.I * v) * n)

private theorem transform (A : ℂ) (v : ℝ) (ha : 0 < A.re) :
    theta A v = (1 / A^(1/2:ℂ)) * ∑' n : ℤ, Complex.exp (-Real.pi/A * ((n:ℂ)+v)^2) := by
  unfold theta
  rw [Complex.tsum_exp_neg_quadratic ha]
  simp only [← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private def joinResidues (q : ℕ) [NeZero q] : Fin q × ℤ ≃ ℤ :=
  (Equiv.prodComm (Fin q) ℤ).trans (Int.divModEquiv q).symm

private theorem join_apply {q : ℕ} [NeZero q] (k : Fin q) (n : ℤ) :
    joinResidues q (k,n) = n*q + (k:ℕ) := rfl

/-- Complete finite superposition of shifted Gaussian theta kernels. Bounds
all dual modes at once, with constants uniform in the shift and denominator. -/
theorem theta_train {q : ℕ} [NeZero q] (A : ℂ) (u : ℝ) (w : Fin q → ℂ)
    (W d : ℝ) (hW : ∀ k, ‖w k‖ ≤ W) (hd : 0 < d)
    (hwidth : d ≤ A⁻¹.re / (q:ℝ)^2) (ha : 0 < A.re) :
    ‖∑ k, w k * theta A (u + (k:ℕ)/q)‖ ≤
      W * ‖1 / A^(1/2:ℂ)‖ * (2 / (1 - Real.exp (-Real.pi*d))) := by
  let t := A⁻¹.re / (q:ℝ)^2
  have ht : 0 < t := hd.trans_le hwidth
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  let g := fun (m : ℤ) => Real.exp (-Real.pi * ((m:ℝ)+(q:ℝ)*u)^2*t)
  let e := joinResidues q
  have hg : Summable g := by
    refine (HurwitzKernelBounds.summable_f_int 0 ((q:ℝ)*u) ht).congr (fun m => ?_)
    simp only [g,HurwitzKernelBounds.f_int,pow_zero,one_mul]
  have hg' : Summable (g ∘ e) := e.summable_iff.mpr hg
  have hsplit : (∑ k : Fin q, ∑' n : ℤ, g (e (k,n))) = ∑' m, g m := by
    calc
      _ = ∑' k : Fin q, ∑' n : ℤ, g (e (k,n)) := (tsum_fintype _).symm
      _ = ∑' v : Fin q × ℤ, g (e v) := hg'.tsum_prod.symm
      _ = _ := e.tsum_eq _
  have he (k : Fin q) (n : ℤ) : ‖Complex.exp (-Real.pi/A * ((n:ℂ)+(↑(u+(k:ℕ)/q):ℂ))^2)‖
      = g (e (k,n)) := by
    let x : ℝ := (n:ℝ) + (u+(k:ℕ)/q)
    have hx : (n:ℂ)+(↑(u+(k:ℕ)/q):ℂ) = (x:ℂ) := by push_cast [x]; ring
    rw [hx, ← Complex.ofReal_pow, div_eq_mul_inv, mul_assoc,
      Complex.norm_exp, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    dsimp [g,e,t]
    rw [join_apply]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    congr 1
    dsimp [x]
    field_simp
    ring
  let P := ‖1/A^(1/2:ℂ)‖
  have hw0 : 0 ≤ W := (norm_nonneg _).trans (hW (⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩ : Fin q))
  have hterm (k : Fin q) : ‖w k * theta A (u + (k:ℕ)/q)‖ ≤ (W*P) * ∑' n : ℤ, g (e (k,n)) := by
    rw [transform _ _ ha, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hW k) (norm_nonneg _))
      (tsum_of_norm_bounded (hg'.prod_factor k).hasSum (fun n => (he k n).le))
      (norm_nonneg _) (mul_nonneg hw0 (norm_nonneg _))
  calc
    _ ≤ ∑ k : Fin q, ‖w k * theta A (u+(k:ℕ)/q)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin q, (W*P) * ∑' n : ℤ, g (e (k,n)) := Finset.sum_le_sum (fun k _ => hterm k)
    _ = (W*P) * ∑' m, g m := by rw [← Finset.mul_sum, hsplit]
    _ ≤ _ := mul_le_mul_of_nonneg_left (lattice_gaussian_uniform _ _ _ hd hwidth)
      (mul_nonneg hw0 (norm_nonneg _))

end ShortStrip
end

/- GaussianTransfer -/
section

open Complex
namespace ShortStrip

noncomputable def thetaTerm (A : ℂ) (u : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-Real.pi * A * n^2 + 2*Real.pi*(-Complex.I*u)*n)

theorem summable_thetaTerm {A : ℂ} (ha : 0 < A.re) (u : ℝ) : Summable (thetaTerm A u) := by
  have h := (summable_jacobiTheta₂_term_iff (-(u:ℂ)) (Complex.I*A)).mpr (by simpa using ha)
  apply h.congr
  intro n
  unfold thetaTerm jacobiTheta₂_term
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring

theorem weighted_theta_reconstruction {q : ℕ} [NeZero q] {A : ℂ} (ha : 0 < A.re)
    (u : ℝ) (f : ℤ → ℂ) (w : Fin q → ℂ)
    (h : ∀ n : ℤ, f n = ∑ k, w k * Complex.exp
      (-2*(Real.pi:ℂ)*Complex.I*(k:ℕ)*n/q)) :
    (∑' n : ℤ, f n * thetaTerm A u n) =
      ∑ k, w k * theta A (u+(k:ℕ)/q) := by
  have hm (n : ℤ) (k : Fin q) :
      (w k * Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℕ)*n/q)) * thetaTerm A u n =
      w k * thetaTerm A (u+(k:ℕ)/q) n := by
    rw [mul_assoc]
    unfold thetaTerm
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h, Finset.sum_mul, hm]
  rw [Summable.tsum_finsetSum (f := fun k n => w k * thetaTerm A (u+(k:ℕ)/q) n)
    (fun k _ => (summable_thetaTerm ha _).mul_left (w k))]
  simp only [tsum_mul_left, theta, thetaTerm]

/-- Complex Gaussian parameter in the normalized time variable. -/
noncomputable def arcParam (N β : ℝ) : ℂ := ⟨(N^2)⁻¹,-2*β⟩

private theorem paramParts (N β : ℝ) :
    (arcParam N β).re = (N^2)⁻¹ ∧ (arcParam N β).im = -2*β := by
  exact ⟨rfl,rfl⟩

theorem gaussian_dirichlet_width {N q β : ℝ} (hN : 0<N) (hq : 0<q)
    (hqN : q≤N) (hb : |β|≤1/(q*N)) :
    (1/5:ℝ) ≤ (arcParam N β)⁻¹.re / q^2 := by
  obtain ⟨hre,him⟩ := paramParts N β
  rw [Complex.inv_re, Complex.normSq_apply, hre, him]
  have hβ := (le_div_iff₀ (mul_pos hq hN)).mp hb
  have hβ2 : (|β| * (q*N))^2 ≤ 1 := by nlinarith [(sq_le_sq₀ (mul_nonneg (abs_nonneg _) (by positivity)) zero_le_one).mpr hβ]
  rw [mul_pow, sq_abs, mul_pow] at hβ2
  have hq2 : q^2 ≤ N^2 := (sq_le_sq₀ hq.le hN.le).mpr hqN
  have hden : 0 < (N^2)⁻¹ * (N^2)⁻¹ + -2*β*(-2*β) := by
    nlinarith [mul_pos (inv_pos.mpr (sq_pos_of_pos hN)) (inv_pos.mpr (sq_pos_of_pos hN)),sq_nonneg (-2*β)]
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  apply (le_div_iff₀ hden).mpr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hβ2 (sq_nonneg N)]

theorem gaussian_prefactor {N β : ℝ} (hn : 0 < N) :
    ‖1/(arcParam N β)^(1/2:ℂ)‖ ≤ 2*N/Real.sqrt (1+N^2*|β|) := by
  let A := arcParam N β
  have hn2 := sq_pos_of_pos hn
  have ha : (N^2)⁻¹ ≤ ‖A‖ := by
    exact (show A.re = (N^2)⁻¹ from rfl) ▸ Complex.re_le_norm A
  have hb : |β| ≤ ‖A‖ := by
    have hi := Complex.abs_im_le_norm A
    change |-2*β| ≤ ‖A‖ at hi
    rw [abs_mul] at hi
    norm_num at hi
    linarith [abs_nonneg β]
  have hA : 0 < ‖A‖ := (inv_pos.mpr hn2).trans_le ha
  have hsum : 1+N^2*|β| ≤ 2*N^2*‖A‖ := by
    have h := mul_le_mul_of_nonneg_left (add_le_add ha hb) hn2.le
    rw [mul_add, mul_inv_cancel₀ hn2.ne'] at h
    linarith
  have hP : ‖1/A^(1/2:ℂ)‖ = (Real.sqrt ‖A‖)⁻¹ := by
    rw [one_div,norm_inv,show (1/2:ℂ) = (((1/2:ℝ)):ℂ) by norm_num,
      Complex.norm_cpow_real,Real.sqrt_eq_rpow]
  change ‖1/A^(1/2:ℂ)‖ ≤ _
  rw [hP]
  have hB : 0 < 1+N^2*|β| := by positivity
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hB)).mpr
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hA)).mpr
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hA.le,Real.sq_sqrt hB.le]
  nlinarith [mul_nonneg hn2.le hA.le]

end ShortStrip
end

/- GaussianMean -/
section
open MeasureTheory
namespace ShortStrip

/-- Periodizing a translated real Gaussian preserves its full mass. -/
theorem periodic_gaussian_mean (a b : ℝ) (hb : 0 < b) :
    (∫ x in (0:ℝ)..1, ∑' n : ℤ, Real.exp (-b * ((x+n)+a)^2)) =
    Real.sqrt (Real.pi / b) := by
  let f := fun x : ℝ => Real.exp (-b*(x+a)^2)
  have hi : Integrable f := (integrable_exp_neg_mul_sq hb).comp_add_right a
  have hs := hi.hasSum_intervalIntegral_comp_add_int
  have hc (n : ℤ) : Continuous (fun x : ℝ => f (x+n)) := by unfold f; fun_prop
  have hp (n : ℤ) (x : ℝ) : 0 ≤ f (x+n) := (Real.exp_pos _).le
  have hs' := hs.summable
  simp only [intervalIntegral.integral_of_le zero_le_one] at hs' hs ⊢
  have hswap := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0:ℝ) 1)) (F := fun (n : ℤ) (x : ℝ) => f (x+n))
    (fun n => (hc n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hp _ _)] using hs')
  change (∫ x in Set.Ioc (0:ℝ) 1, ∑' n : ℤ, f (x+n)) = _
  rw [← hswap, hs.tsum_eq]
  unfold f
  rw [integral_add_right_eq_self (fun x : ℝ => Real.exp (-b*x^2)) a, integral_gaussian]

end ShortStrip
end

/- ThetaMoment -/
section

open MeasureTheory Complex
namespace ShortStrip

theorem theta_power_mean {q : ℕ} [NeZero q] (A : ℂ) (w : Fin q → ℂ)
    (W d p : ℝ) (hW : ∀ k, ‖w k‖ ≤ W) (hd : 0 < d) (hp : 1 < p)
    (hw : d ≤ A⁻¹.re/(q:ℝ)^2) (ha : 0 < A.re) :
    (∫ u in (0:ℝ)..1, ‖∑ k, w k * theta A (u + (k:ℕ)/q)‖^p) ≤
      (W*‖1/A^(1/2:ℂ)‖*(2/(1-Real.exp (-Real.pi*d))))^(p-1) *
      (W*‖1/A^(1/2:ℂ)‖) * ((q:ℝ)*Real.sqrt (Real.pi/(Real.pi*A⁻¹.re))) := by
  let P := ‖1/A^(1/2:ℂ)‖
  let b := Real.pi*A⁻¹.re
  have hA : 0 < A⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos ha (Complex.normSq_pos.mpr (by intro h; subst A; simp at ha))
  have hb : 0 < b := mul_pos Real.pi_pos hA
  let E := fun (k : Fin q) (u : ℝ) => ∑' n : ℤ, Real.exp (-b*((u+n)+(k:ℕ)/q)^2)
  let C := W*P*(2/(1-Real.exp (-Real.pi*d)))
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW (⟨0,Nat.pos_of_ne_zero (NeZero.ne q)⟩ : Fin q))
  have hC : 0 ≤ C := (norm_nonneg _).trans (theta_train A 0 w W d hW hd hw ha)
  have hnE (k : Fin q) : IntegrableOn (E k) (Set.Ioc (0:ℝ) 1) := by
    by_contra h
    have he := periodic_gaussian_mean ((k:ℕ)/q) b hb
    rw [intervalIntegral.integral_of_le zero_le_one, integral_undef h] at he
    exact (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)).ne' he.symm
  have hterm (k : Fin q) (u : ℝ) : ‖theta A (u + (k:ℕ)/q)‖ ≤ P * E k u := by
    let v : ℝ := u+(k:ℕ)/q
    change ‖theta A v‖ ≤ _
    unfold theta
    rw [Complex.tsum_exp_neg_quadratic ha]
    simp only [← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let g := fun (n : ℤ) => Real.exp (-b*((u+n)+(k:ℕ)/q)^2)
    have hg : Summable g := by
      apply (HurwitzKernelBounds.summable_f_int 0 v hA).congr
      intro n
      simp only [HurwitzKernelBounds.f_int,pow_zero,one_mul,g,b,v]
      congr 1
      ring
    apply tsum_of_norm_bounded hg.hasSum
    intro n
    have hx : (n:ℂ)+(v:ℂ) = (((n:ℝ)+v):ℝ) := by push_cast; rfl
    rw [hx, ← Complex.ofReal_pow, div_eq_mul_inv, mul_assoc, Complex.norm_exp,
      ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply le_of_eq
    congr 1
    dsimp [g,b,v]
    ring
  have hpoint (u : ℝ) :
      ‖∑ k, w k * theta A (u+(k:ℕ)/q)‖ ^p ≤ C^(p-1)*(W*P)*(∑ k, E k u) := by
    let z := ‖∑ k, w k * theta A (u+(k:ℕ)/q)‖
    have hz : 0 ≤ z := norm_nonneg _
    have hlin : z ≤ (W*P)*∑ k, E k u := by
      rw [Finset.mul_sum]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hW k) (hterm k u) (norm_nonneg _) hW0
    change z^p ≤ _
    have hzpow : z^p = z^(p-1)*z := by
      rw [← Real.rpow_add_one' hz (by linarith : p-1+1 ≠ 0)]; congr 1; ring
    rw [hzpow, mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow hz (theta_train A u w W d hW hd hw ha) (by linarith)) hlin hz
      (Real.rpow_nonneg hC _)
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hi := integral_mono_of_nonneg (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
    (Filter.Eventually.of_forall (fun u => Real.rpow_nonneg (norm_nonneg _) p))
    ((integrable_finsetSum Finset.univ (fun k _ => hnE k)).const_mul (C^(p-1)*(W*P)))
    (Filter.Eventually.of_forall hpoint)
  refine hi.trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ (fun k _ => hnE k)]
  have he (k : Fin q) : (∫ u in Set.Ioc (0:ℝ) 1, E k u) = Real.sqrt (Real.pi/b) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using periodic_gaussian_mean ((k:ℕ)/q) b hb
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

end ShortStrip
end

/- GaussianMassScale -/
section
namespace ShortStrip
open Complex

theorem gaussian_mass_scale {N β : ℝ} (hn : 0 < N) :
    ‖1/(arcParam N β)^(1/2:ℂ)‖^2 *
      Real.sqrt (Real.pi/(Real.pi*(arcParam N β)⁻¹.re)) = N := by
  let A := arcParam N β
  have hAr : A.re = (N^2)⁻¹ := rfl
  have ha : 0 < A.re := hAr ▸ inv_pos.mpr (sq_pos_of_pos hn)
  have hA : A ≠ 0 := by intro h; rw [h] at ha; exact (lt_irrefl 0) ha
  have hP : ‖1/A^(1/2:ℂ)‖^2 = ‖A‖⁻¹ := by
    rw [one_div,norm_inv,show (1/2:ℂ) = (((1/2:ℝ)):ℂ) by norm_num,
      Complex.norm_cpow_real, ← Real.sqrt_eq_rpow,inv_pow,Real.sq_sqrt (norm_nonneg _)]
  change ‖1/A^(1/2:ℂ)‖^2 * Real.sqrt _ = N
  rw [hP]
  have hwidth : Real.pi/(Real.pi*A⁻¹.re) = (N*‖A‖)^2 := by
    rw [Complex.inv_re,hAr, mul_pow, Complex.sq_norm]
    field_simp [Real.pi_ne_zero, hn.ne', (Complex.normSq_pos.mpr hA).ne']
  rw [hwidth,Real.sqrt_sq (mul_nonneg hn.le (norm_nonneg _))]
  field_simp [norm_ne_zero_iff.mpr hA]

end ShortStrip
end

/- SmoothArcMoment -/
section
namespace ShortStrip

/-- Integrated Gaussian theta superposition at Dirichlet scale. -/
theorem smooth_arc_moment {q : ℕ} [NeZero q] {N β p : ℝ} (hN : 0 < N)
    (hqN : (q:ℝ) ≤ N) (hβ : |β| ≤ 1/((q:ℝ)*N)) (hp : 2 < p)
    (w : Fin q → ℂ) (hw : ∀ k, ‖w k‖ ≤ Real.sqrt (2*(q:ℝ))/q) :
    let L := 2/(1-Real.exp (-Real.pi*(1/5)))
    (∫ u in (0:ℝ)..1, ‖∑ k, w k * theta (arcParam N β) (u+(k:ℕ)/q)‖^p) ≤
    (Real.sqrt (2*(q:ℝ))/q * (2*N/Real.sqrt (1+N^2*|β|))*L)^(p-2) * (2*L*N) := by
  intro L
  let A := arcParam N β
  let P := ‖1/A^(1/2:ℂ)‖
  let W := Real.sqrt (2*(q:ℝ))/q
  let D := Real.sqrt (Real.pi/(Real.pi*A⁻¹.re))
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ha : 0 < A.re := inv_pos.mpr (sq_pos_of_pos hN)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hP : 0 ≤ P := norm_nonneg _
  have hL : 0 < L := by
    dsimp [L]; apply div_pos (by norm_num)
    apply sub_pos.mpr; apply Real.exp_lt_one_iff.mpr
    nlinarith [Real.pi_pos]
  have ht := theta_power_mean A w W (1/5) p hw (by norm_num) (by linarith)
    (gaussian_dirichlet_width hN hq hqN hβ) ha
  have hWq : W^2*(q:ℝ) = 2 := by
    dsimp [W]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hPD : P^2*D = N := gaussian_mass_scale hN
  have hval : (W*P*L)*(W*P)*((q:ℝ)*D) = 2*L*N := by
    calc
      _ = (W^2*(q:ℝ))*L*(P^2*D) := by ring
      _ = _ := by rw [hWq,hPD]
  have hpow : (W*P*L)^(p-1) = (W*P*L)^(p-2)*(W*P*L) := by
    rw [← Real.rpow_add_one' (by positivity : 0 ≤ W*P*L) (by linarith : p-2+1≠0)]
    congr 1; ring
  apply ht.trans
  change (W*P*L)^(p-1)*(W*P)*((q:ℝ)*D) ≤ _
  rw [hpow, mul_assoc, mul_assoc, ← mul_assoc (W*P*L), hval]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gaussian_prefactor hN) hW) hL.le

end ShortStrip
end

/- SupInterpolation -/
section

namespace ShortStrip

/-- The scalar interpolation used between the pointwise sup norm and the
    integrated square norm. -/
theorem scalar_sup_interpolation {p K D N q B : ℝ}
    (hp : 2 ≤ p) (hK : 0 < K) (hD : 0 < D) (hN : 0 < N)
    (hq : 0 < q) (hB : 0 < B) :
    (K * N / (Real.sqrt q * Real.sqrt B)) ^ (p - 2) * (D * N) =
      K ^ (p - 2) * D * N ^ (p - 1) * q ^ (1 - p / 2) * B ^ (1 - p / 2) := by
  have ht : 0 ≤ p - 2 := by linarith
  have hq0 : 0 ≤ q := le_of_lt hq
  have hB0 : 0 ≤ B := le_of_lt hB
  have hkn : 0 ≤ K * N := by positivity
  have hden : 0 ≤ Real.sqrt q * Real.sqrt B := by positivity
  have hdenpos : 0 < Real.sqrt q * Real.sqrt B := by positivity
  rw [Real.div_rpow hkn hden, Real.mul_rpow (le_of_lt hK) (le_of_lt hN),
    Real.mul_rpow (Real.sqrt_nonneg q) (Real.sqrt_nonneg B),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hq0, ← Real.rpow_mul hB0]
  have hNcombine : N ^ (p - 2) * N = N ^ (p - 1) := by
    calc
      N ^ (p - 2) * N = N ^ (p - 2) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ ((p - 2) + 1) := (Real.rpow_add hN _ _).symm
      _ = N ^ (p - 1) := by congr 1 <;> ring
  have hqprod : q ^ (p / 2 - 1) * q ^ (1 - p / 2) = 1 := by
    rw [← Real.rpow_add hq]
    rw [show p / 2 - 1 + (1 - p / 2) = 0 by ring, Real.rpow_zero]
  have hBprod : B ^ (p / 2 - 1) * B ^ (1 - p / 2) = 1 := by
    rw [← Real.rpow_add hB]
    rw [show p / 2 - 1 + (1 - p / 2) = 0 by ring, Real.rpow_zero]
  have hqprod' : q ^ (-1 + p * (1 / 2)) * q ^ (1 + p * (-1 / 2)) = 1 := by
    rw [show -1 + p * (1 / 2) = p / 2 - 1 by ring,
      show 1 + p * (-1 / 2) = 1 - p / 2 by ring]
    exact hqprod
  have hBprod' : B ^ (-1 + p * (1 / 2)) * B ^ (1 + p * (-1 / 2)) = 1 := by
    rw [show -1 + p * (1 / 2) = p / 2 - 1 by ring,
      show 1 + p * (-1 / 2) = 1 - p / 2 by ring]
    exact hBprod
  field_simp [ne_of_gt hq, ne_of_gt hB, ne_of_gt hN, ne_of_gt hK]
  have hNnorm : N ^ (-2 + p) * N = N ^ (-1 + p) := by
    calc
      N ^ (-2 + p) * N = N ^ (-2 + p) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ ((-2 + p) + 1) := (Real.rpow_add hN _ _).symm
      _ = N ^ (-1 + p) := by congr 1 <;> ring
  calc
    N ^ (p - 2) * N = N ^ (-2 + p) * N := by congr 1 <;> ring
    _ = N ^ (-1 + p) := hNnorm
    _ = N ^ (-1 + p) *
          (q ^ (-1 + p * (1 / 2)) * q ^ (1 + p * (-1 / 2))) *
          (B ^ (-1 + p * (1 / 2)) * B ^ (1 + p * (-1 / 2))) := by
            rw [hqprod', hBprod']
            ring
    _ = _ := by ring

end ShortStrip
end

/- SmoothShape -/
section
namespace ShortStrip

theorem smooth_shape {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] {N β : ℝ}, 0 < N →
      (q:ℝ) ≤ N → |β| ≤ 1/((q:ℝ)*N) → ∀ w : Fin q → ℂ,
      (∀ k, ‖w k‖ ≤ Real.sqrt (2*(q:ℝ))/q) →
      (∫ u in (0:ℝ)..1, ‖∑ k, w k * theta (arcParam N β) (u+(k:ℕ)/q)‖^p) ≤
      K * N^(p-1) * (q:ℝ)^(1-p/2) * (1+N^2*|β|)^(1-p/2) := by
  let L : ℝ := 2/(1-Real.exp (-Real.pi*(1/5)))
  have hl : 0 < L := by
    dsimp [L]; apply div_pos (by norm_num)
    apply sub_pos.mpr; apply Real.exp_lt_one_iff.mpr
    nlinarith [Real.pi_pos]
  let C := 2*Real.sqrt 2*L
  have hc : 0 < C := by dsimp [C]; positivity
  refine ⟨C^(p-2)*(2*L), by positivity, ?_⟩
  intro q _ N β hn hqN hb w hw
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  let B := 1+N^2*|β|
  have hB : 0 < B := by dsimp [B]; positivity
  apply (smooth_arc_moment hn hqN hb hp w hw).trans
  change (Real.sqrt (2*(q:ℝ))/q*(2*N/Real.sqrt B)*L)^(p-2)*(2*L*N) ≤ _
  have he : Real.sqrt (2*(q:ℝ))/q*(2*N/Real.sqrt B)*L = C*N/(Real.sqrt q*Real.sqrt B) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    dsimp [C]
    field_simp [(Real.sqrt_pos.mpr hq).ne',(Real.sqrt_pos.mpr hB).ne',hq.ne']
    nlinarith [Real.sq_sqrt hq.le]
  rw [he,scalar_sup_interpolation hp.le hc (by positivity) hn hq hB]
end ShortStrip
end

/- QuadraticGauss -/
section

open Finset AddChar ZMod

namespace QuadraticGauss


/-- A double finite sum can be reindexed by the difference of its indices. -/
theorem sum_difference_reindex (q : ℕ) [NeZero q] (f : ZMod q → ZMod q → ℂ) :
    (∑ x : ZMod q, ∑ y : ZMod q, f x y) =
      ∑ s : ZMod q, ∑ y : ZMod q, f (s + y) y := by
  classical
  let e : (ZMod q × ZMod q) ≃ (ZMod q × ZMod q) :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  simpa [Fintype.sum_prod_type] using
    (Fintype.sum_equiv e (fun p : ZMod q × ZMod q => f p.1 p.2)
      (fun p => f (p.1 + p.2) p.2) (by intro p; simp [e, add_comm]))

theorem stdAddChar_star (q : ℕ) [NeZero q] (z : ZMod q) :
    star (stdAddChar z) = stdAddChar (-z) := by
  simpa using (AddChar.map_neg_eq_conj (stdAddChar : AddChar (ZMod q) ℂ) z).symm

noncomputable def quadraticGaussLinear (q : ℕ) [NeZero q] (a m : ZMod q) : ℂ :=
  ∑ x : ZMod q, stdAddChar (a * x * x + m * x)

theorem quadratic_phase_shift_linear (q : ℕ) [NeZero q] (a m s y : ZMod q) :
    stdAddChar (a * (s + y) * (s + y) + m * (s + y)) *
      stdAddChar (-(a * y * y + m * y)) =
      stdAddChar (a * s * s + m * s + a * (2 * s * y)) := by
  rw [← stdAddChar.map_add_eq_mul]
  congr 1
  ring

/-- Product expansion including the general linear phase m*x. -/
theorem quadratic_linear_product_expansion (q : ℕ) [NeZero q] (a m : ZMod q) :
    quadraticGaussLinear q a m * star (quadraticGaussLinear q a m) =
      ∑ s : ZMod q, stdAddChar (a * s * s + m * s) *
        ∑ y : ZMod q, stdAddChar (a * (2 * s * y)) := by
  classical
  rw [quadraticGaussLinear, star_sum]
  simp_rw [stdAddChar_star]
  rw [Fintype.sum_mul_sum]
  rw [sum_difference_reindex]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [quadratic_phase_shift_linear]
  rw [← stdAddChar.map_add_eq_mul]

/-- Orthogonality for the standard additive character on a nontrivial finite ZMod. -/
theorem std_character_sum (q : ℕ) [NeZero q] (t : ZMod q) :
    (∑ x : ZMod q, stdAddChar (t * x)) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with ht
  · subst t
    simp [ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q ht)

theorem quadratic_linear_product_orthogonality (q : ℕ) [NeZero q] (a m : ZMod q) :
    quadraticGaussLinear q a m * star (quadraticGaussLinear q a m) =
      ∑ s : ZMod q, stdAddChar (a * s * s + m * s) *
        (if 2 * a * s = 0 then (q : ℂ) else 0) := by
  rw [quadratic_linear_product_expansion]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  have heq : (fun y : ZMod q => a * (2 * s * y)) =
      (fun y => (2 * a * s) * y) := by
    funext y
    ring
  convert std_character_sum q (2 * a * s) using 1
  apply Finset.sum_congr rfl
  intro y hy
  congr 1
  ring

/-- For a coprime quadratic coefficient, the only shifts whose linear character is
trivial are zero and (when it exists) the half-period. -/
theorem quadratic_exceptional_shift {q a h : ℕ} (cop : q.Coprime a) (hh : h < q)
    (survives : q ∣ a * (2 * h)) : h = 0 ∨ 2 * h = q := by
  obtain ⟨k, eqk⟩ := cop.dvd_of_dvd_mul_left survives
  have klt : k < 2 := by
    apply Classical.byContradiction
    intro hn
    have hge : 2 ≤ k := by omega
    have hmul := Nat.mul_le_mul_left q hge
    omega
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with hz | ho
  · simp [hz] at eqk
    omega
  · right
    simpa [ho] using eqk


end QuadraticGauss
end

/- GaussBound -/
section

open Finset AddChar ZMod

namespace QuadraticGauss

theorem surviving_shift_as_nat {q a : ℕ} [NeZero q] (cop : q.Coprime a)
    {s : ZMod q} (hs : 2 * (a : ZMod q) * s = 0) :
    s = 0 ∨ s = ((q / 2 : ℕ) : ZMod q) := by
  have hs' : (a * (2 * s.val) : ZMod q) = 0 := by
    rw [← ZMod.natCast_zmod_val s] at hs
    convert hs using 1
    ring
  have hs'' : ((a * (2 * s.val) : ℕ) : ZMod q) = 0 := by
    exact_mod_cast hs'
  have hdiv : q ∣ a * (2 * s.val) := (ZMod.natCast_eq_zero_iff _ _).mp hs''
  rcases quadratic_exceptional_shift cop s.val_lt hdiv with hz | hh
  · left
    rw [← ZMod.natCast_zmod_val s, hz]
    simp
  · right
    have hv : s.val = q / 2 := by omega
    rw [← ZMod.natCast_zmod_val s, hv]

theorem quadraticGaussLinear_norm_le_sqrt_two_mul {q a : ℕ} [NeZero q]
    (cop : q.Coprime a) (m : ZMod q) :
    ‖quadraticGaussLinear q (a : ZMod q) m‖ ≤ Real.sqrt (2 * q) := by
  classical
  let aa : ZMod q := a
  let term : ZMod q → ℂ := fun s =>
    stdAddChar (aa * s * s + m * s) * (if 2 * aa * s = 0 then (q : ℂ) else 0)
  have horth := quadratic_linear_product_orthogonality q aa m
  have hterm (s : ZMod q) : ‖term s‖ ≤
      (if s = 0 then (q : ℝ) else 0) +
        (if s = ((q / 2 : ℕ) : ZMod q) then (q : ℝ) else 0) := by
    by_cases hs : 2 * aa * s = 0
    · have hex := surviving_shift_as_nat cop hs
      rcases hex with hz | hh
      · subst s
        simp [term, hs]
        positivity
      · subst s
        simp [term, hs]
        positivity
    · simp [term, hs]
      positivity
  have hsum : ‖∑ s : ZMod q, term s‖ ≤ 2 * (q : ℝ) := by
    calc
      ‖∑ s : ZMod q, term s‖ ≤ ∑ s : ZMod q, ‖term s‖ := norm_sum_le _ _
      _ ≤ ∑ s : ZMod q,
          ((if s = 0 then (q : ℝ) else 0) +
            (if s = ((q / 2 : ℕ) : ZMod q) then (q : ℝ) else 0)) :=
        Finset.sum_le_sum fun s hs => hterm s
      _ = 2 * (q : ℝ) := by
        rw [Finset.sum_add_distrib]
        simp
        ring
  have hprod : quadraticGaussLinear q aa m * star (quadraticGaussLinear q aa m) =
      ∑ s : ZMod q, term s := by
    simpa [term] using horth
  have hsquare : ‖quadraticGaussLinear q aa m‖ ^ 2 ≤ 2 * (q : ℝ) := by
    rw [← hprod] at hsum
    simpa [norm_mul, pow_two] using hsum
  have hroot : (Real.sqrt (2 * (q : ℝ))) ^ 2 = 2 * (q : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [← hroot] at hsquare
  exact le_of_sq_le_sq hsquare (Real.sqrt_nonneg _)

end QuadraticGauss

end

/- GaussDFT -/
section

open Finset AddChar ZMod

namespace QuadraticGauss

variable {q : ℕ} [NeZero q]

noncomputable def quadraticPhase (a : ZMod q) : ZMod q → ℂ :=
  fun n => stdAddChar (a * n * n)

noncomputable def quadraticWeight (a : ZMod q) : ZMod q → ℂ :=
  fun k => ZMod.dft.symm (quadraticPhase a) k

/-- The inverse DFT coefficient is the normalized quadratic Gauss sum
with linear twist indexed by k. -/
theorem quadraticWeight_eq_gauss (a : ZMod q) (k : ZMod q) :
    quadraticWeight a k = (q : ℂ)⁻¹ * quadraticGaussLinear q a k := by
  classical
  rw [quadraticWeight, ZMod.invDFT_apply]
  simp only [smul_eq_mul]
  congr 1
  unfold quadraticPhase quadraticGaussLinear
  apply Finset.sum_congr rfl
  intro x hx
  rw [← stdAddChar.map_add_eq_mul]
  congr 1
  ring

theorem finEquiv_natCast (k : Fin q) :
    ZMod.finEquiv q k = (k.val : ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    calc
      ZMod.finEquiv (q + 1) k = ((ZMod.finEquiv (q + 1) k).val : ZMod (q + 1)) :=
        (ZMod.natCast_zmod_val _).symm
      _ = (k.val : ZMod (q + 1)) := by rfl

set_option maxHeartbeats 1000000 in
/-- Fourier inversion reconstructs the quadratic phase from its Gaussian weights. -/
theorem quadraticPhase_reconstruction (a : ZMod q) (n : ℤ) :
    quadraticPhase a (n : ZMod q) =
      ∑ k : Fin q, quadraticWeight a (ZMod.finEquiv q k) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℕ) * n / q) := by
  classical
  have hinv : ZMod.dft (quadraticWeight a) = quadraticPhase a :=
    ZMod.dft.apply_symm_apply (quadraticPhase a)
  have hraw : quadraticPhase a (n : ZMod q) =
      ∑ z : ZMod q, stdAddChar (-(z * (n : ZMod q))) * quadraticWeight a z := by
    rw [← hinv, ZMod.dft_apply]
    simp only [smul_eq_mul]
  rw [hraw]
  have hcomp := (ZMod.finEquiv q).toEquiv.sum_comp
    (fun z : ZMod q => stdAddChar (-(z * (n : ZMod q))) * quadraticWeight a z)
  rw [← hcomp]
  apply Finset.sum_congr rfl
  intro k hk
  let j : ℤ := -(k.val : ℤ) * n
  have harg : -(ZMod.finEquiv q k * (n : ZMod q)) = (j : ZMod q) := by
    rw [finEquiv_natCast]
    simp [j, Int.cast_mul, Int.cast_neg]
  have hphase : stdAddChar (-(ZMod.finEquiv q k * (n : ZMod q))) =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℕ) * n / q) := by
    calc
      stdAddChar (-(ZMod.finEquiv q k * (n : ZMod q))) =
          stdAddChar (j : ZMod q) := congrArg stdAddChar harg
      _ = Complex.exp (2 * Real.pi * Complex.I * j / q) :=
        ZMod.stdAddChar_coe (N := q) j
      _ = Complex.exp (-2 * Real.pi * Complex.I * (k : ℕ) * n / q) := by
        simp only [j]
        congr 1
        push_cast
        ring
  calc
    stdAddChar (-(ZMod.finEquiv q k * (n : ZMod q))) * quadraticWeight a (ZMod.finEquiv q k) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℕ) * n / q) *
          quadraticWeight a (ZMod.finEquiv q k) :=
      congrArg (fun z : ℂ => z * quadraticWeight a (ZMod.finEquiv q k)) hphase
    _ = quadraticWeight a (ZMod.finEquiv q k) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℕ) * n / q) := by ring



end QuadraticGauss
end

/- SmoothedWeylMoment -/
section

open QuadraticGauss
namespace ShortStrip

/-- Loss-free fixed-time moment for the Gaussian-smoothed quadratic series. -/
theorem smoothed_weyl_moment {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q a : ℕ} [NeZero q], q.Coprime a →
      ∀ {N β : ℝ}, 0 < N → (q:ℝ) ≤ N → |β| ≤ 1/((q:ℝ)*N) →
      (∫ u in (0:ℝ)..1, ‖∑' n : ℤ, quadraticPhase (a : ZMod q) (n : ZMod q) *
        thetaTerm (arcParam N β) u n‖^p) ≤
      K * N^(p-1) * (q:ℝ)^(1-p/2) * (1+N^2*|β|)^(1-p/2) := by
  obtain ⟨K,hK,h⟩ := smooth_shape hp
  refine ⟨K,hK,?_⟩
  intro q a _ cop N β hn hqN hb
  let w : Fin q → ℂ := fun k => quadraticWeight (a : ZMod q) (ZMod.finEquiv q k)
  have ha : 0 < (arcParam N β).re := inv_pos.mpr (sq_pos_of_pos hn)
  have hw (k : Fin q) : ‖w k‖ ≤ Real.sqrt (2*(q:ℝ))/q := by
    dsimp [w]
    rw [quadraticWeight_eq_gauss,norm_mul,norm_inv,Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (quadraticGaussLinear_norm_le_sqrt_two_mul cop _) (by positivity)
  have hr (u : ℝ) := weighted_theta_reconstruction (q := q) ha u
    (fun n : ℤ => quadraticPhase (a : ZMod q) (n : ZMod q)) w
    (quadraticPhase_reconstruction (a : ZMod q))
  simp_rw [hr]
  exact h hn hqN hb w hw

end ShortStrip
end

/- SignedMoment -/
section
namespace ShortStrip
open QuadraticGauss

theorem signed_smoothed_moment {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] {a : ℤ}, a.natAbs.Coprime q →
      ∀ {N β : ℝ}, 0 < N → (q:ℝ) ≤ N → |β| ≤ 1/((q:ℝ)*N) →
      (∫ u in (0:ℝ)..1, ‖∑' n : ℤ, quadraticPhase (a : ZMod q) (n : ZMod q) *
        thetaTerm (arcParam N β) u n‖^p) ≤
      K * N^(p-1) * (q:ℝ)^(1-p/2) * (1+N^2*|β|)^(1-p/2) := by
  obtain ⟨K,hK,h⟩ := smoothed_weyl_moment hp
  refine ⟨K,hK,?_⟩
  intro q _ a ha N β hn hqN hb
  have hg : Int.gcd a q = 1 := ha
  have hv : (a : ZMod q).val.Coprime q := by
    change Int.gcd ((a : ZMod q).val : ℤ) q = 1
    rw [ZMod.val_intCast, Int.gcd_emod]
    exact hg
  simpa only [ZMod.natCast_zmod_val] using h hv.symm hn hqN hb
end ShortStrip
end

/- SharpRecovery -/
section
namespace ShortStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def initialSum (f : ℕ → E) (N : ℕ) := ∑ i ∈ Finset.range N, f (i+1)

theorem abel_recovery (f : ℕ → E) (v : ℕ → ℝ) (N : ℕ) :
    initialSum (fun i => v i • f i) N =
      v N • initialSum f N - ∑ j ∈ Finset.range N, (v (j+1)-v j) • initialSum f j := by
  induction N with
  | zero => simp [initialSum]
  | succ N ih =>
    have hs (g : ℕ → E) : initialSum g (N+1) = initialSum g N + g (N+1) := Finset.sum_range_succ _ _
    rw [hs, ih, hs, Finset.sum_range_succ, smul_add, sub_smul]
    abel

end ShortStrip
end

/- EndpointCore -/
section
namespace OMA.S_mo_278904

open ShortStrip QuadraticGauss

noncomputable def phaseTerm (i : ℕ) (x y : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((((i:ℝ)*x+(i:ℝ)^2*y):ℝ):ℂ))

theorem initialSum_phaseTerm (N : ℕ) (x y : ℝ) :
    initialSum (fun i => phaseTerm i x y) N = weylSum N x y := by
  unfold initialSum weylSum phaseTerm
  rw [←Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

noncomputable def gaussianEvenMoment (m q : ℕ) [NeZero q] (a : ℤ) (N β : ℝ) :=
  ∫ u in (0:ℝ)..1, ‖∑' n : ℤ, quadraticPhase (a:ZMod q) (n:ZMod q) *
    thetaTerm (arcParam N β) u n‖^(2*m)

theorem gaussianEvenMoment_nonneg (m q : ℕ) [NeZero q] (a : ℤ) (N β : ℝ) :
    0 ≤ gaussianEvenMoment m q a N β :=
  intervalIntegral.integral_nonneg zero_le_one (fun x _ => pow_nonneg (norm_nonneg _) _)

def SharpGaussianTransfer (m : ℕ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ N : ℕ, 0 < N → ∀ q : ℕ, ∀ [NeZero q], ∀ (a : ℤ) (β : ℝ),
    (∫ x in (0:ℝ)..2*Real.pi, ‖weylSum N x (2*Real.pi*((a:ℝ)/q+β))‖^(2*m))
      ≤ L * gaussianEvenMoment m q a N β

theorem even_fixed_time (m : ℕ) (hm : 1 < m) (h : SharpGaussianTransfer m) :
    FixedTimeBound ((2*m:ℕ):ℝ) := by
  let p : ℝ := ((2*m:ℕ):ℝ)
  have hp : 2 < p := by dsimp [p]; exact_mod_cast (by omega : 2 < 2*m)
  obtain ⟨L,hL,hl⟩ := h
  obtain ⟨K,hK,hk⟩ := signed_smoothed_moment hp
  refine ⟨L*K,mul_pos hL hK,?_⟩
  intro N hn t q hq a cop harc
  have hq1 := (Finset.mem_Icc.mp hq).1
  have hqn := (Finset.mem_Icc.mp hq).2
  haveI : NeZero q := ⟨by omega⟩
  let β := t-(a:ℝ)/q
  have ht : (a:ℝ)/q+β=t := by dsimp [β]; ring
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := hk (q := q) (a := a) cop (N := (N:ℝ)) (β := β) hN (by exact_mod_cast hqn) harc
  change (∫ u in (0:ℝ)..1, ‖_‖^((2*m:ℕ):ℝ)) ≤ _ at hs
  simp only [Real.rpow_natCast] at hs
  have hl' := hl N (by omega) q a β
  rw [ht] at hl'
  unfold timeSlice
  simp only [Real.rpow_natCast]
  exact (hl'.trans (mul_le_mul_of_nonneg_left hs hL.le)).trans_eq (by
    unfold ShortStrip.profile; dsimp [β,p]; ring)

end OMA.S_mo_278904
end

/- RangeAssembly -/
section
namespace OMA.S_mo_278904

theorem full_range_from_even_transfer (h4 : SharpGaussianTransfer 2) (h6 : SharpGaussianTransfer 3) :
    ∀ r p : ℝ, 1 < r → r < 2 → 4 < p → p ≤ 6 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        c * scale p r N ≤ moment p r N ∧ moment p r N ≤ C * scale p r N := by
  have hf : FixedTimeBound 4 := by simpa using even_fixed_time 2 (by norm_num) h4
  have hs : FixedTimeBound 6 := by simpa using even_fixed_time 3 (by norm_num) h6
  intro r p hr hr' hp hp'
  apply sharp_of_fixed_time hr hr' hp hp'
  rcases hp'.lt_or_eq with h | rfl
  · apply fixed_time_from_threshold hp hf hs
    intro M x hM hx
    simpa using threshold_pointwise hp h hM hx
  · exact hs

end OMA.S_mo_278904
end

/- WeightedMomentSum -/
section

open MeasureTheory
namespace ShortStrip

/-- A finite weighted sum preserves a common moment bound up to its total
absolute coefficient mass. One coefficient is explicitly distinguished. -/
theorem weighted_moment_sum {ι : Type*} (s : Finset ι) (a : ℝ) (b : ι → ℝ) (p : ℕ)
    (f z : ℝ → ℂ) (g : ι → ℝ → ℂ) (ha : 0<a) (hb : ∀ i, 0≤b i)
    (hf : Continuous f) (hz : Continuous z) (hg : ∀ i, Continuous (g i))
    (hdom : ∀ x, ‖z x‖ ≤ a*‖f x‖ + ∑ i ∈ s, b i*‖g i x‖)
    (M : ℝ) (hfM : (∫ x in (0:ℝ)..2*Real.pi, ‖f x‖^p) ≤ M)
    (hgM : ∀ i ∈ s, (∫ x in (0:ℝ)..2*Real.pi, ‖g i x‖^p) ≤ M) :
    (∫ x in (0:ℝ)..2*Real.pi, ‖z x‖^p) ≤ (a+∑ i ∈ s, b i)^p*M := by
  let L := a+∑ i ∈ s, b i
  have hl : 0<L := add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg (fun i _ => hb i))
  have hmass : L⁻¹*a + ∑ i ∈ s, L⁻¹*b i = 1 := by
    rw [←Finset.mul_sum,←mul_add]; exact inv_mul_cancel₀ hl.ne'
  have hw (i : ι) : 0≤L⁻¹*b i := mul_nonneg (inv_nonneg.mpr hl.le) (hb i)
  let T := 2*Real.pi
  let R := fun x : ℝ => (L⁻¹*a)*‖f x‖^p+∑ i ∈ s, (L⁻¹*b i)*‖g i x‖^p
  have hpt (x : ℝ) : ‖z x‖^p ≤ L^p * R x := by
    have hle : L⁻¹*‖z x‖ ≤ L⁻¹*a*‖f x‖+∑ i ∈ s, (L⁻¹*b i)*‖g i x‖ := by
      simpa only [mul_add,Finset.mul_sum,mul_assoc] using
        mul_le_mul_of_nonneg_left (hdom x) (inv_nonneg.mpr hl.le)
    have hj := (convexOn_pow (𝕜 := ℝ) p).map_add_sum_le (t := s)
      (fun i _ => hw i) hmass (fun i _ => show ‖g i x‖ ∈ Set.Ici (0:ℝ) from norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hl.le) ha.le) (show ‖f x‖ ∈ Set.Ici (0:ℝ) from norm_nonneg _)
    simp only [smul_eq_mul] at hj
    have hz' := (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hl.le) (norm_nonneg _)) hle p).trans hj
    calc
      _ = L^p * (L⁻¹*‖z x‖)^p := by rw [←mul_pow, ←mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hz' (pow_nonneg hl.le _)
  have hgi (i : ι) : IntervalIntegrable (fun x => (L⁻¹*b i)*‖g i x‖^p) volume 0 T :=
    ((hg i).norm.pow p).intervalIntegrable _ _ |>.const_mul _
  have hfi : IntervalIntegrable (fun x => (L⁻¹*a)*‖f x‖^p) volume 0 T :=
    (hf.norm.pow p).intervalIntegrable _ _ |>.const_mul _
  have hsum : IntervalIntegrable (fun x => ∑ i ∈ s, (L⁻¹*b i)*‖g i x‖^p) volume 0 T :=
    (continuous_finsetSum s (fun i _ => continuous_const.mul ((hg i).norm.pow p))).intervalIntegrable _ _
  have hR : IntervalIntegrable R volume 0 T := hfi.add hsum
  have him : (∫ x in 0..T, R x) ≤ M := by
    unfold R
    rw [intervalIntegral.integral_add hfi hsum,intervalIntegral.integral_finsetSum (fun i _ => hgi i)]
    simp_rw [intervalIntegral.integral_const_mul]
    calc
      _ ≤ (L⁻¹*a)*M+∑ i ∈ s, (L⁻¹*b i)*M :=
        add_le_add (mul_le_mul_of_nonneg_left hfM (by positivity)) (Finset.sum_le_sum
          (fun i hi => mul_le_mul_of_nonneg_left (hgM i hi) (hw i)))
      _ = M := by rw [←Finset.sum_mul,←add_mul,hmass,one_mul]
  calc
    _ ≤ ∫ x in 0..T, L^p*R x := intervalIntegral.integral_mono_on (by dsimp [T]; positivity)
      ((hz.norm.pow p).intervalIntegrable _ _) (hR.const_mul _) (fun x _ => hpt x)
    _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left him (pow_nonneg hl.le _)

end ShortStrip
end

/- AbelMoment -/
section
open MeasureTheory
namespace ShortStrip

/-- Gaussian unweighting on the physical circle using raw moment bounds for
each initial interval projection. Constants are independent of N. -/
theorem gaussian_integral_recovery (p N : ℕ) (hn : 0<N)
    (f : ℕ → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) (M : ℝ) (hM : 0≤M)
    (h : ∀ j ≤ N,
       (∫ x in (0:ℝ)..2*Real.pi, ‖initialSum (fun i => Real.exp (-Real.pi*((i:ℝ)/N)^2) • f i x) j‖^p) ≤ M) :
    (∫ x in (0:ℝ)..2*Real.pi, ‖initialSum (fun i => f i x) N‖^p) ≤
      (2*Real.exp Real.pi)^p*M := by
  let v := fun i : ℕ => Real.exp (Real.pi*((i:ℝ)/N)^2)
  let k := fun i : ℕ => Real.exp (-Real.pi*((i:ℝ)/N)^2)
  let H := fun (j : ℕ) (x : ℝ) => initialSum (fun i => k i • f i x) j
  let z := fun x => initialSum (fun i => f i x) N
  have hv : Monotone v := by intro i j hij; dsimp [v]; gcongr
  have hc (j : ℕ) : Continuous (H j) := by
    unfold H initialSum
    exact continuous_finsetSum _ (fun i _ => (continuous_const (y := k (i+1))).smul (hf (i+1)))
  have hzc : Continuous z := by unfold z initialSum; exact continuous_finsetSum _ (fun i _ => hf _)
  have hΔ (i : ℕ) : 0 ≤ v (i+1)-v i := sub_nonneg.mpr (hv (Nat.le_succ i))
  have hvN : 0 < v N := Real.exp_pos _
  have he (x : ℝ) : z x =
      v N • H N x - ∑ i ∈ Finset.range N, (v (i+1)-v i) • H i x := by
    have hrec := abel_recovery (fun i => k i • f i x) v N
    have hterm (i : ℕ) : v i • (k i • f i x) = f i x := by
      unfold v k
      rw [smul_smul, ←Real.exp_add, neg_mul,add_neg_cancel,Real.exp_zero,one_smul]
    simpa only [hterm,H,z] using hrec
  have hdom (x : ℝ) : ‖z x‖ ≤ v N*‖H N x‖+
      ∑ i ∈ Finset.range N, (v (i+1)-v i)*‖H i x‖ := by
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hvN]
    apply add_le_add_right
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hΔ i)]
  have hr := weighted_moment_sum (Finset.range N) (v N) (fun i => v (i+1)-v i)
    p (H N) z H hvN hΔ (hc N) hzc hc hdom M (h N le_rfl) (fun i hi => h i (Finset.mem_range.mp hi).le)
  refine hr.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ p) hM)
  · exact add_nonneg hvN.le (Finset.sum_nonneg (fun i _ => hΔ i))
  · rw [Finset.sum_range_sub]
    have ht : v N = Real.exp Real.pi := by
      dsimp [v]; rw [div_self (by exact_mod_cast hn.ne'),one_pow,mul_one]
    linarith [Real.exp_pos (Real.pi*((0:ℝ)/N)^2), show 0≤v 0 from (Real.exp_pos _).le]

end ShortStrip
end

/- GaussianCoeff -/
section

open Complex
namespace ShortStrip

/-- The Gaussian amplitude and quadratic modulation in the positive-frequency
Fourier coefficient of the smoothed Weyl sum. -/
noncomputable def gaussianCoeff (N q a β : ℝ) (n : ℤ) : ℂ :=
  ((Real.exp (-Real.pi * ((n : ℝ) / N) ^ 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((n : ℝ) ^ 2 * (2 * Real.pi * (a / q + β)) : ℝ) : ℂ))

noncomputable def gaussianCharacter (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℝ) * x))

theorem gaussianCoeff_mul_character (N q a β : ℝ) (n : ℤ) (x : ℝ) :
    gaussianCoeff N q a β n * gaussianCharacter n x =
      ((Real.exp (-Real.pi * ((n : ℝ) / N) ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((n : ℝ) * x + (n : ℝ) ^ 2 *
          (2 * Real.pi * (a / q + β)) : ℝ) : ℂ)) := by
  rw [gaussianCoeff, gaussianCharacter]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring


end ShortStrip
end

/- PositiveModes -/
section

open scoped BigOperators
open MeasureTheory

namespace OMA.S_mo_278904.PositiveModes


noncomputable def positivePoly (s : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ s, c k * Complex.exp (Complex.I * ((k : ℝ) * x))

end OMA.S_mo_278904.PositiveModes
end

/- ModeSupport -/
section
open MeasureTheory
open scoped ComplexConjugate
namespace OMA.S_mo_278904.PositiveModes

noncomputable def modeTerm (k : ℤ) (c : ℂ) : ℝ → ℂ :=
  fun x => c * Complex.exp (Complex.I * ((k:ℝ)*x))

inductive Modes (b : ℤ) : (ℝ → ℂ) → Prop where
  | zero : Modes b 0
  | term (k : ℤ) (c : ℂ) (hk : b ≤ k) : Modes b (modeTerm k c)
  | add {f g : ℝ → ℂ} : Modes b f → Modes b g → Modes b (f+g)

theorem Modes.cont {b f} (h : Modes b f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | term k c _ => unfold modeTerm; fun_prop
  | add _ _ hf hg => exact hf.add hg

theorem Modes.mul {b d : ℤ} {f g} (hf : Modes b f) (hg : Modes d g) : Modes (b+d) (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | term k c hk =>
    induction hg with
    | zero => rw [mul_zero]; exact .zero
    | term l z hl =>
      have he : modeTerm k c * modeTerm l z = modeTerm (k+l) (c*z) := by
        funext x
        simp only [Pi.mul_apply,modeTerm,Int.cast_add]
        push_cast
        rw [show Complex.I * (((k:ℂ)+(l:ℂ))*(x:ℂ)) =
          Complex.I*((k:ℂ)*x) + Complex.I*((l:ℂ)*x) by ring, Complex.exp_add]
        ring
      rw [he]; exact .term _ _ (by omega)
    | add _ _ h₁ h₂ => rw [mul_add]; exact .add h₁ h₂
  | add _ _ h₁ h₂ => rw [add_mul]; exact .add h₁ h₂

theorem Modes.pow {b : ℤ} {f} (hf : Modes b f) (m : ℕ) : Modes ((m:ℤ)*b) (f^m) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero]
    have he : (1 : ℝ → ℂ) = modeTerm 0 1 := by funext x; simp [modeTerm]
    rw [he]; exact .term _ _ le_rfl
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

theorem Modes.mean_zero {b : ℤ} {f} (hf : Modes b f) (hb : 0 < b) :
    (∫ x in (0:ℝ)..2*Real.pi, f x) = 0 := by
  induction hf with
  | zero => simp
  | term k c hk =>
    simp only [modeTerm, intervalIntegral.integral_const_mul,integral_character_zero k (by omega),mul_zero]
  | add hf hg ih₁ ih₂ =>
    simp only [Pi.add_apply,intervalIntegral.integral_add (hf.cont.intervalIntegrable _ _)
      (hg.cont.intervalIntegrable _ _),ih₁,ih₂,add_zero]

theorem modes_poly {b : ℤ} (s : Finset ℤ) (c : ℤ → ℂ) (hs : ∀ k ∈ s, b ≤ k) :
    Modes b (positivePoly s c) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : positivePoly ∅ c = 0 := by funext x; simp [positivePoly]
    rw [he]; exact .zero
  | @insert k s hk ih =>
    have he : positivePoly (insert k s) c = modeTerm k (c k) + positivePoly s c := by
      funext x; simp [positivePoly,modeTerm,Finset.sum_insert hk]
    rw [he]; exact .add (.term _ _ (hs _ (by simp))) (ih (fun n hn => hs _ (by simp [hn])))

end OMA.S_mo_278904.PositiveModes
end

/- PolynomialLimit -/
section

open MeasureTheory Filter
open scoped Topology
namespace OMA.S_mo_278904.PositiveModes

theorem symmetric_support_tendsto :
    Tendsto (fun M : ℕ => Finset.Icc (-(M:ℤ)) (M:ℤ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun _ => Finset.empty_subset _)
  | @insert n s hn ih =>
    filter_upwards [ih, eventually_ge_atTop n.natAbs] with M hMs hMn
    apply Finset.insert_subset _ hMs
    apply Finset.mem_Icc.mpr
    omega

theorem polynomial_moment_limit (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) (p : ℕ) :
    Tendsto (fun M : ℕ => ∫ x in (0:ℝ)..2*Real.pi,
        ‖positivePoly (Finset.Icc (-(M:ℤ)) (M:ℤ)) c x‖^p) atTop
      (𝓝 (∫ x in (0:ℝ)..2*Real.pi, ‖∑' n : ℤ, modeTerm n (c n) x‖^p)) := by
  have hn (n : ℤ) (x : ℝ) : ‖modeTerm n (c n) x‖ = ‖c n‖ := by
    unfold modeTerm
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal ((n:ℝ)*x),mul_one]
  have hterm (x : ℝ) : Summable (fun n => modeTerm n (c n) x) := by
    exact hc.of_norm_bounded (fun n => (hn n x).le)
  let B := ∑' n : ℤ, ‖c n‖
  have hbound (s : Finset ℤ) (x : ℝ) : ‖positivePoly s c x‖ ≤ B := by
    calc
      _ ≤ ∑ n ∈ s, ‖modeTerm n (c n) x‖ := norm_sum_le _ _
      _ = ∑ n ∈ s, ‖c n‖ := by simp only [hn]
      _ ≤ _ := hc.sum_le_tsum s (fun n _ => norm_nonneg _)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => B^p)
  · apply Eventually.of_forall
    intro M
    have hcont : Continuous (positivePoly (Finset.Icc (-(M:ℤ)) M) c) := by
      unfold positivePoly; fun_prop
    exact (hcont.norm.pow p).aestronglyMeasurable
  · exact Eventually.of_forall (fun M => ae_of_all _ (fun x _ => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound _ x) p))
  · exact intervalIntegrable_const
  · exact ae_of_all _ (fun x _ => (((hterm x).hasSum.comp symmetric_support_tendsto).norm.pow p))

end OMA.S_mo_278904.PositiveModes
end

/- PhaseMatch -/
section

open QuadraticGauss Complex
namespace ShortStrip

theorem physical_phase_match {q : ℕ} [NeZero q] (a n : ℤ) (N β x : ℝ) (hN : 0 < N) :
    quadraticPhase (a : ZMod q) (n : ZMod q) *
      thetaTerm (arcParam N β) (-x/(2*Real.pi)) n =
    ((Real.exp (-Real.pi*((n:ℝ)/N)^2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((n:ℝ)*x+(n:ℝ)^2*(2*Real.pi*((a:ℝ)/q+β)) : ℝ) : ℂ)) := by
  let j : ℤ := a*n*n
  have hj : (j : ZMod q) = (a : ZMod q)*n*n := by simp [j]
  have hphase : quadraticPhase (a : ZMod q) (n : ZMod q) =
      Complex.exp (2*Real.pi*Complex.I*j/q) := by
    unfold quadraticPhase
    rw [← hj]
    exact ZMod.stdAddChar_coe (N := q) j
  have hA : arcParam N β = (((N^2)⁻¹ : ℝ):ℂ)+((-2*β:ℝ):ℂ)*Complex.I := by
    exact (Complex.re_add_im (arcParam N β)).symm
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [hphase,thetaTerm,hA,Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  dsimp [j]
  push_cast
  field_simp
  ring_nf

end ShortStrip
end

/- GaussianLimit -/
section

open MeasureTheory Filter QuadraticGauss
open OMA.S_mo_278904.PositiveModes
open scoped Topology
namespace ShortStrip

theorem gaussianCoeff_summable (N q a β : ℝ) (hN : 0<N) :
    Summable (fun n : ℤ => ‖gaussianCoeff N q a β n‖) := by
  apply (HurwitzKernelBounds.summable_f_int 0 0 (inv_pos.mpr (sq_pos_of_pos hN))).congr
  intro n
  unfold gaussianCoeff
  rw [norm_mul,Complex.norm_exp_I_mul_ofReal, mul_one,Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  simp only [HurwitzKernelBounds.f_int,add_zero,pow_zero,one_mul]
  congr 1
  ring

/-- Symmetric finite physical Fourier sums have the signed Gaussian moment
as their limit, with the exact spatial Jacobian 2π. -/
theorem gaussian_moment_limit {q : ℕ} [NeZero q] (a : ℤ) (N β : ℝ) (hN : 0<N) (p : ℕ) :
    Tendsto (fun M : ℕ => ∫ x in (0:ℝ)..2*Real.pi,
      ‖positivePoly (Finset.Icc (-(M:ℤ)) M) (gaussianCoeff N q a β) x‖^p) atTop
    (𝓝 ((2*Real.pi)*∫ u in (0:ℝ)..1, ‖∑' n : ℤ, quadraticPhase (a : ZMod q) (n : ZMod q) *
      thetaTerm (arcParam N β) u n‖^p)) := by
  let c := gaussianCoeff N q a β
  let F := fun x : ℝ => ‖∑' n : ℤ, modeTerm n (c n) x‖^p
  have hl := polynomial_moment_limit c (gaussianCoeff_summable N q a β hN) p
  have hpi : (2*Real.pi) ≠ 0 := by positivity
  have hterm (u : ℝ) (n : ℤ) : modeTerm n (c n) ((2*Real.pi)*u) =
      quadraticPhase (a : ZMod q) ((-n : ℤ) : ZMod q) *
        thetaTerm (arcParam N β) u (-n) := by
    have h := physical_phase_match (q := q) a (-n) N β (-((2*Real.pi)*u)) hN
    rw [show - -((2*Real.pi)*u)/(2*Real.pi) = u by field_simp] at h
    rw [h]
    change gaussianCoeff N q a β n * gaussianCharacter n _ = _
    rw [gaussianCoeff_mul_character]
    push_cast
    ring_nf
  have he (u : ℝ) : F ((2*Real.pi)*u) = ‖∑' n : ℤ, quadraticPhase (a : ZMod q)
      (n : ZMod q) * thetaTerm (arcParam N β) u n‖^p := by
    dsimp [F]
    simp_rw [hterm]
    apply congrArg (fun z : ℂ => ‖z‖^p)
    exact (Equiv.neg ℤ).tsum_eq (fun n : ℤ => quadraticPhase (a:ZMod q) (n:ZMod q) *
      thetaTerm (arcParam N β) u n)
  have hsub := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := (1:ℝ)) F (2*Real.pi)
  simp only [smul_eq_mul,mul_zero,mul_one,he] at hsub
  rw [hsub]
  exact hl

end ShortStrip
end

/- ProjectionScalar -/
section
open scoped ComplexConjugate
namespace OMA.S_mo_278904.PositiveModes

theorem projection_scalar (m : ℕ) (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ z f : ℂ,
      ‖z‖^(2*m) ≤ K*‖f‖^(2*m) + 2*((z * conj (z-f))^m).re := by
  let F := fun w : ℂ => ((conj (1-w))^m).re
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hhalf : 1/2 < F 0 := by simp [F]; norm_num
  have he := hc.continuousAt.eventually (lt_mem_nhds hhalf)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  let D := ε⁻¹
  let K := D^(2*m) + 2*(D*(D+1))^m
  have hD : 0 < D := inv_pos.mpr hε
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro z f
  by_cases hz : z = 0
  · subst z
    simp [zero_pow (by omega : 2*m ≠ 0),zero_pow hm.ne',mul_nonneg hK.le (pow_nonneg (norm_nonneg f) _)]
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hs : ‖f/z‖ < ε
  · have hh : 1/2 < F (f/z) := hball (by simpa [Metric.mem_ball,dist_zero_right] using hs)
    have hzsub : z-f = z*(1-f/z) := by field_simp
    have hid : z*conj (z-f) = ((‖z‖^2:ℝ):ℂ)*conj (1-f/z) := by
      rw [hzsub,map_mul,←mul_assoc,Complex.mul_conj,Complex.sq_norm]
    rw [hid,mul_pow,←Complex.ofReal_pow,Complex.re_ofReal_mul,←pow_mul]
    change ‖z‖^(2*m) ≤ K*‖f‖^(2*m) + 2*(‖z‖^(2*m)*F (f/z))
    nlinarith [mul_nonneg (pow_nonneg (norm_nonneg z) (2*m)) (sub_nonneg.mpr hh.le),
      mul_nonneg hK.le (pow_nonneg (norm_nonneg f) (2*m))]
  · rw [norm_div,not_lt] at hs
    have hzf : ‖z‖ ≤ D*‖f‖ := by
      dsimp [D]; rw [←div_eq_inv_mul]; apply (le_div_iff₀ hε).mpr
      linarith [(le_div_iff₀ hnz).mp hs]
    have hsub : ‖z-f‖ ≤ (D+1)*‖f‖ := by linarith [norm_sub_le z f]
    have hab : ‖z*conj (z-f)‖ ≤ (D*(D+1))*‖f‖^2 := by
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_mul hzf hsub (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hzf (2*m)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hab m
    rw [mul_pow] at h1
    rw [mul_pow,←pow_mul] at h2
    have h3 := Complex.abs_re_le_norm ((z*conj (z-f))^m)
    rw [norm_pow] at h3
    dsimp [K]
    nlinarith [neg_le_abs ((z*conj (z-f))^m).re]

end OMA.S_mo_278904.PositiveModes
end

/- HalflineProjection -/
section
open MeasureTheory
open scoped ComplexConjugate
namespace OMA.S_mo_278904.PositiveModes

end OMA.S_mo_278904.PositiveModes
end

/- TailProjection -/
section
open MeasureTheory
open scoped ComplexConjugate
namespace OMA.S_mo_278904.PositiveModes

theorem modes_reflect_at (cut : ℤ) (s : Finset ℤ) (c : ℤ → ℂ) (hs : ∀ k ∈ s, k ≤ cut) :
    Modes (-cut) (fun x => conj (-positivePoly s c x)) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : (fun x => conj (-positivePoly ∅ c x)) = 0 := by funext x; simp [positivePoly]
    rw [he]; exact .zero
  | @insert k s hk ih =>
    have he : (fun x => conj (-positivePoly (insert k s) c x)) =
        modeTerm (-k) (-conj (c k)) + (fun x => conj (-positivePoly s c x)) := by
      funext x
      simp only [positivePoly,Finset.sum_insert hk,map_neg,map_add,map_mul,←Complex.exp_conj,
        Complex.conj_I,Complex.conj_ofReal,Pi.add_apply,modeTerm,Int.cast_neg]
      push_cast
      ring_nf
    rw [he]; apply Modes.add
    · exact .term _ _ (neg_le_neg (hs _ (by simp)))
    · exact ih (fun n hn => hs _ (by simp [hn]))

theorem tail_bound (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (cut : ℤ) (s : Finset ℤ) (c : ℤ → ℂ),
      (∫ x in (0:ℝ)..2*Real.pi, ‖positivePoly (s.filter (fun k => cut<k)) c x‖^(2*m)) ≤
      C*(∫ x in (0:ℝ)..2*Real.pi, ‖positivePoly s c x‖^(2*m)) := by
  obtain ⟨K,hK,hk⟩ := projection_scalar m hm
  refine ⟨K,hK,?_⟩
  intro cut s c
  let posS := s.filter (fun k => cut<k)
  let negS := s.filter (fun k => ¬cut<k)
  let g := positivePoly posS c
  let f := positivePoly s c
  let h := positivePoly negS c
  have split (x : ℝ) : f x = g x + h x := by
    exact (Finset.sum_filter_add_sum_filter_not s (fun k => cut<k) _).symm
  have hg : Modes (cut+1) g := modes_poly _ _ (fun k hk' => by
    have := (Finset.mem_filter.mp hk').2; omega)
  have hh : Modes (-cut) (fun x => conj (-h x)) := modes_reflect_at cut _ _ (fun k h => by
    have := (Finset.mem_filter.mp h).2; omega)
  let corr := (g * (fun x => conj (-h x))) ^ m
  have hc : Modes ((m:ℤ)*((cut+1)+(-cut))) corr := (hg.mul hh).pow m
  have hz := hc.mean_zero (by rw [show cut+1+-cut=1 by ring,mul_one]; exact_mod_cast hm)
  let T := 2*Real.pi
  have hi := hc.cont.intervalIntegrable (μ := volume) 0 T
  have hzero : (∫ x in 0..T, (corr x).re) = 0 := by
    change (∫ x in 0..T, RCLike.reCLM (corr x)) = 0
    rw [RCLike.reCLM.intervalIntegral_comp_comm hi, hz]
    simp
  have hcf : Continuous f := by unfold f positivePoly; fun_prop
  have h₁ := (hg.cont.norm.pow (2*m)).intervalIntegrable (μ := volume) 0 T
  have h₂ := ((continuous_const (y := K)).mul (hcf.norm.pow (2*m))).intervalIntegrable (μ := volume) 0 T
  have h₃ := ((continuous_const (y := (2:ℝ))).mul (Complex.continuous_re.comp hc.cont)).intervalIntegrable (μ := volume) 0 T
  change IntervalIntegrable (fun x => K*‖f x‖^(2*m)) volume 0 T at h₂
  change IntervalIntegrable (fun x => 2*(corr x).re) volume 0 T at h₃
  have hdom (x : ℝ) : ‖g x‖^(2*m) ≤ K*‖f x‖^(2*m)+2*(corr x).re := by
    have he : g x - f x = -h x := by rw [split]; abel
    simpa only [he, corr,Pi.pow_apply,Pi.mul_apply] using hk (g x) (f x)
  calc
    _ ≤ ∫ x in 0..T, K*‖f x‖^(2*m)+2*(corr x).re :=
      intervalIntegral.integral_mono_on (by dsimp [T]; positivity) h₁ (h₂.add h₃) (fun x _ => hdom x)
    _ = _ := by rw [intervalIntegral.integral_add h₂ h₃,intervalIntegral.integral_const_mul,
                        intervalIntegral.integral_const_mul,hzero,mul_zero,add_zero]

end OMA.S_mo_278904.PositiveModes
end

/- FiniteProjection -/
section

open MeasureTheory
namespace OMA.S_mo_278904.PositiveModes

theorem norm_sub_power (z w : ℂ) (p : ℕ) :
    ‖z-w‖^p ≤ (2:ℝ)^p*(‖z‖^p+‖w‖^p) := by
  have h : ‖z-w‖ ≤ 2*max ‖z‖ ‖w‖ := by
    linarith [norm_sub_le z w, le_max_left ‖z‖ ‖w‖, le_max_right ‖z‖ ‖w‖]
  apply (pow_le_pow_left₀ (norm_nonneg _) h p).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖z‖ ‖w‖ with h' | h'
  · rw [max_eq_right h']; exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
  · rw [max_eq_left h']; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)

/-- Uniform interval projection for arbitrary finite complex trigonometric polynomials. -/
theorem finite_interval_bound (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0<C ∧ ∀ (s : Finset ℤ) (c : ℤ → ℂ) (j : ℤ), 0 ≤ j →
      (∫ x in (0:ℝ)..2*Real.pi, ‖∑ n ∈ s, if 0<n ∧ n≤j then modeTerm n (c n) x else 0‖^(2*m))
        ≤ C*(∫ x in (0:ℝ)..2*Real.pi, ‖positivePoly s c x‖^(2*m)) := by
  obtain ⟨K,hK,h⟩ := tail_bound m hm
  let A := (2:ℝ)^(2*m)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*(K+K),by positivity,?_⟩
  intro s c j hj
  let G := fun l : ℤ => positivePoly (s.filter (fun n => l<n)) c
  have hsplit (x : ℝ) :
      (∑ n ∈ s, if 0<n ∧ n≤j then modeTerm n (c n) x else 0) = G 0 x - G j x := by
    dsimp [G,positivePoly]
    simp only [Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    unfold modeTerm
    by_cases ht : j < n
    · simp [ht, (lt_of_le_of_lt hj ht), not_le.mpr ht]
    · simp [ht, le_of_not_gt ht]
  let T := 2*Real.pi
  have hc (l : ℤ) : Continuous (G l) := by unfold G positivePoly; fun_prop
  have hi (l : ℤ) : IntervalIntegrable (fun x => ‖G l x‖^(2*m)) volume 0 T :=
    ((hc l).norm.pow _).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun x => ‖G 0 x-G j x‖^(2*m)) volume 0 T :=
    (((hc 0).sub (hc j)).norm.pow _).intervalIntegrable _ _
  let I := ∫ x in 0..T, ‖positivePoly s c x‖^(2*m)
  have hsum := add_le_add (h 0 s c) (h j s c)
  simp_rw [hsplit]
  calc
    _ ≤ ∫ x in 0..T, A*(‖G 0 x‖^(2*m)+‖G j x‖^(2*m)) :=
      intervalIntegral.integral_mono_on (by dsimp [T]; positivity) hd (((hi 0).add (hi j)).const_mul A)
        (fun x _ => norm_sub_power _ _ _)
    _ = A*((∫ x in 0..T, ‖G 0 x‖^(2*m))+(∫ x in 0..T, ‖G j x‖^(2*m))) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi 0) (hi j)]
    _ ≤ A*(K*I+K*I) := mul_le_mul_of_nonneg_left hsum hA.le
    _ = _ := by dsimp [I,T]; ring

end OMA.S_mo_278904.PositiveModes
end

/- GaussianProjection -/
section

open Complex Finset MeasureTheory Filter
open scoped Topology

namespace ShortStrip

open QuadraticGauss
open OMA.S_mo_278904.PositiveModes

/-- The positive labels in a symmetric truncation of size M that are at most j
are exactly i+1 for i in `range j`. -/
theorem filtered_symmetric_Icc_eq_image_range {M j : ℕ} (hjm : j ≤ M) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun n : ℤ => 0 < n ∧ n ≤ (j : ℤ)) =
      (Finset.range j).image (fun i : ℕ => (i : ℤ) + 1) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hnpos, hnj⟩
    refine ⟨(n - 1).toNat, ?_, ?_⟩
    · have ht := Int.toNat_of_nonneg (by omega : 0 ≤ n - 1)
      omega
    · have ht := Int.toNat_of_nonneg (by omega : 0 ≤ n - 1)
      omega
  · rintro ⟨i, hij, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- The finite positive Gaussian projection is the initial sum with its physical
Gaussian amplitude and positive quadratic phase. -/
theorem gaussian_initialSum_eq_filtered_interval {M j : ℕ} (hjm : j ≤ M)
    (N q a β x : ℝ) :
    initialSum (fun i : ℕ =>
      (Real.exp (-Real.pi * (((i : ℝ) / N) ^ 2)) : ℝ) •
        OMA.S_mo_278904.phaseTerm i x (2 * Real.pi * (a / q + β))) j =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if 0 < n ∧ n ≤ (j : ℤ) then
          gaussianCoeff N q a β n * gaussianCharacter n x else 0 := by
  classical
  calc
    initialSum (fun i : ℕ =>
        (Real.exp (-Real.pi * (((i : ℝ) / N) ^ 2)) : ℝ) •
          OMA.S_mo_278904.phaseTerm i x (2 * Real.pi * (a / q + β))) j =
        ∑ i ∈ Finset.range j,
          gaussianCoeff N q a β ((i + 1 : ℕ) : ℤ) *
            gaussianCharacter ((i + 1 : ℕ) : ℤ) x := by
      unfold initialSum
      apply Finset.sum_congr rfl
      intro i hi
      have hterm := gaussianCoeff_mul_character N q a β ((i + 1 : ℕ) : ℤ) x
      simpa [OMA.S_mo_278904.phaseTerm, gaussianCharacter, smul_eq_mul] using hterm.symm
    _ = ∑ n ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
          (fun n : ℤ => 0 < n ∧ n ≤ (j : ℤ)),
          gaussianCoeff N q a β n * gaussianCharacter n x := by
      rw [filtered_symmetric_Icc_eq_image_range hjm, Finset.sum_image]
      · rfl
      · intro i hi k hk hik
        exact_mod_cast (add_right_cancel hik : (i : ℤ) = k)
    _ = ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if 0 < n ∧ n ≤ (j : ℤ) then
            gaussianCoeff N q a β n * gaussianCharacter n x else 0 := by
      rw [Finset.sum_filter]

/-- Gaussian moment transfer from the uniform finite-polynomial interval projection
estimate to the signed full Gaussian series. The projection constant is uniform in all
arc data and cutoffs; the factor 2π is the spatial Jacobian. -/
theorem gaussian_projection_moment_transfer (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a : ℤ) {N β : ℝ},
      0 < N → ∀ j : ℕ,
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        ‖initialSum (fun i : ℕ =>
          (Real.exp (-Real.pi * (((i : ℝ) / N) ^ 2)) : ℝ) •
            OMA.S_mo_278904.phaseTerm i x
              (2 * Real.pi * ((a : ℝ) / q + β))) j‖ ^ (2 * m)) ≤
        (2 * Real.pi) * C *
          ∫ u in (0 : ℝ)..1,
            ‖∑' n : ℤ, quadraticPhase (a : ZMod q) (n : ZMod q) *
              thetaTerm (arcParam N β) u n‖ ^ (2 * m) := by
  obtain ⟨C, hC, hproj⟩ := OMA.S_mo_278904.PositiveModes.finite_interval_bound m hm
  refine ⟨C, hC, ?_⟩
  intro q _ a N β hN j
  let c : ℤ → ℂ := gaussianCoeff N (q : ℝ) (a : ℝ) β
  let Q (M : ℕ) : ℝ :=
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      ‖positivePoly (Finset.Icc (-(M : ℤ)) (M : ℤ)) c x‖ ^ (2 * m)
  have hlim := gaussian_moment_limit (q := q) a N β hN (2 * m)
  have hlimC : Tendsto (fun M : ℕ => C * Q M) atTop
      (𝓝 (C * ((2 * Real.pi) *
        ∫ u in (0 : ℝ)..1, ‖∑' n : ℤ, quadraticPhase (a : ZMod q) (n : ZMod q) *
          thetaTerm (arcParam N β) u n‖ ^ (2 * m)))) := by
    dsimp [Q, c]
    exact (tendsto_const_nhds.mul hlim)
  have hbound : ∀ᶠ M : ℕ in atTop,
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        ‖initialSum (fun i : ℕ =>
          (Real.exp (-Real.pi * (((i : ℝ) / N) ^ 2)) : ℝ) •
            OMA.S_mo_278904.phaseTerm i x
              (2 * Real.pi * ((a : ℝ) / q + β))) j‖ ^ (2 * m)) ≤ C * Q M := by
    filter_upwards [eventually_ge_atTop j] with M hjM
    have hleft := gaussian_initialSum_eq_filtered_interval hjM N (q : ℝ) (a : ℝ) β
    have hInt :
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          ‖initialSum (fun i : ℕ =>
            (Real.exp (-Real.pi * (((i : ℝ) / N) ^ 2)) : ℝ) •
              OMA.S_mo_278904.phaseTerm i x
                (2 * Real.pi * ((a : ℝ) / q + β))) j‖ ^ (2 * m)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          ‖∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            if 0 < k ∧ k ≤ (j : ℤ) then modeTerm k (c k) x else 0‖ ^ (2 * m) := by
      apply intervalIntegral.integral_congr
      intro x hx
      simpa [c, modeTerm, gaussianCharacter] using
        congrArg (fun z : ℂ => ‖z‖ ^ (2 * m)) (hleft x)
    rw [hInt]
    exact hproj (Finset.Icc (-(M : ℤ)) (M : ℤ)) c (j : ℤ) (by positivity)
  have hle := ge_of_tendsto hlimC hbound
  have hcomm : C * ((2 * Real.pi) *
      ∫ u in (0 : ℝ)..1, ‖∑' n : ℤ, quadraticPhase (a : ZMod q) (n : ZMod q) *
        thetaTerm (arcParam N β) u n‖ ^ (2 * m)) =
      (2 * Real.pi) * C *
        ∫ u in (0 : ℝ)..1, ‖∑' n : ℤ, quadraticPhase (a : ZMod q) (n : ZMod q) *
          thetaTerm (arcParam N β) u n‖ ^ (2 * m) := by ring
  exact hcomm ▸ hle


end ShortStrip
end

/- SharpEstimate -/
section

open ShortStrip
namespace OMA.S_mo_278904

theorem physical_transfer (m : ℕ) (hm : 0 < m) : SharpGaussianTransfer m := by
  obtain ⟨C,hC,hproj⟩ := gaussian_projection_moment_transfer m hm
  let A := (2*Real.exp Real.pi)^(2*m)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*((2*Real.pi)*C),by positivity,?_⟩
  intro N hn q _ a β
  let y := 2*Real.pi*((a:ℝ)/q+β)
  let M := ((2*Real.pi)*C)*gaussianEvenMoment m q a N β
  have hM : 0 ≤ M := mul_nonneg (by positivity) (gaussianEvenMoment_nonneg ..)
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hr := gaussian_integral_recovery (2*m) N hn (fun i x => phaseTerm i x y)
    (fun i => by unfold phaseTerm; fun_prop) M hM
    (fun j _ => hproj (q := q) a (β := β) hN j)
  simp_rw [initialSum_phaseTerm] at hr
  exact hr.trans_eq (by dsimp [A,M]; ring)

/-- The exact statement, with both constants chosen independently of N. -/
theorem sharp_estimate : ∀ r p : ℝ, 1 < r → r < 2 → 4 < p → p ≤ 6 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * scale p r N ≤ moment p r N ∧ moment p r N ≤ C * scale p r N :=
  full_range_from_even_transfer (physical_transfer 2 (by norm_num))
    (physical_transfer 3 (by norm_num))

end OMA.S_mo_278904
end

theorem OMA.solution : type_of% @OMA.S_mo_278904.main := OMA.S_mo_278904.sharp_estimate
