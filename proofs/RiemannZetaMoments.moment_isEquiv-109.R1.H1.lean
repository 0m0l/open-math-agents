import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
open Complex renaming log → 𝒥,exp → 𝒩,continuous_ofReal → 𝒲,Gamma → 𝒵,GammaSeq → 𝒶,div_ofNat_re → 𝒷,norm_cpow_eq_rpow_re_of_pos → 𝒽,norm_natCast_cpow_of_pos → 𝓀,norm_of_nonneg → 𝓅,exp_add → 𝓆,normSq_apply → 𝓉,norm_exp → 𝓌,ofReal_neg → 𝓏,sin → 𝓐,neg_pi_div_two_lt_arg_iff → 𝓓,Gamma_ne_zero_of_re_pos → 𝓗,integral_boundary_rect_eq_zero_of_differentiableOn → 𝓘,arg_lt_pi_div_two_iff → 𝓚,cpow_def_of_ne_zero → 𝓜,im_le_norm → 𝓣,normSq_eq_norm_sq → 𝓦,re → 𝓩,div_ofReal_re → 𝓬,ext → 𝓮,norm_I → 𝓰,mul_re → 𝓱,conj_ofReal → 𝓶,re_le_norm → 𝓹,conj_ofNat → 𝓺,norm_le_abs_re_add_abs_im → 𝓻,ofReal_re → 𝓼,differentiableOn_dslope → 𝓽,one_re → 𝔇,inv_re → 𝔈,add_re → 𝔉,add_im → 𝔊,log_ofReal_mul → 𝔓,abs_re_le_norm → 𝔔,abs_im_le_norm → 𝔖,norm_natCast → 𝔜,div_ofNat_im → 𝔞,norm_ofNat → 𝔥,natCast_im → 𝔦,ofReal_im → 𝔧,norm_real → 𝔨,exp_zero → 𝔮,cpow_add → 𝔯,log_mul → 𝔰,sub_re → 𝔳,mul_im → 𝔴,inv_im → 𝔵,I_re → 𝕄,im → 𝕊,zero_re → 𝕕,zero_im → 𝕖,two_sin → 𝕗,one_mem_slitPlane → 𝕘,ofReal_sub → 𝕙,ofReal_ofNat → 𝕚,ofReal_natCast → 𝕛,ofReal_mul → 𝕜,ofReal_log → 𝕝,ofReal_div → 𝕞,norm_log_one_add_sub_self_le → 𝕟,norm_log_one_add_half_le_self → 𝕠,norm_conj → 𝕡,normSq_nonneg → 𝕢,neg_re → 𝕣,neg_im → 𝕤,ne_zero_of_re_pos → 𝕥,natCast_re → 𝕦,natCast_log → 𝕧,mul_I_re → 𝕨,log_one → 𝕩,log_I → 𝕪,exp_sum → 𝕫,exp_neg → 𝕬,exp_ne_zero → 𝕭,exp_log → 𝕮,exp_conj → 𝕯,cpow_zero → 𝕰,cpow_sub → 𝕱,cpow_neg → 𝕲,cpow_conj → 𝕳,continuous_im → 𝕴,conj_I → 𝕵,arg_real_mul → 𝕶,arg_ofReal_of_nonneg → 𝕷,arg_I → 𝕸,I_sq → 𝕹,I_im → 𝕺,Gamma_mul_Gamma_one_sub → 𝕻,Gamma_eq_integral → 𝕼,Gamma_conj → 𝕽,GammaIntegral → 𝕾
open Filter.Eventually renaming of_forall → 𝓴
open Finset renaming range → 𝒦,mem_filter → 𝒯,sum_le_sum → 𝒴,Ioc → 𝒻,Icc → 𝓊,mem_Ioc → 𝓋,sum_le_sum_of_subset_of_nonneg → 𝓍,mul_sum → 𝓔,sum_congr → 𝓨,mem_Icc → 𝓲,prod_ne_zero_iff → 𝔑,card_eq_sum_ones → 𝔒,sum_sub_distrib → 𝔘,sum_neg_distrib → 𝔙,sum_range_sub → 𝔡,sum_filter → 𝔫,range_mono → 𝔬,card_empty → 𝔭,sum_mul → 𝔹,sum_range_one → 𝕿,sum_range_add → 𝖀,sum_nonneg → 𝖁,sum_filter_add_sum_filter_not → 𝖂,sum_fiberwise_of_maps_to → 𝖃,sum_const → 𝖄,sum_comm → 𝖅,sum_add_distrib → 𝖆,prod_div_distrib → 𝖇,prod_congr → 𝖈,mem_range → 𝖉,mem_image_of_mem → 𝖊,card_le_card_of_injOn → 𝖋,card_le_card → 𝖌,card_filter_add_card_filter_not → 𝖍,card_bij → 𝖎
open Function renaming comp_def → 𝓥
open Nat renaming cast_nonneg → 𝒬,sqrt → 𝒱,cast_pos → 𝓈,dvd_of_mem_divisors → 𝓖,cast_ne_zero → 𝓫,div_lt_iff_lt_mul → 𝓵,add_right_cancel → 𝓸,pos_of_ne_zero → 𝓾,div_mul_cancel → 𝓿,cast_one → 𝔄,le_add_right → 𝔅,zero_lt_one → 𝔎,cast_zero → 𝔚,pos_of_mem_divisors → 𝔟,ne_of_gt → 𝔢,cast_add → 𝔣,div_le_div_right → 𝔪,add_sub_cancel → 𝔲,succ_le_of_lt → 𝔷,divisors_zero → 𝔸,succ_ne_zero → 𝕁,mem_divisors → 𝕂,div_div_self → 𝕃,floor_mono → 𝕆,succ_pos → 𝕍,sqrt_le' → 𝕎,le_floor → 𝕏,floor_le → 𝕐,cast_sub → 𝕒,card_Icc → 𝕓
open Real renaming exp → 𝒜,sqrt → 𝒞,log → 𝒢,exp_pos → 𝒪,exp_le_exp → 𝒰,pi_pos → 𝒳,rpow_nonneg → 𝒸,Gamma → 𝒹,exp_add → 𝒾,arctan → 𝒿,exp_nonneg → 𝓁,sqrt_pos → 𝓂,log_div → 𝓇,summable_pow_mul_exp_neg_nat_mul → 𝓎,two_pi_pos → 𝓑,Gamma_pos_of_pos → 𝓙,sqrt_nonneg → 𝓛,log_nonneg → 𝓠,log_le_log → 𝓢,rpow_two → 𝓧,norm_eq_abs → 𝓪,sq_sqrt → 𝓭,pi_lt_four → 𝓯,le_sqrt_of_sq_le → 𝓳,rpow_def_of_pos → 𝓷,log_pos → 𝔀,sqrt_le_sqrt → 𝔁,rpow_le_rpow_of_exponent_le → 𝔂,rpow_le_rpow_of_exponent_ge → 𝔃,summable_one_div_nat_pow → 𝔍,two_le_pi → 𝔏,log_le_sub_one_of_pos → 𝔐,rpow_neg → 𝔗,tendsto_sqrt_atTop → 𝔛,sqrt_le_self_iff → 𝔤,rpow_natCast → 𝔱,sqrt_le_iff → 𝔶,log_nonpos → 𝔾,arctan_neg → 𝕀,tsum_le_of_sum_le → 𝖑,sqrt_one → 𝖒,sqrt_eq_rpow → 𝖓,rpow_zero → 𝖔,rpow_pos_of_pos → 𝖕,rpow_one → 𝖖,rpow_ofNat → 𝖗,rpow_le_one_of_one_le_of_nonpos → 𝖘,one_sub_inv_le_log_of_pos → 𝖙,log_mul → 𝖚,le_log_iff_exp_le → 𝖛,exp_log → 𝖜,div_rpow → 𝖝,continuous_exp → 𝖞,arctan_inv_of_pos → 𝖟,Gamma_eq_integral → Ā


/-!
# The balanced approximate functional equation for zeta squared

Target: RiemannZetaMoments.moment_isEquiv-109.R1.H1.
Environment: Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474;
formal-conjectures 9097e2f.

The proof uses a pole-canceling entire completion, a Gaussian Mellin contour,
finite Euler products for a uniform local Gamma-ratio bound, and elementary
divisor estimates. The exact cutoff is retained throughout. Compact-range
control supplies the all-t conclusion, including t = 0.

Classical source for the statement: Conrey--Ghosh, arXiv:math/9807187, page 2.
All analytic and arithmetic ingredients needed for this implementation are
proved below or supplied by the pinned Mathlib import closure.
-/

/- ## Base -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

noncomputable def critical (t : ℝ) : ℂ := (1 / 2 : ℂ) + I * t

noncomputable def gammaRatio (t : ℝ) : ℂ :=
  conj (Gammaℝ (critical t)) / Gammaℝ (critical t)

def divisorCoeff (n : ℕ) : ℕ := n.divisors.card

noncomputable def dirichletPoly (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ 𝒦            N,
    (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t)

noncomputable def cutoff (t : ℝ) : ℕ := ⌊t / (2 * π)⌋₊

noncomputable def mainPoly (t : ℝ) : ℂ := dirichletPoly (cutoff t) t

noncomputable def error (t : ℝ) : ℂ :=
  riemannZeta (critical t) ^ 2 -
    (mainPoly t + gammaRatio t ^ 2 * conj (mainPoly t))

end P90

/- ## GammaPhase -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

@[simp] lemma critical_re (t : ℝ) : (critical t).re = 1 / 2 := by
  simp [critical]

@[simp] lemma critical_im (t : ℝ) : (critical t).im = t := by
  simp [critical]

lemma critical_re_pos (t : ℝ) : 0 < (critical t).re := by
  rw [critical_re]
  norm_num

lemma critical_ne_zero (t : ℝ) : critical t ≠ 0 := by
  intro h
  have := congrArg 𝓩          h
  simpa using this

lemma critical_ne_one (t : ℝ) : critical t ≠ 1 := by
  intro h
  have := congrArg 𝓩          h
  norm_num at this

@[simp] lemma conj_critical (t : ℝ) : conj (critical t) = critical (-t) := by
  apply 𝓮           <;> simp [critical]

lemma one_sub_critical (t : ℝ) : 1 - critical t = conj (critical t) := by
  apply 𝓮           <;> simp [critical] <;> ring

lemma continuous_critical : Continuous critical := by
  exact continuous_const.add (continuous_const.mul 𝒲                        )

lemma gamma_critical_ne_zero (t : ℝ) : Gammaℝ (critical t) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (critical_re_pos t)

@[simp] lemma norm_gammaRatio (t : ℝ) : ‖gammaRatio t‖ = 1 := by
  rw [gammaRatio, norm_div, norm_conj, div_self]
  exact norm_ne_zero_iff.mpr (gamma_critical_ne_zero t)

@[simp] lemma norm_gammaRatio_pow (t : ℝ) (n : ℕ) : ‖gammaRatio t ^ n‖ = 1 := by
  rw [norm_pow, norm_gammaRatio, one_pow]

lemma norm_gammaRatio_pow_mul (t : ℝ) (n : ℕ) (z : ℂ) :
    ‖gammaRatio t ^ n * z‖ = ‖z‖ := by
  rw [norm_mul, norm_gammaRatio_pow, one_mul]

lemma norm_gammaRatio_pow_mul_conj (t : ℝ) (n : ℕ) (z : ℂ) :
    ‖gammaRatio t ^ n * conj z‖ = ‖z‖ := by
  rw [norm_gammaRatio_pow_mul, norm_conj]

lemma differentiableAt_GammaReal_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have he : (fun z : ℂ => (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by
    funext z
    exact inv_inv (Gammaℝ z)
  rw [he] at h
  exact h

lemma continuousAt_GammaReal_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt Gammaℝ s :=
  (differentiableAt_GammaReal_of_re_pos hs).continuousAt

lemma continuous_zeta_critical : Continuous (fun t : ℝ => riemannZeta (critical t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (differentiableAt_riemannZeta (critical_ne_one t)).continuousAt.comp
    continuous_critical.continuousAt

lemma continuous_zeta_critical_pow (n : ℕ) :
    Continuous (fun t : ℝ => riemannZeta (critical t) ^ n) :=
  continuous_zeta_critical.pow n

lemma GammaReal_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have harg : ((π : ℝ) : ℂ).arg ≠ π := by
    rw [𝕷                            𝒳.le          ]
    exact Real.pi_ne_zero.symm
  have hexp : -conj s / 2 = conj (-s / 2) := by
    rw [map_div₀, map_neg, 𝓺                 ]
  have hdiv : conj s / 2 = conj (s / 2) := by
    rw [map_div₀, 𝓺                 ]
  rw [Gammaℝ_def, Gammaℝ_def, hexp, hdiv, 𝕳                 _ _ harg,
    𝕽                 , map_mul, 𝓶                  ]

@[simp] lemma half_critical_re (t : ℝ) : (critical t / 2).re = 1 / 4 := by
  rw [𝒷                   , critical_re]
  norm_num

lemma half_critical_re_pos (t : ℝ) : 0 < (critical t / 2).re := by
  rw [half_critical_re]
  norm_num

end P90

/- ## GammaCrude -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

lemma norm_Gamma_le_real_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖𝒵             s‖ ≤ 𝒹          s.re := by
  rw [𝕼                         hs, Ā                      hs, 𝕾                    ]
  calc
    _ ≤ ∫ x : ℝ in Ioi 0,
        ‖(𝒜        (-x) : ℂ) * (x : ℂ) ^ (s - 1)‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [norm_mul, 𝓅                      (𝒪            (-x)).le,
        𝒽                                   hx]
      simp

lemma norm_complex_sin_le_exp_abs_im (z : ℂ) :
    ‖𝓐           z‖ ≤ 𝒜        |z.im| := by
  have h : 2 * ‖𝓐           z‖ ≤ 𝒜        z.im + 𝒜        (-z.im) := by
    calc
      2 * ‖𝓐           z‖ = ‖(2 : ℂ) * 𝓐           z‖ := by
        rw [norm_mul]
        norm_num
      _ = ‖𝒩           (-z * I) - 𝒩           (z * I)‖ := by
        rw [𝕗              , norm_mul, 𝓰             , mul_one]
      _ ≤ 𝒜        z.im + 𝒜        (-z.im) := by
        simpa only [𝓌               , 𝕨               , 𝕤             , neg_neg] using
          norm_sub_le (𝒩           (-z * I)) (𝒩           (z * I))
  have h₁ : 𝒜        z.im ≤ 𝒜        |z.im| :=
    𝒰.mpr               (le_abs_self z.im)
  have h₂ : 𝒜        (-z.im) ≤ 𝒜        |z.im| :=
    𝒰.mpr               (neg_le_abs z.im)
  linarith

lemma Gamma_inverse_reflection {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    (𝒵             s)⁻¹ =
      𝒵             (1 - s) * 𝓐           ((π : ℂ) * s) / (π : ℂ) := by
  have hs1 : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have hg : 𝒵             s ≠ 0 := 𝓗                               hs
  have hg' : 𝒵             (1 - s) ≠ 0 := 𝓗                               hs1
  have he := 𝕻                               s
  have hsin : 𝓐           ((π : ℂ) * s) ≠ 0 := by
    intro hzero
    rw [hzero, div_zero] at he
    exact (mul_ne_zero hg hg') he
  have hprod : 𝒵             s * 𝒵             (1 - s) *
      𝓐           ((π : ℂ) * s) = (π : ℂ) := (eq_div_iff hsin).mp he
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mpr
  conv_lhs => rw [← hprod]
  calc
    _ = ((𝒵             s)⁻¹ * 𝒵             s) *
        (𝒵             (1 - s) * 𝓐           ((π : ℂ) * s)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hg, one_mul]

lemma norm_inverse_Gamma_le {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    ‖(𝒵             s)⁻¹‖ ≤
      (𝒹          (1 - s.re) / π) * 𝒜        (π * |s.im|) := by
  have hs1 : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have hg := norm_Gamma_le_real_Gamma_of_re_pos hs1
  have hsin := norm_complex_sin_le_exp_abs_im ((π : ℂ) * s)
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul,
    abs_of_pos 𝒳          ] at hsin
  simp only [sub_re, one_re] at hg
  rw [Gamma_inverse_reflection hs hs', norm_div, norm_mul,
    𝓅                      𝒳.le          ]
  calc
    _ ≤ (𝒹          (1 - s.re) * 𝒜        (π * |s.im|)) / π := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul hg hsin (norm_nonneg _) (𝓙                     (by linarith)).le)
        𝒳.le          
    _ = _ := by ring

@[simp] lemma half_critical_im (t : ℝ) : (critical t / 2).im = t / 2 := by
  rw [𝔞                   , critical_im]

lemma norm_inverse_Gamma_half_critical_le (t : ℝ) :
    ‖(𝒵             (critical t / 2))⁻¹‖ ≤
      (𝒹          (3 / 4) / π) * 𝒜        (π * |t| / 2) := by
  have h := norm_inverse_Gamma_le (half_critical_re_pos t)
    (show (critical t / 2).re < 1 by rw [half_critical_re]; norm_num)
  simpa only [half_critical_re, half_critical_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, mul_div_assoc] using h

lemma norm_GammaReal_le {s : ℂ} (hs : 0 < s.re) :
    ‖Gammaℝ s‖ ≤ π ^ (-s.re / 2) * 𝒹          (s.re / 2) := by
  have hs2 : 0 < (s / 2).re := by
    rw [𝒷                   ]
    exact div_pos hs (by norm_num)
  have h := norm_Gamma_le_real_Gamma_of_re_pos hs2
  rw [𝒷                   ] at h
  rw [Gammaℝ_def, norm_mul, 𝒽                                   𝒳          ,
    𝒷                   , neg_re]
  exact mul_le_mul_of_nonneg_left h (𝒸                𝒳.le           _)

lemma norm_inverse_GammaReal_eq (s : ℂ) :
    ‖(Gammaℝ s)⁻¹‖ = ‖(𝒵             (s / 2))⁻¹‖ * π ^ (s.re / 2) := by
  rw [Gammaℝ_def, mul_inv_rev, norm_mul, ← 𝕲               ]
  rw [show -(-s / 2) = s / 2 by ring]
  rw [𝒽                                   𝒳          , 𝒷                   ]

lemma norm_inverse_GammaReal_critical_le (t : ℝ) :
    ‖(Gammaℝ (critical t))⁻¹‖ ≤
      (π ^ (1 / 4 : ℝ) * 𝒹          (3 / 4) / π) * 𝒜        (π * |t| / 2) := by
  rw [norm_inverse_GammaReal_eq, critical_re]
  have hpow : ((1 / 2 : ℝ) / 2) = 1 / 4 := by norm_num
  rw [hpow]
  calc
    _ ≤ ((𝒹          (3 / 4) / π) * 𝒜        (π * |t| / 2)) * π ^ (1 / 4 : ℝ) := by
      exact mul_le_mul_of_nonneg_right (norm_inverse_Gamma_half_critical_le t)
        (𝒸                𝒳.le           _)
    _ = _ := by ring

lemma norm_GammaReal_original_vertical_le (t v : ℝ) :
    ‖Gammaℝ (critical t + 2 + I * v)‖ ≤
      π ^ (-5 / 4 : ℝ) * 𝒹          (5 / 4) := by
  have hre : (critical t + 2 + I * v).re = 5 / 2 := by
    norm_num [add_re, critical_re, mul_re]
  have h := norm_GammaReal_le (show 0 < (critical t + 2 + I * v).re by rw [hre]; norm_num)
  rw [hre] at h
  norm_num only [neg_div, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
  simpa only [neg_div] using h

noncomputable def gammaVerticalConstant : ℝ :=
  (π ^ (-5 / 4 : ℝ) * 𝒹          (5 / 4)) *
    (π ^ (1 / 4 : ℝ) * 𝒹          (3 / 4) / π)

lemma gammaVerticalConstant_nonneg : 0 ≤ gammaVerticalConstant := by
  have h₁ : 0 < 𝒹          (5 / 4) := 𝓙                     (by norm_num)
  have h₂ : 0 < 𝒹          (3 / 4) := 𝓙                     (by norm_num)
  unfold gammaVerticalConstant
  exact mul_nonneg (mul_nonneg (𝒸                𝒳.le           _) h₁.le)
    (div_nonneg (mul_nonneg (𝒸                𝒳.le           _) h₂.le) 𝒳.le          )

lemma norm_GammaReal_original_vertical_ratio_le (t v : ℝ) :
    ‖Gammaℝ (critical t + 2 + I * v) / Gammaℝ (critical t)‖ ≤
      gammaVerticalConstant * 𝒜        (π * |t| / 2) := by
  rw [div_eq_mul_inv, norm_mul]
  have hpos : 0 ≤ π ^ (-5 / 4 : ℝ) * 𝒹          (5 / 4) :=
    mul_nonneg (𝒸                𝒳.le           _)
      (𝓙                     (by norm_num)).le
  calc
    _ ≤ (π ^ (-5 / 4 : ℝ) * 𝒹          (5 / 4)) *
        ((π ^ (1 / 4 : ℝ) * 𝒹          (3 / 4) / π) * 𝒜        (π * |t| / 2)) :=
      mul_le_mul (norm_GammaReal_original_vertical_le t v)
        (norm_inverse_GammaReal_critical_le t) (norm_nonneg _) hpos
    _ = _ := by unfold gammaVerticalConstant; ring

lemma norm_GammaReal_original_vertical_ratio_le_of_nonneg (t v : ℝ) (ht : 0 ≤ t) :
    ‖Gammaℝ (critical t + 2 + I * v) / Gammaℝ (critical t)‖ ≤
      gammaVerticalConstant * 𝒜        (π * t / 2) := by
  simpa only [abs_of_nonneg ht] using norm_GammaReal_original_vertical_ratio_le t v

end P90

/- ## DivisorBounds -/

namespace P90

open Finset

/-- Pair each divisor above the hyperbola with its complementary divisor below it. -/
lemma card_divisors_le_twice_small (n Y : ℕ) (hnY : n ≤ Y) :
    n.divisors.card ≤ 2 * (n.divisors.filter (· ≤ 𝒱        Y)).card := by
  by_cases hn : n = 0
  · simp [hn]
  have hlarge : (n.divisors.filter (fun d => ¬d ≤ 𝒱        Y)).card ≤
      (n.divisors.filter (fun d => d ≤ 𝒱        Y)).card := by
    apply 𝖋                            (fun d => n / d)
    · intro d hd
      obtain ⟨hdmem, hdlarge⟩ := 𝒯.mp                 hd
      have hdvd := 𝓖                       hdmem
      have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      refine 𝒯.mpr                 ⟨𝕂.mpr                ⟨Nat.div_dvd_of_dvd hdvd, hn⟩, ?_⟩
      change n / d ≤ 𝒱        Y
      by_contra hquot
      have hdlt : 𝒱        Y < d := by omega
      have hqlt : 𝒱        Y < n / d := by omega
      have hYlt := Nat.lt_succ_sqrt Y
      have hmul := Nat.mul_le_mul (𝔷                 hdlt) (𝔷                 hqlt)
      omega
    · intro a ha b hb hab
      change n / a = n / b at hab
      have ha' := 𝓖                       (𝒯.mp                 ha).1
      have hb' := 𝓖                       (𝒯.mp                 hb).1
      calc
        a = n / (n / a) := (𝕃                ha' hn).symm
        _ = n / (n / b) := by rw [hab]
        _ = b := 𝕃                hb' hn
  have hsplit := 𝖍                                     
    (s := n.divisors) (p := fun d => d ≤ 𝒱        Y)
  omega

/-- The multiples of a positive integer in an interval are counted by a difference
of floor quotients. Endpoints are excluded on the left and included on the right. -/
lemma card_multiples_Ioc (N H d : ℕ) (hd : 0 < d) :
    ((𝒻          N (N + H)).filter (fun n => d ∣ n)).card =
      (N + H) / d - N / d := by
  calc
    _ = (𝒻          (N / d) ((N + H) / d)).card := by
      apply 𝖎               (fun n _ => n / d)
      · intro n hn
        obtain ⟨hnmem, hdvd⟩ := 𝒯.mp                 hn
        obtain ⟨hNn, hnY⟩ := 𝓋.mp              hnmem
        refine 𝓋.mpr              ⟨?_, 𝔪                    hnY⟩
        rw [𝓵                     hd]
        simpa [𝓿                  hdvd] using hNn
      · intro a ha b hb hab
        have ha' := (𝒯.mp                 ha).2
        have hb' := (𝒯.mp                 hb).2
        calc
          a = (a / d) * d := (𝓿                  ha').symm
          _ = (b / d) * d := by rw [hab]
          _ = b := 𝓿                  hb'
      · intro k hk
        obtain ⟨hNk, hkY⟩ := 𝓋.mp              hk
        refine ⟨k * d, 𝒯.mpr                 ⟨𝓋.mpr              ⟨?_, ?_⟩,
          dvd_mul_left d k⟩, ?_⟩
        · exact (𝓵                     hd).mp hNk
        · exact (Nat.le_div_iff_mul_le hd).mp hkY
        · exact Nat.mul_div_cancel k hd
    _ = (N + H) / d - N / d := Nat.card_Ioc _ _

/-- A floor-quotient increment differs from its real-valued interval length by at most one. -/
lemma cast_div_sub_div_le (N H d : ℕ) (hd : 0 < d) :
    (((N + H) / d - N / d : ℕ) : ℝ) ≤ (H : ℝ) / d + 1 := by
  have hmono : N / d ≤ (N + H) / d := 𝔪                    (𝔅                N H)
  rw [𝕒            hmono]
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hupper : (((N + H) / d : ℕ) : ℝ) * d ≤ (N : ℝ) + H := by
    exact_mod_cast Nat.div_mul_le_self (N + H) d
  have hlower : (N : ℝ) < ((N / d : ℕ) + 1 : ℝ) * d := by
    exact_mod_cast ((𝓵                     hd).mp (Nat.lt_succ_self (N / d)))
  have hdiv : ((H : ℝ) / d) * d = H := div_mul_cancel₀ _ hdp.ne'
  nlinarith

/-- Small divisors can be counted by scanning a fixed initial interval. -/
lemma small_divisors_eq (n R : ℕ) (hn : n ≠ 0) :
    n.divisors.filter (· ≤ R) = (𝓊          1 R).filter (fun d => d ∣ n) := by
  ext d
  simp only [𝒯                , 𝓲             ]
  constructor
  · rintro ⟨hd, hdR⟩
    exact ⟨⟨𝔟                       hd, hdR⟩, 𝓖                       hd⟩
  · rintro ⟨⟨_, hdR⟩, hd⟩
    exact ⟨𝕂.mpr                ⟨hd, hn⟩, hdR⟩

/-- Double-count incidences between an interval and its divisors up to a fixed cutoff. -/
lemma sum_small_divisors_eq_div (N H R : ℕ) :
    (∑ n ∈ 𝒻          N (N + H), (n.divisors.filter (· ≤ R)).card) =
      ∑ d ∈ 𝓊          1 R, ((N + H) / d - N / d) := by
  calc
    _ = ∑ n ∈ 𝒻          N (N + H),
        ∑ d ∈ 𝓊          1 R, if d ∣ n then 1 else 0 := by
      apply 𝓨                rfl
      intro n hn
      have hn0 : n ≠ 0 := by have := (𝓋.mp              hn).1; omega
      rw [small_divisors_eq n R hn0, 𝔒                      , 𝔫                ]
    _ = ∑ d ∈ 𝓊          1 R,
        ∑ n ∈ 𝒻          N (N + H), if d ∣ n then 1 else 0 := 𝖅              
    _ = _ := by
      apply 𝓨                rfl
      intro d hd
      have hd0 : 0 < d := (𝓲.mp              hd).1
      simpa only [𝔒                      , 𝔫                ] using card_multiples_Ioc N H d hd0

/-- A natural-number form of the short-interval hyperbola bound. -/
lemma sum_card_divisors_Ioc_le_floor (N H : ℕ) :
    (∑ n ∈ 𝒻          N (N + H), n.divisors.card) ≤
      2 * ∑ d ∈ 𝓊          1 (𝒱        (N + H)), ((N + H) / d - N / d) := by
  calc
    _ ≤ ∑ n ∈ 𝒻          N (N + H),
        2 * (n.divisors.filter (· ≤ 𝒱        (N + H))).card := by
      apply 𝒴                
      intro n hn
      exact card_divisors_le_twice_small n (N + H) (𝓋.mp              hn).2
    _ = 2 * ∑ n ∈ 𝒻          N (N + H),
        (n.divisors.filter (· ≤ 𝒱        (N + H))).card := (𝓔              _ _ _).symm
    _ = _ := by rw [sum_small_divisors_eq_div]

/-- The divisor sum in an arbitrary interval of length `H` is bounded by its
hyperbola main term plus twice the square-root cutoff. -/
lemma sum_card_divisors_Ioc_le_harmonic (N H : ℕ) :
    (∑ n ∈ 𝒻          N (N + H), (n.divisors.card : ℝ)) ≤
      2 * (H : ℝ) * (harmonic (𝒱        (N + H)) : ℝ) +
        2 * (𝒱        (N + H) : ℝ) := by
  have hnat := sum_card_divisors_Ioc_le_floor N H
  have hcast : (∑ n ∈ 𝒻          N (N + H), (n.divisors.card : ℝ)) ≤
      2 * ∑ d ∈ 𝓊          1 (𝒱        (N + H)),
        (((N + H) / d - N / d : ℕ) : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ 2 * ∑ d ∈ 𝓊          1 (𝒱        (N + H)),
        (((N + H) / d - N / d : ℕ) : ℝ) := hcast
    _ ≤ 2 * ∑ d ∈ 𝓊          1 (𝒱        (N + H)), ((H : ℝ) / d + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply 𝒴                
      intro d hd
      exact cast_div_sub_div_le N H d (𝓲.mp              hd).1
    _ = _ := by
      have hsum : (∑ d ∈ 𝓊          1 (𝒱        (N + H)), (H : ℝ) / d) =
          (H : ℝ) * (harmonic (𝒱        (N + H)) : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
          div_eq_mul_inv, 𝓔             ]
      rw [𝖆                     , hsum]
      simp only [𝖄               , nsmul_eq_mul, mul_one, 𝕓           , 𝔲                 ]
      ring

/-- An explicit logarithmic bound for the short-interval divisor sum. -/
lemma sum_card_divisors_Ioc_le_log (N H : ℕ) :
    (∑ n ∈ 𝒻          N (N + H), (n.divisors.card : ℝ)) ≤
      2 * (H : ℝ) * (1 + 𝒢        (𝒱        (N + H))) +
        2 * (𝒱        (N + H) : ℝ) := by
  apply (sum_card_divisors_Ioc_le_harmonic N H).trans
  have hH : (0 : ℝ) ≤ 2 * (H : ℝ) := by positivity
  exact add_le_add
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hH) le_rfl

end P90

/- ## DivisorSeries -/

namespace P90

open Complex Finset

/-- The divisor-counting function is the Dirichlet convolution of the constant
sequence one with itself, including the convention that its value at zero is zero. -/
lemma divisorCoeff_convolution :
    LSeries.convolution (1 : ℕ → ℂ) 1 = fun n => (divisorCoeff n : ℂ) := by
  funext n
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal, (1 : ℂ) := by
      simp [LSeries.convolution_def]
    _ = ∑ d ∈ n.divisors, (1 : ℂ) := Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℂ))
    _ = _ := by simp [divisorCoeff]

/-- The absolutely convergent divisor Dirichlet series represents the square of
zeta throughout the half-plane `re s > 1`. -/
lemma hasSum_divisor_series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (divisorCoeff n : ℂ) * (n : ℂ) ^ (-s))
      (riemannZeta s ^ 2) := by
  have h := (LSeriesHasSum_one hs).convolution (LSeriesHasSum_one hs)
  rw [divisorCoeff_convolution] at h
  have hzero : (divisorCoeff 0 : ℂ) = 0 := by simp [divisorCoeff]
  have hterm : LSeries.term (fun n => (divisorCoeff n : ℂ)) s =
      fun n => (divisorCoeff n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    exact LSeries.term_def₀ (f := fun k => (divisorCoeff k : ℂ)) hzero s n
  rw [LSeriesHasSum, hterm] at h
  simpa only [pow_two] using h

lemma summable_divisor_series {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => (divisorCoeff n : ℂ) * (n : ℂ) ^ (-s)) :=
  (hasSum_divisor_series hs).summable

lemma summable_norm_divisor_series {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-s)‖) :=
  (summable_divisor_series hs).norm

/-- The same series indexed from one, matching the finite polynomial in the target. -/
lemma hasSum_divisor_series_succ {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      (riemannZeta s ^ 2) := by
  simpa only [𝕿                   , divisorCoeff, 𝔸                , 𝔭                ,
    𝔚            , zero_mul, sub_zero] using
    (hasSum_nat_add_iff' 1).mpr (hasSum_divisor_series hs)

/-- The norm of a divisor-series term only depends on the real part of the parameter. -/
lemma norm_divisor_series_term (n : ℕ) (s : ℂ) :
    ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-s)‖ =
      (divisorCoeff n : ℝ) * (n : ℝ) ^ (-s.re) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [divisorCoeff]
  · rw [norm_mul, 𝔜                   ,
      𝓀                                (𝓾                  hn), 𝕣             ]

/-- A real positive summable majorant for contour integrals on any vertical line
strictly to the right of one. -/
lemma summable_divisor_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (divisorCoeff n : ℝ) * (n : ℝ) ^ (-σ)) := by
  have h := summable_norm_divisor_series (s := (σ : ℂ)) hσ
  apply h.congr
  intro n
  simpa only [𝓼                ] using norm_divisor_series_term n (σ : ℂ)

end P90

/- ## GammaEulerRatio -/

open Complex Filter
open scoped Topology

namespace P90

/-- The quadratic remainder in the Euler-product logarithm, on a fixed half-disc. -/
lemma norm_log_one_add_sub_self_le_sq {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖𝒥           (1 + u) - u‖ ≤ ‖u‖ ^ 2 := by
  have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu (by norm_num)
  have hp : 0 < 1 - ‖u‖ := by linarith
  have hi : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  calc
    ‖𝒥           (1 + u) - u‖
        ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := 𝕟                                    hu1
    _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖u‖ ^ 2 := by ring

lemma one_add_ne_zero_of_norm_le_half {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    1 + u ≠ 0 := by
  intro h
  have he : u = -1 := by linear_combination h
  rw [he, norm_neg, norm_one] at hu
  norm_num at hu

/-- An exact finite Euler-product identity; no logarithm of Gamma is used. -/
lemma gammaSeq_ratio_product {z h : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hz : ∀ j ∈ 𝒦            (N + 1), z + (j : ℂ) ≠ 0)
    (hzh : ∀ j ∈ 𝒦            (N + 1), z + h + (j : ℂ) ≠ 0) :
    𝒶                (z + h) N / 𝒶                z N =
      (N : ℂ) ^ h * ∏ j ∈ 𝒦            (N + 1),
        (z + (j : ℂ)) / (z + h + (j : ℂ)) := by
  have hNC : (N : ℂ) ≠ 0 := 𝓫.mpr                hN
  have hpow : (N : ℂ) ^ z ≠ 0 := by
    rw [𝓜                           hNC]
    exact 𝕭                   _
  have hfact : (N.factorial : ℂ) ≠ 0 := 𝓫.mpr                (Nat.factorial_ne_zero N)
  have hprod : (∏ j ∈ 𝒦            (N + 1), (z + (j : ℂ))) ≠ 0 :=
    𝔑.mpr                       hz
  have hprodh : (∏ j ∈ 𝒦            (N + 1), (z + h + (j : ℂ))) ≠ 0 :=
    𝔑.mpr                       hzh
  simp only [𝒶               , 𝔯                _ _ hNC, 𝖇                      ]
  field_simp

lemma gammaSeq_ratio_exp {z h : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hz : ∀ j ∈ 𝒦            (N + 1), z + (j : ℂ) ≠ 0)
    (hsmall : ∀ j ∈ 𝒦            (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    𝒶                (z + h) N / 𝒶                z N =
      𝒩           ((𝒥           (N : ℂ)) * h -
        ∑ j ∈ 𝒦            (N + 1), 𝒥           (1 + h / (z + (j : ℂ)))) := by
  have hzh : ∀ j ∈ 𝒦            (N + 1), z + h + (j : ℂ) ≠ 0 := by
    intro j hj
    have hn := one_add_ne_zero_of_norm_le_half (hsmall j hj)
    have hd := hz j hj
    intro he
    apply hn
    field_simp
    linear_combination he
  rw [gammaSeq_ratio_product hN hz hzh]
  have hterm : ∀ j ∈ 𝒦            (N + 1),
      (z + (j : ℂ)) / (z + h + (j : ℂ)) =
        𝒩           (-𝒥           (1 + h / (z + (j : ℂ)))) := by
    intro j hj
    rw [𝕬              , 𝕮               (one_add_ne_zero_of_norm_le_half (hsmall j hj))]
    have hd := hz j hj
    field_simp
    ring
  rw [𝖈                 rfl hterm, ← 𝕫              ]
  rw [𝓜                           (𝓫.mpr                hN), ← 𝓆              ]
  congr 1
  rw [𝔙                     ]
  ring

/-- The finite logarithmic defect comparing a reciprocal sum with an integral. -/
noncomputable def gammaHarmonicDefect (z : ℂ) (N : ℕ) : ℂ :=
  𝒥           (N : ℂ) - 𝒥           z -
    ∑ j ∈ 𝒦            (N + 1), (z + (j : ℂ))⁻¹

noncomputable def gammaReciprocalSquareSum (z : ℂ) (N : ℕ) : ℝ :=
  ∑ j ∈ 𝒦            (N + 1), (‖z + (j : ℂ)‖ ^ 2)⁻¹

lemma gammaSeq_ratio_normalized_exp {z h : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hz : ∀ j ∈ 𝒦            (N + 1), z + (j : ℂ) ≠ 0)
    (hsmall : ∀ j ∈ 𝒦            (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    𝒶                (z + h) N / 𝒶                z N *
        𝒩           (-h * 𝒥           z) =
      𝒩           (h * gammaHarmonicDefect z N -
        ∑ j ∈ 𝒦            (N + 1),
          (𝒥           (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))) := by
  rw [gammaSeq_ratio_exp hN hz hsmall, ← 𝓆              ]
  congr 1
  simp only [gammaHarmonicDefect, 𝔘                     , div_eq_mul_inv,
    ← 𝓔             ]
  ring

lemma gamma_log_remainder_sum_le {z h : ℂ} {N : ℕ}
    (hsmall : ∀ j ∈ 𝒦            (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    ‖∑ j ∈ 𝒦            (N + 1),
        (𝒥           (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))‖ ≤
      ‖h‖ ^ 2 * gammaReciprocalSquareSum z N := by
  calc
    ‖∑ j ∈ 𝒦            (N + 1),
        (𝒥           (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))‖
      ≤ ∑ j ∈ 𝒦            (N + 1),
        ‖𝒥           (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j ∈ 𝒦            (N + 1), ‖h / (z + (j : ℂ))‖ ^ 2 :=
      𝒴                 fun j hj => norm_log_one_add_sub_self_le_sq (hsmall j hj)
    _ = ‖h‖ ^ 2 * gammaReciprocalSquareSum z N := by
      simp only [div_eq_mul_inv, norm_mul, norm_inv, mul_pow, inv_pow,
        gammaReciprocalSquareSum, 𝓔             ]

/-- The quantitative finite Euler-product estimate used to prove the local Gamma ratio bound.
The remaining analytic input is an elementary estimate of the two explicitly displayed sums. -/
lemma gammaSeq_ratio_normalized_norm_le {z h : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hz : ∀ j ∈ 𝒦            (N + 1), z + (j : ℂ) ≠ 0)
    (hsmall : ∀ j ∈ 𝒦            (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    ‖𝒶                (z + h) N / 𝒶                z N *
        𝒩           (-h * 𝒥           z)‖ ≤
      𝒜        (‖h‖ * ‖gammaHarmonicDefect z N‖ +
        ‖h‖ ^ 2 * gammaReciprocalSquareSum z N) := by
  rw [gammaSeq_ratio_normalized_exp hN hz hsmall, 𝓌               ]
  apply 𝒰.mpr              
  calc
    (h * gammaHarmonicDefect z N -
        ∑ j ∈ 𝒦            (N + 1),
          (𝒥           (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))).re
      ≤ ‖h * gammaHarmonicDefect z N -
        ∑ j ∈ 𝒦            (N + 1),
          (𝒥           (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))‖ :=
        𝓹                  _
    _ ≤ ‖h * gammaHarmonicDefect z N‖ +
        ‖∑ j ∈ 𝒦            (N + 1),
          (𝒥           (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))‖ :=
        norm_sub_le _ _
    _ ≤ ‖h‖ * ‖gammaHarmonicDefect z N‖ +
        ‖h‖ ^ 2 * gammaReciprocalSquareSum z N := by
      rw [norm_mul]
      exact add_le_add le_rfl (gamma_log_remainder_sum_le hsmall)

end P90

/- ## GammaReciprocal -/

namespace P90

lemma inv_sq_le_twice_inverse_difference {x : ℝ} (hx : 1 ≤ x) :
    (x ^ 2)⁻¹ ≤ 2 * (x⁻¹ - (x + 1)⁻¹) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx1 : x + 1 ≠ 0 := by positivity
  have hid : 2 * (x⁻¹ - (x + 1)⁻¹) - (x ^ 2)⁻¹ =
      (x - 1) / (x ^ 2 * (x + 1)) := by
    field_simp
    ring
  have hn : 0 ≤ (x - 1) / (x ^ 2 * (x + 1)) := by positivity
  linarith

lemma inverse_square_tail_le (k m : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ 𝒦            m, (((k + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 / (k : ℝ) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le 𝔎               hk)
  calc
    (∑ j ∈ 𝒦            m, (((k + j : ℕ) : ℝ) ^ 2)⁻¹)
      ≤ ∑ j ∈ 𝒦            m,
        2 * ((((k + j : ℕ) : ℝ))⁻¹ - (((k + j + 1 : ℕ) : ℝ))⁻¹) := by
          apply 𝒴                
          intro j _
          have hj : (1 : ℝ) ≤ ((k + j : ℕ) : ℝ) := by
            exact_mod_cast (le_trans hk (𝔅                k j))
          simpa only [𝔣           , 𝔄           ] using inv_sq_le_twice_inverse_difference hj
    _ = 2 * ((k : ℝ)⁻¹ - ((k + m : ℕ) : ℝ)⁻¹) := by
      rw [← 𝓔             ]
      let f : ℕ → ℝ := fun j => (((k + j : ℕ) : ℝ))⁻¹
      have ht := 𝔡                    f m
      have he : ∀ j : ℕ, f j - f (j + 1) = -(f (j + 1) - f j) := by
        intro j
        ring
      change 2 * (∑ j ∈ 𝒦            m, (f j - f (j + 1))) = _
      simp_rw [he, 𝔙                     , ht]
      simp only [f, Nat.add_zero]
      ring
    _ ≤ 2 / (k : ℝ) := by
      have hm : 0 ≤ (((k + m : ℕ) : ℝ))⁻¹ := by positivity
      rw [div_eq_mul_inv]
      linarith

lemma reciprocal_sq_norm_le_im {z : ℂ} (hz : 0 < z.im) (j : ℕ) :
    (‖z + (j : ℂ)‖ ^ 2)⁻¹ ≤ (z.im ^ 2)⁻¹ := by
  have he : ‖z + (j : ℂ)‖ ^ 2 = (z.re + (j : ℝ)) ^ 2 + z.im ^ 2 := by
    rw [← 𝓦                        , 𝓉                   ]
    simp [pow_two]
  have hn : z.im ^ 2 ≤ ‖z + (j : ℂ)‖ ^ 2 := by
    rw [he]
    nlinarith [sq_nonneg (z.re + (j : ℝ))]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < z.im ^ 2) hn

lemma reciprocal_sq_norm_le_nat {z : ℂ} (hz : 0 ≤ z.re) {j : ℕ} (hj : 1 ≤ j) :
    (‖z + (j : ℂ)‖ ^ 2)⁻¹ ≤ ((j : ℝ) ^ 2)⁻¹ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le 𝔎               hj)
  have he : ‖z + (j : ℂ)‖ ^ 2 = (z.re + (j : ℝ)) ^ 2 + z.im ^ 2 := by
    rw [← 𝓦                        , 𝓉                   ]
    simp [pow_two]
  have hn : (j : ℝ) ^ 2 ≤ ‖z + (j : ℂ)‖ ^ 2 := by
    rw [he]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im, mul_nonneg hz hj0.le]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (j : ℝ) ^ 2) hn

/-- A uniform finite reciprocal-square bound, proved by a finite telescope.
No trigonometric integral or asymptotic estimate is needed. -/
lemma gammaReciprocalSquareSum_le {z : ℂ} (hzre : 0 ≤ z.re) (hzim : 1 ≤ z.im)
    (N : ℕ) : gammaReciprocalSquareSum z N ≤ 4 / z.im := by
  let k : ℕ := ⌈z.im⌉₊
  have hy : 0 < z.im := lt_of_lt_of_le zero_lt_one hzim
  have hky : z.im ≤ (k : ℝ) := Nat.le_ceil z.im
  have hk : 1 ≤ k := by
    exact_mod_cast (le_trans hzim hky)
  have hkup : (k : ℝ) ≤ 2 * z.im := by
    have hc : (k : ℝ) < z.im + 1 := Nat.ceil_lt_add_one hy.le
    linarith
  have hhead : (∑ j ∈ 𝒦            k, (‖z + (j : ℂ)‖ ^ 2)⁻¹) ≤ 2 / z.im := by
    calc
      (∑ j ∈ 𝒦            k, (‖z + (j : ℂ)‖ ^ 2)⁻¹)
        ≤ ∑ _j ∈ 𝒦            k, (z.im ^ 2)⁻¹ :=
          𝒴                 fun j _ => reciprocal_sq_norm_le_im hy j
      _ = (k : ℝ) / z.im ^ 2 := by simp [div_eq_mul_inv]
      _ ≤ 2 / z.im := by
        apply (div_le_div_iff₀ (by positivity) hy).mpr
        nlinarith [mul_le_mul_of_nonneg_right hkup hy.le]
  have htail : (∑ j ∈ 𝒦            (N + 1),
      (‖z + ((k + j : ℕ) : ℂ)‖ ^ 2)⁻¹) ≤ 2 / z.im := by
    calc
      (∑ j ∈ 𝒦            (N + 1), (‖z + ((k + j : ℕ) : ℂ)‖ ^ 2)⁻¹)
        ≤ ∑ j ∈ 𝒦            (N + 1), (((k + j : ℕ) : ℝ) ^ 2)⁻¹ := by
          apply 𝒴                
          intro j _
          exact reciprocal_sq_norm_le_nat hzre (le_trans hk (𝔅                k j))
      _ ≤ 2 / (k : ℝ) := inverse_square_tail_le k (N + 1) hk
      _ ≤ 2 / z.im := div_le_div_of_nonneg_left (by norm_num) hy hky
  calc
    gammaReciprocalSquareSum z N
      ≤ ∑ j ∈ 𝒦            (k + (N + 1)), (‖z + (j : ℂ)‖ ^ 2)⁻¹ := by
        unfold gammaReciprocalSquareSum
        apply 𝓍                                    
          (𝔬                 (Nat.le_add_left (N + 1) k))
        intro j _ _
        positivity
    _ = (∑ j ∈ 𝒦            k, (‖z + (j : ℂ)‖ ^ 2)⁻¹) +
        ∑ j ∈ 𝒦            (N + 1), (‖z + ((k + j : ℕ) : ℂ)‖ ^ 2)⁻¹ := by
          rw [𝖀                   ]
    _ ≤ 2 / z.im + 2 / z.im := add_le_add hhead htail
    _ = 4 / z.im := by ring

lemma gammaSeq_ratio_normalized_norm_le_of_re_im {z h : ℂ} {N : ℕ}
    (hN : N ≠ 0) (hzre : 0 ≤ z.re) (hzim : 1 ≤ z.im)
    (hsmall : ∀ j ∈ 𝒦            (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    ‖𝒶                (z + h) N / 𝒶                z N *
        𝒩           (-h * 𝒥           z)‖ ≤
      𝒜        (‖h‖ * ‖gammaHarmonicDefect z N‖ + ‖h‖ ^ 2 * (4 / z.im)) := by
  have hz : ∀ j ∈ 𝒦            (N + 1), z + (j : ℂ) ≠ 0 := by
    intro j _ he
    have hi := congrArg 𝕊          he
    simp only [𝔊             , 𝔦                 , add_zero, 𝕖              ] at hi
    linarith
  calc
    _ ≤ 𝒜        (‖h‖ * ‖gammaHarmonicDefect z N‖ +
        ‖h‖ ^ 2 * gammaReciprocalSquareSum z N) := gammaSeq_ratio_normalized_norm_le hN hz hsmall
    _ ≤ _ := by
      apply 𝒰.mpr              
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (gammaReciprocalSquareSum_le hzre hzim N) (sq_nonneg ‖h‖))

end P90

/- ## GammaHarmonic -/

open Complex Filter
open scoped Topology

namespace P90

lemma complex_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro he
  rw [he, 𝕕              ] at hz
  exact (lt_irrefl 0) hz

/-- The principal logarithm is additive when both factors have positive real part. -/
lemma log_mul_of_pos_re {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    𝒥           (u * v) = 𝒥           u + 𝒥           v := by
  apply 𝔰               (complex_ne_zero_of_re_pos hu) (complex_ne_zero_of_re_pos hv)
  have huL : -(Real.pi / 2) < u.arg := 𝓓.mpr                                 (Or.inl hu)
  have huU : u.arg < Real.pi / 2 := 𝓚.mpr                             (Or.inl hu)
  have hvL : -(Real.pi / 2) < v.arg := 𝓓.mpr                                 (Or.inl hv)
  have hvU : v.arg < Real.pi / 2 := 𝓚.mpr                             (Or.inl hv)
  exact ⟨by linarith, by linarith⟩

lemma log_add_one_sub_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    𝒥           (z + 1) - 𝒥           z = 𝒥           (1 + z⁻¹) := by
  have hz0 := complex_ne_zero_of_re_pos hz
  have hi : 0 ≤ (z⁻¹).re := by
    rw [𝔈             ]
    exact div_nonneg hz.le (𝕢                     z)
  have ha : 0 < (1 + z⁻¹).re := by
    simp only [𝔉             , 𝔇             ]
    linarith
  have hm : z * (1 + z⁻¹) = z + 1 := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hz0]
  have hl := log_mul_of_pos_re hz ha
  rw [hm] at hl
  rw [hl]
  ring

lemma sum_log_one_add_inverse_eq {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    (∑ j ∈ 𝒦            (N + 1), 𝒥           (1 + (z + (j : ℂ))⁻¹)) =
      𝒥           (z + (N : ℂ) + 1) - 𝒥           z := by
  have hjre (j : ℕ) : 0 < (z + (j : ℂ)).re := by
    simp only [𝔉             , 𝕦                 ]
    linarith [𝒬               (α := ℝ) j]
  calc
    (∑ j ∈ 𝒦            (N + 1), 𝒥           (1 + (z + (j : ℂ))⁻¹))
      = ∑ j ∈ 𝒦            (N + 1),
        (𝒥           (z + ((j + 1 : ℕ) : ℂ)) - 𝒥           (z + (j : ℂ))) := by
          apply 𝓨                rfl
          intro j _
          simpa only [𝔣           , 𝔄           , add_assoc] using
            (log_add_one_sub_of_re_pos (hjre j)).symm
    _ = 𝒥           (z + ((N + 1 : ℕ) : ℂ)) - 𝒥           (z + (0 : ℕ)) :=
      𝔡                    (fun j => 𝒥           (z + (j : ℂ))) (N + 1)
    _ = 𝒥           (z + (N : ℂ) + 1) - 𝒥           z := by
      simp only [𝔣           , 𝔄           , 𝔚            , add_zero]
      rw [add_assoc]

lemma inverse_norm_le_half_of_im {z : ℂ} (hz : 2 ≤ z.im) (j : ℕ) :
    ‖(z + (j : ℂ))⁻¹‖ ≤ 1 / 2 := by
  have hn : 2 ≤ ‖z + (j : ℂ)‖ := by
    apply le_trans hz
    simpa only [𝔊             , 𝔦                 , add_zero] using
      𝓣                  (z + (j : ℂ))
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hn

lemma gammaHarmonicDefect_eq {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    gammaHarmonicDefect z N =
      𝒥           (N : ℂ) - 𝒥           (z + (N : ℂ) + 1) +
        ∑ j ∈ 𝒦            (N + 1),
          (𝒥           (1 + (z + (j : ℂ))⁻¹) - (z + (j : ℂ))⁻¹) := by
  rw [𝔘                     , sum_log_one_add_inverse_eq hz]
  unfold gammaHarmonicDefect
  ring

/-- The finite harmonic defect is bounded by an explicitly vanishing logarithmic tail and
an elementary reciprocal-square sum. -/
lemma gammaHarmonicDefect_norm_le {z : ℂ} (hzre : 0 < z.re) (hzim : 2 ≤ z.im)
    (N : ℕ) :
    ‖gammaHarmonicDefect z N‖ ≤
      ‖𝒥           (N : ℂ) - 𝒥           (z + (N : ℂ) + 1)‖ + 4 / z.im := by
  have hs : ∀ j ∈ 𝒦            (N + 1), ‖(1 : ℂ) / (z + (j : ℂ))‖ ≤ 1 / 2 := by
    intro j _
    simpa only [one_div] using inverse_norm_le_half_of_im hzim j
  have hr : ‖∑ j ∈ 𝒦            (N + 1),
      (𝒥           (1 + (z + (j : ℂ))⁻¹) - (z + (j : ℂ))⁻¹)‖ ≤
        gammaReciprocalSquareSum z N := by
    simpa only [one_div, norm_one, one_pow, one_mul] using gamma_log_remainder_sum_le hs
  rw [gammaHarmonicDefect_eq hzre]
  apply (norm_add_le _ _).trans
  exact add_le_add le_rfl (hr.trans (gammaReciprocalSquareSum_le hzre.le (by linarith) N))

/-- The logarithmic end correction vanishes, for every fixed complex z. -/
lemma gamma_log_tail_tendsto_zero (z : ℂ) :
    Tendsto (fun N : ℕ => ‖𝒥           (N : ℂ) - 𝒥           (z + (N : ℂ) + 1)‖)
      atTop (𝓝 0) := by
  have hd : Tendsto (fun N : ℕ => (z + 1) / (N : ℂ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (z + 1)
  have hq : Tendsto (fun N : ℕ => 1 + (z + 1) / (N : ℂ)) atTop (𝓝 1) := by
    simpa only [add_zero] using hd.const_add (1 : ℂ)
  have hl : Tendsto (fun N : ℕ => ‖𝒥           (1 + (z + 1) / (N : ℂ))‖)
      atTop (𝓝 0) := by
    simpa only [𝕩              , norm_zero] using (hq.clog 𝕘                        ).norm
  have hn : Tendsto (fun N : ℕ => ‖(z + 1) / (N : ℂ)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hd.norm
  have he : ∀ᶠ N : ℕ in atTop, ‖(z + 1) / (N : ℂ)‖ < 1 / 2 :=
    (tendsto_order.mp hn).2 (1 / 2) (by norm_num)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), he] with N hN heN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := 𝓫.mpr                hN.ne'
  have hne : 1 + (z + 1) / (N : ℂ) ≠ 0 := one_add_ne_zero_of_norm_le_half heN.le
  have hm : (N : ℂ) * (1 + (z + 1) / (N : ℂ)) = z + (N : ℂ) + 1 := by
    field_simp
    ring
  have heq : 𝒥           (z + (N : ℂ) + 1) =
      𝒥           (N : ℂ) + 𝒥           (1 + (z + 1) / (N : ℂ)) := by
    have h := 𝔓                      hNr hne
    simpa only [𝕛                     , hm, 𝕧                  ] using h
  rw [heq]
  simp

end P90

/- ## GammaLocal -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

lemma norm_shift_div_nat_le_half {z h : ℂ} (hzim : 0 < z.im)
    (hh : ‖h‖ ≤ z.im / 2) (j : ℕ) : ‖h / (z + (j : ℂ))‖ ≤ 1 / 2 := by
  have him : z.im ≤ ‖z + (j : ℂ)‖ := by
    simpa using 𝓣                  (z + (j : ℂ))
  have hn : 0 < ‖z + (j : ℂ)‖ := hzim.trans_le him
  rw [norm_div]
  apply (div_le_iff₀ hn).mpr
  linarith

/-- A local Gamma-ratio estimate obtained from finite Euler products.
It is uniform in both the height and the complex shift. -/
lemma gamma_ratio_normalized_norm_le {z h : ℂ} (hzre : 0 < z.re)
    (hzim : 2 ≤ z.im) (hh : ‖h‖ ≤ z.im / 2) :
    ‖Gamma (z + h) / Gamma z * 𝒩           (-h * 𝒥           z)‖ ≤
      𝒜        (4 * (‖h‖ + ‖h‖ ^ 2) / z.im) := by
  have hz0 : Gamma z ≠ 0 := 𝓗                               hzre
  have hl : Tendsto (fun N : ℕ =>
      ‖GammaSeq (z + h) N / GammaSeq z N * 𝒩           (-h * 𝒥           z)‖)
      atTop (𝓝 ‖Gamma (z + h) / Gamma z * 𝒩           (-h * 𝒥           z)‖) :=
    (((GammaSeq_tendsto_Gamma (z + h)).div (GammaSeq_tendsto_Gamma z) hz0).mul
      tendsto_const_nhds).norm
  have hu : Tendsto (fun N : ℕ =>
      𝒜        (‖h‖ *
        (‖𝒥           (N : ℂ) - 𝒥           (z + (N : ℂ) + 1)‖ + 4 / z.im) +
        ‖h‖ ^ 2 * (4 / z.im))) atTop
      (𝓝 (𝒜        (‖h‖ * (0 + 4 / z.im) + ‖h‖ ^ 2 * (4 / z.im)))) := by
    exact (𝖞.tendsto                   _).comp
      ((((gamma_log_tail_tendsto_zero z).add_const (4 / z.im)).const_mul ‖h‖).add_const
        (‖h‖ ^ 2 * (4 / z.im)))
  have hb : (fun N : ℕ =>
      ‖GammaSeq (z + h) N / GammaSeq z N * 𝒩           (-h * 𝒥           z)‖)
      ≤ᶠ[atTop] (fun N : ℕ =>
        𝒜        (‖h‖ *
          (‖𝒥           (N : ℂ) - 𝒥           (z + (N : ℂ) + 1)‖ + 4 / z.im) +
          ‖h‖ ^ 2 * (4 / z.im))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : N ≠ 0 := 𝔢            hN
    calc
      _ ≤ 𝒜        (‖h‖ * ‖gammaHarmonicDefect z N‖ + ‖h‖ ^ 2 * (4 / z.im)) :=
        gammaSeq_ratio_normalized_norm_le_of_re_im hN0 hzre.le (by linarith)
          (fun j _ => norm_shift_div_nat_le_half (by linarith) hh j)
      _ ≤ _ := by
        apply 𝒰.mpr              
        exact add_le_add
          (mul_le_mul_of_nonneg_left (gammaHarmonicDefect_norm_le hzre hzim N) (norm_nonneg _))
          le_rfl
  calc
    _ ≤ 𝒜        (‖h‖ * (0 + 4 / z.im) + ‖h‖ ^ 2 * (4 / z.im)) :=
      le_of_tendsto_of_tendsto hl hu hb
    _ = _ := by congr 1; ring

lemma gamma_half_critical_ratio_normalized_norm_le {t : ℝ} (ht : 4 ≤ t)
    {w : ℂ} (hw : ‖w‖ ≤ t / 2) :
    ‖Gamma ((critical t + w) / 2) / Gamma (critical t / 2) *
      𝒩           (-(w / 2) * 𝒥           (critical t / 2))‖ ≤
      𝒜        ((4 * ‖w‖ + 2 * ‖w‖ ^ 2) / t) := by
  have hn : ‖w / (2 : ℂ)‖ = ‖w‖ / 2 := by norm_num [norm_div]
  have hi : (critical t / 2).im = t / 2 := by
    simp only [𝔞                   , critical_im]
  have h := gamma_ratio_normalized_norm_le (half_critical_re_pos t)
    (by rw [hi]; linarith : 2 ≤ (critical t / 2).im)
    (by rw [hn, hi]; linarith : ‖w / (2 : ℂ)‖ ≤ (critical t / 2).im / 2)
  rw [← add_div, hn, hi] at h
  convert h using 1
  congr 1
  ring

end P90

/- ## GaussianKernel -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

noncomputable def gaussianKernel (t : ℝ) (w : ℂ) : ℂ :=
  𝒩           (256 * w ^ 2 / (t : ℂ) - I * (π : ℂ) * w / 2)

lemma differentiable_gaussianKernel (t : ℝ) : Differentiable ℂ (gaussianKernel t) := by
  apply Differentiable.cexp
  exact (((differentiable_const (256 : ℂ)).mul (differentiable_id.pow 2)).div_const _).sub
    (((differentiable_const (I * (π : ℂ))).mul differentiable_id).div_const _)

lemma continuous_gaussianKernel (t : ℝ) : Continuous (gaussianKernel t) :=
  (differentiable_gaussianKernel t).continuous

@[simp] lemma gaussianKernel_zero (t : ℝ) : gaussianKernel t 0 = 1 := by
  simp [gaussianKernel]

lemma gaussianKernel_reflection (t : ℝ) (w : ℂ) :
    gaussianKernel t (-w) = conj (gaussianKernel t (conj w)) := by
  rw [gaussianKernel, gaussianKernel, ← 𝕯               ]
  congr 1
  simp only [map_sub, map_div₀, map_mul, map_pow, 𝓺                 ,
    𝕵             , 𝓶                  , conj_conj]
  ring

lemma norm_gaussianKernel (t x y : ℝ) :
    ‖gaussianKernel t ((x : ℂ) + I * y)‖ =
      𝒜        (256 * (x ^ 2 - y ^ 2) / t + π * y / 2) := by
  rw [gaussianKernel, 𝓌               ]
  congr 1
  simp only [sub_re, 𝓬                    , 𝒷                   , pow_two,
    mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one,
    sub_zero, zero_sub]
  norm_num <;> ring

lemma gaussian_exponent_le_quadratic {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    256 * (x ^ 2 - y ^ 2) / t + π * y / 2 ≤
      256 * x ^ 2 / t + π ^ 2 * t / 2048 + (-(128 / t) * y ^ 2) := by
  have hp : 256 * (x ^ 2 - y ^ 2) + π * y / 2 * t ≤
      256 * x ^ 2 + π ^ 2 * t / 2048 * t - 128 * y ^ 2 := by
    apply sub_nonneg.mp
    calc
      0 ≤ (512 * y - π * t) ^ 2 / 2048 :=
        div_nonneg (sq_nonneg _) (by norm_num)
      _ = (256 * x ^ 2 + π ^ 2 * t / 2048 * t - 128 * y ^ 2) -
          (256 * (x ^ 2 - y ^ 2) + π * y / 2 * t) := by ring
  have h := div_le_div_of_nonneg_right hp ht.le
  have hL : (256 * (x ^ 2 - y ^ 2) + π * y / 2 * t) / t =
      256 * (x ^ 2 - y ^ 2) / t + π * y / 2 := by
    rw [add_div, mul_div_cancel_right₀ _ ht.ne']
  have hR : (256 * x ^ 2 + π ^ 2 * t / 2048 * t - 128 * y ^ 2) / t =
      256 * x ^ 2 / t + π ^ 2 * t / 2048 - 128 * y ^ 2 / t := by
    rw [sub_div, add_div, mul_div_cancel_right₀ _ ht.ne']
  rw [hL, hR] at h
  calc
    _ ≤ 256 * x ^ 2 / t + π ^ 2 * t / 2048 - 128 * y ^ 2 / t := h
    _ = _ := by ring

lemma norm_gaussianKernel_le_quadratic {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖gaussianKernel t ((x : ℂ) + I * y)‖ ≤
      𝒜        (256 * x ^ 2 / t + π ^ 2 * t / 2048) *
        𝒜        (-(128 / t) * y ^ 2) := by
  rw [norm_gaussianKernel, ← 𝒾           ]
  exact 𝒰.mpr               (gaussian_exponent_le_quadratic ht x y)

lemma continuous_gaussianKernel_vertical (t x : ℝ) :
    Continuous (fun y : ℝ => gaussianKernel t ((x : ℂ) + I * y)) :=
  (continuous_gaussianKernel t).comp
    (continuous_const.add (continuous_const.mul 𝒲                        ))

lemma integrable_nat_pow_mul_gaussian {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun y : ℝ => y ^ n * 𝒜        (-b * y ^ 2)) := by
  have hn : (-1 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) (𝒬               n)
  simpa only [𝔱                ] using integrable_rpow_mul_exp_neg_mul_sq hb hn

lemma gaussian_exponent_le_on_tail {t : ℝ} (ht : 0 < t) (x y : ℝ)
    (hy : t / 4 ≤ |y|) :
    256 * (x ^ 2 - y ^ 2) / t + π * y / 2 ≤
      256 * x ^ 2 / t - (248 / t) * y ^ 2 := by
  have hpi : π * y / 2 ≤ 2 * |y| := by
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self y) 𝒳.le          
    have h₂ := mul_le_mul_of_nonneg_right (le_of_lt 𝓯              ) (abs_nonneg y)
    linarith only [h₁, h₂]
  have hquad : 2 * |y| * t ≤ 8 * y ^ 2 := by
    calc
      2 * |y| * t = (8 * |y|) * (t / 4) := by ring
      _ ≤ (8 * |y|) * |y| :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) (abs_nonneg y))
      _ = 8 * |y| ^ 2 := by ring
      _ = 8 * y ^ 2 := by rw [sq_abs]
  have hmain : π * y / 2 ≤ 8 * y ^ 2 / t :=
    hpi.trans ((le_div_iff₀ ht).mpr hquad)
  convert add_le_add_left hmain (256 * (x ^ 2 - y ^ 2) / t) using 1 <;> ring

lemma norm_gaussianKernel_le_on_tail {t : ℝ} (ht : 0 < t) (x y : ℝ)
    (hy : t / 4 ≤ |y|) :
    ‖gaussianKernel t ((x : ℂ) + I * y)‖ ≤
      𝒜        (256 * x ^ 2 / t) * 𝒜        (-(248 / t) * y ^ 2) := by
  rw [norm_gaussianKernel, ← 𝒾           ]
  apply 𝒰.mpr              
  simpa only [sub_eq_add_neg, neg_mul] using gaussian_exponent_le_on_tail ht x y hy

end P90

/- ## GaussianTails -/

open Complex Filter Real MeasureTheory Set Topology

namespace P90

/-- Polynomial moments of a two-sided decaying exponential are integrable. -/
lemma integrable_abs_pow_mul_exp_neg_abs {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun y : ℝ => |y| ^ k * 𝒜        (-b * |y|)) := by
  have hk : (-1 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (by norm_num) (𝒬               k)
  have hraw : IntegrableOn (fun y : ℝ => y ^ k * 𝒜        (-b * y)) (Ioi 0) := by
    simpa only [𝔱                , 𝖖            ] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1)
        hk (by norm_num) hb)
  have hpos : IntegrableOn (fun y : ℝ => |y| ^ k * 𝒜        (-b * |y|)) (Ioi 0) := by
    apply hraw.congr_fun _ measurableSet_Ioi
    intro y hy
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hy)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [𝓥                , abs_neg, neg_preimage, neg_Iio, neg_zero] using hpos

lemma integrable_polynomial_exp_neg_abs {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun y : ℝ => (1 + |y| ^ k) * 𝒜        (-b * |y|)) := by
  have h0 := integrable_abs_pow_mul_exp_neg_abs hb 0
  have hk := integrable_abs_pow_mul_exp_neg_abs hb k
  simpa only [pow_zero, one_mul, add_mul, Pi.add_apply] using! h0.add hk

/-- On the far contour tails, the varying Gaussian beats a fixed exponential
and also supplies the factor `exp (-t)` needed after summing coefficients. -/
lemma gaussian_tail_exponent_le_linear {t y : ℝ} (ht : 0 < t)
    (hy : t / 4 ≤ |y|) :
    π * t - (248 / t) * y ^ 2 ≤ -t - 42 * |y| := by
  have ht4 : t ≤ 4 * |y| := by
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hy
    simpa only [mul_comm] using h
  have hmul : 62 * |y| * t ≤ 248 * y ^ 2 := by
    calc
      _ ≤ (62 * |y|) * (4 * |y|) :=
        mul_le_mul_of_nonneg_left ht4 (mul_nonneg (by norm_num) (abs_nonneg y))
      _ = 248 * |y| ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  have hquad : 62 * |y| ≤ (248 / t) * y ^ 2 := by
    calc
      _ ≤ 248 * y ^ 2 / t := (le_div_iff₀ ht).mpr hmul
      _ = _ := by ring
  have hpi : π * t ≤ 4 * t :=
    mul_le_mul_of_nonneg_right 𝓯.le               ht.le
  linarith only [ht4, hquad, hpi]

lemma gaussian_tail_exp_le {t y : ℝ} (ht : 0 < t) (hy : t / 4 ≤ |y|) :
    𝒜        (π * t) * 𝒜        (-(248 / t) * y ^ 2) ≤
      𝒜        (-t) * 𝒜        (-42 * |y|) := by
  rw [← 𝒾           , ← 𝒾           ]
  apply 𝒰.mpr              
  simpa only [sub_eq_add_neg, neg_mul] using gaussian_tail_exponent_le_linear ht hy

lemma gaussian_kernel_original_tail_le {t y : ℝ} (ht : 1 ≤ t)
    (hy : t / 4 ≤ |y|) :
    𝒜        (π * t) * ‖gaussianKernel t ((2 : ℂ) + I * y)‖ ≤
      𝒜        1024 * 𝒜        (-t) * 𝒜        (-42 * |y|) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hg := norm_gaussianKernel_le_on_tail ht0 2 y hy
  have hx : 256 * (2 : ℝ) ^ 2 / t ≤ 1024 := by
    apply (div_le_iff₀ ht0).mpr
    have h := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 1024)
    norm_num at h ⊢
    exact h
  calc
    _ ≤ 𝒜        (π * t) *
        (𝒜        (256 * (2 : ℝ) ^ 2 / t) * 𝒜        (-(248 / t) * y ^ 2)) :=
      mul_le_mul_of_nonneg_left hg (𝒪            _).le
    _ ≤ 𝒜        (π * t) *
        (𝒜        1024 * 𝒜        (-(248 / t) * y ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (𝒪            _).le
      exact mul_le_mul_of_nonneg_right (𝒰.mpr               hx) (𝒪            _).le
    _ = 𝒜        1024 * (𝒜        (π * t) * 𝒜        (-(248 / t) * y ^ 2)) := by ring
    _ ≤ 𝒜        1024 * (𝒜        (-t) * 𝒜        (-42 * |y|)) :=
      mul_le_mul_of_nonneg_left (gaussian_tail_exp_le ht0 hy) (𝒪            _).le
    _ = _ := by ring

end P90

/- ## CompletedZeta -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

/-- The completed zeta function with both poles removed by multiplication.
The normalization is twice the usual Riemann xi function. -/
noncomputable def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xi : Differentiable ℂ xi := by
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

@[simp] lemma xi_zero : xi 0 = 1 := by simp [xi]

@[simp] lemma xi_one : xi 1 = 1 := by simp [xi]

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma xi_eq_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp
  ring

lemma completed_eq_GammaReal_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  rw [riemannZeta_def_of_ne_zero hs0]
  exact (mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)).symm

lemma xi_eq_GammaReal_mul_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = (s * (s - 1) * Gammaℝ s) * riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  rw [xi_eq_mul_completed hs0 hs1, completed_eq_GammaReal_mul_zeta hs]
  ring

lemma xi_conj_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    xi (conj s) = conj (xi s) := by
  by_cases hs1 : s = 1
  · simp [hs1]
  have hc1 : conj s ≠ 1 := by
    intro hc
    apply hs1
    simpa using congrArg (starRingEnd ℂ) hc
  rw [xi_eq_GammaReal_mul_zeta (by simpa using hs) hc1,
    xi_eq_GammaReal_mul_zeta hs hs1, GammaReal_conj, riemannZeta_conj]
  simp only [map_mul, map_sub, map_one]

lemma xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  by_cases hs : 0 < s.re
  · exact xi_conj_of_re_pos hs
  have hpos : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  calc
    xi (conj s) = xi (1 - conj s) := (xi_one_sub _).symm
    _ = xi (conj (1 - s)) := by simp
    _ = conj (xi (1 - s)) := xi_conj_of_re_pos hpos
    _ = conj (xi s) := by rw [xi_one_sub]

lemma critical_quadratic (t : ℝ) :
    critical t * (critical t - 1) = -((t ^ 2 + 1 / 4 : ℝ) : ℂ) := by
  apply 𝓮           <;> simp [critical, pow_two, 𝓱             , 𝔴             ] <;> ring

lemma critical_quadratic_ne_zero (t : ℝ) : critical t * (critical t - 1) ≠ 0 :=
  mul_ne_zero (critical_ne_zero t) (sub_ne_zero.mpr (critical_ne_one t))

lemma conj_critical_quadratic (t : ℝ) :
    conj (critical t * (critical t - 1)) = critical t * (critical t - 1) := by
  rw [critical_quadratic]
  norm_num [map_ofNat]

/-- The nonzero factor dividing the squared entire numerator in the contour integral. -/
noncomputable def criticalFactor (t : ℝ) : ℂ :=
  critical t * (critical t - 1) * Gammaℝ (critical t)

lemma criticalFactor_ne_zero (t : ℝ) : criticalFactor t ≠ 0 :=
  mul_ne_zero (critical_quadratic_ne_zero t) (gamma_critical_ne_zero t)

lemma xi_critical (t : ℝ) :
    xi (critical t) = criticalFactor t * riemannZeta (critical t) :=
  xi_eq_GammaReal_mul_zeta (critical_re_pos t) (critical_ne_one t)

lemma xi_critical_div (t : ℝ) :
    xi (critical t) / criticalFactor t = riemannZeta (critical t) := by
  rw [xi_critical, mul_div_cancel_left₀ _ (criticalFactor_ne_zero t)]

lemma criticalFactor_phase (t : ℝ) :
    conj (criticalFactor t) / criticalFactor t = gammaRatio t := by
  rw [criticalFactor, map_mul, conj_critical_quadratic, gammaRatio]
  exact mul_div_mul_left _ _ (critical_quadratic_ne_zero t)

noncomputable def normalizedXiSquare (t : ℝ) (w : ℂ) : ℂ :=
  (xi (critical t + w) / criticalFactor t) ^ 2

lemma differentiable_normalizedXiSquare (t : ℝ) :
    Differentiable ℂ (normalizedXiSquare t) := by
  exact ((differentiable_xi.comp (differentiable_id.const_add (critical t))).div_const
    (criticalFactor t)).pow 2

lemma normalizedXiSquare_zero (t : ℝ) :
    normalizedXiSquare t 0 = riemannZeta (critical t) ^ 2 := by
  simp only [normalizedXiSquare, add_zero, xi_critical_div]

lemma normalizedXiSquare_reflection (t : ℝ) (w : ℂ) :
    normalizedXiSquare t (-w) =
      (xi (conj (critical t) + w) / criticalFactor t) ^ 2 := by
  unfold normalizedXiSquare
  have h : critical t + -w = 1 - (conj (critical t) + w) := by
    rw [← one_sub_critical]
    ring
  rw [h, xi_one_sub]

lemma normalizedXiSquare_dual (t : ℝ) (w : ℂ) :
    normalizedXiSquare t (-w) =
      gammaRatio t ^ 2 * conj (normalizedXiSquare t (conj w)) := by
  rw [normalizedXiSquare_reflection]
  have hx : xi (conj (critical t) + w) = conj (xi (critical t + conj w)) := by
    rw [← xi_conj]
    simp
  rw [hx, normalizedXiSquare, map_pow, map_div₀, ← criticalFactor_phase]
  have hc : conj (criticalFactor t) ≠ 0 := by simpa using criticalFactor_ne_zero t
  field_simp [criticalFactor_ne_zero t, hc]

end P90

/- ## MellinStrip -/

namespace P90

open Complex MeasureTheory Set

/-- A power with exponent between two endpoints is bounded by the sum of the
endpoint powers. The argument is split at the unit scale. -/
lemma rpow_le_add_rpow_endpoints {x a b c : ℝ} (hx : 0 < x)
    (hac : a ≤ c) (hcb : c ≤ b) :
    x ^ c ≤ x ^ a + x ^ b := by
  have hxa : 0 ≤ x ^ a := 𝒸                hx.le _
  have hxb : 0 ≤ x ^ b := 𝒸                hx.le _
  rcases le_total x 1 with hx1 | hx1
  · have h := 𝔃                                hx hx1 hac
    linarith
  · have h := 𝔂                                hx1 hcb
    linarith

section Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A pointwise majorant for Mellin integrands, uniform in a closed vertical strip. -/
lemma norm_mellin_integrand_le (f : ℝ → E) {a b : ℝ} {s : ℂ}
    (ha : a ≤ s.re) (hb : s.re ≤ b) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (s - 1) • f x‖ ≤
      ‖(x : ℂ) ^ ((a : ℂ) - 1) • f x‖ +
        ‖(x : ℂ) ^ ((b : ℂ) - 1) • f x‖ := by
  simp only [norm_smul, 𝒽                                   hx,
    𝔳             , 𝓼                , 𝔇             ]
  calc
    _ ≤ (x ^ (a - 1) + x ^ (b - 1)) * ‖f x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply rpow_le_add_rpow_endpoints hx <;> linarith
    _ = _ := add_mul _ _ _

/-- Convergence at the two real endpoints supplies a uniform norm bound for the
Mellin transform on the whole closed vertical strip. -/
lemma mellin_bounded_vertical_strip (f : ℝ → E) (a b : ℝ)
    (ha : MellinConvergent f (a : ℂ)) (hb : MellinConvergent f (b : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ C := by
  let g : ℝ → ℝ := fun x =>
    ‖(x : ℂ) ^ ((a : ℂ) - 1) • f x‖ + ‖(x : ℂ) ^ ((b : ℂ) - 1) • f x‖
  have ha' : Integrable (fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) • f x)
      (volume.restrict (Ioi 0)) := ha
  have hb' : Integrable (fun x : ℝ => (x : ℂ) ^ ((b : ℂ) - 1) • f x)
      (volume.restrict (Ioi 0)) := hb
  have hg : Integrable g (volume.restrict (Ioi 0)) := ha'.norm.add hb'.norm
  refine ⟨∫ x, g x ∂volume.restrict (Ioi 0), ?_, ?_⟩
  · apply integral_nonneg
    intro x
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro s hsa hsb
    unfold mellin
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_mellin_integrand_le f hsa hsb hx

/-- The pole-subtracted completed function of every weak functional-equation pair
is bounded on each fixed closed vertical strip. -/
lemma weakFEPair_Lambda0_bounded_strip (P : WeakFEPair E) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ C := by
  apply mellin_bounded_vertical_strip P.f_modif a b
  · exact (P.isStrongFEPair_toStrongFEPair.hasMellin (a : ℂ)).1
  · exact (P.isStrongFEPair_toStrongFEPair.hasMellin (b : ℂ)).1

end Mellin

/-- In particular, the entire pole-subtracted completed Riemann zeta function is
uniformly bounded in every closed vertical strip. -/
lemma completedRiemannZeta0_bounded_strip (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖completedRiemannZeta₀ s‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := weakFEPair_Lambda0_bounded_strip
    (HurwitzZeta.hurwitzEvenFEPair 0) (a / 2) (b / 2)
  refine ⟨C / 2, by positivity, ?_⟩
  intro s hsa hsb
  have ha : a / 2 ≤ (s / 2).re := by
    rw [𝒷                   ]
    linarith
  have hb : (s / 2).re ≤ b / 2 := by
    rw [𝒷                   ]
    linarith
  have h := hbound (s / 2) ha hb
  change ‖(HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ (s / 2) / (2 : ℂ)‖ ≤ C / 2
  rw [norm_div]
  norm_num only [𝔥                 ]
  exact div_le_div_of_nonneg_right h (by norm_num)

end P90

/- ## MellinKernel -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

/-- Entire numerator for the Gaussian contour representation of the square of zeta. -/
noncomputable def mellinNumerator (t : ℝ) (w : ℂ) : ℂ :=
  normalizedXiSquare t w * gaussianKernel t w

lemma differentiable_mellinNumerator (t : ℝ) :
    Differentiable ℂ (mellinNumerator t) :=
  (differentiable_normalizedXiSquare t).mul (differentiable_gaussianKernel t)

lemma continuous_mellinNumerator (t : ℝ) : Continuous (mellinNumerator t) :=
  (differentiable_mellinNumerator t).continuous

lemma mellinNumerator_zero (t : ℝ) :
    mellinNumerator t 0 = riemannZeta (critical t) ^ 2 := by
  rw [mellinNumerator, normalizedXiSquare_zero, gaussianKernel_zero, mul_one]

lemma mellinNumerator_reflection (t : ℝ) (w : ℂ) :
    mellinNumerator t (-w) =
      gammaRatio t ^ 2 * conj (mellinNumerator t (conj w)) := by
  rw [mellinNumerator, normalizedXiSquare_dual, gaussianKernel_reflection,
    mellinNumerator, map_mul, mul_assoc]

noncomputable def mellinIntegrand (t : ℝ) (w : ℂ) : ℂ :=
  mellinNumerator t w / w

lemma mellinIntegrand_reflection (t : ℝ) (w : ℂ) :
    mellinIntegrand t (-w) =
      -(gammaRatio t ^ 2) * conj (mellinIntegrand t (conj w)) := by
  rw [mellinIntegrand, mellinNumerator_reflection, mellinIntegrand,
    map_div₀, conj_conj, div_neg]
  ring

noncomputable def verticalIntegral (t c : ℝ) : ℂ :=
  ((1 / (2 * π) : ℝ) : ℂ) *
    ∫ y : ℝ, mellinIntegrand t ((c : ℂ) + I * y)

lemma verticalIntegral_neg (t c : ℝ) :
    verticalIntegral t (-c) =
      -(gammaRatio t ^ 2) * conj (verticalIntegral t c) := by
  have hpoint (y : ℝ) : mellinIntegrand t (((-c : ℝ) : ℂ) + I * y) =
      -(gammaRatio t ^ 2) * conj (mellinIntegrand t ((c : ℂ) + I * y)) := by
    have hw : (((-c : ℝ) : ℂ) + I * y) = -conj ((c : ℂ) + I * y) := by simp [add_comm]
    rw [hw, mellinIntegrand_reflection, conj_conj]
  unfold verticalIntegral
  simp_rw [hpoint]
  rw [integral_const_mul, integral_conj, map_mul, 𝓶                  ]
  ring

lemma zeta_sq_eq_vertical_of_residue (t c : ℝ)
    (h : verticalIntegral t c - verticalIntegral t (-c) =
      riemannZeta (critical t) ^ 2) :
    riemannZeta (critical t) ^ 2 =
      verticalIntegral t c + gammaRatio t ^ 2 * conj (verticalIntegral t c) := by
  rw [verticalIntegral_neg, neg_mul, sub_neg_eq_add] at h
  exact h.symm

end P90

/- ## GammaWeightKernel -/

open Complex Real
open scoped ComplexConjugate

namespace P90

noncomputable def gammaWeightPolynomial (t : ℝ) (w : ℂ) : ℂ :=
  (((critical t + w) * (critical t + w - 1)) /
    (critical t * (critical t - 1))) ^ 2

noncomputable def gammaWeightKernel (t : ℝ) (w : ℂ) : ℂ :=
  gammaWeightPolynomial t w * (Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 *
    𝒩           (-I * (Real.pi : ℂ) * w / 2)

noncomputable def gammaWeightCorrection (t : ℝ) : ℂ :=
  1 - I / ((2 * t : ℝ) : ℂ)

noncomputable def gammaWeightLogError (t : ℝ) : ℂ := 𝒥           (gammaWeightCorrection t)

noncomputable def gammaWeightNormalizedShift (t : ℝ) (w : ℂ) : ℂ :=
  Gamma ((critical t + w) / 2) / Gamma (critical t / 2) *
    𝒩           (-(w / 2) * 𝒥           (critical t / 2))

lemma norm_critical_sub_one (t : ℝ) : ‖critical t - 1‖ = ‖critical t‖ := by
  have he : critical t - 1 = -conj (critical t) := by
    rw [← one_sub_critical]
    ring
  rw [he, norm_neg, 𝕡                ]

lemma norm_add_div_le_three_halves {z w : ℂ} (hz : z ≠ 0)
    (hw : ‖w‖ ≤ ‖z‖ / 2) : ‖(z + w) / z‖ ≤ 3 / 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_div]
  apply (div_le_iff₀ hn).mpr
  have htri := norm_add_le z w
  linarith

lemma gammaWeightPolynomial_norm_le {t : ℝ} (_ht : 0 ≤ t) {w : ℂ}
    (hw : ‖w‖ ≤ t / 2) : ‖gammaWeightPolynomial t w‖ ≤ 6 := by
  have htn : t ≤ ‖critical t‖ := by simpa only [critical_im] using 𝓣                  (critical t)
  have hs : ‖w‖ ≤ ‖critical t‖ / 2 := hw.trans (by linarith)
  have hA := norm_add_div_le_three_halves (critical_ne_zero t) hs
  have hsm : critical t - 1 ≠ 0 := sub_ne_zero.mpr (critical_ne_one t)
  have hwm : ‖w‖ ≤ ‖critical t - 1‖ / 2 := by rw [norm_critical_sub_one]; exact hs
  have hB := norm_add_div_le_three_halves hsm hwm
  have he : critical t + w - 1 = critical t - 1 + w := by ring
  rw [← he] at hB
  have hp : ‖(critical t + w) / critical t‖ *
      ‖(critical t + w - 1) / (critical t - 1)‖ ≤ (3 / 2 : ℝ) * (3 / 2) :=
    mul_le_mul hA hB (norm_nonneg _) (by norm_num)
  have hp0 : 0 ≤ ‖(critical t + w) / critical t‖ *
      ‖(critical t + w - 1) / (critical t - 1)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖gammaWeightPolynomial t w‖
      = (‖(critical t + w) / critical t‖ *
          ‖(critical t + w - 1) / (critical t - 1)‖) ^ 2 := by
        rw [gammaWeightPolynomial, ← div_mul_div_comm, norm_pow, norm_mul]
    _ ≤ ((3 / 2 : ℝ) * (3 / 2)) ^ 2 := pow_le_pow_left₀ hp0 hp 2
    _ ≤ 6 := by norm_num

lemma gammaWeightCorrection_re (t : ℝ) : (gammaWeightCorrection t).re = 1 := by
  simp only [gammaWeightCorrection, 𝔳             , 𝔇             , 𝓬                    ,
    𝕄           , zero_div, sub_zero]

lemma gammaWeightCorrection_ne_zero (t : ℝ) : gammaWeightCorrection t ≠ 0 := by
  apply complex_ne_zero_of_re_pos
  rw [gammaWeightCorrection_re]
  norm_num

lemma critical_half_factor {t : ℝ} (ht : 0 < t) :
    critical t / 2 = (((t / 2 : ℝ) : ℂ) * I) * gammaWeightCorrection t := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [critical, gammaWeightCorrection, 𝕞                 , 𝕜                 ,
    𝕚                   ]
  field_simp
  ring_nf
  all_goals simp only [𝕹           ]
  all_goals ring

lemma log_half_critical_factor {t : ℝ} (ht : 0 < t) :
    𝒥           (critical t / 2) =
      (𝒢        (t / 2) : ℂ) + (Real.pi : ℂ) / 2 * I + gammaWeightLogError t := by
  have ht2 : 0 < t / 2 := by positivity
  have hu0 : (((t / 2 : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht2.ne') Complex.I_ne_zero
  have huarg : ((((t / 2 : ℝ) : ℂ) * I)).arg = Real.pi / 2 := by
    rw [𝕶                    I ht2, 𝕸            ]
  have hvre : 0 < (gammaWeightCorrection t).re := by rw [gammaWeightCorrection_re]; norm_num
  have hvlo : -(Real.pi / 2) < (gammaWeightCorrection t).arg :=
    𝓓.mpr                                 (Or.inl hvre)
  have hvhi : (gammaWeightCorrection t).arg < Real.pi / 2 :=
    𝓚.mpr                             (Or.inl hvre)
  have hargs : ((((t / 2 : ℝ) : ℂ) * I)).arg + (gammaWeightCorrection t).arg ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [huarg]
    constructor
    · linarith [𝒳          ]
    · linarith
  rw [critical_half_factor ht, 𝔰               hu0 (gammaWeightCorrection_ne_zero t) hargs,
    𝔓                      ht2 Complex.I_ne_zero, 𝕪            ]
  rfl

lemma log_half_critical_correction {t : ℝ} (ht : 0 < t) :
    𝒥           (critical t / 2) - (𝒢        Real.pi : ℂ) - I * (Real.pi : ℂ) / 2 =
      (𝒢        (t / (2 * Real.pi)) : ℂ) + gammaWeightLogError t := by
  have ht2 : t / 2 ≠ 0 := ne_of_gt (by positivity : 0 < t / 2)
  have hq : t / 2 / Real.pi = t / (2 * Real.pi) := by ring
  have hl : 𝒢        (t / 2) - 𝒢        Real.pi = 𝒢        (t / (2 * Real.pi)) := by
    rw [← 𝓇            ht2 Real.pi_ne_zero, hq]
  rw [log_half_critical_factor ht]
  have hlC := congrArg (fun x : ℝ => (x : ℂ)) hl
  simp only [𝕙                 ] at hlC
  linear_combination hlC

lemma norm_gammaWeightLogError_le {t : ℝ} (ht : 4 ≤ t) :
    ‖gammaWeightLogError t‖ ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  have hn : ‖-I / ((2 * t : ℝ) : ℂ)‖ = 1 / (2 * t) := by
    rw [norm_div, norm_neg, 𝓰             , 𝓅                      (by positivity)]
  have hsmall : ‖-I / ((2 * t : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [hn]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hlog := 𝕠                                     hsmall
  have he : gammaWeightCorrection t = 1 + -I / ((2 * t : ℝ) : ℂ) := by
    rw [gammaWeightCorrection, neg_div]
    ring
  rw [← he, hn] at hlog
  calc
    ‖gammaWeightLogError t‖ ≤ (3 / 2) * (1 / (2 * t)) := hlog
    _ = (3 / 4 : ℝ) / t := by ring
    _ ≤ 1 / t := div_le_div_of_nonneg_right (by norm_num) ht0.le

lemma gammaReal_shift_factor (t : ℝ) (w : ℂ) :
    Gammaℝ (critical t + w) / Gammaℝ (critical t) =
      (Real.pi : ℂ) ^ (-w / 2) *
        (Gamma ((critical t + w) / 2) / Gamma (critical t / 2)) := by
  have hp0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Gammaℝ_def, Gammaℝ_def]
  calc
    _ = ((Real.pi : ℂ) ^ (-(critical t + w) / 2) /
        (Real.pi : ℂ) ^ (-critical t / 2)) *
        (Gamma ((critical t + w) / 2) / Gamma (critical t / 2)) := by
      rw [div_mul_div_comm]
    _ = _ := by
      rw [← 𝕱                _ _ hp0]
      congr 2
      ring

lemma gammaReal_shift_normalized_factor (t : ℝ) (w : ℂ) :
    Gammaℝ (critical t + w) / Gammaℝ (critical t) =
      gammaWeightNormalizedShift t w *
        𝒩           ((w / 2) *
          (𝒥           (critical t / 2) - (𝒢        Real.pi : ℂ))) := by
  rw [gammaReal_shift_factor, 𝓜                          
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [← 𝕝                  𝒳.le          ]
  unfold gammaWeightNormalizedShift
  rw [mul_assoc, ← 𝓆              ]
  have he : -(w / 2) * 𝒥           (critical t / 2) +
      (w / 2) * (𝒥           (critical t / 2) - (𝒢        Real.pi : ℂ)) =
      (𝒢        Real.pi : ℂ) * (-w / 2) := by ring
  rw [he, mul_comm]

lemma gammaReal_squared_phase_factor {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 *
        𝒩           (-I * (Real.pi : ℂ) * w / 2) =
      gammaWeightNormalizedShift t w ^ 2 *
        𝒩           (w * (𝒢        (t / (2 * Real.pi)) : ℂ)) *
        𝒩           (w * gammaWeightLogError t) := by
  rw [gammaReal_shift_normalized_factor]
  let A : ℂ := (w / 2) * (𝒥           (critical t / 2) - (𝒢        Real.pi : ℂ))
  let B : ℂ := -I * (Real.pi : ℂ) * w / 2
  have he : A + A + B =
      w * (𝒢        (t / (2 * Real.pi)) : ℂ) + w * gammaWeightLogError t := by
    have h := log_half_critical_correction ht
    dsimp [A, B]
    linear_combination w * h
  calc
    (gammaWeightNormalizedShift t w * 𝒩           A) ^ 2 * 𝒩           B =
        gammaWeightNormalizedShift t w ^ 2 *
          (𝒩           A * 𝒩           A * 𝒩           B) := by ring
    _ = gammaWeightNormalizedShift t w ^ 2 * 𝒩           (A + A + B) := by
      rw [← 𝓆              , ← 𝓆              ]
    _ = _ := by rw [he, 𝓆              , mul_assoc]

lemma norm_exp_mul_real_log {q : ℝ} (hq : 0 < q) (w : ℂ) :
    ‖𝒩           (w * (𝒢        q : ℂ))‖ = q ^ w.re := by
  rw [𝓌               , 𝓷                    hq]
  simp only [𝓱             , 𝓼                , 𝔧                , mul_zero, sub_zero]
  rw [mul_comm]

lemma gammaReal_squared_phase_norm_le {t : ℝ} (ht : 4 ≤ t) {w : ℂ}
    (hw : ‖w‖ ≤ t / 2) :
    ‖(Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 *
        𝒩           (-I * (Real.pi : ℂ) * w / 2)‖ ≤
      (t / (2 * Real.pi)) ^ w.re *
        𝒜        ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t) := by
  have ht0 : 0 < t := by linarith
  have hq : 0 < t / (2 * Real.pi) := div_pos ht0 (mul_pos (by norm_num) 𝒳          )
  have hq0 : 0 ≤ (t / (2 * Real.pi)) ^ w.re := 𝒸                hq.le _
  let A : ℝ := (4 * ‖w‖ + 2 * ‖w‖ ^ 2) / t
  have hG : ‖gammaWeightNormalizedShift t w‖ ≤ 𝒜        A :=
    gamma_half_critical_ratio_normalized_norm_le ht hw
  have hG2 : ‖gammaWeightNormalizedShift t w‖ ^ 2 ≤ 𝒜        A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hG 2
  have he : (w * gammaWeightLogError t).re ≤ ‖w‖ / t := by
    calc
      _ ≤ ‖w * gammaWeightLogError t‖ := 𝓹                  _
      _ = ‖w‖ * ‖gammaWeightLogError t‖ := norm_mul _ _
      _ ≤ ‖w‖ * (1 / t) := mul_le_mul_of_nonneg_left
        (norm_gammaWeightLogError_le ht) (norm_nonneg _)
      _ = ‖w‖ / t := by ring
  have hE : ‖𝒩           (w * gammaWeightLogError t)‖ ≤ 𝒜        (‖w‖ / t) := by
    rw [𝓌               ]
    exact 𝒰.mpr               he
  rw [gammaReal_squared_phase_factor ht0, norm_mul, norm_mul, norm_pow,
    norm_exp_mul_real_log hq]
  calc
    ‖gammaWeightNormalizedShift t w‖ ^ 2 * (t / (2 * Real.pi)) ^ w.re *
        ‖𝒩           (w * gammaWeightLogError t)‖
      ≤ 𝒜        A ^ 2 * (t / (2 * Real.pi)) ^ w.re *
        ‖𝒩           (w * gammaWeightLogError t)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG2 hq0) (norm_nonneg _)
    _ ≤ 𝒜        A ^ 2 * (t / (2 * Real.pi)) ^ w.re * 𝒜        (‖w‖ / t) :=
      mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg _) hq0)
    _ = (t / (2 * Real.pi)) ^ w.re *
        (𝒜        A * 𝒜        A * 𝒜        (‖w‖ / t)) := by ring
    _ = (t / (2 * Real.pi)) ^ w.re * 𝒜        (A + A + ‖w‖ / t) := by
      rw [← 𝒾           , ← 𝒾           ]
    _ = _ := by
      congr 2
      dsimp [A]
      ring

/-- The local bound for the Gamma factor in the smoothed approximate functional equation.
The estimate is uniform for complex shifts of norm at most half the height. -/
lemma gammaWeightKernel_norm_le {t : ℝ} (ht : 4 ≤ t) {w : ℂ}
    (hw : ‖w‖ ≤ t / 2) :
    ‖gammaWeightKernel t w‖ ≤
      6 * (t / (2 * Real.pi)) ^ w.re *
        𝒜        ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t) := by
  rw [gammaWeightKernel, mul_assoc, norm_mul]
  have hp := gammaWeightPolynomial_norm_le (by linarith : 0 ≤ t) hw
  have hg := gammaReal_squared_phase_norm_le ht hw
  calc
    _ ≤ 6 * ((t / (2 * Real.pi)) ^ w.re *
        𝒜        ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t)) :=
      mul_le_mul hp hg (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end P90

/- ## GammaWeightAnalytic -/

open Complex Real

namespace P90

noncomputable def gammaWeightSmoothedKernel (t : ℝ) (w : ℂ) : ℂ :=
  gammaWeightKernel t w * 𝒩           (256 * w ^ 2 / (t : ℂ))

lemma gammaWeightPolynomial_zero (t : ℝ) : gammaWeightPolynomial t 0 = 1 := by
  have hd : critical t * (critical t - 1) ≠ 0 :=
    mul_ne_zero (critical_ne_zero t) (sub_ne_zero.mpr (critical_ne_one t))
  simp only [gammaWeightPolynomial, add_zero, div_self hd, one_pow]

lemma gammaWeightKernel_zero (t : ℝ) : gammaWeightKernel t 0 = 1 := by
  simp only [gammaWeightKernel, gammaWeightPolynomial_zero, add_zero,
    div_self (gamma_critical_ne_zero t), one_pow, mul_zero, zero_div,
    𝔮               , mul_one]

lemma gammaWeightSmoothedKernel_zero (t : ℝ) : gammaWeightSmoothedKernel t 0 = 1 := by
  simp only [gammaWeightSmoothedKernel, gammaWeightKernel_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_div, 𝔮               , mul_one]

lemma gammaReal_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
  apply hz
  rw [hn]
  simp

lemma differentiableAt_GammaReal_of_ne_zero {z : ℂ} (hz : Gammaℝ z ≠ 0) :
    DifferentiableAt ℂ Gammaℝ z := by
  have h := (differentiable_Gammaℝ_inv z).inv (inv_ne_zero hz)
  have he : (fun u : ℂ => (Gammaℝ u)⁻¹)⁻¹ = Gammaℝ := by
    funext u
    exact inv_inv (Gammaℝ u)
  rw [he] at h
  exact h

lemma differentiable_gammaWeightPolynomial (t : ℝ) :
    Differentiable ℂ (gammaWeightPolynomial t) := by
  have hL : Differentiable ℂ (fun w : ℂ => critical t + w) :=
    (differentiable_const (critical t)).add differentiable_id
  exact ((hL.mul (hL.sub_const 1)).div_const (critical t * (critical t - 1))).pow 2

lemma differentiableAt_gammaWeightKernel (t : ℝ) {w : ℂ} (hw : 0 < t + w.im) :
    DifferentiableAt ℂ (gammaWeightKernel t) w := by
  have him : (critical t + w).im ≠ 0 := by
    rw [𝔊             , critical_im]
    exact ne_of_gt hw
  have hg : DifferentiableAt ℂ (fun u : ℂ => Gammaℝ (critical t + u)) w :=
    (differentiableAt_GammaReal_of_ne_zero (gammaReal_ne_zero_of_im_ne_zero him)).comp w
      ((differentiableAt_const (critical t)).add differentiableAt_id)
  have he : Differentiable ℂ (fun u : ℂ => 𝒩           (-I * (Real.pi : ℂ) * u / 2)) :=
    (((differentiable_const (-I * (Real.pi : ℂ))).mul differentiable_id).div_const 2).cexp
  exact ((differentiable_gammaWeightPolynomial t w).mul
    ((hg.div_const (Gammaℝ (critical t))).pow 2)).mul (he w)

lemma differentiableAt_gammaWeightSmoothedKernel (t : ℝ) {w : ℂ}
    (hw : 0 < t + w.im) : DifferentiableAt ℂ (gammaWeightSmoothedKernel t) w := by
  have he : Differentiable ℂ (fun u : ℂ => 𝒩           (256 * u ^ 2 / (t : ℂ))) :=
    (((differentiable_const (256 : ℂ)).mul (differentiable_id.pow 2)).div_const (t : ℂ)).cexp
  exact (differentiableAt_gammaWeightKernel t hw).mul (he w)

lemma gammaWeightSmoothedKernel_eq (t : ℝ) (w : ℂ) :
    gammaWeightSmoothedKernel t w = gammaWeightPolynomial t w *
      (Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 * gaussianKernel t w := by
  unfold gammaWeightSmoothedKernel gammaWeightKernel gaussianKernel
  have he : -I * (Real.pi : ℂ) * w / 2 + 256 * w ^ 2 / (t : ℂ) =
      256 * w ^ 2 / (t : ℂ) - I * (Real.pi : ℂ) * w / 2 := by ring
  rw [mul_assoc, ← 𝓆              , he]

lemma weight_norm_sq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← 𝓦                        , 𝓉                   ]
  ring

lemma weight_rect_re_square_le {t : ℝ} (ht : 0 ≤ t) {w : ℂ}
    (hx : |w.re| ≤ 𝒞         t / 64) : w.re ^ 2 ≤ t / 4096 := by
  have h := pow_le_pow_left₀ (abs_nonneg w.re) hx 2
  simpa only [sq_abs, div_pow, 𝓭            ht,
    show (64 : ℝ) ^ 2 = 4096 by norm_num] using h

lemma weight_rect_im_square_le {t : ℝ} {w : ℂ}
    (hy : |w.im| ≤ t / 4) : w.im ^ 2 ≤ t ^ 2 / 16 := by
  have h := pow_le_pow_left₀ (abs_nonneg w.im) hy 2
  simpa only [sq_abs, div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] using h

lemma weight_rect_norm_le_half {t : ℝ} (ht : 1 ≤ t) {w : ℂ}
    (hx : |w.re| ≤ 𝒞         t / 64) (hy : |w.im| ≤ t / 4) : ‖w‖ ≤ t / 2 := by
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have hxsq := weight_rect_re_square_le ht0 hx
  have hysq := weight_rect_im_square_le hy
  have htsq : t ≤ t ^ 2 := by
    have h := mul_nonneg ht0 (sub_nonneg.mpr ht)
    nlinarith only [h]
  have hnorm := weight_norm_sq_re_im w
  have hs : ‖w‖ ^ 2 ≤ (t / 2) ^ 2 := by
    nlinarith only [hxsq, hysq, htsq, hnorm]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs

lemma norm_exp_gaussian_quadratic (t : ℝ) (w : ℂ) :
    ‖𝒩           (256 * w ^ 2 / (t : ℂ))‖ =
      𝒜        (256 * (w.re ^ 2 - w.im ^ 2) / t) := by
  rw [𝓌               ]
  congr 1
  simp only [𝓬                    , pow_two, 𝓱             , 𝔴             ]
  norm_num

lemma gammaWeight_central_exponent_le {t : ℝ} (ht : 25 ≤ t) {w : ℂ}
    (hx : |w.re| ≤ 𝒞         t / 64) :
    (9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t + 256 * (w.re ^ 2 - w.im ^ 2) / t ≤
      2 + (-(251 / t) * w.im ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hlin : 9 * ‖w‖ ≤ ‖w‖ ^ 2 + t := by
    nlinarith only [sq_nonneg (‖w‖ - (9 / 2 : ℝ)), ht]
  have hxsq := weight_rect_re_square_le ht0.le hx
  have h261 : 261 * w.re ^ 2 ≤ t := by
    linarith only [hxsq, sq_nonneg w.re]
  have hnorm := weight_norm_sq_re_im w
  have hnum : 9 * ‖w‖ + 4 * ‖w‖ ^ 2 + 256 * (w.re ^ 2 - w.im ^ 2) ≤
      2 * t - 251 * w.im ^ 2 := by
    linarith only [hlin, h261, hnorm]
  calc
    _ = (9 * ‖w‖ + 4 * ‖w‖ ^ 2 + 256 * (w.re ^ 2 - w.im ^ 2)) / t := by ring
    _ ≤ (2 * t - 251 * w.im ^ 2) / t := div_le_div_of_nonneg_right hnum ht0.le
    _ = _ := by field_simp; ring

/-- The Gaussian majorant on the central rectangle. Its constants are independent of t and w. -/
lemma gammaWeightSmoothedKernel_norm_le_central {t : ℝ} (ht : 25 ≤ t) {w : ℂ}
    (hx : |w.re| ≤ 𝒞         t / 64) (hy : |w.im| ≤ t / 4) :
    ‖gammaWeightSmoothedKernel t w‖ ≤
      6 * 𝒜        2 * (t / (2 * Real.pi)) ^ w.re *
        𝒜        (-(251 / t) * w.im ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hw := weight_rect_norm_le_half (by linarith : 1 ≤ t) hx hy
  have hk := gammaWeightKernel_norm_le (by linarith : 4 ≤ t) hw
  have hc : 0 ≤ 6 * (t / (2 * Real.pi)) ^ w.re := by positivity
  rw [gammaWeightSmoothedKernel, norm_mul, norm_exp_gaussian_quadratic]
  calc
    _ ≤ (6 * (t / (2 * Real.pi)) ^ w.re *
        𝒜        ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t)) *
          𝒜        (256 * (w.re ^ 2 - w.im ^ 2) / t) :=
      mul_le_mul_of_nonneg_right hk (𝒪            _).le
    _ = 6 * (t / (2 * Real.pi)) ^ w.re *
        𝒜        ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t +
          256 * (w.re ^ 2 - w.im ^ 2) / t) := by
      rw [mul_assoc, ← 𝒾           ]
    _ ≤ 6 * (t / (2 * Real.pi)) ^ w.re *
        𝒜        (2 + (-(251 / t) * w.im ^ 2)) :=
      mul_le_mul_of_nonneg_left (𝒰.mpr               (gammaWeight_central_exponent_le ht hx)) hc
    _ = _ := by rw [𝒾           ]; ring

lemma gammaWeightSmoothedKernel_norm_le_central_xy {t x y : ℝ} (ht : 25 ≤ t)
    (hx : |x| ≤ 𝒞         t / 64) (hy : |y| ≤ t / 4) :
    ‖gammaWeightSmoothedKernel t ((x : ℂ) + I * y)‖ ≤
      6 * 𝒜        2 * (t / (2 * Real.pi)) ^ x * 𝒜        (-(251 / t) * y ^ 2) := by
  have hre : (((x : ℂ) + I * y) : ℂ).re = x := by simp
  have him : (((x : ℂ) + I * y) : ℂ).im = y := by simp
  simpa only [hre, him] using gammaWeightSmoothedKernel_norm_le_central ht
    (show |(((x : ℂ) + I * y) : ℂ).re| ≤ 𝒞         t / 64 by rw [hre]; exact hx)
    (show |(((x : ℂ) + I * y) : ℂ).im| ≤ t / 4 by rw [him]; exact hy)

end P90

/- ## RectangularResidue -/

open Complex Filter Real MeasureTheory Set Topology

namespace P90

noncomputable def rectangleBoundaryIntegral (f : ℂ → ℂ) (a T : ℝ) : ℂ :=
  (∫ x : ℝ in -a..a, f ((x : ℂ) + I * (-T))) -
    (∫ x : ℝ in -a..a, f ((x : ℂ) + I * T)) +
    I * (∫ y : ℝ in -T..T, f ((a : ℂ) + I * y)) -
    I * (∫ y : ℝ in -T..T, f (((-a : ℝ) : ℂ) + I * y))

def RectangleIntegrable (f : ℂ → ℂ) (a T : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + I * (-T))) volume (-a) a ∧
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + I * T)) volume (-a) a ∧
  IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + I * y)) volume (-T) T ∧
  IntervalIntegrable (fun y : ℝ => f (((-a : ℝ) : ℂ) + I * y)) volume (-T) T

lemma rectangle_horizontal_ne_zero (x b : ℝ) (hb : b ≠ 0) :
    (x : ℂ) + I * b ≠ 0 := by
  intro h
  have hi := congrArg 𝕊          h
  have : b = 0 := by simpa using hi
  exact hb this

lemma rectangle_vertical_ne_zero (c y : ℝ) (hc : c ≠ 0) :
    (c : ℂ) + I * y ≠ 0 := by
  intro h
  have hr := congrArg 𝓩          h
  have : c = 0 := by simpa using hr
  exact hc this

lemma rectangle_continuous_horizontal_div {f : ℂ → ℂ} (hf : Continuous f)
    (b : ℝ) (hb : b ≠ 0) :
    Continuous (fun x : ℝ => f ((x : ℂ) + I * b) / ((x : ℂ) + I * b)) := by
  have hl : Continuous (fun x : ℝ => (x : ℂ) + I * b) :=
    𝒲.add                         continuous_const
  exact (hf.comp hl).div hl (fun x => rectangle_horizontal_ne_zero x b hb)

lemma rectangle_continuous_vertical_div {f : ℂ → ℂ} (hf : Continuous f)
    (c : ℝ) (hc : c ≠ 0) :
    Continuous (fun y : ℝ => f ((c : ℂ) + I * y) / ((c : ℂ) + I * y)) := by
  have hl : Continuous (fun y : ℝ => (c : ℂ) + I * y) :=
    continuous_const.add (continuous_const.mul 𝒲                        )
  exact (hf.comp hl).div hl (fun y => rectangle_vertical_ne_zero c y hc)

lemma rectangleIntegrable_div {f : ℂ → ℂ} (hf : Continuous f)
    {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) :
    RectangleIntegrable (fun w => f w / w) a T :=
  ⟨by simpa only [ofReal_neg] using
      (rectangle_continuous_horizontal_div hf (-T) (neg_ne_zero.mpr hT)).intervalIntegrable (-a) a,
    (rectangle_continuous_horizontal_div hf T hT).intervalIntegrable _ _,
    (rectangle_continuous_vertical_div hf a ha).intervalIntegrable _ _,
    (rectangle_continuous_vertical_div hf (-a) (neg_ne_zero.mpr ha)).intervalIntegrable _ _⟩

lemma rectangleIntegrable_inv {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) :
    RectangleIntegrable (fun w : ℂ => w⁻¹) a T := by
  simpa only [one_div] using
    rectangleIntegrable_div (f := fun _ : ℂ => (1 : ℂ)) continuous_const ha hT

lemma RectangleIntegrable.const_mul {f : ℂ → ℂ} {a T : ℝ}
    (hf : RectangleIntegrable f a T) (c : ℂ) :
    RectangleIntegrable (fun w => c * f w) a T :=
  ⟨hf.1.const_mul c, hf.2.1.const_mul c, hf.2.2.1.const_mul c, hf.2.2.2.const_mul c⟩

lemma rectangleBoundaryIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a T : ℝ) :
    rectangleBoundaryIntegral (fun w => c * f w) a T =
      c * rectangleBoundaryIntegral f a T := by
  simp only [rectangleBoundaryIntegral, intervalIntegral.integral_const_mul]
  ring

lemma rectangleBoundaryIntegral_sub {f g : ℂ → ℂ} {a T : ℝ}
    (hf : RectangleIntegrable f a T) (hg : RectangleIntegrable g a T) :
    rectangleBoundaryIntegral (fun w => f w - g w) a T =
      rectangleBoundaryIntegral f a T - rectangleBoundaryIntegral g a T := by
  simp only [rectangleBoundaryIntegral,
    intervalIntegral.integral_sub hf.1 hg.1,
    intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

lemma rectangleBoundaryIntegral_congr_off_zero {f g : ℂ → ℂ} {a T : ℝ}
    (ha : a ≠ 0) (hT : T ≠ 0) (hfg : ∀ w : ℂ, w ≠ 0 → f w = g w) :
    rectangleBoundaryIntegral f a T = rectangleBoundaryIntegral g a T := by
  have hb : (∫ x : ℝ in -a..a, f ((x : ℂ) + I * (-T))) =
      ∫ x : ℝ in -a..a, g ((x : ℂ) + I * (-T)) := by
    apply intervalIntegral.integral_congr
    intro x _
    apply hfg
    simpa only [ofReal_neg] using rectangle_horizontal_ne_zero x (-T) (neg_ne_zero.mpr hT)
  have hu : (∫ x : ℝ in -a..a, f ((x : ℂ) + I * T)) =
      ∫ x : ℝ in -a..a, g ((x : ℂ) + I * T) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hfg _ (rectangle_horizontal_ne_zero x T hT)
  have hr : (∫ y : ℝ in -T..T, f ((a : ℂ) + I * y)) =
      ∫ y : ℝ in -T..T, g ((a : ℂ) + I * y) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact hfg _ (rectangle_vertical_ne_zero a y ha)
  have hl : (∫ y : ℝ in -T..T, f (((-a : ℝ) : ℂ) + I * y)) =
      ∫ y : ℝ in -T..T, g (((-a : ℝ) : ℂ) + I * y) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact hfg _ (rectangle_vertical_ne_zero (-a) y (neg_ne_zero.mpr ha))
  simp only [rectangleBoundaryIntegral, hb, hu, hr, hl]

lemma rectangleBoundaryIntegral_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a T : ℝ) : rectangleBoundaryIntegral f a T = 0 := by
  have h := 𝓘                                                          f
    (((-a : ℝ) : ℂ) + I * (-T)) ((a : ℂ) + I * T) hf.differentiableOn
  simpa only [rectangleBoundaryIntegral, add_re, add_im, ofReal_re, ofReal_im,
    ofReal_neg, neg_re, neg_im, neg_zero, mul_re, mul_im, I_re, I_im, zero_mul,
    mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, smul_eq_mul, mul_comm] using h

lemma rectangle_inv_horizontal_difference (x T : ℝ) :
    ((x : ℂ) + I * (-T))⁻¹ - ((x : ℂ) + I * T)⁻¹ =
      (2 * I) * ((T / (T ^ 2 + x ^ 2) : ℝ) : ℂ) := by
  apply 𝓮           <;>
    simp only [sub_re, sub_im, 𝔈             , 𝔵             , 𝓉                   ,
      add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im,
      I_re, I_im, re_ofNat, im_ofNat, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, pow_two] <;> ring

lemma rectangle_inv_vertical_difference (a y : ℝ) :
    ((a : ℂ) + I * y)⁻¹ - (((-a : ℝ) : ℂ) + I * y)⁻¹ =
      (2 : ℂ) * ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  apply 𝓮           <;>
    simp only [sub_re, sub_im, 𝔈             , 𝔵             , 𝓉                   ,
      add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im,
      I_re, I_im, re_ofNat, im_ofNat, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, pow_two] <;> ring

lemma rectangle_inv_horizontal_integrals {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) :
    (∫ x : ℝ in -a..a, ((x : ℂ) + I * (-T))⁻¹) -
        (∫ x : ℝ in -a..a, ((x : ℂ) + I * T)⁻¹) =
      4 * I * (𝒿           (a / T) : ℂ) := by
  have hi := rectangleIntegrable_inv ha hT
  rw [← intervalIntegral.integral_sub hi.1 hi.2.1]
  calc
    _ = ∫ x : ℝ in -a..a, (2 * I) * ((T / (T ^ 2 + x ^ 2) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x _
      exact rectangle_inv_horizontal_difference x T
    _ = (2 * I) * ((𝒿           (a / T) - 𝒿           (-a / T) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_div_sq_add_sq]
    _ = _ := by
      rw [neg_div, 𝕀              , ofReal_sub, ofReal_neg]
      ring

lemma rectangle_inv_vertical_integrals {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) :
    (∫ y : ℝ in -T..T, ((a : ℂ) + I * y)⁻¹) -
        (∫ y : ℝ in -T..T, (((-a : ℝ) : ℂ) + I * y)⁻¹) =
      4 * (𝒿           (T / a) : ℂ) := by
  have hi := rectangleIntegrable_inv ha hT
  rw [← intervalIntegral.integral_sub hi.2.2.1 hi.2.2.2]
  calc
    _ = ∫ y : ℝ in -T..T, (2 : ℂ) * ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro y _
      exact rectangle_inv_vertical_difference a y
    _ = (2 : ℂ) * ((𝒿           (T / a) - 𝒿           (-T / a) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_div_sq_add_sq]
    _ = _ := by
      rw [neg_div, 𝕀              , ofReal_sub, ofReal_neg]
      ring

lemma rectangleBoundaryIntegral_inv {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    rectangleBoundaryIntegral (fun w : ℂ => w⁻¹) a T = 2 * π * I := by
  have hatan : 𝒿           (a / T) + 𝒿           (T / a) = π / 2 := by
    rw [show a / T = (T / a)⁻¹ by rw [inv_div],
      𝖟                      (div_pos hT ha)]
    ring
  calc
    _ = ((∫ x : ℝ in -a..a, ((x : ℂ) + I * (-T))⁻¹) -
        (∫ x : ℝ in -a..a, ((x : ℂ) + I * T)⁻¹)) +
        I * ((∫ y : ℝ in -T..T, ((a : ℂ) + I * y)⁻¹) -
          (∫ y : ℝ in -T..T, (((-a : ℝ) : ℂ) + I * y)⁻¹)) := by
      unfold rectangleBoundaryIntegral
      ring
    _ = 4 * I * (𝒿           (a / T) : ℂ) + I * (4 * (𝒿           (T / a) : ℂ)) := by
      rw [rectangle_inv_horizontal_integrals ha.ne' hT.ne',
        rectangle_inv_vertical_integrals ha.ne' hT.ne']
    _ = (4 * I) * ((𝒿           (a / T) + 𝒿           (T / a) : ℝ) : ℂ) := by
      rw [ofReal_add]
      ring
    _ = (4 * I) * ((π / 2 : ℝ) : ℂ) := by rw [hatan]
    _ = _ := by push_cast; ring

lemma differentiable_rectangle_dslope {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (dslope F 0) := by
  rw [← differentiableOn_univ]
  exact (𝓽                               (s := Set.univ) (c := (0 : ℂ))
    Filter.univ_mem).mpr hF.differentiableOn

lemma rectangle_dslope_eq {F : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0) :
    dslope F 0 w = F w / w - F 0 * w⁻¹ := by
  rw [dslope_of_ne F hw, slope_def_field, sub_zero, sub_div, div_eq_mul_inv (F 0)]

lemma rectangleBoundaryIntegral_div {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    rectangleBoundaryIntegral (fun w : ℂ => F w / w) a T = (2 * π * I) * F 0 := by
  have hid : rectangleBoundaryIntegral (dslope F 0) a T =
      rectangleBoundaryIntegral (fun w : ℂ => F w / w - F 0 * w⁻¹) a T :=
    rectangleBoundaryIntegral_congr_off_zero ha.ne' hT.ne'
      (fun _ hw => rectangle_dslope_eq hw)
  have hzero := rectangleBoundaryIntegral_eq_zero (differentiable_rectangle_dslope hF) a T
  rw [hid, rectangleBoundaryIntegral_sub
    (rectangleIntegrable_div hF.continuous ha.ne' hT.ne')
    ((rectangleIntegrable_inv ha.ne' hT.ne').const_mul (F 0)),
    rectangleBoundaryIntegral_const_mul, rectangleBoundaryIntegral_inv ha hT] at hzero
  exact (sub_eq_zero.mp hzero).trans (mul_comm _ _)

end P90

/- ## ContourGrowth -/

open Complex Filter Real MeasureTheory Set Topology

namespace P90

lemma abs_le_abs_endpoints {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    |x| ≤ |a| + |b| := by
  apply abs_le.mpr
  constructor
  · linarith only [neg_abs_le a, abs_nonneg b, ha]
  · linarith only [le_abs_self b, abs_nonneg a, hb]

/-- The entire completed function has at most quadratic growth in a fixed vertical strip. -/
lemma norm_xi_le_quadratic_strip (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖xi s‖ ≤ C * (1 + s.im ^ 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := completedRiemannZeta0_bounded_strip a b
  let A : ℝ := |a| + |b| + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith only [abs_nonneg a, abs_nonneg b]
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hA2 : 1 ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 1)]
  have hC : 0 ≤ 2 * C₀ * A ^ 2 + 1 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀) (sq_nonneg A)) zero_le_one
  refine ⟨2 * C₀ * A ^ 2 + 1, hC, ?_⟩
  intro s hsa hsb
  have hre := abs_le_abs_endpoints hsa hsb
  have hs : ‖s‖ ≤ A + |s.im| := by
    have hnorm := 𝓻                                 s
    dsimp [A]
    linarith only [hnorm, hre]
  have hs1 : ‖s - 1‖ ≤ A + |s.im| := by
    have hnorm := norm_sub_le s (1 : ℂ)
    rw [norm_one] at hnorm
    have hs' := 𝓻                                 s
    dsimp [A]
    linarith only [hnorm, hs', hre]
  have hB0 : 0 ≤ A + |s.im| := add_nonneg hA0 (abs_nonneg _)
  have hp : ‖s‖ * ‖s - 1‖ ≤ (A + |s.im|) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hs hs1 (norm_nonneg _) hB0
  have hB2 : (A + |s.im|) ^ 2 ≤ 2 * A ^ 2 * (1 + s.im ^ 2) := by
    have hm := mul_nonneg (sub_nonneg.mpr hA2) (sq_nonneg s.im)
    nlinarith only [sq_nonneg (A - |s.im|), sq_abs s.im, hm]
  have hc := hbound s hsa hsb
  have hprod : ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ ≤
      2 * A ^ 2 * (1 + s.im ^ 2) * C₀ := by
    calc
      _ ≤ ‖s‖ * ‖s - 1‖ * C₀ :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp.trans hB2) hC₀
  calc
    ‖xi s‖ ≤ ‖s * (s - 1) * completedRiemannZeta₀ s‖ + ‖(1 : ℂ)‖ :=
      norm_add_le _ _
    _ = ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ + 1 := by
      rw [norm_mul, norm_mul, norm_one]
    _ ≤ 2 * A ^ 2 * (1 + s.im ^ 2) * C₀ + 1 := add_le_add hprod le_rfl
    _ ≤ (2 * C₀ * A ^ 2 + 1) * (1 + s.im ^ 2) := by
      nlinarith only [sq_nonneg s.im]

lemma one_add_add_sq_le (u v : ℝ) :
    1 + (u + v) ^ 2 ≤ 2 * (1 + u ^ 2) * (1 + v ^ 2) := by
  have hp := mul_nonneg (sq_nonneg u) (sq_nonneg v)
  nlinarith only [sq_nonneg (u - v), hp]

lemma vertical_re (x y : ℝ) : ((x : ℂ) + I * y).re = x := by
  simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul,
    mul_zero, sub_self, add_zero]

lemma vertical_im (x y : ℝ) : ((x : ℂ) + I * y).im = y := by
  simp only [add_im, ofReal_im, mul_im, I_re, ofReal_re, I_im, zero_mul,
    one_mul, zero_add]

/-- Uniform quartic growth of the squared completed numerator on a horizontal range. -/
lemma norm_normalizedXiSquare_le_quartic (t a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, a ≤ x → x ≤ b → ∀ y : ℝ,
      ‖normalizedXiSquare t ((x : ℂ) + I * y)‖ ≤ C * (1 + y ^ 4) := by
  obtain ⟨C₀, hC₀, hxi⟩ := norm_xi_le_quadratic_strip (1 / 2 + a) (1 / 2 + b)
  let D : ℝ := C₀ * (2 * (1 + t ^ 2))
  have hD : 0 ≤ D := mul_nonneg hC₀
    (mul_nonneg (by norm_num) (add_nonneg zero_le_one (sq_nonneg t)))
  have hd : 0 < ‖criticalFactor t‖ := norm_pos_iff.mpr (criticalFactor_ne_zero t)
  have hd2 : 0 < ‖criticalFactor t‖ ^ 2 := sq_pos_of_pos hd
  refine ⟨2 * D ^ 2 / ‖criticalFactor t‖ ^ 2,
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg D)) hd2.le, ?_⟩
  intro x hax hxb y
  have hre : (critical t + ((x : ℂ) + I * y)).re = 1 / 2 + x := by
    rw [add_re, critical_re, vertical_re]
  have him : (critical t + ((x : ℂ) + I * y)).im = t + y := by
    rw [add_im, critical_im, vertical_im]
  have hξ := hxi (critical t + ((x : ℂ) + I * y))
    (by rw [hre]; linarith only [hax]) (by rw [hre]; linarith only [hxb])
  rw [him] at hξ
  have hξ' : ‖xi (critical t + ((x : ℂ) + I * y))‖ ≤ D * (1 + y ^ 2) := by
    calc
      _ ≤ C₀ * (1 + (t + y) ^ 2) := hξ
      _ ≤ C₀ * (2 * (1 + t ^ 2) * (1 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left (one_add_add_sq_le t y) hC₀
      _ = _ := by dsimp [D]; ring
  have hsquare : ‖xi (critical t + ((x : ℂ) + I * y))‖ ^ 2 ≤
      (D * (1 + y ^ 2)) ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) hξ'
  have hy : (1 + y ^ 2) ^ 2 ≤ 2 * (1 + y ^ 4) := by
    nlinarith only [sq_nonneg (y ^ 2 - 1)]
  have hnum : ‖xi (critical t + ((x : ℂ) + I * y))‖ ^ 2 ≤
      2 * D ^ 2 * (1 + y ^ 4) := by
    calc
      _ ≤ (D * (1 + y ^ 2)) ^ 2 := hsquare
      _ = D ^ 2 * (1 + y ^ 2) ^ 2 := mul_pow _ _ _
      _ ≤ D ^ 2 * (2 * (1 + y ^ 4)) := mul_le_mul_of_nonneg_left hy (sq_nonneg D)
      _ = _ := by ring
  rw [normalizedXiSquare, norm_pow, norm_div, div_pow]
  calc
    _ ≤ (2 * D ^ 2 * (1 + y ^ 4)) / ‖criticalFactor t‖ ^ 2 :=
      div_le_div_of_nonneg_right hnum hd2.le
    _ = _ := by ring

/-- A common quartic Gaussian majorant on each fixed horizontal range. -/
lemma norm_mellinNumerator_le_gaussian_strip {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, a ≤ x → x ≤ b → ∀ y : ℝ,
      ‖mellinNumerator t ((x : ℂ) + I * y)‖ ≤
        C * (1 + y ^ 4) * 𝒜        (-(128 / t) * y ^ 2) := by
  obtain ⟨C₀, hC₀, hnorm⟩ := norm_normalizedXiSquare_le_quartic t a b
  let D : ℝ := |a| + |b|
  let E : ℝ := 𝒜        (256 * D ^ 2 / t + Real.pi ^ 2 * t / 2048)
  have hE : 0 ≤ E := (𝒪            _).le
  refine ⟨C₀ * E, mul_nonneg hC₀ hE, ?_⟩
  intro x hax hxb y
  have hx : |x| ≤ D := abs_le_abs_endpoints hax hxb
  have hx2 : x ^ 2 ≤ D ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg x) hx
    simpa only [← pow_two, sq_abs] using h
  have he : 𝒜        (256 * x ^ 2 / t + Real.pi ^ 2 * t / 2048) ≤ E := by
    apply 𝒰.mpr              
    exact add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (by norm_num)) ht.le) le_rfl
  have hg : ‖gaussianKernel t ((x : ℂ) + I * y)‖ ≤
      E * 𝒜        (-(128 / t) * y ^ 2) :=
    (norm_gaussianKernel_le_quadratic ht x y).trans
      (mul_le_mul_of_nonneg_right he (𝒪            _).le)
  have hp : 0 ≤ C₀ * (1 + y ^ 4) :=
    mul_nonneg hC₀ (add_nonneg zero_le_one (by nlinarith only [sq_nonneg (y ^ 2)] : (0 : ℝ) ≤ y ^ 4))
  rw [mellinNumerator, norm_mul]
  calc
    _ ≤ (C₀ * (1 + y ^ 4)) * (E * 𝒜        (-(128 / t) * y ^ 2)) :=
      mul_le_mul (hnorm x hax hxb y) hg (norm_nonneg _) hp
    _ = _ := by ring

lemma continuous_vertical (c : ℝ) : Continuous (fun y : ℝ => (c : ℂ) + I * y) :=
  continuous_const.add (continuous_const.mul 𝒲                        )

lemma norm_vertical_ge_re (c y : ℝ) : |c| ≤ ‖(c : ℂ) + I * y‖ := by
  simpa only [vertical_re] using 𝔔                      ((c : ℂ) + I * y)

lemma norm_vertical_ge_im (c y : ℝ) : |y| ≤ ‖(c : ℂ) + I * y‖ := by
  simpa only [vertical_im] using 𝔖                      ((c : ℂ) + I * y)

lemma vertical_ne_zero {c : ℝ} (hc : c ≠ 0) (y : ℝ) : (c : ℂ) + I * y ≠ 0 := by
  intro h
  have hr := congrArg 𝓩          h
  rw [vertical_re, zero_re] at hr
  exact hc hr

lemma continuous_mellinIntegrand_vertical (t c : ℝ) (hc : c ≠ 0) :
    Continuous (fun y : ℝ => mellinIntegrand t ((c : ℂ) + I * y)) := by
  exact ((continuous_mellinNumerator t).comp (continuous_vertical c)).div
    (continuous_vertical c) (vertical_ne_zero hc)

lemma integrable_quartic_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => (1 + y ^ 4) * 𝒜        (-b * y ^ 2)) := by
  simpa only [add_mul, one_mul, Pi.add_apply] using!
    (integrable_exp_neg_mul_sq hb).add (integrable_nat_pow_mul_gaussian hb 4)

lemma integrable_mellinIntegrand_vertical {t : ℝ} (ht : 0 < t) (c : ℝ) (hc : c ≠ 0) :
    Integrable (fun y : ℝ => mellinIntegrand t ((c : ℂ) + I * y)) := by
  obtain ⟨C, hC, hbound⟩ := norm_mellinNumerator_le_gaussian_strip ht c c
  have hb : 0 < 128 / t := div_pos (by norm_num) ht
  have hcpos : 0 < |c| := abs_pos.mpr hc
  refine ((integrable_quartic_gaussian hb).const_mul (C / |c|)).mono'
    (continuous_mellinIntegrand_vertical t c hc).aestronglyMeasurable ?_
  apply 𝓴                          
  intro y
  rw [mellinIntegrand, norm_div]
  calc
    _ ≤ ‖mellinNumerator t ((c : ℂ) + I * y)‖ / |c| :=
      div_le_div_of_nonneg_left (norm_nonneg _) hcpos (norm_vertical_ge_re c y)
    _ ≤ (C * (1 + y ^ 4) * 𝒜        (-(128 / t) * y ^ 2)) / |c| :=
      div_le_div_of_nonneg_right (hbound c le_rfl le_rfl y) hcpos.le
    _ = _ := by ring

/-- Quartic moments of a fixed positive Gaussian tend to zero at infinity. -/
lemma tendsto_quartic_gaussian_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun y : ℝ => (1 + y ^ 4) * 𝒜        (-b * y ^ 2)) atTop (𝓝 0) := by
  have hsquare : Tendsto (fun y : ℝ => y ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  have hzero : Tendsto (fun y : ℝ => 𝒜        (-b * y ^ 2)) atTop (𝓝 0) := by
    simpa only [𝓥                , 𝖔             , one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 b hb).comp hsquare
  have hfour : Tendsto (fun y : ℝ => y ^ 4 * 𝒜        (-b * y ^ 2)) atTop (𝓝 0) := by
    simpa only [𝓥                , 𝓧            , ← pow_mul, Nat.reduceMul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb).comp hsquare
  simpa only [add_mul, one_mul, zero_add] using hzero.add hfour

/-- Uniform decay estimate for the horizontal contour edges above and below the real axis. -/
lemma norm_mellinIntegrand_horizontal_le {t : ℝ} (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ |y| →
      ‖∫ x in -a..a, mellinIntegrand t ((x : ℂ) + I * y)‖ ≤
        C * (1 + y ^ 4) * 𝒜        (-(128 / t) * y ^ 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := norm_mellinNumerator_le_gaussian_strip ht (-a) a
  refine ⟨C₀ * |a - -a|, mul_nonneg hC₀ (abs_nonneg _), ?_⟩
  intro y hy
  have hab : -a ≤ a := by linarith only [ha]
  have hline : ‖∫ x in -a..a, mellinIntegrand t ((x : ℂ) + I * y)‖ ≤
      (C₀ * (1 + y ^ 4) * 𝒜        (-(128 / t) * y ^ 2)) * |a - -a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hw : 1 ≤ ‖(x : ℂ) + I * y‖ := hy.trans (norm_vertical_ge_im x y)
    rw [mellinIntegrand, norm_div]
    calc
      _ ≤ ‖mellinNumerator t ((x : ℂ) + I * y)‖ := by
        simpa only [div_one] using
          div_le_div_of_nonneg_left (norm_nonneg (mellinNumerator t ((x : ℂ) + I * y)))
            (by norm_num : (0 : ℝ) < 1) hw
      _ ≤ _ := hbound x hx.1.le hx.2 y
  calc
    _ ≤ (C₀ * (1 + y ^ 4) * 𝒜        (-(128 / t) * y ^ 2)) * |a - -a| := hline
    _ = _ := by ring

lemma tendsto_mellinIntegrand_horizontal_top {t : ℝ} (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun T : ℝ => ∫ x in -a..a, mellinIntegrand t ((x : ℂ) + I * T))
      atTop (𝓝 (0 : ℂ)) := by
  obtain ⟨C, hC, hbound⟩ := norm_mellinIntegrand_horizontal_le ht a ha
  have hb : 0 < 128 / t := div_pos (by norm_num) ht
  have hlim : Tendsto (fun T : ℝ => C * (1 + T ^ 4) * 𝒜        (-(128 / t) * T ^ 2))
      atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using (tendsto_quartic_gaussian_atTop hb).const_mul C
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact hbound T (hT.trans (le_abs_self T))

lemma tendsto_mellinIntegrand_horizontal_bottom {t : ℝ} (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun T : ℝ => ∫ x in -a..a, mellinIntegrand t ((x : ℂ) + I * (-T)))
      atTop (𝓝 (0 : ℂ)) := by
  obtain ⟨C, hC, hbound⟩ := norm_mellinIntegrand_horizontal_le ht a ha
  have hb : 0 < 128 / t := div_pos (by norm_num) ht
  have hlim : Tendsto (fun T : ℝ => C * (1 + T ^ 4) * 𝒜        (-(128 / t) * T ^ 2))
      atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using (tendsto_quartic_gaussian_atTop hb).const_mul C
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT' : 1 ≤ |-T| := by rw [abs_neg]; exact hT.trans (le_abs_self T)
  have htwo : (-T) ^ 2 = T ^ 2 := by ring
  have hfour : (-T) ^ 4 = T ^ 4 := by ring
  simpa only [htwo, hfour, 𝓏                 ] using hbound (-T) hT'

end P90

/- ## VerticalContour -/

open Complex Filter Real MeasureTheory Set Topology

namespace P90

/-- Passing the finite rectangular residue formula to two infinite vertical lines. -/
lemma vertical_contour_difference {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {a : ℝ} (ha : 0 < a)
    (hplus : Integrable (fun y : ℝ => F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)))
    (hminus : Integrable (fun y : ℝ => F (((-a : ℝ) : ℂ) + I * y) /
      (((-a : ℝ) : ℂ) + I * y)))
    (hbottom : Tendsto (fun T : ℝ => ∫ x : ℝ in -a..a,
      F ((x : ℂ) + I * (-T)) / ((x : ℂ) + I * (-T))) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in -a..a,
      F ((x : ℂ) + I * T) / ((x : ℂ) + I * T)) atTop (𝓝 0)) :
    (∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
      (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y)) =
        (2 * π : ℂ) * F 0 := by
  have hp := intervalIntegral_tendsto_integral hplus tendsto_neg_atTop_atBot tendsto_id
  have hm := intervalIntegral_tendsto_integral hminus tendsto_neg_atTop_atBot tendsto_id
  have hl : Tendsto (fun T : ℝ => rectangleBoundaryIntegral (fun w => F w / w) a T)
      atTop (𝓝 (I * (∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
        I * (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y)))) := by
    simpa only [rectangleBoundaryIntegral, sub_self, zero_add, id_eq] using!
      ((hbottom.sub htop).add (hp.const_mul I)).sub (hm.const_mul I)
  have hr : Tendsto (fun T : ℝ => rectangleBoundaryIntegral (fun w => F w / w) a T)
      atTop (𝓝 ((2 * π * I) * F 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (rectangleBoundaryIntegral_div hF ha hT).symm
  have he := tendsto_nhds_unique hl hr
  apply mul_left_cancel₀ I_ne_zero
  calc
    I * ((∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
        (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y))) =
        I * (∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
          I * (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y)) :=
      mul_sub _ _ _
    _ = (2 * π * I) * F 0 := he
    _ = I * ((2 * π : ℂ) * F 0) := by ring

lemma normalized_vertical_contour_difference {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {a : ℝ} (ha : 0 < a)
    (hplus : Integrable (fun y : ℝ => F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)))
    (hminus : Integrable (fun y : ℝ => F (((-a : ℝ) : ℂ) + I * y) /
      (((-a : ℝ) : ℂ) + I * y)))
    (hbottom : Tendsto (fun T : ℝ => ∫ x : ℝ in -a..a,
      F ((x : ℂ) + I * (-T)) / ((x : ℂ) + I * (-T))) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in -a..a,
      F ((x : ℂ) + I * T) / ((x : ℂ) + I * T)) atTop (𝓝 0)) :
    ((1 / (2 * π) : ℝ) : ℂ) *
      (∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
      ((1 / (2 * π) : ℝ) : ℂ) *
      (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y)) = F 0 := by
  rw [← mul_sub, vertical_contour_difference hF ha hplus hminus hbottom htop]
  have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hc : ((1 / (2 * π) : ℝ) : ℂ) * (2 * π : ℂ) = 1 := by
    norm_cast
    exact one_div_mul_cancel hpi
  rw [← mul_assoc, hc, one_mul]

end P90

/- ## ExactSmoothed -/

open Complex Filter Real MeasureTheory Set Topology
open scoped ComplexConjugate

namespace P90

lemma verticalIntegral_difference {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    verticalIntegral t a - verticalIntegral t (-a) = riemannZeta (critical t) ^ 2 := by
  have h := normalized_vertical_contour_difference (differentiable_mellinNumerator t) ha
    (integrable_mellinIntegrand_vertical ht a ha.ne')
    (integrable_mellinIntegrand_vertical ht (-a) (neg_ne_zero.mpr ha.ne'))
    (tendsto_mellinIntegrand_horizontal_bottom ht a ha.le)
    (tendsto_mellinIntegrand_horizontal_top ht a ha.le)
  simpa only [verticalIntegral, mellinIntegrand, mellinNumerator_zero] using h

/-- The exact smoothed functional equation, before identifying its coefficient weights. -/
lemma mellin_smoothed_exact {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    riemannZeta (critical t) ^ 2 =
      verticalIntegral t a + gammaRatio t ^ 2 * conj (verticalIntegral t a) :=
  zeta_sq_eq_vertical_of_residue t a (verticalIntegral_difference ht ha)

lemma mellin_smoothed_exact_at_two {t : ℝ} (ht : 0 < t) :
    riemannZeta (critical t) ^ 2 =
      verticalIntegral t 2 + gammaRatio t ^ 2 * conj (verticalIntegral t 2) :=
  mellin_smoothed_exact ht (by norm_num)

end P90

/- ## WeightSeriesExpansion -/

open Complex Real MeasureTheory Filter Topology

namespace P90

/-- The integrand of the Gaussian weight attached to the positive integer `n`. -/
noncomputable def weightIntegrand (t : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  gammaWeightSmoothedKernel t w * (n : ℂ) ^ (-w) / w

/-- The smoothed cutoff weight, initially integrated on the line `re w = 2`. -/
noncomputable def smoothingWeight (t : ℝ) (n : ℕ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ y : ℝ, weightIntegrand t n ((2 : ℂ) + I * y)

lemma normalizedXiSquare_eq_gammaWeightPolynomial {t : ℝ} {w : ℂ}
    (hre : 0 < (critical t + w).re) (hne : critical t + w ≠ 1) :
    normalizedXiSquare t w = gammaWeightPolynomial t w *
      (Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 *
        riemannZeta (critical t + w) ^ 2 := by
  rw [normalizedXiSquare, xi_eq_GammaReal_mul_zeta hre hne]
  unfold criticalFactor gammaWeightPolynomial
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma mellinIntegrand_eq_weight_base {t : ℝ} {w : ℂ}
    (hre : 0 < (critical t + w).re) (hne : critical t + w ≠ 1) :
    mellinIntegrand t w = (gammaWeightSmoothedKernel t w / w) *
      riemannZeta (critical t + w) ^ 2 := by
  rw [mellinIntegrand, mellinNumerator,
    normalizedXiSquare_eq_gammaWeightPolynomial hre hne, gammaWeightSmoothedKernel_eq]
  ring

lemma weight_original_re (t y : ℝ) :
    (critical t + ((2 : ℂ) + I * y)).re = 5 / 2 := by
  simp only [𝔉             , critical_re, 𝓱             , 𝕄           ,
    𝔧                , 𝕺           , zero_mul, one_mul, sub_zero]
  norm_num

lemma weight_original_ne_one (t y : ℝ) : critical t + ((2 : ℂ) + I * y) ≠ 1 := by
  intro h
  have h' := congrArg 𝓩          h
  rw [weight_original_re] at h'
  norm_num at h'

lemma weight_original_ne_zero (y : ℝ) : (2 : ℂ) + I * y ≠ 0 := by
  intro h
  have h' := congrArg 𝓩          h
  simp at h'

lemma weight_original_norm_ge_two (y : ℝ) : 2 ≤ ‖(2 : ℂ) + I * y‖ := by
  have h := 𝓹                  ((2 : ℂ) + I * y)
  simpa using h

lemma weight_norm_add_imaginary_sq_le (a : ℂ) (y : ℝ) :
    ‖a + I * y‖ ^ 2 ≤ 2 * (1 + ‖a‖ ^ 2) * (1 + y ^ 2) := by
  have h := norm_add_le a (I * (y : ℂ))
  rw [norm_mul, 𝓰             , one_mul, 𝔨                , 𝓪               ] at h
  have hs := pow_le_pow_left₀ (norm_nonneg (a + I * (y : ℂ))) h 2
  have hp := mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg y)
  nlinarith only [hs, sq_nonneg (‖a‖ - |y|), sq_abs y, hp]

lemma gammaWeightPolynomial_original_norm_le_quartic (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖gammaWeightPolynomial t ((2 : ℂ) + I * y)‖ ≤ C * (1 + y ^ 4) := by
  let A : ℝ := 1 + ‖critical t + 2‖ ^ 2
  let B : ℝ := 1 + ‖critical t + 1‖ ^ 2
  let D : ℝ := ‖critical t * (critical t - 1)‖ ^ 2
  have hA : 0 ≤ A := add_nonneg zero_le_one (sq_nonneg _)
  have hB : 0 ≤ B := add_nonneg zero_le_one (sq_nonneg _)
  have hD : 0 ≤ D := sq_nonneg _
  refine ⟨8 * A * B / D, by positivity, ?_⟩
  intro y
  have h₁ := weight_norm_add_imaginary_sq_le (critical t + 2) y
  have h₂ := weight_norm_add_imaginary_sq_le (critical t + 1) y
  have hy : 0 ≤ 1 + y ^ 2 := add_nonneg zero_le_one (sq_nonneg _)
  have hp : ‖critical t + 2 + I * y‖ ^ 2 * ‖critical t + 1 + I * y‖ ^ 2 ≤
      (2 * A * (1 + y ^ 2)) * (2 * B * (1 + y ^ 2)) :=
    mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hA) hy)
  have hy4 : (1 + y ^ 2) ^ 2 ≤ 2 * (1 + y ^ 4) := by
    nlinarith only [sq_nonneg (y ^ 2 - 1)]
  have hp' : ‖critical t + 2 + I * y‖ ^ 2 * ‖critical t + 1 + I * y‖ ^ 2 ≤
      8 * A * B * (1 + y ^ 4) := by
    calc
      _ ≤ (2 * A * (1 + y ^ 2)) * (2 * B * (1 + y ^ 2)) := hp
      _ = 4 * A * B * (1 + y ^ 2) ^ 2 := by ring
      _ ≤ 4 * A * B * (2 * (1 + y ^ 4)) :=
        mul_le_mul_of_nonneg_left hy4 (by positivity)
      _ = _ := by ring
  have hfirst : critical t + ((2 : ℂ) + I * y) = critical t + 2 + I * y := by ring
  have hsecond : critical t + ((2 : ℂ) + I * y) - 1 = critical t + 1 + I * y := by ring
  rw [gammaWeightPolynomial, norm_pow, norm_div, norm_mul, div_pow, mul_pow,
    hsecond, hfirst]
  calc
    _ ≤ (8 * A * B * (1 + y ^ 4)) / D := div_le_div_of_nonneg_right hp' hD
    _ = _ := by ring

lemma continuous_weightBase_originalVertical (t : ℝ) :
    Continuous (fun y : ℝ => gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) /
      ((2 : ℂ) + I * y)) := by
  have hv : Continuous (fun y : ℝ => (2 : ℂ) + I * y) := by fun_prop
  have hg : Continuous (fun y : ℝ => Gammaℝ (critical t + ((2 : ℂ) + I * y))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (continuousAt_GammaReal_of_re_pos (by rw [weight_original_re]; norm_num)).comp
      (by fun_prop)
  have hp := (differentiable_gammaWeightPolynomial t).continuous.comp hv
  have hgauss := continuous_gaussianKernel_vertical t 2
  have hsm : Continuous (fun y : ℝ => gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)) := by
    simp_rw [gammaWeightSmoothedKernel_eq]
    exact (hp.mul ((hg.div_const _).pow 2)).mul hgauss
  exact hsm.div hv weight_original_ne_zero

lemma norm_weightBase_originalVertical_le_gaussian {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)‖ ≤
        C * (1 + y ^ 4) * 𝒜        (-(128 / t) * y ^ 2) := by
  obtain ⟨C, hC, hP⟩ := gammaWeightPolynomial_original_norm_le_quartic t
  let G : ℝ := gammaVerticalConstant * 𝒜        (Real.pi * t / 2)
  have hG : 0 ≤ G := mul_nonneg gammaVerticalConstant_nonneg (𝒪            _).le
  let E : ℝ := 𝒜        (256 * (2 : ℝ) ^ 2 / t + Real.pi ^ 2 * t / 2048)
  have hE : 0 ≤ E := (𝒪            _).le
  refine ⟨C * G ^ 2 * E, by positivity, ?_⟩
  intro y
  have hr : ‖Gammaℝ (critical t + ((2 : ℂ) + I * y)) / Gammaℝ (critical t)‖ ≤ G := by
    simpa only [add_assoc] using norm_GammaReal_original_vertical_ratio_le_of_nonneg t y ht.le
  have hr2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hpg : ‖gammaWeightPolynomial t ((2 : ℂ) + I * y)‖ *
      ‖Gammaℝ (critical t + ((2 : ℂ) + I * y)) / Gammaℝ (critical t)‖ ^ 2 ≤
      C * (1 + y ^ 4) * G ^ 2 :=
    mul_le_mul (hP y) hr2 (sq_nonneg _) (by positivity)
  have hnorm : ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ ≤
      C * (1 + y ^ 4) * G ^ 2 * (E * 𝒜        (-(128 / t) * y ^ 2)) := by
    rw [gammaWeightSmoothedKernel_eq, norm_mul, norm_mul, norm_pow]
    exact mul_le_mul hpg (norm_gaussianKernel_le_quadratic ht 2 y) (norm_nonneg _) (by positivity)
  have hdiv : ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)‖ ≤
      ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (le_trans (by norm_num) (weight_original_norm_ge_two y))
  exact hdiv.trans (hnorm.trans_eq (by ring))

lemma integrable_weightBase_originalVertical {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ => gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) /
      ((2 : ℂ) + I * y)) := by
  obtain ⟨C, hC, hbound⟩ := norm_weightBase_originalVertical_le_gaussian ht
  have hb : 0 < 128 / t := div_pos (by norm_num) ht
  have hI := ((integrable_nat_pow_mul_gaussian hb 0).add
    (integrable_nat_pow_mul_gaussian hb 4)).const_mul C
  have hI' : Integrable (fun y : ℝ => C * (1 + y ^ 4) * 𝒜        (-(128 / t) * y ^ 2)) := by
    convert hI using 1
    ext y
    simp only [Pi.add_apply, pow_zero, one_mul]
    ring
  exact hI'.mono' (continuous_weightBase_originalVertical t).aestronglyMeasurable
    (ae_of_all _ hbound)

lemma continuous_weightIntegrand_originalVertical (t : ℝ) {n : ℕ} (hn : 0 < n) :
    Continuous (fun y : ℝ => weightIntegrand t n ((2 : ℂ) + I * y)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast 𝔢            hn
  have hc : Continuous (fun y : ℝ => (n : ℂ) ^ (-((2 : ℂ) + I * y))) :=
    (show Continuous (fun y : ℝ => -((2 : ℂ) + I * y)) by fun_prop).const_cpow (Or.inl hn0)
  have h := (continuous_weightBase_originalVertical t).mul hc
  convert h using 1
  ext y
  dsimp [weightIntegrand]
  ring

lemma norm_weightIntegrand_originalVertical (t : ℝ) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    ‖weightIntegrand t n ((2 : ℂ) + I * y)‖ =
      (n : ℝ) ^ (-(2 : ℝ)) *
        ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)‖ := by
  rw [weightIntegrand, norm_div, norm_mul, 𝓀                                hn]
  have hre : (-((2 : ℂ) + I * y)).re = -2 := by simp
  rw [hre, norm_div]
  ring

lemma integrable_weightIntegrand_originalVertical {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun y : ℝ => weightIntegrand t n ((2 : ℂ) + I * y)) := by
  have h := (integrable_weightBase_originalVertical ht).norm.const_mul ((n : ℝ) ^ (-(2 : ℝ)))
  exact h.mono' (continuous_weightIntegrand_originalVertical t hn).aestronglyMeasurable
    (ae_of_all _ (fun y => le_of_eq (norm_weightIntegrand_originalVertical t hn y)))

/-- A separated summable majorant justifies exchanging a series and a real integral. -/
lemma hasSum_integral_of_separable_bound {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    {a : ℕ → ℝ} {B : ℝ → ℝ} (ha : Summable a) (hB : Integrable B)
    (hF : ∀ n, AEStronglyMeasurable (F n))
    (hbound : ∀ n y, ‖F n y‖ ≤ a n * B y)
    (hsum : ∀ y, HasSum (fun n => F n y) (f y)) :
    HasSum (fun n => ∫ y : ℝ, F n y) (∫ y : ℝ, f y) := by
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n y => a n * B y) hF
  · exact fun n => ae_of_all _ (hbound n)
  · exact ae_of_all _ (fun y => ha.mul_right (B y))
  · simpa only [tsum_mul_right] using hB.const_mul (∑' n, a n)
  · exact ae_of_all _ hsum

noncomputable def weightSeriesIntegrand (t : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  (gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)) *
    ((divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^
      (-(critical t + ((2 : ℂ) + I * y))))

lemma continuous_weightSeriesIntegrand (t : ℝ) (n : ℕ) :
    Continuous (weightSeriesIntegrand t n) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast 𝕁                n
  have hc : Continuous (fun y : ℝ => ((n + 1 : ℕ) : ℂ) ^
      (-(critical t + ((2 : ℂ) + I * y)))) :=
    (show Continuous (fun y : ℝ => -(critical t + ((2 : ℂ) + I * y))) by
      fun_prop).const_cpow (Or.inl hn)
  exact (continuous_weightBase_originalVertical t).mul (continuous_const.mul hc)

lemma norm_weightSeriesIntegrand (t : ℝ) (n : ℕ) (y : ℝ) :
    ‖weightSeriesIntegrand t n y‖ =
      ((divisorCoeff (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) *
        ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)‖ := by
  rw [weightSeriesIntegrand, norm_mul, norm_divisor_series_term, weight_original_re]
  ring

lemma hasSum_weightSeriesIntegrand (t y : ℝ) :
    HasSum (fun n : ℕ => weightSeriesIntegrand t n y)
      (mellinIntegrand t ((2 : ℂ) + I * y)) := by
  have hre : 0 < (critical t + ((2 : ℂ) + I * y)).re := by
    rw [weight_original_re]; norm_num
  rw [mellinIntegrand_eq_weight_base hre (weight_original_ne_one t y)]
  exact (hasSum_divisor_series_succ (s := critical t + ((2 : ℂ) + I * y))
    (by rw [weight_original_re]; norm_num)).mul_left _

lemma weightSeriesIntegrand_eq_const_mul (t : ℝ) (n : ℕ) (y : ℝ) :
    weightSeriesIntegrand t n y =
      ((divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t)) *
        weightIntegrand t (n + 1) ((2 : ℂ) + I * y) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast 𝕁                n
  rw [weightSeriesIntegrand, weightIntegrand, neg_add, 𝔯                _ _ hn]
  ring

lemma summable_weight_series_majorant :
    Summable (fun n : ℕ => (divisorCoeff (n + 1) : ℝ) *
      ((n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by
  exact (summable_divisor_rpow (by norm_num : (1 : ℝ) < 5 / 2)).comp_injective
    (fun a b h => 𝓸                    h)

lemma hasSum_integral_weightSeriesIntegrand {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => ∫ y : ℝ, weightSeriesIntegrand t n y)
      (∫ y : ℝ, mellinIntegrand t ((2 : ℂ) + I * y)) := by
  apply hasSum_integral_of_separable_bound summable_weight_series_majorant
    (integrable_weightBase_originalVertical ht).norm
    (fun n => (continuous_weightSeriesIntegrand t n).aestronglyMeasurable)
  · exact fun n y => le_of_eq (norm_weightSeriesIntegrand t n y)
  · exact hasSum_weightSeriesIntegrand t

lemma hasSum_smoothing_weights {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ =>
      (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        smoothingWeight t (n + 1)) (verticalIntegral t 2) := by
  have h := (hasSum_integral_weightSeriesIntegrand ht).mul_left
    (((1 / (2 * Real.pi) : ℝ) : ℂ))
  apply h.congr_fun
  intro n
  simp_rw [weightSeriesIntegrand_eq_const_mul]
  rw [integral_const_mul, smoothingWeight]
  ring

end P90

/- ## UniformWeightTails -/

open Complex Filter Real MeasureTheory Set Topology

namespace P90

lemma norm_shift_div_le_one_add {z : ℂ} (hz : 1 ≤ ‖z‖) (w : ℂ) :
    ‖(z + w) / z‖ ≤ 1 + ‖w‖ := by
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
  rw [norm_div]
  calc
    _ ≤ (‖z‖ + ‖w‖) / ‖z‖ :=
      div_le_div_of_nonneg_right (norm_add_le z w) hz0.le
    _ = 1 + ‖w‖ / ‖z‖ := by rw [add_div, div_self hz0.ne']
    _ ≤ _ := add_le_add le_rfl (div_le_self (norm_nonneg w) hz)

lemma gammaWeightPolynomial_norm_le_global {t : ℝ} (ht : 1 ≤ t) (w : ℂ) :
    ‖gammaWeightPolynomial t w‖ ≤ (1 + ‖w‖) ^ 4 := by
  have htn : t ≤ ‖critical t‖ := by
    simpa only [critical_im] using 𝓣                  (critical t)
  have hs : 1 ≤ ‖critical t‖ := ht.trans htn
  have hm : 1 ≤ ‖critical t - 1‖ := by rw [norm_critical_sub_one]; exact hs
  have hA := norm_shift_div_le_one_add hs w
  have hB := norm_shift_div_le_one_add hm w
  have he : critical t - 1 + w = critical t + w - 1 := by ring
  rw [he] at hB
  have hp := mul_le_mul hA hB (norm_nonneg _)
    (add_nonneg zero_le_one (norm_nonneg w))
  calc
    _ = (‖(critical t + w) / critical t‖ *
        ‖(critical t + w - 1) / (critical t - 1)‖) ^ 2 := by
      rw [gammaWeightPolynomial, ← div_mul_div_comm, norm_pow, norm_mul]
    _ ≤ ((1 + ‖w‖) * (1 + ‖w‖)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp 2
    _ = _ := by ring

lemma quartic_three_add_le {u : ℝ} (hu : 0 ≤ u) :
    (3 + u) ^ 4 ≤ 648 * (1 + u ^ 4) := by
  have hfirst : (3 + u) ^ 2 ≤ 2 * (9 + u ^ 2) := by
    nlinarith only [sq_nonneg (3 - u)]
  have hsecond : (9 + u ^ 2) ^ 2 ≤ 2 * (81 + u ^ 4) := by
    nlinarith only [sq_nonneg (9 - u ^ 2)]
  calc
    _ = ((3 + u) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (9 + u ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ = 4 * (9 + u ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (81 + u ^ 4)) :=
      mul_le_mul_of_nonneg_left hsecond (by norm_num)
    _ ≤ _ := by nlinarith only [pow_nonneg hu 4]

lemma gammaWeightPolynomial_original_norm_le_uniform {t : ℝ} (ht : 1 ≤ t) (y : ℝ) :
    ‖gammaWeightPolynomial t ((2 : ℂ) + I * y)‖ ≤ 648 * (1 + y ^ 4) := by
  have hw : ‖(2 : ℂ) + I * y‖ ≤ 2 + |y| := by
    simpa only [norm_mul, 𝓰             , one_mul, 𝔨                , 𝓪               ,
      𝔥                 ] using norm_add_le (2 : ℂ) (I * (y : ℂ))
  have hadd : 1 + ‖(2 : ℂ) + I * y‖ ≤ 3 + |y| := by linarith only [hw]
  calc
    _ ≤ (1 + ‖(2 : ℂ) + I * y‖) ^ 4 := gammaWeightPolynomial_norm_le_global ht _
    _ ≤ (3 + |y|) ^ 4 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) hadd 4
    _ ≤ 648 * (1 + |y| ^ 4) := quartic_three_add_le (abs_nonneg y)
    _ = _ := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]

lemma gammaReal_original_ratio_sq_le {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    ‖Gammaℝ (critical t + ((2 : ℂ) + I * y)) / Gammaℝ (critical t)‖ ^ 2 ≤
      gammaVerticalConstant ^ 2 * 𝒜        (π * t) := by
  have h := norm_GammaReal_original_vertical_ratio_le_of_nonneg t y ht
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  have he : (𝒜        (π * t / 2)) ^ 2 = 𝒜        (π * t) := by
    rw [pow_two, ← 𝒾           ]
    congr 1
    ring
  simpa only [add_assoc, mul_pow, he] using hs

/-- A uniform bound before taking the tails; it retains the original Gaussian. -/
lemma gammaWeightSmoothedKernel_original_norm_le_uniform {t : ℝ} (ht : 1 ≤ t) (y : ℝ) :
    ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ ≤
      (648 * gammaVerticalConstant ^ 2) * (1 + y ^ 4) *
        (𝒜        (π * t) * ‖gaussianKernel t ((2 : ℂ) + I * y)‖) := by
  have hp := gammaWeightPolynomial_original_norm_le_uniform ht y
  have hg := gammaReal_original_ratio_sq_le (le_trans (by norm_num) ht) y
  rw [gammaWeightSmoothedKernel_eq, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ (648 * (1 + y ^ 4) * (gammaVerticalConstant ^ 2 * 𝒜        (π * t))) *
        ‖gaussianKernel t ((2 : ℂ) + I * y)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul hp hg (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma gammaWeightSmoothedKernel_original_tail_le {t y : ℝ} (ht : 1 ≤ t)
    (hy : t / 4 ≤ |y|) :
    ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ ≤
      (648 * gammaVerticalConstant ^ 2 * 𝒜        1024) * 𝒜        (-t) *
        ((1 + y ^ 4) * 𝒜        (-42 * |y|)) := by
  calc
    _ ≤ (648 * gammaVerticalConstant ^ 2) * (1 + y ^ 4) *
        (𝒜        (π * t) * ‖gaussianKernel t ((2 : ℂ) + I * y)‖) :=
      gammaWeightSmoothedKernel_original_norm_le_uniform ht y
    _ ≤ (648 * gammaVerticalConstant ^ 2) * (1 + y ^ 4) *
        (𝒜        1024 * 𝒜        (-t) * 𝒜        (-42 * |y|)) := by
      exact mul_le_mul_of_nonneg_left (gaussian_kernel_original_tail_le ht hy) (by positivity)
    _ = _ := by ring

end P90

/- ## WeightTailBounds -/

open Complex Filter Real MeasureTheory Set Topology

namespace P90

/-- Removing a symmetric finite interval leaves only the two tails. -/
lemma norm_integral_sub_interval_le {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    {T : ℝ} (hT : 0 ≤ T) (hbound : ∀ y, T ≤ |y| → ‖f y‖ ≤ g y) :
    ‖(∫ y : ℝ, f y) - ∫ y : ℝ in -T..T, f y‖ ≤ ∫ y : ℝ, g y := by
  have hTT : -T ≤ T := by linarith only [hT]
  rw [intervalIntegral.integral_of_le hTT, ← setIntegral_compl measurableSet_Ioc hf]
  calc
    _ ≤ ∫ y : ℝ in (Ioc (-T) T)ᶜ, ‖f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ in (Ioc (-T) T)ᶜ, g y := by
      apply setIntegral_mono_on hf.norm.integrableOn hg.integrableOn measurableSet_Ioc.compl
      intro y hy
      apply hbound y
      by_contra h
      have hy' := abs_lt.mp (lt_of_not_ge h)
      exact hy ⟨hy'.1, hy'.2.le⟩
    _ ≤ _ := setIntegral_le_integral hg (𝓴                           hg0)

noncomputable def truncatedSmoothingWeight (t : ℝ) (n : ℕ) (T : ℝ) : ℂ :=
  ((1 / (2 * π) : ℝ) : ℂ) *
    ∫ y : ℝ in -T..T, weightIntegrand t n ((2 : ℂ) + I * y)

noncomputable def originalWeightTailConstant : ℝ :=
  (1 / (2 * π)) * (648 * gammaVerticalConstant ^ 2 * 𝒜        1024) *
    ∫ y : ℝ, (1 + |y| ^ 4) * 𝒜        (-42 * |y|)

lemma originalWeightTailConstant_nonneg : 0 ≤ originalWeightTailConstant := by
  unfold originalWeightTailConstant
  apply mul_nonneg
  · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) 𝒳.le          ))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (𝒪            _).le)
  · apply integral_nonneg
    intro y
    exact mul_nonneg (add_nonneg zero_le_one (pow_nonneg (abs_nonneg y) 4)) (𝒪            _).le

lemma weightIntegrand_original_tail_bound {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : t / 4 ≤ |y|) :
    ‖weightIntegrand t n ((2 : ℂ) + I * y)‖ ≤
      ((n : ℝ) ^ (-(2 : ℝ)) *
        (648 * gammaVerticalConstant ^ 2 * 𝒜        1024) * 𝒜        (-t)) *
          ((1 + |y| ^ 4) * 𝒜        (-42 * |y|)) := by
  have hn0 : 0 ≤ (n : ℝ) ^ (-(2 : ℝ)) := 𝒸                (𝒬               n) _
  have hdiv : ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) /
      ((2 : ℂ) + I * y)‖ ≤ ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ := by
    rw [norm_div]
    apply div_le_self (norm_nonneg _)
    exact le_trans (by norm_num) (weight_original_norm_ge_two y)
  rw [norm_weightIntegrand_originalVertical t hn y]
  calc
    _ ≤ (n : ℝ) ^ (-(2 : ℝ)) * ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ :=
      mul_le_mul_of_nonneg_left hdiv hn0
    _ ≤ (n : ℝ) ^ (-(2 : ℝ)) *
        ((648 * gammaVerticalConstant ^ 2 * 𝒜        1024) * 𝒜        (-t) *
          ((1 + y ^ 4) * 𝒜        (-42 * |y|))) :=
      mul_le_mul_of_nonneg_left (gammaWeightSmoothedKernel_original_tail_le ht hy) hn0
    _ = _ := by
      have hfour : |y| ^ 4 = y ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
      rw [hfour]
      ring

/-- Uniform truncation of the coefficient weight on the original line. -/
lemma smoothingWeight_sub_truncated_le {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : 0 < n) :
    ‖smoothingWeight t n - truncatedSmoothingWeight t n (t / 4)‖ ≤
      originalWeightTailConstant * 𝒜        (-t) * (n : ℝ) ^ (-(2 : ℝ)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  let B : ℝ := (n : ℝ) ^ (-(2 : ℝ)) *
    (648 * gammaVerticalConstant ^ 2 * 𝒜        1024) * 𝒜        (-t)
  have hB : 0 ≤ B := by
    exact mul_nonneg (mul_nonneg (𝒸                (𝒬               n) _)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (𝒪            _).le))
        (𝒪            _).le
  have hg := (integrable_polynomial_exp_neg_abs (by norm_num : (0 : ℝ) < 42) 4).const_mul B
  have hg0 (y : ℝ) : 0 ≤ B * ((1 + |y| ^ 4) * 𝒜        (-42 * |y|)) :=
    mul_nonneg hB (mul_nonneg
      (add_nonneg zero_le_one (pow_nonneg (abs_nonneg y) 4)) (𝒪            _).le)
  have h := norm_integral_sub_interval_le (integrable_weightIntegrand_originalVertical ht0 hn)
    hg hg0 (div_nonneg ht0.le (by norm_num))
    (fun y hy => weightIntegrand_original_tail_bound ht hn hy)
  rw [smoothingWeight, truncatedSmoothingWeight, ← mul_sub, norm_mul]
  have hpi : 0 ≤ (1 : ℝ) / (2 * π) :=
    div_nonneg zero_le_one (mul_nonneg (by norm_num) 𝒳.le          )
  rw [𝓅                      hpi]
  calc
    _ ≤ (1 / (2 * π)) *
        (∫ y : ℝ, B * ((1 + |y| ^ 4) * 𝒜        (-42 * |y|))) :=
      mul_le_mul_of_nonneg_left h hpi
    _ = _ := by
      rw [integral_const_mul]
      unfold originalWeightTailConstant B
      ring

end P90

/- ## ArithmeticWeightDecay -/

namespace P90

open Finset Filter Real Topology

/-- The elementary hyperbola estimate for one divisor coefficient. -/
lemma card_divisors_le_two_sqrt (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * 𝒞         n := by
  have hsmall : (n.divisors.filter (· ≤ 𝒱        n)).card ≤ 𝒱        n := by
    calc
      _ ≤ (𝓊          1 (𝒱        n)).card := by
        apply 𝖌                  
        intro d hd
        obtain ⟨hd, hdle⟩ := 𝒯.mp                 hd
        exact 𝓲.mpr              ⟨𝔟                       hd, hdle⟩
      _ = 𝒱        n := by simp only [𝕓           , 𝔲                 ]
  have hnat := (card_divisors_le_twice_small n n le_rfl).trans
    (Nat.mul_le_mul_left 2 hsmall)
  have hcast : (n.divisors.card : ℝ) ≤ 2 * (𝒱        n : ℝ) := by exact_mod_cast hnat
  apply hcast.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply 𝓳                    
  exact_mod_cast 𝕎            n

lemma card_divisors_div_sqrt_le_two (n : ℕ) :
    (n.divisors.card : ℝ) / 𝒞         n ≤ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (div_le_iff₀ (𝓂.mpr             (𝓈.mpr            (𝓾                  hn)))).mpr
      (card_divisors_le_two_sqrt n)

/-- An arbitrary subset of an integer interval inherits the divisor hyperbola bound. -/
lemma sum_card_divisors_subset_Ioc_le_log (s : Finset ℕ) (N Y : ℕ)
    (hNY : N ≤ Y) (hs : s ⊆ 𝒻          N Y) :
    (∑ n ∈ s, (n.divisors.card : ℝ)) ≤
      2 * (Y - N : ℕ) * (1 + 𝒢        (𝒱        Y)) + 2 * (𝒱        Y : ℝ) := by
  calc
    _ ≤ ∑ n ∈ 𝒻          N Y, (n.divisors.card : ℝ) :=
      𝓍                                     hs (fun n _ _ => 𝒬               _)
    _ ≤ _ := by
      simpa only [Nat.add_sub_of_le hNY] using sum_card_divisors_Ioc_le_log N (Y - N)

/-- A uniform lower bound for the integers in a set allows the square-root weight
to be removed before applying interval divisor estimates. -/
lemma sum_card_divisors_div_sqrt_le_unweighted (s : Finset ℕ) {q : ℝ}
    (hq : 0 < q) (hs : ∀ n ∈ s, q / 2 ≤ (n : ℝ)) :
    (∑ n ∈ s, (n.divisors.card : ℝ) / 𝒞         n) ≤
      (2 / 𝒞         q) * ∑ n ∈ s, (n.divisors.card : ℝ) := by
  have hR : 0 < 𝒞         q := 𝓂.mpr             hq
  rw [𝓔             ]
  apply 𝒴                
  intro n hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (half_pos hq) (hs n hn)
  have hsn : 0 < 𝒞         (n : ℝ) := 𝓂.mpr             hnpos
  have hq4 : q ≤ 4 * (n : ℝ) := by
    have hq2 : q ≤ 2 * (n : ℝ) := by linarith only [hs n hn]
    exact hq2.trans (mul_le_mul_of_nonneg_right (by norm_num) hnpos.le)
  have hroot : 𝒞         q ≤ 2 * 𝒞         (n : ℝ) := by
    apply 𝔶.mpr               
    refine ⟨mul_nonneg (by norm_num) hsn.le, ?_⟩
    simpa only [mul_pow, 𝓭            hnpos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] using hq4
  apply (div_le_iff₀ hsn).mpr
  have hratio : 1 ≤ (2 / 𝒞         q) * 𝒞         (n : ℝ) := by
    have hratio' : 1 ≤ (2 * 𝒞         (n : ℝ)) / 𝒞         q :=
      (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hroot)
    simpa only [div_mul_eq_mul_div] using hratio'
  calc
    (n.divisors.card : ℝ) = (n.divisors.card : ℝ) * 1 := (mul_one _).symm
    _ ≤ (n.divisors.card : ℝ) * ((2 / 𝒞         q) * 𝒞         (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio (𝒬               _)
    _ = _ := by ring

/-- A square-root sized window, enlarged by an integer factor, has only polynomial
growth in that factor after the critical-line square-root weight is inserted. -/
lemma sum_card_divisors_div_sqrt_window (s : Finset ℕ) {q : ℝ} (hq : 1 ≤ q)
    (k : ℕ) (hslo : ∀ n ∈ s, q / 2 ≤ (n : ℝ))
    (hswin : ∀ n ∈ s, |(n : ℝ) - q| < ((k : ℝ) + 1) * 𝒞         q) :
    (∑ n ∈ s, (n.divisors.card : ℝ) / 𝒞         n) ≤
      32 * ((k : ℝ) + 2) ^ 2 * (1 + 𝒢        q) := by
  let R := 𝒞         q
  let r := ((k : ℝ) + 1) * R
  let N := ⌊q - r⌋₊
  let Y := ⌊q + r⌋₊
  let B := (k : ℝ) + 2
  let L := 1 + 𝒢        q
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hRpos : 0 < R := 𝓂.mpr             hqpos
  have hRone : 1 ≤ R := by simpa only [𝖒            ] using 𝔁                 hq
  have hRle : R ≤ q := 𝔤.mpr                     (Or.inr hq)
  have hRsq : R ^ 2 = q := 𝓭            hqpos.le
  have hk : (0 : ℝ) ≤ k := 𝒬               _
  have hB : 2 ≤ B := by dsimp [B]; linarith only [hk]
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hr : 0 ≤ r := mul_nonneg (by linarith only [hk]) hRpos.le
  have hNle : N ≤ Y := 𝕆              (by linarith only [hr])
  have hY : (Y : ℝ) ≤ q + r := 𝕐            (add_nonneg hqpos.le hr)
  have hN : q - r - 1 < (N : ℝ) := Nat.sub_one_lt_floor (q - r)
  have hYone : 1 ≤ Y := 𝕏            (by simpa only [𝔄           ] using
    (hq.trans (le_add_of_nonneg_right hr)))
  have hs : s ⊆ 𝒻          N Y := by
    intro n hn
    have hnpos : n ≠ 0 := by
      have hp := lt_of_lt_of_le (half_pos hqpos) (hslo n hn)
      exact 𝔢            (𝓈.mp            hp)
    obtain ⟨hl, hu⟩ := abs_lt.mp (hswin n hn)
    refine 𝓋.mpr              ⟨(Nat.floor_lt' hnpos).mpr ?_, 𝕏            ?_⟩
    · dsimp [N, r]
      linarith only [hl]
    · dsimp [Y, r]
      linarith only [hu]
  have hH : ((Y - N : ℕ) : ℝ) ≤ 3 * B * R := by
    rw [𝕒            hNle]
    have hraw : (Y : ℝ) - N < 2 * r + 1 := by linarith only [hY, hN]
    have hrB : 2 * r + 1 ≤ 3 * B * R := by
      have hBR : 0 ≤ ((k : ℝ) + 4) * R := mul_nonneg (by linarith only [hk]) hRpos.le
      dsimp [r, B]
      nlinarith only [hRone, hBR]
    exact hraw.le.trans hrB
  have hYB : (Y : ℝ) ≤ B * q := by
    have hmul := mul_le_mul_of_nonneg_left hRle (show 0 ≤ (k : ℝ) + 1 by linarith only [hk])
    dsimp [r, B] at *
    linarith only [hY, hmul]
  have hSpos : (0 : ℝ) < 𝒱        Y := by
    exact_mod_cast Nat.sqrt_pos.mpr (lt_of_lt_of_le 𝔎               hYone)
  have hSsq : (𝒱        Y : ℝ) ^ 2 ≤ (Y : ℝ) := by exact_mod_cast 𝕎            Y
  have hS : (𝒱        Y : ℝ) ≤ B * R := by
    apply (𝓳                     hSsq).trans
    apply 𝔶.mpr               
    refine ⟨mul_nonneg hBpos.le hRpos.le, ?_⟩
    have hBsq : B ≤ B ^ 2 := by nlinarith only [hB]
    calc
      (Y : ℝ) ≤ B * q := hYB
      _ ≤ B ^ 2 * q := mul_le_mul_of_nonneg_right hBsq hqpos.le
      _ = (B * R) ^ 2 := by rw [mul_pow, hRsq]
  have hlogq : 0 ≤ 𝒢        q := 𝓠               hq
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hlogq]
  have hlog : 1 + 𝒢        (𝒱        Y) ≤ 2 * B * L := by
    have hSY : (𝒱        Y : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.sqrt_le_self Y
    have hlogS := 𝓢               hSpos (hSY.trans hYB)
    have hlogB := 𝔐                          hBpos
    rw [𝖚            hBpos.ne' hqpos.ne'] at hlogS
    have hBL := mul_nonneg (show 0 ≤ 2 * B - 1 by linarith only [hB]) hlogq
    dsimp [L]
    nlinarith only [hlogS, hlogB, hB, hBL]
  have hnum : (∑ n ∈ s, (n.divisors.card : ℝ)) ≤ 14 * B ^ 2 * R * L := by
    apply (sum_card_divisors_subset_Ioc_le_log s N Y hNle hs).trans
    have hfirst : 2 * ((Y - N : ℕ) : ℝ) * (1 + 𝒢        (𝒱        Y)) ≤
        12 * B ^ 2 * R * L := by
      calc
        _ ≤ 2 * ((Y - N : ℕ) : ℝ) * (2 * B * L) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) (𝒬               _))
        _ ≤ 2 * (3 * B * R) * (2 * B * L) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num))
          exact mul_nonneg (mul_nonneg (by norm_num) hBpos.le) (le_trans zero_le_one hL)
        _ = _ := by ring
    have hsecond : 2 * (𝒱        Y : ℝ) ≤ 2 * B ^ 2 * R * L := by
      have hBsq : B ≤ B ^ 2 := by nlinarith only [hB]
      calc
        _ ≤ 2 * (B * R) := mul_le_mul_of_nonneg_left hS (by norm_num)
        _ ≤ 2 * B ^ 2 * R := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBsq (by norm_num : (0 : ℝ) ≤ 2)) hRpos.le
        _ ≤ _ := le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) hRpos.le) hL
    linarith only [hfirst, hsecond]
  calc
    _ ≤ (2 / R) * ∑ n ∈ s, (n.divisors.card : ℝ) :=
      sum_card_divisors_div_sqrt_le_unweighted s hqpos hslo
    _ ≤ (2 / R) * (14 * B ^ 2 * R * L) :=
      mul_le_mul_of_nonneg_left hnum (div_nonneg (by norm_num) hRpos.le)
    _ = 28 * B ^ 2 * L := by field_simp [hRpos.ne']; ring
    _ ≤ 32 * B ^ 2 * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg B))
        (le_trans zero_le_one hL)

/-- On a bounded multiplicative interval, logarithmic distance controls additive distance. -/
lemma abs_sub_one_le_two_abs_log {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    |x - 1| ≤ 2 * |𝒢        x| := by
  rcases le_total x 1 with hx1 | hx1
  · have hlog := 𝔐                          hx
    have hlog0 : 𝒢        x ≤ 0 := 𝔾               hx.le hx1
    rw [abs_of_nonpos (sub_nonpos.mpr hx1), abs_of_nonpos hlog0]
    linarith only [hlog, hlog0]
  · have hlog := 𝖙                              hx
    have hlog0 : 0 ≤ 𝒢        x := 𝓠               hx1
    have hmul : x - 1 ≤ x * 𝒢        x := by
      have h := mul_le_mul_of_nonneg_left hlog hx.le
      simpa only [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] using h
    have hbound := mul_le_mul_of_nonneg_right hx2 hlog0
    rw [abs_of_nonneg (sub_nonneg.mpr hx1), abs_of_nonneg hlog0]
    exact hmul.trans hbound

lemma abs_sub_le_two_mul_log_ratio {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hx2 : x ≤ 2 * q) :
    |x - q| ≤ 2 * q * |𝒢        (x / q)| := by
  have h := abs_sub_one_le_two_abs_log (div_pos hx hq)
    ((div_le_iff₀ hq).mpr hx2)
  rw [div_sub_one hq.ne', abs_div, abs_of_pos hq] at h
  have hm := (div_le_iff₀ hq).mp h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hm

lemma log_weight_le_additive_weight {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hx2 : x ≤ 2 * q) :
    𝒜        (-𝒞         q * |𝒢        (x / q)| / 64) ≤
      𝒜        (-(|x - q| / 𝒞         q) / 128) := by
  have hR := 𝓂.mpr             hq
  have hRsq := 𝓭            hq.le
  have hlog := abs_sub_le_two_mul_log_ratio hq hx hx2
  have hdiv : |x - q| / 𝒞         q ≤ 2 * 𝒞         q * |𝒢        (x / q)| := by
    apply (div_le_iff₀ hR).mpr
    calc
      |x - q| ≤ 2 * q * |𝒢        (x / q)| := hlog
      _ = (2 * 𝒞         q * |𝒢        (x / q)|) * 𝒞         q := by
        calc
          _ = 2 * (𝒞         q) ^ 2 * |𝒢        (x / q)| := by rw [hRsq]
          _ = _ := by ring
  apply 𝒰.mpr              
  linarith only [hdiv]

lemma summable_log_weight_shell_majorant :
    Summable (fun k : ℕ => 32 * ((k : ℝ) + 2) ^ 2 * 𝒜        (-(k : ℝ) / 128)) := by
  have h0 := (𝓎                                     0 (r := 1 / 128) (by norm_num)).mul_left 128
  have h1 := (𝓎                                     1 (r := 1 / 128) (by norm_num)).mul_left 128
  have h2 := (𝓎                                     2 (r := 1 / 128) (by norm_num)).mul_left 32
  apply ((h2.add h1).add h0).congr
  intro k
  have he : -(1 / 128 : ℝ) * (k : ℝ) = -(k : ℝ) / 128 := by ring
  simp only [he, pow_zero, pow_one]
  ring

/-- Summing all central logarithmic shells costs only a single logarithm,
with a constant independent of the real center and of the chosen finite set. -/
lemma sum_log_weight_central_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ), 1 ≤ q → ∀ (s : Finset ℕ),
      (∀ n ∈ s, q / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * q) →
      (∑ n ∈ s, (n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64)) ≤
      C * (1 + 𝒢        q) := by
  let b : ℕ → ℝ := fun k => 32 * ((k : ℝ) + 2) ^ 2 * 𝒜        (-(k : ℝ) / 128)
  have hb : Summable b := summable_log_weight_shell_majorant
  have hb0 : ∀ k, 0 ≤ b k := by
    intro k
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (𝓁               _)
  refine ⟨∑' k, b k, tsum_nonneg hb0, ?_⟩
  intro q hq s hs
  let g : ℕ → ℕ := fun n => ⌊|(n : ℝ) - q| / 𝒞         q⌋₊
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hR : 0 < 𝒞         q := 𝓂.mpr             hqpos
  have hL : 0 ≤ 1 + 𝒢        q := add_nonneg zero_le_one (𝓠               hq)
  have hfiber : ∀ k : ℕ,
      (∑ n ∈ s with g n = k, (n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64)) ≤
      b k * (1 + 𝒢        q) := by
    intro k
    have hmass := sum_card_divisors_div_sqrt_window (s.filter (fun n => g n = k)) hq k
      (fun n hn => (hs n (𝒯.mp                 hn).1).1) (by
        intro n hn
        have hg : g n = k := (𝒯.mp                 hn).2
        have hfloor := Nat.lt_floor_add_one (|(n : ℝ) - q| / 𝒞         q)
        change |(n : ℝ) - q| / 𝒞         q < (g n : ℝ) + 1 at hfloor
        rw [hg] at hfloor
        exact (div_lt_iff₀ hR).mp hfloor)
    have hw : ∀ n ∈ s.filter (fun n => g n = k),
        𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64) ≤
          𝒜        (-(k : ℝ) / 128) := by
      intro n hn
      obtain ⟨hnmem, hg⟩ := 𝒯.mp                 hn
      have hnpos := lt_of_lt_of_le (half_pos hqpos) (hs n hnmem).1
      apply (log_weight_le_additive_weight hqpos hnpos (hs n hnmem).2).trans
      have hfloor := 𝕐            (div_nonneg (abs_nonneg ((n : ℝ) - q)) hR.le)
      change (g n : ℝ) ≤ |(n : ℝ) - q| / 𝒞         q at hfloor
      rw [hg] at hfloor
      apply 𝒰.mpr              
      linarith only [hfloor]
    calc
      _ ≤ ∑ n ∈ s with g n = k,
          (n.divisors.card : ℝ) / 𝒞         n * 𝒜        (-(k : ℝ) / 128) := by
        apply 𝒴                
        intro n hn
        exact mul_le_mul_of_nonneg_left (hw n hn)
          (div_nonneg (𝒬               _) (𝓛                _))
      _ = (∑ n ∈ s with g n = k, (n.divisors.card : ℝ) / 𝒞         n) *
          𝒜        (-(k : ℝ) / 128) := (𝔹              _ _ _).symm
      _ ≤ (32 * ((k : ℝ) + 2) ^ 2 * (1 + 𝒢        q)) *
          𝒜        (-(k : ℝ) / 128) :=
        mul_le_mul_of_nonneg_right hmass (𝓁               _)
      _ = _ := by dsimp [b]; ring
  calc
    _ = ∑ k ∈ s.image g, ∑ n ∈ s with g n = k,
        (n.divisors.card : ℝ) / 𝒞         n *
          𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64) :=
      (𝖃                               (fun n hn => 𝖊                       g hn) _).symm
    _ ≤ ∑ k ∈ s.image g, b k * (1 + 𝒢        q) :=
      𝒴                 (fun k _ => hfiber k)
    _ = (∑ k ∈ s.image g, b k) * (1 + 𝒢        q) := (𝔹              _ _ _).symm
    _ ≤ (∑' k, b k) * (1 + 𝒢        q) :=
      mul_le_mul_of_nonneg_right (Summable.sum_le_tsum (s.image g) (fun k _ => hb0 k) hb) hL

end P90

/- ## ArithmeticWeightTail -/

namespace P90

open Finset Filter Real Topology

/-- Outside a fixed multiplicative neighborhood, the logarithmic distance has a
positive absolute lower bound. -/
lemma log_ratio_far {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hfar : x ≤ q / 2 ∨ 2 * q ≤ x) :
    𝒢        2 ≤ |𝒢        (x / q)| := by
  rcases hfar with hlo | hhi
  · have hratio : 2 ≤ q / x := (le_div_iff₀ hx).mpr (by linarith only [hlo])
    have hlog := 𝓢               (by norm_num : (0 : ℝ) < 2) hratio
    have heq : 𝒢        (q / x) = -𝒢        (x / q) := by
      rw [𝓇            hq.ne' hx.ne', 𝓇            hx.ne' hq.ne']
      ring
    rw [heq] at hlog
    exact hlog.trans (neg_le_abs _)
  · have hratio : 2 ≤ x / q := (le_div_iff₀ hq).mpr hhi
    exact (𝓢               (by norm_num : (0 : ℝ) < 2) hratio).trans (le_abs_self _)

/-- Splitting the logarithmic exponent in two leaves both a rapidly decaying
parameter factor and a summable inverse-square majorant in the integer variable. -/
lemma log_weight_far_le_inverse_square {q x u : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hu : 4 ≤ u) (hfar : x ≤ q / 2 ∨ 2 * q ≤ x) :
    𝒜        (-u * |𝒢        (x / q)|) ≤
      𝒜        (-(u / 2) * 𝒢        2) * (q / x) ^ 2 := by
  have hu0 : 0 ≤ u / 2 := by linarith only [hu]
  have hdist := log_ratio_far hq hx hfar
  have hfirst := mul_le_mul_of_nonneg_left hdist hu0
  have hsecond : 2 * 𝒢        (x / q) ≤ (u / 2) * |𝒢        (x / q)| := by
    calc
      _ ≤ 2 * |𝒢        (x / q)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hu]) (abs_nonneg _)
  have hexp : -u * |𝒢        (x / q)| ≤
      -(u / 2) * 𝒢        2 + (-2 * 𝒢        (x / q)) := by
    linarith only [hfirst, hsecond]
  have hinv : 𝒜        (-2 * 𝒢        (x / q)) = (q / x) ^ 2 := by
    have hlog : -2 * 𝒢        (x / q) = 2 * 𝒢        (q / x) := by
      rw [𝓇            hx.ne' hq.ne', 𝓇            hq.ne' hx.ne']
      ring
    rw [hlog]
    calc
      𝒜        (2 * 𝒢        (q / x)) = 𝒜        (𝒢        (q / x) + 𝒢        (q / x)) := by
        congr 1
        ring
      _ = 𝒜        (𝒢        (q / x)) * 𝒜        (𝒢        (q / x)) := 𝒾            _ _
      _ = (q / x) ^ 2 := by rw [𝖜            (div_pos hq hx)]; ring
  calc
    _ ≤ 𝒜        (-(u / 2) * 𝒢        2 + (-2 * 𝒢        (x / q))) := 𝒰.mpr               hexp
    _ = _ := by rw [𝒾           , hinv]

lemma divisor_log_weight_far_le {q : ℝ} (hq : 0 < q) (hR : 256 ≤ 𝒞         q)
    (n : ℕ) (hfar : (n : ℝ) ≤ q / 2 ∨ 2 * q ≤ (n : ℝ)) :
    (n.divisors.card : ℝ) / 𝒞         n *
      𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64) ≤
    (2 * q ^ 2 * 𝒜        (-𝒞         q * 𝒢        2 / 128)) * (1 / (n : ℝ) ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [𝔸                , 𝔭                , 𝔚            , zero_div, zero_mul,
      zero_pow (by decide : 2 ≠ 0), div_zero, mul_zero, le_refl]
  have hnpos : (0 : ℝ) < n := 𝓈.mpr            (𝓾                  hn)
  have hu : (4 : ℝ) ≤ 𝒞         q / 64 := by linarith only [hR]
  have hweight := log_weight_far_le_inverse_square hq hnpos hu hfar
  have hexp : -(𝒞         q / 64) * |𝒢        ((n : ℝ) / q)| =
      -𝒞         q * |𝒢        ((n : ℝ) / q)| / 64 := by ring
  rw [hexp] at hweight
  calc
    _ ≤ 2 * 𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64) :=
      mul_le_mul_of_nonneg_right (card_divisors_div_sqrt_le_two n) (𝓁               _)
    _ ≤ 2 * (𝒜        (-(𝒞         q / 64 / 2) * 𝒢        2) * (q / (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hweight (by norm_num)
    _ = _ := by
      have he : -(𝒞         q / 64 / 2) * 𝒢        2 =
          -𝒞         q * 𝒢        2 / 128 := by ring
      rw [he]
      field_simp [hnpos.ne']

/-- The parameter factor left over from the far tail tends to zero. -/
lemma tendsto_log_weight_tail_factor :
    Tendsto (fun q : ℝ => 2 * q ^ 2 * 𝒜        (-𝒞         q * 𝒢        2 / 128))
      atTop (𝓝 0) := by
  have hb : 0 < 𝒢        2 / 128 := div_pos (𝔀            (by norm_num)) (by norm_num)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (𝒢        2 / 128) hb).comp
    𝔛                      
  have hnat : Tendsto (fun q : ℝ => (𝒞         q) ^ 4 *
      𝒜        (-(𝒢        2 / 128) * 𝒞         q)) atTop (𝓝 0) := by
    simpa only [𝓥                , 𝖗              ] using h
  have htwo := hnat.const_mul 2
  simp only [mul_zero] at htwo
  apply htwo.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
  have hs : (𝒞         q) ^ 4 = q ^ 2 := by
    calc
      (𝒞         q) ^ 4 = ((𝒞         q) ^ 2) ^ 2 := by ring
      _ = q ^ 2 := by rw [𝓭            hq]
  have he : -(𝒢        2 / 128) * 𝒞         q =
      -𝒞         q * 𝒢        2 / 128 := by ring
  rw [hs, he]
  ring

/-- Uniform finite-sum form of the arithmetic smoothing estimate. -/
lemma sum_divisor_log_weight_eventually_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in atTop, ∀ s : Finset ℕ,
      (∑ n ∈ s, (n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64)) ≤
      C * (1 + 𝒢        q) := by
  classical
  obtain ⟨C, hC0, hC⟩ := sum_log_weight_central_le
  let D := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  have hseries : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    𝔍.mpr                             (by decide)
  have hD0 : 0 ≤ D := tsum_nonneg (fun n => div_nonneg zero_le_one (sq_nonneg _))
  have hfactor := (tendsto_log_weight_tail_factor.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hR := 𝔛.eventually                       (eventually_ge_atTop (256 : ℝ))
  refine ⟨C + D, add_nonneg hC0 hD0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hfactor, hR] with q hq hfac hroot
  intro s
  let p : ℕ → Prop := fun n => q / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * q
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hL : 1 ≤ 1 + 𝒢        q := le_add_of_nonneg_right (𝓠               hq)
  have hcentral := hC q hq (s.filter p) (fun n hn => (𝒯.mp                 hn).2)
  have htail : (∑ n ∈ s with ¬p n, (n.divisors.card : ℝ) / 𝒞         n *
      𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64)) ≤ D := by
    calc
      _ ≤ ∑ n ∈ s with ¬p n, 1 / (n : ℝ) ^ 2 := by
        apply 𝒴                
        intro n hn
        have hnot := (𝒯.mp                 hn).2
        have hfar : (n : ℝ) ≤ q / 2 ∨ 2 * q ≤ (n : ℝ) := by
          dsimp [p] at hnot
          rcases not_and_or.mp hnot with hlo | hhi
          · exact Or.inl (le_of_lt (not_le.mp hlo))
          · exact Or.inr (le_of_lt (not_le.mp hhi))
        apply (divisor_log_weight_far_le hqpos hroot n hfar).trans
        have hm := mul_le_mul_of_nonneg_right hfac.le
          (div_nonneg zero_le_one (sq_nonneg (n : ℝ)))
        simpa only [one_mul] using hm
      _ ≤ D := Summable.sum_le_tsum _ (fun n _ => div_nonneg zero_le_one (sq_nonneg _)) hseries
  calc
    _ = (∑ n ∈ s with p n, (n.divisors.card : ℝ) / 𝒞         n *
          𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64)) +
        (∑ n ∈ s with ¬p n, (n.divisors.card : ℝ) / 𝒞         n *
          𝒜        (-𝒞         q * |𝒢        ((n : ℝ) / q)| / 64)) :=
      (𝖂                                    s p _).symm
    _ ≤ C * (1 + 𝒢        q) + D := add_le_add hcentral htail
    _ ≤ C * (1 + 𝒢        q) + D * (1 + 𝒢        q) :=
      add_le_add le_rfl (le_mul_of_one_le_right hD0 hL)
    _ = _ := by ring

/-- The logarithmic smoothing window at the analytic cutoff `t / (2π)` has the
same bound with the stronger exponential scale `sqrt t`. -/
lemma tsum_divisor_log_weight_critical_cutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      Summable (fun n : ℕ => (n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) ∧
      (∑' n : ℕ, (n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) ≤
      C * (1 + 𝒢        t) := by
  obtain ⟨C, hC, hgeneric⟩ := sum_divisor_log_weight_eventually_le
  have hqfun : Tendsto (fun t : ℝ => t / (2 * Real.pi)) atTop atTop :=
    Filter.Tendsto.atTop_div_const 𝓑               tendsto_id
  refine ⟨C, hC, ?_⟩
  filter_upwards [hqfun.eventually hgeneric, eventually_ge_atTop (1 : ℝ)] with t hbound ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hqpos : 0 < t / (2 * Real.pi) := div_pos htpos 𝓑              
  have hden : 1 ≤ 2 * Real.pi := by linarith only [𝔏             ]
  have hqt : t / (2 * Real.pi) ≤ t := div_le_self htpos.le hden
  have hR := 𝔁                 hqt
  have hterm : ∀ n : ℕ,
      (n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64) ≤
      (n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         (t / (2 * Real.pi)) *
          |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64) := by
    intro n
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (𝒬               _) (𝓛                _))
    apply 𝒰.mpr              
    have hm := mul_le_mul_of_nonneg_right hR
      (abs_nonneg (𝒢        ((n : ℝ) / (t / (2 * Real.pi)))))
    linarith only [hm]
  have hfinite : ∀ s : Finset ℕ,
      (∑ n ∈ s, (n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) ≤
      C * (1 + 𝒢        t) := by
    intro s
    calc
      _ ≤ ∑ n ∈ s, (n.divisors.card : ℝ) / 𝒞         n *
          𝒜        (-𝒞         (t / (2 * Real.pi)) *
            |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64) :=
        𝒴                 (fun n _ => hterm n)
      _ ≤ C * (1 + 𝒢        (t / (2 * Real.pi))) := hbound s
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (𝓢               hqpos hqt)) hC
  have hnonneg : 0 ≤ (fun n : ℕ => (n.divisors.card : ℝ) / 𝒞         n *
      𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) := by
    intro n
    exact mul_nonneg (div_nonneg (𝒬               _) (𝓛                _)) (𝓁               _)
  exact ⟨summable_of_sum_le hnonneg hfinite, 𝖑                      hnonneg hfinite⟩

end P90

/- ## WeightCentralBounds -/

open Complex Real MeasureTheory Set

namespace P90

lemma weight_scale_pos {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    0 < (t / (2 * Real.pi)) / (n : ℝ) := by
  exact div_pos (div_pos ht (mul_pos (by norm_num) 𝒳          )) (𝓈.mpr            hn)

lemma norm_weightIntegrand_central_of_norm_ge {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {x y d : ℝ} (hd : 0 < d)
    (hdw : d ≤ ‖(x : ℂ) + I * y‖)
    (hx : |x| ≤ 𝒞         t / 64) (hy : |y| ≤ t / 4) :
    ‖weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (6 * 𝒜        2 / d) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ x *
        𝒜        (-(251 / t) * y ^ 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hn0 : 0 < (n : ℝ) := 𝓈.mpr            hn
  have hq0 : 0 < t / (2 * Real.pi) := div_pos ht0 (mul_pos (by norm_num) 𝒳          )
  have hre : (-((x : ℂ) + I * y)).re = -x := by simp
  have hN : 0 ≤ (n : ℝ) ^ (-x) := (𝖕                    hn0 _).le
  rw [weightIntegrand, norm_div, norm_mul, 𝓀                                hn, hre]
  calc
    _ ≤ (‖gammaWeightSmoothedKernel t ((x : ℂ) + I * y)‖ * (n : ℝ) ^ (-x)) / d :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hN) hd hdw
    _ ≤ ((6 * 𝒜        2 * (t / (2 * Real.pi)) ^ x *
        𝒜        (-(251 / t) * y ^ 2)) * (n : ℝ) ^ (-x)) / d :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (gammaWeightSmoothedKernel_norm_le_central_xy ht hx hy) hN)
        hd.le
    _ = _ := by
      rw [𝖝             hq0.le hn0.le, 𝔗             hn0.le]
      ring

lemma norm_weightIntegrand_central_vertical {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx0 : x ≠ 0)
    (hx : |x| ≤ 𝒞         t / 64) (hy : |y| ≤ t / 4) :
    ‖weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (6 * 𝒜        2 / |x|) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ x *
        𝒜        (-(251 / t) * y ^ 2) := by
  apply norm_weightIntegrand_central_of_norm_ge ht hn (abs_pos.mpr hx0) _ hx hy
  simpa using 𝔔                      ((x : ℂ) + I * y)

lemma weight_gaussian_integral_le_sqrt {t : ℝ} (ht : 0 < t) :
    (∫ y : ℝ, 𝒜        (-(251 / t) * y ^ 2)) ≤ 𝒞         t := by
  rw [integral_gaussian]
  apply 𝔁                
  have hpi : Real.pi ≤ (251 : ℝ) := (le_of_lt 𝓯              ).trans (by norm_num)
  calc
    Real.pi / (251 / t) = Real.pi * t / 251 := div_div_eq_mul_div _ _ _
    _ ≤ 251 * t / 251 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi ht.le) (by norm_num)
    _ = t := by ring

lemma weight_central_vertical_integral_norm_le {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : |c| = 𝒞         t / 64) :
    ‖∫ y in -(t / 4)..(t / 4), weightIntegrand t n ((c : ℂ) + I * y)‖ ≤
      (384 * 𝒜        2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ c := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hsq : 0 < 𝒞         t := 𝓂.mpr             ht0
  have hc0 : c ≠ 0 := by
    have h := div_pos hsq (by norm_num : (0 : ℝ) < 64)
    rw [← hc] at h
    exact abs_pos.mp h
  let A : ℝ := (6 * 𝒜        2 / |c|) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let g : ℝ → ℝ := fun y => A * 𝒜        (-(251 / t) * y ^ 2)
  have hgi : Integrable g :=
    (integrable_exp_neg_mul_sq (div_pos (by norm_num : (0 : ℝ) < 251) ht0)).const_mul A
  have hgn : ∀ y, 0 ≤ g y := fun y => mul_nonneg hA (𝒪            _).le
  have hab : -(t / 4) ≤ t / 4 := by linarith
  have hpoint : ∀ y ∈ Ioc (-(t / 4)) (t / 4),
      ‖weightIntegrand t n ((c : ℂ) + I * y)‖ ≤ g y := by
    intro y hy
    exact norm_weightIntegrand_central_vertical ht hn hc0 hc.le
      (abs_le.mpr ⟨hy.1.le, hy.2⟩)
  calc
    _ ≤ ∫ y in -(t / 4)..(t / 4), g y :=
      intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ hpoint) hgi.intervalIntegrable
    _ ≤ ∫ y : ℝ, g y := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_le_integral hgi (ae_of_all _ hgn)
    _ = A * ∫ y : ℝ, 𝒜        (-(251 / t) * y ^ 2) := integral_const_mul _ _
    _ ≤ A * 𝒞         t := mul_le_mul_of_nonneg_left (weight_gaussian_integral_le_sqrt ht0) hA
    _ = _ := by
      dsimp [A]
      rw [hc]
      field_simp [ne_of_gt hsq]
      ring

lemma norm_weightIntegrand_central_horizontal {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : |x| ≤ 𝒞         t / 64) (hy : |y| = t / 4) :
    ‖weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (24 * 𝒜        2 / t) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ x *
        𝒜        (-(251 * t / 16)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hdw : t / 4 ≤ ‖(x : ℂ) + I * y‖ := by
    rw [← hy]
    simpa using 𝔖                      ((x : ℂ) + I * y)
  have hy2 : y ^ 2 = t ^ 2 / 16 := by
    have h := congrArg (fun z : ℝ => z ^ 2) hy
    simpa only [sq_abs, div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] using h
  have he : -(251 / t) * y ^ 2 = -(251 * t / 16) := by
    rw [hy2]
    field_simp [ht0.ne']
  have hc : 6 * 𝒜        2 / (t / 4) = 24 * 𝒜        2 / t := by
    rw [div_div_eq_mul_div]
    ring
  simpa only [he, hc] using norm_weightIntegrand_central_of_norm_ge ht hn
    (div_pos ht0 (by norm_num)) hdw hx hy.le

lemma weight_central_horizontal_integral_norm_le {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {a b y : ℝ} (hy : |y| = t / 4)
    (hwidth : |b - a| ≤ t)
    (hstrip : ∀ x ∈ uIcc a b, |x| ≤ 𝒞         t / 64)
    (hpower : ∀ x ∈ uIcc a b,
      ((t / (2 * Real.pi)) / (n : ℝ)) ^ x ≤ ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ)) :
    ‖∫ x in a..b, weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (24 * 𝒜        2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hq := weight_scale_pos ht0 hn
  let M : ℝ := (24 * 𝒜        2 / t) *
    ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-(251 * t / 16))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpoint : ∀ x ∈ uIoc a b, ‖weightIntegrand t n ((x : ℂ) + I * y)‖ ≤ M := by
    intro x hx
    have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
    apply (norm_weightIntegrand_central_horizontal ht hn (hstrip x hx') hy).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpower x hx') (by positivity)) (𝒪            _).le
  have he : 𝒜        (-(251 * t / 16)) ≤ 𝒜        (-t) := by
    apply 𝒰.mpr              
    linarith only [ht0]
  calc
    _ ≤ M * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    _ ≤ M * t := mul_le_mul_of_nonneg_left hwidth hM
    _ = (24 * 𝒜        2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) *
        𝒜        (-(251 * t / 16)) := by
      dsimp [M]
      field_simp [ht0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

lemma weight_shift_ge_two {t : ℝ} (ht : 16384 ≤ t) : 2 ≤ 𝒞         t / 64 := by
  have h : (128 : ℝ) ≤ 𝒞         t := 𝓳                     (by norm_num; exact ht)
  linarith only [h]

lemma weight_shift_interval_width {t c : ℝ} (ht : 16384 ≤ t)
    (hc : |c| = 𝒞         t / 64) : |2 - c| ≤ t := by
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht
  have hs : 𝒞         t ≤ t := 𝔤.mpr                     (Or.inr ht1)
  have hca := abs_le.mp hc.le
  apply abs_le.mpr
  constructor <;> linarith only [hca.1, hca.2, hs, ht]

lemma weight_horizontal_integral_norm_le_left {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) (hnq : (n : ℝ) ≤ t / (2 * Real.pi))
    {y : ℝ} (hy : |y| = t / 4) :
    ‖∫ x in -(𝒞         t / 64)..2, weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (24 * 𝒜        2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-t) := by
  have ha := weight_shift_ge_two ht
  have ha0 : 0 ≤ 𝒞         t / 64 := le_trans (by norm_num) ha
  have hc : -(𝒞         t / 64) ≤ (2 : ℝ) := by linarith only [ha0]
  have hn0 : 0 < (n : ℝ) := 𝓈.mpr            hn
  have hratio : 1 ≤ (t / (2 * Real.pi)) / (n : ℝ) := (one_le_div hn0).mpr hnq
  apply weight_central_horizontal_integral_norm_le (le_trans (by norm_num) ht) hn hy
    (weight_shift_interval_width ht (by rw [abs_neg, abs_of_nonneg ha0]))
  · intro x hx
    rw [uIcc_of_le hc] at hx
    exact abs_le.mpr ⟨hx.1, hx.2.trans ha⟩
  · intro x hx
    rw [uIcc_of_le hc] at hx
    exact 𝔂                                hratio hx.2

lemma weight_horizontal_integral_norm_le_right {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) (hqn : t / (2 * Real.pi) ≤ (n : ℝ))
    {y : ℝ} (hy : |y| = t / 4) :
    ‖∫ x in (𝒞         t / 64)..2, weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (24 * 𝒜        2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-t) := by
  have ha := weight_shift_ge_two ht
  have ha0 : 0 ≤ 𝒞         t / 64 := le_trans (by norm_num) ha
  have hn0 : 0 < (n : ℝ) := 𝓈.mpr            hn
  have hratio0 := weight_scale_pos (lt_of_lt_of_le (by norm_num) ht) hn
  have hratio : (t / (2 * Real.pi)) / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hqn
  apply weight_central_horizontal_integral_norm_le (le_trans (by norm_num) ht) hn hy
    (weight_shift_interval_width ht (abs_of_nonneg ha0))
  · intro x hx
    rw [uIcc_of_ge ha] at hx
    have hx0 : 0 ≤ x := le_trans (by norm_num) hx.1
    rw [abs_of_nonneg hx0]
    exact hx.2
  · intro x hx
    rw [uIcc_of_ge ha] at hx
    exact 𝔃                                hratio0 hratio hx.1

end P90

/- ## CoefficientContour -/

open Complex Filter Real MeasureTheory Set Topology
open scoped Interval

namespace P90

noncomputable def rectangleBoundaryIntegralBetween (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + I * (-T))) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + I * T)) +
    I * (∫ y : ℝ in -T..T, f ((b : ℂ) + I * y)) -
    I * (∫ y : ℝ in -T..T, f ((a : ℂ) + I * y))

lemma rectangleBoundaryIntegralBetween_centered (f : ℂ → ℂ) (a T : ℝ) :
    rectangleBoundaryIntegralBetween f (-a) a T = rectangleBoundaryIntegral f a T := rfl

lemma rectangleBoundaryIntegralBetween_eq_zero_on {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ∀ w : ℂ, w.re ∈ uIcc a b → w.im ∈ uIcc (-T) T →
      DifferentiableAt ℂ f w) :
    rectangleBoundaryIntegralBetween f a b T = 0 := by
  have hd : DifferentiableOn ℂ f
      ([[((⟨a, -T⟩ : ℂ).re), (⟨b, T⟩ : ℂ).re]] ×ℂ
        [[((⟨a, -T⟩ : ℂ).im), (⟨b, T⟩ : ℂ).im]]) := by
    intro w hw
    exact (hf w hw.1 hw.2).differentiableWithinAt
  have h := 𝓘                                                          f
    (⟨a, -T⟩ : ℂ) (⟨b, T⟩ : ℂ) hd
  simpa only [rectangleBoundaryIntegralBetween, ofReal_neg, smul_eq_mul, mul_comm] using h

lemma rectangle_im_lower {T : ℝ} (hT : 0 ≤ T) {y : ℝ}
    (hy : y ∈ uIcc (-T) T) : -T ≤ y := by
  have hy' : y ∈ Icc (-T) T := by
    simpa only [uIcc_of_le (neg_le_self hT)] using hy
  exact hy'.1

lemma rectangleBoundaryIntegralBetween_eq_zero_strip {F : ℂ → ℂ} {t T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hT : 0 ≤ T) (hTt : T < t) (a b : ℝ) :
    rectangleBoundaryIntegralBetween F a b T = 0 := by
  apply rectangleBoundaryIntegralBetween_eq_zero_on
  intro w _ hw
  apply hF
  have hl := rectangle_im_lower hT hw
  linarith

lemma strip_continuous_horizontal {F : ℂ → ℂ} {t b : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hb : 0 < t + b) : Continuous (fun x : ℝ => F ((x : ℂ) + I * b)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hh : 0 < t + ((x : ℂ) + I * b).im := by simpa using hb
  have hl : ContinuousAt (fun u : ℝ => (u : ℂ) + I * b) x :=
    (𝒲.add                         continuous_const).continuousAt
  exact ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + I * b) (g := F) (x := x)
    (hF _ hh).continuousAt hl

lemma strip_continuous_horizontal_div {F : ℂ → ℂ} {t b : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hb : 0 < t + b) (hb0 : b ≠ 0) :
    Continuous (fun x : ℝ => F ((x : ℂ) + I * b) / ((x : ℂ) + I * b)) := by
  exact (strip_continuous_horizontal hF hb).div
    (𝒲.add                         continuous_const)
    (fun x => rectangle_horizontal_ne_zero x b hb0)

lemma strip_continuousOn_vertical {F : ℂ → ℂ} {t T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hT : 0 ≤ T) (hTt : T < t) (c : ℝ) :
    ContinuousOn (fun y : ℝ => F ((c : ℂ) + I * y)) (uIcc (-T) T) := by
  intro y hy
  have hl := rectangle_im_lower hT hy
  have hh : 0 < t + ((c : ℂ) + I * y).im := by
    simp only [add_im, ofReal_im, ofReal_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    linarith
  have hline : ContinuousAt (fun u : ℝ => (c : ℂ) + I * u) y :=
    (continuous_const.add (continuous_const.mul 𝒲                        )).continuousAt
  exact (ContinuousAt.comp (f := fun u : ℝ => (c : ℂ) + I * u) (g := F) (x := y)
    (hF _ hh).continuousAt hline).continuousWithinAt

lemma strip_continuousOn_vertical_div {F : ℂ → ℂ} {t T c : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hT : 0 ≤ T) (hTt : T < t) (hc : c ≠ 0) :
    ContinuousOn (fun y : ℝ => F ((c : ℂ) + I * y) / ((c : ℂ) + I * y))
      (uIcc (-T) T) := by
  exact (strip_continuousOn_vertical hF hT hTt c).div
    (continuous_const.add (continuous_const.mul 𝒲                        )).continuousOn
    (fun y _ => rectangle_vertical_ne_zero c y hc)

lemma rectangleIntegrable_div_strip {F : ℂ → ℂ} {t a T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ha : a ≠ 0) (hT : 0 < T) (hTt : T < t) :
    RectangleIntegrable (fun w : ℂ => F w / w) a T := by
  have hb := strip_continuous_horizontal_div hF
    (show 0 < t + (-T) by linarith) (neg_ne_zero.mpr hT.ne')
  have hu := strip_continuous_horizontal_div hF
    (show 0 < t + T by linarith) hT.ne'
  refine ⟨?_, hu.intervalIntegrable _ _,
    (strip_continuousOn_vertical_div hF hT.le hTt ha).intervalIntegrable,
    (strip_continuousOn_vertical_div hF hT.le hTt (neg_ne_zero.mpr ha)).intervalIntegrable⟩
  simpa only [ofReal_neg] using hb.intervalIntegrable (-a) a

lemma differentiableAt_strip_dslope {F : ℂ → ℂ} {t : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ht : 0 < t) {z : ℂ} (hz : 0 < t + z.im) :
    DifferentiableAt ℂ (dslope F 0) z := by
  let U : Set ℂ := {w : ℂ | 0 < t + w.im}
  have hU : IsOpen U := isOpen_lt continuous_const
    (continuous_const.add 𝕴                    )
  have h0 : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds (by simpa only [U, mem_setOf_eq, zero_im, add_zero] using ht)
  have hd : DifferentiableOn ℂ F U := fun w hw => (hF w hw).differentiableWithinAt
  have hg : DifferentiableOn ℂ (dslope F 0) U :=
    (𝓽                               h0).mpr hd
  exact (hg z hz).differentiableAt (hU.mem_nhds hz)

lemma rectangleBoundaryIntegral_div_strip {F : ℂ → ℂ} {t a T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ha : 0 < a) (hT : 0 < T) (hTt : T < t) :
    rectangleBoundaryIntegral (fun w : ℂ => F w / w) a T = (2 * π * I) * F 0 := by
  have hg : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ (dslope F 0) w :=
    fun _ hw => differentiableAt_strip_dslope hF (hT.trans hTt) hw
  have hzero : rectangleBoundaryIntegral (dslope F 0) a T = 0 := by
    rw [← rectangleBoundaryIntegralBetween_centered]
    exact rectangleBoundaryIntegralBetween_eq_zero_strip hg hT.le hTt (-a) a
  have hid : rectangleBoundaryIntegral (dslope F 0) a T =
      rectangleBoundaryIntegral (fun w : ℂ => F w / w - F 0 * w⁻¹) a T :=
    rectangleBoundaryIntegral_congr_off_zero ha.ne' hT.ne' (fun _ hw => rectangle_dslope_eq hw)
  rw [hid, rectangleBoundaryIntegral_sub
    (rectangleIntegrable_div_strip hF ha.ne' hT hTt)
    ((rectangleIntegrable_inv ha.ne' hT.ne').const_mul (F 0)),
    rectangleBoundaryIntegral_const_mul, rectangleBoundaryIntegral_inv ha hT] at hzero
  exact (sub_eq_zero.mp hzero).trans (mul_comm _ _)

lemma rectangleBoundaryIntegralBetween_div_eq_zero_pos {F : ℂ → ℂ} {t a b T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) (hTt : T < t) :
    rectangleBoundaryIntegralBetween (fun w : ℂ => F w / w) a b T = 0 := by
  apply rectangleBoundaryIntegralBetween_eq_zero_on
  intro w hr hi
  have hl := rectangle_im_lower hT hi
  have hre : 0 < w.re := (lt_min ha hb).trans_le hr.1
  have hw0 : w ≠ 0 := 𝕥                         hre
  exact (hF w (by linarith)).div differentiableAt_id hw0

lemma rectangleBoundaryIntegralBetween_add (f : ℂ → ℂ) (a b c T : ℝ)
    (hb : Continuous (fun x : ℝ => f ((x : ℂ) + I * (-T))))
    (hu : Continuous (fun x : ℝ => f ((x : ℂ) + I * T))) :
    rectangleBoundaryIntegralBetween f a c T =
      rectangleBoundaryIntegralBetween f a b T + rectangleBoundaryIntegralBetween f b c T := by
  have hbot := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hb.intervalIntegrable a b) (hb.intervalIntegrable b c)
  have htop := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hu.intervalIntegrable a b) (hu.intervalIntegrable b c)
  unfold rectangleBoundaryIntegralBetween
  rw [← hbot, ← htop]
  ring

lemma rectangleBoundaryIntegralBetween_div_neg_pos {F : ℂ → ℂ} {t a b T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) (hTt : T < t) :
    rectangleBoundaryIntegralBetween (fun w : ℂ => F w / w) a b T =
      (2 * π * I) * F 0 := by
  have hbot : Continuous (fun x : ℝ => F ((x : ℂ) + I * (-T)) /
      ((x : ℂ) + I * (-T))) := by
    simpa only [ofReal_neg] using strip_continuous_horizontal_div hF
      (show 0 < t + (-T) by linarith) (neg_ne_zero.mpr hT.ne')
  have htop := strip_continuous_horizontal_div hF
    (show 0 < t + T by linarith) hT.ne'
  rw [rectangleBoundaryIntegralBetween_add (fun w : ℂ => F w / w) a (-a) b T hbot htop,
    rectangleBoundaryIntegralBetween_div_eq_zero_pos hF (neg_pos.mpr ha) hb hT.le hTt,
    add_zero]
  have h := rectangleBoundaryIntegral_div_strip hF (neg_pos.mpr ha) hT hTt
  simpa only [← rectangleBoundaryIntegralBetween_centered, neg_neg] using h

noncomputable def weightContourNumerator (t : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  gammaWeightSmoothedKernel t w * (n : ℂ) ^ (-w)

lemma weightContourNumerator_zero (t : ℝ) (n : ℕ) : weightContourNumerator t n 0 = 1 := by
  simp only [weightContourNumerator, gammaWeightSmoothedKernel_zero, neg_zero,
    𝕰                , mul_one]

lemma differentiableAt_weightContourNumerator (t : ℝ) {n : ℕ} (hn : 0 < n)
    {w : ℂ} (hw : 0 < t + w.im) :
    DifferentiableAt ℂ (weightContourNumerator t n) w := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : Differentiable ℂ (fun u : ℂ => (n : ℂ) ^ (-u)) :=
    differentiable_neg.const_cpow (Or.inl hn0)
  exact (differentiableAt_gammaWeightSmoothedKernel t hw).mul (hp w)

lemma weight_rectangle_pos {t c T : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : 0 < c) (hT : 0 < T) (hTt : T < t) :
    rectangleBoundaryIntegralBetween (weightIntegrand t n) c 2 T = 0 := by
  change rectangleBoundaryIntegralBetween (fun w : ℂ => weightContourNumerator t n w / w) c 2 T = 0
  exact rectangleBoundaryIntegralBetween_div_eq_zero_pos
    (fun _ hw => differentiableAt_weightContourNumerator t hn hw) hc (by norm_num) hT.le hTt

lemma weight_rectangle_neg {t c T : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : c < 0) (hT : 0 < T) (hTt : T < t) :
    rectangleBoundaryIntegralBetween (weightIntegrand t n) c 2 T = 2 * π * I := by
  change rectangleBoundaryIntegralBetween (fun w : ℂ => weightContourNumerator t n w / w) c 2 T = _
  have h := rectangleBoundaryIntegralBetween_div_neg_pos
    (fun _ hw => differentiableAt_weightContourNumerator t hn hw) hc
    (by norm_num : (0 : ℝ) < 2) hT hTt
  simpa only [weightContourNumerator_zero, mul_one] using h

lemma weight_vertical_shift_pos {t c T : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : 0 < c) (hT : 0 < T) (hTt : T < t) :
    I * ((∫ y : ℝ in -T..T, weightIntegrand t n ((2 : ℂ) + I * y)) -
      (∫ y : ℝ in -T..T, weightIntegrand t n ((c : ℂ) + I * y))) =
    0 - ((∫ x : ℝ in c..2, weightIntegrand t n ((x : ℂ) + I * (-T))) -
      (∫ x : ℝ in c..2, weightIntegrand t n ((x : ℂ) + I * T))) := by
  apply (eq_sub_iff_add_eq).mpr
  calc
    _ = rectangleBoundaryIntegralBetween (weightIntegrand t n) c 2 T := by
      unfold rectangleBoundaryIntegralBetween
      push_cast
      ring
    _ = 0 := weight_rectangle_pos hn hc hT hTt

lemma weight_vertical_shift_neg {t c T : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : c < 0) (hT : 0 < T) (hTt : T < t) :
    I * ((∫ y : ℝ in -T..T, weightIntegrand t n ((2 : ℂ) + I * y)) -
      (∫ y : ℝ in -T..T, weightIntegrand t n ((c : ℂ) + I * y))) =
    (2 * π * I) - ((∫ x : ℝ in c..2, weightIntegrand t n ((x : ℂ) + I * (-T))) -
      (∫ x : ℝ in c..2, weightIntegrand t n ((x : ℂ) + I * T))) := by
  apply (eq_sub_iff_add_eq).mpr
  calc
    _ = rectangleBoundaryIntegralBetween (weightIntegrand t n) c 2 T := by
      unfold rectangleBoundaryIntegralBetween
      push_cast
      ring
    _ = _ := weight_rectangle_neg hn hc hT hTt

end P90

/- ## WeightTransition -/

open Complex Filter Real MeasureTheory Set Topology

namespace P90

/-- A residue computation followed by a norm estimate; all large analytic
expressions are kept outside this algebraic normalization lemma. -/
lemma normalized_weight_shift_norm (V M B U r : ℂ)
    (h : I * (V - M) = (2 * π * I) * r - (B - U)) :
    ‖((1 / (2 * π) : ℝ) : ℂ) * V - r‖ ≤ ‖M‖ + ‖B‖ + ‖U‖ := by
  have hv : V = M + (2 * π : ℂ) * r + I * (B - U) := by
    apply mul_left_cancel₀ I_ne_zero
    calc
      I * V = I * (V - M) + I * M := by ring
      _ = ((2 * π * I) * r - (B - U)) + I * M := by rw [h]
      _ = I * (M + (2 * π : ℂ) * r + I * (B - U)) := by
        rw [mul_add, mul_add, ← mul_assoc I I, I_mul_I]
        ring
  have hpi : 0 < 2 * π := 𝓑              
  have hcancel : ((1 / (2 * π) : ℝ) : ℂ) * (2 * π : ℂ) = 1 := by
    norm_cast
    exact one_div_mul_cancel hpi.ne'
  have he : ((1 / (2 * π) : ℝ) : ℂ) * V - r =
      ((1 / (2 * π) : ℝ) : ℂ) * (M + I * (B - U)) := by
    rw [hv, mul_add, mul_add, ← mul_assoc _ (2 * π : ℂ), hcancel, one_mul]
    ring
  have hscale : ‖((1 / (2 * π) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [𝓅                      (div_nonneg zero_le_one hpi.le)]
    apply (div_le_one hpi).mpr
    linarith only [𝔏             ]
  rw [he, norm_mul]
  calc
    _ ≤ 1 * ‖M + I * (B - U)‖ :=
      mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
    _ = ‖M + I * (B - U)‖ := one_mul _
    _ ≤ ‖M‖ + ‖I * (B - U)‖ := norm_add_le _ _
    _ = ‖M‖ + ‖B - U‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ ‖M‖ + (‖B‖ + ‖U‖) := add_le_add le_rfl (norm_sub_le B U)
    _ = _ := by ring

lemma truncated_weight_left_error_le {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) (hnq : (n : ℝ) ≤ t / (2 * π)) :
    ‖truncatedSmoothingWeight t n (t / 4) - 1‖ ≤
      (384 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (-(𝒞         t / 64)) +
      (48 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have ha : 0 < 𝒞         t / 64 := div_pos (𝓂.mpr             ht0) (by norm_num)
  have hT : 0 < t / 4 := div_pos ht0 (by norm_num)
  have hTt : t / 4 < t := by linarith only [ht0]
  let V : ℂ := ∫ y : ℝ in -(t / 4)..(t / 4), weightIntegrand t n ((2 : ℂ) + I * y)
  let M : ℂ := ∫ y : ℝ in -(t / 4)..(t / 4), weightIntegrand t n (((-(𝒞         t / 64) : ℝ) : ℂ) + I * y)
  let B : ℂ := ∫ x : ℝ in -(𝒞         t / 64)..2, weightIntegrand t n ((x : ℂ) + I * (-(t / 4) : ℝ))
  let U : ℂ := ∫ x : ℝ in -(𝒞         t / 64)..2, weightIntegrand t n ((x : ℂ) + I * (t / 4 : ℝ))
  have hs : I * (V - M) = (2 * π * I) * 1 - (B - U) := by
    simpa only [V, M, B, U, 𝓏                 , mul_one] using
      weight_vertical_shift_neg hn (neg_neg_of_pos ha) hT hTt
  have hm : ‖M‖ ≤ (384 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (-(𝒞         t / 64)) := by
    simpa only [M] using weight_central_vertical_integral_norm_le
      (le_trans (by norm_num : (25 : ℝ) ≤ 16384) ht) hn (show |-(𝒞         t / 64)| = 𝒞         t / 64 by rw [abs_neg, abs_of_pos ha])
  have hb : ‖B‖ ≤ (24 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-t) := by
    simpa only [B, 𝓏                 ] using weight_horizontal_integral_norm_le_left ht hn hnq
      (show |-(t / 4)| = t / 4 by rw [abs_neg, abs_of_pos hT])
  have hu : ‖U‖ ≤ (24 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-t) := by
    simpa only [U] using weight_horizontal_integral_norm_le_left ht hn hnq (abs_of_pos hT)
  have hsum := add_le_add (add_le_add hm hb) hu
  have hraw := normalized_weight_shift_norm V M B U 1 hs
  have hfinal := hraw.trans hsum
  change ‖((1 / (2 * π) : ℝ) : ℂ) * V - 1‖ ≤ _
  exact hfinal.trans_eq (by ring)

lemma truncated_weight_right_error_le {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) (hqn : t / (2 * π) ≤ (n : ℝ)) :
    ‖truncatedSmoothingWeight t n (t / 4)‖ ≤
      (384 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (𝒞         t / 64) +
      (48 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have ha : 0 < 𝒞         t / 64 := div_pos (𝓂.mpr             ht0) (by norm_num)
  have hT : 0 < t / 4 := div_pos ht0 (by norm_num)
  have hTt : t / 4 < t := by linarith only [ht0]
  let V : ℂ := ∫ y : ℝ in -(t / 4)..(t / 4), weightIntegrand t n ((2 : ℂ) + I * y)
  let M : ℂ := ∫ y : ℝ in -(t / 4)..(t / 4), weightIntegrand t n ((((𝒞         t / 64) : ℝ) : ℂ) + I * y)
  let B : ℂ := ∫ x : ℝ in (𝒞         t / 64)..2, weightIntegrand t n ((x : ℂ) + I * (-(t / 4) : ℝ))
  let U : ℂ := ∫ x : ℝ in (𝒞         t / 64)..2, weightIntegrand t n ((x : ℂ) + I * (t / 4 : ℝ))
  have hs : I * (V - M) = (2 * π * I) * 0 - (B - U) := by
    simpa only [V, M, B, U, 𝓏                 , mul_zero] using
      weight_vertical_shift_pos hn ha hT hTt
  have hm : ‖M‖ ≤ (384 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (𝒞         t / 64) := by
    simpa only [M] using weight_central_vertical_integral_norm_le
      (le_trans (by norm_num : (25 : ℝ) ≤ 16384) ht) hn (abs_of_pos ha)
  have hb : ‖B‖ ≤ (24 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-t) := by
    simpa only [B, 𝓏                 ] using weight_horizontal_integral_norm_le_right ht hn hqn
      (show |-(t / 4)| = t / 4 by rw [abs_neg, abs_of_pos hT])
  have hu : ‖U‖ ≤ (24 * 𝒜        2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * 𝒜        (-t) := by
    simpa only [U] using weight_horizontal_integral_norm_le_right ht hn hqn (abs_of_pos hT)
  have hsum := add_le_add (add_le_add hm hb) hu
  have hraw := normalized_weight_shift_norm V M B U 0 hs
  have hfinal := hraw.trans hsum
  simp only [sub_zero] at hfinal
  change ‖((1 / (2 * π) : ℝ) : ℂ) * V‖ ≤ _
  exact hfinal.trans_eq (by ring)

lemma shifted_power_left_eq {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (hxq : x ≤ q)
    (a : ℝ) : (q / x) ^ (-a) = 𝒜        (-a * |𝒢        (x / q)|) := by
  have hlog : 𝒢        (x / q) ≤ 0 :=
    𝔾               (div_nonneg hx.le hq.le) ((div_le_one hq).mpr hxq)
  have hratio : 𝒢        (q / x) = -𝒢        (x / q) := by
    rw [𝓇            hq.ne' hx.ne', 𝓇            hx.ne' hq.ne']
    ring
  rw [𝓷                    (div_pos hq hx), hratio, abs_of_nonpos hlog]
  congr 1
  ring

lemma shifted_power_right_eq {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (hqx : q ≤ x)
    (a : ℝ) : (q / x) ^ a = 𝒜        (-a * |𝒢        (x / q)|) := by
  have hlog : 0 ≤ 𝒢        (x / q) := 𝓠               ((one_le_div hq).mpr hqx)
  have hratio : 𝒢        (q / x) = -𝒢        (x / q) := by
    rw [𝓇            hq.ne' hx.ne', 𝓇            hx.ne' hq.ne']
    ring
  rw [𝓷                    (div_pos hq hx), hratio, abs_of_nonneg hlog]
  congr 1
  ring

lemma truncated_weight_transition_le {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) :
    ‖truncatedSmoothingWeight t n (t / 4) -
      (if (n : ℝ) ≤ t / (2 * π) then (1 : ℂ) else 0)‖ ≤
      (384 * 𝒜        2) * 𝒜       
        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * π)))| / 64) +
      (48 * 𝒜        2) * 𝒜        (-t) * ((t / (2 * π)) / (n : ℝ)) ^ 2 := by
  classical
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hq : 0 < t / (2 * π) := div_pos ht0 𝓑              
  have hn0 : 0 < (n : ℝ) := 𝓈.mpr            hn
  have he : -(𝒞         t / 64) * |𝒢        ((n : ℝ) / (t / (2 * π)))| =
      -𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * π)))| / 64 := by ring
  by_cases hnq : (n : ℝ) ≤ t / (2 * π)
  · rw [if_pos hnq]
    have h := truncated_weight_left_error_le ht hn hnq
    rw [shifted_power_left_eq hq hn0 hnq, he, 𝓧            ] at h
    exact h.trans_eq (by ring)
  · rw [if_neg hnq, sub_zero]
    have hqn : t / (2 * π) ≤ (n : ℝ) := (lt_of_not_ge hnq).le
    have h := truncated_weight_right_error_le ht hn hqn
    rw [shifted_power_right_eq hq hn0 hqn, he, 𝓧            ] at h
    exact h.trans_eq (by ring)

lemma weight_original_tail_to_ratio {t : ℝ} (ht : 16384 ≤ t) {n : ℕ} (hn : 0 < n) :
    ‖smoothingWeight t n - truncatedSmoothingWeight t n (t / 4)‖ ≤
      originalWeightTailConstant * 𝒜        (-t) * ((t / (2 * π)) / (n : ℝ)) ^ 2 := by
  have hn0 : 0 < (n : ℝ) := 𝓈.mpr            hn
  have hq : 1 ≤ t / (2 * π) := by
    apply (one_le_div 𝓑              ).mpr
    linarith only [𝓯              , ht]
  have hp : (n : ℝ) ^ (-(2 : ℝ)) ≤ ((t / (2 * π)) / (n : ℝ)) ^ 2 := by
    have hdiv : 1 / (n : ℝ) ≤ (t / (2 * π)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hq hn0.le
    have h := pow_le_pow_left₀ (div_nonneg zero_le_one hn0.le) hdiv 2
    simpa only [𝔗             hn0.le, 𝓧            , div_pow, one_pow, one_div, inv_pow] using h
  apply (smoothingWeight_sub_truncated_le (le_trans (by norm_num) ht) hn).trans
  exact mul_le_mul_of_nonneg_left hp
    (mul_nonneg originalWeightTailConstant_nonneg (𝒪            _).le)

noncomputable def weightTransitionConstant : ℝ :=
  originalWeightTailConstant + 384 * 𝒜        2 + 48 * 𝒜        2

lemma weightTransitionConstant_nonneg : 0 ≤ weightTransitionConstant := by
  exact add_nonneg (add_nonneg originalWeightTailConstant_nonneg
    (mul_nonneg (by norm_num) (𝒪            _).le))
      (mul_nonneg (by norm_num) (𝒪            _).le)

/-- The uniform transition estimate at the exact cutoff, with exponential tails. -/
lemma smoothingWeight_transition_le {t : ℝ} (ht : 16384 ≤ t) {n : ℕ} (hn : 0 < n) :
    ‖smoothingWeight t n - (if (n : ℝ) ≤ t / (2 * π) then (1 : ℂ) else 0)‖ ≤
      weightTransitionConstant * 𝒜       
        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * π)))| / 64) +
      weightTransitionConstant * 𝒜        (-t) * ((t / (2 * π)) / (n : ℝ)) ^ 2 := by
  classical
  let E := 𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * π)))| / 64)
  let B := 𝒜        (-t) * ((t / (2 * π)) / (n : ℝ)) ^ 2
  have hE : 0 ≤ E := (𝒪            _).le
  have hB : 0 ≤ B := mul_nonneg (𝒪            _).le (sq_nonneg _)
  have hC1 : 384 * 𝒜        2 ≤ weightTransitionConstant := by
    unfold weightTransitionConstant
    linarith only [originalWeightTailConstant_nonneg, 𝒪            2]
  have hC2 : originalWeightTailConstant + 48 * 𝒜        2 ≤ weightTransitionConstant := by
    unfold weightTransitionConstant
    linarith only [𝒪            2]
  calc
    _ = ‖(smoothingWeight t n - truncatedSmoothingWeight t n (t / 4)) +
        (truncatedSmoothingWeight t n (t / 4) -
          (if (n : ℝ) ≤ t / (2 * π) then (1 : ℂ) else 0))‖ := by congr 1; ring
    _ ≤ ‖smoothingWeight t n - truncatedSmoothingWeight t n (t / 4)‖ +
        ‖truncatedSmoothingWeight t n (t / 4) -
          (if (n : ℝ) ≤ t / (2 * π) then (1 : ℂ) else 0)‖ := norm_add_le _ _
    _ ≤ originalWeightTailConstant * B + ((384 * 𝒜        2) * E + (48 * 𝒜        2) * B) := by
      simpa only [E, B, mul_assoc] using
        add_le_add (weight_original_tail_to_ratio ht hn) (truncated_weight_transition_le ht hn)
    _ = (384 * 𝒜        2) * E + (originalWeightTailConstant + 48 * 𝒜        2) * B := by ring
    _ ≤ weightTransitionConstant * E + weightTransitionConstant * B :=
      add_le_add (mul_le_mul_of_nonneg_right hC1 hE) (mul_le_mul_of_nonneg_right hC2 hB)
    _ = _ := by dsimp only [E, B]; ring

end P90

/- ## DirichletBounds -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

noncomputable def coeffMass (N : ℕ) : ℝ :=
  ∑ n ∈ 𝒦            N, (divisorCoeff (n + 1) : ℝ)

lemma coeffMass_nonneg (N : ℕ) : 0 ≤ coeffMass N := by
  exact 𝖁                 fun n _ => 𝒬               _

lemma coeffMass_mono : Monotone coeffMass := by
  intro N M hNM
  apply 𝓍                                     (𝔬                 hNM)
  intro n hn hn'
  exact 𝒬               _

lemma norm_positive_nat_critical_power (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-critical t)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [𝓀                                hn]
  simp only [neg_re, critical_re]

lemma norm_positive_nat_critical_power_le_one (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-critical t)‖ ≤ 1 := by
  rw [norm_positive_nat_critical_power n hn t]
  apply 𝖘                                   
  · exact_mod_cast hn
  · norm_num

lemma norm_divisor_term_le (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-critical t)‖ ≤ (divisorCoeff n : ℝ) := by
  rw [norm_mul, 𝔜                   ]
  exact mul_le_of_le_one_right (𝒬               _)
    (norm_positive_nat_critical_power_le_one n hn t)

lemma norm_dirichletPoly_le (N : ℕ) (t : ℝ) :
    ‖dirichletPoly N t‖ ≤ coeffMass N := by
  unfold dirichletPoly coeffMass
  apply (norm_sum_le _ _).trans
  exact 𝒴                 fun n _ => norm_divisor_term_le (n + 1) (𝕍            n) t

lemma cutoff_mono : Monotone cutoff := by
  intro t u htu
  exact 𝕆              (div_le_div_of_nonneg_right htu (by positivity))

lemma norm_mainPoly_le_of_le {t T : ℝ} (ht : t ≤ T) :
    ‖mainPoly t‖ ≤ coeffMass (cutoff T) := by
  exact (norm_dirichletPoly_le _ _).trans (coeffMass_mono (cutoff_mono ht))

lemma error_norm_le (t : ℝ) :
    ‖error t‖ ≤ ‖riemannZeta (critical t) ^ 2‖ + 2 * ‖mainPoly t‖ := by
  calc
    ‖error t‖ ≤ ‖riemannZeta (critical t) ^ 2‖ +
        ‖mainPoly t + gammaRatio t ^ 2 * conj (mainPoly t)‖ := norm_sub_le _ _
    _ ≤ ‖riemannZeta (critical t) ^ 2‖ +
        (‖mainPoly t‖ + ‖gammaRatio t ^ 2 * conj (mainPoly t)‖) :=
      add_le_add le_rfl (norm_add_le _ _)
    _ = _ := by rw [norm_gammaRatio_pow_mul_conj]; ring

lemma error_bounded_on_compact (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ‖error t‖ ≤ B := by
  have hc : Continuous (fun t : ℝ => ‖riemannZeta (critical t) ^ 2‖) :=
    (continuous_zeta_critical_pow 2).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  refine ⟨max M 0 + 2 * coeffMass (cutoff T), ?_, ?_⟩
  · exact add_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) (coeffMass_nonneg _))
  · intro t ht
    have hz : ‖riemannZeta (critical t) ^ 2‖ ≤ max M 0 :=
      (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have hd := norm_mainPoly_le_of_le ht.2
    exact (error_norm_le t).trans (add_le_add hz (mul_le_mul_of_nonneg_left hd (by norm_num)))

lemma error_change_approximation (t : ℝ) (A : ℂ) :
    ‖error t‖ ≤
      ‖riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)‖ +
      2 * ‖A - mainPoly t‖ := by
  have heq : error t =
      (riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)) +
      ((A - mainPoly t) + gammaRatio t ^ 2 * conj (A - mainPoly t)) := by
    simp only [error, map_sub]
    ring
  rw [heq]
  calc
    _ ≤ ‖riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)‖ +
        ‖(A - mainPoly t) + gammaRatio t ^ 2 * conj (A - mainPoly t)‖ :=
      norm_add_le _ _
    _ ≤ ‖riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)‖ +
        (‖A - mainPoly t‖ + ‖gammaRatio t ^ 2 * conj (A - mainPoly t)‖) :=
      add_le_add le_rfl (norm_add_le _ _)
    _ = _ := by rw [norm_gammaRatio_pow_mul_conj]; ring

lemma error_change_approximation_bound (t : ℝ) (A : ℂ) (U V : ℝ)
    (hU : ‖riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)‖ ≤ U)
    (hV : ‖A - mainPoly t‖ ≤ V) : ‖error t‖ ≤ U + 2 * V := by
  exact (error_change_approximation t A).trans
    (add_le_add hU (mul_le_mul_of_nonneg_left hV (by norm_num)))

end P90

/- ## Globalization -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

def GlobalBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖error t‖ ≤ C * 𝒢        (max 3 t)

lemma log_three_pos : 0 < 𝒢        (3 : ℝ) := 𝔀            (by norm_num)

lemma log_max_three_ge (t : ℝ) : 𝒢        (3 : ℝ) ≤ 𝒢        (max 3 t) :=
  𝓢               (by norm_num) (le_max_left _ _)

lemma globalBound_of_eventually_bound
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ‖error t‖ ≤ C * 𝒢        t) :
    GlobalBound := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  obtain ⟨B, hB, hb⟩ := error_bounded_on_compact (max 3 T)
  let C' := max C (B / 𝒢        3)
  have hC' : 0 ≤ C' := hC.trans (le_max_left _ _)
  have hCsmall : B ≤ C' * 𝒢        3 := by
    exact (div_le_iff₀ log_three_pos).mp (le_max_right _ _)
  refine ⟨C', hC', ?_⟩
  intro t ht
  by_cases hlarge : max 3 T ≤ t
  · have hTt : T ≤ t := (le_max_right _ _).trans hlarge
    have h3t : 3 ≤ t := (le_max_left _ _).trans hlarge
    have hlog : 0 ≤ 𝒢        t :=
      (𝔀            (lt_of_lt_of_le (by norm_num) h3t)).le
    rw [max_eq_right h3t]
    exact (hT t hTt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
  · have hsmall : t ∈ Set.Icc 0 (max 3 T) := ⟨ht, (not_le.mp hlarge).le⟩
    exact (hb t hsmall).trans (hCsmall.trans
      (mul_le_mul_of_nonneg_left (log_max_three_ge t) hC'))

lemma globalBound_of_isBigO (h : error =O[atTop] (fun t : ℝ => 𝒢        t)) :
    GlobalBound := by
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp h
  apply globalBound_of_eventually_bound
  refine ⟨C, hC.le, ?_⟩
  filter_upwards [h, eventually_ge_atTop (3 : ℝ)] with t ht h3
  have hlog : 0 ≤ 𝒢        t :=
    (𝔀            (lt_of_lt_of_le (by norm_num) h3)).le
  simpa only [𝓪               , abs_of_nonneg hlog] using ht

lemma isBigO_error_of_approximation (A : ℝ → ℂ)
    (hfunctional :
      (fun t => riemannZeta (critical t) ^ 2 -
        (A t + gammaRatio t ^ 2 * conj (A t))) =O[atTop] (fun t : ℝ => 𝒢        t))
    (hcutoff : (fun t => A t - mainPoly t) =O[atTop] (fun t : ℝ => 𝒢        t)) :
    error =O[atTop] (fun t : ℝ => 𝒢        t) := by
  obtain ⟨C, hC⟩ := hfunctional.bound
  obtain ⟨D, hD⟩ := hcutoff.bound
  apply IsBigO.of_bound (C + 2 * D)
  filter_upwards [hC, hD] with t htC htD
  calc
    ‖error t‖ ≤ C * ‖𝒢        t‖ + 2 * (D * ‖𝒢        t‖) :=
      error_change_approximation_bound t (A t) _ _ htC htD
    _ = (C + 2 * D) * ‖𝒢        t‖ := by ring

lemma globalBound_of_approximation (A : ℝ → ℂ)
    (hfunctional :
      (fun t => riemannZeta (critical t) ^ 2 -
        (A t + gammaRatio t ^ 2 * conj (A t))) =O[atTop] (fun t : ℝ => 𝒢        t))
    (hcutoff : (fun t => A t - mainPoly t) =O[atTop] (fun t : ℝ => 𝒢        t)) :
    GlobalBound :=
  globalBound_of_isBigO (isBigO_error_of_approximation A hfunctional hcutoff)

end P90

/- ## SharpCutoffReduction -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

lemma globalBound_of_smoothed_cutoff
    (hcutoff : (fun t : ℝ => verticalIntegral t 2 - mainPoly t) =O[atTop]
      (fun t : ℝ => 𝒢        t)) :
    GlobalBound := by
  apply globalBound_of_approximation (fun t => verticalIntegral t 2) _ hcutoff
  apply IsBigO.of_bound 0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [mellin_smoothed_exact_at_two ht, sub_self, norm_zero, zero_mul]

end P90

/- ## WeightErrorSummation -/

open Complex Filter Real Asymptotics Topology

namespace P90

lemma weightError_mem_cutoff (t : ℝ) (n : ℕ) :
    n ∈ 𝒦            (cutoff t) ↔ ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) := by
  rw [𝖉               , Nat.lt_iff_add_one_le]
  exact Nat.le_floor_iff' (Nat.add_one_ne_zero n)

/-- The finite target polynomial is the full series with an exact sharp cutoff. -/
lemma weightError_hasSum_sharpCutoff (t : ℝ) :
    HasSum (fun n : ℕ => (divisorCoeff (n + 1) : ℂ) *
      ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        (if ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0))
      (mainPoly t) := by
  classical
  have hzero : ∀ n ∉ 𝒦            (cutoff t),
      (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        (if ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0) = 0 := by
    intro n hn
    have hnot : ¬ ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) :=
      mt (weightError_mem_cutoff t n).mpr hn
    rw [if_neg hnot, mul_zero]
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hzero
  have hsum : (∑ n ∈ 𝒦            (cutoff t), (divisorCoeff (n + 1) : ℂ) *
      ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        (if ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0)) =
      mainPoly t := by
    unfold mainPoly dirichletPoly
    apply 𝓨                rfl
    intro n hn
    rw [if_pos ((weightError_mem_cutoff t n).mp hn), mul_one]
  exact hsum ▸ h

lemma weightError_norm_coefficient (t : ℝ) (n : ℕ) :
    ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-critical t)‖ =
      (n.divisors.card : ℝ) / 𝒞         n := by
  rw [norm_divisor_series_term, critical_re, 𝔗             (𝒬               n),
    ← 𝖓                , divisorCoeff, div_eq_mul_inv]

lemma weightError_hasSum_difference {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (divisorCoeff (n + 1) : ℂ) *
      ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        (smoothingWeight t (n + 1) -
          (if ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0)))
      (verticalIntegral t 2 - mainPoly t) := by
  simpa only [Pi.sub_apply, mul_sub] using
    (hasSum_smoothing_weights ht).sub (weightError_hasSum_sharpCutoff t)

lemma weightError_tsum_succ_le {f : ℕ → ℝ} (hf : Summable f) (hzero : 0 ≤ f 0) :
    (∑' n : ℕ, f (n + 1)) ≤ ∑' n : ℕ, f n := by
  rw [hf.tsum_eq_zero_add]
  exact le_add_of_nonneg_left hzero

/-- A pointwise weight transition bound turns into a summable coefficient bound. -/
lemma weightError_term_le {t C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hw : ‖smoothingWeight t n -
        (if (n : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0)‖ ≤
      C * 𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64) +
        C * 𝒜        (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) :
    ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-critical t) *
      (smoothingWeight t n -
        (if (n : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0))‖ ≤
      C * ((n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) +
      (2 * C * ((t / (2 * Real.pi)) ^ 2 * 𝒜        (-t))) * (1 / (n : ℝ) ^ 2) := by
  rw [norm_mul, weightError_norm_coefficient]
  have ha : 0 ≤ (n.divisors.card : ℝ) / 𝒞         n :=
    div_nonneg (𝒬               _) (𝓛                _)
  have htail0 : 0 ≤ C * 𝒜        (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2 :=
    mul_nonneg (mul_nonneg hC (𝓁               _)) (sq_nonneg _)
  have htail := mul_le_mul_of_nonneg_right (card_divisors_div_sqrt_le_two n) htail0
  have heq : 2 * (C * 𝒜        (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) =
      (2 * C * ((t / (2 * Real.pi)) ^ 2 * 𝒜        (-t))) * (1 / (n : ℝ) ^ 2) := by
    rw [div_pow, div_eq_mul_inv, one_div]
    ring
  calc
    _ ≤ ((n.divisors.card : ℝ) / 𝒞         n) *
        (C * 𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64) +
          C * 𝒜        (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hw ha
    _ = C * ((n.divisors.card : ℝ) / 𝒞         n *
        𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) +
        ((n.divisors.card : ℝ) / 𝒞         n) *
          (C * 𝒜        (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) := by ring
    _ ≤ _ := add_le_add le_rfl (htail.trans_eq heq)

lemma weightError_tail_factor_eventually_le_one :
    ∀ᶠ t : ℝ in atTop, (t / (2 * Real.pi)) ^ 2 * 𝒜        (-t) ≤ 1 := by
  have hlim : Tendsto (fun t : ℝ => t ^ 2 * 𝒜        (-t)) atTop (𝓝 0) := by
    simpa only [𝓧            , neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 (by norm_num)
  have hbound := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hbound] with t ht hle
  have hden : 1 ≤ 2 * Real.pi := by linarith only [𝔏             ]
  have hq0 : 0 ≤ t / (2 * Real.pi) := div_nonneg ht 𝓑.le              
  have hqt : t / (2 * Real.pi) ≤ t := div_le_self ht hden
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hqt 2)
    (𝓁               _)).trans hle.le

/-- The analytic transition estimate is the last input needed by the reduction.
All divisor summation, sharp-cutoff indexing, and logarithmic error bookkeeping
are discharged here. -/
lemma globalBound_of_weight_transition
    (htransition : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, 0 < n →
      ‖smoothingWeight t n -
        (if (n : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0)‖ ≤
      C * 𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64) +
        C * 𝒜        (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) :
    GlobalBound := by
  apply globalBound_of_smoothed_cutoff
  obtain ⟨C, hC, htransition⟩ := htransition
  obtain ⟨A, hA, harithmetic⟩ := tsum_divisor_log_weight_critical_cutoff_le
  let D : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  have hinv : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    𝔍.mpr                             (by decide)
  have hD : 0 ≤ D := tsum_nonneg (fun n => div_nonneg zero_le_one (sq_nonneg _))
  apply Asymptotics.IsBigO.of_bound (2 * C * A + 2 * C * D)
  filter_upwards [htransition, harithmetic, weightError_tail_factor_eventually_le_one,
    eventually_ge_atTop (𝒜        1)] with t hweight hsum htail ht
  have htpos : 0 < t := lt_of_lt_of_le (𝒪            1) ht
  have hlog : 1 ≤ 𝒢        t := (𝖛                      htpos).mpr ht
  have hlog0 : 0 ≤ 𝒢        t := le_trans zero_le_one hlog
  let w : ℕ → ℝ := fun n => (n.divisors.card : ℝ) / 𝒞         n *
    𝒜        (-𝒞         t * |𝒢        ((n : ℝ) / (t / (2 * Real.pi)))| / 64)
  let K : ℝ := 2 * C * ((t / (2 * Real.pi)) ^ 2 * 𝒜        (-t))
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg (sq_nonneg _) (𝓁               _))
  have hK : K ≤ 2 * C := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left htail (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
  have hw : Summable w := hsum.1
  have hws : Summable (fun n : ℕ => w (n + 1)) :=
    hw.comp_injective (fun a b h => 𝓸                    h)
  have his : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    hinv.comp_injective (fun a b h => 𝓸                    h)
  have hmajor : Summable (fun n : ℕ => C * w (n + 1) + K * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (hws.mul_left C).add (his.mul_left K)
  have hnorm : ‖verticalIntegral t 2 - mainPoly t‖ ≤
      ∑' n : ℕ, (C * w (n + 1) + K * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    apply (weightError_hasSum_difference htpos).norm_le_of_bounded hmajor.hasSum
    intro n
    exact weightError_term_le hC (n + 1) (hweight (n + 1) (𝕍            n))
  have hwtotal : (∑' n : ℕ, w (n + 1)) ≤ A * (1 + 𝒢        t) := by
    apply (weightError_tsum_succ_le hw ?_).trans hsum.2
    exact mul_nonneg (div_nonneg (𝒬               _) (𝓛                _)) (𝓁               _)
  have hitotal : (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ D := by
    exact weightError_tsum_succ_le hinv (by norm_num)
  have htotal : (∑' n : ℕ, (C * w (n + 1) + K * (1 / ((n + 1 : ℕ) : ℝ) ^ 2))) ≤
      C * (A * (1 + 𝒢        t)) + 2 * C * D := by
    rw [Summable.tsum_add (hws.mul_left C) (his.mul_left K), tsum_mul_left, tsum_mul_left]
    apply add_le_add (mul_le_mul_of_nonneg_left hwtotal hC)
    exact (mul_le_mul_of_nonneg_left hitotal hK0).trans
      (mul_le_mul_of_nonneg_right hK hD)
  rw [𝓪               , abs_of_nonneg hlog0]
  apply hnorm.trans (htotal.trans ?_)
  have hmain : C * (A * (1 + 𝒢        t)) ≤ 2 * C * A * 𝒢        t := by
    have hlog2 : 1 + 𝒢        t ≤ 2 * 𝒢        t := by linarith only [hlog]
    have hm := mul_le_mul_of_nonneg_left hlog2 (mul_nonneg hC hA)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
  have hrem : 2 * C * D ≤ 2 * C * D * 𝒢        t :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hC) hD) hlog
  calc
    _ ≤ 2 * C * A * 𝒢        t + 2 * C * D * 𝒢        t := add_le_add hmain hrem
    _ = _ := by ring

end P90

/- ## ReductionBridge -/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

lemma reduction_H1_iff_globalBound :
    OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1.H1 ↔ GlobalBound := Iff.rfl

end P90

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1.H1 := by
  apply P90.reduction_H1_iff_globalBound.mpr
  apply P90.globalBound_of_weight_transition
  refine ⟨P90.weightTransitionConstant, P90.weightTransitionConstant_nonneg, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (16384 : ℝ)] with t ht
  exact fun n hn => P90.smoothingWeight_transition_le ht hn
