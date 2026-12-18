import OMAStatements.S_mo_495403
import Mathlib
open ArithmeticFunction renaming sigma → 𝓰,sigma_eq_sum_div → 𝔬
open Complex renaming exp_add → 𝒩,exp → 𝒲,differentiableOn_tsum_of_summable_norm → 𝒴,ofReal_re → 𝒾,norm_exp → 𝓁,norm_real → 𝓃,mul_re → 𝓅,ofReal_im → 𝓉,re_ofReal_mul → 𝓏,exp_nat_mul → 𝓗,ofReal_pow → 𝓛,mul_im → 𝓬,hasSum_deriv_of_summable_norm → 𝓭,ofReal_tsum → 𝓮,exp_int_mul_two_pi_mul_I → 𝓵,ext → 𝓷,re → 𝓻,im → 𝓼,conj_I → 𝓾,exp_two_pi_mul_I → 𝔂,I_re → 𝔃,I_im → 𝔄,sin_pi_div_two → 𝔇,cos_pi_div_two → 𝔈,continuous_re → 𝔉,continuous_im → 𝔊,exp_pi_mul_I → 𝔍,exp_int_mul → 𝔐,conj_ofReal → 𝔑,ofReal_exp → 𝔒,exp_mul_I → 𝔗,conj_tsum → 𝔘,exp_conj → 𝔡,conj_im → 𝔥,neg_im → 𝔩,add_im → 𝔪,reCLM → 𝔫,sub_re → 𝕖,one_re → 𝕗,ofReal_mul → 𝕘,ofReal_cpow → 𝕙,ofRealCLM → 𝕚,norm_natCast → 𝕛,normSq_pos → 𝕝,mul_I_im → 𝕞,inv_im → 𝕟,im_ofReal_mul → 𝕠,hasSum_re → 𝕡,exp_zero → 𝕢,cpow_add → 𝕣,add_re → 𝕤,I_sq → 𝕥,I_mul_re → 𝕦
open ENNReal renaming ofReal_lt_one → 𝓎,ofReal_lt_ofReal_iff → 𝓹,ofReal → 𝓽,toReal_pos → 𝕒,toReal_lt_toReal → 𝕓,ofReal_toReal → 𝕔,ofReal_ne_top → 𝕕
open Filter renaming eventually_ge_atTop → 𝒿,tendsto_comap → 𝕳,eventually_gt_atTop → 𝕴,eventually_comap → 𝕵,eventually_atTop → 𝕶
open Filter.Eventually renaming of_forall → 𝒸
open Filter.EventuallyEq renaming deriv_eq → 𝓧
open Filter.Tendsto renaming const_mul_atTop_of_neg → 𝒳,const_mul_atTop → 𝔶,atTop_mul_const → 𝔷
open Finset renaming mem_range → 𝓓,range → 𝓙,sum_eq_zero → 𝓜,Icc → 𝔔,sum_nonneg → 𝔜,sum_le_sum → 𝔞,prod_const → 𝔟,sum_range_one → 𝕩,sum_pair → 𝕪,sum_mul → 𝕫,sum_congr → 𝕬,sum_Icc_succ_top → 𝕭,single_le_sum → 𝕮,prod_range_succ → 𝕯,prod_nonneg → 𝕰,mem_Icc → 𝕱,abs_prod → 𝕲
open Function renaming comp_def → 𝒦
open Int renaming not_even_iff_odd → 𝔛,even_or_odd → 𝔲
open MeasureTheory renaming integral_image_eq_integral_abs_deriv_smul → 𝒢,setIntegral_congr_fun → 𝒥,integral_const_mul → 𝒰,Integrable → 𝒽,IntegrableOn → 𝓂,integral_tsum_of_summable_integral_norm → 𝓐,integral_Ioi_of_hasDerivAt_of_tendsto' → 𝓑,setIntegral_mono_on → 𝓩,volume → 𝓿,tendsto_integral_filter_of_dominated_convergence → 𝔹,setIntegral_univ → 𝔾,setIntegral_union → 𝕀,setIntegral_nonneg → 𝕁,setIntegral_const → 𝕂,integral_mono → 𝕃,integral_add_compl → 𝕄,integral_Ioc_eq_integral_Ioo → 𝕆,integral_Iic_eq_integral_Iio → 𝕊,integrableOn_const → 𝕌
open MeasureTheory.Measure renaming integral_comp_mul_left → 𝓒
open Nat renaming cast_nonneg → 𝒬,cast_zero → 𝒶,cast_one → 𝓀,succ_pos → 𝓠,cast_add → 𝓪,add_sub_cancel → 𝓶,pos_of_mem_divisors → 𝔏,cast_ofNat → 𝔵
open Polynomial renaming smeval_sub → 𝕍,smeval_natCast → 𝕎,smeval_mul → 𝕏,smeval_X → 𝕐
open Real renaming sqrt → 𝒜,norm_eq_abs → 𝒞,sq_sqrt → 𝒪,sin → 𝒯,sqrt_pos → 𝒱,cos → 𝒵,tendsto_exp_atBot → 𝒷,sqrt_sq → 𝒹,exp_lt_one_iff → 𝒻,rpow_pos_of_pos → 𝓆,exp_pos → 𝓇,cos_pos_of_mem_Ioo → 𝓊,sqrt_le_sqrt → 𝓋,sqrt_eq_rpow → 𝓌,sin_sq_add_cos_sq → 𝓍,tan → 𝓔,pi_pos → 𝓖,continuous_sin → 𝓚,tan_eq_sin_div_cos → 𝓣,dist_eq → 𝓨,tan_pos_of_pos_of_lt_pi_div_two → 𝓱,sqrt_mul → 𝓲,rpow_one → 𝓳,rpow_neg → 𝓴,rpow_le_rpow_of_exponent_le → 𝓸,exp_le_exp → 𝔁,arctan_lt_pi_div_two → 𝔅,exp → 𝔓,continuous_sqrt → 𝔖,sqrt_sq_eq_abs → 𝔙,hasDerivAt_tan → 𝔚,sqrt_mul_self → 𝔢,sin_sq_le_one → 𝔣,cos_sq_le_one → 𝔤,sqrt_lt_sqrt → 𝔧,rpow_natCast → 𝔨,tan_arctan → 𝔭,arctan_pos → 𝔮,sqrt_zero → 𝔰,injOn_tan → 𝔱,sqrt_one → 𝔳,rpow_add → 𝔴,arctan → 𝔸,volume_Ioc → 𝕷,sqrt_inv → 𝕸,sqrt_div → 𝕹,sin_pi_sub → 𝕺,sin_pi_div_two_sub → 𝕻,rpow_mul → 𝕼,one_add_rpow_hasFPowerSeriesOnBall_zero → 𝕽,mul_rpow → 𝕾,hasDerivAt_rpow_const → 𝕿,exp_nat_mul → 𝖀,exp_add → 𝖁,div_rpow → 𝖂,cos_pi_div_two_sub → 𝖃
open Ring renaming descPochhammer_eq_factorial_smul_choose → 𝓥,choose → 𝓯
open Set renaming mem_image → 𝓈,mem_Ioi → 𝓘,Ioo_subset_Icc_self → 𝓦,InjOn → 𝓺,mem_Ioo → 𝔀,Ioc_subset_Ioi_self → 𝔎,Ioi_subset_Ioi → 𝔦


/-!
# Sun's harmonic companion and Ramanujan's series at level 15

## The singular value and unweighted sum

On the vertical line p = 1/4 + iy use the elliptic parameter X, its square
root U, S = √(1 − X) and A = Σ Cₖ Xᵏ. Theta duplication gives
E₄(p) = (1 − 34 X + 30 i U S) A². At y = √15/4 the point p lies on
the unit circle. Use inversion and conjugation to conclude that p²E₄(p)
is real and Im(p³ dE₄/dy) = −2 Re(p² E₄(p)). These two equations
determine X = (47 − 21√5)/128 and the weighted sum respectively.
This bypasses the computation of Weber class invariants.

## The harmonic terms

The harmonic increments turn the hypergeometric equation for the ordinary
series A into an inhomogeneous equation for the weighted series H.
With θ = X d/dX, L = θ³ − X (θ + 1/2)³, we get
L H = (1−34X)θA − 17 X A. We integrate it using a symmetric bilinear
expression whose θ derivative is A L H + H L A. Consequently the second
derivative of H/A along the vertical line equals
8π² ((1−34X) A² − 1). The real part of the weight-four Eisenstein series
gives the same derivative on the Fourier side. Both functions vanish at
the cusp, so the possible affine difference vanishes.

## Putting the two calculations together

The factor 1/(2k+1) is handled by an integral in U. Combining it with
the differentiated harmonic identity reduces the desired sum to a period
of the Fourier primitive F at p. The modular inversion polynomial fixes
this period. The last part follows @UlteriorAI's reduction mo-495403.R1,
which is incorporated below, including its proof of the inversion formula.
Its cusp estimate is also adapted for the first derivative.

## Sources and acknowledgements

The theta identities, Clausen expansion and elliptic change of variable
adapt the merged proof of mo-495403.R1.H3, blob
f5b7f3a5521af8998b622c143237db8beaac3903 in lefttosolve2/open-math-agents.
We extract both parts of the duplication formula. The lemmas weight_four_S
and deriv_neg_conj come from @UlteriorAI's reduction mo-495403.R1.
Both sources are used under Apache-2.0.
-/

namespace SunCompanion

/-! ### Fourier primitives, period calculation and assembly from the three identities -/

open Complex Real Filter
open scoped Topology ComplexConjugate

/-- The level 15 singular value and Ramanujan's unweighted series
(1914, §13, equation (30)). The variable is one quarter
of the imaginary part of the argument of the modular lambda function. -/
private def H1 : Prop :=
  let X := fun y : ℝ =>
    let τ : ℂ := 4 * y * I
    let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
    4 * b * (1 - b)
  let C := fun k : ℕ => ((2*k).choose k : ℝ) ^ 3 / 64 ^ k
  let v := 𝒜         15 / 4
  let a := 6 * (7 * 𝒜         5 + 5)
  let b := 5 * 𝒜         5 - 1
  X v = (8 / (12 + 4 * 𝒜         5) ^ 2) ^ 2 ∧
    HasSum (fun k : ℕ => (a * k + b) * (C k * X v ^ k)) (32 / π)

/-- The harmonic generating function on the imaginary axis. This is the
linear combination of Sun and Zhou (2.30) and (2.31) obtained by separating
the even and odd indices twice in their Lambert series. -/
private def H2 : Prop :=
  let h := fun n : ℕ => ∑ j ∈ 𝔔          1 n, 1 / (j : ℝ)^2
  let C := fun k : ℕ => ((2*k).choose k : ℝ) ^ 3 / 64 ^ k
  let F := fun z : ℂ => ∑' n : ℕ, ((∑ d ∈ n.divisors, 1 / (d : ℝ)^3 : ℝ) : ℂ) *
    𝒲           (2 * π * I * z) ^ n
  ∀ y : ℝ, 1/4 < y →
    let τ : ℂ := 4 * y * I
    let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
    let X := 4 * b * (1 - b)
    (∑' k : ℕ, (C k * (35 * h k - 136 * h (2*k))) * X ^ k) =
      (∑' k : ℕ, C k * X ^ k) * (240 / π) * (deriv F (1/4 + y * I)).im

/-- The derivative of the elliptic parameter and the imaginary part of the
weight-four Eisenstein series on the line of real part 1/4. These theta
identities follow from Clausen's square formula and Jacobi duplication. -/
private def H3 : Prop :=
  let X := fun y : ℝ =>
    let τ : ℂ := 4 * y * I
    let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
    4 * b * (1 - b)
  let U := fun y => 𝒜         (X y)
  let C := fun k : ℕ => ((2*k).choose k : ℝ) ^ 3 / 64 ^ k
  (∀ (y : ℝ) (hy : 1/4 < y),
    let p : UpperHalfPlane := ⟨1/4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
    let A := ∑' k : ℕ, C k * X y ^ k
    let s := 𝒜         (1 - X y)
    0 < X y ∧ X y < 1 ∧ HasDerivAt X (-(4 * π * s * A * X y)) y ∧
      (ModularForm.E₄ p).im = 30 * U y * s * A ^ 2) ∧
    Tendsto U atTop (𝓝 0)

section

private lemma divisor_bound (n : ℕ) :
    |∑ d ∈ n.divisors, 1 / (d : ℝ) ^ 3| ≤ (n : ℝ) := by
  rw [abs_of_nonneg (𝔜                 fun d _ => by positivity)]
  calc
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      apply 𝔞                
      intro d hd
      have h : (1 : ℝ) ≤ d := by
        exact_mod_cast 𝔏                       hd
      exact div_le_self (by norm_num) (one_le_pow₀ h)
    _ ≤ (n : ℝ) := by simpa using (show (n.divisors.card : ℝ) ≤ n by exact_mod_cast n.card_divisors_le_self)

private lemma fourier_regular (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ n)
    (F : ℂ → ℂ) (hF : ∀ z, F z = ∑' n : ℕ, (b n : ℂ) * (𝒲           (2 * π * I * z)) ^ n) :
    DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧ ∀ z, F (-conj z) = conj (F z) := by
  constructor
  · intro z hz
    let U := {w : ℂ | z.im / 2 < w.im}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_im
    have hzU : z ∈ U := by change z.im / 2 < z.im; change 0 < z.im at hz; linarith
    let r : ℝ := 𝔓        (-π * z.im)
    have hr : ‖r‖ < 1 := by
      rw [𝒞               , abs_of_pos (𝓇            _), 𝒻                  ]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr 𝓖          ) hz
    have hs : Summable fun n : ℕ => (n : ℝ) * r ^ n := by
      simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
    have ha : ∀ n w, w ∈ U → ‖(b n : ℂ) * (𝒲           (2 * π * I * w)) ^ n‖ ≤
        (n : ℝ) * r ^ n := by
      intro n w hw
      rw [norm_mul, norm_pow, 𝓃                , 𝒞               , 𝓁               ]
      apply mul_le_mul (hb _) _ (by positivity) (by positivity)
      apply pow_le_pow_left₀ (𝓇            _).le
      apply 𝔁.mpr              
      change z.im / 2 < w.im at hw
      simp [mul_re, mul_im]
      nlinarith [mul_pos 𝓖           (sub_pos.mpr hw)]
    have hreg := 𝒴                                              hs
      (F := fun n w => (b n : ℂ) * (𝒲           (2 * π * I * w)) ^ n)
      (fun n => by fun_prop) hU ha
    rw [show F = _ from funext hF]
    exact (hreg.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  · intro z
    rw [hF, hF, 𝔘                ]
    apply tsum_congr
    intro n
    simp only [map_mul, map_pow, 𝔑                  , ← 𝔡               , 𝓾             ,
      map_ofNat, mul_neg, neg_mul]

/-- A twice differentiated Fourier series still has zero constant at the
cusp. This also follows by differentiating its power series in the nome. -/
private lemma fourier_cusp (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ (n : ℝ))
    (F : ℂ → ℂ) (hF : ∀ z, F z = ∑' n : ℕ, (b n : ℂ) * 𝒲           (2 * π * I * z) ^ n) :
    Tendsto (fun y : ℝ => (deriv (deriv F) (1 / 4 + y * I)).im) atTop (𝓝 0) := by
  let a : ℂ := 2 * π * I
  let q := fun z : ℂ => 𝒲           (a * z)
  let p := fun y : ℝ => (1/4 : ℂ) + y * I
  let g := fun z : ℂ => ∑' n : ℕ, (b n : ℂ) * z ^ n
  let V := {z : ℂ | ‖z‖ < 1/2}
  have hV : IsOpen V := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : ℂ) ∈ V := by norm_num [V]
  have hm : Summable fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2 : ℝ)) (by norm_num)
  have hg : DifferentiableOn ℂ g V := by
    apply 𝒴                                              hm (fun n => by fun_prop) hV
    intro n z hz
    simp only [norm_mul, 𝓃                , 𝒞               , norm_pow]
    exact mul_le_mul (hb n) (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (by positivity) (by positivity)
  have hg' := hg.deriv hV
  have hg'' := hg'.deriv hV
  have hq (z : ℂ) : HasDerivAt q (q z * a) z := by
    simpa [q] using! ((hasDerivAt_id z).const_mul a).cexp
  have h₁ (z : ℂ) (hz : q z ∈ V) : deriv F z = deriv g (q z) * (q z * a) := by
    rw [show F = g ∘ q from funext hF]
    exact ((hg.differentiableAt (hV.mem_nhds hz)).hasDerivAt.comp z (hq z)).deriv
  have h₂ (z : ℂ) (hz : q z ∈ V) : deriv (deriv F) z =
      deriv (deriv g) (q z) * (q z * a) * (q z * a) + deriv g (q z) * (q z * a * a) := by
    have he : deriv F =ᶠ[𝓝 z] (fun t => deriv g (q t) * (q t * a)) :=
      (show ∀ᶠ t in 𝓝 z, q t ∈ V from (hq z).continuousAt (hV.mem_nhds hz)).mono fun t ht => h₁ t ht
    rw [he.deriv_eq]
    exact ((((hg'.differentiableAt (hV.mem_nhds hz)).hasDerivAt.comp z (hq z)).mul
      ((hq z).mul_const a)).deriv)
  have ht : Tendsto (fun y : ℝ => q (p y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht' : Tendsto (fun y : ℝ => -(2 * π) * y) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by linarith [𝓖          ])).mpr tendsto_id
    have he (y : ℝ) : ‖q (p y)‖ = 𝔓        (-(2 * π) * y) := by
      simp [q, p, a, 𝓁               , mul_re, mul_im]
    simp_rw [he]
    exact 𝒷.comp                      ht'
  have h₁t := (hg'.differentiableAt (hV.mem_nhds h0)).continuousAt.tendsto.comp ht
  have h₂t := (hg''.differentiableAt (hV.mem_nhds h0)).continuousAt.tendsto.comp ht
  have hqa := ht.mul_const a
  have htotal := (((h₂t.mul hqa).mul hqa).add (h₁t.mul (hqa.mul_const a)))
  have hlim : Tendsto (fun y : ℝ => deriv (deriv F) (p y)) atTop (𝓝 0) := by
    apply (show Tendsto (fun y : ℝ =>
        deriv (deriv g) (q (p y)) * (q (p y) * a) * (q (p y) * a) +
        deriv g (q (p y)) * (q (p y) * a * a)) atTop (𝓝 0) by
      simpa [𝒦                ] using htotal).congr'
    exact (show ∀ᶠ y : ℝ in atTop, q (p y) ∈ V from ht (hV.mem_nhds h0)).mono fun t ht' => (h₂ (p t) ht').symm
  simpa [p, 𝒦                ] using (𝔊.tendsto                     0).comp hlim

/-- Differentiate a Fourier series with polynomially bounded coefficients
inside the upper half-plane. -/
private lemma fourier_moment (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ (n : ℝ)) (j : ℕ)
    (z : ℂ) (hz : 0 < z.im) :
    let a : ℂ := 2 * π * I
    let M := fun (j : ℕ) (z : ℂ) => ∑' n : ℕ, (b n : ℂ) * (n : ℂ)^j * 𝒲           (a*z)^n
    HasDerivAt (M j) (a * M (j+1) z) z := by
  let a : ℂ := 2 * π * I
  let g := fun (n : ℕ) (w : ℂ) => (b n : ℂ) * (n : ℂ)^j * 𝒲           (a*w)^n
  let r : ℝ := 𝔓        (-π * z.im)
  let U := {w : ℂ | z.im/2 < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hzU : z ∈ U := by change z.im/2 < z.im; linarith
  have hr : ‖r‖ < 1 := by
    rw [𝒞               , abs_of_pos (𝓇            _), 𝒻                  ]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr 𝓖          ) hz
  have hm := summable_pow_mul_geometric_of_norm_lt_one (j+1) hr
  have hg (n : ℕ) : DifferentiableOn ℂ (g n) U := by dsimp [g]; fun_prop
  have hbnd (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖g n w‖ ≤ (n : ℝ)^(j+1) * r^n := by
    simp only [g, norm_mul, norm_pow, 𝓃                , 𝕛                   , 𝒞               ]
    rw [pow_succ']
    apply mul_le_mul (mul_le_mul_of_nonneg_right (hb n) (by positivity)) _ (by positivity) (by positivity)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [𝓁               ]
    apply 𝔁.mpr              
    change z.im/2 < w.im at hw
    simp [a, mul_re, mul_im]
    nlinarith [mul_pos 𝓖           (sub_pos.mpr hw)]
  have hd := (𝒴                                              hm hg hU hbnd).differentiableAt
    (hU.mem_nhds hzU)
  have hs := 𝓭                                     hm hg hU hbnd hzU
  have term (n : ℕ) : deriv (g n) z =
      a * ((b n : ℂ) * (n : ℂ)^(j+1) * 𝒲           (a*z)^n) := by
    have he (w : ℂ) : 𝒲           (a*w)^n = 𝒲           ((a*n)*w) := by
      rw [← 𝓗                  ]; congr 1; ring
    have hdexp : deriv (fun w : ℂ => 𝒲           ((a*n)*w)) z =
        𝒲           ((a*n)*z) * (a*n) := by
      simpa using! (((hasDerivAt_id z).const_mul (a*n)).cexp).deriv
    simp only [g, he, deriv_const_mul_field, hdexp, pow_succ]
    ring
  simp_rw [term] at hs
  simpa [a, tsum_mul_left, ← hs.tsum_eq] using! hd.hasDerivAt

private lemma fourier_third (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ (n : ℝ))
    (F : ℂ → ℂ) (hF : ∀ z, F z = ∑' n : ℕ, (b n : ℂ) * 𝒲           (2 * π * I * z)^n)
    (z : ℂ) (hz : 0 < z.im) :
    deriv (deriv (deriv F)) z = (2 * π * I)^3 *
      ∑' n : ℕ, (b n : ℂ) * (n : ℂ)^3 * 𝒲           (2 * π * I * z)^n := by
  let a : ℂ := 2 * π * I
  let M := fun (j : ℕ) (w : ℂ) => ∑' n : ℕ, (b n : ℂ) * (n : ℂ)^j * 𝒲           (a*w)^n
  have hm (j : ℕ) (w : ℂ) (hw : 0 < w.im) : HasDerivAt (M j) (a * M (j+1) w) w :=
    fourier_moment b hb j w hw
  have nearby (w : ℂ) (hw : 0 < w.im) : ∀ᶠ t : ℂ in 𝓝 w, 0 < t.im :=
    (isOpen_lt continuous_const continuous_im).mem_nhds hw
  have he : F = M 0 := by funext w; simp [M, a, hF]
  have h₁ (w : ℂ) (hw : 0 < w.im) : deriv F w = a * M 1 w := he ▸ (hm 0 w hw).deriv
  have h₂ (w : ℂ) (hw : 0 < w.im) : deriv (deriv F) w = a^2 * M 2 w := by
    have heq := (nearby w hw).mono fun t ht => h₁ t ht
    rw [show deriv (deriv F) w = deriv (fun t => a * M 1 t) w from 𝓧                            heq,
      deriv_const_mul_field, (hm 1 w hw).deriv]; ring
  have heq := (nearby z hz).mono fun t ht => h₂ t ht
  rw [show deriv (deriv (deriv F)) z = deriv (fun t => a^2 * M 2 t) z from 𝓧                            heq,
    deriv_const_mul_field, (hm 2 z hz).deriv]
  change a^2 * (a * M 3 z) = a^3 * M 3 z
  ring

private lemma sigma_three (n : ℕ) :
    ((∑ d ∈ n.divisors, 1 / (d : ℝ)^3 : ℝ) : ℂ) * (n : ℂ)^3 =
      (𝓰                        3 n : ℕ) := by
  rw [𝔬                                  ]
  push_cast
  rw [𝕫             ]
  apply 𝕬                rfl
  intro d hd
  have he : ((n/d : ℕ) : ℂ) * d = n := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hd₀ : (d : ℂ) ≠ 0 := by exact_mod_cast (𝔏                       hd).ne'
  field_simp [hd₀]
  linear_combination (norm := ring) -((n : ℂ)^2 + (n : ℂ)*((n/d : ℕ) : ℂ)*d +
    (((n/d : ℕ) : ℂ)*d)^2) * he

private lemma fourier_E₄ (F : ℂ → ℂ)
    (hb : ∀ n : ℕ, |∑ d ∈ n.divisors, 1 / (d : ℝ)^3| ≤ (n : ℝ))
    (hF : ∀ z, F z = ∑' n : ℕ, ((∑ d ∈ n.divisors, 1/(d : ℝ)^3 : ℝ) : ℂ) *
      𝒲           (2*π*I*z)^n) (z : UpperHalfPlane) :
    deriv (deriv (deriv F)) (z : ℂ) =
      -(I * (π : ℂ)^3 / 30) * (ModularForm.E₄ z - 1) := by
  rw [fourier_third _ hb F hF z z.im_pos]
  simp_rw [sigma_three]
  have hs := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ z
  change ModularForm.E₄ z = _ at hs
  rw [show bernoulli 4 = -1/30 from by decide +kernel] at hs
  norm_num at hs
  have hq := EisensteinSeries.summable_sigma_mul_cexp_pow (k := 4) (by norm_num) z
  rw [← tsum_zero_pnat_eq_tsum_nat hq]
  rw [hs]
  norm_num [𝕥           , ← pow_mul]
  ring_nf
  simp [mul_comm]


/-- The third derivative of z² G(-1/z) is z⁻⁴ G'''(-1/z).
Consequently the period of a triple primitive of a weight-four modular
form is a quadratic polynomial. -/
private lemma quadratic_period (g g₁ g₂ g₃ : ℂ → ℂ)
    (hg : ∀ z : ℂ, 0 < z.im → HasDerivAt g (g₁ z) z)
    (hg₁ : ∀ z : ℂ, 0 < z.im → HasDerivAt g₁ (g₂ z) z)
    (hg₂ : ∀ z : ℂ, 0 < z.im → HasDerivAt g₂ (g₃ z) z)
    (hS : ∀ z : ℂ, 0 < z.im → g₃ (-z⁻¹) = z^4 * g₃ z) :
    ∃ A B C : ℂ, ∀ z : ℂ, 0 < z.im →
      g z - z^2 * g (-z⁻¹) = A * z^2 + B*z + C := by
  let s := fun z : ℂ => -z⁻¹
  let P := fun z : ℂ => g z - z^2 * g (s z)
  let P₁ := fun z : ℂ => g₁ z - 2*z*g (s z) - g₁ (s z)
  let P₂ := fun z : ℂ => g₂ z - 2*g (s z) - (2*z⁻¹)*g₁ (s z) - z⁻¹^2*g₂ (s z)
  have nz (z : ℂ) (hz : 0 < z.im) : z ≠ 0 := by rintro rfl; simp at hz
  have hs (z : ℂ) (hz : 0 < z.im) : 0 < (s z).im := by
    simp only [s, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.mpr (nz z hz))
  have hsd (z : ℂ) (hz : 0 < z.im) : HasDerivAt s (z⁻¹ ^ 2) z := by
    simpa only [s, neg_neg, inv_pow] using! (hasDerivAt_inv (nz z hz)).fun_neg
  have d₀ (z : ℂ) (hz : 0 < z.im) : HasDerivAt P (P₁ z) z := by
    have he := (hg z hz).sub (((hasDerivAt_id z).pow 2).mul ((hg _ (hs z hz)).comp z (hsd z hz)))
    convert! he using 1
    dsimp [P₁]; field_simp [nz z hz]; ring
  have d₁ (z : ℂ) (hz : 0 < z.im) : HasDerivAt P₁ (P₂ z) z := by
    have he := ((hg₁ z hz).sub (((hasDerivAt_id z).const_mul 2).mul
      ((hg _ (hs z hz)).comp z (hsd z hz)))).sub ((hg₁ _ (hs z hz)).comp z (hsd z hz))
    convert! he using 1
    dsimp [P₂]; field_simp [nz z hz]; ring
  have d₂ (z : ℂ) (hz : 0 < z.im) : HasDerivAt P₂ 0 z := by
    have he := (((hg₂ z hz).sub (((hg _ (hs z hz)).comp z (hsd z hz)).const_mul 2)).sub
      (((hasDerivAt_inv (nz z hz)).const_mul 2).mul ((hg₁ _ (hs z hz)).comp z (hsd z hz)))).sub
      (((hasDerivAt_inv (nz z hz)).pow 2).mul ((hg₂ _ (hs z hz)).comp z (hsd z hz)))
    convert! he using 1
    dsimp [s]
    rw [hS z hz]
    field_simp [nz z hz]
    ring
  have konst (f : ℂ → ℂ) (h : ∀ z : ℂ, 0 < z.im → HasDerivAt f 0 z) :
      ∃ k, ∀ z : ℂ, 0 < z.im → f z = k :=
    (isOpen_lt continuous_const continuous_im).exists_is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h z hz).deriv)
  obtain ⟨k, hk⟩ := konst P₂ d₂
  obtain ⟨b, hb⟩ := konst (fun z => P₁ z - k*z) (by
    intro z hz
    simpa [hk z hz] using! (d₁ z hz).sub ((hasDerivAt_id z).const_mul k))
  obtain ⟨c, hc⟩ := konst (fun z => P z - k/2*z^2 - b*z) (by
    intro z hz
    have he := ((d₀ z hz).sub (((hasDerivAt_id z).pow 2).const_mul (k/2))).sub
      ((hasDerivAt_id z).const_mul b)
    convert! he using 1
    dsimp; linear_combination -(hb z hz))
  refine ⟨k/2, b, c, fun z hz => ?_⟩
  change P z = _
  linear_combination hc z hz


/-- Translation and inversion fix the linear part of the Eisenstein
period polynomial. The remaining multiple of z²-1 can be arbitrary. -/
private lemma period_relations (F : ℂ → ℂ) (c A B C : ℂ)
    (hT : ∀ z, F (z+1) = F z)
    (hpoly : ∀ z : ℂ, 0 < z.im →
      F z - z^2 * F (-z⁻¹) = c * (z^3 + z⁻¹) + A*z^2 + B*z + C) :
    ∀ z : ℂ, 0 < z.im →
      F z - z^2 * F (-z⁻¹) = c * (z^3 - 5*z + z⁻¹) + A * (z^2-1) := by
  let P := fun z : ℂ => c * (z^3 + z⁻¹) + A*z^2 + B*z + C
  have nz (z : ℂ) (hz : 0 < z.im) : z ≠ 0 := by rintro rfl; simp at hz
  have up (z : ℂ) (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.mpr (nz z hz))
  have even_term (z : ℂ) (hz : 0 < z.im) : (A+C)*(z^2+1) = 0 := by
    calc
      _ = P z + z^2 * P (-z⁻¹) := by dsimp [P]; field_simp [nz z hz]; ring
      _ = 0 := by
        rw [show P z = _ from (hpoly z hz).symm,
          show P (-z⁻¹) = _ from (hpoly _ (up z hz)).symm]
        simp only [inv_neg, inv_inv, neg_neg, neg_sq]
        field_simp [nz z hz]; ring
  have hC : C = -A := by
    have he := even_term (2*I) (by norm_num [mul_im])
    have hn : (2*I)^2 + 1 ≠ 0 := by norm_num [mul_pow]
    linear_combination (mul_eq_zero.mp he).resolve_right hn
  have odd_term (z : ℂ) (hz : 0 < z.im) : (5*c+B)*(z^2+z+1) = 0 := by
    have hz' : 0 < (z+1).im := by simpa using hz
    let w := z / (z+1)
    have hw : w = -(z+1)⁻¹ + 1 := by dsimp [w]; field_simp [nz _ hz']; ring
    have hw' : 0 < w.im := by rw [hw]; simpa using up _ hz'
    have hwinv : -w⁻¹ + 1 = -z⁻¹ := by dsimp [w]; field_simp [nz _ hz, nz _ hz']; ring
    have hf₁ : F w = F (-(z+1)⁻¹) := by rw [hw, hT]
    have hf₂ : F (-w⁻¹) = F (-z⁻¹) := by rw [← hwinv, hT]
    calc
      _ = P (z+1) + (z+1)^2 * P w - P z := by
        dsimp [P, w]; rw [hC]; field_simp [nz _ hz, nz _ hz']; ring
      _ = 0 := by
        rw [show P (z+1) = _ from (hpoly _ hz').symm,
          show P w = _ from (hpoly _ hw').symm,
          show P z = _ from (hpoly _ hz).symm, hf₁, hf₂, hT]
        dsimp [w]; field_simp [nz _ hz']; ring
  have hB : B = -5*c := by
    have he := odd_term I (by simp)
    have hn : Complex.I ^ 2 + I + 1 ≠ 0 := by rw [I_sq]; simp [add_comm, add_left_comm]
    linear_combination (mul_eq_zero.mp he).resolve_right hn
  intro z hz
  rw [hpoly z hz, hB, hC]
  ring

open ModularForm CongruenceSubgroup UpperHalfPlane ModularGroup in
open scoped MatrixGroups in
private lemma weight_four_S (z : UpperHalfPlane) :
    E₄ (S • z) = (z : ℂ)^4 * E₄ z := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 4) Γ(1) (4 : ℤ) := Gamma_one_coe_eq_SL ▸ inferInstance
  simpa [denom_S] using SlashInvariantForm.slash_action_eqn_SL'' E₄ (mem_Gamma_one S) z

private lemma eisenstein_inversion (F : ℂ → ℂ)
    (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hb : ∀ n : ℕ, |∑ d ∈ n.divisors, 1 / (d : ℝ)^3| ≤ (n : ℝ))
    (hF : ∀ z, F z = ∑' n : ℕ, ((∑ d ∈ n.divisors, 1/(d : ℝ)^3 : ℝ) : ℂ) *
      𝒲           (2*π*I*z)^n) :
    ∃ d : ℂ, ∀ z : ℂ, 0 < z.im →
      F z - z^2 * F (-z⁻¹) = (I * (π : ℂ)^3 / 180) *
        (z^3 - 5*z + z⁻¹) + d * (z^2-1) := by
  let c := I * (π : ℂ)^3 / 180
  let G := fun z => F z - c*z^3
  let G₁ := fun z => deriv F z - 3*c*z^2
  let G₂ := fun z => deriv (deriv F) z - 6*c*z
  let G₃ := fun z => deriv (deriv (deriv F)) z - 6*c
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hg (z : ℂ) (hz : 0 < z.im) : HasDerivAt G (G₁ z) z := by
    have he := (hd.differentiableAt (hU.mem_nhds hz)).hasDerivAt.sub
      (((hasDerivAt_id z).pow 3).const_mul c)
    convert! he using 1; dsimp [G₁]; ring
  have hg₁ (z : ℂ) (hz : 0 < z.im) : HasDerivAt G₁ (G₂ z) z := by
    have he := ((hd.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt.sub
      (((hasDerivAt_id z).pow 2).const_mul (3*c))
    convert! he using 1; dsimp [G₂]; ring
  have hg₂ (z : ℂ) (hz : 0 < z.im) : HasDerivAt G₂ (G₃ z) z := by
    have he := (((hd.deriv hU).deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt.sub
      ((hasDerivAt_id z).const_mul (6*c))
    convert! he using 1; dsimp [G₃]; ring
  have hG (w : UpperHalfPlane) : G₃ (w : ℂ) = -(6*c) * ModularForm.E₄ w := by
    dsimp [G₃, c]
    rw [fourier_E₄ F hb hF w]
    ring
  have hS (z : ℂ) (hz : 0 < z.im) : G₃ (-z⁻¹) = z^4 * G₃ z := by
    let w : UpperHalfPlane := ⟨z, hz⟩
    have hs : ((ModularGroup.S • w : UpperHalfPlane) : ℂ) = -z⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]
      exact inv_neg
    rw [← hs, hG, weight_four_S, show G₃ z = _ from hG w]
    ring
  obtain ⟨A, B, C, hpoly⟩ := quadratic_period G G₁ G₂ G₃ hg hg₁ hg₂ hS
  have hT (z : ℂ) : F (z+1) = F z := by
    rw [hF, hF]
    simp [mul_add, 𝒩              , 𝔂                       ]
  refine ⟨A, period_relations F c A B C hT ?_⟩
  intro z hz
  have he := hpoly z hz
  dsimp only [G] at he
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  field_simp [hn] at he ⊢
  linear_combination he

/-- Differentiate the weight minus two transformation twice. The operator
  f' - z f'' removes the undifferentiated reflected function. -/
private lemma reflect_derivatives (F : ℂ → ℂ) (c d : ℂ)
    (hF : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hF' : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (deriv F) z)
    (h : ∀ z : ℂ, 0 < z.im →
      F z - z ^ 2 * F (-z⁻¹) =
        c * (z ^ 3 - 5 * z + z⁻¹) + d * (z ^ 2 - 1))
    (z : ℂ) (hz : 0 < z.im) :
    (deriv F z - z * deriv (deriv F) z) +
      (deriv F (-z⁻¹) - (-z⁻¹) * deriv (deriv F) (-z⁻¹)) =
      c * (-3 * z ^ 2 - 5 - 3 * (z⁻¹) ^ 2) := by
  have nonzero (w : ℂ) (hw : 0 < w.im) : w ≠ 0 := by
    rintro rfl
    simp at hw
  have up (w : ℂ) (hw : 0 < w.im) : 0 < (-w⁻¹).im := by
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hw (normSq_pos.mpr (nonzero w hw))
  have nearby (w : ℂ) (hw : 0 < w.im) : ∀ᶠ t : ℂ in 𝓝 w, 0 < t.im :=
    (isOpen_lt continuous_const continuous_im).mem_nhds hw
  have inversion (w : ℂ) (hw : 0 < w.im) :
      HasDerivAt (fun t : ℂ => -t⁻¹) (w⁻¹ ^ 2) w := by
    simpa only [neg_neg, inv_pow] using! (hasDerivAt_inv (nonzero w hw)).fun_neg
  have first (w : ℂ) (hw : 0 < w.im) :
      deriv F w - 2 * w * F (-w⁻¹) - deriv F (-w⁻¹) =
        c * (3 * w ^ 2 - 5 - w⁻¹ ^ 2) + 2 * d * w := by
    have hL := (hF w hw).hasDerivAt.sub (((hasDerivAt_id w).pow 2).mul
      (((hF _ (up w hw)).hasDerivAt).comp w (inversion w hw)))
    have hR := ((((hasDerivAt_id w).pow 3).sub ((hasDerivAt_id w).const_mul 5)).add
      ((hasDerivAt_id w).inv (nonzero w hw))).const_mul c
    have hR' := hR.add ((((hasDerivAt_id w).pow 2).sub_const 1).const_mul d)
    have heq : (fun t : ℂ => F t - t ^ 2 * F (-t⁻¹)) =ᶠ[𝓝 w]
        (fun t => c * (t ^ 3 - 5 * t + t⁻¹) + d * (t ^ 2 - 1)) :=
      (nearby w hw).mono fun t ht => h t ht
    have he := hL.unique (hR'.congr_of_eventuallyEq heq)
    dsimp at he
    field_simp [nonzero w hw] at he ⊢
    linear_combination he
  have hL := ((hF' z hz).hasDerivAt.sub (((hasDerivAt_id z).const_mul 2).mul
    ((hF _ (up z hz)).hasDerivAt.comp z (inversion z hz)))).sub
    ((hF' _ (up z hz)).hasDerivAt.comp z (inversion z hz))
  have hR := (((((hasDerivAt_id z).pow 2).const_mul 3).sub_const 5).sub
    (((hasDerivAt_id z).inv (nonzero z hz)).pow 2)).const_mul c
  have hR' := hR.add ((hasDerivAt_id z).const_mul (2 * d))
  have heq : (fun w : ℂ => deriv F w - 2 * w * F (-w⁻¹) - deriv F (-w⁻¹)) =ᶠ[𝓝 z]
      (fun w => c * (3 * w ^ 2 - 5 - w⁻¹ ^ 2) + 2 * d * w) :=
    (nearby z hz).mono fun w hw => first w hw
  have he := hL.unique (hR'.congr_of_eventuallyEq heq)
  have h₁ := first z hz
  dsimp at he
  field_simp [nonzero z hz] at he h₁ ⊢
  linear_combination h₁ - he

private lemma deriv_neg_conj (F : ℂ → ℂ) (e : ℂ)
    (h : ∀ w, F (-conj w) = e * conj (F w))
    (w : ℂ) : deriv F (-conj w) = -e * conj (deriv F w) := by
  have heq : F = fun z : ℂ => e * (conj ∘ F ∘ conj) (-z) := by
    funext z
    simpa [𝒦                ] using h (-conj z)
  calc
    deriv F (-conj w) = deriv (fun z : ℂ => e * (conj ∘ F ∘ conj) (-z)) (-conj w) :=
      congrArg (fun f : ℂ → ℂ => deriv f (-conj w)) heq
    _ = -e * conj (deriv F w) := by
      rw [deriv_const_mul_field, deriv_comp_neg, deriv_conj_conj]
      simp [𝒦                ]

/-- On the unit circle the inversion exchanges a point with its negative
conjugate. The quadratic term in the period polynomial drops out. -/
private lemma cm_period (F : ℂ → ℂ) (d : ℂ)
    (hsym : ∀ w, F (-conj w) = conj (F w))
    (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (h : ∀ z : ℂ, 0 < z.im →
      F z - z ^ 2 * F (-z⁻¹) =
        (I * (π : ℂ) ^ 3 / 180) * (z ^ 3 - 5 * z + z⁻¹) + d * (z ^ 2 - 1))
    (v : ℝ) (hv : 0 < v) (hv2 : v ^ 2 = 15 / 16) :
    let p : ℂ := 1 / 4 + v * I
    (deriv F p - p * deriv (deriv F) p).im = π ^ 3 / 1440 := by
  let p : ℂ := 1 / 4 + v * I
  change (deriv F p - p * deriv (deriv F) p).im = _
  have hpr : p.re = 1 / 4 := by norm_num [p, mul_re]
  have hpi : p.im = v := by norm_num [p, mul_im]
  have hn : normSq p = 1 := by rw [normSq_apply, hpr, hpi]; nlinarith
  have hi : p⁻¹ = conj p := by simp [inv_def, hn]
  have hp : -3 * p ^ 2 - 5 - 3 * (p⁻¹) ^ 2 = (1 / 4 : ℂ) := by
    rw [hi]; apply 𝓷           <;>
      norm_num [pow_two, sub_re, sub_im, mul_re, mul_im, hpr, hpi] <;> nlinarith
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hs₁ (w : ℂ) : deriv F (-conj w) = -conj (deriv F w) := by
    simpa using deriv_neg_conj F 1 (by simpa using hsym) w
  have hs₂ (w : ℂ) : deriv (deriv F) (-conj w) = conj (deriv (deriv F) w) := by
    simpa using deriv_neg_conj (deriv F) (-1) (by simpa using hs₁) w
  have he := reflect_derivatives F _ d (fun z hz => hd.differentiableAt (hU.mem_nhds hz))
    (fun z hz => (hd.deriv hU).differentiableAt (hU.mem_nhds hz)) h p (hpi.symm ▸ hv)
  rw [hp, hi, hs₁, hs₂] at he
  have him := congrArg 𝓼          he
  norm_num [sub_im, add_im, mul_im, mul_re, ← 𝓛                 ] at him ⊢
  linarith

/-- Local uniform convergence gives the first moment of a power series
whose coefficients grow at most linearly. -/
private lemma power_moment (c : ℕ → ℝ) (L : ℝ) (hc : ∀ n : ℕ, |c n| ≤ L * (n + 1))
    (s : ℝ) (hs : |s| < 1) :
    let A := fun t : ℝ => ∑' n : ℕ, c n * t ^ n
    HasSum (fun n : ℕ => c n * s ^ n) (A s) ∧ DifferentiableAt ℝ A s ∧
      HasSum (fun n : ℕ => n * (c n * s ^ n)) (s * deriv A s) := by
  let A := fun t : ℝ => ∑' n : ℕ, c n * t ^ n
  let g := fun (n : ℕ) (z : ℂ) => (c n : ℂ) * z ^ n
  let B := fun z : ℂ => ∑' n : ℕ, g n z
  obtain ⟨r, hsr, hr⟩ := exists_between hs
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg _) hsr
  let U := {z : ℂ | ‖z‖ < r}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hsU : (s : ℂ) ∈ U := by simpa [U, 𝒞               ] using hsr
  have hnorm : ‖r‖ < 1 := by simpa [𝒞               , abs_of_pos hr0] using hr
  have hs₁ : Summable fun n : ℕ => (n : ℝ) * r ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hmajor : Summable fun n : ℕ => L * (n + 1) * r ^ n := by
    apply ((hs₁.add (summable_geometric_of_norm_lt_one hnorm)).mul_left L).congr
    intro n; ring
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖g n z‖ ≤ L * (n + 1) * r ^ n := by
    simp only [g, norm_mul, norm_pow, 𝓃                , 𝒞               ]
    exact mul_le_mul (hc _) (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (by positivity)
      ((abs_nonneg _).trans (hc n))
  have hg (n : ℕ) : DifferentiableOn ℂ (g n) U := by dsimp [g]; fun_prop
  have hB := (𝒴                                              hmajor hg hU hb).differentiableAt
    (hU.mem_nhds hsU)
  have hB' : HasSum (fun n : ℕ => deriv (g n) (s : ℂ)) (deriv B (s : ℂ)) :=
    𝓭                                     hmajor hg hU hb hsU
  have hreal (t : ℝ) : B t = (A t : ℂ) := by
    simp [B, A, g, 𝓮                  ]
  have hA : HasDerivAt A (deriv B (s : ℂ)).re s := by
    convert! hB.hasDerivAt.real_of_complex using 1
    funext t
    change A t = (B t).re
    rw [hreal, 𝒾                ]
  have hsum : Summable fun n : ℕ => c n * s ^ n := by
    apply Summable.of_norm_bounded hmajor
    intro n
    simpa only [g, ← 𝓛                 , ← 𝕘                 , 𝓃                ] using hb n s hsU
  refine ⟨hsum.hasSum, hA.differentiableAt, ?_⟩
  rw [hA.deriv]
  have ht := 𝕡                 (hB'.mul_left (s : ℂ))
  convert! ht using 1
  · ext n
    rw [show deriv (g n) (s : ℂ) = c n * (n * (s : ℂ) ^ (n-1)) by
      simp [g]]
    cases n <;> simp [𝓅             , pow_succ, ← 𝓛                 ]
    ring
  · simp [𝓅             ]

private lemma vertical_derivative (f : ℂ → ℂ) (v : ℝ)
    (hf : DifferentiableAt ℂ f (1 / 4 + v * I)) :
    HasDerivAt (fun t : ℝ => (f (1 / 4 + t * I)).im)
      (deriv f (1 / 4 + v * I)).re v := by
  have hp : HasDerivAt (fun t : ℂ => 1 / 4 + t * I) I (v : ℂ) := by
    simpa using! (((hasDerivAt_id (v : ℂ)).mul_const I).const_add (1 / 4))
  have h := ((hf.hasDerivAt.comp (v : ℂ) hp).const_mul (-I)).real_of_complex
  simpa [𝒦                , 𝓅             , 𝓬             ] using h

private lemma normalized_binom_bound (n : ℕ) :
    |(((2*n).choose n : ℝ) ^ 3 / 64 ^ n)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
  have hc : ((2*n).choose n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast (show (2*n).choose n ≤ 4 ^ n from Nat.centralBinom_le_four_pow n)
  calc
    _ ≤ ((4 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) hc 3
    _ = 64 ^ n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

private lemma harmonic_bound (n : ℕ) :
    |35 * OMA.S_mo_495403.H2 n - 136 * OMA.S_mo_495403.H2 (2*n)| ≤
      307 * ((n : ℝ) + 1) := by
  have h (k : ℕ) : 0 ≤ OMA.S_mo_495403.H2 k ∧ OMA.S_mo_495403.H2 k ≤ k := by
    unfold OMA.S_mo_495403.H2
    refine ⟨𝔜                 fun j _ => by positivity, ?_⟩
    calc
      _ ≤ ∑ j ∈ 𝔔          1 k, (1 : ℝ) := by
        apply 𝔞                
        intro j hj
        have h1 : (1 : ℝ) ≤ j := by exact_mod_cast (𝕱.mp              hj).1
        exact div_le_self (by norm_num) (one_le_pow₀ h1)
      _ = k := by simp
  have h₂ := h (2*n)
  push_cast at h₂
  rw [abs_le]
  constructor <;> linarith [(h n).1, (h n).2, h₂.1, h₂.2]

/-- Integrate the weight-four identity along the imaginary axis. Dividing
the kth coefficient by 2k+1 is the primitive of the even power series. -/
private lemma reciprocal_sum (C : ℕ → ℝ) (hC : ∀ n, |C n| ≤ 1) (X : ℝ → ℝ) (F : ℂ → ℂ)
    (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (base : ∀ y : ℝ, 1/4 < y → 0 < X y ∧ X y < 1 ∧
      DifferentiableAt ℝ (fun t => 𝒜         (X t)) y ∧
      (∑' k : ℕ, C k * X y ^ k) * deriv (fun t => 𝒜         (X t)) y =
        -(2/π^2) * (deriv (deriv (deriv F)) (1/4 + y * I)).re)
    (hzero : Tendsto (fun y => 𝒜         (X y)) atTop (𝓝 0))
    (hcusp : Tendsto (fun y : ℝ => (deriv (deriv F) (1/4 + y * I)).im) atTop (𝓝 0))
    (v : ℝ) (hv : 1/4 < v) :
    HasSum (fun n : ℕ => 𝒜         (X v) * (C n / (2*n+1) * X v ^ n))
      (-(2 / π^2) * (deriv (deriv F) (1/4 + v * I)).im) := by
  let U := fun y => 𝒜         (X y)
  let d := fun n : ℕ => C n / (2*n+1)
  let G := fun s : ℝ => ∑' n : ℕ, d n * s ^ n
  let A := fun s : ℝ => ∑' n : ℕ, C n * s ^ n
  let W := fun y : ℝ => U y * G (U y ^ 2) + (2/π^2) * (deriv (deriv F) (1/4 + y * I)).im
  have hcb (n : ℕ) : |C n| ≤ 1 * ((n : ℝ) + 1) := by linarith [hC n, 𝒬               (α := ℝ) n]
  have hdb (n : ℕ) : |d n| ≤ 1 * ((n : ℝ) + 1) := by
    rw [show |d n| = |C n| / (2*n+1) by simp [d, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2*n+1 by positivity)]]
    exact (div_le_self (abs_nonneg _) (by linarith [𝒬               (α := ℝ) n])).trans (hcb n)
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hF₂ := (hd.deriv hU).deriv hU
  have hder (y : ℝ) (hy : 1/4 < y) : HasDerivAt W 0 y := by
    obtain ⟨hpos, hlt, hud, he⟩ := base y hy
    have hx : U y ^ 2 = X y := 𝒪            hpos.le
    have hr : |X y| < 1 := by simpa [abs_of_pos hpos]
    obtain ⟨hG, hg, hM⟩ := power_moment d 1 hdb (X y) hr
    have hA := (power_moment C 1 hcb (X y) hr).1
    have ha : G (X y) + 2 * (X y * deriv G (X y)) = A (X y) := by
      apply (hG.add (hM.mul_left 2)).unique
      apply hA.congr_fun
      intro n
      dsimp [d]
      field_simp
      ring
    have hgg : HasDerivAt (fun t => G (U t ^ 2))
        (deriv G (X y) * (2 * U y * deriv U y)) y := by
      have hdG : HasDerivAt G (deriv G (X y)) (U y ^ 2) := hx.symm ▸ hg.hasDerivAt
      convert! hdG.comp y (hud.hasDerivAt.pow 2) using 1
      simp [U]
    have hpy : 0 < ((1/4 : ℂ) + y * I).im := by norm_num [mul_im]; linarith
    have hf := vertical_derivative (deriv (deriv F)) y (hF₂.differentiableAt (hU.mem_nhds hpy))
    have hh := (hud.hasDerivAt.mul hgg).add (hf.const_mul (2/π^2))
    change HasDerivAt W _ y at hh
    convert! hh using 1
    change 0 = deriv U y * G (U y ^ 2) + U y * (deriv G (X y) * (2 * U y * deriv U y)) + _
    rw [hx]
    change A (X y) * deriv U y = _ at he
    linear_combination -(deriv U y) * ha - he + (2 * deriv G (X y) * deriv U y) * (hx.symm)
  obtain ⟨K, hK⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun y hy => (hder y hy).differentiableAt.differentiableWithinAt)
    (fun _ hy => (hder _ hy).deriv)
  have hG₀ := (power_moment d 1 hdb 0 (by norm_num)).2.1.continuousAt
  have hU₂ : Tendsto (fun y => U y ^ 2) atTop (𝓝 0) := by simpa [U] using hzero.pow 2
  have hW : Tendsto W atTop (𝓝 0) := by
    simpa [W, U, 𝒦                ] using
      (hzero.mul (hG₀.tendsto.comp hU₂)).add (hcusp.const_mul (2/π^2))
  have hK₀ : K = 0 := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hW
    ((eventually_gt_atTop (1/4 : ℝ)).mono fun y hy => (hK y hy).symm)
  have hw := (hK v hv).trans hK₀
  obtain ⟨hp, hlt, _, _⟩ := base v hv
  have hr : |X v| < 1 := by rwa [abs_of_pos hp]
  have hsum := ((power_moment d 1 hdb (X v) hr).1).mul_left (U v)
  change W v = 0 at hw
  dsimp only [W] at hw
  rw [show U v ^ 2 = X v from 𝒪            hp.le] at hw
  convert! hsum using 1
  change _ = U v * G (X v)
  linarith

/-- Differentiate the harmonic generating function, then eliminate the
unweighted moment with Ramanujan's series. -/
private lemma harmonic_sum (C H : ℕ → ℝ) (X : ℝ → ℝ) (F : ℂ → ℂ) (v a b : ℝ)
    (hC : ∀ n, |C n| ≤ 1) (hH : ∀ n : ℕ, |H n| ≤ 307 * ((n : ℝ) + 1))
    (hc₀ : C 0 = 1) (hcpos : ∀ n, 0 ≤ C n) (hv : 1/4 < v)
    (hx : 0 < X v) (hx₁ : X v < 1)
    (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hX : HasDerivAt X (-(π * a * (∑' k : ℕ, C k * X v ^ k) * X v) / (32*v)) v)
    (hprior : HasSum (fun k : ℕ => (a*k+b) * (C k * X v ^ k)) (32/π))
    (hid : ∀ y : ℝ, 1/4 < y →
      (∑' k : ℕ, (C k * H k) * X y ^ k) =
        (∑' k : ℕ, C k * X y ^ k) * (240/π) * (deriv F (1/4 + y * I)).im) :
    HasSum (fun k : ℕ => (a*k+b) * ((C k * H k) * X v ^ k))
      ((7680/π^2) * ((deriv F (1/4 + v * I)).im - v * (deriv (deriv F) (1/4 + v * I)).re)) := by
  let A := fun s : ℝ => ∑' k : ℕ, C k * s ^ k
  let B := fun s : ℝ => ∑' k : ℕ, (C k * H k) * s ^ k
  let Q := fun y : ℝ => (240/π) * (deriv F (1/4 + y * I)).im
  let q' := (240/π) * (deriv (deriv F) (1/4 + v * I)).re
  let x := X v
  have hcb (n : ℕ) : |C n| ≤ 1 * ((n : ℝ) + 1) := by linarith [hC n, 𝒬               (α := ℝ) n]
  have hdb (n : ℕ) : |C n * H n| ≤ 307 * ((n : ℝ) + 1) := by
    calc
      _ = |C n| * |H n| := abs_mul _ _
      _ ≤ 1 * |H n| := mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
      _ ≤ _ := by simpa using hH n
  have hr : |x| < 1 := by simpa [x, abs_of_pos hx]
  obtain ⟨hsA, hdA, hmA⟩ := power_moment C 1 hcb x hr
  obtain ⟨hsB, hdB, hmB⟩ := power_moment (fun k => C k * H k) 307 hdb x hr
  have hApos : 0 < A x := by
    apply hsA.summable.tsum_pos (fun n => mul_nonneg (hcpos n) (pow_nonneg hx.le _)) 0
    simp [hc₀]
  have prior : a * (x * deriv A x) + b * A x = 32 / π := by
    apply ((hmA.mul_left a).add (hsA.mul_left b)).unique
    apply hprior.congr_fun
    intro n
    ring
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hpy : 0 < ((1/4 : ℂ) + v * I).im := by norm_num [mul_im]; linarith
  have hQ : HasDerivAt Q q' v :=
    (vertical_derivative (deriv F) v ((hd.deriv hU).differentiableAt (hU.mem_nhds hpy))).const_mul _
  have heq : (fun y => B (X y)) =ᶠ[𝓝 v] (fun y => A (X y) * Q y) :=
    (lt_mem_nhds hv).mono fun y hy => by simpa [B, A, Q, mul_assoc] using hid y hy
  have hval : B x = A x * Q v := heq.eq_of_nhds
  have hc := (hdB.hasDerivAt.comp v hX).unique
    (((hdA.hasDerivAt.comp v hX).mul hQ).congr_of_eventuallyEq heq)
  change deriv B x * (-(π * a * A x * x) / (32*v)) =
    (deriv A x * (-(π * a * A x * x) / (32*v))) * Q v + A x * q' at hc
  have hv₀ : v ≠ 0 := by linarith
  field_simp [hv₀] at hc
  have hrel : π * a * (x * deriv B x) - π * a * (x * deriv A x) * Q v + 32*v*q' = 0 := by
    linear_combination -hc
  have hvalue : a * (x * deriv B x) + b * B x = (32/π)*Q v - (32*v/π)*q' := by
    rw [hval]
    field_simp [Real.pi_ne_zero] at prior ⊢
    linear_combination hrel + (Q v) * prior
  have hsum := (hmB.mul_left a).add (hsB.mul_left b)
  have hfinish : (32/π)*Q v - (32*v/π)*q' =
      (7680/π^2) * ((deriv F (1/4 + v * I)).im - v * (deriv (deriv F) (1/4 + v * I)).re) := by
    dsimp [Q, q']
    ring
  rw [← hfinish, ← hvalue]
  apply hsum.congr_fun
  intro k
  ring

end

private lemma assemble_solution : H1 → H2 → H3 → type_of% @OMA.S_mo_495403.main := by
  intro h₁ h₂ h₃
  let X := fun y : ℝ =>
    let τ : ℂ := 4 * y * I
    let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
    4 * b * (1 - b)
  let C := fun k : ℕ => ((2*k).choose k : ℝ) ^ 3 / 64 ^ k
  let H := fun k : ℕ => 35 * OMA.S_mo_495403.H2 k - 136 * OMA.S_mo_495403.H2 (2*k)
  let f := fun n : ℕ => ∑ d ∈ n.divisors, 1 / (d : ℝ)^3
  let F := fun z : ℂ => ∑' n : ℕ, (f n : ℂ) * 𝒲           (2 * π * I * z) ^ n
  let v := 𝒜         15 / 4
  let p : ℂ := 1/4 + v * I
  let a := 6 * (7 * 𝒜         5 + 5)
  let b := 5 * 𝒜         5 - 1
  let D := 12 + 4 * 𝒜         5
  have hv₂ : v ^ 2 = 15/16 := by dsimp [v]; rw [div_pow, 𝒪            (by norm_num)]; norm_num
  have hvpos : 0 < v := by dsimp [v]; positivity
  have hv : 1/4 < v := by nlinarith
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨hspecial, hsum⟩ := h₁
  obtain ⟨htheta, hlim⟩ := h₃
  have ⟨hhol, hconj⟩ := fourier_regular f divisor_bound F (fun _ => rfl)
  obtain ⟨d, hreflect⟩ := eisenstein_inversion F hhol divisor_bound (fun _ => rfl)
  have hcusp := fourier_cusp f divisor_bound F (fun _ => rfl)
  have hcm := cm_period F d hconj hhol hreflect v hvpos hv₂
  change (deriv F p - p * deriv (deriv F) p).im = π^3 / 1440 at hcm
  have hx := (htheta v hv).1
  have hx₁ := (htheta v hv).2.1
  change X v = (8 / D ^ 2) ^ 2 at hspecial
  have hu : 𝒜         (X v) = 8 / D^2 := by rw [hspecial, 𝒹            (by positivity)]
  have hcoef : 60 * (7 - 3 * 𝒜         5) = 960 * 𝒜         (X v) := by
    rw [hu]
    dsimp [D]
    have hs : (𝒜         5)^2 = 5 := 𝒪            (by norm_num)
    have ht : (𝒜         5)^3 = 5 * 𝒜         5 := by rw [pow_succ, hs]
    field_simp
    ring_nf
    rw [ht, hs]
    ring
  have hxrad : X v = ((7 - 3 * 𝒜         5) / 16)^2 := by
    have hu' : 𝒜         (X v) = (7 - 3 * 𝒜         5) / 16 := by linarith
    rw [← hu', 𝒪            hx.le]
  have hscale : 128 * v * 𝒜         (1-X v) = a := by
    have he : (128 * v * 𝒜         (1-X v))^2 = a^2 := by
      rw [mul_pow, mul_pow, hv₂, 𝒪            (by linarith), hxrad]
      dsimp [a]
      ring_nf
      rw [𝒪            (by norm_num : (0:ℝ) ≤ 5)]
      ring
    rw [← 𝒹            (show 0 ≤ 128 * v * 𝒜         (1-X v) by positivity), he,
      𝒹            (show 0 ≤ a by dsimp [a]; positivity)]
  have hdiff : HasDerivAt X (-(π * a * (∑' k : ℕ, C k * X v ^ k) * X v) / (32*v)) v := by
    let A := ∑' k : ℕ, C k * X v ^ k
    convert! (htheta v hv).2.2.1 using 1
    change -(π * a * A * X v) / (32*v) = -(4 * π * 𝒜         (1-X v) * A * X v)
    rw [← hscale]
    field_simp [hvpos.ne']
    ring
  have hh := harmonic_sum C H X F v a b normalized_binom_bound harmonic_bound
    (by norm_num [C]) (fun n => by dsimp [C]; positivity) hv hx hx₁ hhol hdiff hsum h₂
  have hbridge (y : ℝ) (hy : 1/4 < y) :
      0 < X y ∧ X y < 1 ∧ DifferentiableAt ℝ (fun t => 𝒜         (X t)) y ∧
      (∑' k : ℕ, C k * X y ^ k) * deriv (fun t => 𝒜         (X t)) y =
        -(2/π^2) * (deriv (deriv (deriv F)) (1/4 + y * I)).re := by
    let w : UpperHalfPlane := ⟨1/4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
    obtain ⟨hpos, hlt, hd, he⟩ := htheta y hy
    let A := ∑' k : ℕ, C k * X y ^ k
    have hud := hd.sqrt hpos.ne'
    refine ⟨hpos, hlt, hud.differentiableAt, ?_⟩
    trans -(π/15) * (ModularForm.E₄ w).im
    · rw [hud.deriv, he]
      change A * (-(4 * π * 𝒜         (1-X y) * A * X y) / (2 * 𝒜         (X y))) =
        -(π/15) * (30 * 𝒜         (X y) * 𝒜         (1-X y) * A^2)
      have halg (x u t b : ℝ) (hu : u ≠ 0) (heq : u^2=x) :
          b * (-(4*π*t*b*x)/(2*u)) = -(π/15)*(30*u*t*b^2) := by
        rw [← heq]
        field_simp [hu]
        ring
      exact halg _ _ _ _ (𝒱.2             hpos).ne' (𝒪            hpos.le)
    change -(π/15) * (ModularForm.E₄ w).im =
      -(2/π^2) * (deriv (deriv (deriv F)) (w : ℂ)).re
    rw [fourier_E₄ F divisor_bound (fun _ => rfl)]
    norm_num [mul_re, mul_im, ← 𝓛                 ]
    field_simp [Real.pi_ne_zero]
    ring
  have hj := reciprocal_sum C normalized_binom_bound X F hhol hbridge hlim hcusp v hv
  have hxval : X v = 64 / D^4 := by rw [hspecial]; ring
  have hc (k : ℕ) : C k * X v ^ k = ((2*k).choose k : ℝ)^3 / D^(4*k) := by
    rw [hxval, div_pow, ← pow_mul]
    dsimp [C]
    field_simp
  have hval : 7680/π^2 * ((deriv F p).im - v*(deriv (deriv F) p).re) +
      960 * (-(2/π^2) * (deriv (deriv F) p).im) = 16/3 * π := by
    have hr : p.re = 1/4 := by norm_num [p, mul_re]
    have hi : p.im = v := by norm_num [p, mul_im]
    rw [sub_im, mul_im, hr, hi] at hcm
    field_simp [Real.pi_ne_zero] at hcm ⊢
    linear_combination 4 * hcm
  rw [← hval]
  apply (hh.add (hj.mul_left 960)).congr_fun
  intro k
  have pterm : (a * k + b) * ((C k * H k) * X v ^ k) +
      960 * (𝒜         (X v) * (C k / (2*k+1) * X v ^ k)) =
      ((a*k+b)*H k + 60*(7-3*𝒜         5)/(2*k+1)) * (C k * X v ^ k) := by
    rw [hcoef]
    ring
  rw [pterm, hc]
  dsimp [a, b, D, H]
  ring

/-! ### Elliptic parameter and the real Eisenstein identity -/


open Complex Real Filter Topology MeasureTheory ModularGroup
open scoped BigOperators UpperHalfPlane ModularForm MatrixGroups

/- ### Part 1: Jacobi Theta Functions `θ₃, θ₄, θ₂` and Duplication Identities -/

noncomputable def theta3 (τ : ℂ) : ℂ := jacobiTheta τ

noncomputable def theta4 (τ : ℂ) : ℂ := jacobiTheta (τ + 1)

noncomputable def theta2 (τ : ℂ) : ℂ :=
  cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

private lemma cexp_pi_I_int_sq (n : ℤ) :
    cexp (π * I * (n : ℂ) ^ 2) = (-1 : ℂ) ^ n := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, n ^ 2 = n + 2 * k := by
    have h2 : 2 ∣ n ^ 2 - n := by
      rcases 𝔲               n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by ring⟩
    obtain ⟨k, hk⟩ := h2
    exact ⟨k, by omega⟩
  have hcast : ((n : ℂ) ^ 2) = (n : ℂ) + 2 * (k : ℂ) := by exact_mod_cast hk
  rw [hcast]
  have harg : π * I * ((n : ℂ) + 2 * (k : ℂ)) = (n : ℂ) * (π * I) + (k : ℂ) * (2 * π * I) := by ring
  rw [harg, 𝒩              , 𝓵                               , mul_one, 𝔐                  ,
    𝔍                   ]

private lemma theta3_term_summable {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => cexp (π * I * (n : ℂ) ^ 2 * τ)) := by
  have h := (summable_jacobiTheta₂_term_iff 0 τ).mpr hτ
  refine h.congr fun n => ?_
  simp [jacobiTheta₂_term]

private lemma theta4_eq_tsum {τ : ℂ} :
    theta4 τ = ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ) := by
  unfold theta4 jacobiTheta
  refine tsum_congr fun n => ?_
  have harg : π * I * (n : ℂ) ^ 2 * (τ + 1) = π * I * (n : ℂ) ^ 2 + π * I * (n : ℂ) ^ 2 * τ := by
    ring
  rw [harg, 𝒩              , cexp_pi_I_int_sq]

private lemma theta4_eq_jacobiTheta₂ (τ : ℂ) :
    theta4 τ = jacobiTheta₂ (1 / 2) τ := by
  rw [theta4_eq_tsum, jacobiTheta₂]
  refine tsum_congr fun n => ?_
  unfold jacobiTheta₂_term
  have harg : 2 * π * I * (n : ℂ) * (1 / 2) + π * I * (n : ℂ) ^ 2 * τ =
      (n : ℂ) * (π * I) + π * I * (n : ℂ) ^ 2 * τ := by ring
  rw [harg, 𝒩              , 𝔐                  , 𝔍                   ]

private lemma theta2_eq_tsum {τ : ℂ} :
    theta2 τ = ∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
  unfold theta2 jacobiTheta₂
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold jacobiTheta₂_term
  rw [← 𝒩              ]
  congr 1
  ring

private lemma theta2_term_summable {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)) := by
  have h := ((summable_jacobiTheta₂_term_iff (τ / 2) τ).mpr hτ).mul_left (cexp (π * I * τ / 4))
  refine h.congr fun n => ?_
  unfold jacobiTheta₂_term
  rw [← 𝒩              ]
  congr 1
  ring

private lemma theta4_term_summable {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ)) := by
  have h := (theta3_term_summable hτ).norm
  refine Summable.of_norm ?_
  refine h.congr fun n => ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

private lemma cexp_neg_one_zpow_even (k : ℤ) : (-1 : ℂ) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private lemma cexp_neg_one_zpow_odd (k : ℤ) : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), cexp_neg_one_zpow_even, zpow_one, one_mul]

private lemma summable_prod_mul {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  have hfn : Summable (fun a => ‖f a‖) := hf.norm
  have hgn : Summable (fun b => ‖g b‖) := hg.norm
  refine Summable.of_norm ?_
  simpa only [norm_mul] using hfn.mul_of_nonneg hgn (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private lemma theta3_sq_add_theta4_sq {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 τ ^ 2 + theta4 τ ^ 2 = 2 * theta3 (2 * τ) ^ 2 := by
  have h2τ : 0 < (2 * τ).im := by simp [hτ]
  have hs3 := theta3_term_summable hτ
  have hs4 := theta4_term_summable hτ
  have hs3_2 := theta3_term_summable h2τ
  have hprod3 := summable_prod_mul hs3 hs3
  have hprod4 := summable_prod_mul hs4 hs4
  have hprod3_2 := summable_prod_mul hs3_2 hs3_2
  have hsum3 : theta3 τ ^ 2 = ∑' p : ℤ × ℤ,
      cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ) := by
    rw [sq, theta3, jacobiTheta, hs3.tsum_mul_tsum hs3 hprod3]
    refine tsum_congr fun p => ?_
    rw [← 𝒩              ]; congr 1; ring
  have hsum4 : theta4 τ ^ 2 = ∑' p : ℤ × ℤ,
      (-1 : ℂ) ^ (p.1 + p.2) * cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ) := by
    rw [sq, theta4_eq_tsum, hs4.tsum_mul_tsum hs4 hprod4]
    refine tsum_congr fun p => ?_
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    calc ((-1 : ℂ) ^ p.1 * cexp (π * I * (p.1 : ℂ) ^ 2 * τ)) *
          ((-1 : ℂ) ^ p.2 * cexp (π * I * (p.2 : ℂ) ^ 2 * τ))
        = ((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) *
            (cexp (π * I * (p.1 : ℂ) ^ 2 * τ) * cexp (π * I * (p.2 : ℂ) ^ 2 * τ)) := by ring
      _ = _ := by rw [← 𝒩              ]; congr 2; ring
  have hsum3_2 : theta3 (2 * τ) ^ 2 = ∑' p : ℤ × ℤ,
      cexp (π * I * (2 * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) * τ) := by
    rw [sq, theta3, jacobiTheta, hs3_2.tsum_mul_tsum hs3_2 hprod3_2]
    refine tsum_congr fun p => ?_
    rw [← 𝒩              ]; congr 1; ring
  have hA : Summable (fun p : ℤ × ℤ => cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ)) := by
    refine hprod3.congr fun p => ?_; rw [← 𝒩              ]; congr 1; ring
  have hB : Summable (fun p : ℤ × ℤ =>
      (-1 : ℂ) ^ (p.1 + p.2) * cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ)) := by
    refine hprod4.congr fun p => ?_
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    calc ((-1 : ℂ) ^ p.1 * cexp (π * I * (p.1 : ℂ) ^ 2 * τ)) *
          ((-1 : ℂ) ^ p.2 * cexp (π * I * (p.2 : ℂ) ^ 2 * τ))
        = ((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) *
            (cexp (π * I * (p.1 : ℂ) ^ 2 * τ) * cexp (π * I * (p.2 : ℂ) ^ 2 * τ)) := by ring
      _ = _ := by rw [← 𝒩              ]; congr 2; ring
  rw [hsum3, hsum4, ← hA.tsum_add hB, hsum3_2, ← tsum_mul_left]
  let f : ℤ × ℤ → ℂ := fun p =>
    cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ) +
      (-1 : ℂ) ^ (p.1 + p.2) * cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ)
  let s : Set (ℤ × ℤ) := {p : ℤ × ℤ | Even (p.1 + p.2)}
  let e : ℤ × ℤ ≃ s :=
    { toFun := fun q => ⟨(q.1 + q.2, q.1 - q.2), ⟨q.1, by ring⟩⟩
      invFun := fun p => ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2)
      left_inv := fun ⟨a, b⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨x, y⟩, ⟨k, hk⟩⟩ => by apply Subtype.ext; ext <;> dsimp <;> omega }
  have hzero : ∀ p : ℤ × ℤ, p ∉ s → f p = 0 := by
    intro p hp
    obtain ⟨k, hk⟩ := 𝔛.mp                    hp
    simp only [f, hk, cexp_neg_one_zpow_odd]
    ring
  change ∑' p : ℤ × ℤ, f p = _
  rw [← tsum_subtype_eq_of_support_subset (s := s)
    (fun p hp => by by_contra h; exact hp (hzero p h))]
  rw [← Equiv.tsum_eq e (fun x : s => f x.1)]
  refine tsum_congr fun q => ?_
  have hev : (q.1 + q.2) + (q.1 - q.2) = 2 * q.1 := by ring
  have hsq : ((q.1 + q.2 : ℤ) : ℂ) ^ 2 + ((q.1 - q.2 : ℤ) : ℂ) ^ 2 =
      2 * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) := by push_cast; ring
  simp only [f, e, Equiv.coe_fn_mk, hev, cexp_neg_one_zpow_even, one_mul, hsq]
  ring

private lemma theta3_sq_sub_theta4_sq {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 τ ^ 2 - theta4 τ ^ 2 = 2 * theta2 (2 * τ) ^ 2 := by
  have h2τ : 0 < (2 * τ).im := by simp [hτ]
  have hs3 := theta3_term_summable hτ
  have hs4 := theta4_term_summable hτ
  have hs2_2 := theta2_term_summable h2τ
  have hprod3 := summable_prod_mul hs3 hs3
  have hprod4 := summable_prod_mul hs4 hs4
  have hprod2_2 := summable_prod_mul hs2_2 hs2_2
  have hsum3 : theta3 τ ^ 2 = ∑' p : ℤ × ℤ,
      cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ) := by
    rw [sq, theta3, jacobiTheta, hs3.tsum_mul_tsum hs3 hprod3]
    refine tsum_congr fun p => ?_
    rw [← 𝒩              ]; congr 1; ring
  have hsum4 : theta4 τ ^ 2 = ∑' p : ℤ × ℤ,
      (-1 : ℂ) ^ (p.1 + p.2) * cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ) := by
    rw [sq, theta4_eq_tsum, hs4.tsum_mul_tsum hs4 hprod4]
    refine tsum_congr fun p => ?_
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    calc ((-1 : ℂ) ^ p.1 * cexp (π * I * (p.1 : ℂ) ^ 2 * τ)) *
          ((-1 : ℂ) ^ p.2 * cexp (π * I * (p.2 : ℂ) ^ 2 * τ))
        = ((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) *
            (cexp (π * I * (p.1 : ℂ) ^ 2 * τ) * cexp (π * I * (p.2 : ℂ) ^ 2 * τ)) := by ring
      _ = _ := by rw [← 𝒩              ]; congr 2; ring
  have hsum2_2 : theta2 (2 * τ) ^ 2 = ∑' p : ℤ × ℤ,
      cexp (π * I * (2 * (((p.1 : ℂ) + 1 / 2) ^ 2 + ((p.2 : ℂ) + 1 / 2) ^ 2)) * τ) := by
    rw [sq, theta2_eq_tsum, hs2_2.tsum_mul_tsum hs2_2 hprod2_2]
    refine tsum_congr fun p => ?_
    rw [← 𝒩              ]; congr 1; ring
  have hA : Summable (fun p : ℤ × ℤ => cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ)) := by
    refine hprod3.congr fun p => ?_; rw [← 𝒩              ]; congr 1; ring
  have hB : Summable (fun p : ℤ × ℤ =>
      (-1 : ℂ) ^ (p.1 + p.2) * cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ)) := by
    refine hprod4.congr fun p => ?_
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    calc ((-1 : ℂ) ^ p.1 * cexp (π * I * (p.1 : ℂ) ^ 2 * τ)) *
          ((-1 : ℂ) ^ p.2 * cexp (π * I * (p.2 : ℂ) ^ 2 * τ))
        = ((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) *
            (cexp (π * I * (p.1 : ℂ) ^ 2 * τ) * cexp (π * I * (p.2 : ℂ) ^ 2 * τ)) := by ring
      _ = _ := by rw [← 𝒩              ]; congr 2; ring
  rw [hsum3, hsum4, ← hA.tsum_sub hB, hsum2_2, ← tsum_mul_left]
  let f : ℤ × ℤ → ℂ := fun p =>
    cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ) -
      (-1 : ℂ) ^ (p.1 + p.2) * cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ)
  let s : Set (ℤ × ℤ) := {p : ℤ × ℤ | Odd (p.1 + p.2)}
  let e : ℤ × ℤ ≃ s :=
    { toFun := fun q => ⟨(q.1 + q.2 + 1, q.1 - q.2), ⟨q.1, by ring⟩⟩
      invFun := fun p => ((p.1.1 + p.1.2 - 1) / 2, (p.1.1 - p.1.2 - 1) / 2)
      left_inv := fun ⟨a, b⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨x, y⟩, ⟨k, hk⟩⟩ => by apply Subtype.ext; ext <;> dsimp <;> omega }
  have hzero : ∀ p : ℤ × ℤ, p ∉ s → f p = 0 := by
    intro p hp
    obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hp
    have h2 : p.1 + p.2 = 2 * k := by omega
    simp only [f, h2, cexp_neg_one_zpow_even]
    ring
  change ∑' p : ℤ × ℤ, f p = _
  rw [← tsum_subtype_eq_of_support_subset (s := s)
    (fun p hp => by by_contra h; exact hp (hzero p h))]
  rw [← Equiv.tsum_eq e (fun x : s => f x.1)]
  refine tsum_congr fun q => ?_
  have hodd : (q.1 + q.2 + 1) + (q.1 - q.2) = 2 * q.1 + 1 := by ring
  have hsq : ((q.1 + q.2 + 1 : ℤ) : ℂ) ^ 2 + ((q.1 - q.2 : ℤ) : ℂ) ^ 2 =
      2 * (((q.1 : ℂ) + 1 / 2) ^ 2 + ((q.2 : ℂ) + 1 / 2) ^ 2) := by push_cast; ring
  simp only [f, e, Equiv.coe_fn_mk, hodd, cexp_neg_one_zpow_odd, hsq]
  ring

private lemma theta3_mul_theta4 {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 τ * theta4 τ = theta4 (2 * τ) ^ 2 := by
  have h2τ : 0 < (2 * τ).im := by simp [hτ]
  have hs3 := theta3_term_summable hτ
  have hs4 := theta4_term_summable hτ
  have hs4_2 := theta4_term_summable h2τ
  have hprod34 := summable_prod_mul hs3 hs4
  have hprod4_2 := summable_prod_mul hs4_2 hs4_2
  have hsum34 : theta3 τ * theta4 τ = ∑' p : ℤ × ℤ,
      (-1 : ℂ) ^ p.2 * cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ) := by
    rw [theta3, jacobiTheta, theta4_eq_tsum, hs3.tsum_mul_tsum hs4 hprod34]
    refine tsum_congr fun p => ?_
    calc cexp (π * I * (p.1 : ℂ) ^ 2 * τ) *
          ((-1 : ℂ) ^ p.2 * cexp (π * I * (p.2 : ℂ) ^ 2 * τ))
        = (-1 : ℂ) ^ p.2 *
            (cexp (π * I * (p.1 : ℂ) ^ 2 * τ) * cexp (π * I * (p.2 : ℂ) ^ 2 * τ)) := by ring
      _ = _ := by rw [← 𝒩              ]; congr 2; ring
  have hsum4_2 : theta4 (2 * τ) ^ 2 = ∑' p : ℤ × ℤ,
      (-1 : ℂ) ^ (p.1 + p.2) * cexp (π * I * (2 * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) * τ) := by
    rw [sq, theta4_eq_tsum, hs4_2.tsum_mul_tsum hs4_2 hprod4_2]
    refine tsum_congr fun p => ?_
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    calc ((-1 : ℂ) ^ p.1 * cexp (π * I * (p.1 : ℂ) ^ 2 * (2 * τ))) *
          ((-1 : ℂ) ^ p.2 * cexp (π * I * (p.2 : ℂ) ^ 2 * (2 * τ)))
        = ((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) *
            (cexp (π * I * (p.1 : ℂ) ^ 2 * (2 * τ)) * cexp (π * I * (p.2 : ℂ) ^ 2 * (2 * τ))) := by ring
      _ = _ := by rw [← 𝒩              ]; congr 2; ring
  let g : ℤ × ℤ → ℂ := fun p =>
    (-1 : ℂ) ^ p.2 * cexp (π * I * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) * τ)
  have hg : Summable g := by
    refine hprod34.congr fun p => ?_
    calc cexp (π * I * (p.1 : ℂ) ^ 2 * τ) *
          ((-1 : ℂ) ^ p.2 * cexp (π * I * (p.2 : ℂ) ^ 2 * τ))
        = (-1 : ℂ) ^ p.2 *
            (cexp (π * I * (p.1 : ℂ) ^ 2 * τ) * cexp (π * I * (p.2 : ℂ) ^ 2 * τ)) := by ring
      _ = _ := by rw [← 𝒩              ]; congr 2; ring
  let swapE : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodComm ℤ ℤ
  have hgswap : Summable (fun p => g (swapE p)) := hg.comp_injective swapE.injective
  have h2g : 2 * ∑' p, g p = ∑' p, (g p + g (swapE p)) := by
    rw [two_mul, hg.tsum_add hgswap, Equiv.tsum_eq swapE g]
  let s : Set (ℤ × ℤ) := {p : ℤ × ℤ | Even (p.1 + p.2)}
  have hodd_zero : ∀ p : ℤ × ℤ, p ∉ s → g p + g (swapE p) = 0 := by
    intro p hp
    obtain ⟨k, hk⟩ := 𝔛.mp                    hp
    have hpow : (-1 : ℂ) ^ p.1 = -((-1 : ℂ) ^ p.2) := by
      have h1 : (-1 : ℂ) ^ (p.1 + p.2) = -1 := by rw [hk, cexp_neg_one_zpow_odd]
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)] at h1
      have hsq : (-1 : ℂ) ^ p.2 * (-1 : ℂ) ^ p.2 = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, cexp_neg_one_zpow_even]
      calc (-1 : ℂ) ^ p.1 = (-1 : ℂ) ^ p.1 * ((-1 : ℂ) ^ p.2 * (-1 : ℂ) ^ p.2) := by rw [hsq, mul_one]
        _ = ((-1 : ℂ) ^ p.1 * (-1 : ℂ) ^ p.2) * (-1 : ℂ) ^ p.2 := by ring
        _ = -((-1 : ℂ) ^ p.2) := by rw [h1]; ring
    simp only [g, swapE, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hpow]
    have hcomm : (p.2 : ℂ) ^ 2 + (p.1 : ℂ) ^ 2 = (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := add_comm _ _
    rw [hcomm]; ring
  let e : ℤ × ℤ ≃ s :=
    { toFun := fun q => ⟨(q.1 + q.2, q.1 - q.2), ⟨q.1, by ring⟩⟩
      invFun := fun p => ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2)
      left_inv := fun ⟨a, b⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨x, y⟩, ⟨k, hk⟩⟩ => by apply Subtype.ext; ext <;> dsimp <;> omega }
  have hhalf : ∑' p, g p = ∑' q : ℤ × ℤ,
      (-1 : ℂ) ^ (q.1 + q.2) * cexp (π * I * (2 * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2)) * τ) := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    rw [h2g, ← tsum_mul_left]
    rw [← tsum_subtype_eq_of_support_subset (s := s)
      (fun p hp => by by_contra h; exact hp (hodd_zero p h))]
    rw [← Equiv.tsum_eq e (fun x : s => g x.1 + g (swapE x.1))]
    refine tsum_congr fun q => ?_
    have hpow : (-1 : ℂ) ^ (q.1 - q.2) = (-1 : ℂ) ^ (q.1 + q.2) := by
      have : q.1 + q.2 = (q.1 - q.2) + 2 * q.2 := by ring
      rw [this, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), cexp_neg_one_zpow_even, mul_one]
    have hsq : ((q.1 + q.2 : ℤ) : ℂ) ^ 2 + ((q.1 - q.2 : ℤ) : ℂ) ^ 2 =
        2 * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) := by push_cast; ring
    have hsq' : ((q.1 - q.2 : ℤ) : ℂ) ^ 2 + ((q.1 + q.2 : ℤ) : ℂ) ^ 2 =
        2 * ((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2) := by push_cast; ring
    simp only [g, swapE, e, Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      hpow, hsq, hsq']
    ring
  rw [hsum34, hsum4_2]
  exact hhalf

private lemma theta3_pow_four_eq {τ : ℂ} (hτ : 0 < τ.im) :
    theta3 τ ^ 4 = theta4 τ ^ 4 + theta2 τ ^ 4 := by
  have hhalf : 0 < (τ / 2).im := by simp [hτ]
  have h1 := theta3_sq_add_theta4_sq hhalf
  have h2 := theta3_sq_sub_theta4_sq hhalf
  have h3 := theta3_mul_theta4 hhalf
  have h2half : 2 * (τ / 2) = τ := by ring
  rw [h2half] at h1 h2 h3
  linear_combination (theta3 (τ / 2) ^ 2 + theta4 (τ / 2) ^ 2 + 2 * theta3 τ ^ 2) * (-h1 / 4) +
    (theta3 (τ / 2) ^ 2 - theta4 (τ / 2) ^ 2 + 2 * theta2 τ ^ 2) * (h2 / 4) +
    (theta3 (τ / 2) * theta4 (τ / 2) + theta4 τ ^ 2) * h3

/- ### Part 2: Modular Transformations and `E₄ = (θ₂⁸ + θ₃⁸ + θ₄⁸) / 2` -/

private lemma theta3_add_one (τ : ℂ) : theta3 (τ + 1) = theta4 τ := rfl

private lemma theta4_add_one (τ : ℂ) : theta4 (τ + 1) = theta3 τ := by
  unfold theta4 theta3
  rw [show τ + 1 + 1 = 2 + τ by ring]
  exact jacobiTheta_two_add τ

private lemma theta2_add_one {τ : ℂ} :
    theta2 (τ + 1) = cexp (π * I / 4) * theta2 τ := by
  rw [theta2_eq_tsum, theta2_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← 𝒩              ]
  have h2 : ∃ k : ℤ, n ^ 2 + n = 2 * k := by
    rcases 𝔲               n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨2 * m ^ 2 + m, by ring⟩
    · exact ⟨2 * m ^ 2 + 3 * m + 1, by ring⟩
  obtain ⟨k, hk⟩ := h2
  have hcast : (n : ℂ) ^ 2 + (n : ℂ) = 2 * (k : ℂ) := by exact_mod_cast hk
  have harg : π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) =
      (π * I / 4 + π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) + (k : ℂ) * (2 * π * I) := by
    have : ((n : ℂ) + 1 / 2) ^ 2 = ((n : ℂ) ^ 2 + (n : ℂ)) + 1 / 4 := by ring
    rw [this, hcast]; ring
  rw [harg, 𝒩              , 𝓵                               , mul_one]

private lemma theta2_add_one_pow_eight (τ : ℂ) : theta2 (τ + 1) ^ 8 = theta2 τ ^ 8 := by
  rw [theta2_add_one, mul_pow, ← 𝓗                  ]
  have h8 : (8 : ℕ) * (π * I / 4) = 2 * π * I := by push_cast; ring
  rw [h8, 𝔂                       , one_mul]

private lemma cpow_half_pow_eight {w : ℂ} (hw : w ≠ 0) :
    (w ^ (1 / 2 : ℂ)) ^ 8 = w ^ 4 := by
  have h2 : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
    rw [sq, ← 𝕣                _ _ hw]
    norm_num
  calc (w ^ (1 / 2 : ℂ)) ^ 8 = ((w ^ (1 / 2 : ℂ)) ^ 2) ^ 4 := by ring
    _ = w ^ 4 := by rw [h2]

private lemma theta3_S_smul (τ : ℍ) :
    theta3 (ModularGroup.S • τ : ℍ) = (-I * τ) ^ (1 / 2 : ℂ) * theta3 τ :=
  jacobiTheta_S_smul τ

private lemma theta4_S_smul (τ : ℍ) :
    theta4 (ModularGroup.S • τ : ℍ) = (-I * τ) ^ (1 / 2 : ℂ) * theta2 τ := by
  have hτ_ne : (τ : ℂ) ≠ 0 := ne_of_apply_ne im (zero_im.symm ▸ ne_of_gt τ.2)
  have h1 : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ_ne)
  have hfe := jacobiTheta₂_functional_equation ((τ : ℂ) / 2) (τ : ℂ)
  have hdiv : ((τ : ℂ) / 2) / (τ : ℂ) = 1 / 2 := by field_simp [hτ_ne]
  have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  rw [hdiv, ← hScoe, ← theta4_eq_jacobiTheta₂] at hfe
  have hexp : cexp (π * I * (τ : ℂ) / 4) * cexp (-π * I * ((τ : ℂ) / 2) ^ 2 / (τ : ℂ)) = 1 := by
    rw [← 𝒩              ]
    have h0 : π * I * (τ : ℂ) / 4 + -π * I * ((τ : ℂ) / 2) ^ 2 / (τ : ℂ) = 0 := by
      field_simp [hτ_ne]; ring
    rw [h0, 𝕢               ]
  unfold theta2
  rw [hfe]
  calc theta4 (ModularGroup.S • τ : ℍ)
      = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          (1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
            (cexp (π * I * (τ : ℂ) / 4) * cexp (-π * I * ((τ : ℂ) / 2) ^ 2 / (τ : ℂ))) *
            theta4 (ModularGroup.S • τ : ℍ)) := by
        rw [hexp, mul_one, ← mul_assoc, mul_one_div_cancel h1, one_mul]
    _ = _ := by ring

private lemma theta2_S_smul (τ : ℍ) :
    theta2 (ModularGroup.S • τ : ℍ) = (-I * τ) ^ (1 / 2 : ℂ) * theta4 τ := by
  have hτ_ne : (τ : ℂ) ≠ 0 := ne_of_apply_ne im (zero_im.symm ▸ ne_of_gt τ.2)
  have hfe := jacobiTheta₂_functional_equation (1 / 2) (τ : ℂ)
  have hScoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  have h1 : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ_ne)
  have harg : (1 / 2 : ℂ) / (τ : ℂ) = -((ModularGroup.S • τ : ℍ) : ℂ) / 2 := by
    rw [hScoe]; ring
  have hneg : jacobiTheta₂ (-((ModularGroup.S • τ : ℍ) : ℂ) / 2) (ModularGroup.S • τ : ℍ) =
      jacobiTheta₂ (((ModularGroup.S • τ : ℍ) : ℂ) / 2) (ModularGroup.S • τ : ℍ) := by
    unfold jacobiTheta₂
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun n => ?_
    unfold jacobiTheta₂_term
    simp only [Equiv.neg_apply, Int.cast_neg]
    congr 1; ring
  rw [← theta4_eq_jacobiTheta₂, ← hScoe, harg, hneg] at hfe
  have hexp : -π * I * (1 / 2 : ℂ) ^ 2 / (τ : ℂ) = π * I * ((ModularGroup.S • τ : ℍ) : ℂ) / 4 := by
    rw [hScoe]; ring
  rw [hexp] at hfe
  unfold theta2
  calc cexp (π * I * ((ModularGroup.S • τ : ℍ) : ℂ) / 4) *
        jacobiTheta₂ (((ModularGroup.S • τ : ℍ) : ℂ) / 2) (ModularGroup.S • τ : ℍ)
      = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          (1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
            cexp (π * I * ((ModularGroup.S • τ : ℍ) : ℂ) / 4) *
            jacobiTheta₂ (((ModularGroup.S • τ : ℍ) : ℂ) / 2) (ModularGroup.S • τ : ℍ)) := by
        rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel h1, one_mul]
    _ = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta4 τ := by rw [← hfe]

private noncomputable def thetaE4Fun (τ : ℍ) : ℂ :=
  (theta2 τ ^ 8 + theta3 τ ^ 8 + theta4 τ ^ 8) / 2

private lemma thetaE4Fun_slash_S : thetaE4Fun ∣[(4 : ℤ)] S = thetaE4Fun := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  have hτ_ne : (τ : ℂ) ≠ 0 := ne_of_apply_ne im (zero_im.symm ▸ ne_of_gt τ.2)
  have hIτ_ne : (-I * (τ : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ_ne
  have hpow : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 8 = (τ : ℂ) ^ 4 := by
    rw [cpow_half_pow_eight hIτ_ne, mul_pow]
    have : (-I) ^ 4 = (1 : ℂ) := by
      rw [show (-I) ^ 4 = ((-I) ^ 2) ^ 2 by ring]
      simp [I_sq]
    rw [this, one_mul]
  have hden : UpperHalfPlane.denom S τ = (τ : ℂ) := by
    simpa [UpperHalfPlane.denom, ModularGroup.S] using ModularGroup.denom_S τ
  simp only [thetaE4Fun, theta2_S_smul, theta3_S_smul, theta4_S_smul, mul_pow, hpow,
    hden, zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]
  have hτ4 : (τ : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hτ_ne
  field_simp [hτ4]
  ring

private lemma thetaE4Fun_slash_T : thetaE4Fun ∣[(4 : ℤ)] T = thetaE4Fun := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  have hTcoe : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    push_cast; ring
  have hden : UpperHalfPlane.denom T τ = 1 := by
    rw [show UpperHalfPlane.denom T τ = (T 1 0 : ℂ) * (τ : ℂ) + (T 1 1 : ℂ) from
      ModularGroup.denom_apply (g := T) (z := τ)]
    simp [ModularGroup.T]
  simp only [thetaE4Fun, hTcoe, theta2_add_one_pow_eight, theta3_add_one, theta4_add_one, hden,
    one_zpow, mul_one]
  ring

private lemma theta2_norm_le {τ : ℂ} (hτ : 1 ≤ τ.im) :
    ‖theta2 τ‖ ≤ 2 * rexp (-π * τ.im / 4) / (1 - rexp (-π * τ.im)) := by
  rw [theta2_eq_tsum]
  have hτpos : 0 < τ.im := by linarith
  have hq_lt : rexp (-π * τ.im) < 1 :=
    𝒻.mpr                   (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hτpos)
  have hterm : ∀ n : ℤ,
      ‖cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖ ≤
        rexp (-π * τ.im / 4) * rexp (-π * τ.im) ^ (if 0 ≤ n then n.natAbs else n.natAbs - 1) := by
    intro n
    rw [𝓁               ]
    have hre : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ).re = -π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 := by
      have : π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ = ((π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * (I * τ) := by
        push_cast; ring
      rw [this, 𝓏                    , 𝕦               ]
      ring
    rw [hre]
    set k : ℕ := if 0 ≤ n then n.natAbs else n.natAbs - 1
    have hsq_ge : (k : ℝ) + 1 / 4 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
      by_cases hn : 0 ≤ n
      · have hk : k = n.natAbs := if_pos hn
        have hnc : (n : ℝ) = (k : ℝ) := by
          have hz : n = (k : ℤ) := by omega
          exact_mod_cast hz
        rw [hnc]; nlinarith
      · have hk : k = n.natAbs - 1 := if_neg hn
        have hn1 : n ≤ -1 := by omega
        have hnc : (n : ℝ) = -((k : ℝ) + 1) := by
          have hz : -n = (k : ℤ) + 1 := by omega
          have hzr : ((-n : ℤ) : ℝ) = (((k : ℤ) + 1 : ℤ) : ℝ) := congrArg Int.cast hz
          push_cast at hzr; linarith
        rw [hnc]; nlinarith
    have hle_exp : -π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 ≤ -π * τ.im / 4 + (k : ℝ) * (-π * τ.im) := by
      have hpiτ : 0 < π * τ.im := mul_pos pi_pos hτpos
      nlinarith
    calc rexp (-π * τ.im * ((n : ℝ) + 1 / 2) ^ 2)
        ≤ rexp (-π * τ.im / 4 + (k : ℝ) * (-π * τ.im)) := 𝔁.mpr               hle_exp
      _ = rexp (-π * τ.im / 4) * rexp (-π * τ.im) ^ k := by
          rw [𝖁           , 𝖀               ]
  have hsum_nat : HasSum (fun m : ℕ => rexp (-π * τ.im / 4) * rexp (-π * τ.im) ^ m)
      (rexp (-π * τ.im / 4) / (1 - rexp (-π * τ.im))) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (𝓇            _).le hq_lt).mul_left _
  have hsum_int : HasSum
      (fun n : ℤ => rexp (-π * τ.im / 4) * rexp (-π * τ.im) ^ (if 0 ≤ n then n.natAbs else n.natAbs - 1))
      (2 * (rexp (-π * τ.im / 4) / (1 - rexp (-π * τ.im)))) := by
    let e : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := fun s => Sum.elim (fun m : ℕ => (m : ℤ)) (fun m : ℕ => -((m : ℤ) + 1)) s
        invFun := fun n => if 0 ≤ n then Sum.inl n.natAbs else Sum.inr (n.natAbs - 1)
        left_inv := fun s => by
          cases s with
          | inl m => simp
          | inr m =>
            have hneg : ¬ (0 : ℤ) ≤ -((m : ℤ) + 1) := by omega
            have habs : (-((m : ℤ) + 1)).natAbs - 1 = m := by omega
            dsimp
            rw [if_neg hneg, habs]
        right_inv := fun n => by
          dsimp
          by_cases h : 0 ≤ n
          · simp [h, Int.natAbs_of_nonneg h]
          · simp only [h, ↓reduceIte, Sum.elim_inr]
            omega }
    rw [← Equiv.hasSum_iff e]
    have hcomp : (fun s : ℕ ⊕ ℕ => rexp (-π * τ.im / 4) *
        rexp (-π * τ.im) ^ (if 0 ≤ e s then (e s).natAbs else (e s).natAbs - 1)) =
        Sum.elim (fun m : ℕ => rexp (-π * τ.im / 4) * rexp (-π * τ.im) ^ m)
          (fun m : ℕ => rexp (-π * τ.im / 4) * rexp (-π * τ.im) ^ m) := by
      ext s; cases s with
      | inl m =>
        have hpos : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
        simp [e, hpos]
      | inr m =>
        have hneg : ¬ (0 : ℤ) ≤ -((m : ℤ) + 1) := by omega
        have habs : (-((m : ℤ) + 1)).natAbs - 1 = m := by omega
        change (rexp (-π * τ.im / 4) *
            rexp (-π * τ.im) ^ (if (0 : ℤ) ≤ -((m : ℤ) + 1) then (-((m : ℤ) + 1)).natAbs else (-((m : ℤ) + 1)).natAbs - 1)) = _
        rw [if_neg hneg, habs]; rfl
    change HasSum (fun s : ℕ ⊕ ℕ => rexp (-π * τ.im / 4) *
        rexp (-π * τ.im) ^ (if 0 ≤ e s then (e s).natAbs else (e s).natAbs - 1)) _
    rw [hcomp, two_mul]
    exact hsum_nat.sum hsum_nat
  have hs_norm : Summable (fun n : ℤ => ‖cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖) :=
    hsum_int.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖
      ≤ ∑' n : ℤ, ‖cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' n : ℤ, rexp (-π * τ.im / 4) *
          rexp (-π * τ.im) ^ (if 0 ≤ n then n.natAbs else n.natAbs - 1) :=
        hs_norm.tsum_le_tsum hterm hsum_int.summable
    _ = 2 * rexp (-π * τ.im / 4) / (1 - rexp (-π * τ.im)) := by
        rw [hsum_int.tsum_eq]; ring

private lemma differentiableAt_theta3 {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ theta3 τ :=
  differentiableAt_jacobiTheta hτ

private lemma differentiableAt_theta4 {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ theta4 τ := by
  have h1 : 0 < (τ + 1).im := by simpa using hτ
  exact (differentiableAt_jacobiTheta h1).comp τ ((differentiableAt_id).add (differentiableAt_const 1))

private lemma differentiableAt_theta2 {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ theta2 τ := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => cexp (π * I * z / 4)) τ :=
    (((differentiableAt_id.const_mul (π * I)).div_const 4).cexp)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ (z / 2) z) τ := by
    have hpair : DifferentiableAt ℂ (fun z : ℂ => (z / 2, z)) τ :=
      (differentiableAt_id.div_const 2).prodMk differentiableAt_id
    have hf : DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) (τ / 2, τ) :=
      (hasFDerivAt_jacobiTheta₂ (τ / 2) hτ).differentiableAt
    exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
      (f := fun z : ℂ => (z / 2, z)) τ hf hpair
  exact h1.mul h2

private lemma thetaE4Fun_tendsto_one :
    Tendsto thetaE4Fun UpperHalfPlane.atImInfty (𝓝 1) := by
  have him_top : Tendsto (fun τ : ℍ => (τ : ℂ).im) UpperHalfPlane.atImInfty atTop :=
    𝕳                   
  have h3 : Tendsto (fun τ : ℍ => theta3 τ) UpperHalfPlane.atImInfty (𝓝 1) := by
    have hsub : Tendsto (fun τ : ℍ => theta3 τ - 1) UpperHalfPlane.atImInfty (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ => 2 / (1 - rexp (-π * y)) * rexp (-π * y)) atTop (𝓝 0) := by
        have hexp : Tendsto (fun y : ℝ => rexp (-π * y)) atTop (𝓝 0) :=
          𝒷.comp                     
            (𝒳                                     (neg_lt_zero.mpr pi_pos) tendsto_id)
        simpa using ((tendsto_const_nhds.div ((tendsto_const_nhds.sub hexp)) (by norm_num)).mul hexp)
      have h0H := h0.comp him_top
      rw [Metric.tendsto_nhds] at h0H ⊢
      intro ε hε
      have hev1 : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, (1 : ℝ) ≤ (τ : ℂ).im :=
        him_top.eventually (𝒿                          (1 : ℝ))
      filter_upwards [hev1, h0H ε hε] with τ hτ1 hτ2
      dsimp [𝒦                ] at hτ2
      rw [𝓨           , sub_zero, abs_of_nonneg] at hτ2
      · rw [dist_zero_right]
        exact (norm_jacobiTheta_sub_one_le (by linarith : 0 < (τ : ℂ).im)).trans_lt hτ2
      · have hq : rexp (-π * (τ : ℂ).im) < 1 :=
          𝒻.mpr                   (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) τ.2)
        have h1q : 0 < 1 - rexp (-π * (τ : ℂ).im) := sub_pos.mpr hq
        positivity
    simpa using hsub.add (tendsto_const_nhds (x := (1 : ℂ)))
  have h4 : Tendsto (fun τ : ℍ => theta4 τ) UpperHalfPlane.atImInfty (𝓝 1) := by
    have hsub : Tendsto (fun τ : ℍ => theta4 τ - 1) UpperHalfPlane.atImInfty (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ => 2 / (1 - rexp (-π * y)) * rexp (-π * y)) atTop (𝓝 0) := by
        have hexp : Tendsto (fun y : ℝ => rexp (-π * y)) atTop (𝓝 0) :=
          𝒷.comp                     
            (𝒳                                     (neg_lt_zero.mpr pi_pos) tendsto_id)
        simpa using ((tendsto_const_nhds.div ((tendsto_const_nhds.sub hexp)) (by norm_num)).mul hexp)
      have h0H := h0.comp him_top
      rw [Metric.tendsto_nhds] at h0H ⊢
      intro ε hε
      have hev1 : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, (1 : ℝ) ≤ (τ : ℂ).im :=
        him_top.eventually (𝒿                          (1 : ℝ))
      filter_upwards [hev1, h0H ε hε] with τ hτ1 hτ2
      dsimp [𝒦                ] at hτ2
      rw [𝓨           , sub_zero, abs_of_nonneg] at hτ2
      · rw [dist_zero_right]
        have him : ((τ : ℂ) + 1).im = (τ : ℂ).im := by simp
        have hb := norm_jacobiTheta_sub_one_le (τ := (τ : ℂ) + 1) (by rw [him]; linarith)
        rw [him] at hb
        exact hb.trans_lt hτ2
      · have hq : rexp (-π * (τ : ℂ).im) < 1 :=
          𝒻.mpr                   (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) τ.2)
        have h1q : 0 < 1 - rexp (-π * (τ : ℂ).im) := sub_pos.mpr hq
        positivity
    simpa using hsub.add (tendsto_const_nhds (x := (1 : ℂ)))
  have h2 : Tendsto (fun τ : ℍ => theta2 τ) UpperHalfPlane.atImInfty (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ => 2 * rexp (-π * y / 4) / (1 - rexp (-π * y))) atTop (𝓝 0) := by
      have hexp1 : Tendsto (fun y : ℝ => rexp (-π * y)) atTop (𝓝 0) :=
        𝒷.comp                     
          (𝒳                                     (neg_lt_zero.mpr pi_pos) tendsto_id)
      have hexp4 : Tendsto (fun y : ℝ => rexp (-π * y / 4)) atTop (𝓝 0) := by
        have hfn : (fun y : ℝ => rexp (-π * y / 4)) = (fun y : ℝ => rexp ((-π / 4) * y)) := by
          ext y; congr 1; ring
        rw [hfn]
        exact 𝒷.comp                     
          (𝒳                                     (by linarith [pi_pos]) tendsto_id)
      have hdiv := ((tendsto_const_nhds (x := (2 : ℝ))).mul hexp4).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp1) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      simpa [Pi.div_def] using hdiv
    have h0H := h0.comp him_top
    rw [Metric.tendsto_nhds] at h0H ⊢
    intro ε hε
    have hev1 : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, (1 : ℝ) ≤ (τ : ℂ).im :=
      him_top.eventually (𝒿                          (1 : ℝ))
    filter_upwards [hev1, h0H ε hε] with τ hτ1 hτ2
    dsimp [𝒦                ] at hτ2
    rw [𝓨           , sub_zero, abs_of_nonneg] at hτ2
    · rw [dist_zero_right]
      exact (theta2_norm_le hτ1).trans_lt hτ2
    · have hq : rexp (-π * (τ : ℂ).im) < 1 :=
        𝒻.mpr                   (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) τ.2)
      have h1q : 0 < 1 - rexp (-π * (τ : ℂ).im) := sub_pos.mpr hq
      positivity
  have hcomb := (((h2.pow 8).add (h3.pow 8)).add (h4.pow 8)).div_const 2
  show Tendsto (fun a : ℍ => (theta2 a ^ 8 + theta3 a ^ 8 + theta4 a ^ 8) / 2)
    UpperHalfPlane.atImInfty (𝓝 1)
  convert hcomb using 1
  norm_num

private noncomputable def thetaE4MF : ModularForm 𝒮ℒ 4 where
  toFun := thetaE4Fun
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact SlashInvariantForm.slash_action_generators_SL2Z thetaE4Fun_slash_S thetaE4Fun_slash_T γ
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro τ hτ
    have hdiff : DifferentiableAt ℂ (fun z : ℂ => (theta2 z ^ 8 + theta3 z ^ 8 + theta4 z ^ 8) / 2) τ :=
      ((((differentiableAt_theta2 hτ).pow 8).add ((differentiableAt_theta3 hτ).pow 8)).add
        ((differentiableAt_theta4 hτ).pow 8)).div_const 2
    refine (hdiff.differentiableWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      simp [thetaE4Fun, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    · simp [thetaE4Fun, UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hinv : thetaE4Fun ∣[(4 : ℤ)] γ = thetaE4Fun :=
      SlashInvariantForm.slash_action_generators_SL2Z thetaE4Fun_slash_S thetaE4Fun_slash_T γ
    rw [hinv]
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, ‖thetaE4Fun τ‖ ≤ 2 := by
      have h1 := Metric.tendsto_nhds.mp thetaE4Fun_tendsto_one 1 one_pos
      filter_upwards [h1] with τ hτ
      have htri : ‖thetaE4Fun τ‖ - ‖(1 : ℂ)‖ ≤ ‖thetaE4Fun τ - 1‖ := norm_sub_norm_le _ _
      rw [dist_eq_norm] at hτ
      simp only [norm_one] at htri
      linarith
    rw [UpperHalfPlane.atImInfty, 𝕵                      ] at hev
    obtain ⟨A, hA⟩ := 𝕶.mp                       hev
    exact ⟨2, A, fun z hz => hA z.im hz z rfl⟩

private lemma E4_tendsto_one :
    Tendsto (fun τ : ℍ => ModularForm.E₄ τ) UpperHalfPlane.atImInfty (𝓝 1) := by
  have hper : Function.Periodic (ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL
  have hanal : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ModularForm.E₄) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper
      (ModularFormClass.holo ModularForm.E₄) (ModularFormClass.bdd_at_infty ModularForm.E₄)
  have h0 : UpperHalfPlane.cuspFunction 1 ModularForm.E₄ 0 = 1 := by
    have hq := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    have hc : (PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)) =
        UpperHalfPlane.cuspFunction 1 ModularForm.E₄ 0 := by
      rw [UpperHalfPlane.qExpansion_coeff]
      simp
    rw [← hc]
    exact hq
  have hlim : Tendsto (UpperHalfPlane.cuspFunction 1 ModularForm.E₄ ∘
      fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) UpperHalfPlane.atImInfty (𝓝 1) := by
    simpa [h0] using hanal.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  refine hlim.congr fun τ => ?_
  simpa using UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper

private lemma E4_eq_theta (τ : ℍ) :
    ModularForm.E₄ τ = (theta2 τ ^ 8 + theta3 τ ^ 8 + theta4 τ ^ 8) / 2 := by
  have hE4_ne : (ModularForm.E₄ : ModularForm 𝒮ℒ 4) ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = 0 := by
      have ht := E4_tendsto_one
      have ht0 : Tendsto (fun τ : ℍ => ModularForm.E₄ τ) UpperHalfPlane.atImInfty (𝓝 0) := by
        simp [h0]
      exact tendsto_nhds_unique ht ht0
    exact one_ne_zero h1
  have hrank : Module.finrank ℂ (ModularForm 𝒮ℒ 4) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_four_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ModularForm.E₄ hE4_ne).mp hrank thetaE4MF
  have hc1 : c = 1 := by
    have h1 : Tendsto (fun z : ℍ => (c • ModularForm.E₄ : ModularForm 𝒮ℒ 4) z)
        UpperHalfPlane.atImInfty (𝓝 c) := by
      simpa using E4_tendsto_one.const_mul c
    have h2 : Tendsto (fun z : ℍ => thetaE4MF z) UpperHalfPlane.atImInfty (𝓝 1) :=
      thetaE4Fun_tendsto_one
    rw [hc] at h1
    exact tendsto_nhds_unique h1 h2
  have heq : ModularForm.E₄ = thetaE4MF := by simpa [hc1] using hc
  exact congrArg (fun f : ModularForm 𝒮ℒ 4 => f τ) heq

private lemma E4_eq_duplication (w : ℍ) :
    let l := theta3 (4 * (w : ℂ)) ^ 2
    let m := theta2 (4 * (w : ℂ)) ^ 2
    ModularForm.E₄ w = l ^ 4 + 60 * l ^ 3 * m + 134 * l ^ 2 * m ^ 2 + 60 * l * m ^ 3 + m ^ 4 := by
  have hw : 0 < (w : ℂ).im := w.2
  have h2w : 0 < (2 * (w : ℂ)).im := by simp; exact w.2
  have h4w : 0 < (4 * (w : ℂ)).im := by simp; exact w.2
  have h1 := theta3_sq_add_theta4_sq hw
  have h2 := theta3_sq_sub_theta4_sq hw
  have h3 := theta3_pow_four_eq hw
  have h4 := theta3_sq_add_theta4_sq h2w
  have h5 := theta3_sq_sub_theta4_sq h2w
  have h6 := theta3_pow_four_eq h2w
  have h22 : 2 * (2 * (w : ℂ)) = 4 * (w : ℂ) := by ring
  rw [h22] at h4 h5
  set A := theta3 (2 * (w : ℂ)) ^ 2
  set B := theta2 (2 * (w : ℂ)) ^ 2
  set l := theta3 (4 * (w : ℂ)) ^ 2
  set m := theta2 (4 * (w : ℂ)) ^ 2
  have hE := E4_eq_theta w
  have ht3sq : theta3 (w : ℂ) ^ 2 = A + B := by linear_combination (h1 + h2) / 2
  have ht4sq : theta4 (w : ℂ) ^ 2 = A - B := by linear_combination (h1 - h2) / 2
  have ht2p4 : theta2 (w : ℂ) ^ 4 = 4 * A * B := by
    have : theta3 (w : ℂ) ^ 4 - theta4 (w : ℂ) ^ 4 = theta2 (w : ℂ) ^ 4 := by linear_combination h3
    calc theta2 (w : ℂ) ^ 4 = (theta3 (w : ℂ) ^ 2) ^ 2 - (theta4 (w : ℂ) ^ 2) ^ 2 := by
          linear_combination -this
      _ = (A + B) ^ 2 - (A - B) ^ 2 := by rw [ht3sq, ht4sq]
      _ = 4 * A * B := by ring
  have hstep1 : (theta2 (w : ℂ) ^ 8 + theta3 (w : ℂ) ^ 8 + theta4 (w : ℂ) ^ 8) / 2 =
      A ^ 4 + 14 * A ^ 2 * B ^ 2 + B ^ 4 := by
    have h8_2 : theta2 (w : ℂ) ^ 8 = (4 * A * B) ^ 2 := by
      rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, ht2p4]
    have h8_3 : theta3 (w : ℂ) ^ 8 = (A + B) ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, ht3sq]
    have h8_4 : theta4 (w : ℂ) ^ 8 = (A - B) ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, ht4sq]
    rw [h8_2, h8_3, h8_4]; ring
  have hAeq : A = l + m := by linear_combination (h4 + h5) / 2
  have hB2eq : B ^ 2 = 4 * l * m := by
    have h4sq : theta4 (2 * (w : ℂ)) ^ 2 = l - m := by linear_combination (h4 - h5) / 2
    have hB2 : B ^ 2 = A ^ 2 - (theta4 (2 * (w : ℂ)) ^ 2) ^ 2 := by
      change (theta2 (2 * (w : ℂ)) ^ 2) ^ 2 = (theta3 (2 * (w : ℂ)) ^ 2) ^ 2 - _
      linear_combination -h6
    rw [hB2, hAeq, h4sq]; ring
  rw [hE, hstep1, hAeq, show B ^ 4 = (B ^ 2) ^ 2 by ring, hB2eq]
  ring

/-
### Part 2b: Values on the positive imaginary axis, cusp limit, and `Im E₄(p)`
-/

private lemma theta3_pure_imag_eq_tsum {u : ℝ} :
    theta3 (I * (u : ℂ)) = ((∑' n : ℤ, rexp (-π * u * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [theta3, jacobiTheta, 𝓮                  ]
  refine tsum_congr fun n => ?_
  rw [𝔒                 ]
  congr 1
  push_cast
  have hI2 : I * I = (-1 : ℂ) := I_mul_I
  calc π * I * (n : ℂ) ^ 2 * (I * (u : ℂ))
      = (I * I) * (π * (u : ℂ) * (n : ℂ) ^ 2) := by ring
    _ = -((π : ℂ) * (u : ℂ) * (n : ℂ) ^ 2) := by rw [hI2]; ring
    _ = -(π : ℂ) * (u : ℂ) * (n : ℂ) ^ 2 := by ring

private lemma theta3_pure_imag_im {u : ℝ} : (theta3 (I * (u : ℂ))).im = 0 := by
  rw [theta3_pure_imag_eq_tsum, 𝓉                ]

private lemma theta3_pure_imag_re_pos {u : ℝ} (hu : 0 < u) : 1 < (theta3 (I * (u : ℂ))).re := by
  rw [theta3_pure_imag_eq_tsum, 𝒾                ]
  have hs : Summable fun n : ℤ => rexp (-π * u * (n : ℝ) ^ 2) := by
    have hτ : 0 < (I * (u : ℂ)).im := by simp [hu]
    have hsc := (theta3_term_summable hτ).norm
    refine hsc.congr fun n => ?_
    rw [𝓁               ]
    congr 1
    have : π * I * (n : ℂ) ^ 2 * (I * (u : ℂ)) = (((-π * u * (n : ℝ) ^ 2 : ℝ) : ℂ)) := by
      push_cast; linear_combination (π : ℂ) * (n : ℂ) ^ 2 * (u : ℂ) * I_mul_I
    rw [this, 𝒾                ]
  have hsub : ∑ n ∈ ({0, 1} : Finset ℤ), rexp (-π * u * (n : ℝ) ^ 2) ≤
      ∑' n : ℤ, rexp (-π * u * (n : ℝ) ^ 2) :=
    hs.sum_le_tsum ({0, 1} : Finset ℤ) (fun n _ => (𝓇            _).le)
  have h1 : (1 : ℝ) < ∑ n ∈ ({0, 1} : Finset ℤ), rexp (-π * u * (n : ℝ) ^ 2) := by
    simp only [𝕪               (by decide : (0 : ℤ) ≠ 1)]
    have hexp : 0 < rexp (-(π * u)) := 𝓇            _
    norm_num
    linarith
  linarith

private lemma theta2_pure_imag_eq_tsum {u : ℝ} :
    theta2 (I * (u : ℂ)) = ((∑' n : ℤ, rexp (-π * u * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
  rw [theta2_eq_tsum, 𝓮                  ]
  refine tsum_congr fun n => ?_
  rw [𝔒                 ]
  congr 1
  push_cast
  linear_combination (π : ℂ) * ((n : ℂ) + 1 / 2) ^ 2 * (u : ℂ) * I_mul_I

private lemma theta2_pure_imag_im {u : ℝ} : (theta2 (I * (u : ℂ))).im = 0 := by
  rw [theta2_pure_imag_eq_tsum, 𝓉                ]

private lemma theta2_pure_imag_re_pos {u : ℝ} (hu : 0 < u) : 0 < (theta2 (I * (u : ℂ))).re := by
  rw [theta2_pure_imag_eq_tsum, 𝒾                ]
  have hs : Summable fun n : ℤ => rexp (-π * u * ((n : ℝ) + 1 / 2) ^ 2) := by
    have hτ : 0 < (I * (u : ℂ)).im := by simp [hu]
    have hsc := (theta2_term_summable hτ).norm
    refine hsc.congr fun n => ?_
    rw [𝓁               ]
    congr 1
    have : π * I * ((n : ℂ) + 1 / 2) ^ 2 * (I * (u : ℂ)) =
        (((-π * u * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ)) := by
      push_cast; linear_combination (π : ℂ) * ((n : ℂ) + 1 / 2) ^ 2 * (u : ℂ) * I_mul_I
    rw [this, 𝒾                ]
  have hsub : rexp (-π * u * ((0 : ℤ) + 1 / 2 : ℝ) ^ 2) ≤
      ∑' n : ℤ, rexp (-π * u * ((n : ℝ) + 1 / 2) ^ 2) :=
    hs.le_tsum (0 : ℤ) (fun n _ => (𝓇            _).le)
  exact (𝓇            _).trans_le hsub

private lemma neg_I_mul_I_mul_ofReal_cpow_half {u : ℝ} (hu : 0 < u) :
    (-I * (I * (u : ℂ))) ^ (1 / 2 : ℂ) = (𝒜         u : ℂ) := by
  have h1 : -I * (I * (u : ℂ)) = (u : ℂ) := by
    calc -I * (I * (u : ℂ)) = -(I * I) * (u : ℂ) := by ring
      _ = (u : ℂ) := by rw [I_mul_I]; ring
  rw [h1, 𝓌                , 𝕙                   hu.le]
  norm_num

private lemma theta3_pure_imag_inv {u : ℝ} (hu : 0 < u) :
    theta3 (I * ((1 / u : ℝ) : ℂ)) = (𝒜         u : ℂ) * theta3 (I * (u : ℂ)) := by
  let τ : ℍ := ⟨I * (u : ℂ), by simp [hu]⟩
  have hS := theta3_S_smul τ
  have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = I * ((1 / u : ℝ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    dsimp [τ]
    push_cast
    field_simp [hu0, I_ne_zero]
    rw [I_sq]
  rw [hcoe] at hS
  change theta3 (I * ((1 / u : ℝ) : ℂ)) = (-I * (I * (u : ℂ))) ^ (1 / 2 : ℂ) * theta3 (I * (u : ℂ)) at hS
  rw [neg_I_mul_I_mul_ofReal_cpow_half hu] at hS
  exact hS

private lemma theta4_pure_imag_inv {u : ℝ} (hu : 0 < u) :
    theta4 (I * ((1 / u : ℝ) : ℂ)) = (𝒜         u : ℂ) * theta2 (I * (u : ℂ)) := by
  let τ : ℍ := ⟨I * (u : ℂ), by simp [hu]⟩
  have hS := theta4_S_smul τ
  have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = I * ((1 / u : ℝ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    dsimp [τ]
    push_cast
    field_simp [hu0, I_ne_zero]
    rw [I_sq]
  rw [hcoe] at hS
  change theta4 (I * ((1 / u : ℝ) : ℂ)) = (-I * (I * (u : ℂ))) ^ (1 / 2 : ℂ) * theta2 (I * (u : ℂ)) at hS
  rw [neg_I_mul_I_mul_ofReal_cpow_half hu] at hS
  exact hS

private lemma theta2_pure_imag_inv {u : ℝ} (hu : 0 < u) :
    theta2 (I * ((1 / u : ℝ) : ℂ)) = (𝒜         u : ℂ) * theta4 (I * (u : ℂ)) := by
  let τ : ℍ := ⟨I * (u : ℂ), by simp [hu]⟩
  have hS := theta2_S_smul τ
  have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = I * ((1 / u : ℝ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    dsimp [τ]
    push_cast
    field_simp [hu0, I_ne_zero]
    rw [I_sq]
  rw [hcoe] at hS
  change theta2 (I * ((1 / u : ℝ) : ℂ)) = (-I * (I * (u : ℂ))) ^ (1 / 2 : ℂ) * theta4 (I * (u : ℂ)) at hS
  rw [neg_I_mul_I_mul_ofReal_cpow_half hu] at hS
  exact hS

private lemma theta4_pure_imag_eq {u : ℝ} (hu : 0 < u) :
    theta4 (I * (u : ℂ)) = (𝒜         (1 / u) : ℂ) * theta2 (I * ((1 / u : ℝ) : ℂ)) := by
  have hinv := theta4_pure_imag_inv (one_div_pos.mpr hu)
  simpa [one_div_one_div] using hinv

private lemma theta4_pure_imag_im {u : ℝ} (hu : 0 < u) : (theta4 (I * (u : ℂ))).im = 0 := by
  rw [theta4_pure_imag_eq hu, 𝕠                    , theta2_pure_imag_im, mul_zero]

private lemma theta4_pure_imag_re_pos {u : ℝ} (hu : 0 < u) : 0 < (theta4 (I * (u : ℂ))).re := by
  rw [theta4_pure_imag_eq hu, 𝓏                    ]
  exact mul_pos (𝒱.mpr             (one_div_pos.mpr hu)) (theta2_pure_imag_re_pos (one_div_pos.mpr hu))

private lemma theta3_pure_imag_ofReal {u : ℝ} :
    theta3 (I * (u : ℂ)) = ((theta3 (I * (u : ℂ))).re : ℂ) := by
  apply 𝓷           <;> simp [theta3_pure_imag_im]

private lemma theta2_pure_imag_ofReal {u : ℝ} :
    theta2 (I * (u : ℂ)) = ((theta2 (I * (u : ℂ))).re : ℂ) := by
  apply 𝓷           <;> simp [theta2_pure_imag_im]

private lemma theta4_pure_imag_ofReal {u : ℝ} (hu : 0 < u) :
    theta4 (I * (u : ℂ)) = ((theta4 (I * (u : ℂ))).re : ℂ) := by
  apply 𝓷           <;> simp [theta4_pure_imag_im hu]

private lemma theta3_re_pow_four_eq {u : ℝ} (hu : 0 < u) :
    (theta3 (I * (u : ℂ))).re ^ 4 =
      (theta4 (I * (u : ℂ))).re ^ 4 + (theta2 (I * (u : ℂ))).re ^ 4 := by
  have h := theta3_pow_four_eq (τ := I * (u : ℂ)) (by simp [hu])
  rw [theta3_pure_imag_ofReal, theta4_pure_imag_ofReal hu, theta2_pure_imag_ofReal] at h
  exact_mod_cast h

private lemma theta4_re_lt_theta3_re {u : ℝ} (hu : 0 < u) :
    (theta4 (I * (u : ℂ))).re < (theta3 (I * (u : ℂ))).re := by
  have h3 := (zero_lt_one.trans (theta3_pure_imag_re_pos hu)).le
  have h4 := (theta4_pure_imag_re_pos hu).le
  have h2 := theta2_pure_imag_re_pos hu
  have hpow : (theta4 (I * (u : ℂ))).re ^ 4 < (theta3 (I * (u : ℂ))).re ^ 4 := by
    rw [theta3_re_pow_four_eq hu]
    linarith [pow_pos h2 4]
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ h3 hle 4
  linarith

private lemma theta3_agm_step {u : ℝ} (hu : 0 < u) :
    (theta3 (I * ((2 * u : ℝ) : ℂ))).re ^ 2 =
      ((theta3 (I * (u : ℂ))).re ^ 2 + (theta4 (I * (u : ℂ))).re ^ 2) / 2 := by
  have h := theta3_sq_add_theta4_sq (τ := I * (u : ℂ)) (by simp [hu])
  have h2u : 2 * (I * (u : ℂ)) = I * ((2 * u : ℝ) : ℂ) := by push_cast; ring
  rw [h2u, theta3_pure_imag_ofReal (u := u), theta4_pure_imag_ofReal hu,
    theta3_pure_imag_ofReal (u := 2 * u)] at h
  have hr : (theta3 (I * (u : ℂ))).re ^ 2 + (theta4 (I * (u : ℂ))).re ^ 2 =
      2 * (theta3 (I * ((2 * u : ℝ) : ℂ))).re ^ 2 := by exact_mod_cast h
  linarith

private lemma theta4_agm_step {u : ℝ} (hu : 0 < u) :
    (theta4 (I * ((2 * u : ℝ) : ℂ))).re ^ 2 =
      (theta3 (I * (u : ℂ))).re * (theta4 (I * (u : ℂ))).re := by
  have h := theta3_mul_theta4 (τ := I * (u : ℂ)) (by simp [hu])
  have h2u : 2 * (I * (u : ℂ)) = I * ((2 * u : ℝ) : ℂ) := by push_cast; ring
  rw [h2u, theta3_pure_imag_ofReal, theta4_pure_imag_ofReal hu,
    theta4_pure_imag_ofReal (by linarith : 0 < 2 * u)] at h
  have hr : (theta3 (I * (u : ℂ))).re * (theta4 (I * (u : ℂ))).re =
      (theta4 (I * ((2 * u : ℝ) : ℂ))).re ^ 2 := by exact_mod_cast h
  exact hr.symm

private noncomputable def bVal (u : ℝ) : ℝ :=
  ((theta4 (I * (u : ℂ))).re / (theta3 (I * (u : ℂ))).re) ^ 4

private noncomputable def tVal (u : ℝ) : ℝ := 1 - bVal u

private lemma bVal_pos {u : ℝ} (hu : 0 < u) : 0 < bVal u := by
  unfold bVal
  exact pow_pos (div_pos (theta4_pure_imag_re_pos hu) (zero_lt_one.trans (theta3_pure_imag_re_pos hu))) 4

private lemma bVal_lt_one {u : ℝ} (hu : 0 < u) : bVal u < 1 := by
  unfold bVal
  have h3 := zero_lt_one.trans (theta3_pure_imag_re_pos hu)
  have h4 := theta4_pure_imag_re_pos hu
  have hlt : (theta4 (I * (u : ℂ))).re / (theta3 (I * (u : ℂ))).re < 1 :=
    (div_lt_one h3).mpr (theta4_re_lt_theta3_re hu)
  exact pow_lt_one₀ (div_pos h4 h3).le hlt (by norm_num)

private lemma tVal_eq_theta2 {u : ℝ} (hu : 0 < u) :
    tVal u = ((theta2 (I * (u : ℂ))).re / (theta3 (I * (u : ℂ))).re) ^ 4 := by
  unfold tVal bVal
  have h3ne : (theta3 (I * (u : ℂ))).re ≠ 0 := (zero_lt_one.trans (theta3_pure_imag_re_pos hu)).ne'
  rw [div_pow, div_pow, one_sub_div (pow_ne_zero 4 h3ne)]
  congr 1
  linarith [theta3_re_pow_four_eq hu]

private lemma tVal_pos {u : ℝ} (hu : 0 < u) : 0 < tVal u := by
  unfold tVal; linarith [bVal_lt_one hu]

private lemma tVal_lt_one {u : ℝ} (hu : 0 < u) : tVal u < 1 := by
  unfold tVal; linarith [bVal_pos hu]

private lemma tVal_inv {u : ℝ} (hu : 0 < u) : tVal (1 / u) = bVal u := by
  rw [tVal_eq_theta2 (one_div_pos.mpr hu), bVal]
  have h2 := congrArg 𝓻          (theta2_pure_imag_inv hu)
  have h3 := congrArg 𝓻          (theta3_pure_imag_inv hu)
  simp only [𝓏                    ] at h2 h3
  rw [h2, h3, mul_div_mul_left _ _ (𝒱.mpr             hu).ne']

private lemma bVal_inv {u : ℝ} (hu : 0 < u) : bVal (1 / u) = tVal u := by
  have h := tVal_inv (one_div_pos.mpr hu)
  rw [one_div_one_div] at h
  unfold tVal at h ⊢
  linarith

private lemma E4_re_eq_theta {y : ℝ} (hy : 1 / 4 < y) :
    let p : ℍ := ⟨1 / 4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
    let u := 4 * y
    let Xy := 4 * bVal u * (1 - bVal u)
    (ModularForm.E₄ p).re =
      (1 - 34 * Xy) * (theta3 (I * (u : ℂ))).re ^ 8 := by
  intro p u Xy
  have hu : 0 < u := by dsimp [u]; linarith
  have hdup := E4_eq_duplication p
  dsimp only at hdup
  have h4p : 4 * (p : ℂ) = I * (u : ℂ) + 1 := by
    change 4 * (1 / 4 + (y : ℂ) * I) = I * ((4 * y : ℝ) : ℂ) + 1
    push_cast; ring
  rw [h4p] at hdup
  have hl : theta3 (I * (u : ℂ) + 1) ^ 2 = (((theta4 (I * (u : ℂ))).re ^ 2 : ℝ) : ℂ) := by
    rw [theta3_add_one, theta4_pure_imag_ofReal hu]; push_cast; rfl
  have hm : theta2 (I * (u : ℂ) + 1) ^ 2 = I * (((theta2 (I * (u : ℂ))).re ^ 2 : ℝ) : ℂ) := by
    rw [theta2_add_one, mul_pow, ← 𝓗                  , theta2_pure_imag_ofReal]
    have hexp : cexp ((2 : ℕ) * (π * I / 4)) = I := by
      have : (2 : ℕ) * (π * I / 4) = (π / 2 : ℂ) * I := by push_cast; ring
      rw [this, 𝔗                , 𝔈                     , 𝔇                     ]
      simp
    rw [hexp]; push_cast; rfl
  rw [hl, hm] at hdup
  set L : ℝ := (theta4 (I * (u : ℂ))).re ^ 2
  set M : ℝ := (theta2 (I * (u : ℂ))).re ^ 2
  have hre : (ModularForm.E₄ p).re = L ^ 4 - 134 * L ^ 2 * M ^ 2 + M ^ 4 := by
    have hE := congrArg 𝓻          hdup
    have hexp : (L : ℂ) ^ 4 + 60 * (L : ℂ) ^ 3 * (I * (M : ℂ)) +
        134 * (L : ℂ) ^ 2 * (I * (M : ℂ)) ^ 2 +
        60 * (L : ℂ) * (I * (M : ℂ)) ^ 3 + (I * (M : ℂ)) ^ 4 =
        (((L ^ 4 - 134 * L ^ 2 * M ^ 2 + M ^ 4 : ℝ) : ℂ)) +
        (((60 * L ^ 3 * M - 60 * L * M ^ 3 : ℝ) : ℂ)) * I := by
      push_cast
      have hI2 : I ^ 2 = -1 := I_sq
      have hI3 : I ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, I_sq]; ring
      have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; ring
      linear_combination (134 * (L : ℂ) ^ 2 * (M : ℂ) ^ 2) * hI2 +
        (60 * (L : ℂ) * (M : ℂ) ^ 3) * hI3 + ((M : ℂ) ^ 4) * hI4
    rw [hexp] at hE
    simpa only [𝕤             , 𝒾                , 𝓅             , 𝓉                ,
      𝔃           , 𝔄           , mul_zero, zero_mul, sub_zero, add_zero] using hE
  set T3 : ℝ := (theta3 (I * (u : ℂ))).re
  have hT3pos : 0 < T3 := zero_lt_one.trans (theta3_pure_imag_re_pos hu)
  have hT3ne : (theta3 (I * (u : ℂ))).re ≠ 0 := hT3pos.ne'
  have hL2 : L ^ 2 = bVal u * T3 ^ 4 := by
    dsimp [L, bVal, T3]
    rw [div_pow]
    field_simp [hT3ne]
  have hM2 : M ^ 2 = (1 - bVal u) * T3 ^ 4 := by
    have ht := tVal_eq_theta2 hu
    dsimp [tVal] at ht
    dsimp [M, T3]
    rw [ht, div_pow]
    field_simp [hT3ne]
  rw [hre, show L ^ 4 = (L ^ 2)^2 by ring, show M ^ 4 = (M ^ 2)^2 by ring, hL2, hM2]
  dsimp [Xy, T3]
  ring

private lemma tendsto_theta3_pure_imag_atTop :
    Tendsto (fun u : ℝ => (theta3 (I * (u : ℂ))).re) atTop (𝓝 1) := by
  have hsub : Tendsto (fun u : ℝ => theta3 (I * (u : ℂ)) - 1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ => 2 / (1 - rexp (-π * u)) * rexp (-π * u)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun u : ℝ => rexp (-π * u)) atTop (𝓝 0) :=
        𝒷.comp                     
          (𝒳                                     (neg_lt_zero.mpr pi_pos) tendsto_id)
      simpa using ((tendsto_const_nhds.div (tendsto_const_nhds.sub hexp) (by norm_num)).mul hexp)
    rw [Metric.tendsto_nhds] at h0 ⊢
    intro ε hε
    filter_upwards [𝒿                          (1 : ℝ), h0 ε hε] with u hu1 hu2
    rw [𝓨           , sub_zero, abs_of_nonneg] at hu2
    · rw [dist_zero_right]
      have him : (I * (u : ℂ)).im = u := by simp
      have hb := norm_jacobiTheta_sub_one_le (τ := I * (u : ℂ)) (by rw [him]; linarith)
      rw [him] at hb
      exact hb.trans_lt hu2
    · have hq : rexp (-π * u) < 1 :=
        𝒻.mpr                   (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (by linarith))
      have h1q : 0 < 1 - rexp (-π * u) := sub_pos.mpr hq
      positivity
  have h1 : Tendsto (fun u : ℝ => theta3 (I * (u : ℂ))) atTop (𝓝 1) := by
    simpa using hsub.add (tendsto_const_nhds (x := (1 : ℂ)))
  simpa [𝒦                ] using (𝔉.tendsto                     1).comp h1

private lemma tendsto_theta4_pure_imag_atTop :
    Tendsto (fun u : ℝ => (theta4 (I * (u : ℂ))).re) atTop (𝓝 1) := by
  have hsub : Tendsto (fun u : ℝ => theta4 (I * (u : ℂ)) - 1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ => 2 / (1 - rexp (-π * u)) * rexp (-π * u)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun u : ℝ => rexp (-π * u)) atTop (𝓝 0) :=
        𝒷.comp                     
          (𝒳                                     (neg_lt_zero.mpr pi_pos) tendsto_id)
      simpa using ((tendsto_const_nhds.div (tendsto_const_nhds.sub hexp) (by norm_num)).mul hexp)
    rw [Metric.tendsto_nhds] at h0 ⊢
    intro ε hε
    filter_upwards [𝒿                          (1 : ℝ), h0 ε hε] with u hu1 hu2
    rw [𝓨           , sub_zero, abs_of_nonneg] at hu2
    · rw [dist_zero_right]
      have him : (I * (u : ℂ) + 1).im = u := by simp
      have hb := norm_jacobiTheta_sub_one_le (τ := I * (u : ℂ) + 1) (by rw [him]; linarith)
      rw [him] at hb
      exact hb.trans_lt hu2
    · have hq : rexp (-π * u) < 1 :=
        𝒻.mpr                   (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) (by linarith))
      have h1q : 0 < 1 - rexp (-π * u) := sub_pos.mpr hq
      positivity
  have h1 : Tendsto (fun u : ℝ => theta4 (I * (u : ℂ))) atTop (𝓝 1) := by
    simpa using hsub.add (tendsto_const_nhds (x := (1 : ℂ)))
  simpa [𝒦                ] using (𝔉.tendsto                     1).comp h1

private lemma tendsto_bVal_atTop : Tendsto bVal atTop (𝓝 1) := by
  have hdiv : Tendsto (fun u : ℝ => (theta4 (I * (u : ℂ))).re / (theta3 (I * (u : ℂ))).re)
      atTop (𝓝 (1 / 1)) :=
    tendsto_theta4_pure_imag_atTop.div tendsto_theta3_pure_imag_atTop one_ne_zero
  show Tendsto (fun u : ℝ => ((theta4 (I * (u : ℂ))).re / (theta3 (I * (u : ℂ))).re) ^ 4)
    atTop (𝓝 1)
  simpa using hdiv.pow 4

private lemma tendsto_U_atTop :
    Tendsto (fun y : ℝ => 𝒜         (4 * bVal (4 * y) * (1 - bVal (4 * y)))) atTop (𝓝 0) := by
  have h4 : Tendsto (fun y : ℝ => 4 * y) atTop atTop :=
    𝔶                              (by norm_num : (0 : ℝ) < 4) tendsto_id
  have hb : Tendsto (fun y : ℝ => bVal (4 * y)) atTop (𝓝 1) := tendsto_bVal_atTop.comp h4
  have hX : Tendsto (fun y : ℝ => 4 * bVal (4 * y) * (1 - bVal (4 * y))) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (4 : ℝ))).mul hb).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hb)
    simpa using h
  simpa [𝔰             , 𝒦                ] using (𝔖.tendsto                    0).comp hX

/-
### Part 3: Gauss AGM integral, Wallis expansion, and `θ₃(i u)² = F(t(u))`
-/

private noncomputable def fCoeff (k : ℕ) : ℝ :=
  ((2 * k).choose k : ℝ) ^ 2 / 16 ^ k

private noncomputable def fSeries (t : ℝ) : ℝ :=
  ∑' k : ℕ, fCoeff k * t ^ k

private lemma centralBinom_div_four_pow_le_one (k : ℕ) :
    ((2 * k).choose k : ℝ) / 4 ^ k ≤ 1 := by
  have hle : (2 * k).choose k ≤ 2 ^ (2 * k) := by
    calc (2 * k).choose k ≤ ∑ i ∈ 𝓙            (2 * k + 1), (2 * k).choose i :=
          𝕮                    (fun _ _ => Nat.zero_le _) (𝓓.mpr                (by omega))
      _ = 2 ^ (2 * k) := Nat.sum_range_choose (2 * k)
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [pow_mul]; norm_num
  rw [div_le_one (by positivity), h4]
  exact_mod_cast hle

private lemma fCoeff_nonneg (k : ℕ) : 0 ≤ fCoeff k := by
  unfold fCoeff; positivity

private lemma fCoeff_le_one (k : ℕ) : fCoeff k ≤ 1 := by
  have h := centralBinom_div_four_pow_le_one k
  have h0 : 0 ≤ ((2 * k).choose k : ℝ) / 4 ^ k := by positivity
  have hsq : (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  have heq : (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 = fCoeff k := by
    unfold fCoeff
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  linarith

private lemma summable_fSeries {t : ℝ} (ht : |t| < 1) :
    Summable fun k : ℕ => fCoeff k * t ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => |t| ^ k)
    (summable_geometric_of_lt_one (abs_nonneg t) ht) (fun k => ?_)
  rw [𝒞               , abs_mul, abs_of_nonneg (fCoeff_nonneg k), abs_pow]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) k) (fCoeff_le_one k)

private lemma fSeries_strictMono : StrictMonoOn fSeries (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hsx : Summable fun k : ℕ => fCoeff k * x ^ k :=
    summable_fSeries (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hsy : Summable fun k : ℕ => fCoeff k * y ^ k :=
    summable_fSeries (by rw [abs_of_nonneg hy.1]; exact hy.2)
  have hle : ∀ k : ℕ, fCoeff k * x ^ k ≤ fCoeff k * y ^ k := fun k =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le k) (fCoeff_nonneg k)
  have hlt1 : fCoeff 1 * x ^ 1 < fCoeff 1 * y ^ 1 := by
    have hc1 : 0 < fCoeff 1 := by unfold fCoeff; norm_num
    simpa using mul_lt_mul_of_pos_left hxy hc1
  exact hsx.tsum_lt_tsum (i := 1) hle hlt1 hsy

private noncomputable def agmIntegrand (a g x : ℝ) : ℝ :=
  1 / 𝒜         ((a ^ 2 + x ^ 2) * (g ^ 2 + x ^ 2))

private noncomputable def agmIntFull (a g : ℝ) : ℝ :=
  ∫ x : ℝ, agmIntegrand a g x

private lemma integrable_agmIntegrand {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    𝒽                        (agmIntegrand a g) := by
  set m : ℝ := min a g
  have hm : 0 < m := lt_min ha hg
  have hdom : 𝒽                        (fun x : ℝ => m⁻¹ * (m⁻¹ * (1 + (m⁻¹ * x) ^ 2)⁻¹)) := by
    have h1 : 𝒽                        (fun x : ℝ => (1 + (m⁻¹ * x) ^ 2)⁻¹) := by
      have h0 : 𝒽                        (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
      simpa [𝒦                ] using h0.comp_mul_left' (inv_ne_zero hm.ne')
    exact (h1.const_mul m⁻¹).const_mul m⁻¹
  have hcont : Continuous (agmIntegrand a g) := by
    unfold agmIntegrand
    refine continuous_const.div (Continuous.sqrt ?_) (fun x => ?_)
    · fun_prop
    · exact (𝒱.mpr             (mul_pos (by positivity) (by positivity))).ne'
  refine hdom.mono' hcont.aestronglyMeasurable (𝒸                           fun x => ?_)
  rw [𝒞               , abs_of_nonneg (by unfold agmIntegrand; positivity)]
  have hma : m ≤ a := min_le_left a g
  have hmg : m ≤ g := min_le_right a g
  have hsq : (m ^ 2 + x ^ 2) ^ 2 ≤ (a ^ 2 + x ^ 2) * (g ^ 2 + x ^ 2) := by
    have ha2 : m ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hma
    have hg2 : m ^ 2 ≤ g ^ 2 := sq_le_sq' (by linarith) hmg
    nlinarith [sq_nonneg x]
  have hrt : m ^ 2 + x ^ 2 ≤ 𝒜         ((a ^ 2 + x ^ 2) * (g ^ 2 + x ^ 2)) := by
    calc m ^ 2 + x ^ 2 = 𝒜         ((m ^ 2 + x ^ 2) ^ 2) :=
          (𝒹            (by positivity)).symm
      _ ≤ 𝒜         ((a ^ 2 + x ^ 2) * (g ^ 2 + x ^ 2)) := 𝓋                 hsq
  have hle1 : agmIntegrand a g x ≤ (m ^ 2 + x ^ 2)⁻¹ := by
    unfold agmIntegrand
    rw [one_div]
    exact inv_anti₀ (by positivity) hrt
  have heq : (m ^ 2 + x ^ 2)⁻¹ = m⁻¹ * (m⁻¹ * (1 + (m⁻¹ * x) ^ 2)⁻¹) := by
    field_simp [hm.ne']
  linarith

private lemma agmIntFull_diag {a : ℝ} (ha : 0 < a) : agmIntFull a a = π / a := by
  unfold agmIntFull agmIntegrand
  have hpt : (fun x : ℝ => 1 / 𝒜         ((a ^ 2 + x ^ 2) * (a ^ 2 + x ^ 2))) =
      (fun x : ℝ => (a ^ 2)⁻¹ * (1 + (a⁻¹ * x) ^ 2)⁻¹) := by
    ext x
    rw [𝔢                  (by positivity)]
    field_simp [ha.ne']
  rw [hpt, 𝒰                               ]
  have hcomp := 𝓒                                           
    (fun y : ℝ => (1 + y ^ 2)⁻¹) a⁻¹
  rw [inv_inv, abs_of_pos ha, smul_eq_mul, integral_univ_inv_one_add_sq] at hcomp
  rw [hcomp]
  field_simp [ha.ne']

private lemma agmIntFull_le_of_le {a₁ a₂ g₁ g₂ : ℝ}
    (ha1 : 0 < a₁) (hg1 : 0 < g₁) (ha : a₁ ≤ a₂) (hg : g₁ ≤ g₂) :
    agmIntFull a₂ g₂ ≤ agmIntFull a₁ g₁ := by
  refine 𝕃                          
    (integrable_agmIntegrand (ha1.trans_le ha) (hg1.trans_le hg))
    (integrable_agmIntegrand ha1 hg1) (fun x => ?_)
  unfold agmIntegrand
  rw [one_div, one_div]
  refine inv_anti₀ (𝒱.mpr             (mul_pos (by positivity) (by positivity))) ?_
  refine 𝓋                 ?_
  have ha2 : a₁ ^ 2 ≤ a₂ ^ 2 := sq_le_sq' (by linarith) ha
  have hg2 : g₁ ^ 2 ≤ g₂ ^ 2 := sq_le_sq' (by linarith) hg
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

private lemma agmIntFull_scale {c a g : ℝ} (hc : 0 < c) :
    agmIntFull (c * a) (c * g) = c⁻¹ * agmIntFull a g := by
  unfold agmIntFull agmIntegrand
  have hpt : (fun x : ℝ => 1 / 𝒜         (((c * a) ^ 2 + x ^ 2) * ((c * g) ^ 2 + x ^ 2))) =
      (fun x : ℝ => (c ^ 2)⁻¹ * (1 / 𝒜         ((a ^ 2 + (c⁻¹ * x) ^ 2) * (g ^ 2 + (c⁻¹ * x) ^ 2)))) := by
    ext x
    have hmul : ((c * a) ^ 2 + x ^ 2) * ((c * g) ^ 2 + x ^ 2) =
        (c ^ 2) ^ 2 * ((a ^ 2 + (c⁻¹ * x) ^ 2) * (g ^ 2 + (c⁻¹ * x) ^ 2)) := by
      field_simp [hc.ne']
    rw [hmul, 𝓲             (by positivity), 𝒹            (by positivity)]
    field_simp [hc.ne']
  rw [hpt, 𝒰                               ]
  have hcomp := 𝓒                                           
    (fun y : ℝ => 1 / 𝒜         ((a ^ 2 + y ^ 2) * (g ^ 2 + y ^ 2))) c⁻¹
  rw [inv_inv, abs_of_pos hc, smul_eq_mul] at hcomp
  rw [hcomp]
  field_simp [hc.ne']

private lemma agmIntFull_eq_two_mul_Ioi {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    agmIntFull a g = 2 * ∫ x in Set.Ioi (0 : ℝ), agmIntegrand a g x := by
  have hint := integrable_agmIntegrand ha hg
  have hsplit : agmIntFull a g =
      (∫ x in Set.Iic (0 : ℝ), agmIntegrand a g x) +
      (∫ x in Set.Ioi (0 : ℝ), agmIntegrand a g x) := by
    unfold agmIntFull
    rw [← Set.compl_Iic]
    exact (𝕄                                measurableSet_Iic hint).symm
  have hIic : ∫ x in Set.Iic (0 : ℝ), agmIntegrand a g x =
      ∫ x in Set.Ioi (0 : ℝ), agmIntegrand a g x := by
    rw [𝕊                                         ]
    have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext y; simp only [𝓈            , 𝓘          , Set.mem_Iio]
      constructor
      · rintro ⟨x, hx, rfl⟩; linarith
      · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
    rw [← himg, 𝒢                                                       measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
      (fun x _ y _ h => neg_inj.mp h)]
    refine 𝒥                                   measurableSet_Ioi fun x _ => ?_
    simp [agmIntegrand]
  rw [hsplit, hIic, two_mul]

private lemma agmIntFull_agm {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    agmIntFull ((a + g) / 2) (𝒜         (a * g)) = agmIntFull a g := by
  let φ : ℝ → ℝ := fun t => (t - a * g / t) / 2
  let φ' : ℝ → ℝ := fun t => (1 + a * g / t ^ 2) / 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun x : ℝ => a * g / x) (-(a * g) / t ^ 2) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul (a * g)
    have h2 : HasDerivAt φ ((1 - -(a * g) / t ^ 2) / 2) t :=
      ((hasDerivAt_id t).sub h1).div_const 2
    have heq : (1 - -(a * g) / t ^ 2) / 2 = φ' t := by dsimp [φ']; ring
    rw [heq] at h2
    exact h2.hasDerivWithinAt
  have hinj : 𝓺         φ (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    dsimp [φ] at hxy
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hy0 : y ≠ 0 := ne_of_gt hy
    have h1 : (x - y) * (x * y + a * g) = 0 := by
      have h2 : x - a * g / x = y - a * g / y := by linarith
      have h3 : (x - a * g / x) * (x * y) = (y - a * g / y) * (x * y) := by rw [h2]
      have h4 : (x - a * g / x) * (x * y) = x ^ 2 * y - a * g * y := by field_simp [hx0]
      have h5 : (y - a * g / y) * (x * y) = y ^ 2 * x - a * g * x := by field_simp [hy0]
      linarith
    have hxpos : 0 < x := hx
    have hypos : 0 < y := hy
    have hpos : 0 < x * y + a * g := by positivity
    rcases mul_eq_zero.mp h1 with hsub | hsum
    · linarith
    · linarith
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext u
    simp only [𝓈            , 𝓘          , Set.mem_univ, iff_true]
    refine ⟨u + 𝒜         (u ^ 2 + a * g), ?_, ?_⟩
    · have hgt : |u| < 𝒜         (u ^ 2 + a * g) := by
        rw [← 𝔙                  ]
        exact 𝔧                 (sq_nonneg u) (by linarith [mul_pos ha hg])
      linarith [neg_abs_le u]
    · set s := 𝒜         (u ^ 2 + a * g)
      have hs2 : s ^ 2 = u ^ 2 + a * g := 𝒪            (by positivity)
      have hgt : |u| < s := by
        rw [← 𝔙                  ]
        exact 𝔧                 (sq_nonneg u) (by linarith [mul_pos ha hg])
      have htpos : 0 < u + s := by linarith [neg_abs_le u]
      dsimp [φ]
      field_simp [htpos.ne']
      linarith
  have hchg := 𝒢                                                      
    measurableSet_Ioi hderiv hinj (agmIntegrand ((a + g) / 2) (𝒜         (a * g)))
  rw [himg, 𝔾                             ] at hchg
  change agmIntFull ((a + g) / 2) (𝒜         (a * g)) = _ at hchg
  rw [hchg, agmIntFull_eq_two_mul_Ioi ha hg, ← 𝒰                               ]
  refine 𝒥                                   measurableSet_Ioi fun t ht => ?_
  have htpos : 0 < t := ht
  have hφ'pos : 0 < φ' t := by dsimp [φ']; positivity
  rw [smul_eq_mul, abs_of_pos hφ'pos]
  unfold agmIntegrand
  have h1 : ((a + g) / 2) ^ 2 + (φ t) ^ 2 = (a ^ 2 + t ^ 2) * (g ^ 2 + t ^ 2) / (4 * t ^ 2) := by
    dsimp [φ]; field_simp [htpos.ne']; ring
  have h2 : (𝒜         (a * g)) ^ 2 + (φ t) ^ 2 = ((t ^ 2 + a * g) / (2 * t)) ^ 2 := by
    rw [𝒪            (by positivity)]
    dsimp [φ]; field_simp [htpos.ne']; ring
  rw [h1, h2]
  have hprod_sqrt : 𝒜         (((a ^ 2 + t ^ 2) * (g ^ 2 + t ^ 2) / (4 * t ^ 2)) *
      ((t ^ 2 + a * g) / (2 * t)) ^ 2) =
      𝒜         ((a ^ 2 + t ^ 2) * (g ^ 2 + t ^ 2)) / (2 * t) * ((t ^ 2 + a * g) / (2 * t)) := by
    rw [𝓲             (by positivity), 𝕹             (by positivity),
      show (4 * t ^ 2 : ℝ) = (2 * t) ^ 2 by ring,
      𝒹            (by positivity), 𝒹            (by positivity)]
  rw [hprod_sqrt]
  have hsq_pos : 0 < 𝒜         ((a ^ 2 + t ^ 2) * (g ^ 2 + t ^ 2)) :=
    𝒱.mpr             (mul_pos (by positivity) (by positivity))
  have hnum_pos : 0 < t ^ 2 + a * g := by positivity
  dsimp [φ']
  field_simp [htpos.ne', hsq_pos.ne', hnum_pos.ne']

private lemma agmIntFull_theta {u : ℝ} (hu : 0 < u) :
    agmIntFull ((theta3 (I * (u : ℂ))).re ^ 2) ((theta4 (I * (u : ℂ))).re ^ 2) = π := by
  have hinv : ∀ n : ℕ,
      agmIntFull ((theta3 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2)
        ((theta4 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2) =
      agmIntFull ((theta3 (I * (u : ℂ))).re ^ 2) ((theta4 (I * (u : ℂ))).re ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hun : 0 < (2 : ℝ) ^ n * u := by positivity
      have hpow : (2 : ℝ) ^ (n + 1) * u = 2 * ((2 : ℝ) ^ n * u) := by ring
      rw [hpow, theta3_agm_step hun, theta4_agm_step hun]
      have ha : 0 < (theta3 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2 :=
        pow_pos (zero_lt_one.trans (theta3_pure_imag_re_pos hun)) 2
      have hg : 0 < (theta4 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2 :=
        pow_pos (theta4_pure_imag_re_pos hun) 2
      have hgm : (theta3 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re *
          (theta4 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re =
          𝒜         ((theta3 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2 *
            (theta4 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2) := by
        rw [← mul_pow, 𝒹            (mul_pos (zero_lt_one.trans (theta3_pure_imag_re_pos hun))
          (theta4_pure_imag_re_pos hun)).le]
      rw [hgm, agmIntFull_agm ha hg, ih]
  have hseq : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * u) atTop atTop := by
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact 𝔷                              hu h2
  have h3lim : Tendsto (fun n : ℕ => π / (theta3 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2)
      atTop (𝓝 π) := by
    have h := (tendsto_theta3_pure_imag_atTop.comp hseq).pow 2
    simpa [𝒦                , Pi.div_def] using
      (tendsto_const_nhds (x := π)).div h (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have h4lim : Tendsto (fun n : ℕ => π / (theta4 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2)
      atTop (𝓝 π) := by
    have h := (tendsto_theta4_pure_imag_atTop.comp hseq).pow 2
    simpa [𝒦                , Pi.div_def] using
      (tendsto_const_nhds (x := π)).div h (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hge : ∀ n : ℕ, π / (theta3 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2 ≤
      agmIntFull ((theta3 (I * (u : ℂ))).re ^ 2) ((theta4 (I * (u : ℂ))).re ^ 2) := by
    intro n
    have hun : 0 < (2 : ℝ) ^ n * u := by positivity
    have h3p := zero_lt_one.trans (theta3_pure_imag_re_pos hun)
    have h4p := theta4_pure_imag_re_pos hun
    have hle : (theta4 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2 ≤
        (theta3 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2 :=
      sq_le_sq' (by linarith) (theta4_re_lt_theta3_re hun).le
    rw [← hinv n, ← agmIntFull_diag (pow_pos h3p 2)]
    exact agmIntFull_le_of_le (pow_pos h3p 2) (pow_pos h4p 2) le_rfl hle
  have hle' : ∀ n : ℕ,
      agmIntFull ((theta3 (I * (u : ℂ))).re ^ 2) ((theta4 (I * (u : ℂ))).re ^ 2) ≤
      π / (theta4 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2 := by
    intro n
    have hun : 0 < (2 : ℝ) ^ n * u := by positivity
    have h3p := zero_lt_one.trans (theta3_pure_imag_re_pos hun)
    have h4p := theta4_pure_imag_re_pos hun
    have hle : (theta4 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2 ≤
        (theta3 (I * (((2 : ℝ) ^ n * u : ℝ) : ℂ))).re ^ 2 :=
      sq_le_sq' (by linarith) (theta4_re_lt_theta3_re hun).le
    rw [← hinv n, ← agmIntFull_diag (pow_pos h4p 2)]
    exact agmIntFull_le_of_le (pow_pos h4p 2) (pow_pos h4p 2) hle le_rfl
  exact le_antisymm
    (ge_of_tendsto h4lim (𝒸                           hle'))
    (le_of_tendsto h3lim (𝒸                           hge))

private lemma agmIntFull_one_sqrt_eq_trig {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    agmIntFull 1 (𝒜         (1 - t)) =
      2 * ∫ φ in Set.Ioo (0 : ℝ) (π / 2), 1 / 𝒜         (1 - t * 𝒯        φ ^ 2) := by
  have hg : 0 < 𝒜         (1 - t) := 𝒱.mpr             (by linarith)
  rw [agmIntFull_eq_two_mul_Ioi one_pos hg]
  congr 1
  have himg_tan : 𝓔        '' Set.Ioo (0 : ℝ) (π / 2) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [𝓈            , 𝔀          , 𝓘          ]
    constructor
    · rintro ⟨φ, ⟨h0, hpi⟩, rfl⟩
      exact 𝓱                                    h0 hpi
    · intro hx
      refine ⟨𝔸           x, ⟨𝔮.mpr               hx, 𝔅                         x⟩, 𝔭               x⟩
  have hderiv_tan : ∀ φ ∈ Set.Ioo (0 : ℝ) (π / 2),
      HasDerivWithinAt 𝓔        (1 / 𝒵        φ ^ 2) (Set.Ioo (0 : ℝ) (π / 2)) φ := by
    intro φ hφ
    have hcos : 𝒵        φ ≠ 0 := (𝓊                       ⟨by linarith [hφ.1, pi_pos], hφ.2⟩).ne'
    exact (𝔚                   hcos).hasDerivWithinAt
  have hinj_tan : 𝓺         𝓔        (Set.Ioo (0 : ℝ) (π / 2)) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hx.1, pi_pos], hx.2⟩
    have hy' : y ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hy.1, pi_pos], hy.2⟩
    exact 𝔱              hx' hy' hxy
  rw [← himg_tan, 𝒢                                                      
    measurableSet_Ioo hderiv_tan hinj_tan]
  have hcos_eq : ∫ φ in Set.Ioo (0 : ℝ) (π / 2),
      |1 / 𝒵        φ ^ 2| • agmIntegrand 1 (𝒜         (1 - t)) (𝓔        φ) =
      ∫ φ in Set.Ioo (0 : ℝ) (π / 2), 1 / 𝒜         (1 - t * 𝒵        φ ^ 2) := by
    refine 𝒥                                   measurableSet_Ioo fun φ hφ => ?_
    have hcos : 0 < 𝒵        φ := 𝓊                       ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
    rw [smul_eq_mul, abs_of_pos (by positivity)]
    unfold agmIntegrand
    rw [one_pow, 𝒪            (by linarith)]
    have htan : 𝓔        φ = 𝒯        φ / 𝒵        φ := 𝓣                       φ
    have h1 : 1 + 𝓔        φ ^ 2 = (𝒵        φ ^ 2)⁻¹ := by
      rw [htan]; field_simp [hcos.ne']; linarith [𝓍                      φ]
    have h2 : (1 - t) + 𝓔        φ ^ 2 = (1 - t * 𝒵        φ ^ 2) / 𝒵        φ ^ 2 := by
      rw [htan]; field_simp [hcos.ne']
      nlinarith [𝓍                      φ]
    rw [h1, h2]
    have hprod : (𝒵        φ ^ 2)⁻¹ * ((1 - t * 𝒵        φ ^ 2) / 𝒵        φ ^ 2) =
        ((𝒵        φ ^ 2)⁻¹) ^ 2 * (1 - t * 𝒵        φ ^ 2) := by ring
    have hpos_in : 0 < 1 - t * 𝒵        φ ^ 2 := by
      have hle : 𝒵        φ ^ 2 ≤ 1 := 𝔤                  φ
      nlinarith
    rw [hprod, 𝓲             (by positivity), 𝒹            (by positivity)]
    field_simp [hcos.ne', (𝒱.mpr             hpos_in).ne']
  rw [hcos_eq]
  have himg_flip : (fun φ : ℝ => π / 2 - φ) '' Set.Ioo (0 : ℝ) (π / 2) = Set.Ioo (0 : ℝ) (π / 2) := by
    ext x; simp only [𝓈            , 𝔀          ]
    constructor
    · rintro ⟨φ, ⟨h0, hpi⟩, rfl⟩; constructor <;> linarith
    · intro ⟨h0, hpi⟩; exact ⟨π / 2 - x, ⟨by linarith, by linarith⟩, by ring⟩
  have hderiv_flip : ∀ φ ∈ Set.Ioo (0 : ℝ) (π / 2),
      HasDerivWithinAt (fun x : ℝ => π / 2 - x) (-1) (Set.Ioo (0 : ℝ) (π / 2)) φ := by
    intro φ _
    exact ((hasDerivAt_const φ (π / 2)).sub (hasDerivAt_id φ)).hasDerivWithinAt.congr_deriv (by ring)
  have hinj_flip : 𝓺         (fun x : ℝ => π / 2 - x) (Set.Ioo (0 : ℝ) (π / 2)) := by
    intro x _ y _ h; linarith
  conv_lhs => rw [← himg_flip]
  rw [𝒢                                                      
    measurableSet_Ioo hderiv_flip hinj_flip]
  refine 𝒥                                   measurableSet_Ioo fun φ _ => ?_
  simp [𝖃                      ]

private lemma centralBinom_mul_succ (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k).choose k * (2 * (2 * k + 1)) := by
  have h1 := Nat.choose_mul_succ_eq (2 * k) k
  have hsub : 2 * k + 1 - k = k + 1 := by omega
  rw [hsub] at h1
  have h3 : (2 * (k + 1)).choose (k + 1) = (2 * k + 2).choose (k + 1) := by ring_nf
  have h4 : (2 * k + 2).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
    Nat.choose_succ_succ (2 * k + 1) k
  have h5 : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k :=
    (Nat.choose_symm_of_eq_add (n := 2 * k + 1) (a := k) (b := k + 1) (by omega)).symm
  rw [h3, h4, h5]
  linarith

private lemma ring_choose_succ_real (a : ℝ) (k : ℕ) :
    𝓯           a (k + 1) = 𝓯           a k * (a - (k : ℝ)) / ((k : ℝ) + 1) := by
  have h1 := 𝓥                                            a (k + 1)
  have h0 := 𝓥                                            a k
  rw [descPochhammer_succ_right, 𝕏                    , 𝕍                    ,
    𝕐                  , 𝕎                        , h0] at h1
  simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, 𝓪           , 𝓀           ] at h1
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hmul : ((k : ℝ) + 1) * 𝓯           a (k + 1) = 𝓯           a k * (a - (k : ℝ)) := by
    apply mul_left_cancel₀ hfac
    linarith
  exact (eq_div_iff hk1).mpr (by linarith)

private lemma centralBinom_div_four_pow_eq (k : ℕ) :
    ((2 * k).choose k : ℝ) / 4 ^ k = (-1 : ℝ) ^ k * 𝓯           (-(1 / 2 : ℝ)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ring_choose_succ_real]
    have hcb : ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((2 * k).choose k : ℝ) * (2 * (2 * (k : ℝ) + 1)) := by
      exact_mod_cast centralBinom_mul_succ k
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hcb' : ((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1) =
        (((2 * k).choose k : ℝ) / 4 ^ k) * ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) := by
      rw [pow_succ]
      field_simp [hk1, h4k]
      linarith
    rw [hcb', ih, pow_succ]
    field_simp [hk1]
    ring

private lemma hasSum_one_sub_sqrt_inv {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ => ((2 * k).choose k : ℝ) / 4 ^ k * z ^ k) (1 / 𝒜         (1 - z)) := by
  have hfps := 𝕽                                            (a := -(1 / 2 : ℝ))
  have hmem : (-z) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, 𝒞               , abs_neg,
      𝓎                    ]
    exact hz
  have hs := hfps.hasSum hmem
  simp only [zero_add] at hs
  have hval : (1 + (-z)) ^ (-(1 / 2 : ℝ)) = 1 / 𝒜         (1 - z) := by
    have h1z : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
    rw [← sub_eq_add_neg, 𝓴             h1z.le, ← 𝓌                , one_div]
  rw [hval] at hs
  refine hs.congr_fun fun k => ?_
  rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate,
    centralBinom_div_four_pow_eq k]
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

private lemma wallis_prod_eq (k : ℕ) :
    (∏ i ∈ 𝓙            k, (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2)) =
      ((2 * k).choose k : ℝ) / 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝕯                     , ih]
    have hcb : ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((2 * k).choose k : ℝ) * (2 * (2 * (k : ℝ) + 1)) := by
      exact_mod_cast centralBinom_mul_succ k
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hk1, h4k]
    linarith

private lemma integral_sin_pow_even_Ioo (k : ℕ) :
    (∫ φ in Set.Ioo (0 : ℝ) (π / 2), 𝒯        φ ^ (2 * k)) =
      (π / 2) * (((2 * k).choose k : ℝ) / 4 ^ k) := by
  have h0pi2 : (∫ φ in Set.Ioo (0 : ℝ) (π / 2), 𝒯        φ ^ (2 * k)) =
      ∫ φ in (0 : ℝ)..(π / 2), 𝒯        φ ^ (2 * k) := by
    rw [intervalIntegral.integral_of_le (by positivity), 𝕆                                         ]
  rw [h0pi2]
  have hhalf : 2 * (∫ φ in (0 : ℝ)..(π / 2), 𝒯        φ ^ (2 * k)) =
      ∫ φ in (0 : ℝ)..π, 𝒯        φ ^ (2 * k) := by
    have hsplit : (∫ φ in (0 : ℝ)..(π / 2), 𝒯        φ ^ (2 * k)) +
        (∫ φ in (π / 2)..π, 𝒯        φ ^ (2 * k)) =
        ∫ φ in (0 : ℝ)..π, 𝒯        φ ^ (2 * k) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((𝓚.pow                   _).intervalIntegrable _ _)
        ((𝓚.pow                   _).intervalIntegrable _ _)
    have hsym : (∫ φ in (π / 2)..π, 𝒯        φ ^ (2 * k)) =
        ∫ φ in (0 : ℝ)..(π / 2), 𝒯        φ ^ (2 * k) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => 𝒯        x ^ (2 * k)) π (a := (0 : ℝ)) (b := π / 2)
      have hcongr : (∫ x in (0 : ℝ)..(π / 2), 𝒯        (π - x) ^ (2 * k)) =
          ∫ x in (0 : ℝ)..(π / 2), 𝒯        x ^ (2 * k) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [𝕺              ]
      rw [hcongr] at hsub
      have ha : π - π / 2 = π / 2 := by ring
      have hb : π - 0 = π := by ring
      rw [ha, hb] at hsub
      exact hsub.symm
    linarith
  have hwallis : (∫ φ in (0 : ℝ)..π, 𝒯        φ ^ (2 * k)) =
      π * (((2 * k).choose k : ℝ) / 4 ^ k) := by
    rw [integral_sin_pow_even, wallis_prod_eq]
  linarith

private lemma agmIntFull_one_sqrt_eq_tsum {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    agmIntFull 1 (𝒜         (1 - t)) = π * fSeries t := by
  rw [agmIntFull_one_sqrt_eq_trig ht0 ht1]
  let F : ℕ → ℝ → ℝ := fun k φ =>
    ((2 * k).choose k : ℝ) / 4 ^ k * t ^ k * 𝒯        φ ^ (2 * k)
  have hpt : ∀ φ ∈ Set.Ioo (0 : ℝ) (π / 2),
      1 / 𝒜         (1 - t * 𝒯        φ ^ 2) = ∑' k : ℕ, F k φ := by
    intro φ _
    have hsin : 𝒯        φ ^ 2 ≤ 1 := 𝔣                  φ
    have hz : |t * 𝒯        φ ^ 2| < 1 := by
      rw [abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
      nlinarith
    have hs := hasSum_one_sub_sqrt_inv hz
    rw [← hs.tsum_eq]
    refine tsum_congr fun k => ?_
    dsimp [F]
    rw [mul_pow, ← pow_mul, mul_comm 2 k]
    ring
  have hcongr : (∫ φ in Set.Ioo (0 : ℝ) (π / 2), 1 / 𝒜         (1 - t * 𝒯        φ ^ 2)) =
      ∫ φ in Set.Ioo (0 : ℝ) (π / 2), ∑' k : ℕ, F k φ :=
    𝒥                                   measurableSet_Ioo hpt
  rw [hcongr]
  have hF_int : ∀ k : ℕ, 𝒽                        (F k) (𝓿.restrict                    (Set.Ioo (0 : ℝ) (π / 2))) := by
    intro k
    exact (((𝓚.pow                   (2 * k)).const_mul _).integrableOn_Icc).mono_set 𝓦                      
  have hF_norm_eq : ∀ k : ℕ,
      (∫ φ in Set.Ioo (0 : ℝ) (π / 2), ‖F k φ‖) = (π / 2) * (fCoeff k * t ^ k) := by
    intro k
    have hnn : ∀ φ : ℝ, ‖F k φ‖ = F k φ := fun φ => by
      rw [𝒞               , abs_of_nonneg]
      dsimp [F]
      have hsq : 0 ≤ 𝒯        φ ^ (2 * k) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
      positivity
    simp_rw [hnn]
    dsimp [F]
    rw [𝒰                               , integral_sin_pow_even_Ioo]
    unfold fCoeff
    have h16 : (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [h16]
    ring
  have hF_sum : Summable fun k : ℕ => ∫ φ in Set.Ioo (0 : ℝ) (π / 2), ‖F k φ‖ := by
    simp_rw [hF_norm_eq]
    exact (summable_fSeries (by rw [abs_of_nonneg ht0]; exact ht1)).mul_left (π / 2)
  rw [← 𝓐                                                     hF_int hF_sum]
  have hterm : ∀ k : ℕ, (∫ φ in Set.Ioo (0 : ℝ) (π / 2), F k φ) = (π / 2) * (fCoeff k * t ^ k) := by
    intro k
    dsimp [F]
    rw [𝒰                               , integral_sin_pow_even_Ioo]
    unfold fCoeff
    have h16 : (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [h16]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  unfold fSeries
  ring

private lemma theta3_sq_eq_fSeries {u : ℝ} (hu : 0 < u) :
    (theta3 (I * (u : ℂ))).re ^ 2 = fSeries (tVal u) := by
  set a : ℝ := (theta3 (I * (u : ℂ))).re ^ 2
  set g : ℝ := (theta4 (I * (u : ℂ))).re ^ 2
  have ha : 0 < a := pow_pos (zero_lt_one.trans (theta3_pure_imag_re_pos hu)) 2
  have hg : 0 < g := pow_pos (theta4_pure_imag_re_pos hu) 2
  have hga : g / a = 𝒜         (1 - tVal u) := by
    have hsq : (g / a) ^ 2 = 1 - tVal u := by
      unfold tVal bVal
      dsimp [a, g]
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
      ring
    rw [← hsq, 𝒹            (div_pos hg ha).le]
  have h1 : agmIntFull a g = π := agmIntFull_theta hu
  have h2 : agmIntFull a g = a⁻¹ * agmIntFull 1 (𝒜         (1 - tVal u)) := by
    have := agmIntFull_scale ha (a := 1) (g := g / a)
    rw [mul_one, mul_div_cancel₀ _ ha.ne', hga] at this
    exact this
  rw [h2, agmIntFull_one_sqrt_eq_tsum (tVal_pos hu).le (tVal_lt_one hu)] at h1
  have hpi : π ≠ 0 := pi_pos.ne'
  have : a * (a⁻¹ * (π * fSeries (tVal u))) = a * π := congrArg (a * ·) h1
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
  exact (mul_left_cancel₀ hpi (by linarith)).symm

private lemma period_ratio_eq {u : ℝ} (hu : 0 < u) :
    u = fSeries (1 - tVal u) / fSeries (tVal u) := by
  have hinv := congrArg 𝓻          (theta3_pure_imag_inv hu)
  simp only [𝓏                    ] at hinv
  have hsq : (theta3 (I * ((1 / u : ℝ) : ℂ))).re ^ 2 = u * (theta3 (I * (u : ℂ))).re ^ 2 := by
    rw [hinv, mul_pow, 𝒪            hu.le]
  rw [theta3_sq_eq_fSeries (one_div_pos.mpr hu), theta3_sq_eq_fSeries hu, tVal_inv hu] at hsq
  have hfpos : 0 < fSeries (tVal u) := by
    rw [← theta3_sq_eq_fSeries hu]
    exact pow_pos (zero_lt_one.trans (theta3_pure_imag_re_pos hu)) 2
  have h1t : bVal u = 1 - tVal u := by unfold tVal; ring
  rw [h1t] at hsq
  exact (eq_div_iff hfpos.ne').mpr hsq.symm

private lemma tVal_lt_half {u : ℝ} (hu : 1 < u) : tVal u < 1 / 2 := by
  have hu0 : 0 < u := by linarith
  have hfpos : 0 < fSeries (tVal u) := by
    rw [← theta3_sq_eq_fSeries hu0]
    exact pow_pos (zero_lt_one.trans (theta3_pure_imag_re_pos hu0)) 2
  have hgt : fSeries (tVal u) < fSeries (1 - tVal u) := by
    have hpr := period_ratio_eq hu0
    have hmul : u * fSeries (tVal u) = fSeries (1 - tVal u) := (eq_div_iff hfpos.ne').mp hpr
    nlinarith
  by_contra hge
  push Not at hge
  have hle : 1 - tVal u ≤ tVal u := by linarith
  have hmem1 : 1 - tVal u ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [tVal_lt_one hu0], by linarith [tVal_pos hu0]⟩
  have hmem2 : tVal u ∈ Set.Ico (0 : ℝ) 1 := ⟨(tVal_pos hu0).le, tVal_lt_one hu0⟩
  have := fSeries_strictMono.monotoneOn hmem1 hmem2 hle
  linarith

private lemma half_lt_bVal {u : ℝ} (hu : 1 < u) : 1 / 2 < bVal u := by
  have := tVal_lt_half hu
  unfold tVal at this
  linarith

/-
### Part 4: Clausen's identity via 3rd-order ODE and analytic continuation
-/

private lemma summable_powerSeries_ball {a : ℕ → ℝ} {R C : ℝ} {d : ℕ}
    (hR : 0 < R) (ha : ∀ k : ℕ, |a k| * R ^ k ≤ C * ((k : ℝ) + 1) ^ d)
    {t : ℝ} (ht : |t| < R) :
    Summable fun k : ℕ => a k * t ^ k := by
  have hq : ‖|t| / R‖ < 1 := by
    rw [𝒞               , abs_of_nonneg (div_nonneg (abs_nonneg t) hR.le)]
    exact (div_lt_one hR).mpr ht
  have hdom : Summable fun k : ℕ => (max C 0 * (2 : ℝ) ^ d) * (((k : ℝ) ^ d + 1) * (|t| / R) ^ k) := by
    have h1 : Summable fun k : ℕ => (k : ℝ) ^ d * (|t| / R) ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one d hq
    have h2 : Summable fun k : ℕ => (|t| / R) ^ k :=
      summable_geometric_of_lt_one (div_nonneg (abs_nonneg t) hR.le) ((div_lt_one hR).mpr ht)
    have hadd := h1.add h2
    refine (hadd.mul_left (max C 0 * (2 : ℝ) ^ d)).congr fun k => ?_
    ring
  refine Summable.of_norm_bounded hdom fun k => ?_
  rw [𝒞               , abs_mul, abs_pow]
  have hRk : 0 < R ^ k := pow_pos hR k
  have hdiv : |a k| * |t| ^ k = (|a k| * R ^ k) * (|t| / R) ^ k := by
    rw [div_pow]; field_simp [hRk.ne']
  rw [hdiv]
  have hpow_le : ((k : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * ((k : ℝ) ^ d + 1) := by
    by_cases hk : (k : ℝ) ≤ 1
    · have h1 : (k : ℝ) + 1 ≤ 2 := by linarith
      have h2 : ((k : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      nlinarith [pow_nonneg (𝒬               k : (0 : ℝ) ≤ k) d, pow_pos (by norm_num : (0 : ℝ) < 2) d]
    · push Not at hk
      have h1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
      have h2 : ((k : ℝ) + 1) ^ d ≤ (2 * (k : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      rw [mul_pow] at h2
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
  have hC : C * ((k : ℝ) + 1) ^ d ≤ max C 0 * ((2 : ℝ) ^ d * ((k : ℝ) ^ d + 1)) := by
    calc C * ((k : ℝ) + 1) ^ d ≤ max C 0 * ((k : ℝ) + 1) ^ d :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ ≤ max C 0 * ((2 : ℝ) ^ d * ((k : ℝ) ^ d + 1)) :=
          mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0)
  calc (|a k| * R ^ k) * (|t| / R) ^ k
      ≤ (C * ((k : ℝ) + 1) ^ d) * (|t| / R) ^ k :=
        mul_le_mul_of_nonneg_right (ha k) (by positivity)
    _ ≤ (max C 0 * ((2 : ℝ) ^ d * ((k : ℝ) ^ d + 1))) * (|t| / R) ^ k :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (max C 0 * (2 : ℝ) ^ d) * (((k : ℝ) ^ d + 1) * (|t| / R) ^ k) := by ring

private lemma hasDerivAt_powerSeries_ball {a : ℕ → ℝ} {R C : ℝ} {d : ℕ}
    (hR : 0 < R) (ha : ∀ k : ℕ, |a k| * R ^ k ≤ C * ((k : ℝ) + 1) ^ d)
    {t : ℝ} (ht : |t| < R) :
    HasDerivAt (fun x : ℝ => ∑' k : ℕ, a k * x ^ k)
      (∑' k : ℕ, ((k : ℝ) + 1) * a (k + 1) * t ^ k) t := by
  set r : ℝ := (|t| + R) / 2
  have htr : |t| < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrpos : 0 < r := by linarith [abs_nonneg t]
  have hq : ‖r / R‖ < 1 := by
    rw [𝒞               , abs_of_pos (div_pos hrpos hR)]
    exact (div_lt_one hR).mpr hrR
  let u : ℕ → ℝ := fun k =>
    (max C 0 * (2 : ℝ) ^ (d + 1) / R) * (((k : ℝ) ^ (d + 1) + 1) * (r / R) ^ (k - 1))
  have hu : Summable u := by
    have h1 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (d + 1) * (r / R) ^ k := by
      have hdom : Summable fun k : ℕ => (2 : ℝ) ^ (d + 1) * (((k : ℝ) ^ (d + 1) + 1) * (r / R) ^ k) := by
        have ha1 := summable_pow_mul_geometric_of_norm_lt_one (d + 1) hq
        have ha2 := summable_geometric_of_lt_one (div_pos hrpos hR).le ((div_lt_one hR).mpr hrR)
        refine ((ha1.add ha2).mul_left ((2 : ℝ) ^ (d + 1))).congr fun k => ?_
        ring
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom
      have hpow_le : ((k : ℝ) + 1) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) * ((k : ℝ) ^ (d + 1) + 1) := by
        by_cases hk : (k : ℝ) ≤ 1
        · have hle : ((k : ℝ) + 1) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) (d + 1)
          nlinarith [pow_nonneg (𝒬               k : (0 : ℝ) ≤ k) (d + 1),
            pow_pos (by norm_num : (0 : ℝ) < 2) (d + 1)]
        · push Not at hk
          have hle : ((k : ℝ) + 1) ^ (d + 1) ≤ (2 * (k : ℝ)) ^ (d + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) (d + 1)
          rw [mul_pow] at hle
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (d + 1)]
      push_cast
      nlinarith [pow_nonneg (div_pos hrpos hR).le k]
    have hshift : Summable fun k : ℕ => u (k + 1) := by
      have h2 := summable_geometric_of_lt_one (div_pos hrpos hR).le ((div_lt_one hR).mpr hrR)
      refine ((h1.add h2).mul_left (max C 0 * (2 : ℝ) ^ (d + 1) / R)).congr fun k => ?_
      dsimp [u]
      ring
    exact (summable_nat_add_iff 1).mp hshift
  have htsum := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r)
    (g := fun k x => a k * x ^ k)
    (g' := fun k x => a k * ((k : ℝ) * x ^ (k - 1)))
    (y₀ := 0) (y := t) hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => by
      have hp := (hasDerivAt_pow k y).const_mul (a k)
      exact hp)
    (fun k y hy => by
      cases k with
      | zero =>
        simp only [𝒶            , zero_mul, mul_zero, norm_zero]
        dsimp [u]; positivity
      | succ k =>
        simp only [𝓶                 , 𝒞               , abs_mul, abs_pow,
          abs_of_nonneg (𝒬               (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        have hyr : |y| ≤ r := (abs_lt.mpr hy).le
        have hy_pow : |y| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg y) hyr k
        have hRk : 0 < R ^ (k + 1) := pow_pos hR (k + 1)
        have ha' := ha (k + 1)
        have hstep1 : |a (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k) ≤
            (|a (k + 1)| * R ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) / R * (r / R) ^ k) := by
          have hrk : (|a (k + 1)| * R ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) / R * (r / R) ^ k) =
              |a (k + 1)| * (((k + 1 : ℕ) : ℝ) * r ^ k) := by
            rw [div_pow, pow_succ]
            field_simp [hR.ne', (pow_pos hR k).ne']
          rw [hrk]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hy_pow (𝒬               _)) (abs_nonneg _)
        have hstep2 : (|a (k + 1)| * R ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) / R * (r / R) ^ k) ≤
            (C * (((k + 1 : ℕ) : ℝ) + 1) ^ d) * (((k + 1 : ℕ) : ℝ) / R * (r / R) ^ k) := by
          exact mul_le_mul_of_nonneg_right ha' (by positivity)
        have hstep3 : C * (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ) ≤
            max C 0 * (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1) := by
          have hle1 : (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast 𝓠            k
            linarith
          have hpow : (((k + 1 : ℕ) : ℝ) + 1) ^ d ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ d :=
            pow_le_pow_left₀ (by positivity) hle1 d
          rw [mul_pow] at hpow
          have hmul : (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1) := by
            calc (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ)
                ≤ (2 : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hpow (by positivity)
              _ = (2 : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
              _ ≤ (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1) := by
                  rw [pow_succ (2 : ℝ) d]
                  have h0 : 0 ≤ (2 : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ (d + 1) := by positivity
                  have h2 : 0 ≤ (2 : ℝ) ^ d := by positivity
                  nlinarith
          calc C * (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ)
              ≤ max C 0 * ((((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
            _ ≤ max C 0 * ((2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1)) :=
                mul_le_mul_of_nonneg_left hmul (le_max_right C 0)
            _ = max C 0 * (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1) := by ring
        calc |a (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k)
            ≤ (C * (((k + 1 : ℕ) : ℝ) + 1) ^ d) * (((k + 1 : ℕ) : ℝ) / R * (r / R) ^ k) :=
              hstep1.trans hstep2
          _ = (C * (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ)) * ((r / R) ^ k / R) := by ring
          _ ≤ (max C 0 * (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1)) *
                ((r / R) ^ k / R) :=
              mul_le_mul_of_nonneg_right hstep3 (by positivity)
          _ = u (k + 1) := by dsimp [u]; ring)
    (by simp [hrpos])
    (summable_powerSeries_ball hR ha (by simpa using hR))
    (abs_lt.mp htr)
  have hsum_eq : (∑' k : ℕ, a k * ((k : ℝ) * t ^ (k - 1))) =
      ∑' k : ℕ, ((k : ℝ) + 1) * a (k + 1) * t ^ k := by
    have hs : Summable fun k : ℕ => a k * ((k : ℝ) * t ^ (k - 1)) := by
      refine Summable.of_norm_bounded hu fun k => ?_
      cases k with
      | zero => simp [u]; positivity
      | succ k =>
        have hmem : t ∈ Set.Ioo (-r) r := abs_lt.mp htr
        simp only [𝓶                 , 𝒞               , abs_mul, abs_pow,
          abs_of_nonneg (𝒬               (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        have hy_pow : |t| ^ k ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg t) htr.le k
        have ha' := ha (k + 1)
        have hstep1 : |a (k + 1)| * (((k + 1 : ℕ) : ℝ) * |t| ^ k) ≤
            (|a (k + 1)| * R ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) / R * (r / R) ^ k) := by
          have hrk : (|a (k + 1)| * R ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) / R * (r / R) ^ k) =
              |a (k + 1)| * (((k + 1 : ℕ) : ℝ) * r ^ k) := by
            rw [div_pow, pow_succ]
            field_simp [hR.ne', (pow_pos hR k).ne']
          rw [hrk]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hy_pow (𝒬               _)) (abs_nonneg _)
        have hstep2 := mul_le_mul_of_nonneg_right ha'
          (show 0 ≤ ((k + 1 : ℕ) : ℝ) / R * (r / R) ^ k by positivity)
        have hstep3 : C * (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ) ≤
            max C 0 * (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1) := by
          have hle1 : (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast 𝓠            k
            linarith
          have hpow : (((k + 1 : ℕ) : ℝ) + 1) ^ d ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ d :=
            pow_le_pow_left₀ (by positivity) hle1 d
          rw [mul_pow] at hpow
          have hmul : (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1) := by
            calc (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ)
                ≤ (2 : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hpow (by positivity)
              _ = (2 : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
              _ ≤ (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1) := by
                  rw [pow_succ (2 : ℝ) d]
                  have h0 : 0 ≤ (2 : ℝ) ^ d * ((k + 1 : ℕ) : ℝ) ^ (d + 1) := by positivity
                  have h2 : 0 ≤ (2 : ℝ) ^ d := by positivity
                  nlinarith
          calc C * (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ)
              ≤ max C 0 * ((((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
            _ ≤ max C 0 * ((2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1)) :=
                mul_le_mul_of_nonneg_left hmul (le_max_right C 0)
            _ = max C 0 * (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1) := by ring
        calc |a (k + 1)| * (((k + 1 : ℕ) : ℝ) * |t| ^ k)
            ≤ (C * (((k + 1 : ℕ) : ℝ) + 1) ^ d) * (((k + 1 : ℕ) : ℝ) / R * (r / R) ^ k) :=
              hstep1.trans hstep2
          _ = (C * (((k + 1 : ℕ) : ℝ) + 1) ^ d * ((k + 1 : ℕ) : ℝ)) * ((r / R) ^ k / R) := by ring
          _ ≤ (max C 0 * (2 : ℝ) ^ (d + 1) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) + 1)) *
                ((r / R) ^ k / R) :=
              mul_le_mul_of_nonneg_right hstep3 (by positivity)
          _ = u (k + 1) := by dsimp [u]; ring
    rw [hs.tsum_eq_zero_add]
    simp only [𝒶            , zero_mul, mul_zero, zero_add, 𝓶                 , 𝓪           ,
      𝓀           ]
    refine tsum_congr fun k => by ring
  rw [hsum_eq] at htsum
  exact htsum

private lemma hasFPowerSeriesOnBall_of_bound {a : ℕ → ℝ} (ha : ∀ k : ℕ, |a k| ≤ 1) :
    HasFPowerSeriesOnBall (fun x : ℝ => ∑' k : ℕ, a k * x ^ k)
      (FormalMultilinearSeries.ofScalars ℝ a) 0 1 := by
  refine ⟨?_, zero_lt_one, ?_⟩
  · have hrad := (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_bound 1 (r := 1) fun n => by
      simp only [NNReal.coe_one, one_pow, mul_one]
      refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
      simp only [FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, 𝒞               , abs_mul,
        one_mul, List.prod_ofFn, 𝕲              ]
      exact mul_le_of_le_one_left (𝕰                  fun _ _ => abs_nonneg _) (ha n)
    simpa using hrad
  · intro y hy
    have hy1 : |y| < 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, 𝒞               , 𝓎                    ] at hy
      exact hy
    have hs : Summable fun k : ℕ => a k * y ^ k :=
      summable_powerSeries_ball (R := 1) (C := 1) (d := 0) one_pos (fun k => by simpa using ha k) hy1
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs.hasSum

private noncomputable def fDeriv1 (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * fCoeff (k + 1) * t ^ k

private noncomputable def fDeriv2 (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * fCoeff (k + 2) * t ^ k

private noncomputable def fDeriv3 (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * fCoeff (k + 3) * t ^ k

private lemma hasDerivAt_fSeries {t : ℝ} (ht : |t| < 1) :
    HasDerivAt fSeries (fDeriv1 t) t :=
  hasDerivAt_powerSeries_ball (R := 1) (C := 1) (d := 0) one_pos
    (fun k => by simp [abs_of_nonneg (fCoeff_nonneg k), fCoeff_le_one k]) ht

private lemma hasDerivAt_fDeriv1 {t : ℝ} (ht : |t| < 1) :
    HasDerivAt fDeriv1 (fDeriv2 t) t := by
  have h := hasDerivAt_powerSeries_ball (a := fun k => ((k : ℝ) + 1) * fCoeff (k + 1))
    (R := 1) (C := 1) (d := 1) one_pos
    (fun k => by
      rw [one_pow, mul_one, pow_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
        abs_of_nonneg (fCoeff_nonneg _)]
      nlinarith [fCoeff_le_one (k + 1)]) ht
  refine h.congr_deriv ?_
  unfold fDeriv2
  refine tsum_congr fun k => by push_cast; ring

private lemma hasDerivAt_fDeriv2 {t : ℝ} (ht : |t| < 1) :
    HasDerivAt fDeriv2 (fDeriv3 t) t := by
  have h := hasDerivAt_powerSeries_ball
    (a := fun k => ((k : ℝ) + 2) * ((k : ℝ) + 1) * fCoeff (k + 2))
    (R := 1) (C := 2) (d := 2) one_pos
    (fun k => by
      rw [one_pow, mul_one, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
        abs_of_nonneg (fCoeff_nonneg _)]
      have h1 : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith [𝒬               (α := ℝ) k]
      have h2 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [fCoeff_le_one (k + 2)]) ht
  refine h.congr_deriv ?_
  unfold fDeriv3
  refine tsum_congr fun k => by push_cast; ring

private lemma fCoeff_recurrence (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 * fCoeff (k + 1) = ((k : ℝ) + 1 / 2) ^ 2 * fCoeff k := by
  have hcb : ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      ((2 * k).choose k : ℝ) * (2 * (2 * (k : ℝ) + 1)) := by
    exact_mod_cast centralBinom_mul_succ k
  unfold fCoeff
  rw [pow_succ, mul_div_assoc', mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
  have hsq : (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) ^ 2 =
      (((2 * k).choose k : ℝ) * (2 * (2 * (k : ℝ) + 1))) ^ 2 := by rw [hcb]
  linear_combination (16 : ℝ) ^ k * hsq

private lemma fSeries_ode {t : ℝ} (ht : |t| < 1) :
    t * (1 - t) * fDeriv2 t + (1 - 2 * t) * fDeriv1 t - (1 / 4) * fSeries t = 0 := by
  have hs0 : Summable fun k : ℕ => fCoeff k * t ^ k :=
    summable_fSeries ht
  have hs1 : Summable fun k : ℕ => ((k : ℝ) + 1) * fCoeff (k + 1) * t ^ k :=
    summable_powerSeries_ball (R := 1) (C := 1) (d := 1) one_pos
      (fun k => by
        rw [one_pow, mul_one, pow_one, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (fCoeff_nonneg _)]
        nlinarith [fCoeff_le_one (k + 1)]) ht
  have hs2 : Summable fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * fCoeff (k + 2) * t ^ k :=
    summable_powerSeries_ball (R := 1) (C := 2) (d := 2) one_pos
      (fun k => by
        rw [one_pow, mul_one, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
          abs_of_nonneg (fCoeff_nonneg _)]
        have h1 : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith [𝒬               (α := ℝ) k]
        have h2 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith [fCoeff_le_one (k + 2)]) ht
  have ht_f2 : t * fDeriv2 t = ∑' k : ℕ, (k : ℝ) * ((k : ℝ) + 1) * fCoeff (k + 1) * t ^ k := by
    unfold fDeriv2
    rw [← tsum_mul_left]
    have hshift : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) + 1) * fCoeff (k + 1) * t ^ k := by
      rw [← summable_nat_add_iff 1]
      refine (hs2.mul_left t).congr fun k => by push_cast; rw [pow_succ]; ring
    rw [hshift.tsum_eq_zero_add]
    simp only [𝒶            , zero_mul, zero_add]
    refine tsum_congr fun k => by push_cast; rw [pow_succ]; ring
  have ht2_f2 : t ^ 2 * fDeriv2 t = ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * fCoeff k * t ^ k := by
    unfold fDeriv2
    rw [← tsum_mul_left]
    have hshift : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * fCoeff k * t ^ k := by
      rw [← summable_nat_add_iff 2]
      refine (hs2.mul_left (t ^ 2)).congr fun k => by
        push_cast; rw [pow_add]; ring
    rw [hshift.tsum_eq_zero_add]
    simp only [𝒶            , zero_mul, zero_add]
    have hshift1 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * fCoeff (k + 1) * t ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr hshift
    rw [hshift1.tsum_eq_zero_add]
    simp only [𝓀           , sub_self, mul_zero, zero_mul, zero_add]
    refine tsum_congr fun k => by
      push_cast; rw [pow_add]; ring
  have ht_f1 : t * fDeriv1 t = ∑' k : ℕ, (k : ℝ) * fCoeff k * t ^ k := by
    unfold fDeriv1
    rw [← tsum_mul_left]
    have hshift : Summable fun k : ℕ => (k : ℝ) * fCoeff k * t ^ k := by
      rw [← summable_nat_add_iff 1]
      refine (hs1.mul_left t).congr fun k => by push_cast; rw [pow_succ]; ring
    rw [hshift.tsum_eq_zero_add]
    simp only [𝒶            , zero_mul, zero_add]
    refine tsum_congr fun k => by push_cast; rw [pow_succ]; ring
  have ha : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) + 1) * fCoeff (k + 1) * t ^ k := by
    rw [← summable_nat_add_iff 1]
    refine (hs2.mul_left t).congr fun k => by push_cast; rw [pow_succ]; ring
  have hb : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * fCoeff k * t ^ k := by
    rw [← summable_nat_add_iff 2]
    refine (hs2.mul_left (t ^ 2)).congr fun k => by push_cast; rw [pow_add]; ring
  have hc : Summable fun k : ℕ => (k : ℝ) * fCoeff k * t ^ k := by
    rw [← summable_nat_add_iff 1]
    refine (hs1.mul_left t).congr fun k => by push_cast; rw [pow_succ]; ring
  calc t * (1 - t) * fDeriv2 t + (1 - 2 * t) * fDeriv1 t - (1 / 4) * fSeries t
      = t * fDeriv2 t - t ^ 2 * fDeriv2 t + fDeriv1 t - 2 * (t * fDeriv1 t) - (1 / 4) * fSeries t := by ring
    _ = (∑' k : ℕ, (k : ℝ) * ((k : ℝ) + 1) * fCoeff (k + 1) * t ^ k)
        - (∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * fCoeff k * t ^ k)
        + (∑' k : ℕ, ((k : ℝ) + 1) * fCoeff (k + 1) * t ^ k)
        - (∑' k : ℕ, 2 * ((k : ℝ) * fCoeff k * t ^ k))
        - (∑' k : ℕ, (1 / 4) * (fCoeff k * t ^ k)) := by
          rw [ht_f2, ht2_f2, ht_f1, fSeries, ← tsum_mul_left, ← tsum_mul_left]; rfl
    _ = ∑' k : ℕ, (((k : ℝ) + 1) ^ 2 * fCoeff (k + 1) - ((k : ℝ) + 1 / 2) ^ 2 * fCoeff k) * t ^ k := by
          rw [← ha.tsum_sub hb, ← (ha.sub hb).tsum_add hs1,
            ← ((ha.sub hb).add hs1).tsum_sub (hc.mul_left 2),
            ← (((ha.sub hb).add hs1).sub (hc.mul_left 2)).tsum_sub (hs0.mul_left (1 / 4))]
          refine tsum_congr fun k => by ring
    _ = 0 := by
          simp_rw [fCoeff_recurrence, sub_self, zero_mul, tsum_zero]

private lemma fSeries_ode_deriv {t : ℝ} (ht : |t| < 1) :
    t * (1 - t) * fDeriv3 t + 2 * (1 - 2 * t) * fDeriv2 t - (9 / 4) * fDeriv1 t = 0 := by
  have hd : HasDerivAt
      (fun x : ℝ => x * (1 - x) * fDeriv2 x + (1 - 2 * x) * fDeriv1 x - (1 / 4) * fSeries x)
      (((1 - 2 * t) * fDeriv2 t + t * (1 - t) * fDeriv3 t) +
        ((-2) * fDeriv1 t + (1 - 2 * t) * fDeriv2 t) - (1 / 4) * fDeriv1 t) t := by
    have hp1 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * t) t :=
      ((hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).congr_deriv
        (by simp; ring)
    have hp2 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv (by ring)
    have h1 := hp1.mul (hasDerivAt_fDeriv2 ht)
    have h2 := hp2.mul (hasDerivAt_fDeriv1 ht)
    have h3 := (hasDerivAt_fSeries ht).const_mul (1 / 4 : ℝ)
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hev : (fun x : ℝ => x * (1 - x) * fDeriv2 x + (1 - 2 * x) * fDeriv1 x - (1 / 4) * fSeries x)
      =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds (abs_lt.mp ht)
    filter_upwards [hmem] with x hx
    exact fSeries_ode (abs_lt.mpr hx)
  have hd0 : HasDerivAt
      (fun x : ℝ => x * (1 - x) * fDeriv2 x + (1 - 2 * x) * fDeriv1 x - (1 / 4) * fSeries x) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have heq := hd.unique hd0
  linarith

private noncomputable def gCoeff (k : ℕ) : ℝ :=
  ((2 * k).choose k : ℝ) ^ 3 / 64 ^ k

private noncomputable def gSeries (x : ℝ) : ℝ :=
  ∑' k : ℕ, gCoeff k * x ^ k

private noncomputable def gDeriv1 (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * gCoeff (k + 1) * x ^ k

private noncomputable def gDeriv2 (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * gCoeff (k + 2) * x ^ k

private noncomputable def gDeriv3 (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * gCoeff (k + 3) * x ^ k

private lemma gCoeff_nonneg (k : ℕ) : 0 ≤ gCoeff k := by
  unfold gCoeff; positivity

private lemma gCoeff_le_one (k : ℕ) : gCoeff k ≤ 1 := by
  have h := centralBinom_div_four_pow_le_one k
  have h0 : 0 ≤ ((2 * k).choose k : ℝ) / 4 ^ k := by positivity
  have hcb : (((2 * k).choose k : ℝ) / 4 ^ k) ^ 3 ≤ 1 ^ 3 :=
    pow_le_pow_left₀ h0 h 3
  have heq : (((2 * k).choose k : ℝ) / 4 ^ k) ^ 3 = gCoeff k := by
    unfold gCoeff
    rw [div_pow, ← pow_mul, mul_comm k 3, pow_mul]
    norm_num
  linarith

private lemma gCoeff_recurrence (k : ℕ) :
    ((k : ℝ) + 1) ^ 3 * gCoeff (k + 1) = ((k : ℝ) + 1 / 2) ^ 3 * gCoeff k := by
  have hcb : ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      ((2 * k).choose k : ℝ) * (2 * (2 * (k : ℝ) + 1)) := by
    exact_mod_cast centralBinom_mul_succ k
  unfold gCoeff
  rw [pow_succ, mul_div_assoc', mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
  have hcube : (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) ^ 3 =
      (((2 * k).choose k : ℝ) * (2 * (2 * (k : ℝ) + 1))) ^ 3 := by rw [hcb]
  linear_combination (64 : ℝ) ^ k * hcube

private lemma hasDerivAt_gSeries {x : ℝ} (hx : |x| < 1) :
    HasDerivAt gSeries (gDeriv1 x) x :=
  hasDerivAt_powerSeries_ball (R := 1) (C := 1) (d := 0) one_pos
    (fun k => by simp [abs_of_nonneg (gCoeff_nonneg k), gCoeff_le_one k]) hx

private lemma hasDerivAt_gDeriv1 {x : ℝ} (hx : |x| < 1) :
    HasDerivAt gDeriv1 (gDeriv2 x) x := by
  have h := hasDerivAt_powerSeries_ball (a := fun k => ((k : ℝ) + 1) * gCoeff (k + 1))
    (R := 1) (C := 1) (d := 1) one_pos
    (fun k => by
      rw [one_pow, mul_one, pow_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
        abs_of_nonneg (gCoeff_nonneg _)]
      nlinarith [gCoeff_le_one (k + 1)]) hx
  refine h.congr_deriv ?_
  unfold gDeriv2
  refine tsum_congr fun k => by push_cast; ring

private lemma hasDerivAt_gDeriv2 {x : ℝ} (hx : |x| < 1) :
    HasDerivAt gDeriv2 (gDeriv3 x) x := by
  have h := hasDerivAt_powerSeries_ball
    (a := fun k => ((k : ℝ) + 2) * ((k : ℝ) + 1) * gCoeff (k + 2))
    (R := 1) (C := 2) (d := 2) one_pos
    (fun k => by
      rw [one_pow, mul_one, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
        abs_of_nonneg (gCoeff_nonneg _)]
      have h1 : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith [𝒬               (α := ℝ) k]
      have h2 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [gCoeff_le_one (k + 2)]) hx
  refine h.congr_deriv ?_
  unfold gDeriv3
  refine tsum_congr fun k => by push_cast; ring

private lemma gSeries_ode {x : ℝ} (hx : |x| < 1) :
    x ^ 2 * (1 - x) * gDeriv3 x + 3 * x * (1 - 3 * x / 2) * gDeriv2 x +
      (1 - 13 * x / 4) * gDeriv1 x - (1 / 8) * gSeries x = 0 := by
  have hs0 : Summable fun k : ℕ => gCoeff k * x ^ k :=
    summable_powerSeries_ball (R := 1) (C := 1) (d := 0) one_pos
      (fun k => by simp [abs_of_nonneg (gCoeff_nonneg k), gCoeff_le_one k]) hx
  have hs1 : Summable fun k : ℕ => ((k : ℝ) + 1) * gCoeff (k + 1) * x ^ k :=
    summable_powerSeries_ball (R := 1) (C := 1) (d := 1) one_pos
      (fun k => by
        rw [one_pow, mul_one, pow_one, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (gCoeff_nonneg _)]
        nlinarith [gCoeff_le_one (k + 1)]) hx
  have hs2 : Summable fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * gCoeff (k + 2) * x ^ k :=
    summable_powerSeries_ball (R := 1) (C := 2) (d := 2) one_pos
      (fun k => by
        rw [one_pow, mul_one, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
          abs_of_nonneg (gCoeff_nonneg _)]
        have h1 : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith [𝒬               (α := ℝ) k]
        have h2 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith [gCoeff_le_one (k + 2)]) hx
  have hs3 : Summable fun k : ℕ =>
      ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * gCoeff (k + 3) * x ^ k :=
    summable_powerSeries_ball (R := 1) (C := 6) (d := 3) one_pos
      (fun k => by
        rw [one_pow, mul_one, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
          abs_of_nonneg (gCoeff_nonneg _)]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := 𝒬               k
        have h1 : ((k : ℝ) + 3) ≤ 3 * ((k : ℝ) + 1) := by linarith
        have h2 : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith
        have h3 : ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ 6 * ((k : ℝ) + 1) ^ 3 := by
          have h12 : ((k : ℝ) + 3) * ((k : ℝ) + 2) ≤ (3 * ((k : ℝ) + 1)) * (2 * ((k : ℝ) + 1)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have h123 := mul_le_mul_of_nonneg_right h12 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
          linarith
        exact mul_le_of_le_one_right (by positivity) (gCoeff_le_one (k + 3)) |>.trans h3) hx
  have hA_sum : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) * gCoeff (k + 1) * x ^ k := by
    rw [← summable_nat_add_iff 2]
    refine (hs3.mul_left (x ^ 2)).congr fun k => by push_cast; rw [pow_add]; ring
  have hB_sum : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * gCoeff k * x ^ k := by
    rw [← summable_nat_add_iff 3]
    refine (hs3.mul_left (x ^ 3)).congr fun k => by push_cast; rw [pow_add]; ring
  have hC_sum : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) + 1) * gCoeff (k + 1) * x ^ k := by
    rw [← summable_nat_add_iff 1]
    refine (hs2.mul_left x).congr fun k => by push_cast; rw [pow_succ]; ring
  have hD_sum : Summable fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * gCoeff k * x ^ k := by
    rw [← summable_nat_add_iff 2]
    refine (hs2.mul_left (x ^ 2)).congr fun k => by push_cast; rw [pow_add]; ring
  have hE_sum : Summable fun k : ℕ => (k : ℝ) * gCoeff k * x ^ k := by
    rw [← summable_nat_add_iff 1]
    refine (hs1.mul_left x).congr fun k => by push_cast; rw [pow_succ]; ring
  have hx2g3 : x ^ 2 * gDeriv3 x = ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) * gCoeff (k + 1) * x ^ k := by
    unfold gDeriv3
    rw [← tsum_mul_left, hA_sum.tsum_eq_zero_add]
    simp only [𝒶            , zero_mul, zero_add]
    rw [((summable_nat_add_iff 1).mpr hA_sum).tsum_eq_zero_add]
    simp only [𝓀           , sub_self, mul_zero, zero_mul, zero_add]
    refine tsum_congr fun k => by push_cast; rw [pow_add]; ring
  have hx3g3 : x ^ 3 * gDeriv3 x = ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * gCoeff k * x ^ k := by
    unfold gDeriv3
    rw [← tsum_mul_left, hB_sum.tsum_eq_zero_add]
    simp only [𝒶            , zero_mul, zero_add]
    rw [((summable_nat_add_iff 1).mpr hB_sum).tsum_eq_zero_add]
    simp only [𝓀           , sub_self, mul_zero, zero_mul, zero_add]
    rw [((summable_nat_add_iff 2).mpr hB_sum).tsum_eq_zero_add]
    simp only [𝓪           , 𝔵             , zero_add, sub_self, mul_zero, zero_mul]
    refine tsum_congr fun k => by push_cast; rw [pow_add]; ring
  have hxg2 : x * gDeriv2 x = ∑' k : ℕ, (k : ℝ) * ((k : ℝ) + 1) * gCoeff (k + 1) * x ^ k := by
    unfold gDeriv2
    rw [← tsum_mul_left, hC_sum.tsum_eq_zero_add]
    simp only [𝒶            , zero_mul, zero_add]
    refine tsum_congr fun k => by push_cast; rw [pow_succ]; ring
  have hx2g2 : x ^ 2 * gDeriv2 x = ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * gCoeff k * x ^ k := by
    unfold gDeriv2
    rw [← tsum_mul_left, hD_sum.tsum_eq_zero_add]
    simp only [𝒶            , zero_mul, zero_add]
    rw [((summable_nat_add_iff 1).mpr hD_sum).tsum_eq_zero_add]
    simp only [𝓀           , sub_self, mul_zero, zero_mul, zero_add]
    refine tsum_congr fun k => by push_cast; rw [pow_add]; ring
  have hxg1 : x * gDeriv1 x = ∑' k : ℕ, (k : ℝ) * gCoeff k * x ^ k := by
    unfold gDeriv1
    rw [← tsum_mul_left, hE_sum.tsum_eq_zero_add]
    simp only [𝒶            , zero_mul, zero_add]
    refine tsum_congr fun k => by push_cast; rw [pow_succ]; ring
  calc x ^ 2 * (1 - x) * gDeriv3 x + 3 * x * (1 - 3 * x / 2) * gDeriv2 x +
        (1 - 13 * x / 4) * gDeriv1 x - (1 / 8) * gSeries x
      = x ^ 2 * gDeriv3 x - x ^ 3 * gDeriv3 x + 3 * (x * gDeriv2 x) - (9 / 2) * (x ^ 2 * gDeriv2 x)
          + gDeriv1 x - (13 / 4) * (x * gDeriv1 x) - (1 / 8) * gSeries x := by ring
    _ = (∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) * gCoeff (k + 1) * x ^ k)
        - (∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * gCoeff k * x ^ k)
        + (∑' k : ℕ, 3 * ((k : ℝ) * ((k : ℝ) + 1) * gCoeff (k + 1) * x ^ k))
        - (∑' k : ℕ, (9 / 2) * ((k : ℝ) * ((k : ℝ) - 1) * gCoeff k * x ^ k))
        + (∑' k : ℕ, ((k : ℝ) + 1) * gCoeff (k + 1) * x ^ k)
        - (∑' k : ℕ, (13 / 4) * ((k : ℝ) * gCoeff k * x ^ k))
        - (∑' k : ℕ, (1 / 8) * (gCoeff k * x ^ k)) := by
          rw [hx2g3, hx3g3, hxg2, hx2g2, hxg1, gSeries, ← tsum_mul_left, ← tsum_mul_left,
            ← tsum_mul_left, ← tsum_mul_left]; rfl
    _ = ∑' k : ℕ, (((k : ℝ) + 1) ^ 3 * gCoeff (k + 1) - ((k : ℝ) + 1 / 2) ^ 3 * gCoeff k) * x ^ k := by
          rw [← hA_sum.tsum_sub hB_sum,
            ← (hA_sum.sub hB_sum).tsum_add (hC_sum.mul_left 3),
            ← ((hA_sum.sub hB_sum).add (hC_sum.mul_left 3)).tsum_sub (hD_sum.mul_left (9 / 2)),
            ← (((hA_sum.sub hB_sum).add (hC_sum.mul_left 3)).sub (hD_sum.mul_left (9 / 2))).tsum_add hs1,
            ← ((((hA_sum.sub hB_sum).add (hC_sum.mul_left 3)).sub (hD_sum.mul_left (9 / 2))).add hs1).tsum_sub (hE_sum.mul_left (13 / 4)),
            ← (((((hA_sum.sub hB_sum).add (hC_sum.mul_left 3)).sub (hD_sum.mul_left (9 / 2))).add hs1).sub (hE_sum.mul_left (13 / 4))).tsum_sub (hs0.mul_left (1 / 8))]
          refine tsum_congr fun k => by ring
    _ = 0 := by
          simp_rw [gCoeff_recurrence, sub_self, zero_mul, tsum_zero]

private lemma clausen_diff_ode {t : ℝ} (ht : t ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2)) :
    let w := fun z : ℝ => fSeries z ^ 2 - gSeries (4 * z * (1 - z))
    let w1 := deriv w
    let w2 := deriv w1
    let w3 := deriv w2
    t ^ 2 * (1 - t) ^ 2 * w3 t + 3 * t * (1 - t) * (1 - 2 * t) * w2 t +
      (1 - 7 * t * (1 - t)) * w1 t - (1 / 2) * (1 - 2 * t) * w t = 0 := by
  intro w w1 w2 w3
  have ht_abs : ∀ z ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2), |z| < 1 := by
    intro z hz; rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
  have hx_abs : ∀ z ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2), |4 * z * (1 - z)| < 1 := by
    intro z hz
    rw [abs_lt]
    constructor
    · nlinarith [hz.1, hz.2]
    · nlinarith [sq_nonneg (1 - 2 * z), hz.2]
  have hW1 : ∀ z ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2),
      HasDerivAt w (2 * fSeries z * fDeriv1 z - 4 * (1 - 2 * z) * gDeriv1 (4 * z * (1 - z))) z := by
    intro z hz
    have hf := (hasDerivAt_fSeries (ht_abs z hz)).pow 2
    have hpoly : HasDerivAt (fun u : ℝ => 4 * u * (1 - u)) (4 * (1 - 2 * z)) z :=
      (((hasDerivAt_id' z).const_mul 4).mul ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z))).congr_deriv (by simp; ring)
    have hg := (hasDerivAt_gSeries (hx_abs z hz)).comp z hpoly
    exact (hf.sub hg).congr_deriv (by ring)
  have hW1_eq : ∀ z ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2),
      w1 z = 2 * fSeries z * fDeriv1 z - 4 * (1 - 2 * z) * gDeriv1 (4 * z * (1 - z)) :=
    fun z hz => (hW1 z hz).deriv
  have hW2 : ∀ z ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2),
      HasDerivAt w1
        ((2 * fDeriv1 z ^ 2 + 2 * fSeries z * fDeriv2 z) -
          (16 * (1 - 2 * z) ^ 2 * gDeriv2 (4 * z * (1 - z)) - 8 * gDeriv1 (4 * z * (1 - z)))) z := by
    intro z hz
    have hev : w1 =ᶠ[𝓝 z]
        fun u => 2 * fSeries u * fDeriv1 u - 4 * (1 - 2 * u) * gDeriv1 (4 * u * (1 - u)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with u hu
      exact hW1_eq u hu
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hpoly : HasDerivAt (fun u : ℝ => 4 * u * (1 - u)) (4 * (1 - 2 * z)) z :=
      (((hasDerivAt_id' z).const_mul 4).mul ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z))).congr_deriv (by simp; ring)
    have hf1 := ((hasDerivAt_fSeries (ht_abs z hz)).const_mul 2).mul (hasDerivAt_fDeriv1 (ht_abs z hz))
    have h4p : HasDerivAt (fun u : ℝ => 4 * (1 - 2 * u)) (-8) z :=
      (((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id' z).const_mul 2)).const_mul 4).congr_deriv (by ring)
    have hg1 := h4p.mul ((hasDerivAt_gDeriv1 (hx_abs z hz)).comp z hpoly)
    exact (hf1.sub hg1).congr_deriv (by simp; ring)
  have hW2_eq : ∀ z ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2),
      w2 z = (2 * fDeriv1 z ^ 2 + 2 * fSeries z * fDeriv2 z) -
        (16 * (1 - 2 * z) ^ 2 * gDeriv2 (4 * z * (1 - z)) - 8 * gDeriv1 (4 * z * (1 - z))) :=
    fun z hz => (hW2 z hz).deriv
  have hW3 : ∀ z ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2),
      HasDerivAt w2
        ((6 * fDeriv1 z * fDeriv2 z + 2 * fSeries z * fDeriv3 z) -
          (64 * (1 - 2 * z) ^ 3 * gDeriv3 (4 * z * (1 - z)) -
            96 * (1 - 2 * z) * gDeriv2 (4 * z * (1 - z)))) z := by
    intro z hz
    have hev : w2 =ᶠ[𝓝 z] fun u =>
        (2 * fDeriv1 u ^ 2 + 2 * fSeries u * fDeriv2 u) -
          (16 * (1 - 2 * u) ^ 2 * gDeriv2 (4 * u * (1 - u)) - 8 * gDeriv1 (4 * u * (1 - u))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with u hu
      exact hW2_eq u hu
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hpoly : HasDerivAt (fun u : ℝ => 4 * u * (1 - u)) (4 * (1 - 2 * z)) z :=
      (((hasDerivAt_id' z).const_mul 4).mul ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z))).congr_deriv (by simp; ring)
    have hf1 := ((hasDerivAt_fDeriv1 (ht_abs z hz)).pow 2).const_mul 2
    have hf2 := ((hasDerivAt_fSeries (ht_abs z hz)).const_mul 2).mul (hasDerivAt_fDeriv2 (ht_abs z hz))
    have h16p : HasDerivAt (fun u : ℝ => 16 * (1 - 2 * u) ^ 2) (-64 * (1 - 2 * z)) z := by
      have h12 : HasDerivAt (fun u : ℝ => 1 - 2 * u) (-2) z :=
        ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id' z).const_mul 2)).congr_deriv (by ring)
      exact ((h12.pow 2).const_mul 16).congr_deriv (by ring)
    have hg2 := h16p.mul ((hasDerivAt_gDeriv2 (hx_abs z hz)).comp z hpoly)
    have hg1 := ((hasDerivAt_gDeriv1 (hx_abs z hz)).comp z hpoly).const_mul 8
    exact ((hf1.add hf2).sub (hg2.sub hg1)).congr_deriv (by simp; ring)
  dsimp only [w3]
  rw [hW1_eq t ht, hW2_eq t ht, (hW3 t ht).deriv]
  have hE1 := fSeries_ode (ht_abs t ht)
  have hE2 := fSeries_ode_deriv (ht_abs t ht)
  have hMG := gSeries_ode (hx_abs t ht)
  dsimp only [w]
  linear_combination
    (2 * t * (1 - t) * fSeries t) * hE2 +
    (6 * t * (1 - t) * fDeriv1 t + 2 * (1 - 2 * t) * fSeries t) * hE1 -
    (4 * (1 - 2 * t)) * hMG

private lemma powerSeries_deriv1_eq {a : ℕ → ℝ} {R C : ℝ} {w : ℝ → ℝ}
    (hR : 0 < R) (ha : ∀ k : ℕ, |a k| * R ^ k ≤ C * ((k : ℝ) + 1) ^ 0)
    (hw : ∀ z : ℝ, |z| < R → w z = ∑' k : ℕ, a k * z ^ k)
    {z : ℝ} (hz : |z| < R) :
    deriv w z = ∑' k : ℕ, ((k : ℝ) + 1) * a (k + 1) * z ^ k := by
  have hev : w =ᶠ[𝓝 z] fun u => ∑' k : ℕ, a k * u ^ k := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hz)] with u hu
    exact hw u (abs_lt.mpr hu)
  exact ((hasDerivAt_powerSeries_ball hR ha hz).congr_of_eventuallyEq hev).deriv

private lemma powerSeries_deriv2_eq {a : ℕ → ℝ} {R C : ℝ} {w : ℝ → ℝ}
    (hR : 0 < R) (ha : ∀ k : ℕ, |a k| * R ^ k ≤ C * ((k : ℝ) + 1) ^ 0)
    (hw : ∀ z : ℝ, |z| < R → w z = ∑' k : ℕ, a k * z ^ k)
    {z : ℝ} (hz : |z| < R) :
    deriv (deriv w) z = ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * z ^ k := by
  have hev : deriv w =ᶠ[𝓝 z] fun u => ∑' k : ℕ, ((k : ℝ) + 1) * a (k + 1) * u ^ k := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hz)] with u hu
    exact powerSeries_deriv1_eq hR ha hw (abs_lt.mpr hu)
  have hb1 : ∀ k : ℕ, |((k : ℝ) + 1) * a (k + 1)| * R ^ k ≤ (C / R) * ((k : ℝ) + 1) ^ 1 := by
    intro k
    have hk := ha (k + 1)
    simp only [pow_zero, mul_one] at hk
    rw [pow_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have hmul : |a (k + 1)| * R ^ k = (|a (k + 1)| * R ^ (k + 1)) / R := by
      rw [pow_succ]; field_simp [hR.ne']
    calc ((k : ℝ) + 1) * |a (k + 1)| * R ^ k
        = ((k : ℝ) + 1) * ((|a (k + 1)| * R ^ (k + 1)) / R) := by rw [← hmul]; ring
      _ ≤ ((k : ℝ) + 1) * (C / R) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk hR.le) (by positivity)
      _ = (C / R) * ((k : ℝ) + 1) := by ring
  have hd := (hasDerivAt_powerSeries_ball hR hb1 hz).congr_of_eventuallyEq hev
  rw [hd.deriv]
  refine tsum_congr fun k => by push_cast; ring

private lemma powerSeries_deriv3_eq {a : ℕ → ℝ} {R C : ℝ} {w : ℝ → ℝ}
    (hR : 0 < R) (ha : ∀ k : ℕ, |a k| * R ^ k ≤ C * ((k : ℝ) + 1) ^ 0)
    (hw : ∀ z : ℝ, |z| < R → w z = ∑' k : ℕ, a k * z ^ k)
    {z : ℝ} (hz : |z| < R) :
    deriv (deriv (deriv w)) z =
      ∑' k : ℕ, ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 3) * z ^ k := by
  have hev : deriv (deriv w) =ᶠ[𝓝 z]
      fun u => ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * u ^ k := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hz)] with u hu
    exact powerSeries_deriv2_eq hR ha hw (abs_lt.mpr hu)
  have hb2 : ∀ k : ℕ, |((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2)| * R ^ k ≤
      (2 * C / R ^ 2) * ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hk := ha (k + 2)
    simp only [pow_zero, mul_one] at hk
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have hmul : |a (k + 2)| * R ^ k = (|a (k + 2)| * R ^ (k + 2)) / R ^ 2 := by
      rw [pow_add]; field_simp [(pow_pos hR 2).ne']
    have h12 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
      nlinarith [𝒬               (α := ℝ) k]
    calc ((k : ℝ) + 2) * ((k : ℝ) + 1) * |a (k + 2)| * R ^ k
        = (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ((|a (k + 2)| * R ^ (k + 2)) / R ^ 2) := by
          rw [← hmul]; ring
      _ ≤ (2 * ((k : ℝ) + 1) ^ 2) * (C / R ^ 2) :=
          mul_le_mul h12 (div_le_div_of_nonneg_right hk (by positivity)) (by positivity) (by positivity)
      _ = (2 * C / R ^ 2) * ((k : ℝ) + 1) ^ 2 := by ring
  have hd := (hasDerivAt_powerSeries_ball hR hb2 hz).congr_of_eventuallyEq hev
  rw [hd.deriv]
  refine tsum_congr fun k => by push_cast; ring

private lemma powerSeries_shift_bound {a : ℕ → ℝ} {R C : ℝ}
    (hR : 0 < R) (ha : ∀ k : ℕ, |a k| * R ^ k ≤ C * ((k : ℝ) + 1) ^ 0)
    (m d : ℕ) {b : ℕ → ℝ}
    (hb : ∀ j : ℕ, |b j| ≤ ((j : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ d * |a (j + (m + 1))|) :
    ∀ j : ℕ, |b j| * R ^ j ≤ (C * ((m + 1 : ℕ) : ℝ) ^ d / R ^ (m + 1)) * ((j : ℝ) + 1) ^ d := by
  intro j
  set n : ℕ := m + 1
  have ha_jn := ha (j + n)
  simp only [pow_zero, mul_one] at ha_jn
  have hmul : |a (j + n)| * R ^ j = (|a (j + n)| * R ^ (j + n)) / R ^ n := by
    rw [pow_add]; field_simp [(pow_pos hR n).ne']
  have hjn : ((j : ℝ) + (n : ℝ)) ≤ (n : ℝ) * ((j : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝓠            m
    nlinarith [𝒬               (α := ℝ) j]
  have hpow : ((j : ℝ) + (n : ℝ)) ^ d ≤ (n : ℝ) ^ d * ((j : ℝ) + 1) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hjn d
  calc |b j| * R ^ j
      ≤ (((j : ℝ) + (n : ℝ)) ^ d * |a (j + n)|) * R ^ j :=
        mul_le_mul_of_nonneg_right (hb j) (by positivity)
    _ = ((j : ℝ) + (n : ℝ)) ^ d * ((|a (j + n)| * R ^ (j + n)) / R ^ n) := by
        rw [← hmul]; ring
    _ ≤ ((n : ℝ) ^ d * ((j : ℝ) + 1) ^ d) * (C / R ^ n) :=
        mul_le_mul hpow (div_le_div_of_nonneg_right ha_jn (by positivity))
          (by positivity) (by positivity)
    _ = (C * (n : ℝ) ^ d / R ^ n) * ((j : ℝ) + 1) ^ d := by ring

private lemma clausen_ode_coeff_step {a : ℕ → ℝ} {R C : ℝ} {w : ℝ → ℝ}
    (hR : 0 < R) (ha : ∀ k : ℕ, |a k| * R ^ k ≤ C * ((k : ℝ) + 1) ^ 0)
    (hw : ∀ z : ℝ, |z| < R → w z = ∑' k : ℕ, a k * z ^ k)
    (hode : ∀ z : ℝ, 0 < z → z < R →
      z ^ 2 * (1 - z) ^ 2 * deriv (deriv (deriv w)) z +
        3 * z * (1 - z) * (1 - 2 * z) * deriv (deriv w) z +
        (1 - 7 * z * (1 - z)) * deriv w z - (1 / 2) * (1 - 2 * z) * w z = 0)
    (m : ℕ) (ih : ∀ k < m + 1, a k = 0) :
    a (m + 1) = 0 := by
  set n : ℕ := m + 1
  have hb0 : ∀ j : ℕ, |a (j + n)| * R ^ j ≤ (C * (n : ℝ) ^ 0 / R ^ n) * ((j : ℝ) + 1) ^ 0 :=
    powerSeries_shift_bound hR ha m 0 (fun j => by simp [n])
  have hb1 : ∀ j : ℕ, |((j : ℝ) + (n : ℝ)) * a (j + n)| * R ^ j ≤
      (C * (n : ℝ) ^ 1 / R ^ n) * ((j : ℝ) + 1) ^ 1 :=
    powerSeries_shift_bound hR ha m 1 (fun j => by
      rw [pow_one, abs_mul, abs_of_nonneg (by positivity)])
  have hb2 : ∀ j : ℕ, |((j : ℝ) + (n : ℝ)) * ((j : ℝ) + (n : ℝ) - 1) * a (j + n)| * R ^ j ≤
      (C * (n : ℝ) ^ 2 / R ^ n) * ((j : ℝ) + 1) ^ 2 :=
    powerSeries_shift_bound hR ha m 2 (fun j => by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + (n : ℝ))]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝓠            m
      have hnn : 0 ≤ (j : ℝ) + (n : ℝ) - 1 := by linarith [𝒬               (α := ℝ) j]
      rw [abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
  have hb3 : ∀ j : ℕ,
      |((j : ℝ) + (n : ℝ)) * ((j : ℝ) + (n : ℝ) - 1) * ((j : ℝ) + (n : ℝ) - 2) * a (j + n)| * R ^ j ≤
      (C * (n : ℝ) ^ 3 / R ^ n) * ((j : ℝ) + 1) ^ 3 :=
    powerSeries_shift_bound hR ha m 3 (fun j => by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + (n : ℝ))]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝓠            m
      have hnn : 0 ≤ (j : ℝ) + (n : ℝ) - 1 := by linarith [𝒬               (α := ℝ) j]
      rw [abs_of_nonneg hnn]
      have habs2 : |(j : ℝ) + (n : ℝ) - 2| ≤ (j : ℝ) + (n : ℝ) := by
        rw [abs_le]; constructor <;> linarith [𝒬               (α := ℝ) j]
      have h12 : ((j : ℝ) + (n : ℝ)) * ((j : ℝ) + (n : ℝ) - 1) ≤ ((j : ℝ) + (n : ℝ)) ^ 2 := by
        nlinarith
      have hle : ((j : ℝ) + (n : ℝ)) * ((j : ℝ) + (n : ℝ) - 1) * |(j : ℝ) + (n : ℝ) - 2| ≤
          ((j : ℝ) + (n : ℝ)) ^ 3 := by
        calc ((j : ℝ) + (n : ℝ)) * ((j : ℝ) + (n : ℝ) - 1) * |(j : ℝ) + (n : ℝ) - 2|
            ≤ ((j : ℝ) + (n : ℝ)) ^ 2 * ((j : ℝ) + (n : ℝ)) :=
              mul_le_mul h12 habs2 (abs_nonneg _) (by positivity)
          _ = ((j : ℝ) + (n : ℝ)) ^ 3 := by ring
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  let S0 : ℝ → ℝ := fun z => ∑' j : ℕ, a (j + n) * z ^ j
  let S1 : ℝ → ℝ := fun z => ∑' j : ℕ, ((j : ℝ) + (n : ℝ)) * a (j + n) * z ^ j
  let S2 : ℝ → ℝ := fun z => ∑' j : ℕ, ((j : ℝ) + (n : ℝ)) * ((j : ℝ) + (n : ℝ) - 1) * a (j + n) * z ^ j
  let S3 : ℝ → ℝ := fun z => ∑' j : ℕ,
    ((j : ℝ) + (n : ℝ)) * ((j : ℝ) + (n : ℝ) - 1) * ((j : ℝ) + (n : ℝ) - 2) * a (j + n) * z ^ j
  have hS0_cont : ContinuousAt S0 0 :=
    (hasDerivAt_powerSeries_ball hR hb0 (by simpa using hR)).continuousAt
  have hS1_cont : ContinuousAt S1 0 :=
    (hasDerivAt_powerSeries_ball hR hb1 (by simpa using hR)).continuousAt
  have hS2_cont : ContinuousAt S2 0 :=
    (hasDerivAt_powerSeries_ball hR hb2 (by simpa using hR)).continuousAt
  have hS3_cont : ContinuousAt S3 0 :=
    (hasDerivAt_powerSeries_ball hR hb3 (by simpa using hR)).continuousAt
  have hrel : ∀ z : ℝ, 0 < z → z < R →
      (1 - z) ^ 2 * S3 z + 3 * (1 - z) * (1 - 2 * z) * S2 z +
        (1 - 7 * z * (1 - z)) * S1 z - (1 / 2) * (1 - 2 * z) * (z * S0 z) = 0 := by
    intro z hz0 hzR
    have hz_abs : |z| < R := by rw [abs_of_pos hz0]; exact hzR
    have h0_eq : w z = z ^ n * S0 z := by
      rw [hw z hz_abs]
      have hs := summable_powerSeries_ball hR ha hz_abs
      rw [← hs.sum_add_tsum_nat_add n]
      have hfin : ∑ k ∈ 𝓙            n, a k * z ^ k = 0 :=
        𝓜                  fun k hk => by rw [ih k (𝓓.mp                hk), zero_mul]
      rw [hfin, zero_add]
      dsimp [S0]
      rw [← tsum_mul_left]
      refine tsum_congr fun j => by rw [pow_add]; ring
    have h1_eq : deriv w z = z ^ m * S1 z := by
      rw [powerSeries_deriv1_eq hR ha hw hz_abs]
      have hs : Summable fun k : ℕ => ((k : ℝ) + 1) * a (k + 1) * z ^ k := by
        rw [← summable_nat_add_iff m]
        refine ((summable_powerSeries_ball hR hb1 hz_abs).mul_left (z ^ m)).congr fun j => ?_
        have hj : j + m + 1 = j + n := by omega
        rw [hj, pow_add]; push_cast [n]; ring
      rw [← hs.sum_add_tsum_nat_add m]
      have hfin : ∑ k ∈ 𝓙            m, ((k : ℝ) + 1) * a (k + 1) * z ^ k = 0 :=
        𝓜                  fun k hk => by
          rw [ih (k + 1) (by have := 𝓓.mp                hk; omega), mul_zero, zero_mul]
      rw [hfin, zero_add]
      dsimp [S1]
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      have hj : j + m + 1 = j + n := by omega
      rw [hj, pow_add]; push_cast [n]; ring
    have h2_eq : z * deriv (deriv w) z = z ^ m * S2 z := by
      rw [powerSeries_deriv2_eq hR ha hw hz_abs]
      have hS2_sum := summable_powerSeries_ball hR hb2 hz_abs
      rcases hm : m with _ | m'
      · have hn1 : n = 1 := by omega
        dsimp [S2] at hS2_sum ⊢
        simp only [hn1, 𝓀           ] at hS2_sum ⊢
        rw [hS2_sum.tsum_eq_zero_add]
        simp only [𝒶            , zero_add, sub_self, mul_zero, zero_mul, pow_zero, one_mul,
          ← tsum_mul_left]
        refine tsum_congr fun j => by push_cast; rw [pow_succ]; ring
      · have hs : Summable fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * z ^ k := by
          rw [← summable_nat_add_iff m']
          refine (hS2_sum.mul_left (z ^ m')).congr fun j => ?_
          have hj : j + m' + 2 = j + n := by omega
          rw [hj, pow_add]; push_cast [n, hm]; ring
        rw [← hs.sum_add_tsum_nat_add m']
        have hfin : ∑ k ∈ 𝓙            m', ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 2) * z ^ k = 0 :=
          𝓜                  fun k hk => by
            rw [ih (k + 2) (by have := 𝓓.mp                hk; omega), mul_zero, zero_mul]
        rw [hfin, zero_add, ← tsum_mul_left]
        dsimp [S2]
        rw [← tsum_mul_left]
        refine tsum_congr fun j => ?_
        have hj : j + m' + 2 = j + n := by omega
        rw [hj, pow_succ, pow_add]; push_cast [n, hm]; ring
    have h3_eq : z ^ 2 * deriv (deriv (deriv w)) z = z ^ m * S3 z := by
      rw [powerSeries_deriv3_eq hR ha hw hz_abs]
      have hS3_sum := summable_powerSeries_ball hR hb3 hz_abs
      rcases hm : m with _ | _ | m''
      · have hn1 : n = 1 := by omega
        dsimp [S3] at hS3_sum ⊢
        simp only [hn1, 𝓀           ] at hS3_sum ⊢
        rw [hS3_sum.tsum_eq_zero_add]
        simp only [𝒶            , zero_add, sub_self, mul_zero, zero_mul, pow_zero, one_mul]
        rw [((summable_nat_add_iff 1).mpr hS3_sum).tsum_eq_zero_add]
        simp only [𝓪           , 𝓀           , zero_add,
          show (1 : ℝ) + 1 - 2 = 0 by norm_num, mul_zero, zero_mul, ← tsum_mul_left]
        refine tsum_congr fun j => by rw [pow_add]; ring
      · have hn2 : n = 2 := by omega
        dsimp [S3] at hS3_sum ⊢
        simp only [hn2, 𝔵             ] at hS3_sum ⊢
        rw [hS3_sum.tsum_eq_zero_add]
        simp only [𝒶            , zero_add, sub_self, mul_zero, zero_mul, pow_one, ← tsum_mul_left]
        refine tsum_congr fun j => by push_cast; rw [pow_succ]; ring
      · have hs : Summable fun k : ℕ =>
            ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 3) * z ^ k := by
          rw [← summable_nat_add_iff m'']
          refine (hS3_sum.mul_left (z ^ m'')).congr fun j => ?_
          have hj : j + m'' + 3 = j + n := by omega
          rw [hj, pow_add]; push_cast [n, hm]; ring
        rw [← hs.sum_add_tsum_nat_add m'']
        have hfin : ∑ k ∈ 𝓙            m'',
            ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * a (k + 3) * z ^ k = 0 :=
          𝓜                  fun k hk => by
            rw [ih (k + 3) (by have := 𝓓.mp                hk; omega), mul_zero, zero_mul]
        rw [hfin, zero_add, ← tsum_mul_left]
        dsimp [S3]
        rw [← tsum_mul_left]
        refine tsum_congr fun j => ?_
        have hj : j + m'' + 3 = j + n := by omega
        rw [hj, pow_add, pow_add]; push_cast [n, hm]; ring
    have hmul : z ^ m * ((1 - z) ^ 2 * S3 z + 3 * (1 - z) * (1 - 2 * z) * S2 z +
        (1 - 7 * z * (1 - z)) * S1 z - (1 / 2) * (1 - 2 * z) * (z * S0 z)) = 0 := by
      have hzn : z ^ n = z ^ m * z := by dsimp [n]; rw [pow_succ]
      calc z ^ m * ((1 - z) ^ 2 * S3 z + 3 * (1 - z) * (1 - 2 * z) * S2 z +
              (1 - 7 * z * (1 - z)) * S1 z - (1 / 2) * (1 - 2 * z) * (z * S0 z))
          = (1 - z) ^ 2 * (z ^ m * S3 z) + 3 * (1 - z) * (1 - 2 * z) * (z ^ m * S2 z) +
              (1 - 7 * z * (1 - z)) * (z ^ m * S1 z) -
              (1 / 2) * (1 - 2 * z) * (z ^ n * S0 z) := by rw [hzn]; ring
        _ = z ^ 2 * (1 - z) ^ 2 * deriv (deriv (deriv w)) z +
              3 * z * (1 - z) * (1 - 2 * z) * deriv (deriv w) z +
              (1 - 7 * z * (1 - z)) * deriv w z - (1 / 2) * (1 - 2 * z) * w z := by
            rw [← h3_eq, ← h2_eq, ← h1_eq, ← h0_eq]; ring
        _ = 0 := hode z hz0 hzR
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m hz0.ne')
  have hlim : Tendsto
      (fun z : ℝ => (1 - z) ^ 2 * S3 z + 3 * (1 - z) * (1 - 2 * z) * S2 z +
        (1 - 7 * z * (1 - z)) * S1 z - (1 / 2) * (1 - 2 * z) * (z * S0 z))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1 - 0) ^ 2 * S3 0 + 3 * (1 - 0) * (1 - 2 * 0) * S2 0 +
        (1 - 7 * 0 * (1 - 0)) * S1 0 - (1 / 2) * (1 - 2 * 0) * (0 * S0 0))) := by
    have hc : ContinuousAt
        (fun z : ℝ => (1 - z) ^ 2 * S3 z + 3 * (1 - z) * (1 - 2 * z) * S2 z +
          (1 - 7 * z * (1 - z)) * S1 z - (1 / 2) * (1 - 2 * z) * (z * S0 z)) 0 := by
      fun_prop (disch := assumption)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto
      (fun z : ℝ => (1 - z) ^ 2 * S3 z + 3 * (1 - z) * (1 - 2 * z) * S2 z +
        (1 - 7 * z * (1 - z)) * S1 z - (1 / 2) * (1 - 2 * z) * (z * S0 z))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with z hz
    exact (hrel z hz.1 hz.2).symm
  have heq0 := tendsto_nhds_unique hlim hlim0
  have hS1_0 : S1 0 = (n : ℝ) * a n := by
    dsimp [S1]; rw [tsum_eq_single 0]
    · simp
    · intro j hj; simp [zero_pow hj]
  have hS2_0 : S2 0 = (n : ℝ) * ((n : ℝ) - 1) * a n := by
    dsimp [S2]; rw [tsum_eq_single 0]
    · simp
    · intro j hj; simp [zero_pow hj]
  have hS3_0 : S3 0 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * a n := by
    dsimp [S3]; rw [tsum_eq_single 0]
    · simp
    · intro j hj; simp [zero_pow hj]
  rw [hS1_0, hS2_0, hS3_0] at heq0
  have hcube : (n : ℝ) ^ 3 * a n = 0 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos (by exact_mod_cast 𝓠            m) 3
  exact (mul_eq_zero.mp hcube).resolve_left hn_pos.ne'

private lemma clausen_identity {t : ℝ} (ht : t ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2)) :
    fSeries t ^ 2 = gSeries (4 * t * (1 - t)) := by
  let w : ℝ → ℝ := fun z => fSeries z ^ 2 - gSeries (4 * z * (1 - z))
  have hf_anal : AnalyticOnNhd ℝ fSeries (Metric.eball (0 : ℝ) 1) :=
    (hasFPowerSeriesOnBall_of_bound (a := fCoeff)
      (fun k => by rw [abs_of_nonneg (fCoeff_nonneg k)]; exact fCoeff_le_one k)).analyticOnNhd
  have hg_anal : AnalyticOnNhd ℝ gSeries (Metric.eball (0 : ℝ) 1) :=
    (hasFPowerSeriesOnBall_of_bound (a := gCoeff)
      (fun k => by rw [abs_of_nonneg (gCoeff_nonneg k)]; exact gCoeff_le_one k)).analyticOnNhd
  have hw_anal : AnalyticOnNhd ℝ w (Set.Ioo (-(1 / 5 : ℝ)) (1 / 2)) := by
    intro z hz
    have hzf : z ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, 𝒞               , 𝓎                    ,
        abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    have hzg : 4 * z * (1 - z) ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, 𝒞               , 𝓎                    ,
        abs_lt]
      constructor
      · nlinarith [hz.1, hz.2]
      · nlinarith [sq_nonneg (1 - 2 * z), hz.2]
    have hpoly : AnalyticAt ℝ (fun u : ℝ => 4 * u * (1 - u)) z := by fun_prop
    exact ((hf_anal z hzf).pow 2).sub
      ((hg_anal (4 * z * (1 - z)) hzg).comp (f := fun u : ℝ => 4 * u * (1 - u)) hpoly)
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2) := by norm_num
  obtain ⟨p, hp⟩ := hw_anal 0 h0mem
  obtain ⟨r, hfps⟩ := hp
  have hrpos : 0 < min r (𝓽              (1 / 5)) := lt_min hfps.r_pos (by norm_num)
  obtain ⟨R_en, hR0, hRlt⟩ := exists_between hrpos
  have hR_ne_top : R_en ≠ ⊤ := ne_top_of_lt (hRlt.trans_le (min_le_right _ _))
  set R : ℝ := R_en.toReal
  have hRpos : 0 < R := 𝕒                  hR0.ne' hR_ne_top
  have hR_lt_fifth : R < 1 / 5 := by
    have hlt : R_en < 𝓽              (1 / 5) := lt_of_lt_of_le hRlt (min_le_right _ _)
    have h2 := 𝕓                        hR_ne_top 𝕕                     |>.mpr hlt
    simpa [R] using h2
  have hR_lt_r : 𝓽              R < r := by
    rw [𝕔                     hR_ne_top]
    exact lt_of_lt_of_le hRlt (min_le_left _ _)
  let a : ℕ → ℝ := fun k => p k (fun _ => 1)
  have hw_eq : ∀ z : ℝ, |z| < R → w z = ∑' k : ℕ, a k * z ^ k := by
    intro z hz
    have hmem : z ∈ Metric.eball (0 : ℝ) r := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, 𝒞               ]
      exact (𝓹                            hRpos).mpr hz |>.trans hR_lt_r
    have hs := hfps.hasSum hmem
    simp only [zero_add] at hs
    rw [← hs.tsum_eq]
    refine tsum_congr fun k => ?_
    have hsm : p k (fun _ : Fin k => z) = z ^ k * p k (fun _ : Fin k => 1) := by
      have h1 : (fun _ : Fin k => z) = fun _ : Fin k => z • (1 : ℝ) := by ext; simp
      rw [h1, ContinuousMultilinearMap.map_smul_univ]
      simp [𝔟                , smul_eq_mul]
    dsimp [a]
    rw [hsm]; ring
  set R1 : ℝ := R / 2
  have hR1pos : 0 < R1 := by dsimp [R1]; linarith
  have hR1_lt_R : R1 < R := by dsimp [R1]; linarith
  have hR1_en : R1 ∈ Metric.eball (0 : ℝ) p.radius := by
    have hmem : R1 ∈ Metric.eball (0 : ℝ) r := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, 𝒞               , abs_of_pos hR1pos]
      exact ((𝓹                            hRpos).mpr hR1_lt_R).trans hR_lt_r
    exact Metric.eball_subset_eball hfps.r_le hmem
  have hsum_R1 : Summable fun k : ℕ => ‖a k * R1 ^ k‖ := by
    have hs := p.summable_norm_apply (x := R1) hR1_en
    refine hs.congr fun k => ?_
    have hsm : p k (fun _ : Fin k => R1) = R1 ^ k * a k := by
      have h1 : (fun _ : Fin k => R1) = fun _ : Fin k => R1 • (1 : ℝ) := by ext; simp
      rw [h1, ContinuousMultilinearMap.map_smul_univ]
      simp [a, 𝔟                , smul_eq_mul]
    rw [hsm, mul_comm]
  set C : ℝ := ∑' k : ℕ, ‖a k * R1 ^ k‖
  have hC0 : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  have ha_bound : ∀ k : ℕ, |a k| * R1 ^ k ≤ C * ((k : ℝ) + 1) ^ 0 := by
    intro k
    simp only [pow_zero, mul_one]
    have hle := hsum_R1.le_tsum k (fun _ _ => norm_nonneg _)
    rw [𝒞               , abs_mul, abs_pow, abs_of_pos hR1pos] at hle
    exact hle
  have ha_zero : ∀ n : ℕ, a n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have hw0 := hw_eq 0 (by simpa using hRpos)
        have hsum0 : (∑' k : ℕ, a k * (0 : ℝ) ^ k) = a 0 := by
          rw [tsum_eq_single 0]
          · simp
          · intro k hk; simp [zero_pow hk]
        have hw0_val : w 0 = 0 := by
          dsimp [w]
          have hf0 : fSeries 0 = 1 := by
            unfold fSeries; rw [tsum_eq_single 0]
            · simp [fCoeff]
            · intro k hk; simp [zero_pow hk]
          have hg0 : gSeries 0 = 1 := by
            unfold gSeries; rw [tsum_eq_single 0]
            · simp [gCoeff]
            · intro k hk; simp [zero_pow hk]
          simp [hf0, hg0]
        linarith
      | succ m =>
        exact clausen_ode_coeff_step hR1pos ha_bound
          (fun z hz => hw_eq z (hz.trans hR1_lt_R))
          (fun z hz0 hzR => clausen_diff_ode ⟨by linarith [hR1_lt_R, hR_lt_fifth],
            by linarith [hR1_lt_R, hR_lt_fifth]⟩)
          m ih
  have hev0 : w =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-R) R by constructor <;> linarith)]
      with z hz
    rw [hw_eq z (abs_lt.mpr hz)]
    simp [ha_zero]
  have hzero := hw_anal.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Ioo h0mem hev0 ht
  exact sub_eq_zero.mp hzero

private lemma theta3_pow_four_eq_gSeries {u : ℝ} (hu : 1 < u) :
    (theta3 (I * (u : ℂ))).re ^ 4 = gSeries (4 * bVal u * (1 - bVal u)) := by
  have hu0 : 0 < u := by linarith
  have ht_pos := tVal_pos hu0
  have ht_half := tVal_lt_half hu
  have ht_mem : tVal u ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2) := ⟨by linarith, ht_half⟩
  have hcl := clausen_identity ht_mem
  have hsq := theta3_sq_eq_fSeries hu0
  have hsym : 4 * tVal u * (1 - tVal u) = 4 * bVal u * (1 - bVal u) := by
    unfold tVal; ring
  calc (theta3 (I * (u : ℂ))).re ^ 4 = ((theta3 (I * (u : ℂ))).re ^ 2) ^ 2 := by ring
    _ = fSeries (tVal u) ^ 2 := by rw [hsq]
    _ = gSeries (4 * tVal u * (1 - tVal u)) := hcl
    _ = gSeries (4 * bVal u * (1 - bVal u)) := by rw [hsym]

/-
### Part 5: Legendre Wronskian, derivative of `X(y)`, and assembly of `H3`
-/

private noncomputable def wronskian (t : ℝ) : ℝ :=
  t * (1 - t) * (fSeries t * fDeriv1 (1 - t) + fDeriv1 t * fSeries (1 - t))

private lemma hasDerivAt_wronskian {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt wronskian 0 t := by
  have ht_abs : |t| < 1 := by rw [abs_of_pos ht0]; exact ht1
  have h1t_abs : |1 - t| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by simp)
  have hf0 := hasDerivAt_fSeries ht_abs
  have hf1 := hasDerivAt_fDeriv1 ht_abs
  have hg0 : HasDerivAt (fun x : ℝ => fSeries (1 - x)) (-fDeriv1 (1 - t)) t :=
    ((hasDerivAt_fSeries h1t_abs).comp t hsub).congr_deriv (by ring)
  have hg1 : HasDerivAt (fun x : ℝ => fDeriv1 (1 - x)) (-fDeriv2 (1 - t)) t :=
    ((hasDerivAt_fDeriv1 h1t_abs).comp t hsub).congr_deriv (by ring)
  have hp : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * t) t :=
    ((hasDerivAt_id' t).mul hsub).congr_deriv (by simp; ring)
  have hsum := (hf0.mul hg1).add (hf1.mul hg0)
  have hprod := hp.mul hsum
  have hE1 := fSeries_ode ht_abs
  have hE2 := fSeries_ode h1t_abs
  refine hprod.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  linear_combination fSeries (1 - t) * hE1 - fSeries t * hE2

private lemma wronskian_const {t₁ t₂ : ℝ} (ht1 : t₁ ∈ Set.Ioo (0 : ℝ) 1)
    (ht2 : t₂ ∈ Set.Ioo (0 : ℝ) 1) : wronskian t₁ = wronskian t₂ := by
  refine (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) ?_ ?_ ht1 ht2
  · intro x hx
    exact (hasDerivAt_wronskian hx.1 hx.2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [fderivWithin_of_isOpen isOpen_Ioo hx]
    ext
    have hd := (hasDerivAt_wronskian hx.1 hx.2).hasFDerivAt.fderiv
    simp [hd]

private lemma hasSum_one_sub_rpow_neg_three_halves {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * (((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) * z ^ k)
      ((1 / 2 : ℝ) * (1 - z) ^ (-(3 / 2 : ℝ))) := by
  have hderiv_tsum : HasDerivAt
      (fun x : ℝ => ∑' k : ℕ, ((2 * k).choose k : ℝ) / 4 ^ k * x ^ k)
      (∑' k : ℕ, ((k : ℝ) + 1) * (((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) * z ^ k) z :=
    hasDerivAt_powerSeries_ball (R := 1) (C := 1) (d := 0) one_pos
      (fun k => by
        rw [one_pow, mul_one, pow_zero, mul_one, abs_of_nonneg (by positivity)]
        exact centralBinom_div_four_pow_le_one k) hz
  have hev : (fun x : ℝ => ∑' k : ℕ, ((2 * k).choose k : ℝ) / 4 ^ k * x ^ k) =ᶠ[𝓝 z]
      fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hz)] with x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    rw [(hasSum_one_sub_sqrt_inv (abs_lt.mpr hx)).tsum_eq, one_div, 𝓌                ,
      𝓴             h1x.le]
  have h1z : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) z :=
    ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).congr_deriv (by simp)
  have hrpow : HasDerivAt (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ)))
      ((1 / 2 : ℝ) * (1 - z) ^ (-(3 / 2 : ℝ))) z := by
    have h := (𝕿                          (p := -(1 / 2 : ℝ)) (Or.inl h1z.ne')).comp z hsub
    refine h.congr_deriv ?_
    norm_num
  have heq : (∑' k : ℕ, ((k : ℝ) + 1) * (((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) * z ^ k) =
      (1 / 2 : ℝ) * (1 - z) ^ (-(3 / 2 : ℝ)) :=
    (hderiv_tsum.congr_of_eventuallyEq hev.symm).unique hrpow
  have hs : Summable fun k : ℕ =>
      ((k : ℝ) + 1) * (((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) * z ^ k :=
    summable_powerSeries_ball (R := 1) (C := 1) (d := 1) one_pos
      (fun k => by
        rw [one_pow, mul_one, pow_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
          abs_of_nonneg (by positivity)]
        nlinarith [centralBinom_div_four_pow_le_one (k + 1)]) hz
  rw [← heq]
  exact hs.hasSum

private lemma fDeriv1_eq_trig_integral {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fDeriv1 s = (1 / π) * ∫ φ in Set.Ioo (0 : ℝ) (π / 2),
      𝒯        φ ^ 2 / (1 - s * 𝒯        φ ^ 2) ^ (3 / 2 : ℝ) := by
  let F : ℕ → ℝ → ℝ := fun k φ =>
    ((k : ℝ) + 1) * (((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) * s ^ k *
      𝒯        φ ^ (2 * (k + 1))
  have hpt : ∀ φ ∈ Set.Ioo (0 : ℝ) (π / 2),
      (1 / 2 : ℝ) * (𝒯        φ ^ 2 / (1 - s * 𝒯        φ ^ 2) ^ (3 / 2 : ℝ)) =
        ∑' k : ℕ, F k φ := by
    intro φ _
    have hsin : 𝒯        φ ^ 2 ≤ 1 := 𝔣                  φ
    have hz : |s * 𝒯        φ ^ 2| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hs0.le (sq_nonneg _))]
      nlinarith
    have hpos : 0 < 1 - s * 𝒯        φ ^ 2 := by nlinarith
    have hsum := (hasSum_one_sub_rpow_neg_three_halves hz).mul_right (𝒯        φ ^ 2)
    have hlhs : (1 / 2 : ℝ) * (1 - s * 𝒯        φ ^ 2) ^ (-(3 / 2 : ℝ)) * 𝒯        φ ^ 2 =
        (1 / 2 : ℝ) * (𝒯        φ ^ 2 / (1 - s * 𝒯        φ ^ 2) ^ (3 / 2 : ℝ)) := by
      rw [𝓴             hpos.le, div_eq_mul_inv]; ring
    rw [← hlhs, ← hsum.tsum_eq]
    refine tsum_congr fun k => ?_
    dsimp [F]
    rw [mul_pow, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    ring
  have hF_int : ∀ k : ℕ, 𝒽                        (F k)
      (𝓿.restrict                    (Set.Ioo (0 : ℝ) (π / 2))) := by
    intro k
    exact (((𝓚.pow                   (2 * (k + 1))).const_mul _).integrableOn_Icc).mono_set
      𝓦                      
  have hF_int_eq : ∀ k : ℕ, (∫ φ in Set.Ioo (0 : ℝ) (π / 2), F k φ) =
      (π / 2) * (((k : ℝ) + 1) * fCoeff (k + 1) * s ^ k) := by
    intro k
    dsimp [F]
    rw [𝒰                               , integral_sin_pow_even_Ioo (k + 1)]
    unfold fCoeff
    have h16 : (16 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
      rw [← mul_pow]; norm_num
    rw [h16]; ring
  have hF_norm_eq : ∀ k : ℕ, (∫ φ in Set.Ioo (0 : ℝ) (π / 2), ‖F k φ‖) =
      (π / 2) * (((k : ℝ) + 1) * fCoeff (k + 1) * s ^ k) := by
    intro k
    have hnn : ∀ φ : ℝ, ‖F k φ‖ = F k φ := fun φ => by
      rw [𝒞               , abs_of_nonneg]
      dsimp [F]
      have hsq : 0 ≤ 𝒯        φ ^ (2 * (k + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) (k + 1)
      positivity
    simp_rw [hnn]
    exact hF_int_eq k
  have hF_sum : Summable fun k : ℕ => ∫ φ in Set.Ioo (0 : ℝ) (π / 2), ‖F k φ‖ := by
    simp_rw [hF_norm_eq]
    have hs1' : Summable fun k : ℕ => ((k : ℝ) + 1) * fCoeff (k + 1) * s ^ k :=
      summable_powerSeries_ball (R := 1) (C := 1) (d := 1) one_pos
        (fun k => by
          rw [one_pow, mul_one, pow_one, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (fCoeff_nonneg _)]
          nlinarith [fCoeff_le_one (k + 1)]) (by rw [abs_of_pos hs0]; exact hs1)
    exact hs1'.mul_left (π / 2)
  have hcongr : (∫ φ in Set.Ioo (0 : ℝ) (π / 2),
      (1 / 2 : ℝ) * (𝒯        φ ^ 2 / (1 - s * 𝒯        φ ^ 2) ^ (3 / 2 : ℝ))) =
      ∫ φ in Set.Ioo (0 : ℝ) (π / 2), ∑' k : ℕ, F k φ :=
    𝒥                                   measurableSet_Ioo hpt
  rw [𝒰                               ] at hcongr
  rw [← 𝓐                                                     hF_int hF_sum] at hcongr
  simp_rw [hF_int_eq] at hcongr
  rw [tsum_mul_left] at hcongr
  change (1 / 2 : ℝ) * _ = (π / 2) * fDeriv1 s at hcongr
  apply mul_left_cancel₀ pi_pos.ne'
  rw [← mul_assoc, mul_one_div_cancel pi_pos.ne', one_mul]
  linarith [hcongr]

private lemma t_mul_fDeriv1_one_sub_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * fDeriv1 (1 - t) = (1 / π) * ∫ w in Set.Ioi (0 : ℝ),
      1 / ((w ^ 2 + 1) ^ (3 / 2 : ℝ) * 𝒜         (1 + t * w ^ 2)) := by
  rw [fDeriv1_eq_trig_integral (by linarith) (by linarith)]
  have hflip_img : (fun φ : ℝ => π / 2 - φ) '' Set.Ioo (0 : ℝ) (π / 2) = Set.Ioo (0 : ℝ) (π / 2) := by
    ext x; simp only [𝓈            , 𝔀          ]
    constructor
    · rintro ⟨φ, ⟨h0, hpi⟩, rfl⟩; constructor <;> linarith
    · intro ⟨h0, hpi⟩; exact ⟨π / 2 - x, ⟨by linarith, by linarith⟩, by ring⟩
  have hflip : (∫ φ in Set.Ioo (0 : ℝ) (π / 2),
      𝒯        φ ^ 2 / (1 - (1 - t) * 𝒯        φ ^ 2) ^ (3 / 2 : ℝ)) =
      ∫ φ in Set.Ioo (0 : ℝ) (π / 2),
        𝒵        φ ^ 2 / (1 - (1 - t) * 𝒵        φ ^ 2) ^ (3 / 2 : ℝ) := by
    have hderiv_flip : ∀ φ ∈ Set.Ioo (0 : ℝ) (π / 2),
        HasDerivWithinAt (fun x : ℝ => π / 2 - x) (-1) (Set.Ioo (0 : ℝ) (π / 2)) φ :=
      fun φ _ => ((hasDerivAt_const φ (π / 2)).sub (hasDerivAt_id' φ)).hasDerivWithinAt.congr_deriv (by ring)
    have hinj_flip : 𝓺         (fun x : ℝ => π / 2 - x) (Set.Ioo (0 : ℝ) (π / 2)) :=
      fun x _ y _ h => by linarith
    conv_lhs => rw [← hflip_img]
    rw [𝒢                                                       measurableSet_Ioo
      hderiv_flip hinj_flip]
    refine 𝒥                                   measurableSet_Ioo fun φ _ => ?_
    simp [𝕻                      ]
  rw [hflip]
  have himg_tan : 𝓔        '' Set.Ioo (0 : ℝ) (π / 2) = Set.Ioi (0 : ℝ) := by
    ext x; simp only [𝓈            , 𝔀          , 𝓘          ]
    constructor
    · rintro ⟨φ, ⟨h0, hpi⟩, rfl⟩; exact 𝓱                                    h0 hpi
    · intro hx; exact ⟨𝔸           x, ⟨𝔮.mpr               hx, 𝔅                         x⟩, 𝔭               x⟩
  have htan : (∫ y in Set.Ioi (0 : ℝ),
      1 / ((y ^ 2 + t) ^ (3 / 2 : ℝ) * 𝒜         (1 + y ^ 2))) =
      ∫ φ in Set.Ioo (0 : ℝ) (π / 2),
        𝒵        φ ^ 2 / (1 - (1 - t) * 𝒵        φ ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← himg_tan, 𝒢                                                       measurableSet_Ioo
      (fun φ hφ => (𝔚                  
        (𝓊                       ⟨by linarith [hφ.1, pi_pos], hφ.2⟩).ne').hasDerivWithinAt)
      (fun x hx y hy hxy => 𝔱              ⟨by linarith [hx.1, pi_pos], hx.2⟩
        ⟨by linarith [hy.1, pi_pos], hy.2⟩ hxy)]
    refine 𝒥                                   measurableSet_Ioo fun φ hφ => ?_
    have hcos : 0 < 𝒵        φ := 𝓊                       ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
    rw [smul_eq_mul, abs_of_pos (by positivity)]
    have h1 : 1 + 𝓔        φ ^ 2 = (𝒵        φ ^ 2)⁻¹ := by
      rw [𝓣                      ]; field_simp [hcos.ne']; linarith [𝓍                      φ]
    have h2 : 𝓔        φ ^ 2 + t = (1 - (1 - t) * 𝒵        φ ^ 2) / 𝒵        φ ^ 2 := by
      rw [𝓣                      ]; field_simp [hcos.ne']
      nlinarith [𝓍                      φ]
    have hpos_in : 0 < 1 - (1 - t) * 𝒵        φ ^ 2 := by
      nlinarith [𝔤                  φ]
    rw [h1, h2, 𝕸            , 𝒹            hcos.le,
      𝖂             hpos_in.le (by positivity)]
    have hcos3 : (𝒵        φ ^ 2) ^ (3 / 2 : ℝ) = 𝒵        φ ^ 3 := by
      rw [← 𝔨                 (𝒵        φ) 2, ← 𝕼             hcos.le]
      norm_num
    rw [hcos3]
    have hp3 : 0 < (1 - (1 - t) * 𝒵        φ ^ 2) ^ (3 / 2 : ℝ) := 𝓆                    hpos_in _
    field_simp [hcos.ne', hp3.ne']
  rw [← htan]
  set s := 𝒜         t
  have hs : 0 < s := 𝒱.mpr             ht0
  have hs2 : s ^ 2 = t := 𝒪            ht0.le
  have himg_scale : (fun w : ℝ => s * w) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [𝓈            , 𝓘          ]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact mul_pos hs hw
    · intro hy; exact ⟨y / s, div_pos hy hs, mul_div_cancel₀ y hs.ne'⟩
  have hscale : (∫ y in Set.Ioi (0 : ℝ),
      1 / ((y ^ 2 + t) ^ (3 / 2 : ℝ) * 𝒜         (1 + y ^ 2))) =
      t⁻¹ * ∫ w in Set.Ioi (0 : ℝ),
        1 / ((w ^ 2 + 1) ^ (3 / 2 : ℝ) * 𝒜         (1 + t * w ^ 2)) := by
    have hderiv_scale : ∀ w ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => s * x) s (Set.Ioi (0 : ℝ)) w :=
      fun w _ => ((hasDerivAt_id' w).const_mul s).hasDerivWithinAt.congr_deriv (by ring)
    have hinj_scale : 𝓺         (fun x : ℝ => s * x) (Set.Ioi (0 : ℝ)) :=
      fun x _ y _ h => mul_left_cancel₀ hs.ne' h
    conv_lhs => rw [← himg_scale]
    rw [𝒢                                                      
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
      hderiv_scale hinj_scale, ← 𝒰                               ]
    refine 𝒥                                   measurableSet_Ioi fun w _ => ?_
    rw [smul_eq_mul, abs_of_pos hs]
    have hsw : (s * w) ^ 2 = t * w ^ 2 := by rw [mul_pow, hs2]
    rw [hsw]
    have hfac : t * w ^ 2 + t = t * (w ^ 2 + 1) := by ring
    rw [hfac, 𝕾             ht0.le (by positivity)]
    have ht3 : t ^ (3 / 2 : ℝ) = t * s := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, 𝔴             ht0, 𝓳            ,
        ← 𝓌                ]
    rw [ht3]
    have hw3 : 0 < (w ^ 2 + 1) ^ (3 / 2 : ℝ) := 𝓆                    (by positivity) _
    have hrt : 0 < 𝒜         (1 + t * w ^ 2) := 𝒱.mpr             (by positivity)
    field_simp [ht0.ne', hs.ne', hw3.ne', hrt.ne']
  rw [hscale]
  field_simp [ht0.ne', pi_pos.ne']

private lemma integral_Ioi_inv_one_add_sq_rpow_three_halves :
    (∫ w in Set.Ioi (0 : ℝ), 1 / (w ^ 2 + 1) ^ (3 / 2 : ℝ)) = 1 := by
  let F : ℝ → ℝ := fun w => w / 𝒜         (w ^ 2 + 1)
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt F (1 / (w ^ 2 + 1) ^ (3 / 2 : ℝ)) w := by
    intro w _
    have hpos : 0 < w ^ 2 + 1 := by positivity
    have hrt : 0 < 𝒜         (w ^ 2 + 1) := 𝒱.mpr             hpos
    have hinner : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * w) w :=
      ((hasDerivAt_pow 2 w).add (hasDerivAt_const w (1 : ℝ))).congr_deriv (by simp)
    have hsq : HasDerivAt (fun x : ℝ => 𝒜         (x ^ 2 + 1)) (w / 𝒜         (w ^ 2 + 1)) w := by
      have h := hinner.sqrt hpos.ne'
      refine h.congr_deriv ?_
      field_simp [hrt.ne']
    have hq := (hasDerivAt_id' w).div hsq hrt.ne'
    refine hq.congr_deriv ?_
    have h3 : (w ^ 2 + 1) ^ (3 / 2 : ℝ) = (w ^ 2 + 1) * 𝒜         (w ^ 2 + 1) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, 𝔴             hpos, 𝓳            ,
        ← 𝓌                ]
    rw [h3, 𝒪            hpos.le]
    field_simp [hrt.ne', hpos.ne']
    rw [𝒪            hpos.le]
    ring
  have hint : 𝓂                          (fun w : ℝ => 1 / (w ^ 2 + 1) ^ (3 / 2 : ℝ)) (Set.Ioi 0) := by
    have hdom : 𝓂                          (fun w : ℝ => (1 + w ^ 2)⁻¹) (Set.Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn
    have hcont : Continuous (fun w : ℝ => 1 / (w ^ 2 + 1) ^ (3 / 2 : ℝ)) := by
      refine continuous_const.div (Continuous.rpow (by fun_prop) continuous_const
        (fun w => Or.inl (by positivity))) (fun w => (𝓆                    (by positivity) _).ne')
    refine hdom.mono' hcont.aestronglyMeasurable (𝒸                           fun w => ?_)
    have hpos : 0 < w ^ 2 + 1 := by positivity
    have hge1 : (1 : ℝ) ≤ w ^ 2 + 1 := by linarith [sq_nonneg w]
    have h3ge : w ^ 2 + 1 ≤ (w ^ 2 + 1) ^ (3 / 2 : ℝ) := by
      calc w ^ 2 + 1 = (w ^ 2 + 1) ^ (1 : ℝ) := (𝓳             _).symm
        _ ≤ (w ^ 2 + 1) ^ (3 / 2 : ℝ) := 𝓸                                hge1 (by norm_num)
    rw [𝒞               , abs_of_nonneg (by positivity), one_div, show 1 + w ^ 2 = w ^ 2 + 1 by ring]
    exact inv_anti₀ hpos h3ge
  have hlim : Tendsto F atTop (𝓝 1) := by
    have hinv2 : Tendsto (fun w : ℝ => 1 + (w ^ 2)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun w : ℝ => (w ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have hrt : Tendsto (fun w : ℝ => 1 / 𝒜         (1 + (w ^ 2)⁻¹)) atTop (𝓝 1) := by
      have h1 := (𝔖.tendsto                    1).comp hinv2
      simpa [𝔳            , 𝒦                , Pi.div_def] using
        (tendsto_const_nhds (x := (1 : ℝ))).div h1 (by simp)
    refine hrt.congr' ?_
    filter_upwards [𝕴                          (0 : ℝ)] with w hw
    dsimp [F]
    have hfac : w ^ 2 + 1 = w ^ 2 * (1 + (w ^ 2)⁻¹) := by field_simp [hw.ne']
    rw [hfac, 𝓲             (sq_nonneg w), 𝒹            hw.le]
    have hrt_pos : 0 < 𝒜         (1 + (w ^ 2)⁻¹) := 𝒱.mpr             (by positivity)
    field_simp [hw.ne', hrt_pos.ne']
  have hftc := 𝓑                                                    hderiv hint hlim
  simpa [F] using hftc

private lemma tendsto_t_mul_fDeriv1_one_sub :
    Tendsto (fun t : ℝ => t * fDeriv1 (1 - t)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / π)) := by
  let G : ℝ → ℝ → ℝ := fun t w => 1 / ((w ^ 2 + 1) ^ (3 / 2 : ℝ) * 𝒜         (1 + t * w ^ 2))
  let bound : ℝ → ℝ := fun w => (1 + w ^ 2)⁻¹
  have hlim_int : Tendsto (fun t : ℝ => ∫ w in Set.Ioi (0 : ℝ), G t w) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ w in Set.Ioi (0 : ℝ), 1 / (w ^ 2 + 1) ^ (3 / 2 : ℝ))) := by
    refine 𝔹                                                              bound ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have hcont : Continuous (G t) := by
        dsimp [G]
        refine continuous_const.div (Continuous.mul
          (Continuous.rpow (by fun_prop) continuous_const (fun w => Or.inl (by positivity)))
          (Continuous.sqrt (by fun_prop))) (fun w => ?_)
        have h1 : 0 < (w ^ 2 + 1) ^ (3 / 2 : ℝ) := 𝓆                    (by positivity) _
        have h2 : 0 < 𝒜         (1 + t * w ^ 2) := 𝒱.mpr             (by nlinarith [ht.1, sq_nonneg w])
        exact (mul_pos h1 h2).ne'
      exact hcont.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      refine 𝒸                           fun w => ?_
      dsimp [G, bound]
      have hpos : 0 < w ^ 2 + 1 := by positivity
      have hge1 : (1 : ℝ) ≤ w ^ 2 + 1 := by linarith [sq_nonneg w]
      have h3ge : w ^ 2 + 1 ≤ (w ^ 2 + 1) ^ (3 / 2 : ℝ) := by
        calc w ^ 2 + 1 = (w ^ 2 + 1) ^ (1 : ℝ) := (𝓳             _).symm
          _ ≤ (w ^ 2 + 1) ^ (3 / 2 : ℝ) := 𝓸                                hge1 (by norm_num)
      have hrt_ge1 : 1 ≤ 𝒜         (1 + t * w ^ 2) :=
        calc (1 : ℝ) = 𝒜         1 := 𝔳.symm            
          _ ≤ 𝒜         (1 + t * w ^ 2) := 𝓋                 (by linarith [mul_nonneg ht.1.le (sq_nonneg w)])
      have hprod : w ^ 2 + 1 ≤ (w ^ 2 + 1) ^ (3 / 2 : ℝ) * 𝒜         (1 + t * w ^ 2) := by
        nlinarith [h3ge, hrt_ge1, hpos]
      rw [abs_of_nonneg (by positivity), one_div, add_comm (1 : ℝ) (w ^ 2)]
      exact inv_anti₀ hpos hprod
    · exact integrable_inv_one_add_sq.integrableOn
    · refine 𝒸                           fun w => ?_
      have hcont : ContinuousAt (fun t : ℝ => G t w) 0 := by
        dsimp [G]
        refine continuousAt_const.div (ContinuousAt.mul continuousAt_const
          ((ContinuousAt.sqrt ?_))) ?_
        · fun_prop
        · simp [(𝓆                    (by positivity : (0 : ℝ) < w ^ 2 + 1) (3 / 2 : ℝ)).ne']
      simpa [G] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [integral_Ioi_inv_one_add_sq_rpow_three_halves] at hlim_int
  have hmul := hlim_int.const_mul (1 / π)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  exact (t_mul_fDeriv1_one_sub_eq ht.1 ht.2).symm

private lemma tendsto_t_mul_fSeries_one_sub :
    Tendsto (fun t : ℝ => t * fSeries (1 - t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound : ∀ t : ℝ, 0 < t → t < 1 →
      0 ≤ t * fSeries (1 - t) ∧ t * fSeries (1 - t) ≤ (2 / π) * (𝒜         t + t) := by
    intro t ht0 ht1
    have hfs : fSeries (1 - t) =
        (2 / π) * ∫ x in Set.Ioi (0 : ℝ), 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2)) := by
      have h1 := agmIntFull_one_sqrt_eq_tsum (t := 1 - t) (by linarith) (by linarith)
      rw [show 1 - (1 - t) = t by ring] at h1
      rw [agmIntFull_eq_two_mul_Ioi one_pos (𝒱.mpr             ht0)] at h1
      have hpi : π ≠ 0 := pi_pos.ne'
      have hint : (∫ x in Set.Ioi (0 : ℝ), agmIntegrand 1 (𝒜         t) x) =
          ∫ x in Set.Ioi (0 : ℝ), 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2)) := by
        refine 𝒥                                   measurableSet_Ioi fun x _ => ?_
        unfold agmIntegrand
        rw [one_pow, 𝒪            ht0.le]
      rw [hint] at h1
      field_simp [hpi] at h1 ⊢
      linarith
    have hint_full : 𝓂                         
        (fun x : ℝ => 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2))) (Set.Ioi 0) := by
      have h := (integrable_agmIntegrand one_pos (𝒱.mpr             ht0)).integrableOn (s := Set.Ioi 0)
      refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
      unfold agmIntegrand; rw [one_pow, 𝒪            ht0.le]
    have hnn : 0 ≤ fSeries (1 - t) := by
      rw [hfs]
      exact mul_nonneg (by positivity) (𝕁                                measurableSet_Ioi fun _ _ => by positivity)
    refine ⟨mul_nonneg ht0.le hnn, ?_⟩
    rw [hfs]
    have hsplit : (∫ x in Set.Ioi (0 : ℝ), 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2))) =
        (∫ x in Set.Ioc (0 : ℝ) 1, 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2))) +
        (∫ x in Set.Ioi (1 : ℝ), 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2))) := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hunion, 𝕀                               (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_full.mono_set 𝔎                      )
        (hint_full.mono_set (𝔦                  zero_le_one))]
    have hpart1 : (∫ x in Set.Ioc (0 : ℝ) 1, 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2))) ≤
        1 / 𝒜         t := by
      have hle : (∫ x in Set.Ioc (0 : ℝ) 1, 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2))) ≤
          ∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 𝒜         t) := by
        refine 𝓩                                 (hint_full.mono_set 𝔎                      )
          (𝕌                                (by simp)) measurableSet_Ioc fun x _ => ?_
        rw [one_div, one_div]
        refine inv_anti₀ (𝒱.mpr             ht0) (𝓋                 ?_)
        nlinarith [sq_nonneg x]
      simpa [𝕂                              , 𝕷              ] using hle
    have hpart2 : (∫ x in Set.Ioi (1 : ℝ), 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2))) ≤ 1 := by
      have hinv2_int : 𝓂                          (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioi 1) := by
        have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos
        refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
        have hx0 : 0 ≤ x := by linarith [𝓘.mp           hx]
        dsimp only
        rw [𝓴             hx0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝔨                ]
      have hinv2_val : (∫ x in Set.Ioi (1 : ℝ), (x ^ 2)⁻¹) = 1 := by
        have h := 𝓑                                                    (a := (1 : ℝ)) (m := 0)
          (f := fun x : ℝ => -x⁻¹) (f' := fun x : ℝ => (x ^ 2)⁻¹)
          (fun x hx => ((hasDerivAt_inv (by linarith [Set.mem_Ici.mp hx] : x ≠ 0)).neg).congr_deriv (by ring))
          hinv2_int (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg)
        simpa using h
      calc (∫ x in Set.Ioi (1 : ℝ), 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2)))
          ≤ ∫ x in Set.Ioi (1 : ℝ), (x ^ 2)⁻¹ := by
            refine 𝓩                                 (hint_full.mono_set (𝔦                  zero_le_one))
              hinv2_int measurableSet_Ioi fun x hx => ?_
            have hx0 : 0 < x := by linarith [𝓘.mp           hx]
            rw [one_div]
            refine inv_anti₀ (pow_pos hx0 2) ?_
            calc x ^ 2 = 𝒜         (x ^ 2 * x ^ 2) := (𝔢                  (sq_nonneg x)).symm
              _ ≤ 𝒜         ((1 + x ^ 2) * (t + x ^ 2)) :=
                  𝓋                 (mul_le_mul (by linarith) (by linarith) (sq_nonneg x) (by positivity))
        _ = 1 := hinv2_val
    have hsum_le : (∫ x in Set.Ioi (0 : ℝ), 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2))) ≤
        1 / 𝒜         t + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ t * (2 / π) by positivity)
    have hts : t * (1 / 𝒜         t) = 𝒜         t := by
      have hs := 𝒱.mpr             ht0
      field_simp [hs.ne']
      exact (𝒪            ht0.le).symm
    calc t * ((2 / π) * ∫ x in Set.Ioi (0 : ℝ), 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2)))
        = t * (2 / π) * ∫ x in Set.Ioi (0 : ℝ), 1 / 𝒜         ((1 + x ^ 2) * (t + x ^ 2)) := by ring
      _ ≤ t * (2 / π) * (1 / 𝒜         t + 1) := hmul
      _ = (2 / π) * (t * (1 / 𝒜         t) + t) := by ring
      _ = (2 / π) * (𝒜         t + t) := by rw [hts]
  have hupper : Tendsto (fun t : ℝ => (2 / π) * (𝒜         t + t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => (2 / π) * (𝒜         t + t)) 0 := by fun_prop
    simpa [𝔰             ] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact (hbound t ht.1 ht.2).1
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact (hbound t ht.1 ht.2).2

private lemma wronskian_eq_inv_pi {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    wronskian t = 1 / π := by
  have hlim_const : Tendsto wronskian (𝓝[>] (0 : ℝ)) (𝓝 (wronskian t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with z hz
    exact wronskian_const ⟨ht0, ht1⟩ hz
  have hf0 : fSeries 0 = 1 := by
    unfold fSeries; rw [tsum_eq_single 0]
    · simp [fCoeff]
    · intro k hk; simp [zero_pow hk]
  have hf_lim : Tendsto fSeries (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← hf0]
    exact (hasDerivAt_fSeries (by norm_num : |(0 : ℝ)| < 1)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hf1_lim : Tendsto fDeriv1 (𝓝[>] (0 : ℝ)) (𝓝 (fDeriv1 0)) :=
    (hasDerivAt_fDeriv1 (by norm_num : |(0 : ℝ)| < 1)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h1sub : Tendsto (fun z : ℝ => 1 - z) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun z : ℝ => 1 - z) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun z : ℝ => (1 - z) * fSeries z * (z * fDeriv1 (1 - z)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / π)) := by
    simpa using (h1sub.mul hf_lim).mul tendsto_t_mul_fDeriv1_one_sub
  have hterm2 : Tendsto (fun z : ℝ => (1 - z) * fDeriv1 z * (z * fSeries (1 - z)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (h1sub.mul hf1_lim).mul tendsto_t_mul_fSeries_one_sub
  have hlim_val : Tendsto wronskian (𝓝[>] (0 : ℝ)) (𝓝 (1 / π)) := by
    have hadd : Tendsto (fun z : ℝ =>
        (1 - z) * fSeries z * (z * fDeriv1 (1 - z)) +
        (1 - z) * fDeriv1 z * (z * fSeries (1 - z))) (𝓝[>] (0 : ℝ)) (𝓝 (1 / π)) := by
      simpa using hterm1.add hterm2
    refine hadd.congr fun z => ?_
    unfold wronskian; ring
  exact tendsto_nhds_unique hlim_const hlim_val

private lemma differentiableAt_tVal {u : ℝ} (hu : 0 < u) : DifferentiableAt ℝ tVal u := by
  have hτ : 0 < (I * (u : ℂ)).im := by simp [hu]
  have hpath : DifferentiableAt ℝ (fun x : ℝ => I * (x : ℂ)) u := by
    have hofReal : DifferentiableAt ℝ (fun x : ℝ => (x : ℂ)) u :=
      𝕚.differentiableAt                
    exact (differentiableAt_const I).mul hofReal
  have h3c : DifferentiableAt ℝ (fun x : ℝ => theta3 (I * (x : ℂ))) u :=
    DifferentiableAt.comp (g := theta3) (f := fun x : ℝ => I * (x : ℂ)) u
      ((differentiableAt_theta3 hτ).restrictScalars ℝ) hpath
  have h4c : DifferentiableAt ℝ (fun x : ℝ => theta4 (I * (x : ℂ))) u :=
    DifferentiableAt.comp (g := theta4) (f := fun x : ℝ => I * (x : ℂ)) u
      ((differentiableAt_theta4 hτ).restrictScalars ℝ) hpath
  have h3r : DifferentiableAt ℝ (fun x : ℝ => (theta3 (I * (x : ℂ))).re) u :=
    𝔫.differentiableAt.comp             u h3c
  have h4r : DifferentiableAt ℝ (fun x : ℝ => (theta4 (I * (x : ℂ))).re) u :=
    𝔫.differentiableAt.comp             u h4c
  have h3ne : (theta3 (I * (u : ℂ))).re ≠ 0 := (zero_lt_one.trans (theta3_pure_imag_re_pos hu)).ne'
  have hb : DifferentiableAt ℝ bVal u := (h4r.div h3r h3ne).pow 4
  exact (differentiableAt_const (1 : ℝ)).sub hb

private lemma hasDerivAt_tVal {u : ℝ} (hu : 0 < u) :
    HasDerivAt tVal (-π * tVal u * (1 - tVal u) * fSeries (tVal u) ^ 2) u := by
  let φ : ℝ → ℝ := fun t => fSeries (1 - t) / fSeries t
  have ht0 := tVal_pos hu
  have ht1 := tVal_lt_one hu
  have ht_abs : |tVal u| < 1 := by rw [abs_of_pos ht0]; exact ht1
  have h1t_abs : |1 - tVal u| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hfpos : 0 < fSeries (tVal u) := by
    rw [← theta3_sq_eq_fSeries hu]
    exact pow_pos (zero_lt_one.trans (theta3_pure_imag_re_pos hu)) 2
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) (tVal u) :=
    ((hasDerivAt_const (tVal u) (1 : ℝ)).sub (hasDerivAt_id' (tVal u))).congr_deriv (by simp)
  have hnum : HasDerivAt (fun x : ℝ => fSeries (1 - x)) (-fDeriv1 (1 - tVal u)) (tVal u) :=
    ((hasDerivAt_fSeries h1t_abs).comp (tVal u) hsub).congr_deriv (by ring)
  have hφ : HasDerivAt φ
      ((-fDeriv1 (1 - tVal u) * fSeries (tVal u) - fSeries (1 - tVal u) * fDeriv1 (tVal u)) /
        fSeries (tVal u) ^ 2) (tVal u) :=
    hnum.div (hasDerivAt_fSeries ht_abs) hfpos.ne'
  have hφ_val : (-fDeriv1 (1 - tVal u) * fSeries (tVal u) -
      fSeries (1 - tVal u) * fDeriv1 (tVal u)) / fSeries (tVal u) ^ 2 =
      -(1 / (π * tVal u * (1 - tVal u) * fSeries (tVal u) ^ 2)) := by
    have hw := wronskian_eq_inv_pi ht0 ht1
    unfold wronskian at hw
    have h1t : 1 - tVal u ≠ 0 := by linarith
    field_simp [ht0.ne', h1t, hfpos.ne', pi_pos.ne'] at hw ⊢
    linarith
  rw [hφ_val] at hφ
  have htd := (differentiableAt_tVal hu).hasDerivAt
  have hcomp := hφ.comp u htd
  have hev : (φ ∘ tVal) =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
    exact (period_ratio_eq hx).symm
  have hid : HasDerivAt (φ ∘ tVal) 1 u := (hasDerivAt_id u).congr_of_eventuallyEq hev
  have heq := hcomp.unique hid
  have hderiv_val : deriv tVal u = -π * tVal u * (1 - tVal u) * fSeries (tVal u) ^ 2 := by
    have h1t : 1 - tVal u ≠ 0 := by linarith
    field_simp [ht0.ne', h1t, hfpos.ne', pi_pos.ne'] at heq
    linarith
  rw [hderiv_val] at htd
  exact htd

private lemma hasDerivAt_X_val {y : ℝ} (hy : 1 / 4 < y) :
    let X : ℝ → ℝ := fun z => 4 * bVal (4 * z) * (1 - bVal (4 * z))
    let A := gSeries (X y)
    let s := 𝒜         (1 - X y)
    HasDerivAt X (-(4 * π * s * A * X y)) y := by
  intro X A s
  have hu : 1 < 4 * y := by linarith
  have hu0 : 0 < 4 * y := by linarith
  have hX_eq : X = fun z : ℝ => 4 * tVal (4 * z) * (1 - tVal (4 * z)) := by
    ext z; dsimp [X]; unfold tVal; ring
  rw [hX_eq]
  have h4 : HasDerivAt (fun z : ℝ => 4 * z) 4 y :=
    ((hasDerivAt_id' y).const_mul 4).congr_deriv (by ring)
  have ht4 : HasDerivAt (fun z : ℝ => tVal (4 * z))
      ((-π * tVal (4 * y) * (1 - tVal (4 * y)) * fSeries (tVal (4 * y)) ^ 2) * 4) y :=
    (hasDerivAt_tVal hu0).comp y h4
  have hpoly : HasDerivAt (fun t : ℝ => 4 * t * (1 - t)) (4 * (1 - 2 * tVal (4 * y))) (tVal (4 * y)) :=
    (((hasDerivAt_id' (tVal (4 * y))).const_mul 4).mul
      ((hasDerivAt_const (tVal (4 * y)) (1 : ℝ)).sub (hasDerivAt_id' (tVal (4 * y))))).congr_deriv
      (by simp; ring)
  have hcomp := hpoly.comp y ht4
  refine hcomp.congr_deriv ?_
  have hs_eq : s = 1 - 2 * tVal (4 * y) := by
    have hgt : 0 < 1 - 2 * tVal (4 * y) := by linarith [tVal_lt_half hu]
    have hsq : (1 - 2 * tVal (4 * y)) ^ 2 = 1 - X y := by
      dsimp [X]; unfold tVal; ring
    dsimp [s]
    rw [← hsq, 𝒹            hgt.le]
  have hA_eq : A = fSeries (tVal (4 * y)) ^ 2 := by
    have ht_mem : tVal (4 * y) ∈ Set.Ioo (-(1 / 5 : ℝ)) (1 / 2) :=
      ⟨by linarith [tVal_pos hu0], tVal_lt_half hu⟩
    have hcl := clausen_identity ht_mem
    have hsym : 4 * tVal (4 * y) * (1 - tVal (4 * y)) = X y := by
      dsimp [X]; unfold tVal; ring
    dsimp [A]; rw [← hsym, hcl]
  rw [hs_eq, hA_eq]
  ring

private lemma E4_im_eq_theta {y : ℝ} (hy : 1 / 4 < y) :
    let p : ℍ := ⟨1 / 4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
    let u := 4 * y
    let Xy := 4 * bVal u * (1 - bVal u)
    (ModularForm.E₄ p).im =
      30 * 𝒜         Xy * (2 * bVal u - 1) * (theta3 (I * (u : ℂ))).re ^ 8 := by
  intro p u Xy
  have hu : 0 < u := by dsimp [u]; linarith
  have hdup := E4_eq_duplication p
  dsimp only at hdup
  have h4p : 4 * (p : ℂ) = I * (u : ℂ) + 1 := by
    change 4 * (1 / 4 + (y : ℂ) * I) = I * ((4 * y : ℝ) : ℂ) + 1
    push_cast; ring
  rw [h4p] at hdup
  have hl : theta3 (I * (u : ℂ) + 1) ^ 2 = (((theta4 (I * (u : ℂ))).re ^ 2 : ℝ) : ℂ) := by
    rw [theta3_add_one, theta4_pure_imag_ofReal hu]; push_cast; rfl
  have hm : theta2 (I * (u : ℂ) + 1) ^ 2 = I * (((theta2 (I * (u : ℂ))).re ^ 2 : ℝ) : ℂ) := by
    rw [theta2_add_one, mul_pow, ← 𝓗                  , theta2_pure_imag_ofReal]
    have hexp : cexp ((2 : ℕ) * (π * I / 4)) = I := by
      have : (2 : ℕ) * (π * I / 4) = (π / 2 : ℂ) * I := by push_cast; ring
      rw [this, 𝔗                , 𝔈                     , 𝔇                     ]
      simp
    rw [hexp]; push_cast; rfl
  rw [hl, hm] at hdup
  set L : ℝ := (theta4 (I * (u : ℂ))).re ^ 2
  set M : ℝ := (theta2 (I * (u : ℂ))).re ^ 2
  have him : (ModularForm.E₄ p).im = 60 * L * M * (L ^ 2 - M ^ 2) := by
    have hE := congrArg 𝓼          hdup
    have hexp : (L : ℂ) ^ 4 + 60 * (L : ℂ) ^ 3 * (I * (M : ℂ)) +
        134 * (L : ℂ) ^ 2 * (I * (M : ℂ)) ^ 2 +
        60 * (L : ℂ) * (I * (M : ℂ)) ^ 3 + (I * (M : ℂ)) ^ 4 =
        (((L ^ 4 - 134 * L ^ 2 * M ^ 2 + M ^ 4 : ℝ) : ℂ)) +
        (((60 * L ^ 3 * M - 60 * L * M ^ 3 : ℝ) : ℂ)) * I := by
      push_cast
      have hI2 : I ^ 2 = -1 := I_sq
      have hI3 : I ^ 3 = -I := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, I_sq]; ring
      have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, I_sq]; ring
      linear_combination (134 * (L : ℂ) ^ 2 * (M : ℂ) ^ 2) * hI2 +
        (60 * (L : ℂ) * (M : ℂ) ^ 3) * hI3 + ((M : ℂ) ^ 4) * hI4
    rw [hexp] at hE
    simp only [𝔪             , 𝓉                , 𝓬             , 𝔃           , 𝔄           ,
      𝒾                , mul_zero, mul_one, zero_add] at hE
    linarith
  set T3 : ℝ := (theta3 (I * (u : ℂ))).re
  have hT3pos : 0 < T3 := zero_lt_one.trans (theta3_pure_imag_re_pos hu)
  have hLpos : 0 < L := pow_pos (theta4_pure_imag_re_pos hu) 2
  have hMpos : 0 < M := pow_pos (theta2_pure_imag_re_pos hu) 2
  have hT3ne : (theta3 (I * (u : ℂ))).re ≠ 0 := hT3pos.ne'
  have hL2 : L ^ 2 = bVal u * T3 ^ 4 := by
    dsimp [L, bVal, T3]
    rw [div_pow]
    field_simp [hT3ne]
  have hM2 : M ^ 2 = (1 - bVal u) * T3 ^ 4 := by
    have ht := tVal_eq_theta2 hu
    dsimp [tVal] at ht
    dsimp [M, T3]
    rw [ht, div_pow]
    field_simp [hT3ne]
  have hLM : 2 * L * M = 𝒜         Xy * T3 ^ 4 := by
    have hsq : (2 * L * M) ^ 2 = (𝒜         Xy * T3 ^ 4) ^ 2 := by
      have hXy_nn : 0 ≤ Xy := by
        dsimp [Xy]
        have hb0 := (bVal_pos hu).le
        have hb1 : 0 ≤ 1 - bVal u := by linarith [bVal_lt_one hu]
        positivity
      rw [mul_pow (𝒜         Xy), 𝒪            hXy_nn]
      dsimp [Xy]
      calc (2 * L * M) ^ 2 = 4 * L ^ 2 * M ^ 2 := by ring
        _ = 4 * (bVal u * T3 ^ 4) * ((1 - bVal u) * T3 ^ 4) := by rw [hL2, hM2]
        _ = 4 * bVal u * (1 - bVal u) * (T3 ^ 4) ^ 2 := by ring
    have hlhs : 0 ≤ 2 * L * M := by positivity
    have hrhs : 0 ≤ 𝒜         Xy * T3 ^ 4 := by positivity
    nlinarith
  rw [him]
  calc 60 * L * M * (L ^ 2 - M ^ 2)
      = 30 * (2 * L * M) * (L ^ 2 - M ^ 2) := by ring
    _ = 30 * (𝒜         Xy * T3 ^ 4) * (bVal u * T3 ^ 4 - (1 - bVal u) * T3 ^ 4) := by
        rw [hLM, hL2, hM2]
    _ = 30 * 𝒜         Xy * (2 * bVal u - 1) * T3 ^ 8 := by ring

/-- A differentiated Fourier series still has zero constant at the
cusp. This also follows by differentiating its power series in the nome. -/
private lemma first_fourier_cusp (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ (n : ℝ))
    (F : ℂ → ℂ) (hF : ∀ z, F z = ∑' n : ℕ, (b n : ℂ) * 𝒲           (2 * π * I * z) ^ n) :
    Tendsto (fun y : ℝ => (deriv F (1 / 4 + y * I)).im) atTop (𝓝 0) := by
  let a : ℂ := 2 * π * I
  let q := fun z : ℂ => 𝒲           (a * z)
  let p := fun y : ℝ => (1/4 : ℂ) + y * I
  let g := fun z : ℂ => ∑' n : ℕ, (b n : ℂ) * z ^ n
  let V := {z : ℂ | ‖z‖ < 1/2}
  have hV : IsOpen V := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : ℂ) ∈ V := by norm_num [V]
  have hm : Summable fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2 : ℝ)) (by norm_num)
  have hg : DifferentiableOn ℂ g V := by
    apply 𝒴                                              hm (fun n => by fun_prop) hV
    intro n z hz
    simp only [norm_mul, 𝓃                , 𝒞               , norm_pow]
    exact mul_le_mul (hb n) (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (by positivity) (by positivity)
  have hg' := hg.deriv hV
  have hq (z : ℂ) : HasDerivAt q (q z * a) z := by
    simpa [q] using! ((hasDerivAt_id z).const_mul a).cexp
  have h₁ (z : ℂ) (hz : q z ∈ V) : deriv F z = deriv g (q z) * (q z * a) := by
    rw [show F = g ∘ q from funext hF]
    exact ((hg.differentiableAt (hV.mem_nhds hz)).hasDerivAt.comp z (hq z)).deriv
  have ht : Tendsto (fun y : ℝ => q (p y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht' : Tendsto (fun y : ℝ => -(2 * π) * y) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by linarith [𝓖          ])).mpr tendsto_id
    have he (y : ℝ) : ‖q (p y)‖ = 𝔓        (-(2 * π) * y) := by
      simp [q, p, a, 𝓁               , mul_re, mul_im]
    simp_rw [he]
    exact 𝒷.comp                      ht'
  have h₁t := (hg'.differentiableAt (hV.mem_nhds h0)).continuousAt.tendsto.comp ht
  have hlim : Tendsto (fun y : ℝ => deriv F (p y)) atTop (𝓝 0) := by
    apply (show Tendsto (fun y : ℝ => deriv g (q (p y)) * (q (p y) * a)) atTop (𝓝 0) by
      simpa [𝒦                ] using h₁t.mul (ht.mul_const a)).congr'
    exact (show ∀ᶠ y : ℝ in atTop, q (p y) ∈ V from ht (hV.mem_nhds h0)).mono fun t ht' => (h₁ (p t) ht').symm
  simpa [p, 𝒦                ] using (𝔊.tendsto                     0).comp hlim

/-- Differentiate a Fourier series with polynomially bounded coefficients
inside the upper half-plane. -/
private noncomputable def hsum (n : ℕ) : ℝ := ∑ j ∈ 𝔔          1 n, 1 / (j : ℝ)^2

/-! ### Euler derivatives of the two series -/

private noncomputable def hCoeff (k : ℕ) : ℝ :=
  gCoeff k * (35 * hsum k - 136 * hsum (2*k))

private def LinearGrowth (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |a k| ≤ C * ((k : ℝ) + 1)

private lemma growsA : LinearGrowth gCoeff := by
  refine ⟨1, zero_le_one, fun k => ?_⟩
  rw [abs_of_nonneg (gCoeff_nonneg k)]
  linarith [gCoeff_le_one k, 𝒬               (α := ℝ) k]

private lemma growsH : LinearGrowth hCoeff := by
  refine ⟨307, by norm_num, fun k => ?_⟩
  rw [hCoeff, abs_mul, abs_of_nonneg (gCoeff_nonneg k)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gCoeff_le_one k)).trans (harmonic_bound k)

private noncomputable def moment (a : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ)^i * a k * x^k

private lemma momentA (x : ℝ) : moment gCoeff 0 x = gSeries x := by
  simp [moment, gSeries]

private lemma moment_bound {a : ℕ → ℝ} (ha : LinearGrowth a) (i : ℕ) :
    ∃ C : ℝ, ∀ k : ℕ, |(k : ℝ)^i * a k| * 1^k ≤ C * ((k : ℝ)+1)^(i+1) := by
  obtain ⟨C, hC, h⟩ := ha
  refine ⟨C, fun k => ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)^i), one_pow, mul_one]
  calc
    _ ≤ ((k : ℝ)+1)^i * (C * ((k : ℝ)+1)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (h k)
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma moment_sum {a : ℕ → ℝ} (ha : LinearGrowth a) (i : ℕ) {x : ℝ}
    (hx : |x| < 1) :
    HasSum (fun k : ℕ => (k : ℝ)^i * a k * x^k) (moment a i x) := by
  obtain ⟨_, hb⟩ := moment_bound ha i
  exact (summable_powerSeries_ball one_pos hb hx).hasSum

private lemma moment_cont {a : ℕ → ℝ} (ha : LinearGrowth a) (i : ℕ) {x : ℝ}
    (hx : |x| < 1) : ContinuousAt (moment a i) x := by
  obtain ⟨_, hb⟩ := moment_bound ha i
  exact (hasDerivAt_powerSeries_ball one_pos hb hx).continuousAt

private lemma moment_shift {a : ℕ → ℝ} (ha : LinearGrowth a) (i : ℕ) {x : ℝ}
    (hx : |x| < 1) :
    HasSum (fun k : ℕ => ((k : ℝ)+1)^(i+1) * a (k+1) * x^(k+1)) (moment a (i+1) x) := by
  simpa only [𝕩                   , 𝒶            , 𝓪           , 𝓀           , zero_pow
    (Nat.succ_ne_zero i), zero_mul, sub_zero] using
      (hasSum_nat_add_iff' 1).mpr (moment_sum ha (i+1) hx)

private lemma moment_deriv {a : ℕ → ℝ} (ha : LinearGrowth a) (i : ℕ) {x : ℝ}
    (hx : |x| < 1) (hx0 : 0 < x) :
    HasDerivAt (moment a i) (moment a (i+1) x / x) x := by
  obtain ⟨_, hb⟩ := moment_bound ha i
  refine (hasDerivAt_powerSeries_ball one_pos hb hx).congr_deriv ?_
  rw [eq_div_iff hx0.ne', ← tsum_mul_right, ← (moment_shift ha i hx).tsum_eq]
  apply tsum_congr
  intro k
  push_cast
  ring

private lemma hsum_succ (n : ℕ) : hsum (n+1) = hsum n + 1 / ((n : ℝ)+1)^2 := by
  unfold hsum
  rw [𝕭                       (show 1 ≤ n+1 by omega)]
  push_cast
  rfl

private lemma hCoeff_rec (k : ℕ) :
    ((k : ℝ)+1)^3 * hCoeff (k+1) - ((k : ℝ)+1/2)^3 * hCoeff k =
      ((k : ℝ)+1) * gCoeff (k+1) - 34 * ((k : ℝ)+1/2) * gCoeff k := by
  have hm : 35 * hsum (k+1) - 136 * hsum (2*(k+1)) =
      35 * hsum k - 136 * hsum (2*k) + 1 / ((k : ℝ)+1)^2 -
        34 / ((k : ℝ)+1/2)^2 := by
    rw [hsum_succ, show 2*(k+1) = 2*k+1+1 by omega, hsum_succ, hsum_succ (2*k)]
    push_cast
    rw [show (2 : ℝ)*k+1+1 = 2*(k+1) by ring, show (2 : ℝ)*k+1 = 2*(k+1/2) by ring]
    field_simp
    ring
  have h1 : ((k : ℝ)+1)^3 * gCoeff (k+1) * (1 / ((k : ℝ)+1)^2) =
      ((k : ℝ)+1) * gCoeff (k+1) := by field_simp
  have h2 : ((k : ℝ)+1)^3 * gCoeff (k+1) * (34 / ((k : ℝ)+1/2)^2) =
      34 * ((k : ℝ)+1/2) * gCoeff k := by
    rw [gCoeff_recurrence]
    field_simp
  unfold hCoeff
  rw [hm]
  linear_combination (35 * hsum k - 136 * hsum (2*k)) * gCoeff_recurrence k + h1 - h2

/-- Evaluating θ³ − X(θ + 1/2)³. -/
private noncomputable def Lseries (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  moment a 3 x - x * (moment a 3 x + 3/2 * moment a 2 x +
    3/4 * moment a 1 x + 1/8 * moment a 0 x)

private lemma Lseries_sum {a : ℕ → ℝ} (ha : LinearGrowth a) {x : ℝ}
    (hx : |x| < 1) :
    HasSum (fun k : ℕ =>
      (((k : ℝ)+1)^3 * a (k+1) - ((k : ℝ)+1/2)^3 * a k) * x^(k+1)) (Lseries a x) := by
  have h := (moment_shift ha 2 hx).sub
    (((((moment_sum ha 3 hx).add ((moment_sum ha 2 hx).mul_left (3/2))).add
      ((moment_sum ha 1 hx).mul_left (3/4))).add ((moment_sum ha 0 hx).mul_left (1/8))).mul_left x)
  exact h.congr_fun fun k => by ring

private lemma Lseries_A {x : ℝ} (hx : |x| < 1) : Lseries gCoeff x = 0 := by
  apply (Lseries_sum growsA hx).unique
  simp [gCoeff_recurrence]

private lemma Lseries_H {x : ℝ} (hx : |x| < 1) :
    Lseries hCoeff x = (1-34*x) * moment gCoeff 1 x - 17*x * moment gCoeff 0 x := by
  apply (Lseries_sum growsH hx).unique
  rw [show (1-34*x) * moment gCoeff 1 x = moment gCoeff 1 x -
    34*x * moment gCoeff 1 x by ring]
  refine (((moment_shift growsA 0 hx).sub ((moment_sum growsA 1 hx).mul_left (34*x))).sub
    ((moment_sum growsA 0 hx).mul_left (17*x))).congr_fun fun k => ?_
  rw [hCoeff_rec]
  ring

/-! ### Integrating the inhomogeneous equation -/

/-- The symmetric bilinear expression differentiating to A L(H) + H L(A). -/
private noncomputable def paired (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1-x) * (moment a 0 x * moment b 2 x + moment b 0 x * moment a 2 x -
    moment a 1 x * moment b 1 x) -
  (x * (1/2)) * (moment a 0 x * moment b 1 x + moment b 0 x * moment a 1 x) -
  (x * (1/4)) * (moment a 0 x * moment b 0 x)

private lemma paired_deriv {a b : ℕ → ℝ} (ha : LinearGrowth a) (hb : LinearGrowth b)
    {x : ℝ} (hx : |x| < 1) (hx0 : 0 < x) :
    HasDerivAt (paired a b) ((moment a 0 x * Lseries b x + moment b 0 x * Lseries a x) / x) x := by
  have da (i : ℕ) := moment_deriv ha i hx hx0
  have db (i : ℕ) := moment_deriv hb i hx hx0
  have dx := hasDerivAt_id' x
  have h := (((dx.const_sub 1).mul ((((da 0).mul (db 2)).add ((db 0).mul (da 2))).sub
    ((da 1).mul (db 1)))).sub ((dx.mul_const (1/2)).mul (((da 0).mul (db 1)).add
      ((db 0).mul (da 1))))).sub ((dx.mul_const (1/4)).mul ((da 0).mul (db 0)))
  refine h.congr_deriv ?_
  unfold Lseries
  norm_num
  field_simp
  ring

private lemma paired_cont {a b : ℕ → ℝ} (ha : LinearGrowth a) (hb : LinearGrowth b)
    {x : ℝ} (hx : |x| < 1) : ContinuousAt (paired a b) x := by
  have ca (i : ℕ) := moment_cont ha i hx
  have cb (i : ℕ) := moment_cont hb i hx
  unfold paired
  fun_prop

private lemma moment_zero (a : ℕ → ℝ) (i : ℕ) :
    moment a i 0 = (0 : ℝ)^i * a 0 := by
  unfold moment
  rw [tsum_eq_single 0]
  · simp
  intro k hk
  simp [zero_pow hk]

private lemma paired_zero (a b : ℕ → ℝ) : paired a b 0 = 0 := by
  simp [paired, moment_zero]

private lemma flat_zero {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hc : ∀ t : ℝ, |t| < 1 → ContinuousAt f t)
    (hd : ∀ t : ℝ, |t| < 1 → 0 < t → HasDerivAt f 0 t)
    {x : ℝ} (hx : |x| < 1) (hx0 : 0 < x) : f x = 0 := by
  have hu : ∀ t ∈ Set.Icc (0 : ℝ) x, |t| < 1 := fun t ht => by
    rw [abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (le_abs_self _) hx)
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hx0
    (fun t ht => (hc t (hu t ht)).continuousWithinAt)
    (fun t ht => hd t (hu t (𝓦                       ht)) ht.1)
  simpa [h0] using (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hx0.ne')

private lemma paired_A {x : ℝ} (hx : |x| < 1) (hx0 : 0 < x) : paired gCoeff gCoeff x = 0 := by
  refine flat_zero (paired_zero _ _) (fun _ ht => paired_cont growsA growsA ht) ?_ hx hx0
  intro t ht ht0
  simpa [Lseries_A ht] using paired_deriv growsA growsA ht ht0

private lemma paired_H {x : ℝ} (hx : |x| < 1) (hx0 : 0 < x) :
    paired gCoeff hCoeff x = ((1-34*x) * moment gCoeff 0 x ^ 2 - 1) * (1/2) := by
  apply sub_eq_zero.mp
  refine flat_zero (f := fun t => paired gCoeff hCoeff t -
    ((1-34*t) * moment gCoeff 0 t ^ 2 - 1) * (1/2)) ?_ ?_ ?_ hx hx0
  · simp [paired_zero, moment_zero, gCoeff]
  · intro t ht
    have hc := paired_cont growsA growsH ht
    have hm := moment_cont growsA 0 ht
    fun_prop
  · intro t ht ht0
    have h := (paired_deriv growsA growsH ht ht0).sub
      ((((((hasDerivAt_id' t).const_mul 34).const_sub 1).mul
        ((moment_deriv growsA 0 ht ht0).pow 2)).sub_const 1).mul_const (1/2))
    refine h.congr_deriv ?_
    rw [Lseries_A ht, Lseries_H ht]
    norm_num
    field_simp
    ring

/-! ### The quotient along the elliptic parameter -/

private noncomputable def xVal (y : ℝ) : ℝ := 4 * bVal (4*y) * (1-bVal (4*y))

private noncomputable def sVal (y : ℝ) : ℝ := 𝒜         (1-xVal y)

private lemma xVal_mem {y : ℝ} (hy : 1/4 < y) : 0 < xVal y ∧ xVal y < 1 := by
  have hu0 : 0 < 4*y := by linarith
  have hb0 := bVal_pos hu0
  have hb1 := bVal_lt_one hu0
  have hb_half := half_lt_bVal (by linarith : 1 < 4*y)
  unfold xVal
  exact ⟨by nlinarith, by nlinarith [sq_pos_of_pos (show 0 < 2 * bVal (4*y) - 1 by linarith)]⟩

private lemma xVal_abs {y : ℝ} (hy : 1/4 < y) : |xVal y| < 1 := by
  rw [abs_of_pos (xVal_mem hy).1]
  exact (xVal_mem hy).2

private lemma xVal_tendsto : Tendsto xVal atTop (𝓝 0) := by
  have h : Tendsto (fun y => (𝒜         (xVal y))^2) atTop (𝓝 (0^2)) := tendsto_U_atTop.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1/4 : ℝ)] with y hy
  exact 𝒪            (xVal_mem hy).1.le

private noncomputable def jet (a : ℕ → ℝ) (i : ℕ) (y : ℝ) : ℝ := moment a i (xVal y)

private lemma jetA_theta {y : ℝ} (hy : 1/4 < y) :
    jet gCoeff 0 y = (theta3 (I * ((4*y : ℝ) : ℂ))).re ^ 4 := by
  rw [jet, momentA]
  exact (theta3_pow_four_eq_gSeries (by linarith : 1 < 4*y)).symm

private lemma jetA_pos {y : ℝ} (hy : 1/4 < y) : 0 < jet gCoeff 0 y := by
  rw [jetA_theta hy]
  exact pow_pos (zero_lt_one.trans (theta3_pure_imag_re_pos (by linarith))) _

private lemma xVal_deriv {y : ℝ} (hy : 1/4 < y) :
    HasDerivAt xVal (-(4 * π * sVal y * jet gCoeff 0 y * xVal y)) y := by
  rw [jet, momentA]
  exact hasDerivAt_X_val hy

private lemma jet_deriv {a : ℕ → ℝ} (ha : LinearGrowth a) (i : ℕ) {y : ℝ} (hy : 1/4 < y) :
    HasDerivAt (jet a i) (-(4 * π) * sVal y * jet gCoeff 0 y * jet a (i+1) y) y := by
  have hx := (xVal_mem hy).1
  refine ((moment_deriv ha i (xVal_abs hy) hx).comp y (xVal_deriv hy)).congr_deriv ?_
  rw [show moment a (i+1) (xVal y) = jet a (i+1) y by rfl]
  field_simp

private lemma sVal_deriv {y : ℝ} (hy : 1/4 < y) :
    HasDerivAt sVal (4 * π * jet gCoeff 0 y * xVal y / 2) y := by
  have hx : 0 < 1 - xVal y := sub_pos.mpr (xVal_mem hy).2
  refine (((xVal_deriv hy).const_sub 1).sqrt hx.ne').congr_deriv ?_
  unfold sVal
  field_simp

private noncomputable def ratio (y : ℝ) : ℝ := jet hCoeff 0 y / jet gCoeff 0 y

private noncomputable def slopeVal (y : ℝ) : ℝ :=
  -(4 * π) * sVal y * (jet hCoeff 1 y - ratio y * jet gCoeff 1 y)

private lemma ratio_deriv {y : ℝ} (hy : 1/4 < y) :
    HasDerivAt ratio (slopeVal y) y := by
  have ha := (jetA_pos hy).ne'
  refine ((jet_deriv growsH 0 hy).div (jet_deriv growsA 0 hy) ha).congr_deriv ?_
  unfold slopeVal ratio
  norm_num
  field_simp
  ring

private lemma slope_identity {c s x a a₁ a₂ h h₁ h₂ v : ℝ} (hs : s^2 = 1-x) (hv : v*a = h) :
    (-c * (c*a*x/2)) * (h₁-v*a₁) +
      -c*s * (-c*s*a*h₂ - ((-c*s*(h₁-v*a₁))*a₁ + v*(-c*s*a*a₂))) =
    c^2 * (((1-x) * (a*h₂+h*a₂-a₁*h₁) - x*(1/2) * (a*h₁+h*a₁) - x*(1/4)*(a*h)) -
      v * ((1-x) * (a*a₂+a*a₂-a₁*a₁) - x*(1/2)*(a*a₁+a*a₁) - x*(1/4)*(a*a))) := by
  rw [← hv]
  linear_combination c^2 * (a*h₂-h₁*a₁+v*a₁^2-v*a*a₂) * hs

private noncomputable def target (y : ℝ) : ℝ :=
  8 * π^2 * ((1-34*xVal y) * jet gCoeff 0 y ^ 2 - 1)

private lemma slope_deriv {y : ℝ} (hy : 1/4 < y) : HasDerivAt slopeVal (target y) y := by
  have hx := xVal_mem hy
  have hb : (4 * π)^2 * (paired gCoeff hCoeff (xVal y) -
      ratio y * paired gCoeff gCoeff (xVal y)) = target y := by
    rw [paired_A (xVal_abs hy) hx.1, paired_H (xVal_abs hy) hx.1]
    unfold target jet
    ring
  have hs : sVal y ^ 2 = 1 - xVal y := 𝒪            (sub_nonneg.mpr hx.2.le)
  have hv : ratio y * jet gCoeff 0 y = jet hCoeff 0 y := div_mul_cancel₀ _ (jetA_pos hy).ne'
  refine (((sVal_deriv hy).const_mul (-(4 * π))).mul
    ((jet_deriv growsH 1 hy).sub ((ratio_deriv hy).mul (jet_deriv growsA 1 hy)))).congr_deriv ?_
  exact (slope_identity (c := 4 * π) (a₁ := jet gCoeff 1 y) (a₂ := jet gCoeff 2 y)
    (h₁ := jet hCoeff 1 y) (h₂ := jet hCoeff 2 y) hs hv).trans hb

private lemma ratio_cusp : Tendsto ratio atTop (𝓝 0) := by
  have ht (a : ℕ → ℝ) (ha : LinearGrowth a) :
      Tendsto (jet a 0) atTop (𝓝 (a 0)) := by
    have hu := (moment_cont ha 0 (x := 0) (by norm_num)).tendsto.comp xVal_tendsto
    simpa only [moment_zero, pow_zero, one_mul] using! hu
  have hA : gCoeff 0 = 1 := by simp [gCoeff]
  have hH : hCoeff 0 = 0 := by simp [hCoeff, hsum]
  simpa only [hH, zero_div] using! (ht _ growsH).div (ht _ growsA) (by simp [hA])

/-! ### Inversion restricted to the unit circle -/

open scoped ComplexConjugate

private noncomputable def eis (z : ℂ) : ℂ :=
  1 + 240 * ∑' n : ℕ+, (𝓰                        3 n : ℂ) * cexp (2 * π * I * z) ^ (n : ℕ)

private lemma eis_eq (z : UpperHalfPlane) : eis z = ModularForm.E₄ z := by
  have hs := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ z
  change ModularForm.E₄ z = _ at hs
  rw [show bernoulli 4 = -1/30 from by decide +kernel] at hs
  norm_num at hs
  exact hs.symm

private lemma eis_conj (z : ℂ) : eis (-conj z) = conj (eis z) := by
  unfold eis
  simp only [map_add, map_one, map_mul, map_ofNat, 𝔘                ]
  congr 2
  apply tsum_congr
  intro n
  simp only [map_mul, map_pow, 𝔑                  , ← 𝔡               , 𝓾             ,
    map_ofNat, map_natCast, mul_neg, neg_mul]

private lemma eis_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ eis z := by
  refine (UpperHalfPlane.mdifferentiableAt_iff.mp
    (ModularFormClass.holo ModularForm.E₄ (⟨z, hz⟩ : ℍ))).congr_of_eventuallyEq ?_
  change eis =ᶠ[𝓝 z] (ModularForm.E₄ ∘ UpperHalfPlane.ofComplex)
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with w hw
  change eis w = ModularForm.E₄ (UpperHalfPlane.ofComplex (⟨w, hw⟩ : ℍ))
  rw [UpperHalfPlane.ofComplex_apply]
  exact eis_eq ⟨w, hw⟩

private lemma eis_reflect {z : ℂ} (hz : 0 < z.im) : eis (-z⁻¹) = z^4 * eis z := by
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hs : ((ModularGroup.S • w : UpperHalfPlane) : ℂ) = -z⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    exact inv_neg
  rw [← hs, eis_eq, weight_four_S]
  exact congrArg ((z^4) * ·) (eis_eq w).symm

private lemma eis_differentiated {z : ℂ} (hz : 0 < z.im) :
    deriv eis (-z⁻¹) = 4 * z^5 * eis z + z^6 * deriv eis z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have ht : 0 < (-z⁻¹).im := by
    rw [𝔩             , 𝕟             ]
    have hn' := 𝕝.mpr                  hn
    simp only [neg_div, neg_neg]
    positivity
  have h := (eis_diff ht).hasDerivAt.comp z ((hasDerivAt_id' z).fun_inv hn).neg
  have h' := (((hasDerivAt_id' z).pow 4).mul (eis_diff hz).hasDerivAt).congr_of_eventuallyEq
    (show (eis ∘ (fun w : ℂ => -w⁻¹)) =ᶠ[𝓝 z] fun w => w^4 * eis w by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with w hw
      exact eis_reflect hw)
  have he := h.unique h'
  norm_num at he
  field_simp [hn] at he
  rw [one_div] at he
  linear_combination he

private lemma eis_on_circle {p : ℂ} (hp : 0 < p.im) (hi : p⁻¹ = conj p) :
    (p^2 * eis p).im = 0 ∧
    (p^3 * (deriv eis p * I)).im = -2 * (p^2 * eis p).re := by
  have h0 : p ≠ 0 := by rintro rfl; simp at hp
  have hr := eis_reflect hp
  have hd := eis_differentiated hp
  rw [hi, eis_conj] at hr
  rw [hi, show deriv eis (-conj p) = -conj (deriv eis p) from
    by simpa using deriv_neg_conj eis 1 (by simpa using eis_conj) p] at hd
  have hc : conj (p^2 * eis p) = p^2 * eis p := by
    rw [map_mul, map_pow, ← hi, hr]
    field_simp
  have hc' : conj (p^3 * (deriv eis p * I)) =
      4 * (p^2 * eis p) * I + p^3 * (deriv eis p * I) := by
    rw [map_mul, map_pow, map_mul, 𝓾             , ← hi, neg_eq_iff_eq_neg.mp hd]
    field_simp
  have hu := congrArg 𝓼          hc
  have hv := congrArg 𝓼          hc'
  rw [𝔥              ] at hu
  have h4 (z : ℂ) : (4*z).re = 4*z.re := by norm_num [mul_re]
  simp only [𝔥              , 𝔪             , 𝕞               , h4] at hv
  constructor <;> linarith

private lemma eis_level15 {v : ℝ} (hv : 1/4 < v) (hv2 : v^2 = 15/16) :
    let p : ℂ := 1/4 + v * I
    let d := deriv eis p * I
    7 * (eis p).im = 4*v * (eis p).re ∧
    11 * d.im + 12*v * d.re + 28 * (eis p).re + 16*v * (eis p).im = 0 := by
  intro p d
  have hpr : p.re = 1/4 := by norm_num [p, mul_re]
  have hpi : p.im = v := by norm_num [p, mul_im]
  have hn : normSq p = 1 := by rw [normSq_apply, hpr, hpi]; nlinarith
  have hi : p⁻¹ = conj p := by simp [inv_def, hn]
  obtain ⟨he,hd⟩ := eis_on_circle (by linarith : 0 < p.im) hi
  change (p^3 * d).im = _ at hd
  have hr₂ : (p^2).re = -7/8 := by rw [pow_two, mul_re, hpr, hpi]; nlinarith
  have hi₂ : (p^2).im = v/2 := by rw [pow_two, mul_im, hpr, hpi]; ring
  have hr₃ : (p^3).re = -11/16 := by rw [pow_succ, mul_re, hr₂, hi₂, hpr, hpi]; nlinarith
  have hi₃ : (p^3).im = -3*v/4 := by rw [pow_succ, mul_im, hr₂, hi₂, hpr, hpi]; ring
  rw [mul_im, hr₂, hi₂] at he
  rw [mul_im, hr₃, hi₃, mul_re (p^2) (eis p), hr₂, hi₂] at hd
  constructor <;> linarith

/-! ### Real and imaginary derivatives on the vertical line -/

private noncomputable def uVal (y : ℝ) : ℝ := 𝒜         (xVal y)

private lemma uVal_deriv {y : ℝ} (hy : 1/4 < y) :
    HasDerivAt uVal (-(2 * π) * sVal y * jet gCoeff 0 y * uVal y) y := by
  have hx := (xVal_mem hy).1
  have hpos : 0 < uVal y := 𝒱.mpr             hx
  have hsq : uVal y ^ 2 = xVal y := 𝒪            hx.le
  refine ((xVal_deriv hy).sqrt hx.ne').congr_deriv ?_
  change -(4 * π * sVal y * jet gCoeff 0 y * xVal y) / (2 * uVal y) = _
  rw [← hsq]
  field_simp
  ring

private lemma eis_re {y : ℝ} (hy : 1/4 < y) :
    (eis (1/4 + y*I)).re = (1-34*xVal y) * jet gCoeff 0 y ^ 2 := by
  let p : ℍ := ⟨1 / 4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
  change (eis p).re = _
  rw [eis_eq, jetA_theta hy, ← pow_mul]
  exact E4_re_eq_theta hy

private lemma eis_im {y : ℝ} (hy : 1/4 < y) :
    (eis (1/4 + y*I)).im = 30 * uVal y * sVal y * jet gCoeff 0 y ^ 2 := by
  let p : ℍ := ⟨1 / 4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
  have hs : sVal y = 2 * bVal (4*y) - 1 := by
    have hsq : (2 * bVal (4*y) - 1)^2 = 1 - xVal y := by unfold xVal; ring
    rw [sVal, ← hsq, 𝒹            (by linarith [half_lt_bVal (by linarith : 1 < 4*y)])]
  change (eis p).im = _
  rw [eis_eq, jetA_theta hy, hs, ← pow_mul]
  exact E4_im_eq_theta hy

private lemma eis_line {y : ℝ} (hy : 1/4 < y) :
    let d := deriv eis (1/4 + y*I) * I
    HasDerivAt (fun t : ℝ => (eis (1/4 + t*I)).re) d.re y ∧
    HasDerivAt (fun t : ℝ => (eis (1/4 + t*I)).im) d.im y := by
  have hp : HasDerivAt (fun t : ℂ => 1/4 + t*I) I (y : ℂ) := by
    simpa using! (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (1/4))
  have hd := (eis_diff (show 0 < (1/4 + y*I).im by norm_num [mul_im]; linarith)).hasDerivAt.comp (y : ℂ) hp
  refine ⟨hd.real_of_complex, ?_⟩
  simpa [𝒦                , 𝓅             , 𝓬             ] using (hd.const_mul (-I)).real_of_complex

private lemma eis_slope_re {y : ℝ} (hy : 1/4 < y) :
    (deriv eis (1/4 + y*I) * I).re =
    4 * π * sVal y * jet gCoeff 0 y ^ 2 *
      (34*xVal y * jet gCoeff 0 y - 2*(1-34*xVal y) * jet gCoeff 1 y) := by
  apply (eis_line hy).1.unique
  have hd := (((xVal_deriv hy).const_mul 34).const_sub 1).mul ((jet_deriv growsA 0 hy).pow 2)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy] with t ht
    exact eis_re ht
  · norm_num
    ring

private lemma eis_slope_im {y : ℝ} (hy : 1/4 < y) :
    (deriv eis (1/4 + y*I) * I).im =
    60 * π * uVal y * jet gCoeff 0 y ^ 2 *
      ((2*xVal y-1) * jet gCoeff 0 y - 4*(1-xVal y) * jet gCoeff 1 y) := by
  apply (eis_line hy).2.unique
  have hd := (((uVal_deriv hy).const_mul 30).mul (sVal_deriv hy)).mul ((jet_deriv growsA 0 hy).pow 2)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy] with t ht
    exact eis_im ht
  · have hs : sVal y ^ 2 = 1-xVal y := 𝒪            (sub_nonneg.mpr (xVal_mem hy).2.le)
    norm_num
    linear_combination -(60 * π * uVal y * jet gCoeff 0 y ^ 2 *
      (jet gCoeff 0 y + 4*jet gCoeff 1 y)) * hs

/-! ### Solving the two algebraic equations -/

private lemma level15_values {x u s v r : ℝ} (hv : 0 < v) (hv2 : v^2 = 15/16)
    (hu : 0 < u) (hu2 : u^2 = x) (hs : 0 < s) (hs2 : s^2 = 1-x)
    (hr : 0 < r) (hr2 : r^2 = 5)
    (he : 7 * (30*u*s) = 4*v * (1-34*x)) :
    x = (47-21*r)/128 ∧ u = (7-3*r)/16 ∧ v*s = 3*(7*r+5)/64 := by
  have hx : 0 < 1-34*x := pos_of_mul_pos_right
    (show 0 < 4*v * (1-34*x) from he ▸ by positivity) (by positivity)
  have he2 := congrArg (fun z : ℝ => z^2) he
  simp only [mul_pow, hu2, hs2, hv2] at he2
  have hroot : (x-(47-21*r)/128) * (x-(47+21*r)/128) = 0 := by
    linear_combination -(1/61440) * he2 - (441/16384) * hr2
  have hx' := sub_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_right (by linarith))
  refine ⟨hx', ?_, ?_⟩
  · have hpos : 0 < 7-3*r := by nlinarith
    have hu' : u^2 = ((7-3*r)/16)^2 := by rw [hu2, hx']; linear_combination -(9/256)*hr2
    nlinarith
  · have hs' : (v*s)^2 = (3*(7*r+5)/64)^2 := by
      rw [mul_pow, hv2, hs2, hx']
      linear_combination -(441/4096)*hr2
    nlinarith [mul_pos hv hs]

private lemma level15_convert {r : ℝ} (hr : 0 < r) (hr2 : r^2 = 5) :
    (7-3*r)/16 = 8/(12+4*r)^2 := by
  rw [eq_div_iff (by positivity)]
  linear_combination (-3*r-11)*hr2

private lemma level15_weight {x u h r A B : ℝ}
    (hx : x = (47-21*r)/128) (hu : u = (7-3*r)/16) (hh : h = 3*(7*r+5)/64)
    (hr : 0 < r) (hr2 : r^2 = 5)
    (he : 660 * π * u * ((2*x-1) * A - 4*(1-x) * B) +
      48 * h * π * (34*x * A - 2*(1-34*x) * B) + 28 * (1-34*x) + 480*h*u = 0) :
    6*(7*r+5) * B + (5*r-1) * A = 32/π := by
  have hpos : 0 < 3*(17*r-35)/8 := by nlinarith
  rw [eq_div_iff Real.pi_ne_zero]
  apply mul_left_cancel₀ hpos.ne'
  rw [hx, hu, hh] at he
  linear_combination -he + (-945/32 - 123/8 * π * A + 693/4 * π * B) * hr2

private lemma ramanujan {v : ℝ} (hv : 1/4 < v) (hv2 : v^2 = 15/16) :
    xVal v = (8 / (12 + 4 * 𝒜         5)^2)^2 ∧
    HasSum (fun k : ℕ => (6 * (7 * 𝒜         5 + 5) * k + (5 * 𝒜         5 - 1)) *
      (gCoeff k * xVal v ^ k)) (32/π) := by
  obtain ⟨he,hd⟩ := eis_level15 hv hv2
  rw [eis_im hv, eis_re hv] at he
  rw [eis_slope_re hv, eis_slope_im hv, eis_im hv, eis_re hv] at hd
  have ha := (sq_pos_of_pos (jetA_pos hv)).ne'
  have he' : 7 * (30*uVal v*sVal v) = 4*v * (1-34*xVal v) := by
    apply mul_right_cancel₀ ha
    linear_combination he
  have hx := xVal_mem hv
  have hu : uVal v ^ 2 = xVal v := 𝒪            hx.1.le
  have hr : 0 < 𝒜         5 := by positivity
  have hr₂ : 𝒜         5 ^ 2 = 5 := 𝒪            (by norm_num)
  obtain ⟨hx', hu', hh⟩ := level15_values (s := sVal v) (u := uVal v) (by linarith) hv2
    (𝒱.mpr             hx.1) hu (𝒱.mpr             (sub_pos.mpr hx.2))
    (𝒪            (sub_nonneg.mpr hx.2.le)) hr hr₂ he'
  have hw : 6 * (7 * 𝒜         5 + 5) * jet gCoeff 1 v +
      (5 * 𝒜         5 - 1) * jet gCoeff 0 v = 32/π := by
    apply level15_weight hx' hu' hh hr hr₂
    apply mul_right_cancel₀ ha
    linear_combination hd
  refine ⟨hu.symm.trans (congrArg (·^2) (hu'.trans (level15_convert hr hr₂))), ?_⟩
  rw [← hw]
  exact (((moment_sum growsA 1 (xVal_abs hv)).mul_left (6 * (7 * 𝒜         5 + 5))).add
    ((moment_sum growsA 0 (xVal_abs hv)).mul_left (5 * 𝒜         5 - 1))).congr_fun fun k => by ring

private lemma prove_H1 : H1 := by
  let v := 𝒜         15 / 4
  have hv₂ : v ^ 2 = 15/16 := by dsimp [v]; rw [div_pow, 𝒪            (by norm_num)]; norm_num
  have hvpos : 0 < v := by dsimp [v]; positivity
  have hv : 1/4 < v := by nlinarith
  have hτ : 4 * (v : ℂ) * I = I * ((4*v : ℝ) : ℂ) := by push_cast; ring
  unfold H1
  dsimp only
  rw [hτ]
  exact ramanujan hv hv₂

/-! ### Identification with the vertical Fourier derivative -/

private noncomputable def sunF (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((∑ d ∈ n.divisors, 1 / (d : ℝ)^3 : ℝ) : ℂ) * 𝒲           (2 * π * I * z) ^ n

private noncomputable def compareF (y : ℝ) : ℝ :=
  (240 / π) * (deriv sunF (1 / 4 + y * I)).im

private noncomputable def slopeF (y : ℝ) : ℝ :=
  (240 / π) * (deriv (deriv sunF) (1 / 4 + y * I)).re

private lemma sunF_reg : DifferentiableOn ℂ (deriv sunF) {z : ℂ | 0 < z.im} :=
  (fourier_regular _ divisor_bound sunF (fun _ => rfl)).1.deriv
    (isOpen_lt continuous_const continuous_im)

private lemma compareF_deriv {y : ℝ} (hy : 1/4 < y) : HasDerivAt compareF (slopeF y) y := by
  have hp : (1 / 4 + y * I) ∈ {z : ℂ | 0 < z.im} := by norm_num [mul_im]; linarith
  exact (vertical_derivative (deriv sunF) y (sunF_reg.differentiableAt
    ((isOpen_lt continuous_const continuous_im).mem_nhds hp))).const_mul (240/π)

private lemma vertical_real (f : ℂ → ℂ) (v : ℝ)
    (hf : DifferentiableAt ℂ f (1 / 4 + v * I)) :
    HasDerivAt (fun t : ℝ => (f (1 / 4 + t * I)).re)
      (-(deriv f (1 / 4 + v * I)).im) v := by
  have hp : HasDerivAt (fun t : ℂ => 1 / 4 + t * I) I (v : ℂ) := by
    simpa using! (((hasDerivAt_id (v : ℂ)).mul_const I).const_add (1 / 4))
  simpa [𝒦                , 𝓅             ] using (hf.hasDerivAt.comp (v : ℂ) hp).real_of_complex

private lemma slopeF_deriv {y : ℝ} (hy : 1/4 < y) : HasDerivAt slopeF (target y) y := by
  let p : ℍ := ⟨1 / 4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hp : (p : ℂ) ∈ {z : ℂ | 0 < z.im} := p.im_pos
  have he : (ModularForm.E₄ p).re = (1-34*xVal y) * jet gCoeff 0 y ^ 2 := by
    rw [jetA_theta hy, ← pow_mul]
    exact E4_re_eq_theta hy
  have hd := (sunF_reg.deriv hU).differentiableAt (hU.mem_nhds hp)
  refine ((vertical_real (deriv (deriv sunF)) y hd).const_mul (240 / π)).congr_deriv ?_
  change (240 / π) * (-(deriv (deriv (deriv sunF)) (p : ℂ)).im) = _
  rw [fourier_E₄ sunF divisor_bound (fun _ => rfl) p]
  have hid : (I * (π : ℂ)^3 / 30) = (((π^3 /30 : ℝ) : ℂ) * I) := by
    push_cast
    ring
  rw [hid]
  simp only [neg_mul, 𝔩             , 𝓬             , 𝓅             , 𝒾                ,
    𝓉                , 𝔃           , 𝔄           , 𝕖             , 𝕗             , he,
    zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  unfold target
  field_simp [𝓖.ne'          ]
  ring

private lemma compareF_cusp : Tendsto compareF atTop (𝓝 0) := by
  simpa only [mul_zero] using! (first_fourier_cusp _ divisor_bound sunF (fun _ => rfl)).const_mul (240 / π)

private lemma ray_const {f : ℝ → ℝ} (hd : ∀ t : ℝ, 1/4 < t → HasDerivAt f 0 t)
    {x y : ℝ} (hx : 1/4 < x) (hy : 1/4 < y) : f x = f y :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

/-- A function with vanishing second derivative is affine on this ray.
The value at y is twice the value at t minus the value at 2t−y. -/
private lemma affine_cusp {f g : ℝ → ℝ}
    (hf : ∀ t : ℝ, 1/4 < t → HasDerivAt f (g t) t)
    (hg : ∀ t : ℝ, 1/4 < t → HasDerivAt g 0 t)
    (hc : Tendsto f atTop (𝓝 0)) {y : ℝ} (hy : 1/4 < y) : f y = 0 := by
  have he (t : ℝ) (ht : 1/4 < t) : f t - g y * t = f y - g y * y := by
    refine ray_const (f := fun z => f z - g y * z) ?_ ht hy
    intro z hz
    refine ((hf z hz).sub ((hasDerivAt_id' z).const_mul (g y))).congr_deriv ?_
    rw [ray_const hg hz hy]
    ring
  have htop : Tendsto (fun t : ℝ => 2*t-y) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventually_ge_atTop ((u+y)/2)] with t ht
    linarith
  have hd : Tendsto (fun t : ℝ => 2 * f t - f (2*t-y)) atTop (𝓝 0) := by
    simpa [𝒦                ] using (hc.const_mul 2).sub (hc.comp htop)
  have heq : Tendsto (fun _ : ℝ => f y) atTop (𝓝 0) := by
    apply hd.congr'
    filter_upwards [eventually_gt_atTop y] with t ht
    linarith [he t (by linarith), he (2*t-y) (by linarith)]
  exact tendsto_nhds_unique tendsto_const_nhds heq

private lemma compare_eq {y : ℝ} (hy : 1/4 < y) : ratio y = compareF y := by
  apply sub_eq_zero.mp
  refine affine_cusp (f := fun z => ratio z - compareF z)
    (g := fun z => slopeVal z - slopeF z) ?_ ?_ ?_ hy
  · exact fun z hz => (ratio_deriv hz).sub (compareF_deriv hz)
  · intro z hz
    simpa only [sub_self] using! (slope_deriv hz).sub (slopeF_deriv hz)
  · simpa only [sub_self] using ratio_cusp.sub compareF_cusp

private lemma companion {y : ℝ} (hy : 1/4 < y) :
    (∑' k : ℕ, hCoeff k * xVal y ^ k) = gSeries (xVal y) * (240/π) *
      (deriv sunF (1/4 + y*I)).im := by
  have h := (div_eq_iff (jetA_pos hy).ne').mp (compare_eq hy)
  have hH : jet hCoeff 0 y = ∑' k : ℕ, hCoeff k * xVal y ^ k := by simp [jet, moment]
  rw [← hH, h]
  rw [show jet gCoeff 0 y = gSeries (xVal y) from momentA _]
  unfold compareF
  ring

private lemma prove_H2 : H2 := by
  intro y hy
  have hτ : 4 * (y : ℂ) * I = I * ((4*y : ℝ) : ℂ) := by push_cast; ring
  dsimp only
  rw [hτ]
  exact companion hy

private lemma prove_H3 : H3 := by
  have hX_eq : (fun y : ℝ =>
      let τ : ℂ := 4 * (y : ℂ) * I
      let b := ((jacobiTheta (τ + 1)).re / (jacobiTheta τ).re) ^ 4
      4 * b * (1 - b)) =
      fun y : ℝ => 4 * bVal (4 * y) * (1 - bVal (4 * y)) := by
    ext y
    have hτ : 4 * (y : ℂ) * I = I * ((4 * y : ℝ) : ℂ) := by push_cast; ring
    dsimp only
    rw [hτ]
    rfl
  unfold H3
  rw [hX_eq]
  refine ⟨?_, tendsto_U_atTop⟩
  intro y hy
  refine ⟨(xVal_mem hy).1, (xVal_mem hy).2, hasDerivAt_X_val hy, ?_⟩
  let p : ℍ := ⟨1 / 4 + (y : ℂ) * I, by norm_num [mul_im]; linarith⟩
  have he := eis_im hy
  change (eis p).im = _ at he
  rw [eis_eq, jet, momentA] at he
  exact he

end SunCompanion

open SunCompanion in
theorem OMA.solution : type_of% @OMA.S_mo_495403.main :=
  assemble_solution prove_H1 prove_H2 prove_H3
