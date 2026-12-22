import FormalConjectures.ErdosProblems.«90»
import Mathlib

/-!
# A Gaussian certificate using the mixed-signature tower over ℚ(√241)

Credit: @masmt555. The arithmetic construction, prime budget and geometric transfer
are due to Eric Naslund, arXiv:2610.00016, sections on the field family, limiting
prime frequencies, and geometric transfer. His Lean development is available at
https://github.com/enaslund/unit-distance-bound-0.0427 (Apache-2.0).
The source proves a stronger exponent with different finite and infinite-place
profiles. We give an elementary certificate for the smaller exponent: plain
periods, a Gaussian at every place and the first term of the unconditional
Tsfasman–Vlăduț budget. No special value of a degree-8192 zeta function occurs.
The tower, the general asymptotic comparison and the window-to-graph step are
the three mathematical inputs still to port to the pinned project.
-/

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3
open Real MeasureTheory Set EuclideanGeometry NumberField NumberField.InfinitePlace
open scoped NumberField EuclideanGeometry BigOperators FourierTransform

/-- Arbitrarily large unramified quadratic extensions in the 41-cap tower,
with the five families of split prime ideals, mixed signature, and no norm below 7. -/
def H1 : Prop :=
  ∀ D : ℕ, ∃ (F K : Type) (_ : Field F) (_ : CharZero F) (_ : NumberField F)
      (_ : Field K) (_ : CharZero K) (_ : NumberField K) (_ : IsTotallyComplex K)
      (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
    let d := Module.finrank ℚ F
    let θ := (nrComplexPlaces F:ℝ)/d
    let ℓ := log |(NumberField.discr F:ℝ)| / d
    let localData := ∃ S : Fin 5 → Finset (Ideal (𝓞 F)),
      (∀ i, (S i).card * (![32,4,4,4,8] : Fin 5 → ℕ) i = d) ∧
      ∀ i, ∀ P ∈ S i, P.IsPrime ∧ P ≠ ⊥ ∧
        Ideal.absNorm P = (![16,9,25,707281,2825761] : Fin 5 → ℕ) i ∧
        Nat.card (P.primesOver (𝓞 K)) = 2
    D ≤ d ∧ 0 < nrRealPlaces F ∧ 49/100 ≤ θ ∧ θ ≤ 1/2 ∧
    ℓ ≤ (9/4:ℝ)*log 2 + 1/2*log 3615 ∧ (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 F) = 1) ∧ (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → 7 ≤ Ideal.absNorm P) ∧ localData

/-- The asymptotic relative-residue comparison and unconditional limiting
prime budget. The degree threshold form follows by choosing a subsequence of
arbitrarily large exceptions. Only the first term of each prime weight is needed. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [NumberField F]
      [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
      [Algebra F K] [Algebra.IsQuadraticExtension F K],
    let d := Module.finrank ℚ F
    let ℓ := log |(NumberField.discr F:ℝ)| / d
    let U := log (dedekindZeta_residue K / dedekindZeta_residue F) / d
    D ≤ d → 0 < nrRealPlaces F → ℓ ≤ (9/4:ℝ)*log 2 + 1/2*log 3615 →
    (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 F) = 1) → (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → 7 ≤ Ideal.absNorm P) →
    ∃ β : ℕ → ℝ, (∀ n, 0 ≤ β n) ∧ (∀ n < 7, β n = 0) ∧
      Summable (fun n : ℕ => β n * (2*log n/((n:ℝ)+1))) ∧
      (∑' n : ℕ, β n * (2*log n/((n:ℝ)+1))) ≤
        ((9/4:ℝ)*log 2 + (1/2:ℝ)*log 3615 - eulerMascheroniConstant - log (4*π))/2 ∧
      U ≤ (∑' n : ℕ, β n * (-log (1-1/(n:ℝ)))) + 1/1000

/-- Naslund's geometric transfer for unweighted periods (31,31,15,3,3)
and Gaussian profiles. The margin uses the actual overlap and mass integrals.
The Fourier separation inequality is the one for constants M=2 and rate 1. -/
def H3 : Prop :=
  ∀ N : ℕ, ∃ D : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [NumberField F]
      [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
      [Algebra F K] [Algebra.IsQuadraticExtension F K],
    let d := Module.finrank ℚ F
    let θ := (nrComplexPlaces F:ℝ)/d
    let ℓ := log |(NumberField.discr F:ℝ)| / d
    let U := log (dedekindZeta_residue K / dedekindZeta_residue F) / d
    let localData := ∃ S : Fin 5 → Finset (Ideal (𝓞 F)),
      (∀ i, (S i).card * (![32,4,4,4,8] : Fin 5 → ℕ) i = d) ∧
      ∀ i, ∀ P ∈ S i, P.IsPrime ∧ P ≠ ⊥ ∧
        Ideal.absNorm P = (![16,9,25,707281,2825761] : Fin 5 → ℕ) i ∧
        Nat.card (P.primesOver (𝓞 K)) = 2
    let δ : ℝ := 0.014114
    let p := 2/(1+δ)
    let b : ℝ := 1/4096
    let H := 31/8*log 2 + 31/2*log 3 + 15/2*log 5 + 3*log 29 + 3/2*log 41
    let J := (5/32+5/4+4/4+2/4+2/8)*log 2
    let g : ℂ → ℝ := fun z => exp (-b*‖z‖^2)
    let aR := ∫ z : ℂ, (g z)^p
    let iR := ∫ z : ℂ, g z * g (z+1)
    let aC := ∫ z : ℂ × ℂ, (g z.1*g z.2)^p
    let iC := ∫ u : ℝ, ∫ z : ℂ × ℂ,
      (g z.1*g z.2)*(g (z.1+(exp u:ℂ))*g (z.2+(exp (-u):ℂ)))
    D ≤ d → 0 < nrRealPlaces F → ℓ ≤ (9/4:ℝ)*log 2 + 1/2*log 3615 → (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 F) = 1) → localData →
    (∀ ξ : ℂ, ‖𝓕 (fun z : ℂ => Complex.exp (-(↑(p*b):ℂ)*‖z‖^2)) ξ‖ ≤
      2*exp (-‖ξ‖)*(π/(p*b))) →
    2*exp (H/2-ℓ) ≥ log 2 + 2*log 5 + 2 →
    0.02 < J-δ*H-(1/2-δ)*ℓ-U+(1-δ)*log 2+(1-θ)*log π+
      (1-2*θ)*(log iR-(1+δ)*log aR)+θ*(log iC-(1+δ)*log aC) →
    ∃ V : Finset ℝ², N < V.card ∧ (V.card:ℝ)^(1.014114:ℝ) ≤ (unitDistNum V:ℝ)

section Certificate

/-- The first Tsfasman–Vlăduț prime weight already suffices if all residue norms are at least 7. -/
theorem prime_weight {q : ℝ} (hq : 7 ≤ q) :
    -log (1 - 1/q) ≤ (3/8:ℝ) * (2 * log q / (q+1)) := by
  have hq1 : 1 < q := by linarith
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8 / 7)
  rw [Real.log_div (by norm_num) (by norm_num),
    show (8:ℝ)=(2:ℝ)^3 by norm_num, Real.log_pow] at a
  have hlog : (19/10:ℝ) ≤ log q := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<7) hq]
  have hb : 1 - 1/q = (q/(q-1))⁻¹ := by
    field_simp
  rw [hb, Real.log_inv, neg_neg]
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0<q) (by linarith : 0<q-1))
  refine h.trans ?_
  rw [show q/(q-1)-1=1/(q-1) by field_simp [show q-1≠0 by linarith] <;> ring, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by linarith : 0<q-1) (by linarith : 0<q+1)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ q-1 by linarith)]

theorem coarse_ceiling :
    (3/8:ℝ) * (((9/4:ℝ)*log 2 + (1/2:ℝ)*log 3615 - eulerMascheroniConstant -
      log (4*π))/2) < 21/40 := by
  have a := Real.log_le_log (by norm_num : (0:ℝ)<3615)
    (show (3615:ℝ) ≤ 2^12 by norm_num)
  rw [Real.log_pow] at a
  have b := Real.log_le_log (by norm_num : (0:ℝ)<2^7)
    (show (2:ℝ)^7 ≤ (4*π)^2 by nlinarith [Real.pi_gt_three, sq_nonneg (π-3)])
  rw [Real.log_pow,Real.log_pow] at b
  norm_num1 at a b
  linarith [Real.log_two_lt_d9, Real.log_two_gt_d9, Real.one_half_lt_eulerMascheroniConstant]

/-- Applying the full unconditional prime budget requires no special values at finite abscissae. -/
theorem bounded_residue_profit (β : ℕ → ℝ) (w : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ β n) (small : ∀ n < 7, β n = 0)
    (first : ∀ n : ℕ, 7 ≤ n → 2*log n/((n:ℝ)+1) ≤ w n)
    (summ : Summable (fun n => β n * w n))
    (budget : ∑' n, β n * w n ≤
      ((9/4:ℝ)*log 2 + (1/2:ℝ)*log 3615 - eulerMascheroniConstant - log (4*π))/2) :
    ∑' n : ℕ, β n * (-log (1-1/(n:ℝ))) < 21/40 := by
  have nn (n : ℕ) : 0 ≤ β n * (-log (1-1/(n:ℝ))) := by
    by_cases h : n < 7
    · simp [small n h]
    have hn : (7:ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_gt h
    apply mul_nonneg (hb n)
    apply neg_nonneg.mpr
    apply Real.log_nonpos
    · have : 1 / (n:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have : 0 ≤ 1/(n:ℝ) := by positivity
      linarith
  have bd (n : ℕ) : β n * (-log (1-1/(n:ℝ))) ≤ (3/8:ℝ) * (β n * w n) := by
    by_cases h : n < 7
    · simp [small n h]
    have hn := Nat.le_of_not_gt h
    have := (prime_weight (q:=n) (by exact_mod_cast hn)).trans
      (mul_le_mul_of_nonneg_left (first n hn) (by norm_num : 0 ≤ (3/8:ℝ)))
    calc _ ≤ β n * ((3/8:ℝ)*w n) := mul_le_mul_of_nonneg_left this (hb n)
         _ = _ := by ring
  have hsum := summ.mul_left (3/8:ℝ)
  have h1 := Summable.of_nonneg_of_le nn bd hsum
  calc _ ≤ ∑' n, (3/8:ℝ)*(β n*w n) := h1.tsum_le_tsum bd hsum
       _ = _ := tsum_mul_left
       _ ≤ _ := mul_le_mul_of_nonneg_left budget (by norm_num : 0≤(3/8:ℝ))
       _ < _ := coarse_ceiling

theorem complex_gaussian {b : ℝ} (hb : 0<b) :
    (∫ z : ℂ, exp (-b*‖z‖^2)) = π/b := by
  simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=ℂ) hb

theorem shifted_overlap {b : ℝ} (hb : 0<b) (r : ℝ) :
    (∫ z : ℂ, exp (-b*‖z‖^2) * exp (-b*‖z+(r:ℂ)‖^2)) =
        exp (-b*r^2/2)*(π/(2*b)) := by
  have hh (z : ℂ) : exp (-b*‖z‖^2) * exp (-b*‖z+(r:ℂ)‖^2) =
      exp (-b*r^2/2) * exp (-(2*b)*‖z+((r/2:ℝ):ℂ)‖^2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp_rw [hh]
  rw [integral_const_mul]
  congr 1
  calc _ = ∫ z : ℂ, exp (-(2*b)*‖z‖^2) := integral_add_right_eq_self _ _
       _ = _ := complex_gaussian (by positivity)

theorem two_place_mass {b p : ℝ} (hb : 0<b) (hp : 0<p) :
    (∫ z : ℂ × ℂ, (exp (-b*‖z.1‖^2) * exp (-b*‖z.2‖^2))^p) = (π/(p*b))^2 := by
  have h (z : ℂ × ℂ) : (exp (-b*‖z.1‖^2)*exp (-b*‖z.2‖^2))^p =
      exp (-(p*b)*‖z.1‖^2)*exp (-(p*b)*‖z.2‖^2) := by
    rw [Real.mul_rpow (exp_pos _).le (exp_pos _).le,← Real.exp_mul,← Real.exp_mul]
    congr 2 <;> ring
  simp_rw [h]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun z : ℂ => exp (-(p*b)*‖z‖^2)) (fun z : ℂ => exp (-(p*b)*‖z‖^2)),
    complex_gaussian (mul_pos hp hb)]
  ring

theorem two_place_overlap {b : ℝ} (hb : 0<b) :
    (∫ u : ℝ, ∫ z : ℂ × ℂ, (exp (-b*‖z.1‖^2)*exp (-b*‖z.2‖^2)) *
        (exp (-b*‖z.1+(exp u:ℂ)‖^2)*exp (-b*‖z.2+(exp (-u):ℂ)‖^2))) =
      (π/(2*b))^2 * ∫ u : ℝ, exp (-b*(exp (2*u)+exp (-2*u))/2) := by
  have inner (u : ℝ) :
      (∫ z : ℂ × ℂ, (exp (-b*‖z.1‖^2)*exp (-b*‖z.2‖^2)) *
        (exp (-b*‖z.1+(exp u:ℂ)‖^2)*exp (-b*‖z.2+(exp (-u):ℂ)‖^2))) =
      (π/(2*b))^2 * exp (-b*(exp (2*u)+exp (-2*u))/2) := by
    conv_lhs => enter [2,z]; rw [mul_mul_mul_comm]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun z : ℂ => exp (-b*‖z‖^2) * exp (-b*‖z+(exp u : ℂ)‖^2))
        (fun z : ℂ => exp (-b*‖z‖^2) * exp (-b*‖z+(exp (-u) : ℂ)‖^2)),
      shifted_overlap hb, shifted_overlap hb]
    rw [show exp (2*u) = (exp u)^2 by rw [two_mul, Real.exp_add]; ring,
      show exp (-2*u) = (exp (-u))^2 by rw [show -2*u= -u+-u by ring, Real.exp_add]; ring]
    rw [show -b*(exp u^2+exp (-u)^2)/2=(-b*(exp u)^2/2)+(-b*(exp (-u))^2/2) by ring,
      Real.exp_add]
    ring
  simp_rw [inner]
  exact integral_const_mul _ _

theorem gauss_kernel_lower :
    5 ≤ ∫ u : ℝ, exp (-(1/4096:ℝ)*(exp (2*u)+exp (-2*u))/2) := by
  let f : ℝ → ℝ := fun u => exp (-(1/4096:ℝ)*(exp (2*u)+exp (-2*u))/2)
  have cont : Continuous f := by dsimp [f]; fun_prop
  have hi : Integrable f := by
    apply (integrable_exp_neg_mul_sq (show 0<(1/4096:ℝ) by norm_num)).mono' cont.aestronglyMeasurable
    filter_upwards with u
    have ee : 2*u^2 ≤ exp (2*u) + exp (-2*u) := by
      by_cases h : 0≤u
      · have := Real.pow_div_factorial_le_exp (2*u) (show 0≤2*u by positivity) 2
        norm_num at this
        nlinarith [exp_pos (-2*u)]
      · have := Real.pow_div_factorial_le_exp (-2*u) (show 0≤-2*u by linarith) 2
        norm_num at this
        rw [neg_mul] at ⊢
        nlinarith [exp_pos (2*u)]
    change |exp _| ≤ _
    rw [abs_of_pos (exp_pos _)]
    apply Real.exp_le_exp.mpr
    linarith
  have he6 : exp 6 ≤ 500 := by
    have ht : exp 1 ≤ 11/4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have := pow_le_pow_left₀ (exp_pos 1).le ht 6
    have e : exp 6 = exp 1 ^ 6 := by simpa using Real.exp_nat_mul 1 6
    rw [e]
    exact this.trans (by norm_num)
  have low (u : ℝ) (hu : u ∈ Icc (-3:ℝ) 3) : 5/6 ≤ f u := by
    rcases hu with ⟨h₁,h₂⟩
    have a := (Real.exp_le_exp.mpr (show 2*u ≤ 6 by linarith)).trans he6
    have b := (Real.exp_le_exp.mpr (show -2*u ≤ 6 by linarith)).trans he6
    dsimp [f]
    linarith [Real.add_one_le_exp (-(1/4096:ℝ)*(exp (2*u)+exp (-2*u))/2)]
  change 5 ≤ ∫ u, f u
  calc 5 = ∫ u in Icc (-3:ℝ) 3, (5/6:ℝ) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
          norm_num
       _ ≤ ∫ u in Icc (-3:ℝ) 3, f u := setIntegral_mono_on (by simp) hi.integrableOn
          measurableSet_Icc low
       _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun x => (exp_pos _).le)

theorem gaussian_fourier_decay {a : ℝ} (ha : 0<a) (ha' : a≤1) (w : ℂ) :
    ‖𝓕 (fun z : ℂ => Complex.exp (-(a:ℂ)*‖z‖^2)) w‖
      ≤ 2*exp (-‖w‖)*(π/a) := by
  rw [fourier_gaussian_innerProductSpace (by simpa : 0<(a:ℂ).re)]
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat]
  have id : ((2:ℂ)/2)=1 := by norm_num
  rw [id,Complex.cpow_one,norm_mul,Complex.norm_exp]
  have hreal : (-((π:ℝ):ℂ)^2*((‖w‖:ℝ):ℂ)^2/(a:ℂ)).re = -π^2*‖w‖^2/a := by
    norm_cast
  rw [hreal,norm_div,Complex.norm_real,Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hb : 1≤π^2/a := (le_div_iff₀ ha).mpr (by nlinarith [Real.pi_gt_three])
  have hc : -π^2*‖w‖^2/a ≤ log 2 - ‖w‖ := by
    have := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖w‖)
    rw [show -π^2*‖w‖^2/a=-(π^2/a*‖w‖^2) by ring]
    nlinarith [sq_nonneg (‖w‖-1/2),Real.log_two_gt_d9]
  have h := Real.exp_le_exp.mpr hc
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num)] at h
  calc _ ≤ (π/a)*(2*exp (-‖w‖)) := mul_le_mul_of_nonneg_left h (by positivity)
       _ = _ := mul_comm _ _

theorem periods :
    let H := 31/8*log 2 + 31/2*log 3 + 15/2*log 5 + 3*log 29 + 3/2*log 41
    30 < H ∧ H < 49 ∧
      1.49 < (5/32+5/4+4/4+2/4+2/8)*log 2 - 0.014114*H := by
  dsimp
  have a := Real.log_le_log (by norm_num : (0:ℝ)<5^2) (show (5:ℝ)^2 ≤ 2^5 by norm_num)
  rw [Real.log_pow,Real.log_pow] at a
  have b := Real.log_le_log (by norm_num : (0:ℝ)<29) (show (29:ℝ) ≤ 2^5 by norm_num)
  rw [Real.log_pow] at b
  have c := Real.log_le_log (by norm_num : (0:ℝ)<41^2) (show (41:ℝ)^2 ≤ 2^11 by norm_num)
  rw [Real.log_pow,Real.log_pow] at c
  have d := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ 5 by norm_num)
  rw [Real.log_pow] at d
  have e := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4 ≤ 29 by norm_num)
  rw [Real.log_pow] at e
  have f := Real.log_le_log (by norm_num : (0:ℝ)<2^5) (show (2:ℝ)^5 ≤ 41 by norm_num)
  rw [Real.log_pow] at f
  norm_num1 at a b c d e f
  constructor
  · linarith [Real.log_two_gt_d9,Real.log_three_gt_d9]
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_lt_d9]

theorem pair_and_compact_bounds {k : ℝ} (hk : 5≤k) :
    let δ : ℝ := 0.014114
    let p := 2/(1+δ)
    let b : ℝ := 1/4096
    1.24 ≤ log k + 2*log (p/2) - 2*δ*log (π/(p*b)) ∧
      -0.16 ≤ log (p/2) - δ*log (π/(p*b)) - b/2 := by
  let δ : ℝ := 0.014114
  let p : ℝ := 2/(1+δ)
  let b : ℝ := 1/4096
  change 1.24 ≤ log k + 2*log (p/2) - 2*δ*log (π/(p*b)) ∧
      -0.16 ≤ log (p/2) - δ*log (π/(p*b)) - b/2
  have hlogp : -δ ≤ log (p/2) := by
    rw [show p/2=(1+δ)⁻¹ by dsimp [p,δ]; norm_num, Real.log_inv]
    have := Real.log_le_sub_one_of_pos (show 0<1+δ by dsimp [δ]; norm_num)
    linarith
  have pos : 0 < p*b := by dsimp [p,b,δ]; norm_num
  have upper := Real.log_le_log (show 0<π/(p*b) by positivity)
    (show π/(p*b) ≤ (2:ℝ)^14 by
      apply (div_le_iff₀ pos).mpr
      dsimp [p,b,δ]
      linarith [Real.pi_lt_four])
  rw [Real.log_pow] at upper
  have lower := Real.log_le_log (by norm_num : (0:ℝ)<2^9)
    (show (2:ℝ)^9 ≤ 5^4 by norm_num)
  rw [Real.log_pow, Real.log_pow] at lower
  have hkl := Real.log_le_log (by norm_num : (0:ℝ)<5) hk
  norm_num1 at lower
  have hupper : log (π/(p*b)) ≤ 14*log 2 := upper
  unfold δ at hlogp ⊢
  change 1.24 ≤ log k + 2*log (p/2) - 2*0.014114*log (π/(p*b)) ∧
      -0.16 ≤ log (p/2) - 0.014114*log (π/(p*b)) - (1/4096:ℝ)/2
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

theorem positive_margin (θ U ℓ F Jc Jr : ℝ)
    (hθ : (49/100:ℝ)≤θ) (hθ' : θ≤1/2)
    (hU : U≤0.53) (hℓ : ℓ≤5.72) (hF : 1.49≤F)
    (hc : 1.24≤Jc) (hr : -0.16≤Jr) :
    0.02 < F - (1/2-0.014114)*ℓ - U + (1-0.014114)*log 2 +
      (1-θ)*log π + (1-2*θ)*Jr + θ*Jc := by
  have hp := Real.log_le_log (show (0:ℝ)<3 by norm_num) Real.pi_gt_three.le
  have hπ : (1.098:ℝ) ≤ log π := by linarith [Real.log_three_gt_d9]
  have a := mul_le_mul_of_nonneg_left hπ (show 0≤1-θ by linarith)
  have b := mul_le_mul_of_nonneg_left hr (show 0≤1-2*θ by linarith)
  have c := mul_le_mul_of_nonneg_left hc (show 0≤θ by linarith)
  linarith [Real.log_two_gt_d9]

theorem log_root_discriminant :
    (9/4:ℝ)*log 2 + 1/2*log 3615 ≤ 5.72 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<3615)
    (show (3615:ℝ)≤2^12 by norm_num)
  rw [Real.log_pow] at h
  norm_num1 at h
  linarith [Real.log_two_lt_d9]

theorem gaussian_functionals :
    let δ : ℝ := 0.014114
    let p := 2/(1+δ)
    let b : ℝ := 1/4096
    let g : ℂ → ℝ := fun z => exp (-b*‖z‖^2)
    let aR := ∫ z : ℂ, (g z)^p
    let iR := ∫ z : ℂ, g z * g (z+1)
    let aC := ∫ z : ℂ × ℂ, (g z.1*g z.2)^p
    let iC := ∫ u : ℝ, ∫ z : ℂ × ℂ,
      (g z.1*g z.2)*(g (z.1+(exp u:ℂ))*g (z.2+(exp (-u):ℂ)))
    1.24 ≤ log iC-(1+δ)*log aC ∧ -0.16 ≤ log iR-(1+δ)*log aR := by
  let δ : ℝ := 0.014114
  let p : ℝ := 2/(1+δ)
  let b : ℝ := 1/4096
  let g : ℂ → ℝ := fun z => exp (-b*‖z‖^2)
  let k := ∫ u : ℝ, exp (-b*(exp (2*u)+exp (-2*u))/2)
  have hb : 0<b := by norm_num [b]
  have hp : 0<p := by norm_num [p,δ]
  have hk : 5≤k := gauss_kernel_lower
  have hr : (∫ z : ℂ, (g z)^p) = π/(p*b) := by
    have hh (z : ℂ) : (g z)^p=exp (-(p*b)*‖z‖^2) := by
      dsimp [g]
      rw [← Real.exp_mul]
      congr 1
      ring
    simp_rw [hh]
    exact complex_gaussian (mul_pos hp hb)
  have hr' : (∫ z : ℂ, g z*g (z+1)) = exp (-b/2)*(π/(2*b)) := by
    simpa [g] using shifted_overlap hb 1
  have hc := two_place_mass hb hp
  have hc' := two_place_overlap hb
  change (1.24 ≤ log (∫ u : ℝ, ∫ z : ℂ × ℂ, (g z.1*g z.2)*
    (g (z.1+(exp u:ℂ))*g (z.2+(exp (-u):ℂ)) )) -
    (1+δ)*log (∫ z : ℂ × ℂ, (g z.1*g z.2)^p)) ∧
    -0.16 ≤ log (∫ z : ℂ, g z*g (z+1)) - (1+δ)*log (∫ z : ℂ, (g z)^p)
  change (∫ u : ℝ, ∫ z : ℂ × ℂ, (g z.1*g z.2)*
    (g (z.1+(exp u:ℂ))*g (z.2+(exp (-u):ℂ)) )) = (π/(2*b))^2*k at hc'
  change (∫ z : ℂ × ℂ, (g z.1*g z.2)^p) = (π/(p*b))^2 at hc
  rw [hr,hr',hc,hc',log_mul (by positivity) (by linarith : k≠0),log_pow,log_pow,
    log_mul (exp_pos _).ne' (by positivity),log_exp]
  have hratio : log (π/(2*b)) = log (p/2) + log (π/(p*b)) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hratio]
  have hh := pair_and_compact_bounds hk
  change 1.24 ≤ log k + 2*log (p/2) - 2*δ*log (π/(p*b)) ∧
    -0.16 ≤ log (p/2) - δ*log (π/(p*b)) - b/2 at hh
  constructor <;> linarith [hh.1,hh.2]

theorem main : H1 → H2 → H3 → type_of% @Erdos90.erdos_90.variants.sawin_explicit := by
  intro tower analysis geometry
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨Dg, cg⟩ := geometry N
  obtain ⟨Da, ca⟩ := analysis
  obtain ⟨F,K,iF,icF,inF,iK,icK,inK,itK,ia,iq,hd,real,th,th',rd,unr,small,localData⟩ :=
    tower (max Dg Da)
  let d := Module.finrank ℚ F
  let θ := (nrComplexPlaces F:ℝ)/d
  let ℓ := log |(NumberField.discr F:ℝ)| / d
  let U := log (dedekindZeta_residue K / dedekindZeta_residue F) / d
  have dr : ℓ≤5.72 := rd.trans log_root_discriminant
  obtain ⟨β,hβ,hsmall,summ,budget,hu⟩ :=
    ca F K ((le_max_right _ _).trans hd) real rd unr small
  have cap := bounded_residue_profit β (fun n : ℕ => 2*log n/((n:ℝ)+1))
    hβ hsmall (fun _ _ => le_rfl) summ budget
  have uc : U≤0.53 := by
    change U ≤ _ + 1/1000 at hu
    linarith
  have hh := periods
  have sep : log 2+2*log 5+2 ≤
      2*exp ((31/8*log 2+31/2*log 3+15/2*log 5+ 3*log 29+3/2*log 41)/2-ℓ) := by
    have h5 := Real.log_le_sub_one_of_pos (by norm_num : 0<(5:ℝ))
    have he := Real.add_one_le_exp ((31/8*log 2+31/2*log 3+15/2*log 5+
      3*log 29+3/2*log 41)/2-ℓ)
    linarith [hh.1,Real.log_two_lt_d9]
  have pc := gaussian_functionals
  have margin := positive_margin θ U ℓ _ _ _ th th' uc dr hh.2.2.le pc.1 pc.2
  obtain ⟨V,hv,hcount⟩ := cg F K ((le_max_left _ _).trans hd) real rd unr localData
    (gaussian_fourier_decay (by norm_num) (by norm_num)) sep margin
  have hmax : (unitDistNum V : ℝ) ≤ (Erdos90.maxUnitDistances V.card : ℝ) :=
    Nat.cast_le.mpr (le_csSup (Erdos90.unitDistanceCounts_BddAbove V.card) ⟨V,rfl,rfl⟩)
  exact ⟨V.card,hcount.trans hmax,hv⟩

end Certificate
end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3
