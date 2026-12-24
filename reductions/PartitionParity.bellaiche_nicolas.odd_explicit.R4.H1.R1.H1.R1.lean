import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1
import Mathlib

-- Reduction PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1.R1 of step PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1
-- Credit: @ordinarybob, building on @justusklocke-cloud's contour-shift architecture for R4.H1.R1.H2.R1.

/-!
# Reduction of the large-range support bound `PartitionParity.bellaiche_nicolas.odd_explicit.R4.H1.R1.H1`

Splits the proof of `y / (5 log y) ≤ B_5(y)` for every real `y ≥ 10^10` into four independent components:

* `H1`: explicit Prime Number Theorem lower bound `π(X; 8, 5) ≥ 0.85 X / (4 log X)` for `X ≥ exp(10^9)`.
* `H2`: Euler-Maclaurin-4 analytic continuation and remainder/derivative bounds on `[13/20, 2] × [-60, 60]`
  for the four mod-8 Dirichlet `L`-functions and regularised `g_0(s) = ((s - 1)/(s + 1)) L_0(s)`,
  together with their orthogonality log-derivative Dirichlet series for `n ≡ 5 (mod 8)`.
* `H3`: certified 5-zone fixed-point zero-freeness on `[13/20, 2] × [-60, 60]`, left-edge vertical
  integral bound `≤ 1.20 * 4π` (for `α = 18/25`, `λ = 1/130`), and top-edge bound `‖L'_k / L_k‖ ≤ 10`
  on `Im(s) = 60` for any `(L, g)` satisfying the EM4 properties.
* `H4`: mod-2 support criterion (`p * m ^ 2 ∈ supp(Δ^5)` for prime `p ≡ 5 (mod 8)`, odd `m`, `¬ p ∣ m`),
  elementary Chebyshev bound, prime-power difference bound for `n ≡ 5 (mod 8)`, Gaussian-Mellin inverse
  transform and tail estimate, and the Cauchy pole integral formula.

`main` closes `y ≥ exp(10^9)` directly from `H1` and the `m = 1` support witness, and closes
`10^10 ≤ y < exp(10^9)` by running the Gaussian-smoothed Mellin-Perron contour shift (`α = 18/25`,
`λ = 1/130`, `T = 60`) on `[3840000, exp(10^9)]` to obtain `pi5(x) ≥ 0.164 x / log x`, then summing
the disjoint families `p * (2 * j + 1) ^ 2` over `j < 26`.
-/

open PowerSeries Finset Complex MeasureTheory
open scoped Real ComplexConjugate

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1

def H1 : Prop :=
  ∀ X : ℝ, Real.exp (10 ^ 9 : ℝ) ≤ X →
    0.85 * X / (4 * Real.log X) ≤
      (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ)

def H2 : Prop :=
  let q : ℝ := 13/20
  let h (r M : ℕ) (s : ℂ) : ℂ := (∑ j ∈ range M, ((8*j+r : ℕ) : ℂ)^(-s)) +
    let B : ℂ := ((8*M+r : ℕ) : ℂ)
    B^(1-s)/(8*(s-1)) + B^(-s)/2 + (8*s/12)*B^(-s-1) - (512*s*(s+1)*(s+2)/720)*B^(-s-3)
  let m (k : Fin 4) (M : ℕ) (s : ℂ) : ℂ := match k with
    | 0 => h 1 M s + h 3 M s + h 5 M s + h 7 M s
    | 1 => h 1 M s - h 3 M s + h 5 M s - h 7 M s
    | 2 => h 1 M s - h 3 M s - h 5 M s + h 7 M s
    | 3 => h 1 M s + h 3 M s - h 5 M s - h 7 M s
  let f (L : Fin 4 → ℂ → ℂ) (g : ℂ → ℂ) (k : Fin 4) := if k = 0 then g else L k
  let P (L : Fin 4 → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
    (∀ k z, 0 < z.re → DifferentiableAt ℂ (f L g k) z ∧ f L g k (conj z) = conj (f L g k z)) ∧
    (∀ z, 0 < z.re → z ≠ 1 → g z = (z-1)/(z+1) * L 0 z) ∧
    (∀ k (y : ℝ), 0 < (f L g k (2 + y*I)).re) ∧
    (∀ k z, q ≤ z.re → z.re ≤ 2 → z ≠ 1 →
      (|z.im| ≤ 12 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 65 else 26) ∧
      (|z.im| ≤ 40 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 66 else 60) ∧
      (|z.im| ≤ 60 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 112 else 106)) ∧
    (∀ z, q ≤ z.re → z.re ≤ 2 → |z.im| ≤ 60 → z ≠ 1 → ‖(z-1)⁻¹‖ ≤ 3 →
      ‖L 0 z‖ ≤ 200 ∧ ‖deriv (L 0) z‖ ≤ 2000) ∧
    (∀ x ∈ ([(4,4,19/10000,90/10000),(8,12,48/10000,231/10000),(12,20,76/10000,390/10000),
      (16,40,405/10000,2155/10000),(24,60,470/10000,2665/10000)] : List (ℕ×ℝ×ℝ×ℝ)),
      ∀ k z, q ≤ z.re → z.re ≤ 2 → |z.im| ≤ x.2.1 → z ≠ 1 →
        ‖L k z - m k x.1 z‖ ≤ x.2.2.1 ∧ ‖deriv (L k) z - deriv (m k x.1) z‖ ≤ x.2.2.2)
  ∃ L g, P L g ∧ ∀ s : ℂ, 1 < s.re →
    -(deriv (L 0) s / L 0 s) - deriv (L 1) s / L 1 s + deriv (L 2) s / L 2 s + deriv (L 3) s / L 3 s =
    ∑' n : ℕ, if n % 8 = 5 then 4 * LSeries.term (fun j => (ArithmeticFunction.vonMangoldt j : ℂ)) s n else 0

def H3 : Prop :=
  let q : ℝ := 13/20
  let h (r M : ℕ) (s : ℂ) : ℂ := (∑ j ∈ range M, ((8*j+r : ℕ) : ℂ)^(-s)) +
    let B : ℂ := ((8*M+r : ℕ) : ℂ)
    B^(1-s)/(8*(s-1)) + B^(-s)/2 + (8*s/12)*B^(-s-1) - (512*s*(s+1)*(s+2)/720)*B^(-s-3)
  let m (k : Fin 4) (M : ℕ) (s : ℂ) : ℂ := match k with
    | 0 => h 1 M s + h 3 M s + h 5 M s + h 7 M s
    | 1 => h 1 M s - h 3 M s + h 5 M s - h 7 M s
    | 2 => h 1 M s - h 3 M s - h 5 M s + h 7 M s
    | 3 => h 1 M s + h 3 M s - h 5 M s - h 7 M s
  let f (L : Fin 4 → ℂ → ℂ) (g : ℂ → ℂ) (k : Fin 4) := if k = 0 then g else L k
  let P (L : Fin 4 → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
    (∀ k z, 0 < z.re → DifferentiableAt ℂ (f L g k) z ∧ f L g k (conj z) = conj (f L g k z)) ∧
    (∀ z, 0 < z.re → z ≠ 1 → g z = (z-1)/(z+1) * L 0 z) ∧
    (∀ k (y : ℝ), 0 < (f L g k (2 + y*I)).re) ∧
    (∀ k z, q ≤ z.re → z.re ≤ 2 → z ≠ 1 →
      (|z.im| ≤ 12 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 65 else 26) ∧
      (|z.im| ≤ 40 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 66 else 60) ∧
      (|z.im| ≤ 60 → ‖deriv (deriv (f L g k)) z‖ ≤ if k = 0 then 112 else 106)) ∧
    (∀ z, q ≤ z.re → z.re ≤ 2 → |z.im| ≤ 60 → z ≠ 1 → ‖(z-1)⁻¹‖ ≤ 3 →
      ‖L 0 z‖ ≤ 200 ∧ ‖deriv (L 0) z‖ ≤ 2000) ∧
    (∀ x ∈ ([(4,4,19/10000,90/10000),(8,12,48/10000,231/10000),(12,20,76/10000,390/10000),
      (16,40,405/10000,2155/10000),(24,60,470/10000,2665/10000)] : List (ℕ×ℝ×ℝ×ℝ)),
      ∀ k z, q ≤ z.re → z.re ≤ 2 → |z.im| ≤ x.2.1 → z ≠ 1 →
        ‖L k z - m k x.1 z‖ ≤ x.2.2.1 ∧ ‖deriv (L k) z - deriv (m k x.1) z‖ ≤ x.2.2.2)
  ∀ L g, P L g →
    (∀ k z, z ∈ Set.Icc q 2 ×ℂ Set.Icc (-60 : ℝ) 60 → f L g k z ≠ 0) ∧
    (∫ t in (0 : ℝ)..60, ((18/25 : ℝ)^q * Real.exp ((1/130 : ℝ)*(q^2-t^2)) / ‖(q : ℂ)+(t : ℂ)*I‖) *
      ∑ k : Fin 4, ‖deriv (L k) ((q : ℂ)+(t : ℂ)*I) / L k ((q : ℂ)+(t : ℂ)*I)‖) ≤ 120/100*(4*π) ∧
    ∀ k, ∀ σ ∈ Set.Icc q 2, ‖deriv (L k) ((σ : ℂ)+60*I) / L k ((σ : ℂ)+60*I)‖ ≤ 10

def H4 : Prop :=
  let w (l y : ℝ) := (1 / (2 * Real.sqrt (π * l))) * ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * l))
  (∀ p m : ℕ, p.Prime → p % 8 = 5 → Odd m → ¬ p ∣ m →
    PowerSeries.coeff (p * m ^ 2) ((X * pentagonalSeries (ZMod 2) ^ 24) ^ 5) ≠ 0) ∧
  (∀ N : ℕ, ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log 2 * N) ∧
  (∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ (Icc 1 N).filter (· % 8 = 5), ArithmeticFunction.vonMangoldt n) -
    (∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log p) ≤
      (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log N) ∧
  (∀ l c a : ℝ, 0 < l → 0 < c → 0 < a →
    (1 / (2 * (π : ℂ))) * ∫ t : ℝ, ((a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) *
      exp ((l : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2) = w l (Real.log a)) ∧
  (∀ l α x : ℝ, 0 < l → 0 < α → α < 1 → 1 ≤ x →
    let z := (Real.log (1 / α) - 2 * l) / (2 * Real.sqrt l)
    0 < z → ∀ M : ℕ,
      ∑ n ∈ (range M).filter (fun n : ℕ => x < (n : ℝ)),
        ArithmeticFunction.vonMangoldt n * w l (Real.log (α * x / (n : ℝ))) ≤
      Real.log 2 / Real.sqrt π * (α * x) * Real.exp l * Real.exp (-(z ^ 2)) / z) ∧
  (∀ a b c d : ℝ, ∀ z0 : ℂ, a < z0.re → z0.re < b → c < z0.im → z0.im < d →
    ((∫ x in a..b, ((x : ℂ) + (c : ℂ) * I - z0)⁻¹) - (∫ x in a..b, ((x : ℂ) + (d : ℂ) * I - z0)⁻¹)) +
    I * (∫ y in c..d, ((b : ℂ) + (y : ℂ) * I - z0)⁻¹) - I * (∫ y in c..d, ((a : ℂ) + (y : ℂ) * I - z0)⁻¹) = 2 * π * I)

section Helpers

private noncomputable def psi (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

private noncomputable def psi5 (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 8 = 5), ArithmeticFunction.vonMangoldt n

private noncomputable def theta5 (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log (p : ℝ)

private noncomputable def wGauss (lam y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (Real.pi * lam))) *
    ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam))

private lemma wGauss_nonneg {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : 0 ≤ wGauss lam y := by
  unfold wGauss
  have h1 : 0 ≤ 1 / (2 * Real.sqrt (Real.pi * lam)) := by positivity
  have h2 : 0 ≤ ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam)) :=
    setIntegral_nonneg measurableSet_Iic fun v _ => (Real.exp_pos _).le
  exact mul_nonneg h1 h2

private lemma wGauss_le_one {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : wGauss lam y ≤ 1 := by
  unfold wGauss
  have hint : Integrable (fun v : ℝ => Real.exp (-(v ^ 2) / (4 * lam))) volume := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    simpa [div_eq_mul_inv, neg_mul, mul_comm] using integrable_exp_neg_mul_sq hb
  have hle : ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam)) ≤
      ∫ v : ℝ, Real.exp (-(v ^ 2) / (4 * lam)) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun v => (Real.exp_pos _).le)
  have htot : ∫ v : ℝ, Real.exp (-(v ^ 2) / (4 * lam)) = 2 * Real.sqrt (Real.pi * lam) := by
    have hb : (0 : ℝ) < 1 / (4 * lam) := by positivity
    have hg := integral_gaussian (1 / (4 * lam))
    have heq : (fun v : ℝ => Real.exp (-(v ^ 2) / (4 * lam))) =
        (fun v : ℝ => Real.exp (-(1 / (4 * lam)) * v ^ 2)) := by
      ext v; congr 1; ring
    rw [heq, hg]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show Real.pi / (1 / (4 * lam)) = 4 * (Real.pi * lam) by field_simp,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hpos : 0 < 2 * Real.sqrt (Real.pi * lam) := by positivity
  calc (1 / (2 * Real.sqrt (Real.pi * lam))) * ∫ v in Set.Iic y, Real.exp (-(v ^ 2) / (4 * lam))
      ≤ (1 / (2 * Real.sqrt (Real.pi * lam))) * (2 * Real.sqrt (Real.pi * lam)) := by
        rw [← htot]; gcongr
    _ = 1 := by field_simp

private lemma integral_exp_neg_sq_Ici_le {z : ℝ} (hz : 0 < z) :
    ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤ Real.exp (-(z ^ 2)) / (2 * z) := by
  have hint1 : IntegrableOn (fun y : ℝ => Real.exp (-(y ^ 2))) (Set.Ici z) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    simpa using h.integrableOn
  have hderiv : ∀ y : ℝ,
      HasDerivAt (fun u : ℝ => -(Real.exp (-(u ^ 2))) / (2 * z))
        ((y / z) * Real.exp (-(y ^ 2))) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).fun_neg
    have h2 := ((h1.exp).fun_neg).div_const (2 * z)
    have heq : -(Real.exp (-(y ^ 2)) * -(2 * y)) / (2 * z) = (y / z) * Real.exp (-(y ^ 2)) := by
      field_simp [hz.ne']
    rwa [heq] at h2
  have htend : Filter.Tendsto (fun u : ℝ => -(Real.exp (-(u ^ 2))) / (2 * z))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_neg_atBot_iff]
      exact Filter.tendsto_pow_atTop (by norm_num)
    simpa using (h0.neg).div_const (2 * z)
  have hint2_oi : IntegrableOn (fun y : ℝ => (y / z) * Real.exp (-(y ^ 2))) (Set.Ioi z) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv z).continuousAt.continuousWithinAt
      (fun y _ => hderiv y)
      (fun y hy => by
        have hy0 : 0 ≤ y := le_trans hz.le (Set.Ioi_subset_Ici_self hy)
        positivity)
      htend
  have hint2 : IntegrableOn (fun y : ℝ => (y / z) * Real.exp (-(y ^ 2))) (Set.Ici z) volume := by
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hle : ∫ y in Set.Ici z, Real.exp (-(y ^ 2)) ≤
      ∫ y in Set.Ici z, (y / z) * Real.exp (-(y ^ 2)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ici fun y hy => ?_
    have hyz : 1 ≤ y / z := (one_le_div hz).mpr hy
    have he : 0 ≤ Real.exp (-(y ^ 2)) := (Real.exp_pos _).le
    nlinarith
  have heval : ∫ y in Set.Ici z, (y / z) * Real.exp (-(y ^ 2)) = Real.exp (-(z ^ 2)) / (2 * z) := by
    rw [integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hderiv y) hint2_oi htend]
    ring
  linarith

private noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  ((∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I))) +
  I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I))

private lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
    (by simpa [Complex.add_re, Complex.add_im] using hf)
  simpa [rectIntegral, Complex.add_re, Complex.add_im, smul_eq_mul] using h

private lemma ofReal_cpow_eq_cexp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x : ℂ) ^ w) = Complex.exp (w * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, mul_comm]

private lemma norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖((x : ℂ) ^ w)‖ = x ^ w.re := by
  rw [ofReal_cpow_eq_cexp hx, Complex.norm_exp, Real.rpow_def_of_pos hx]
  congr 1; simp [mul_comm]

private lemma ofReal_cpow_conj {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x : ℂ) ^ (starRingEnd ℂ w)) = starRingEnd ℂ (((x : ℂ) ^ w)) := by
  rw [ofReal_cpow_eq_cexp hx, ofReal_cpow_eq_cexp hx, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal]

-- ### 1. Elementary Real Numerical Lemmas for `x ∈ [200000, 10^10]`

private lemma log_ge_12 {x : ℝ} (hx : 200000 ≤ x) : (12 : ℝ) ≤ Real.log x := by
  have h1 : (2 : ℝ) ^ 17 * (3 / 2 : ℝ) ≤ x := by norm_num; linarith
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hlog2 : (693147 / 1000000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at h; linarith
  push_cast at hlog; linarith

private lemma log_le_231_10 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 10000000000) : Real.log x ≤ 231 / 10 := by
  have h1 : x ≤ (2 : ℝ) ^ 33 * (117 / 100 : ℝ) := by norm_num; linarith
  have hlog := Real.log_le_log hx0 h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hlog2 : Real.log 2 < (693148 / 1000000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have hlog117 : Real.log (117 / 100 : ℝ) ≤ 17 / 100 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 117 / 100 by norm_num)
    norm_num at h; linarith
  push_cast at hlog; linarith

private lemma log_200000_le : Real.log (200000 : ℝ) ≤ 1221 / 100 := by
  have h1 : (200000 : ℝ) ≤ (2 : ℝ) ^ 17 * (3 / 2 : ℝ) * (1018 / 1000 : ℝ) := by norm_num
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hlog
  have hlog2 : Real.log 2 < (693148 / 1000000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have hlog32 : Real.log (3 / 2 : ℝ) ≤ 406 / 1000 := by
    have h := Real.exp_bound (x := (203 / 500 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    have hexp : (3 / 2 : ℝ) ≤ Real.exp (203 / 500 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      rw [abs_le] at h; norm_num at h; linarith
    have hl := Real.log_le_log (by positivity) hexp
    rw [Real.log_exp] at hl; linarith
  have hlog1018 : Real.log (1018 / 1000 : ℝ) ≤ 18 / 1000 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1018 / 1000 by norm_num)
    norm_num at h; linarith
  push_cast at hlog; linarith

private lemma log_25_div_18_ge : (3285 / 10000 : ℝ) ≤ Real.log (25 / 18 : ℝ) := by
  have h := Real.exp_bound (x := (3285 / 10000 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  have hexp : Real.exp (3285 / 10000 : ℝ) ≤ 25 / 18 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    rw [abs_le] at h; norm_num at h; linarith
  have hl := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hl

private lemma exp_neg_360_div_13_le : Real.exp (-(360 / 13 : ℝ)) ≤ 1 / 1000000000000 := by
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he8 : (2978 : ℝ) ≤ (Real.exp 1) ^ (8 : ℕ) :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 8)
  have he3 : (20 : ℝ) ≤ (Real.exp 1) ^ (3 : ℕ) :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 3)
  have h83 : (1000000000000 : ℝ) ^ (3 : ℕ) ≤ Real.exp (83 / 3 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.exp_nat_mul, show (3 : ℕ) * (83 / 3 : ℝ) = (83 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    have hsplit : (Real.exp 1) ^ (83 : ℕ) = ((Real.exp 1) ^ (8 : ℕ)) ^ (10 : ℕ) * (Real.exp 1) ^ (3 : ℕ) := by
      rw [← pow_mul, ← pow_add]
    rw [hsplit]
    calc (1000000000000 : ℝ) ^ (3 : ℕ) ≤ (2978 : ℝ) ^ (10 : ℕ) * 20 := by norm_num
      _ ≤ ((Real.exp 1) ^ (8 : ℕ)) ^ (10 : ℕ) * (Real.exp 1) ^ (3 : ℕ) :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) he8 10) he3 (by norm_num) (by positivity)
  have hle : (1000000000000 : ℝ) ≤ Real.exp (83 / 3 : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h83
  exact le_trans hle (Real.exp_le_exp.mpr (by norm_num))

private lemma exp_neg_79_div_25_le : Real.exp (-(79 / 25 : ℝ)) ≤ 100 / 2357 := by
  rw [Real.exp_neg, inv_eq_one_div, show (100 / 2357 : ℝ) = 1 / (2357 / 100 : ℝ) by norm_num]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have he : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hpow : (2357 / 100 : ℝ) ^ (25 : ℕ) ≤ Real.exp (79 / 25 : ℝ) ^ (25 : ℕ) := by
    rw [← Real.exp_nat_mul, show (25 : ℕ) * (79 / 25 : ℝ) = (79 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    calc (2357 / 100 : ℝ) ^ (25 : ℕ) ≤ (271828 / 100000 : ℝ) ^ (79 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (79 : ℕ) := pow_le_pow_left₀ (by norm_num) he 79
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hpow

private lemma exp_le_inv_one_sub {y : ℝ} (hy : y < 1) : Real.exp y ≤ 1 / (1 - y) := by
  have hpos : 0 < 1 - y := by linarith
  have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  rw [Real.exp_neg] at h1
  rw [le_div_iff₀ hpos, mul_comm]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
  rwa [inv_mul_cancel₀ (Real.exp_pos y).ne'] at h2

private lemma rpow_neg_7_20_le {x : ℝ} (hx : 3840000 ≤ x) : x ^ (-(7 / 20 : ℝ)) ≤ 497 / 100000 := by
  have hx0 : 0 < x := by linarith
  have hmono : x ^ (-(7 / 20 : ℝ)) ≤ (3840000 : ℝ) ^ (-(7 / 20 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
  refine le_trans hmono ?_
  have hpow : ((3840000 : ℝ) ^ (-(7 / 20 : ℝ))) ^ (20 : ℕ) ≤ (497 / 100000 : ℝ) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast ((3840000 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      show (-(7 / 20 : ℝ)) * (20 : ℕ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, inv_eq_one_div, div_le_iff₀ (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow

private lemma rpow_1_3_mul_log_le {x : ℝ} (hx : 200000 ≤ x) :
    x ^ ((1 : ℝ) / 3) * Real.log x ≤ (358 / 100000 : ℝ) * x := by
  have hx0 : 0 < x := by linarith
  have hdec : AntitoneOn (fun t : ℝ => Real.log t / t ^ ((2 : ℝ) / 3)) (Set.Ici (200000 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 200000) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
      exact ((Real.continuousAt_log ht0.ne').div
        (Real.continuousAt_rpow_const t (2 / 3) (Or.inl ht0.ne'))
        (Real.rpow_pos_of_pos ht0 _).ne').continuousWithinAt
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (interior_subset ht)
      exact ((Real.differentiableAt_log ht0.ne').div
        (Real.differentiableAt_rpow_const_of_ne (2 / 3) ht0.ne')
        (Real.rpow_pos_of_pos ht0 _).ne').differentiableWithinAt
    · intro t ht
      have ht_ge : (200000 : ℝ) ≤ t := interior_subset ht
      have ht0 : 0 < t := by linarith
      have hd : HasDerivAt (fun u : ℝ => Real.log u / u ^ ((2 : ℝ) / 3))
          ((t⁻¹ * t ^ ((2 : ℝ) / 3) - Real.log t * ((2 / 3 : ℝ) * t ^ ((2 : ℝ) / 3 - 1))) /
            (t ^ ((2 : ℝ) / 3)) ^ 2) t :=
        (Real.hasDerivAt_log ht0.ne').div
          (by simpa using (hasDerivAt_id t).rpow_const (Or.inl ht0.ne') (p := (2 : ℝ) / 3))
          (Real.rpow_pos_of_pos ht0 _).ne'
      rw [hd.deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hpow1 : t⁻¹ * t ^ ((2 : ℝ) / 3) = t ^ (-(1 : ℝ) / 3) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring
      have hpow2 : t ^ ((2 : ℝ) / 3 - 1) = t ^ (-(1 : ℝ) / 3) := by congr 1; ring
      rw [hpow1, hpow2]
      have hlogt : (12 : ℝ) ≤ Real.log t := log_ge_12 ht_ge
      have hp : 0 < t ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos ht0 _
      nlinarith
  have hle : Real.log x / x ^ ((2 : ℝ) / 3) ≤ Real.log 200000 / (200000 : ℝ) ^ ((2 : ℝ) / 3) :=
    hdec (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have h200 : (3419 : ℝ) ≤ (200000 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hpow : (3419 : ℝ) ^ (3 : ℕ) ≤ ((200000 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((200000 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _) hpow
  have hrat : Real.log 200000 / (200000 : ℝ) ^ ((2 : ℝ) / 3) ≤ 358 / 100000 := by
    have h1 := log_200000_le
    have hlog0 : 0 ≤ Real.log 200000 := Real.log_nonneg (by norm_num)
    calc Real.log 200000 / (200000 : ℝ) ^ ((2 : ℝ) / 3)
        ≤ (1221 / 100 : ℝ) / 3419 := div_le_div₀ (by norm_num) h1 (by norm_num) h200
      _ ≤ 358 / 100000 := by norm_num
  have hdiv : Real.log x / x ^ ((2 : ℝ) / 3) ≤ 358 / 100000 := le_trans hle hrat
  have hx23 : 0 < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hmul : Real.log x ≤ (358 / 100000 : ℝ) * x ^ ((2 : ℝ) / 3) := (div_le_iff₀ hx23).mp hdiv
  have hsplit : x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hx13 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx0.le _
  calc x ^ ((1 : ℝ) / 3) * Real.log x
      ≤ x ^ ((1 : ℝ) / 3) * ((358 / 100000 : ℝ) * x ^ ((2 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hmul hx13
    _ = (358 / 100000 : ℝ) * (x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) := by ring
    _ = (358 / 100000 : ℝ) * x := by rw [hsplit]

private class ContourEnv where
  psi_le_cheb : ∀ N : ℕ, psi N ≤ (2 * Real.log 2) * (N : ℝ)
  psi5_sub_theta5_le : ∀ N : ℕ, 1 ≤ N → psi5 N - theta5 N ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ)
  wGauss_mellin_eq : ∀ {lam c a : ℝ}, 0 < lam → 0 < c → 0 < a →
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, ((a : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2) =
      (wGauss lam (Real.log a) : ℂ)
  sum_vonMangoldt_wGauss_tail_le : ∀ {lam α x : ℝ},
    0 < lam → 0 < α → α < 1 → 1 ≤ x →
    0 < (Real.log (1 / α) - 2 * lam) / (2 * Real.sqrt lam) →
    ∀ M : ℕ, ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
      ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (α * x / (n : ℝ))) ≤
      (Real.log 2 / Real.sqrt Real.pi) * (α * x) * Real.exp lam *
        Real.exp (-(((Real.log (1 / α) - 2 * lam) / (2 * Real.sqrt lam)) ^ 2)) /
        ((Real.log (1 / α) - 2 * lam) / (2 * Real.sqrt lam))
  rectIntegral_inv_sub : ∀ {a b c d : ℝ} {z0 : ℂ},
    a < z0.re → z0.re < b → c < z0.im → z0.im < d →
    rectIntegral (fun z : ℂ => (z - z0)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I
  L_func : Fin 4 → ℂ → ℂ
  g0_func : ℂ → ℂ
  g0_func_differentiableAt : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ g0_func s
  L_func_differentiableAt : ∀ {k : Fin 4}, k ≠ 0 → ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ (L_func k) s
  L_func0_differentiableAt : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → DifferentiableAt ℂ (L_func 0) s
  g0_func_eq : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → g0_func s = ((s - 1) / (s + 1)) * L_func 0 s
  L_func_conj : ∀ (k : Fin 4) {s : ℂ}, 0 < s.re → s ≠ 1 → L_func k (starRingEnd ℂ s) = starRingEnd ℂ (L_func k s)
  deriv_L_func_conj : ∀ (k : Fin 4) {s : ℂ}, 0 < s.re → s ≠ 1 → deriv (L_func k) (starRingEnd ℂ s) = starRingEnd ℂ (deriv (L_func k) s)
  deriv_L_func0_div_eq : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → g0_func s ≠ 0 →
    deriv (L_func 0) s / L_func 0 s = deriv g0_func s / g0_func s - 2 / (s ^ 2 - 1)
  F_logderiv_eq_tsum_raw : ∀ {s : ℂ}, 1 < s.re →
    -(deriv (L_func 0) s / L_func 0 s) - (deriv (L_func 1) s / L_func 1 s) +
     (deriv (L_func 2) s / L_func 2 s) + (deriv (L_func 3) s / L_func 3 s) =
    ∑' n : ℕ, if n % 8 = 5 then (4 : ℂ) * LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n else 0

section Contour

variable [hContourEnv : ContourEnv]
include hContourEnv
open ContourEnv

-- ### 2. Abel Summation Bound on `∑' Λ(n) n^{-σ}` for `σ > 1`

private lemma tsum_vonMangoldt_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) ∧
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) ≤
      (2 * Real.log 2) * σ / (σ - 1) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hfin : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) ≤
        (2 * Real.log 2) * σ / (σ - 1) := by
    intro N
    rcases N with _ | M
    · simp only [Finset.range_zero, Finset.sum_empty]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hσ0 : 0 < σ - 1 := by linarith
      positivity
    rcases M with _ | K
    · rw [Finset.range_one, Finset.sum_singleton, ArithmeticFunction.map_zero, zero_mul]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hσ0 : 0 < σ - 1 := by linarith
      positivity
    -- Sum over 1..K+1 using Abel summation against psi
    have hsplit : ∑ n ∈ Finset.range (K + 2), ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) =
        ∑ n ∈ Finset.Icc 1 (K + 1), ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) := by
      have hsub : Finset.range (K + 2) = insert 0 (Finset.Icc 1 (K + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_mul, zero_add]
    rw [hsplit]
    have hpsi_step : ∀ m : ℕ, 1 ≤ m → ArithmeticFunction.vonMangoldt m = psi m - psi (m - 1) := by
      intro m hm
      unfold psi
      have h1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      rw [h1, Finset.sum_insert h2]; ring
    have habel : ∀ R : ℕ, 1 ≤ R →
        ∑ n ∈ Finset.Icc 1 R, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) =
          psi R * (R : ℝ) ^ (-σ) +
          ∑ n ∈ Finset.Icc 1 (R - 1), psi n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
      intro R hR
      induction R with
      | zero => omega
      | succ r ih =>
        by_cases hr : r = 0
        · subst hr; simp [psi]
        · have hr1 : 1 ≤ r := by omega
          have hI1 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hI2 : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI1, Finset.sum_insert (by simp), ih hr1, hpsi_step (r + 1) (by omega),
            show r + 1 - 1 = r by omega]
          conv_rhs => rw [hI2, Finset.sum_insert (by simp; omega)]
          ring
    rw [habel (K + 1) (by omega)]
    have hterm_le : ∀ n ∈ Finset.Icc 1 K,
        psi n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤
          (2 * Real.log 2) * (σ * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-σ)) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hdiff_nn : 0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
        have h := Real.rpow_le_rpow_of_nonpos hn_pos (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
          (by linarith : -σ ≤ 0)
        linarith
      have h1 : psi n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤
          ((2 * Real.log 2) * (n : ℝ)) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
        mul_le_mul_of_nonneg_right (psi_le_cheb n) hdiff_nn
      have hftc : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) =
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), σ * t ^ (-σ - 1) := by
        have hd : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun u : ℝ => -(u ^ (-σ))) (σ * t ^ (-σ - 1)) t := by
          intro t ht
          rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
          have ht0 : 0 < t := lt_of_lt_of_le hn_pos ht.1
          have h := ((hasDerivAt_id t).rpow_const (Or.inl ht0.ne') (p := -σ)).neg
          exact h.congr_deriv (by dsimp; ring)
        have hcont : ContinuousOn (fun t : ℝ => σ * t ^ (-σ - 1)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
          intro t ht
          rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
          have ht0 : 0 < t := lt_of_lt_of_le hn_pos ht.1
          exact (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne'))).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]; ring
      have hmono : (n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤
          σ * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-σ) := by
        rw [hftc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        have hle_end : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hc1 : ContinuousOn (fun t : ℝ => (n : ℝ) * (σ * t ^ (-σ - 1))) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
          intro t ht; rw [Set.uIcc_of_le hle_end] at ht
          have ht0 : 0 < t := lt_of_lt_of_le hn_pos ht.1
          exact (continuousAt_const.mul (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne')))).continuousWithinAt
        have hc2 : ContinuousOn (fun t : ℝ => σ * t ^ (-σ)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
          intro t ht; rw [Set.uIcc_of_le hle_end] at ht
          have ht0 : 0 < t := lt_of_lt_of_le hn_pos ht.1
          exact (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne'))).continuousWithinAt
        refine intervalIntegral.integral_mono_on hle_end hc1.intervalIntegrable hc2.intervalIntegrable fun t ht => ?_
        have ht0 : 0 < t := lt_of_lt_of_le hn_pos ht.1
        have htp : t * t ^ (-σ - 1) = t ^ (-σ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht0]; congr 1; ring
        have hpow_nn : 0 ≤ t ^ (-σ - 1) := Real.rpow_nonneg ht0.le _
        calc (n : ℝ) * (σ * t ^ (-σ - 1)) = σ * ((n : ℝ) * t ^ (-σ - 1)) := by ring
          _ ≤ σ * (t * t ^ (-σ - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.1 hpow_nn) (by linarith)
          _ = σ * t ^ (-σ) := by rw [htp]
      have hlog2_nn : 0 ≤ 2 * Real.log 2 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
      calc psi n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ))
          ≤ (2 * Real.log 2) * ((n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ))) := by linarith
        _ ≤ (2 * Real.log 2) * (σ * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-σ)) :=
            mul_le_mul_of_nonneg_left hmono hlog2_nn
    have hsum_int : ∑ n ∈ Finset.Icc 1 K, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-σ) =
        ∫ t in (1 : ℝ)..((K + 1 : ℕ) : ℝ), t ^ (-σ) := by
      clear hterm_le habel hsplit
      induction K with
      | zero => simp
      | succ k ih =>
        have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih, add_comm]
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · refine ContinuousOn.intervalIntegrable fun t ht => ?_
          rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
          have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
          exact (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne')).continuousWithinAt
        · refine ContinuousOn.intervalIntegrable fun t ht => ?_
          rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
          have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          exact (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne')).continuousWithinAt
    have hint_eval : ∫ t in (1 : ℝ)..((K + 1 : ℕ) : ℝ), t ^ (-σ) =
        (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
      have hne : 1 - σ ≠ 0 := by linarith
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) ((K + 1 : ℕ) : ℝ),
          HasDerivAt (fun u : ℝ => u ^ (1 - σ) / (1 - σ)) (t ^ (-σ)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
        have h := ((hasDerivAt_id t).rpow_const (Or.inl ht0.ne') (p := 1 - σ)).div_const (1 - σ)
        exact h.congr_deriv (by
          dsimp; rw [show (1 - σ - 1 : ℝ) = -σ by ring]; field_simp [hne])
      have hcont : ContinuousOn (fun t : ℝ => t ^ (-σ)) (Set.uIcc (1 : ℝ) ((K + 1 : ℕ) : ℝ)) := by
        intro t ht
        rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
        exact (Real.continuousAt_rpow_const t _ (Or.inl ht0.ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable, Real.one_rpow]
      field_simp [hne, show σ - 1 ≠ 0 by linarith]; ring
    have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hfirst : psi (K + 1) * ((K + 1 : ℕ) : ℝ) ^ (-σ) ≤
        (2 * Real.log 2) * ((K + 1 : ℕ) : ℝ) ^ (1 - σ) := by
      have h1 := mul_le_mul_of_nonneg_right (psi_le_cheb (K + 1)) (Real.rpow_nonneg hKpos.le (-σ))
      have hpow : ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ) = ((K + 1 : ℕ) : ℝ) ^ (1 - σ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ((K + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add hKpos, sub_eq_add_neg]
      rw [mul_assoc, hpow] at h1; exact h1
    have hrest : ∑ n ∈ Finset.Icc 1 (K + 1 - 1), psi n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤
        (2 * Real.log 2) * (σ * ((1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1))) := by
      rw [show K + 1 - 1 = K by omega]
      calc ∑ n ∈ Finset.Icc 1 K, psi n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ))
          ≤ ∑ n ∈ Finset.Icc 1 K, (2 * Real.log 2) * (σ * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-σ)) :=
            Finset.sum_le_sum hterm_le
        _ = (2 * Real.log 2) * (σ * ∑ n ∈ Finset.Icc 1 K, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-σ)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = (2 * Real.log 2) * (σ * ((1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1))) := by
            rw [hsum_int, hint_eval]
    have hlog2_nn : 0 ≤ 2 * Real.log 2 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
    have hpow_nn : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (1 - σ) := Real.rpow_nonneg hKpos.le _
    have hσ1_pos : 0 < σ - 1 := by linarith
    have halg : ((K + 1 : ℕ) : ℝ) ^ (1 - σ) + σ * ((1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) =
        σ / (σ - 1) - ((K + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
      field_simp [hσ1_pos.ne']; ring
    have hsub_le : σ / (σ - 1) - ((K + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) ≤ σ / (σ - 1) := by
      have : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := div_nonneg hpow_nn hσ1_pos.le
      linarith
    have hcomb := add_le_add hfirst hrest
    calc psi (K + 1) * ((K + 1 : ℕ) : ℝ) ^ (-σ) +
          ∑ n ∈ Finset.Icc 1 (K + 1 - 1), psi n * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ))
        ≤ (2 * Real.log 2) * (((K + 1 : ℕ) : ℝ) ^ (1 - σ) +
            σ * ((1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1))) := by linarith
      _ = (2 * Real.log 2) * (σ / (σ - 1) - ((K + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1)) := by rw [halg]
      _ ≤ (2 * Real.log 2) * (σ / (σ - 1)) := mul_le_mul_of_nonneg_left hsub_le hlog2_nn
      _ = (2 * Real.log 2) * σ / (σ - 1) := by ring
  exact ⟨summable_of_sum_range_le hnonneg hfin,
    Real.tsum_le_of_sum_range_le hnonneg hfin⟩

-- ### 3. Mellin-Perron Identity on `Re(s) = c > 1`

private noncomputable def K_mellin (u lam : ℝ) (s : ℂ) : ℂ :=
  ((u : ℂ) ^ s / s) * Complex.exp ((lam : ℂ) * s ^ 2)

private noncomputable def F_logderiv (s : ℂ) : ℂ :=
  -(deriv (L_func 0) s / L_func 0 s) - (deriv (L_func 1) s / L_func 1 s) +
   (deriv (L_func 2) s / L_func 2 s) + (deriv (L_func 3) s / L_func 3 s)

omit hContourEnv in
private lemma norm_K_mellin {u lam : ℝ} (hu : 0 < u) (s : ℂ) :
    ‖K_mellin u lam s‖ = (u ^ s.re / ‖s‖) * Real.exp (lam * (s.re ^ 2 - s.im ^ 2)) := by
  unfold K_mellin
  rw [norm_mul, norm_div, norm_ofReal_cpow hu, Complex.norm_exp]
  congr 2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq, Complex.mul_im]
  ring

omit hContourEnv in
private lemma K_mellin_conj {u lam : ℝ} (hu : 0 < u) (s : ℂ) :
    K_mellin u lam (starRingEnd ℂ s) = starRingEnd ℂ (K_mellin u lam s) := by
  unfold K_mellin
  rw [ofReal_cpow_conj hu, map_mul, map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    map_pow]

private lemma F_logderiv_conj {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    F_logderiv (starRingEnd ℂ s) = starRingEnd ℂ (F_logderiv s) := by
  unfold F_logderiv
  simp only [L_func_conj _ hs hs1, deriv_L_func_conj _ hs hs1, map_add, map_sub, map_neg, map_div₀]

private lemma F_logderiv_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    F_logderiv s =
      ∑' n : ℕ, if n % 8 = 5 then (4 : ℂ) * LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n else 0 :=
  F_logderiv_eq_tsum_raw hs

private lemma norm_F_logderiv_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖F_logderiv s‖ ≤ 4 * ((2 * Real.log 2) * s.re / (s.re - 1)) := by
  rw [F_logderiv_eq_tsum hs]
  have ⟨hsumm, hle⟩ := tsum_vonMangoldt_rpow_le hs
  have hterm : ∀ n : ℕ,
      ‖if n % 8 = 5 then (4 : ℂ) * LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n else 0‖ ≤
        4 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re)) := by
    intro n
    split_ifs
    · by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_div,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hcp : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
          have : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
          rw [this, norm_ofReal_cpow hn_pos]
        rw [hcp, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    · simp only [norm_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have h1 := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsumm.mul_left 4))
  have h2 := Summable.tsum_le_tsum hterm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsumm.mul_left 4))
    (hsumm.mul_left 4)
  rw [tsum_mul_left] at h2
  linarith

private lemma perron_identity_c {u lam c : ℝ} (hu : 0 < u) (hlam : 0 < lam) (hc : 1 < c) :
    Summable (fun n : ℕ => if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0) ∧
    Integrable (fun t : ℝ => K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) volume ∧
    ((∑' n : ℕ, if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0 : ℝ) : ℂ) =
      (1 / (8 * (Real.pi : ℂ))) *
        ∫ t : ℝ, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I) := by
  have hc0 : 0 < c := by linarith
  have ⟨hsumm_vm, _⟩ := tsum_vonMangoldt_rpow_le hc
  -- Define g n t so ∑' n, g n t = (1/4) * K(c+it) * F(c+it) and (1/(2π)) ∫ g n = term n
  let g : ℕ → ℝ → ℂ := fun n t =>
    if hn : n % 8 = 5 then
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((((u / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) *
          Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2))
    else 0
  have hgauss_int : Integrable (fun t : ℝ => Real.exp (-lam * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq hlam
  have hg_norm : ∀ n : ℕ, ∀ t : ℝ,
      ‖g n t‖ ≤ (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
        ((u ^ c / c) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2)) := by
    intro n t
    dsimp [g]
    split_ifs with h5
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hdiv_pos : 0 < u / (n : ℝ) := div_pos hu hn_pos
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        norm_ofReal_cpow hdiv_pos, Complex.norm_exp]
      have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
      have hsq_re : ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * I) ^ 2).re = lam * c ^ 2 + (-lam * t ^ 2) := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq, Complex.add_re,
          Complex.add_im, Complex.I_re, Complex.I_im, Complex.mul_im]; ring
      rw [hre, hsq_re, Real.exp_add, Real.div_rpow hu.le hn_pos.le,
        div_eq_mul_inv (u ^ c), ← Real.rpow_neg hn_pos.le]
      have hnorm_s : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have := Complex.re_le_norm ((c : ℂ) + (t : ℂ) * I)
        simpa using this
      have hinv : (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹ ≤ c⁻¹ := inv_anti₀ hc0 hnorm_s
      have hpos1 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hpos2 : 0 ≤ u ^ c := Real.rpow_nonneg hu.le _
      have hpos3 : 0 ≤ (n : ℝ) ^ (-c) := Real.rpow_nonneg hn_pos.le _
      have hpos4 : 0 ≤ Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2) := by positivity
      calc ArithmeticFunction.vonMangoldt n * (u ^ c * (n : ℝ) ^ (-c) / ‖(c : ℂ) + (t : ℂ) * I‖ *
              (Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2)))
          = (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
              ((u ^ c * (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹) * (Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2))) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
              ((u ^ c * c⁻¹) * (Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2))) := by gcongr
        _ = _ := by rw [div_eq_mul_inv]; ring
    · simp only [norm_zero]
      have h1 : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have h2 : 0 ≤ (u ^ c / c) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2) := by positivity
      exact mul_nonneg h1 h2
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) volume := fun n => by
    dsimp [g]
    split_ifs with h5
    · refine Continuous.aestronglyMeasurable ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hne : ((u / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hu hn_pos).ne'
      have hsne : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      refine continuous_const.mul ((Continuous.div ?_ (by fun_prop) hsne).mul (by fun_prop))
      exact Continuous.const_cpow (by fun_prop) (Or.inl hne)
    · exact aestronglyMeasurable_const
  have hg_int_norm : ∀ n : ℕ,
      ∫ t : ℝ, ‖g n t‖ ≤ (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
        ((u ^ c / c) * Real.exp (lam * c ^ 2) * ∫ t : ℝ, Real.exp (-lam * t ^ 2)) := fun n => by
    have hdom : Integrable (fun t : ℝ => (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
        ((u ^ c / c) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2))) volume := by
      have : (fun t : ℝ => (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
          ((u ^ c / c) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2))) =
          fun t => ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
            ((u ^ c / c) * Real.exp (lam * c ^ 2))) * Real.exp (-lam * t ^ 2) := by ext t; ring
      rw [this]; exact hgauss_int.const_mul _
    have hg_int : Integrable (g n) volume := hdom.mono' (hg_meas n) (Filter.Eventually.of_forall (hg_norm n))
    calc ∫ t : ℝ, ‖g n t‖
        ≤ ∫ t : ℝ, (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
            ((u ^ c / c) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2)) :=
          integral_mono hg_int.norm hdom (hg_norm n)
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  have hsumm_int_norm : Summable (fun n : ℕ => ∫ t : ℝ, ‖g n t‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hg_int_norm
      (hsumm_vm.mul_right _)
  have htsum_eq : ∀ t : ℝ,
      (∑' n : ℕ, g n t) = (1 / 4 : ℂ) * (K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) := by
    intro t
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s, hc]
    rw [F_logderiv_eq_tsum hs_re, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp [g]
    split_ifs with h5
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      rw [LSeries.term_of_ne_zero hn0]
      have hcpow_div : (((u / (n : ℝ) : ℝ) : ℂ) ^ s) = (u : ℂ) ^ s / (n : ℂ) ^ s := by
        rw [ofReal_cpow_eq_cexp (div_pos hu hn_pos), ofReal_cpow_eq_cexp hu,
          show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, ofReal_cpow_eq_cexp hn_pos,
          Real.log_div hu.ne' hn_pos.ne', Complex.ofReal_sub, mul_sub, Complex.exp_sub]
      rw [hcpow_div]; unfold K_mellin; ring
    · ring
  have hswap := MeasureTheory.integral_tsum hg_meas (by
    have hnn : ∀ n : ℕ, ∫⁻ t : ℝ, ‖g n t‖ₑ = ENNReal.ofReal (∫ t : ℝ, ‖g n t‖) := fun n => by
      have hdom : Integrable (fun t : ℝ => (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
          ((u ^ c / c) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2))) volume := by
        have : (fun t : ℝ => (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
            ((u ^ c / c) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2))) =
            fun t => ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-c)) *
              ((u ^ c / c) * Real.exp (lam * c ^ 2))) * Real.exp (-lam * t ^ 2) := by ext t; ring
        rw [this]; exact hgauss_int.const_mul _
      have hg_int : Integrable (g n) volume := hdom.mono' (hg_meas n) (Filter.Eventually.of_forall (hg_norm n))
      rw [← ofReal_integral_norm_eq_lintegral_enorm hg_int]
    simp_rw [hnn]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hsumm_int_norm]
    exact ENNReal.ofReal_ne_top)
  -- Each term integral evaluates via wGauss_mellin_eq
  have hterm_eval : ∀ n : ℕ,
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, g n t =
        ((if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0 : ℝ) : ℂ) := by
    intro n
    dsimp [g]
    split_ifs with h5
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * (Real.pi : ℂ))), mul_assoc,
        wGauss_mellin_eq hlam hc0 (div_pos hu hn_pos), Complex.ofReal_mul]
    · simp
  have hsumm_int_C : Summable (fun n : ℕ => ∫ t : ℝ, g n t) :=
    Summable.of_norm_bounded hsumm_int_norm fun n => norm_integral_le_integral_norm _
  have hsumm_C : Summable (fun n : ℕ =>
      ((if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0 : ℝ) : ℂ)) :=
    (hsumm_int_C.mul_left (1 / (2 * (Real.pi : ℂ)))).congr hterm_eval
  have hsumm_R : Summable (fun n : ℕ =>
      if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0) :=
    Complex.summable_ofReal.mp hsumm_C
  have hKF_int : Integrable (fun t : ℝ => K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) volume := by
    have hKF_meas : AEStronglyMeasurable (fun t : ℝ => K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) volume := by
      have h1 : AEStronglyMeasurable (fun t : ℝ => ∑' n : ℕ, g n t) volume :=
        AEStronglyMeasurable.tsum hg_meas
      have heq : (fun t : ℝ => K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) =
          fun t => (4 : ℂ) * ∑' n : ℕ, g n t := by
        ext t; rw [htsum_eq t]; ring
      rw [heq]; exact h1.const_mul 4
    have hC_dom : Integrable (fun t : ℝ =>
        ((u ^ c / c) * Real.exp (lam * c ^ 2) * (4 * ((2 * Real.log 2) * c / (c - 1)))) *
          Real.exp (-lam * t ^ 2)) volume := hgauss_int.const_mul _
    refine hC_dom.mono' hKF_meas (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_K_mellin hu]
    have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    have him : ((c : ℂ) + (t : ℂ) * I).im = t := by simp
    rw [hre, him]
    have hF := norm_F_logderiv_le_of_one_lt_re (s := (c : ℂ) + (t : ℂ) * I) (by simpa using hc)
    rw [hre] at hF
    have hnorm_s : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      have := Complex.re_le_norm ((c : ℂ) + (t : ℂ) * I); simpa using this
    have hK_le : (u ^ c / ‖(c : ℂ) + (t : ℂ) * I‖) * Real.exp (lam * (c ^ 2 - t ^ 2)) ≤
        (u ^ c / c) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2) := by
      rw [show lam * (c ^ 2 - t ^ 2) = lam * c ^ 2 + (-lam * t ^ 2) by ring, Real.exp_add, ← mul_assoc]
      have h1 : u ^ c / ‖(c : ℂ) + (t : ℂ) * I‖ ≤ u ^ c / c :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _) hc0 hnorm_s
      have h2 : 0 ≤ Real.exp (lam * c ^ 2) := (Real.exp_pos _).le
      have h3 : 0 ≤ Real.exp (-lam * t ^ 2) := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) h3
    have hK_nn : 0 ≤ (u ^ c / ‖(c : ℂ) + (t : ℂ) * I‖) * Real.exp (lam * (c ^ 2 - t ^ 2)) := by positivity
    have hF_nn : 0 ≤ 4 * ((2 * Real.log 2) * c / (c - 1)) := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : 0 < c - 1 := by linarith
      positivity
    calc (u ^ c / ‖(c : ℂ) + (t : ℂ) * I‖) * Real.exp (lam * (c ^ 2 - t ^ 2)) * ‖F_logderiv ((c : ℂ) + (t : ℂ) * I)‖
        ≤ ((u ^ c / c) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2)) *
            (4 * ((2 * Real.log 2) * c / (c - 1))) :=
          mul_le_mul hK_le hF (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨hsumm_R, hKF_int, ?_⟩
  rw [Complex.ofReal_tsum]
  calc ∑' n : ℕ, ((if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0 : ℝ) : ℂ)
      = ∑' n : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, g n t := tsum_congr fun n => (hterm_eval n).symm
    _ = (1 / (2 * (Real.pi : ℂ))) * ∑' n : ℕ, ∫ t : ℝ, g n t := tsum_mul_left
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ∑' n : ℕ, g n t := by rw [← hswap]
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, (1 / 4 : ℂ) * (K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) := by
        simp_rw [htsum_eq]
    _ = (1 / (8 * (Real.pi : ℂ))) * ∫ t : ℝ, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I) := by
        rw [integral_const_mul]; ring

-- ### 4. Contour Shift on `[13/20, c] × [-40, 40]`

private lemma contour_shift_identity
    (h_zero_free :
      (∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60, g0_func z ≠ 0) ∧
      (∀ k : Fin 4, k ≠ 0 →
        ∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60, L_func k z ≠ 0))
    {u lam c : ℝ} (hu : 0 < u) (hc1 : 1 < c) (hc2 : c ≤ 2) :
    (1 / (8 * (Real.pi : ℂ))) *
        ∫ t in (-60 : ℝ)..60, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I) =
      (1 / 4 : ℂ) * (u : ℂ) * Complex.exp (lam : ℂ) +
      (1 / (8 * (Real.pi : ℂ))) *
        (∫ t in (-60 : ℝ)..60, K_mellin u lam (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) * F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) -
      (1 / (8 * (Real.pi : ℂ) * I)) *
        ((∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I)) -
         (∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((60 : ℝ) : ℂ) * I))) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0}
  have hU_open : IsOpen U := by
    have hre : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hg0 : ContinuousOn g0_func {z : ℂ | 0 < z.re} :=
      fun z hz => (g0_func_differentiableAt hz).continuousAt.continuousWithinAt
    have hL1 : ContinuousOn (L_func 1) {z : ℂ | 0 < z.re} :=
      fun z hz => (L_func_differentiableAt (by decide) hz).continuousAt.continuousWithinAt
    have hL2 : ContinuousOn (L_func 2) {z : ℂ | 0 < z.re} :=
      fun z hz => (L_func_differentiableAt (by decide) hz).continuousAt.continuousWithinAt
    have hL3 : ContinuousOn (L_func 3) {z : ℂ | 0 < z.re} :=
      fun z hz => (L_func_differentiableAt (by decide) hz).continuousAt.continuousWithinAt
    have hopen_ne : ∀ {f : ℂ → ℂ}, ContinuousOn f {z : ℂ | 0 < z.re} →
        IsOpen {z : ℂ | 0 < z.re ∧ f z ≠ 0} := fun hf => by
      have hpre := hf.isOpen_inter_preimage hre (isOpen_ne (x := (0 : ℂ)))
      simpa [Set.inter_def, Set.mem_preimage] using hpre
    have h1 := (((hopen_ne hg0).inter (hopen_ne hL1)).inter (hopen_ne hL2)).inter (hopen_ne hL3)
    convert h1 using 1; ext z
    change (0 < z.re ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0) ↔
      (((0 < z.re ∧ g0_func z ≠ 0) ∧ (0 < z.re ∧ L_func 1 z ≠ 0)) ∧
        (0 < z.re ∧ L_func 2 z ≠ 0)) ∧ (0 < z.re ∧ L_func 3 z ≠ 0)
    tauto
  have hsub : Set.Icc (13 / 20 : ℝ) c ×ℂ Set.Icc (-60 : ℝ) 60 ⊆ U := by
    intro z hz
    have hz2 : z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60 := by
      simp only [Complex.mem_reProdIm, Set.mem_Icc] at hz ⊢
      exact ⟨⟨hz.1.1, le_trans hz.1.2 hc2⟩, hz.2⟩
    have hre : 0 < z.re := by simp only [Complex.mem_reProdIm, Set.mem_Icc] at hz; linarith
    exact ⟨hre, h_zero_free.1 z hz2, h_zero_free.2 1 (by decide) z hz2,
      h_zero_free.2 2 (by decide) z hz2, h_zero_free.2 3 (by decide) z hz2⟩
  have hK_diff : DifferentiableOn ℂ (K_mellin u lam) U := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by have hre := hz.1; rw [h] at hre; simp at hre
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (u : ℂ) ^ w) z := by
      have heq : (fun w : ℂ => (u : ℂ) ^ w) = fun w => Complex.exp (w * (Real.log u : ℂ)) := by
        ext w; exact ofReal_cpow_eq_cexp hu w
      rw [heq]; fun_prop
    exact (((hpow.div differentiableAt_id hz0).mul (by fun_prop)) : DifferentiableAt ℂ (K_mellin u lam) z).differentiableWithinAt
  let F_reg : ℂ → ℂ := fun z =>
    -(deriv g0_func z / g0_func z) - (z + 1)⁻¹ -
     (deriv (L_func 1) z / L_func 1 z) +
     (deriv (L_func 2) z / L_func 2 z) +
     (deriv (L_func 3) z / L_func 3 z)
  have hFreg_diff : DifferentiableOn ℂ F_reg U := by
    have hg0_d : DifferentiableOn ℂ g0_func U := fun z hz => (g0_func_differentiableAt hz.1).differentiableWithinAt
    have hL1_d : DifferentiableOn ℂ (L_func 1) U := fun z hz => (L_func_differentiableAt (by decide) hz.1).differentiableWithinAt
    have hL2_d : DifferentiableOn ℂ (L_func 2) U := fun z hz => (L_func_differentiableAt (by decide) hz.1).differentiableWithinAt
    have hL3_d : DifferentiableOn ℂ (L_func 3) U := fun z hz => (L_func_differentiableAt (by decide) hz.1).differentiableWithinAt
    have h1 := ((hg0_d.deriv hU_open).div hg0_d (fun z hz => hz.2.1)).neg
    have h2 : DifferentiableOn ℂ (fun z : ℂ => (z + 1)⁻¹) U :=
      (differentiableOn_id.add (differentiableOn_const 1)).inv fun z hz h => by
        have := congrArg Complex.re h; simp at this; linarith [hz.1]
    have h3 := (hL1_d.deriv hU_open).div hL1_d (fun z hz => hz.2.2.1)
    have h4 := (hL2_d.deriv hU_open).div hL2_d (fun z hz => hz.2.2.2.1)
    have h5 := (hL3_d.deriv hU_open).div hL3_d (fun z hz => hz.2.2.2.2)
    exact (((h1.sub h2).sub h3).add h4).add h5
  let H : ℂ → ℂ := fun z => K_mellin u lam z * F_reg z + dslope (K_mellin u lam) 1 z
  have h1_mem : (1 : ℂ) ∈ U := hsub (by simp [Complex.mem_reProdIm, hc1.le]; norm_num)
  have hH_diff : DifferentiableOn ℂ H U :=
    (hK_diff.mul hFreg_diff).add ((Complex.differentiableOn_dslope (hU_open.mem_nhds h1_mem)).mpr hK_diff)
  have hH_zero : rectIntegral H (13 / 20) c (-60) 60 = 0 :=
    rectIntegral_eq_zero_of_differentiableOn (hH_diff.mono (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]; exact hsub))
  have hinv_val : rectIntegral (fun z : ℂ => (z - 1)⁻¹) (13 / 20) c (-60) 60 = 2 * (Real.pi : ℂ) * I := by
    have h := rectIntegral_inv_sub (a := 13 / 20) (b := c) (c := -60) (d := 60) (z0 := (1 : ℂ))
      (by norm_num) (by simpa using hc1) (by norm_num) (by norm_num)
    simpa using h
  have hsplit_pt : ∀ z ∈ U, z ≠ 1 →
      K_mellin u lam z * F_logderiv z = H z + K_mellin u lam 1 * (z - 1)⁻¹ := by
    intro z hz hz1
    have hd0 := deriv_L_func0_div_eq hz.1 hz1 hz.2.1
    have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzp1 : z + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [hz.1]
    have hF_eq : F_logderiv z = F_reg z + (z - 1)⁻¹ := by
      unfold F_logderiv; dsimp [F_reg]
      rw [hd0]
      have hpf : (2 : ℂ) / (z ^ 2 - 1) = (z - 1)⁻¹ - (z + 1)⁻¹ := by
        have : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
        rw [this]; field_simp [hzm1, hzp1]; ring
      linear_combination hpf
    have hdsl : dslope (K_mellin u lam) 1 z = (K_mellin u lam z - K_mellin u lam 1) * (z - 1)⁻¹ := by
      rw [dslope_of_ne _ hz1, slope_def_field, div_eq_mul_inv]
    dsimp [H]; rw [hF_eq, hdsl]; ring
  have hrect_eq : rectIntegral (fun z => K_mellin u lam z * F_logderiv z) (13 / 20) c (-60) 60 =
      K_mellin u lam 1 * (2 * (Real.pi : ℂ) * I) := by
    -- Each of the 4 boundary segments avoids z = 1, so we can rewrite integrand = H z + K(1)*(z-1)⁻¹
    have hint_H : ∀ (p v : ℂ) (t0 t1 : ℝ),
        (∀ t ∈ Set.uIcc t0 t1, p + (t : ℂ) * v ∈ U) →
        IntervalIntegrable (fun t : ℝ => H (p + (t : ℂ) * v)) volume t0 t1 := fun p v t0 t1 hmem =>
      (hH_diff.continuousOn.comp (by fun_prop) fun t ht => hmem t ht).intervalIntegrable
    have hint_inv : ∀ (p v : ℂ) (t0 t1 : ℝ),
        (∀ t ∈ Set.uIcc t0 t1, p + (t : ℂ) * v ≠ 1) →
        IntervalIntegrable (fun t : ℝ => K_mellin u lam 1 * (p + (t : ℂ) * v - 1)⁻¹) volume t0 t1 := fun p v t0 t1 hne => by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      exact (continuousAt_const.mul ((continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub
        continuousAt_const |>.inv₀ (sub_ne_zero.mpr (hne t ht)))).continuousWithinAt
    have hseg : ∀ (p v : ℂ) (t0 t1 : ℝ),
        (∀ t ∈ Set.uIcc t0 t1, p + (t : ℂ) * v ∈ U) →
        (∀ t ∈ Set.uIcc t0 t1, p + (t : ℂ) * v ≠ 1) →
        ∫ t in t0..t1, K_mellin u lam (p + (t : ℂ) * v) * F_logderiv (p + (t : ℂ) * v) =
          (∫ t in t0..t1, H (p + (t : ℂ) * v)) +
          K_mellin u lam 1 * ∫ t in t0..t1, (p + (t : ℂ) * v - 1)⁻¹ := by
      intro p v t0 t1 hmem hne
      have hc : ∫ t in t0..t1, K_mellin u lam (p + (t : ℂ) * v) * F_logderiv (p + (t : ℂ) * v) =
          ∫ t in t0..t1, (H (p + (t : ℂ) * v) + K_mellin u lam 1 * (p + (t : ℂ) * v - 1)⁻¹) :=
        intervalIntegral.integral_congr fun t ht => hsplit_pt _ (hmem t ht) (hne t ht)
      rw [hc, intervalIntegral.integral_add (hint_H p v t0 t1 hmem) (hint_inv p v t0 t1 hne),
        intervalIntegral.integral_const_mul]
    have hB := hseg (((-60 : ℝ) : ℂ) * I) 1 (13 / 20) c
      (fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact hsub (by simp [Complex.mem_reProdIm, hx.1, hx.2]))
      (fun x _ h => by have := congrArg Complex.im h; simp at this)
    have hT := hseg (((60 : ℝ) : ℂ) * I) 1 (13 / 20) c
      (fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact hsub (by simp [Complex.mem_reProdIm, hx.1, hx.2]))
      (fun x _ h => by have := congrArg Complex.im h; simp at this)
    have hR := hseg (c : ℂ) I (-60) 60
      (fun y hy => by
        rw [Set.uIcc_of_le (by norm_num)] at hy
        exact hsub (by simp [Complex.mem_reProdIm, hy.1, hy.2]; linarith))
      (fun y _ h => by have := congrArg Complex.re h; simp at this; linarith)
    have hL := hseg ((13 / 20 : ℝ) : ℂ) I (-60) 60
      (fun y hy => by
        rw [Set.uIcc_of_le (by norm_num)] at hy
        exact hsub (by simp [Complex.mem_reProdIm, hy.1, hy.2]; linarith))
      (fun y _ h => by have := congrArg Complex.re h; simp at this; norm_num at this)
    have hrewB : ∀ f : ℂ → ℂ, (∫ x in (13 / 20 : ℝ)..c, f ((x : ℂ) + ((-60 : ℝ) : ℂ) * I)) =
        ∫ x in (13 / 20 : ℝ)..c, f (((-60 : ℝ) : ℂ) * I + (x : ℂ) * 1) := fun f =>
      intervalIntegral.integral_congr fun x _ => by congr 1; ring
    have hrewT : ∀ f : ℂ → ℂ, (∫ x in (13 / 20 : ℝ)..c, f ((x : ℂ) + ((60 : ℝ) : ℂ) * I)) =
        ∫ x in (13 / 20 : ℝ)..c, f (((60 : ℝ) : ℂ) * I + (x : ℂ) * 1) := fun f =>
      intervalIntegral.integral_congr fun x _ => by congr 1; ring
    unfold rectIntegral at hH_zero hinv_val ⊢
    have hB_eq : (∫ x in (13 / 20 : ℝ)..c, K_mellin u lam ((x : ℂ) + ((-60 : ℝ) : ℂ) * I) * F_logderiv ((x : ℂ) + ((-60 : ℝ) : ℂ) * I)) =
        (∫ x in (13 / 20 : ℝ)..c, H ((x : ℂ) + ((-60 : ℝ) : ℂ) * I)) +
        K_mellin u lam 1 * ∫ x in (13 / 20 : ℝ)..c, (((x : ℂ) + ((-60 : ℝ) : ℂ) * I) - 1)⁻¹ := by
      rw [hrewB (fun z => K_mellin u lam z * F_logderiv z), hrewB H, hrewB (fun z => (z - 1)⁻¹)]
      exact hB
    have hT_eq : (∫ x in (13 / 20 : ℝ)..c, K_mellin u lam ((x : ℂ) + ((60 : ℝ) : ℂ) * I) * F_logderiv ((x : ℂ) + ((60 : ℝ) : ℂ) * I)) =
        (∫ x in (13 / 20 : ℝ)..c, H ((x : ℂ) + ((60 : ℝ) : ℂ) * I)) +
        K_mellin u lam 1 * ∫ x in (13 / 20 : ℝ)..c, (((x : ℂ) + ((60 : ℝ) : ℂ) * I) - 1)⁻¹ := by
      rw [hrewT (fun z => K_mellin u lam z * F_logderiv z), hrewT H, hrewT (fun z => (z - 1)⁻¹)]
      exact hT
    rw [hB_eq, hT_eq, hR, hL]
    linear_combination hH_zero + K_mellin u lam 1 * hinv_val
  have hK1 : K_mellin u lam 1 = (u : ℂ) * Complex.exp (lam : ℂ) := by
    unfold K_mellin; simp
  unfold rectIntegral at hrect_eq
  rw [hK1] at hrect_eq
  set R := ∫ t in (-60 : ℝ)..60, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)
  set L := ∫ t in (-60 : ℝ)..60, K_mellin u lam (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) * F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  set B := ∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I)
  set T := ∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((60 : ℝ) : ℂ) * I)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hdiv := congrArg (fun z : ℂ => z / (8 * (Real.pi : ℂ) * I)) hrect_eq
  have h1 : (B - T + I * R - I * L) / (8 * (Real.pi : ℂ) * I) =
      (1 / (8 * (Real.pi : ℂ))) * R - (1 / (8 * (Real.pi : ℂ))) * L +
      (1 / (8 * (Real.pi : ℂ) * I)) * (B - T) := by field_simp [hpi, hI]; ring
  have h2 : ((u : ℂ) * Complex.exp (lam : ℂ) * (2 * (Real.pi : ℂ) * I)) / (8 * (Real.pi : ℂ) * I) =
      (1 / 4 : ℂ) * (u : ℂ) * Complex.exp (lam : ℂ) := by field_simp [hpi, hI]; ring
  rw [h1, h2] at hdiv
  linear_combination hdiv

-- ### 5. Bounds on Tail `|t| ≥ 40`, Horizontal Edges `t = ±40`, and Left Edge `Re(s) = 13/20`

private lemma vertical_tail_bound {x : ℝ} (hx1 : 3840000 ≤ x) (hx2 : x ≤ Real.exp (10 ^ 9 : ℝ)) :
    let u := (18 / 25 : ℝ) * x
    let lam := (1 / 130 : ℝ)
    let c := 1 + 1 / Real.log x
    ‖(1 / (8 * (Real.pi : ℂ))) *
      ((∫ t : ℝ, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) -
       (∫ t in (-60 : ℝ)..60, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)))‖ ≤
      (5 / 100000 : ℝ) * x := by
  intro u lam c
  have hx0 : 0 < x := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hlam : 0 < lam := by dsimp [lam]; norm_num
  have hlog_lo : (12 : ℝ) ≤ Real.log x := log_ge_12 (by linarith)
  have hlog_hi : Real.log x ≤ 10 ^ 9 := by have h := Real.log_le_log hx0 hx2; rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log x := by linarith
  have hc1 : 1 < c := by dsimp [c]; linarith [div_pos one_pos hlog_pos]
  have hc_hi : c ≤ 13 / 12 := by
    dsimp [c]
    have : 1 / Real.log x ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hlog_lo
    linarith
  have hc_ratio : c / (c - 1) ≤ 1000000001 := by
    have hcm1 : c - 1 = 1 / Real.log x := by dsimp [c]; ring
    rw [hcm1, one_div, div_inv_eq_mul]
    have : c * Real.log x = Real.log x + 1 := by dsimp [c]; field_simp [hlog_pos.ne']
    linarith
  have ⟨_, hKF_int, _⟩ := perron_identity_c (u := u) (lam := lam) (c := c) hu hlam hc1
  set f : ℝ → ℂ := fun t => K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)
  have hdiff_eq : (∫ t : ℝ, f t) - (∫ t in (-60 : ℝ)..60, f t) =
      (∫ t in Set.Iic (-60 : ℝ), f t) + (∫ t in Set.Ioi (60 : ℝ), f t) := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have h1 := MeasureTheory.integral_add_compl (s := Set.Ioc (-60 : ℝ) 60) measurableSet_Ioc hKF_int
    have hcompl : (Set.Ioc (-60 : ℝ) 60)ᶜ = Set.Iic (-60 : ℝ) ∪ Set.Ioi (60 : ℝ) := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]; push Not
      constructor
      · intro h; by_cases ht : t ≤ -60
        · exact Or.inl ht
        · exact Or.inr (h (by linarith))
      · rintro (h | h) ht
        · linarith
        · exact h
    have hdisj : Disjoint (Set.Iic (-60 : ℝ)) (Set.Ioi (60 : ℝ)) := by
      rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
    rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hKF_int.integrableOn hKF_int.integrableOn] at h1
    linear_combination h1.symm
  -- Conjugate symmetry: ‖f (-t)‖ = ‖f t‖
  have hnorm_even : ∀ t : ℝ, ‖f (-t)‖ = ‖f t‖ := by
    intro t
    have hconj : f (-t) = starRingEnd ℂ (f t) := by
      dsimp [f]
      have harg : (c : ℂ) + ((-t : ℝ) : ℂ) * I = starRingEnd ℂ ((c : ℂ) + (t : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [harg, K_mellin_conj hu, F_logderiv_conj (by simp; linarith) (by intro h; have := congrArg Complex.re h; simp at this; linarith), map_mul]
    rw [hconj, RCLike.norm_conj]
  have hleft_eq : ∫ t in Set.Iic (-60 : ℝ), ‖f t‖ = ∫ t in Set.Ici (60 : ℝ), ‖f t‖ := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iic, ← MeasureTheory.integral_indicator measurableSet_Ici]
    have hind : (fun t : ℝ => (Set.Iic (-60 : ℝ)).indicator (fun y => ‖f y‖) t) =
        fun t => (Set.Ici (60 : ℝ)).indicator (fun y => ‖f y‖) (-t) := by
      ext t; by_cases ht : t ≤ -60
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), Set.indicator_of_mem (Set.mem_Ici.mpr (by linarith))]
        exact (hnorm_even t).symm
      · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp ht), Set.indicator_of_notMem (mt Set.mem_Ici.mp (by linarith))]
    rw [hind, MeasureTheory.integral_neg_eq_self]
  -- Pointwise bound on ‖f t‖ for t ≥ 40
  set C_fac : ℝ := (u ^ c / 60) * Real.exp (lam * c ^ 2) * (4 * ((2 * Real.log 2) * c / (c - 1)))
  have hf_bound : ∀ t ∈ Set.Ici (60 : ℝ), ‖f t‖ ≤ C_fac * Real.exp (-lam * t ^ 2) := by
    intro t ht
    have ht40 : (60 : ℝ) ≤ t := ht
    dsimp [f]; rw [norm_mul, norm_K_mellin hu]
    have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    have him : ((c : ℂ) + (t : ℂ) * I).im = t := by simp
    rw [hre, him]
    have hF := norm_F_logderiv_le_of_one_lt_re (s := (c : ℂ) + (t : ℂ) * I) (by simpa using hc1)
    rw [hre] at hF
    have hnorm_s : (60 : ℝ) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      have := Complex.im_le_norm ((c : ℂ) + (t : ℂ) * I)
      rw [him] at this; linarith
    have hK_le : (u ^ c / ‖(c : ℂ) + (t : ℂ) * I‖) * Real.exp (lam * (c ^ 2 - t ^ 2)) ≤
        (u ^ c / 60) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2) := by
      rw [show lam * (c ^ 2 - t ^ 2) = lam * c ^ 2 + (-lam * t ^ 2) by ring, Real.exp_add, ← mul_assoc]
      have h1 : u ^ c / ‖(c : ℂ) + (t : ℂ) * I‖ ≤ u ^ c / 60 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _) (by norm_num) hnorm_s
      have h2 : 0 ≤ Real.exp (lam * c ^ 2) := (Real.exp_pos _).le
      have h3 : 0 ≤ Real.exp (-lam * t ^ 2) := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) h3
    dsimp [C_fac]
    calc (u ^ c / ‖(c : ℂ) + (t : ℂ) * I‖) * Real.exp (lam * (c ^ 2 - t ^ 2)) * ‖F_logderiv ((c : ℂ) + (t : ℂ) * I)‖
        ≤ ((u ^ c / 60) * Real.exp (lam * c ^ 2) * Real.exp (-lam * t ^ 2)) *
            (4 * ((2 * Real.log 2) * c / (c - 1))) :=
          mul_le_mul hK_le hF (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- Gaussian tail integral ∫_{t≥40} exp(-lam * t^2) dt ≤ (25 / 8) * exp(-32 / 5)
  have hgauss_tail : ∫ t in Set.Ici (60 : ℝ), Real.exp (-lam * t ^ 2) ≤
      (13 / 12 : ℝ) * Real.exp (-(360 / 13 : ℝ)) := by
    set a : ℝ := Real.sqrt lam
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hlam
    have ha_sq : a ^ 2 = lam := Real.sq_sqrt hlam.le
    have hsc : ∫ t in Set.Ici (60 : ℝ), Real.exp (-lam * t ^ 2) =
        a⁻¹ * ∫ y in Set.Ici (60 * a), Real.exp (-(y ^ 2)) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ici, ← MeasureTheory.integral_indicator measurableSet_Ici]
      have hind : (fun t : ℝ => (Set.Ici (60 : ℝ)).indicator (fun s => Real.exp (-lam * s ^ 2)) t) =
          fun t => (Set.Ici (60 * a)).indicator (fun y => Real.exp (-(y ^ 2))) (a * t) := by
        ext t
        have hiff : (60 : ℝ) ≤ t ↔ 60 * a ≤ a * t := by
          constructor <;> intro h <;> nlinarith
        by_cases ht : (60 : ℝ) ≤ t
        · rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht), Set.indicator_of_mem (Set.mem_Ici.mpr (hiff.mp ht))]
          congr 1; rw [mul_pow, ha_sq]; ring
        · rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp ht), Set.indicator_of_notMem (mt Set.mem_Ici.mp (mt hiff.mpr ht))]
      rw [hind, Measure.integral_comp_mul_left (g := fun y => (Set.Ici (60 * a)).indicator (fun s => Real.exp (-(s ^ 2))) y) a]
      simp [abs_of_pos ha_pos, smul_eq_mul]
    rw [hsc]
    have htail := integral_exp_neg_sq_Ici_le (show 0 < 60 * a by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr ha_pos.le)) (le_of_eq ?_)
    have hsq2 : -((60 * a) ^ 2) = -(360 / 13 : ℝ) := by rw [mul_pow, ha_sq]; dsimp [lam]; norm_num
    rw [hsq2]
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hdiv : a⁻¹ * (Real.exp (-(360 / 13 : ℝ)) / (2 * (60 * a))) =
        Real.exp (-(360 / 13 : ℝ)) / (120 * a ^ 2) := by field_simp [ha_ne]; ring
    rw [hdiv, ha_sq]; dsimp [lam]; norm_num; ring
  have hnorm_sum : ‖(∫ t : ℝ, f t) - (∫ t in (-60 : ℝ)..60, f t)‖ ≤
      2 * (C_fac * ((13 / 12 : ℝ) * Real.exp (-(360 / 13 : ℝ)))) := by
    rw [hdiff_eq]
    have h1 := norm_add_le (∫ t in Set.Iic (-60 : ℝ), f t) (∫ t in Set.Ioi (60 : ℝ), f t)
    have h2 := norm_integral_le_integral_norm (f := f) (μ := volume.restrict (Set.Iic (-60 : ℝ)))
    have h3 : ‖∫ t in Set.Ioi (60 : ℝ), f t‖ ≤ ∫ t in Set.Ici (60 : ℝ), ‖f t‖ := by
      rw [integral_Ici_eq_integral_Ioi]
      exact norm_integral_le_integral_norm _
    rw [hleft_eq] at h2
    have hC_nn : 0 ≤ C_fac := by
      dsimp [C_fac]
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : 0 < c - 1 := by linarith
      positivity
    have hmono : ∫ t in Set.Ici (60 : ℝ), ‖f t‖ ≤ C_fac * ∫ t in Set.Ici (60 : ℝ), Real.exp (-lam * t ^ 2) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hKF_int.norm.integrableOn ((integrable_exp_neg_mul_sq hlam).const_mul C_fac).integrableOn
        measurableSet_Ici hf_bound
    have hle_each : ∫ t in Set.Ici (60 : ℝ), ‖f t‖ ≤ C_fac * ((13 / 12 : ℝ) * Real.exp (-(360 / 13 : ℝ))) :=
      le_trans hmono (mul_le_mul_of_nonneg_left hgauss_tail hC_nn)
    linarith
  -- Numeric bound on u^c, exp(lam*c^2), C_fac, etc.
  have huc_le : u ^ c ≤ (18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x := by
    have h1 : u ^ c = (18 / 25 : ℝ) ^ c * x ^ c := Real.mul_rpow (by norm_num) hx0.le
    have ha : (18 / 25 : ℝ) ^ c ≤ 18 / 25 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 18 / 25) (by norm_num) hc1.le
    have hxc : x ^ c = x * Real.exp 1 := by
      rw [show c = 1 + 1 / Real.log x by rfl, Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
      congr 1; field_simp [hlog_pos.ne']
    have he1 : Real.exp 1 ≤ 27183 / 10000 := by have := Real.exp_one_lt_d9; linarith
    rw [h1, hxc]
    have h1' : (18 / 25 : ℝ) ^ c * (x * Real.exp 1) ≤ (18 / 25 : ℝ) * (x * (27183 / 10000 : ℝ)) := by
      have : 0 ≤ x * Real.exp 1 := by positivity
      nlinarith
    linarith
  have hexpc : Real.exp (lam * c ^ 2) ≤ 101 / 100 := by
    have h1 : lam * c ^ 2 ≤ 13 / 1440 := by dsimp [lam]; nlinarith
    exact le_trans (Real.exp_le_exp.mpr h1) (le_trans (exp_le_inv_one_sub (by norm_num)) (by norm_num))
  have hlog2_hi : Real.log 2 ≤ 69315 / 100000 := by have := Real.log_two_lt_d9; linarith
  have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d4; linarith
  have hC_le : C_fac ≤
      (((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) / 60) * (101 / 100 : ℝ) *
        (4 * ((2 * (69315 / 100000 : ℝ)) * (1000000001 : ℝ))) := by
    dsimp [C_fac]
    have h1 : (2 * Real.log 2) * c / (c - 1) ≤ (2 * (69315 / 100000 : ℝ)) * (1000000001 : ℝ) := by
      rw [mul_div_assoc]
      have hc0 : 0 < c := by linarith
      have hcm1 : 0 < c - 1 := by linarith
      have : 0 ≤ c / (c - 1) := div_nonneg hc0.le hcm1.le
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    have hu_nn : 0 ≤ u ^ c / 60 := by positivity
    have he_nn : 0 ≤ Real.exp (lam * c ^ 2) := (Real.exp_pos _).le
    have hF_nn : 0 ≤ 4 * ((2 * Real.log 2) * c / (c - 1)) := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : 0 < c - 1 := by linarith
      positivity
    gcongr
  rw [norm_mul, norm_div, norm_one, norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hinv_pi : 1 / (8 * Real.pi) ≤ 1 / (8 * (31415 / 10000 : ℝ)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp_tail := exp_neg_360_div_13_le
  have hbound_prod : (1 / (8 * Real.pi)) * ‖(∫ t : ℝ, f t) - (∫ t in (-60 : ℝ)..60, f t)‖ ≤
      (1 / (8 * (31415 / 10000 : ℝ))) *
        (2 * ((((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) / 60) * (101 / 100 : ℝ) *
          (4 * ((2 * (69315 / 100000 : ℝ)) * (1000000001 : ℝ))) * ((13 / 12 : ℝ) * (1 / 1000000000000 : ℝ)))) := by
    have hstep1 : ‖(∫ t : ℝ, f t) - (∫ t in (-60 : ℝ)..60, f t)‖ ≤
        2 * ((((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) / 60) * (101 / 100 : ℝ) *
          (4 * ((2 * (69315 / 100000 : ℝ)) * (1000000001 : ℝ))) * ((13 / 12 : ℝ) * (1 / 1000000000000 : ℝ))) := by
      refine le_trans hnorm_sum ?_
      have hC_nn : 0 ≤ C_fac := by
        dsimp [C_fac]
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have : 0 < c - 1 := by linarith
        positivity
      gcongr
    exact mul_le_mul hinv_pi hstep1 (norm_nonneg _) (by positivity)
  linarith [hbound_prod, show (1 / (8 * (31415 / 10000 : ℝ))) *
      (2 * ((((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) / 60) * (101 / 100 : ℝ) *
        (4 * ((2 * (69315 / 100000 : ℝ)) * (1000000001 : ℝ))) * ((13 / 12 : ℝ) * (1 / 1000000000000 : ℝ)))) ≤
      (5 / 100000 : ℝ) * x by nlinarith]

private lemma horizontal_edges_bound
    (h_top :
      ∀ k : Fin 4, ∀ σ ∈ Set.Icc (13 / 20 : ℝ) 2,
        ‖deriv (L_func k) ((σ : ℂ) + (60 : ℂ) * I) /
          L_func k ((σ : ℂ) + (60 : ℂ) * I)‖ ≤ 10)
    {x : ℝ} (hx1 : 3840000 ≤ x) :
    let u := (18 / 25 : ℝ) * x
    let lam := (1 / 130 : ℝ)
    let c := 1 + 1 / Real.log x
    ‖(1 / (8 * (Real.pi : ℂ) * I)) *
      ((∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I)) -
       (∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((60 : ℝ) : ℂ) * I)))‖ ≤
      (1 / 100000 : ℝ) * x := by
  intro u lam c
  have hx0 : 0 < x := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have hlog_lo : (12 : ℝ) ≤ Real.log x := log_ge_12 (by linarith)
  have hlog_pos : 0 < Real.log x := by linarith
  have hc1 : 1 < c := by dsimp [c]; linarith [div_pos one_pos hlog_pos]
  have hc_hi : c ≤ 13 / 12 := by
    dsimp [c]
    have : 1 / Real.log x ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hlog_lo
    linarith
  have huc_le : u ^ c ≤ (18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x := by
    have h1 : u ^ c = (18 / 25 : ℝ) ^ c * x ^ c := Real.mul_rpow (by norm_num) hx0.le
    have ha : (18 / 25 : ℝ) ^ c ≤ 18 / 25 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 18 / 25) (by norm_num) hc1.le
    have hxc : x ^ c = x * Real.exp 1 := by
      rw [show c = 1 + 1 / Real.log x by rfl, Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
      congr 1; field_simp [hlog_pos.ne']
    have he1 : Real.exp 1 ≤ 27183 / 10000 := by have := Real.exp_one_lt_d9; linarith
    rw [h1, hxc]
    have : 0 ≤ x * Real.exp 1 := by positivity
    nlinarith
  have hexpc : Real.exp (lam * c ^ 2) ≤ 101 / 100 := by
    have h1 : lam * c ^ 2 ≤ 13 / 1440 := by dsimp [lam]; nlinarith
    exact le_trans (Real.exp_le_exp.mpr h1) (le_trans (exp_le_inv_one_sub (by norm_num)) (by norm_num))
  have hpt : ∀ (s40 : ℝ), s40 = 60 ∨ s40 = -60 → ∀ σ ∈ Set.uIcc (13 / 20 : ℝ) c,
      ‖K_mellin u lam ((σ : ℂ) + (s40 : ℂ) * I) * F_logderiv ((σ : ℂ) + (s40 : ℂ) * I)‖ ≤
        ((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) * (101 / 100 : ℝ) * (1 / 1000000000000 : ℝ) := by
    intro s40 hs40 σ hσ
    rw [Set.uIcc_of_le (by linarith)] at hσ
    have hσ2 : σ ∈ Set.Icc (13 / 20 : ℝ) 2 := ⟨hσ.1, by linarith [hσ.2]⟩
    have hF40 : ‖F_logderiv ((σ : ℂ) + (s40 : ℂ) * I)‖ ≤ 40 := by
      have hF_pos : ‖F_logderiv ((σ : ℂ) + ((60 : ℝ) : ℂ) * I)‖ ≤ 40 := by
        unfold F_logderiv
        have h0 := h_top 0 σ hσ2
        have h1 := h_top 1 σ hσ2
        have h2 := h_top 2 σ hσ2
        have h3 := h_top 3 σ hσ2
        simp only [Complex.ofReal_ofNat]
        have htri1 := norm_add_le (-(deriv (L_func 0) ((σ : ℂ) + (60 : ℂ) * I) / L_func 0 ((σ : ℂ) + (60 : ℂ) * I)) -
          deriv (L_func 1) ((σ : ℂ) + (60 : ℂ) * I) / L_func 1 ((σ : ℂ) + (60 : ℂ) * I) +
          deriv (L_func 2) ((σ : ℂ) + (60 : ℂ) * I) / L_func 2 ((σ : ℂ) + (60 : ℂ) * I))
          (deriv (L_func 3) ((σ : ℂ) + (60 : ℂ) * I) / L_func 3 ((σ : ℂ) + (60 : ℂ) * I))
        have htri2 := norm_add_le (-(deriv (L_func 0) ((σ : ℂ) + (60 : ℂ) * I) / L_func 0 ((σ : ℂ) + (60 : ℂ) * I)) -
          deriv (L_func 1) ((σ : ℂ) + (60 : ℂ) * I) / L_func 1 ((σ : ℂ) + (60 : ℂ) * I))
          (deriv (L_func 2) ((σ : ℂ) + (60 : ℂ) * I) / L_func 2 ((σ : ℂ) + (60 : ℂ) * I))
        have htri3 := norm_sub_le (-(deriv (L_func 0) ((σ : ℂ) + (60 : ℂ) * I) / L_func 0 ((σ : ℂ) + (60 : ℂ) * I)))
          (deriv (L_func 1) ((σ : ℂ) + (60 : ℂ) * I) / L_func 1 ((σ : ℂ) + (60 : ℂ) * I))
        rw [norm_neg] at htri3
        linarith
      rcases hs40 with rfl | rfl
      · exact hF_pos
      · have harg : (σ : ℂ) + ((-60 : ℝ) : ℂ) * I = starRingEnd ℂ ((σ : ℂ) + ((60 : ℝ) : ℂ) * I) := by
          apply Complex.ext <;> simp
        rw [harg, F_logderiv_conj (by simp; linarith [hσ.1]) (by intro h; have := congrArg Complex.im h; simp at this),
          RCLike.norm_conj]
        exact hF_pos
    rw [norm_mul, norm_K_mellin hu]
    have hre : ((σ : ℂ) + (s40 : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (s40 : ℂ) * I).im = s40 := by simp
    rw [hre, him]
    have hs40_sq : s40 ^ 2 = 3600 := by rcases hs40 with rfl | rfl <;> norm_num
    have hnorm_s : (60 : ℝ) ≤ ‖(σ : ℂ) + (s40 : ℂ) * I‖ := by
      have h1 := Complex.abs_im_le_norm ((σ : ℂ) + (s40 : ℂ) * I)
      rw [him] at h1
      have h2 : |s40| = 60 := by rcases hs40 with rfl | rfl <;> norm_num
      linarith
    have hu_sig : u ^ σ ≤ u ^ c := Real.rpow_le_rpow_of_exponent_le hu1 hσ.2
    have hexp_le : Real.exp (lam * (σ ^ 2 - s40 ^ 2)) ≤ (101 / 100 : ℝ) * (1 / 1000000000000 : ℝ) := by
      rw [hs40_sq, show lam * (σ ^ 2 - 3600) = lam * σ ^ 2 + -(360 / 13 : ℝ) by dsimp [lam]; ring,
        Real.exp_add]
      have h1 : Real.exp (lam * σ ^ 2) ≤ Real.exp (lam * c ^ 2) :=
        Real.exp_le_exp.mpr (by dsimp [lam]; nlinarith [hσ.1, hσ.2])
      exact mul_le_mul (le_trans h1 hexpc) exp_neg_360_div_13_le (Real.exp_pos _).le (by norm_num)
    have hK_le : (u ^ σ / ‖(σ : ℂ) + (s40 : ℂ) * I‖) * Real.exp (lam * (σ ^ 2 - s40 ^ 2)) ≤
        (((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) / 60) * ((101 / 100 : ℝ) * (1 / 1000000000000 : ℝ)) := by
      have h1 : u ^ σ / ‖(σ : ℂ) + (s40 : ℂ) * I‖ ≤ ((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) / 60 :=
        div_le_div₀ (by positivity) (le_trans hu_sig huc_le) (by norm_num) hnorm_s
      exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    calc (u ^ σ / ‖(σ : ℂ) + (s40 : ℂ) * I‖) * Real.exp (lam * (σ ^ 2 - s40 ^ 2)) * ‖F_logderiv ((σ : ℂ) + (s40 : ℂ) * I)‖
        ≤ ((((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) / 60) * ((101 / 100 : ℝ) * (1 / 1000000000000 : ℝ))) * 40 :=
          mul_le_mul hK_le hF40 (norm_nonneg _) (by positivity)
      _ ≤ ((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) * (101 / 100 : ℝ) * (1 / 1000000000000 : ℝ) := by nlinarith
  have hB_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (13 / 20 : ℝ)) (b := c)
    (C := ((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) * (101 / 100 : ℝ) * (1 / 1000000000000 : ℝ))
    (fun σ hσ => hpt (-60) (Or.inr rfl) σ (Set.uIoc_subset_uIcc hσ))
  have hT_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (13 / 20 : ℝ)) (b := c)
    (C := ((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) * (101 / 100 : ℝ) * (1 / 1000000000000 : ℝ))
    (fun σ hσ => hpt 60 (Or.inl rfl) σ (Set.uIoc_subset_uIcc hσ))
  have hlen : |c - 13 / 20| ≤ 13 / 30 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by have := Real.pi_gt_d4; linarith
  have hinv_pi : 1 / (8 * Real.pi) ≤ 1 / (8 * (31415 / 10000 : ℝ)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hsub_le : ‖(∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I)) -
      (∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((60 : ℝ) : ℂ) * I))‖ ≤
      2 * (((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) * (101 / 100 : ℝ) * (1 / 1000000000000 : ℝ) * (13 / 30 : ℝ)) := by
    have htri := norm_sub_le (∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I))
      (∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((60 : ℝ) : ℂ) * I))
    have hposC : 0 ≤ ((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) * (101 / 100 : ℝ) * (1 / 1000000000000 : ℝ) := by positivity
    nlinarith [htri, hB_le, hT_le, hlen]
  have h1 := mul_le_mul hinv_pi hsub_le (norm_nonneg _) (by positivity)
  linarith [h1, show (1 / (8 * (31415 / 10000 : ℝ))) *
      (2 * (((18 / 25 : ℝ) * (27183 / 10000 : ℝ) * x) * (101 / 100 : ℝ) * (1 / 1000000000000 : ℝ) * (13 / 30 : ℝ))) ≤
      (1 / 100000 : ℝ) * x by nlinarith]

private lemma left_edge_bound
    (h_zero_free :
      (∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60, g0_func z ≠ 0) ∧
      (∀ k : Fin 4, k ≠ 0 →
        ∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60, L_func k z ≠ 0))
    (h_vert :
      ∫ t in (0 : ℝ)..60,
        ((18 / 25 : ℝ) ^ (13 / 20 : ℝ) *
          Real.exp ((1 / 130 : ℝ) * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) /
          ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) *
        (∑ k : Fin 4, ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
          L_func k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖) ≤
        (120 / 100 : ℝ) * (4 * Real.pi))
    {x : ℝ} (hx1 : 3840000 ≤ x) :
    let u := (18 / 25 : ℝ) * x
    let lam := (1 / 130 : ℝ)
    ‖(1 / (8 * (Real.pi : ℂ))) *
      ∫ t in (-60 : ℝ)..60, K_mellin u lam (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
        F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (597 / 100000 : ℝ) * x := by
  intro u lam
  have hx0 : 0 < x := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  set g : ℝ → ℂ := fun t =>
    K_mellin u lam (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
      F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  -- Continuity of g and of the majorant on [-40, 40]
  have hU_open : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1 ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0} := by
    have hre : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hopen_ne : ∀ {f : ℂ → ℂ}, ContinuousOn f {z : ℂ | 0 < z.re} → IsOpen {z : ℂ | 0 < z.re ∧ f z ≠ 0} := fun hf => by
      simpa [Set.inter_def, Set.mem_preimage] using hf.isOpen_inter_preimage hre (isOpen_ne (x := (0 : ℂ)))
    have h1 := ((((hopen_ne (f := g0_func) fun z hz => (g0_func_differentiableAt hz).continuousAt.continuousWithinAt).inter
      (hopen_ne (f := L_func 1) fun z hz => (L_func_differentiableAt (by decide) hz).continuousAt.continuousWithinAt)).inter
      (hopen_ne (f := L_func 2) fun z hz => (L_func_differentiableAt (by decide) hz).continuousAt.continuousWithinAt)).inter
      (hopen_ne (f := L_func 3) fun z hz => (L_func_differentiableAt (by decide) hz).continuousAt.continuousWithinAt)).inter
      (isOpen_ne (x := (1 : ℂ)))
    convert h1 using 1; ext z
    change (0 < z.re ∧ z ≠ 1 ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0) ↔
      ((((0 < z.re ∧ g0_func z ≠ 0) ∧ (0 < z.re ∧ L_func 1 z ≠ 0)) ∧
        (0 < z.re ∧ L_func 2 z ≠ 0)) ∧ (0 < z.re ∧ L_func 3 z ≠ 0)) ∧ z ≠ 1
    tauto
  have hmemL : ∀ t ∈ Set.Icc (-60 : ℝ) 60,
      (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) ∈
        {z : ℂ | 0 < z.re ∧ z ≠ 1 ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0} := by
    intro t ht
    have hzR : (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60 := by
      simp [Complex.mem_reProdIm, ht.1, ht.2]; norm_num
    refine ⟨by norm_num, fun h => by have := congrArg Complex.re h; norm_num at this,
      h_zero_free.1 _ hzR, h_zero_free.2 1 (by decide) _ hzR,
      h_zero_free.2 2 (by decide) _ hzR, h_zero_free.2 3 (by decide) _ hzR⟩
  have hL0_ne : ∀ z ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1 ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0},
      L_func 0 z ≠ 0 := by
    intro z hz h0
    have hsm1 : z ≠ -1 := fun h => by rw [h] at hz; simp at hz; linarith
    have hg := g0_func_eq hz.1 hz.2.1
    rw [h0, mul_zero] at hg
    exact hz.2.2.1 hg
  have hLk_cont : ∀ k : Fin 4, ContinuousOn (fun t : ℝ =>
      deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I))
      (Set.Icc (-60 : ℝ) 60) := by
    intro k
    have hd : DifferentiableOn ℂ (L_func k)
        {z : ℂ | 0 < z.re ∧ z ≠ 1 ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0} := by
      intro z hz
      fin_cases k
      · exact (L_func0_differentiableAt hz.1 hz.2.1).differentiableWithinAt
      · exact (L_func_differentiableAt (by decide) hz.1).differentiableWithinAt
      · exact (L_func_differentiableAt (by decide) hz.1).differentiableWithinAt
      · exact (L_func_differentiableAt (by decide) hz.1).differentiableWithinAt
    have hne : ∀ z ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1 ∧ g0_func z ≠ 0 ∧ L_func 1 z ≠ 0 ∧ L_func 2 z ≠ 0 ∧ L_func 3 z ≠ 0},
        L_func k z ≠ 0 := by
      intro z hz; fin_cases k
      · exact hL0_ne z hz
      · exact hz.2.2.2.1
      · exact hz.2.2.2.2.1
      · exact hz.2.2.2.2.2
    exact ((hd.deriv hU_open).continuousOn.div hd.continuousOn hne).comp (by fun_prop) hmemL
  have hg_cont : ContinuousOn g (Set.Icc (-60 : ℝ) 60) := by
    have hK_c : ContinuousOn (fun t : ℝ => K_mellin u lam (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) (Set.Icc (-60 : ℝ) 60) := by
      intro t _
      have hsne : ((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      have hpow : ContinuousAt (fun r : ℝ => (u : ℂ) ^ (((13 / 20 : ℝ) : ℂ) + (r : ℂ) * I)) t := by
        have heq : (fun r : ℝ => (u : ℂ) ^ (((13 / 20 : ℝ) : ℂ) + (r : ℂ) * I)) =
            fun r : ℝ => Complex.exp ((((13 / 20 : ℝ) : ℂ) + (r : ℂ) * I) * (Real.log u : ℂ)) := by
          ext r; exact ofReal_cpow_eq_cexp hu _
        rw [heq]; fun_prop
      exact ((hpow.div (by fun_prop) hsne).mul (by fun_prop)).continuousWithinAt
    have hF_c : ContinuousOn (fun t : ℝ => F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) (Set.Icc (-60 : ℝ) 60) := by
      unfold F_logderiv
      exact (((hLk_cont 0).neg.sub (hLk_cont 1)).add (hLk_cont 2)).add (hLk_cont 3)
    exact hK_c.mul hF_c
  -- Split ∫_{-40}^{40} = ∫_{-40}^0 + ∫_0^{40} and use conjugate symmetry!
  have hnorm_even : ∀ t : ℝ, ‖g (-t)‖ = ‖g t‖ := by
    intro t
    have hconj : g (-t) = starRingEnd ℂ (g t) := by
      dsimp [g]
      have harg : ((13 / 20 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = starRingEnd ℂ (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) := by
        rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [harg, K_mellin_conj hu, F_logderiv_conj (by norm_num) (by intro h; have := congrArg Complex.re h; norm_num at this), map_mul]
    rw [hconj, RCLike.norm_conj]
  have hnorm_le : ‖∫ t in (-60 : ℝ)..60, g t‖ ≤ 2 * ∫ t in (0 : ℝ)..60, ‖g t‖ := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) (by norm_num : (-60 : ℝ) ≤ 60)
    have hsplit : ∫ t in (-60 : ℝ)..60, ‖g t‖ = (∫ t in (-60 : ℝ)..0, ‖g t‖) + ∫ t in (0 : ℝ)..60, ‖g t‖ := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact (hg_cont.norm.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable
      · exact (hg_cont.norm.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable
    have hneg : ∫ t in (-60 : ℝ)..0, ‖g t‖ = ∫ t in (0 : ℝ)..60, ‖g t‖ := by
      have h1 : ∫ t in (0 : ℝ)..60, ‖g t‖ = ∫ t in (0 : ℝ)..60, ‖g (-t)‖ :=
        intervalIntegral.integral_congr fun t _ => (hnorm_even t).symm
      rw [h1, intervalIntegral.integral_comp_neg (f := fun t => ‖g t‖)]
      simp only [neg_zero]
    linarith
  have hmono : ∫ t in (0 : ℝ)..60, ‖g t‖ ≤
      x ^ (13 / 20 : ℝ) * ∫ t in (0 : ℝ)..60,
        ((18 / 25 : ℝ) ^ (13 / 20 : ℝ) *
          Real.exp ((1 / 130 : ℝ) * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) /
          ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) *
        (∑ k : Fin 4, ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
          L_func k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖) := by
    rw [← intervalIntegral.integral_const_mul]
    have hmaj_cont : ContinuousOn (fun t : ℝ =>
        x ^ (13 / 20 : ℝ) * (((18 / 25 : ℝ) ^ (13 / 20 : ℝ) *
          Real.exp ((1 / 130 : ℝ) * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) /
          ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) *
        (∑ k : Fin 4, ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
          L_func k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖))) (Set.uIcc 0 60) := by
      have hsub0 : Set.uIcc (0 : ℝ) 60 ⊆ Set.Icc (-60 : ℝ) 60 := by
        rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_left (by norm_num)
      have hc_sum : ContinuousOn (fun t : ℝ => ∑ k : Fin 4,
          ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
            L_func k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖) (Set.uIcc 0 60) :=
        continuousOn_finsetSum _ fun k _ => ((hLk_cont k).mono hsub0).norm
      have hc_ker : ContinuousOn (fun t : ℝ => (18 / 25 : ℝ) ^ (13 / 20 : ℝ) *
          Real.exp ((1 / 130 : ℝ) * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) /
          ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) (Set.uIcc 0 60) := by
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ h => ?_
        have h1 := norm_eq_zero.mp h
        have := congrArg Complex.re h1; norm_num at this
      exact continuousOn_const.mul (hc_ker.mul hc_sum)
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hg_cont.norm.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable)
      hmaj_cont.intervalIntegrable fun t _ => ?_
    dsimp [g]; rw [norm_mul, norm_K_mellin hu]
    have hre : (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I).re = 13 / 20 := by simp
    have him : (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I).im = t := by simp
    rw [hre, him, show u ^ (13 / 20 : ℝ) = (18 / 25 : ℝ) ^ (13 / 20 : ℝ) * x ^ (13 / 20 : ℝ) from
      Real.mul_rpow (by norm_num) hx0.le]
    have hF_tri : ‖F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        ∑ k : Fin 4, ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
          L_func k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
      unfold F_logderiv
      rw [Fin.sum_univ_four]
      have h1 := norm_add_le (-(deriv (L_func 0) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func 0 (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) -
        deriv (L_func 1) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func 1 (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) +
        deriv (L_func 2) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func 2 (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I))
        (deriv (L_func 3) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func 3 (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I))
      have h2 := norm_add_le (-(deriv (L_func 0) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func 0 (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) -
        deriv (L_func 1) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func 1 (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I))
        (deriv (L_func 2) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func 2 (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I))
      have h3 := norm_sub_le (-(deriv (L_func 0) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func 0 (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)))
        (deriv (L_func 1) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) / L_func 1 (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I))
      rw [norm_neg] at h3; linarith
    have hfac_nn : 0 ≤ ((18 / 25 : ℝ) ^ (13 / 20 : ℝ) * x ^ (13 / 20 : ℝ) / ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) *
        Real.exp (lam * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hF_tri hfac_nn
    refine le_trans hmul (le_of_eq ?_); dsimp [lam]; ring
  rw [norm_mul, norm_div, norm_one, norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hx13_nn : 0 ≤ x ^ (13 / 20 : ℝ) := Real.rpow_nonneg hx0.le _
  have hcomb : (1 / (8 * Real.pi)) * ‖∫ t in (-60 : ℝ)..60, g t‖ ≤ (120 / 100 : ℝ) * x ^ (13 / 20 : ℝ) := by
    have h1 : ‖∫ t in (-60 : ℝ)..60, g t‖ ≤ 2 * (x ^ (13 / 20 : ℝ) * ((120 / 100 : ℝ) * (4 * Real.pi))) :=
      le_trans hnorm_le (mul_le_mul_of_nonneg_left (le_trans hmono (mul_le_mul_of_nonneg_left h_vert hx13_nn)) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (8 * Real.pi))
    refine le_trans h2 (le_of_eq ?_)
    field_simp [Real.pi_pos.ne']; ring
  have hsplit_x : x ^ (13 / 20 : ℝ) = x ^ (-(7 / 20 : ℝ)) * x := by
    conv_rhs => arg 2; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]; congr 1; norm_num
  have h7 := rpow_neg_7_20_le hx1
  calc (1 / (8 * Real.pi)) * ‖∫ t in (-60 : ℝ)..60, g t‖
      ≤ (120 / 100 : ℝ) * (x ^ (-(7 / 20 : ℝ)) * x) := by rw [← hsplit_x]; exact hcomb
    _ ≤ (120 / 100 : ℝ) * ((497 / 100000 : ℝ) * x) := by gcongr
    _ ≤ (597 / 100000 : ℝ) * x := by nlinarith

-- ### 6. Main Large-Range Theorem `pi5_large_range_of_certs`

private theorem pi5_large_range_of_certs
    (h_zero_free :
      (∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60, g0_func z ≠ 0) ∧
      (∀ k : Fin 4, k ≠ 0 →
        ∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60, L_func k z ≠ 0))
    (h_vert :
      ∫ t in (0 : ℝ)..60,
        ((18 / 25 : ℝ) ^ (13 / 20 : ℝ) *
          Real.exp ((1 / 130 : ℝ) * ((13 / 20 : ℝ) ^ 2 - t ^ 2)) /
          ‖((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I‖) *
        (∑ k : Fin 4, ‖deriv (L_func k) (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) /
          L_func k (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖) ≤
        (120 / 100 : ℝ) * (4 * Real.pi))
    (h_top :
      ∀ k : Fin 4, ∀ σ ∈ Set.Icc (13 / 20 : ℝ) 2,
        ‖deriv (L_func k) ((σ : ℂ) + (60 : ℂ) * I) /
          L_func k ((σ : ℂ) + (60 : ℂ) * I)‖ ≤ 10)
    (x : ℝ) (hx1 : 3840000 ≤ x) (hx2 : x ≤ Real.exp (10 ^ 9 : ℝ)) :
    (164 / 1000 : ℝ) * x / Real.log x ≤
      (((Finset.range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ) := by
  set u : ℝ := (18 / 25 : ℝ) * x
  set lam : ℝ := 1 / 130
  set c : ℝ := 1 + 1 / Real.log x
  have hx0 : 0 < x := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hlam : 0 < lam := by dsimp [lam]; norm_num
  have hlog_lo : (12 : ℝ) ≤ Real.log x := log_ge_12 (by linarith)
  have hlog_pos : 0 < Real.log x := by linarith
  have hc1 : 1 < c := by dsimp [c]; linarith [div_pos one_pos hlog_pos]
  have hc2 : c ≤ 2 := by
    dsimp [c]
    have : 1 / Real.log x ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hlog_lo
    linarith
  -- Step A: Combine Perron + contour shift to lower-bound S_smooth(x)
  have ⟨hsumm_S, _, hperron⟩ := perron_identity_c (u := u) (lam := lam) (c := c) hu hlam hc1
  have hshift := contour_shift_identity h_zero_free (u := u) (lam := lam) (c := c) hu hc1 hc2
  have htail := vertical_tail_bound hx1 hx2
  have hhoriz := horizontal_edges_bound h_top hx1
  have hleft := left_edge_bound h_zero_free h_vert hx1
  set S_smooth : ℝ := ∑' n : ℕ,
    if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0
  have hS_lower : (17535 / 100000 : ℝ) * x ≤ S_smooth := by
    have hmain_ge : (18138 / 100000 : ℝ) * x ≤ (1 / 4 : ℝ) * u * Real.exp lam := by
      have hexp := Real.add_one_le_exp lam
      dsimp [u, lam] at hexp ⊢; nlinarith
    have hS_re : S_smooth =
        (1 / 4 : ℝ) * u * Real.exp lam +
        ((1 / (8 * (Real.pi : ℂ))) *
          ((∫ t : ℝ, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) -
           (∫ t in (-60 : ℝ)..60, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)))).re +
        ((1 / (8 * (Real.pi : ℂ))) *
          ∫ t in (-60 : ℝ)..60, K_mellin u lam (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
            F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)).re -
        ((1 / (8 * (Real.pi : ℂ) * I)) *
          ((∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I)) -
           (∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((60 : ℝ) : ℂ) * I)))).re := by
      have hC_eq : (S_smooth : ℂ) =
          (1 / 4 : ℂ) * (u : ℂ) * Complex.exp (lam : ℂ) +
          (1 / (8 * (Real.pi : ℂ))) *
            ((∫ t : ℝ, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) -
             (∫ t in (-60 : ℝ)..60, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I))) +
          (1 / (8 * (Real.pi : ℂ))) *
            (∫ t in (-60 : ℝ)..60, K_mellin u lam (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
              F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) -
          (1 / (8 * (Real.pi : ℂ) * I)) *
            ((∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I)) -
             (∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((60 : ℝ) : ℂ) * I))) := by
        linear_combination hperron + hshift
      have hm : ((1 / 4 : ℂ) * (u : ℂ) * Complex.exp (lam : ℂ)).re = (1 / 4 : ℝ) * u * Real.exp lam := by
        rw [← Complex.ofReal_exp, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hre2 := congrArg Complex.re hC_eq
      rw [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.add_re, hm] at hre2
      exact hre2
    have hre1 : -((5 / 100000 : ℝ) * x) ≤
        ((1 / (8 * (Real.pi : ℂ))) *
          ((∫ t : ℝ, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) -
           (∫ t in (-60 : ℝ)..60, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)))).re := by
      have := Complex.abs_re_le_norm ((1 / (8 * (Real.pi : ℂ))) *
        ((∫ t : ℝ, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I)) -
         (∫ t in (-60 : ℝ)..60, K_mellin u lam ((c : ℂ) + (t : ℂ) * I) * F_logderiv ((c : ℂ) + (t : ℂ) * I))))
      rw [abs_le] at this; linarith
    have hre2 : -((597 / 100000 : ℝ) * x) ≤
        ((1 / (8 * (Real.pi : ℂ))) *
          ∫ t in (-60 : ℝ)..60, K_mellin u lam (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
            F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I)).re := by
      have := Complex.abs_re_le_norm ((1 / (8 * (Real.pi : ℂ))) *
        ∫ t in (-60 : ℝ)..60, K_mellin u lam (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
          F_logderiv (((13 / 20 : ℝ) : ℂ) + (t : ℂ) * I))
      rw [abs_le] at this; linarith
    have hre3 :
        ((1 / (8 * (Real.pi : ℂ) * I)) *
          ((∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((-60 : ℝ) : ℂ) * I)) -
           (∫ σ in (13 / 20 : ℝ)..c, K_mellin u lam ((σ : ℂ) + ((60 : ℝ) : ℂ) * I) * F_logderiv ((σ : ℂ) + ((60 : ℝ) : ℂ) * I)))).re ≤
        (1 / 100000 : ℝ) * x := by
      exact le_trans (Complex.re_le_norm _) hhoriz
    linarith
  -- Step B: Upper-bound S_smooth by psi5 ⌊x⌋₊ + over-x Gaussian tail ≤ psi5 ⌊x⌋₊ + (442 / 100000) * x
  set z : ℝ := (Real.log (1 / (18 / 25 : ℝ)) - 2 * lam) / (2 * Real.sqrt lam)
  have hz_ge : (178 / 100 : ℝ) ≤ z := by
    have hlog25 : (3285 / 10000 : ℝ) ≤ Real.log (1 / (18 / 25 : ℝ)) := by
      rw [show (1 / (18 / 25 : ℝ)) = 25 / 18 by norm_num]; exact log_25_div_18_ge
    have hsq130 : (1140 / 100 : ℝ) ≤ Real.sqrt 130 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsqrt_lam : 2 * Real.sqrt lam = 2 / Real.sqrt 130 := by
      dsimp [lam]; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]; ring
    have hden_pos : 0 < 2 * Real.sqrt lam := by positivity
    have hden_le : 2 * Real.sqrt lam ≤ 2 / (1140 / 100 : ℝ) := by
      rw [hsqrt_lam]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq130
    dsimp [z, lam] at hden_pos hden_le ⊢
    rw [le_div_iff₀ hden_pos]; nlinarith
  have hz_pos : 0 < z := by linarith
  have hoverx_const : (Real.log 2 / Real.sqrt Real.pi) * u * Real.exp lam * Real.exp (-(z ^ 2)) / z ≤
      (685 / 100000 : ℝ) * x := by
    have hlog2 : Real.log 2 ≤ 69315 / 100000 := by have := Real.log_two_lt_d9; linarith
    have hsqpi : (17724 / 10000 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
      have := Real.pi_gt_d4; norm_num at this ⊢; linarith
    have hexplam : Real.exp lam ≤ 130 / 129 := by
      dsimp [lam]; exact le_trans (exp_le_inv_one_sub (by norm_num)) (by norm_num)
    have hexpz : Real.exp (-(z ^ 2)) ≤ 100 / 2357 := by
      have hz2 : (79 / 25 : ℝ) ≤ z ^ 2 := by nlinarith
      exact le_trans (Real.exp_le_exp.mpr (by linarith)) exp_neg_79_div_25_le
    have h1 : Real.log 2 / Real.sqrt Real.pi ≤ (69315 / 100000 : ℝ) / (17724 / 10000 : ℝ) :=
      div_le_div₀ (by norm_num) hlog2 (by norm_num) hsqpi
    have hnum_le : (Real.log 2 / Real.sqrt Real.pi) * u * Real.exp lam * Real.exp (-(z ^ 2)) ≤
        ((69315 / 100000 : ℝ) / (17724 / 10000 : ℝ)) * ((18 / 25 : ℝ) * x) * (130 / 129 : ℝ) * (100 / 2357 : ℝ) := by
      have hlog2_nn : 0 ≤ Real.log 2 / Real.sqrt Real.pi :=
        div_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)
      have : u = (18 / 25 : ℝ) * x := rfl
      rw [this]; gcongr
    have hdiv_le : (Real.log 2 / Real.sqrt Real.pi) * u * Real.exp lam * Real.exp (-(z ^ 2)) / z ≤
        (((69315 / 100000 : ℝ) / (17724 / 10000 : ℝ)) * ((18 / 25 : ℝ) * x) * (130 / 129 : ℝ) * (100 / 2357 : ℝ)) /
          (178 / 100 : ℝ) :=
      div_le_div₀ (by positivity) hnum_le (by norm_num) hz_ge
    linarith [hdiv_le, show (((69315 / 100000 : ℝ) / (17724 / 10000 : ℝ)) * ((18 / 25 : ℝ) * x) *
        (130 / 129 : ℝ) * (100 / 2357 : ℝ)) / (178 / 100 : ℝ) ≤ (685 / 100000 : ℝ) * x by nlinarith]
  have hS_upper : S_smooth ≤ psi5 ⌊x⌋₊ + (685 / 100000 : ℝ) * x := by
    refine Real.tsum_le_of_sum_range_le (fun n => by
      split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (wGauss_nonneg hlam _)
      · exact le_rfl) fun M => ?_
    have hpart : ∑ n ∈ Finset.range M,
          (if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0) =
        (∑ n ∈ (Finset.range M).filter (fun n : ℕ => (n : ℝ) ≤ x),
          if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0) +
        (∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
          if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun n : ℕ => (n : ℝ) ≤ x)
        (fun n => if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0)).symm
      rw [h1]; congr 2; ext n; simp [not_le]
    rw [hpart]
    have hle_x : ∑ n ∈ (Finset.range M).filter (fun n : ℕ => (n : ℝ) ≤ x),
          (if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0) ≤
        psi5 ⌊x⌋₊ := by
      rw [← Finset.sum_filter]
      unfold psi5
      have hsub : ((Finset.range M).filter (fun n : ℕ => (n : ℝ) ≤ x)).filter (fun n => n % 8 = 5) ⊆
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 8 = 5) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, Nat.le_floor hn.1.2⟩, hn.2⟩
      calc ∑ n ∈ ((Finset.range M).filter (fun n : ℕ => (n : ℝ) ≤ x)).filter (fun n => n % 8 = 5),
              ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ)))
          ≤ ∑ n ∈ ((Finset.range M).filter (fun n : ℕ => (n : ℝ) ≤ x)).filter (fun n => n % 8 = 5),
              ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum fun n _ => by
              have := wGauss_le_one hlam (Real.log (u / (n : ℝ)))
              have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
              nlinarith
        _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 8 = 5), ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hgt_x : ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
          (if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0) ≤
        (685 / 100000 : ℝ) * x := by
      have hdrop : ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
            (if n % 8 = 5 then ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) else 0) ≤
          ∑ n ∈ (Finset.range M).filter (fun n : ℕ => x < (n : ℝ)),
            ArithmeticFunction.vonMangoldt n * wGauss lam (Real.log (u / (n : ℝ))) :=
        Finset.sum_le_sum fun n _ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (wGauss_nonneg hlam _)
      have hx_ge1 : (1 : ℝ) ≤ x := by linarith
      have htail_x := sum_vonMangoldt_wGauss_tail_le hlam (show (0 : ℝ) < 18 / 25 by norm_num)
        (show (18 / 25 : ℝ) < 1 by norm_num) hx_ge1 hz_pos M
      exact le_trans hdrop (le_trans htail_x hoverx_const)
    linarith
  -- Step C: Subtract prime powers and divide by Real.log x!
  have hfl_ge1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  have hpp : psi5 ⌊x⌋₊ - theta5 ⌊x⌋₊ ≤ (358 / 100000 : ℝ) * x := by
    have h1 := psi5_sub_theta5_le ⌊x⌋₊ hfl_ge1
    have h2 : (⌊x⌋₊ : ℝ) ^ ((1 : ℝ) / 3) * Real.log (⌊x⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 3) * Real.log x :=
      mul_le_mul (Real.rpow_le_rpow hfl_pos.le hfl_le (by norm_num))
        (Real.log_le_log hfl_pos hfl_le) (Real.log_nonneg (by exact_mod_cast hfl_ge1)) (Real.rpow_nonneg hx0.le _)
    exact le_trans h1 (le_trans h2 (rpow_1_3_mul_log_le (by linarith)))
  have htheta_ge : (164 / 1000 : ℝ) * x ≤ theta5 ⌊x⌋₊ := by linarith
  have htheta_le : theta5 ⌊x⌋₊ ≤
      (((Finset.range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ) * Real.log x := by
    unfold theta5
    have hset : (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 5) =
        (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · intro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
      · intro ⟨h1, hp⟩; exact ⟨⟨hp.1.pos, by omega⟩, hp⟩
    rw [hset]
    calc ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log x := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
          have hp_le : (p : ℝ) ≤ x := le_trans (by exact_mod_cast (show p ≤ ⌊x⌋₊ by omega)) hfl_le
          exact Real.log_le_log hp_pos hp_le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hlog_pos]
  linarith

end Contour

private lemma derived_L_props {L : Fin 4 → ℂ → ℂ} {g : ℂ → ℂ}
    (hdiff : ∀ (k : Fin 4) (z : ℂ), 0 < z.re →
      DifferentiableAt ℂ (if k = 0 then g else L k) z ∧
      (if k = 0 then g else L k) (conj z) = conj ((if k = 0 then g else L k) z))
    (hg_eq : ∀ z : ℂ, 0 < z.re → z ≠ 1 → g z = (z - 1) / (z + 1) * L 0 z) :
    (∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ g s) ∧
    (∀ {k : Fin 4}, k ≠ 0 → ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ (L k) s) ∧
    (∀ {s : ℂ}, 0 < s.re → s ≠ 1 → DifferentiableAt ℂ (L 0) s) ∧
    (∀ (k : Fin 4) {s : ℂ}, 0 < s.re → s ≠ 1 → L k (conj s) = conj (L k s)) ∧
    (∀ (k : Fin 4) {s : ℂ}, 0 < s.re → s ≠ 1 → deriv (L k) (conj s) = conj (deriv (L k) s)) ∧
    (∀ {s : ℂ}, 0 < s.re → s ≠ 1 → g s ≠ 0 → deriv (L 0) s / L 0 s = deriv g s / g s - 2 / (s ^ 2 - 1)) := by
  have hg_d : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ g s := fun {s} hs => by
    simpa using (hdiff 0 s hs).1
  have hLk_d : ∀ {k : Fin 4}, k ≠ 0 → ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ (L k) s := fun {k} hk {s} hs => by
    simpa [hk] using (hdiff k s hs).1
  have hL0_eq : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → L 0 s = ((s + 1) / (s - 1)) * g s := fun {s} hs hs1 => by
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hsp1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    rw [hg_eq s hs hs1]; field_simp [hsm1, hsp1]
  have hL0_d : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → DifferentiableAt ℂ (L 0) s := fun {s} hs hs1 => by
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
    have hev : L 0 =ᶠ[nhds s] fun z : ℂ => ((z + 1) / (z - 1)) * g z := by
      filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with z hz
      exact hL0_eq hz.1 hz.2
    have hd : DifferentiableAt ℂ (fun z : ℂ => ((z + 1) / (z - 1)) * g z) s :=
      (((differentiableAt_id.add (differentiableAt_const (1 : ℂ))).div
        (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))) (sub_ne_zero.mpr hs1)).mul (hg_d hs))
    exact hd.congr_of_eventuallyEq hev
  have hL_conj : ∀ (k : Fin 4) {s : ℂ}, 0 < s.re → s ≠ 1 → L k (conj s) = conj (L k s) := fun k {s} hs hs1 => by
    by_cases hk : k = 0
    · subst hk
      have hs' : 0 < (conj s).re := by simpa using hs
      have hs1' : conj s ≠ 1 := fun h => hs1 (by have := congrArg (starRingEnd ℂ) h; simpa using this)
      have hgc : g (conj s) = conj (g s) := by simpa using (hdiff 0 s hs).2
      rw [hL0_eq hs' hs1', hL0_eq hs hs1, hgc]
      simp only [map_mul, map_div₀, map_add, map_sub, map_one]
    · simpa [hk] using (hdiff k s hs).2
  have hdL_conj : ∀ (k : Fin 4) {s : ℂ}, 0 < s.re → s ≠ 1 → deriv (L k) (conj s) = conj (deriv (L k) s) := by
    intro k s hs hs1
    have hd : DifferentiableAt ℂ (L k) s := by
      by_cases hk : k = 0
      · subst hk; exact hL0_d hs hs1
      · exact hLk_d hk hs
    have h1 : HasDerivAt (L k) (deriv (L k) s) s := hd.hasDerivAt
    have hs' : 0 < (conj s).re := by simpa using hs
    have hs1' : conj s ≠ 1 := fun h => hs1 (by have := congrArg (starRingEnd ℂ) h; simpa using this)
    have hlim : Filter.Tendsto (fun h : ℂ => (L k (conj s + h) - L k (conj s)) / h)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (conj (deriv (L k) s))) := by
      have h0 := hasDerivAt_iff_tendsto_slope_zero.mp h1
      have hconj_t : Filter.Tendsto (fun h : ℂ => conj h) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with h hh
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh ⊢
          intro hc; apply hh; have := congrArg (starRingEnd ℂ) hc; simpa using this
      have hcomp := (Complex.conjCLE.continuous.continuousAt.tendsto.comp (h0.comp hconj_t))
      refine hcomp.congr' ?_
      have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
      have hnhds : {h : ℂ | 0 < (conj s + h).re ∧ conj s + h ≠ 1} ∈ nhds (0 : ℂ) :=
        (hopen.preimage (continuous_const.add continuous_id)).mem_nhds ⟨by simpa using hs', by simpa using hs1'⟩
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with h hh _
      have hh_re : 0 < (s + conj h).re := by simpa using hh.1
      have hh1 : s + conj h ≠ 1 := fun heq => hh.2 (by have := congrArg (starRingEnd ℂ) heq; simpa using this)
      dsimp [Function.comp_def]
      rw [show conj s + h = conj (s + conj h) by simp, hL_conj k hh_re hh1, hL_conj k hs hs1]
      simp [div_eq_inv_mul]
    exact (hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa [smul_eq_mul, div_eq_inv_mul] using hlim)).deriv
  have hdiv : ∀ {s : ℂ}, 0 < s.re → s ≠ 1 → g s ≠ 0 → deriv (L 0) s / L 0 s = deriv g s / g s - 2 / (s ^ 2 - 1) := by
    intro s hs hs1 hg0
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hsp1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
    have hev : L 0 =ᶠ[nhds s] fun z : ℂ => ((z + 1) / (z - 1)) * g z := by
      filter_upwards [hopen.mem_nhds ⟨hs, hs1⟩] with z hz
      exact hL0_eq hz.1 hz.2
    have hq : HasDerivAt (fun z : ℂ => (z + 1) / (z - 1)) (-(2 : ℂ) / (s - 1) ^ 2) s := by
      have h1 : HasDerivAt (fun z : ℂ => z + 1) 1 s := by simpa using (hasDerivAt_id s).add_const (1 : ℂ)
      have h2 : HasDerivAt (fun z : ℂ => z - 1) 1 s := by simpa using (hasDerivAt_id s).sub_const (1 : ℂ)
      exact (h1.div h2 hsm1).congr_deriv (by ring)
    have hd : HasDerivAt (L 0) ((-(2 : ℂ) / (s - 1) ^ 2) * g s + ((s + 1) / (s - 1)) * deriv g s) s :=
      (hq.mul (hg_d hs).hasDerivAt).congr_of_eventuallyEq hev
    rw [hd.deriv, hL0_eq hs hs1]
    have hsq : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
    rw [hsq]; field_simp [hsm1, hsp1, hg0]; ring
  exact ⟨hg_d, hLk_d, hL0_d, hL_conj, hdL_conj, hdiv⟩

private lemma sum_inv_odd_sq_26 :
    (1224 / 1000 : ℝ) ≤ ∑ j ∈ Finset.range 26, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
  norm_num [Finset.sum_range_succ]

private lemma excluded_pairs_26 :
    ∑ j ∈ Finset.range 26,
      ((Finset.range 52).filter fun p => p.Prime ∧ p % 8 = 5 ∧ p ∣ (2 * j + 1)).card = 9 := by
  decide

private lemma prime_mul_odd_sq_inj {p1 p2 m1 m2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (h1 : ¬ p1 ∣ m1) (h2 : ¬ p2 ∣ m2) (heq : p1 * m1 ^ 2 = p2 * m2 ^ 2) :
    p1 = p2 ∧ m1 = m2 := by
  have hfac := congrArg (fun n => n.factorization p1) heq
  rw [Nat.factorization_mul hp1.ne_zero (pow_ne_zero 2 hm1.ne'),
      Nat.factorization_mul hp2.ne_zero (pow_ne_zero 2 hm2.ne'),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      hp1.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd h1, mul_zero, add_zero] at hfac
  have hp_eq : p1 = p2 := by
    by_contra hne
    have h0 : p2.factorization p1 = 0 := by
      rw [hp2.factorization, Finsupp.single_eq_of_ne hne]
    rw [h0, zero_add] at hfac
    omega
  subst hp_eq
  have hsq : m1 ^ 2 = m2 ^ 2 := Nat.eq_of_mul_eq_mul_left hp1.pos heq
  exact ⟨rfl, (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) hsq⟩

private lemma card_filter_split (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    A.card = (A.filter fun p => ¬ P p).card + (A.filter P).card := by
  have hdisj : Disjoint (A.filter fun p => ¬ P p) (A.filter P) :=
    Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma div_log_ge_16000 {y : ℝ} (hy : 200000 ≤ y) : (16000 : ℝ) ≤ y / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have ht1 : (1 : ℝ) ≤ y / 200000 := by linarith
  have hlog_split : Real.log y = Real.log 200000 + Real.log (y / 200000) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hlog_t : Real.log (y / 200000) ≤ y / 200000 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_ub : Real.log y ≤ (1221 / 100 : ℝ) * (y / 200000) := by
    have h200 := log_200000_le
    nlinarith
  rw [le_div_iff₀ hlog_pos]
  nlinarith

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1.H1 := by
  intro h1 h2 h3 h4
  dsimp only [H2] at h2
  rcases h2 with ⟨L, g, hP, hF_tsum⟩
  dsimp only [H3] at h3
  have hcert := h3 L g hP
  rcases hcert with ⟨h_zf_raw, h_vert_raw, h_top_raw⟩
  dsimp only [H4] at h4
  rcases h4 with ⟨hcrit, hpsi_cheb, hpsi5_sub, hw_mellin, hw_tail, hrect_inv⟩
  have hder := derived_L_props hP.1 hP.2.1
  rcases hder with ⟨hg_d, hLk_d, hL0_d, hL_conj, hdL_conj, hdiv0⟩
  have h_zf : (∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60, g z ≠ 0) ∧
      (∀ k : Fin 4, k ≠ 0 → ∀ z ∈ Set.Icc (13 / 20 : ℝ) 2 ×ℂ Set.Icc (-60 : ℝ) 60, L k z ≠ 0) :=
    ⟨fun z hz => by simpa using h_zf_raw 0 z hz, fun k hk z hz => by simpa [hk] using h_zf_raw k z hz⟩
  intro y hy1
  by_cases hbig : Real.exp (10 ^ 9 : ℝ) ≤ y
  · have hpnt := h1 y hbig
    have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have h15 : y / (5 * Real.log y) ≤ 0.85 * y / (4 * Real.log y) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine le_trans (le_trans h15 hpnt) ?_
    exact_mod_cast Finset.card_le_card (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have hndvd : ¬ p ∣ 1 := fun hd => hp.2.1.ne_one (Nat.dvd_one.mp hd)
      simpa using hcrit p 1 hp.2.1 hp.2.2 odd_one hndvd)
  · have hy_ub : y ≤ Real.exp (10 ^ 9 : ℝ) := le_of_not_ge hbig
    have hy200 : 200000 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hpi5_mid : ∀ x : ℝ, 3840000 ≤ x → x ≤ Real.exp (10 ^ 9 : ℝ) →
        (164 / 1000 : ℝ) * x / Real.log x ≤
          (((Finset.range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ) := by
      intro x hx1 hx2
      let _inst : ContourEnv :=
        { psi_le_cheb := hpsi_cheb,
           psi5_sub_theta5_le := hpsi5_sub,
           wGauss_mellin_eq := fun {lam c a} hl hc ha => by simpa [wGauss] using hw_mellin lam c a hl hc ha,
           sum_vonMangoldt_wGauss_tail_le := fun {lam α x'} hl hα0 hα1 hx' hz M => by
             simpa [wGauss] using hw_tail lam α x' hl hα0 hα1 hx' hz M,
           rectIntegral_inv_sub := fun {a b c d z0} ha hb hc hd => by
             simpa [rectIntegral] using hrect_inv a b c d z0 ha hb hc hd,
           L_func := L,
           g0_func := g,
           g0_func_differentiableAt := fun {s} hs => hg_d hs,
           L_func_differentiableAt := fun {k} hk {s} hs => hLk_d hk hs,
           L_func0_differentiableAt := fun {s} hs hs1 => hL0_d hs hs1,
           g0_func_eq := fun {s} hs hs1 => hP.2.1 s hs hs1,
           L_func_conj := fun k {s} hs hs1 => hL_conj k hs hs1,
           deriv_L_func_conj := fun k {s} hs hs1 => hdL_conj k hs hs1,
           deriv_L_func0_div_eq := fun {s} hs hs1 hg0 => hdiv0 hs hs1 hg0,
           F_logderiv_eq_tsum_raw := fun {s} hs => hF_tsum s hs }
      exact pi5_large_range_of_certs h_zf h_vert_raw h_top_raw x hx1 hx2
    let T : Finset ℕ := (Finset.range (⌊y⌋₊ + 1)).filter fun n =>
      PowerSeries.coeff n ((X * pentagonalSeries (ZMod 2) ^ 24) ^ 5) ≠ 0
    let S (j : ℕ) : Finset ℕ :=
      (Finset.range (⌊y / ((2 * j + 1 : ℕ) : ℝ) ^ 2⌋₊ + 1)).filter fun p =>
        p.Prime ∧ p % 8 = 5 ∧ ¬ p ∣ (2 * j + 1)
    let phi : (Σ _j : ℕ, ℕ) → ℕ := fun x => x.2 * (2 * x.1 + 1) ^ 2
    have hcard_sigma : ((Finset.range 26).sigma S).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn phi ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, S, Finset.mem_filter] at hx
        rcases hx with ⟨hj, hp_lt, hp_prime, hp8, hndvd⟩
        simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_range, phi]
        refine ⟨?_, hcrit x.2 (2 * x.1 + 1) hp_prime hp8 ⟨x.1, rfl⟩ hndvd⟩
        have hm2_pos : (0 : ℝ) < ((2 * x.1 + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hp_le : (x.2 : ℝ) ≤ y / ((2 * x.1 + 1 : ℕ) : ℝ) ^ 2 :=
          le_trans (by exact_mod_cast (show x.2 ≤ ⌊y / ((2 * x.1 + 1 : ℕ) : ℝ) ^ 2⌋₊ by omega))
            (Nat.floor_le (by positivity))
        have hmul_le : ((x.2 * (2 * x.1 + 1) ^ 2 : ℕ) : ℝ) ≤ y := by
          rw [Nat.cast_mul, Nat.cast_pow]
          have htmp := mul_le_mul_of_nonneg_right hp_le hm2_pos.le
          rwa [div_mul_cancel₀ _ hm2_pos.ne'] at htmp
        have hfl : x.2 * (2 * x.1 + 1) ^ 2 ≤ ⌊y⌋₊ := Nat.le_floor hmul_le
        omega
      · intro x1 hx1 x2 hx2 hEq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, S, Finset.mem_filter] at hx1 hx2
        have ⟨hp_eq, hm_eq⟩ := prime_mul_odd_sq_inj hx1.2.2.1 hx2.2.2.1 (by omega) (by omega)
          hx1.2.2.2.2 hx2.2.2.2.2 hEq
        have hj_eq : x1.1 = x2.1 := by omega
        cases x1; cases x2; simp only at hj_eq hp_eq; subst hj_eq; subst hp_eq; rfl
    rw [Finset.card_sigma] at hcard_sigma
    have hcard_R : (∑ j ∈ Finset.range 26, ((S j).card : ℝ)) ≤ (T.card : ℝ) := by
      have htmp : ((∑ j ∈ Finset.range 26, (S j).card : ℕ) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard_sigma
      rwa [Nat.cast_sum] at htmp
    have hSj_lb : ∀ j ∈ Finset.range 26,
        (164 / 1000 : ℝ) * (y / ((2 * j + 1 : ℕ) : ℝ) ^ 2) / Real.log y -
          (((Finset.range 52).filter fun p => p.Prime ∧ p % 8 = 5 ∧ p ∣ (2 * j + 1)).card : ℝ) ≤
        ((S j).card : ℝ) := by
      intro j hj
      have hj26 : j < 26 := Finset.mem_range.mp hj
      set m : ℕ := 2 * j + 1
      have hm_le51 : m ≤ 51 := by dsimp [m]; omega
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
      have hm2_le : ((m : ℝ) ^ 2) ≤ 2601 := by
        have : (m : ℝ) ≤ 51 := by exact_mod_cast hm_le51
        nlinarith
      have hm2_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      set x : ℝ := y / (m : ℝ) ^ 2
      have hx384 : 3840000 ≤ x := by
        dsimp [x]; rw [le_div_iff₀ (by positivity)]; nlinarith
      have hx_le_y : x ≤ y := div_le_self hy0.le hm2_ge1
      have hx_ub : x ≤ Real.exp (10 ^ 9 : ℝ) := le_trans hx_le_y hy_ub
      have hlog_x_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hx_le_y
      have hpi_x := hpi5_mid x hx384 hx_ub
      have hmono_log : (164 / 1000 : ℝ) * x / Real.log y ≤ (164 / 1000 : ℝ) * x / Real.log x :=
        div_le_div_of_nonneg_left (by positivity) hlog_x_pos hlog_le
      let All := (Finset.range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5
      let Bad := All.filter fun p => p ∣ m
      have hS_eq : All.filter (fun p => ¬ p ∣ m) = S j := by
        ext p; simp only [All, S, Finset.mem_filter, m, x]
        exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
      have hpart : All.card = (S j).card + Bad.card := by
        rw [← hS_eq]; exact card_filter_split All (fun p => p ∣ m)
      have hBad_sub : Bad ⊆ (Finset.range 52).filter fun p => p.Prime ∧ p % 8 = 5 ∧ p ∣ m := by
        intro p hp
        simp only [Bad, All, Finset.mem_filter, Finset.mem_range] at hp ⊢
        have hp_le_m : p ≤ m := Nat.le_of_dvd (by dsimp [m]; omega) hp.2
        exact ⟨by omega, hp.1.2.1, hp.1.2.2, hp.2⟩
      have hBad_le : (Bad.card : ℝ) ≤ (((Finset.range 52).filter fun p => p.Prime ∧ p % 8 = 5 ∧ p ∣ m).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hBad_sub
      have hpartR : (All.card : ℝ) = ((S j).card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hpart
      linarith
    have hsum_lb := Finset.sum_le_sum hSj_lb
    rw [Finset.sum_sub_distrib] at hsum_lb
    have hbad_sum : (∑ j ∈ Finset.range 26,
        (((Finset.range 52).filter fun p => p.Prime ∧ p % 8 = 5 ∧ p ∣ (2 * j + 1)).card : ℝ)) = 9 := by
      have h1 : ((∑ j ∈ Finset.range 26,
          ((Finset.range 52).filter fun p => p.Prime ∧ p % 8 = 5 ∧ p ∣ (2 * j + 1)).card : ℕ) : ℝ) = ((9 : ℕ) : ℝ) := by
        exact_mod_cast excluded_pairs_26
      simpa [Nat.cast_sum] using h1
    have hmain_sum : (∑ j ∈ Finset.range 26, (164 / 1000 : ℝ) * (y / ((2 * j + 1 : ℕ) : ℝ) ^ 2) / Real.log y) =
        ((164 / 1000 : ℝ) * (y / Real.log y)) * ∑ j ∈ Finset.range 26, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hbad_sum, hmain_sum] at hsum_lb
    have hsum_odd := sum_inv_odd_sq_26
    have hylog_ge := div_log_ge_16000 hy200
    have hylog_nn : 0 ≤ (164 / 1000 : ℝ) * (y / Real.log y) := by positivity
    have hprod_ge : ((164 / 1000 : ℝ) * (y / Real.log y)) * (1224 / 1000 : ℝ) ≤
        ((164 / 1000 : ℝ) * (y / Real.log y)) * ∑ j ∈ Finset.range 26, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_odd hylog_nn
    have hdiv5 : y / (5 * Real.log y) = (1 / 5 : ℝ) * (y / Real.log y) := by ring
    rw [hdiv5]
    change (1 / 5 : ℝ) * (y / Real.log y) ≤ (T.card : ℝ)
    linarith [hcard_R, hsum_lb, hprod_ge, hylog_ge]

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H1_R1_H1_R1
