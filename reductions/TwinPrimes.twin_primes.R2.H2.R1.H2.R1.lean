import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic

-- Reduction TwinPrimes.twin_primes.R2.H2.R1.H2.R1 of step TwinPrimes.twin_primes.R2.H2.R1.H2
-- Credit: @francescog91

/-!
Separate the ordered triple-prime count, the sieve for primality of the shift by two,
and the passage from a counting bound to a logarithmically weighted bound.

The prime number theorem suggests the volume integral with exponent coordinates
`u ∈ [1/10, 1/5]` and `v ∈ [2/5, (1-u)/2]` and integrand `1/(u*v*(1-u-v))`.
Integrating in `v` and using `log(1+t) ≤ t - (2/5)*t^2` on `[0,1/4]`
bounds the integral by `1/4 + (2/5)*log 2 - (18/5)*log(9/8) < 13/125`.

The switched sieve is on the ordered prime products minus two.
Wu, Chen's double sieve (Acta Arithmetica 114, 2004), lemmas 2.2 and 2.9,
gives the linear sieve and the level `4/7 - ε` for well-factorable sums of prime products.
The upper coefficient from this level is `7*C₂` in the limit, with
`C₂ ≤ (3/4)*(15/16)*(35/36) = 175/256`. The bound `1199/250` allows for
the moving product cutoffs and for taking the sieve level below `4/7`.
The two numerical allowances give a counting coefficient below `499/1000`.
-/

open Filter Finset MeasureTheory Real
open scoped Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H2_R1

/-- Abel summation transfers an eventual counting bound with room in the coefficient. -/
private theorem oma_count_to_loglog (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {c c' : ℝ} (hc : 0 ≤ c) (hcc' : c < c')
    (hcount : ∀ᶠ X : ℝ in atTop,
      (∑ n ∈ Icc 0 ⌊X⌋₊, a n) ≤ c * X / (log X)^2) :
    ∀ᶠ X : ℝ in atTop,
      (∑ n ∈ Icc 0 ⌊X⌋₊, log (n : ℝ) / n * a n) ≤ c' * log (log X) := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hcount
  let A : ℝ := max Y (exp 1)
  have hYA : Y ≤ A := le_max_left ..
  have heA : exp 1 ≤ A := le_max_right ..
  have he : 1 < exp (1 : ℝ) := by simp
  have hA : 1 < A := he.trans_le heA
  let f : ℝ → ℝ := fun x => log x / x
  let S : ℝ → ℝ := fun x => ∑ n ∈ Icc 0 ⌊x⌋₊, a n
  let w : ℝ → ℝ := fun x => x⁻¹ / log x
  have hder {x : ℝ} (hx : 0 < x) : HasDerivAt f ((1 - log x) / x^2) x := by
    simpa only [id_eq, mul_one, inv_mul_cancel₀ hx.ne'] using
      (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id x) hx.ne'
  have hlarge : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  let K : ℝ := (∑ n ∈ Icc 0 ⌊A⌋₊, f n * a n) + c - c * log (log A)
  filter_upwards [eventually_ge_atTop A,
    hlarge.eventually_ge_atTop (K / (c' - c))] with X hAX hK
  have hlog {t : ℝ} (ht : A ≤ t) : 1 ≤ log t := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (heA.trans ht)
  have hpos {t : ℝ} (ht : A ≤ t) : 0 < t := zero_lt_one.trans (hA.trans_le ht)
  have hcount' {t : ℝ} (ht : A ≤ t) : S t ≤ c * t / (log t)^2 := hY _ (hYA.trans ht)
  have hS {t : ℝ} : 0 ≤ S t := sum_nonneg fun n _ => ha n
  have hd : ∀ t ∈ Set.Icc A X, DifferentiableAt ℝ f t :=
    fun _ ht => (hder (hpos ht.1)).differentiableAt
  have hdcont : ContinuousOn (deriv f) (Set.Icc A X) := by
    have hcont : ContinuousOn (fun t : ℝ => (1 - log t) / t^2) (Set.Icc A X) :=
      (continuousOn_const.sub (continuousOn_id.log fun t ht => (hpos ht.1).ne')).div
        (continuousOn_id.pow 2) fun t ht => pow_ne_zero _ (hpos ht.1).ne'
    exact hcont.congr fun t ht => (hder (hpos ht.1)).deriv
  have hdi : IntegrableOn (deriv f) (Set.Icc A X) := hdcont.integrableOn_Icc
  have hAB :
      ∑ n ∈ Ioc ⌊A⌋₊ ⌊X⌋₊, f n * a n =
        f X * S X - f A * S A - ∫ t in Set.Ioc A X, deriv f t * S t :=
    sum_mul_eq_sub_sub_integral_mul a (zero_lt_one.trans hA).le hAX hd hdi
  have hprefix : ∑ n ∈ Icc 0 ⌊X⌋₊, f n * a n =
      (∑ n ∈ Icc 0 ⌊A⌋₊, f n * a n) + ∑ n ∈ Ioc ⌊A⌋₊ ⌊X⌋₊, f n * a n := by
    have hdis : Disjoint (Icc 0 ⌊A⌋₊) (Ioc ⌊A⌋₊ ⌊X⌋₊) := by
      rw [Finset.disjoint_left]
      intro n hn hm
      exact (not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hm).1
    rw [← Finset.sum_union hdis]
    congr 1
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    have := Nat.floor_le_floor hAX
    omega
  have hboundary : f X * S X ≤ c := by
    have hX : 0 < X := hpos hAX
    have hlogX : 0 < log X := zero_lt_one.trans_le (hlog hAX)
    have hfX : 0 ≤ f X := div_nonneg hlogX.le hX.le
    calc
      f X * S X ≤ f X * (c * X / (log X)^2) := mul_le_mul_of_nonneg_left (hcount' hAX) hfX
      _ = c / log X := by dsimp [f]; field_simp
      _ ≤ c := (div_le_iff₀ hlogX).2 (by nlinarith [hlog hAX])
  have hleft : 0 ≤ f A * S A :=
    mul_nonneg (div_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hlog le_rfl)) (hpos le_rfl).le) hS
  have hint : ∫ t in Set.Ioc A X, -(deriv f t * S t) ≤
      ∫ t in Set.Ioc A X, c * w t := by
    apply setIntegral_mono_on
    · exact ((integrableOn_mul_sum_Icc a (hpos le_rfl).le hdi).mono_set Set.Ioc_subset_Icc_self).neg
    · have hcont : ContinuousOn (fun t => c * w t) (Set.Icc A X) := by
        apply continuousOn_const.mul
        exact (continuousOn_id.inv₀ (fun t ht => (hpos ht.1).ne')).div
          (continuousOn_id.log fun t ht => (hpos ht.1).ne')
          fun t ht => (zero_lt_one.trans_le (hlog ht.1)).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact measurableSet_Ioc
    · intro t ht
      rw [(hder (hpos ht.1.le)).deriv, ← neg_mul, ← neg_div, neg_sub]
      have hlt : 0 < log t := zero_lt_one.trans_le (hlog ht.1.le)
      have ht' : 0 < t := hpos ht.1.le
      have htn : 0 ≤ (log t - 1) / t ^ 2 := div_nonneg (sub_nonneg.mpr (hlog ht.1.le)) (sq_nonneg t)
      calc
        (log t - 1) / t ^ 2 * S t ≤ (log t - 1) / t ^ 2 * (c * t / (log t)^2) :=
          mul_le_mul_of_nonneg_left (hcount' ht.1.le) htn
        _ ≤ c * w t := by
          dsimp [w]
          have heq : c * (t⁻¹ / log t) - (log t - 1) / t ^ 2 * (c * t / (log t)^2) =
              c / (t * (log t)^2) := by field_simp; ring
          have hh : 0 ≤ c / (t * (log t)^2) := by positivity
          linarith
  have hright : (∫ t in Set.Ioc A X, c * w t) = c * (log (log X) - log (log A)) := by
    rw [← intervalIntegral.integral_of_le hAX, intervalIntegral.integral_const_mul]
    exact congrArg (c * ·) (integral_inv_div_log hA (hA.trans_le hAX))
  rw [integral_neg, hright] at hint
  rw [hprefix, hAB]
  have hK' := (div_le_iff₀ (sub_pos.mpr hcc')).mp hK
  dsimp [K] at hK'
  linarith

/-- Bound the count of eligible products, before testing the shift for primality. -/
def H1 : Prop :=
  ∀ᶠ X : ℝ in atTop,
    let U := (Icc 59049 ⌊X⌋₊).filter (fun p =>
      ∃ q₁ ∈ Icc 5 (p + 2), ∃ q₂ ∈ Icc (q₁ + 1) (p + 2),
        ∃ q₃ ∈ Icc q₂ (p + 2),
          q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ p + 2 = q₁ * q₂ * q₃ ∧
          p < q₁ ^ 10 ∧ q₁ ^ 5 ≤ p ^ 2 ∧ p ^ 2 < q₂ ^ 5)
    (U.card : ℝ) ≤ (13 / 125 : ℝ) * X / log X

/-- Bound the proportion of eligible products whose shift by two is prime. -/
def H2 : Prop :=
  ∀ᶠ X : ℝ in atTop,
    let eligible (p : ℕ) :=
      ∃ q₁ ∈ Icc 5 (p + 2), ∃ q₂ ∈ Icc (q₁ + 1) (p + 2),
        ∃ q₃ ∈ Icc q₂ (p + 2),
          q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ p + 2 = q₁ * q₂ * q₃ ∧
          p < q₁ ^ 10 ∧ q₁ ^ 5 ≤ p ^ 2 ∧ p ^ 2 < q₂ ^ 5
    let U := (Icc 59049 ⌊X⌋₊).filter eligible
    let T := U.filter (fun p => p.Prime ∧ p % 6 = 5)
    (T.card : ℝ) ≤ (1199 / 250 : ℝ) * (U.card : ℝ) / log X

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1.H2 := by
  classical
  intro hproducts hsieve
  let eligible (p : ℕ) : Prop :=
    ∃ q₁ ∈ Icc 5 (p + 2), ∃ q₂ ∈ Icc (q₁ + 1) (p + 2),
      ∃ q₃ ∈ Icc q₂ (p + 2),
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ p + 2 = q₁ * q₂ * q₃ ∧
        p < q₁ ^ 10 ∧ q₁ ^ 5 ≤ p ^ 2 ∧ p ^ 2 < q₂ ^ 5
  let good (p : ℕ) : Prop := p.Prime ∧ p % 6 = 5 ∧ eligible p
  let a (p : ℕ) : ℝ := if 59049 ≤ p ∧ good p then 1 else 0
  have ha (p : ℕ) : 0 ≤ a p := by
    by_cases hp : 59049 ≤ p ∧ good p <;> simp [a, hp]
  have hfilter (X : ℕ) : (Icc 0 X).filter (fun p => 59049 ≤ p ∧ good p) =
      (Icc 59049 X).filter good := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.zero_le, true_and]
    tauto
  have hcard (X : ℕ) : (∑ p ∈ Icc 0 X, a p) = ((Icc 59049 X).filter good).card := by
    rw [← hfilter, card_filter]
    simp only [a, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hweighted (X : ℕ) : (∑ p ∈ Icc 0 X, log (p : ℝ) / p * a p) =
      ∑ p ∈ (Icc 59049 X).filter good, log (p : ℝ) / p := by
    rw [← hfilter, sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : 59049 ≤ p ∧ good p <;> simp [a, hp]
  have hcount : ∀ᶠ X : ℝ in atTop, (∑ p ∈ Icc 0 ⌊X⌋₊, a p) ≤
      (499 / 1000 : ℝ) * X / (log X)^2 := by
    filter_upwards [hproducts, hsieve, eventually_ge_atTop (exp 1)] with X hU hT hX
    let U := (Icc 59049 ⌊X⌋₊).filter eligible
    let T := (Icc 59049 ⌊X⌋₊).filter good
    change (U.card : ℝ) ≤ (13 / 125 : ℝ) * X / log X at hU
    change ((U.filter (fun p => p.Prime ∧ p % 6 = 5)).card : ℝ) ≤
      (1199 / 250 : ℝ) * (U.card : ℝ) / log X at hT
    have hfilter_eq : U.filter (fun p => p.Prime ∧ p % 6 = 5) = T := by
      ext p
      simp only [U, T, mem_filter, good]
      exact ⟨fun ⟨⟨hp, hel⟩, hpr, hmod⟩ => ⟨hp, hpr, hmod, hel⟩,
        fun ⟨hp, hpr, hmod, hel⟩ => ⟨⟨hp, hel⟩, hpr, hmod⟩⟩
    rw [hfilter_eq] at hT
    have hXpos : 0 < X := (exp_pos _).trans_le hX
    have hlog : 0 < log X := log_pos ((by simp : (1 : ℝ) < exp 1).trans_le hX)
    rw [hcard]
    change (T.card : ℝ) ≤ _
    calc
      _ ≤ (1199 / 250 : ℝ) * (U.card : ℝ) / log X := hT
      _ ≤ (1199 / 250 : ℝ) * ((13 / 125 : ℝ) * X / log X) / log X := by gcongr
      _ = ((1199 / 250 : ℝ) * (13 / 125 : ℝ)) * X / (log X)^2 := by
        field_simp <;> ring
      _ ≤ (499 / 1000 : ℝ) * X / (log X)^2 := by gcongr <;> norm_num
  refine ⟨999 / 2000, by norm_num, ?_⟩
  have hreal := oma_count_to_loglog a ha (c := 499 / 1000) (c' := 999 / 2000)
    (by norm_num) (by norm_num) hcount
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hreal
  filter_upwards [hnat] with n hn
  simpa only [Nat.floor_natCast, hweighted] using hn

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H2_R1
