import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R2
import Mathlib
open ArithmeticFunction renaming moebius → 𝒣,prodPrimeFactors_apply → 𝒪,vonMangoldt → 𝒭,moebius_apply_of_squarefree → 𝓐,moebius_mul_coe_zeta → 𝓖,coe_mul_zeta_apply → 𝓘,prodPrimeFactors → 𝓙,one_apply_ne → 𝓡,zeta → 𝓪,pmul_apply → 𝔘,moebius_apply_one → 𝔙,isMultiplicative_moebius → 𝔚,cardDistinctFactors_apply → 𝔛,cardDistinctFactors → 𝔜,abs_moebius_le_one → 𝔝
open ArithmeticFunction.IsMultiplicative renaming prodPrimeFactors → 𝓅
open Complex renaming I → 𝓼,exp → 𝔰,digamma → 𝔱
open Filter renaming eventually_atTop → 𝓠
open Finset renaming Icc → 𝒦,sum_filter → 𝒾,mul_sum → 𝓁,range → 𝓉,Ioc → 𝓌,mem_filter → 𝓏,prod_le_prod_of_subset_of_one_le' → 𝓥,prod_le_prod' → 𝓦,prod_filter_mul_prod_filter_not → 𝓧,sum_congr → 𝓷,sum_comm → 𝓹,sum_mul → 𝓺,sum_div → 𝓻,sum_filter_of_ne → 𝓽,sum_sub_distrib → 𝔁,sum_range_succ → 𝔂,sum_product → 𝔅,sum_eq_zero → 𝔆,sum_subset → 𝔋,sum_bij → 𝔖,mem_coe → 𝔗,sum_ite_eq_of_mem' → 𝔲,sum_image → 𝔳,sum_filter_add_sum_filter_not → 𝔴,sum_fiberwise_of_maps_to → 𝔵,sum_eq_single → 𝔶,sum_comm' → 𝔷,sum_add_distrib → 𝔸,sum_Ico_add' → 𝔹,squarefree_prod_of_pairwise_isCoprime → 𝔺,single_le_sum → 𝔾,prod_primes_dvd → 𝔿,prod_filter_of_ne → 𝕀,prod_filter → 𝕁,prod_const → 𝕂,mem_Icc → 𝕃,filter_subset → 𝕄,card_le_card → 𝕅,add_sum_Ioc_eq_sum_Icc → 𝕆
open Nat renaming dvd_of_mem_divisors → 𝒞,Prime → 𝒠,prime_of_mem_primeFactors → 𝒡,divisors → 𝒢,mem_divisors → 𝒨,Coprime → 𝒬,dvd_of_mem_primeFactors → 𝒯,mul_div_cancel' → 𝒱,le_floor → 𝒶,floor_le → 𝒷,mul_div_cancel_left → 𝒹,prod_primeFactors_of_squarefree → 𝒼,prime_dvd_prime_iff_eq → 𝒽,lt_floor_add_one → 𝓀,pos_of_mem_divisors → 𝓄,pos_of_ne_zero → 𝓆,squarefree_mul_iff → 𝓇,one_le_iff_ne_zero → 𝓈,lt_ceil → 𝓊,zero_le → 𝓎,mem_primeFactors → 𝓓,cast_nonneg → 𝓔,primeFactors_prod → 𝓨,mul_le_mul_left → 𝓭,le_of_dvd → 𝓮,floor_le_of_le → 𝓱,eq_zero_or_pos → 𝓲,Ico_succ_right_eq_insert_Ico → 𝓸,eq_of_mul_eq_mul_left → 𝓿,coprime_prod_left_iff → 𝔀,le_div_iff_mul_le → 𝔄,sqrt → 𝔇,cast_le → 𝔈,primeFactors_mul → 𝔊,div_mul_le_self → 𝔏,add_sub_cancel → 𝔓,le_induction → 𝔟,le_floor_iff → 𝔡,gcd_eq_left → 𝔢,mul_le_mul → 𝔤,prime_two → 𝔧,factorial → 𝔨,ne_of_gt → 𝔩,cast_one → 𝔪,card_Icc → 𝔫,le_ceil → 𝔭,lcm_dvd → 𝔮
open Nat.Coprime renaming gcd_mul_right_cancel → 𝓩
open Nat.Prime renaming dvd_mul → 𝓗
open Real renaming log → 𝒜,exp → 𝒝,log_le_log → 𝒤,sqrt → 𝒥,exp_le_exp → 𝒧,log_pos → 𝒩,norm_eq_abs → 𝒰,exp_pos → 𝒲,log_le_sub_one_of_pos → 𝒳,rpow_le_rpow_of_exponent_le → 𝒴,add_one_le_exp → 𝒸,log_pow → 𝒺,exp_add → 𝒻,log_nonneg → 𝒿,rpow_nonneg → 𝓂,exp_log → 𝓋,one_le_rpow → 𝓑,rpow_def_of_pos → 𝓒,log_rpow → 𝓛,sqrt_nonneg → 𝓢,exp_sum → 𝓣,hasDerivAt_log → 𝓫,rpow_add → 𝓬,mul_self_sqrt → 𝓯,log_two_lt_d9 → 𝓰,log_ne_zero_of_pos_of_ne_one → 𝓳,log_mul → 𝓴,log_exp → 𝓵,sqrt_eq_rpow → 𝓶,log_sqrt → 𝓾,exp_neg → 𝔃,measurable_log → 𝔉,log_two_gt_d9 → 𝔍,exp_one_gt_d9 → 𝔎,sqrt_le_left → 𝔐,rpow_natCast → 𝔑,rpow_le_rpow → 𝔒,one_le_sqrt → 𝔔,exp_nat_mul → 𝔕,rpow_one → 𝔣,log_div → 𝔥,le_sqrt → 𝔦,zero_rpow → 𝕌,sum_le_exp_of_nonneg → 𝕍,sqrt_sq → 𝕎,sqrt_pos → 𝕏,sqrt_le_sqrt → 𝕐,sq_sqrt → 𝕑,rpow_two → 𝕒,rpow_sub → 𝕓,rpow_pos_of_pos → 𝕔,rpow_neg → 𝕕,rpow_mul → 𝕖,rpow_le_one_of_one_le_of_nonpos → 𝕗,pow_rpow_inv_natCast → 𝕘,one_sub_inv_le_log_of_pos → 𝕙,mul_rpow → 𝕚,log_zero → 𝕛,log_prod → 𝕝,log_inv → 𝕞,le_sqrt_of_sq_le → 𝕟,exp_bound' → 𝕠,cos → 𝕡
open Set renaming uIcc_of_le → 𝓃,mem_ofPred_eq → 𝓜,InjOn → 𝔞
open ZMod renaming natCast_eq_zero_iff → 𝓍,natCast_zmod_val → 𝕇,natCast_eq_natCast_iff → 𝕈,chineseRemainder → 𝕉,card → 𝕊


-- Step Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R2.H2: many primes q in (z/2, z] with q - 1 free of
-- prime factors above z^α (Erdős), for some α < 1.
-- Credit: @ennui2342. Pasted unchanged (quotation marks in comments replaced): Mertens' second theorem
-- LeanClassics.MertensSecond.sum_inv_prime_explicit (as staged for Erdos694.erdos_694.R1.H2.R1.H3.R1.H4, copied
-- from the merged proof proofs/Erdos50.erdos_50_singular.R1.H2.R1.H2.R1.H1.lean with its notices) and the
-- two-dimensional sieve Sieve2.sieve2 (as staged for Erdos694.erdos_694.R1.H2.R1.H3.R1.H3). New here: namespace
-- SmoothQ.

/-! Proof. Let `W` be the primes in `(z/2, z]`; an elementary Chebyshev bound (Erdős's central binomial
argument) gives `#W ≥ z/(10 log z)`. A prime `q ∈ W` with a prime `ℓ ∣ q - 1`, `ℓ > z^α`, is `q = mℓ + 1` with
`m` even and `m ≤ z^{1-α}`. For each such `m`, the two-dimensional sieve applied to `n (m n + 1)`, `n ≤ z/m`,
at level `w = z^{1/128}` (densities `1/p` for `p ∣ m`, `2/p` otherwise; remainders from the Chinese remainder
theorem) bounds the number of such `ℓ` by `O((z/m) (m/φ(m)) / log² z + z^{1/8} log¹² z)`. Summing with
`Σ_{m ≤ M} (m/φ(m))/m ≤ e⁴ (1 + log M)` gives `O((1 - α) z/log z + z/log² z + z^{5/8} log¹² z)`, which is at
most `3z/(40 log z)` once `1 - α` is small and `z` large. Hence at least `z/(40 log z) ≥ z^{(1+α)/2}` primes
remain. -/



/- The Mertens estimates and the logarithmic first moment below are adapted from @Ciphore’s merged proof of the singularity theorem. Original notices follow. -/
/-!
Adapted for the pinned Lean and Mathlib versions from the Apache-2.0 project
https://github.com/ChironTheCentaur/rh-lab-erdos50/tree/5f908e5325b283e6449a224a197a42a35c9458fb
Copyright 2026 Sky (ChironTheCentaur). Mathematical result due to Paul Erdős.
The bundled Zeta23 development is Copyright 2026 Anthropic, PBC, Apache-2.0.
Its Euler–Maclaurin and Mertens modules derive from PrimeNumberTheoremAnd
and Mathlib under Apache-2.0 with original notices below.
License: https://www.apache.org/licenses/LICENSE-2.0
-/
-- Zeta23.FromPNTPlus.EulerMaclaurin
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/- We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2


lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [𝒷 hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← 𝓃 hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [𝓃 hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (𝓃 hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, 𝔫, tsub_zero, nsmul_eq_mul, Nat.cast_add, 𝔪] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

-- Zeta23.FromPNTPlus.Mertens
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 10e1218932db7e2432aa5881d750acb819e91f19, file
PrimeNumberTheoremAnd/Mertens.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Original authors per that project's blueprint (Euler–Maclaurin and Mertens
sections drawn from Leo Goldmakher, 'A quick proof of Mertens' theorem',
https://web.williams.edu/Mathematics/lg5/mertens.pdf).

Declarations ported (source lines 1–371):
  Mertens.sum_Ioc_one_eq_sum_Ioc_zero, Mertens.sum_log_eq, Mertens.sum_log_le,
  Mertens.integral_log_le, Mertens.sum_log_ge, Mertens.sum_log_eq_log_factorial,
  Mertens.sum_log_eq_sum_mangoldt, Mertens.E₁Λ, Mertens.sum_mangoldt_div_eq,
  Mertens.E₁Λ.ge, Mertens.E₁Λ.le, Mertens.sum_mangoldt_div_eq_log,
  Mertens.E₁Λ.bounded'.

Local modifications:
  * the source's `section EulerMaclaurin` (B1 ... sum_eq_integral_add_integral_deriv)
    now lives in Zeta23/FromPNTPlus/EulerMaclaurin.lean (re-ported from upstream
    v4.32.2, where that section was split out of Mertens.lean into its own file),
    imported here;
  * dropped `import Architect` and all `@[blueprint ...]` attributes and
    `blueprint_comment` blocks (blueprint tooling we do not vendor); statement
    text retained as plain docstrings on the main theorems;
  * dropped three root-level helpers unused by the ported region (each is
    referenced only past our truncation point): Filter.EventuallyEq.iff_eventually,
    Real.inv_log_eq_o_one, Real.one_eq_o_log_log — nothing is injected into the
    Real or Filter namespaces by this file;
  * dropped a stray check command;
  * truncated after E₁Λ.bounded' (everything later — the unproved E₁Λ.bounded,
    the prime-form/second/third theorems — is not ported; nothing unproved enters);
  * added the closing `end Mertens`.
Modified 2026 by Anthropic PBC.
-/




namespace Mertens


open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

/-- For any `x ≥ 1`, `∑ n ≤ x, log n = x log x - ({x} - 1/2) log x - x + 1 + ∫ t in 1..x, ({t} - 1/2)/t`. -/
theorem sum_log_eq {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n =
      x * log x - (x - ⌊x⌋₊ - 1 / 2) * log x - x + 1 + ∫ t in 1..x, (t - ⌊t⌋₊ - 1 / 2) / t := by
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (𝒶 (by grind)) (by simp)]
  have : 1 = ⌊(1 : ℝ)⌋₊ := by simp
  nth_rw 1 [this]
  rw [sum_eq_integral_add_integral_deriv (by norm_num) hx (fun _ _ ↦ (by fun_prop (disch := grind)))]
  · simp only [log_one, B1, Nat.floor_one, 𝔪, sub_self, zero_sub,
    RCLike.ofReal_real_eq_id, id_eq, mul_neg, zero_mul, neg_zero, integral_log, mul_zero, sub_zero,
    deriv_log']
    ring_nf
    congr
    ext
    ring
  · simp only [deriv_log', 𝓃 hx]
    fun_prop (disch := grind)

/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≤ x log x`. -/
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (𝔡 (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact 𝒷 (by linarith)


lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≥ x log x - 2x`. -/
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← 𝔹]
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (𝒷 (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [𝓀 x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

/-- For any `x`, `∑ n ≤ x, log n = log ⌊x⌋!`. -/
theorem sum_log_eq_log_factorial (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n = log (Nat.floor x).factorial := by
    rw [←prod_Ico_id_eq_factorial, ←log_prod, prod_natCast]
    · congr
    intro x hx
    simp at hx ⊢; grind


/-- For any `x`, `∑ n ≤ x, log n = ∑ d ≤ x, Λ(d) ⌊x/d⌋`. -/
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

/-- The remainder term in Mertens' first theorem (von Mangoldt form): `E₁Λ x = ∑ d ≤ x, Λ(d)/d - log x`. -/
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

/-- For any `x ≥ 1`, `E₁Λ x ≥ -2`. -/
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [𝓁]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact 𝒷 <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring


/-- For any `x ≥ 1`, `E₁Λ x ≤ log 4 + 4`. -/
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [𝓁]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact 𝓀 _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [𝔸, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

/-- Mertens' first theorem (von Mangoldt form): for `x ≥ 1`, `|∑ d ≤ x, Λ(d)/d - log x| ≤ log 4 + 4`. -/
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩

end Mertens
end

-- Zeta23.Defs
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs.lean — fixed data of the paper.

Reference text: the paper 'More than two thirds of the zeros of the Riemann zeta function lie on
the critical line'. Bracketed labels [eq:foo] below are the paper's own labels.

Design (ζ-free abstract layer): nothing in this file mentions
riemannZeta. The zeros enter only through the abstract structure ZeroConfig
('every locally finite multiset of points in the strip 0<β<1 that is invariant under ρ ↦ 1−ρ̄',
paper end of §4). Only Zeta23/Statement.lean instantiates ZeroConfig from Mathlib's ζ.
-/

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## 0. Fourier convention dictionary  [Notation], [subsec:weil]

Paper: 'Fourier transforms are f̂(τ) := ∫_ℝ f(u) e^{iτu} du, so that ∫ f ḡ = (1/2π) ∫ f̂ conj(ĝ)
and (f∗g)^ = f̂ ĝ.'  and  'For f ∈ C_c²(ℝ) put h_f(z) := f̂(z) = ∫ f(u) e^{izu} du, an entire
function'.  Mathlib's Real.fourierIntegral 𝓕 is ∫ f(v) e^{−2πi v ξ} dv, so for real τ:
    paperFT f τ = 𝓕 f (−τ / (2π)).
All paper-side statements use paperFT; conversion to 𝓕 happens only inside proofs. -/

/-- Paper Fourier transform / h_f :  paperFT f z = ∫ u, f u * exp (I * z * u)  for complex z
([Notation]; [subsec:weil] 'h_f(z) := f̂(z) = ∫ f(u)e^{izu} du'). -/
def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * 𝔰 (𝓼 * z * (u : ℂ))

/- ## 1. Scalars depending on T only  [Notation], [eq:RvM], [eq:Fdef] -/

/-- l := log(T/2π)  [Notation]. -/
def l (T : ℝ) : ℝ := 𝒜 (T / (2 * Real.pi))

/-- ℓ₁ := l + 2 log 2 − 1, 'so that N(T,2T) = Tℓ₁/2π + O(l)'  [Notation]. -/
def ell1 (T : ℝ) : ℝ := l T + 2 * 𝒜 2 - 1

/-- D₀ := T^{1/2}  [eq:D0]. -/
def D0 (T : ℝ) : ℝ := 𝒥 T

/- ## 2. The densities μ, Π_X, P_X, ν_X  [eq:mudef]–[eq:nudef]

Paper, verbatim: 'Define, for τ ∈ ℝ and X = e^L > 1, s := 1/2 + iτ,
  μ(τ)   := (1/2π) Re Γ'/Γ(1/4 + iτ/2) − (log π)/(2π),                      [eq:mudef]
  Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π) Re (X^s − 1)/s,                           [eq:Pidef]
  P_X(τ) := −(1/π) Σ_{n≤X} Λ(n)/√n · cos(τ log n),                           [eq:Pdef]
  ν_X    := μ + Π_X + P_X.'                                                   [eq:nudef]
-/

/-- μ(τ) := (1/2π)·Re (Γ'/Γ)(1/4 + iτ/2) − log π /(2π)   [eq:mudef].
Complex.digamma = logDeriv Gamma = Γ'/Γ (Mathlib Gamma/Digamma.lean). -/
def mu (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (𝔱 (1 / 4 + 𝓼 * τ / 2)).re
    - 𝒜 Real.pi / (2 * Real.pi)

/-- Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π)·Re((X^s − 1)/s),  s = 1/2 + iτ  [eq:Pidef]
('the terms h_k(±i/2) coming from the pole of ζ … rewritten as the density Π_X'). -/
def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2 + 𝓼 * τ
  1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re

/-- P_X(τ) := −(1/π) Σ_{n ≤ X} Λ(n) n^{−1/2} cos(τ log n)  [eq:Pdef]. Sum over n ∈ Finset.Ioc 0 ⌊X⌋₊
(same indexing as Mathlib's Chebyshev.psi; Λ vanishes off prime powers; the n = 1 term is 0). -/
def PX (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ n ∈ 𝓌 0 ⌊X⌋₊, (Λ n) / 𝒥 n * 𝕡 (τ * 𝒜 n)

/-- ν_X := μ + Π_X + P_X  [eq:nudef]. -/
def nuX (X : ℝ) (τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ

/- ## 3. Abstract zero configurations  [Results], [subsec:weil], §4 closing paragraph -/

/-- γ_ρ := (ρ − 1/2)/i = γ − i(β − 1/2), 'so that ρ = 1/2 + iγ_ρ, |Im γ_ρ| < 1/2, and γ_ρ ∈ ℝ iff
β = 1/2'  [Notation]. -/
def gammaOf (ρ : ℂ) : ℂ := (ρ - 1 / 2) / 𝓼

/-- The reflection ρ ↦ 1 − ρ̄ (same ordinate γ, mirrored β)  [subsec:weil]. -/
def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

/-- An abstract zero configuration: a set (carrier) of DISTINCT points ρ = β+iγ in the closed
strip 0 ≤ β ≤ 1 (the instances built from the zeros of ζ and of L(s,χ) lie in the open strip) with
multiplicities mult ρ ≥ 1, locally finite in the ordinate, and
invariant under ρ ↦ 1−ρ̄ with equal multiplicity. Paper §4 (after prop:zeroside), verbatim:
'Inequalities (eq:zeroside) hold for every locally finite multiset of points in the strip 0<β<1
that is invariant under ρ ↦ 1−ρ̄ and satisfies N(t+1)−N(t) ≪ log(t+3); they contain no
arithmetic.'  [subsec:weil]: 'The multiset {(γ_ρ,m_ρ)} is invariant under γ ↦ γ̄ (i.e. ρ ↦ 1−ρ̄;
multiplicities agree …)'.  The quantitative local count N(t+1)−N(t) ≤ A₀ log(t+3) is not part of
this structure; it is a field of PaperInputs (H-RvM) in Zeta23/Hypotheses.lean.
Distinct points (the set) and multiplicities (the function) are deliberately separate objects. -/
structure ZeroConfig where
  /-- the set 𝒵 of distinct zeros -/
  carrier : Set ℂ
  /-- multiplicity m_ρ (value irrelevant off carrier) -/
  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (reflect ρ) = mult ρ
  /-- local finiteness in the ordinate: finitely many zeros with T₁ < γ ≤ T₂ -/
  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

namespace ZeroConfig

variable (Z : ZeroConfig)

/-- {ρ ∈ 𝒵 : T₁ < γ ≤ T₂}, γ = Im ρ (positive-ordinate window convention of [Results]; NOT |γ|). -/
def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}

/-- N(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂} counted WITH multiplicity  [Results]. -/
def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂, Z.mult ρ

/-- Summand of Weil's form: m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ))  [eq:Wdef]. -/
def Wsummand (f g : ℝ → ℂ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * paperFT f (gammaOf ρ) * (starRingEnd ℂ) (paperFT g ((starRingEnd ℂ) (gammaOf ρ)))

/-- W(f,g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ)), 'Σ_ρ runs over the DISTINCT nontrivial zeros (of
either sign of γ) and the multiplicity is written explicitly'  [eq:Wdef]. As a tsum over the
subtype of carrier; absolute convergence is part of hypothesis H-EF. -/
def W (f g : ℝ → ℂ) : ℂ := ∑' ρ : Z.carrier, Z.Wsummand f g ρ

end ZeroConfig

/- ## 4. The test family  [subsec:family] -/

/-- 'Fix once and for all a nondecreasing function ϱ ∈ C³(ℝ) with ϱ = 0 on (−∞,0] and ϱ = 1 on
[1,∞)'  [subsec:family]. -/
structure TaperProfile (ϱ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ϱ
  monotone : Monotone ϱ
  eq_zero : ∀ x ≤ 0, ϱ x = 0
  eq_one : ∀ x ≥ 1, ϱ x = 1

/-- Fixed (T-independent) parameters: the profile ϱ, the exponent λ (lam; X = (T/2π)^λ), and the
ramp width w ([eq:wrange]: 1 ≤ w ≤ L/8; §6 takes w := 1). T is always a separate argument. -/
structure Params where
  ϱ : ℝ → ℝ
  lam : ℝ
  w : ℝ

/-- Standing assumptions on the fixed parameters: ϱ a taper profile, 0 < λ ≤ 1, w ≥ 1.
(The upper bound w ≤ L/8 of [eq:wrange] depends on T and is stated where used.) -/
structure Params.Valid (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  lam_le_one : P.lam ≤ 1
  one_le_w : 1 ≤ P.w

namespace Params

variable (P : Params) (T : ℝ)

/-- L := λ·l  [Notation]. -/
def L : ℝ := P.lam * l T

/-- X := e^L = (T/2π)^λ  [Notation]. -/
def X : ℝ := 𝒝 (P.L T)

/-- d := ⌊T/h⌋ = ⌊LT/2π⌋  [eq:fk]. -/
def d : ℕ := ⌊P.L T * T / (2 * Real.pi)⌋₊

/-- the taper φ(u) := ϱ((L/2 − |u|)/w)  [eq:phidef]; supp φ = [−L/2, L/2] exactly. -/
def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)

/-- a := L⁻¹ ∫ φ²  [eq:abdef]. -/
def a : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 2

/-- b := L⁻¹ ∫ φ⁴  [eq:abdef]. -/
def b : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 4

/-- (v ⋆ v)(y) := ∫ v(u) v(u+y) du  [eq:PhigA]. -/
def autocorr (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ, v u * v (u + y)

/-- g := φ² ⋆ φ²  [eq:PhigA]; Φ² = ĝ on ℝ, g(0) = bL. -/
def g (y : ℝ) : ℝ := autocorr (fun u => (P.phi T u) ^ 2) y

/-- c_ϱ := 4‖ϱ'‖_∞ + 4‖ϱ''‖₁ (≥ 4)  [eq:phinorms]. -/
def crho : ℝ :=
  4 * (⨆ x : ℝ, |deriv P.ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv P.ϱ) x|

/-- ψ(r) := min(L, 2/|r|, c_ϱ/(w r²))  [eq:psidef]; at r = 0 the paper's value is L (2/0 = ∞), which
Lean's 2/0 = 0 would get wrong, hence the explicit case. -/
def psi (r : ℝ) : ℝ := if r = 0 then P.L T else min (P.L T) (min (2 / |r|) (P.crho / (P.w * r ^ 2)))

/- ### The prime-side matrix (second expression in [eq:Gdef]) -/

end Params

/- ### The zero-side matrices  [eq:Gdef] first expression, [eq:AE], §4 Block structure -/

namespace ZeroConfig

/-- 𝒵(I') := distinct zeros with ordinate γ ∈ I' = (T−D₀, 2T+D₀]  [§4 Block structure]. -/
def ZIprime (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.window (T - D0 T) (2 * T + D0 T)

/-- off-line points of 𝒵(I') (β ≠ 1/2); 𝒫 = unordered pairs {ρ, 1−ρ̄} of these, #offLine = 2p. -/
def offLine (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ {ρ | ρ.re ≠ 1 / 2}

/-- p := number of unordered off-line pairs {ρ,1−ρ̄} in 𝒵(I'); #offLine = 2p. -/
def p (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.offLine T).ncard / 2

end ZeroConfig

end Zeta23
end
end

-- Zeta23.Hypotheses
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Hypotheses.lean — the hypothesis boundary.

Canonical text: the paper.

PRINCIPLE: the fields of PaperInputs are PUBLISHED, CLASSICAL inputs,
stated in the paper's own form with the paper's equation labels. Everything the paper itself derives
(lem:poisson, prop:block, prop:tail, [eq:PiPfacts], [eq:Bdef], prop:trace, thm:traces, §6, taper facts
[eq:phinorms]–[eq:psiints], …) is a proof obligation and must NOT be added here. There are NO Lean
assumption declarations anywhere in this project: hypotheses are fields of the Prop-valued structure
PaperInputs, which every headline theorem takes as an explicit argument, so the trusted base stays at
{propext, Classical.choice, Quot.sound} and the trust boundary is exactly this file.

Every field below: docstring = paper label + verbatim paper statement + literature source + any
deviation in shape (∃-constant form unless the constant is load-bearing).
-/

open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## H-EF — Weil's explicit formula in the paper's spectral form  [prop:EF], [eq:EF], [eq:Wdef] -/

/-- **H-EF** [prop:EF]/[eq:EF], verbatim: 'Let f,g ∈ C_c²(ℝ) with supp f, supp g ⊂ [−L/2, L/2]. Then
    W(f,g) = ∫_ℝ h_f(τ) conj(h_g(τ)) ν_X(τ) dτ,   X = e^L.'
where [eq:Wdef] 'W(f,g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ)) … converges absolutely; here and below
Σ_ρ runs over the distinct nontrivial zeros (of either sign of γ) and the multiplicity is written
explicitly', h_f = paperFT f, and ν_X = μ + Π_X + P_X is Zeta23.nuX [eq:mudef]–[eq:nudef].
Source: Weil 1952 via [IK04, Theorem 5.12]; the paper's Appendix A [app:EF] derives this exact
normalisation from the literature form [eq:EFstd]. Zeta23/ExplicitFormula.lean proves
(literature form) → ExplicitFormulaPaper.
Shape notes: (i) quantified over every L > 0 (so X = e^L > 1 as the paper requires); (ii) the support
hypothesis is carried explicitly (without it the statement is false); (iii) the
absolute convergence of W and of the right-hand integral ('all integrals absolutely convergent',
App. A) are asserted as part of the package, since Lean's tsum/integral of a non-convergent
expression is 0; (iv) C_c² is rendered as ContDiff ℝ 2 + tsupport ⊆ [−L/2, L/2] (compact). -/
def ExplicitFormulaPaper (Z : ZeroConfig) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    tsupport f ⊆ Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Icc (-(L / 2)) (L / 2) →
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) ∧
    Integrable (fun τ : ℝ => paperFT f τ * conj (paperFT g τ) * (nuX (𝒝 L) τ : ℂ)) ∧
    Z.W f g = ∫ τ : ℝ, paperFT f τ * conj (paperFT g τ) * (nuX (𝒝 L) τ : ℂ)

/- ## H-RvM — Riemann–von Mangoldt + local zero count  [eq:RvM], [prop:tail] first line -/

/-- **H-RvM**.
* main [eq:RvM], verbatim: 'By the Riemann–von Mangoldt formula, with l := log(T/2π),
  N(T,2T) = (T/2π)(l + 2 log 2 − 1) + O(log T).'  (ell1 T = l T + 2 log 2 − 1.) Source: [Tit86, Thm 9.4].
* local_count [prop:tail]: 'Let A₀ ≥ 1 be an absolute constant such that N(t+1) − N(t) ≤ A₀ log(t+3)
  for all t ≥ 0' — 'classical [Tit86, Theorem 9.2]'.
  Deviation (deliberate): stated two-sided, for all real t with
  log(|t|+3), i.e. also for windows of negative ordinate. The paper's proof of prop:tail bounds the
  zeros with γ ≤ 0 using the γ ↦ −γ symmetry of the zero set, which it states in [subsec:weil] but
  which is not a field of ZeroConfig; the two-sided local count is an equally classical consequence
  of [Tit86, 9.2] + that symmetry and removes the extra seam obligation. -/
structure RiemannVonMangoldt (Z : ZeroConfig) : Prop where
  main : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T| ≤ C * 𝒜 T
  local_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * 𝒜 (|t| + 3)

/- ## H-cheb — Chebyshev–Mertens  [lem:cheb], [eq:cheb1], [eq:cheb2] -/

/-- **H-cheb** [lem:cheb], verbatim: 'For x ≥ 2,
  Σ_{n≤x} Λ(n) ≪ x,  Σ_{n≤x} Λ(n)/√n ≤ 3√x (x ≥ x₀),  Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,
  Σ_{n≤x} Λ(n)² ≪ x log x,                                                          [eq:cheb1]
  Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),  Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).
                                                                                    [eq:cheb2]'
Source: [MV07, §2.2] (Chebyshev, Mertens; partial summation). Sums are over n ∈ Finset.Ioc 0 ⌊x⌋₊
(Mathlib's Chebyshev.psi indexing); Λ = ArithmeticFunction.vonMangoldt; the n = 1 terms vanish
(Λ 1 = 0; in cheb1c Lean reads 0/0 as 0). Each ≪ / O(·) is an ∃ C; cheb1b keeps the paper's
literal constant 3 with threshold x₀. Zeta23/Chebyshev.lean proves these fields. -/
structure ChebyshevMertens : Prop where
  cheb1a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ 𝓌 0 ⌊x⌋₊, Λ n ≤ C * x
  cheb1b : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∑ n ∈ 𝓌 0 ⌊x⌋₊, Λ n / 𝒥 n ≤ 3 * 𝒥 x
  cheb1c : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ 𝓌 0 ⌊x⌋₊, Λ n / (𝒥 n * 𝒜 n) ≤ C * 𝒥 x / 𝒜 x
  cheb1d : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ 𝓌 0 ⌊x⌋₊, Λ n ^ 2 ≤ C * x * 𝒜 x
  cheb2a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ 𝓌 0 ⌊x⌋₊, Λ n ^ 2 / n - 𝒜 x ^ 2 / 2| ≤ C * 𝒜 x
  cheb2b : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ 𝓌 0 ⌊x⌋₊, Λ n ^ 2 / n * (𝒜 x - 𝒜 n) - 𝒜 x ^ 3 / 6|
      ≤ C * 𝒜 x ^ 2

/- ## H-MV — Montgomery–Vaughan weighted Hilbert inequality  [lem:MV] -/

/-- The weighted ('generalised') Hilbert inequality with constant C [lem:MV], verbatim:
'Let λ_1,…,λ_R be distinct real numbers, δ_r := min_{s≠r} |λ_r − λ_s|, and x_r, z_r ∈ ℂ. Then
  |Σ_{r≠s} x_r conj(z_s)/(λ_r − λ_s)| ≤ (3π/2) (Σ_r |x_r|²/δ_r)^{1/2} (Σ_r |z_r|²/δ_r)^{1/2}.'
Source: [MV74, Theorem 2] for z = x (the paper citation); the bilinear form is derived in the paper by a
3-line operator-norm argument. 'Any absolute constant in place of 3π/2 would suffice below.'
Shape notes: index set = any Fintype ι with DecidableEq; distinctness = injectivity of freq; instead
of δ_r := min_{s≠r}|λ_r−λ_s| (undefined for R = 1) we allow ANY admissible weights 0 < δ_r ≤
|λ_r − λ_s| (s ≠ r) — equivalent to the paper's statement since the right side is antitone in δ.
The bilinear (x,z) form is assumed directly (it is what prop:PP/prop:cross consume). -/
def MVHilbert (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ) (x z : ι → ℂ),
    Function.Injective freq → (∀ r, 0 < δ r) → (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (z s) / ((freq r - freq s : ℝ) : ℂ)‖
      ≤ C * 𝒥 (∑ r, ‖x r‖ ^ 2 / δ r) * 𝒥 (∑ r, ‖z r‖ ^ 2 / δ r)

/- ## H-Γ — Stirling-type facts for μ  [eq:mufacts], [eq:muints] -/

/-- **H-Γ** [eq:mufacts], verbatim: 'μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1,
  μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²),  μ'(τ) ≪ |τ|⁻¹  (|τ| ≥ 1)'
('(eq:mufacts) is Stirling's formula and Re Γ'/Γ(σ+it) = −γ_E + Σ_{n≥0}(1/(n+1) − (n+σ)/((n+σ)²+t²))'),
and the pure-Γ halves of [eq:muints]:
  '∫_T^{2T} μ(τ) dτ = Tℓ₁/(2π) + O(1/T)',   '∫_T^{2T} μ(τ)² dτ = (Tℓ₁²/4π²)(1 + O(l⁻²))'.
(The remaining clause of [eq:muints], '= N(T,2T) + O(l)', is [eq:RvM] and is NOT restated here.)
Source: Stirling for Γ'/Γ (e.g. [MV07, App. C]). This structure only STATES the facts; they are
proved in Zeta23/GammaFacts/Complete.lean (`gammaFacts : GammaFacts`, via the digamma series and a
vertical-line Stirling estimate in Zeta23/GammaFacts/*). 'increasing' is rendered as MonotoneOn on [0,∞)
(nondecreasing), which is all prop:trace's Riemann-sum comparison uses. -/
structure GammaFacts : Prop where
  even : ∀ τ : ℝ, mu (-τ) = mu τ
  smooth : ContDiff ℝ ∞ mu
  monotoneOn : MonotoneOn mu (Ici 0)
  mu_zero_le : ∀ τ : ℝ, mu 0 ≤ mu τ
  neg_one_lt_mu_zero : -1 < mu 0
  stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |mu τ - (1 / (2 * Real.pi)) * 𝒜 (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2
  deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv mu τ| ≤ C / |τ|
  int_mu : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T
  int_mu_sq : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2

/- ## The bundle -/

/-- The published analytic inputs of the paper ([thm:A]: 'besides these it uses only Weil's explicit
formula, Stirling's formula for Γ'/Γ, the Riemann–von Mangoldt formula (eq:RvM) and the bound
N(t+1)−N(t) ≪ log(t+3)' + 'Chebyshev–Mertens estimates … and the Montgomery–Vaughan generalised
Hilbert inequality'), stated for an abstract zero configuration Z. Every headline theorem takes
(H : PaperInputs Z) explicitly. -/
structure PaperInputs (Z : ZeroConfig) : Prop where
  /-- H-EF  [prop:EF]/[eq:EF] -/
  EF : ExplicitFormulaPaper Z
  /-- H-RvM [eq:RvM] + local count [prop:tail] -/
  RvM : RiemannVonMangoldt Z
  /-- H-cheb [lem:cheb] -/
  cheb : ChebyshevMertens
  /-- H-MV [lem:MV], ∃ absolute constant -/
  MV : ∃ C : ℝ, 0 < C ∧ MVHilbert C
  /-- H-Γ [eq:mufacts] + Γ-halves of [eq:muints] -/
  Gamma : GammaFacts

end Zeta23
end
end

-- Zeta23.Chebyshev
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Chebyshev.lean — discharge of the Chebyshev-type hypothesis H-cheb.

Paper: 'More than two thirds of the zeros of the Riemann zeta function lie on
the critical line', Lemma [lem:cheb], displays [eq:cheb1]–[eq:cheb2]:

  'For x ≥ 2,
     Σ_{n≤x} Λ(n) ≪ x,   Σ_{n≤x} Λ(n)/√n ≤ 3√x  (x ≥ x₀),
     Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,   Σ_{n≤x} Λ(n)² ≪ x log x,    [eq:cheb1]
     Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),
     Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).       [eq:cheb2]'

H-cheb is classical [MV07 §2.2].  All sums here run over n ∈ Finset.Ioc 0 ⌊x⌋₊,
matching Mathlib's `Chebyshev.psi`.  The ≪-bounds are stated with explicit
existential constants; the paper's '≤ 3√x eventually' is provided in the robust
∃-constant form (the constant is not load-bearing downstream — [eq:Bdef] only
needs *some* B = l + C√X).

The two [eq:cheb2] asymptotics need Mertens' first theorem
Σ_{n≤x} Λ(n)/n = log x + O(1), which is not in Mathlib; it is supplied by
`mertensFirst` below, via Zeta23/FromPNTPlus/Mertens.lean.

Everything else comes from Mathlib (NumberTheory.Chebyshev ψ-bounds +
elementary induction/splitting arguments).
-/

namespace Zeta23
namespace Cheb

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

/- ## [eq:cheb1], first bound: Σ_{n≤x} Λ(n) ≪ x -/

/- ## [eq:cheb1], second bound: Σ_{n≤x} Λ(n)/√n ≪ √x -/


section Cheb1b

open MeasureTheory intervalIntegral

end Cheb1b

/- ## [eq:cheb1], third bound: Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x -/

/- ## [eq:cheb1], fourth bound: Σ_{n≤x} Λ(n)² ≪ x log x -/

/- ## [eq:cheb2]: the two Mertens-type asymptotics

Mertens' first theorem Σ_{n≤x} Λ(n)/n = log x + O(1) is supplied by
`Mertens.sum_mangoldt_div_eq_log` (see
Zeta23/FromPNTPlus/Mertens.lean), so both [eq:cheb2] bounds are unconditional. -/

section Cheb2

open MeasureTheory

/-- Mertens' first theorem (von Mangoldt form): |Σ_{n≤x} Λ(n)/n − log x| ≤ log 4 + 4
for x ≥ 1.  Paper [lem:cheb] cites it as 'Mertens' formula'; classical [MV07 §2.2]. -/
theorem mertensFirst {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - 𝒜 x| ≤ 𝒜 4 + 4 :=
  Mertens.sum_mangoldt_div_eq_log hx

/- ### The proper-prime-power defect

[lem:cheb] proof: 'Σ_{n≤x} Λ(n)²/n = Σ_{n≤x} Λ(n) log n/n + O(1) (the two differ
only at proper prime powers)'.  The defect Σ_{n≤x} Λ(n)(log n − Λ(n))/n is
supported on prime powers pᵏ with k ≥ 2, where its value is (k−1)log²p/pᵏ;
summing over all p, k bounds it by an absolute constant. -/

end Cheb2

end Cheb
end Zeta23
end

-- LeanClassics.MertensSecond
section
/-
Mertens' first and second theorems over primes:
  ∑_{p ≤ x} log p / p = log x + O(1),
  ∑_{p ≤ x} 1/p = log log x + B + O(1/log x) for a constant B.

Proof. zeta23 has the first theorem in von Mangoldt form, |∑_{n ≤ x} Λ(n)/n − log x| ≤ log 4 + 4
(`Zeta23.Cheb.mertensFirst`). Abel summation of e(n) = Λ(n) − 1_prime(n) log n against 1/t, whose partial sums
are ψ − θ = O(√t) (Mathlib's `Chebyshev.psi_sub_theta_le_mul_sqrt`), shows the prime powers p^k with
k ≥ 2 contribute O(1). Abel summation of c(p) = log p/p against 1/log t then gives
  ∑_{p ≤ x} 1/p = S(x)/log x + ∫₂ˣ S(t)/(t log²t) dt,  S(t) = ∑_{p ≤ t} log p/p = log t + R(t), |R| ≤ K,
and ∫₂ˣ dt/(t log t) = log log x − log log 2, while ∫ R(t)/(t log²t) converges on (2, ∞) with tail
≤ K/log x since ∫ₓ^∞ dt/(t log²t) = 1/log x.
-/

open Real Finset Filter Asymptotics MeasureTheory Set
open ArithmeticFunction hiding log

noncomputable section

namespace LeanClassics.MertensSecond

/-- `c(n) = log n / n` on primes, `0` otherwise. -/
def c (n : ℕ) : ℝ := if n.Prime then 𝒜 n / n else 0

/-- `e(n) = Λ(n) − 1_prime(n) log n`. -/
def e (n : ℕ) : ℝ := 𝒭 n - if n.Prime then 𝒜 n else 0

/-- `S(t) = ∑_{p ≤ t} log p / p`. -/
def S (t : ℝ) : ℝ := ∑ k ∈ 𝒦 0 ⌊t⌋₊, c k

lemma e_sum (t : ℝ) : ∑ k ∈ 𝒦 0 ⌊t⌋₊, e k = Chebyshev.psi t - Chebyshev.theta t := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, 𝒾, ← 𝔁]
  rfl

lemma S_eq (t : ℝ) : S t = ∑ p ∈ 𝒦 0 ⌊t⌋₊ with p.Prime, 𝒜 p / p := by
  rw [S, 𝒾]; rfl

/-- `0 ≤ ψ − θ ≤ C √t` with `C ≥ 0`. -/
lemma psi_sub_theta_bound : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
    0 ≤ Chebyshev.psi t - Chebyshev.theta t ∧ Chebyshev.psi t - Chebyshev.theta t ≤ C * √t := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun t ht => ⟨by linarith [Chebyshev.theta_le_psi t], ?_⟩⟩
  exact (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (𝓢 _))

/-- Prime powers `p^k`, `k ≥ 2`, contribute `O(1)` to `∑ Λ(n)/n`. -/
lemma lambda_sub_S_bound : ∃ D, ∀ x : ℝ, 2 ≤ x →
    |(∑ k ∈ 𝒦 0 ⌊x⌋₊, 𝒭 k / k) - S x| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := psi_sub_theta_bound
  refine ⟨3 * C, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have habel := sum_mul_eq_sub_integral_mul₁ e (f := fun t : ℝ => t⁻¹)
    (by simp [e]) (by simp [e]) x
    (fun t ht => differentiableAt_inv (by linarith [ht.1]))
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      refine ContinuousAt.continuousWithinAt ?_
      have : deriv (fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := funext fun _ => deriv_inv
      rw [this]
      exact (((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).continuousAt).inv₀
        (pow_ne_zero 2 ht0)).neg)
  have hlhs : ∑ k ∈ 𝒦 0 ⌊x⌋₊, ((k : ℝ)⁻¹) * e k
      = (∑ k ∈ 𝒦 0 ⌊x⌋₊, 𝒭 k / k) - S x := by
    rw [S, ← 𝔁]
    refine 𝓷 rfl fun k _ => ?_
    simp only [e, c]
    split_ifs <;> ring
  rw [hlhs] at habel
  simp only [e_sum] at habel
  rw [habel]
  -- the boundary term
  have hb := hC x hx0.le
  have h1 : |x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x)| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le) hb.1), inv_mul_le_iff₀ hx0]
    have hs : √x ≤ x := by
      rw [𝔐 (by linarith)]; nlinarith
    nlinarith [hb.2, mul_le_mul_of_nonneg_left hs hC0]
  -- the integral term
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(3 : ℝ) / 2)) (Set.Ioc 2 x) := by
    have := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := -(3 : ℝ) / 2) (a := 2) (b := x)
      (Or.inr (by rw [𝓃 hx]; intro h; linarith [h.1]))).const_mul C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp this
  have h2 : ‖∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t
      * (Chebyshev.psi t - Chebyshev.theta t)‖ ≤ ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) := by
    refine norm_integral_le_of_norm_le hint ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by linarith [ht.1]
    have hbt := hC t ht0.le
    rw [deriv_inv, 𝒰, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_nonneg hbt.1]
    calc (t ^ 2)⁻¹ * (Chebyshev.psi t - Chebyshev.theta t) ≤ (t ^ 2)⁻¹ * (C * √t) :=
          mul_le_mul_of_nonneg_left hbt.2 (by positivity)
      _ = C * t ^ (-(3 : ℝ) / 2) := by
          rw [𝓶, show -(3 : ℝ) / 2 = 1 / 2 - 2 by norm_num, 𝕓 ht0, 𝕒]
          field_simp
  have h3 : ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) ≤ 2 * C := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, by rw [𝓃 hx]; intro h; linarith [h.1]⟩)]
    have hx' : 0 ≤ x ^ (-(3 : ℝ) / 2 + 1) := 𝓂 hx0.le _
    have h2' : (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1) ≤ 1 := 𝕗 (by norm_num) (by norm_num)
    have e : (x ^ (-(3 : ℝ) / 2 + 1) - 2 ^ (-(3 : ℝ) / 2 + 1)) / (-(3 : ℝ) / 2 + 1)
        = 2 * (2 ^ (-(3 : ℝ) / 2 + 1) - x ^ (-(3 : ℝ) / 2 + 1)) := by ring
    rw [e]
    nlinarith
  rw [𝒰] at h2
  have := abs_sub (x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x))
    (∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t * (Chebyshev.psi t - Chebyshev.theta t))
  linarith

/-- **Mertens' first theorem over primes**: `∑_{p ≤ x} log p / p = log x + O(1)`. -/
theorem S_sub_log_bound : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x → |S x - 𝒜 x| ≤ K := by
  obtain ⟨D, hD⟩ := lambda_sub_S_bound
  refine ⟨𝒜 4 + 4 + |D|, by positivity, fun x hx => ?_⟩
  have h1 := Zeta23.Cheb.mertensFirst (x := x) (by linarith)
  have hIcc : ∑ k ∈ 𝒦 0 ⌊x⌋₊, 𝒭 k / k
      = ∑ n ∈ 𝓌 0 ⌊x⌋₊, 𝒭 n / n := by
    rw [← 𝕆 (𝓎 _)]; simp
  have h2 := hD x hx
  rw [hIcc] at h2
  have := abs_sub_le (S x) (∑ n ∈ 𝓌 0 ⌊x⌋₊, 𝒭 n / n)
    (𝒜 x)
  rw [abs_sub_comm] at h2
  linarith [le_abs_self D]

/- ### Mertens' second theorem -/

lemma S_measurable : Measurable S := by
  have : S = (fun n : ℕ => ∑ k ∈ 𝒦 0 n, c k) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => -(𝒜 t)⁻¹) (t⁻¹ / 𝒜 t ^ 2) t := by
  have hl := (𝒩 ht).ne'
  have := ((𝓫 (by linarith)).inv hl).neg
  exact this.congr_deriv (by ring)

lemma tendsto_neg_inv_log : Tendsto (fun t => -(𝒜 t)⁻¹) atTop (nhds 0) := by
  simpa using (tendsto_log_atTop.inv_tendsto_atTop).neg

lemma integrableOn_tail {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t => t⁻¹ / 𝒜 t ^ 2) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log

lemma integral_tail {x : ℝ} (hx : 1 < x) :
    ∫ t in Ioi x, t⁻¹ / 𝒜 t ^ 2 = (𝒜 x)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log]
  ring

/-- `h(t) = R(t)/(t log²t)` with `R = S − log`. -/
def h (t : ℝ) : ℝ := t⁻¹ * (S t - 𝒜 t) / 𝒜 t ^ 2

lemma h_measurable : Measurable h :=
  (measurable_inv.mul (S_measurable.sub 𝔉)).div (𝔉.pow_const 2)

lemma integrableOn_h {K : ℝ} (hK : ∀ x : ℝ, 2 ≤ x → |S x - 𝒜 x| ≤ K) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn h (Ioi x) := by
  refine Integrable.mono' ((integrableOn_tail (by linarith)).const_mul K)
    h_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := by linarith [show x < t from ht]
  have hl : 0 < 𝒜 t := 𝒩 (by linarith)
  rw [h, 𝒰, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
    abs_of_pos (by positivity : 0 < 𝒜 t ^ 2), mul_div_assoc', mul_comm K]
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hK t ht2) (by positivity)) (inv_nonneg.mpr (by linarith))

/-- Mertens' second theorem with an explicit error: `|∑_{p ≤ x} 1/p − log log x − B| ≤ K/log x`
for `x ≥ 2`. -/
theorem sum_inv_prime_explicit : ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ 𝒦 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - 𝒜 (𝒜 x) - B|
      ≤ K / 𝒜 x := by
  obtain ⟨K, hK0, hK⟩ := S_sub_log_bound
  set I := ∫ t in Ioi 2, h t with hI
  refine ⟨1 - 𝒜 (𝒜 2) + I, 2 * K, by positivity, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlx : 0 < 𝒜 x := 𝒩 hx1
  -- Abel summation against 1/log t
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => (𝒜 t)⁻¹)
    (by simp [c]) (by simp [c]) x
    (fun z hz => by
      have hz1 : 1 < z := by linarith [hz.1]
      exact ((𝓫 (by linarith)).inv (𝒩 hz1).ne').differentiableAt)
    (by
      refine ContinuousOn.integrableOn_Icc fun z ⟨hz, _⟩ ↦ ContinuousWithinAt.congr ?_
        (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
      have : z ≠ 0 := by linarith
      have : 𝒜 z ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 <| 𝓳 ?_ ?_ <;> linarith
      exact ContinuousAt.continuousWithinAt <| by fun_prop)
  have hlhs : ∑ k ∈ 𝒦 0 ⌊x⌋₊, (𝒜 k)⁻¹ * c k
      = ∑ p ∈ 𝒦 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ) := by
    rw [𝒾]
    refine 𝓷 rfl fun k _ => ?_
    simp only [c]
    split_ifs with hk
    · have : 𝒜 k ≠ 0 := 𝓳 (by exact_mod_cast hk.pos)
        (by exact_mod_cast hk.ne_one)
      field_simp
    · simp
  rw [hlhs] at habel
  simp only [deriv_inv_log_apply,
    show ∀ t : ℝ, ∑ k ∈ 𝒦 0 ⌊t⌋₊, c k = S t from fun _ => rfl] at habel
  rw [habel]
  -- split the integral
  have hsplitfun : ∀ t ∈ Ioc (2 : ℝ) x, -t⁻¹ / 𝒜 t ^ 2 * S t = -(t⁻¹ / 𝒜 t + h t) := by
    intro t ht
    have hl : 𝒜 t ≠ 0 := (𝒩 (by linarith [ht.1])).ne'
    simp only [h]; field_simp; ring
  have hA : IntegrableOn (fun t : ℝ => t⁻¹ / 𝒜 t) (Ioc 2 x) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Ioc_subset_Icc_self
    have : t ≠ 0 := by linarith [ht.1]
    have : 𝒜 t ≠ 0 := (𝒩 (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hH2 := integrableOn_h hK (le_refl 2)
  have hHx := integrableOn_h hK hx
  have hJ : ∫ t in Ioc 2 x, -t⁻¹ / 𝒜 t ^ 2 * S t
      = -((∫ t in Ioc 2 x, t⁻¹ / 𝒜 t) + ∫ t in Ioc 2 x, h t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hsplitfun, integral_neg,
      integral_add hA (hH2.mono_set Ioc_subset_Ioi_self)]
  have hLL : ∫ t in Ioc 2 x, t⁻¹ / 𝒜 t = 𝒜 (𝒜 x) - 𝒜 (𝒜 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 𝒜 (𝒜 t))
      (fun t ht => ?_) ?_
    · have ht1 : 1 < t := by
        rw [𝓃 hx] at ht; linarith [ht.1]
      have hl := (𝒩 ht1).ne'
      exact ((𝓫 (by linarith)).log hl).congr_deriv (by field_simp)
    · refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [𝓃 hx] at ht
      have : t ≠ 0 := by linarith [ht.1]
      have : 𝒜 t ≠ 0 := (𝒩 (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hU : ∫ t in Ioi 2, h t = (∫ t in Ioc 2 x, h t) + ∫ t in Ioi x, h t := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hH2.mono_set Ioc_subset_Ioi_self) hHx]
  have hT : |∫ t in Ioi x, h t| ≤ K * (𝒜 x)⁻¹ := by
    have hb : ‖∫ t in Ioi x, h t‖ ≤ ∫ t in Ioi x, K * (t⁻¹ / 𝒜 t ^ 2) := by
      refine norm_integral_le_of_norm_le ((integrableOn_tail hx1).const_mul K) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht2 : 2 ≤ t := by linarith [show x < t from ht]
      have hl : 0 < 𝒜 t := 𝒩 (by linarith)
      rw [h, 𝒰, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
        abs_of_pos (by positivity : 0 < 𝒜 t ^ 2), mul_div_assoc]
      calc t⁻¹ * (|S t - 𝒜 t| / 𝒜 t ^ 2) ≤ t⁻¹ * (K / 𝒜 t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK t ht2) (by positivity))
              (inv_nonneg.mpr (by linarith))
        _ = K * (t⁻¹ / 𝒜 t ^ 2) := by ring
    rw [integral_const_mul, integral_tail hx1, 𝒰] at hb
    exact hb
  have hR : |(𝒜 x)⁻¹ * (S x - 𝒜 x)| ≤ K * (𝒜 x)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlx), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK x hx) (inv_nonneg.mpr hlx.le)
  have hSx : (𝒜 x)⁻¹ * S x = 1 + (𝒜 x)⁻¹ * (S x - 𝒜 x) := by
    field_simp; ring
  rw [hJ, hLL, hSx, div_eq_mul_inv]
  have key : 1 + (𝒜 x)⁻¹ * (S x - 𝒜 x)
      - -((𝒜 (𝒜 x) - 𝒜 (𝒜 2)) + ∫ t in Ioc 2 x, h t)
      - 𝒜 (𝒜 x) - (1 - 𝒜 (𝒜 2) + I)
      = (𝒜 x)⁻¹ * (S x - 𝒜 x) - ∫ t in Ioi x, h t := by
    rw [hI, hU]; ring
  rw [key]
  have := abs_sub ((𝒜 x)⁻¹ * (S x - 𝒜 x)) (∫ t in Ioi x, h t)
  linarith

end LeanClassics.MertensSecond
end
end


open scoped Classical
open Finset

namespace Sieve2


section SelbergPart
open Real Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem selberg_pairs (s : BoundingSieve) {Z : ℕ} (hZ : 1 ≤ Z) :
    s.siftedSum ≤
      s.totalMass / (∑ l ∈ (divisors s.prodPrimes).filter (· ≤ Z), s.selbergTerms l) +
      ∑ d1 ∈ (divisors s.prodPrimes).filter (· ≤ Z), ∑ d2 ∈ (divisors s.prodPrimes).filter (· ≤ Z),
        |s.rem (d1.lcm d2)| := by
  classical
  let P := s.prodPrimes
  have hP0 : P ≠ 0 := s.prodPrimes_ne_zero
  let D := (divisors P).filter (· ≤ Z)
  let S_sel : ℝ := ∑ l ∈ D, s.selbergTerms l
  have h1D : 1 ∈ D := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hP0, hZ⟩
  have hS_pos : 0 < S_sel := by
    have h1 : 0 < s.selbergTerms 1 := s.selbergTerms_pos (one_dvd P)
    have hle : s.selbergTerms 1 ≤ S_sel := 𝔾 (fun l hl => (s.selbergTerms_pos (𝒞 (mem_filter.mp hl).1)).le) h1D
    linarith
  let y : ℕ → ℝ := fun l => if l ∈ D then s.selbergTerms l / S_sel else 0
  let w : ℕ → ℝ := fun d =>
    if d ∈ D then ((μ d : ℝ) / s.nu d) * ∑ l ∈ D.filter (d ∣ ·), y l else 0
  have hw1 : w 1 = 1 := by
    dsimp only [w]
    rw [if_pos h1D, 𝔙, Int.cast_one, s.nu_mult.map_one, div_one, one_mul]
    have hfilt : D.filter (1 ∣ ·) = D := by ext l; simp
    rw [hfilt]
    have hsum : ∑ l ∈ D, y l = ∑ l ∈ D, s.selbergTerms l / S_sel :=
      sum_congr rfl fun l hl => if_pos hl
    rw [hsum, ← 𝓻, div_self hS_pos.ne']
  -- Key Möbius identity: for every l ∣ P, ∑_{d ∣ P, l ∣ d} nu d * w d = μ l * y l
  have hdiag : ∀ l ∈ divisors P,
      (∑ d ∈ divisors P, if l ∣ d then s.nu d * w d else 0) = (μ l : ℝ) * y l := by
    intro l hl
    have hlP : l ∣ P := 𝒞 hl
    have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
    have hl_pos : 0 < l := 𝓆 hl_sq.ne_zero
    have h1 : (∑ d ∈ divisors P, if l ∣ d then s.nu d * w d else 0) =
        ∑ d ∈ D.filter (l ∣ ·), s.nu d * w d := by
      rw [← 𝒾]
      symm
      refine 𝔋
        (fun d hd => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩) ?_
      intro d hd hd_not
      have hd_notD : d ∉ D := fun hdD => hd_not (mem_filter.mpr ⟨hdD, (mem_filter.mp hd).2⟩)
      dsimp only [w]; rw [if_neg hd_notD, mul_zero]
    rw [h1]
    have h2 : ∑ d ∈ D.filter (l ∣ ·), s.nu d * w d =
        ∑ d ∈ D.filter (l ∣ ·), (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), y m := by
      refine sum_congr rfl fun d hd => ?_
      have hdD : d ∈ D := (mem_filter.mp hd).1
      have hdP : d ∣ P := 𝒞 (mem_filter.mp hdD).1
      dsimp only [w]; rw [if_pos hdD]
      have hnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
      field_simp [hnu]
    rw [h2]
    -- Swap sums over d and m:
    have hswap : (∑ d ∈ D.filter (l ∣ ·), (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), y m) =
        ∑ m ∈ D.filter (l ∣ ·), y m * ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) := by
      calc ∑ d ∈ D.filter (l ∣ ·), (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), y m
          = ∑ d ∈ D.filter (l ∣ ·), ∑ m ∈ D.filter (l ∣ ·), if d ∣ m then (μ d : ℝ) * y m else 0 := by
            refine sum_congr rfl fun d hd => ?_
            have hld : l ∣ d := (mem_filter.mp hd).2
            rw [𝓁, ← 𝒾]
            refine sum_congr ?_ fun _ _ => rfl
            ext m; simp only [mem_filter]
            exact ⟨fun ⟨hmD, hdm⟩ => ⟨⟨hmD, hld.trans hdm⟩, hdm⟩, fun ⟨⟨hmD, _⟩, hdm⟩ => ⟨hmD, hdm⟩⟩
        _ = ∑ m ∈ D.filter (l ∣ ·), ∑ d ∈ D.filter (l ∣ ·), if d ∣ m then (μ d : ℝ) * y m else 0 := 𝓹
        _ = ∑ m ∈ D.filter (l ∣ ·), y m * ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) := by
            refine sum_congr rfl fun m hm => ?_
            have hmD : m ∈ D := (mem_filter.mp hm).1
            have hmP : m ∣ P := 𝒞 (mem_filter.mp hmD).1
            have hmZ : m ≤ Z := (mem_filter.mp hmD).2
            have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hmP
            rw [← 𝒾, 𝓁]
            have hset : (D.filter (l ∣ ·)).filter (· ∣ m) = m.divisors.filter (l ∣ ·) := by
              ext d; simp only [mem_filter, 𝒨, D]
              constructor
              · rintro ⟨⟨⟨_, _⟩, hld⟩, hdm⟩; exact ⟨⟨hdm, hm0⟩, hld⟩
              · rintro ⟨⟨hdm, _⟩, hld⟩
                exact ⟨⟨⟨⟨hdm.trans hmP, hP0⟩, (𝓮 (𝓆 hm0) hdm).trans hmZ⟩, hld⟩, hdm⟩
            rw [hset]
            exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hswap]
    have hinner : ∀ m ∈ D.filter (l ∣ ·),
        ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) = if m = l then (μ l : ℝ) else 0 := by
      intro m hm
      have hmD : m ∈ D := (mem_filter.mp hm).1
      have hlm : l ∣ m := (mem_filter.mp hm).2
      have hmP : m ∣ P := 𝒞 (mem_filter.mp hmD).1
      have hm_sq : Squarefree m := s.squarefree_of_dvd_prodPrimes hmP
      have hm0 : m ≠ 0 := hm_sq.ne_zero
      let k := m / l
      have hlk : l * k = m := 𝒱 hlm
      have hcop : 𝒬 l k := (𝓇.mp (hlk.symm ▸ hm_sq)).1
      have hbij : ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) = ∑ t ∈ k.divisors, (μ (l * t) : ℝ) := by
        refine 𝔖 (fun d _ => d / l) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hdm, hld⟩ := mem_filter.mp hd
          have hdm' := (𝒨.mp hdm).1
          have htk : d / l ∣ k := (mul_dvd_mul_iff_left hl_pos.ne').mp (by rw [𝒱 hld, hlk]; exact hdm')
          exact 𝒨.mpr ⟨htk, by intro hk0; rw [hk0, mul_zero] at hlk; exact hm0 hlk.symm⟩
        · intro d1 hd1 d2 hd2 heq
          have h1 := 𝒱 (mem_filter.mp hd1).2
          have h2 := 𝒱 (mem_filter.mp hd2).2
          rw [← h1, ← h2, heq]
        · intro t ht
          have htk := (𝒨.mp ht).1
          refine ⟨l * t, mem_filter.mpr ⟨𝒨.mpr ⟨by rw [← hlk]; exact mul_dvd_mul_left l htk, hm0⟩, dvd_mul_right l t⟩, 𝒹 t hl_pos⟩
        · intro d hd; rw [𝒱 (mem_filter.mp hd).2]
      rw [hbij]
      have hmul_mu : ∀ t ∈ k.divisors, (μ (l * t) : ℝ) = (μ l : ℝ) * (μ t : ℝ) := by
        intro t ht
        have hlt_cop : 𝒬 l t := hcop.coprime_dvd_right (𝒨.mp ht).1
        have := 𝔚.map_mul_of_coprime hlt_cop
        exact_mod_cast this
      rw [sum_congr rfl hmul_mu, ← 𝓁]
      have hmob : ∑ t ∈ k.divisors, (μ t : ℝ) = if k = 1 then 1 else 0 := by
        have h : ((μ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) k = (1 : ArithmeticFunction ℤ) k :=
          congrArg (fun F => F k) 𝓖
        rw [𝓘] at h
        have hR : ∑ t ∈ k.divisors, (μ t : ℝ) = (((1 : ArithmeticFunction ℤ) k : ℤ) : ℝ) := by exact_mod_cast h
        rw [hR]
        by_cases hk1 : k = 1
        · rw [hk1]; simp
        · simp [hk1, 𝓡 hk1]
      rw [hmob]
      have hiff : m = l ↔ k = 1 := by
        constructor
        · intro hml; subst hml; exact Nat.div_self hl_pos
        · intro hk1; rw [← hlk, hk1, mul_one]
      by_cases hml : m = l
      · have hk1 : k = 1 := hiff.mp hml
        simp [hml, hk1]
      · have hk1 : k ≠ 1 := fun h => hml (hiff.mpr h)
        simp [hml, hk1]
    rw [sum_congr rfl (fun m hm => by rw [hinner m hm])]
    by_cases hlD : l ∈ D
    · have hl_mem : l ∈ D.filter (l ∣ ·) := mem_filter.mpr ⟨hlD, dvd_rfl⟩
      rw [𝔶 l]
      · simp; ring
      · intro m _ hml; simp [hml]
      · intro hnot; exact False.elim (hnot hl_mem)
    · have hzero : ∀ m ∈ D.filter (l ∣ ·), y m * (if m = l then (μ l : ℝ) else 0) = 0 := by
        intro m hm
        have hmne : m ≠ l := fun h => hlD (h ▸ (mem_filter.mp hm).1)
        simp [hmne]
      rw [𝔆 hzero]
      dsimp only [y]; rw [if_neg hlD, mul_zero]
  -- Evaluate mainSum (lambdaSquared w) = 1 / S_sel
  have hmain : s.mainSum (lambdaSquared w) = 1 / S_sel := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hrew : ∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ *
          (∑ d ∈ divisors P, if l ∣ d then s.nu d * w d else 0) ^ 2 =
        ∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * y l) ^ 2 :=
      sum_congr rfl fun l hl => by rw [hdiag l hl]
    rw [hrew]
    have hmu_sq : ∀ l ∈ divisors P, ((μ l : ℝ) * y l) ^ 2 = (y l) ^ 2 := by
      intro l hl
      have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes (𝒞 hl)
      rw [mul_pow, 𝓐 hsq]
      have : (((-1 : ℤ) ^ cardFactors l : ℤ) : ℝ) ^ 2 = 1 := by
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, one_mul]
    rw [sum_congr rfl fun l hl => by rw [hmu_sq l hl]]
    have hD_sub : D ⊆ divisors P := filter_subset _ _
    have hsum_D : ∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ * (y l) ^ 2 =
        ∑ l ∈ D, s.selbergTerms l / S_sel ^ 2 := by
      rw [← 𝔋 hD_sub (fun l _ hlD => by dsimp only [y]; rw [if_neg hlD]; simp)]
      refine sum_congr rfl fun l hlD => ?_
      dsimp only [y]; rw [if_pos hlD]
      have hg0 : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos (𝒞 (mem_filter.mp hlD).1)).ne'
      field_simp [hg0, hS_pos.ne']
    rw [hsum_D, ← 𝓻]
    change S_sel / S_sel ^ 2 = 1 / S_sel
    field_simp [hS_pos.ne']
  -- Prove |w d| ≤ 1 for all d
  have hw_abs : ∀ d, |w d| ≤ 1 := by
    intro d
    dsimp only [w]
    split_ifs with hdD
    · have hdP : d ∣ P := 𝒞 (mem_filter.mp hdD).1
      have hdZ : d ≤ Z := (mem_filter.mp hdD).2
      have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
      have hd_pos : 0 < d := 𝓆 hd_sq.ne_zero
      have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
      have hmu_abs : |(μ d : ℝ)| = 1 := by
        rw [𝓐 hd_sq]; push_cast; simp
      have hsum_nn : 0 ≤ ∑ l ∈ D.filter (d ∣ ·), y l := sum_nonneg fun l hl => by
        dsimp only [y]; rw [if_pos (mem_filter.mp hl).1]
        exact div_nonneg (s.selbergTerms_pos (𝒞 (mem_filter.mp (mem_filter.mp hl).1).1)).le hS_pos.le
      rw [abs_mul, abs_div, hmu_abs, abs_of_pos hnu_pos, abs_of_nonneg hsum_nn]
      have hsum_eq : ∑ l ∈ D.filter (d ∣ ·), y l =
          (s.selbergTerms d / S_sel) * ∑ m ∈ ((divisors P).filter (fun m => 𝒬 m d ∧ m ≤ Z / d)), s.selbergTerms m := by
        have h1 : ∑ l ∈ D.filter (d ∣ ·), y l =
            (∑ l ∈ D.filter (d ∣ ·), s.selbergTerms l) / S_sel := by
          rw [𝓻]; refine sum_congr rfl fun l hl => by dsimp only [y]; rw [if_pos (mem_filter.mp hl).1]
        rw [h1]
        have hbij : ∑ l ∈ D.filter (d ∣ ·), s.selbergTerms l =
            s.selbergTerms d * ∑ m ∈ (divisors P).filter (fun m => 𝒬 m d ∧ m ≤ Z / d), s.selbergTerms m := by
          rw [𝓁]
          refine 𝔖 (fun l _ => l / d) ?_ ?_ ?_ ?_
          · intro l hl
            obtain ⟨hlD, hdl⟩ := mem_filter.mp hl
            obtain ⟨hlP', hlZ⟩ := mem_filter.mp hlD
            have hlP : l ∣ P := 𝒞 hlP'
            have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
            have hmul : d * (l / d) = l := 𝒱 hdl
            have hcop : 𝒬 d (l / d) := (𝓇.mp (hmul.symm ▸ hl_sq)).1
            refine mem_filter.mpr ⟨𝒨.mpr ⟨(Nat.div_dvd_of_dvd hdl).trans hlP, hP0⟩, hcop.symm, ?_⟩
            exact (𝔄 hd_pos).mpr (by rw [mul_comm, hmul]; exact hlZ)
          · intro l1 hl1 l2 hl2 heq
            have h1 := 𝒱 (mem_filter.mp hl1).2
            have h2 := 𝒱 (mem_filter.mp hl2).2
            rw [← h1, ← h2, heq]
          · intro m hm
            obtain ⟨hmP', hcop, hmZd⟩ := mem_filter.mp hm
            have hmP : m ∣ P := 𝒞 hmP'
            have hdmP : d * m ∣ P := hcop.symm.mul_dvd_of_dvd_of_dvd hdP hmP
            have hdmZ : d * m ≤ Z := by
              have := (𝔄 hd_pos).mp hmZd; linarith
            exact ⟨d * m, mem_filter.mpr ⟨mem_filter.mpr ⟨𝒨.mpr ⟨hdmP, hP0⟩, hdmZ⟩, dvd_mul_right d m⟩, 𝒹 m hd_pos⟩
          · intro l hl
            obtain ⟨hlD, hdl⟩ := mem_filter.mp hl
            have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes (𝒞 (mem_filter.mp hlD).1)
            have hmul : d * (l / d) = l := 𝒱 hdl
            have hcop : 𝒬 d (l / d) := (𝓇.mp (hmul.symm ▸ hl_sq)).1
            conv_lhs => rw [← hmul]
            exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        rw [hbij]; ring
      rw [hsum_eq]
      -- Use sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv:
      -- (selbergTerms d / nu d) = ∑ k ∣ d, selbergTerms k
      have hdiv_g : s.selbergTerms d / s.nu d = ∑ k ∈ d.divisors, s.selbergTerms k := by
        have h := (s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP).symm
        rw [div_eq_mul_inv, h, ← 𝒾, Nat.divisors_filter_dvd_of_dvd hP0 hdP]
      have hprod_le : (∑ k ∈ d.divisors, s.selbergTerms k) *
          (∑ m ∈ (divisors P).filter (fun m => 𝒬 m d ∧ m ≤ Z / d), s.selbergTerms m) ≤ S_sel := by
        let Mset := (divisors P).filter (fun m => 𝒬 m d ∧ m ≤ Z / d)
        rw [𝓺]
        have hrew2 : (∑ k ∈ d.divisors, s.selbergTerms k * ∑ m ∈ Mset, s.selbergTerms m) =
            ∑ x ∈ d.divisors ×ˢ Mset, s.selbergTerms (x.1 * x.2) := by
          rw [𝔅]
          refine sum_congr rfl fun k hk => ?_
          rw [𝓁]
          refine sum_congr rfl fun m hm => ?_
          have hkd : k ∣ d := 𝒞 hk
          have hcop : 𝒬 k m := ((mem_filter.mp hm).2.1.symm).coprime_dvd_left hkd
          exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
        rw [hrew2]
        have hinj : 𝔞 (fun x : ℕ × ℕ => x.1 * x.2) ((d.divisors ×ˢ Mset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro x hx y hy heq
          obtain ⟨hxk, hxm⟩ := mem_product.mp (𝔗.mp hx)
          obtain ⟨hyk, hym⟩ := mem_product.mp (𝔗.mp hy)
          have hkd1 : x.1 ∣ d := 𝒞 hxk
          have hkd2 : y.1 ∣ d := 𝒞 hyk
          have hcm1 : 𝒬 x.2 d := (mem_filter.mp hxm).2.1
          have hcm2 : 𝒬 y.2 d := (mem_filter.mp hym).2.1
          have hgcd1 : Nat.gcd (x.1 * x.2) d = x.1 := by
            rw [𝓩 x.1 hcm1, 𝔢 hkd1]
          have hgcd2 : Nat.gcd (y.1 * y.2) d = y.1 := by
            rw [𝓩 y.1 hcm2, 𝔢 hkd2]
          dsimp only at heq
          have hx1 : x.1 = y.1 := by rw [← hgcd1, heq, hgcd2]
          have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hkd1 hd_pos
          have hx2 : x.2 = y.2 := 𝓿 hx1_pos (by rw [← hx1] at heq; exact heq)
          exact Prod.ext hx1 hx2
        have hmaps : (d.divisors ×ˢ Mset).image (fun x => x.1 * x.2) ⊆ D := by
          intro n hn
          obtain ⟨⟨k, m⟩, hkm, rfl⟩ := mem_image.mp hn
          obtain ⟨hk, hm⟩ := mem_product.mp hkm
          have hkd : k ∣ d := 𝒞 hk
          obtain ⟨hmP', hcop, hmZd⟩ := mem_filter.mp hm
          have hmP : m ∣ P := 𝒞 hmP'
          have hkmP : k * m ∣ P := ((hcop.symm).coprime_dvd_left hkd).mul_dvd_of_dvd_of_dvd (hkd.trans hdP) hmP
          have hk_le : k ≤ d := 𝓮 hd_pos hkd
          have hkmZ : k * m ≤ Z := by
            calc k * m ≤ d * m := Nat.mul_le_mul_right m hk_le
              _ ≤ d * (Z / d) := 𝓭 d hmZd
              _ ≤ Z := Nat.mul_div_le Z d
          exact mem_filter.mpr ⟨𝒨.mpr ⟨hkmP, hP0⟩, hkmZ⟩
        calc ∑ x ∈ d.divisors ×ˢ Mset, s.selbergTerms (x.1 * x.2)
            = ∑ n ∈ (d.divisors ×ˢ Mset).image (fun x => x.1 * x.2), s.selbergTerms n :=
              (𝔳 (f := s.selbergTerms) hinj).symm
          _ ≤ ∑ n ∈ D, s.selbergTerms n := sum_le_sum_of_subset_of_nonneg hmaps
              fun n hn _ => (s.selbergTerms_pos (𝒞 (mem_filter.mp hn).1)).le
      have hlhs_eq : 1 / s.nu d * (s.selbergTerms d / S_sel *
            ∑ m ∈ (divisors P).filter (fun m => 𝒬 m d ∧ m ≤ Z / d), s.selbergTerms m) =
          (s.selbergTerms d / s.nu d *
            ∑ m ∈ (divisors P).filter (fun m => 𝒬 m d ∧ m ≤ Z / d), s.selbergTerms m) / S_sel := by ring
      rw [hlhs_eq, hdiv_g, div_le_one hS_pos]
      exact hprod_le
    · simp
  -- Bound errSum (lambdaSquared w) ≤ (∑ d ∈ D, R d) ^ 2
  have herr : s.errSum (lambdaSquared w) ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| := by
    rw [errSum]
    have hstep1 : ∀ d ∈ divisors P,
        |lambdaSquared w d| * |s.rem d| ≤
          ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
      intro d hd
      rw [lambdaSquared]
      have htri : |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0| ≤
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      have hmul := mul_le_mul_of_nonneg_right htri (abs_nonneg (s.rem d))
      refine hmul.trans ?_
      rw [𝓺]
      have hrew_in : (∑ d1 ∈ d.divisors, (∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0|) * |s.rem d|) =
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
        refine sum_congr rfl fun d1 _ => ?_
        rw [𝓺]
        refine sum_congr rfl fun d2 _ => ?_
        split_ifs with heq
        · rw [heq, abs_mul]
        · simp
      rw [hrew_in]
      -- Terms with d1 ∉ D or d2 ∉ D vanish since w d1 = 0 or w d2 = 0
      have hdP : d ∣ P := 𝒞 hd
      have hsub1 : ∀ d1 ∈ d.divisors,
          (∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) ≤
          ∑ d2 ∈ D, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
        intro d1 _
        have h1 : (∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) =
            ∑ d2 ∈ d.divisors.filter (· ∈ D), if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
          symm; refine 𝓽 fun d2 _ hne => ?_
          by_contra hnot; exact hne (by dsimp only [w]; rw [if_neg hnot]; simp)
        rw [h1]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun _ _ _ => by split_ifs <;> positivity
      calc (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0))
          ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ D, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) :=
            sum_le_sum hsub1
        _ = ∑ d1 ∈ d.divisors.filter (· ∈ D), ∑ d2 ∈ D, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) := by
            symm; refine 𝓽 fun d1 _ hne => ?_
            by_contra hnot
            exact hne (𝔆 fun d2 _ => by dsimp only [w]; rw [if_neg hnot]; simp)
        _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) :=
            sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun _ _ _ =>
              sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc ∑ d ∈ divisors P, |lambdaSquared w d| * |s.rem d|
        ≤ ∑ d ∈ divisors P, ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 :=
          sum_le_sum hstep1
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ d ∈ divisors P, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
          rw [𝓹]
          refine sum_congr rfl fun d1 _ => 𝓹
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, |w d1| * |w d2| * |s.rem (d1.lcm d2)| := by
          refine sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => ?_
          have hlcm : d1.lcm d2 ∈ divisors P := 𝒨.mpr
            ⟨𝔮 (𝒞 (mem_filter.mp hd1).1) (𝒞 (mem_filter.mp hd2).1), hP0⟩
          rw [𝔲 (divisors P) (d1.lcm d2) _ hlcm]
      _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| := by
          refine sum_le_sum fun d1 hd1 => sum_le_sum fun d2 hd2 => ?_
          have h1 : |w d1| * |w d2| ≤ 1 := by
            calc |w d1| * |w d2| ≤ 1 * 1 := mul_le_mul (hw_abs d1) (hw_abs d2) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |w d1| * |w d2| * |s.rem (d1.lcm d2)|
              ≤ 1 * |s.rem (d1.lcm d2)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = |s.rem (d1.lcm d2)| := one_mul _
  have hsift := s.siftedSum_le_mainSum_errSum_of_upperMoebius (lambdaSquared w) (upperMoebius_lambdaSquared w hw1)
  rw [hmain, mul_one_div] at hsift
  linarith
end SelbergPart


theorem omega_eq_card (n : ℕ) : 𝔜 n = n.primeFactors.card := by
  rw [𝔛, ← List.card_toFinset, Nat.toFinset_factors]

theorem pairs_le (s : BoundingSieve) (Z : ℕ) :
    ∑ d1 ∈ (𝒢 s.prodPrimes).filter (· ≤ Z), ∑ d2 ∈ (𝒢 s.prodPrimes).filter (· ≤ Z),
        |s.rem (d1.lcm d2)| ≤
      ∑ d ∈ (𝒢 s.prodPrimes).filter (· ≤ Z * Z), (3:ℝ) ^ d.primeFactors.card * |s.rem d| := by
  set D := (𝒢 s.prodPrimes).filter (· ≤ Z)
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_squarefree.ne_zero
  have hprod : ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (d1.lcm d2)| = ∑ x ∈ D ×ˢ D, |s.rem (x.1.lcm x.2)| := by
    rw [𝔅]
  rw [hprod]
  have hmaps : ∀ x ∈ D ×ˢ D, (fun x : ℕ × ℕ => x.1.lcm x.2) x ∈
      (𝒢 s.prodPrimes).filter (· ≤ Z * Z) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨h1d, h1z⟩ := mem_filter.mp h1
    obtain ⟨h2d, h2z⟩ := mem_filter.mp h2
    refine mem_filter.mpr ⟨𝒨.mpr ⟨𝔮 (𝒞 h1d)
      (𝒞 h2d), hP0⟩, ?_⟩
    calc x.1.lcm x.2 ≤ x.1 * x.2 := by
          rw [← Nat.gcd_mul_lcm x.1 x.2]
          have hpos : 0 < x.1.gcd x.2 := Nat.gcd_pos_of_pos_left _
            (𝓄 h1d)
          nlinarith [𝓎 (x.1.lcm x.2)]
      _ ≤ Z * Z := 𝔤 h1z h2z
  rw [← 𝔵 hmaps]
  refine sum_le_sum fun d hd => ?_
  have hdP : d ∣ s.prodPrimes := 𝒞 (mem_filter.mp hd).1
  have hsq : Squarefree d := s.prodPrimes_squarefree.squarefree_of_dvd hdP
  have heq : ∑ x ∈ (D ×ˢ D).filter (fun x => x.1.lcm x.2 = d), |s.rem (x.1.lcm x.2)| =
      ((D ×ˢ D).filter (fun x => x.1.lcm x.2 = d)).card * |s.rem d| := by
    rw [𝓷 rfl (g := fun _ => |s.rem d|), sum_const, nsmul_eq_mul]
    intro x hx; rw [(mem_filter.mp hx).2]
  rw [heq]
  gcongr
  have hc := Nat.card_pair_lcm_eq hsq
  rw [omega_eq_card] at hc
  have : ((D ×ˢ D).filter (fun x => x.1.lcm x.2 = d)).card ≤ 3 ^ d.primeFactors.card := by
    rw [← hc]
    apply card_le_card
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hx2⟩
    · exact 𝒨.mpr ⟨hx2 ▸ Nat.dvd_lcm_left _ _, hsq.ne_zero⟩
    · exact 𝒨.mpr ⟨hx2 ▸ Nat.dvd_lcm_right _ _, hsq.ne_zero⟩
  exact_mod_cast this

theorem prod_squarefree (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) : Squarefree (∏ q ∈ Q, q) := by
  apply 𝔺
  · intro p hp q hq hpq
    show IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hQ p hp) (hQ q hq)).mpr hpq
  · intro q hq; exact (hQ q hq).squarefree

theorem mem_of_prime_dvd_prod {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ q ∈ Q, q) : p ∈ Q := by
  have hne : ∏ q ∈ Q, q ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hQ q hq).ne_zero
  rw [← 𝓨 hQ]
  exact (Nat.mem_primeFactors_of_ne_zero hne).mpr ⟨hp, h⟩

/-- The sieve setup used throughout. -/
noncomputable def mkSieve (N : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (X : ℝ) (h : ℕ → ℝ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 0 < h q ∧ h q < 1) : BoundingSieve where
  support := Icc 1 N
  prodPrimes := ∏ q ∈ Q, q
  prodPrimes_squarefree := prod_squarefree Q (fun q hq => (hQ q hq).1)
  weights := a
  weights_nonneg := ha
  totalMass := X
  nu := 𝓙 h
  nu_mult := 𝓅 h
  nu_pos_of_prime := fun p hp hdvd => by
    rw [𝒪 hp.ne_zero, hp.primeFactors, prod_singleton]
    exact (hQ p (mem_of_prime_dvd_prod (fun q hq => (hQ q hq).1) hp hdvd)).2.1
  nu_lt_one_of_prime := fun p hp hdvd => by
    rw [𝒪 hp.ne_zero, hp.primeFactors, prod_singleton]
    exact (hQ p (mem_of_prime_dvd_prod (fun q hq => (hQ q hq).1) hp hdvd)).2.2

/-- `n ↦ n ^ ε` as an arithmetic function. -/
noncomputable def rpowAF (ε : ℝ) (hε : ε ≠ 0) : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) ^ ε, by simp [𝕌 hε]⟩

theorem rpowAF_apply (ε : ℝ) (hε : ε ≠ 0) (n : ℕ) : rpowAF ε hε n = (n : ℝ) ^ ε := rfl

theorem rpowAF_mult (ε : ℝ) (hε : ε ≠ 0) : (rpowAF ε hε).IsMultiplicative := by
  refine ⟨by simp [rpowAF_apply], fun {m n} _ => ?_⟩
  simp only [rpowAF_apply, Nat.cast_mul]
  exact 𝕚 (𝓔 _) (𝓔 _)

theorem selbergTerms_prime (s : BoundingSieve) {q : ℕ} (hq : q.Prime) :
    s.selbergTerms q = s.nu q * (1 - s.nu q)⁻¹ := by
  rw [BoundingSieve.selbergTerms_apply, hq.primeFactors, prod_singleton]

/-- Rankin's trick for the Selberg main term. -/
theorem rankin_G (s : BoundingSieve) (Z : ℕ) (Y ε : ℝ) (hY : 0 < Y) (hYZ : Y ≤ Z + 1)
    (hε : 0 < ε) :
    1 - Y ^ (-ε) * ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1)) ≤
      (∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q)) *
        ∑ l ∈ (𝒢 s.prodPrimes).filter (· ≤ Z), s.selbergTerms l := by
  set P := s.prodPrimes with hPdef
  have hsq : Squarefree P := s.prodPrimes_squarefree
  have hP0 : P ≠ 0 := hsq.ne_zero
  set Qf := P.primeFactors
  have hQprime : ∀ q ∈ Qf, q.Prime := fun q hq => 𝒡 hq
  have hQdvd : ∀ q ∈ Qf, q ∣ P := fun q hq => 𝒯 hq
  have hnu_lt : ∀ q ∈ Qf, s.nu q < 1 := fun q hq => s.nu_lt_one_of_prime q (hQprime q hq) (hQdvd q hq)
  have hnu_pos : ∀ q ∈ Qf, 0 < s.nu q := fun q hq => s.nu_pos_of_prime q (hQprime q hq) (hQdvd q hq)
  have hg_nn : ∀ l ∈ 𝒢 P, 0 ≤ s.selbergTerms l := fun l hl =>
    (s.selbergTerms_pos (𝒞 hl)).le
  -- total sum
  have htot : ∑ l ∈ 𝒢 P, s.selbergTerms l = ∏ q ∈ Qf, (1 + s.selbergTerms q) :=
    (s.selbergTerms_isMultiplicative.prodPrimeFactors_one_add_of_squarefree hsq).symm
  have hmult2 := s.selbergTerms_isMultiplicative.pmul (rpowAF_mult ε hε.ne')
  have htot2 : ∑ l ∈ 𝒢 P, s.selbergTerms l * (l : ℝ) ^ ε =
      ∏ q ∈ Qf, (1 + s.selbergTerms q * (q : ℝ) ^ ε) := by
    have := (hmult2.prodPrimeFactors_one_add_of_squarefree hsq).symm
    simpa [𝔘, rpowAF_apply] using this
  -- tail bound
  have htail : ∑ l ∈ (𝒢 P).filter (fun l => ¬ l ≤ Z), s.selbergTerms l ≤
      Y ^ (-ε) * ∑ l ∈ 𝒢 P, s.selbergTerms l * (l : ℝ) ^ ε := by
    rw [𝓁]
    calc ∑ l ∈ (𝒢 P).filter (fun l => ¬ l ≤ Z), s.selbergTerms l
        ≤ ∑ l ∈ (𝒢 P).filter (fun l => ¬ l ≤ Z), Y ^ (-ε) * (s.selbergTerms l * (l : ℝ) ^ ε) := by
          refine sum_le_sum fun l hl => ?_
          obtain ⟨hl1, hl2⟩ := mem_filter.mp hl
          have hlY : Y ≤ l := by
            have : (Z : ℝ) + 1 ≤ l := by exact_mod_cast (show Z + 1 ≤ l by omega)
            linarith
          have h1 : 1 ≤ Y ^ (-ε) * (l : ℝ) ^ ε := by
            rw [𝕕 hY.le, ← div_eq_inv_mul, one_le_div (𝕔 hY ε)]
            exact 𝔒 hY.le hlY hε.le
          have := hg_nn l hl1
          nlinarith
      _ ≤ ∑ l ∈ 𝒢 P, Y ^ (-ε) * (s.selbergTerms l * (l : ℝ) ^ ε) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l hl _ => ?_
          have := hg_nn l hl
          positivity
  have hsplit := 𝔴 (𝒢 P) (· ≤ Z) (s.selbergTerms)
  -- products
  have hV1 : (∏ q ∈ Qf, (1 - s.nu q)) * ∏ q ∈ Qf, (1 + s.selbergTerms q) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun q hq => ?_
    rw [selbergTerms_prime s (hQprime q hq)]
    have : 1 - s.nu q ≠ 0 := by linarith [hnu_lt q hq]
    field_simp
    ring
  have hV2 : (∏ q ∈ Qf, (1 - s.nu q)) * ∏ q ∈ Qf, (1 + s.selbergTerms q * (q : ℝ) ^ ε) =
      ∏ q ∈ Qf, (1 + s.nu q * ((q : ℝ) ^ ε - 1)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun q hq => ?_
    rw [selbergTerms_prime s (hQprime q hq)]
    have : 1 - s.nu q ≠ 0 := by linarith [hnu_lt q hq]
    field_simp
    ring
  have hVnn : 0 ≤ ∏ q ∈ Qf, (1 - s.nu q) := prod_nonneg fun q hq => by linarith [hnu_lt q hq]
  have key : ∑ l ∈ (𝒢 P).filter (· ≤ Z), s.selbergTerms l ≥
      ∏ q ∈ Qf, (1 + s.selbergTerms q) - Y ^ (-ε) * ∏ q ∈ Qf, (1 + s.selbergTerms q * (q : ℝ) ^ ε) := by
    rw [← htot, ← htot2]; linarith
  calc 1 - Y ^ (-ε) * ∏ q ∈ Qf, (1 + s.nu q * ((q : ℝ) ^ ε - 1))
      = (∏ q ∈ Qf, (1 - s.nu q)) * (∏ q ∈ Qf, (1 + s.selbergTerms q) -
          Y ^ (-ε) * ∏ q ∈ Qf, (1 + s.selbergTerms q * (q : ℝ) ^ ε)) := by
        rw [mul_sub, hV1, ← hV2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hVnn

/-- Selberg + Rankin upper bound. -/
theorem upper_sieve (s : BoundingSieve) (Y ε : ℝ) (hY : 1 ≤ Y) (hε : 0 < ε)
    (hX : 0 ≤ s.totalMass)
    (hη : Y ^ (-ε) * ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1)) < 1) :
    s.siftedSum ≤ s.totalMass * (∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q)) /
        (1 - Y ^ (-ε) * ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1))) +
      ∑ d ∈ (𝒢 s.prodPrimes).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊),
        (3:ℝ) ^ d.primeFactors.card * |s.rem d| := by
  set Z := ⌊Y⌋₊
  have hZ : 1 ≤ Z := 𝒶 (by exact_mod_cast hY)
  have hYZ : Y ≤ Z + 1 := (𝓀 Y).le
  have h1 := selberg_pairs s hZ
  have h2 := pairs_le s Z
  have h3 := rankin_G s Z Y ε (by linarith) hYZ hε
  set η := Y ^ (-ε) * ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1))
  set V := ∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q)
  set G := ∑ l ∈ (𝒢 s.prodPrimes).filter (· ≤ Z), s.selbergTerms l
  have hVpos : 0 < V := prod_pos fun q hq => by
    have := s.nu_lt_one_of_prime q (𝒡 hq) (𝒯 hq)
    linarith
  have hGpos : 0 < G := by
    by_contra hneg; replace hneg := not_lt.mp hneg
    have : V * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hVpos.le hneg
    linarith
  have hmain : s.totalMass / G ≤ s.totalMass * V / (1 - η) := by
    rw [div_le_div_iff₀ hGpos (by linarith)]
    have := mul_le_mul_of_nonneg_left h3 hX
    nlinarith
  linarith

theorem upper_concrete (N : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (X : ℝ) (hX : 0 ≤ X)
    (h : ℕ → ℝ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 0 < h q ∧ h q < 1) (Y ε : ℝ)
    (hY : 1 ≤ Y) (hε : 0 < ε)
    (hη : Y ^ (-ε) * ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) < 1) :
    ∑ n ∈ (Icc 1 N).filter (fun n => ∀ q ∈ Q, ¬ q ∣ n), a n ≤
      X * (∏ q ∈ Q, (1 - h q)) / (1 - Y ^ (-ε) * ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1))) +
      ∑ d ∈ (𝒢 (∏ q ∈ Q, q)).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊),
        (3 : ℝ) ^ d.primeFactors.card *
          |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p| := by
  set s := mkSieve N a ha X h Q hQ with hs
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hPF : s.prodPrimes.primeFactors = Q := 𝓨 hQp
  have hnu : ∀ d, d ≠ 0 → s.nu d = ∏ p ∈ d.primeFactors, h p := fun d hd => 𝒪 hd
  have hnuQ : ∀ q ∈ Q, s.nu q = h q := fun q hq => by
    rw [hnu q (hQp q hq).ne_zero, (hQp q hq).primeFactors, prod_singleton]
  have hprod1 : ∏ q ∈ s.prodPrimes.primeFactors, (1 + s.nu q * ((q : ℝ) ^ ε - 1)) =
      ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) := by
    rw [hPF]; exact prod_congr rfl fun q hq => by rw [hnuQ q hq]
  have hprod2 : ∏ q ∈ s.prodPrimes.primeFactors, (1 - s.nu q) = ∏ q ∈ Q, (1 - h q) := by
    rw [hPF]; exact prod_congr rfl fun q hq => by rw [hnuQ q hq]
  have hmain := upper_sieve s Y ε hY hε hX (by rw [hprod1]; exact hη)
  rw [hprod1, hprod2] at hmain
  have hsift : s.siftedSum = ∑ n ∈ (Icc 1 N).filter (fun n => ∀ q ∈ Q, ¬ q ∣ n), a n := by
    rw [BoundingSieve.siftedSum, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    have : 𝒬 s.prodPrimes n ↔ ∀ q ∈ Q, ¬ q ∣ n := by
      show 𝒬 (∏ q ∈ Q, q) n ↔ _
      rw [𝔀]
      exact forall₂_congr fun q hq => (hQp q hq).coprime_iff_not_dvd
    simp only [this]; rfl
  rw [hsift] at hmain
  refine hmain.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := 𝔩 (𝓄 (mem_filter.mp hd).1)
  rw [BoundingSieve.rem, BoundingSieve.multSum, hnu d hd0, ← sum_filter]
  congr 3
  rw [mul_comm]; rfl

/-- first moment `∑_{p<x} h(p) log p` -/
noncomputable def M1 (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ (range ⌈x⌉₊).filter 𝒠, h q * 𝒜 q

/-- second moment `∑_{p<x} h(p) log² p` -/
noncomputable def M2 (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ (range ⌈x⌉₊).filter 𝒠, h q * 𝒜 q ^ 2

theorem exp_le_quad1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 𝒝 t ≤ 1 + t + 3 / 4 * t ^ 2 := by
  have := 𝕠 h0 h1 (n := 2) (by norm_num)
  simp [𝔂, 𝔨] at this
  linarith

theorem exp_le_quad2 {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : 𝒝 t ≤ 1 + t + 23 / 20 * t ^ 2 := by
  have h := exp_le_quad1 (t := t / 2) (by linarith) (by linarith)
  have he : 𝒝 t = 𝒝 (t / 2) * 𝒝 (t / 2) := by
    rw [← 𝒻]; ring_nf
  have hpos := 𝒲 (t / 2)
  rw [he]
  have hB : 0 ≤ 1 + t / 2 + 3 / 4 * (t / 2) ^ 2 := by positivity
  calc 𝒝 (t / 2) * 𝒝 (t / 2) ≤ (1 + t / 2 + 3 / 4 * (t / 2) ^ 2) * (1 + t / 2 + 3 / 4 * (t / 2) ^ 2) :=
        mul_le_mul h h hpos.le hB
    _ ≤ 1 + t + 23 / 20 * t ^ 2 := by nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

theorem prod_bound (Q : Finset ℕ) (h : ℕ → ℝ) (x ε c κ : ℝ)
    (hQ : Q ⊆ (range ⌈x⌉₊).filter 𝒠) (hh : ∀ p, p.Prime → 0 ≤ h p) (hε : 0 < ε)
    (hc : ε * 𝒜 x ≤ c) (hκ : 0 ≤ κ)
    (hexp : ∀ t, 0 ≤ t → t ≤ c → 𝒝 t ≤ 1 + t + κ * t ^ 2) :
    ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) ≤ 𝒝 (ε * M1 h x + κ * ε ^ 2 * M2 h x) := by
  have hterm : ∀ q ∈ (range ⌈x⌉₊).filter 𝒠,
      0 ≤ h q * (ε * 𝒜 q + κ * (ε * 𝒜 q) ^ 2) ∧
      (q : ℝ) ^ ε - 1 ≤ ε * 𝒜 q + κ * (ε * 𝒜 q) ^ 2 ∧ 0 ≤ (q : ℝ) ^ ε - 1 := by
    intro q hq
    obtain ⟨hqr, hqp⟩ := mem_filter.mp hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
    have hlog0 : 0 ≤ 𝒜 q := 𝒿 hq1
    have hqx : (q : ℝ) < x := 𝓊.mp (mem_range.mp hqr)
    have hlogx : 𝒜 q ≤ 𝒜 x := 𝒤 (by linarith) hqx.le
    have ht0 : 0 ≤ ε * 𝒜 q := mul_nonneg hε.le hlog0
    have htc : ε * 𝒜 q ≤ c := (mul_le_mul_of_nonneg_left hlogx hε.le).trans hc
    refine ⟨mul_nonneg (hh q hqp) (by positivity), ?_, ?_⟩
    · rw [𝓒 (by linarith), mul_comm]
      have := hexp _ ht0 htc
      linarith
    · have := 𝓑 hq1 hε.le
      linarith
  calc ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1))
      ≤ ∏ q ∈ Q, 𝒝 (h q * (ε * 𝒜 q + κ * (ε * 𝒜 q) ^ 2)) := by
        refine prod_le_prod (fun q hq => ?_) (fun q hq => ?_)
        · have := hterm q (hQ hq)
          have := hh q (mem_filter.mp (hQ hq)).2
          nlinarith
        · have ht := hterm q (hQ hq)
          have := hh q (mem_filter.mp (hQ hq)).2
          calc 1 + h q * ((q : ℝ) ^ ε - 1) ≤ 1 + h q * (ε * 𝒜 q + κ * (ε * 𝒜 q) ^ 2) := by
                nlinarith
            _ ≤ _ := by linarith [𝒸 (h q * (ε * 𝒜 q + κ * (ε * 𝒜 q) ^ 2))]
    _ = 𝒝 (∑ q ∈ Q, h q * (ε * 𝒜 q + κ * (ε * 𝒜 q) ^ 2)) := (𝓣 _ _).symm
    _ ≤ 𝒝 (∑ q ∈ (range ⌈x⌉₊).filter 𝒠, h q * (ε * 𝒜 q + κ * (ε * 𝒜 q) ^ 2)) := by
        apply 𝒧.mpr
        exact sum_le_sum_of_subset_of_nonneg hQ fun q hq _ => (hterm q hq).1
    _ = 𝒝 (ε * M1 h x + κ * ε ^ 2 * M2 h x) := by
        congr 1
        rw [M1, M2, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun q _ => by ring

theorem abel_step (f : ℝ → ℝ) (hf : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b) (u : ℕ → ℝ)
    (hu : ∀ k, u (k + 1) ≤ u k) (hu0 : ∀ k, 0 ≤ u k) (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ u 0)
    (J : ℕ) :
    f v ≤ f (u J) + ∑ k ∈ range J, (f (u k) - f (u (k + 1))) * (if u (k + 1) < v then 1 else 0) := by
  induction J with
  | zero => simpa using hf v (u 0) hv0 hv
  | succ J ih =>
    rw [sum_range_succ]
    by_cases hJ : u (J + 1) < v
    · rw [if_pos hJ]; linarith
    · rw [if_neg hJ]
      replace hJ := not_lt.mp hJ
      have hnn : ∀ k ∈ range J, 0 ≤ (f (u k) - f (u (k + 1))) * (if u (k + 1) < v then 1 else 0) := by
        intro k _
        have := hf _ _ (hu0 (k + 1)) (hu k)
        split_ifs <;> nlinarith
      have := sum_nonneg hnn
      have := hf v (u (J + 1)) hv0 hJ
      linarith

theorem sum_kgeom (r : ℝ) (J : ℕ) :
    (∑ k ∈ range J, ((k : ℝ) + 1) * r ^ k) * (1 - r) ^ 2 = 1 - (J + 1) * r ^ J + J * r ^ (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring

theorem sum_kgeom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (J : ℕ) :
    ∑ k ∈ range J, ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have hid := sum_kgeom r J
  have hpos : 0 < (1 - r) ^ 2 := by have : 0 < 1 - r := by linarith
                                    positivity
  rw [le_div_iff₀ hpos, hid]
  have hrJ : 0 ≤ r ^ J := pow_nonneg h0 J
  have : (J : ℝ) * r ^ (J + 1) ≤ (J + 1) * r ^ J := by
    rw [pow_succ]
    have hJ : (0 : ℝ) ≤ J := 𝓔 J
    have h2 : (J : ℝ) * r ^ J * r ≤ J * r ^ J := mul_le_of_le_one_right (mul_nonneg hJ hrJ) h1.le
    have h3 : (J : ℝ) * (r ^ J * r) = J * r ^ J * r := by ring
    rw [h3]; linarith
  linarith

theorem sum_geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (J : ℕ) :
    ∑ k ∈ range J, r ^ k ≤ 1 / (1 - r) := by
  have hid : (∑ k ∈ range J, r ^ k) * (1 - r) = 1 - r ^ J := by
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, add_mul, ih]; ring
  rw [le_div_iff₀ (by linarith), hid]
  linarith [pow_nonneg h0 J]

/-- The dimension hypothesis in additive form. -/
def HS (h : ℕ → ℝ) (K z : ℝ) : Prop :=
  ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
    ∑ q ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), h q ≤
      2 * 𝒜 (𝒜 y / 𝒜 w) + K / 𝒜 w

theorem moment_generic (h : ℕ → ℝ) (K z x : ℝ) (hh : ∀ p, p.Prime → 0 ≤ h p) (hS : HS h K z)
    (hx2 : 2 ≤ x) (hxz : x ≤ z) (f : ℝ → ℝ) (hf : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b)
    (u : ℕ → ℝ) (hu : ∀ k, u (k + 1) ≤ u k) (hu0 : ∀ k, 0 ≤ u k) (hu00 : u 0 = 𝒜 x) (J : ℕ)
    (huJ : 𝒜 2 ≤ u J) (_hfJ0 : 0 ≤ f (u J)) (hfJ1 : f (u J) ≤ 1) :
    ∑ q ∈ (range ⌈x⌉₊).filter 𝒠, h q * f (𝒜 q) ≤
      (2 * 𝒜 (𝒜 x / 𝒜 2) + K / 𝒜 2) +
      ∑ k ∈ range J, (f (u k) - f (u (k + 1))) *
        (2 * 𝒜 (𝒜 x / u (k + 1)) + K / u (k + 1)) := by
  have hanti : Antitone u := antitone_nat_of_succ_le hu
  set Pr := (range ⌈x⌉₊).filter 𝒠 with hPr
  have hqprop : ∀ q ∈ Pr, 0 ≤ 𝒜 q ∧ 𝒜 q ≤ u 0 := by
    intro q hq
    obtain ⟨hqr, hqp⟩ := mem_filter.mp hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
    have hqx : (q : ℝ) < x := 𝓊.mp (mem_range.mp hqr)
    exact ⟨𝒿 hq1, hu00 ▸ 𝒤 (by linarith) hqx.le⟩
  set I : ℕ → ℕ → ℝ := fun k q => if u (k + 1) < 𝒜 q then 1 else 0 with hI
  set Δ : ℕ → ℝ := fun k => f (u k) - f (u (k + 1)) with hΔ
  have hΔnn : ∀ k, 0 ≤ Δ k := fun k => by
    simp only [hΔ]; linarith [hf _ _ (hu0 (k + 1)) (hu k)]
  have hsumh : ∑ q ∈ Pr, h q ≤ 2 * 𝒜 (𝒜 x / 𝒜 2) + K / 𝒜 2 := by
    have := hS 2 x le_rfl hx2 hxz
    have hfe : (range ⌈x⌉₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) ≤ p) = Pr := by
      rw [hPr]; refine filter_congr fun q _ => ?_
      constructor
      · exact fun h => h.1
      · intro hq; exact ⟨hq, by exact_mod_cast hq.two_le⟩
    rw [hfe] at this; exact this
  have hsumh0 : 0 ≤ ∑ q ∈ Pr, h q := sum_nonneg fun q hq => hh q (mem_filter.mp hq).2
  have hBk : ∀ k ∈ range J, ∑ q ∈ Pr, h q * I k q ≤
      2 * 𝒜 (𝒜 x / u (k + 1)) + K / u (k + 1) := by
    intro k hk
    have hkJ : k + 1 ≤ J := mem_range.mp hk
    have hu1 : 𝒜 2 ≤ u (k + 1) := huJ.trans (hanti hkJ)
    have hw2 : (2 : ℝ) ≤ 𝒝 (u (k + 1)) := by
      calc (2 : ℝ) = 𝒝 (𝒜 2) := (𝓋 (by norm_num)).symm
        _ ≤ _ := 𝒧.mpr hu1
    have hwx : 𝒝 (u (k + 1)) ≤ x := by
      calc 𝒝 (u (k + 1)) ≤ 𝒝 (u 0) := 𝒧.mpr (hanti (𝓎 _))
        _ = x := by rw [hu00, 𝓋 (by linarith)]
    have := hS (𝒝 (u (k + 1))) x hw2 hwx hxz
    rw [𝓵] at this
    refine le_trans ?_ this
    simp only [hI, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ => hh q (mem_filter.mp hq).2.1
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    obtain ⟨hqr, hqp⟩ := mem_filter.mp hq1
    refine mem_filter.mpr ⟨hqr, hqp, ?_⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    calc 𝒝 (u (k + 1)) ≤ 𝒝 (𝒜 q) := 𝒧.mpr hq2.le
      _ = q := 𝓋 hqpos
  calc ∑ q ∈ Pr, h q * f (𝒜 q)
      ≤ ∑ q ∈ Pr, (f (u J) * h q + ∑ k ∈ range J, Δ k * (h q * I k q)) := by
        refine sum_le_sum fun q hq => ?_
        have hab := abel_step f hf u hu hu0 (𝒜 q) (hqprop q hq).1 (hqprop q hq).2 J
        have hhq := hh q (mem_filter.mp hq).2
        calc h q * f (𝒜 q) ≤ h q * (f (u J) + ∑ k ∈ range J, Δ k * I k q) :=
              mul_le_mul_of_nonneg_left hab hhq
          _ = _ := by
              rw [mul_add, mul_sum]; congr 1
              · ring
              · exact sum_congr rfl fun k _ => by ring
    _ = f (u J) * ∑ q ∈ Pr, h q + ∑ k ∈ range J, Δ k * ∑ q ∈ Pr, h q * I k q := by
        rw [sum_add_distrib, ← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ ≤ _ := by
        apply add_le_add
        · nlinarith
        · exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hBk k hk) (hΔnn k)

theorem exists_J (L : ℝ) (hL : 𝒜 2 ≤ L) :
    ∃ J : ℕ, 𝒜 2 ≤ L * (99 / 100 : ℝ) ^ J ∧ L * (99 / 100 : ℝ) ^ J ≤ 1 := by
  have hl2 : 𝒜 2 < 0.6931471808 := 𝓰
  by_cases hL1 : L ≤ 1
  · exact ⟨0, by simpa using hL, by simpa using hL1⟩
  · push Not at hL1
    have hex : ∃ n : ℕ, L * (99 / 100 : ℝ) ^ n ≤ 1 := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / L by positivity)
        (show (99 / 100 : ℝ) < 1 by norm_num)
      refine ⟨n, ?_⟩
      rw [lt_div_iff₀ (by linarith)] at hn
      linarith
    classical
    set J := Nat.find hex with hJdef
    have hJspec : L * (99 / 100 : ℝ) ^ J ≤ 1 := Nat.find_spec hex
    have hJ0 : J ≠ 0 := by
      intro h0; rw [h0] at hJspec; simp at hJspec; linarith
    obtain ⟨j, hj⟩ : ∃ j, J = j + 1 := Nat.exists_eq_succ_of_ne_zero hJ0
    have hmin : ¬ (L * (99 / 100 : ℝ) ^ j ≤ 1) := Nat.find_min hex (by omega)
    push Not at hmin
    refine ⟨J, ?_, hJspec⟩
    rw [hj, pow_succ]
    nlinarith

theorem log_ratio_pow (L : ℝ) (hL : 0 < L) (k : ℕ) :
    𝒜 (L / (L * (99 / 100 : ℝ) ^ k)) = k * 𝒜 (100 / 99) := by
  rw [← 𝒺]; congr 1
  field_simp
  rw [← mul_pow]; norm_num

theorem moments (h : ℕ → ℝ) (K z x : ℝ) (hh : ∀ p, p.Prime → 0 ≤ h p) (hS : HS h K z)
    (hK : 0 ≤ K) (hx2 : 2 ≤ x) (hxz : x ≤ z) :
    M1 h x ≤ 200 / 99 * 𝒜 x +
        (2 * 𝒜 (𝒜 x / 𝒜 2) + K / 𝒜 2) +
        100 / 99 * K * 𝒜 (𝒜 x / 𝒜 2) ∧
    M2 h x ≤ 20000 / 19701 * 𝒜 x ^ 2 +
        (2 * 𝒜 (𝒜 x / 𝒜 2) + K / 𝒜 2) + 199 / 99 * K * 𝒜 x := by
  set L := 𝒜 x with hLdef
  have hlog2 : 0 < 𝒜 2 := 𝒩 (by norm_num)
  have hL2 : 𝒜 2 ≤ L := 𝒤 (by norm_num) hx2
  have hL : 0 < L := lt_of_lt_of_le hlog2 hL2
  obtain ⟨J, hJ1, hJ2⟩ := exists_J L hL2
  set ρ : ℝ := 99 / 100 with hρ
  set ℓ := 𝒜 (100 / 99) with hℓ
  have hℓup : ℓ ≤ 1 / 99 := by
    have := 𝒳 (show (0 : ℝ) < 100 / 99 by norm_num); linarith
  have hℓlo : 1 / 100 ≤ ℓ := by
    have := 𝕙 (show (0 : ℝ) < 100 / 99 by norm_num)
    norm_num at this ⊢; linarith
  set u : ℕ → ℝ := fun k => L * ρ ^ k with hu
  have hu1 : ∀ k, u (k + 1) ≤ u k := fun k => by
    have hp : 0 < L * ρ ^ k := by positivity
    have : L * ρ ^ (k + 1) = (L * ρ ^ k) * ρ := by ring
    simp only [hu]; rw [this]; exact mul_le_of_le_one_right hp.le (by norm_num [hρ])
  have hupos : ∀ k, 0 < u k := fun k => by simp only [hu]; positivity
  have hu00 : u 0 = L := by simp [hu]
  have hlogr : ∀ k, 𝒜 (L / u (k + 1)) = ((k : ℝ) + 1) * ℓ := fun k => by
    simp only [hu]; rw [log_ratio_pow L hL]; push_cast; ring
  -- bound on J
  have hJbound : (J : ℝ) ≤ 100 * 𝒜 (L / 𝒜 2) := by
    have h1 : (100 / 99 : ℝ) ^ J ≤ L / 𝒜 2 := by
      rw [le_div_iff₀ hlog2]
      have : (100 / 99 : ℝ) ^ J * (99 / 100) ^ J = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (show (0 : ℝ) < 100 / 99 by norm_num) J]
    have h2 := 𝒤 (by positivity) h1
    rw [𝒺] at h2
    nlinarith
  have hρs := sum_kgeom_le (r := ρ) (by norm_num) (by norm_num) J
  have hρ2s := sum_kgeom_le (r := ρ ^ 2) (by positivity) (by norm_num) J
  have hρg := sum_geom_le (r := ρ) (by norm_num) (by norm_num) J
  constructor
  · have hg := moment_generic h K z x hh hS hx2 hxz id (fun a b _ hab => hab) u hu1
      (fun k => (hupos k).le) hu00 J hJ1 (hupos J).le hJ2
    have hterm : ∀ k ∈ range J, (id (u k) - id (u (k + 1))) *
        (2 * 𝒜 (L / u (k + 1)) + K / u (k + 1)) =
        (2 * ℓ * L / 100) * (((k : ℝ) + 1) * ρ ^ k) + K / 99 := by
      intro k _
      rw [hlogr k]
      simp only [id, hu, pow_succ, hρ]
      have : (0 : ℝ) < (99 / 100) ^ k := by positivity
      field_simp
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hg
    have hM1 : M1 h x = ∑ q ∈ (range ⌈x⌉₊).filter 𝒠, h q * id (𝒜 q) := rfl
    rw [hM1]
    refine hg.trans ?_
    have e1 : 2 * ℓ * L / 100 * ∑ k ∈ range J, ((k : ℝ) + 1) * ρ ^ k ≤ 200 / 99 * L := by
      calc 2 * ℓ * L / 100 * ∑ k ∈ range J, ((k : ℝ) + 1) * ρ ^ k
          ≤ 2 * ℓ * L / 100 * (1 / (1 - ρ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hρs; positivity
        _ = 200 * ℓ * L := by rw [hρ]; norm_num; ring
        _ ≤ 200 / 99 * L := by nlinarith
    have e2 : (J : ℝ) * (K / 99) ≤ 100 / 99 * K * 𝒜 (L / 𝒜 2) := by
      nlinarith
    linarith
  · have hg := moment_generic h K z x hh hS hx2 hxz (fun a => a ^ 2)
      (fun a b ha hab => pow_le_pow_left₀ ha hab 2) u hu1
      (fun k => (hupos k).le) hu00 J hJ1 (by positivity) (by nlinarith [hupos J])
    have hterm : ∀ k ∈ range J, (u k ^ 2 - u (k + 1) ^ 2) *
        (2 * 𝒜 (L / u (k + 1)) + K / u (k + 1)) =
        (2 * ℓ * L ^ 2 * (199 / 10000)) * (((k : ℝ) + 1) * (ρ ^ 2) ^ k) +
          K * L * (199 / 9900) * ρ ^ k := by
      intro k _
      rw [hlogr k]
      simp only [hu, hρ]
      have hr : (0 : ℝ) < (99 / 100) ^ k := by positivity
      have e1 : ((99 / 100 : ℝ) ^ 2) ^ k = ((99 / 100 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
      have e2 : (99 / 100 : ℝ) ^ (k + 1) = (99 / 100 : ℝ) ^ k * (99 / 100) := pow_succ _ _
      rw [e1, e2]
      generalize (99 / 100 : ℝ) ^ k = r at hr ⊢
      field_simp
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum] at hg
    have hM2 : M2 h x = ∑ q ∈ (range ⌈x⌉₊).filter 𝒠, h q * (𝒜 q) ^ 2 := rfl
    rw [hM2]
    refine hg.trans ?_
    have e1 : 2 * ℓ * L ^ 2 * (199 / 10000) * ∑ k ∈ range J, ((k : ℝ) + 1) * (ρ ^ 2) ^ k ≤
        20000 / 19701 * L ^ 2 := by
      calc 2 * ℓ * L ^ 2 * (199 / 10000) * ∑ k ∈ range J, ((k : ℝ) + 1) * (ρ ^ 2) ^ k
          ≤ 2 * ℓ * L ^ 2 * (199 / 10000) * (1 / (1 - ρ ^ 2) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hρ2s; positivity
        _ = 2 * ℓ * L ^ 2 * (10000 / 199) := by rw [hρ]; norm_num; ring
        _ ≤ 20000 / 19701 * L ^ 2 := by nlinarith [sq_nonneg L]
    have e2 : K * L * (199 / 9900) * ∑ k ∈ range J, ρ ^ k ≤ 199 / 99 * K * L := by
      calc K * L * (199 / 9900) * ∑ k ∈ range J, ρ ^ k ≤ K * L * (199 / 9900) * (1 / (1 - ρ)) := by
            apply mul_le_mul_of_nonneg_left hρg; positivity
        _ = 199 / 99 * K * L := by rw [hρ]; norm_num; ring
    linarith

theorem moments_ev (h : ℕ → ℝ) (K z x : ℝ) (hh : ∀ p, p.Prime → 0 ≤ h p) (hS : HS h K z)
    (hK : 0 ≤ K) (hx2 : 2 ≤ x) (hxz : x ≤ z) (hL : (2000 * (1 + K)) ^ 2 ≤ 𝒜 x) :
    M1 h x ≤ 203 / 100 * 𝒜 x ∧ M2 h x ≤ 103 / 100 * 𝒜 x ^ 2 := by
  obtain ⟨h1, h2⟩ := moments h K z x hh hS hK hx2 hxz
  set L := 𝒜 x
  have hl2 := 𝔍
  have hl2' := 𝓰
  have hlog2 : 0 < 𝒜 2 := by linarith
  have hL0 : 0 ≤ L := le_trans (sq_nonneg _) hL
  set s := 𝒥 L with hsdef
  have hs : s ^ 2 = L := 𝕑 hL0
  have hs0 : 2000 * (1 + K) ≤ s := 𝕟 hL
  have hs1 : 1 ≤ s := by nlinarith
  have hL1 : 1 ≤ L := by nlinarith
  have hlogb : 𝒜 (L / 𝒜 2) ≤ 4 * s := by
    set y := L / 𝒜 2
    have hy0 : 0 < y := by positivity
    have hy4 : y ≤ (2 * s) ^ 2 := by
      rw [div_le_iff₀ hlog2]; nlinarith
    have hsy : 𝒥 y ≤ 2 * s := by
      calc 𝒥 y ≤ 𝒥 ((2 * s) ^ 2) := 𝕐 hy4
        _ = 2 * s := 𝕎 (by linarith)
    have hlsq : 𝒜 (𝒥 y) = 𝒜 y / 2 := 𝓾 hy0.le
    have := 𝒳 (𝕏.mpr hy0)
    linarith
  have hK2 : K / 𝒜 2 ≤ 2 * K := by
    rw [div_le_iff₀ hlog2]; nlinarith
  have hlogb0 : 0 ≤ 𝒜 (L / 𝒜 2) := by
    apply 𝒿; rw [le_div_iff₀ hlog2]; nlinarith
  have hKs : K * 𝒜 (L / 𝒜 2) ≤ K * (4 * s) := mul_le_mul_of_nonneg_left hlogb hK
  have P1 : 2000 * (1 + K) * s ≤ s * s := mul_le_mul_of_nonneg_right hs0 (by linarith)
  have P2 : K ≤ K * s := le_mul_of_one_le_right hK hs1
  have hLs : L = s * s := by rw [← hs]; ring
  have P4 : s ≤ L := by nlinarith
  have hL2000 : 2000 * (1 + K) ≤ L := by nlinarith
  have P3 : 2000 * (1 + K) * L ≤ L * L := mul_le_mul_of_nonneg_right hL2000 hL0
  have P5 : K ≤ K * L := le_mul_of_one_le_right hK hL1
  constructor
  · have e : 100 / 99 * K * 𝒜 (L / 𝒜 2) = 100 / 99 * (K * 𝒜 (L / 𝒜 2)) := by ring
    rw [e] at h1
    have hKs' : K * s = K * s := rfl
    nlinarith
  · have e : 199 / 99 * K * L = 199 / 99 * (K * L) := by ring
    rw [e] at h2
    have e2 : L ^ 2 = L * L := by ring
    rw [e2] at h2 ⊢
    linarith

/-- sifted sum by the primes `< m` -/
noncomputable def siftS (N : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → m ≤ p), a n

/-- Buchstab term -/
noncomputable def bterm (N : ℕ) (a : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q), a n

/-- product `V(m) = ∏_{p<m} (1 - h p)` -/
noncomputable def Vp (h : ℕ → ℝ) (m : ℕ) : ℝ := ∏ p ∈ (range m).filter 𝒠, (1 - h p)

theorem siftS_step (N : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    siftS N a m = siftS N a (m + 1) + (if m.Prime then bterm N a m else 0) := by
  unfold siftS bterm
  split_ifs with hm
  · rw [← sum_filter_add_sum_filter_not ((Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → m ≤ p))
      (fun n => m ∣ n), add_comm]
    congr 1
    · congr 1; ext n; simp only [mem_filter]
      constructor
      · rintro ⟨⟨hn, hP⟩, hmn⟩
        refine ⟨hn, fun p hp hpn => ?_⟩
        have := hP p hp hpn
        rcases this.lt_or_eq with h | h
        · omega
        · subst h; exact absurd hpn hmn
      · rintro ⟨hn, hP⟩
        refine ⟨⟨hn, fun p hp hpn => by have := hP p hp hpn; omega⟩, fun hmn => ?_⟩
        have := hP m hm hmn; omega
    · congr 1; ext n; simp only [mem_filter]; tauto
  · rw [add_zero]
    congr 1; ext n; simp only [mem_filter]
    constructor
    · rintro ⟨hn, hP⟩
      refine ⟨hn, fun p hp hpn => ?_⟩
      have := hP p hp hpn
      rcases this.lt_or_eq with h | h
      · omega
      · subst h; exact absurd hp hm
    · rintro ⟨hn, hP⟩
      exact ⟨hn, fun p hp hpn => by have := hP p hp hpn; omega⟩

theorem buchstab (N : ℕ) (a : ℕ → ℝ) (w m : ℕ) (hwm : w ≤ m) :
    siftS N a w = siftS N a m + ∑ p ∈ (Ico w m).filter 𝒠, bterm N a p := by
  induction m, hwm using 𝔟 with
  | base => simp
  | succ m hwm ih =>
    rw [ih, siftS_step N a m, 𝓸 hwm, filter_insert]
    split_ifs with hm
    · rw [sum_insert (by simp)]; ring
    · ring

theorem telescope (h : ℕ → ℝ) (w m : ℕ) (hwm : w ≤ m) :
    ∑ p ∈ (Ico w m).filter 𝒠, h p * Vp h p = Vp h w - Vp h m := by
  induction m, hwm using 𝔟 with
  | base => simp
  | succ m hwm ih =>
    rw [𝓸 hwm, filter_insert]
    unfold Vp at *
    rw [range_add_one, filter_insert]
    split_ifs with hm
    · rw [sum_insert (by simp), ih, prod_insert (by simp)]; ring
    · rw [ih]

theorem sum_moebius_divisors (k : ℕ) :
    ∑ d ∈ k.divisors, (𝒣 d : ℝ) = if k = 1 then 1 else 0 := by
  have h : ((𝒣 * 𝓪 : ArithmeticFunction ℤ)) k =
      (1 : ArithmeticFunction ℤ) k := by rw [𝓖]
  rw [𝓘] at h
  have hR : ∑ d ∈ k.divisors, (𝒣 d : ℝ) =
      (((1 : ArithmeticFunction ℤ) k : ℤ) : ℝ) := by exact_mod_cast h
  rw [hR]
  by_cases hk : k = 1
  · subst hk; simp
  · simp [hk, 𝓡 hk]

theorem legendre (N : ℕ) (a : ℕ → ℝ) (w : ℕ) :
    siftS N a w = ∑ d ∈ 𝒢 (∏ p ∈ (range w).filter 𝒠, p),
      (𝒣 d : ℝ) * ∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n := by
  set P := ∏ p ∈ (range w).filter 𝒠, p
  have hPp : ∀ p ∈ (range w).filter 𝒠, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hP0 : P ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hPp p hp).ne_zero
  have hind : ∀ n, (if (∀ p : ℕ, p.Prime → p ∣ n → w ≤ p) then (1 : ℝ) else 0) =
      ∑ d ∈ (𝒢 P).filter (· ∣ n), (𝒣 d : ℝ) := by
    intro n
    have hset : (𝒢 P).filter (· ∣ n) = 𝒢 (Nat.gcd P n) := by
      ext d; simp only [mem_filter, 𝒨, Nat.dvd_gcd_iff]
      have : Nat.gcd P n ≠ 0 := Nat.gcd_ne_zero_left hP0
      tauto
    rw [hset, sum_moebius_divisors]
    have hiff : (∀ p : ℕ, p.Prime → p ∣ n → w ≤ p) ↔ Nat.gcd P n = 1 := by
      rw [← 𝒬, 𝔀]
      constructor
      · intro H p hp
        rw [(hPp p hp).coprime_iff_not_dvd]
        intro hpn
        have := H p (hPp p hp) hpn
        have := mem_range.mp (mem_filter.mp hp).1
        omega
      · intro H p hp hpn
        by_contra hlt
        have hpm : p ∈ (range w).filter 𝒠 := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
        exact ((hp.coprime_iff_not_dvd).mp (H p hpm)) hpn
    simp only [hiff]
  unfold siftS
  rw [sum_filter]
  calc ∑ n ∈ Icc 1 N, (if ∀ p : ℕ, p.Prime → p ∣ n → w ≤ p then a n else 0)
      = ∑ n ∈ Icc 1 N, a n * ∑ d ∈ (𝒢 P).filter (· ∣ n), (𝒣 d : ℝ) := by
        refine sum_congr rfl fun n _ => ?_
        rw [← hind n]; split_ifs <;> simp
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ 𝒢 P, if d ∣ n then (𝒣 d : ℝ) * a n else 0 := by
        refine sum_congr rfl fun n _ => ?_
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum, sum_filter]

theorem legendre_lower (N : ℕ) (a : ℕ → ℝ) (X : ℝ) (h : ℕ → ℝ) (w : ℕ) :
    X * Vp h w - ∑ d ∈ 𝒢 (∏ p ∈ (range w).filter 𝒠, p),
      |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p| ≤ siftS N a w := by
  rw [legendre]
  set P := ∏ p ∈ (range w).filter 𝒠, p
  have hPp : ∀ p ∈ (range w).filter 𝒠, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hsq : Squarefree P := prod_squarefree _ hPp
  have hPF : P.primeFactors = (range w).filter 𝒠 := 𝓨 hPp
  set f := 𝓙 h
  have hf : f.IsMultiplicative := 𝓅 h
  have h1 := hf.prodPrimeFactors_one_sub_of_squarefree f hsq
  have hfp : ∀ p ∈ P.primeFactors, f p = h p := fun p hp => by
    have hp := 𝒡 hp
    simp only [f]; rw [𝒪 hp.ne_zero, hp.primeFactors,
      prod_singleton]
  have hfd : ∀ d ∈ P.divisors, f d = ∏ p ∈ d.primeFactors, h p := fun d hd => by
    simp only [f]; rw [𝒪 (𝔩 (𝓄 hd))]
  have hV : Vp h w = ∑ d ∈ P.divisors, (𝒣 d : ℝ) * ∏ p ∈ d.primeFactors, h p := by
    unfold Vp
    rw [← hPF, show ∏ p ∈ P.primeFactors, (1 - h p) = ∏ p ∈ P.primeFactors, (1 - f p) from
      prod_congr rfl (fun p hp => by rw [hfp p hp]), h1]
    exact sum_congr rfl fun d hd => by rw [hfd d hd]
  rw [hV, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  set r := (∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p
  have hA : (∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) = X * ∏ p ∈ d.primeFactors, h p + r := by ring
  rw [hA]
  have hmu : |(𝒣 d : ℝ)| ≤ 1 := by
    have := 𝔝 (n := d)
    exact_mod_cast this
  have : -(|r|) ≤ (𝒣 d : ℝ) * r := by
    have := abs_mul (𝒣 d : ℝ) r
    have h2 : |(𝒣 d : ℝ) * r| ≤ |r| := by
      rw [this]; exact mul_le_of_le_one_left (abs_nonneg _) hmu
    linarith [neg_abs_le ((𝒣 d : ℝ) * r)]
  nlinarith

theorem hyp_to_HS (h : ℕ → ℝ) (K z : ℝ) (hK : 0 ≤ K) (hh : ∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1)
    (hdim : ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
        (𝒜 y / 𝒜 w) ^ 2 * (1 + K / 𝒜 w)) : HS h K z := by
  intro w y hw hwy hyz
  have hdw := hdim w y hw hwy hyz
  set S := (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p)
  have hlw : 0 < 𝒜 w := 𝒩 (by linarith)
  have hly : 𝒜 w ≤ 𝒜 y := 𝒤 (by linarith) hwy
  have hpos : ∀ p ∈ S, 0 < (1 - h p)⁻¹ := fun p hp => by
    have := (hh p (mem_filter.mp hp).2.1).2; apply inv_pos.mpr; linarith
  have hstep : ∀ p ∈ S, h p ≤ 𝒜 ((1 - h p)⁻¹) := fun p hp => by
    have := (hh p (mem_filter.mp hp).2.1).2
    rw [𝕞]
    have := 𝒳 (show 0 < 1 - h p by linarith)
    linarith
  have hratio : 0 < 𝒜 y / 𝒜 w := div_pos (by linarith) hlw
  have hKw : 0 ≤ K / 𝒜 w := div_nonneg hK hlw.le
  calc ∑ p ∈ S, h p ≤ ∑ p ∈ S, 𝒜 ((1 - h p)⁻¹) := sum_le_sum hstep
    _ = 𝒜 (∏ p ∈ S, (1 - h p)⁻¹) := (𝕝 (fun p hp => (hpos p hp).ne')).symm
    _ ≤ 𝒜 ((𝒜 y / 𝒜 w) ^ 2 * (1 + K / 𝒜 w)) := 𝒤 (prod_pos hpos) hdw
    _ = 2 * 𝒜 (𝒜 y / 𝒜 w) + 𝒜 (1 + K / 𝒜 w) := by
        rw [𝓴 (by positivity) (by positivity), 𝒺]; push_cast; ring
    _ ≤ 2 * 𝒜 (𝒜 y / 𝒜 w) + K / 𝒜 w := by
        have := 𝒳 (show 0 < 1 + K / 𝒜 w by positivity)
        linarith

theorem exp_neg_one_lt : 𝒝 (-1) < 3 / 7 := by
  have := 𝔎
  rw [𝔃, inv_lt_comm₀ (𝒲 1) (by norm_num)]
  linarith

theorem exp_5702 : 290 ≤ 𝒝 (5702 / 1000) := by
  have h1 := 𝔎
  have h2 := 𝕍 (show (0 : ℝ) ≤ 7 / 10 by norm_num) 5
  simp [𝔂, 𝔨] at h2
  have h3 : 𝒝 5 = 𝒝 1 ^ 5 := by rw [← 𝔕]; norm_num
  have h4 : 𝒝 (5702 / 1000) ≥ 𝒝 5 * 𝒝 (7 / 10) := by
    rw [← 𝒻]; exact 𝒧.mpr (by norm_num)
  have h5 : (2.7182818283 : ℝ) ^ 5 ≤ 𝒝 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
  have h6 : (0 : ℝ) ≤ 𝒝 5 := (𝒲 5).le
  nlinarith

theorem cube_exp (u : ℝ) (hu : 1 ≤ u) : u ^ 3 * 𝒝 (-(31 / 2) * u) ≤ 𝒝 (-(31 / 2)) := by
  have h1 : u ≤ 𝒝 (31 / 6 * (u - 1)) := by
    have := 𝒸 (31 / 6 * (u - 1)); nlinarith
  have h2 : u ^ 3 ≤ 𝒝 (31 / 2 * (u - 1)) := by
    have : 𝒝 (31 / 2 * (u - 1)) = 𝒝 (31 / 6 * (u - 1)) ^ 3 := by
      rw [← 𝔕]; ring_nf
    rw [this]; exact pow_le_pow_left₀ (by linarith) h1 3
  have h3 : 𝒝 (31 / 2 * (u - 1)) * 𝒝 (-(31 / 2) * u) = 𝒝 (-(31 / 2)) := by
    rw [← 𝒻]; ring_nf
  calc u ^ 3 * 𝒝 (-(31 / 2) * u) ≤ 𝒝 (31 / 2 * (u - 1)) * 𝒝 (-(31 / 2) * u) :=
        mul_le_mul_of_nonneg_right h2 (𝒲 _).le
    _ = _ := h3

theorem err_subset (z D Y : ℝ) (hYD : Y * Y ≤ D) (hY0 : 0 ≤ Y) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) < z) (d : ℕ)
    (hd : d ∈ (𝒢 (∏ q ∈ Q, q)).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊)) :
    d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z) := by
  obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
  have hdP : d ∣ ∏ q ∈ Q, q := 𝒞 hd1
  have hsq : Squarefree (∏ q ∈ Q, q) := prod_squarefree Q fun q hq => (hQ q hq).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨𝓄 hd1, 𝒶 ?_⟩,
    hsq.squarefree_of_dvd hdP, fun p hp => ?_⟩
  · have hZ : (⌊Y⌋₊ : ℝ) ≤ Y := 𝒷 hY0
    have : (d : ℝ) ≤ ⌊Y⌋₊ * ⌊Y⌋₊ := by exact_mod_cast hd2
    nlinarith [𝓔 (α := ℝ) ⌊Y⌋₊]
  · have hpQ := mem_of_prime_dvd_prod (fun q hq => (hQ q hq).1) (𝒡 hp)
      ((𝒯 hp).trans hdP)
    exact (hQ p hpQ).2

theorem upper_main (K z : ℝ) (hK : 0 ≤ K) (hz2 : 2 ≤ z) (hLz : (2000 * (1 + K)) ^ 2 ≤ 𝒜 z)
    (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ) (ha : ∀ n, 0 ≤ a n) (hX : 0 ≤ X)
    (hh : ∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1)
    (hmult : ∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p) (hS : HS h K z)
    (hD : z ^ ((39 : ℝ) / 5) ≤ D) :
    ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n ≤
        7 / 4 * X * ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) +
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d| := by
  set L := 𝒜 z with hLdef
  have hz0 : 0 < z := by linarith
  have hL0 : 0 < L := 𝒩 (by linarith)
  have hh0 : ∀ p, p.Prime → 0 ≤ h p := fun p hp => (hh p hp).1
  set Q := ((range ⌈z⌉₊).filter 𝒠).filter (fun p => 0 < h p) with hQdef
  have hQ : ∀ q ∈ Q, q.Prime ∧ 0 < h q ∧ h q < 1 := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    have hp := (mem_filter.mp h1).2
    exact ⟨hp, h2, (hh q hp).2⟩
  have hQz : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) < z := fun q hq => by
    obtain ⟨h1, _⟩ := mem_filter.mp hq
    obtain ⟨h3, h4⟩ := mem_filter.mp h1
    exact ⟨h4, 𝓊.mp (mem_range.mp h3)⟩
  have hzD : 1 ≤ z ^ ((39 : ℝ) / 5) := 𝓑 (by linarith) (by norm_num)
  have hD1 : 1 ≤ D := hzD.trans hD
  set Y := 𝒥 D with hYdef
  have hY : 1 ≤ Y := 𝔔.mpr hD1
  have hYY : Y * Y = D := 𝓯 (by linarith)
  set ε := 1 / L with hεdef
  have hε : 0 < ε := by positivity
  have hlogD : 39 / 5 * L ≤ 𝒜 D := by
    have := 𝒤 (by positivity) hD
    rwa [𝓛 hz0] at this
  have hlogY : 𝒜 Y = 𝒜 D / 2 := 𝓾 (by linarith)
  have hQsub : Q ⊆ (range ⌈z⌉₊).filter 𝒠 := filter_subset _ _
  have hprod := prod_bound Q h z ε 1 (3 / 4) hQsub hh0 hε (by rw [hεdef]; field_simp; rfl)
    (by norm_num) (fun t h0 h1 => exp_le_quad1 h0 h1)
  obtain ⟨hm1, hm2⟩ := moments_ev h K z z hh0 hS hK hz2 le_rfl hLz
  set η := Y ^ (-ε) * ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) with hηdef
  have hprod0 : 0 ≤ ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) := prod_nonneg fun q hq => by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).1.one_lt.le
    have := 𝓑 hq1 hε.le
    have := (hQ q hq).2.1
    nlinarith
  have hη0 : 0 ≤ η := mul_nonneg (by positivity) hprod0
  have hη37 : η < 3 / 7 := by
    have hYe : Y ^ (-ε) = 𝒝 (𝒜 Y * (-ε)) := 𝓒 (by linarith) _
    have hexp : η ≤ 𝒝 (𝒜 Y * (-ε) + (ε * M1 h z + 3 / 4 * ε ^ 2 * M2 h z)) := by
      rw [𝒻, ← hYe]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have hE : 𝒜 Y * (-ε) + (ε * M1 h z + 3 / 4 * ε ^ 2 * M2 h z) ≤ -1 := by
      rw [hlogY, hεdef]
      have e1 : 𝒜 D / 2 * -(1 / L) = -(𝒜 D / L) / 2 := by ring
      have e2 : 1 / L * M1 h z = M1 h z / L := by ring
      have e3 : 3 / 4 * (1 / L) ^ 2 * M2 h z = 3 / 4 * (M2 h z / L ^ 2) := by ring
      rw [e1, e2, e3]
      have f1 : 39 / 5 ≤ 𝒜 D / L := by rw [le_div_iff₀ hL0]; linarith
      have f2 : M1 h z / L ≤ 203 / 100 := by rw [div_le_iff₀ hL0]; linarith
      have f3 : M2 h z / L ^ 2 ≤ 103 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    calc η ≤ _ := hexp
      _ ≤ 𝒝 (-1) := 𝒧.mpr hE
      _ < 3 / 7 := exp_neg_one_lt
  have hU := upper_concrete N a ha X hX h Q hQ Y ε hY hε (by linarith)
  rw [← hηdef] at hU
  -- main term
  have hVQ : ∏ q ∈ Q, (1 - h q) = ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) := by
    rw [hQdef]; apply prod_filter_of_ne
    intro p hp hne
    have := hh0 p (mem_filter.mp hp).2
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; apply hne; rw [← h1]; ring
  rw [hVQ] at hU
  set V := ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p)
  have hV0 : 0 ≤ V := prod_nonneg fun p hp => by linarith [(hh p (mem_filter.mp hp).2).2]
  have hmain : X * V / (1 - η) ≤ 7 / 4 * X * V := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ X * V := mul_nonneg hX hV0
    nlinarith
  -- error term
  set T := ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
    (3 : ℝ) ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  have herr : ∑ d ∈ (𝒢 (∏ q ∈ Q, q)).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊),
        (3 : ℝ) ^ d.primeFactors.card *
          |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p| ≤ T := by
    have hsq : Squarefree (∏ q ∈ Q, q) := prod_squarefree Q fun q hq => (hQ q hq).1
    rw [sum_congr rfl (g := fun d => (3 : ℝ) ^ d.primeFactors.card *
        |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|)]
    · exact sum_le_sum_of_subset_of_nonneg
        (fun d hd => err_subset z D Y (le_of_eq hYY) (by linarith) Q hQz d hd)
        (fun _ _ _ => by positivity)
    · intro d hd
      rw [hmult d (hsq.squarefree_of_dvd (𝒞 (mem_filter.mp hd).1))]
  have hsub : ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n ≤
      ∑ n ∈ (Icc 1 N).filter (fun n => ∀ q ∈ Q, ¬ q ∣ n), a n := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => ha n)
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn1, fun q hq hqn => ?_⟩
    have := hn2 q (hQz q hq).1 hqn
    linarith [(hQz q hq).2]
  linarith

/-- sifting primes below `p` with positive density -/
noncomputable def Qp (h : ℕ → ℝ) (p : ℕ) : Finset ℕ := ((range p).filter 𝒠).filter (fun q => 0 < h q)

/-- level set for the Buchstab terms -/
noncomputable def Sp (h : ℕ → ℝ) (D : ℝ) (p : ℕ) : Finset ℕ :=
  (𝒢 (∏ q ∈ Qp h p, q)).filter
    (· ≤ ⌊𝒥 (D / p)⌋₊ * ⌊𝒥 (D / p)⌋₊)

/-- remainder weight -/
noncomputable def Fm (N : ℕ) (a : ℕ → ℝ) (X : ℝ) (h : ℕ → ℝ) (m : ℕ) : ℝ :=
  (3 : ℝ) ^ m.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => m ∣ n), a n) - X * h m|

theorem Qp_prop {h : ℕ → ℝ} {p q : ℕ} (hq : q ∈ Qp h p) : q.Prime ∧ q < p ∧ 0 < h q := by
  unfold Qp at hq
  obtain ⟨h1, h2⟩ := mem_filter.mp hq
  obtain ⟨h3, h4⟩ := mem_filter.mp h1
  exact ⟨h4, mem_range.mp h3, h2⟩

theorem Sp_prime_lt {h : ℕ → ℝ} {D : ℝ} {p d : ℕ} (hd : d ∈ Sp h D p) :
    ∀ q ∈ d.primeFactors, q < p := by
  intro q hq
  have hdP : d ∣ ∏ q ∈ Qp h p, q := 𝒞 (mem_filter.mp hd).1
  have := mem_of_prime_dvd_prod (fun q hq => (Qp_prop hq).1) (𝒡 hq)
    ((𝒯 hq).trans hdP)
  exact (Qp_prop this).2.1

theorem Sp_sqf {h : ℕ → ℝ} {D : ℝ} {p d : ℕ} (hd : d ∈ Sp h D p) : Squarefree d :=
  (prod_squarefree _ (fun _ hq => (Qp_prop hq).1)).squarefree_of_dvd
    (𝒞 (mem_filter.mp hd).1)

theorem Sp_coprime {h : ℕ → ℝ} {D : ℝ} {p d : ℕ} (hp : p.Prime) (hd : d ∈ Sp h D p) :
    𝒬 p d := by
  rw [hp.coprime_iff_not_dvd]
  intro hpd
  have hd0 : d ≠ 0 := (Sp_sqf hd).ne_zero
  have := Sp_prime_lt hd p (𝓓.mpr ⟨hp, hpd, hd0⟩)
  omega

theorem Vp_split (h : ℕ → ℝ) (p m : ℕ) (hpm : p ≤ m) :
    Vp h m = Vp h p * ∏ q ∈ (range m).filter (fun q : ℕ => q.Prime ∧ (p : ℝ) ≤ q), (1 - h q) := by
  unfold Vp
  rw [← prod_filter_mul_prod_filter_not ((range m).filter 𝒠) (fun q => q < p)]
  congr 1
  · congr 1; ext q; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
  · congr 1; ext q; simp only [mem_filter, mem_range, not_lt, 𝔈]; tauto

set_option maxHeartbeats 4000000 in
theorem bterm_bound (K z : ℝ) (hK : 0 ≤ K) (hz2 : 2 ≤ z)
    (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ) (ha : ∀ n, 0 ≤ a n) (hX : 0 ≤ X)
    (hh : ∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1)
    (hmult : ∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p)
    (hdim : ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
        (𝒜 y / 𝒜 w) ^ 2 * (1 + K / 𝒜 w))
    (hS : HS h K z) (hD : z ^ ((31 : ℝ) / 2) ≤ D) (p : ℕ) (hp : p.Prime) (hpz : (p : ℝ) < z)
    (hLp : (2000 * (1 + K)) ^ 2 ≤ 𝒜 p) :
    bterm N a p ≤ X * h p * Vp h p +
      1 / 250 * X * Vp h ⌈z⌉₊ * (h p * 𝒜 p / 𝒜 z) +
      ∑ d ∈ Sp h D p, Fm N a X h (p * d) := by
  set L := 𝒜 z with hLdef
  set lp := 𝒜 (p : ℝ) with hlpdef
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp0 : 0 < lp := 𝒩 (by linarith)
  have hlpL : lp ≤ L := 𝒤 hp0 hpz.le
  have hL0 : 0 < L := lt_of_lt_of_le hlp0 hlpL
  have hh0 : ∀ q, q.Prime → 0 ≤ h q := fun q hq => (hh q hq).1
  have hhp0 := hh0 p hp
  set a' : ℕ → ℝ := fun n => if p ∣ n then a n else 0 with ha'def
  have ha' : ∀ n, 0 ≤ a' n := fun n => by simp only [ha'def]; split_ifs; exacts [ha n, le_rfl]
  set X' := X * h p
  have hX' : 0 ≤ X' := mul_nonneg hX hhp0
  set Q := Qp h p
  have hQ : ∀ q ∈ Q, q.Prime ∧ 0 < h q ∧ h q < 1 := fun q hq =>
    ⟨(Qp_prop hq).1, (Qp_prop hq).2.2, (hh q (Qp_prop hq).1).2⟩
  -- level
  have hz1 : (1 : ℝ) ≤ z := by linarith
  have hzD : z ≤ D := by
    have : z ^ (1 : ℝ) ≤ z ^ ((31 : ℝ) / 2) := 𝒴 hz1 (by norm_num)
    rw [𝔣] at this; linarith
  have hDp : 1 ≤ D / p := by rw [le_div_iff₀ hp0]; linarith
  set Y := 𝒥 (D / p) with hYdef
  have hY : 1 ≤ Y := 𝔔.mpr hDp
  have hlogY : 𝒜 Y = (𝒜 D - lp) / 2 := by
    rw [hYdef, 𝓾 (by linarith), 𝔥 (by linarith) hp0.ne']
  have hlogD : 31 / 2 * L ≤ 𝒜 D := by
    have := 𝒤 (by positivity) hD
    rwa [𝓛 (by linarith)] at this
  set ε := 2 / lp with hεdef
  have hε : 0 < ε := by positivity
  have hQsub : Q ⊆ (range ⌈(p : ℝ)⌉₊).filter 𝒠 := by
    rw [Nat.ceil_natCast]; intro q hq; exact (mem_filter.mp hq).1
  have hprod := prod_bound Q h (p : ℝ) ε 2 (23 / 20) hQsub hh0 hε
    (by rw [hεdef]; field_simp; rfl) (by norm_num) (fun t h0 h2 => exp_le_quad2 h0 h2)
  obtain ⟨hm1, hm2⟩ := moments_ev h K z p hh0 hS hK hp2 hpz.le hLp
  set η := Y ^ (-ε) * ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) with hηdef
  have hprod0 : 0 ≤ ∏ q ∈ Q, (1 + h q * ((q : ℝ) ^ ε - 1)) := prod_nonneg fun q hq => by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).1.one_lt.le
    have := 𝓑 hq1 hε.le
    have := (hQ q hq).2.1
    nlinarith
  have hη0 : 0 ≤ η := mul_nonneg (by positivity) hprod0
  set u := L / lp with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ hlp0]; linarith
  have hηE : η ≤ 𝒝 (9798 / 1000 - 31 / 2 * u) := by
    have hYe : Y ^ (-ε) = 𝒝 (𝒜 Y * (-ε)) := 𝓒 (by linarith) _
    have hexp : η ≤ 𝒝 (𝒜 Y * (-ε) + (ε * M1 h p + 23 / 20 * ε ^ 2 * M2 h p)) := by
      rw [𝒻, ← hYe]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    refine hexp.trans (𝒧.mpr ?_)
    rw [hlogY, hεdef, hudef]
    have e1 : (𝒜 D - lp) / 2 * -(2 / lp) = 1 - 𝒜 D / lp := by field_simp; ring
    have e2 : 2 / lp * M1 h p = 2 * (M1 h p / lp) := by ring
    have e3 : 23 / 20 * (2 / lp) ^ 2 * M2 h p = 23 / 5 * (M2 h p / lp ^ 2) := by ring
    rw [e1, e2, e3]
    have f1 : 31 / 2 * (L / lp) ≤ 𝒜 D / lp := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlogD hlp0.le
    have f2 : M1 h p / lp ≤ 203 / 100 := by rw [div_le_iff₀ hlp0]; linarith
    have f3 : M2 h p / lp ^ 2 ≤ 103 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hexp1 : 𝒝 (9798 / 1000 - 31 / 2) ≤ 1 / 290 := by
    have h1 := exp_5702
    have : 𝒝 (9798 / 1000 - 31 / 2) = (𝒝 (5702 / 1000))⁻¹ := by
      rw [← 𝔃]; norm_num
    rw [this, one_div]; exact inv_anti₀ (by norm_num) h1
  have hηsmall : η ≤ 1 / 290 := by
    refine hηE.trans ((𝒧.mpr ?_).trans hexp1); linarith
  have hU := upper_concrete N a' ha' X' hX' h Q hQ Y ε hY hε (by rw [← hηdef]; linarith)
  rw [← hηdef] at hU
  -- left side
  have hleft : bterm N a p ≤ ∑ n ∈ (Icc 1 N).filter (fun n => ∀ q ∈ Q, ¬ q ∣ n), a' n := by
    unfold bterm
    rw [sum_filter (p := fun n => ∀ q ∈ Q, ¬ q ∣ n)]
    rw [sum_filter]
    refine sum_le_sum fun n _ => ?_
    by_cases hc : p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q
    · rw [if_pos hc]
      have hc2 : ∀ q ∈ Q, ¬ q ∣ n := fun q hq hqn => by
        have := hc.2 q (Qp_prop hq).1 hqn; have := (Qp_prop hq).2.1; omega
      rw [if_pos hc2, ha'def]; simp only [if_pos hc.1]; exact le_rfl
    · rw [if_neg hc]; split_ifs; exacts [ha' n, le_rfl]
  -- main term
  have hVQ : ∏ q ∈ Q, (1 - h q) = Vp h p := by
    unfold Vp; apply prod_filter_of_ne
    intro q hq hne
    have := hh0 q (mem_filter.mp hq).2
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; apply hne; rw [← h1]; ring
  rw [hVQ] at hU
  have hVp0 : 0 ≤ Vp h p := prod_nonneg fun q hq => by linarith [(hh q (mem_filter.mp hq).2).2]
  -- compare Vp p with Vp mz
  set mz := ⌈z⌉₊
  have hpmz : p ≤ mz := by
    have : (p : ℝ) ≤ mz := hpz.le.trans (𝔭 z)
    exact_mod_cast this
  set R := ∏ q ∈ (range mz).filter (fun q : ℕ => q.Prime ∧ (p : ℝ) ≤ q), (1 - h q) with hRdef
  have hsplit := Vp_split h p mz hpmz
  rw [← hRdef] at hsplit
  have hRpos : 0 < R := prod_pos fun q hq => by linarith [(hh q (mem_filter.mp hq).2.1).2]
  have hRinv : R⁻¹ ≤ u ^ 2 * (1 + K / lp) := by
    have := hdim p z hp2 hpz.le le_rfl
    rw [prod_inv_distrib] at this
    exact this
  have hVpp : Vp h p ≤ Vp h mz * (u ^ 2 * (1 + K / lp)) := by
    rw [hsplit]
    calc Vp h p = Vp h p * R * R⁻¹ := by field_simp
      _ ≤ Vp h p * R * (u ^ 2 * (1 + K / lp)) :=
          mul_le_mul_of_nonneg_left hRinv (mul_nonneg hVp0 hRpos.le)
  have hKlp : K / lp ≤ 1 / 100 := by
    rw [div_le_iff₀ hlp0]; nlinarith
  have hVmz0 : 0 ≤ Vp h mz := prod_nonneg fun q hq => by linarith [(hh q (mem_filter.mp hq).2).2]
  -- key numeric bound
  have hcube := cube_exp u hu1
  have hE : u ^ 3 * 𝒝 (9798 / 1000 - 31 / 2 * u) ≤ 1 / 290 := by
    have : 𝒝 (9798 / 1000 - 31 / 2 * u) = 𝒝 (9798 / 1000) * 𝒝 (-(31 / 2) * u) := by
      rw [← 𝒻]; ring_nf
    rw [this]
    have h2 : 𝒝 (9798 / 1000) * 𝒝 (-(31 / 2)) = 𝒝 (9798 / 1000 - 31 / 2) := by
      rw [← 𝒻]; ring_nf
    calc u ^ 3 * (𝒝 (9798 / 1000) * 𝒝 (-(31 / 2) * u))
        = 𝒝 (9798 / 1000) * (u ^ 3 * 𝒝 (-(31 / 2) * u)) := by ring
      _ ≤ 𝒝 (9798 / 1000) * 𝒝 (-(31 / 2)) :=
          mul_le_mul_of_nonneg_left hcube (𝒲 _).le
      _ = _ := h2
      _ ≤ 1 / 290 := hexp1
  have hmainp : X' * Vp h p / (1 - η) ≤ X * h p * Vp h p +
      1 / 250 * X * Vp h mz * (h p * lp / L) := by
    have h1η : 0 < 1 - η := by linarith
    have hfrac : 1 / (1 - η) ≤ 1 + 290 / 289 * η := by
      rw [div_le_iff₀ h1η]; nlinarith [mul_nonneg hη0 (show 0 ≤ 1 / 290 - η by linarith)]
    have hlpL' : lp / L = 1 / u := by rw [hudef]; field_simp
    have hA : 0 ≤ X * h p := mul_nonneg hX hhp0
    calc X' * Vp h p / (1 - η) = X * h p * Vp h p * (1 / (1 - η)) := by ring
      _ ≤ X * h p * Vp h p * (1 + 290 / 289 * η) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg hA hVp0)
      _ = X * h p * Vp h p + X * h p * (Vp h p * η) * (290 / 289) := by ring
      _ ≤ X * h p * Vp h p + X * h p * (Vp h mz * (u ^ 2 * (1 + 1 / 100)) * 𝒝 (9798 / 1000 - 31 / 2 * u)) * (290 / 289) := by
          have hVη : Vp h p * η ≤ Vp h mz * (u ^ 2 * (1 + 1 / 100)) * 𝒝 (9798 / 1000 - 31 / 2 * u) := by
            calc Vp h p * η ≤ Vp h mz * (u ^ 2 * (1 + K / lp)) * 𝒝 (9798 / 1000 - 31 / 2 * u) :=
                  mul_le_mul hVpp hηE hη0 (by positivity)
              _ ≤ _ := by gcongr
          exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVη hA)
            (by norm_num)) _
      _ ≤ X * h p * Vp h p + 1 / 250 * X * Vp h mz * (h p * lp / L) := by
          have hl : h p * lp / L = h p * (1 / u) := by rw [mul_div_assoc, hlpL']
          rw [hl]
          have hu0 : 0 < u := by linarith
          set E := 𝒝 (9798 / 1000 - 31 / 2 * u)
          have key : u ^ 2 * (1 + 1 / 100) * E * (290 / 289) ≤ 1 / 250 * (1 / u) := by
            have e : u ^ 2 * (1 + 1 / 100) * E * (290 / 289) =
                (101 / 100 * (290 / 289)) * (u ^ 3 * E) * (1 / u) := by field_simp; ring
            rw [e]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hB : 0 ≤ X * h p * Vp h mz := mul_nonneg hA hVmz0
          have := mul_le_mul_of_nonneg_left key hB
          have e1 : X * h p * (Vp h mz * (u ^ 2 * (1 + 1 / 100)) * E) * (290 / 289) =
              X * h p * Vp h mz * (u ^ 2 * (1 + 1 / 100) * E * (290 / 289)) := by ring
          have e2 : 1 / 250 * X * Vp h mz * (h p * (1 / u)) = X * h p * Vp h mz * (1 / 250 * (1 / u)) := by
            ring
          rw [e1, e2]; linarith
  -- error term
  have herr : ∑ d ∈ (𝒢 (∏ q ∈ Q, q)).filter (· ≤ ⌊Y⌋₊ * ⌊Y⌋₊),
        (3 : ℝ) ^ d.primeFactors.card *
          |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a' n) - X' * ∏ q ∈ d.primeFactors, h q| ≤
      ∑ d ∈ Sp h D p, Fm N a X h (p * d) := by
    refine sum_le_sum fun d hd => ?_
    have hcop := Sp_coprime hp hd
    have hdsq := Sp_sqf hd
    have hd0 : d ≠ 0 := hdsq.ne_zero
    have hpdsq : Squarefree (p * d) := 𝓇.mpr ⟨hcop, hp.squarefree, hdsq⟩
    have hpf : (p * d).primeFactors = insert p d.primeFactors := by
      rw [𝔊 hp.ne_zero hd0, hp.primeFactors]; rfl
    have hpnot : p ∉ d.primeFactors := fun hpd => by have := Sp_prime_lt hd p hpd; omega
    unfold Fm
    have hA' : ∑ n ∈ (Icc 1 N).filter (d ∣ ·), a' n =
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => p * d ∣ n), a n := by
      rw [sum_filter, sum_filter]; refine sum_congr rfl fun n _ => ?_
      simp only [ha'def]
      by_cases h1 : p * d ∣ n
      · rw [if_pos h1, if_pos (dvd_of_mul_left_dvd h1), if_pos (dvd_of_mul_right_dvd h1)]
      · rw [if_neg h1]
        split_ifs with h2 h3
        · exact absurd (hcop.mul_dvd_of_dvd_of_dvd h3 h2) h1
        · rfl
        · rfl
    have hX'' : X' * ∏ q ∈ d.primeFactors, h q = X * h (p * d) := by
      rw [hmult _ hpdsq, hpf, prod_insert hpnot]; ring
    rw [hA', hX'']
    gcongr
    · norm_num
    · rw [hpf]; exact subset_insert p d.primeFactors
  have hfinal := hU.trans (add_le_add hmainp herr)
  linarith [hleft]

theorem Fm_nonneg (N : ℕ) (a : ℕ → ℝ) (X : ℝ) (h : ℕ → ℝ) (m : ℕ) : 0 ≤ Fm N a X h m := by
  unfold Fm; positivity

theorem err_inj (z D : ℝ) (N : ℕ) (a : ℕ → ℝ) (X : ℝ) (h : ℕ → ℝ) (w mz : ℕ)
    (hmz : ∀ p : ℕ, p < mz → (p : ℝ) < z) (hD0 : 0 < D) :
    ∑ p ∈ (Ico w mz).filter 𝒠, ∑ d ∈ Sp h D p, Fm N a X h (p * d) ≤
      ∑ m ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
        Fm N a X h m := by
  set S := (Ico w mz).filter 𝒠
  rw [← sum_sigma (s := S) (t := fun p => Sp h D p) (f := fun x => Fm N a X h (x.1 * x.2))]
  have hinj : ∀ x ∈ S.sigma (fun p => Sp h D p), ∀ y ∈ S.sigma (fun p => Sp h D p),
      (fun x : (_ : ℕ) × ℕ => x.1 * x.2) x = (fun x : (_ : ℕ) × ℕ => x.1 * x.2) y → x = y := by
    rintro ⟨p, d⟩ hx ⟨p', d'⟩ hy hxy
    simp only [mem_sigma] at hx hy
    simp only at hxy
    have hp := (mem_filter.mp hx.1).2
    have hp' := (mem_filter.mp hy.1).2
    have hpp : p = p' := by
      by_contra hne
      have h1 : p ∣ p' * d' := hxy ▸ dvd_mul_right p d
      have h2 : p' ∣ p * d := hxy.symm ▸ dvd_mul_right p' d'
      rcases (𝓗 hp).mp h1 with h3 | h3
      · exact hne ((𝒽 hp hp').mp h3)
      rcases (𝓗 hp').mp h2 with h4 | h4
      · exact hne ((𝒽 hp' hp).mp h4).symm
      have hd'0 := (Sp_sqf hy.2).ne_zero
      have hd0 := (Sp_sqf hx.2).ne_zero
      have l1 := Sp_prime_lt hy.2 p (𝓓.mpr ⟨hp, h3, hd'0⟩)
      have l2 := Sp_prime_lt hx.2 p' (𝓓.mpr ⟨hp', h4, hd0⟩)
      omega
    subst hpp
    have hdd : d = d' := 𝓿 hp.pos hxy
    subst hdd
    rfl
  rw [← sum_image (f := Fm N a X h) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => Fm_nonneg N a X h m)
  intro m hm
  obtain ⟨⟨p, d⟩, hx, rfl⟩ := mem_image.mp hm
  simp only [mem_sigma] at hx
  obtain ⟨hpS, hd⟩ := hx
  obtain ⟨hpI, hp⟩ := mem_filter.mp hpS
  have hpmz : p < mz := (mem_Ico.mp hpI).2
  have hdsq := Sp_sqf hd
  have hd0 : d ≠ 0 := hdsq.ne_zero
  have hcop := Sp_coprime hp hd
  simp only
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨𝓈.mpr (mul_ne_zero hp.ne_zero hd0), ?_⟩,
    𝓇.mpr ⟨hcop, hp.squarefree, hdsq⟩, ?_⟩
  · apply 𝒶
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hdZ : d ≤ ⌊𝒥 (D / p)⌋₊ * ⌊𝒥 (D / p)⌋₊ := (mem_filter.mp hd).2
    have hZ : (⌊𝒥 (D / p)⌋₊ : ℝ) ≤ 𝒥 (D / p) := 𝒷 (𝓢 _)
    have hZZ : (⌊𝒥 (D / p)⌋₊ : ℝ) * ⌊𝒥 (D / p)⌋₊ ≤ D / p := by
      calc (⌊𝒥 (D / p)⌋₊ : ℝ) * ⌊𝒥 (D / p)⌋₊ ≤ 𝒥 (D / p) * 𝒥 (D / p) :=
            mul_le_mul hZ hZ (𝓔 _) (𝓢 _)
        _ = D / p := 𝓯 (by positivity)
    have hd' : (d : ℝ) ≤ D / p := le_trans (by exact_mod_cast hdZ) hZZ
    push_cast
    calc (p : ℝ) * d ≤ p * (D / p) := mul_le_mul_of_nonneg_left hd' hp0.le
      _ = D := by field_simp
  · intro q hq
    rw [𝔊 hp.ne_zero hd0, hp.primeFactors] at hq
    rcases mem_union.mp hq with hq | hq
    · rw [mem_singleton.mp hq]; exact hmz p hpmz
    · have := Sp_prime_lt hd q hq
      exact hmz q (by omega)

set_option maxHeartbeats 4000000 in
theorem lower_main (K z : ℝ) (hK : 0 ≤ K) (hz2 : 2 ≤ z)
    (hLz : 𝒝 ((2000 * (1 + K)) ^ 2) + (2000 * (1 + K)) ^ 2 + 1 ≤ 𝒜 z)
    (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ) (ha : ∀ n, 0 ≤ a n) (hX : 0 ≤ X)
    (hh : ∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1)
    (hmult : ∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p)
    (hdim : ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
        (𝒜 y / 𝒜 w) ^ 2 * (1 + K / 𝒜 w))
    (hS : HS h K z) (hD : z ^ ((31 : ℝ) / 2) ≤ D) :
    99 / 100 * X * ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) -
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d| ≤
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n := by
  set L₀ := (2000 * (1 + K)) ^ 2 with hL₀
  set W₀ := 𝒝 L₀ with hW₀
  set L := 𝒜 z with hLdef
  have hL₀0 : 0 ≤ L₀ := sq_nonneg _
  have hW₀pos : 0 < W₀ := 𝒲 _
  have hz0 : 0 < z := by linarith
  have hL0 : 0 < L := by linarith
  have hLL₀ : L₀ ≤ L := by linarith
  have hh0 : ∀ p, p.Prime → 0 ≤ h p := fun p hp => (hh p hp).1
  set mz := ⌈z⌉₊ with hmzdef
  have hmz : ∀ p : ℕ, p < mz → (p : ℝ) < z := fun p hp => 𝓊.mp hp
  have hzW : W₀ ≤ z := by
    rw [hW₀, ← 𝓋 hz0]; exact 𝒧.mpr hLL₀
  -- D
  have hzD1 : 1 ≤ z ^ ((31 : ℝ) / 2) := 𝓑 (by linarith) (by norm_num)
  have hD0 : 0 < D := by linarith
  have hlogD : 31 / 2 * L ≤ 𝒜 D := by
    have := 𝒤 (by positivity) hD
    rwa [𝓛 hz0] at this
  have hlog4 : 0 < 𝒜 4 := 𝒩 (by norm_num)
  have hlog4' : 𝒜 4 < 2 := by
    have := 𝒳 (show (0:ℝ) < 4 by norm_num)
    have h2 := 𝓰
    have : 𝒜 4 = 2 * 𝒜 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝒺]; norm_num
    linarith
  set w := min ⌊𝒜 D / 𝒜 4⌋₊ mz with hwdef
  have hwmz : w ≤ mz := min_le_right _ _
  have hwW : W₀ ≤ (w : ℝ) := by
    rw [hwdef, Nat.cast_min]
    apply le_min
    · have h1 : W₀ + 1 ≤ 𝒜 D / 𝒜 4 := by
        rw [le_div_iff₀ hlog4]; nlinarith
      have := 𝓀 (𝒜 D / 𝒜 4)
      linarith
    · exact hzW.trans (𝔭 z)
  -- primorial bound
  set Pw := ∏ p ∈ (range w).filter 𝒠, p with hPw
  have hPwD : (Pw : ℝ) ≤ D := by
    have h1 : Pw ≤ primorial w := by
      unfold primorial
      apply 𝓥
      · intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
      · intro p hp _; exact (mem_filter.mp hp).2.one_lt.le
    have h2 := primorial_le_four_pow w
    have h3 : ((4 ^ w : ℕ) : ℝ) ≤ D := by
      push_cast
      have hw4 : (w : ℝ) ≤ 𝒜 D / 𝒜 4 := by
        calc (w : ℝ) ≤ ⌊𝒜 D / 𝒜 4⌋₊ := by exact_mod_cast min_le_left _ _
          _ ≤ _ := 𝒷 (div_nonneg (by linarith) hlog4.le)
      have : (4 : ℝ) ^ w = 𝒝 (w * 𝒜 4) := by
        rw [← 𝔑, 𝓒 (by norm_num)]; ring_nf
      rw [this, ← 𝓋 hD0]
      apply 𝒧.mpr
      rwa [le_div_iff₀ hlog4] at hw4
    calc (Pw : ℝ) ≤ ((4 ^ w : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      _ ≤ D := h3
  -- the target
  set T := ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
    (3 : ℝ) ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|
    with hTdef
  have hT : T = ∑ m ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
      Fm N a X h m := rfl
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  have htarget : ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n =
      siftS N a mz := by
    unfold siftS; congr 1; ext n; simp only [mem_filter]
    refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    exact Nat.ceil_le.symm
  rw [htarget]
  have hB := buchstab N a w mz hwmz
  have hLeg := legendre_lower N a X h w
  -- Legendre error
  have hErrL : ∑ d ∈ 𝒢 Pw,
      |(∑ n ∈ (Icc 1 N).filter (d ∣ ·), a n) - X * ∏ p ∈ d.primeFactors, h p| ≤ T := by
    have hPp : ∀ p ∈ (range w).filter 𝒠, p.Prime := fun p hp => (mem_filter.mp hp).2
    have hsq : Squarefree Pw := prod_squarefree _ hPp
    have hP0 : Pw ≠ 0 := hsq.ne_zero
    calc _ ≤ ∑ d ∈ 𝒢 Pw, Fm N a X h d := by
          refine sum_le_sum fun d hd => ?_
          unfold Fm
          rw [← hmult d (hsq.squarefree_of_dvd (𝒞 hd))]
          exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
      _ ≤ T := by
          rw [hT]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => Fm_nonneg N a X h m)
          intro d hd
          have hdP := 𝒞 hd
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨𝓄 hd, 𝒶 ?_⟩,
            hsq.squarefree_of_dvd hdP, fun q hq => ?_⟩
          · have := 𝓮 (𝓆 hP0) hdP
            calc (d : ℝ) ≤ Pw := by exact_mod_cast this
              _ ≤ D := hPwD
          · have hqP := (𝒯 hq).trans hdP
            have hqm := mem_of_prime_dvd_prod hPp (𝒡 hq) hqP
            have := mem_range.mp (mem_filter.mp hqm).1
            exact hmz q (by omega)
  -- Buchstab terms
  set Ps := (Ico w mz).filter 𝒠
  have hbt : ∀ p ∈ Ps, bterm N a p ≤ X * h p * Vp h p +
      1 / 250 * X * Vp h mz * (h p * 𝒜 p / L) + ∑ d ∈ Sp h D p, Fm N a X h (p * d) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hpw : w ≤ p := (mem_Ico.mp hpI).1
    have hpmz : p < mz := (mem_Ico.mp hpI).2
    have hpW : W₀ ≤ (p : ℝ) := hwW.trans (by exact_mod_cast hpw)
    have hlp : L₀ ≤ 𝒜 p := by
      rw [← 𝓵 L₀]; exact 𝒤 (𝒲 _) hpW
    exact bterm_bound K z hK hz2 N a h X D ha hX hh hmult hdim hS hD p hpp (hmz p hpmz) hlp
  have hsumB : ∑ p ∈ Ps, bterm N a p ≤ X * (Vp h w - Vp h mz) +
      1 / 250 * X * Vp h mz * ((∑ p ∈ Ps, h p * 𝒜 p) / L) +
      ∑ p ∈ Ps, ∑ d ∈ Sp h D p, Fm N a X h (p * d) := by
    refine (sum_le_sum hbt).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib]
    congr 1; congr 1
    · rw [← telescope h w mz hwmz, mul_sum]; exact sum_congr rfl fun p _ => by ring
    · rw [sum_div, mul_sum]
  have hErrB := err_inj z D N a X h w mz hmz hD0
  rw [← hT] at hErrB
  have hM1 : ∑ p ∈ Ps, h p * 𝒜 p ≤ 203 / 100 * L := by
    have := (moments_ev h K z z hh0 hS hK hz2 le_rfl (by linarith)).1
    refine le_trans ?_ this
    unfold M1
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
    · intro p hp
      obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hpI).2, hpp⟩
    · have hpp := (mem_filter.mp hp).2
      exact mul_nonneg (hh0 p hpp) (𝒿 (by exact_mod_cast hpp.one_lt.le))
  have hVmz0 : 0 ≤ Vp h mz := prod_nonneg fun q hq => by linarith [(hh q (mem_filter.mp hq).2).2]
  have hXV : 0 ≤ X * Vp h mz := mul_nonneg hX hVmz0
  have hfrac : (∑ p ∈ Ps, h p * 𝒜 p) / L ≤ 203 / 100 := by
    rw [div_le_iff₀ hL0]; linarith
  have hlast : 1 / 250 * X * Vp h mz * ((∑ p ∈ Ps, h p * 𝒜 p) / L) ≤
      1 / 250 * X * Vp h mz * (203 / 100) := by
    apply mul_le_mul_of_nonneg_left hfrac; positivity
  have hVdef : Vp h mz = ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) := rfl
  rw [← hVdef]
  nlinarith

theorem sieve2 :
  ∀ K : ℝ, 0 ≤ K → ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z → ∀ (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ),
    (∀ n, 0 ≤ a n) → 0 ≤ X → (∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1) →
    (∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p) →
    (∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
        (𝒜 y / 𝒜 w) ^ 2 * (1 + K / 𝒜 w)) →
    (z ^ ((39 : ℝ) / 5) ≤ D →
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n ≤
        7 / 4 * X * ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) +
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|) ∧
    (z ^ ((31 : ℝ) / 2) ≤ D →
      99 / 100 * X * ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) -
        2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d| ≤
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n) := by
  intro K hK
  set L₀ := (2000 * (1 + K)) ^ 2 with hL₀
  refine ⟨max 2 (𝒝 (𝒝 L₀ + L₀ + 1)), ?_⟩
  intro z hz N a h X D ha hX hh hmult hdim
  have hz2 : 2 ≤ z := (le_max_left _ _).trans hz
  have hzE : 𝒝 (𝒝 L₀ + L₀ + 1) ≤ z := (le_max_right _ _).trans hz
  have hLz : 𝒝 L₀ + L₀ + 1 ≤ 𝒜 z := by
    rw [← 𝓵 (𝒝 L₀ + L₀ + 1)]
    exact 𝒤 (𝒲 _) hzE
  have hL₀0 : 0 ≤ L₀ := sq_nonneg _
  have hLz' : L₀ ≤ 𝒜 z := by linarith [𝒲 L₀]
  have hS := hyp_to_HS h K z hK hh hdim
  refine ⟨fun hD => ?_, fun hD => ?_⟩
  · exact upper_main K z hK hz2 hLz' N a h X D ha hX hh hmult hS hD
  · exact lower_main K z hK hz2 hLz N a h X D ha hX hh hmult hdim hS hD


end Sieve2




open scoped Classical
open Finset

namespace SmoothQ

open Nat in
theorem cb_le (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Ioc n (2 * n)).filter 𝒠).card := by
  have n_pos : 0 < n := (𝓎 _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let f x := x ^ n.centralBinom.factorization x
  have hsplit := 𝓧 (𝓉 (2 * n + 1))
    (fun p => p ≤ 2 * n / 3) f
  rw [prod_pow_factorization_centralBinom] at hsplit
  rw [← hsplit]
  apply mul_le_mul'
  · -- small primes
    have hsm : ∏ x ∈ (𝓉 (2 * n + 1)).filter (fun p => p ≤ 2 * n / 3), f x =
        ∏ x ∈ 𝓉 (2 * n / 3 + 1), f x := by
      congr 1; ext p; simp only [mem_filter, mem_range]; constructor
      · rintro ⟨_, h⟩; omega
      · intro h; constructor <;> omega
    rw [hsm]
    let S := {p ∈ 𝓉 (2 * n / 3 + 1) | 𝒠 p}
    have : ∏ x ∈ S, f x = ∏ x ∈ 𝓉 (2 * n / 3 + 1), f x := by
      refine 𝕀 fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← 𝓧 S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (𝓦 fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (𝒦 1 (sqrt (2 * n))).card = sqrt (2 * n) := by rw [card_Icc, 𝔓]
      rw [𝕂]
      refine pow_right_mono₀ n2_pos ((𝕅 fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := 𝓏.1 hx
      exact 𝕃.mpr ⟨(𝓏.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (𝓦 fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := 𝓏.1 hp
        refine (pow_right_mono₀ (𝓏.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine 𝓥 (𝕄 _ _) ?_
      exact fun p hp _ => (𝓏.1 hp).2.one_lt.le
  · -- large primes
    calc ∏ x ∈ (𝓉 (2 * n + 1)).filter (fun p => ¬ p ≤ 2 * n / 3), f x
        ≤ ∏ x ∈ (𝓉 (2 * n + 1)).filter (fun p => ¬ p ≤ 2 * n / 3),
            (if x ∈ (Ioc n (2 * n)).filter 𝒠 then 2 * n else 1) := by
          apply 𝓦
          intro p hp
          simp only [mem_filter, mem_range, not_le] at hp
          have h3 : 2 * n < 3 * p := by
            have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).1 hp.2; linarith
          by_cases hpr : p.Prime
          · by_cases hpn : p ≤ n
            · have : f p = 1 := by
                dsimp only [f]
                rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hpn h3, pow_zero]
              rw [this]; split_ifs <;> omega
            · rw [if_pos (by simp only [mem_filter, mem_Ioc]; exact ⟨⟨by omega, by omega⟩, hpr⟩)]
              exact pow_factorization_choose_le (mul_pos two_pos n_pos)
          · have : f p = 1 := by
              dsimp only [f]; rw [factorization_eq_zero_of_not_prime _ hpr, pow_zero]
            rw [this]; split_ifs <;> omega
      _ = (2 * n) ^ (((𝓉 (2 * n + 1)).filter (fun p => ¬ p ≤ 2 * n / 3)).filter
            (fun x => x ∈ (Ioc n (2 * n)).filter 𝒠)).card := by
          rw [← 𝕁, prod_const]
      _ ≤ _ := by
          apply pow_right_mono₀ n2_pos
          apply card_le_card
          intro p hp
          simp only [mem_filter] at hp
          simpa only [mem_filter] using hp.2

theorem cb_real (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) * 𝒜 4 ≤ 𝒜 n + 𝒥 (2 * n) * 𝒜 (2 * n) +
      (2 * n / 3) * 𝒜 4 +
      (((Ioc n (2 * n)).filter 𝒠).card : ℝ) * 𝒜 (2 * n) := by
  have h1 := Nat.four_pow_lt_mul_centralBinom n hn
  have h2 := cb_le n (by omega)
  have h3 : 4 ^ n ≤ n * ((2 * n) ^ 𝔇 (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Ioc n (2 * n)).filter 𝒠).card) :=
    h1.le.trans (𝓭 _ h2)
  have h4 : ((4 ^ n : ℕ) : ℝ) ≤ ((n * ((2 * n) ^ 𝔇 (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Ioc n (2 * n)).filter 𝒠).card) : ℕ) : ℝ) := by exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2n : (1 : ℝ) ≤ 2 * n := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hl := 𝒤 (by positivity) h4
  push_cast at hl
  rw [𝒺, 𝓴 (by positivity) (by positivity), 𝓴 (by positivity) (by positivity), 𝓴 (by positivity) (by positivity), 𝒺, 𝒺, 𝒺] at hl
  have hlog2n : 0 ≤ 𝒜 (2 * n) := 𝒿 h2n
  have hs : ((𝔇 (2 * n) : ℕ) : ℝ) ≤ 𝒥 (2 * n) := by
    rw [𝔦 (by positivity) (by positivity)]
    have := Nat.sqrt_le' (2 * n)
    have : ((𝔇 (2 * n) ^ 2 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hd : (((2 * n / 3 : ℕ)) : ℝ) ≤ 2 * n / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    have := 𝔏 (2 * n) 3
    have : (((2 * n / 3) * 3 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hl4 : 0 ≤ 𝒜 4 := 𝒿 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hs hlog2n, mul_le_mul_of_nonneg_right hd hl4]

/-- Dyadic Chebyshev lower bound. -/
theorem dyadic : ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z →
    z / (10 * 𝒜 z) ≤
      (((Iic ⌊z⌋₊).filter (fun q : ℕ => q.Prime ∧ z / 2 < q)).card : ℝ) := by
  have hev := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨x₁, hx₁⟩ := 𝓠.1 hev
  refine ⟨max 100 (2 * x₁ + 2), fun z hz => ?_⟩
  have hz100 : 100 ≤ z := (le_max_left _ _).trans hz
  have hzx : 2 * x₁ + 2 ≤ z := (le_max_right _ _).trans hz
  set n := ⌊z / 2⌋₊ with hn
  have hz0 : 0 ≤ z / 2 := by linarith
  have hnle : (n : ℝ) ≤ z / 2 := 𝒷 hz0
  have hnlt : z / 2 < n + 1 := 𝓀 _
  have hn4 : 4 ≤ n := 𝒶 (by norm_num; linarith)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have key := cb_real n hn4
  -- error terms
  set y : ℝ := 2 * n with hy
  have hy1 : x₁ ≤ y := by linarith
  have hlogy := hx₁ y hy1
  have hy0 : 0 < y := by linarith
  have hly0 : 0 ≤ 𝒜 y := 𝒿 (by linarith)
  rw [𝒰, 𝒰, abs_of_nonneg hly0,
    abs_of_nonneg (𝓂 hy0.le _)] at hlogy
  have hsq : 𝒥 y = y ^ (1 / 2 : ℝ) := 𝓶 y
  have hsqy : 𝒥 y * 𝒥 y = y := 𝓯 hy0.le
  have hsy : 𝒥 y ≤ y := by
    rw [𝔐 (by linarith)]; nlinarith
  have e1 : 𝒥 y * 𝒜 y ≤ y / 100 := by
    rw [← hsq] at hlogy
    have := mul_le_mul_of_nonneg_left hlogy (𝓢 y)
    nlinarith
  have e2 : 𝒜 n ≤ y / 100 := by
    have : 𝒜 n ≤ 𝒜 y := 𝒤 (by linarith) (by linarith)
    rw [← hsq] at hlogy
    linarith
  have hl4 : (1.38 : ℝ) ≤ 𝒜 4 := by
    have := 𝔍
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝒺]; push_cast; linarith
  set k : ℝ := (((Ioc n (2 * n)).filter 𝒠).card : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  have hky : (3 / 10) * n ≤ k * 𝒜 y := by nlinarith
  have hlyz : 𝒜 y ≤ 𝒜 z := 𝒤 hy0 (by linarith)
  have hlz : 0 < 𝒜 z := 𝒩 (by linarith)
  have hsub : (Ioc n (2 * n)).filter 𝒠 ⊆
      (Iic ⌊z⌋₊).filter (fun q : ℕ => q.Prime ∧ z / 2 < q) := by
    intro p hp
    simp only [mem_filter, mem_Ioc, mem_Iic] at hp ⊢
    refine ⟨𝒶 ?_, hp.2, ?_⟩
    · have : (p : ℝ) ≤ 2 * n := by exact_mod_cast hp.1.2
      linarith
    · have : (n : ℝ) + 1 ≤ p := by exact_mod_cast hp.1.1
      linarith
  have hcard : k ≤ (((Iic ⌊z⌋₊).filter (fun q : ℕ => q.Prime ∧ z / 2 < q)).card : ℝ) := by
    rw [hk]; exact_mod_cast card_le_card hsub
  have hkz : (3 / 10) * n ≤ k * 𝒜 z := hky.trans (mul_le_mul_of_nonneg_left hlyz hk0)
  rw [div_le_iff₀ (by positivity)]
  nlinarith


theorem roots_mul (m a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    haveI : NeZero a := ⟨ha⟩
    haveI : NeZero b := ⟨hb⟩
    haveI : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
    (univ.filter (fun r : ZMod (a * b) => r * ((m : ZMod (a * b)) * r + 1) = 0)).card =
      (univ.filter (fun r : ZMod a => r * ((m : ZMod a) * r + 1) = 0)).card *
      (univ.filter (fun r : ZMod b => r * ((m : ZMod b) * r + 1) = 0)).card := by
  haveI : NeZero a := ⟨ha⟩
  haveI : NeZero b := ⟨hb⟩
  haveI : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  set e := 𝕉 h
  rw [← card_product, ← card_map e.toEquiv.toEmbedding]
  congr 1
  ext ⟨u, v⟩
  rw [mem_map_equiv]
  simp only [mem_filter, mem_univ, true_and, mem_product]
  set r := e.toEquiv.symm (u, v) with hr
  have her : e r = (u, v) := by
    rw [hr]; exact e.toEquiv.apply_symm_apply (u, v)
  have key : e (r * ((m : ZMod (a * b)) * r + 1)) = (u * ((m : ZMod a) * u + 1), v * ((m : ZMod b) * v + 1)) := by
    rw [map_mul, map_add, map_mul, map_one, map_natCast, her]
    rfl
  constructor
  · intro h0
    rw [h0, map_zero] at key
    exact ⟨(Prod.ext_iff.1 key).1.symm, (Prod.ext_iff.1 key).2.symm⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at key
    exact (map_eq_zero_iff e e.injective).1 key

theorem roots_prime (m p : ℕ) (hp : p.Prime) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (univ.filter (fun r : ZMod p => r * ((m : ZMod p) * r + 1) = 0)).card =
      (if p ∣ m then 1 else 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hpm : p ∣ m
  · rw [if_pos hpm]
    have : (m : ZMod p) = 0 := (𝓍 m p).2 hpm
    rw [card_eq_one]
    refine ⟨0, ?_⟩
    ext r; simp [this]
  · rw [if_neg hpm]
    have hm : (m : ZMod p) ≠ 0 := fun h => hpm ((𝓍 m p).1 h)
    rw [card_eq_two]
    refine ⟨0, -(m : ZMod p)⁻¹, ?_, ?_⟩
    · intro h; exact (inv_ne_zero hm) (neg_eq_zero.1 h.symm)
    · ext r
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · right; field_simp; linear_combination h
      · rintro (h | h)
        · exact Or.inl h
        · right; rw [h]; field_simp; ring

theorem roots_sqfree (m : ℕ) : ∀ d : ℕ, (hd : d ≠ 0) → Squarefree d →
    haveI : NeZero d := ⟨hd⟩
    (univ.filter (fun r : ZMod d => r * ((m : ZMod d) * r + 1) = 0)).card =
      ∏ p ∈ d.primeFactors, (if p ∣ m then 1 else 2) := by
  intro d
  induction d using Nat.recOnPrimeCoprime with
  | zero => intro h; exact absurd rfl h
  | prime_pow p n hp =>
    intro hd hsq
    rcases n with _ | _ | n
    · haveI : NeZero (p ^ 0) := ⟨hd⟩
      rw [show (p ^ 0).primeFactors = ∅ by simp, prod_empty]
      apply le_antisymm
      · calc _ ≤ (univ : Finset (ZMod (p ^ 0))).card := card_le_card (filter_subset _ _)
          _ = p ^ 0 := by rw [card_univ, 𝕊]
          _ = 1 := pow_zero p
      · apply card_pos.2; exact ⟨0, mem_filter.2 ⟨mem_univ _, zero_mul _⟩⟩
    · have hp' : (p ^ (0 + 1)).Prime := by simpa using hp
      rw [hp'.primeFactors, prod_singleton]
      exact roots_prime m _ hp'
    · exfalso
      have : p * p ∣ p ^ (n + 2) := ⟨p ^ n, by ring⟩
      exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p this))
  | coprime a b ha hb hab iha ihb =>
    intro hd hsq
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [hab.primeFactors_mul, prod_union hab.disjoint_primeFactors,
      ← iha ha0 (Squarefree.of_mul_left hsq), ← ihb hb0 (Squarefree.of_mul_right hsq)]
    exact roots_mul m a b ha0 hb0 hab

theorem count_res (d x v : ℕ) (hd : 0 < d) :
    |(((Icc 1 x).filter (fun n => n ≡ v [MOD d])).card : ℝ) - x / d| ≤ 2 := by
  have hc := Nat.count_modEq_card (x + 1) hd v
  rw [Nat.count_eq_card_filter_range] at hc
  set A := ((Icc 1 x).filter (fun n => n ≡ v [MOD d])).card
  set B := ((range (x + 1)).filter (fun n => n ≡ v [MOD d])).card
  have h1 : A ≤ B := by
    apply card_le_card; intro n hn; simp only [mem_filter, mem_Icc, mem_range] at hn ⊢
    exact ⟨by omega, hn.2⟩
  have h2 : B ≤ A + 1 := by
    have : (range (x + 1)).filter (fun n => n ≡ v [MOD d]) ⊆
        insert 0 ((Icc 1 x).filter (fun n => n ≡ v [MOD d])) := by
      intro n hn; simp only [mem_filter, mem_Icc, mem_range, mem_insert] at hn ⊢
      rcases 𝓲 n with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨⟨h0, by omega⟩, hn.2⟩
    exact (card_le_card this).trans (card_insert_le _ _)
  set N := (x + 1) / d
  have hN1 : N * d ≤ x + 1 := 𝔏 _ _
  have hN2 : x + 1 < (N + 1) * d := by
    have h := Nat.lt_div_mul_add (a := x + 1) hd
    show x + 1 < ((x + 1) / d + 1) * d
    rw [add_mul, one_mul]; exact h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have r1 : (N : ℝ) * d ≤ x + 1 := by exact_mod_cast hN1
  have r2 : (x : ℝ) + 1 < (N + 1) * d := by exact_mod_cast hN2
  have rA : (A : ℝ) ≤ B := by exact_mod_cast h1
  have rB : (B : ℝ) ≤ A + 1 := by exact_mod_cast h2
  have hB : (B : ℝ) ≤ N + 1 ∧ (N : ℝ) ≤ B := by
    rw [hc]; split_ifs <;> push_cast <;> constructor <;> linarith
  rw [abs_le]
  have e1 : (x : ℝ) / d ≤ N + 1 := by rw [div_le_iff₀ hdR]; nlinarith
  have e2' : (N : ℝ) - 1 ≤ x / d := by rw [le_div_iff₀ hdR]; nlinarith
  have e2 : (N : ℝ) ≤ x / d + 1 := by linarith
  constructor <;> linarith [hB.1, hB.2]

/-- Remainder for the sequence `n (m n + 1)`. -/
theorem rem_pairs (m x d : ℕ) (hd : Squarefree d) :
    |(((Icc 1 x).filter (fun n => d ∣ n * (m * n + 1))).card : ℝ) -
        x * ∏ p ∈ d.primeFactors, ((if p ∣ m then 1 else 2) / (p : ℝ))| ≤
      2 * 2 ^ d.primeFactors.card := by
  have hd0 : d ≠ 0 := hd.ne_zero
  haveI : NeZero d := ⟨hd0⟩
  set S := univ.filter (fun r : ZMod d => r * ((m : ZMod d) * r + 1) = 0) with hS
  have hcardS := roots_sqfree m d hd0 hd
  have hmaps : ((Icc 1 x).filter (fun n => d ∣ n * (m * n + 1)) : Set ℕ).MapsTo
      (fun n : ℕ => (n : ZMod d)) S := by
    intro n hn
    simp only [coe_filter, 𝓜] at hn
    simp only [hS, coe_filter, mem_univ, true_and, 𝓜]
    have := (𝓍 (n * (m * n + 1)) d).2 hn.2
    push_cast at this; exact this
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ s ∈ S, ((Icc 1 x).filter (fun n => d ∣ n * (m * n + 1))).filter
      (fun n : ℕ => ((n : ℕ) : ZMod d) = s) = (Icc 1 x).filter (fun n => n ≡ s.val [MOD d]) := by
    intro s hs
    simp only [hS, mem_filter, mem_univ, true_and] at hs
    ext k
    simp only [mem_filter]
    have hiff : ((k : ℕ) : ZMod d) = s ↔ k ≡ s.val [MOD d] := by
      rw [← 𝕈, 𝕇]
    rw [← hiff]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [← 𝓍]; push_cast; rw [h3]; exact hs
  rw [sum_congr rfl (fun s hs => by rw [hfib s hs])]
  have hprod : x * ∏ p ∈ d.primeFactors, ((if p ∣ m then 1 else 2) / (p : ℝ)) =
      ∑ s ∈ S, (x : ℝ) / d := by
    have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← 𝒼 hd]
      push_cast; rfl
    rw [sum_const, nsmul_eq_mul, hcardS, prod_div_distrib, hdprod]
    push_cast; ring
  rw [hprod]
  push_cast
  rw [← sum_sub_distrib]
  calc |∑ s ∈ S, ((((Icc 1 x).filter (fun n => n ≡ s.val [MOD d])).card : ℝ) - x / d)|
      ≤ ∑ s ∈ S, |((((Icc 1 x).filter (fun n => n ≡ s.val [MOD d])).card : ℝ) - x / d)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ S, (2 : ℝ) := sum_le_sum fun s _ => count_res d x s.val (𝓆 hd0)
    _ = 2 * S.card := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * 2 ^ d.primeFactors.card := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [hcardS]
        have : ∏ p ∈ d.primeFactors, (if p ∣ m then 1 else 2) ≤ ∏ p ∈ d.primeFactors, 2 :=
          prod_le_prod' fun p _ => by split_ifs <;> norm_num
        rw [prod_const] at this
        exact_mod_cast this


/-! ### Mertens-type helpers -/

theorem harm_real (N : ℕ) : ∑ i ∈ Icc 1 N, (1 / (i : ℝ)) ≤ 1 + 𝒜 N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  have : ((∑ i ∈ Icc 1 N, ((i : ℚ))⁻¹ : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, (1 / (i : ℝ)) := by
    push_cast; simp [one_div]
  rw [← this]; exact h

theorem win_sum_le (w y : ℝ) (hw : 2 ≤ w) (hwy : w ≤ y) :
    ∑ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 / p : ℝ) ≤
      (∑ p ∈ 𝒦 0 ⌊y⌋₊ with p.Prime, (1 / p : ℝ)) -
        (∑ p ∈ 𝒦 0 ⌊w⌋₊ with p.Prime, (1 / p : ℝ)) + 1 / w := by
  set F := (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p) with hF
  have hy0 : 0 ≤ y := by linarith
  have hw0 : 0 ≤ w := by linarith
  rw [← sum_filter_add_sum_filter_not F (fun p => p ≤ ⌊w⌋₊)]
  have hSy := sum_filter_add_sum_filter_not ((𝒦 0 ⌊y⌋₊).filter 𝒠)
    (fun p => p ≤ ⌊w⌋₊) (fun p : ℕ => (1 / p : ℝ))
  have hSw : ((𝒦 0 ⌊y⌋₊).filter 𝒠).filter (fun p => p ≤ ⌊w⌋₊) =
      (𝒦 0 ⌊w⌋₊).filter 𝒠 := by
    ext p; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hp⟩, h⟩; exact ⟨⟨𝓎 _, h⟩, hp⟩
    · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨⟨⟨𝓎 _, h.trans (Nat.floor_le_floor hwy)⟩, hp⟩, h⟩
  rw [hSw] at hSy
  have h1 : ∑ p ∈ F.filter (fun p => p ≤ ⌊w⌋₊), (1 / p : ℝ) ≤ 1 / w := by
    have hc : (F.filter (fun p => p ≤ ⌊w⌋₊)) ⊆ {⌊w⌋₊} := by
      intro p hp
      simp only [hF, mem_filter, mem_range] at hp
      rw [mem_singleton]
      exact le_antisymm hp.2 (𝓱 hp.1.2.2)
    calc _ ≤ ∑ p ∈ F.filter (fun p => p ≤ ⌊w⌋₊), (1 / w : ℝ) := by
          apply sum_le_sum; intro p hp
          simp only [hF, mem_filter] at hp
          exact one_div_le_one_div_of_le (by linarith) hp.1.2.2
      _ = (F.filter (fun p => p ≤ ⌊w⌋₊)).card * (1 / w) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / w) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_le_card hc).trans (by simp)
      _ = 1 / w := one_mul _
  have h2 : ∑ p ∈ F.filter (fun p => ¬ p ≤ ⌊w⌋₊), (1 / p : ℝ) ≤
      ∑ p ∈ ((𝒦 0 ⌊y⌋₊).filter 𝒠).filter (fun p => ¬ p ≤ ⌊w⌋₊), (1 / p : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [hF, mem_filter, mem_range, mem_Icc] at hp ⊢
      refine ⟨⟨⟨𝓎 _, ?_⟩, hp.1.2.1⟩, hp.2⟩
      have : (p : ℝ) < y := (𝓊).mp hp.1.1
      exact 𝒶 this.le
    · intros; positivity
  linarith

theorem exp_le_one_add (t : ℝ) (ht : 0 ≤ t) : 𝒝 t ≤ 1 + t * 𝒝 t := by
  have h := 𝒸 (-t)
  have he := 𝒲 t
  have : 𝒝 (-t) * 𝒝 t = 1 := by rw [← 𝒻]; simp
  nlinarith

theorem inv_sq_sum (w y : ℝ) (hw : 2 ≤ w) :
    ∑ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 / ((p : ℝ) * (p - 1))) ≤ 8 / w := by
  have hfl : 2 ≤ ⌊w⌋₊ := 𝒶 (by exact_mod_cast hw)
  have hflw : (⌊w⌋₊ : ℝ) ≤ w := 𝒷 (by linarith)
  have hflw2 : w / 2 ≤ (⌊w⌋₊ : ℝ) := by
    have := 𝓀 w
    have h2 : (2 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast hfl
    linarith
  calc _ ≤ ∑ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), 2 * ((p : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum; intro p hp
        simp only [mem_filter] at hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
        rw [one_div, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
    _ = 2 * ∑ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), ((p : ℝ) ^ 2)⁻¹ := by
        rw [mul_sum]
    _ ≤ 2 * ∑ i ∈ Ioo (⌊w⌋₊ - 1) ⌈y⌉₊, ((i : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_filter, mem_range, mem_Ioo] at hp ⊢
          refine ⟨?_, hp.1⟩
          have : ⌊w⌋₊ ≤ p := 𝓱 hp.2.2
          omega
        · intros; positivity
    _ ≤ 2 * (2 / (((⌊w⌋₊ - 1 : ℕ) : ℝ) + 1)) := mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (by norm_num)
    _ = 4 / (⌊w⌋₊ : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    _ ≤ 8 / w := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith

theorem sqfree_sum (z : ℝ) (D : ℕ) :
    ∑ d ∈ (Icc 1 D).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
      (12 : ℝ) ^ d.primeFactors.card / d ≤
      ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 + 12 / (p : ℝ)) := by
  set S := (Icc 1 D).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z) with hS
  set P := (range ⌈z⌉₊).filter 𝒠 with hP
  rw [prod_one_add]
  have hterm : ∀ d ∈ S, (12 : ℝ) ^ d.primeFactors.card / d = ∏ p ∈ d.primeFactors, (12 / (p : ℝ)) := by
    intro d hd
    simp only [hS, mem_filter] at hd
    rw [prod_div_distrib, prod_const]
    congr 1
    conv_lhs => rw [← 𝒼 hd.2.1]
    push_cast; rfl
  rw [sum_congr rfl hterm]
  have hinj : 𝔞 (fun d : ℕ => d.primeFactors) S := by
    intro a ha b hb hab
    simp only [hS, coe_filter, 𝓜] at ha hb
    rw [← 𝒼 ha.2.1, ← 𝒼 hb.2.1]
    simp only at hab; rw [hab]
  rw [← sum_image (f := fun t : Finset ℕ => ∏ p ∈ t, (12 / (p : ℝ))) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    simp only [mem_image] at ht
    obtain ⟨d, hd, rfl⟩ := ht
    simp only [hS, mem_filter] at hd
    rw [mem_powerset]
    intro p hp
    simp only [hP, mem_filter, mem_range]
    exact ⟨𝓊.mpr (hd.2.2 p hp), 𝒡 hp⟩
  · intros; apply prod_nonneg; intros; positivity

theorem prod_twelve (B K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ 𝒦 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - 𝒜 (𝒜 x) - B|
        ≤ K / 𝒜 x) (z : ℝ) (hz : 2 ≤ z) :
    ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 + 12 / (p : ℝ)) ≤ 𝒝 (12 * (B + K / 𝒜 2)) * 𝒜 z ^ 12 := by
  have hl2 : 0 < 𝒜 2 := 𝒩 (by norm_num)
  have hlz : 𝒜 2 ≤ 𝒜 z := 𝒤 (by norm_num) hz
  have hs : ∑ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 / p : ℝ) ≤ 𝒜 (𝒜 z) + (B + K / 𝒜 2) := by
    have e := hM z hz
    rw [abs_le] at e
    have : ∑ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 / p : ℝ) ≤
        ∑ p ∈ 𝒦 0 ⌊z⌋₊ with p.Prime, (1 / p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter, mem_range, mem_Icc] at hp ⊢
        exact ⟨⟨𝓎 _, 𝒶 ((𝓊).mp hp.1).le⟩, hp.2⟩
      · intros; positivity
    have : K / 𝒜 z ≤ K / 𝒜 2 := div_le_div_of_nonneg_left hK hl2 hlz
    linarith
  calc _ ≤ ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, 𝒝 (12 * (1 / (p : ℝ))) := by
        apply prod_le_prod
        · intros; positivity
        · intro p _
          have := 𝒸 (12 * (1 / (p : ℝ)))
          rw [mul_one_div] at this ⊢; linarith
    _ = 𝒝 (12 * ∑ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 / p : ℝ)) := by
        rw [← 𝓣, mul_sum]
    _ ≤ 𝒝 (12 * (𝒜 (𝒜 z) + (B + K / 𝒜 2))) :=
        𝒧.mpr (by linarith)
    _ = _ := by
        have hlz0 : 0 < 𝒜 z := by linarith
        rw [mul_add, 𝒻, show (12            : ℝ) * 𝒜 (𝒜 z) =
          ((12 : ℕ) : ℝ) * 𝒜 (𝒜 z) by norm_num, ← 𝒺, 𝓋 (pow_pos hlz0 12)]
        ring

/-! ### The local densities `h(p) = ρ(p)/p` for `n (m n + 1)` -/

/-- `h(p) = 1/p` if `p ∣ m`, else `2/p`. -/
noncomputable def hp (m p : ℕ) : ℝ := (if p ∣ m then 1 else 2) / (p : ℝ)

/-- `G(m) = ∏_{p ∣ m} p/(p-1) = m/φ(m)`. -/
noncomputable def G (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, ((p : ℝ) / (p - 1))

theorem hp_lt_one (m p : ℕ) (hm : 2 ∣ m) (hpp : p.Prime) : 0 ≤ hp m p ∧ hp m p < 1 := by
  unfold hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  constructor
  · split_ifs <;> positivity
  · split_ifs with h
    · rw [div_lt_one (by linarith)]; linarith
    · have hp3 : p ≠ 2 := by rintro rfl; exact h hm
      have : 3 ≤ p := by have := hpp.two_le; omega
      have : (3 : ℝ) ≤ p := by exact_mod_cast this
      rw [div_lt_one (by linarith)]; linarith

/-- per-prime bound `(1 - h(p))⁻¹ ≤ exp(2/p + 8/(p(p-1)))`. -/
theorem hp_inv_le (m p : ℕ) (hm : 2 ∣ m) (hpp : p.Prime) :
    (1 - hp m p)⁻¹ ≤ 𝒝 (2 * (1 / (p : ℝ)) + 8 * (1 / ((p : ℝ) * (p - 1)))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  unfold hp
  split_ifs with h
  · have e : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    refine (𝒸 _).trans' (add_comm _ _).le |>.trans (𝒧.2 ?_)
    have e2 : 1 / ((p : ℝ) - 1) = 1 / p + 1 / ((p : ℝ) * (p - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [e2]
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    have : 0 ≤ 1 / ((p : ℝ) * (p - 1)) := by
      apply div_nonneg (by norm_num); nlinarith
    linarith
  · have hp3 : p ≠ 2 := by rintro rfl; exact h hm
    have : 3 ≤ p := by have := hpp.two_le; omega
    have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast this
    have e : (1 - 2 / (p : ℝ))⁻¹ = 1 + 2 / ((p : ℝ) - 2) := by
      have : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    refine (𝒸 _).trans' (add_comm _ _).le |>.trans (𝒧.2 ?_)
    have e2 : 2 / ((p : ℝ) - 2) = 2 * (1 / p) + 4 / ((p : ℝ) * (p - 2)) := by
      have : (p : ℝ) - 2 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [e2]
    have : 4 / ((p : ℝ) * (p - 2)) ≤ 8 * (1 / ((p : ℝ) * (p - 1))) := by
      rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith
    linarith

/-- The dimension-two hypothesis for `h = hp m`, uniformly in even `m`. -/
theorem dim_hp (B K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ 𝒦 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - 𝒜 (𝒜 x) - B|
        ≤ K / 𝒜 x) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ m : ℕ, 2 ∣ m → ∀ w y : ℝ, 2 ≤ w → w ≤ y →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - hp m p)⁻¹ ≤
        (𝒜 y / 𝒜 w) ^ 2 * (1 + K' / 𝒜 w) := by
  set c := 4 * K + 66 with hc
  set T := c / 𝒜 2 with hT
  have hl2 : 0 < 𝒜 2 := 𝒩 (by norm_num)
  refine ⟨c * 𝒝 T, by positivity, fun m hm w y hw hwy => ?_⟩
  have hlw : 𝒜 2 ≤ 𝒜 w := 𝒤 (by norm_num) hw
  have hlw0 : 0 < 𝒜 w := by linarith
  have hly : 𝒜 w ≤ 𝒜 y := 𝒤 (by linarith) hwy
  have hly0 : 0 < 𝒜 y := by linarith
  set F := (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p) with hF
  have hsum : ∑ p ∈ F, (2 * (1 / (p : ℝ)) + 8 * (1 / ((p : ℝ) * (p - 1)))) ≤
      2 * 𝒜 (𝒜 y / 𝒜 w) + c / 𝒜 w := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have a1 := win_sum_le w y hw hwy
    have a2 := inv_sq_sum w y hw
    have ey := hM y (hw.trans hwy)
    have ew := hM w hw
    rw [abs_le] at ey ew
    have hwl : 𝒜 w ≤ w := (𝒳 (by linarith)).trans (by linarith)
    have i1 : 1 / w ≤ 1 / 𝒜 w := one_div_le_one_div_of_le hlw0 hwl
    have i2 : 8 / w ≤ 8 / 𝒜 w := div_le_div_of_nonneg_left (by norm_num) hlw0 hwl
    have i3 : K / 𝒜 y ≤ K / 𝒜 w := div_le_div_of_nonneg_left hK hlw0 hly
    have hll : 𝒜 (𝒜 y / 𝒜 w) = 𝒜 (𝒜 y) - 𝒜 (𝒜 w) := 𝔥 hly0.ne' hlw0.ne'
    have : c / 𝒜 w = 4 * (K / 𝒜 w) + 2 * (1 / 𝒜 w) + 8 * (8 / 𝒜 w) := by
      rw [hc]; field_simp; ring
    nlinarith
  have hprod : ∏ p ∈ F, (1 - hp m p)⁻¹ ≤
      (𝒜 y / 𝒜 w) ^ 2 * 𝒝 (c / 𝒜 w) := by
    calc ∏ p ∈ F, (1 - hp m p)⁻¹ ≤ ∏ p ∈ F, 𝒝 (2 * (1 / (p : ℝ)) + 8 * (1 / ((p : ℝ) * (p - 1)))) := by
          apply prod_le_prod
          · intro p hp'
            simp only [hF, mem_filter] at hp'
            have := hp_lt_one m p hm hp'.2.1
            have : 0 < 1 - hp m p := by linarith
            positivity
          · intro p hp'
            simp only [hF, mem_filter] at hp'
            exact hp_inv_le m p hm hp'.2.1
      _ = 𝒝 (∑ p ∈ F, (2 * (1 / (p : ℝ)) + 8 * (1 / ((p : ℝ) * (p - 1))))) := (𝓣 _ _).symm
      _ ≤ 𝒝 (2 * 𝒜 (𝒜 y / 𝒜 w) + c / 𝒜 w) := 𝒧.mpr hsum
      _ = _ := by
          rw [𝒻, show 2 * 𝒜 (𝒜 y / 𝒜 w) =
            ((2 : ℕ) : ℝ) * 𝒜 (𝒜 y / 𝒜 w) by norm_num, ← 𝒺, 𝓋 (by positivity)]
  have ht0 : 0 ≤ c / 𝒜 w := by positivity
  have htT : c / 𝒜 w ≤ T := div_le_div_of_nonneg_left (by positivity) hl2 hlw
  have hexp : 𝒝 (c / 𝒜 w) ≤ 1 + c * 𝒝 T / 𝒜 w := by
    have := exp_le_one_add _ ht0
    have h2 : c / 𝒜 w * 𝒝 (c / 𝒜 w) ≤ c / 𝒜 w * 𝒝 T :=
      mul_le_mul_of_nonneg_left (𝒧.mpr htT) ht0
    have h3 : c / 𝒜 w * 𝒝 T = c * 𝒝 T / 𝒜 w := by ring
    linarith
  exact hprod.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Mertens' third theorem, upper bound. -/
theorem mert3 (B K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ 𝒦 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - 𝒜 (𝒜 x) - B|
        ≤ K / 𝒜 x) (w : ℝ) (hw : 2 ≤ w) :
    ∏ p ∈ (range ⌈w⌉₊).filter 𝒠, (1 - 1 / (p : ℝ)) ≤ 𝒝 (-B + K / 𝒜 2 + 1 / 2) / 𝒜 w := by
  have hl2 : 0 < 𝒜 2 := 𝒩 (by norm_num)
  have hlw : 𝒜 2 ≤ 𝒜 w := 𝒤 (by norm_num) hw
  have hlw0 : 0 < 𝒜 w := by linarith
  have e := hM w hw
  rw [abs_le] at e
  have hfl2 : 2 ≤ ⌊w⌋₊ := 𝒶 (by exact_mod_cast hw)
  have hsub : (𝒦 0 ⌊w⌋₊).filter 𝒠 ⊆
      insert ⌊w⌋₊ ((range ⌈w⌉₊).filter 𝒠) := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_insert, mem_range] at hp ⊢
    by_cases hpw : (p : ℝ) < w
    · exact Or.inr ⟨𝓊.2 hpw, hp.2⟩
    · left
      apply le_antisymm hp.1.2
      exact 𝓱 (le_of_not_gt hpw) |>.trans le_rfl |> fun h => by
        have : (⌊w⌋₊ : ℝ) ≤ w := 𝒷 (by linarith)
        have : (p : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast hp.1.2
        exact_mod_cast (show (⌊w⌋₊ : ℝ) ≤ p by linarith)
  have hs1 : ∑ p ∈ 𝒦 0 ⌊w⌋₊ with p.Prime, (1 / p : ℝ) ≤
      1 / 2 + ∑ p ∈ (range ⌈w⌉₊).filter 𝒠, (1 / p : ℝ) := by
    calc _ ≤ ∑ p ∈ insert ⌊w⌋₊ ((range ⌈w⌉₊).filter 𝒠), (1 / p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 / (⌊w⌋₊ : ℝ) + ∑ p ∈ (range ⌈w⌉₊).filter 𝒠, (1 / p : ℝ) := by
            by_cases hm : ⌊w⌋₊ ∈ (range ⌈w⌉₊).filter 𝒠
            · rw [insert_eq_of_mem hm]
              have : (0 : ℝ) ≤ 1 / (⌊w⌋₊ : ℝ) := by positivity
              linarith
            · rw [sum_insert hm]
      _ ≤ _ := by
          have : (2 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast hfl2
          have : 1 / (⌊w⌋₊ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
          linarith
  have hKw : K / 𝒜 w ≤ K / 𝒜 2 := div_le_div_of_nonneg_left hK hl2 hlw
  calc _ ≤ ∏ p ∈ (range ⌈w⌉₊).filter 𝒠, 𝒝 (-(1 / (p : ℝ))) := by
        apply prod_le_prod
        · intro p hp
          simp only [mem_filter] at hp
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
        · intro p _
          have := 𝒸 (-(1 / (p : ℝ)))
          linarith
    _ = 𝒝 (-∑ p ∈ (range ⌈w⌉₊).filter 𝒠, (1 / p : ℝ)) := by
        rw [← 𝓣, sum_neg_distrib]
    _ ≤ 𝒝 (-𝒜 (𝒜 w) + (-B + K / 𝒜 2 + 1 / 2)) :=
        𝒧.2 (by linarith)
    _ = _ := by
        rw [𝒻, 𝔃, 𝓋 hlw0]; ring

/-- `V(w) ≤ G(m) (∏_{p<w} (1 - 1/p))²`. -/
theorem V_le (m : ℕ) (hm : m ≠ 0) (w : ℝ) :
    ∏ p ∈ (range ⌈w⌉₊).filter 𝒠, (1 - hp m p) ≤
      G m * (∏ p ∈ (range ⌈w⌉₊).filter 𝒠, (1 - 1 / (p : ℝ))) ^ 2 := by
  set P := (range ⌈w⌉₊).filter 𝒠 with hP
  have hpos : ∀ p ∈ P, (2 : ℝ) ≤ p := fun p hp => by
    simp only [hP, mem_filter] at hp; exact_mod_cast hp.2.two_le
  calc ∏ p ∈ P, (1 - hp m p) ≤ ∏ p ∈ P, ((1 - 1 / (p : ℝ)) ^ 2 *
        (if p ∣ m then (p : ℝ) / (p - 1) else 1)) := by
        apply prod_le_prod
        · intro p hp'
          have h2 := hpos p hp'
          unfold hp; split_ifs
          · rw [sub_nonneg, div_le_one (by linarith)]; linarith
          · rw [sub_nonneg, div_le_one (by linarith)]; linarith
        · intro p hp'
          have h2 := hpos p hp'
          unfold hp; split_ifs
          · have : (p : ℝ) - 1 ≠ 0 := by linarith
            have : (p : ℝ) ≠ 0 := by linarith
            apply le_of_eq; field_simp
          · have : (p : ℝ) ≠ 0 := by linarith
            rw [mul_one]
            have : (1 - 1 / (p : ℝ)) ^ 2 = 1 - 2 / p + 1 / (p : ℝ) ^ 2 := by field_simp; ring
            rw [this]
            have : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
            linarith
    _ = (∏ p ∈ P, (1 - 1 / (p : ℝ))) ^ 2 * ∏ p ∈ P.filter (· ∣ m), ((p : ℝ) / (p - 1)) := by
        rw [prod_mul_distrib, prod_pow]; congr 1; exact (prod_filter _ _).symm
    _ ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ))) ^ 2 * G m := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        unfold G
        apply prod_le_prod_of_subset_of_one_le
        · intro p hp'
          simp only [hP, mem_filter] at hp'
          exact 𝓓.2 ⟨hp'.1.2, hp'.2, hm⟩
        · intro p hp'
          have := hpos p (mem_filter.1 hp').1
          apply div_nonneg <;> linarith
        · intro p hp' _
          have : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp').two_le
          rw [le_div_iff₀ (by linarith)]; linarith
    _ = _ := mul_comm _ _

/-- `Σ_{m ≤ M} G(m)/m ≤ e⁴ (1 + log M)`. -/
theorem sum_G (M : ℕ) : ∑ m ∈ Icc 1 M, G m / m ≤ 𝒝 4 * (1 + 𝒜 M) := by
  set P := (range ⌈((M : ℝ) + 1)⌉₊).filter (fun p : ℕ => p.Prime ∧ (2 : ℝ) ≤ p) with hP
  have hG : ∀ m, G m / m = ∑ T ∈ m.primeFactors.powerset, (∏ p ∈ T, (1 / ((p : ℝ) - 1))) / m := by
    intro m
    unfold G
    rw [← sum_div, ← prod_one_add]
    congr 1
    apply prod_congr rfl
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [sum_congr rfl (fun m _ => hG m)]
  rw [𝔷 (t' := P.powerset)
    (s' := fun T => (Icc 1 M).filter (fun m => T ⊆ m.primeFactors))]
  swap
  · intro m T
    simp only [mem_Icc, mem_powerset, mem_filter]
    constructor
    · rintro ⟨hm, hT⟩
      refine ⟨⟨hm, hT⟩, fun p hp => ?_⟩
      have hpm := hT hp
      have hpp := 𝒡 hpm
      have : p ≤ m := 𝓮 (by omega) (𝒯 hpm)
      simp only [hP, mem_filter, mem_range]
      refine ⟨𝓊.2 ?_, hpp, by exact_mod_cast hpp.two_le⟩
      have : (p : ℝ) ≤ M := by exact_mod_cast this.trans hm.2
      linarith
    · rintro ⟨h1, _⟩; exact h1
  have hHM := harm_real M
  have hinner : ∀ T ∈ P.powerset, ∑ m ∈ (Icc 1 M).filter (fun m => T ⊆ m.primeFactors),
      (∏ p ∈ T, (1 / ((p : ℝ) - 1))) / m ≤
      (∏ p ∈ T, (1 / (((p : ℝ) - 1) * p))) * (1 + 𝒜 M) := by
    intro T hT
    rw [mem_powerset] at hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => by
      have := hT hp; simp only [hP, mem_filter] at this; exact this.2.1
    set d := ∏ p ∈ T, p with hd
    have hd0 : 0 < d := prod_pos fun p hp => (hTp p hp).pos
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hgT : 0 ≤ ∏ p ∈ T, (1 / ((p : ℝ) - 1)) := prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
      apply div_nonneg (by norm_num); linarith
    set S := (Icc 1 M).filter (fun m => T ⊆ m.primeFactors) with hS
    have hdvd : ∀ m ∈ S, d ∣ m := by
      intro m hm
      simp only [hS, mem_filter] at hm
      exact 𝔿 m (fun p hp => (hTp p hp).prime)
        (fun p hp => 𝒯 (hm.2 hp))
    have hsumS : ∑ m ∈ S, (1 / (m : ℝ)) ≤ (1 / (d : ℝ)) * (1 + 𝒜 M) := by
      have e1 : ∑ m ∈ S, (1 / (m : ℝ)) = ∑ m ∈ S, (1 / (d : ℝ)) * (1 / ((m / d : ℕ) : ℝ)) := by
        apply sum_congr rfl; intro m hm
        obtain ⟨k, hk⟩ := hdvd m hm
        have hkm : m / d = k := by rw [hk, 𝒹 _ hd0]
        rw [hkm, hk]; push_cast; field_simp
      have hinj : 𝔞 (fun m : ℕ => m / d) S := by
        intro a ha b hb hab
        simp only at hab
        obtain ⟨ka, hka⟩ := hdvd a ha
        obtain ⟨kb, hkb⟩ := hdvd b hb
        rw [hka, hkb, 𝒹 _ hd0, 𝒹 _ hd0] at hab
        rw [hka, hkb, hab]
      rw [e1, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← sum_image (f := fun k : ℕ => 1 / (k : ℝ)) hinj]
      refine le_trans ?_ hHM
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_image] at hk
        obtain ⟨m, hm, rfl⟩ := hk
        obtain ⟨j, hj⟩ := hdvd m hm
        simp only [hS, mem_filter, mem_Icc] at hm
        rw [hj, 𝒹 _ hd0]
        simp only [mem_Icc]
        have : j ≠ 0 := by rintro rfl; simp at hj; omega
        constructor
        · omega
        · have : j ≤ d * j := Nat.le_mul_of_pos_left j hd0
          omega
      · intros; positivity
    calc ∑ m ∈ S, (∏ p ∈ T, (1 / ((p : ℝ) - 1))) / m
        = (∏ p ∈ T, (1 / ((p : ℝ) - 1))) * ∑ m ∈ S, (1 / (m : ℝ)) := by
          rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ (∏ p ∈ T, (1 / ((p : ℝ) - 1))) * ((1 / (d : ℝ)) * (1 + 𝒜 M)) :=
          mul_le_mul_of_nonneg_left hsumS hgT
      _ = _ := by
          rw [← mul_assoc]; congr 1
          rw [hd]; push_cast
          rw [one_div (∏ p ∈ T, (p : ℝ)), ← prod_inv_distrib, ← prod_mul_distrib]
          apply prod_congr rfl; intro p hp
          have : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
          have : (p : ℝ) - 1 ≠ 0 := by linarith
          have : (p : ℝ) ≠ 0 := by linarith
          field_simp
  calc _ ≤ ∑ T ∈ P.powerset, (∏ p ∈ T, (1 / (((p : ℝ) - 1) * p))) * (1 + 𝒜 M) :=
        sum_le_sum hinner
    _ = (∏ p ∈ P, (1 + 1 / (((p : ℝ) - 1) * p))) * (1 + 𝒜 M) := by
        rw [← sum_mul, prod_one_add]
    _ ≤ 𝒝 4 * (1 + 𝒜 M) := by
        have hlog : 0 ≤ 1 + 𝒜 M := by
          rcases 𝓲 M with h | h
          · rw [h]; simp
          · have : (1 : ℝ) ≤ M := by exact_mod_cast h
            linarith [𝒿 this]
        apply mul_le_mul_of_nonneg_right _ hlog
        calc ∏ p ∈ P, (1 + 1 / (((p : ℝ) - 1) * p))
            ≤ ∏ p ∈ P, 𝒝 (1 / ((p : ℝ) * (p - 1))) := by
              apply prod_le_prod
              · intro p hp
                simp only [hP, mem_filter] at hp
                have := hp.2.2
                have : 0 ≤ 1 / (((p : ℝ) - 1) * p) := by apply div_nonneg (by norm_num); nlinarith
                linarith
              · intro p _
                rw [mul_comm ((p : ℝ) - 1)]
                linarith [𝒸 (1 / ((p : ℝ) * (p - 1)))]
          _ = 𝒝 (∑ p ∈ P, (1 / ((p : ℝ) * (p - 1)))) := (𝓣 _ _).symm
          _ ≤ 𝒝 4 := by
              apply 𝒧.2
              have := inv_sq_sum 2 ((M : ℝ) + 1) le_rfl
              linarith

/-! ### One modulus `m`: the two-dimensional sieve for `ℓ (m ℓ + 1)` -/

theorem fib_sum (A T : Finset ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ T, ((A.filter (fun n => g n = k)).card : ℝ) = ((A.filter (fun n => g n ∈ T)).card : ℝ) := by
  have hmaps : ((A.filter (fun n => g n ∈ T)) : Set ℕ).MapsTo g T := by
    intro n hn; simp only [coe_filter, 𝓜] at hn; exact hn.2
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  apply sum_congr rfl
  intro k hk
  congr 2
  ext n; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hk⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

theorem per_m (B K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ 𝒦 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - 𝒜 (𝒜 x) - B|
        ≤ K / 𝒜 x) (K' : ℝ)
    (hdim : ∀ m : ℕ, 2 ∣ m → ∀ w y : ℝ, 2 ≤ w → w ≤ y →
      ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - hp m p)⁻¹ ≤
        (𝒜 y / 𝒜 w) ^ 2 * (1 + K' / 𝒜 w))
    (z : ℝ)
    (hsv : ∀ (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ),
      (∀ n, 0 ≤ a n) → 0 ≤ X → (∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1) →
      (∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p) →
      (∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
        ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
          (𝒜 y / 𝒜 w) ^ 2 * (1 + K' / 𝒜 w)) →
      (z ^ ((39 : ℝ) / 5) ≤ D →
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n ≤
          7 / 4 * X * ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) +
          2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
            3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|) ∧
      (z ^ ((31 : ℝ) / 2) ≤ D →
        99 / 100 * X * ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) -
          2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
            3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d| ≤
          ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n))
    (hz2 : 2 ≤ z) (m : ℕ) (hm2 : 2 ∣ m) (hm0 : m ≠ 0) (x : ℕ) (D : ℝ)
    (hD : z ^ ((39 : ℝ) / 5) ≤ D) :
    (((Icc 1 x).filter (fun l : ℕ => l.Prime ∧ (m * l + 1).Prime ∧ z ≤ l)).card : ℝ) ≤
      7 / 4 * x * (G m * (𝒝 (-B + K / 𝒜 2 + 1 / 2) / 𝒜 z) ^ 2) +
        4 * D * (𝒝 (12 * (B + K / 𝒜 2)) * 𝒜 z ^ 12) := by
  set g : ℕ → ℕ := fun n => n * (m * n + 1) with hg
  set N := g x with hN
  set a : ℕ → ℝ := fun k => (((Icc 1 x).filter (fun n => g n = k)).card : ℝ) with ha
  set h : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, hp m p with hh
  have hhp : ∀ p, p.Prime → h p = hp m p := by
    intro p hpp; simp only [hh]; rw [hpp.primeFactors, prod_singleton]
  have hD0 : 0 ≤ D := (𝓂 (by linarith) _).trans hD
  obtain ⟨hup, -⟩ := hsv N a h x D (fun n => by positivity) (by positivity)
    (fun p hpp => by rw [hhp p hpp]; exact hp_lt_one m p hm2 hpp)
    (fun d _ => prod_congr rfl (fun p hp' => (hhp p (𝒡 hp')).symm))
    (fun w y hw hwy _ => by
      rw [prod_congr rfl (fun p hp' => by rw [hhp p (mem_filter.1 hp').2.1])]
      exact hdim m hm2 w y hw hwy)
  have hup := hup hD
  -- the left side
  have hg_mono : ∀ n, n ≤ x → g n ≤ N := fun n hn => by
    simp only [hN, hg]
    exact 𝔤 hn (Nat.add_le_add_right (𝓭 m hn) 1)
  have hg_pos : ∀ n, 1 ≤ n → 1 ≤ g n := fun n hn => by
    simp only [hg]; exact 𝓈.2 (mul_ne_zero (by omega) (by omega))
  have hL : (((Icc 1 x).filter (fun l : ℕ => l.Prime ∧ (m * l + 1).Prime ∧ z ≤ l)).card : ℝ) ≤
      ∑ k ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a k := by
    simp only [ha]
    rw [fib_sum]
    apply 𝔈.2
    apply card_le_card
    intro l hl
    simp only [mem_filter, mem_Icc] at hl ⊢
    obtain ⟨⟨hl1, hlx⟩, hlp, hqp, hzl⟩ := hl
    refine ⟨⟨hl1, hlx⟩, ⟨hg_pos l hl1, hg_mono l hlx⟩, fun p hpp hpd => ?_⟩
    simp only [hg] at hpd
    rcases (𝓗 hpp).1 hpd with h1 | h1
    · rw [(𝒽 hpp hlp).1 h1]; exact hzl
    · rw [(𝒽 hpp hqp).1 h1]
      have : (l : ℝ) ≤ ((m * l + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show l ≤ m * l + 1 by nlinarith [𝓈.2 hm0])
      linarith
  -- main term
  have hV : ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) ≤
      G m * (𝒝 (-B + K / 𝒜 2 + 1 / 2) / 𝒜 z) ^ 2 := by
    rw [prod_congr rfl (fun p hp' => by rw [hhp p (mem_filter.1 hp').2])]
    refine (V_le m hm0 z).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · apply pow_le_pow_left₀ _ (mert3 B K hK hM z hz2)
      apply prod_nonneg; intro p hp'
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp').2.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · unfold G; apply prod_nonneg; intro p hp'
      have : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp').two_le
      apply div_nonneg <;> linarith
  -- remainder
  have hR : ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
      3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - x * h d| ≤
      2 * D * (𝒝 (12 * (B + K / 𝒜 2)) * 𝒜 z ^ 12) := by
    calc _ ≤ ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          2 * D * ((12 : ℝ) ^ d.primeFactors.card / d) := by
          apply sum_le_sum
          intro d hd
          simp only [mem_filter, mem_Icc] at hd
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1.1
          have hdD : (d : ℝ) ≤ D := (𝔡 hD0).mp hd.1.2
          have hA : (∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) =
              (((Icc 1 x).filter (fun n => d ∣ n * (m * n + 1))).card : ℝ) := by
            simp only [ha]; rw [fib_sum]
            congr 2; ext n; simp only [mem_filter, mem_Icc]
            constructor
            · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
            · rintro ⟨h1, h3⟩; exact ⟨h1, ⟨hg_pos n h1.1, hg_mono n h1.2⟩, h3⟩
          have hhd : h d = ∏ p ∈ d.primeFactors, ((if p ∣ m then 1 else 2) / (p : ℝ)) := by
            simp only [hh, hp]
          rw [hA, hhd]
          have hE := rem_pairs m x d hd.2.1
          set w := d.primeFactors.card
          calc (3 : ℝ) ^ w * |_| ≤ 3 ^ w * (2 * 2 ^ w) := mul_le_mul_of_nonneg_left hE (by positivity)
            _ = 2 * 6 ^ w := by rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]; ring
            _ ≤ 2 * 12 ^ w := by gcongr; norm_num
            _ ≤ 2 * D * ((12 : ℝ) ^ w / d) := by
                rw [mul_div_assoc', le_div_iff₀ (by linarith)]
                have : (0 : ℝ) ≤ 12 ^ w := by positivity
                nlinarith
      _ = 2 * D * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
          ((12 : ℝ) ^ d.primeFactors.card / d) := by rw [mul_sum]
      _ ≤ 2 * D * ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 + 12 / (p         : ℝ)) :=
          mul_le_mul_of_nonneg_left (sqfree_sum z _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (prod_twelve B K hK hM z hz2) (by positivity)
  have hx0 : (0 : ℝ) ≤ x := by positivity
  calc _ ≤ _ := hL
    _ ≤ _ := hup
    _ ≤ 7 / 4 * x * (G m * (𝒝 (-B + K / 𝒜 2 + 1 / 2) / 𝒜 z) ^ 2) +
        2 * (2 * D * (𝒝 (12 * (B + K / 𝒜 2)) * 𝒜 z ^ 12)) := by
        gcongr
    _ = _ := by ring

/-! ### Assembly -/

theorem G_nonneg (m : ℕ) : 0 ≤ G m := by
  unfold G; apply prod_nonneg; intro p hp'
  have : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp').two_le
  apply div_nonneg <;> linarith

set_option maxHeartbeats 4000000 in
theorem glue
    (hS : ∀ K : ℝ, 0 ≤ K → ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z → ∀ (N : ℕ) (a h : ℕ → ℝ) (X D : ℝ),
      (∀ n, 0 ≤ a n) → 0 ≤ X → (∀ p : ℕ, p.Prime → 0 ≤ h p ∧ h p < 1) →
      (∀ d : ℕ, Squarefree d → h d = ∏ p ∈ d.primeFactors, h p) →
      (∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
        ∏ p ∈ (range ⌈y⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ p), (1 - h p)⁻¹ ≤
          (𝒜 y / 𝒜 w) ^ 2 * (1 + K / 𝒜 w)) →
      (z ^ ((39 : ℝ) / 5) ≤ D →
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n ≤
          7 / 4 * X * ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) +
          2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
            3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d|) ∧
      (z ^ ((31 : ℝ) / 2) ≤ D →
        99 / 100 * X * ∏ p ∈ (range ⌈z⌉₊).filter 𝒠, (1 - h p) -
          2 * ∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < z),
            3 ^ d.primeFactors.card * |(∑ n ∈ (Icc 1 N).filter (fun n : ℕ => d ∣ n), a n) - X * h d| ≤
          ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p), a n))
    (hMe : ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ 𝒦 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - 𝒜 (𝒜 x) - B|
        ≤ K / 𝒜 x) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z →
      z ^ ((1 + α) / 2) ≤ (((Iic ⌊z⌋₊).filter (fun q : ℕ => q.Prime ∧ z / 2 < q ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q - 1 → (ℓ : ℝ) ≤ z ^ α)).card : ℝ) := by
  obtain ⟨B, K, hK, hM⟩ := hMe
  obtain ⟨K', hK'0, hdim⟩ := dim_hp B K hK hM
  obtain ⟨z₁, hsv⟩ := hS K' hK'0
  obtain ⟨z₂, hdy⟩ := dyadic
  set E := 𝒝 (-B + K / 𝒜 2 + 1 / 2) with hE
  set C12 := 𝒝 (12 * (B + K / 𝒜 2)) with hC12
  have hC12p : 0 < C12 := 𝒲 _
  set A0 := 7 / 4 * (E * 128) ^ 2 with hA0
  have hA0p : 0 ≤ A0 := by positivity
  set A1 := A0 * 𝒝 4 with hA1
  have hA1p : 0 ≤ A1 := by positivity
  set α : ℝ := 1 - 1 / (40 * (A1 + 1)) with hα
  have hαs : 0 < 1 / (40 * (A1 + 1)) := by positivity
  have hαs' : 1 / (40 * (A1 + 1)) ≤ 1 / 40 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hα1 : α < 1 := by linarith
  have hα0 : 39 / 40 ≤ α := by linarith
  have hA1α : A1 * (1 - α) ≤ 1 / 40 := by
    rw [hα, sub_sub_cancel, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨α, by linarith, hα1, ?_⟩
  -- asymptotic inputs
  have ev1 := (isLittleO_log_rpow_rpow_atTop (13 : ℝ) (show (0 : ℝ) < 3 / 8 by norm_num)).bound
    (show (0 : ℝ) < 1 / (160 * C12) by positivity)
  have ev2 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < (1 - α) / 2 by linarith)).bound
    (show (0 : ℝ) < 1 / 40 by norm_num)
  obtain ⟨z₃, hz₃⟩ := 𝓠.1 ev1
  obtain ⟨z₄, hz₄⟩ := 𝓠.1 ev2
  refine ⟨max (max (max z₂ ((max z₁ 2) ^ 128)) (max z₃ z₄)) (max (𝒝 (40 * A1)) 16), ?_⟩
  intro z hz
  have hzz₂ : z₂ ≤ z := le_trans (by simp) hz
  have hzz₁ : (max z₁ 2) ^ 128 ≤ z := le_trans (by simp) hz
  have hzz₃ : z₃ ≤ z := le_trans (by simp) hz
  have hzz₄ : z₄ ≤ z := le_trans (by simp) hz
  have hzexp : 𝒝 (40 * A1) ≤ z := le_trans (by simp) hz
  have hz16 : 16 ≤ z := le_trans (by simp) hz
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  set L := 𝒜 z with hL
  have hL0 : 0 < L := 𝒩 (by linarith)
  have hLA : 40 * A1 ≤ L := by
    rw [hL, ← 𝓵 (40 * A1)]; exact 𝒤 (𝒲 _) hzexp
  -- the sieving level
  set w := z ^ ((1 : ℝ) / 128) with hw
  have hw1 : max z₁ 2 ≤ w := by
    have h0 : (0 : ℝ) ≤ max z₁ 2 := by positivity
    have := 𝔒 (by positivity) hzz₁ (show (0                 : ℝ) ≤ 1 / 128 by norm_num)
    rw [show ((1 : ℝ) / 128) = ((128 : ℕ) : ℝ)⁻¹ by norm_num, 𝕘 h0 (by norm_num)] at this
    rw [hw, show ((1 : ℝ) / 128) = ((128 : ℕ) : ℝ)⁻¹ by norm_num]; exact this
  have hwz₁ : z₁ ≤ w := le_trans (le_max_left _ _) hw1
  have hw2 : 2 ≤ w := le_trans (le_max_right _ _) hw1
  have hlogw : 𝒜 w = L / 128 := by rw [hw, 𝓛 hz0]; ring
  set D := z ^ ((1 : ℝ) / 8) with hDdef
  have hD : w ^ ((39 : ℝ) / 5) ≤ D := by
    rw [hw, ← 𝕖 hz0.le]
    exact 𝒴 hz1 (by norm_num)
  have hza : ∀ t : ℝ, 1 / 128 ≤ t → w ≤ z ^ t := fun t ht => 𝒴 hz1 ht
  -- per-m bound
  set R0 := 4 * C12 * D * L ^ 12 with hR0
  have hpm : ∀ m : ℕ, 2 ∣ m → m ≠ 0 →
      (((Icc 1 ⌊z / m⌋₊).filter (fun l : ℕ => l.Prime ∧ (m * l + 1).Prime ∧ w ≤ l)).card : ℝ) ≤
        A0 * z / L ^ 2 * (G m / m) + R0 := by
    intro m hm2 hm0
    have h := per_m B K hK hM K' hdim w (hsv w hwz₁) hw2 m hm2 hm0 ⌊z / m⌋₊ D hD
    have hmR : (0 : ℝ) < m := by exact_mod_cast 𝓆 hm0
    have hx : ((⌊z / m⌋₊ : ℕ) : ℝ) ≤ z / m := 𝒷 (by positivity)
    have hGm := G_nonneg m
    rw [hlogw] at h
    have e1 : 7 / 4 * ((⌊z / m⌋₊ : ℕ) : ℝ) * (G m * (E / (L / 128)) ^ 2) ≤
        A0 * z / L ^ 2 * (G m / m) := by
      have : 7 / 4 * ((⌊z / m⌋₊ : ℕ) : ℝ) * (G m * (E / (L / 128)) ^ 2) =
          A0 / L ^ 2 * G m * ((⌊z / m⌋₊ : ℕ) : ℝ) := by
        rw [hA0]; field_simp
      rw [this]
      have : A0 * z / L ^ 2 * (G m / m) = A0 / L ^ 2 * G m * (z / m) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have e2 : 4 * D * (C12 * (L / 128) ^ 12) ≤ R0 := by
      rw [hR0]
      have : (L / 128) ^ 12 ≤ L ^ 12 := pow_le_pow_left₀ (by positivity) (by linarith) 12
      have hD0 : 0 ≤ D := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hD0 hC12p.le)]
    linarith
  -- bad primes
  set M := ⌊z ^ (1 - α)⌋₊ with hMdef
  set Ev := (Icc 1 M).filter (fun m => 2 ∣ m) with hEv
  set Bad := (Iic ⌊z⌋₊).filter (fun q : ℕ => q.Prime ∧ z / 2 < q ∧
      ¬ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q - 1 → (ℓ : ℝ) ≤ z ^ α) with hBad
  set Good := (Iic ⌊z⌋₊).filter (fun q : ℕ => q.Prime ∧ z / 2 < q ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q - 1 → (ℓ : ℝ) ≤ z ^ α) with hGood
  set W := (Iic ⌊z⌋₊).filter (fun q : ℕ => q.Prime ∧ z / 2 < q) with hW
  have hzα : z ^ α * z ^ (1 - α) = z := by
    rw [← 𝓬 hz0]; simp
  have hzα2 : 4 ≤ z ^ α := by
    have : z ^ ((1 : ℝ) / 2) ≤ z ^ α := 𝒴 hz1 (by linarith)
    have h4 : (4 : ℝ) ≤ z ^ ((1 : ℝ) / 2) := by
      rw [← 𝓶, 𝔦 (by norm_num) hz0.le]; linarith
    linarith
  have hBsub : Bad ⊆ Ev.biUnion (fun m => ((Icc 1 ⌊z / m⌋₊).filter
      (fun l : ℕ => l.Prime ∧ (m * l + 1).Prime ∧ w ≤ l)).image (fun l => m * l + 1)) := by
    intro q hq
    simp only [hBad, mem_filter, mem_Iic] at hq
    obtain ⟨hqz, hqp, hq2, hbad⟩ := hq
    push_neg at hbad
    obtain ⟨l, hlp, hldvd, hlbig⟩ := hbad
    obtain ⟨c, hc⟩ := hldvd
    have hqR : (q : ℝ) ≤ z := (𝔈.2 hqz).trans (𝒷 hz0.le)
    have hq3 : 3 ≤ q := by
      have : (2 : ℝ) < q := by linarith
      have : 2 < q := by exact_mod_cast this
      omega
    have hl2 : l ≠ 2 := by
      rintro rfl; norm_num at hlbig; linarith
    have hq2' : q ≠ 2 := by omega
    have hqodd := hqp.odd_of_ne_two hq2'
    have h2c : 2 ∣ c := by
      have h2 : 2 ∣ q - 1 := by
        obtain ⟨k, hk⟩ := hqodd; omega
      rw [hc] at h2
      rcases (𝓗 𝔧).1 h2 with h | h
      · exact absurd ((𝒽 𝔧 hlp).1 h).symm hl2
      · exact h
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
    have hqc : q = c * l + 1 := by rw [mul_comm]; omega
    have hlcR : (l : ℝ) * c ≤ z := by
      have : ((l * c : ℕ) : ℝ) ≤ q := by exact_mod_cast (show l * c ≤ q by omega)
      push_cast at this; linarith
    have hcR : (1 : ℝ) ≤ c := by exact_mod_cast 𝓈.2 hc0
    simp only [mem_biUnion, mem_image, mem_filter, mem_Icc, hEv]
    refine ⟨c, ⟨⟨𝓈.2 hc0, ?_⟩, h2c⟩, l, ⟨⟨hlp.one_lt.le, ?_⟩, hlp, ?_, ?_⟩, hqc.symm⟩
    · apply 𝒶
      have h1 : (c : ℝ) * z ^ α ≤ c * l := mul_le_mul_of_nonneg_left hlbig.le (by linarith)
      have h2 : (c : ℝ) * z ^ α ≤ z ^ α * z ^ (1 - α) := by rw [hzα]; linarith
      have hzpos : 0 < z ^ α := by linarith
      exact le_of_mul_le_mul_left (by rw [mul_comm]; exact h2) hzpos
    · apply 𝒶
      rw [le_div_iff₀ (by linarith)]; linarith
    · rw [← hqc]; exact hqp
    · exact (hza α (by linarith)).trans hlbig.le
  have hBad_le : (Bad.card : ℝ) ≤ ∑ m ∈ Icc 1 M, (A0 * z / L ^ 2 * (G m / m) + R0) := by
    calc (Bad.card : ℝ) ≤ ((Ev.biUnion (fun m => ((Icc 1 ⌊z / m⌋₊).filter
          (fun l : ℕ => l.Prime ∧ (m * l + 1).Prime ∧ w ≤ l)).image (fun l => m * l + 1))).card : ℝ) := by
          exact_mod_cast card_le_card hBsub
      _ ≤ ∑ m ∈ Ev, ((((Icc 1 ⌊z / m⌋₊).filter
          (fun l : ℕ => l.Prime ∧ (m * l + 1).Prime ∧ w ≤ l)).image (fun l => m * l + 1)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ m ∈ Ev, ((((Icc 1 ⌊z / m⌋₊).filter
          (fun l : ℕ => l.Prime ∧ (m * l + 1).Prime ∧ w ≤ l))).card : ℝ) := by
          apply sum_le_sum; intro m _; exact_mod_cast card_image_le
      _ ≤ ∑ m ∈ Ev, (A0 * z / L ^ 2 * (G m / m) + R0) := by
          apply sum_le_sum; intro m hm
          simp only [hEv, mem_filter, mem_Icc] at hm
          exact hpm m hm.2 (by omega)
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro m _ _
          have := G_nonneg m
          have : 0 ≤ R0 := by positivity
          positivity
  have hsumG := sum_G M
  have hM1 : (M : ℝ) ≤ z ^ (1 - α) := 𝒷 (by positivity)
  have hzhalf : z ^ (1 - α) ≤ z ^ ((1 : ℝ) / 2) := 𝒴 hz1 (by linarith)
  have hlogM : 𝒜 M ≤ (1 - α) * L := by
    rcases 𝓲 M with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, 𝕛]
      have : 0 ≤ 1 - α := by linarith
      positivity
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h0
      calc 𝒜 M ≤ 𝒜 (z ^ (1 - α)) := 𝒤 (by linarith) hM1
        _ = (1 - α) * L := 𝓛 hz0 _
  have hBad2 : (Bad.card : ℝ) ≤ A1 * z / L ^ 2 + A1 * (1 - α) * (z / L) + z ^ ((1 : ℝ) / 2) * R0 := by
    refine hBad_le.trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, 𝔫, nsmul_eq_mul]
    have hR0 : 0 ≤ R0 := by positivity
    have t1 : A0 * z / L ^ 2 * ∑ m ∈ Icc 1 M, G m / m ≤ A0 * z / L ^ 2 * (𝒝 4 * (1 + (1 - α) * L)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hsumG.trans (mul_le_mul_of_nonneg_left (by linarith) (𝒲 _).le)
    have t2 : ((M + 1 - 1 : ℕ) : ℝ) * R0 ≤ z ^ ((1 : ℝ) / 2) * R0 := by
      apply mul_le_mul_of_nonneg_right _ hR0
      simp only [𝔓]; linarith
    have e : A0 * z / L ^ 2 * (𝒝 4 * (1 + (1 - α) * L)) =
        A1 * z / L ^ 2 + A1 * (1 - α) * (z / L) := by
      rw [hA1]; field_simp
    linarith
  -- asymptotic comparisons
  have b1 : A1 * z / L ^ 2 ≤ z / (40 * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h40 := mul_le_mul_of_nonneg_left hLA (mul_nonneg hz0.le hL0.le)
    have e1 : A1 * z * (40 * L) = z * L * (40 * A1) := by ring
    have e2 : z * L ^ 2 = z * L * L := by ring
    rw [e1, e2]; exact h40
  have b2 : A1 * (1 - α) * (z / L) ≤ z / (40 * L) := by
    have : z / (40 * L) = 1 / 40 * (z / L) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hA1α (by positivity)
  have b3 : z ^ ((1 : ℝ) / 2) * R0 ≤ z / (40 * L) := by
    have h := hz₃ z hzz₃
    rw [𝒰, 𝒰, abs_of_nonneg (𝓂 hL0.le _),
      abs_of_nonneg (𝓂 hz0.le _), show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, 𝔑] at h
    have hzz : z ^ ((1 : ℝ) / 2) * D * z ^ ((3 : ℝ) / 8) = z := by
      show z ^ ((1 : ℝ) / 2) * z ^ ((1 : ℝ) / 8) * z ^ ((3 : ℝ) / 8) = z
      rw [← 𝓬 hz0, ← 𝓬 hz0]; norm_num
    rw [le_div_iff₀ (by positivity), hR0]
    have hp : 0 ≤ z ^ ((1 : ℝ) / 2) * D := by positivity
    have := mul_le_mul_of_nonneg_left h (mul_nonneg hp (by positivity : (0 : ℝ) ≤ 160 * C12))
    have e1 : z ^ ((1 : ℝ) / 2) * (4 * C12 * D * L ^ 12) * (40 * L) =
        z ^ ((1 : ℝ) / 2) * D * (160 * C12) * L ^ 13 := by ring
    have e2 : z ^ ((1 : ℝ) / 2) * D * (160 * C12) * (1 / (160 * C12) * z ^ ((3 : ℝ) / 8)) = z := by
      calc _ = z ^ ((1 : ℝ) / 2) * D * z ^ ((3 : ℝ) / 8) := by field_simp
        _ = z := hzz
    rw [e1]; linarith
  have b4 : z ^ ((1 + α) / 2) ≤ z / (40 * L) := by
    have h := hz₄ z hzz₄
    rw [𝒰, 𝒰, 𝔣, abs_of_nonneg hL0.le,
      abs_of_nonneg (𝓂 hz0.le _)] at h
    have hzz : z ^ ((1 + α) / 2) * z ^ ((1 - α) / 2) = z := by
      rw [← 𝓬 hz0]; ring_nf; simp
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h (𝓂 hz0.le ((1 + α) / 2))
    nlinarith
  -- count
  have hWsplit : (W.card : ℝ) ≤ Good.card + Bad.card := by
    have : W ⊆ Good ∪ Bad := by
      intro q hq
      simp only [hW, hGood, hBad, mem_filter, mem_union] at hq ⊢
      by_cases h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q - 1 → (ℓ : ℝ) ≤ z ^ α
      · exact Or.inl ⟨hq.1, hq.2.1, hq.2.2, h⟩
      · exact Or.inr ⟨hq.1, hq.2.1, hq.2.2, h⟩
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have hWlow := hdy z hzz₂
  have : z / (10 * L) = 4 * (z / (40 * L)) := by field_simp; ring
  linarith


end SmoothQ


theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R2.H2 :=
  SmoothQ.glue Sieve2.sieve2 LeanClassics.MertensSecond.sum_inv_prime_explicit
