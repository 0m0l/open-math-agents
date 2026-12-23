import FormalConjectures.ErdosProblems.«685»
import Mathlib

/-!
# Harvest reduction R3 of Erdős Problem 685(i): the primes `p ≤ k` are negligible

The target is
`ω(C(n,k)) = (1 + o(1)) * k * Σ_{k < p < n} 1/p`, uniformly for `n^ε < k ≤ n^(1-ε)`.

At most `π(k)` primes `p ≤ k` divide `C(n,k)`, so the primes up to `k` contribute at most `π(k)`,
and the point of this file is that this contribution is `o(k * Σ_{k<p<n} 1/p)` — proved here from
Chebyshev's bounds alone, with **no** PNT, Mertens or large-sieve input:

* `π(k) ≤ δ k` eventually for `k ≥ n^ε` (`primeCounting_le_small`, from
  `Chebyshev.eventually_primeCounting_le` via `π ⌊k⌋₊ = Nat.primeCounting k`);
* `Σ_{k<p<n} 1/p ≥ ε/8` for `1 ≤ k ≤ n^(1-ε)` (`primeRecipSum_ge`), obtained by Abel summation
  from Chebyshev's explicit lower bound `π(x) ≥ (log 2 / 4) · x / log x` (x ≥ 100); the numeric
  constant used is `log 2 / 4 ≈ 0.1733 > 1/8`.

Hence `π(k) ≤ δ · k · Σ_{k<p<n} 1/p` for every `δ > 0` and all large `n` (`small_negligible`).
The reduction therefore splits the target into the same estimate carried by the primes `p > k`
only (upper `H1`, lower `H2`): a strictly weaker obligation than the target, since the `p ≤ k`
part is discharged here.

All auxiliary machinery (the prime indicator `pind`, the counting function `A`, the explicit
Chebyshev π bounds and the Abel-summation step) is self-contained in this file and reduces only to
Mathlib's `Chebyshev.eventually_primeCounting_le` and `Chebyshev.pi_ge'`; nothing is imported from
an unmerged file. The hypotheses, the split and the negligibility estimate are new in this file.
-/

open Filter
open scoped ArithmeticFunction.omega

namespace OMA.R_Erdos685_erdos_685_parts_i_R3

/-- Upper bound carried by the large primes alone: `#{p | C(n,k) : p > k} ≤ (1+δ) k Σ 1/p`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      (((n.choose k).primeFactors.filter (fun p => k < p)).card : ℝ) ≤
        (1 + δ) * ((k : ℝ) * Erdos685.primeRecipSum k n)

/-- Lower bound carried by the large primes alone: `#{p | C(n,k) : p > k} ≥ (1-δ) k Σ 1/p`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      (1 - δ) * ((k : ℝ) * Erdos685.primeRecipSum k n) ≤
        (((n.choose k).primeFactors.filter (fun p => k < p)).card : ℝ)

/-- Chebyshev's upper bound for `π`: eventually `π(k) ≤ δ * k` for all `n^ε ≤ k`. -/
theorem primeCounting_le_small (ε δ : ℝ) (hε0 : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n : ℝ) ^ ε ≤ (k : ℝ) → (Nat.primeCounting k : ℝ) ≤ δ * (k : ℝ) := by
  -- Chebyshev: eventually `π ⌊x⌋₊ ≤ (log 4 + 1) * x / log x`.
  obtain ⟨X, hX⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hXle : ∀ᶠ n : ℕ in atTop, X ≤ (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop X)
  have hlog : ∀ᶠ n : ℕ in atTop, (Real.log 4 + 1) / δ / ε ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((Real.log 4 + 1) / δ / ε))
  filter_upwards [hXle, hlog, eventually_ge_atTop 2] with n hnX hnlog hn2
  intro k hk
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpowpos : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hnpos ε
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hpowpos hk
  have hkX : X ≤ (k : ℝ) := le_trans hnX hk
  -- `log k ≥ ε log n ≥ (log 4 + 1)/δ`.
  have hlogk' : ε * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log hpowpos hk
    rwa [Real.log_rpow hnpos] at h
  have h1 : (Real.log 4 + 1) / δ ≤ Real.log (n : ℝ) * ε := by
    have h := mul_le_mul_of_nonneg_right hnlog hε0.le
    rwa [div_mul_cancel₀ ((Real.log 4 + 1) / δ) hε0.ne'] at h
  have hbig : Real.log 4 + 1 ≤ δ * Real.log (k : ℝ) := by
    have h2 : δ * ((Real.log 4 + 1) / δ) ≤ δ * (Real.log (n : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left h1 hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h2
    nlinarith [h2, hlogk']
  -- `log k > 0` (needed to clear the denominator in Chebyshev).
  have hn1 : 1 < n := by omega
  have hlognpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hlogpos : 0 < Real.log (k : ℝ) := by
    nlinarith [hlogk', mul_pos hε0 hlognpos]
  -- Chebyshev at `x = k`, with `⌊(k : ℝ)⌋₊ = k`.
  have hcheb : (Nat.primeCounting k : ℝ) ≤ (Real.log 4 + 1) * (k : ℝ) / Real.log (k : ℝ) := by
    have h := hX (k : ℝ) hkX
    simpa only [Nat.floor_natCast] using h
  rw [le_div_iff₀ hlogpos] at hcheb
  -- Multiply `hbig` by `k > 0` and cancel `log k > 0`.
  nlinarith [hcheb, hbig, hkpos, hlogpos]

-- The reciprocal prime sum over `(k, n]` is at least `ε/8`, uniformly in `k ≤ n^(1-ε)`:
-- Abel summation from Chebyshev's lower bound for `θ` (no PNT / Mertens input).
open Filter
open MeasureTheory
open scoped Nat.Prime

namespace Erdos685R2RecipAux

/-- The indicator of the primes, as a real-valued function. -/
private noncomputable def pind : ℕ → ℝ := fun m => if m.Prime then 1 else 0

/-- The summatory function of `pind`: for `t ≥ 0` this is `π ⌊t⌋₊`. -/
private noncomputable def A : ℝ → ℝ := fun t => ∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m

lemma sum_Icc_pind (N : ℕ) : ∑ m ∈ Finset.Icc 0 N, pind m = (Nat.primeCounting N : ℝ) := by
  have hc : ((Finset.Icc 0 N).filter Nat.Prime).card = Nat.primeCounting N := by
    rw [← Nat.primesLE_eq_filter_Icc_zero, Nat.primesLE_card_eq_primeCounting]
  have h : ∑ m ∈ (Finset.Icc 0 N).filter Nat.Prime, (1 : ℝ) = (Nat.primeCounting N : ℝ) := by
    rw [Finset.sum_const, hc, nsmul_eq_mul, mul_one]
  rw [← h]
  simp only [pind]
  rw [Finset.sum_filter]

lemma A_eq (t : ℝ) : A t = (Nat.primeCounting ⌊t⌋₊ : ℝ) := sum_Icc_pind ⌊t⌋₊

/-- `log y ≤ y / 2` for `y ≥ 16`. -/
lemma log_le_half {y : ℝ} (hy : 16 ≤ y) : Real.log y ≤ y / 2 := by
  have hy0 : 0 < y := by linarith
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy0.le]; ring
  have h2 : Real.log (Real.sqrt y) ≤ Real.sqrt y := Real.log_le_self (Real.sqrt_nonneg y)
  have h3 : 2 * Real.sqrt y ≤ y / 2 := by
    nlinarith [Real.sq_sqrt hy0.le, Real.sqrt_nonneg y]
  linarith

/-- Chebyshev's lower bound in the convenient form `(log 2 / 4) x / log x ≤ π x`. -/
lemma primeCounting_lower_cheb : ∀ x : ℝ, 100 ≤ x →
    (Real.log 2 / 4) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  intro x hx
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hpi := Chebyshev.pi_ge' hx1
  have key : (Real.log 2 / 4) * x ≤ (x - 1) * Real.log 2 - Real.log (x + 2) := by
    have h1 : Real.log (x + 2) ≤ (x + 2) / 2 := log_le_half (by linarith)
    nlinarith [Real.log_two_gt_d9]
  calc (Real.log 2 / 4) * x / Real.log x
      ≤ ((x - 1) * Real.log 2 - Real.log (x + 2)) / Real.log x := by gcongr
    _ ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := hpi

/-- Chebyshev's upper bound in the convenient form `π x ≤ 5 x / log x` eventually. -/
lemma eventually_primeCounting_le_five :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 5 * x / Real.log x := by
  filter_upwards [Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have h4 : Real.log 4 ≤ 4 := by
    simpa using Real.log_le_self (show (0 : ℝ) ≤ 4 by norm_num)
  calc (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x := hx
    _ ≤ 5 * x / Real.log x := by gcongr; linarith


/-- Summation by parts with the Chebyshev lower bound: the sum of `1/p` over `k < p ≤ n`
dominates `c · (log n - log k)/log n` minus the boundary term `π k / k`. -/
lemma interval_prime_sum_lower (k n : ℕ) (hk : 100 ≤ k) (hkn : k ≤ n) :
    (Real.log 2 / 4) * ((Real.log n - Real.log k) / Real.log n)
      - (Nat.primeCounting k : ℝ) / k
      ≤ ∑ m ∈ (Finset.Ioc k n).filter Nat.Prime, (1 : ℝ) / m := by
  have hkR : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
  have hc0 : 0 < Real.log 2 / 4 := by linarith [Real.log_two_gt_d9]
  -- differentiability / integrability for Abel summation
  have hdiff : ∀ t ∈ Set.Icc (k : ℝ) (n : ℝ), DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht
    exact differentiableAt_inv (by linarith [ht.1, hkR])
  have hderiv : deriv (fun t : ℝ => t⁻¹) = fun t : ℝ => -(t ^ 2)⁻¹ := by
    funext t
    exact deriv_inv
  have hint : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc (k : ℝ) (n : ℝ)) := by
    rw [hderiv]
    refine ContinuousOn.integrableOn_Icc ?_
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    have h1 : (0 : ℝ) < t := by linarith [ht.1, hkR]
    positivity
  -- Abel summation
  have habel := sum_mul_eq_sub_sub_integral_mul (c := pind) (f := fun t : ℝ => t⁻¹)
    (a := (k : ℝ)) (b := (n : ℝ)) hkpos.le hknR hdiff hint
  -- identify the left-hand side
  have hsum : ∑ m ∈ Finset.Ioc ⌊(k : ℝ)⌋₊ ⌊(n : ℝ)⌋₊, ((m : ℝ))⁻¹ * pind m
      = ∑ m ∈ (Finset.Ioc k n).filter Nat.Prime, (1 : ℝ) / m := by
    rw [Nat.floor_natCast, Nat.floor_natCast]
    simp only [pind]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · simp [one_div]
    · simp
  -- identify the boundary terms
  have hAn : (∑ m ∈ Finset.Icc 0 ⌊(n : ℝ)⌋₊, pind m) = (Nat.primeCounting n : ℝ) := by
    change A (n : ℝ) = _
    rw [A_eq, Nat.floor_natCast]
  have hAk : (∑ m ∈ Finset.Icc 0 ⌊(k : ℝ)⌋₊, pind m) = (Nat.primeCounting k : ℝ) := by
    change A (k : ℝ) = _
    rw [A_eq, Nat.floor_natCast]
  -- replace the derivative and flip the sign of the integral
  have hderivA :
      ∫ t in Set.Ioc (k : ℝ) (n : ℝ), deriv (fun t : ℝ => t⁻¹) t * (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m)
      = - ∫ t in Set.Ioc (k : ℝ) (n : ℝ), (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) / t ^ 2 := by
    have hpt : ∀ t : ℝ, deriv (fun t : ℝ => t⁻¹) t * (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m)
        = -((∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) / t ^ 2) := by
      intro t
      rw [deriv_inv]
      ring
    simp only [hpt]
    exact integral_neg _
  rw [hsum, hAn, hAk, hderivA] at habel
  -- the integral lower bound
  have hIntLB : (Real.log 2 / 4) * ((Real.log n - Real.log k) / Real.log n)
      ≤ ∫ t in Set.Ioc (k : ℝ) (n : ℝ), (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) / t ^ 2 := by
    rw [← intervalIntegral.integral_of_le hknR]
    have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ici (1 : ℝ)) := by
      apply ContinuousOn.inv₀ (by fun_prop)
      intro t ht
      have h1 : (1 : ℝ) ≤ t := ht
      positivity
    have hg : LocallyIntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ici (1 : ℝ)) :=
      hcont.locallyIntegrableOn measurableSet_Ici
    have hloc := locallyIntegrableOn_mul_sum_Icc (c := pind) (a := (1 : ℝ)) (m := 0)
      zero_le_one hg
    have hIntA : IntegrableOn (fun t : ℝ => (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) / t ^ 2)
        (Set.Icc (k : ℝ) (n : ℝ)) := by
      have hsub : Set.Icc (k : ℝ) (n : ℝ) ⊆ Set.Ici (1 : ℝ) := by
        intro t ht
        exact le_trans (by linarith : (1 : ℝ) ≤ (k : ℝ)) ht.1
      refine (hloc.integrableOn_compact_subset hsub isCompact_Icc).congr_fun ?_ measurableSet_Icc
      intro t _
      show (t ^ 2)⁻¹ * (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) = _ / t ^ 2
      ring
    have hIntB : IntegrableOn (fun t : ℝ => ((Real.log 2 / 4) / Real.log n) * (1 / t))
        (Set.Icc (k : ℝ) (n : ℝ)) := by
      refine ContinuousOn.integrableOn_Icc ?_
      have h1 : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc (k : ℝ) (n : ℝ)) := by
        refine ContinuousOn.div continuousOn_const continuousOn_id ?_
        intro t ht
        have h2 : (0 : ℝ) < t := by linarith [ht.1, hkR]
        positivity
      exact continuousOn_const.mul h1
    -- pointwise comparison
    have hmono : ∫ t in (k : ℝ)..(n : ℝ), ((Real.log 2 / 4) / Real.log n) * (1 / t)
        ≤ ∫ t in (k : ℝ)..(n : ℝ), (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) / t ^ 2 := by
      refine intervalIntegral.integral_mono_on hknR ?_ ?_ ?_
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hknR]
        exact hIntB
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hknR]
        exact hIntA
      · intro t ht
        have ht100 : (100 : ℝ) ≤ t := le_trans hkR ht.1
        have htpos : 0 < t := by linarith
        have htlog : 0 < Real.log t := Real.log_pos (by linarith)
        have hltn : Real.log t ≤ Real.log n := Real.log_le_log htpos ht.2
        have hpi := primeCounting_lower_cheb t ht100
        have hAt : (Real.log 2 / 4) * t / Real.log t
            ≤ (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) := by
          rw [sum_Icc_pind]
          exact hpi
        have ht2 : 0 < t ^ 2 := by positivity
        have h4 : (Real.log 2 / 4) * t / Real.log t / t ^ 2
            ≤ (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) / t ^ 2 := by
          gcongr
        calc ((Real.log 2 / 4) / Real.log n) * (1 / t)
            = (Real.log 2 / 4) / (t * Real.log n) := by field_simp
          _ ≤ (Real.log 2 / 4) / (t * Real.log t) := by
              apply div_le_div_of_nonneg_left hc0.le
              · nlinarith
              · nlinarith
          _ = (Real.log 2 / 4) * t / Real.log t / t ^ 2 := by field_simp
          _ ≤ (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) / t ^ 2 := by gcongr
    have hcalc : ∫ t in (k : ℝ)..(n : ℝ), ((Real.log 2 / 4) / Real.log n) * (1 / t)
        = (Real.log 2 / 4) * ((Real.log n - Real.log k) / Real.log n) := by
      rw [intervalIntegral.integral_const_mul]
      rw [integral_one_div_of_pos hkpos hnpos]
      rw [← Real.log_div (ne_of_gt hnpos) (ne_of_gt hkpos)]
      field_simp
    linarith
  -- assemble
  have hAn' : (↑n : ℝ)⁻¹ * (Nat.primeCounting n : ℝ) = (Nat.primeCounting n : ℝ) / n := by
    rw [inv_eq_one_div]
    ring
  have hAk' : (↑k : ℝ)⁻¹ * (Nat.primeCounting k : ℝ) = (Nat.primeCounting k : ℝ) / k := by
    rw [inv_eq_one_div]
    ring
  simp only [hAn', hAk'] at habel
  have hfin : (Nat.primeCounting n : ℝ) / n - (Nat.primeCounting k : ℝ) / k
      - -∫ t in Set.Ioc (k : ℝ) (n : ℝ), (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) / t ^ 2
      = (Nat.primeCounting n : ℝ) / n - (Nat.primeCounting k : ℝ) / k
        + ∫ t in Set.Ioc (k : ℝ) (n : ℝ), (∑ m ∈ Finset.Icc 0 ⌊t⌋₊, pind m) / t ^ 2 := by ring
  rw [hfin] at habel
  have hnonneg : 0 ≤ (Nat.primeCounting n : ℝ) / n :=
    div_nonneg (Nat.cast_nonneg _) hnpos.le
  linarith

/-- Enlarging `Ioo k n` to `Ioc k n` adds at most the single term `1/n`. -/
lemma Ioc_prime_sum_le_Ioo_prime_sum_add (k n : ℕ) :
    (∑ m ∈ (Finset.Ioc k n).filter Nat.Prime, (1 : ℝ) / m)
      ≤ (∑ m ∈ (Finset.Ioo k n).filter Nat.Prime, (1 : ℝ) / m) + 1 / (n : ℝ) := by
  rcases lt_or_ge k n with hkn | hnk
  · have hIoc : Finset.Ioc k n = insert n (Finset.Ioo k n) :=
      (Finset.Ioo_insert_right hkn).symm
    rw [hIoc, Finset.filter_insert]
    split_ifs with hn
    · rw [Finset.sum_insert (by simp)]
      have h : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith
    · have h : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith
  · rw [Finset.Ioc_eq_empty_of_le hnk]
    simp only [Finset.filter_empty, Finset.sum_empty]
    positivity


end Erdos685R2RecipAux

/-- **S2 of the R3 reduction.** The reciprocal prime sum `Σ_{k < p < n} 1/p` is at least
`ε / 8`, uniformly for `1 ≤ k ≤ n ^ (1 - ε)`. -/
theorem primeRecipSum_ge (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      ε / 8 ≤ Erdos685.primeRecipSum k n := by
  have hcpos : 0 < Real.log 2 / 4 := by nlinarith [Real.log_two_gt_d9]
  have hc8 : (1 / 8 : ℝ) < Real.log 2 / 4 := by nlinarith [Real.log_two_gt_d9]
  set δ : ℝ := ε * (Real.log 2 / 4 - 1 / 8) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; nlinarith
  -- a fixed threshold `K` above which Chebyshev's upper bound beats `δ`
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp Erdos685R2RecipAux.eventually_primeCounting_le_five
  set X : ℝ := max (max X₁ 100) (Real.exp (5 / δ)) + 1 with hX
  set K : ℕ := ⌈X⌉₊ with hK
  have hKX : X ≤ (K : ℝ) := Nat.le_ceil X
  have hXge1 : X₁ ≤ X := by
    rw [hX]
    linarith [le_max_left (max X₁ 100) (Real.exp (5 / δ)), le_max_left X₁ 100]
  have hXge100 : (100 : ℝ) ≤ X := by
    rw [hX]
    linarith [le_max_left (max X₁ 100) (Real.exp (5 / δ)), le_max_right X₁ 100]
  have hXexp : Real.exp (5 / δ) ≤ X := by
    rw [hX]
    linarith [le_max_right (max X₁ 100) (Real.exp (5 / δ))]
  have hKX1 : X₁ ≤ (K : ℝ) := le_trans hXge1 hKX
  have hK100 : (100 : ℝ) ≤ (K : ℝ) := le_trans hXge100 hKX
  have hKexp : Real.exp (5 / δ) ≤ (K : ℝ) := le_trans hXexp hKX
  have hKlog : 5 / δ ≤ Real.log (K : ℝ) := by
    have h1 : Real.log (Real.exp (5 / δ)) ≤ Real.log (K : ℝ) :=
      Real.log_le_log (Real.exp_pos _) hKexp
    rwa [Real.log_exp] at h1
  -- eventual smallness conditions on `n`
  have he : 0 < 1 - ε := by linarith
  have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [hrpow.eventually (eventually_ge_atTop (K : ℝ)),
    eventually_ge_atTop (max 2 (⌈1 / δ⌉₊ + 1))] with n hnK hnbig
  intro k hk1 hk2
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 _) hnbig
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hceil : (⌈1 / δ⌉₊ : ℝ) ≤ (n : ℝ) := by
    have h1 : (⌈1 / δ⌉₊ + 1 : ℕ) ≤ n := le_trans (le_max_right 2 _) hnbig
    have h2 : ((⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hnδ : 1 / δ ≤ (n : ℝ) := (Nat.le_ceil (1 / δ)).trans hceil
  have hinv : 1 / (n : ℝ) ≤ δ := by
    have hmul : 1 ≤ δ * (n : ℝ) := by
      have h := (div_le_iff₀ hδpos).mp hnδ
      linarith
    rw [div_le_iff₀ hnpos]
    linarith
  -- shift the left endpoint up to `k' = max k K`
  set k' : ℕ := max k K with hk'def
  have hk'geK : K ≤ k' := le_max_right _ _
  have hk'gek : k ≤ k' := le_max_left _ _
  have hk'100 : 100 ≤ k' := by
    have h : (100 : ℝ) ≤ (k' : ℝ) := le_trans hK100 (by exact_mod_cast hk'geK)
    exact_mod_cast h
  have hk'le : (k' : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
    rw [hk'def, Nat.cast_max]
    exact max_le hk2 hnK
  have hk'le_n : k' ≤ n := by
    have h1 : (k' : ℝ) ≤ (n : ℝ) :=
      hk'le.trans (Real.rpow_le_self_of_one_le hn1 (by linarith))
    exact_mod_cast h1
  have hk'pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
  have hlogk'pos : 0 < Real.log (k' : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k'))
  have hlogk'le : Real.log (k' : ℝ) ≤ (1 - ε) * Real.log (n : ℝ) := by
    have h := Real.log_le_log hk'pos hk'le
    rwa [Real.log_rpow hnpos] at h
  have hratio : ε ≤ (Real.log (n : ℝ) - Real.log (k' : ℝ)) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogpos]
    nlinarith
  -- Chebyshev's upper bound at `k'`
  have hpi : (Nat.primeCounting k' : ℝ) ≤ 5 * (k' : ℝ) / Real.log (k' : ℝ) := by
    have h := hX₁ (k' : ℝ) (le_trans hKX1 (by exact_mod_cast hk'geK))
    rwa [Nat.floor_natCast] at h
  have hpiδ : (Nat.primeCounting k' : ℝ) / (k' : ℝ) ≤ δ := by
    have h1 : (Nat.primeCounting k' : ℝ) / (k' : ℝ)
        ≤ (5 * (k' : ℝ) / Real.log (k' : ℝ)) / (k' : ℝ) :=
      div_le_div_of_nonneg_right hpi hk'pos.le
    have h2 : (5 * (k' : ℝ) / Real.log (k' : ℝ)) / (k' : ℝ)
        = 5 / Real.log (k' : ℝ) := by
      field_simp
    have hlogKle : Real.log (K : ℝ) ≤ Real.log (k' : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hk'geK)
    have h4 : 5 / δ ≤ Real.log (k' : ℝ) := le_trans hKlog hlogKle
    have h3 : 5 / Real.log (k' : ℝ) ≤ δ := by
      rw [div_le_iff₀ hlogk'pos]
      have h5 : δ * (5 / δ) ≤ δ * Real.log (k' : ℝ) :=
        mul_le_mul_of_nonneg_left h4 hδpos.le
      field_simp at h5
      linarith
    linarith
  -- Abel summation plus Chebyshev's lower bound, at `k'`
  have hAbel := Erdos685R2RecipAux.interval_prime_sum_lower k' n hk'100 hk'le_n
  have hS : ε / 8 + δ ≤ ∑ m ∈ (Finset.Ioc k' n).filter Nat.Prime, (1 : ℝ) / m := by
    have hstep : Real.log 2 / 4 * ε - δ
        ≤ Real.log 2 / 4 * ((Real.log (n : ℝ) - Real.log (k' : ℝ)) / Real.log (n : ℝ))
          - (Nat.primeCounting k' : ℝ) / (k' : ℝ) := by
      have h1 : Real.log 2 / 4 * ε
          ≤ Real.log 2 / 4 * ((Real.log (n : ℝ) - Real.log (k' : ℝ)) / Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio hcpos.le
      linarith
    have heq : Real.log 2 / 4 * ε - δ = ε / 8 + δ := by
      rw [hδ]; ring
    linarith
  -- shrink the upper endpoint from `≤ n` to `< n`, then `k'` back to `k`
  have hconv := Erdos685R2RecipAux.Ioc_prime_sum_le_Ioo_prime_sum_add k' n
  have hsub : (Finset.Ioo k' n).filter Nat.Prime ⊆ (Finset.Ioo k n).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2⟩
    rw [Finset.mem_Ioo] at hp ⊢
    omega
  have hmono : ∑ m ∈ (Finset.Ioo k' n).filter Nat.Prime, (1 : ℝ) / m
      ≤ ∑ m ∈ (Finset.Ioo k n).filter Nat.Prime, (1 : ℝ) / m := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro x _ _
    positivity
  show ε / 8 ≤ Erdos685.primeRecipSum k n
  unfold Erdos685.primeRecipSum
  linarith

/-- The prime divisors of `C(n,k)` that are `≤ k` are a subset of the primes `≤ k`. -/
theorem small_card_le_primeCounting (k n : ℕ) :
    ((n.choose k).primeFactors.filter (fun p => p ≤ k)).card ≤ Nat.primeCounting k := by
  have hsub :
      (n.choose k).primeFactors.filter (fun p => p ≤ k) ⊆ Nat.primesLE k := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨hp.2, hp.1.1⟩
  calc ((n.choose k).primeFactors.filter (fun p => p ≤ k)).card
      ≤ (Nat.primesLE k).card := Finset.card_le_card hsub
    _ = Nat.primeCounting k := Nat.primesLE_card_eq_primeCounting k

/-- The primes `≤ k` and the primes `> k` partition the prime divisors of `C(n,k)`. -/
theorem card_split (k n : ℕ) :
    ((n.choose k).primeFactors.filter (fun p => p ≤ k)).card
        + ((n.choose k).primeFactors.filter (fun p => k < p)).card
      = ((n.choose k).primeFactors).card := by
  have h : ((n.choose k).primeFactors.filter (fun p => k < p))
      = ((n.choose k).primeFactors.filter (fun p => ¬ p ≤ k)) :=
    Finset.filter_congr fun p _ => by omega
  rw [h, Finset.card_filter_add_card_filter_not (s := (n.choose k).primeFactors)
    (p := fun p => p ≤ k)]

/-- The primes `≤ k` contribute `o(k * Σ_{k<p<n} 1/p)`: this is the easy half of 685(i),
proved from Chebyshev's bounds only. -/
theorem small_negligible (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        (((n.choose k).primeFactors.filter (fun p => p ≤ k)).card : ℝ) ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := by
  have hδ' : (0 : ℝ) < δ * ε / 8 := by positivity
  filter_upwards [primeCounting_le_small ε (δ * ε / 8) hε0 hδ',
    primeRecipSum_ge ε hε0 hε1, eventually_ge_atTop 2] with n hpi hS hn2
  intro k hk hk2
  have hk1 : 1 ≤ k := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := by
      simpa using Real.one_le_rpow hn1 hε0.le
    have hklt : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt h1 hk
    have : (1 : ℕ) < k := by exact_mod_cast hklt
    omega
  have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hS' : ε / 8 ≤ Erdos685.primeRecipSum k n := hS k hk1 hk2
  calc (((n.choose k).primeFactors.filter (fun p => p ≤ k)).card : ℝ)
      ≤ (Nat.primeCounting k : ℝ) := by exact_mod_cast small_card_le_primeCounting k n
    _ ≤ (δ * ε / 8) * (k : ℝ) := hpi k hk.le
    _ = δ * ((k : ℝ) * (ε / 8)) := by ring
    _ ≤ δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := by
        have hnn : (0 : ℝ) ≤ δ := hδ.le
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS' hkpos) hnn
        simpa only [mul_assoc] using this

theorem main : H1 → H2 → type_of% @Erdos685.erdos_685.parts.i := by
  intro h1 h2 ε hε δ hδ
  have hδ2 : (0 : ℝ) < δ / 2 := by linarith
  -- work with `η = min ε (1/2)` so that the auxiliary lemmas only need `ε < 1`;
  -- the hypotheses become weaker, so the estimate transfers.
  set η : ℝ := min ε (1 / 2) with hηdef
  have hη0 : 0 < η := lt_min hε (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηε : η ≤ ε := min_le_left _ _
  filter_upwards [h1 η hη0 (δ / 2) hδ2, h2 η hη0 (δ / 2) hδ2,
    small_negligible η (δ / 2) hη0 hη1 hδ2, eventually_ge_atTop 2] with n hup hlow hsmall hn2
  intro k hk hk2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk' : (n : ℝ) ^ η < (k : ℝ) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 hηε) hk
  have hk2' : (k : ℝ) ≤ (n : ℝ) ^ (1 - η) :=
    hk2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hup' := hup k hk' hk2'
  have hlow' := hlow k hk' hk2'
  have hsmall' := hsmall k hk' hk2'
  have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hX0 : (0 : ℝ) ≤ (k : ℝ) * Erdos685.primeRecipSum k n := by
    have : (0 : ℝ) ≤ Erdos685.primeRecipSum k n := by
      unfold Erdos685.primeRecipSum
      positivity
    positivity
  have hA0 : (0 : ℝ) ≤
      (((n.choose k).primeFactors.filter (fun p => p ≤ k)).card : ℝ) := by positivity
  have hω : (ω (n.choose k) : ℝ) = (((n.choose k).primeFactors).card : ℝ) := by
    simp only [Nat.primeFactors, List.card_toFinset, ArithmeticFunction.cardDistinctFactors_apply]
  have hPR : (((n.choose k).primeFactors).card : ℝ) =
      (((n.choose k).primeFactors.filter (fun p => p ≤ k)).card : ℝ)
        + (((n.choose k).primeFactors.filter (fun p => k < p)).card : ℝ) := by
    have := card_split k n
    push_cast [← this]
    ring
  have hA : (((n.choose k).primeFactors.filter (fun p => p ≤ k)).card : ℝ)
      ≤ δ * ((k : ℝ) * Erdos685.primeRecipSum k n) / 2 := by
    refine hsmall'.trans (le_of_eq ?_)
    ring
  have hB : (((n.choose k).primeFactors.filter (fun p => k < p)).card : ℝ)
      ≤ (k : ℝ) * Erdos685.primeRecipSum k n
        + δ * ((k : ℝ) * Erdos685.primeRecipSum k n) / 2 := by
    refine hup'.trans (le_of_eq ?_)
    ring
  have hB' : (k : ℝ) * Erdos685.primeRecipSum k n
        - δ * ((k : ℝ) * Erdos685.primeRecipSum k n) / 2
      ≤ (((n.choose k).primeFactors.filter (fun p => k < p)).card : ℝ) := by
    refine le_trans (le_of_eq ?_) hlow'
    ring
  rw [hω, hPR, abs_le]
  constructor <;> nlinarith [hA, hB, hB', hA0, hX0, hkpos]

end OMA.R_Erdos685_erdos_685_parts_i_R3
