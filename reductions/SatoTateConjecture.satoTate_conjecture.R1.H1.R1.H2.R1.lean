import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1
import Mathlib

-- Reduction SatoTateConjecture.satoTate_conjecture.R1.H1.R1.H2.R1 of the symmetric-power character average
-- Credit: @Jinxboy

/-!
# From symmetric-power L-functions to vanishing character averages

For a signed sequence g dominated by C times the von Mangoldt function,
apply Wiener–Ikehara to g + CΛ and to Λ. Subtraction gives a sum of size o(x).
The gap between ψ and θ controls the proper prime powers. The gap between
π(x) log x and θ(x) controls removing the logarithms from bounded weights.
A final comparison discards any finite set of exceptional primes.

The arithmetic input corresponds to the unitary shift s ↦ s + m/2 in
Barnet-Lamb, Geraghty, Harris and Taylor, A family of Calabi–Yau varieties
and potential automorphy II, Corollary 8.8, DOI 10.2977/PRIMS/31.
The analytic input is the nonnegative Wiener–Ikehara theorem in the form of
the Mathlib backport in proofs/oeis-a136799.lean.
-/

namespace OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1_H2_R1

open Nat hiding log
open Filter Finset Real Asymptotics
open ArithmeticFunction hiding log
open ArithmeticFunction.vonMangoldt
open scoped Topology Nat.Prime

/-- The nonnegative Wiener–Ikehara theorem with a linear partial-sum bound. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℝ) (C A : ℝ) (G : ℂ → ℂ),
    (∀ n : ℕ, ∑ i ∈ range n, f i ≤ C * n) →
    ContinuousOn G {s : ℂ | 1 ≤ s.re} →
    Set.EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (f n : ℂ)) s - A / (s - 1))
      {s : ℂ | 1 < s.re} →
    (0 ≤ f) →
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, f n) / x) atTop (𝓝 A)

/-- The normalized symmetric-power L-function, with the bad factors omitted.
Only the first prime coefficients, a bound on all coefficients of the negative
logarithmic derivative, and regularity and nonvanishing on Re s ≥ 1 are needed.
The bound also gives convergence of the series for Re s > 1. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ SatoTateConjecture.HasCM E →
    ∀ m : ℕ, 1 ≤ m →
      ∃ (g : ℕ → ℝ) (C : ℝ) (L : ℂ → ℂ), 0 ≤ C ∧
        (∀ n, |g n| ≤ C * ArithmeticFunction.vonMangoldt n) ∧
        (∀ᶠ p : ℕ in atTop, p.Prime → g p =
          (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (SatoTateConjecture.normalisedAp E p) *
            Real.log p) ∧
        (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s ∧ L s ≠ 0) ∧
        (∀ s : ℂ, 1 < s.re → -deriv L s / L s = LSeries (fun n ↦ (g n : ℂ)) s)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a136799.lean (via LTS Wiki)
-- Backport by @kaleidoKurt, reused by @jmbejara.
-- Chebyshev comparisons, adapted from Mathlib by Alastair Irving, Terry Tao and
-- Ruben Van de Velde, Apache 2.0. The subsequent arguments use signed weights.
open Chebyshev

theorem sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, ArithmeticFunction.vonMangoldt i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

theorem isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' (by filter_upwards with x hx; simp_all)]
  apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop).congr
  grind

theorem isLittleO_primeCounting_mul_log_sub_theta :
    (fun x ↦ π ⌊x⌋₊ * log x - θ x) =o[atTop] id := by
  refine (integral_theta_div_log_sq_isLittleO.mul_isBigO (isBigO_refl log atTop)).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2]
    grind [primeCounting_eq_theta_div_log_add_integral, Real.log_pos]
  · filter_upwards [eventually_gt_atTop 1] with x hx
    grind [log_pos hx]

lemma mangoldt_extension :
    ∃ G : ℂ → ℂ, ContinuousOn G {s : ℂ | 1 ≤ s.re} ∧
      Set.EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s - 1 / (s - 1))
        {s : ℂ | 1 < s.re} := by
  refine ⟨LFunctionResidueClassAux (1 : ZMod 1),
    continuousOn_LFunctionResidueClassAux _, ?_⟩
  have h : residueClass (1 : ZMod 1) = fun n ↦ ArithmeticFunction.vonMangoldt n := by
    funext n
    simp [residueClass, Subsingleton.elim (n : ZMod 1) 1]
  have he := eqOn_LFunctionResidueClassAux (isUnit_one (M := ZMod 1))
  rw [h] at he
  simpa using he

lemma psi_limit (wi : H1) : Tendsto (fun x : ℝ ↦ ψ x / x) atTop (𝓝 1) := by
  obtain ⟨G, hc, he⟩ := mangoldt_extension
  simp_rw [psi_eq_sum_Icc]
  exact wi (fun n ↦ ArithmeticFunction.vonMangoldt n) (log 4 + 4) 1 G sum_range_vonMangoldt_le hc
    (by simpa using he) (fun n ↦ vonMangoldt_nonneg)

set_option maxHeartbeats 800000 in
lemma signed_cancellation (wi : H1) (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ n, |g n| ≤ C * ArithmeticFunction.vonMangoldt n)
    (G : ℂ → ℂ) (hc : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (he : Set.EqOn G (LSeries (fun n ↦ (g n : ℂ))) {s : ℂ | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, g n) / x) atTop (𝓝 0) := by
  obtain ⟨F, hF, hFe⟩ := mangoldt_extension
  let f : ℕ → ℝ := fun n ↦ g n + C * ArithmeticFunction.vonMangoldt n
  have hp : 0 ≤ f := fun n ↦ by
    change 0 ≤ g n + C * ArithmeticFunction.vonMangoldt n
    linarith [(abs_le.mp (hg n)).1]
  have hb : ∀ N : ℕ, ∑ n ∈ range N, f n ≤ (2 * C * (log 4 + 4)) * N := by
    intro N
    calc
      _ ≤ ∑ n ∈ range N, 2 * C * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        dsimp [f]
        linarith [(abs_le.mp (hg n)).2]
      _ = 2 * C * ∑ n ∈ range N, ArithmeticFunction.vonMangoldt n := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        rw [mul_assoc (2 * C) (log 4 + 4)]
        exact mul_le_mul_of_nonneg_left (sum_range_vonMangoldt_le N) (by positivity)
  have hext : Set.EqOn (fun s ↦ G s + (C : ℂ) * F s)
      (fun s ↦ LSeries (fun n ↦ (f n : ℂ)) s - C / (s - 1)) {s : ℂ | 1 < s.re} := by
    intro s hs
    let a : ℕ → ℂ := fun n ↦ (g n : ℂ)
    let b : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)
    have hb' : LSeriesSummable ((C : ℂ) • b) s :=
      (show LSeriesSummable b s from LSeriesSummable_vonMangoldt hs).smul _
    have ha : LSeriesSummable a s := by
      rw [LSeriesSummable, ← summable_norm_iff] at hb' ⊢
      refine hb'.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ LSeries.norm_term_le s ?_)
      simpa [a, b, norm_mul, abs_of_nonneg hC, abs_of_nonneg (vonMangoldt_nonneg (n := n))] using hg n
    have hf : (fun n ↦ (f n : ℂ)) = a + (C : ℂ) • b := by
      funext n
      simp [a, b, f]
    dsimp only
    rw [he hs, hFe hs, hf, LSeries_add ha hb', LSeries_smul]
    dsimp [a, b]
    ring
  have h := wi f _ C _ hb (hc.add (continuousOn_const.mul hF)) hext hp
  have h' := h.sub ((psi_limit wi).const_mul C)
  rw [mul_one, sub_self] at h'
  refine h'.congr fun x ↦ ?_
  simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, psi_eq_sum_Icc]
  ring

set_option maxHeartbeats 800000 in
lemma remove_log (wi : H1) (w : ℕ → ℝ) (C : ℝ) (hw : ∀ p : ℕ, p.Prime → |w p| ≤ C)
    (hwlog : Tendsto (fun n : ℕ ↦ (∑ p ∈ primesLE n, w p * log p) / (n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (∑ p ∈ primesBelow N, w p) / ((primesBelow N).card : ℝ))
      atTop (𝓝 0) := by
  have hθ : Tendsto (fun x : ℝ ↦ θ x / x) atTop (𝓝 1) := by
    have h := (psi_limit wi).sub isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero
    rw [sub_zero] at h
    exact h.congr fun x ↦ by simp only [Pi.sub_apply, id_eq]; ring
  have he : Tendsto (fun n : ℕ ↦ (((primesLE n).card : ℝ) * log n - θ n) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (fun n : ℕ ↦ ((primesLE n).card : ℝ) * log n / (n : ℝ))
      atTop (𝓝 1) := by
    have h := he.add (hθ.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [zero_add] at h
    exact h.congr fun n ↦ by simp only [Function.comp_apply]; ring
  have hdiff : Tendsto (fun n : ℕ ↦ ((∑ p ∈ primesLE n, w p) * log n -
      ∑ p ∈ primesLE n, w p * log p) / (n : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim := he.const_mul C
    rw [mul_zero] at hlim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      ← mul_div_assoc, Finset.sum_mul, ← Finset.sum_sub_distrib, theta_eq_sum_primesLE_log,
      ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    obtain ⟨hpn, hpr⟩ := Nat.mem_primesLE.mp hp
    have hle := log_le_log (by exact_mod_cast hpr.pos : (0 : ℝ) < p)
      (by exact_mod_cast hpn : (p : ℝ) ≤ n)
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact mul_le_mul_of_nonneg_right (hw p hpr) (sub_nonneg.mpr hle)
  have hn : Tendsto (fun n : ℕ ↦ (∑ p ∈ primesLE n, w p) * log n / (n : ℝ))
      atTop (𝓝 0) := by
    have h := hdiff.add hwlog
    rw [add_zero] at h
    exact h.congr fun n ↦ by ring
  rw [← tendsto_add_atTop_iff_nat 1]
  have hr := hn.div hd one_ne_zero
  rw [zero_div] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop 1] with n h
  change _ = (∑ p ∈ primesLE n, w p) / ((primesLE n).card : ℝ)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hlg : log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast h)).ne'
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hn0, mul_div_mul_right _ _ hlg]

/-- Proper prime powers are negligible for a sequence dominated by a multiple of ArithmeticFunction.vonMangoldt. -/
lemma erase_powers (g : ℕ → ℝ) (C : ℝ) (hg : ∀ n, |g n| ≤ C * ArithmeticFunction.vonMangoldt n)
    (hs : Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, g n) / x) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ p ∈ primesLE n, g p) / (n : ℝ)) atTop (𝓝 0) := by
  have h0 : g 0 = 0 := by
    have := hg 0
    simpa using this
  have htot : Tendsto (fun n : ℕ ↦ (∑ i ∈ Ioc 0 n, g i) / (n : ℝ)) atTop (𝓝 0) := by
    have h := hs.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr fun n ↦ ?_
    simp [Function.comp_apply, ← Finset.add_sum_Ioc_eq_sum_Icc, h0]
  have hsmall : Tendsto (fun n : ℕ ↦ (∑ i ∈ Ioc 0 n with ¬i.Prime, g i) / (n : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim := (isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
    rw [mul_zero] at hlim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    simp only [Real.norm_eq_abs, abs_div, Nat.abs_cast, Function.comp_apply,
      Pi.sub_apply, id_eq, psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hg i)) (Nat.cast_nonneg _)
  have h := htot.sub hsmall
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  rw [← sub_div, primesLE_eq_filter_Ioc_zero,
    ← Finset.sum_filter_add_sum_filter_not (Ioc 0 n) Nat.Prime g, add_sub_cancel_right]

/-- Changing any fixed finite set of prime coefficients leaves a zero mean unchanged. -/
lemma prime_mean_congr (a b : ℕ → ℝ)
    (hab : ∀ᶠ p in atTop, Nat.Prime p → a p = b p)
    (ha : Tendsto (fun N : ℕ ↦ (∑ p ∈ primesBelow N, a p) / ((primesBelow N).card : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (∑ p ∈ primesBelow N, b p) / ((primesBelow N).card : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hab
  let D := ∑ p ∈ primesBelow k, (b p - a p)
  have hpi : Tendsto (fun N : ℕ ↦ ((primesBelow N).card : ℝ)) atTop atTop := by
    simp only [primesBelow_card_eq_primeCounting']
    exact tendsto_natCast_atTop_atTop.comp tendsto_primeCounting'
  have h := ha.add ((tendsto_const_nhds (x := D)).div_atTop hpi)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop k] with N hN
  have he : D = ∑ p ∈ primesBelow N, (b p - a p) := by
    refine Finset.sum_subset (primesBelow_mono hN) ?_
    intro p hp hpk
    have hpr := prime_of_mem_primesBelow hp
    have hle : k ≤ p := le_of_not_gt fun hlt ↦ hpk (mem_primesBelow.mpr ⟨hlt, hpr⟩)
    exact sub_eq_zero.mpr (hk p hle hpr).symm
  rw [← add_div, he, Finset.sum_sub_distrib, add_sub_cancel]

/-- Pass from the negative logarithmic derivative to the unweighted prime average. -/
lemma from_log_derivative (wi : H1) (w g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ n, |g n| ≤ C * ArithmeticFunction.vonMangoldt n)
    (hw : ∀ᶠ p in atTop, Nat.Prime p → g p = w p * log p)
    (L : ℂ → ℂ) (ha : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s ∧ L s ≠ 0)
    (he : ∀ s : ℂ, 1 < s.re →
      -deriv L s / L s = LSeries (fun n ↦ (g n : ℂ)) s) :
    Tendsto (fun N : ℕ ↦ (∑ p ∈ primesBelow N, w p) / ((primesBelow N).card : ℝ))
      atTop (𝓝 0) := by
  have hc : ContinuousOn (fun s ↦ -deriv L s / L s) {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    obtain ⟨han, hn⟩ := ha s hs
    exact (han.deriv.continuousAt.neg.div han.continuousAt hn).continuousWithinAt
  have h := signed_cancellation wi g C hC hg _ hc (fun {s} hs ↦ he s hs)
  have hpos : ∀ p : ℕ, p.Prime → 0 < log p := fun p hp ↦
    Real.log_pos (by exact_mod_cast hp.one_lt)
  apply prime_mean_congr (fun p ↦ g p / log p) w
  · filter_upwards [hw] with p hp hpr
    rw [hp hpr, mul_div_cancel_right₀ _ (hpos p hpr).ne']
  apply remove_log wi _ C
  · intro p hp
    rw [abs_div, abs_of_pos (hpos p hp), div_le_iff₀ (hpos p hp)]
    simpa only [vonMangoldt_apply_prime hp] using hg p
  refine (erase_powers g C hg h).congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  exact (div_mul_cancel₀ (g p) (hpos p (prime_of_mem_primesLE hp)).ne').symm

theorem main : H1 → H2 → OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1.H2 := by
  intro wi symm E _ hCM m hm
  obtain ⟨g, C, L, hC, hg, hw, ha, he⟩ := symm E hCM m hm
  exact from_log_derivative wi
    (fun p ↦ (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (SatoTateConjecture.normalisedAp E p))
    g C hC hg hw L ha he

end OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1_H2_R1
