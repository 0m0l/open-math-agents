import FormalConjectures.ErdosProblems.«517»

-- Reduction Erdos517.erdos_517.R2 of Erdős Problem 517
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved in this file (no hypotheses):
--   * `GrowthGap.growth_gap_main` / `growth_gap_case`: a growth-versus-gap-density criterion
--     (the literature has not been checked for it, so no novelty is claimed; it may be known);
--   * `R2Glue.fejer_gaps_case`: the Fejér-gap case (all orders of growth);
--   * `R2Glue.finite_lower_order_case`: the Fabry-gap case for finite LOWER order. This case is
--     KNOWN, not new: Pólya [Po29] for finite order, and it also follows from Sons [So70] and
--     Hayman [Ha72] for finite lower order (minimum-modulus theorems). What is new here is only a
--     Lean proof through the criterion above; no novelty is claimed for the statement.
-- Left as hypotheses: only Fabry-gap series with divergent reciprocal sum and infinite lower order.
--   H1: such a series omits no value;  H2: a value it takes once, it takes infinitely often.

/-Reciprocal sums under Fabry gaps (lemma `fabry_recip_small`) -/

section NL4Sec

open Finset

namespace Erdos517NL4

/-- Partial harmonic sums over `Ico 1 K` are at most `1 + log K`. -/
lemma sum_Ico_inv_le_one_add_log (K : ℕ) :
    ∑ j ∈ Ico 1 K, ((j : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log K := by
  have h1 : ∑ j ∈ Ico 1 K, ((j : ℕ) : ℝ)⁻¹ ≤ ∑ j ∈ Icc 1 K, ((j : ℕ) : ℝ)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢
      omega
    · intro i _ _
      positivity
  have h2 : ((harmonic K : ℚ) : ℝ) = ∑ j ∈ Icc 1 K, ((j : ℕ) : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  have h3 := harmonic_le_one_add_log K
  linarith

end Erdos517NL4

open Erdos517NL4 in
theorem fabry_recip_small {n : ℕ → ℕ} (hn : HasFabryGaps n) :
    ∀ ε > 0, ∃ K0 : ℕ, ∀ K ≥ K0, ∑ j ∈ Finset.Ico 1 K, (n j : ℝ)⁻¹ ≤ ε * Real.log K := by
  intro ε hε
  obtain ⟨hmono, htend⟩ := hn
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (2 / ε))
  -- termwise bound
  have hterm : ∀ j : ℕ, 1 ≤ j →
      (n j : ℝ)⁻¹ ≤ (if j < J then (1 : ℝ) else 0) + ε / 2 * ((j : ℕ) : ℝ)⁻¹ := by
    intro j hj
    have hnj : j ≤ n j := hmono.id_le j
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    have hnpos : (0 : ℝ) < n j := by exact_mod_cast (lt_of_lt_of_le hj hnj)
    by_cases hjJ : j < J
    · rw [if_pos hjJ]
      have : (n j : ℝ)⁻¹ ≤ 1 := by
        apply inv_le_one_of_one_le₀
        exact_mod_cast (le_trans hj hnj)
      have : 0 ≤ ε / 2 * ((j : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    · rw [if_neg hjJ, zero_add]
      have h := hJ j (by omega)
      rw [le_div_iff₀ hjpos] at h
      rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
      rw [inv_le_comm₀ hnpos (by positivity), inv_div]
      rw [div_div_eq_mul_div, div_mul_eq_mul_div] at *
      rw [div_le_iff₀ hε] at h ⊢
      linarith
  set A : ℝ := 2 * J / ε + 1
  refine ⟨⌈Real.exp A⌉₊, fun K hK => ?_⟩
  have hKexp : Real.exp A ≤ K := le_trans (Nat.le_ceil _) (by exact_mod_cast hK)
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (Real.exp_pos A) hKexp
  have hlog : A ≤ Real.log K := by
    rw [← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos A) hKexp
  have hsum : ∑ j ∈ Ico 1 K, (n j : ℝ)⁻¹ ≤
      ∑ j ∈ Ico 1 K, ((if j < J then (1 : ℝ) else 0) + ε / 2 * ((j : ℕ) : ℝ)⁻¹) := by
    apply Finset.sum_le_sum
    intro j hj
    exact hterm j (Finset.mem_Ico.mp hj).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hsum
  have hcard : ((Ico 1 K).filter (fun j => j < J)).card ≤ J := by
    calc ((Ico 1 K).filter (fun j => j < J)).card ≤ (range J).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter] at hx
          exact Finset.mem_range.mpr hx.2
      _ = J := Finset.card_range J
  have hcardR : (((Ico 1 K).filter (fun j => j < J)).card : ℝ) ≤ J := by exact_mod_cast hcard
  have hH := sum_Ico_inv_le_one_add_log K
  have hA : (J : ℝ) = ε / 2 * (A - 1) := by
    simp only [A]; field_simp; ring
  have h5 : ε / 2 * ∑ j ∈ Ico 1 K, ((j : ℕ) : ℝ)⁻¹ ≤ ε / 2 * (1 + Real.log K) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have h6 : ε / 2 * (A - 1) ≤ ε / 2 * (Real.log K - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end NL4Sec

/-Sparse Cauchy estimate (lemma `cauchy_sparse`) -/

section NL2Sec

open Complex Metric
open scoped Real

namespace NL2CauchySparse

/-- The dense coefficient sequence of the gap series is `Function.extend n a 0`. -/
lemma coef_apply {n : ℕ → ℕ} (hn : StrictMono n) (a : ℕ → ℂ) (k : ℕ) :
    Function.extend n a 0 (n k) = a k := hn.injective.extend_apply a 0 k

lemma hasSum_dense {n : ℕ → ℕ} (hn : StrictMono n) {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ) :
    HasSum (fun m => Function.extend n a 0 m * z ^ m) (f z) := by
  have h : (fun k => a k * z ^ n k) = (fun m => Function.extend n a 0 m * z ^ m) ∘ n := by
    funext k; simp [coef_apply hn]
  have hz := hf z
  rw [h] at hz
  refine (hn.injective.hasSum_iff ?_).mp hz
  intro m hm
  simp [Function.extend_apply' _ _ _ (by simpa using hm)]

lemma hasFPS {n : ℕ → ℕ} (hn : StrictMono n) {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (Function.extend n a 0)) 0 ⊤ := by
  set p := FormalMultilinearSeries.ofScalars ℂ (Function.extend n a 0)
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have ht := (hasSum_dense hn hf (r : ℂ)).summable.tendsto_atTop_zero
    obtain ⟨C, hC⟩ := (ht.norm.isBoundedUnder_le).bddAbove_range
    refine p.le_radius_of_bound C fun m => ?_
    have := hC ⟨m, rfl⟩
    simp only [norm_mul, norm_pow, Complex.norm_real, NNReal.norm_eq] at this
    calc ‖p m‖ * (r : ℝ) ^ m ≤ ‖Function.extend n a 0 m‖ * (r : ℝ) ^ m := by
          rw [FormalMultilinearSeries.ofScalars_norm]
      _ ≤ C := by simpa using this
  refine ⟨by rw [hrad], by simp, fun {y} _ => ?_⟩
  simp only [zero_add, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  simpa [mul_comm] using hasSum_dense hn hf y

theorem cauchy_sparse {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ} {R M : ℝ} (hn : StrictMono n)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (hR : 0 < R)
    (hM : ∀ z, ‖z‖ = R → ‖f z‖ ≤ M) : ∀ k, ‖a k‖ * R ^ n k ≤ M := by
  intro k
  have hp := hasFPS hn hf
  have hdiff : DifferentiableOn ℂ f (closedBall 0 R) :=
    (hp.differentiableOn).mono (fun _ _ => by simp)
  have hc := hdiff.hasFPowerSeriesOnBall (R := ⟨R, hR.le⟩) hR
  have heq := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hc.hasFPowerSeriesAt
  have hle := norm_cauchyPowerSeries_le f 0 R (n k)
  have heq' : FormalMultilinearSeries.ofScalars ℂ (Function.extend n a 0) =
      cauchyPowerSeries f 0 R := heq
  rw [← heq'] at hle
  have hnorm : ‖FormalMultilinearSeries.ofScalars ℂ (Function.extend n a 0) (n k)‖ = ‖a k‖ := by
    rw [FormalMultilinearSeries.ofScalars_norm, coef_apply hn]
  rw [hnorm] at hle
  have hint : ∫ θ in (0:ℝ)..2 * π, ‖f (circleMap 0 R θ)‖ ≤ M * (2 * π) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * π) (C := M) (f := fun θ => ‖f (circleMap 0 R θ)‖)
      (fun θ _ => by
        rw [norm_norm]; exact hM _ (by simp [abs_of_pos hR]))
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at this
    exact (Real.le_norm_self _).trans this
  have hRn : 0 < R ^ n k := pow_pos hR _
  calc ‖a k‖ * R ^ n k ≤ ((2 * π)⁻¹ * (∫ θ in (0:ℝ)..2 * π, ‖f (circleMap 0 R θ)‖) *
        |R|⁻¹ ^ n k) * R ^ n k := by gcongr
    _ = (2 * π)⁻¹ * (∫ θ in (0:ℝ)..2 * π, ‖f (circleMap 0 R θ)‖) := by
        rw [abs_of_pos hR, inv_pow, mul_assoc, inv_mul_cancel₀ hRn.ne', mul_one]
    _ ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
    _ = M := by field_simp

end NL2CauchySparse

end NL2Sec

/-Lower bound for `Q e^h` on a circle (lemma `poly_exp_lower`) -/

namespace NL3PolyExp

open Complex Polynomial Filter Topology Metric

/-- A nonzero polynomial is bounded below by a positive constant outside a large disk. -/
lemma poly_norm_lower_far (Q : ℂ[X]) (hQ : Q ≠ 0) :
    ∃ R1 m : ℝ, 0 < m ∧ ∀ w : ℂ, R1 ≤ ‖w‖ → m ≤ ‖Q.eval w‖ := by
  by_cases hd : 0 < Q.degree
  · have hT : Tendsto (fun x => ‖Q.eval x‖) (comap (fun x : ℂ => ‖x‖) atTop) atTop :=
      Polynomial.tendsto_norm_atTop Q hd tendsto_comap
    have hE := Filter.eventually_comap.mp (hT.eventually (eventually_ge_atTop (1 : ℝ)))
    obtain ⟨R1, hR1⟩ := eventually_atTop.mp hE
    exact ⟨R1, 1, one_pos, fun w hw => hR1 ‖w‖ hw w rfl⟩
  · have hd0 : Q.degree = 0 := by
      have := Polynomial.zero_le_degree_iff.mpr hQ
      exact le_antisymm (not_lt.mp hd) this
    rw [Polynomial.eq_C_of_degree_eq_zero hd0] at hQ ⊢
    have hc : Q.coeff 0 ≠ 0 := fun h => hQ (by rw [h, map_zero])
    exact ⟨0, ‖Q.coeff 0‖, norm_pos_iff.mpr hc, fun w _ => by simp⟩

theorem poly_exp_lower {Q : ℂ[X]} {h : ℂ → ℂ} (hQ : Q ≠ 0) (hh : Differentiable ℂ h) :
    ∃ R0 C : ℝ, ∀ r ≥ R0, ∀ M ≥ (1 : ℝ),
      (∀ z : ℂ, ‖z‖ ≤ 2 * r → ‖Q.eval z * exp (h z)‖ ≤ M) →
      ∀ z : ℂ, ‖z‖ = r → Real.exp (-C) * (M ^ 2)⁻¹ ≤ ‖Q.eval z * exp (h z)‖ := by
  obtain ⟨R1, m, hm, hR1⟩ := poly_norm_lower_far Q hQ
  refine ⟨max R1 1, 3 * ‖h 0‖ + 3 * |Real.log m| + 2, ?_⟩
  intro r hr M hM hbound z hz
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hrR1 : R1 ≤ r := le_trans (le_max_left _ _) hr
  have hr0 : 0 < r := by linarith
  have hM0 : 0 < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  -- maximum modulus: bound on exp ∘ h on the closed disk of radius 2r
  have hexp_le : ∀ w ∈ closedBall (0 : ℂ) (2 * r), ‖exp (h w)‖ ≤ M / m := by
    intro w hw
    have hU : Bornology.IsBounded (ball (0 : ℂ) (2 * r)) := isBounded_ball
    have hd : DiffContOnCl ℂ (fun w => exp (h w)) (ball (0 : ℂ) (2 * r)) :=
      (hh.cexp).diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hU hd ?_ ?_
    · intro u hu
      rw [frontier_ball (0 : ℂ) (by linarith : (2 * r) ≠ 0), mem_sphere_zero_iff_norm] at hu
      have h1 := hbound u hu.le
      have h2 : m ≤ ‖Q.eval u‖ := hR1 u (by rw [hu]; linarith)
      rw [norm_mul] at h1
      rw [le_div_iff₀ hm]
      calc ‖exp (h u)‖ * m ≤ ‖exp (h u)‖ * ‖Q.eval u‖ :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖Q.eval u‖ * ‖exp (h u)‖ := mul_comm _ _
        _ ≤ M := h1
    · rw [closure_ball (0 : ℂ) (by linarith : (2 * r) ≠ 0)]; exact hw
  -- bound on the real part of h - h 0
  set A : ℝ := Real.log M + |Real.log m| + ‖h 0‖ + 1 with hA
  have hApos : 0 < A := by have := abs_nonneg (Real.log m); have := norm_nonneg (h 0); linarith
  have hmaps : Set.MapsTo (fun w => h w - h 0) (ball (0 : ℂ) (2 * r)) {z | z.re ≤ A} := by
    intro w hw
    have h1 := hexp_le w (ball_subset_closedBall hw)
    rw [Complex.norm_exp] at h1
    have h2 : (h w).re ≤ Real.log M - Real.log m := by
      rw [← Real.log_div hM0.ne' hm.ne']
      exact (Real.le_log_iff_exp_le (div_pos hM0 hm)).mpr h1
    have h3 : -(h 0).re ≤ ‖h 0‖ := by
      have := Complex.abs_re_le_norm (h 0); have := neg_abs_le (h 0).re; linarith
    have h4 : -Real.log m ≤ |Real.log m| := neg_le_abs _
    simp only [Set.mem_ofPred_eq, Complex.sub_re]
    linarith
  have hzball : z ∈ ball (0 : ℂ) (2 * r) := by
    rw [mem_ball_zero_iff, hz]; linarith
  have hBC := borelCaratheodory hApos
    ((hh.sub_const (h 0)).differentiableOn) hmaps (by linarith) hzball
  simp only [sub_self, norm_zero, zero_mul, zero_div, add_zero] at hBC
  rw [hz, show 2 * r - r = r by ring, mul_div_assoc, div_self hr0.ne', mul_one] at hBC
  -- lower bound on Re h z
  have hre : (h 0).re - 2 * A ≤ (h z).re := by
    have := Complex.abs_re_le_norm (h z - h 0)
    have := neg_abs_le (h z - h 0).re
    simp only [Complex.sub_re] at *
    linarith
  have h0re : -‖h 0‖ ≤ (h 0).re := by
    have := Complex.abs_re_le_norm (h 0); have := neg_abs_le (h 0).re; linarith
  have hQz : m ≤ ‖Q.eval z‖ := hR1 z (by rw [hz]; exact hrR1)
  -- assemble
  rw [norm_mul, Complex.norm_exp]
  have hM2 : (M ^ 2)⁻¹ = Real.exp (-(2 * Real.log M)) := by
    rw [Real.exp_neg, show 2 * Real.log M = Real.log (M ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  have hmexp : Real.exp (-|Real.log m|) ≤ m := by
    calc Real.exp (-|Real.log m|) ≤ Real.exp (Real.log m) :=
          Real.exp_le_exp.mpr (by have := neg_abs_le (Real.log m); linarith)
      _ = m := Real.exp_log hm
  rw [hM2, ← Real.exp_add]
  calc Real.exp (-(3 * ‖h 0‖ + 3 * |Real.log m| + 2) + -(2 * Real.log M))
      = Real.exp (-|Real.log m|) * Real.exp ((h 0).re - 2 * A + (-‖h 0‖ - (h 0).re)) := by
        rw [← Real.exp_add]; congr 1; rw [hA]; ring
    _ ≤ m * Real.exp ((h z).re) := by
        apply mul_le_mul hmexp _ (Real.exp_pos _).le hm.le
        exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ ‖Q.eval z‖ * Real.exp ((h z).re) :=
        mul_le_mul_of_nonneg_right hQz (Real.exp_pos _).le

end NL3PolyExp

/-Product lower bound (lemma `prod_lower_exp`) -/

namespace NL5Sec

open Finset Real

namespace Erdos517

/-- One factor: for `0 ≤ a < b ≤ N`, `exp (-(b/(b-a)) * a * N⁻¹) ≤ (N - a)/N`. -/
lemma exp_factor_le (a b N : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbN : b ≤ N) :
    exp (-(b / (b - a)) * a * N⁻¹) ≤ (N - a) / N := by
  have hN : 0 < N := by linarith
  have hNa : 0 < N - a := by linarith
  have hba : 0 < b - a := by linarith
  -- `a/(N-a) ≤ (b/(b-a)) * a * N⁻¹`
  have hle : a / (N - a) ≤ b / (b - a) * a * N⁻¹ := by
    rw [div_le_iff₀ hNa]
    have : b / (b - a) * a * N⁻¹ * (N - a) = a * (b * (N - a)) / ((b - a) * N) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hbN)]
  have h1 : exp (-(b / (b - a)) * a * N⁻¹) ≤ exp (-(a / (N - a))) := by
    apply exp_le_exp.mpr; nlinarith
  have h2 : exp (-(a / (N - a))) ≤ (N - a) / N := by
    have h3 := add_one_le_exp (a / (N - a))
    have h4 : a / (N - a) + 1 = N / (N - a) := by field_simp; ring
    rw [h4] at h3
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
    exact h3
  exact h1.trans h2

theorem prod_lower_exp {n : ℕ → ℕ} (hn : StrictMono n) {s : ℕ} (_hs : 1 ≤ s) :
    ∀ K, exp (-((n (s+1) : ℝ) / ((n (s+1) : ℝ) - n s)) * n s *
        ∑ j ∈ Ico (s+1) K, (n j : ℝ)⁻¹) ≤ ∏ j ∈ Ico (s+1) K, ((n j : ℝ) - n s) / n j := by
  intro K
  rw [mul_sum, exp_sum]
  apply prod_le_prod
  · intro j _; positivity
  · intro j hj
    have hj' : s + 1 ≤ j := (mem_Ico.mp hj).1
    have hab : (n s : ℝ) < n (s+1) := by exact_mod_cast hn (Nat.lt_succ_self s)
    have hbN : (n (s+1) : ℝ) ≤ n j := by exact_mod_cast hn.monotone hj'
    exact exp_factor_le _ _ _ (Nat.cast_nonneg _) hab hbN

end Erdos517

end NL5Sec

/-Mahler-measure machinery (used for the Fejér-gap case and the criterion below) -/

open Polynomial Metric Filter Topology Real

namespace FejerCase

/-Entire functions with finitely many zeros -/

/-- A nowhere-vanishing entire function has an entire logarithm. -/
lemma entire_log_of_ne_zero (u : ℂ → ℂ) (hu : Differentiable ℂ u) (h0 : ∀ z, u z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, u z = Complex.exp (h z) := by
  have hdu : Differentiable ℂ (deriv u) := fun z => ((hu.analyticAt z).deriv).differentiableAt
  have hv : Differentiable ℂ (fun z => deriv u z / u z) := fun z => (hdu z).div (hu z) (h0 z)
  obtain ⟨F, hF⟩ := hv.isExactOn_univ
  have hF' : ∀ z, HasDerivAt F (deriv u z / u z) z := fun z => hF z (Set.mem_univ z)
  have hFd : Differentiable ℂ F := fun z => (hF' z).differentiableAt
  set w : ℂ → ℂ := fun z => u z * Complex.exp (-F z) with hw
  have hwd : ∀ z, HasDerivAt w 0 z := by
    intro z
    have h1 := (hu z).hasDerivAt
    have h2 := ((hF' z).neg).cexp
    have := h1.mul h2
    have hc : u z * (deriv u z / u z) = deriv u z := mul_div_cancel₀ _ (h0 z)
    have key : deriv u z * Complex.exp ((-F) z) + u z * (Complex.exp ((-F) z) * -(deriv u z / u z))
        = 0 := by linear_combination (-Complex.exp ((-F) z)) * hc
    rw [key] at this
    exact this
  have hwD : Differentiable ℂ w := fun z => (hwd z).differentiableAt
  have hconst : ∀ z, w z = w 0 := fun z =>
    is_const_of_deriv_eq_zero hwD (fun x => (hwd x).deriv) z 0
  have hw0 : w 0 ≠ 0 := by simp [hw, h0 0]
  refine ⟨fun z => Complex.log (w 0) + F z, (differentiable_const _).add hFd, fun z => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hw0, ← hconst z]
  simp only [hw, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Divide out the zero at `a`, with its full multiplicity. -/
lemma factor_zero (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hfin : {x | g x = 0}.Finite) (a : ℂ) :
    ∃ (n : ℕ) (g1 : ℂ → ℂ), Differentiable ℂ g1 ∧ g1 a ≠ 0 ∧ ∀ z, g z = (z - a) ^ n * g1 z := by
  have hord : analyticOrderAt g a ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    exact (infinite_of_mem_nhds a htop) hfin
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hord
  obtain ⟨k, hk, hka, hev⟩ := ((hg.analyticAt a).analyticOrderAt_eq_natCast).mp hn.symm
  classical
  let g1 : ℂ → ℂ := fun z => if z = a then k a else g z / (z - a) ^ n
  have hfac : ∀ z, g z = (z - a) ^ n * g1 z := by
    intro z
    by_cases hz : z = a
    · subst hz
      have := hev.self_of_nhds
      simpa [g1, smul_eq_mul] using this
    · have : (z - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
      simp only [g1, hz, if_false]
      rw [mul_div_cancel₀ _ this]
  refine ⟨n, g1, ?_, by simp [g1, hka], hfac⟩
  intro z
  by_cases hz : z = a
  · subst hz
    apply hk.differentiableAt.congr_of_eventuallyEq
    filter_upwards [hev] with w hw
    by_cases hwa : w = z
    · subst hwa; simp [g1]
    · have : (w - z) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwa)
      simp only [g1, hwa, if_false, hw, smul_eq_mul]
      rw [mul_div_cancel_left₀ _ this]
  · have hne : ∀ᶠ w in 𝓝 z, w ≠ a := isOpen_ne.mem_nhds hz
    have hd : DifferentiableAt ℂ (fun w => g w / (w - a) ^ n) z :=
      (hg z).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hz))
    apply hd.congr_of_eventuallyEq
    filter_upwards [hne] with w hw
    simp [g1, hw]

lemma factor_all : ∀ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g → {x | g x = 0}.Finite →
    {x | g x = 0}.ncard = m →
    ∃ (P : ℂ[X]) (u : ℂ → ℂ), P ≠ 0 ∧ Differentiable ℂ u ∧ (∀ z, u z ≠ 0) ∧
      ∀ z, g z = P.eval z * u z := by
  intro m
  induction m with
  | zero =>
    intro g hg hfin hcard
    have hempty : {x | g x = 0} = ∅ := (Set.ncard_eq_zero hfin).mp hcard
    refine ⟨1, g, one_ne_zero, hg, fun z hz => ?_, fun z => by simp⟩
    have : z ∈ {x | g x = 0} := hz
    rw [hempty] at this
    exact this
  | succ m ih =>
    intro g hg hfin hcard
    obtain ⟨a, ha⟩ : {x | g x = 0}.Nonempty := by
      rw [← Set.ncard_pos hfin, hcard]; omega
    obtain ⟨n, g1, hg1, hg1a, hfac⟩ := factor_zero g hg hfin a
    have hset : {x | g1 x = 0} = {x | g x = 0} \ {a} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hz
        have hza : z ≠ a := by rintro rfl; exact hg1a hz
        exact ⟨by rw [hfac z, hz, mul_zero], hza⟩
      · rintro ⟨hz, hza⟩
        rw [hfac z] at hz
        exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hza))
    have hfin1 : {x | g1 x = 0}.Finite := by rw [hset]; exact hfin.sdiff
    have hcard1 : {x | g1 x = 0}.ncard = m := by
      rw [hset, Set.ncard_sdiff_singleton_of_mem ha, hcard]; rfl
    obtain ⟨P, u, hP, hu, hu0, hgu⟩ := ih g1 hg1 hfin1 hcard1
    refine ⟨(X - C a) ^ n * P, u, mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) hP, hu, hu0,
      fun z => ?_⟩
    rw [hfac z, hgu z]
    simp [eval_mul, eval_pow, mul_assoc]

theorem entire_finite_zeros_eq_poly_mul_exp :
    ∀ g : ℂ → ℂ, Differentiable ℂ g → (∃ z, g z ≠ 0) → {x | g x = 0}.Finite →
      ∃ (P : ℂ[X]) (h : ℂ → ℂ), P ≠ 0 ∧ Differentiable ℂ h ∧
        ∀ z, g z = P.eval z * Complex.exp (h z) := by
  intro g hg _ hfin
  obtain ⟨P, u, hP, hu, hu0, hgu⟩ := factor_all _ g hg hfin rfl
  obtain ⟨h, hh, hexp⟩ := entire_log_of_ne_zero u hu hu0
  exact ⟨P, h, hP, hh, fun z => by rw [hgu z, hexp z]⟩

/-Sub-mean-value property of `t ↦ log M(U + tV)` -/

lemma polyAnalytic (P : ℂ[X]) (s : Set ℂ) : AnalyticOnNhd ℂ (fun z => P.eval z) s :=
  fun z _ => P.differentiable.analyticAt z

lemma ci_log_poly (P : ℂ[X]) : CircleIntegrable (fun z => log ‖P.eval z‖) 0 1 :=
  ((polyAnalytic P _).meromorphicOn).circleIntegrable_log_norm

lemma ratMero (U V : ℂ[X]) : Meromorphic (fun z => -(U.eval z) / V.eval z) := by
  intro x
  exact ((P_an U x).neg).meromorphicAt.div (P_an V x).meromorphicAt
where P_an (P : ℂ[X]) (x : ℂ) : AnalyticAt ℂ (fun z => P.eval z) x := P.differentiable.analyticAt x

lemma finite_roots_set (P : ℂ[X]) (hP : P ≠ 0) : {z | P.eval z = 0}.Finite := by
  have : {z | P.eval z = 0} = (P.roots.toFinset : Set ℂ) := by
    ext z; simp [mem_roots hP]
  rw [this]; exact Finset.finite_toSet _

/-- The sub-mean-value inequality for `t ↦ log M(U + t V)` on the unit circle. -/
lemma subMean (U V : ℂ[X]) (hU : U ≠ 0) :
    CircleIntegrable (fun t => (U + C t * V).logMahlerMeasure) 0 1 ∧
    U.logMahlerMeasure ≤ circleAverage (fun t => (U + C t * V).logMahlerMeasure) 0 1 := by
  by_cases hV : V = 0
  · subst hV
    simp only [mul_zero, add_zero]
    exact ⟨circleIntegrable_const _ _ _, by rw [circleAverage_const]⟩
  set φ : ℂ → ℂ := fun z => -(U.eval z) / V.eval z with hφ
  have hmero : Meromorphic φ := ratMero U V
  -- pointwise identity for good t
  have key : ∀ t : ℂ, U + C t * V ≠ 0 →
      (U + C t * V).logMahlerMeasure =
        V.logMahlerMeasure + circleAverage (fun z => log ‖φ z - t‖) 0 1 := by
    intro t ht
    rw [logMahlerMeasure_def, logMahlerMeasure_def, ← circleAverage_fun_add (ci_log_poly V)]
    · apply circleAverage_congr_codiscreteWithin _ one_ne_zero
      have hfin : ({z | V.eval z = 0} ∪ {z | (U + C t * V).eval z = 0}).Finite :=
        (finite_roots_set V hV).union (finite_roots_set _ ht)
      filter_upwards [compl_finite_mem_codiscreteWithin hfin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hz
      obtain ⟨hVz, hWz⟩ := hz
      have hW : (U + C t * V).eval z = U.eval z + t * V.eval z := by simp
      have hφz : φ z - t = -((U + C t * V).eval z) / V.eval z := by
        rw [hW, hφ]; field_simp; ring
      rw [hφz, norm_div, norm_neg, Real.log_div (norm_ne_zero_iff.mpr hWz)
        (norm_ne_zero_iff.mpr hVz)]
      ring
    · have : MeromorphicOn (fun z => φ z - t) (sphere (0:ℂ) |1|) :=
        fun x _ => (hmero x).sub (MeromorphicAt.const t x)
      exact this.circleIntegrable_log_norm
  -- the bad set of t is a subsingleton
  have hsub : {t : ℂ | U + C t * V = 0}.Subsingleton := by
    intro t1 h1 t2 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    have : C (t1 - t2) * V = 0 := by rw [C_sub, sub_mul]; linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp (C_eq_zero.mp h)
    · exact absurd h hV
  have hcong : (fun t => (U + C t * V).logMahlerMeasure) =ᶠ[codiscreteWithin (sphere (0:ℂ) |1|)]
      (fun t => V.logMahlerMeasure + circleAverage (fun z => log ‖φ z - t‖) 0 1) := by
    filter_upwards [compl_finite_mem_codiscreteWithin hsub.finite] with t ht
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht
    exact key t ht
  have hint2 : CircleIntegrable
      (fun t => V.logMahlerMeasure + circleAverage (fun z => log ‖φ z - t‖) 0 1) 0 1 :=
    (circleIntegrable_const _ _ _).add
      (ValueDistribution.circleIntegrable_circleAverage_log_norm_sub hmero)
  have hint1 : CircleIntegrable (fun t => (U + C t * V).logMahlerMeasure) 0 1 :=
    CircleIntegrable.congr_codiscreteWithin (hcong.symm) hint2
  refine ⟨hint1, ?_⟩
  rw [circleAverage_congr_codiscreteWithin hcong one_ne_zero,
    circleAverage_fun_add (circleIntegrable_const _ _ _)
      (ValueDistribution.circleIntegrable_circleAverage_log_norm_sub hmero),
    circleAverage_const,
    congrFun (ValueDistribution.circleAverage_circleAverage_eq_proximity_top hmero) 1,
    ValueDistribution.proximity_top]
  -- now: logM U ≤ logM V + circleAverage log⁺ ‖φ‖
  have hpos : CircleIntegrable (fun z => log⁺ ‖φ z‖) 0 1 :=
    MeromorphicOn.circleIntegrable_posLog_norm (f := φ) (fun x _ => hmero x)
  rw [logMahlerMeasure_def, logMahlerMeasure_def, ← circleAverage_fun_add (ci_log_poly V) hpos]
  set G : ℂ → ℝ := fun z => log ‖V.eval z‖ + log⁺ ‖φ z‖
  set G' : ℂ → ℝ := fun z => max (log ‖U.eval z‖) (G z)
  have hfin : ({z | U.eval z = 0} ∪ {z | V.eval z = 0}).Finite :=
    (finite_roots_set U hU).union (finite_roots_set V hV)
  have hGG' : G =ᶠ[codiscreteWithin (sphere (0:ℂ) |1|)] G' := by
    filter_upwards [compl_finite_mem_codiscreteWithin hfin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hz
    obtain ⟨hUz, hVz⟩ := hz
    simp only [G', G]
    symm
    apply max_eq_right
    have : ‖U.eval z‖ = ‖V.eval z‖ * ‖φ z‖ := by
      rw [hφ]; simp only [norm_div, norm_neg]; field_simp
    rw [this, Real.log_mul (norm_ne_zero_iff.mpr hVz)]
    · have h1 : log ‖φ z‖ ≤ log⁺ ‖φ z‖ := by rw [posLog_apply]; exact le_max_right _ _
      linarith
    · simp only [hφ, ne_eq, norm_eq_zero, div_eq_zero_iff, neg_eq_zero, not_or]
      exact ⟨hUz, hVz⟩
  have hGint : CircleIntegrable G 0 1 := (ci_log_poly V).add hpos
  rw [circleAverage_congr_codiscreteWithin hGG' one_ne_zero]
  apply circleAverage_mono (ci_log_poly U) (CircleIntegrable.congr_codiscreteWithin hGG' hGint)
  intro z _
  exact le_max_left _ _

/-Pushing a root to the unit circle -/

lemma mahler_eq_exp {P : ℂ[X]} (hP : P ≠ 0) : P.mahlerMeasure = Real.exp P.logMahlerMeasure := by
  unfold mahlerMeasure; simp [hP]

/-- Positivity of a circle average of a function positive off a finite set. -/
lemma circleAverage_pos_of_pos {H : ℂ → ℝ} (hH : CircleIntegrable H 0 1) {Z : Set ℂ}
    (hZ : Z.Finite) (hpos : ∀ t ∈ sphere (0:ℂ) 1, t ∉ Z → 0 < H t) : 0 < circleAverage H 0 1 := by
  classical
  set H' : ℂ → ℝ := fun t => if t ∈ Z then 1 else H t
  have hcong : H =ᶠ[codiscreteWithin (sphere (0:ℂ) |1|)] H' := by
    filter_upwards [compl_finite_mem_codiscreteWithin hZ] with t ht
    simp only [H']; rw [if_neg (Set.mem_compl_iff _ _ |>.mp ht)]
  rw [circleAverage_congr_codiscreteWithin hcong one_ne_zero]
  have hH' : CircleIntegrable H' 0 1 := CircleIntegrable.congr_codiscreteWithin hcong hH
  unfold circleAverage
  rw [smul_eq_mul]
  apply mul_pos (by positivity)
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hH' _ (by positivity)
  intro θ _
  have hs : circleMap 0 1 θ ∈ sphere (0:ℂ) 1 := by simp
  by_cases hz : circleMap 0 1 θ ∈ Z
  · simp [H', hz]
  · simp only [H', hz, if_false]; exact hpos _ hs hz

/-- A root inside the unit disc can be pushed to the unit circle without decreasing `M`. -/
lemma push_in (A B : ℂ[X]) (α : ℂ) (hα : ‖α‖ < 1) (hne : A - C α * B ≠ 0) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ (A - C α * B).mahlerMeasure ≤ (A - C β * B).mahlerMeasure := by
  set U := A - C α * B with hUdef
  set V := C ((starRingEnd ℂ) α) * A - B with hVdef
  obtain ⟨hint, hmean⟩ := subMean U V hne
  set ψ : ℂ → ℂ := fun t => (t + α) / (1 + (starRingEnd ℂ) α * t) with hψ
  have hden : ∀ t ∈ sphere (0:ℂ) 1, 1 + (starRingEnd ℂ) α * t ≠ 0 := by
    intro t ht h
    have h1 : ‖(starRingEnd ℂ) α * t‖ = 1 := by
      have : (starRingEnd ℂ) α * t = -1 := by linear_combination h
      rw [this]; simp
    rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp ht, mul_one] at h1
    linarith
  have hnormden : ∀ t ∈ sphere (0:ℂ) 1, ‖1 + (starRingEnd ℂ) α * t‖ = ‖t - (-α)‖ := by
    intro t ht
    have htn : ‖t‖ = 1 := mem_sphere_zero_iff_norm.mp ht
    have htt : (starRingEnd ℂ) t * t = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, htn]; simp
    calc ‖1 + (starRingEnd ℂ) α * t‖ = ‖(starRingEnd ℂ) t‖ * ‖1 + (starRingEnd ℂ) α * t‖ := by
          rw [Complex.norm_conj, htn, one_mul]
      _ = ‖(starRingEnd ℂ) t * (1 + (starRingEnd ℂ) α * t)‖ := by rw [norm_mul]
      _ = ‖(starRingEnd ℂ) (t + α)‖ := by
          congr 1; simp only [map_add]; linear_combination ((starRingEnd ℂ) α) * htt
      _ = ‖t - (-α)‖ := by rw [Complex.norm_conj, sub_neg_eq_add]
  have hψn : ∀ t ∈ sphere (0:ℂ) 1, ‖ψ t‖ = 1 := by
    intro t ht
    rw [hψ]; simp only
    rw [norm_div, hnormden t ht, sub_neg_eq_add, div_self]
    intro h0
    exact hden t ht (by rw [← norm_eq_zero, hnormden t ht, sub_neg_eq_add, h0])
  have hfac : ∀ t ∈ sphere (0:ℂ) 1,
      U + C t * V = C (1 + (starRingEnd ℂ) α * t) * (A - C (ψ t) * B) := by
    intro t ht
    have hd := hden t ht
    have hψt : (1 + (starRingEnd ℂ) α * t) * ψ t = t + α := by
      rw [hψ]; simp only; field_simp
    have e1 : C (1 + (starRingEnd ℂ) α * t) * (A - C (ψ t) * B) =
        C (1 + (starRingEnd ℂ) α * t) * A - C (t + α) * B := by
      rw [mul_sub, ← mul_assoc, ← C_mul, hψt]
    rw [e1, hUdef, hVdef]
    simp only [C_add, C_mul, C_1]
    ring
  by_contra hcon
  push Not at hcon
  -- the bad set
  have hUpos : U ≠ 0 := hne
  set Z : Set ℂ := {t | A - C (ψ t) * B = 0} with hZ
  have hZsub : ∀ t1 ∈ sphere (0:ℂ) 1, ∀ t2 ∈ sphere (0:ℂ) 1, t1 ∈ Z → t2 ∈ Z → t1 = t2 := by
    intro t1 h1 t2 h2 z1 z2
    simp only [hZ, Set.mem_ofPred_eq] at z1 z2
    have hB : C (ψ t1 - ψ t2) * B = 0 := by rw [C_sub, sub_mul]; linear_combination z2 - z1
    rcases mul_eq_zero.mp hB with h | h
    · have hψeq : ψ t1 = ψ t2 := sub_eq_zero.mp (C_eq_zero.mp h)
      rw [hψ] at hψeq; simp only at hψeq
      rw [div_eq_div_iff (hden t1 h1) (hden t2 h2)] at hψeq
      have hα2 : (starRingEnd ℂ) α * α ≠ 1 := by
        intro h3
        have : ‖(starRingEnd ℂ) α * α‖ = 1 := by rw [h3]; simp
        rw [norm_mul, Complex.norm_conj] at this
        nlinarith [norm_nonneg α]
      have : (t1 - t2) * (1 - (starRingEnd ℂ) α * α) = 0 := by linear_combination hψeq
      rcases mul_eq_zero.mp this with h4 | h4
      · exact sub_eq_zero.mp h4
      · exact absurd (sub_eq_zero.mp h4).symm hα2
    · exfalso
      rw [h, mul_zero, sub_zero] at z1
      exact hUpos (by rw [hUdef, z1, h, mul_zero, sub_zero])
  have hZfin : (Z ∩ sphere (0:ℂ) 1).Finite := by
    apply Set.Subsingleton.finite
    intro t1 h1 t2 h2
    exact hZsub t1 h1.2 t2 h2.2 h1.1 h2.1
  set H : ℂ → ℝ := fun t => U.logMahlerMeasure + log ‖1 + (starRingEnd ℂ) α * t‖ -
    (U + C t * V).logMahlerMeasure
  have hlogint : CircleIntegrable (fun t => log ‖1 + (starRingEnd ℂ) α * t‖) 0 1 := by
    have : AnalyticOnNhd ℂ (fun t => 1 + (starRingEnd ℂ) α * t) (sphere (0:ℂ) |1|) :=
      fun t _ => by fun_prop
    exact this.meromorphicOn.circleIntegrable_log_norm
  have hHint : CircleIntegrable H 0 1 :=
    ((circleIntegrable_const _ _ _).add hlogint).sub hint
  have hlogavg : circleAverage (fun t => log ‖1 + (starRingEnd ℂ) α * t‖) 0 1 = 0 := by
    rw [circleAverage_congr_sphere (f₂ := fun t => log ‖t - (-α)‖)]
    · exact circleAverage_log_norm_sub_const₀ (by rwa [norm_neg])
    · intro t ht
      simp only
      rw [hnormden t (by simpa using ht)]
  have hHavg : circleAverage H 0 1 ≤ 0 := by
    have h1 : CircleIntegrable
        (fun t => U.logMahlerMeasure + log ‖1 + (starRingEnd ℂ) α * t‖) 0 1 :=
      (circleIntegrable_const _ _ _).add hlogint
    have e : circleAverage H 0 1 =
        circleAverage (fun t => U.logMahlerMeasure + log ‖1 + (starRingEnd ℂ) α * t‖) 0 1 -
          circleAverage (fun t => (U + C t * V).logMahlerMeasure) 0 1 :=
      circleAverage_sub h1 hint
    rw [e, circleAverage_fun_add (circleIntegrable_const _ _ _) hlogint, circleAverage_const,
      hlogavg]
    linarith
  have hHpos : 0 < circleAverage H 0 1 := by
    apply circleAverage_pos_of_pos hHint hZfin
    intro t ht htZ
    have hW : A - C (ψ t) * B ≠ 0 := fun h => htZ ⟨h, ht⟩
    have hlt := hcon (ψ t) (hψn t ht)
    rw [mahler_eq_exp hW, mahler_eq_exp hUpos, Real.exp_lt_exp] at hlt
    have hd := hden t ht
    simp only [H]
    rw [hfac t ht, logMahlerMeasure_C_mul hd hW]
    linarith
  linarith

/-Mahler's polar-derivative inequality

The polar derivative of `F` with respect to `0`, viewing `F` as a polynomial of degree `μ`, is
`C μ * F - X * derivative F`. It is written out in full below. -/

lemma polarD_sub (μ : ℕ) (F G : ℂ[X]) :
    C (μ : ℂ) * (F - G) - X * derivative (F - G) =
      (C (μ : ℂ) * F - X * derivative F) - (C (μ : ℂ) * G - X * derivative G) := by
  simp only [derivative_sub]; ring

lemma polarD_C_mul (μ : ℕ) (c : ℂ) (F : ℂ[X]) :
    C (μ : ℂ) * (C c * F) - X * derivative (C c * F) =
      C c * (C (μ : ℂ) * F - X * derivative F) := by
  simp only [derivative_C_mul]; ring

lemma mahler_C_mul (c : ℂ) (P : ℂ[X]) : (C c * P).mahlerMeasure = ‖c‖ * P.mahlerMeasure := by
  rw [mahlerMeasure_mul, mahlerMeasure_const]

/-- General push: any root can be moved to the unit circle. -/
lemma push (A B : ℂ[X]) (α : ℂ) :
    ∃ β : ℂ, ‖β‖ = 1 ∧
      (A - C α * B).mahlerMeasure ≤ max 1 ‖α‖ * (A - C β * B).mahlerMeasure := by
  rcases lt_trichotomy ‖α‖ 1 with h | h | h
  · by_cases hne : A - C α * B = 0
    · exact ⟨1, by simp, by
        rw [hne, mahlerMeasure_zero]
        exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (mahlerMeasure_nonneg _)⟩
    obtain ⟨β, hβ, hle⟩ := push_in A B α h hne
    exact ⟨β, hβ, by rw [max_eq_left h.le, one_mul]; exact hle⟩
  · exact ⟨α, h, by rw [h, max_self, one_mul]⟩
  · have hα0 : α ≠ 0 := by intro h0; rw [h0, norm_zero] at h; linarith
    set γ := α⁻¹ with hγ
    have hγn : ‖γ‖ < 1 := by
      rw [hγ, norm_inv]; exact inv_lt_one_of_one_lt₀ h
    have e1 : A - C α * B = C (-α) * (B - C γ * A) := by
      rw [mul_sub, ← mul_assoc, ← C_mul, hγ]
      field_simp
      simp only [C_neg, C_1]; ring
    by_cases hne : B - C γ * A = 0
    · exact ⟨1, by simp, by
        rw [e1, hne, mul_zero, mahlerMeasure_zero]
        exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (mahlerMeasure_nonneg _)⟩
    obtain ⟨δ, hδ, hle⟩ := push_in B A γ hγn hne
    have hδ0 : δ ≠ 0 := by intro h0; rw [h0, norm_zero] at hδ; exact zero_ne_one hδ
    refine ⟨δ⁻¹, by rw [norm_inv, hδ, inv_one], ?_⟩
    have e2 : B - C δ * A = C (-δ) * (A - C δ⁻¹ * B) := by
      rw [mul_sub, ← mul_assoc, ← C_mul]
      field_simp
      simp only [C_neg, C_1]; ring
    rw [e1, mahler_C_mul, norm_neg, max_eq_right h.le]
    rw [e2, mahler_C_mul, norm_neg, hδ, one_mul] at hle
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- Evaluation of the monic product `∏ (X - a)` over a multiset of roots. -/
lemma eval_prodX (s : Multiset ℂ) (z : ℂ) :
    ((s.map (fun a => X - C a)).prod).eval z = (s.map (fun a => z - a)).prod := by
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro a _; simp

lemma norm_mprod (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun a => ‖a‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

lemma re_lt_half {z a : ℂ} (hz : ‖z‖ < 1) (ha : ‖a‖ = 1) : (z * (z - a)⁻¹).re ≤ 1 / 2 := by
  have hza : z - a ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h, ha] at hz; exact lt_irrefl _ hz
  have hn : 0 < Complex.normSq (z - a) := Complex.normSq_pos.mpr hza
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
  have hz2 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have := Complex.sq_norm z; rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  have ha2 : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a; rw [Complex.normSq_apply, ha] at this; nlinarith
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hns : Complex.normSq (z - a) = (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [show z.re * ((z - a).re * (Complex.normSq (z - a))⁻¹) - z.im * (-(z - a).im *
      (Complex.normSq (z - a))⁻¹) = (z.re * (z - a).re + z.im * (z - a).im) / Complex.normSq (z - a)
      by field_simp; ring]
  rw [div_le_iff₀ hn, hns]
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith

lemma re_msum (s : Multiset ℂ) (f : ℂ → ℂ) :
    (s.map f).sum.re = (s.map (fun a => (f a).re)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Logarithmic derivative of a product of linear factors. -/
lemma logDeriv_prodX (s : Multiset ℂ) (z : ℂ)
    (hz : (s.map (fun a => X - C a)).prod.eval z ≠ 0) :
    (derivative (s.map (fun a => X - C a)).prod).eval z / (s.map (fun a => X - C a)).prod.eval z
      = (s.map (fun a => (z - a)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C] at hz ⊢
    have ha : z - a ≠ 0 := left_ne_zero_of_mul hz
    have hs : (s.map (fun a => X - C a)).prod.eval z ≠ 0 := right_ne_zero_of_mul hz
    rw [← ih hs]
    field_simp

/-- Base case: all roots on the unit circle. -/
lemma base (μ : ℕ) (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ = 1) (hcard : Multiset.card s ≤ μ) :
    (C (μ : ℂ) * (s.map (fun a => X - C a)).prod -
      X * derivative (s.map (fun a => X - C a)).prod : ℂ[X]).mahlerMeasure ≤ μ := by
  rcases Nat.eq_zero_or_pos μ with hμ | hμ
  · subst hμ
    have : s = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst this
    simp
  set F := (s.map (fun a => X - C a)).prod
  set P := C (μ : ℂ) * F - X * derivative F with hP
  have hF0 : ‖F.eval 0‖ = 1 := by
    rw [eval_prodX, norm_mprod, Multiset.map_map]
    rw [Multiset.map_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro a ha; simp [hs a ha]
  have hP0 : P.eval 0 = (μ : ℂ) * F.eval 0 := by simp [hP]
  have hPne : P ≠ 0 := by
    intro h
    have : P.eval 0 = 0 := by rw [h, eval_zero]
    rw [hP0] at this
    have := congrArg norm this
    rw [norm_mul, hF0, norm_zero, mul_one, Complex.norm_natCast] at this
    exact absurd this (by exact_mod_cast hμ.ne')
  -- no roots in the open unit disc
  have hroots : ∀ r ∈ P.roots, 1 ≤ ‖r‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hFz : F.eval z ≠ 0 := by
      rw [eval_prodX]
      apply Multiset.prod_ne_zero
      intro h
      rw [Multiset.mem_map] at h
      obtain ⟨a, ha, hza⟩ := h
      have hza' : z = a := sub_eq_zero.mp hza
      rw [hza', hs a ha] at hlt; exact lt_irrefl _ hlt
    have hlog := logDeriv_prodX s z hFz
    have hPz : P.eval z = F.eval z * ((μ : ℂ) - z * (s.map (fun a => (z - a)⁻¹)).sum) := by
      rw [← hlog]; simp only [hP, eval_sub, eval_mul, eval_C, eval_X, F]
      simp only [F] at hFz
      field_simp
    have hre : (z * (s.map (fun a => (z - a)⁻¹)).sum).re ≤ Multiset.card s * (1 / 2) := by
      rw [← Multiset.sum_map_mul_left]
      rw [show ((s.map (fun a => z * (z - a)⁻¹)).sum).re =
          (s.map (fun a => (z * (z - a)⁻¹).re)).sum by
        exact re_msum s _]
      have := Multiset.sum_le_card_nsmul (s.map (fun a => (z * (z - a)⁻¹).re)) (1 / 2)
        (by intro x hx; rw [Multiset.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
            exact re_lt_half hlt (hs a ha))
      simpa [nsmul_eq_mul] using this
    have hroot : P.eval z = 0 := (mem_roots hPne).mp hz
    rw [hPz] at hroot
    rcases mul_eq_zero.mp hroot with h | h
    · exact hFz h
    · have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at this
      have hc : (Multiset.card s : ℝ) ≤ μ := by exact_mod_cast hcard
      have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
      linarith
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rw [Multiset.map_congr rfl (g := fun a => ‖a‖) (fun a ha => max_eq_right (hroots a ha))]
  have hsplit : C P.leadingCoeff * (P.roots.map (fun a => X - C a)).prod = P :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree)
  have h0 : ‖P.eval 0‖ = ‖P.leadingCoeff‖ * (P.roots.map (fun a => ‖a‖)).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval_mul, eval_C, eval_multiset_prod, norm_mul, norm_mprod, Multiset.map_map,
      Multiset.map_map]
    congr 1; apply congrArg; apply Multiset.map_congr rfl; intro a _; simp
  rw [← h0, hP0, norm_mul, hF0, mul_one, Complex.norm_natCast]

lemma prodX_cons (a : ℂ) (s : Multiset ℂ) :
    ((a ::ₘ s).map (fun a => X - C a)).prod = (X - C a) * (s.map (fun a => X - C a)).prod := by
  simp

/-- Mahler's polar-derivative inequality for monic products. -/
lemma main_prod (μ : ℕ) : ∀ (k : ℕ) (s : Multiset ℂ), (s.filter (fun a => ‖a‖ ≠ 1)).card = k →
    Multiset.card s ≤ μ →
    (C (μ : ℂ) * (s.map (fun a => X - C a)).prod -
      X * derivative (s.map (fun a => X - C a)).prod : ℂ[X]).mahlerMeasure ≤
        μ * (s.map (fun a => max 1 ‖a‖)).prod := by
  intro k
  induction k with
  | zero =>
    intro s hk hcard
    have hs : ∀ a ∈ s, ‖a‖ = 1 := by
      intro a ha
      by_contra hne
      have : a ∈ s.filter (fun a => ‖a‖ ≠ 1) := Multiset.mem_filter.mpr ⟨ha, hne⟩
      rw [Multiset.card_eq_zero.mp hk] at this; simp at this
    rw [Multiset.map_congr rfl (g := fun _ => (1:ℝ)) (fun a ha => by rw [hs a ha, max_self])]
    simp only [Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one]
    exact base μ s hs hcard
  | succ k ih =>
    intro s hk hcard
    obtain ⟨α, hα⟩ : ∃ α, α ∈ s.filter (fun a => ‖a‖ ≠ 1) :=
      Multiset.card_pos_iff_exists_mem.mp (by rw [hk]; omega)
    rw [Multiset.mem_filter] at hα
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hα.1
    set A := C (μ : ℂ) * (X * (t.map (fun a => X - C a)).prod) -
      X * derivative (X * (t.map (fun a => X - C a)).prod)
    set B := C (μ : ℂ) * (t.map (fun a => X - C a)).prod -
      X * derivative (t.map (fun a => X - C a)).prod
    have hsplit : ∀ β, C (μ : ℂ) * ((β ::ₘ t).map (fun a => X - C a)).prod -
        X * derivative ((β ::ₘ t).map (fun a => X - C a)).prod = A - C β * B := by
      intro β
      rw [prodX_cons, sub_mul, polarD_sub, polarD_C_mul]
    obtain ⟨β, hβ, hle⟩ := push A B α
    have hk' : ((β ::ₘ t).filter (fun a => ‖a‖ ≠ 1)).card = k := by
      rw [Multiset.filter_cons_of_neg (p := fun a => ‖a‖ ≠ 1) t (by simp [hβ])]
      rw [Multiset.filter_cons_of_pos (p := fun a => ‖a‖ ≠ 1) t hα.2, Multiset.card_cons] at hk
      omega
    have hih := ih (β ::ₘ t) hk' (by simpa using hcard)
    rw [hsplit β, Multiset.map_cons, Multiset.prod_cons, hβ, max_self, one_mul] at hih
    rw [hsplit, Multiset.map_cons, Multiset.prod_cons]
    calc (A - C α * B).mahlerMeasure
        ≤ max 1 ‖α‖ * (A - C β * B).mahlerMeasure := hle
      _ ≤ max 1 ‖α‖ * (μ * (t.map (fun a => max 1 ‖a‖)).prod) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = μ * (max 1 ‖α‖ * (t.map (fun a => max 1 ‖a‖)).prod) := by ring

/-- **Mahler's polar-derivative inequality**: `M(μF - zF') ≤ μ M(F)` when `deg F ≤ μ`. -/
theorem mahler_polarD (μ : ℕ) (F : ℂ[X]) (hF : F.natDegree ≤ μ) :
    (C (μ : ℂ) * F - X * derivative F : ℂ[X]).mahlerMeasure ≤ μ * F.mahlerMeasure := by
  by_cases hF0 : F = 0
  · simp [hF0]
  have hsplit : C F.leadingCoeff * (F.roots.map (fun a => X - C a)).prod = F :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree)
  have hcard : Multiset.card F.roots ≤ μ := by
    rw [IsAlgClosed.card_roots_eq_natDegree]; exact hF
  rw [← hsplit, polarD_C_mul, mahler_C_mul, mahler_C_mul,
    mahlerMeasure_eq_leadingCoeff_mul_prod_roots ((F.roots.map (fun a => X - C a)).prod)]
  have hmonic : ((F.roots.map (fun a => X - C a)).prod).leadingCoeff = 1 := by
    exact (monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)).leadingCoeff
  have hroots : ((F.roots.map (fun a => X - C a)).prod).roots = F.roots := by
    exact roots_multiset_prod_X_sub_C _
  rw [hmonic, hroots, norm_one, one_mul]
  have := main_prod μ _ F.roots rfl hcard
  calc ‖F.leadingCoeff‖ * (C (μ : ℂ) * (F.roots.map (fun a => X - C a)).prod -
        X * derivative (F.roots.map (fun a => X - C a)).prod : ℂ[X]).mahlerMeasure
      ≤ ‖F.leadingCoeff‖ * (μ * (F.roots.map (fun a => max 1 ‖a‖)).prod) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = μ * (‖F.leadingCoeff‖ * (F.roots.map (fun a => max 1 ‖a‖)).prod) := by ring

/-The lacunary coefficient bound -/

lemma coeff_polarD (μ : ℕ) (F : ℂ[X]) (i : ℕ) :
    (C (μ : ℂ) * F - X * derivative F : ℂ[X]).coeff i = ((μ : ℂ) - i) * F.coeff i := by
  rw [coeff_sub, coeff_C_mul]
  cases i with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Iterating polar derivatives over a finite set `J` of exponents above `e`. -/
lemma chain (e : ℕ) : ∀ (J : Finset ℕ), (∀ μ ∈ J, e < μ) → ∀ F : ℂ[X],
    (∀ i, F.coeff i ≠ 0 → i ∈ J ∨ i ≤ e) →
    ∃ T : ℂ[X], T.mahlerMeasure ≤ (∏ μ ∈ J, (μ : ℝ)) * F.mahlerMeasure ∧
      T.coeff e = F.coeff e * ∏ μ ∈ J, ((μ : ℂ) - e) ∧ ∀ i, e < i → T.coeff i = 0 := by
  intro J
  induction J using Finset.induction_on_max with
  | empty =>
    intro _ F hF
    refine ⟨F, by simp, by simp, fun i hi => ?_⟩
    by_contra h
    rcases hF i h with h' | h'
    · simp at h'
    · omega
  | insert m J hlt ih =>
    intro hJ F hF
    have hmJ : m ∉ J := fun h => lt_irrefl _ (hlt m h)
    have hdeg : F.natDegree ≤ m := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      by_contra h
      rcases hF i h with h' | h'
      · rcases Finset.mem_insert.mp h' with h'' | h''
        · rw [h''] at hi; exact lt_irrefl _ hi
        · have := hlt i h''; omega
      · have := hJ m (Finset.mem_insert_self _ _)
        omega
    set F1 := C (m : ℂ) * F - X * derivative F
    have hF1 : ∀ i, F1.coeff i ≠ 0 → i ∈ J ∨ i ≤ e := by
      intro i hi
      rw [coeff_polarD] at hi
      have hFi : F.coeff i ≠ 0 := right_ne_zero_of_mul hi
      rcases hF i hFi with h' | h'
      · rcases Finset.mem_insert.mp h' with h'' | h''
        · exfalso; apply hi; rw [h'']; simp
        · exact Or.inl h''
      · exact Or.inr h'
    obtain ⟨T, hTM, hTe, hT0⟩ := ih (fun μ hμ => hJ μ (Finset.mem_insert_of_mem hμ)) F1 hF1
    refine ⟨T, ?_, ?_, hT0⟩
    · rw [Finset.prod_insert hmJ]
      calc T.mahlerMeasure ≤ (∏ μ ∈ J, (μ : ℝ)) * F1.mahlerMeasure := hTM
        _ ≤ (∏ μ ∈ J, (μ : ℝ)) * (m * F.mahlerMeasure) :=
          mul_le_mul_of_nonneg_left (mahler_polarD m F hdeg) (by positivity)
        _ = (m : ℝ) * (∏ μ ∈ J, (μ : ℝ)) * F.mahlerMeasure := by ring
    · rw [hTe, Finset.prod_insert hmJ, coeff_polarD]; ring

/-- Evaluation of the scaled truncated sum `∑_{k<K} a_k r^{n_k} X^{n_k} - c`. -/
lemma eval_truncPoly (n : ℕ → ℕ) (a : ℕ → ℂ) (c : ℂ) (r : ℝ) (K : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range K, C (a k * (r : ℂ) ^ n k) * X ^ n k - C c : ℂ[X]).eval z =
      ∑ k ∈ Finset.range K, a k * ((r : ℂ) * z) ^ n k - c := by
  simp [eval_finsetSum, mul_pow, mul_assoc]

lemma coeff_truncPoly (n : ℕ → ℕ) (a : ℕ → ℂ) (c : ℂ) (r : ℝ) (K i : ℕ) :
    (∑ k ∈ Finset.range K, C (a k * (r : ℂ) ^ n k) * X ^ n k - C c : ℂ[X]).coeff i =
      (∑ k ∈ Finset.range K, if n k = i then a k * (r : ℂ) ^ n k else 0) -
        (if i = 0 then c else 0) := by
  simp only [coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C]
  congr 1
  apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp_all

/-- **Lacunary coefficient bound** from the polar-derivative chain:
`‖a_s‖ r^{n_s} ∏_{s<j<K} (n_j - n_s)/n_j ≤ M(S_K(r·))`, in logarithmic form. -/
theorem lacunary_bound (n : ℕ → ℕ) (hn : StrictMono n) (a : ℕ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (s K : ℕ) (hs : 1 ≤ s) (has : a s ≠ 0) (hK : s < K) :
    Real.log (‖a s‖ * r ^ n s * ∏ j ∈ Finset.Ico (s + 1) K, (((n j : ℝ) - n s) / n j)) ≤
      circleAverage (fun z => Real.log
        ‖(∑ k ∈ Finset.range K, C (a k * (r : ℂ) ^ n k) * X ^ n k - C c : ℂ[X]).eval z‖) 0 1 := by
  set F : ℂ[X] := ∑ k ∈ Finset.range K, C (a k * (r : ℂ) ^ n k) * X ^ n k - C c with hFdef
  set J := (Finset.Ico (s + 1) K).image n with hJ
  set e := n s with he
  have hns : 0 < n s := lt_of_le_of_lt (Nat.zero_le _) (hn (by omega : 0 < s))
  have hJe : ∀ μ ∈ J, e < μ := by
    intro μ hμ
    rw [Finset.mem_image] at hμ
    obtain ⟨j, hj, rfl⟩ := hμ
    exact hn (by simp at hj; omega)
  have hFsupp : ∀ i, F.coeff i ≠ 0 → i ∈ J ∨ i ≤ e := by
    intro i hi
    by_cases hi0 : i = 0
    · right; omega
    rw [hFdef, coeff_truncPoly, if_neg hi0, sub_zero] at hi
    obtain ⟨k, hk, hki⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hnk : n k = i := by by_contra h; simp [h] at hki
    by_cases hks : k ≤ s
    · right; rw [← hnk]; exact hn.monotone hks
    · left; rw [hJ, Finset.mem_image]
      exact ⟨k, by simp at hk ⊢; omega, hnk⟩
  obtain ⟨T, hTM, hTe, hT0⟩ := chain e J hJe F hFsupp
  have hFe : F.coeff e = a s * (r : ℂ) ^ n s := by
    rw [hFdef, coeff_truncPoly, if_neg (by omega), sub_zero]
    rw [Finset.sum_eq_single s]
    · simp [he]
    · intro k _ hks
      rw [if_neg]; intro h; exact hks (hn.injective h)
    · intro h; simp at h; omega
  have hprod_ne : ∏ μ ∈ J, ((μ : ℂ) - e) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro μ hμ
    have := hJe μ hμ
    rw [sub_ne_zero]; exact_mod_cast this.ne'
  have hTe_ne : T.coeff e ≠ 0 := by
    rw [hTe, hFe]
    exact mul_ne_zero (mul_ne_zero has (pow_ne_zero _ (by exact_mod_cast hr.ne'))) hprod_ne
  have hTdeg : T.natDegree = e := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi; exact hT0 i (by exact_mod_cast hi)
    · exact le_natDegree_of_ne_zero hTe_ne
  have hlc : ‖T.leadingCoeff‖ = ‖a s‖ * r ^ n s * ∏ μ ∈ J, ((μ : ℝ) - e) := by
    rw [leadingCoeff, hTdeg, hTe, hFe, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    congr 1
    rw [norm_prod]
    apply Finset.prod_congr rfl
    intro μ hμ
    have := hJe μ hμ
    rw [show ((μ : ℂ) - e) = (((μ : ℝ) - e : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by
        have h2 : (e : ℝ) < μ := by exact_mod_cast this
        linarith)]
  have h1 : ‖T.leadingCoeff‖ ≤ (∏ μ ∈ J, (μ : ℝ)) * F.mahlerMeasure :=
    (leadingCoeff_le_mahlerMeasure T).trans hTM
  rw [hlc] at h1
  have hJpos : 0 < ∏ μ ∈ J, (μ : ℝ) := by
    apply Finset.prod_pos; intro μ hμ; have := hJe μ hμ; exact_mod_cast (by omega : 0 < μ)
  have hinj : Set.InjOn n (Finset.Ico (s + 1) K : Set ℕ) := fun x _ y _ h => hn.injective h
  have hprodeq : ∏ j ∈ Finset.Ico (s + 1) K, (((n j : ℝ) - n s) / n j) =
      (∏ μ ∈ J, ((μ : ℝ) - e)) / ∏ μ ∈ J, (μ : ℝ) := by
    rw [hJ, Finset.prod_image hinj, Finset.prod_image hinj, ← Finset.prod_div_distrib]
  have hF0 : F ≠ 0 := by
    intro h; apply hTe_ne
    have : F.coeff e = 0 := by rw [h, coeff_zero]
    rw [hTe, this, zero_mul]
  have hMF : F.mahlerMeasure = Real.exp (circleAverage (fun z => Real.log ‖F.eval z‖) 0 1) := by
    unfold mahlerMeasure; simp [hF0, logMahlerMeasure_def]
  have hpos : 0 < ‖a s‖ * r ^ n s * ∏ j ∈ Finset.Ico (s + 1) K, (((n j : ℝ) - n s) / n j) := by
    apply mul_pos (mul_pos (norm_pos_iff.mpr has) (pow_pos hr _))
    apply Finset.prod_pos
    intro j hj
    have : n s < n j := hn (by simp at hj; omega)
    apply div_pos
    · have : (n s : ℝ) < n j := by exact_mod_cast this
      linarith
    · exact_mod_cast (by omega : 0 < n j)
  rw [← Real.exp_le_exp, Real.exp_log hpos, ← hMF, hprodeq, ← mul_div_assoc,
    div_le_iff₀ hJpos]
  linarith

/-The entire gap series -/

/-- Absolute convergence of the gap series on every circle. -/
lemma summ_norm {f : ℂ → ℂ} {n : ℕ → ℕ} {a : ℕ → ℂ} (hn : StrictMono n)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Summable (fun k => ‖a k‖ * ρ ^ n k) := by
  have ht := (hf ((2 * ρ : ℝ) : ℂ)).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  have hB' : ∀ k, ‖a k * ((2 * ρ : ℝ) : ℂ) ^ n k‖ ≤ B := fun k => hB ⟨k, rfl⟩
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB' 0)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).mul_left B)
  have h1 : ‖a k‖ * ρ ^ n k = ‖a k * ((2 * ρ : ℝ) : ℂ) ^ n k‖ * (1 / 2) ^ n k := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc,
      ← mul_pow]
    congr 2; ring
  rw [h1]
  calc ‖a k * ((2 * ρ : ℝ) : ℂ) ^ n k‖ * (1 / 2) ^ n k ≤ B * (1 / 2) ^ n k :=
        mul_le_mul_of_nonneg_right (hB' k) (by positivity)
    _ ≤ B * (1 / 2) ^ k := by
        apply mul_le_mul_of_nonneg_left _ hB0
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hn.id_le k)

lemma diff_f {f : ℂ → ℂ} {n : ℕ → ℕ} {a : ℕ → ℂ} (hn : StrictMono n)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) : Differentiable ℂ f := by
  have hfeq : f = fun w => ∑' k, a k * w ^ n k := funext fun w => (hf w).tsum_eq.symm
  intro z
  set R := ‖z‖ + 1
  have hd : DifferentiableOn ℂ (fun w => ∑' k, a k * w ^ n k) (ball 0 R) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (summ_norm hn hf R (by positivity))
      (fun k => (by fun_prop : Differentiable ℂ (fun w : ℂ => a k * w ^ n k)).differentiableOn)
      isOpen_ball
    intro k w hw
    rw [norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [mem_ball_zero_iff] at hw; exact hw.le
  rw [hfeq]
  exact hd.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; simp [R]))

end FejerCase

/-Growth versus gap density

Conventions used in the comments: `M(r) = max_{|z| = r} |f(z)|` is written out as
`sSup ((fun z => ‖f z‖) '' sphere 0 r)`, and the truncation index `K(r)` (the least `K` with
`4^{n_K} ≥ M(4r)^4`) is written out as `sInf {K | M(4r)^4 ≤ 4^{n K}}`. -/

namespace GrowthGap

lemma le_maxMod {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) :
    ‖f z‖ ≤ sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) r) := by
  apply le_csSup ((isCompact_sphere (0:ℂ) r).bddAbove_image hf.norm.continuousOn)
  exact ⟨z, by simpa using hz, rfl⟩

/-- Maximum modulus principle: `|f| ≤ M(r)` on the closed disc of radius `r`. -/
lemma le_maxMod_of_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) r) := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) r) isBounded_ball
    hf.diffContOnCl ?_ ?_
  · intro u hu
    rw [frontier_ball (0 : ℂ) hr.ne', mem_sphere_zero_iff_norm] at hu
    exact le_maxMod hf.continuous hu
  · rw [closure_ball (0 : ℂ) hr.ne']; simpa using hz

lemma coef_le_maxMod {f : ℂ → ℂ} {n : ℕ → ℕ} {a : ℕ → ℂ} (hn : StrictMono n)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ‖a k‖ * R ^ n k ≤ sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) R) :=
  NL2CauchySparse.cauchy_sparse hn hf hR
    (fun _ hz => le_maxMod (FejerCase.diff_f hn hf).continuous hz) k

lemma add_le_strictMono {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    ∀ k, n K + k ≤ n (k + K) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have := hn (show k + K < k + 1 + K by omega)
    omega

/-- Tail of the gap series on `|z| = r`, via the Cauchy estimate on `|z| = 4r`. -/
lemma tail_le {f : ℂ → ℂ} {n : ℕ → ℕ} {a : ℕ → ℂ} (hn : StrictMono n)
    (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∑' k, ‖a (k + K)‖ * r ^ n (k + K) ≤
      2 * sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) * (1 / 4) ^ n K := by
  set M := sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) with hM
  have h4r : (0:ℝ) < 4 * r := by linarith
  have hM0 : 0 ≤ M := le_trans (by positivity) (coef_le_maxMod hn hf h4r 0)
  have hterm : ∀ k, ‖a (k + K)‖ * r ^ n (k + K) ≤ (M * (1 / 4) ^ n K) * (1 / 4 : ℝ) ^ k := by
    intro k
    have h1 := coef_le_maxMod hn hf h4r (k + K)
    have hle := add_le_strictMono hn K k
    have e : ‖a (k + K)‖ * r ^ n (k + K) =
        ‖a (k + K)‖ * (4 * r) ^ n (k + K) * (1 / 4 : ℝ) ^ n (k + K) := by
      rw [mul_assoc, ← mul_pow]; congr 2; ring
    rw [e]
    calc ‖a (k + K)‖ * (4 * r) ^ n (k + K) * (1 / 4 : ℝ) ^ n (k + K)
        ≤ M * (1 / 4 : ℝ) ^ n (k + K) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ M * (1 / 4 : ℝ) ^ (n K + k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) hM0
      _ = (M * (1 / 4) ^ n K) * (1 / 4 : ℝ) ^ k := by rw [pow_add]; ring
  have hsg : Summable (fun k : ℕ => (M * (1 / 4) ^ n K) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsl : Summable (fun k => ‖a (k + K)‖ * r ^ n (k + K)) :=
    (FejerCase.summ_norm hn hf r hr.le).comp_injective (add_left_injective K)
  have hpos : 0 ≤ M * (1 / 4 : ℝ) ^ n K := by positivity
  calc ∑' k, ‖a (k + K)‖ * r ^ n (k + K)
      ≤ ∑' k : ℕ, (M * (1 / 4) ^ n K) * (1 / 4 : ℝ) ^ k := Summable.tsum_le_tsum hterm hsl hsg
    _ = (M * (1 / 4) ^ n K) * (1 - 1 / 4)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 2 * M * (1 / 4) ^ n K := by norm_num; nlinarith

lemma truncIndex_spec {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n) (r : ℝ) :
    sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4 ≤
      (4 : ℝ) ^ n (sInf {K : ℕ | sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4 ≤
        (4 : ℝ) ^ n K}) := by
  have hne : {K : ℕ | sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4 ≤
      (4 : ℝ) ^ n K}.Nonempty := by
    obtain ⟨K, hK⟩ := exists_nat_ge (sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4)
    refine ⟨K, le_trans hK ?_⟩
    have h1 : (K : ℝ) ≤ 4 ^ K := by
      have : K < 4 ^ K := Nat.lt_pow_self (by norm_num)
      exact_mod_cast this.le
    exact h1.trans (pow_le_pow_right₀ (by norm_num) (hn.id_le K))
  exact Nat.sInf_mem hne

lemma lt_truncIndex {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : StrictMono n) (r : ℝ) (s : ℕ)
    (hs : (4 : ℝ) ^ n s < sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4) :
    s < sInf {K : ℕ | sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4 ≤
      (4 : ℝ) ^ n K} := by
  by_contra h
  have h' := not_lt.mp h
  have h1 := truncIndex_spec (f := f) hn r
  have h2 : (4 : ℝ) ^ n (sInf {K : ℕ | sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4 ≤
      (4 : ℝ) ^ n K}) ≤ 4 ^ n s :=
    pow_le_pow_right₀ (by norm_num) (hn.monotone h')
  linarith

lemma real_ineq {M c E q : ℝ} (hc : 0 ≤ c) (hE : 0 < E) (hM1 : 1 ≤ M)
    (hMT : 4 * E * (1 + c) ^ 2 ≤ M) (hq0 : 0 ≤ q) (hq : M ^ 4 * q ≤ 1) :
    2 * M * q ≤ E⁻¹ * ((M + c) ^ 2)⁻¹ / 2 := by
  have hM0 : 0 < M := by linarith
  have hmc : M + c ≤ (1 + c) * M := by nlinarith
  have h1 : (M + c) ^ 2 ≤ (1 + c) ^ 2 * M ^ 2 := by
    calc (M + c) ^ 2 ≤ ((1 + c) * M) ^ 2 := pow_le_pow_left₀ (by linarith) hmc 2
      _ = (1 + c) ^ 2 * M ^ 2 := by ring
  have hXle : 4 * (E * (M + c) ^ 2) ≤ M ^ 3 := by
    calc 4 * (E * (M + c) ^ 2) ≤ 4 * (E * ((1 + c) ^ 2 * M ^ 2)) := by gcongr
      _ = (4 * E * (1 + c) ^ 2) * M ^ 2 := by ring
      _ ≤ M * M ^ 2 := by gcongr
      _ = M ^ 3 := by ring
  have hMq : 0 ≤ M * q := by positivity
  have key : 2 * M * q * (2 * (E * (M + c) ^ 2)) ≤ 1 := by
    calc 2 * M * q * (2 * (E * (M + c) ^ 2)) = M * q * (4 * (E * (M + c) ^ 2)) := by ring
      _ ≤ M * q * M ^ 3 := mul_le_mul_of_nonneg_left hXle hMq
      _ = M ^ 4 * q := by ring
      _ ≤ 1 := hq
  have hX : 0 < 2 * (E * (M + c) ^ 2) := by
    have : 0 < M + c := by linarith
    positivity
  rw [show E⁻¹ * ((M + c) ^ 2)⁻¹ / 2 = 1 / (2 * (E * (M + c) ^ 2)) by
    field_simp]
  rw [le_div_iff₀ hX]
  exact key

/-- **Growth versus gap density.** If along a sequence of radii `r → ∞` the reciprocal sum
`∑_{j < K(r)} 1/n_j` is `o(log r)`, then `f` takes every value infinitely often. -/
theorem growth_gap_main {f : ℂ → ℂ} {n : ℕ → ℕ} {a : ℕ → ℂ} (hmono : StrictMono n)
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hgap : ∀ ε > 0, ∃ᶠ r in atTop,
      ∑ j ∈ Finset.range (sInf {K : ℕ | sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4 ≤
        (4 : ℝ) ^ n K}), (n j : ℝ)⁻¹ ≤ ε * Real.log r) :
    ∀ c, {x | f x = c}.Infinite := by
  intro c hfin
  set g : ℂ → ℂ := fun z => f z - c with hgdef
  have hfd : Differentiable ℂ f := FejerCase.diff_f hmono hf
  have hg : Differentiable ℂ g := hfd.sub_const c
  have hgfin : {x | g x = 0}.Finite := by
    have : {x | g x = 0} = {x | f x = c} := by ext x; simp [g, sub_eq_zero]
    rw [this]; exact hfin
  have hgnz : ∃ z, g z ≠ 0 := by
    obtain ⟨z, hz⟩ := hgfin.exists_notMem
    exact ⟨z, hz⟩
  obtain ⟨Q, h, hQ, hh, hgQ⟩ := FejerCase.entire_finite_zeros_eq_poly_mul_exp g hg hgnz hgfin
  set N := Q.natDegree
  set s := N + 1 with hsdef
  have hs1 : 1 ≤ s := by omega
  have hns : N + 1 ≤ n s := hmono.id_le s
  obtain ⟨R3, C3, hNL3⟩ := NL3PolyExp.poly_exp_lower hQ hh
  set β : ℝ := (n (s+1) : ℝ) / ((n (s+1) : ℝ) - n s) * n s with hβ
  have hβ0 : 0 ≤ β := by
    have : (n s : ℝ) < n (s+1) := by exact_mod_cast hmono (Nat.lt_succ_self s)
    have : 0 < (n (s+1) : ℝ) - n s := by linarith
    positivity
  set ε : ℝ := 1 / (2 * (β + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hβε : β * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set B := ∑ i ∈ Finset.range (N + 1), ‖Q.coeff i‖
  set E := ‖Complex.exp (h 0)‖
  have hE : 0 < E := by simp [E, Complex.exp_ne_zero]
  set R0 := 1 + (Q.roots.map (fun α => ‖α‖)).sum
  have has : 0 < ‖a s‖ := norm_pos_iff.mpr (ha s)
  -- the maximum modulus is eventually large
  set T : ℝ := 4 * Real.exp C3 * (1 + ‖c‖) ^ 2 + 1 + (4:ℝ) ^ n s with hT
  have hT0 : 0 ≤ T := by positivity
  have ha1 : 0 < ‖a 1‖ := norm_pos_iff.mpr (ha 1)
  set L : ℝ := T / (4 * ‖a 1‖) + 1 with hL
  have hMbig : ∀ r, L ≤ r → T ≤ sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) := by
    intro r hr
    have hTL : 0 ≤ T / (4 * ‖a 1‖) := by positivity
    have hr1 : 1 ≤ r := le_trans (by linarith) hr
    have h1 := coef_le_maxMod hmono hf (by linarith : (0:ℝ) < 4 * r) 1
    have hn1 : 1 ≤ n 1 := by
      have := hmono (Nat.zero_lt_one); omega
    have h2 : 4 * r ≤ (4 * r) ^ n 1 := by
      calc 4 * r = (4 * r) ^ 1 := (pow_one _).symm
        _ ≤ (4 * r) ^ n 1 := pow_le_pow_right₀ (by linarith) hn1
    have h3 : T ≤ ‖a 1‖ * (4 * r) := by
      have : T / (4 * ‖a 1‖) ≤ r := by linarith
      rw [div_le_iff₀ (by positivity)] at this; linarith
    calc T ≤ ‖a 1‖ * (4 * r) := h3
      _ ≤ ‖a 1‖ * (4 * r) ^ n 1 := mul_le_mul_of_nonneg_left h2 ha1.le
      _ ≤ _ := h1
  have key : ∀ r : ℝ, R0 ≤ r → R3 ≤ r → L ≤ r →
      ∑ j ∈ Finset.range (sInf {K : ℕ | sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4 ≤
        (4 : ℝ) ^ n K}), (n j : ℝ)⁻¹ ≤ ε * Real.log r →
      Real.log ‖a s‖ + n s * Real.log r - β * (ε * Real.log r) ≤
        Real.log 2 + (Real.log B + N * Real.log r) + Real.log E := by
    intro r hr0 hr3 hrL hsumr
    have hsum0 : 0 ≤ (Q.roots.map (fun α => ‖α‖)).sum :=
      Multiset.sum_nonneg (fun x hx => by
        rw [Multiset.mem_map] at hx; obtain ⟨α, _, rfl⟩ := hx; exact norm_nonneg _)
    have hr1 : 1 ≤ r := by linarith
    have hr : 0 < r := by linarith
    have hroot_lt : ∀ α ∈ Q.roots, ‖α‖ < r := by
      intro α hα
      have : ‖α‖ ≤ (Q.roots.map (fun α => ‖α‖)).sum :=
        Multiset.single_le_sum (fun x hx => by
          rw [Multiset.mem_map] at hx; obtain ⟨β, _, rfl⟩ := hx; exact norm_nonneg _)
          _ (Multiset.mem_map_of_mem _ hα)
      linarith
    have hQne : ∀ w : ℂ, ‖w‖ = r → Q.eval w ≠ 0 := by
      intro w hw h0
      have := hroot_lt w ((mem_roots hQ).mpr h0)
      rw [hw] at this; exact lt_irrefl _ this
    have hgne : ∀ w : ℂ, ‖w‖ = r → g w ≠ 0 := by
      intro w hw
      rw [hgQ w]; exact mul_ne_zero (hQne w hw) (Complex.exp_ne_zero _)
    have hnormrz : ∀ z ∈ sphere (0:ℂ) 1, ‖(r : ℂ) * z‖ = r := by
      intro z hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hz,
        mul_one]
    have hGcont : Continuous (fun z : ℂ => ‖g ((r : ℂ) * z)‖) :=
      (hg.continuous.comp (continuous_const.mul continuous_id)).norm
    -- the truncation index K = K(r)
    set M := sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) with hM
    have hMT : T ≤ M := hMbig r hrL
    have hM1 : 1 ≤ M := by
      have : (0:ℝ) ≤ 4 * Real.exp C3 * (1 + ‖c‖) ^ 2 := by positivity
      have : (0:ℝ) ≤ (4:ℝ) ^ n s := by positivity
      linarith
    set K := sInf {K : ℕ | M ^ 4 ≤ (4 : ℝ) ^ n K} with hK
    have hKspec : M ^ 4 ≤ (4:ℝ) ^ n K := truncIndex_spec hmono r
    have hsK : s < K := by
      apply lt_truncIndex hmono r s
      have h1 : M ≤ M ^ 4 := le_self_pow₀ hM1 (by norm_num)
      have : (0:ℝ) ≤ 4 * Real.exp C3 * (1 + ‖c‖) ^ 2 := by positivity
      linarith
    -- lower bound for |g| on the circle |w| = r
    have hgbound : ∀ z : ℂ, ‖z‖ ≤ 2 * r → ‖Q.eval z * Complex.exp (h z)‖ ≤ M + ‖c‖ := by
      intro z hz
      rw [← hgQ z]
      calc ‖f z - c‖ ≤ ‖f z‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ M + ‖c‖ := by
          gcongr
          exact le_maxMod_of_le hfd (by linarith) (by linarith)
    have hlowg : ∀ w : ℂ, ‖w‖ = r → Real.exp (-C3) * ((M + ‖c‖) ^ 2)⁻¹ ≤ ‖g w‖ := by
      intro w hw
      rw [hgQ w]
      exact hNL3 r hr3 (M + ‖c‖) (by linarith [norm_nonneg c]) hgbound w hw
    have htail : ∑' k, ‖a (k + K)‖ * r ^ n (k + K) ≤ 2 * M * (1 / 4) ^ n K :=
      tail_le hmono hf hr K
    have hsmall : 2 * M * (1 / 4 : ℝ) ^ n K ≤ Real.exp (-C3) * ((M + ‖c‖) ^ 2)⁻¹ / 2 := by
      rw [Real.exp_neg]
      apply real_ineq (norm_nonneg c) (Real.exp_pos C3) hM1 _ (by positivity)
      · rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact hKspec
      · have : (0:ℝ) ≤ (4:ℝ) ^ n s := by positivity
        linarith
    set S : ℂ[X] := ∑ k ∈ Finset.range K, C (a k * (r : ℂ) ^ n k) * X ^ n k - C c with hSdef
    have happrox : ∀ z ∈ sphere (0:ℂ) 1,
        ‖S.eval z - g ((r : ℂ) * z)‖ ≤ ‖g ((r : ℂ) * z)‖ / 2 := by
      intro z hz
      set w := (r : ℂ) * z
      have hw : ‖w‖ = r := hnormrz z hz
      have hsplit := (hf w).summable.sum_add_tsum_nat_add K
      rw [(hf w).tsum_eq] at hsplit
      have hdiff : S.eval z - g w = -∑' k, a (k + K) * w ^ n (k + K) := by
        rw [hSdef, FejerCase.eval_truncPoly]; simp only [g, w] at hsplit ⊢; rw [← hsplit]; ring
      rw [hdiff, norm_neg]
      have hsr := FejerCase.summ_norm hmono hf r hr.le
      have hsumm : Summable (fun k => ‖a (k + K) * w ^ n (k + K)‖) := by
        have := hsr.comp_injective (add_left_injective K)
        refine this.congr (fun k => ?_)
        simp [Function.comp, norm_pow, hw]
      calc ‖∑' k, a (k + K) * w ^ n (k + K)‖ ≤ ∑' k, ‖a (k + K) * w ^ n (k + K)‖ :=
            norm_tsum_le_tsum_norm hsumm
        _ = ∑' k, ‖a (k + K)‖ * r ^ n (k + K) := by
            congr 1; funext k; rw [norm_mul, norm_pow, hw]
        _ ≤ 2 * M * (1 / 4 : ℝ) ^ n K := htail
        _ ≤ Real.exp (-C3) * ((M + ‖c‖) ^ 2)⁻¹ / 2 := hsmall
        _ ≤ ‖g w‖ / 2 := by linarith [hlowg w hw]
    -- the lower bound from the lacunary inequality
    have hlac : Real.log (‖a s‖ * r ^ n s *
        ∏ j ∈ Finset.Ico (s + 1) K, (((n j : ℝ) - n s) / n j)) ≤
        circleAverage (fun z => Real.log ‖S.eval z‖) 0 1 :=
      FejerCase.lacunary_bound n hmono a c r hr s K hs1 (ha s) hsK
    have hprod := NL5Sec.Erdos517.prod_lower_exp hmono hs1 K
    have hsumIco : ∑ j ∈ Finset.Ico (s+1) K, (n j : ℝ)⁻¹ ≤ ε * Real.log r := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hsumr
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
      · intro j _ _; positivity
    set Pr := ∏ j ∈ Finset.Ico (s + 1) K, (((n j : ℝ) - n s) / n j) with hPr
    have hPpos : 0 < Pr := lt_of_lt_of_le (Real.exp_pos _) hprod
    have hlogP : -(β * (ε * Real.log r)) ≤ Real.log Pr := by
      rw [Real.le_log_iff_exp_le hPpos]
      refine le_trans ?_ hprod
      apply Real.exp_le_exp.mpr
      have e1 : -((n (s+1) : ℝ) / ((n (s+1) : ℝ) - n s)) * n s *
          ∑ j ∈ Finset.Ico (s+1) K, (n j : ℝ)⁻¹ =
          -(β * ∑ j ∈ Finset.Ico (s+1) K, (n j : ℝ)⁻¹) := by rw [hβ]; ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left hsumIco hβ0
      linarith
    have hlogL : Real.log (‖a s‖ * r ^ n s * Pr) =
        Real.log ‖a s‖ + n s * Real.log r + Real.log Pr := by
      rw [Real.log_mul (by positivity) hPpos.ne', Real.log_mul has.ne' (by positivity),
        Real.log_pow]
    -- the upper bound
    have hGpos : ∀ z ∈ sphere (0:ℂ) 1, 0 < ‖g ((r : ℂ) * z)‖ :=
      fun z hz => norm_pos_iff.mpr (hgne _ (hnormrz z hz))
    have hcontG : ContinuousOn (fun z : ℂ => Real.log ‖g ((r : ℂ) * z)‖) (sphere (0:ℂ) 1) := by
      apply ContinuousOn.log hGcont.continuousOn
      intro z hz; exact (hGpos z hz).ne'
    have hciG : CircleIntegrable (fun z : ℂ => Real.log ‖g ((r : ℂ) * z)‖) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one (by simpa using hcontG)
    have hup1 : circleAverage (fun z => Real.log ‖S.eval z‖) 0 1 ≤
        Real.log 2 + circleAverage (fun z : ℂ => Real.log ‖g ((r : ℂ) * z)‖) 0 1 := by
      rw [← circleAverage_const (Real.log 2) (0:ℂ) 1, ← circleAverage_fun_add
        (circleIntegrable_const _ _ _) hciG]
      apply circleAverage_mono (FejerCase.ci_log_poly S) ((circleIntegrable_const _ _ _).add hciG)
      intro z hz
      rw [abs_one] at hz
      have hz' := happrox z hz
      have hGz := hGpos z hz
      have hS1 : ‖g ((r : ℂ) * z)‖ / 2 ≤ ‖S.eval z‖ := by
        have := norm_sub_norm_le (g ((r : ℂ) * z)) (S.eval z)
        have h2 : ‖g ((r : ℂ) * z) - S.eval z‖ = ‖S.eval z - g ((r : ℂ) * z)‖ := norm_sub_rev _ _
        linarith
      have hS2 : ‖S.eval z‖ ≤ 2 * ‖g ((r : ℂ) * z)‖ := by
        have := norm_le_norm_add_norm_sub' (S.eval z) (g ((r : ℂ) * z))
        linarith
      have hl : Real.log ‖S.eval z‖ ≤ Real.log (2 * ‖g ((r : ℂ) * z)‖) :=
        Real.log_le_log (by linarith) hS2
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hGz.ne'] at hl
      simpa using hl
    -- split log |g(rz)| = log |Q(rz)| + log |exp h(rz)|
    have hQcont : ContinuousOn (fun z : ℂ => Real.log ‖Q.eval ((r : ℂ) * z)‖)
        (sphere (0:ℂ) 1) := by
      apply ContinuousOn.log
        ((Q.continuous.comp (continuous_const.mul continuous_id)).norm.continuousOn)
      intro z hz; exact norm_ne_zero_iff.mpr (hQne _ (hnormrz z hz))
    have hEcont : ContinuousOn (fun z : ℂ => Real.log ‖Complex.exp (h ((r : ℂ) * z))‖)
        (sphere (0:ℂ) 1) := by
      apply ContinuousOn.log
        (((hh.continuous.comp (continuous_const.mul continuous_id)).cexp).norm.continuousOn)
      intro z _; simp [Complex.exp_ne_zero]
    have hsplitG : circleAverage (fun z : ℂ => Real.log ‖g ((r : ℂ) * z)‖) 0 1 =
        circleAverage (fun z : ℂ => Real.log ‖Q.eval ((r : ℂ) * z)‖) 0 1 +
          circleAverage (fun z : ℂ => Real.log ‖Complex.exp (h ((r : ℂ) * z))‖) 0 1 := by
      rw [← circleAverage_fun_add
        (ContinuousOn.circleIntegrable zero_le_one (by simpa using hQcont))
        (ContinuousOn.circleIntegrable zero_le_one (by simpa using hEcont))]
      apply circleAverage_congr_sphere
      intro z hz
      rw [abs_one] at hz
      simp only
      rw [hgQ, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hQne _ (hnormrz z hz)))
        (by simp [Complex.exp_ne_zero])]
    have hexpavg : circleAverage (fun z : ℂ => Real.log ‖Complex.exp (h ((r : ℂ) * z))‖) 0 1 =
        Real.log E := by
      have han : AnalyticOnNhd ℂ (fun z : ℂ => Complex.exp (h ((r : ℂ) * z)))
          (closedBall 0 |1|) :=
        fun z _ => ((hh.comp (differentiable_const _ |>.mul differentiable_id)).cexp).analyticAt z
      rw [han.circleAverage_log_norm_of_ne_zero (fun u _ => Complex.exp_ne_zero _)]
      simp [E]
    have hQle : ∀ w : ℂ, ‖w‖ = r → ‖Q.eval w‖ ≤ B * r ^ N := by
      intro w hw
      rw [eval_eq_sum_range]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow, hw]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact pow_le_pow_right₀ hr1 (by simp at hi; omega)
    have hQbound : ∀ z ∈ sphere (0:ℂ) |1|,
        Real.log ‖Q.eval ((r : ℂ) * z)‖ ≤ Real.log (B * r ^ N) := by
      intro z hz
      rw [abs_one] at hz
      have hw := hnormrz z hz
      exact Real.log_le_log (norm_pos_iff.mpr (hQne _ hw)) (hQle _ hw)
    have hQavg : circleAverage (fun z : ℂ => Real.log ‖Q.eval ((r : ℂ) * z)‖) 0 1 ≤
        Real.log (B * r ^ N) :=
      circleAverage_mono_on_of_le_circle
        (ContinuousOn.circleIntegrable zero_le_one (by simpa using hQcont)) hQbound
    have hBpos : 0 < B := by
      have hw := hnormrz 1 (by simp)
      have h1 : 0 < ‖Q.eval ((r : ℂ) * 1)‖ := norm_pos_iff.mpr (hQne _ hw)
      have h2 := hQle _ hw
      have : 0 < B * r ^ N := by linarith
      exact pos_of_mul_pos_left this (by positivity)
    have hlogB : Real.log (B * r ^ N) = Real.log B + N * Real.log r := by
      rw [Real.log_mul hBpos.ne' (by positivity), Real.log_pow]
    rw [hlogL] at hlac
    linarith
  -- contradiction for a large admissible radius
  set D := Real.log 2 + Real.log B + Real.log E - Real.log ‖a s‖ with hD
  obtain ⟨r, hrsum, hrbig⟩ := ((hgap ε hεpos).and_eventually
    (eventually_ge_atTop (max (max R0 R3) (max L (Real.exp (2 * |D| + 1)))))).exists
  have hrR0 : R0 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrbig
  have hrR3 : R3 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hrbig
  have hrL : L ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hrbig
  have hrexp : Real.exp (2 * |D| + 1) ≤ r :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hrbig
  have hr0 : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hrexp
  have hlogr : 2 * |D| + 1 ≤ Real.log r := (Real.le_log_iff_exp_le hr0).mpr hrexp
  have hk := key r hrR0 hrR3 hrL hrsum
  have hlr0 : 0 ≤ Real.log r := by linarith [abs_nonneg D]
  have hnsR : ((N : ℝ) + 1) * Real.log r ≤ n s * Real.log r := by
    apply mul_le_mul_of_nonneg_right _ hlr0
    exact_mod_cast hns
  have hbe : β * (ε * Real.log r) ≤ 1 / 2 * Real.log r := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hβε hlr0
  have hDle : D ≤ |D| := le_abs_self D
  rw [hD] at hDle
  nlinarith

end GrowthGap

/-- **`growth_gap_case`.** Let `f(z) = ∑ aₖ z^{nₖ}` everywhere, with `n` strictly increasing
and all `aₖ ≠ 0`. Write `M(r)` for the maximum modulus of `f` on `|z| = r` and `K(r)` for the
least `K` with `4^{n_K} ≥ M(4r)^4`. If for every `ε > 0` there are arbitrarily large `r` with
`∑_{j < K(r)} 1/n_j ≤ ε log r`, then `f` takes every value infinitely often. -/
theorem growth_gap_case {f : ℂ → ℂ} {n : ℕ → ℕ} {a : ℕ → ℂ} :
    StrictMono n → (∀ k, a k ≠ 0) → (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
      (∀ ε > 0, ∃ᶠ r in atTop,
        ∑ j ∈ Finset.range (sInf {K : ℕ | sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * r)) ^ 4 ≤
          (4 : ℝ) ^ n K}), (n j : ℝ)⁻¹ ≤ ε * Real.log r) →
      ∀ c, {x | f x = c}.Infinite :=
  fun hn ha hf hgap => GrowthGap.growth_gap_main hn ha hf hgap

/-Two unconditional cases of Erdős 517 obtained from the criterion -/

namespace R2Glue

/-- **Fejér gaps** (`∑ 1/n_k < ∞`), any order of growth: every value is taken infinitely often.
This is Biernacki's theorem; here it is a corollary of `GrowthGap.growth_gap_main`. -/
theorem fejer_gaps_case {f : ℂ → ℂ} {n : ℕ → ℕ} {a : ℕ → ℂ} (hn : HasFejerGaps n)
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) :
    ∀ c, {x | f x = c}.Infinite := by
  obtain ⟨hmono, hsum⟩ := hn
  apply GrowthGap.growth_gap_main hmono ha hf
  intro ε hε
  apply Eventually.frequently
  have hT : Tendsto (fun r : ℝ => ε * Real.log r) atTop atTop :=
    Tendsto.const_mul_atTop hε Real.tendsto_log_atTop
  filter_upwards [hT.eventually_ge_atTop (∑' j, (n j : ℝ)⁻¹)] with r hr
  exact le_trans (hsum.sum_le_tsum _ (fun j _ => by positivity)) hr

/-- **Fabry gaps and finite lower order.** If `n_k / k → ∞` and there is an exponent `A` with
`max_{|z| = r} |f z| ≤ exp (r ^ A)` for arbitrarily large `r`, then `f` takes every value
infinitely often. This case is KNOWN: Pólya [Po29] for finite order, and it also follows from
Sons [So70] and Hayman [Ha72] minimum-modulus theorems for finite lower order. Only the Lean proof
below (via the growth-gap criterion) is new; the statement claims no novelty. -/
theorem finite_lower_order_case {f : ℂ → ℂ} {n : ℕ → ℕ} {a : ℕ → ℂ} (hn : HasFabryGaps n)
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hgrow : ∃ A : ℝ, ∃ᶠ r in atTop, ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ Real.exp (r ^ A)) :
    ∀ c, {x | f x = c}.Infinite := by
  have hmono : StrictMono n := hn.1
  obtain ⟨A0, hA0⟩ := hgrow
  set A : ℝ := max A0 1 with hAdef
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA0A : A0 ≤ A := le_max_left _ _
  apply GrowthGap.growth_gap_main hmono ha hf
  intro ε hε
  set δ : ℝ := ε / (2 * A) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨K0, hK0⟩ := fabry_recip_small hn δ hδ
  set c0 : ℝ := 1 + δ * (Real.log (6 + K0) + A * Real.log 4) with hc0
  rw [Filter.frequently_atTop]
  intro R0
  obtain ⟨r, hrge, hrbound⟩ :=
    Filter.frequently_atTop.mp hA0 (4 * max R0 (max 1 (Real.exp (2 * c0 / ε))))
  set ρ : ℝ := r / 4 with hρdef
  have h4 : 4 * ρ = r := by rw [hρdef]; ring
  have hρge : max R0 (max 1 (Real.exp (2 * c0 / ε))) ≤ ρ := by rw [hρdef]; linarith
  have hρR0 : R0 ≤ ρ := le_trans (le_max_left _ _) hρge
  have hρ1 : 1 ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hρge
  have hρexp : Real.exp (2 * c0 / ε) ≤ ρ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hρge
  have hρ0 : 0 < ρ := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hlogρ : 2 * c0 / ε ≤ Real.log ρ := (Real.le_log_iff_exp_le hρ0).mpr hρexp
  refine ⟨ρ, hρR0, ?_⟩
  -- the comparison index
  have hrA1 : 1 ≤ r ^ A := Real.one_le_rpow hr1 (by linarith)
  set Kc : ℕ := ⌈4 * r ^ A⌉₊ + K0 + 1 with hKc
  have hK0R : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg K0
  have hKc_ge : 4 * r ^ A ≤ (Kc : ℝ) := by
    have := Nat.le_ceil (4 * r ^ A)
    rw [hKc]; push_cast; linarith
  have hKc_le : (Kc : ℝ) ≤ (6 + K0) * r ^ A := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 4 * r ^ A by positivity)
    rw [hKc]; push_cast
    nlinarith
  have hKcpos : (0:ℝ) < Kc := by linarith
  -- maximum modulus bound on the circle of radius `r = 4ρ`
  have hfc : Continuous f := (FejerCase.diff_f hmono hf).continuous
  have hrnorm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hMle : sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) r) ≤ Real.exp (r ^ A) := by
    apply csSup_le
    · exact ⟨‖f (r : ℂ)‖, (r : ℂ), by simpa using hrnorm, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hz' : ‖z‖ = r := by simpa using hz
      exact le_trans (hrbound z hz')
        (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hr1 hA0A))
  have hM0 : 0 ≤ sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) r) :=
    le_trans (norm_nonneg (f (r : ℂ))) (GrowthGap.le_maxMod hfc hrnorm)
  have hmem : sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * ρ)) ^ 4 ≤ (4 : ℝ) ^ n Kc := by
    rw [h4]
    calc sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) r) ^ 4
        ≤ Real.exp (r ^ A) ^ 4 := pow_le_pow_left₀ hM0 hMle 4
      _ = Real.exp (4 * r ^ A) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (Kc : ℝ) := Real.exp_le_exp.mpr hKc_ge
      _ = Real.exp 1 ^ Kc := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ Kc :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) Kc
      _ ≤ (4 : ℝ) ^ n Kc := pow_le_pow_right₀ (by norm_num) (hmono.id_le Kc)
  have hKle : sInf {K : ℕ | sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) (4 * ρ)) ^ 4 ≤
      (4 : ℝ) ^ n K} ≤ Kc := Nat.sInf_le hmem
  have hK0le : K0 ≤ Kc := by rw [hKc]; omega
  have hKc1 : 0 < Kc := by rw [hKc]; omega
  have hsum1 : ∑ j ∈ Finset.range Kc, (n j : ℝ)⁻¹ =
      (n 0 : ℝ)⁻¹ + ∑ j ∈ Finset.Ico 1 Kc, (n j : ℝ)⁻¹ := by
    have := Finset.sum_eq_sum_Ico_succ_bot hKc1 (fun j => (n j : ℝ)⁻¹)
    rw [Finset.range_eq_Ico]; exact this
  have hn0 : (n 0 : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one (n 0)
  have hIco : ∑ j ∈ Finset.Ico 1 Kc, (n j : ℝ)⁻¹ ≤ δ * Real.log Kc := hK0 Kc hK0le
  have hlogKc : Real.log Kc ≤ Real.log (6 + K0) + A * (Real.log 4 + Real.log ρ) := by
    have h6 : (0:ℝ) < 6 + K0 := by linarith
    have hrApos : (0:ℝ) < r ^ A := Real.rpow_pos_of_pos hr0 A
    have hlogr : Real.log r = Real.log 4 + Real.log ρ := by
      rw [← h4, Real.log_mul (by norm_num) hρ0.ne']
    calc Real.log Kc ≤ Real.log ((6 + K0) * r ^ A) := Real.log_le_log hKcpos hKc_le
      _ = Real.log (6 + K0) + A * Real.log r := by
          rw [Real.log_mul h6.ne' hrApos.ne', Real.log_rpow hr0]
      _ = Real.log (6 + K0) + A * (Real.log 4 + Real.log ρ) := by rw [hlogr]
  have hA0' : (0:ℝ) < A := by linarith
  have hδA : δ * A = ε / 2 := by rw [hδdef]; field_simp
  have hc0le : c0 ≤ ε / 2 * Real.log ρ := by
    have h := mul_le_mul_of_nonneg_left hlogρ (by positivity : (0:ℝ) ≤ ε / 2)
    have e : ε / 2 * (2 * c0 / ε) = c0 := by field_simp
    linarith
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKle)
    (fun j _ _ => by positivity)) ?_
  calc ∑ j ∈ Finset.range Kc, (n j : ℝ)⁻¹ ≤ 1 + δ * Real.log Kc := by rw [hsum1]; linarith
    _ ≤ 1 + δ * (Real.log (6 + K0) + A * (Real.log 4 + Real.log ρ)) := by
        have := mul_le_mul_of_nonneg_left hlogKc hδ.le; linarith
    _ = c0 + δ * A * Real.log ρ := by rw [hc0]; ring
    _ = c0 + ε / 2 * Real.log ρ := by rw [hδA]
    _ ≤ ε * Real.log ρ := by linarith

end R2Glue

namespace OMA.R_Erdos517_erdos_517_R2

/-- **H1 (no omitted value; Fejér-type statement).** Let `f(z) = ∑ aₖ z^{nₖ}` be an everywhere
convergent Fabry-gap series with all `aₖ ≠ 0`, with `∑ 1/nₖ = ∞` and of infinite lower order
(for every `A`, eventually `max_{|z| = r} |f| > exp (r ^ A)`). Then `f` is surjective. -/
def H1 : Prop :=
  ∀ (f : ℂ → ℂ) (n : ℕ → ℕ) (a : ℕ → ℂ), HasFabryGaps n → (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
    ¬ Summable (fun k => (n k : ℝ)⁻¹) →
    (∀ A : ℝ, ∀ᶠ r in Filter.atTop, ∃ z : ℂ, ‖z‖ = r ∧ Real.exp (r ^ A) < ‖f z‖) →
    ∀ c : ℂ, ∃ x, f x = c

/-- **H2 (from once to infinitely often; Biernacki-type statement).** For the same class of
series (Fabry gaps, `∑ 1/nₖ = ∞`, infinite lower order): a value that is taken at least once
is taken infinitely often. -/
def H2 : Prop :=
  ∀ (f : ℂ → ℂ) (n : ℕ → ℕ) (a : ℕ → ℂ), HasFabryGaps n → (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
    ¬ Summable (fun k => (n k : ℝ)⁻¹) →
    (∀ A : ℝ, ∀ᶠ r in Filter.atTop, ∃ z : ℂ, ‖z‖ = r ∧ Real.exp (r ^ A) < ‖f z‖) →
    ∀ c x₀ : ℂ, f x₀ = c → {x | f x = c}.Infinite

theorem main : H1 → H2 → type_of% @Erdos517.erdos_517 := by
  intro h1 h2 f n hn a ha hf c
  -- Case 1 (proved above): Fejér gaps.
  by_cases hfej : Summable (fun k => (n k : ℝ)⁻¹)
  · exact R2Glue.fejer_gaps_case ⟨hn.1, hfej⟩ ha hf c
  -- Case 2 (proved above): finite lower order.
  by_cases hgrow : ∃ A : ℝ, ∃ᶠ r in Filter.atTop, ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ Real.exp (r ^ A)
  · exact R2Glue.finite_lower_order_case hn ha hf hgrow c
  -- Remaining case: divergent reciprocal sum and infinite lower order.
  have hinf : ∀ A : ℝ, ∀ᶠ r in Filter.atTop, ∃ z : ℂ, ‖z‖ = r ∧ Real.exp (r ^ A) < ‖f z‖ := by
    intro A
    by_contra hcon
    apply hgrow
    refine ⟨A, ?_⟩
    rw [Filter.not_eventually] at hcon
    refine hcon.mono (fun r hr z hz => ?_)
    by_contra hlt
    exact hr ⟨z, hz, not_le.mp hlt⟩
  obtain ⟨x₀, hx₀⟩ := h1 f n a hn ha hf hfej hinf c
  exact h2 f n a hn ha hf hfej hinf c x₀ hx₀

end OMA.R_Erdos517_erdos_517_R2
