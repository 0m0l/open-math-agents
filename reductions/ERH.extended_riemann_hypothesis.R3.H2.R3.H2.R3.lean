import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R3
import Mathlib

/-!
# Detecting zeros by sampling finite Taylor polynomials

On a compact rectangle strictly to the right of the critical line, sample the
first N Taylor terms on a mesh of spacing 1/N. The weight N/(1+N|P|)^4 is
small enough for a grid of quadratic size when the values stay away from zero.
At a zero of the continuation, even one nearby sample forces the sum to grow
linearly. The Taylor tail estimate uses absolute convergence at twice the radius.
The single point of tangency of each disk is handled by isolated zeros.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3_H2_R3

open Complex Metric NumberField NumberField.InfinitePlace Filter Topology

private lemma expansion {f G : ℂ → ℂ} (hf : Differentiable ℂ f)
    (he : f =ᶠ[𝓝 2] G) (z : ℂ) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n) (f z) := by
  have hz : z ∈ ball (2 : ℂ) (dist z 2 + 1) := mem_ball.mpr (by linarith)
  convert Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz using 1 <;> try rfl
  funext n
  simp only [smul_eq_mul, he.iteratedDeriv_eq n]
  ring

private lemma truncation {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hs : ∀ z : ℂ, HasSum (fun n => c n * (z - 2) ^ n) (f z))
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, ∀ (w : ℂ) (N : ℕ), ‖w - 2‖ ≤ R →
      N * ‖f w - ∑ n ∈ Finset.range N, c n * (w - 2) ^ n‖ ≤ B := by
  let g := fun n : ℕ => ‖c n‖ * (2 * R) ^ n
  have hg : Summable g := by
    have h := (hs (2 + ↑(2 * R))).summable.norm
    simpa [g, norm_mul, norm_pow, abs_of_nonneg hR] using h
  refine ⟨∑' n, g n, ?_⟩
  intro w N hw
  let u := fun n : ℕ => c n * (w - 2) ^ n
  have hu : HasSum u (f w) := hs w
  have ht := hu.summable.sum_add_tsum_nat_add N
  rw [hu.tsum_eq] at ht
  have he : f w - ∑ n ∈ Finset.range N, u n = ∑' i, u (i + N) := by
    rw [← ht, add_sub_cancel_left]
  have hs' := (summable_nat_add_iff N).mpr hu.summable.norm
  have hg' := (summable_nat_add_iff N).mpr hg
  rw [he]
  calc
    _ ≤ (N : ℝ) * ∑' i, ‖u (i + N)‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs') (by positivity)
    _ = ∑' i, (N : ℝ) * ‖u (i + N)‖ := (hs'.tsum_mul_left _).symm
    _ ≤ ∑' i, g (i + N) := by
      apply (hs'.mul_left (N : ℝ)).tsum_le_tsum _ hg'
      intro i
      have hN : (N : ℝ) ≤ 2 ^ (i + N) := by
        exact_mod_cast (show N ≤ 2 ^ (i + N) from
          (Nat.le_add_left N i).trans Nat.lt_two_pow_self.le)
      simp only [u, g, norm_mul, norm_pow, mul_pow]
      calc
        _ ≤ 2 ^ (i + N) * (‖c (i + N)‖ * R ^ (i + N)) := by gcongr
        _ = _ := by ring
    _ ≤ ∑' n, g n := by
      rw [← hg.sum_add_tsum_nat_add N]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by unfold g; positivity)

private lemma round_error (x : ℝ) {N : ℕ} (hN : 0 < (N : ℝ)) :
    |(⌈x * N⌉ : ℝ) / N - x| ≤ 1 / N := by
  rw [div_sub' hN.ne', abs_div, abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  rw [abs_of_nonneg (by linarith [Int.le_ceil (x * N)])]
  linarith [Int.ceil_lt_add_one (x * N)]

private lemma sample {a b : ℝ} {z : ℂ} (ha : a ≤ z.re) (hb : z.re ≤ b)
    (hi : |z.im| ≤ b) (c : ℕ → ℂ) (N : ℕ) (hN : 0 < (N : ℝ))
    (test :
      let grid := (Finset.Icc ⌈a * N⌉ ⌈b * N⌉) ×ˢ (Finset.Icc ⌈-b * N⌉ ⌈b * N⌉)
      let w := fun p : ℤ × ℤ => (↑((p.1 : ℝ) / N) : ℂ) + ↑((p.2 : ℝ) / N) * I
      let P := fun v : ℂ => ∑ n ∈ Finset.range N, c n * (v - 2) ^ n
      (∑ p ∈ grid, (N : ℝ) / (1 + N * ‖P (w p)‖) ^ 4) ≤ 1) :
    ∃ v : ℂ, ‖v - z‖ ≤ 2 / N ∧
      (N : ℝ) ≤ (1 + N * ‖∑ n ∈ Finset.range N, c n * (v - 2) ^ n‖) ^ 4 := by
  let p : ℤ × ℤ := (⌈z.re * N⌉, ⌈z.im * N⌉)
  have hp : p ∈ (Finset.Icc ⌈a * N⌉ ⌈b * N⌉) ×ˢ (Finset.Icc ⌈-b * N⌉ ⌈b * N⌉) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hi
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Int.ceil_mono (by gcongr),
        Int.ceil_mono (by gcongr)⟩,
       Finset.mem_Icc.mpr ⟨Int.ceil_mono (by gcongr),
        Int.ceil_mono (by gcongr)⟩⟩
  refine ⟨(↑((p.1 : ℝ) / N) : ℂ) + ↑((p.2 : ℝ) / N) * I, ?_, ?_⟩
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp [p]
    rw [show (2 : ℝ) / N = 1 / N + 1 / N by ring]
    exact add_le_add (round_error z.re hN) (round_error z.im hN)
  · rw [← div_le_one (by positivity : 0 < (1 + (N : ℝ) *
        ‖∑ n ∈ Finset.range N, c n *
        ((↑((p.1 : ℝ) / N) : ℂ) + ↑((p.2 : ℝ) / N) * I - 2) ^ n‖) ^ 4)]
    exact (Finset.single_le_sum (f := fun q : ℤ × ℤ => (N : ℝ) /
      (1 + N * ‖∑ n ∈ Finset.range N, c n *
        ((↑((q.1 : ℝ) / N) : ℂ) + ↑((q.2 : ℝ) / N) * I - 2) ^ n‖) ^ 4)
        (fun _ _ => by positivity) hp).trans test

private lemma no_zero {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : Differentiable ℂ f)
    (hs : ∀ z : ℂ, HasSum (fun n => c n * (z - 2) ^ n) (f z)) (z : ℂ)
    (hmesh : ∀ M : ℕ, ∃ N ≥ M, ∃ v : ℂ, ‖v - z‖ ≤ 2 / N ∧
      (N : ℝ) ≤ (1 + N * ‖∑ n ∈ Finset.range N, c n * (v - 2) ^ n‖) ^ 4) :
    f z ≠ 0 := by
  intro hz
  obtain ⟨C, hC, hbound⟩ := (hf z).isBigO_sub.exists_pos
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  obtain ⟨B, hB⟩ := truncation hs (‖z - 2‖ + δ) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 / δ) ((1 + (B + C * 2)) ^ 4))
  obtain ⟨N, hN, v, hv, hlarge⟩ := hmesh M
  have hmax := hM.trans_le (Nat.cast_le.mpr hN)
  obtain ⟨hsmall, hbig⟩ := max_lt_iff.mp hmax
  have hn : 0 < (N : ℝ) := lt_trans (by positivity) hsmall
  have hnear : ‖v - z‖ < δ := hv.trans_lt ((div_lt_iff₀ hn).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hsmall))
  have hlocal : ‖f v‖ ≤ C * ‖v - z‖ := by
    simpa only [hz, sub_zero] using hd (y := v) (by rwa [dist_eq_norm])
  have hr : ‖v - 2‖ ≤ ‖z - 2‖ + δ := by
    exact (norm_sub_le_norm_sub_add_norm_sub v z 2).trans (by linarith)
  let P := ∑ n ∈ Finset.range N, c n * (v - 2) ^ n
  have hval : (N : ℝ) * ‖P‖ ≤ B + C * 2 := by
    have htri : ‖P‖ ≤ ‖f v - P‖ + ‖f v‖ := by
      rw [norm_sub_rev]
      simpa using norm_add_le (P - f v) (f v)
    calc
      _ ≤ N * (‖f v - P‖ + ‖f v‖) := mul_le_mul_of_nonneg_left htri hn.le
      _ = N * ‖f v - P‖ + N * ‖f v‖ := mul_add _ _ _
      _ ≤ B + C * 2 := by
        apply add_le_add (hB v N hr)
        calc
          _ ≤ N * (C * ‖v - z‖) := mul_le_mul_of_nonneg_left hlocal hn.le
          _ = C * (‖v - z‖ * N) := by ring
          _ ≤ C * 2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp hv) hC.le
  exact (not_le.mpr hbig) (hlarge.trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hval 1) 4))

private lemma tangent_height {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hone : f 1 ≠ 0)
    (a b : ℚ) (hab : a < b) :
    ∃ q : ℚ, a < q ∧ q < b ∧ f (1 / 2 + I * (q : ℝ)) ≠ 0 := by
  let t : ℂ := 1 / 2 + I * (a : ℝ)
  have hev : ∀ᶠ z in 𝓝[≠] t, f z ≠ 0 := by
    rcases (hf.analyticAt t).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have han : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
      have hall : Set.EqOn f (fun _ => 0) Set.univ :=
        han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
          isPreconnected_univ (Set.mem_univ t) (h.filter_mono nhdsWithin_le_nhds).frequently
      exact (hone (hall (Set.mem_univ 1))).elim
    · exact h
  obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min (show (a : ℝ) < b by exact_mod_cast hab)
    (show (a : ℝ) < a + δ by linarith))
  obtain ⟨hqb, hqd⟩ := lt_min_iff.mp hq'
  refine ⟨q, by exact_mod_cast hq, by exact_mod_cast hqb, ?_⟩
  have he : dist (1 / 2 + I * (q : ℝ)) t = (q : ℝ) - a := by
    rw [dist_eq_norm, show 1 / 2 + I * (q : ℝ) - t = I * ↑((q : ℝ) - a) by
      unfold t; push_cast; ring]
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hq)]
  exact hsub ⟨mem_ball.mpr (by rw [he]; linarith),
    show 1 / 2 + I * (q : ℝ) ≠ t from dist_pos.mp (by rw [he]; linarith)⟩

private lemma disk_geometry {z : ℂ} {q : ℝ}
    (hz : z ∈ closedBall (1 + I * q) (1 / 2 : ℝ)) :
    1 / 2 < z.re ∨ z = 1 / 2 + I * q := by
  have h := mem_closedBall.mp hz
  rw [dist_eq_norm] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hs
  simp at hs
  by_cases h' : 1 / 2 < z.re
  · exact Or.inl h'
  right
  have hr : z.re = 1 / 2 := by nlinarith [sq_nonneg (z.im - q), sq_nonneg (z.re - 1 / 2)]
  have hi : z.im = q := by rw [hr] at hs; nlinarith [sq_nonneg (z.im - q)]
  apply Complex.ext <;> simp [hr, hi]

/-- Entire continuation of the completed germ at two. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f =ᶠ[𝓝 2] G

/-- A regularized inverse fourth moment bound along arbitrarily fine meshes.
Only the derivatives at two through order N-1 occur in each test. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    let c := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2
    ∀ a b : ℝ, 1 / 2 < a → a < b → ∀ M : ℕ, ∃ N ≥ M,
      let grid := (Finset.Icc ⌈a * N⌉ ⌈b * N⌉) ×ˢ (Finset.Icc ⌈-b * N⌉ ⌈b * N⌉)
      let w := fun p : ℤ × ℤ => (↑((p.1 : ℝ) / N) : ℂ) + ↑((p.2 : ℝ) / N) * I
      let P := fun z : ℂ => ∑ n ∈ Finset.range N, c n * (z - 2) ^ n
      (∑ p ∈ grid, (N : ℝ) / (1 + N * ‖P (w p)‖) ^ 4) ≤ 1

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3.H2 := by
  intro cont tests K _ _ G F a b hab
  obtain ⟨f, hf, he⟩ := cont K
  let c := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2
  have hs : ∀ z : ℂ, HasSum (fun n => c n * (z - 2) ^ n) (f z) := expansion hf he
  have hn : ∀ z : ℂ, 1 / 2 < z.re → f z ≠ 0 := by
    intro z hz
    let B := max z.re |z.im| + 1
    have hB : z.re < B := lt_add_of_le_of_pos (le_max_left _ _) one_pos
    have hi : |z.im| < B := lt_add_of_le_of_pos (le_max_right _ _) one_pos
    apply no_zero hf hs z
    intro M
    obtain ⟨N, hN, ht⟩ := tests K z.re B hz hB (M + 1)
    have hn : 0 < N := by omega
    exact ⟨N, by omega, sample le_rfl hB.le hi.le c N (by positivity) ht⟩
  obtain ⟨q, haq, hqb, hq⟩ := tangent_height hf (hn 1 (by norm_num)) a b hab
  refine ⟨q, haq, hqb, ?_⟩
  intro z hz
  have hF : F z = f z := (hs z).tsum_eq
  rw [hF]
  rcases disk_geometry hz with h | h
  · exact hn z h
  · rw [h]
    exact hq

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3_H2_R3
