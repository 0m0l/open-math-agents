import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R3
import Mathlib

/-!
# A one-sided root test for scaled Jensen polynomials

Expand the completed function about the critical midpoint. For degree N
the kth Taylor term acquires the weight (N)_k / N^k, with falling factorial
in the numerator. The weights lie in [0,1] and approach one termwise.

It suffices that for each positive tolerance arbitrarily large degrees
have all roots to the left of that tolerance in the translated coordinate.
Indeed the product of distances to these roots increases to the right on
each horizontal ray beyond the tolerance. This comparison passes to the
limit even if the leading coefficients tend to zero. An interior zero
would force a segment of zeros. The boundary point of a tangent disk is
handled separately by isolation.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3_H2_R4

open Complex Metric NumberField NumberField.InfinitePlace Filter Topology Finset

private lemma weight_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ∏ i ∈ range k, (1 - (i : ℝ) / n)) atTop (𝓝 1) := by
  have h : ∀ i ∈ range k, Tendsto (fun n : ℕ => 1 - (i : ℝ) / n) atTop (𝓝 1) := by
    intro i _
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_natCast_atTop_atTop.const_div_atTop (i : ℝ))
  simpa using tendsto_finsetProd (range k) h

private lemma weight_bound {n k : ℕ} (hk : k ≤ n) :
    |∏ i ∈ range k, (1 - (i : ℝ) / n)| ≤ 1 := by
  have h : ∀ i ∈ range k, 0 ≤ 1 - (i : ℝ) / n := by
    intro i hi
    have hi' : (i : ℝ) < n := by exact_mod_cast (mem_range.mp hi).trans_le hk
    exact sub_nonneg.mpr ((div_le_one (lt_of_le_of_lt (by positivity) hi')).mpr hi'.le)
  rw [abs_of_nonneg (prod_nonneg h)]
  exact prod_le_one h fun i _ => sub_le_self _ (by positivity)

private lemma limit_sum (g : ℕ → ℂ) (hg : Summable g) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+1),
      (↑(∏ i ∈ range k, (1 - (i : ℝ) / n)) : ℂ) * g k) atTop (𝓝 (∑' k, g k)) := by
  let u := fun n k : ℕ => if k ∈ range (n+1) then
    (↑(∏ i ∈ range k, (1 - (i : ℝ) / n)) : ℂ) * g k else 0
  have hu : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (g k)) := by
    intro k
    have h := ((Complex.continuous_ofReal.tendsto _).comp (weight_limit k)).mul_const (g k)
    simp only [Function.comp_def, ofReal_one, one_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (if_pos (mem_range.mpr (Nat.lt_succ_of_le hn))).symm
  have hb : ∀ᶠ n in atTop, ∀ k, ‖u n k‖ ≤ ‖g k‖ := by
    filter_upwards with n k
    unfold u
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (weight_bound (Nat.le_of_lt_succ (mem_range.mp h)))
    · simp
  have hlim := tendsto_tsum_of_dominated_convergence hg.norm hu hb
  apply hlim.congr'
  filter_upwards with n
  rw [tsum_eq_sum (s := range (n+1)) (fun k hk => by simp only [u, if_neg hk])]
  exact sum_congr rfl fun k hk => if_pos hk

private lemma ordered_factors {w z : ℂ} (hi : w.im = z.im) (hr : w.re ≤ z.re)
    (d : ℕ) (v : Fin d → ℂ) (hv : ∀ i, (v i).re ≤ w.re) (c : ℂ) :
    ‖c * ∏ i, (w - v i)‖ ≤ ‖c * ∏ i, (z - v i)‖ := by
  rw [norm_mul, norm_mul, norm_prod, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  have hs : ‖w - v i‖ ^ 2 ≤ ‖z - v i‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, hi]
    have h := hv i
    gcongr
    linarith
  nlinarith [norm_nonneg (w - v i), norm_nonneg (z - v i)]

private lemma compare_limit (P : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hp : ∀ w, Tendsto (fun n => P n w) atTop (𝓝 (f w)))
    (ht : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n ≥ M, ∃ (d : ℕ) (c : ℂ) (v : Fin d → ℂ),
      (∀ i, (v i).re ≤ ε) ∧ ∀ w, P n w = c * ∏ i, (w - v i))
    {w z : ℂ} (hw : 0 < w.re) (hi : w.im = z.im) (hr : w.re ≤ z.re) :
    ‖f w‖ ≤ ‖f z‖ := by
  by_contra! h
  have hev : ∀ᶠ n in atTop, ‖P n z‖ < ‖P n w‖ := by
    filter_upwards [((hp w).norm.sub (hp z).norm).eventually
      (Ioi_mem_nhds (sub_pos.mpr h))] with n hn
    exact sub_pos.mp hn
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn, d, c, v, hv, he⟩ := ht w.re hw M
  have hlt := hM n hn
  rw [he, he] at hlt
  exact hlt.not_ge (ordered_factors hi hr d v hv c)

private lemma isolation {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f 2 ≠ 0) (t : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ball t δ ∩ {t}ᶜ ⊆ {z | f z ≠ 0} := by
  have hev : ∀ᶠ z in 𝓝[≠] t, f z ≠ 0 := by
    rcases (hf.analyticAt t).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have han : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
      have hall : Set.EqOn f (fun _ => 0) Set.univ :=
        han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
          isPreconnected_univ (Set.mem_univ t) (h.filter_mono nhdsWithin_le_nhds).frequently
      exact (hne (hall (Set.mem_univ 2))).elim
    · exact h
  obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  exact ⟨δ, hd, hsub⟩

private lemma tangent_height {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hone : f 2 ≠ 0)
    (a b : ℚ) (hab : a < b) :
    ∃ q : ℚ, a < q ∧ q < b ∧ f (1 / 2 + I * (q : ℝ)) ≠ 0 := by
  let t : ℂ := 1 / 2 + I * (a : ℝ)
  obtain ⟨δ, hd, hsub⟩ := isolation hf hone t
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

private lemma right_nonzero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : f 2 ≠ 0)
    (mono : ∀ w z : ℂ, 0 < w.re → w.im = z.im → w.re ≤ z.re →
      ‖f (w + 1/2)‖ ≤ ‖f (z + 1/2)‖)
    (s : ℂ) (hs : 1/2 < s.re) : f s ≠ 0 := by
  obtain ⟨δ, hd, hsub⟩ := isolation hf hne s
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hd (sub_pos.mpr hs))
  obtain ⟨htd, htr⟩ := lt_min_iff.mp ht'
  have he : dist (s - ↑t) s = t := by
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
  have hn : f (s - ↑t) ≠ 0 :=
    hsub ⟨mem_ball.mpr (he.trans_lt htd), dist_pos.mp (he.symm ▸ ht : 0 < dist (s - ↑t) s)⟩
  have h := mono (s - ↑t - 1/2) (s - 1/2) (by simp; linarith) (by simp) (by simp; linarith)
  rw [sub_add_cancel, sub_add_cancel] at h
  exact norm_pos_iff.mp ((norm_pos_iff.mpr hn).trans_le h)

/-- Entire continuation of the germ and nontriviality at its center. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f =ᶠ[𝓝 2] G ∧ f 2 ≠ 0

/-- One-sided root bounds at unbounded orders. The degree may drop and
the exceptional distance to the imaginary axis has no prescribed rate. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    let F : ℂ → ℂ := fun z => ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n ≥ M, ∃ (d : ℕ) (c : ℂ) (v : Fin d → ℂ),
      (∀ i, (v i).re ≤ ε) ∧ ∀ w : ℂ,
        (∑ k ∈ range (n+1), (↑(∏ i ∈ range k, (1 - (i : ℝ) / n)) : ℂ) *
          ((k.factorial : ℂ)⁻¹ * w ^ k * iteratedDeriv k F (1/2))) =
            c * ∏ i, (w - v i)

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3.H2 := by
  intro h1 h2 K _ _ G F a b hab
  obtain ⟨f, hf, he, hn⟩ := h1 K
  have hF : F = f := by
    funext z
    have hz : z ∈ ball (2 : ℂ) (dist z 2 + 1) := mem_ball.mpr (by linarith)
    have ht := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz
    refine HasSum.tsum_eq ?_
    convert ht using 1 <;> try rfl
    funext k
    simp only [smul_eq_mul, he.iteratedDeriv_eq k]
    ring
  have hdiff : Differentiable ℂ F := hF.symm ▸ hf
  have hne : F 2 ≠ 0 := by rw [hF]; exact hn
  let g := fun (w : ℂ) (k : ℕ) => (k.factorial : ℂ)⁻¹ * w ^ k * iteratedDeriv k F (1/2)
  let P := fun (n : ℕ) (w : ℂ) => ∑ k ∈ range (n+1),
    (↑(∏ i ∈ range k, (1 - (i : ℝ) / n)) : ℂ) * g w k
  have hp : ∀ w : ℂ, Tendsto (fun n => P n w) atTop (𝓝 (F (w + 1/2))) := by
    intro w
    have hw : w + 1/2 ∈ ball (1/2 : ℂ) (dist (w + 1/2) (1/2) + 1) :=
      mem_ball.mpr (by linarith)
    have hs : HasSum (g w) (F (w + 1/2)) := by
      simpa only [g, add_sub_cancel_right, smul_eq_mul, mul_assoc] using
        Complex.hasSum_taylorSeries_on_ball hdiff.differentiableOn hw
    rw [← hs.tsum_eq]
    exact limit_sum (g w) hs.summable
  obtain ⟨q, haq, hqb, hq⟩ := tangent_height hdiff hne a b hab
  refine ⟨q, haq, hqb, ?_⟩
  intro z hz
  rcases disk_geometry hz with hr | ht
  · exact right_nonzero hdiff hne
      (fun _ _ => compare_limit P (fun u => F (u + 1/2)) hp (h2 K)) z hr
  · rw [ht]
    exact hq

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3_H2_R4
