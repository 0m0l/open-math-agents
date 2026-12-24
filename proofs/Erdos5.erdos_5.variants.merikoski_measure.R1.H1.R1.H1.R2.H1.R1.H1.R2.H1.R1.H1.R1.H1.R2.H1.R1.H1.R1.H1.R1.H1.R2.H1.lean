import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- Adapted from the merged Landau lemma on radii (3/2, 5/4, 1): we eliminate the additive constant
-- by splitting M = 1 (maximum modulus principle) vs M > 1 (K = log M + n * log 5 > 0), and rescale
-- via u ↦ z0 + (2 / 5 * r) * u so (3/2, 5/4, 1) maps inside (r, r/2, r/4).

namespace OMA.P_Erdos5_merikoski_R2_H1

open Complex Metric

lemma cb_sub {s₀ : ℂ} {a b : ℝ} (h : a < b) : closedBall s₀ a ⊆ ball s₀ b :=
  closedBall_subset_ball h

lemma mem_cb {s₀ z : ℂ} {r : ℝ} : z ∈ closedBall s₀ r ↔ ‖z - s₀‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm]

lemma an_of (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) :
    AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
  (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball

theorem landau_zero_free : ∀ (g : ℂ → ℂ) (s₀ : ℂ) (K : ℝ), 0 < K →
    DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) →
    (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) →
    (∀ z ∈ closedBall s₀ (5 / 4), ‖g z‖ ≤ Real.exp K * ‖g s₀‖) →
    ∀ s ∈ closedBall s₀ 1, (-(deriv g s / g s)).re ≤ 144 * K := by
  intro g s₀ M hM0 hgd hne hbd s hs
  rw [mem_cb] at hs
  have hmemU : ∀ z ∈ ball s₀ (5 / 4), ‖z - s₀‖ < 5 / 4 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have hgU : ∀ z ∈ ball s₀ (5 / 4), g z ≠ 0 := fun z hz => hne z (mem_cb.mpr (hmemU z hz).le)
  have han := an_of g s₀ hgd
  have hsub : ball s₀ (5 / 4) ⊆ ball s₀ (3 / 2) := ball_subset_ball (by norm_num)
  have hgdA : ∀ z ∈ ball s₀ (5 / 4), DifferentiableAt ℂ g z := fun z hz =>
    (han z (hsub hz)).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (5 / 4)) := fun z hz =>
    (((han z (hsub hz)).deriv).differentiableAt.div (hgdA z hz) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ (5 / 4), HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h1 := (hgdA z hz).hasDerivAt
    have h2 := ((hF z hz).neg).cexp
    have h3 := h1.mul h2
    have h4 : HasDerivAt (fun w => g w * Complex.exp (-F w))
        (deriv g z * Complex.exp (-F z) +
          g z * (Complex.exp (-F z) * -(deriv g z / g z))) z :=
      h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => rfl))
    have hv : deriv g z * Complex.exp (-F z) +
        g z * (Complex.exp (-F z) * -(deriv g z / g z)) = 0 := by
      field_simp
      ring
    rw [hv] at h4
    exact h4
  have hs0U : s₀ ∈ ball s₀ (5 / 4) := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ (5 / 4), g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (5 / 4)).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hre : ∀ z ∈ ball s₀ (5 / 4), (F z).re ≤ M := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (mem_cb.mpr (hmemU z hz).le)
    have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_closedBall_self (by norm_num)))
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    have hexp : Real.exp (F z).re ≤ Real.exp M := by nlinarith
    exact Real.exp_le_exp.mp hexp
  have hBC : ∀ z, ‖z - s₀‖ ≤ 9 / 8 → ‖F z‖ ≤ 18 * M := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) (5 / 4), s₀ + w ∈ ball s₀ (5 / 4) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw
      exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 (5 / 4)) := by
      intro w hw
      exact ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 (5 / 4)) {z | z.re ≤ M} := by
      intro w hw
      exact hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball, dist_zero_right]
      linarith
    have h0 : (fun w => F (s₀ + w)) 0 = 0 := by simp [hF0]
    have key := Complex.borelCaratheodory_zero hM0 hhd hmaps (by norm_num) hw h0
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    have ht := norm_nonneg (z - s₀)
    calc ‖F z‖ ≤ 2 * M * ‖z - s₀‖ / (5 / 4 - ‖z - s₀‖) := key
      _ ≤ 18 * M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hM0.le]
  have hsU : closedBall s (1 / 8) ⊆ ball s₀ (5 / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ (5 / 4)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1 / 8)
    (hFd.diffContOnCl_ball hsU) (C := 18 * M) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 9 / 8 := by linarith))
  have hsU' : s ∈ ball s₀ (5 / 4) := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 18 * M / (1 / 8) = 144 * M := by ring
  rw [e6] at hcauchy
  rw [Complex.neg_re]
  linarith [neg_abs_le ((deriv g s / g s).re), Complex.abs_re_le_norm (deriv g s / g s)]

lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma diff_dslope' (f : ℂ → ℂ) (s₀ ρ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hρ : ‖ρ - s₀‖ ≤ 5 / 4) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s₀ (3 / 2)) := by
  have hn : closedBall s₀ (3 / 2) ∈ nhds ρ :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)
  exact (Complex.differentiableOn_dslope hn).mpr hf

lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 5 / 4) :
    ∀ z ∈ closedBall s₀ (3 / 2), ‖dslope f ρ z‖ ≤ (E * 5) * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f s₀ ρ hf hρ2
  have hs₀f := hfg s₀
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hs₀f, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 5 / 4 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 5 / 4 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (3 / 2))
    Metric.isBounded_ball (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    have hw' : w ∈ closedBall s₀ (3 / 2) := sphere_subset_closedBall hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 1 / 4 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ E * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw'
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE, norm_nonneg (dslope f ρ s₀)]
  · rw [closure_ball s₀ (by norm_num)]
    exact hz

lemma ord_ne_top (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) (x : ℂ) (hx : ‖x - s₀‖ ≤ 5 / 4) :
    analyticOrderAt f x ≠ ⊤ := by
  have han := an_of f s₀ hf
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball s₀ (3 / 2)).isPreconnected
    (mem_ball_self (by norm_num)) (by rw [mem_ball, dist_eq_norm]; linarith) h0

lemma zeros_finite (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ (5 / 4)) := isCompact_closedBall s₀ _
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0} ⊆ Metric.closedBall s₀ (5 / 4) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz.1
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han := an_of f s₀ hf
  have hxU : x ∈ ball s₀ (3 / 2) := cb_sub (by norm_num) hxK
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ (3 / 2)).isPreconnected
    hxU hfr
  exact hf0 (this (mem_ball_self (by norm_num)))

lemma main_ind (s₀ : ℂ) (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) : ∀ n : ℕ, ∀ f : ℂ → ℂ,
    ∀ E : ℝ, 0 ≤ E →
    DifferentiableOn ℂ f (closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 5 / 4 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 5 / 4) ∧
      (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall s₀ (3 / 2), ‖g z‖ ≤ (E * 5 ^ n) * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f E hE hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 5 / 4 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f s₀ ρ hf hρ2
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ E hE hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 5 / 4 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := by
      intro x
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hanG := an_of (dslope f ρ) s₀ hgd
    have hord : ∀ x ∈ Z, analyticOrderNatAt f x =
        analyticOrderNatAt (fun z => z - ρ) x + analyticOrderNatAt (dslope f ρ) x := by
      intro x hx
      have hxs := hZs x hx
      have h := analyticOrderNatAt_mul (by fun_prop)
        (hanG x (by rw [mem_ball, dist_eq_norm]; linarith)) (hlin_top x)
        (ord_ne_top _ s₀ hgd hg0 x hxs)
      rw [← hfun] at h
      exact h
    have hlin : ∀ x, analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
      intro x
      split_ifs with h
      · subst h; simp [analyticOrderNatAt]
      · simp [analyticOrderNatAt, h]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl hord, Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun x _ => hlin x), Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hL, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) (E * 5) (by positivity) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, hne', ?_⟩
    · intro z
      rw [hfg z, hfg' z]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; exact hρ2
      · exact hL r h
    · have hn' : n = 1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by rw [← hn, hsum]
      intro z hz
      have := hb' z hz
      calc ‖g' z‖ ≤ E * 5 * 5 ^ (∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x) * ‖g' s₀‖ := this
        _ = E * 5 ^ n * ‖g' s₀‖ := by rw [hn', pow_add]; ring
  · simp only [not_exists, not_and] at hex
    refine ⟨[], f, hf, fun z => by simp, fun r hr => by simp at hr,
      fun z hz => hex z (mem_cb.mp hz), ?_⟩
    have : n = 0 := by
      rw [← hn]
      apply Finset.sum_eq_zero
      intro x hx
      have hxs := hZs x hx
      have hfx : f x ≠ 0 := hex x hxs
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hfx)]
    subst this
    simpa using hbd

lemma jensen (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hfs : f s₀ ≠ 0)
    (hb : ∀ w ∈ closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖)
    (Z : Finset ℂ) (hZ : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ Real.log M / Real.log ((7 / 5 : ℝ) / (5 / 4)) := by
  set a : ℂ := (f s₀)⁻¹ with ha
  set g : ℂ → ℂ := fun z => a * f z with hg
  have hfa := an_of f s₀ hf
  have hab : |(7 / 5 : ℝ)| = 7 / 5 := abs_of_pos (by norm_num)
  have hrb : |(5 / 4 : ℝ)| = 5 / 4 := abs_of_pos (by norm_num)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall s₀ |(7 / 5 : ℝ)|) := by
    intro z hz
    rw [hab, Metric.mem_closedBall] at hz
    exact analyticAt_const.mul (hfa z (by rw [Metric.mem_ball]; linarith))
  have hg1 : g s₀ = 1 := inv_mul_cancel₀ hfs
  have hgc : g s₀ ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hgb : ∀ z ∈ Metric.sphere s₀ |(7 / 5 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [hab, mem_sphere_iff_norm] at hz
    have hz3 : z ∈ Metric.closedBall s₀ (3 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]; norm_num
    have h := hb z hz3
    have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs
    simp only [hg, ha, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hpos]
    linarith [mul_comm M ‖f s₀‖]
  have J := hga.sum_divisor_le (r := 5 / 4) (by rw [hrb]; norm_num) (by rw [hrb, hab]; norm_num)
    hM hgc hgb
  rw [hg1, norm_one, div_one, hrb] at J
  set D := MeromorphicOn.divisor g (Metric.closedBall s₀ (5 / 4)) with hD
  have hgaU : AnalyticOnNhd ℂ g (Metric.closedBall s₀ (5 / 4)) :=
    hga.mono (Metric.closedBall_subset_closedBall (by rw [hab]; norm_num))
  have hcount : ∀ u ∈ Z, ((analyticOrderNatAt f u : ℕ) : ℤ) ≤ D u := by
    intro u hu
    have huU : u ∈ Metric.closedBall s₀ (5 / 4) := mem_cb.mpr (hZ u hu)
    have hfu : AnalyticAt ℂ f u := hfa u (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at huU; linarith)
    have hord : analyticOrderAt g u = analyticOrderAt f u := by
      change analyticOrderAt ((fun _ : ℂ => a) • f) u = _
      rw [analyticOrderAt_smul analyticAt_const hfu]
      rw [(analyticAt_const (v := a)).analyticOrderAt_eq_zero.mpr (by simp [ha, hfs]), zero_add]
    have hne : analyticOrderAt g u ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hgaU (convex_closedBall _ _).isPreconnected
        (Metric.mem_closedBall_self (by norm_num)) huU
        (by rw [(hgaU s₀ (Metric.mem_closedBall_self (by norm_num))).analyticOrderAt_eq_zero.mpr hgc];
            exact ENat.zero_ne_top)
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hgaU huU]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hnat : analyticOrderNatAt f u = n := by
      simp only [analyticOrderNatAt]
      rw [← hord, ← hn, ENat.toNat_natCast]
    rw [hnat, ← hn]
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact le_rfl
  have hfin := D.finiteSupport (isCompact_closedBall s₀ (5 / 4))
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgaU u
  have hsum : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℤ) ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum_of_support_subset (s := Z ∪ hfin.toFinset)]
    · push_cast
      refine le_trans (Finset.sum_le_sum hcount) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hnn u)
    · intro u hu
      simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
      exact Or.inr hu
  have hR : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    exact_mod_cast hsum
  exact le_trans hR J

lemma one_div_re_pos {s ρ : ℂ} (h : ρ.re < s.re) : 0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg
  · rw [Complex.sub_re]; linarith
  · exact Complex.normSq_nonneg _

lemma key (g : ℂ → ℂ) (s : ℂ) (hg : DifferentiableAt ℂ g s) (hgs : g s ≠ 0) :
    ∀ L : List ℂ, (∀ ρ ∈ L, ρ.re < s.re) →
      DifferentiableAt ℂ (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s ∧
      (L.map (fun ρ => s - ρ)).prod * g s ≠ 0 ∧
      (-(deriv (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s /
          ((L.map (fun ρ => s - ρ)).prod * g s))).re ≤ (-(deriv g s / g s)).re := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact ⟨hg, hgs, le_rfl⟩
  | cons ρ L ih =>
    intro h
    have hρ : ρ.re < s.re := h ρ List.mem_cons_self
    obtain ⟨hd, hne, hle⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    set F : ℂ → ℂ := fun z => (L.map (fun ρ => z - ρ)).prod * g z with hF
    have hfun : (fun z => ((ρ :: L).map (fun ρ => z - ρ)).prod * g z) =
        fun z => (z - ρ) * F z := by
      funext z
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    have hval : ((ρ :: L).map (fun ρ => s - ρ)).prod * g s = (s - ρ) * F s := by
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    rw [hfun, hval]
    have hsρ : s - ρ ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.zero_re] at this
      linarith
    have hFs : F s ≠ 0 := hne
    have hD : HasDerivAt (fun z => (z - ρ) * F z) (1 * F s + (s - ρ) * deriv F s) s := by
      have := ((hasDerivAt_id s).sub_const ρ).mul hd.hasDerivAt
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by
        simp only [Pi.mul_apply, id]))
    refine ⟨hD.differentiableAt, mul_ne_zero hsρ hFs, ?_⟩
    rw [hD.deriv]
    have hsplit : (1 * F s + (s - ρ) * deriv F s) / ((s - ρ) * F s) =
        1 / (s - ρ) + deriv F s / F s := by
      field_simp
    rw [hsplit]
    have h1 := one_div_re_pos hρ
    have hle' : (-(deriv F s / F s)).re ≤ (-(deriv g s / g s)).re := hle
    simp only [neg_add, Complex.add_re, Complex.neg_re] at hle' ⊢
    linarith

theorem landau_unit (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 < M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hf0 : f s₀ ≠ 0)
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ M * ‖f s₀‖)
    (z : ℂ) (hz : z ∈ closedBall s₀ 1)
    (hleft : ∀ ρ ∈ closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re) :
    -(logDeriv f z).re ≤ (144 * (1 + Real.log 5 / Real.log ((7 / 5 : ℝ) / (5 / 4)))) * Real.log M := by
  have hc0 : 0 < Real.log ((7 / 5 : ℝ) / (5 / 4)) := Real.log_pos (by norm_num)
  set c0 := Real.log ((7 / 5 : ℝ) / (5 / 4)) with hc0def
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlM : 0 < Real.log M := Real.log_pos hM
  have hz54 : ‖z - s₀‖ ≤ 5 / 4 := by have := mem_cb.mp hz; linarith
  have hfz : f z ≠ 0 := by
    intro h0
    have := hleft z (mem_cb.mpr hz54) h0
    exact lt_irrefl _ this
  have hfin := zeros_finite f s₀ hf hf0
  have hZs : ∀ x ∈ hfin.toFinset, ‖x - s₀‖ ≤ 5 / 4 := fun x hx =>
    (hfin.mem_toFinset.mp hx).1
  obtain ⟨L, g, hg, hfg, hL2, hgne, hgb⟩ := main_ind s₀ hfin.toFinset hZs _ f M (by linarith) hf hf0
    hbd (fun z hz h0 => hfin.mem_toFinset.mpr ⟨hz, h0⟩) rfl
  set n := ∑ x ∈ hfin.toFinset, analyticOrderNatAt f x with hn
  have hJ := jensen f s₀ M hM.le hf hf0 hbd hfin.toFinset hZs
  rw [← hn] at hJ
  have hfeq : f = fun z => (L.map (fun ρ => z - ρ)).prod * g z := funext hfg
  have hzero : ∀ ρ ∈ L, f ρ = 0 := by
    intro ρ hρ
    rw [hfg]
    apply mul_eq_zero_of_left
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨ρ, hρ, sub_self ρ⟩
  have hre : ∀ ρ ∈ L, ρ.re < z.re := fun ρ hρ => hleft ρ (mem_cb.mpr (hL2 ρ hρ)) (hzero ρ hρ)
  have hgs : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg, h, mul_zero]
  have hgz : DifferentiableAt ℂ g z :=
    hg.differentiableAt (closedBall_mem_nhds_of_mem (cb_sub (by norm_num) (mem_cb.mpr hz54)))
  obtain ⟨-, -, hle⟩ := key g z hgz hgs L hre
  set K := Real.log M + (n : ℝ) * Real.log 5 with hK
  have hK0 : 0 < K := by positivity
  have hEK : M * 5 ^ n ≤ Real.exp K := by
    rw [hK, Real.exp_add, Real.exp_log (by linarith)]
    have h5 : Real.exp ((n : ℝ) * Real.log 5) = 5 ^ n := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [h5]
  have hgb' : ∀ w ∈ closedBall s₀ (5 / 4), ‖g w‖ ≤ Real.exp K * ‖g s₀‖ := by
    intro w hw
    have := hgb w (closedBall_subset_closedBall (by norm_num) hw)
    exact le_trans this (mul_le_mul_of_nonneg_right hEK (norm_nonneg _))
  have hg' := landau_zero_free g s₀ K hK0 hg hgne hgb' z hz
  have hfin2 : -(logDeriv f z).re ≤ 144 * K := by
    rw [logDeriv_apply, ← Complex.neg_re]
    rw [hfeq]
    exact le_trans hle hg'
  have hn' : (n : ℝ) * Real.log 5 ≤ Real.log M / c0 * Real.log 5 :=
    mul_le_mul_of_nonneg_right hJ hl5.le
  have hdiv : Real.log M / c0 * Real.log 5 = Real.log M * (Real.log 5 / c0) := by ring
  calc -(logDeriv f z).re ≤ 144 * K := hfin2
    _ = 144 * (Real.log M + (n : ℝ) * Real.log 5) := by rw [hK]
    _ ≤ 144 * (Real.log M + Real.log M * (Real.log 5 / c0)) := by nlinarith
    _ = (144 * (1 + Real.log 5 / c0)) * Real.log M := by ring

theorem landau_rescaled :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  have hc0 : 0 < Real.log ((7 / 5 : ℝ) / (5 / 4)) := Real.log_pos (by norm_num)
  set c0 := Real.log ((7 / 5 : ℝ) / (5 / 4))
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨360 * (1 + Real.log 5 / c0), by positivity, ?_⟩
  intro f hf z0 r M hr hf0 hbd z hz hleft
  have hM1 : 1 ≤ M := by
    have h0 := hbd z0 (mem_closedBall_self hr.le)
    have hpos : 0 < ‖f z0‖ := norm_pos_iff.mpr hf0
    nlinarith
  rcases eq_or_lt_of_le hM1 with rfl | hMgt
  · have hmax : IsMaxOn (norm ∘ f) (ball z0 r) z0 := by
      intro w hw
      have := hbd w (ball_subset_closedBall hw)
      simpa using this
    have hconst : Set.EqOn f (fun _ => f z0) (ball z0 r) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball z0 r).isPreconnected
        isOpen_ball hf.differentiableOn (mem_ball_self hr) hmax
    have hzball : z ∈ ball z0 r := by
      rw [mem_ball]
      have := mem_closedBall.mp hz
      linarith
    have hderiv0 : deriv f z = 0 := by
      have hev : f =ᶠ[nhds z] (fun _ => f z0) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzball) hconst
      rw [hev.deriv_eq, deriv_const]
    simp [logDeriv_apply, hderiv0]
  · set s : ℝ := (2 / 5 : ℝ) * r with hs_def
    have hs_pos : 0 < s := by positivity
    let g : ℂ → ℂ := fun u => f (z0 + (s : ℂ) * u)
    have hg_diff : Differentiable ℂ g := by
      intro u
      exact (hf _).comp u ((differentiableAt_const z0).add ((differentiableAt_const (s : ℂ)).mul differentiableAt_id))
    have hg0 : g 0 ≠ 0 := by simpa [g] using hf0
    have hgbd : ∀ u ∈ closedBall (0 : ℂ) (3 / 2), ‖g u‖ ≤ M * ‖g 0‖ := by
      intro u hu
      have hu' : ‖u‖ ≤ 3 / 2 := by simpa [mem_cb] using hu
      have hmem : z0 + (s : ℂ) * u ∈ closedBall z0 r := by
        rw [mem_cb, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        rw [hs_def]
        nlinarith
      simpa [g] using hbd _ hmem
    set w : ℂ := (z - z0) / (s : ℂ) with hw_def
    have hzw : z0 + (s : ℂ) * w = z := by
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      rw [hw_def]
      field_simp [hsne]
      ring
    have hw_mem : w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_cb, sub_zero, hw_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      rw [div_le_one hs_pos, hs_def]
      have := mem_cb.mp hz
      linarith
    have hw_left : ∀ ρ ∈ closedBall (0 : ℂ) (5 / 4), g ρ = 0 → ρ.re < w.re := by
      intro ρ hρ hgρ
      have hρ' : ‖ρ‖ ≤ 5 / 4 := by simpa [mem_cb] using hρ
      have hmem : z0 + (s : ℂ) * ρ ∈ closedBall z0 (r / 2) := by
        rw [mem_cb, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        rw [hs_def]
        nlinarith
      have hre := hleft (z0 + (s : ℂ) * ρ) hmem hgρ
      rw [← hzw] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      nlinarith
    have hunit := landau_unit g 0 M hMgt hg_diff.differentiableOn hg0 hgbd w hw_mem hw_left
    have hderiv_g : deriv g w = (s : ℂ) * deriv f z := by
      have h1 : HasDerivAt (fun u : ℂ => z0 + (s : ℂ) * u) (s : ℂ) w := by
        have := ((hasDerivAt_id w).const_mul (s : ℂ)).const_add z0
        simpa using this
      have h2 : HasDerivAt f (deriv f (z0 + (s : ℂ) * w)) (z0 + (s : ℂ) * w) :=
        (hf _).hasDerivAt
      have h3 := h2.comp w h1
      rw [hzw] at h3
      have h4 := h3.deriv
      simpa [g, Function.comp_def, mul_comm] using h4
    have hlog_g : (-(logDeriv g w).re) = s * (-(logDeriv f z).re) := by
      rw [logDeriv_apply, logDeriv_apply, hderiv_g]
      have hgw : g w = f z := by simp [g, hzw]
      rw [hgw, mul_div_assoc]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hlog_g] at hunit
    rw [le_div_iff₀ hr]
    rw [hs_def] at hunit
    change (2 / 5 : ℝ) * r * -(logDeriv f z).re ≤ 144 * (1 + Real.log 5 / c0) * Real.log M at hunit
    linarith

end OMA.P_Erdos5_merikoski_R2_H1

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2.H1 :=
  OMA.P_Erdos5_merikoski_R2_H1.landau_rescaled
