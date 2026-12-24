import OMAReductions.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H3_R1
import Mathlib

/-!
Ultra-compact proof of the Riemann-von Mangoldt asymptotic N(0, T) = (T / (2π)) log T + O(T),
yielding both distinct_prop_one_hundred.R1.H3 and distinct_prop_lt.R1.H3.
-/

namespace OMA_RvM

open Real MeasureTheory Complex Filter Topology Set ZetaZeros Metric
open scoped BigOperators ComplexConjugate

noncomputable section
abbrev rlog := Real.log
abbrev rZ := riemannZeta
abbrev ordN (f : ℂ → ℂ) (z : ℂ) : ℕ := analyticOrderNatAt f z


/- Section 1: Entire Completed Zeta `Xi`, Symmetries, and `N` Properties -/

def Xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_Xi : Differentiable ℂ Xi :=
  ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

lemma analyticOnNhd_Xi (U : Set ℂ) : AnalyticOnNhd ℂ Xi U :=
  fun z _ => differentiable_Xi.analyticAt z

lemma Xi_one_sub (s : ℂ) : Xi (1 - s) = Xi s := by
  unfold Xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma Xi_eq_completedZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq s, Xi]; field_simp [hs0, sub_ne_zero.mpr hs1]; ring

lemma Xi_eq_zeta {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) :
    Xi s = s * (s - 1) * Gammaℝ s * rZ s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  dsimp [rZ]; rw [Xi_eq_completedZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  field_simp [Gammaℝ_ne_zero_of_re_pos hre]

lemma Xi_ne_zero_of_one_le_re {s : ℂ} (hre : 1 ≤ s.re) : Xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp [Xi]
  · rw [Xi_eq_zeta (by linarith) hs1]
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
      (Gammaℝ_ne_zero_of_re_pos (by linarith))) (riemannZeta_ne_zero_of_one_le_re hre)

lemma Xi_ne_zero_of_re_le_zero {s : ℂ} (hre : s.re ≤ 0) : Xi s ≠ 0 := by
  rw [← Xi_one_sub]; exact Xi_ne_zero_of_one_le_re (by simp; linarith)

lemma Xi_eq_zero_iff (s : ℂ) :
    Xi s = 0 ↔ 0 < s.re ∧ s.re < 1 ∧ rZ s = 0 := by
  constructor
  · intro h0
    have hre0 : 0 < s.re := by by_contra h; exact Xi_ne_zero_of_re_le_zero (not_lt.mp h) h0
    have hre1 : s.re < 1 := by by_contra h; exact Xi_ne_zero_of_one_le_re (not_lt.mp h) h0
    have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre0; exact lt_irrefl 0 hre0
    rw [Xi_eq_zeta hre0 hs1] at h0
    have hpre : s * (s - 1) * Gammaℝ s ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Gammaℝ_ne_zero_of_re_pos hre0)
    exact ⟨hre0, hre1, (mul_eq_zero.mp h0).resolve_left hpre⟩
  · rintro ⟨hre0, hre1, hζ⟩
    rw [Xi_eq_zeta hre0 (fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1), hζ, mul_zero]

lemma analyticOrderAt_Xi_ne_top (z : ℂ) : analyticOrderAt Xi z ≠ ⊤ := by
  intro htop
  have hzero : EqOn Xi 0 univ :=
    (analyticOnNhd_Xi univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.mp htop)
  exact Xi_ne_zero_of_one_le_re (by simp : (1 : ℝ) ≤ (1 : ℂ).re) (hzero (mem_univ 1))

lemma ord_Xi_eq {s : ℂ} (hre0 : 0 < s.re) (hre1 : s.re < 1) :
    ordN Xi s = ordN rZ s := by
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have heq : Xi =ᶠ[𝓝 s] fun z => (z * (z - 1) * Gammaℝ z) * rZ z := by
    filter_upwards [hU.mem_nhds ⟨hre0, hre1⟩] with z hz
    exact Xi_eq_zeta hz.1 (fun h => by rw [h, one_re] at hz; exact lt_irrefl 1 hz.2)
  have hΓ : DifferentiableOn ℂ Gammaℝ {z : ℂ | 0 < z.re} := fun z hz => by
    have hG : DifferentiableAt ℂ Complex.Gamma (z / 2) :=
      Complex.differentiableAt_Gamma _ fun m hm => by
        have := congrArg re hm; simp at this; linarith [show (0 : ℝ) < z.re from hz, Nat.cast_nonneg (α := ℝ) m]
    have hcp : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2)) z :=
      ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (by exact_mod_cast pi_ne_zero)))
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) z :=
      hcp.mul (hG.comp z (differentiableAt_id.div_const 2))
    have heqΓ : Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
      funext Gammaℝ_def
    exact (heqΓ ▸ h1).differentiableWithinAt
  have hfac_an : AnalyticAt ℂ (fun z : ℂ => z * (z - 1) * Gammaℝ z) s :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
      (hΓ.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hre0))
  have hfac_ne : s * (s - 1) * Gammaℝ s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fun h => by rw [h, zero_re] at hre0; exact lt_irrefl 0 hre0)
      (sub_ne_zero.mpr (fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1)))
      (Gammaℝ_ne_zero_of_re_pos hre0)
  have hζ_an : AnalyticAt ℂ rZ s :=
    differentiableOn_riemannZeta.analyticAt
      (isOpen_ne.mem_nhds (fun h => by rw [h, one_re] at hre1; exact lt_irrefl 1 hre1))
  have hord : analyticOrderAt Xi s = analyticOrderAt rZ s := by
    have hmul : analyticOrderAt ((fun z : ℂ => z * (z - 1) * Gammaℝ z) * rZ) s =
        analyticOrderAt (fun z : ℂ => z * (z - 1) * Gammaℝ z) s + analyticOrderAt rZ s :=
      analyticOrderAt_mul hfac_an hζ_an
    rw [analyticOrderAt_congr heq]
    change analyticOrderAt ((fun z : ℂ => z * (z - 1) * Gammaℝ z) * rZ) s = _
    rw [hmul, hfac_an.analyticOrderAt_eq_zero.mpr hfac_ne, zero_add]
  unfold ordN analyticOrderNatAt; rw [hord]

lemma hasDerivAt_conj_conj {g : ℂ → ℂ} {d z₀ : ℂ} (h : HasDerivAt g d (conj z₀)) :
    HasDerivAt (fun z => conj (g (conj z))) (conj d) z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hcont : Tendsto (fun z : ℂ => conj z) (𝓝[≠] z₀) (𝓝[≠] (conj z₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz he => hz (by simpa using congrArg conj he)⟩
  refine (Complex.continuous_conj.continuousAt.tendsto.comp (h.comp hcont)).congr fun z => ?_
  simp [slope_def_field]

lemma Xi_conj (s : ℂ) : Xi (conj s) = conj (Xi s) := by
  let f : ℂ → ℂ := fun z => conj (Xi (conj z))
  have hf_diff : Differentiable ℂ f := fun z =>
    (hasDerivAt_conj_conj (differentiable_Xi (conj z)).hasDerivAt).differentiableAt
  have hreal : ∀ x : ℝ, 2 < x → f (x : ℂ) = Xi (x : ℂ) := fun x hx => by
    have hζ : rZ (x : ℂ) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ) := by
      dsimp [rZ]; rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith), ofReal_tsum]
      refine tsum_congr fun n => ?_
      rw [ofReal_div, ofReal_one, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
    have hΓ : Gammaℝ (x : ℂ) = ((π ^ (-x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) := by
      rw [Gammaℝ_def, ofReal_mul,
        show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
        show -(x : ℂ) / 2 = ((-x / 2 : ℝ) : ℂ) by push_cast; rfl,
        Gamma_ofReal, ofReal_cpow pi_pos.le]
    have hXi_real : Xi (x : ℂ) = (((x * (x - 1) * (π ^ (-x / 2) * Real.Gamma (x / 2)) *
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ)) := by
      rw [Xi_eq_zeta (by simp; linarith) (fun h => by have := congrArg re h; simp at this; linarith), hζ, hΓ]
      push_cast; ring
    dsimp only [f]; rw [conj_ofReal, hXi_real, conj_ofReal]
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ), f z = Xi z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((3 + δ : ℝ) : ℂ), ?_, hreal (3 + δ) (by linarith), ?_⟩
    · rw [mem_ball, dist_eq_norm, show ((3 + δ : ℝ) : ℂ) - 3 = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      linarith [min_le_left (ε / 2) (1 / 2)]
    · intro h; have := congrArg re h; simp at this; linarith
  have heq : EqOn f Xi univ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ => hf_diff.analyticAt z) (analyticOnNhd_Xi univ) isPreconnected_univ (mem_univ 3) hfreq
  simpa [f] using congrArg conj (heq (mem_univ s))

lemma ord_Xi_conj (s : ℂ) :
    ordN Xi (conj s) = ordN Xi s := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_Xi_ne_top s)
  obtain ⟨g, hgan, hgne, hfac⟩ := (differentiable_Xi.analyticAt s).analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨r, hr, hdiff⟩ := Metric.eventually_nhds_iff.mp hgan.eventually_analyticAt
  let g' : ℂ → ℂ := fun z => conj (g (conj z))
  have hg'_an : AnalyticAt ℂ g' (conj s) := by
    refine DifferentiableOn.analyticAt (s := ball (conj s) r) (fun z hz => ?_) (ball_mem_nhds _ hr)
    have hcz : dist (conj z) s < r := by
      rw [mem_ball] at hz; rw [← Complex.dist_conj_conj, conj_conj]; exact hz
    exact (hasDerivAt_conj_conj (hdiff hcz).differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt
  have hfac' : ∀ᶠ z in 𝓝 (conj s), Xi z = (z - conj s) ^ n * g' z := by
    have hcont : Tendsto (fun z : ℂ => conj z) (𝓝 (conj s)) (𝓝 s) := by
      simpa [conj_conj] using (Complex.continuous_conj.continuousAt (x := conj s)).tendsto
    filter_upwards [hcont.eventually hfac] with z hz
    have h2 := congrArg conj hz
    rw [← Xi_conj, conj_conj, smul_eq_mul, map_mul, map_pow, map_sub, conj_conj] at h2
    exact h2
  have hn' := (differentiable_Xi.analyticAt (conj s)).analyticOrderAt_eq_natCast.mpr
    ⟨g', hg'_an, by simp [g', hgne], hfac'⟩
  unfold ordN analyticOrderNatAt; rw [hn', ← hn]

lemma nontrivialZeros_finite (a b : ℝ) : (nontrivialZeros rZ a b).Finite := by
  let R : ℝ := max |a| |b| + 2
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).finite_riemannZeta_zeros.subset fun z hz => ?_
  refine ⟨?_, hz.1⟩
  rw [mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2.1.le⟩
  have him : |z.im| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hz.2.2.2.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hz.2.2.2.2]⟩
  calc ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
    _ ≤ R := by linarith

lemma N_add {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    N rZ 0 b = N rZ 0 a + N rZ a b := by
  unfold N Complex.zeroCountOn
  have hunion : nontrivialZeros rZ 0 b =
      nontrivialZeros rZ 0 a ∪ nontrivialZeros rZ a b := by
    ext z; simp only [nontrivialZeros, mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, hr0, hr1, hi0, hib⟩
      by_cases hia : z.im ≤ a
      · exact Or.inl ⟨h0, hr0, hr1, hi0, hia⟩
      · exact Or.inr ⟨h0, hr0, hr1, not_le.mp hia, hib⟩
    · rintro (⟨h0, hr0, hr1, hi0, hia⟩ | ⟨h0, hr0, hr1, hia, hib⟩)
      · exact ⟨h0, hr0, hr1, hi0, hia.trans hab⟩
      · exact ⟨h0, hr0, hr1, ha.trans_lt hia, hib⟩
  have hdisj : Disjoint (nontrivialZeros rZ 0 a) (nontrivialZeros rZ a b) :=
    disjoint_left.mpr fun z h1 h2 => not_lt_of_ge h1.2.2.2.2 h2.2.2.2.1
  rw [hunion, finsum_mem_union hdisj (nontrivialZeros_finite 0 a) (nontrivialZeros_finite a b)]

lemma N_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    N rZ 0 a ≤ N rZ 0 b := by
  rw [N_add ha hab]; exact Nat.le_add_right _ _

/- Section 2: Abel Summation Bound for `rZ` and `Re(s) = 2` Bounds -/

lemma isPreconnected_rhp_sub_one : IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  let dN : ℂ → ℂ := fun w => ((rexp w.re : ℝ) : ℂ) + (w.im : ℂ) * I
  have hdN_re : ∀ w, (dN w).re = rexp w.re := fun w => by
    simp only [dN, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have hdN_im : ∀ w, (dN w).im = w.im := fun w => by simp [dN]
  have hdN_inj : Function.Injective dN := fun w v h => Complex.ext
    (Real.exp_injective (by have := congrArg re h; rwa [hdN_re, hdN_re] at this))
    (by have := congrArg im h; rwa [hdN_im, hdN_im] at this)
  have hconn : IsConnected (dN ⁻¹' {(1 : ℂ)})ᶜ :=
    ((Set.countable_singleton (1 : ℂ)).preimage hdN_inj).isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])
  have himg : dN '' (dN ⁻¹' {(1 : ℂ)})ᶜ = {s : ℂ | 0 < s.re} \ {(1 : ℂ)} := by
    ext s; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨by rw [Set.mem_ofPred_eq, hdN_re]; exact exp_pos _, hw⟩
    · rintro ⟨hs, hs1⟩
      have heq : dN ((rlog s.re : ℂ) + (s.im : ℂ) * I) = s :=
        Complex.ext (by rw [hdN_re]; simp [exp_log hs]) (by rw [hdN_im]; simp)
      exact ⟨_, by show dN _ ∉ ({(1 : ℂ)} : Set ℂ); rw [heq]; exact hs1, heq⟩
  rw [← himg]
  exact hconn.isPreconnected.image _ (by dsimp [dN]; fun_prop : Continuous dN).continuousOn

lemma measurable_ofReal_cpow (w : ℂ) : Measurable (fun x : ℝ => (x : ℂ) ^ w) :=
  Complex.measurable_ofReal.pow_const w

lemma riemannZeta_eq_abel {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    rZ s = s / (s - 1) -
      s * ∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  let frac (x : ℝ) : ℝ := x - (⌊x⌋ : ℝ)
  have hfm : Measurable frac := measurable_id.sub ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp Int.measurable_floor)
  have hfb : ∀ x, 0 ≤ frac x ∧ frac x ≤ 1 := fun x => ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  let J (z : ℂ) : ℂ := ∫ x in Ioi (1 : ℝ), (frac x : ℂ) * (x : ℂ) ^ (-z - 1)
  let F (z : ℂ) : ℂ := z / (z - 1) - z * J z
  have hJi : ∀ z : ℂ, 0 < z.re → IntegrableOn (fun x : ℝ => (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi 1) := fun z hz =>
    (integrableOn_Ioi_rpow_of_lt (a := -z.re - 1) (by linarith) one_pos).mono'
      ((Complex.measurable_ofReal.comp hfm).mul (measurable_ofReal_cpow _)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
        have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfb x).1, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simpa using mul_le_of_le_one_left (rpow_nonneg hx0.le _) (hfb x).2))
  have hJd : ∀ z₀ : ℂ, 0 < z₀.re → DifferentiableAt ℂ J z₀ := fun z₀ hz₀ => by
    let σ := z₀.re
    have hball : ∀ z ∈ ball z₀ (σ / 2), σ / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < σ / 2 := (abs_re_le_norm (z - z₀) |> fun h => by simpa using h : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.1 h1).1]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1 : ℝ)))
      (F := fun z x => (frac x : ℂ) * (x : ℂ) ^ (-z - 1))
      (F' := fun z x => (frac x : ℂ) * (-(Complex.log (x : ℂ)) * (x : ℂ) ^ (-z - 1)))
      (bound := fun x : ℝ => (4 / σ) * x ^ (-(σ / 4) - 1)) (ball_mem_nhds z₀ (by positivity : (0 : ℝ) < σ / 2))
      (Eventually.of_forall fun _ => ((Complex.measurable_ofReal.comp hfm).mul (measurable_ofReal_cpow _)).aestronglyMeasurable)
      (hJi z₀ hz₀)
      (((Complex.measurable_ofReal.comp hfm).mul ((Complex.measurable_log.comp Complex.measurable_ofReal).neg.mul (measurable_ofReal_cpow _))).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx z hz => by
        have hx1 : 1 < x := hx; have hx0 : 0 < x := by linarith
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfb x).1,
          ← ofReal_log hx0.le, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx1.le),
          Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp only [sub_re, neg_re, one_re]
        have hlog : rlog x ≤ (4 / σ) * x ^ (σ / 4) := by
          have h1 : (σ / 4) * rlog x ≤ rexp ((σ / 4) * rlog x) := (Real.add_one_le_exp _).trans' (by linarith)
          rw [mul_comm (σ / 4), ← rpow_def_of_pos hx0] at h1; rw [div_mul_eq_mul_div, le_div_iff₀ hz₀]; linarith
        have hpow : x ^ (-z.re - 1) ≤ x ^ (-(σ / 2) - 1) := rpow_le_rpow_of_exponent_le hx1.le (by linarith [hball z hz])
        calc frac x * (rlog x * x ^ (-z.re - 1))
            ≤ rlog x * x ^ (-z.re - 1) := mul_le_of_le_one_left (mul_nonneg (log_nonneg hx1.le) (rpow_nonneg hx0.le _)) (hfb x).2
          _ ≤ (4 / σ) * x ^ (σ / 4) * x ^ (-(σ / 2) - 1) := mul_le_mul hlog hpow (rpow_nonneg hx0.le _) (by positivity)
          _ = (4 / σ) * x ^ (-(σ / 4) - 1) := by rw [mul_assoc, ← rpow_add hx0]; congr 2; ring))
      ((integrableOn_Ioi_rpow_of_lt (a := -(σ / 4) - 1) (by linarith) one_pos).const_mul (4 / σ))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx z _ => by
        have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          ((by simpa using (hasDerivAt_id z).neg.sub_const 1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) z).const_cpow
            (Or.inl (ofReal_ne_zero.mpr hx0.ne'))).const_mul (frac x : ℂ)))).2.differentiableAt
  have hFeq : ∀ z : ℂ, 1 < z.re → rZ z = F z := fun z hz => by
    have hz0 : 0 < z.re := by linarith
    have hz_ne0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; linarith
    have hz_ne1 : z - 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    have hc_cp : ∀ (a b : ℝ) (w : ℂ), 0 < a → a ≤ b → ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (uIcc a b) :=
      fun a b w ha hab x hx => by rw [uIcc_of_le hab] at hx; exact (Complex.continuousAt_ofReal_cpow_const x w (Or.inr (by linarith [hx.1]))).continuousWithinAt
    have hd_cp : ∀ (x : ℝ) (w : ℂ), 0 < x → HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x :=
      fun x w hx => by simpa using (Complex.hasStrictDerivAt_cpow_const (x := (x : ℂ)) (c := w) (Or.inl (by simp [hx]))).hasDerivAt.comp_ofReal
    have hstep : ∀ n : ℕ, 1 ≤ n → z * (∫ x in (n : ℝ)..((n : ℝ) + 1), (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) =
        (∫ x in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (-z)) - ((n : ℂ) + 1) ^ (-z) := fun n hn => by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hcg : ∫ x in (n : ℝ)..((n : ℝ) + 1), (frac x : ℂ) * (x : ℂ) ^ (-z - 1) =
          ∫ x in (n : ℝ)..((n : ℝ) + 1), (((x - n : ℝ) : ℂ)) * (x : ℂ) ^ (-z - 1) := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
        simp only [frac, Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩]; push_cast; rfl
      rw [hcg]
      have hd : ∀ x ∈ uIcc (n : ℝ) ((n : ℝ) + 1), HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-z))
          ((x : ℂ) ^ (-z) - z * (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1))) x := fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx
        have hm := (by simpa using (ofRealCLM.hasDerivAt (x := x)).sub_const (n : ℂ) : HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ)) 1 x).mul
          (hd_cp x (-z) (by linarith [hx.1]))
        rwa [show (1 : ℂ) * (x : ℂ) ^ (-z) + ((x - n : ℝ) : ℂ) * (-z * (x : ℂ) ^ (-z - 1)) =
          (x : ℂ) ^ (-z) - z * (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) by ring] at hm
      have hc1 := hc_cp n (n + 1) (-z) hn0 (by linarith)
      have hc2 : ContinuousOn (fun x : ℝ => z * (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1))) (uIcc (n : ℝ) ((n : ℝ) + 1)) :=
        continuousOn_const.mul ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn.mul (hc_cp n (n + 1) (-z - 1) hn0 (by linarith)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.sub hc2).intervalIntegrable
      rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable, intervalIntegral.integral_const_mul] at hftc
      simp only [add_sub_cancel_left, ofReal_one, one_mul, sub_self, ofReal_zero, zero_mul, sub_zero, ofReal_add, ofReal_natCast] at hftc
      linear_combination -hftc
    have hpow : ∀ N : ℕ, ∫ x in (1 : ℝ)..((N : ℝ) + 1), (x : ℂ) ^ (-z) = (1 - ((N : ℂ) + 1) ^ (1 - z)) / (z - 1) := fun N => by
      have hne : (1 - z) ≠ 0 := fun h => hz_ne1 (by linear_combination -h)
      have hd : ∀ x ∈ uIcc (1 : ℝ) ((N : ℝ) + 1), HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - z) / (1 - z)) ((x : ℂ) ^ (-z)) x := fun x hx => by
        rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])] at hx
        have h1 := (hd_cp x (1 - z) (by linarith [hx.1])).div_const (1 - z)
        rwa [mul_div_cancel_left₀ _ hne, show (1 - z) - 1 = -z by ring] at h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_cp 1 (N + 1) (-z) one_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).intervalIntegrable]
      simp only [ofReal_one, one_cpow, ofReal_add, ofReal_natCast]; field_simp [hne, hz_ne1]; ring
    have hsum_N : ∀ N : ℕ, z * (∫ x in (1 : ℝ)..((N : ℝ) + 1), (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) =
        (1 - ((N : ℂ) + 1) ^ (1 - z)) / (z - 1) - (∑ k ∈ Finset.range N, ((k : ℂ) + 2) ^ (-z)) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        have hi : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable (fun x : ℝ => (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) volume a b :=
          fun a b ha hab => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hJi z hz0).mono_set fun x hx => by simp only [mem_Ioi]; linarith [hx.1])
        rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
            (hi 1 ((N : ℝ) + 1) le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) N]))
            (hi ((N : ℝ) + 1) ((N : ℝ) + 1 + 1) (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by linarith)),
          mul_add, ih, Finset.sum_range_succ]
        have hs := hstep (N + 1) (by omega); simp only [Nat.cast_add, Nat.cast_one] at hs
        rw [hs, ← hpow N, ← hpow (N + 1), Nat.cast_add, Nat.cast_one,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hc_cp 1 (N + 1) (-z) one_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])).intervalIntegrable
            (hc_cp (N + 1) (N + 1 + 1) (-z) (by positivity) (by linarith)).intervalIntegrable,
          show ((N : ℂ) + 1 + 1) = (N : ℂ) + 2 by ring]; ring
    have hL : Tendsto (fun N : ℕ => z * ∫ x in (1 : ℝ)..((N : ℝ) + 1), (frac x : ℂ) * (x : ℂ) ^ (-z - 1)) atTop (𝓝 (z * J z)) :=
      (intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) (hJi z hz0) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul z
    have hR1 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      rw [show (fun N : ℕ => ‖((N : ℂ) + 1) ^ (1 - z)‖) = fun N : ℕ => ((N : ℝ) + 1) ^ (1 - z.re) from funext fun N => by
        rw [show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp]
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - z.re))).congr (fun _ => by rw [neg_neg]) |>.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hR2 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k : ℂ) + 2) ^ (-z)) atTop (𝓝 (rZ z - 1)) := by
      have hhas : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ z) (rZ z) := by
        dsimp [rZ]; rw [zeta_eq_tsum_one_div_nat_cpow hz]
        exact (Summable.of_norm_bounded (summable_nat_rpow_inv.mpr hz) fun n => by
          rcases eq_or_ne n 0 with rfl | hn0
          · rw [Nat.cast_zero, zero_cpow hz_ne0, div_zero, norm_zero]; positivity
          · rw [norm_div, norm_one, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), one_div]).hasSum
      rw [show (fun N : ℕ => ∑ k ∈ Finset.range N, ((k : ℂ) + 2) ^ (-z)) = fun N => (∑ n ∈ Finset.range (N + 2), 1 / (n : ℂ) ^ z) - 1 from funext fun N => by
        rw [show N + 2 = 2 + N by omega, Finset.sum_range_add]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_cpow hz_ne0, div_zero, Nat.cast_one, one_cpow, div_one, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun k _ => by rw [cpow_neg, one_div]; push_cast; ring_nf]
      exact (hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).sub_const 1
    have heq_lim := tendsto_nhds_unique (hL.congr hsum_N) (((tendsto_const_nhds.sub hR1).div_const (z - 1)).sub hR2)
    rw [show (1 - 0) / (z - 1) - (rZ z - 1) = z / (z - 1) - rZ z by field_simp [hz_ne1]; ring] at heq_lim
    dsimp only [F]; linear_combination heq_lim
  have hUo : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hζa : AnalyticOnNhd ℂ rZ ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := fun _ hz => differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hz.2)
  have hFa : AnalyticOnNhd ℂ F ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) := fun _ hz =>
    DifferentiableOn.analyticAt (fun w hw => (((differentiableAt_id (𝕜 := ℂ)).div ((differentiableAt_id (𝕜 := ℂ)).sub_const 1) (sub_ne_zero.mpr hw.2)).sub
      ((differentiableAt_id (𝕜 := ℂ)).mul (hJd w hw.1))).differentiableWithinAt) (hUo.mem_nhds hz)
  have hev : rZ =ᶠ[𝓝 (2 : ℂ)] F :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) hFeq
  exact (hζa.eqOn_of_preconnected_of_eventuallyEq hFa isPreconnected_rhp_sub_one ⟨by norm_num, by norm_num⟩ hev) ⟨hs, hs1⟩

lemma norm_rZ_strip_le {s : ℂ} (hlo : 1 / 4 ≤ s.re) (hhi : s.re ≤ 4) (him : 1 ≤ |s.im|) :
    ‖rZ s‖ ≤ 5 * (|s.im| + 4) := by
  have hs1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at him; linarith
  rw [riemannZeta_eq_abel (by linarith) hs1]
  have hnorm_s : ‖s‖ ≤ |s.im| + 4 := by
    calc ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
      _ ≤ 4 + |s.im| := by linarith [abs_le.mpr ⟨by linarith, hhi⟩]
      _ = |s.im| + 4 := by ring
  have hden : 1 ≤ ‖s - 1‖ := by
    calc (1 : ℝ) ≤ |s.im| := him
      _ = |(s - 1).im| := by simp
      _ ≤ ‖s - 1‖ := abs_im_le_norm _
  have hint_bd : ‖∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ 4 := by
    have hfrac_m : Measurable (fun x : ℝ => ((x - ⌊x⌋ : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp
        (measurable_id.sub ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp Int.measurable_floor))
    have hpt : ∀ x ∈ Ioi (1 : ℝ), ‖((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-(5 / 4 : ℝ)) := fun x hx => by
      have hx1 : 1 < x := hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x)),
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, one_re]
      calc (x - ⌊x⌋) * x ^ (-s.re - 1) ≤ 1 * x ^ (-s.re - 1) :=
            mul_le_mul_of_nonneg_right (by linarith [Int.lt_floor_add_one x]) (rpow_nonneg (by linarith) _)
        _ ≤ x ^ (-(5 / 4 : ℝ)) := by rw [one_mul]; exact rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have hint_n : IntegrableOn (fun x : ℝ => ‖((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (a := -(5 / 4 : ℝ)) (by norm_num) one_pos).mono'
        (hfrac_m.mul (measurable_ofReal_cpow _)).norm.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt x hx))
    have hle := setIntegral_mono_on hint_n (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos) measurableSet_Ioi hpt
    have hval : ∫ x in Ioi (1 : ℝ), x ^ (-(5 / 4 : ℝ)) = 4 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num
    exact (norm_integral_le_integral_norm _).trans (hle.trans hval.le)
  calc ‖s / (s - 1) - s * ∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s / (s - 1)‖ + ‖s * ∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ := norm_sub_le _ _
    _ ≤ ‖s‖ + 4 * ‖s‖ := by
        rw [norm_div, norm_mul]
        have h1 : ‖s‖ / ‖s - 1‖ ≤ ‖s‖ := div_le_self (norm_nonneg _) hden
        have h2 : ‖s‖ * ‖∫ x in Ioi (1 : ℝ), ((x - ⌊x⌋ : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ 4 * ‖s‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hint_bd (norm_nonneg _)
        linarith
    _ ≤ 5 * (|s.im| + 4) := by linarith

lemma re_rZ_two_ge (t : ℝ) : 1 / 4 ≤ (rZ (2 + (t : ℂ) * I)).re := by
  let s : ℂ := 2 + (t : ℂ) * I
  have hs_re : 1 < s.re := by simp [s]
  have hs_ne : s ≠ 0 := fun h => by have := congrArg re h; simp [s] at this
  dsimp [rZ]; rw [zeta_eq_tsum_one_div_nat_cpow hs_re]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := by
    have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) := summable_nat_rpow_inv.mpr (by norm_num)
    refine Summable.of_norm_bounded h2 fun n => ?_
    by_cases hn : n = 0
    · subst hn; rw [Nat.cast_zero, zero_cpow hs_ne, div_zero, norm_zero]; positivity
    · rw [norm_div, norm_one, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), one_div]; simp [s]
  have hsplit : ∑' n : ℕ, 1 / (n : ℂ) ^ s = 1 + ∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s := by
    have h1 := (hsum.comp_injective Nat.succ_injective).tsum_eq_zero_add
    simp only [Function.comp_apply, Nat.succ_eq_add_one] at h1
    rw [hsum.tsum_eq_zero_add, h1]; simp [zero_cpow hs_ne, add_assoc]
  have htail_le : ‖∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s‖ ≤ 3 / 4 := by
    have hst : Summable (fun k : ℕ => (((k : ℝ) + 2) ^ 2)⁻¹) :=
      ((summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        (fun a b (h : a + 2 = b + 2) => by omega)).congr fun k => by simp
    have htele : HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3))) (1 / 2) := by
      have h1 : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) =
          1 / 2 - 1 / ((N : ℝ) + 2) := fun N => by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, Nat.cast_succ]
          field_simp [show (N : ℝ) + 2 ≠ 0 by positivity, show (N : ℝ) + 1 + 2 ≠ 0 by positivity]; ring
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
      simp_rw [h1]
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have htail_real : ∑' k : ℕ, (((k : ℝ) + 2) ^ 2)⁻¹ ≤ 3 / 4 := by
      rw [hst.tsum_eq_zero_add]
      have hle : ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) + 2) ^ 2)⁻¹ ≤
          ∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        refine (hst.comp_injective Nat.succ_injective).tsum_le_tsum (fun k => ?_) htele.summable
        rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      rw [htele.tsum_eq] at hle; norm_num at hle ⊢; linarith
    have heq : (fun k : ℕ => ‖1 / ((k + 2 : ℕ) : ℂ) ^ s‖) = fun k : ℕ => (((k : ℝ) + 2) ^ 2)⁻¹ := by
      ext k; rw [norm_div, norm_one, norm_natCast_cpow_of_pos (by omega), one_div]; simp [s]
    calc ‖∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s‖
        ≤ ∑' k : ℕ, ‖1 / ((k + 2 : ℕ) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm (by rw [heq]; exact hst)
      _ ≤ 3 / 4 := by rw [heq]; exact htail_real
  rw [hsplit]
  have hre := (abs_re_le_norm (∑' k : ℕ, 1 / ((k + 2 : ℕ) : ℂ) ^ s)).trans htail_le
  simp only [add_re, one_re]; linarith [(abs_le.mp hre).1]

lemma norm_logDeriv_rZ_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖logDeriv rZ ((2 : ℂ) + (t : ℂ) * I)‖ ≤ C := by
  have hsum_L : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
    have h32 : Summable (fun n : ℕ => (2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (summable_nat_rpow.mpr (by norm_num)).mul_left 2
    refine h32.of_nonneg_of_le (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlog_le : rlog n ≤ 2 * Real.sqrt n := by
      have h1 := log_le_sub_one_of_pos (sqrt_pos.mpr hn_pos)
      rw [Real.log_sqrt hn_pos.le] at h1; linarith
    have hrpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt n / (n : ℝ) ^ 2 := by
      rw [sqrt_eq_rpow, ← rpow_natCast (n : ℝ) 2, ← rpow_sub hn_pos]; congr 1; norm_num
    rw [hrpow, mul_div_assoc']
    exact div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans hlog_le) (sq_nonneg _)
  have hnn : 0 ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 :=
    tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg (n : ℝ))
  refine ⟨(∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) + 1, by linarith, fun t => ?_⟩
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (show 1 < ((2 : ℂ) + (t : ℂ) * I).re by simp)
  have heq : logDeriv rZ ((2 : ℂ) + (t : ℂ) * I) =
      -∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) := by
    rw [logDeriv_apply]
    rw [neg_div] at hL
    rw [← neg_neg (deriv rZ _ / _), ← hL]
    congr 1; unfold LSeries
    refine tsum_congr fun n => by by_cases hn : n = 0 <;> simp [hn, LSeries.term]
  rw [heq, norm_neg]
  have hbd : ∀ n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)‖ =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]; simp
  have hle := (norm_tsum_le_tsum_norm (hsum_L.congr fun n => (hbd n).symm)).trans_eq (tsum_congr hbd)
  linarith

/- Section 3: Divisor Helpers and Backlund Argument-Change Bound -/

lemma divisor_eq_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hnt : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) {u : ℂ} (hu : u ∈ U) :
    MeromorphicOn.divisor f U u = (ordN f u : ℤ) := by
  rw [hf.meromorphicOn.divisor_apply hu, (hf u hu).meromorphicOrderAt_eq]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hnt u hu)
  unfold ordN analyticOrderNatAt; rw [← hn]; simp

lemma divisor_ne_zero_iff_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hnt : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) {u : ℂ} :
    MeromorphicOn.divisor f U u ≠ 0 ↔ u ∈ U ∧ f u = 0 := by
  by_cases hu : u ∈ U
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hnt u hu)
    have heq : ordN f u = n := by unfold ordN analyticOrderNatAt; rw [← hn]; simp
    rw [divisor_eq_of_analyticOnNhd hf hnt hu, Int.natCast_ne_zero, heq]
    have h0 : n = 0 ↔ f u ≠ 0 := by
      rw [← (hf u hu).analyticOrderAt_eq_zero, ← hn]
      exact ⟨fun h => by subst h; rfl, fun h => by exact_mod_cast h⟩
    rw [ne_eq, h0, not_not]; exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · have h0 : MeromorphicOn.divisor f U u = 0 := by
      by_contra hne; exact hu ((MeromorphicOn.divisor f U).supportWithinDomain hne)
    simp [h0, hu]

lemma extract_zeros_on_open {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hnt : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤) (hfin : (MeromorphicOn.divisor f U).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U, f z = (∏ ρ ∈ hfin.toFinset, (z - ρ) ^ ordN f ρ) * g z := by
  obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ :=
    hf.meromorphicOn.extract_zeros_poles (fun ⟨u, hu⟩ => by
      rw [(hf u hu).meromorphicOrderAt_eq]; intro htop; exact hnt u hu (by simpa using htop)) hfin
  refine ⟨g₀, hg₀_an, fun z hz => hg₀_ne ⟨z, hz⟩, fun z hz => ?_⟩
  let S := hfin.toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ ρ ∈ U ∧ f ρ = 0 := fun ρ => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, divisor_ne_zero_iff_of_analyticOnNhd hf hnt]
  have hRHS_cont : ContinuousAt (fun w : ℂ => (∏ ρ ∈ S, (w - ρ) ^ ordN f ρ) * g₀ w) z :=
    (continuous_finsetProd S fun ρ _ => (continuous_id.sub continuous_const).pow _).continuousAt.mul
      (hg₀_an z hz).continuousAt
  have hev_nhds : ∀ᶠ w in 𝓝[≠] z, f w = (∏ ρ ∈ S, (w - ρ) ^ ordN f ρ) * g₀ w := by
    have hmem := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg₀_eq) z hz
    filter_upwards [hmem, nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw hwU
    rcases hw with hw | hw
    · change f w = _ at hw
      rw [hw, Pi.smul_apply', smul_eq_mul]; congr 1
      have hmul_sub : Function.mulSupport (fun u => (fun x : ℂ => x - u) ^ MeromorphicOn.divisor f U u) ⊆ S := by
        intro u hu; rw [Function.mem_mulSupport] at hu; rw [Finset.mem_coe, hS_spec]
        by_contra hnot
        have h0 : MeromorphicOn.divisor f U u = 0 := by
          by_contra hne; exact hnot ((divisor_ne_zero_iff_of_analyticOnNhd hf hnt).mp hne)
        rw [h0, zpow_zero] at hu; exact hu rfl
      rw [finprod_eq_prod_of_mulSupport_subset _ hmul_sub, Finset.prod_apply]
      refine Finset.prod_congr rfl fun ρ hρ => by simp [divisor_eq_of_analyticOnNhd hf hnt ((hS_spec ρ).mp hρ).1]
    · exact False.elim (hw hwU)
  exact tendsto_nhds_unique ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev_nhds.mono fun _ h => h.symm))

lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hd : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) (hne : ∀ i ∈ s, f i z ≠ 0) :
    logDeriv (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, logDeriv (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logDeriv]
  | @insert a t ha ih =>
    have heq : (fun w => ∏ i ∈ insert a t, f i w) = fun w => f a w * ∏ i ∈ t, f i w := by
      ext w; exact Finset.prod_insert ha
    have hdt : DifferentiableAt ℂ (fun w => ∏ i ∈ t, f i w) z :=
      DifferentiableAt.fun_finsetProd fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hnet : (∏ i ∈ t, f i z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_insert_of_mem hi)
    rw [heq, logDeriv_mul z (hne a (Finset.mem_insert_self a t)) hnet (hd a (Finset.mem_insert_self a t)) hdt,
      ih (fun i hi => hd i (Finset.mem_insert_of_mem hi)) (fun i hi => hne i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma backlund_interval_bound {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (Z : Finset ℝ) (hseg : ∀ u v, a ≤ u → u < v → v ≤ b → (∀ x ∈ Ioo u v, x ∉ Z) → |∫ x in u..v, h x| ≤ π) :
    |∫ x in a..b, h x| ≤ (((Z.filter (fun x => x ∈ Ioo a b)).card : ℝ) + 1) * π := by
  classical
  generalize hk : (Z.filter (fun x => x ∈ Ioo a b)).card = k
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, zero_add, one_mul]
      rcases eq_or_lt_of_le hab with rfl | hab'
      · simp [pi_pos.le]
      · refine hseg a b le_rfl hab' le_rfl fun x hx hxZ => ?_
        have hpos : 0 < (Z.filter (fun x => x ∈ Ioo a b)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxZ, hx⟩⟩
        omega
    · let S := Z.filter (fun x => x ∈ Ioo a b)
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by dsimp [S]; omega)
      let c := S.min' hS_ne
      have hc_mem : c ∈ S := Finset.min'_mem S hS_ne
      have hc_Ioo : c ∈ Ioo a b := (Finset.mem_filter.mp hc_mem).2
      have h_ac : |∫ x in a..c, h x| ≤ π :=
        hseg a c le_rfl hc_Ioo.1 hc_Ioo.2.le fun x hx hxZ =>
          not_le.mpr hx.2 (Finset.min'_le S x (Finset.mem_filter.mpr ⟨hxZ, ⟨hx.1, hx.2.trans hc_Ioo.2⟩⟩))
      let S' := Z.filter (fun x => x ∈ Ioo c b)
      have hsub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          ⟨hc_Ioo.1.trans (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2⟩⟩,
        fun heq => by have := heq ▸ hc_mem; exact lt_irrefl c (Finset.mem_filter.mp this).2.1⟩
      have hcard_lt : S'.card < k := hk ▸ Finset.card_lt_card hsub
      have h_cb : |∫ x in c..b, h x| ≤ ((S'.card : ℝ) + 1) * π :=
        ih S'.card hcard_lt hc_Ioo.2.le (hc.mono fun x hx => ⟨hc_Ioo.1.le.trans hx.1, hx.2⟩)
          (fun u v hu huv hv => hseg u v (hc_Ioo.1.le.trans hu) huv hv) rfl
      have h_add := intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono fun x hx => by rw [uIcc_of_le hc_Ioo.1.le] at hx; exact ⟨hx.1, hx.2.trans hc_Ioo.2.le⟩).intervalIntegrable (μ := volume))
        ((hc.mono fun x hx => by rw [uIcc_of_le hc_Ioo.2.le] at hx; exact ⟨hc_Ioo.1.le.trans hx.1, hx.2⟩).intervalIntegrable (μ := volume))
      rw [← h_add]
      have hcard_le : (S'.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hcard_lt
      calc |(∫ x in a..c, h x) + ∫ x in c..b, h x|
          ≤ |∫ x in a..c, h x| + |∫ x in c..b, h x| := abs_add_le _ _
        _ ≤ π + ((S'.card : ℝ) + 1) * π := add_le_add h_ac h_cb
        _ ≤ π + (k : ℝ) * π := by nlinarith [pi_pos]
        _ = ((k : ℝ) + 1) * π := by ring

lemma backlund_subinterval_le {T u v : ℝ} (hT : 3 ≤ T) (hu : 1 / 2 ≤ u) (huv : u < v) (hv : v ≤ 2)
    (hne : ∀ x ∈ Icc (1 / 2 : ℝ) 2, rZ ((x : ℂ) + (T : ℂ) * I) ≠ 0)
    (hre_ne : ∀ x ∈ Ioo u v, (rZ ((x : ℂ) + (T : ℂ) * I)).re ≠ 0) :
    |∫ x in u..v, (logDeriv rZ ((x : ℂ) + (T : ℂ) * I)).im| ≤ π := by
  let ζt (x : ℝ) : ℂ := rZ ((x : ℂ) + (T : ℂ) * I)
  let φ (x : ℝ) : ℝ := (logDeriv rZ ((x : ℂ) + (T : ℂ) * I)).im
  have hζ_an : AnalyticOnNhd ℂ rZ {z : ℂ | z ≠ 1} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne
  have hne1 : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 1 := fun x h => by have := congrArg im h; simp at this; linarith
  have hζc : Continuous ζt := hζ_an.continuousOn.comp_continuous (by fun_prop) hne1
  have hldc : ContinuousOn (fun x : ℝ => logDeriv rZ ((x : ℂ) + (T : ℂ) * I)) (Icc (1 / 2) 2) :=
    (hζ_an.deriv.continuousOn.comp (by fun_prop) fun x _ => hne1 x).div hζc.continuousOn hne
  let m := (u + v) / 2
  have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let sgn : ℝ := if 0 < (ζt m).re then 1 else -1
  have hsgn_ne : (sgn : ℂ) ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
  let g (x : ℝ) : ℂ := (sgn : ℂ) * ζt x
  have hgm : 0 < (g m).re := by
    dsimp only [g, sgn, ζt]; split_ifs with h0
    · simpa using h0
    · have := lt_of_le_of_ne (not_lt.mp h0) (hre_ne m hm); simp; linarith
  have hg_pos : ∀ x ∈ Ioo u v, 0 < (g x).re := fun x hx => by
    by_contra hle; push Not at hle
    have hsub : uIcc x m ⊆ Ioo u v := fun y hy => by
      rcases le_total x m with h | h
      · rw [uIcc_of_le h] at hy; exact ⟨hx.1.trans_le hy.1, hy.2.trans_lt hm.2⟩
      · rw [uIcc_of_ge h] at hy; exact ⟨hm.1.trans_le hy.1, hy.2.trans_lt hx.2⟩
    have hgc : Continuous (fun t => (g t).re) := continuous_re.comp (continuous_const.mul hζc)
    obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hgc.continuousOn (show (0 : ℝ) ∈ uIcc _ _ from by
      rw [uIcc_of_le (hle.trans hgm.le)]; exact ⟨hle, hgm.le⟩)
    have hne0 : (g y).re ≠ 0 := by dsimp only [g, sgn, ζt]; split_ifs <;> simp [hre_ne y (hsub hy)]
    exact hne0 hy0
  have hinner : ∀ δ : ℝ, 0 < δ → u + δ < v - δ → |∫ x in (u + δ)..(v - δ), φ x| ≤ π := fun δ hδ hlt => by
    have hftc : ∀ x ∈ uIcc (u + δ) (v - δ), HasDerivAt (fun t => Complex.log (g t))
        (logDeriv rZ ((x : ℂ) + (T : ℂ) * I)) x := fun x hx => by
      rw [uIcc_of_le hlt.le] at hx
      have h1 : HasDerivAt g ((sgn : ℂ) * deriv rZ ((x : ℂ) + (T : ℂ) * I)) x := by
        simpa using (((differentiableAt_riemannZeta (hne1 x)).hasDerivAt.comp (x : ℂ)
          ((hasDerivAt_id (x : ℂ)).add_const ((T : ℂ) * I))).comp_ofReal).const_mul (sgn : ℂ)
      have h2 := ((hasDerivAt_log (Or.inl (hg_pos x ⟨by linarith [hx.1], by linarith [hx.2]⟩))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
      change HasDerivAt _ (((sgn : ℂ) * deriv rZ ((x : ℂ) + (T : ℂ) * I)) * (g x)⁻¹) x at h2
      rwa [show ((sgn : ℂ) * deriv rZ ((x : ℂ) + (T : ℂ) * I)) * (g x)⁻¹ =
        logDeriv rZ ((x : ℂ) + (T : ℂ) * I) by dsimp only [g, ζt]; rw [logDeriv_apply]; field_simp [hsgn_ne]] at h2
    have hc : IntervalIntegrable (fun x : ℝ => logDeriv rZ ((x : ℂ) + (T : ℂ) * I)) volume (u + δ) (v - δ) :=
      (hldc.mono fun x hx => by rw [uIcc_of_le hlt.le] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩).intervalIntegrable
    have hcomm := imCLM.intervalIntegral_comp_comm hc; simp only [imCLM_apply] at hcomm
    have him : ∫ x in (u + δ)..(v - δ), φ x = (g (v - δ)).arg - (g (u + δ)).arg := by
      dsimp only [φ]; rw [hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hc]; simp [Complex.log_im]
    rw [him]
    linarith [abs_sub (g (v - δ)).arg (g (u + δ)).arg,
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg_pos (v - δ) ⟨by linarith, by linarith⟩)),
      abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg_pos (u + δ) ⟨by linarith, by linarith⟩))]
  have himc : ContinuousOn φ (Icc u v) := continuous_im.comp_continuousOn (hldc.mono fun x hx => ⟨hu.trans hx.1, hx.2.trans hv⟩)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn himc
  let M' : ℝ := max M 0
  have hM' : ∀ x ∈ Icc u v, |φ x| ≤ M' := fun x hx => (hM x hx).trans (le_max_left M 0)
  have hseg : ∀ a b, u ≤ a → a ≤ b → b ≤ v → |∫ x in a..b, φ x| ≤ M' * (b - a) := fun a b ha hab hb => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M') (f := φ)
        fun x hx => by rw [uIoc_of_le hab] at hx; rw [Real.norm_eq_abs]; exact hM' x ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  have hint : ∀ a b, u ≤ a → a ≤ b → b ≤ v → IntervalIntegrable φ volume a b := fun a b ha hab hb =>
    (himc.mono fun x hx => by rw [uIcc_of_le hab] at hx; exact ⟨ha.trans hx.1, hx.2.trans hb⟩).intervalIntegrable (μ := volume)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := min ((v - u) / 4) (ε / (4 * (M' + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hlt : u + δ < v - δ := by linarith [min_le_left ((v - u) / 4) (ε / (4 * (M' + 1)))]
  have hMδ : M' * δ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_max_right M 0)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [le_max_right M 0]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint u (v - δ) le_rfl (by linarith) (by linarith)) (hint (v - δ) v (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint u (u + δ) le_rfl (by linarith) (by linarith)) (hint (u + δ) (v - δ) (by linarith) hlt.le (by linarith))]
  have hbl := hseg u (u + δ) le_rfl (by linarith) (by linarith); rw [add_sub_cancel_left] at hbl
  have hbr := hseg (v - δ) v (by linarith) (by linarith) le_rfl; rw [sub_sub_cancel] at hbr
  linarith [abs_add_le ((∫ x in u..(u + δ), φ x) + ∫ x in (u + δ)..(v - δ), φ x) (∫ x in (v - δ)..v, φ x),
    abs_add_le (∫ x in u..(u + δ), φ x) (∫ x in (u + δ)..(v - δ), φ x), hinner δ hδ hlt]

lemma backlund_horiz_bound :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ T : ℝ, 3 ≤ T →
      (∀ x ∈ Icc (1 / 2 : ℝ) 2, rZ ((x : ℂ) + (T : ℂ) * I) ≠ 0) →
      |∫ x in (1 / 2 : ℝ)..2, (logDeriv rZ ((x : ℂ) + (T : ℂ) * I)).im| ≤ C_B * rlog (T + 2) := by
  classical
  let L : ℝ := rlog ((7 / 4 : ℝ) / (3 / 2))
  have hL : 0 < L := log_pos (by norm_num)
  refine ⟨(4 / L + 1) * π, by positivity, fun T hT hne => ?_⟩
  let B : Set ℂ := closedBall (2 : ℂ) (7 / 4)
  let f : ℂ → ℂ := fun z => (rZ (z + (T : ℂ) * I) + rZ (z - (T : ℂ) * I)) / 2
  have hR : (0 : ℝ) < 7 / 4 := by norm_num
  have hne1 : ∀ z ∈ ball (2 : ℂ) (15 / 8), z + (T : ℂ) * I ≠ 1 ∧ z - (T : ℂ) * I ≠ 1 := fun z hz => by
    have him : |z.im| < 15 / 8 := by simpa [mem_ball, dist_eq_norm] using (abs_im_le_norm (z - 2)).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
    exact ⟨fun h => by have := congrArg im h; simp at this; linarith [(abs_lt.mp him).1],
      fun h => by have := congrArg im h; simp at this; linarith [(abs_lt.mp him).2]⟩
  have hf15 : AnalyticOnNhd ℂ f (ball (2 : ℂ) (15 / 8)) :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (((differentiableAt_riemannZeta (hne1 z hz).1).comp z (differentiableAt_id.add_const _)).add
       ((differentiableAt_riemannZeta (hne1 z hz).2).comp z (differentiableAt_id.sub_const _))).div_const 2 |>.differentiableWithinAt) isOpen_ball
  have hf_an : AnalyticOnNhd ℂ f B := hf15.mono (closedBall_subset_ball (by norm_num))
  have hf_real : ∀ x : ℝ, 0 < x → f (x : ℂ) = ((rZ ((x : ℂ) + (T : ℂ) * I)).re : ℂ) := fun x hx => by
    let s : ℂ := (x : ℂ) + (T : ℂ) * I
    have hconj : (x : ℂ) - (T : ℂ) * I = conj s := by apply Complex.ext <;> simp [s]
    have hs1 : s ≠ 1 := fun h => by have := congrArg im h; simp [s] at this; linarith
    have hcs1 : conj s ≠ 1 := fun h => hs1 (by simpa using congrArg conj h)
    have hΓc : Gammaℝ (conj s) = conj (Gammaℝ s) := by
      rw [Gammaℝ_def, Gammaℝ_def, map_mul, show conj s / 2 = conj (s / 2) by simp [map_ofNat], Gamma_conj,
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero), cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero),
        ← Complex.exp_conj, ← ofReal_log pi_pos.le]; congr 2; simp [map_ofNat]
    have hXc := Xi_conj s
    rw [Xi_eq_zeta (by simp [s, hx]) hcs1, Xi_eq_zeta (by simp [s, hx]) hs1, map_mul, map_mul, map_mul, map_sub, map_one, ← hΓc] at hXc
    have hζc : rZ (conj s) = conj (rZ s) := mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero (fun h => by have := congrArg re h; simp [s] at this; linarith) (sub_ne_zero.mpr hcs1))
        (Gammaℝ_ne_zero_of_re_pos (by simp [s, hx]))) hXc
    dsimp only [f]; change (rZ s + rZ ((x : ℂ) - (T : ℂ) * I)) / 2 = _
    rw [hconj, hζc, add_conj]; simp [s]
  have hf2_ge : 1 / 4 ≤ ‖f 2‖ := by
    rw [show f 2 = ((rZ ((2 : ℂ) + (T : ℂ) * I)).re : ℂ) by simpa using hf_real 2 (by norm_num),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [re_rZ_two_ge T])]
    exact re_rZ_two_ge T
  have hf2_ne : f 2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hf_nt : ∀ u ∈ B, analyticOrderAt f u ≠ ⊤ := fun u hu htop =>
    hf2_ne (hf15.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (2 : ℂ) (15 / 8)).isPreconnected
      (closedBall_subset_ball (by norm_num) hu) (analyticOrderAt_eq_top.mp htop) (mem_ball_self (by norm_num)))
  let g : ℂ → ℂ := fun z => f z / f 2
  have hg_an : AnalyticOnNhd ℂ g B := hf_an.div analyticOnNhd_const fun _ _ => hf2_ne
  have hg_mero : MeromorphicOn g B := hg_an.meromorphicOn
  have hJ := (by rw [abs_of_pos hR]; exact hg_mero : MeromorphicOn g (closedBall (2 : ℂ) |(7 / 4 : ℝ)|)).circleAverage_log_norm (by norm_num : (7 / 4 : ℝ) ≠ 0)
  have hg2 : MeromorphicOn.divisor g B 2 = 0 := by
    rw [hg_mero.divisor_apply (mem_closedBall_self hR.le), (hg_an 2 (mem_closedBall_self hR.le)).meromorphicOrderAt_eq,
      (hg_an 2 (mem_closedBall_self hR.le)).analyticOrderAt_eq_zero.mpr (by simp [g, hf2_ne])]; rfl
  have hval0 : Real.log ‖meromorphicTrailingCoeffAt g 2‖ = 0 := by
    rw [(hg_an 2 (mem_closedBall_self hR.le)).meromorphicTrailingCoeffAt_of_ne_zero (by simp [g, hf2_ne])]; simp [g, hf2_ne]
  have hlog1 : 1 ≤ rlog (T + 2) := by
    have := exp_one_lt_d9; rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith)
  have havg_le : circleAverage (fun z => rlog ‖g z‖) 2 (7 / 4) ≤ 4 * rlog (T + 2) :=
    circleAverage_mono_on_of_le_circle
      ((show MeromorphicOn g (sphere (2 : ℂ) |(7 / 4 : ℝ)|) from fun z hz => hg_mero z (sphere_subset_closedBall (abs_of_pos hR ▸ hz))).circleIntegrable_log_norm)
      fun z hz => by
        by_cases hgz : g z = 0
        · rw [hgz, norm_zero]; dsimp [rlog]; rw [Real.log_zero]; linarith
        · have hd : ‖z - 2‖ ≤ 7 / 4 := by
            have := sphere_subset_closedBall (abs_of_pos hR ▸ hz); simpa [mem_closedBall, dist_eq_norm] using this
          have hre := abs_le.mp (show |z.re - 2| ≤ 7 / 4 by simpa using (abs_re_le_norm _).trans hd)
          have him := abs_le.mp (show |z.im| ≤ 7 / 4 by simpa using (abs_im_le_norm (z - 2)).trans hd)
          have hz1 : ‖rZ (z + (T : ℂ) * I)‖ ≤ 5 * (T + 6) :=
            (norm_rZ_strip_le (by simp; linarith) (by simp; linarith) (by simp; rw [abs_of_pos (by linarith)]; linarith)).trans
              (by simp; rw [abs_of_pos (by linarith)]; linarith)
          have hz2 : ‖rZ (z - (T : ℂ) * I)‖ ≤ 5 * (T + 6) :=
            (norm_rZ_strip_le (by simp; linarith) (by simp; linarith) (by simp; rw [abs_of_neg (by linarith)]; linarith)).trans
              (by simp; rw [abs_of_neg (by linarith)]; linarith)
          have hf_bd : ‖f z‖ ≤ 5 * (T + 6) := by
            dsimp only [f]; rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le (rZ (z + (T : ℂ) * I)) (rZ (z - (T : ℂ) * I))]
          have hg_bd : ‖g z‖ ≤ (T + 2) ^ 4 := by
            have h1 : ‖g z‖ ≤ 20 * (T + 6) := by dsimp only [g]; rw [norm_div]; exact (div_le_div₀ (by positivity) hf_bd (by norm_num) hf2_ge).trans_eq (by ring)
            have hsq : 25 ≤ (T + 2) ^ 2 := by nlinarith
            have h4 : 25 * (T + 2) ^ 2 ≤ (T + 2) ^ 4 := by nlinarith
            nlinarith
          exact (log_le_log (norm_pos_iff.mpr hgz) hg_bd).trans_eq (by rw [log_pow]; ring)
  have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor g B u = MeromorphicOn.divisor f B u := fun u => by
    by_cases hu : u ∈ B
    · rw [hg_mero.divisor_apply hu, hf_an.meromorphicOn.divisor_apply hu,
        show g = (fun _ : ℂ => (f 2)⁻¹) * f by ext z; simp [g, div_eq_inv_mul],
        meromorphicOrderAt_mul analyticAt_const.meromorphicAt (hf_an u hu).meromorphicAt,
        analyticAt_const.meromorphicOrderAt_eq, analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hf2_ne)]; simp
    · rw [show MeromorphicOn.divisor g B u = 0 by by_contra h; exact hu ((MeromorphicOn.divisor g B).supportWithinDomain h),
        show MeromorphicOn.divisor f B u = 0 by by_contra h; exact hu ((MeromorphicOn.divisor f B).supportWithinDomain h)]
  let S74 := ((MeromorphicOn.divisor f B).finiteSupport (isCompact_closedBall _ _)).toFinset
  let S32 := S74.filter (fun u => u ∈ closedBall (2 : ℂ) (3 / 2))
  let w (u : ℂ) : ℝ := (MeromorphicOn.divisor g B u : ℝ) * rlog ((7 / 4 : ℝ) * ‖(2 : ℂ) - u‖⁻¹)
  have hS32_card : (S32.card : ℝ) ≤ (4 / L) * rlog (T + 2) := by
    have hsup : Function.support w ⊆ S74 := fun u hu => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]; intro h0; exact hu (by simp [w, hdiv_eq u, h0])
    rw [abs_of_pos hR, hg2, Int.cast_zero, zero_mul, hval0, add_zero, add_zero, finsum_eq_sum_of_support_subset _ hsup] at hJ
    have hinfo : ∀ u ∈ S74, u ∈ B ∧ 0 < ‖(2 : ℂ) - u‖ ∧ ‖(2 : ℂ) - u‖ ≤ 7 / 4 ∧ (1 : ℝ) ≤ (MeromorphicOn.divisor g B u : ℝ) := fun u hu => by
      have hd : MeromorphicOn.divisor f B u ≠ 0 := Function.mem_support.mp ((Set.Finite.mem_toFinset _).mp hu)
      have hm := (divisor_ne_zero_iff_of_analyticOnNhd hf_an hf_nt).mp hd
      have hpos : 0 < ‖(2 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm fun h => hf2_ne (h ▸ hm.2)))
      have hle : ‖(2 : ℂ) - u‖ ≤ 7 / 4 := by rw [norm_sub_rev]; simpa [B, mem_closedBall, dist_eq_norm] using hm.1
      rw [hdiv_eq, divisor_eq_of_analyticOnNhd hf_an hf_nt hm.1, Int.cast_natCast]
      rw [divisor_eq_of_analyticOnNhd hf_an hf_nt hm.1] at hd
      exact ⟨hm.1, hpos, hle, by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natCast_ne_zero.mp hd)⟩
    have hsum_ge : L * (S32.card : ℝ) ≤ ∑ u ∈ S74, w u := calc
      L * (S32.card : ℝ) = ∑ _u ∈ S32, L := by simp [mul_comm]
      _ ≤ ∑ u ∈ S32, w u := Finset.sum_le_sum fun u hu => by
          obtain ⟨hu74, hu32⟩ := Finset.mem_filter.mp hu; obtain ⟨_, hpos, _, h1⟩ := hinfo u hu74
          have hle : ‖(2 : ℂ) - u‖ ≤ 3 / 2 := by rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hu32
          have hlg : L ≤ rlog ((7 / 4 : ℝ) * ‖(2 : ℂ) - u‖⁻¹) := by
            rw [← div_eq_mul_inv]; exact log_le_log (by positivity) (div_le_div_of_nonneg_left hR.le hpos hle)
          dsimp only [w]; nlinarith
      _ ≤ ∑ u ∈ S74, w u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => by
          obtain ⟨_, hpos, hle, h1⟩ := hinfo u hu
          exact mul_nonneg (by linarith) (log_nonneg (by rw [← div_eq_mul_inv, one_le_div hpos]; exact hle))
    exact ((le_div_iff₀' hL).mpr (hsum_ge.trans (hJ.symm.le.trans havg_le))).trans_eq (by ring)
  let Z : Finset ℝ := S32.image Complex.re
  have hZ_card : (Z.card : ℝ) ≤ (4 / L) * rlog (T + 2) :=
    (by exact_mod_cast Finset.card_image_le : (Z.card : ℝ) ≤ (S32.card : ℝ)).trans hS32_card
  have hζ_an' : AnalyticOnNhd ℂ rZ {z : ℂ | z ≠ 1} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne
  have hpt : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 1 := fun x h => by have := congrArg im h; simp at this; linarith
  have hcont_im : ContinuousOn (fun x : ℝ => (logDeriv rZ ((x : ℂ) + (T : ℂ) * I)).im) (Icc (1 / 2) 2) :=
    continuous_im.comp_continuousOn ((hζ_an'.deriv.continuousOn.comp (by fun_prop) fun x _ => hpt x).div
      (hζ_an'.continuousOn.comp (by fun_prop) fun x _ => hpt x) hne)
  have hbd := backlund_interval_bound (by norm_num : (1 / 2 : ℝ) ≤ 2) hcont_im Z fun u v hu huv hv hnoZ =>
    backlund_subinterval_le hT hu huv hv hne fun x hx hre0 => by
      have hx_mem : x ∈ Icc (1 / 2 : ℝ) 2 := ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
      have hx32 : (x : ℂ) ∈ closedBall (2 : ℂ) (3 / 2) := by
        rw [mem_closedBall, dist_eq_norm, show (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx_mem.1, hx_mem.2]
      have hx74 : (x : ℂ) ∈ S74 := (Set.Finite.mem_toFinset _).mpr ((divisor_ne_zero_iff_of_analyticOnNhd hf_an hf_nt).mpr
        ⟨closedBall_subset_closedBall (by norm_num) hx32, by rw [hf_real x (by linarith [hx_mem.1]), hre0, ofReal_zero]⟩)
      exact hnoZ x hx (Finset.mem_image.mpr ⟨(x : ℂ), Finset.mem_filter.mpr ⟨hx74, hx32⟩, by simp⟩)
  have hfil : ((Z.filter (fun x => x ∈ Ioo (1 / 2 : ℝ) 2)).card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_filter_le Z _
  nlinarith [pi_pos]

lemma exists_zero_free_height {a : ℝ} (ha : 0 < a) :
    ∃ T' ∈ Icc a (a + 1), (∀ z : ℂ, z.im = T' → Xi z ≠ 0) ∧ (∀ z : ℂ, z.im = -T' → Xi z ≠ 0) := by
  let B : Set ℝ := Complex.im '' nontrivialZeros rZ 0 (a + 1)
  have hB_fin : B.Finite := (nontrivialZeros_finite 0 (a + 1)).image Complex.im
  obtain ⟨T', hT'_Ioo, hT'_nB⟩ := ((Ioo_infinite (by linarith : a < a + 1)).sdiff hB_fin).nonempty
  refine ⟨T', ⟨hT'_Ioo.1.le, hT'_Ioo.2.le⟩, fun z hz hXi => ?_, fun z hz hXi => ?_⟩
  · have h0 := (Xi_eq_zero_iff z).mp hXi
    exact hT'_nB ⟨z, ⟨h0.2.2, h0.1, h0.2.1, by linarith [hT'_Ioo.1], by linarith [hT'_Ioo.2]⟩, hz⟩
  · have hconj : Xi (conj z) = 0 := by rw [Xi_conj, hXi, map_zero]
    have h0 := (Xi_eq_zero_iff (conj z)).mp hconj
    exact hT'_nB ⟨conj z, ⟨h0.2.2, h0.1, h0.2.1, by simp; linarith [hT'_Ioo.1], by simp; linarith [hT'_Ioo.2]⟩, by simp [hz]⟩

/- Section 4: Digamma O(1) Asymptotic and Gammaℝ Integral -/

lemma digamma_weierstrass {w : ℂ} (hw : 0 < w.re) :
    digamma w = -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (w + n)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let W : ℂ → ℂ := fun z => -(eulerMascheroniConstant : ℂ) + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hGne : ∀ z ∈ U, Complex.Gamma z ≠ 0 := fun z hz => Gamma_ne_zero fun m h => by
    have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGa : AnalyticOnNhd ℂ Complex.Gamma U := DifferentiableOn.analyticOnNhd (fun z hz =>
    (Complex.differentiableAt_Gamma z fun m h => by
      have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt) hUo
  have hWa : AnalyticOnNhd ℂ W U := DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => by
    have hz₀' : 0 < z₀.re := hz₀
    let B : Set ℂ := ball z₀ (z₀.re / 2)
    have hBre : ∀ z ∈ B, z₀.re / 2 < z.re := fun z hz => by
      have h1 : |z.re - z₀.re| < z₀.re / 2 := (by simpa [sub_re] using abs_re_le_norm (z - z₀) : |z.re - z₀.re| ≤ ‖z - z₀‖).trans_lt (by simpa [B, mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp h1).1]
    have hsum_inv : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (z₀.re / 2 + n)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) :=
        ((summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective Nat.succ_injective).congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      refine (h2.mul_left (max 1 (2 / z₀.re))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity), rpow_natCast, sq, mul_inv,
        ← mul_assoc, mul_comm (max 1 (2 / z₀.re)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2) := by
        have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 / z₀.re)) (by positivity : (0 : ℝ) ≤ z₀.re / 2)
        rwa [show 2 / z₀.re * (z₀.re / 2) = 1 by field_simp [hz₀'.ne']] at this
      have hlow : (n : ℝ) + 1 ≤ max 1 (2 / z₀.re) * (z₀.re / 2 + n) := by nlinarith [le_max_left (1 : ℝ) (2 / z₀.re), Nat.cast_nonneg (α := ℝ) n]
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at this; rw [mul_assoc, mul_left_comm]; exact this
    have hdt : DifferentiableOn ℂ (fun z => ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n))) B :=
      differentiableOn_tsum_of_summable_norm (hu := hsum_inv.mul_left (‖z₀‖ + z₀.re / 2 + 1))
        (fun n => (differentiableOn_const _).sub ((differentiableOn_const _).div (by fun_prop) fun z hz h0 => by
          have := hBre z hz; have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]))
        isOpen_ball fun n z hz => by
          have hlt : ‖z - z₀‖ < z₀.re / 2 := by simpa [B, mem_ball, dist_eq_norm] using hz
          have hz_re := hBre z hz
          have hzn : z + (n : ℂ) ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          rw [show 1 / ((n : ℂ) + 1) - 1 / (z + n) = (z - 1) / (((n : ℂ) + 1) * (z + n)) by field_simp [hn1, hzn]; ring, norm_div, norm_mul,
            show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)],
            div_eq_mul_inv, mul_inv]
          have hnum : ‖z - 1‖ ≤ ‖z₀‖ + z₀.re / 2 + 1 := by have := norm_sub_norm_le z z₀; have := norm_sub_le z 1; simp at this; linarith
          have hd2 : z₀.re / 2 + n ≤ ‖z + (n : ℂ)‖ := by have := re_le_norm (z + (n : ℂ)); simp at this; linarith
          exact mul_le_mul hnum (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd2) (by positivity)) (by positivity) (by positivity)
    exact ((differentiableAt_const _).add (hdt.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith))))).differentiableWithinAt) hUo
  have hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → digamma (x : ℂ) = W (x : ℂ) := fun x hx0 hx1 => by
    let f : ℝ → ℝ := rlog ∘ Real.Gamma
    have hfd : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ f y := fun y hy =>
      (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).log (Gamma_pos_of_pos hy).ne'
    have hfm : MonotoneOn (deriv f) (Ioi 0) := convexOn_log_Gamma.monotoneOn_deriv fun y hy => hfd y hy
    have hfr : ∀ y : ℝ, 0 < y → deriv f (y + 1) = deriv f y + 1 / y := fun y hy => by
      have hev : (fun t => f (t + 1)) =ᶠ[𝓝 y] fun t => f t + rlog t := by
        filter_upwards [eventually_gt_nhds hy] with t ht
        simp only [f, Function.comp_apply, Gamma_add_one ht.ne', log_mul ht.ne' (Gamma_pos_of_pos ht).ne', add_comm]
      rw [← deriv_comp_add_const, hev.deriv_eq, deriv_fun_add (hfd y hy) (differentiableAt_log hy.ne'), Real.deriv_log, one_div]
    have hft : ∀ (y : ℝ) (_ : 0 < y) (N : ℕ), deriv f (y + N) = deriv f y + ∑ n ∈ Finset.range N, 1 / (y + n) := fun y hy N => by
      induction N with
      | zero => simp
      | succ N ih => rw [Nat.cast_succ, show y + ((N : ℝ) + 1) = (y + N) + 1 by ring, hfr (y + N) (by positivity), ih, Finset.sum_range_succ]; ring
    have hf1 : deriv f 1 = -eulerMascheroniConstant := by
      have hG1 : DifferentiableAt ℝ Real.Gamma 1 := Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd : deriv f 1 = deriv Real.Gamma 1 / Real.Gamma 1 := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((Real.hasDerivAt_log (Gamma_pos_of_pos zero_lt_one).ne').comp 1 hG1.hasDerivAt).deriv
      rw [hd, Real.Gamma_one, div_one]; linarith [eulerMascheroniConstant_eq_neg_deriv]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (x + n) - 1 / ((n : ℝ) + 1)) =
        (-deriv f x - eulerMascheroniConstant) + (deriv f (x + N) - deriv f (1 + N)) := fun N => by
      rw [Finset.sum_sub_distrib, show ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) =
        ∑ n ∈ Finset.range N, (1 / (1 + (n : ℝ))) from Finset.sum_congr rfl fun _ _ => by ring_nf]
      linarith [hft x hx0 N, hft 1 zero_lt_one N]
    have herr : Tendsto (fun N : ℕ => deriv f (x + N) - deriv f (1 + N)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ)⁻¹) (by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hle1 := hfm (show 0 < x + N by positivity) (show 0 < 1 + (N : ℝ) by positivity) (by linarith)
        have hle2 := hfm hNp (show 0 < x + N by positivity) (by linarith)
        have hgap : deriv f (1 + N) - deriv f N = (N : ℝ)⁻¹ := by rw [add_comm (1 : ℝ) N, hfr N hNp, one_div]; ring
        rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith)
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hhas : HasSum (fun n : ℕ => 1 / (x + n) - 1 / ((n : ℝ) + 1)) (-deriv f x - eulerMascheroniConstant) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by linarith [one_div_le_one_div_of_le (show 0 < x + n by positivity) (by linarith : x + n ≤ (n : ℝ) + 1)]]
      have hlim := (tendsto_const_nhds (x := -deriv f x - eulerMascheroniConstant)).add herr
      rw [add_zero] at hlim; exact hlim.congr fun N => (hpart N).symm
    have htr : deriv f x = -eulerMascheroniConstant + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n)) := by
      have hn := hhas.neg.tsum_eq
      rw [show (fun n : ℕ => -(1 / (x + n) - 1 / ((n : ℝ) + 1))) = fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + n) from funext fun _ => by ring] at hn
      linarith
    have hdr : digamma (x : ℂ) = ((deriv f x : ℝ) : ℂ) := by
      have hcG : DifferentiableAt ℂ Complex.Gamma (x : ℂ) := Complex.differentiableAt_Gamma (x : ℂ) fun m h => by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hrG : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hde : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
        have h1 := hcG.hasDerivAt.comp_ofReal; rw [show (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) from funext Gamma_ofReal] at h1
        exact h1.unique hrG.hasDerivAt.ofReal_comp
      have hdf : deriv f x = deriv Real.Gamma x / Real.Gamma x := by
        simpa [f, div_eq_mul_inv, mul_comm] using ((Real.hasDerivAt_log (Gamma_pos_of_pos hx0).ne').comp x hrG.hasDerivAt).deriv
      rw [digamma_def, logDeriv_apply, hde, Gamma_ofReal, hdf, ofReal_div]
    rw [hdr, htr]; simp only [W, ofReal_add, ofReal_neg, ofReal_tsum]; congr 2; ext n; push_cast; ring
  exact ((hGa.deriv.div hGa hGne).eqOn_of_preconnected_of_frequently_eq hWa (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 / 2 : ℂ)) (by simp [U]) (by
    rw [frequently_iff]; intro S hS; obtain ⟨V, hVo, hVm, hVs⟩ := mem_nhdsWithin.mp hS
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hVo (1 / 2 : ℂ) hVm
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hVs ⟨hb (by
      rw [mem_ball, dist_eq_norm, show ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]; linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]),
      fun h0 => by have := congrArg re h0; simp at this; linarith⟩,
      hreal (1 / 2 + δ) (by linarith) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])⟩)) hw

lemma harmonic_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) - rlog N| ≤ 1 := by
  have hlo : ∀ k : ℕ, rlog ((k : ℝ) + 1) ≤ ∑ n ∈ Finset.range k, (1 : ℝ) / ((n : ℝ) + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have h1 := log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) by positivity)
      rw [log_div (by positivity) (by positivity), show ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) by field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]; ring] at h1
      linarith
  have hhi : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 1), (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 + rlog ((k : ℝ) + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have h1 := log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) by positivity)
      rw [log_div (by positivity) (by positivity), show ((k : ℝ) + 1) / ((k : ℝ) + 1 + 1) - 1 = -(1 / ((k : ℝ) + 1 + 1)) by field_simp [show ((k : ℝ) + 1 + 1) ≠ 0 by positivity]; ring] at h1
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h1 := hlo (m + 1); have h2 := hhi m
  have h3 : rlog ((m + 1 : ℕ) : ℝ) ≤ rlog (((m + 1 : ℕ) : ℝ) + 1) := log_le_log (by positivity) (by linarith)
  rw [Nat.cast_add, Nat.cast_one] at h1 h3 ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma norm_digamma_sub_log_le :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ w : ℂ, 0 < w.re → 1 ≤ ‖w‖ →
      ‖digamma w - (rlog ‖w‖ : ℂ)‖ ≤ C_ψ := by
  refine ⟨|eulerMascheroniConstant| + 6, by positivity, fun w hw hwn => ?_⟩
  let N : ℕ := Nat.ceil ‖w‖
  have hN_ge : ‖w‖ ≤ (N : ℝ) := Nat.le_ceil ‖w‖
  have hN_pos : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
  have hN_lt : (N : ℝ) < ‖w‖ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
  let a : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) - 1 / (w + n)
  have htele : HasSum (fun k : ℕ => 1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k => by linarith [one_div_le_one_div_of_le (show 0 < (k : ℝ) + N by positivity) (by linarith : (k : ℝ) + N ≤ (k : ℝ) + N + 1)]]
    have hps : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) = 1 / (N : ℝ) - 1 / ((M : ℝ) + N) := fun M => by
      induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    simp_rw [hps, one_div]
    simpa using tendsto_const_nhds.sub (show Tendsto (fun M : ℕ => ((M : ℝ) + N)⁻¹) atTop (𝓝 0) from
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htail_bd : ∀ k : ℕ, ‖a (k + N)‖ ≤ (‖w‖ + 1) * (1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1)) := fun k => by
    have hn1 : ((k + N : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + N)
    have hwn' : w + ((k + N : ℕ) : ℂ) ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) (k + N)]
    rw [show a (k + N) = (w - 1) / ((((k + N : ℕ) : ℂ) + 1) * (w + ((k + N : ℕ) : ℂ))) by dsimp [a]; field_simp [hn1, hwn']; ring,
      norm_div, norm_mul,
      show 1 / ((k : ℝ) + N) - 1 / ((k : ℝ) + N + 1) = 1 / (((k : ℝ) + N + 1) * ((k : ℝ) + N)) by
        field_simp [show (k : ℝ) + N ≠ 0 by positivity, show (k : ℝ) + N + 1 ≠ 0 by positivity]; ring, mul_one_div]
    have hd1 : ‖((k + N : ℕ) : ℂ) + 1‖ = (k : ℝ) + N + 1 := by
      rw [show ((k + N : ℕ) : ℂ) + 1 = ((((k : ℝ) + N + 1 : ℝ) : ℂ)) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hd2 : (k : ℝ) + N ≤ ‖w + ((k + N : ℕ) : ℂ)‖ := by have := re_le_norm (w + ((k + N : ℕ) : ℂ)); rw [Nat.cast_add]; simp at this; linarith
    exact div_le_div₀ (by positivity) (by simpa using norm_sub_le w 1) (by positivity) (by rw [hd1]; exact mul_le_mul_of_nonneg_left hd2 (by positivity))
  have hsn : Summable (fun k : ℕ => ‖a (k + N)‖) := (htele.summable.mul_left (‖w‖ + 1)).of_nonneg_of_le (fun _ => norm_nonneg _) htail_bd
  have hsum_a : Summable a := (summable_nat_add_iff N).mp hsn.of_norm
  have htail : ‖∑' k : ℕ, a (k + N)‖ ≤ 2 := by
    refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum htail_bd (htele.summable.mul_left (‖w‖ + 1))).trans ?_)
    rw [tsum_mul_left, htele.tsum_eq, mul_one_div, div_le_iff₀ hN_posR]; linarith
  let wS : ℂ := ∑ n ∈ Finset.range N, (1 : ℂ) / (w + (n : ℂ))
  let hS : ℂ := (∑ n ∈ Finset.range N, (1 : ℂ) / ((n : ℂ) + 1)) - (rlog ‖w‖ : ℂ)
  have hwS : ‖wS‖ ≤ 2 := (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ => (1 : ℝ) / ‖w‖) fun n _ => by
    rw [norm_div, norm_one]
    have hnorm : ‖w‖ ≤ ‖w + (n : ℂ)‖ := by
      rw [Complex.norm_def, Complex.norm_def]; refine sqrt_le_sqrt ?_
      simp only [normSq_apply, add_re, natCast_re, add_im, natCast_im, add_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_div_le_one_div_of_le (by linarith) hnorm).trans (by simp [div_eq_mul_inv]; exact (div_le_iff₀ (by linarith)).mpr (by linarith))
  have hhS : ‖hS‖ ≤ 2 := by
    rw [show hS = (((∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) - rlog ‖w‖ : ℝ) : ℂ) by dsimp [hS]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    have hld : |rlog (N : ℝ) - rlog ‖w‖| ≤ 1 := by
      rw [← log_div hN_posR.ne' (by linarith), abs_of_nonneg (log_nonneg ((one_le_div (by linarith)).mpr hN_ge))]
      exact (log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith : (N : ℝ) ≤ 2 * ‖w‖))).trans
        ((log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
    have htr := abs_add_le ((∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) - rlog N) (rlog N - rlog ‖w‖)
    rw [sub_add_sub_cancel] at htr; linarith [harmonic_sub_log_le hN_pos]
  rw [digamma_weierstrass hw, ← hsum_a.sum_add_tsum_nat_add N,
    show -(eulerMascheroniConstant : ℂ) + ((∑ n ∈ Finset.range N, a n) + ∑' k : ℕ, a (k + N)) - (rlog ‖w‖ : ℂ) =
      (-(eulerMascheroniConstant : ℂ) + hS) + (-wS) + ∑' k : ℕ, a (k + N) by simp only [a, hS, wS, Finset.sum_sub_distrib]; ring]
  have h1 := norm_add_le ((-(eulerMascheroniConstant : ℂ) + hS) + (-wS)) (∑' k : ℕ, a (k + N))
  have h2 := norm_add_le (-(eulerMascheroniConstant : ℂ) + hS) (-wS)
  have h3 := norm_add_le (-(eulerMascheroniConstant : ℂ)) hS
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h3; rw [norm_neg] at h2; linarith

lemma logDeriv_Gammaℝ_eq {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = (1 / 2 : ℂ) * (-(rlog π : ℂ) + digamma (s / 2)) := by
  have h1_ne : (π : ℂ) ^ (-s / 2) ≠ 0 := by rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)]; exact Complex.exp_ne_zero _
  have h2_ne : Complex.Gamma (s / 2) ≠ 0 := Gamma_ne_zero fun m h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd1 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2)) ((π : ℂ) ^ (-s / 2) * (rlog π : ℂ) * (-1 / 2)) s := by
    have hcp := (by simpa using (hasDerivAt_id s).neg.div_const 2 : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) s).const_cpow
      (c := (π : ℂ)) (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
    rwa [← ofReal_log pi_pos.le] at hcp
  have hd2 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2)) (deriv Complex.Gamma (s / 2) * (1 / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) fun m h => by have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt.comp s
      (by simpa using (hasDerivAt_id s).div_const 2)
  rw [show Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from funext Gammaℝ_def,
    logDeriv_mul s h1_ne h2_ne hd1.differentiableAt hd2.differentiableAt, logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv, digamma_def, logDeriv_apply]
  field_simp [h1_ne, h2_ne]

lemma norm_logDeriv_Gammaℝ_sub_le :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ s : ℂ, 0 < s.re → 2 ≤ ‖s‖ →
      ‖logDeriv Gammaℝ s - (1 / 2 : ℂ) * (rlog (‖s‖ / 2) : ℂ)‖ ≤ C_G := by
  obtain ⟨C_ψ, hC_ψ, hψ⟩ := norm_digamma_sub_log_le
  refine ⟨(C_ψ + |rlog π|) / 2, by positivity, fun s hs hsn => ?_⟩
  rw [logDeriv_Gammaℝ_eq hs,
    show (1 / 2 : ℂ) * (-(rlog π : ℂ) + digamma (s / 2)) - (1 / 2 : ℂ) * (rlog (‖s‖ / 2) : ℂ) =
      (1 / 2 : ℂ) * (-(rlog π : ℂ) + (digamma (s / 2) - (rlog ‖s / 2‖ : ℂ))) by rw [norm_div, Complex.norm_ofNat]; ring,
    norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
  have h1 := hψ (s / 2) (by simp; linarith) (by rw [norm_div, Complex.norm_ofNat]; linarith)
  have h2 := norm_add_le (-(rlog π : ℂ)) (digamma (s / 2) - (rlog ‖s / 2‖ : ℂ))
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h2; linarith

lemma norm_logDeriv_Gammaℝ_top_le :
    ∃ C_Gt : ℝ, 0 < C_Gt ∧ ∀ T : ℝ, 5 ≤ T → ∀ x ∈ Icc (1 / 2 : ℝ) 2,
      ‖logDeriv Gammaℝ ((x : ℂ) + (T : ℂ) * I)‖ ≤ C_Gt * rlog (T + 2) := by
  obtain ⟨C_G, hC_G, hG⟩ := norm_logDeriv_Gammaℝ_sub_le
  refine ⟨C_G + 1, by positivity, fun T hT x hx => ?_⟩
  let s : ℂ := (x : ℂ) + (T : ℂ) * I
  have hsn : 2 ≤ ‖s‖ := by have := abs_im_le_norm s; simp [s] at this; rw [abs_of_pos (by linarith)] at this; linarith
  have hsub := hG s (by simp [s]; linarith [hx.1]) hsn
  have hle : ‖s‖ / 2 ≤ T + 2 := by
    have := norm_le_abs_re_add_abs_im s; simp [s] at this
    rw [abs_of_pos (by linarith [hx.1]), abs_of_pos (by linarith)] at this; linarith [hx.2]
  have hlog_nn : 0 ≤ rlog (‖s‖ / 2) := log_nonneg (by linarith)
  have hlog_le : rlog (‖s‖ / 2) ≤ rlog (T + 2) := log_le_log (by linarith) hle
  have h1 : 1 ≤ rlog (T + 2) := by have := exp_one_lt_d9; rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith)
  have htri := norm_add_le (logDeriv Gammaℝ s - (1 / 2 : ℂ) * (rlog (‖s‖ / 2) : ℂ)) ((1 / 2 : ℂ) * (rlog (‖s‖ / 2) : ℂ))
  rw [sub_add_cancel, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn] at htri
  nlinarith

lemma continuous_logDeriv_Gammaℝ_vert :
    Continuous (fun y : ℝ => logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I)) := by
  have hGa : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := DifferentiableOn.analyticOnNhd (fun z hz =>
    (Complex.differentiableAt_Gamma z fun m h => by have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)
  have hdc : ContinuousOn digamma {z : ℂ | 0 < z.re} := (hGa.deriv.div hGa fun z hz => Gamma_ne_zero fun m h => by
    have hz' : 0 < z.re := hz; have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).continuousOn
  rw [show (fun y : ℝ => logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I)) =
    fun y : ℝ => (1 / 2 : ℂ) * (-(rlog π : ℂ) + digamma (((2 : ℂ) + (y : ℂ) * I) / 2)) from funext fun _ => logDeriv_Gammaℝ_eq (by simp)]
  exact continuous_const.mul (continuous_const.add (hdc.comp_continuous (by fun_prop) fun _ => by simp))

lemma integral_re_logDeriv_Gammaℝ :
    ∃ C_Gi : ℝ, 0 < C_Gi ∧ ∀ T : ℝ, 2 ≤ T →
      |(∫ y in (0 : ℝ)..T, (logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I)).re) - (1 / 2) * T * rlog T| ≤ C_Gi * T := by
  obtain ⟨C_G, hC_G, hG⟩ := norm_logDeriv_Gammaℝ_sub_le
  refine ⟨C_G + 3, by positivity, fun T hT => ?_⟩
  let z (y : ℝ) : ℂ := (2 : ℂ) + (y : ℂ) * I
  let g (y : ℝ) : ℝ := (logDeriv Gammaℝ (z y)).re
  have hg_cont : Continuous g := continuous_re.comp continuous_logDeriv_Gammaℝ_vert
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 1) (hg_cont.intervalIntegrable (μ := volume) 1 T)
  have hge2 : ∀ y : ℝ, 2 ≤ ‖z y‖ := fun y => by simpa [z] using re_le_norm (z y)
  have hgG : ∀ y : ℝ, |g y - 1 / 2 * rlog (‖z y‖ / 2)| ≤ C_G := fun y => by
    have h1 := (abs_re_le_norm _).trans (hG (z y) (by simp [z]) (hge2 y))
    simp only [sub_re, mul_re, one_div, ofReal_re, ofReal_im, mul_zero, sub_zero] at h1
    rwa [show ((2 : ℂ)⁻¹).re = 1 / 2 by simp] at h1
  have h01 : |∫ y in (0 : ℝ)..1, g y| ≤ C_G + 1 := (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans <|
    (intervalIntegral.integral_mono_on (g := fun _ => C_G + 1) (by norm_num) (hg_cont.abs.intervalIntegrable 0 1) intervalIntegrable_const fun y hy => by
      have hn : ‖z y‖ / 2 ≤ 2 := by have := norm_le_abs_re_add_abs_im (z y); simp [z] at this; rw [abs_of_nonneg hy.1] at this; linarith [hy.2]
      have hl : |rlog (‖z y‖ / 2)| ≤ 1 := by
        rw [abs_of_nonneg (log_nonneg (by linarith [hge2 y]))]
        exact (log_le_log (by linarith [hge2 y]) hn).trans ((log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
      have hsub := abs_sub_abs_le_abs_sub (g y) (1 / 2 * rlog (‖z y‖ / 2))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsub; linarith [hgG y]).trans_eq (by simp)
  have hci : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * rlog y) volume 1 T :=
    (continuousOn_const.mul (continuousOn_log.mono fun y hy => by rw [uIcc_of_le (by linarith)] at hy; exact ne_of_gt (by linarith [hy.1]))).intervalIntegrable
  have hlog_int : ∫ y in (1 : ℝ)..T, (1 / 2 : ℝ) * rlog y = (1 / 2) * (T * rlog T - T + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (1 / 2 : ℝ) * (x * rlog x - x)) (fun y hy => by
      rw [uIcc_of_le (by linarith)] at hy; have hy0 : y ≠ 0 := by linarith [hy.1]
      simpa [mul_inv_cancel₀ hy0] using (((hasDerivAt_id y).mul (Real.hasDerivAt_log hy0)).sub (hasDerivAt_id y)).const_mul (1 / 2 : ℝ)) hci]
    simp; ring
  have h1T : |(∫ y in (1 : ℝ)..T, g y) - (1 / 2) * (T * rlog T - T + 1)| ≤ (C_G + 1) * (T - 1) := by
    rw [← hlog_int, ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable 1 T) hci]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans <|
      (intervalIntegral.integral_mono_on (g := fun _ => C_G + 1) (by linarith) ((hg_cont.intervalIntegrable 1 T).sub hci).abs intervalIntegrable_const fun y hy => ?_).trans_eq (by simp; ring)
    have hlo : y / 2 ≤ ‖z y‖ / 2 := by have := abs_im_le_norm (z y); simp [z] at this; rw [abs_of_pos (by linarith [hy.1])] at this; linarith
    have hhi : ‖z y‖ / 2 ≤ 2 * y := by have := norm_le_abs_re_add_abs_im (z y); simp [z] at this; rw [abs_of_pos (by linarith [hy.1])] at this; linarith [hy.1]
    have hld : |rlog (‖z y‖ / 2) - rlog y| ≤ 1 := by
      rw [← log_div (by linarith [hge2 y]) (by linarith [hy.1]), abs_le]
      have hd1 : 1 / 2 ≤ (‖z y‖ / 2) / y := (le_div_iff₀ (by linarith [hy.1])).mpr (by linarith)
      have hd2 : (‖z y‖ / 2) / y ≤ 2 := (div_le_iff₀ (by linarith [hy.1])).mpr (by linarith)
      have hl2 : rlog 2 ≤ 1 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      refine ⟨?_, (log_le_log (by linarith) hd2).trans hl2⟩
      have : -rlog 2 = rlog (1 / 2) := by dsimp [rlog]; rw [log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
      linarith [log_le_log (by norm_num) hd1]
    have htr := abs_add_le (g y - 1 / 2 * rlog (‖z y‖ / 2)) (1 / 2 * (rlog (‖z y‖ / 2) - rlog y))
    rw [show (g y - 1 / 2 * rlog (‖z y‖ / 2)) + 1 / 2 * (rlog (‖z y‖ / 2) - rlog y) = g y - 1 / 2 * rlog y by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htr
    linarith [hgG y]
  rw [show (∫ y in (0 : ℝ)..T, g y) - (1 / 2) * T * rlog T =
    (∫ y in (0 : ℝ)..1, g y) + ((∫ y in (1 : ℝ)..T, g y) - (1 / 2) * (T * rlog T - T + 1)) + (1 / 2 - T / 2) by rw [← hsplit]; ring]
  have ha1 := abs_add_le ((∫ y in (0 : ℝ)..1, g y) + ((∫ y in (1 : ℝ)..T, g y) - (1 / 2) * (T * rlog T - T + 1))) (1 / 2 - T / 2)
  have ha2 := abs_add_le (∫ y in (0 : ℝ)..1, g y) ((∫ y in (1 : ℝ)..T, g y) - (1 / 2) * (T * rlog T - T + 1))
  have ha3 : |1 / 2 - T / 2| = T / 2 - 1 / 2 := by rw [abs_of_nonpos (by linarith)]; ring
  nlinarith

/- Section 5: Rectangle Contour Integral, Argument Principle for Xi, and RvM O(T) -/

def rectInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  ((∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I)) - (∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I))) +
    I * ((∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I)) - (∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I)))

def rectEdge (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ :=
  {z | (z.re ∈ uIcc x₁ x₂ ∧ (z.im = y₁ ∨ z.im = y₂)) ∨ ((z.re = x₁ ∨ z.re = x₂) ∧ z.im ∈ uIcc y₁ y₂)}

lemma rectInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) :
    rectInt f x₁ x₂ y₁ y₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I) (by simpa using hf)
  simp only [smul_eq_mul, add_re, ofReal_re, mul_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_zero, add_zero, add_im, zero_add] at h
  unfold rectInt; linear_combination h

lemma rectInt_congr {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (h : EqOn f g (rectEdge x₁ x₂ y₁ y₂)) : rectInt f x₁ x₂ y₁ y₂ = rectInt g x₁ x₂ y₁ y₂ := by
  unfold rectInt
  have hb : ∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I) = ∫ x in x₁..x₂, g ((x : ℂ) + (y₁ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx => h (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have ht : ∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I) = ∫ x in x₁..x₂, g ((x : ℂ) + (y₂ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x hx => h (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have hr : ∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I) = ∫ y in y₁..y₂, g ((x₂ : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y hy => h (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
  have hl : ∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I) = ∫ y in y₁..y₂, g ((x₁ : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y hy => h (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
  rw [hb, ht, hr, hl]

lemma rectInt_add {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ContinuousOn f (rectEdge x₁ x₂ y₁ y₂)) (hg : ContinuousOn g (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt (fun s => f s + g s) x₁ x₂ y₁ y₂ = rectInt f x₁ x₂ y₁ y₂ + rectInt g x₁ x₂ y₁ y₂ := by
  have h1 : ∀ y, (y = y₁ ∨ y = y₂) → IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
    fun y hy => (hf.comp (by fun_prop) fun x hx => Or.inl ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h2 : ∀ y, (y = y₁ ∨ y = y₂) → IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume x₁ x₂ :=
    fun y hy => (hg.comp (by fun_prop) fun x hx => Or.inl ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h3 : ∀ x, (x = x₁ ∨ x = x₂) → IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    fun x hx => (hf.comp (by fun_prop) fun y hy => Or.inr ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  have h4 : ∀ x, (x = x₁ ∨ x = x₂) → IntervalIntegrable (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    fun x hx => (hg.comp (by fun_prop) fun y hy => Or.inr ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable
  unfold rectInt
  rw [intervalIntegral.integral_add (h1 y₁ (Or.inl rfl)) (h2 y₁ (Or.inl rfl)),
    intervalIntegral.integral_add (h1 y₂ (Or.inr rfl)) (h2 y₂ (Or.inr rfl)),
    intervalIntegral.integral_add (h3 x₂ (Or.inr rfl)) (h4 x₂ (Or.inr rfl)),
    intervalIntegral.integral_add (h3 x₁ (Or.inl rfl)) (h4 x₁ (Or.inl rfl))]; ring

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectInt (fun s => c * f s) x₁ x₂ y₁ y₂ = c * rectInt f x₁ x₂ y₁ y₂ := by
  unfold rectInt; simp only [intervalIntegral.integral_const_mul]; ring

lemma rectInt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (rectEdge x₁ x₂ y₁ y₂)) :
    rectInt (fun z => ∑ i ∈ s, f i z) x₁ x₂ y₁ y₂ = ∑ i ∈ s, rectInt (f i) x₁ x₂ y₁ y₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectInt]
  | @insert a t ha ih =>
    have heq : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    have hct : ContinuousOn (fun z => ∑ i ∈ t, f i z) (rectEdge x₁ x₂ y₁ y₂) :=
      continuousOn_finsetSum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [heq, rectInt_add (hf a (Finset.mem_insert_self a t)) hct,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma log_sub_log_rot {w : ℂ} (hre : 0 < w.re) (him : w.im < 0) :
    Complex.log (w * I) - Complex.log w = (π / 2 : ℂ) * I := by
  rw [Complex.log, Complex.log]
  have hnorm : ‖w * I‖ = ‖w‖ := by rw [norm_mul, norm_I, mul_one]
  have harg_lt0 : w.arg < 0 := arg_neg_iff.mpr him
  have harg_gt : -(π / 2) < w.arg := (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).1
  have harg_mul : (w * I).arg = w.arg + π / 2 := by
    have hw_ne : w ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hprod : w * I = (‖w * I‖ : ℂ) * cexp (((w.arg + π / 2 : ℝ) : ℂ) * I) := by
      rw [hnorm, show (((w.arg + π / 2 : ℝ) : ℂ) * I) = (w.arg : ℂ) * I + (π / 2 : ℂ) * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc, norm_mul_exp_arg_mul_I]
    have h2 := arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr (mul_ne_zero hw_ne I_ne_zero))
      (show w.arg + π / 2 ∈ Ioc (-π) π from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    rw [← Complex.exp_mul_I, ← hprod] at h2; exact h2
  rw [hnorm, harg_mul]; push_cast; ring

lemma rectInt_inv_sub {a : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < a.re) (hx₂ : a.re < x₂) (hy₁ : y₁ < a.im) (hy₂ : a.im < y₂) :
    rectInt (fun s => (s - a)⁻¹) x₁ x₂ y₁ y₂ = 2 * π * I := by
  have hftc : ∀ (c d z₀ : ℂ) (t₁ t₂ : ℝ), (∀ t ∈ uIcc t₁ t₂, 0 < (c * (z₀ + d * (t : ℂ) - a)).re) →
      d * ∫ t in t₁..t₂, (z₀ + d * (t : ℂ) - a)⁻¹ =
        Complex.log (c * (z₀ + d * (t₂ : ℂ) - a)) - Complex.log (c * (z₀ + d * (t₁ : ℂ) - a)) := fun c d z₀ t₁ t₂ hpos => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Complex.log (c * (z₀ + d * (t : ℂ) - a))) (fun t ht => ?_)
      (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht h0 => by
        have := hpos t ht; rw [h0, mul_zero, zero_re] at this; exact lt_irrefl 0 this)).intervalIntegrable
    have h1 : HasDerivAt (fun s : ℝ => c * (z₀ + d * (s : ℂ) - a)) (c * d) t := by
      simpa using ((((ofRealCLM.hasDerivAt (x := t)).const_mul d).const_add z₀).sub_const a).const_mul c
    have h2 := ((hasDerivAt_log (Or.inl (hpos t ht))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
    change HasDerivAt _ ((c * d) * (c * (z₀ + d * (t : ℂ) - a))⁻¹) t at h2
    have hc0 : c ≠ 0 := fun h0 => by have := hpos t ht; simp [h0] at this
    rwa [mul_inv, mul_comm c d, mul_assoc, ← mul_assoc c, mul_inv_cancel₀ hc0, one_mul] at h2
  have hx : ∀ (c : ℂ) (y : ℝ), (∀ x ∈ uIcc x₁ x₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      ∫ x in x₁..x₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ = Complex.log (c * ((x₂ : ℂ) + (y : ℂ) * I - a)) - Complex.log (c * ((x₁ : ℂ) + (y : ℂ) * I - a)) :=
    fun c y h => by simpa [add_comm] using hftc c 1 ((y : ℂ) * I) x₁ x₂ (by simpa [add_comm] using h)
  have hy : ∀ (c : ℂ) (x : ℝ), (∀ y ∈ uIcc y₁ y₂, 0 < (c * ((x : ℂ) + (y : ℂ) * I - a)).re) →
      I * ∫ y in y₁..y₂, ((x : ℂ) + (y : ℂ) * I - a)⁻¹ = Complex.log (c * ((x : ℂ) + (y₂ : ℂ) * I - a)) - Complex.log (c * ((x : ℂ) + (y₁ : ℂ) * I - a)) :=
    fun c x h => by simpa [mul_comm I] using hftc c I (x : ℂ) y₁ y₂ (by simpa [mul_comm I] using h)
  unfold rectInt
  rw [mul_sub, hx I y₁ (fun _ _ => by simp; linarith), hx (-I) y₂ (fun _ _ => by simp; linarith),
    hy 1 x₂ (fun _ _ => by simp; linarith), hy (-1) x₁ (fun _ _ => by simp; linarith)]
  have h1 := log_sub_log_rot (w := -I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  have h2 := log_sub_log_rot (w := -1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  have h3 := log_sub_log_rot (w := I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  have h4 := log_sub_log_rot (w := 1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a)) (by simp; linarith) (by simp; linarith)
  rw [show -I * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) * I = 1 * ((x₂ : ℂ) + (y₂ : ℂ) * I - a) by ring_nf; simp [I_sq]; ring] at h1
  rw [show -1 * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) * I = -I * ((x₁ : ℂ) + (y₂ : ℂ) * I - a) by ring] at h2
  rw [show I * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) * I = -1 * ((x₁ : ℂ) + (y₁ : ℂ) * I - a) by ring_nf; simp [I_sq]; ring] at h3
  rw [show 1 * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) * I = I * ((x₂ : ℂ) + (y₁ : ℂ) * I - a) by ring] at h4
  linear_combination h1 + h2 + h3 + h4

lemma logDeriv_Xi_one_sub (s : ℂ) : logDeriv Xi (1 - s) = -logDeriv Xi s := by
  have h1 : HasDerivAt (Xi ∘ fun z => 1 - z) (-deriv Xi (1 - s)) s := by
    simpa using (differentiable_Xi (1 - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1)
  rw [show (Xi ∘ fun z => 1 - z) = Xi from funext Xi_one_sub] at h1
  rw [logDeriv_apply, logDeriv_apply, Xi_one_sub s,
    show deriv Xi (1 - s) = -deriv Xi s by linear_combination h1.deriv, neg_div]

lemma logDeriv_Xi_conj (s : ℂ) : logDeriv Xi (conj s) = conj (logDeriv Xi s) := by
  have h0 : HasDerivAt Xi (deriv Xi s) (conj (conj s)) := by
    rw [conj_conj]; exact (differentiable_Xi s).hasDerivAt
  have h1 := hasDerivAt_conj_conj h0
  rw [show (fun z => conj (Xi (conj z))) = Xi from funext fun z => by rw [Xi_conj, conj_conj]] at h1
  rw [logDeriv_apply, logDeriv_apply, h1.deriv, Xi_conj, map_div₀]

lemma logDeriv_Xi_eq {s : ℂ} (hre : 0 < s.re) (h1 : s ≠ 1) (hζ : rZ s ≠ 0) :
    logDeriv Xi s = 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s + logDeriv rZ s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hΓ_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  have hΓ_d : DifferentiableAt ℂ Gammaℝ s := by
    have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) :=
      Complex.differentiableAt_Gamma (s / 2) fun m h => by
        have := congrArg re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcp : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ (-w / 2)) s :=
      ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (by exact_mod_cast pi_ne_zero)))
    rw [show Gammaℝ = fun w : ℂ => (π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from funext Gammaℝ_def]
    exact hcp.mul (hG.comp s (differentiableAt_id.div_const 2))
  have hζ_d : DifferentiableAt ℂ rZ s := differentiableAt_riemannZeta h1
  have hev : Xi =ᶠ[𝓝 s] fun w => (w * (w - 1) * Gammaℝ w) * rZ w := by
    filter_upwards [((isOpen_lt continuous_const continuous_re).inter isOpen_ne).mem_nhds ⟨hre, h1⟩] with w hw
    exact Xi_eq_zeta hw.1 hw.2
  have hld : logDeriv Xi s = logDeriv (fun w => (w * (w - 1) * Gammaℝ w) * rZ w) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hm1 := logDeriv_mul (f := fun w : ℂ => w * (w - 1) * Gammaℝ w) (g := rZ) s
    (mul_ne_zero (mul_ne_zero hs0 hs1) hΓ_ne) hζ
    ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hΓ_d) hζ_d
  have hm2 := logDeriv_mul (f := fun w : ℂ => w * (w - 1)) (g := Gammaℝ) s
    (mul_ne_zero hs0 hs1) hΓ_ne (differentiableAt_id.mul (differentiableAt_id.sub_const 1)) hΓ_d
  have hm3 := logDeriv_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1) s
    hs0 hs1 differentiableAt_id (differentiableAt_id.sub_const 1)
  rw [hld, hm1, hm2, hm3]
  simp only [logDeriv_apply, deriv_id'', deriv_sub_const_fun, one_div]

lemma rectInt_logDeriv_Xi {T : ℝ} (hT : 0 < T)
    (hnoT : ∀ z : ℂ, z.im = T → Xi z ≠ 0) (hnoNT : ∀ z : ℂ, z.im = -T → Xi z ≠ 0) :
    rectInt (logDeriv Xi) (-1) 2 (-T) T =
      2 * π * I * ((2 * N rZ 0 T +
        Complex.zeroCountOn rZ {s | 0 < s.re ∧ s.re < 1 ∧ s.im = 0} : ℕ) : ℂ) := by
  classical
  let U : Set ℂ := {z : ℂ | -2 < z.re ∧ z.re < 3 ∧ -(T + 1) < z.im ∧ z.im < T + 1}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  let K : Set ℂ := Icc (-2 : ℝ) 3 ×ℂ Icc (-(T + 1)) (T + 1)
  have hUK : U ⊆ K := fun _ h => ⟨⟨h.1.le, h.2.1.le⟩, ⟨h.2.2.1.le, h.2.2.2.le⟩⟩
  have hXa : AnalyticOnNhd ℂ Xi K := fun z _ => differentiable_Xi.analyticAt z
  have hdi : ∀ {u}, MeromorphicOn.divisor Xi U u ≠ 0 ↔ u ∈ U ∧ Xi u = 0 :=
    divisor_ne_zero_iff_of_analyticOnNhd (hXa.mono hUK) (fun u _ => analyticOrderAt_Xi_ne_top u)
  have hfinU : (MeromorphicOn.divisor Xi U).support.Finite :=
    ((MeromorphicOn.divisor Xi K).finiteSupport (isCompact_Icc.reProdIm isCompact_Icc)).subset fun _ hz =>
      (divisor_ne_zero_iff_of_analyticOnNhd hXa (fun u _ => analyticOrderAt_Xi_ne_top u)).mpr ⟨hUK (hdi.mp hz).1, (hdi.mp hz).2⟩
  obtain ⟨g, hg_an, hg_ne, hfac⟩ := extract_zeros_on_open hUo (hXa.mono hUK) (fun u _ => analyticOrderAt_Xi_ne_top u) hfinU
  let S := hfinU.toFinset
  let S_in := S.filter (fun ρ => |ρ.im| < T)
  let S_out := S.filter (fun ρ => ¬ |ρ.im| < T)
  let E := rectEdge (-1) 2 (-T) T
  let Rbox : Set ℂ := uIcc (-1 : ℝ) 2 ×ℂ uIcc (-T) T
  let m := ordN Xi
  have hS0 : ∀ ρ ∈ S, ρ ∈ U ∧ Xi ρ = 0 := fun _ h => hdi.mp (hfinU.mem_toFinset.mp h)
  have hRU : Rbox ⊆ U := fun z hz => by
    have hx : z.re ∈ Icc (-1 : ℝ) 2 := by simpa [Rbox, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] using hz.1
    have hy : z.im ∈ Icc (-T) T := by simpa [Rbox, uIcc_of_le (by linarith : -T ≤ T)] using hz.2
    exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hy.1], by linarith [hy.2]⟩
  have hER : E ⊆ Rbox := fun z hz => by
    rcases hz with ⟨hx, h | h⟩ | ⟨h | h, hy⟩
    · exact ⟨hx, by simp only [mem_preimage, h]; exact left_mem_uIcc⟩
    · exact ⟨hx, by simp only [mem_preimage, h]; exact right_mem_uIcc⟩
    · exact ⟨by simp only [mem_preimage, h]; exact left_mem_uIcc, hy⟩
    · exact ⟨by simp only [mem_preimage, h]; exact right_mem_uIcc, hy⟩
  have hEn : ∀ z ∈ E, Xi z ≠ 0 := fun z hz => by
    rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
    · exact hnoNT z h
    · exact hnoT z h
    · exact Xi_ne_zero_of_re_le_zero (by linarith)
    · exact Xi_ne_zero_of_one_le_re (by linarith)
  let h_holo : ℂ → ℂ := fun z => logDeriv g z + ∑ ρ ∈ S_out, (m ρ : ℂ) * (z - ρ)⁻¹
  have hhd : DifferentiableOn ℂ h_holo Rbox :=
    DifferentiableOn.add (fun z hz => ((hg_an.deriv z (hRU hz)).differentiableAt.div (hg_an z (hRU hz)).differentiableAt (hg_ne z (hRU hz))).differentiableWithinAt)
      (DifferentiableOn.fun_sum fun ρ hρ => (differentiableOn_const _).mul ((differentiableOn_id.sub_const ρ).inv fun z hz h0 => by
        have hρ0 := (hS0 ρ (Finset.mem_filter.mp hρ).1).2
        have hρge : T ≤ |ρ.im| := not_lt.mp (Finset.mem_filter.mp hρ).2
        have hy : z.im ∈ Icc (-T) T := by simpa [Rbox, uIcc_of_le (by linarith : -T ≤ T)] using hz.2
        have hzr : z = ρ := sub_eq_zero.mp h0; rw [hzr] at hy
        rcases le_or_gt 0 ρ.im with h | h
        · rw [abs_of_nonneg h] at hρge; exact hnoT ρ (by linarith [hy.2]) hρ0
        · rw [abs_of_neg h] at hρge; exact hnoNT ρ (by linarith [hy.1]) hρ0))
  have hcongr : EqOn (logDeriv Xi) (fun z => h_holo z + ∑ ρ ∈ S_in, (m ρ : ℂ) * (z - ρ)⁻¹) E := fun z hz => by
    have hzU := hRU (hER hz)
    have hzr : ∀ ρ ∈ S, z - ρ ≠ 0 := fun ρ hρ h0 => hEn z hz (sub_eq_zero.mp h0 ▸ (hS0 ρ hρ).2)
    have hev : Xi =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ m ρ) * g w := by filter_upwards [hUo.mem_nhds hzU] with w hw; exact hfac w hw
    have hld1 : logDeriv Xi z = logDeriv (fun w => (∏ ρ ∈ S, (w - ρ) ^ m ρ) * g w) z := by rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    have hldP : logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ) z = ∑ ρ ∈ S, (m ρ : ℂ) * (z - ρ)⁻¹ := by
      rw [show logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ) z = ∑ ρ ∈ S, logDeriv (fun w => (w - ρ) ^ m ρ) z from
        logDeriv_finset_prod S (fun ρ _ => (differentiableAt_id.sub_const ρ).pow _) (fun ρ hρ => pow_ne_zero _ (hzr ρ hρ))]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ m ρ) ((m ρ : ℂ) * (z - ρ) ^ (m ρ - 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const ρ).fun_pow (m ρ)
      rw [logDeriv_apply, hd.deriv]; cases hm : m ρ with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ]; field_simp [hzr ρ hρ, pow_ne_zero k (hzr ρ hρ)]
    have hPd : DifferentiableAt ℂ (fun w => ∏ ρ ∈ S, (w - ρ) ^ m ρ) z :=
      DifferentiableAt.fun_finsetProd fun ρ _ => (differentiableAt_id.sub_const ρ).pow _
    rw [hld1, logDeriv_mul z (Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzr ρ hρ)) (hg_ne z hzU)
      hPd (hg_an z hzU).differentiableAt, hldP, ← Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im| < T)]
    dsimp only [h_holo, S_in, S_out]; ring
  have hSc : ∀ ρ ∈ S_in, ContinuousOn (fun z : ℂ => (m ρ : ℂ) * (z - ρ)⁻¹) E := fun ρ hρ =>
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun z hz h0 =>
      hEn z hz (sub_eq_zero.mp h0 ▸ (hS0 ρ (Finset.mem_filter.mp hρ).1).2))
  have hrect : rectInt (logDeriv Xi) (-1) 2 (-T) T = 2 * π * I * ((∑ ρ ∈ S_in, m ρ : ℕ) : ℂ) := by
    rw [rectInt_congr hcongr, rectInt_add (hhd.continuousOn.mono hER) (continuousOn_finsetSum S_in hSc),
      rectInt_eq_zero_of_differentiableOn hhd, zero_add, rectInt_finset_sum S_in hSc,
      Finset.sum_congr rfl fun ρ hρ => show rectInt (fun z => (m ρ : ℂ) * (z - ρ)⁻¹) (-1) 2 (-T) T = 2 * π * I * (m ρ : ℂ) from by
        have hρ0 := (Xi_eq_zero_iff ρ).mp (hS0 ρ (Finset.mem_filter.mp hρ).1).2
        have hρim := abs_lt.mp (Finset.mem_filter.mp hρ).2
        rw [rectInt_const_mul, rectInt_inv_sub (by linarith [hρ0.1]) (by linarith [hρ0.2.1]) hρim.1 hρim.2]; ring,
      ← Finset.mul_sum, Nat.cast_sum]
  rw [hrect]; congr 1; norm_cast
  let S_pos := S_in.filter (fun ρ => 0 < ρ.im)
  let S_neg := S_in.filter (fun ρ => ρ.im < 0)
  let S_zero := S_in.filter (fun ρ => ρ.im = 0)
  have hpart : ∑ ρ ∈ S_in, m ρ = (∑ ρ ∈ S_pos, m ρ) + (∑ ρ ∈ S_neg, m ρ) + (∑ ρ ∈ S_zero, m ρ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_in (fun ρ => 0 < ρ.im) m,
      ← Finset.sum_filter_add_sum_filter_not (S_in.filter (fun ρ => ¬ 0 < ρ.im)) (fun ρ => ρ.im < 0) m,
      show (S_in.filter (fun ρ => ¬ 0 < ρ.im)).filter (fun ρ => ρ.im < 0) = S_neg from by
        ext ρ; simp only [S_neg, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, not_lt.mpr h.2.le⟩, h.2⟩⟩,
      show (S_in.filter (fun ρ => ¬ 0 < ρ.im)).filter (fun ρ => ¬ ρ.im < 0) = S_zero from by
        ext ρ; simp only [S_zero, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, le_antisymm (not_lt.mp h.1.2) (not_lt.mp h.2)⟩,
          fun h => ⟨⟨h.1, by linarith [h.2]⟩, by linarith [h.2]⟩⟩]; ring
  have hS_in_iff : ∀ ρ : ℂ, ρ ∈ S_in ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ rZ ρ = 0 := fun ρ => by
    simp only [S_in, S, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨hd, hi⟩ => let h0 := (Xi_eq_zero_iff ρ).mp (hdi.mp hd).2; ⟨h0.1, h0.2.1, hi, h0.2.2⟩,
      fun ⟨hr0, hr1, hi, hζ0⟩ => ⟨hdi.mpr ⟨⟨by linarith, by linarith, by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩,
        (Xi_eq_zero_iff ρ).mpr ⟨hr0, hr1, hζ0⟩⟩, hi⟩⟩
  have hpos_eq : ∑ ρ ∈ S_pos, m ρ = N rZ 0 T := by
    unfold N Complex.zeroCountOn
    have hsup : Function.support ((nontrivialZeros rZ 0 T).indicator (ordN rZ)) ⊆ S_pos := fun ρ hρ => by
      have hmem : ρ ∈ nontrivialZeros rZ 0 T := by by_contra h; exact hρ (indicator_of_notMem h _)
      obtain ⟨hζ0, hr0, hr1, hi0, hi1⟩ := hmem
      have hilt : ρ.im < T := lt_of_le_of_ne hi1 fun h => hnoT ρ h ((Xi_eq_zero_iff ρ).mpr ⟨hr0, hr1, hζ0⟩)
      rw [Finset.mem_coe, Finset.mem_filter, hS_in_iff]; exact ⟨⟨hr0, hr1, abs_lt.mpr ⟨by linarith, hilt⟩, hζ0⟩, hi0⟩
    rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsup]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨h1, hi0⟩ := Finset.mem_filter.mp hρ; obtain ⟨hr0, hr1, him, hζ0⟩ := (hS_in_iff ρ).mp h1
    have hmem : ρ ∈ nontrivialZeros rZ 0 T := ⟨hζ0, hr0, hr1, hi0, (abs_lt.mp him).2.le⟩
    rw [indicator_of_mem hmem]; exact ord_Xi_eq hr0 hr1
  have hneg_eq : ∑ ρ ∈ S_neg, m ρ = ∑ ρ ∈ S_pos, m ρ := by
    have hcm : ∀ ρ ∈ S_in, conj ρ ∈ S_in := fun ρ hρ => by
      obtain ⟨hr0, hr1, him, hζ0⟩ := (hS_in_iff ρ).mp hρ
      have hc := (Xi_eq_zero_iff (conj ρ)).mp (by rw [Xi_conj, (Xi_eq_zero_iff ρ).mpr ⟨hr0, hr1, hζ0⟩, map_zero])
      exact (hS_in_iff (conj ρ)).mpr ⟨hc.1, hc.2.1, by simpa using him, hc.2.2⟩
    refine Finset.sum_bij (fun ρ _ => conj ρ)
      (fun ρ hρ => Finset.mem_filter.mpr ⟨hcm ρ (Finset.mem_filter.mp hρ).1, by simp; linarith [(Finset.mem_filter.mp hρ).2]⟩)
      (fun _ _ _ _ h => by simpa using congrArg conj h)
      (fun ρ hρ => ⟨conj ρ, Finset.mem_filter.mpr ⟨hcm ρ (Finset.mem_filter.mp hρ).1, by simp; linarith [(Finset.mem_filter.mp hρ).2]⟩, conj_conj ρ⟩)
      (fun ρ _ => (ord_Xi_conj ρ).symm)
  have hzero_eq : ∑ ρ ∈ S_zero, m ρ = Complex.zeroCountOn rZ {s | 0 < s.re ∧ s.re < 1 ∧ s.im = 0} := by
    unfold Complex.zeroCountOn
    let Z0 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ s.im = 0}
    have hsup : Function.support (Z0.indicator (ordN rZ)) ⊆ S_zero := fun ρ hρ => by
      have hmem : ρ ∈ Z0 := by by_contra h; exact hρ (indicator_of_notMem h _)
      have hζ0 : rZ ρ = 0 := by
        by_contra hnz
        have han : AnalyticAt ℂ rZ ρ := differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds fun h => by
          have := hmem.2.1; rw [h, one_re] at this; exact lt_irrefl 1 this)
        exact hρ (by rw [indicator_of_mem hmem]; unfold ordN analyticOrderNatAt; rw [han.analyticOrderAt_eq_zero.mpr hnz]; rfl)
      rw [Finset.mem_coe, Finset.mem_filter, hS_in_iff]
      exact ⟨⟨hmem.1, hmem.2.1, by rw [hmem.2.2, abs_zero]; exact hT, hζ0⟩, hmem.2.2⟩
    rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsup]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨h1, hi0⟩ := Finset.mem_filter.mp hρ; obtain ⟨hr0, hr1, _, _⟩ := (hS_in_iff ρ).mp h1
    have hmem : ρ ∈ Z0 := ⟨hr0, hr1, hi0⟩
    rw [indicator_of_mem hmem]; exact ord_Xi_eq hr0 hr1
  rw [hpart, hneg_eq, hpos_eq, hzero_eq]; ring

lemma rvm_good_height :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T' : ℝ, 5 ≤ T' →
      (∀ z : ℂ, z.im = T' → Xi z ≠ 0) → (∀ z : ℂ, z.im = -T' → Xi z ≠ 0) →
      |((N rZ 0 T' : ℝ) - T' * (rlog T' / (2 * π)))| ≤ C₁ * T' := by
  obtain ⟨C_ζ2, hC_ζ2, hζ2⟩ := norm_logDeriv_rZ_two_le
  obtain ⟨C_Gi, hC_Gi, hGi⟩ := integral_re_logDeriv_Gammaℝ
  obtain ⟨C_Gt, hC_Gt, hGt⟩ := norm_logDeriv_Gammaℝ_top_le
  obtain ⟨C_B, hC_B, hB⟩ := backlund_horiz_bound
  let N₀ : ℕ := Complex.zeroCountOn rZ {s | 0 < s.re ∧ s.re < 1 ∧ s.im = 0}
  let C_hor : ℝ := 24 + 12 * C_Gt + 8 * C_B
  let C₁ : ℝ := (C_Gi + C_ζ2 + 2) / π + C_hor / π + (N₀ : ℝ) + 1
  refine ⟨C₁, by positivity, fun T' hT' hnoT hnoNT => ?_⟩
  let v (y : ℝ) : ℝ := (logDeriv Xi ((2 : ℂ) + (y : ℂ) * I)).re
  let vG (y : ℝ) : ℝ := (logDeriv Gammaℝ ((2 : ℂ) + (y : ℂ) * I)).re
  let w (x : ℝ) : ℝ := (logDeriv Xi ((x : ℂ) + (T' : ℂ) * I)).im
  let r (x : ℝ) : ℝ := (logDeriv rZ ((x : ℂ) + (T' : ℂ) * I)).im
  let IV : ℝ := ∫ y in (0 : ℝ)..T', v y
  let H : ℝ := ((∫ x in (-1 : ℝ)..2, logDeriv Xi ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
    (∫ x in (-1 : ℝ)..2, logDeriv Xi ((x : ℂ) + (T' : ℂ) * I))).im
  have hrect := congrArg Complex.im (rectInt_logDeriv_Xi (by linarith) hnoT hnoNT)
  rw [show (2 * π * I * ((2 * N rZ 0 T' + N₀ : ℕ) : ℂ)).im =
      4 * π * (N rZ 0 T' : ℝ) + 2 * π * (N₀ : ℝ) by simp [N₀]; ring] at hrect
  have hcv : ∀ x : ℝ, (x = -1 ∨ x = 2) → Continuous (fun y : ℝ => logDeriv Xi ((x : ℂ) + (y : ℂ) * I)) := fun x hx =>
    (differentiable_Xi.deriv.continuous.comp (by fun_prop)).div (differentiable_Xi.continuous.comp (by fun_prop))
      fun y => by rcases hx with rfl | rfl; exact Xi_ne_zero_of_re_le_zero (by simp); exact Xi_ne_zero_of_one_le_re (by simp)
  have hc2 : Continuous (fun y : ℝ => logDeriv Xi ((2 : ℂ) + (y : ℂ) * I)) := by simpa using hcv 2 (Or.inr rfl)
  have hcm1 : Continuous (fun y : ℝ => logDeriv Xi ((-1 : ℂ) + (y : ℂ) * I)) := by simpa using hcv (-1) (Or.inl rfl)
  have hcre : Continuous v := continuous_re.comp hc2
  have hvert : ((∫ y in (-T')..T', logDeriv Xi ((2 : ℂ) + (y : ℂ) * I)) -
      (∫ y in (-T')..T', logDeriv Xi ((-1 : ℂ) + (y : ℂ) * I))).re = 4 * IV := by
    rw [← intervalIntegral.integral_sub (hc2.intervalIntegrable _ _) (hcm1.intervalIntegrable _ _)]
    have hrc := reCLM.intervalIntegral_comp_comm ((hc2.sub hcm1).intervalIntegrable (μ := volume) (-T') T')
    simp only [Pi.sub_apply] at hrc
    change reCLM (∫ y in (-T')..T', (logDeriv Xi ((2 : ℂ) + (y : ℂ) * I) - logDeriv Xi ((-1 : ℂ) + (y : ℂ) * I))) = _
    rw [← hrc]
    have hsym : ∀ y : ℝ, (logDeriv Xi ((2 : ℂ) + (y : ℂ) * I) - logDeriv Xi ((-1 : ℂ) + (y : ℂ) * I)).re = 2 * v y := fun y => by
      rw [show (-1 : ℂ) + (y : ℂ) * I = 1 - conj ((2 : ℂ) + (y : ℂ) * I) by apply Complex.ext <;> simp; norm_num,
        logDeriv_Xi_one_sub, logDeriv_Xi_conj]; simp [v]; ring
    have heven : ∀ y : ℝ, v (-y) = v y := fun y => by
      dsimp only [v]
      rw [show (2 : ℂ) + ((-y : ℝ) : ℂ) * I = conj ((2 : ℂ) + (y : ℂ) * I) by apply Complex.ext <;> simp, logDeriv_Xi_conj]; simp
    simp only [reCLM_apply, hsym, intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcre.intervalIntegrable (-T') 0) (hcre.intervalIntegrable 0 T'),
      show (∫ y in (-T')..0, v y) = ∫ y in (-T')..0, v (-y) from intervalIntegral.integral_congr fun y _ => (heven y).symm]
    have hn : ∫ y in (-T')..0, v (-y) = IV := by simp [IV, intervalIntegral.integral_comp_neg]
    rw [hn]; dsimp only [IV]; ring
  have hvert_est : |IV - (1 / 2) * T' * rlog T'| ≤ (C_Gi + C_ζ2 + 2) * T' := by
    have hcont_G : Continuous vG := continuous_re.comp continuous_logDeriv_Gammaℝ_vert
    have hrem_bd : ∀ y ∈ Icc (0 : ℝ) T', |v y - vG y| ≤ C_ζ2 + 2 := fun y _ => by
      let z : ℂ := (2 : ℂ) + (y : ℂ) * I
      have heq : v y - vG y = (1 / z).re + (1 / (z - 1)).re + (logDeriv rZ z).re := by
        dsimp only [v, vG]
        rw [logDeriv_Xi_eq (s := z) (by simp [z]) (fun h => by have := congrArg re h; simp [z] at this)
          (riemannZeta_ne_zero_of_one_le_re (by simp [z]))]; simp; ring
      rw [heq]
      have hb1 : |(1 / z).re| ≤ 1 := (abs_re_le_norm _).trans (by
        rw [norm_div, norm_one]; have hn : 1 ≤ ‖z‖ := by have := re_le_norm z; simp [z] at this; linarith
        exact (div_le_one (by linarith)).mpr hn)
      have hb2 : |(1 / (z - 1)).re| ≤ 1 := (abs_re_le_norm _).trans (by
        rw [norm_div, norm_one]; have hn : 1 ≤ ‖z - 1‖ := by have := re_le_norm (z - 1); simp [z] at this; linarith
        exact (div_le_one (by linarith)).mpr hn)
      have hb3 : |(logDeriv rZ z).re| ≤ C_ζ2 := (abs_re_le_norm _).trans (hζ2 y)
      linarith [abs_add_le ((1 / z).re + (1 / (z - 1)).re) (logDeriv rZ z).re,
        abs_add_le (1 / z).re (1 / (z - 1)).re]
    have hrem_int : |IV - ∫ y in (0 : ℝ)..T', vG y| ≤ (C_ζ2 + 2) * T' := by
      rw [← intervalIntegral.integral_sub (hcre.intervalIntegrable _ _) (hcont_G.intervalIntegrable _ _)]
      exact (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans <|
        (intervalIntegral.integral_mono_on (by linarith) ((hcre.sub hcont_G).abs.intervalIntegrable _ _)
          intervalIntegrable_const hrem_bd).trans_eq (by simp; ring)
    have hG' : |(∫ y in (0 : ℝ)..T', vG y) - 1 / 2 * T' * rlog T'| ≤ C_Gi * T' := hGi T' (by linarith)
    have htr := abs_add_le (IV - ∫ y in (0 : ℝ)..T', vG y) ((∫ y in (0 : ℝ)..T', vG y) - 1 / 2 * T' * rlog T')
    rw [sub_add_sub_cancel] at htr; linarith
  have hctop : Continuous (fun x : ℝ => logDeriv Xi ((x : ℂ) + (T' : ℂ) * I)) :=
    (differentiable_Xi.deriv.continuous.comp (by fun_prop)).div (differentiable_Xi.continuous.comp (by fun_prop)) fun x => hnoT _ (by simp)
  have hcbot : Continuous (fun x : ℝ => logDeriv Xi ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) :=
    (differentiable_Xi.deriv.continuous.comp (by fun_prop)).div (differentiable_Xi.continuous.comp (by fun_prop)) fun x => hnoNT _ (by simp)
  have hhor_sym : H = -4 * ∫ x in (1 / 2 : ℝ)..2, w x := by
    dsimp only [H]
    rw [← intervalIntegral.integral_sub (hcbot.intervalIntegrable _ _) (hctop.intervalIntegrable _ _)]
    have hic := imCLM.intervalIntegral_comp_comm ((hcbot.sub hctop).intervalIntegrable (μ := volume) (-1) 2)
    simp only [Pi.sub_apply] at hic
    change imCLM (∫ x in (-1 : ℝ)..2, (logDeriv Xi ((x : ℂ) + ((-T' : ℝ) : ℂ) * I) - logDeriv Xi ((x : ℂ) + (T' : ℂ) * I))) = _
    rw [← hic]
    have hbot : ∀ x : ℝ, (logDeriv Xi ((x : ℂ) + ((-T' : ℝ) : ℂ) * I) - logDeriv Xi ((x : ℂ) + (T' : ℂ) * I)).im = -2 * w x := fun x => by
      rw [show (x : ℂ) + ((-T' : ℝ) : ℂ) * I = conj ((x : ℂ) + (T' : ℂ) * I) by apply Complex.ext <;> simp, logDeriv_Xi_conj]; simp [w]; ring
    simp only [imCLM_apply, hbot, intervalIntegral.integral_const_mul]
    have hcw : Continuous w := continuous_im.comp hctop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcw.intervalIntegrable (-1) (1 / 2)) (hcw.intervalIntegrable (1 / 2) 2)]
    have hleft : ∫ x in (-1 : ℝ)..(1 / 2), w x = ∫ x in (1 / 2 : ℝ)..2, w x := by
      have hsym_x : ∀ x : ℝ, w x = w (1 - x) := fun x => by
        dsimp only [w]
        rw [show (x : ℂ) + (T' : ℂ) * I = 1 - conj (((1 - x : ℝ) : ℂ) + (T' : ℂ) * I) by apply Complex.ext <;> simp,
          logDeriv_Xi_one_sub, logDeriv_Xi_conj]; simp
      rw [show (∫ x in (-1 : ℝ)..(1 / 2), w x) = ∫ x in (-1 : ℝ)..(1 / 2), w (1 - x) from
        intervalIntegral.integral_congr fun x _ => hsym_x x]
      have hsub := intervalIntegral.integral_comp_sub_left w (1 : ℝ) (a := (-1 : ℝ)) (b := 1 / 2)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - (-1) = 2 by norm_num] at hsub; exact hsub
    rw [hleft]; ring
  have hhor_abs : |H| ≤ C_hor * T' := by
    rw [hhor_sym, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hζ_ne : ∀ x ∈ Icc (1 / 2 : ℝ) 2, rZ ((x : ℂ) + (T' : ℂ) * I) ≠ 0 := fun x hx h0 =>
      hnoT _ (by simp) ((Xi_eq_zero_iff _).mpr ⟨by simp; linarith [hx.1],
        by by_contra h1; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) h0, h0⟩)
    have hne1 : ∀ x : ℝ, (x : ℂ) + (T' : ℂ) * I ≠ 1 := fun x h => by have := congrArg im h; simp at this; linarith
    have hζ_an' : AnalyticOnNhd ℂ rZ {z : ℂ | z ≠ 1} :=
      DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne
    have hr_int : IntervalIntegrable r volume (1 / 2) 2 :=
      ((continuous_im.comp_continuousOn ((hζ_an'.deriv.continuousOn.comp (by fun_prop) fun x _ => hne1 x).div
        (hζ_an'.continuousOn.comp (by fun_prop) fun x _ => hne1 x) hζ_ne)).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    have hw_int : IntervalIntegrable w volume (1 / 2) 2 := (continuous_im.comp hctop).intervalIntegrable _ _
    have hlog1 : 1 ≤ rlog (T' + 2) := by
      have := exp_one_lt_d9; rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith)
    have hlog_le : rlog (T' + 2) ≤ 2 * T' := by linarith [log_le_sub_one_of_pos (show 0 < T' + 2 by linarith)]
    have hrem_bd : ∀ x ∈ Icc (1 / 2 : ℝ) 2, |w x - r x| ≤ (2 + C_Gt) * rlog (T' + 2) := fun x hx => by
      let z : ℂ := (x : ℂ) + (T' : ℂ) * I
      have heq : w x - r x = (1 / z + 1 / (z - 1) + logDeriv Gammaℝ z).im := by
        change (logDeriv Xi z).im - (logDeriv rZ z).im = _
        rw [logDeriv_Xi_eq (s := z) (by simp [z]; linarith [hx.1]) (hne1 x) (hζ_ne x hx)]
        simp only [add_im, add_sub_cancel_right]
      rw [heq]; refine (abs_im_le_norm _).trans ?_
      have hb1 : ‖(1 : ℂ) / z‖ ≤ 1 := by
        rw [norm_div, norm_one]; have hn : 1 ≤ ‖z‖ := by have := abs_im_le_norm z; simp [z] at this; rw [abs_of_pos (by linarith)] at this; linarith
        exact (div_le_one (by linarith)).mpr hn
      have hb2 : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]; have hn : 1 ≤ ‖z - 1‖ := by have := abs_im_le_norm (z - 1); simp [z] at this; rw [abs_of_pos (by linarith)] at this; linarith
        exact (div_le_one (by linarith)).mpr hn
      have hb3 := hGt T' hT' x hx
      have ht1 := norm_add_le (1 / z + 1 / (z - 1)) (logDeriv Gammaℝ z)
      have ht2 := norm_add_le ((1 : ℂ) / z) (1 / (z - 1))
      nlinarith
    have hrem_int : |(∫ x in (1 / 2 : ℝ)..2, w x) - ∫ x in (1 / 2 : ℝ)..2, r x| ≤ (3 / 2) * (2 + C_Gt) * rlog (T' + 2) := by
      rw [← intervalIntegral.integral_sub hw_int hr_int]
      exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans <|
        (intervalIntegral.integral_mono_on (by norm_num) (hw_int.sub hr_int).abs intervalIntegrable_const hrem_bd).trans_eq (by simp; ring)
    have hB' : |∫ x in (1 / 2 : ℝ)..2, r x| ≤ C_B * rlog (T' + 2) := hB T' (by linarith) hζ_ne
    have htr := abs_add_le ((∫ x in (1 / 2 : ℝ)..2, w x) - ∫ x in (1 / 2 : ℝ)..2, r x) (∫ x in (1 / 2 : ℝ)..2, r x)
    rw [sub_add_cancel] at htr; dsimp only [C_hor]; nlinarith
  have hrect_im : (rectInt (logDeriv Xi) (-1) 2 (-T') T').im = H + 4 * IV := by
    unfold rectInt; simp only [add_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add, ofReal_ofNat, ofReal_neg, ofReal_one]
    dsimp only [H]; rw [hvert]; simp only [ofReal_neg]
  rw [hrect_im] at hrect
  have hdiff : 4 * π * ((N rZ 0 T' : ℝ) - T' * (rlog T' / (2 * π))) =
      4 * (IV - (1 / 2) * T' * rlog T') + H - 2 * π * (N₀ : ℝ) := by
    have : 4 * π * (T' * (rlog T' / (2 * π))) = 2 * T' * rlog T' := by field_simp [pi_ne_zero]; ring
    linarith
  have h4pi : 0 < 4 * π := by positivity
  have habs : 4 * π * |(N rZ 0 T' : ℝ) - T' * (rlog T' / (2 * π))| ≤
      4 * ((C_Gi + C_ζ2 + 2) * T') + C_hor * T' + 2 * π * (N₀ : ℝ) := by
    rw [← abs_of_pos h4pi, ← abs_mul, hdiff]
    have ha1 := abs_sub (4 * (IV - 1 / 2 * T' * rlog T') + H) (2 * π * (N₀ : ℝ))
    have ha2 := abs_add_le (4 * (IV - 1 / 2 * T' * rlog T')) H
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at ha2
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * (N₀ : ℝ))] at ha1; linarith
  have hfin : 4 * ((C_Gi + C_ζ2 + 2) * T') + C_hor * T' + 2 * π * (N₀ : ℝ) ≤ 4 * π * (C₁ * T') := by
    have : 4 * π * (C₁ * T') = 4 * (C_Gi + C_ζ2 + 2) * T' + 4 * C_hor * T' + 4 * π * (N₀ : ℝ) * T' + 4 * π * T' := by
      dsimp only [C₁]; field_simp [pi_ne_zero]
    have : 2 * π * (N₀ : ℝ) ≤ 4 * π * (N₀ : ℝ) * T' := by nlinarith [show (0 : ℝ) ≤ 2 * π * (N₀ : ℝ) by positivity]
    nlinarith [show (0 : ℝ) ≤ C_hor * T' by positivity, show (0 : ℝ) ≤ 4 * π * T' by positivity]
  exact le_of_mul_le_mul_left (habs.trans hfin) h4pi

lemma rvm_O_T :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 6 ≤ T →
      |((N rZ 0 T : ℝ) - T * (rlog T / (2 * π)))| ≤ C * T := by
  obtain ⟨C₁, hC₁, hgood_est⟩ := rvm_good_height
  refine ⟨2 * C₁ + 2, by positivity, fun T hT => ?_⟩
  obtain ⟨T₁, hT₁_mem, h1a, h1b⟩ := exists_zero_free_height (a := T - 1) (by linarith)
  obtain ⟨T₂, hT₂_mem, h2a, h2b⟩ := exists_zero_free_height (a := T) (by linarith)
  have hE1 := abs_le.mp (hgood_est T₁ (by linarith [hT₁_mem.1]) h1a h1b)
  have hE2 := abs_le.mp (hgood_est T₂ (by linarith [hT₂_mem.1]) h2a h2b)
  have hmono1 : (N rZ 0 T₁ : ℝ) ≤ (N rZ 0 T : ℝ) := by
    exact_mod_cast N_mono (by linarith [hT₁_mem.1]) (by linarith [hT₁_mem.2])
  have hmono2 : (N rZ 0 T : ℝ) ≤ (N rZ 0 T₂ : ℝ) := by
    exact_mod_cast N_mono (by linarith) hT₂_mem.1
  have hdiff1 : T * rlog T - T₁ * rlog T₁ ≤ 2 * T := by
    have hlog_m : (T - 1) * rlog (T - 1) ≤ T₁ * rlog T₁ :=
      mul_le_mul hT₁_mem.1 (log_le_log (by linarith) hT₁_mem.1) (log_nonneg (by linarith)) (by linarith [hT₁_mem.1])
    have hgap : rlog T - rlog (T - 1) ≤ 1 / (T - 1) := by
      rw [← log_div (by linarith) (by linarith)]
      exact (log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans_eq
        (by field_simp [show T - 1 ≠ 0 by linarith]; ring)
    have hTgap : T * (rlog T - rlog (T - 1)) ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left hgap (by linarith)).trans ?_
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    have hlog_le : rlog (T - 1) ≤ T - 2 := by linarith [log_le_sub_one_of_pos (show 0 < T - 1 by linarith)]
    nlinarith
  have hdiff2 : T₂ * rlog T₂ - T * rlog T ≤ 2 * T := by
    have hlog_m : T₂ * rlog T₂ ≤ (T + 1) * rlog (T + 1) :=
      mul_le_mul hT₂_mem.2 (log_le_log (by linarith [hT₂_mem.1]) hT₂_mem.2) (log_nonneg (by linarith [hT₂_mem.1])) (by linarith)
    have hgap : rlog (T + 1) - rlog T ≤ 1 / T := by
      rw [← log_div (by linarith) (by linarith)]
      exact (log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans_eq
        (by field_simp [show T ≠ 0 by linarith]; ring)
    have hTgap : T * (rlog (T + 1) - rlog T) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hgap (by linarith)).trans ?_
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    have hlog_le : rlog (T + 1) ≤ T := by linarith [log_le_sub_one_of_pos (show 0 < T + 1 by linarith)]
    nlinarith
  have h2pi : 2 < 2 * π := by linarith [pi_gt_three]
  have hpi_d1 : T * (rlog T / (2 * π)) - T₁ * (rlog T₁ / (2 * π)) ≤ T := by
    rw [show T * (rlog T / (2 * π)) - T₁ * (rlog T₁ / (2 * π)) = (T * rlog T - T₁ * rlog T₁) / (2 * π) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hpi_d2 : T₂ * (rlog T₂ / (2 * π)) - T * (rlog T / (2 * π)) ≤ T := by
    rw [show T₂ * (rlog T₂ / (2 * π)) - T * (rlog T / (2 * π)) = (T₂ * rlog T₂ - T * rlog T) / (2 * π) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hC1_T1 : C₁ * T₁ ≤ 2 * C₁ * T := by nlinarith [hT₁_mem.2]
  have hC1_T2 : C₁ * T₂ ≤ 2 * C₁ * T := by nlinarith [hT₂_mem.2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/- Section 6: Final Exports -/

theorem rvm_dyadic :
    ∀ B : ℝ, ∀ᶠ T : ℝ in atTop, B ≤ N rZ T (2 * T) ∧
      T * (rlog T / (2 * π)) ≤ 3 / 2 * N rZ T (2 * T) := by
  intro B
  obtain ⟨C, hC, hbd⟩ := rvm_O_T
  filter_upwards [eventually_ge_atTop (max 6 (max (3 * π * B) (rexp (18 * π * C + 1))))] with T hT
  have hT6 : 6 ≤ T := le_trans (le_max_left _ _) hT
  have hTB : 3 * π * B ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
  have hTexp : rexp (18 * π * C + 1) ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
  have hlog_ge : 18 * π * C + 1 ≤ rlog T := by
    rw [← log_exp (18 * π * C + 1)]
    exact log_le_log (exp_pos _) hTexp
  have hadd : (N rZ 0 (2 * T) : ℝ) = (N rZ 0 T : ℝ) + (N rZ T (2 * T) : ℝ) := by
    exact_mod_cast N_add (by linarith) (by linarith)
  have h1 := (abs_le.mp (hbd T hT6)).2
  have h2 := (abs_le.mp (hbd (2 * T) (by linarith))).1
  have hlog2T : rlog (2 * T) = rlog 2 + rlog T := log_mul (by norm_num) (by linarith)
  have hlog2_pos : 0 < rlog 2 := log_pos (by norm_num)
  have hN_ge : (2 / 3 : ℝ) * (T * (rlog T / (2 * π))) ≤ (N rZ T (2 * T) : ℝ) := by
    have hmain : 2 * T * (rlog (2 * T) / (2 * π)) - T * (rlog T / (2 * π)) =
        T * (rlog T / (2 * π)) + T * (rlog 2 / π) := by rw [hlog2T]; ring
    have herr : 3 * C * T ≤ (1 / 3 : ℝ) * (T * (rlog T / (2 * π))) := by
      have : 18 * π * C * T ≤ T * rlog T := by nlinarith
      rw [show (1 / 3 : ℝ) * (T * (rlog T / (2 * π))) = (T * rlog T) / (6 * π) by ring,
        le_div_iff₀ (by positivity)]; linarith
    have hpos2 : 0 ≤ T * (rlog 2 / π) := by positivity
    linarith
  have hB_le : B ≤ (2 / 3 : ℝ) * (T * (rlog T / (2 * π))) := by
    have hlog1 : 1 ≤ rlog T := by linarith [mul_pos pi_pos hC]
    rw [show (2 / 3 : ℝ) * (T * (rlog T / (2 * π))) = (T * rlog T) / (3 * π) by ring,
      le_div_iff₀ (by positivity)]
    nlinarith [pi_pos]
  exact ⟨hB_le.trans hN_ge, by linarith⟩

lemma ord_Xi_one_sub (s : ℂ) :
    ordN Xi (1 - s) = ordN Xi s := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_Xi_ne_top s)
  obtain ⟨g, hgan, hgne, hfac⟩ := (differentiable_Xi.analyticAt s).analyticOrderAt_eq_natCast.mp hn.symm
  let g' : ℂ → ℂ := fun z => (-1 : ℂ) ^ n * g (1 - z)
  have hsub_an : AnalyticAt ℂ (fun z : ℂ => 1 - z) (1 - s) := analyticAt_const.sub analyticAt_id
  have hg'_an : AnalyticAt ℂ g' (1 - s) :=
    analyticAt_const.mul (AnalyticAt.comp (f := fun z : ℂ => 1 - z) (by simpa [sub_sub_cancel] using hgan) hsub_an)
  have hfac' : ∀ᶠ z in 𝓝 (1 - s), Xi z = (z - (1 - s)) ^ n * g' z := by
    have hcont : Tendsto (fun z : ℂ => 1 - z) (𝓝 (1 - s)) (𝓝 s) := by
      have hc : ContinuousAt (fun z : ℂ => 1 - z) (1 - s) := (continuous_const.sub continuous_id).continuousAt
      simpa [sub_sub_cancel] using hc.tendsto
    filter_upwards [hcont.eventually hfac] with z hz
    rw [← Xi_one_sub z, hz, smul_eq_mul]
    have hpow : (1 - z - s) ^ n = (z - (1 - s)) ^ n * (-1 : ℂ) ^ n := by
      rw [← mul_pow]; congr 1; ring
    dsimp only [g']; rw [hpow]; ring
  have hg'_ne : g' (1 - s) ≠ 0 := by
    dsimp only [g']; rw [sub_sub_cancel]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hgne
  have hn' := (differentiable_Xi.analyticAt (1 - s)).analyticOrderAt_eq_natCast.mpr ⟨g', hg'_an, hg'_ne, hfac'⟩
  unfold ordN analyticOrderNatAt; rw [hn', ← hn]

lemma zeta_local_zero_count :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (N rZ t (t + 1) : ℝ) ≤ A₀ * rlog (|t| + 3) := by
  classical
  let L₀ : ℝ := rlog ((7 / 4 : ℝ) / (13 / 8))
  have hL₀ : 0 < L₀ := log_pos (by norm_num)
  let N_mid : ℕ := N rZ (-4) 5
  refine ⟨max 1 (max (N_mid : ℝ) (8 / L₀)), le_max_left _ _, fun t => ?_⟩
  have hlog_ge1 : 1 ≤ rlog (|t| + 3) := by
    have := exp_one_lt_d9; rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith [abs_nonneg t])
  by_cases ht : |t| < 4
  · have hsub : nontrivialZeros rZ t (t + 1) ⊆ nontrivialZeros rZ (-4) 5 := fun z hz => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hz
      obtain ⟨hl, hr⟩ := abs_lt.mp ht
      exact ⟨h1, h2, h3, by linarith, by linarith⟩
    have hle_nat : N rZ t (t + 1) ≤ N_mid := by
      unfold N_mid N Complex.zeroCountOn
      rw [finsum_mem_eq_finite_toFinset_sum _ (nontrivialZeros_finite t (t + 1)),
          finsum_mem_eq_finite_toFinset_sum _ (nontrivialZeros_finite (-4) 5)]
      exact Finset.sum_le_sum_of_subset (Set.Finite.toFinset_mono hsub)
    have hle : (N rZ t (t + 1) : ℝ) ≤ (N_mid : ℝ) := by exact_mod_cast hle_nat
    have hA : (N_mid : ℝ) ≤ max 1 (max (N_mid : ℝ) (8 / L₀)) := (le_max_left _ _).trans (le_max_right _ _)
    calc (N rZ t (t + 1) : ℝ) ≤ (N_mid : ℝ) * 1 := by linarith
      _ ≤ max 1 (max (N_mid : ℝ) (8 / L₀)) * rlog (|t| + 3) :=
        mul_le_mul hA hlog_ge1 zero_le_one (by positivity)
  · have ht : 4 ≤ |t| := not_lt.mp ht
    let y₀ : ℝ := t + 1 / 2
    have hy₀ : 7 / 2 ≤ |y₀| := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h] at ht; rw [abs_of_nonneg (by dsimp [y₀]; linarith)]; dsimp [y₀]; linarith
      · rw [abs_of_neg h] at ht; rw [abs_of_neg (by dsimp [y₀]; linarith)]; dsimp [y₀]; linarith
    let B : Set ℂ := closedBall (2 : ℂ) (7 / 4)
    let f : ℂ → ℂ := fun z => rZ (z + (y₀ : ℂ) * I)
    have hR : (0 : ℝ) < 7 / 4 := by norm_num
    have hne1 : ∀ z ∈ ball (2 : ℂ) (15 / 8), z + (y₀ : ℂ) * I ≠ 1 := fun z hz h1 => by
      have him : |z.im| < 15 / 8 := by
        simpa [mem_ball, dist_eq_norm] using (abs_im_le_norm (z - 2)).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
      have h0 := congrArg im h1; simp at h0
      have : |y₀| = |z.im| := by rw [← abs_neg z.im, show -z.im = y₀ by linarith]
      linarith
    have hf15 : AnalyticOnNhd ℂ f (ball (2 : ℂ) (15 / 8)) :=
      DifferentiableOn.analyticOnNhd (fun z hz =>
        ((differentiableAt_riemannZeta (hne1 z hz)).comp z (differentiableAt_id.add_const _)).differentiableWithinAt) isOpen_ball
    have hf_an : AnalyticOnNhd ℂ f B := hf15.mono (closedBall_subset_ball (by norm_num))
    have hf2_ge : 1 / 4 ≤ ‖f 2‖ :=
      (re_rZ_two_ge y₀).trans (le_trans (le_abs_self _) (abs_re_le_norm _))
    have hf2_ne : f 2 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hf_nt : ∀ u ∈ B, analyticOrderAt f u ≠ ⊤ := fun u hu htop =>
      hf2_ne (hf15.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (2 : ℂ) (15 / 8)).isPreconnected
        (closedBall_subset_ball (by norm_num) hu) (analyticOrderAt_eq_top.mp htop) (mem_ball_self (by norm_num)))
    let g : ℂ → ℂ := fun z => f z / f 2
    have hg_an : AnalyticOnNhd ℂ g B := hf_an.div analyticOnNhd_const fun _ _ => hf2_ne
    have hg_mero : MeromorphicOn g B := hg_an.meromorphicOn
    have hJ := (by rw [abs_of_pos hR]; exact hg_mero : MeromorphicOn g (closedBall (2 : ℂ) |(7 / 4 : ℝ)|)).circleAverage_log_norm (by norm_num : (7 / 4 : ℝ) ≠ 0)
    have hg2 : MeromorphicOn.divisor g B 2 = 0 := by
      rw [hg_mero.divisor_apply (mem_closedBall_self hR.le), (hg_an 2 (mem_closedBall_self hR.le)).meromorphicOrderAt_eq,
        (hg_an 2 (mem_closedBall_self hR.le)).analyticOrderAt_eq_zero.mpr (by simp [g, hf2_ne])]; rfl
    have hval0 : Real.log ‖meromorphicTrailingCoeffAt g 2‖ = 0 := by
      rw [(hg_an 2 (mem_closedBall_self hR.le)).meromorphicTrailingCoeffAt_of_ne_zero (by simp [g, hf2_ne])]; simp [g, hf2_ne]
    have havg_le : circleAverage (fun z => rlog ‖g z‖) 2 (7 / 4) ≤ 4 * rlog (|t| + 3) :=
      circleAverage_mono_on_of_le_circle
        ((show MeromorphicOn g (sphere (2 : ℂ) |(7 / 4 : ℝ)|) from fun z hz => hg_mero z (sphere_subset_closedBall (abs_of_pos hR ▸ hz))).circleIntegrable_log_norm)
        fun z hz => by
          by_cases hgz : g z = 0
          · rw [hgz, norm_zero]; dsimp [rlog]; rw [Real.log_zero]; linarith
          · have hd : ‖z - 2‖ ≤ 7 / 4 := by
              have := sphere_subset_closedBall (abs_of_pos hR ▸ hz); simpa [mem_closedBall, dist_eq_norm] using this
            have hre := abs_le.mp (show |z.re - 2| ≤ 7 / 4 by simpa using (abs_re_le_norm _).trans hd)
            have him : |z.im| ≤ 7 / 4 := by simpa using (abs_im_le_norm (z - 2)).trans hd
            have him_ge : 1 ≤ |(z + (y₀ : ℂ) * I).im| := by
              simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
              have htri := abs_sub_abs_le_abs_add y₀ z.im
              rw [add_comm] at htri; linarith
            have him_le : |(z + (y₀ : ℂ) * I).im| ≤ |t| + 3 := by
              simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
              calc |z.im + y₀| ≤ |z.im| + |y₀| := abs_add_le _ _
                _ ≤ 7 / 4 + (|t| + 1 / 2) := add_le_add him (by dsimp [y₀]; exact (abs_add_le t (1 / 2)).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]))
                _ ≤ |t| + 3 := by linarith
            have hf_bd : ‖f z‖ ≤ 5 * (|t| + 7) :=
              (norm_rZ_strip_le (by simp; linarith) (by simp; linarith) him_ge).trans (by linarith)
            have hg_bd : ‖g z‖ ≤ (|t| + 3) ^ 4 := by
              have h1 : ‖g z‖ ≤ 20 * (|t| + 7) := by
                dsimp only [g]; rw [norm_div]; exact (div_le_div₀ (by positivity) hf_bd (by norm_num) hf2_ge).trans_eq (by ring)
              have h7 : 7 ≤ |t| + 3 := by linarith
              have hsq : 49 ≤ (|t| + 3) ^ 2 := by nlinarith
              have h4 : 49 * (|t| + 3) ^ 2 ≤ (|t| + 3) ^ 4 := by nlinarith
              nlinarith
            exact (log_le_log (norm_pos_iff.mpr hgz) hg_bd).trans_eq (by rw [log_pow]; ring)
    have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor g B u = MeromorphicOn.divisor f B u := fun u => by
      by_cases hu : u ∈ B
      · rw [hg_mero.divisor_apply hu, hf_an.meromorphicOn.divisor_apply hu,
          show g = (fun _ : ℂ => (f 2)⁻¹) * f by ext z; simp [g, div_eq_inv_mul],
          meromorphicOrderAt_mul analyticAt_const.meromorphicAt (hf_an u hu).meromorphicAt,
          analyticAt_const.meromorphicOrderAt_eq, analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hf2_ne)]; simp
      · rw [show MeromorphicOn.divisor g B u = 0 by by_contra h; exact hu ((MeromorphicOn.divisor g B).supportWithinDomain h),
          show MeromorphicOn.divisor f B u = 0 by by_contra h; exact hu ((MeromorphicOn.divisor f B).supportWithinDomain h)]
    let S74 := ((MeromorphicOn.divisor f B).finiteSupport (isCompact_closedBall _ _)).toFinset
    let S13 := S74.filter (fun u => u ∈ closedBall (2 : ℂ) (13 / 8))
    let w (u : ℂ) : ℝ := (MeromorphicOn.divisor g B u : ℝ) * rlog ((7 / 4 : ℝ) * ‖(2 : ℂ) - u‖⁻¹)
    have hS13_sum : (∑ u ∈ S13, (ordN f u : ℝ)) ≤ (4 / L₀) * rlog (|t| + 3) := by
      have hsup : Function.support w ⊆ S74 := fun u hu => by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]; intro h0; exact hu (by simp [w, hdiv_eq u, h0])
      rw [abs_of_pos hR, hg2, Int.cast_zero, zero_mul, hval0, add_zero, add_zero, finsum_eq_sum_of_support_subset _ hsup] at hJ
      have hinfo : ∀ u ∈ S74, u ∈ B ∧ 0 < ‖(2 : ℂ) - u‖ ∧ ‖(2 : ℂ) - u‖ ≤ 7 / 4 ∧
          (MeromorphicOn.divisor g B u : ℝ) = (ordN f u : ℝ) := fun u hu => by
        have hd : MeromorphicOn.divisor f B u ≠ 0 := Function.mem_support.mp ((Set.Finite.mem_toFinset _).mp hu)
        have hm := (divisor_ne_zero_iff_of_analyticOnNhd hf_an hf_nt).mp hd
        have hpos : 0 < ‖(2 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm fun h => hf2_ne (h ▸ hm.2)))
        have hle : ‖(2 : ℂ) - u‖ ≤ 7 / 4 := by rw [norm_sub_rev]; simpa [B, mem_closedBall, dist_eq_norm] using hm.1
        rw [hdiv_eq, divisor_eq_of_analyticOnNhd hf_an hf_nt hm.1, Int.cast_natCast]
        exact ⟨hm.1, hpos, hle, rfl⟩
      have hsum_ge : L₀ * (∑ u ∈ S13, (ordN f u : ℝ)) ≤ ∑ u ∈ S74, w u := calc
        L₀ * (∑ u ∈ S13, (ordN f u : ℝ)) = ∑ u ∈ S13, (ordN f u : ℝ) * L₀ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ∑ u ∈ S13, w u := Finset.sum_le_sum fun u hu => by
            obtain ⟨hu74, hu13⟩ := Finset.mem_filter.mp hu; obtain ⟨_, hpos, _, hdiv⟩ := hinfo u hu74
            have hle : ‖(2 : ℂ) - u‖ ≤ 13 / 8 := by rw [norm_sub_rev]; simpa [mem_closedBall, dist_eq_norm] using hu13
            have hlg : L₀ ≤ rlog ((7 / 4 : ℝ) * ‖(2 : ℂ) - u‖⁻¹) := by
              rw [← div_eq_mul_inv]; exact log_le_log (by positivity) (div_le_div_of_nonneg_left hR.le hpos hle)
            dsimp only [w]; rw [hdiv]; exact mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg _)
        _ ≤ ∑ u ∈ S74, w u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => by
            obtain ⟨_, hpos, hle, hdiv⟩ := hinfo u hu
            dsimp only [w]; rw [hdiv]
            exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by rw [← div_eq_mul_inv, one_le_div hpos]; exact hle))
      exact ((le_div_iff₀' hL₀).mpr (hsum_ge.trans (hJ.symm.le.trans havg_le))).trans_eq (by ring)
    let Zall := (nontrivialZeros_finite t (t + 1)).toFinset
    let Zright := Zall.filter (fun ρ : ℂ => 1 / 2 ≤ ρ.re)
    let Zleft := Zall.filter (fun ρ : ℂ => ρ.re < 1 / 2)
    have hZ_split : ∑ ρ ∈ Zall, ordN rZ ρ =
        (∑ ρ ∈ Zright, ordN rZ ρ) + ∑ ρ ∈ Zleft, ordN rZ ρ := by
      have := (Finset.sum_filter_add_sum_filter_not Zall (fun ρ : ℂ => 1 / 2 ≤ ρ.re) (ordN rZ)).symm
      rw [this]; congr 2; ext ρ; simp [Zleft, not_le]
    have hZleft_le : ∑ ρ ∈ Zleft, ordN rZ ρ ≤ ∑ ρ ∈ Zright, ordN rZ ρ := by
      let refl : ℂ → ℂ := fun ρ => 1 - conj ρ
      have hinj : Set.InjOn refl (Zleft : Set ℂ) := fun a _ b _ hab =>
        star_injective (show conj a = conj b by dsimp [refl] at hab; linear_combination -hab)
      have hsub : Zleft.image refl ⊆ Zright := fun w hw => by
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
        have hmem := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hρ).1
        have hlt := (Finset.mem_filter.mp hρ).2
        have hre0 : 0 < (refl ρ).re := by simp [refl]; linarith [hmem.2.2.1]
        have hre1 : (refl ρ).re < 1 := by simp [refl]; linarith [hmem.2.1]
        have hζ0 : rZ (refl ρ) = 0 := by
          have h1 := (Xi_eq_zero_iff ρ).mpr ⟨hmem.2.1, hmem.2.2.1, hmem.1⟩
          have h2 : Xi (refl ρ) = 0 := by dsimp [refl]; rw [Xi_one_sub, Xi_conj, h1, map_zero]
          exact ((Xi_eq_zero_iff (refl ρ)).mp h2).2.2
        refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hζ0, hre0, hre1, by simp [refl, hmem.2.2.2.1], by simp [refl, hmem.2.2.2.2]⟩, ?_⟩
        simp [refl]; linarith
      calc ∑ ρ ∈ Zleft, ordN rZ ρ
          = ∑ ρ ∈ Zleft, ordN rZ (refl ρ) := Finset.sum_congr rfl fun ρ hρ => by
              have hmem := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hρ).1
              have hre0 : 0 < (refl ρ).re := by simp [refl]; linarith [hmem.2.2.1]
              have hre1 : (refl ρ).re < 1 := by simp [refl]; linarith [hmem.2.1]
              rw [← ord_Xi_eq hmem.2.1 hmem.2.2.1, ← ord_Xi_eq hre0 hre1]; dsimp [refl]; rw [ord_Xi_one_sub, ord_Xi_conj]
        _ = ∑ w ∈ Zleft.image refl, ordN rZ w := (Finset.sum_image hinj).symm
        _ ≤ ∑ w ∈ Zright, ordN rZ w := Finset.sum_le_sum_of_subset hsub
    have hZright_le : (∑ ρ ∈ Zright, (ordN rZ ρ : ℝ)) ≤ ∑ u ∈ S13, (ordN f u : ℝ) := by
      have hnat : ∑ ρ ∈ Zright, ordN rZ ρ ≤ ∑ u ∈ S13, ordN f u := by
        let sh : ℂ → ℂ := fun ρ => ρ - (y₀ : ℂ) * I
        have hinj : Set.InjOn sh (Zright : Set ℂ) := fun a _ b _ hab => by dsimp [sh] at hab; linear_combination hab
        have hmem13 : ∀ ρ ∈ Zright, sh ρ ∈ closedBall (2 : ℂ) (13 / 8) := fun ρ hρ => by
          have hmem := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hρ).1
          have hge := (Finset.mem_filter.mp hρ).2
          rw [mem_closedBall, dist_eq_norm]
          have hr1 : -(3 / 2 : ℝ) ≤ (sh ρ - 2).re := by simp [sh]; linarith
          have hr2 : (sh ρ - 2).re ≤ 3 / 2 := by simp [sh]; linarith [hmem.2.2.1]
          have hi1 : -(1 / 2 : ℝ) ≤ (sh ρ - 2).im := by simp [sh, y₀]; linarith [hmem.2.2.2.1]
          have hi2 : (sh ρ - 2).im ≤ 1 / 2 := by simp [sh, y₀]; linarith [hmem.2.2.2.2]
          have hsq : ‖sh ρ - 2‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
          nlinarith [norm_nonneg (sh ρ - 2)]
        have hsub : Zright.image sh ⊆ S13 := fun u hu => by
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hu
          have hmem := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hρ).1
          have hu13 := hmem13 ρ hρ
          have hu74 : sh ρ ∈ S74 := (Set.Finite.mem_toFinset _).mpr ((divisor_ne_zero_iff_of_analyticOnNhd hf_an hf_nt).mpr
            ⟨closedBall_subset_closedBall (by norm_num) hu13, by simp [f, sh, hmem.1]⟩)
          exact Finset.mem_filter.mpr ⟨hu74, hu13⟩
        have hζ_an' : AnalyticOnNhd ℂ rZ {z : ℂ | z ≠ 1} :=
          DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne
        calc ∑ ρ ∈ Zright, ordN rZ ρ
            = ∑ ρ ∈ Zright, ordN f (sh ρ) := Finset.sum_congr rfl fun ρ hρ => by
                have hmem := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hρ).1
                have heq : analyticOrderAt f (sh ρ) = analyticOrderAt rZ ρ := by
                  have hsub' : sh ρ + (y₀ : ℂ) * I = ρ := sub_add_cancel _ _
                  have hpt : ρ ≠ 1 := fun h1 => by have := congrArg re h1; simp at this; linarith [hmem.2.2.1]
                  have han_ζ : AnalyticAt ℂ rZ ρ := hζ_an' ρ hpt
                  have han_f : AnalyticAt ℂ f (sh ρ) :=
                    hf_an (sh ρ) (closedBall_subset_closedBall (by norm_num) (hmem13 ρ hρ))
                  have himp : ∀ n : ℕ, analyticOrderAt f (sh ρ) = n → analyticOrderAt rZ ρ = n := fun n hn => by
                    rw [han_f.analyticOrderAt_eq_natCast] at hn
                    rw [han_ζ.analyticOrderAt_eq_natCast]
                    obtain ⟨g₀, hg₀, hne₀, hfac₀⟩ := hn
                    refine ⟨fun w => g₀ (w - (y₀ : ℂ) * I), hg₀.comp (analyticAt_id.sub analyticAt_const), by simpa [sh] using hne₀, ?_⟩
                    have hcont : Tendsto (fun w : ℂ => w - (y₀ : ℂ) * I) (𝓝 ρ) (𝓝 (sh ρ)) :=
                      (continuous_id.sub continuous_const).continuousAt.tendsto
                    filter_upwards [hcont.eventually hfac₀] with w hw
                    simpa [f, sh, sub_add_cancel, sub_sub_sub_cancel_right] using hw
                  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hf_nt (sh ρ) (closedBall_subset_closedBall (by norm_num) (hmem13 ρ hρ)))
                  rw [← hn, himp n hn.symm]
                unfold ordN analyticOrderNatAt; rw [heq]
          _ = ∑ u ∈ Zright.image sh, ordN f u := (Finset.sum_image hinj).symm
          _ ≤ ∑ u ∈ S13, ordN f u := Finset.sum_le_sum_of_subset hsub
      exact_mod_cast hnat
    have hN_le : (N rZ t (t + 1) : ℝ) ≤ 2 * ∑ ρ ∈ Zright, (ordN rZ ρ : ℝ) := by
      have h1 : N rZ t (t + 1) ≤ 2 * ∑ ρ ∈ Zright, ordN rZ ρ := by
        unfold N Complex.zeroCountOn
        rw [finsum_mem_eq_finite_toFinset_sum _ (nontrivialZeros_finite t (t + 1))]
        change ∑ ρ ∈ Zall, ordN rZ ρ ≤ _
        omega
      exact_mod_cast h1
    have hA : 8 / L₀ ≤ max 1 (max (N_mid : ℝ) (8 / L₀)) := (le_max_right _ _).trans (le_max_right _ _)
    calc (N rZ t (t + 1) : ℝ) ≤ 2 * ((4 / L₀) * rlog (|t| + 3)) :=
          hN_le.trans (mul_le_mul_of_nonneg_left (hZright_le.trans hS13_sum) (by norm_num))
      _ = (8 / L₀) * rlog (|t| + 3) := by ring
      _ ≤ max 1 (max (N_mid : ℝ) (8 / L₀)) * rlog (|t| + 3) :=
          mul_le_mul_of_nonneg_right hA (by linarith)

end
end OMA_RvM

noncomputable section

open ZetaZeros Filter Classical MeasureTheory Set Topology AddCircle Finset Real
open scoped BigOperators ComplexConjugate

namespace OMA.H3R1H2Tail

/-- The concrete Montgomery–Taylor window `φ_{l,L}(t)`. -/
def phi (l L t : ℝ) : ℝ :=
  sqrt (cos (sqrt 2 * l * (t / L))) * smoothTransition (L / 2 - |t|)

/-- Distance from `γ` to the dyadic interval `I = [T, 2T]`. -/
def distI (T γ : ℝ) : ℝ := max 0 (max (T - γ) (γ - 2 * T))

lemma distI_of_le {T γ : ℝ} (hT : 0 ≤ T) (h : γ ≤ T) : distI T γ = T - γ := by
  have h1 : max (T - γ) (γ - 2 * T) = T - γ := max_eq_left (by linarith)
  rw [distI, h1, max_eq_right (by linarith)]

lemma distI_of_ge {T γ : ℝ} (hT : 0 ≤ T) (h : 2 * T ≤ γ) : distI T γ = γ - 2 * T := by
  have h1 : max (T - γ) (γ - 2 * T) = γ - 2 * T := max_eq_right (by linarith)
  rw [distI, h1, max_eq_right (by linarith)]

lemma phi_eq_zero_of_ge {l L t : ℝ} (ht : L / 2 ≤ |t|) : phi l L t = 0 := by
  unfold phi
  rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma phi_continuous (l L : ℝ) : Continuous (phi l L) := by
  unfold phi
  refine (continuous_sqrt.comp (continuous_cos.comp ?_)).mul
    (smoothTransition.continuous.comp (continuous_const.sub continuous_abs))
  exact continuous_const.mul (continuous_id.div_const L)

lemma cos_ge_three_fourths {l L t : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hL : 0 < L)
    (ht : |t| ≤ L / 2) : 3 / 4 ≤ cos (sqrt 2 * l * (t / L)) := by
  have h1 := one_sub_sq_div_two_le_cos (x := sqrt 2 * l * (t / L))
  have hsq : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have ht2 : t ^ 2 ≤ (L / 2) ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hl2 : l ^ 2 ≤ 1 := pow_le_one₀ hl0.le hl1
  have hq0 : 0 ≤ t ^ 2 / L ^ 2 := by positivity
  have hq : t ^ 2 / L ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have harg : (sqrt 2 * l * (t / L)) ^ 2 ≤ 1 / 2 := by
    rw [mul_pow, mul_pow, div_pow, hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl2) hq0]
  linarith

lemma integral_eq_interval_of_supp {L : ℝ} (hL : 0 < L) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (hf : ∀ t, L / 2 ≤ |t| → f t = 0) :
    ∫ t : ℝ, f t = ∫ t in (-(L / 2))..(L / 2), f t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  apply hf t
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma integral_phi_sq_ge {l L : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hL : 8 ≤ L) :
    L / 2 ≤ ∫ t : ℝ, phi l L t ^ 2 := by
  have hLpos : 0 < L := by linarith
  rw [integral_eq_interval_of_supp hLpos _ (fun t ht => by rw [phi_eq_zero_of_ge ht]; simp)]
  have hcont : Continuous (fun t => phi l L t ^ 2) := (phi_continuous l L).pow 2
  have hsub : ∫ t in (-(L / 2 - 1))..(L / 2 - 1), phi l L t ^ 2 ≤
      ∫ t in (-(L / 2))..(L / 2), phi l L t ^ 2 := by
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      (a := -(L / 2)) (b := -(L / 2 - 1)) (c := L / 2)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      (a := -(L / 2 - 1)) (b := L / 2 - 1) (c := L / 2)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)).symm
    have hnn1 : 0 ≤ ∫ t in (-(L / 2))..(-(L / 2 - 1)), phi l L t ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ ∫ t in (L / 2 - 1)..(L / 2), phi l L t ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    linarith
  have hcore : (3 / 4 : ℝ) * (L - 2) ≤ ∫ t in (-(L / 2 - 1))..(L / 2 - 1), phi l L t ^ 2 := by
    calc (3 / 4 : ℝ) * (L - 2)
        = ∫ _t in (-(L / 2 - 1))..(L / 2 - 1), (3 / 4 : ℝ) := by
            rw [intervalIntegral.integral_const]; norm_num; ring
      _ ≤ ∫ t in (-(L / 2 - 1))..(L / 2 - 1), phi l L t ^ 2 := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable (μ := volume) _ _)
              fun t ht => ?_
            have habs : |t| ≤ L / 2 - 1 := abs_le.mpr ht
            have hst : smoothTransition (L / 2 - |t|) = 1 :=
              smoothTransition.one_of_one_le (by linarith)
            unfold phi
            rw [hst, mul_one, sq_sqrt (by linarith [cos_ge_three_fourths (t := t) hl0 hl1 hLpos (by linarith)])]
            exact cos_ge_three_fourths (t := t) hl0 hl1 hLpos (by linarith)
  linarith

/- --- Section 1: Complex Parseval bound `∑ k, ‖u z k‖² ≤ exp(L / 2)` for `0 < z.re < 1` -/

lemma sum_norm_u_sq_le_exp {l L T : ℝ} {d : ℕ} (hL : 0 < L)
    (hInt : 0 < ∫ t : ℝ, phi l L t ^ 2) {z : ℂ} (hre0 : 0 < z.re) (hre1 : z.re < 1) :
    ∑ k : Fin d, ‖(∫ t : ℝ, (phi l L t : ℂ) * Complex.exp
        ((z - 1 / 2 - Complex.I * ((T : ℂ) + (((k : ℕ) : ℝ) : ℂ) * (2 * (π : ℂ) / (L : ℂ)))) * (t : ℂ))) /
        (sqrt (L * ∫ t : ℝ, phi l L t ^ 2) : ℂ)‖ ^ 2 ≤ exp (L / 2) := by
  have : Fact (0 < L) := ⟨hL⟩
  let g : ℝ → ℂ := fun t => (phi l L t : ℂ) * Complex.exp ((z - 1 / 2 - Complex.I * (T : ℂ)) * (t : ℂ))
  let F : AddCircle L → ℂ := AddCircle.liftIoc L (-(L / 2)) g
  have hF_cont : Continuous F := by
    refine AddCircle.liftIoc_continuous (p := L) (a := -(L / 2)) ?_ ?_
    · have h1 : phi l L (-(L / 2) + L) = 0 := phi_eq_zero_of_ge (by
        have : -(L / 2) + L = L / 2 := by ring
        rw [this, abs_of_pos (by linarith)])
      have h2 : phi l L (-(L / 2)) = 0 := phi_eq_zero_of_ge (by
        rw [abs_neg, abs_of_pos (by linarith)])
      simp [g, h1, h2]
    · exact ((Complex.continuous_ofReal.comp (phi_continuous l L)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn
  let fLp : Lp ℂ 2 (@haarAddCircle L ⟨hL⟩) :=
    ContinuousMap.toLp 2 (@haarAddCircle L ⟨hL⟩) ℂ ⟨F, hF_cont⟩
  have hf_ae : (fLp : AddCircle L → ℂ) =ᵐ[@haarAddCircle L ⟨hL⟩] F :=
    ContinuousMap.coeFn_toLp (@haarAddCircle L ⟨hL⟩) ⟨F, hF_cont⟩
  have hParseval := hasSum_sq_fourierCoeff fLp
  have hcoeff : ∀ k : ℤ, fourierCoeff fLp k =
      ((1 / L : ℝ) : ℂ) * ∫ t : ℝ, (phi l L t : ℂ) * Complex.exp
        ((z - 1 / 2 - Complex.I * ((T : ℂ) + ((k : ℝ) : ℂ) * (2 * (π : ℂ) / (L : ℂ)))) * (t : ℂ)) := by
    intro k
    have h1 : fourierCoeff fLp k = fourierCoeff F k := congrFun (fourierCoeff_congr_ae hf_ae) k
    rw [h1, fourierCoeff_eq_intervalIntegral F k (-(L / 2)), Complex.real_smul]
    congr 1
    have hadd : -(L / 2) + L = L / 2 := by ring
    have hIoc : ∫ t in (-(L / 2))..(-(L / 2) + L), @fourier L (-k) (t : AddCircle L) • F t =
        ∫ t in (-(L / 2))..(L / 2), @fourier L (-k) (t : AddCircle L) • g t := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith), hadd]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hF : F t = g t := AddCircle.liftIoc_coe_apply (by rwa [hadd])
      rw [hF]
    rw [hIoc, ← integral_eq_interval_of_supp hL _ (fun t ht => by simp [g, phi_eq_zero_of_ge ht])]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [fourier_coe_apply, smul_eq_mul, g]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
    ring
  have hnorm_rhs : ∫ x : AddCircle L, ‖(fLp : AddCircle L → ℂ) x‖ ^ 2 ∂haarAddCircle ≤
      ((∫ t : ℝ, phi l L t ^ 2) / L) * exp (L / 2) := by
    have hcongr : (fun x : AddCircle L => ‖(fLp : AddCircle L → ℂ) x‖ ^ 2) =ᵐ[@haarAddCircle L ⟨hL⟩]
        (fun x : AddCircle L => ‖F x‖ ^ 2) := by
      filter_upwards [hf_ae] with x hx; rw [hx]
    rw [integral_congr_ae hcongr]
    have hpre := AddCircle.intervalIntegral_preimage L (-(L / 2)) (fun x : AddCircle L => ‖F x‖ ^ 2)
    rw [volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal hL.le] at hpre
    have hI : ∫ x : AddCircle L, ‖F x‖ ^ 2 ∂haarAddCircle =
        (1 / L) * ∫ t in (-(L / 2))..(-(L / 2) + L), ‖F t‖ ^ 2 := by
      rw [smul_eq_mul] at hpre
      rw [hpre, ← mul_assoc, one_div_mul_cancel hL.ne', one_mul]
    rw [hI]
    have hadd : -(L / 2) + L = L / 2 := by ring
    have hIoc : ∫ t in (-(L / 2))..(-(L / 2) + L), ‖F t‖ ^ 2 =
        ∫ t in (-(L / 2))..(L / 2), ‖g t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith), hadd]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hF : F t = g t := AddCircle.liftIoc_coe_apply (by rwa [hadd])
      rw [hF]
    rw [hIoc]
    have hle_int : ∫ t in (-(L / 2))..(L / 2), ‖g t‖ ^ 2 ≤
        exp (L / 2) * ∫ t in (-(L / 2))..(L / 2), phi l L t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t ht => ?_
      · exact (((Complex.continuous_ofReal.comp (phi_continuous l L)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm.pow 2).intervalIntegrable (μ := volume) _ _
      · exact (continuous_const.mul ((phi_continuous l L).pow 2)).intervalIntegrable (μ := volume) _ _
      · dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, mul_pow, sq_abs,
          ← exp_nat_mul]
        have hre_eq : ((z - 1 / 2 - Complex.I * (T : ℂ)) * (t : ℂ)).re = (z.re - 1 / 2) * t := by
          simp [Complex.mul_re]
        rw [hre_eq, mul_comm (phi l L t ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        apply exp_le_exp.mpr
        have habs_y : |z.re - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have habs_t : |t| ≤ L / 2 := abs_le.mpr ht
        have h1 : (z.re - 1 / 2) * t ≤ |z.re - 1 / 2| * |t| := by
          calc (z.re - 1 / 2) * t ≤ |(z.re - 1 / 2) * t| := le_abs_self _
            _ = |z.re - 1 / 2| * |t| := abs_mul _ _
        nlinarith [abs_nonneg (z.re - 1 / 2), abs_nonneg t]
    have hphi_eq : ∫ t in (-(L / 2))..(L / 2), phi l L t ^ 2 = ∫ t : ℝ, phi l L t ^ 2 :=
      (integral_eq_interval_of_supp hL _ (fun t ht => by rw [phi_eq_zero_of_ge ht]; simp)).symm
    rw [hphi_eq] at hle_int
    calc (1 / L) * ∫ t in (-(L / 2))..(L / 2), ‖g t‖ ^ 2
        ≤ (1 / L) * (exp (L / 2) * ∫ t : ℝ, phi l L t ^ 2) :=
          mul_le_mul_of_nonneg_left hle_int (by positivity)
      _ = ((∫ t : ℝ, phi l L t ^ 2) / L) * exp (L / 2) := by ring
  let emb : Fin d ↪ ℤ := ⟨fun k => (k : ℕ), fun a b h => Fin.ext (Int.ofNat.inj h)⟩
  have hsum_le := sum_le_hasSum (Finset.univ.map emb) (fun _ _ => sq_nonneg _) hParseval
  rw [sum_map] at hsum_le
  have hLInt : 0 < (∫ t : ℝ, phi l L t ^ 2) / L := div_pos hInt hL
  have hscaled : ((∫ t : ℝ, phi l L t ^ 2) / L) *
      ∑ k : Fin d, ‖(∫ t : ℝ, (phi l L t : ℂ) * Complex.exp
        ((z - 1 / 2 - Complex.I * ((T : ℂ) + (((k : ℕ) : ℝ) : ℂ) * (2 * (π : ℂ) / (L : ℂ)))) * (t : ℂ))) /
        (sqrt (L * ∫ t : ℝ, phi l L t ^ 2) : ℂ)‖ ^ 2 =
      ∑ k : Fin d, ‖fourierCoeff fLp (emb k)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hcoeff (emb k)]
    have hemb : (((emb k : ℤ) : ℝ) : ℂ) = (((k : ℕ) : ℝ) : ℂ) := by
      change (((k : ℕ) : ℤ) : ℂ) = (((k : ℕ) : ℝ) : ℂ)
      push_cast; rfl
    rw [hemb]
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
    have hsq : sqrt (L * ∫ t : ℝ, phi l L t ^ 2) ^ 2 = L * ∫ t : ℝ, phi l L t ^ 2 :=
      sq_sqrt (mul_pos hL hInt).le
    rw [hsq]
    field_simp [hL.ne', hInt.ne']
  have htot : ((∫ t : ℝ, phi l L t ^ 2) / L) *
      ∑ k : Fin d, ‖(∫ t : ℝ, (phi l L t : ℂ) * Complex.exp
        ((z - 1 / 2 - Complex.I * ((T : ℂ) + (((k : ℕ) : ℝ) : ℂ) * (2 * (π : ℂ) / (L : ℂ)))) * (t : ℂ))) /
        (sqrt (L * ∫ t : ℝ, phi l L t ^ 2) : ℂ)‖ ^ 2 ≤
      ((∫ t : ℝ, phi l L t ^ 2) / L) * exp (L / 2) :=
    hscaled.le.trans (hsum_le.trans hnorm_rhs)
  exact le_of_mul_le_mul_left htot hLInt

/- --- Section 2: `C²` regularity, uniform `‖φ''‖₁ ≤ C_φ`, and 2× IBP decay -/

lemma ramp_contDiff {L : ℝ} (hL : 4 ≤ L) :
    ContDiff ℝ 2 (fun t : ℝ => smoothTransition (L / 2 - |t|)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht0 : t = 0
  · subst ht0
    have hconst : (fun x : ℝ => smoothTransition (L / 2 - |x|)) =ᶠ[𝓝 0] (fun _ => (1 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      exact smoothTransition.one_of_one_le (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq hconst
  · rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have heq : (fun x : ℝ => smoothTransition (L / 2 - |x|)) =ᶠ[𝓝 t]
          (fun x : ℝ => smoothTransition (L / 2 + x)) := by
        filter_upwards [Iio_mem_nhds hneg] with x hx
        rw [abs_of_neg hx, sub_neg_eq_add]
      refine (ContDiffAt.congr_of_eventuallyEq ?_ heq)
      exact (smoothTransition.contDiff (n := 2)).contDiffAt.comp t
        (contDiffAt_const.add contDiffAt_id)
    · have heq : (fun x : ℝ => smoothTransition (L / 2 - |x|)) =ᶠ[𝓝 t]
          (fun x : ℝ => smoothTransition (L / 2 - x)) := by
        filter_upwards [Ioi_mem_nhds hpos] with x hx
        rw [abs_of_pos hx]
      refine (ContDiffAt.congr_of_eventuallyEq ?_ heq)
      exact (smoothTransition.contDiff (n := 2)).contDiffAt.comp t
        (contDiffAt_const.sub contDiffAt_id)

lemma phi_contDiff {l L : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hL : 4 ≤ L) :
    ContDiff ℝ 2 (phi l L) := by
  have hLpos : 0 < L := by linarith
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge |t| (2 * L / 3) with ht | ht
  · unfold phi
    refine ContDiffAt.mul ?_ ((ramp_contDiff hL).contDiffAt)
    refine ContDiffAt.sqrt ?_ ?_
    · exact (Real.contDiff_cos.comp
        (contDiff_const.mul (contDiff_id.div_const L))).contDiffAt
    · have hs32 : sqrt 2 ≤ 3 / 2 := by
        nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
      have harg : |sqrt 2 * l * (t / L)| < π / 2 := by
        rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ sqrt 2 * l), abs_of_pos hLpos]
        have h1 : sqrt 2 * l ≤ 3 / 2 := by nlinarith
        have h2 : |t| / L < 2 / 3 := by rw [div_lt_iff₀ hLpos]; linarith
        have h3 : sqrt 2 * l * (|t| / L) < 1 := by nlinarith [div_nonneg (abs_nonneg t) hLpos.le]
        linarith [pi_gt_three]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1], (abs_lt.mp harg).2⟩).ne'
  · have hzero : phi l L =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {x : ℝ | L / 2 < |x|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds (show L / 2 < |t| by linarith)] with x hx
      exact phi_eq_zero_of_ge hx.le
    exact contDiffAt_const.congr_of_eventuallyEq hzero

lemma contDiff_two_deriv_differentiable {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  have h1 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
    rwa [show ((1 : WithTop ℕ∞) + 1) = (2 : WithTop ℕ∞) by rfl]
  exact (contDiff_succ_iff_deriv.mp h1).2.2.differentiable (by norm_num)

lemma contDiff_two_deriv2_continuous {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  have h1 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
    rwa [show ((1 : WithTop ℕ∞) + 1) = (2 : WithTop ℕ∞) by rfl]
  exact (contDiff_succ_iff_deriv.mp h1).2.2.continuous_deriv (by norm_num)

lemma exists_l1_deriv2_bound_mul_L :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ L : ℝ, 8 ≤ L →
      ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (phi l L)) t| ≤ Cφ * L := by
  let ϱ := smoothTransition
  have hϱ1_cont : Continuous (deriv ϱ) :=
    (smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  have hϱ2_cont : Continuous (deriv (deriv ϱ)) :=
    contDiff_two_deriv2_continuous (smoothTransition.contDiff (n := 2))
  obtain ⟨M1, hM1⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hϱ1_cont.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hϱ2_cont.continuousOn
  let M1' := max M1 0; let M2' := max M2 0
  have hϱ_d1_all : ∀ x : ℝ, |deriv ϱ x| ≤ M1' := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM1 x hx) (le_max_left _ _)
    · have h0 : deriv ϱ x = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h | h
        · have hev : ϱ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            eventually_of_mem (Iio_mem_nhds h) fun y hy => smoothTransition.zero_of_nonpos (le_of_lt hy)
          rw [hev.deriv_eq, deriv_const]
        · have hev : ϱ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            eventually_of_mem (Ioi_mem_nhds h) fun y hy => smoothTransition.one_of_one_le (le_of_lt hy)
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact le_max_right _ _
  have hϱ_d2_all : ∀ x : ℝ, |deriv (deriv ϱ) x| ≤ M2' := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM2 x hx) (le_max_left _ _)
    · have h0 : deriv (deriv ϱ) x = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h | h
        · have hev : deriv ϱ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            eventually_of_mem (Iio_mem_nhds h) fun y hy => by
              have h1 : ϱ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
                eventually_of_mem (Iio_mem_nhds hy) fun z hz => smoothTransition.zero_of_nonpos (le_of_lt hz)
              rw [h1.deriv_eq, deriv_const]
          rw [hev.deriv_eq, deriv_const]
        · have hev : deriv ϱ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            eventually_of_mem (Ioi_mem_nhds h) fun y hy => by
              have h1 : ϱ =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
                eventually_of_mem (Ioi_mem_nhds hy) fun z hz => smoothTransition.one_of_one_le (le_of_lt hz)
              rw [h1.deriv_eq, deriv_const]
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact le_max_right _ _
  refine ⟨1 + 2 * M1' + M2', by positivity, fun l ⟨hl0, hl1⟩ L hL => ?_⟩
  have hLpos : 0 < L := by linarith
  let c : ℝ := sqrt 2 * l / L
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 2 / L := by
    dsimp [c]; have hs2 : sqrt 2 ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
    exact div_le_div_of_nonneg_right (by nlinarith) hLpos.le
  let f : ℝ → ℝ := fun t => sqrt (cos (c * t))
  let g : ℝ → ℝ := fun t => ϱ (L / 2 - |t|)
  have hphi_eq : phi l L = fun t => f t * g t := by
    funext t; unfold phi; dsimp [f, g, c]; congr 3; ring
  have hf_cos : ∀ x, |x| ≤ 5 * L / 8 → 1 / 2 ≤ cos (c * x) := fun x hx => by
    have h1 := one_sub_sq_div_two_le_cos (x := c * x)
    have hs2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have hcx : (c * x) ^ 2 ≤ 1 := by
      have hsq : x ^ 2 ≤ (5 * L / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hc2 : c ^ 2 ≤ 2 / L ^ 2 := by
        dsimp [c]; rw [div_pow, mul_pow, hs2]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg l, hl0, hl1]) (sq_nonneg L)
      have : (c * x) ^ 2 = c ^ 2 * x ^ 2 := mul_pow _ _ _
      rw [this]
      calc c ^ 2 * x ^ 2 ≤ (2 / L ^ 2) * (5 * L / 8) ^ 2 := mul_le_mul hc2 hsq (sq_nonneg _) (by positivity)
        _ = 25 / 32 := by field_simp [hLpos.ne']; ring
        _ ≤ 1 := by norm_num
    linarith
  have hf_d1 : ∀ x, |x| ≤ 5 * L / 8 →
      HasDerivAt f (-(c / 2) * sin (c * x) / sqrt (cos (c * x))) x := fun x hx => by
    have hpos : 0 < cos (c * x) := by linarith [hf_cos x hx]
    have hsqp : 0 < sqrt (cos (c * x)) := sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun y => c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    have h2 : HasDerivAt f (-sin (c * x) * c / (2 * sqrt (cos (c * x)))) x :=
      ((hasDerivAt_cos (c * x)).comp x h1).sqrt hpos.ne'
    exact h2.congr_deriv (by field_simp [hsqp.ne'])
  have hf_d2 : ∀ t, |t| ≤ L / 2 →
      HasDerivAt (deriv f) (-(c ^ 2 / 4) * (2 * cos (c * t) ^ 2 + sin (c * t) ^ 2) /
        (cos (c * t) * sqrt (cos (c * t)))) t := fun t ht => by
    have hev : deriv f =ᶠ[𝓝 t] fun x => -(c / 2) * sin (c * x) / sqrt (cos (c * x)) :=
      eventually_of_mem (Metric.ball_mem_nhds t (show 0 < L / 8 by positivity)) fun x hx => by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact (hf_d1 x (by linarith [abs_sub_abs_le_abs_sub x t])).deriv
    have hpos : 0 < cos (c * t) := by linarith [hf_cos t (by linarith)]
    have hsqpos : 0 < sqrt (cos (c * t)) := sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun y => c * y) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hnum := ((hasDerivAt_sin (c * t)).comp t h1).const_mul (-(c / 2))
    have hden := ((hasDerivAt_cos (c * t)).comp t h1).sqrt hpos.ne'
    have hq := (hnum.div hden hsqpos.ne').congr_of_eventuallyEq hev
    refine hq.congr_deriv ?_
    simp only [Function.comp_apply]
    have hsq : sqrt (cos (c * t)) ^ 2 = cos (c * t) := sq_sqrt hpos.le
    field_simp [hpos.ne', hsqpos.ne']; nlinarith [hsq]
  have hpt_bd : ∀ t ∈ Set.Icc (-(L / 2)) (L / 2), |deriv (deriv (phi l L)) t| ≤ 1 + 2 * M1' + M2' := fun t ht => by
    have habs : |t| ≤ L / 2 := abs_le.mpr ht
    have hcos : 1 / 2 ≤ cos (c * t) := hf_cos t (by linarith)
    have hsqc : 1 / 2 ≤ sqrt (cos (c * t)) := by
      have : (1 / 2 : ℝ) ^ 2 ≤ cos (c * t) := by linarith
      exact (le_sqrt (by norm_num) (by linarith)).mpr this
    have hf0 : |f t| ≤ 1 := by
      rw [abs_of_nonneg (sqrt_nonneg _)]; exact (sqrt_le_one.mpr (cos_le_one _))
    have hf1 : |deriv f t| ≤ 1 / 2 := by
      rw [(hf_d1 t (by linarith)).deriv, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < c / 2),
        abs_of_pos (by linarith : 0 < sqrt (cos (c * t)))]
      calc (c / 2) * |sin (c * t)| / sqrt (cos (c * t))
          ≤ ((2 / L) / 2) * 1 / (1 / 2) := div_le_div₀ (by positivity)
            (mul_le_mul (div_le_div_of_nonneg_right hc_le (by norm_num)) (abs_sin_le_one _) (abs_nonneg _) (by positivity))
            (by norm_num) hsqc
        _ = 2 / L := by ring
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
    have hf2 : |deriv (deriv f) t| ≤ 1 := by
      rw [(hf_d2 t habs).deriv, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < c ^ 2 / 4),
        abs_of_nonneg (by positivity : 0 ≤ 2 * cos (c * t) ^ 2 + sin (c * t) ^ 2),
        abs_of_pos (by positivity : 0 < cos (c * t) * sqrt (cos (c * t)))]
      have hnum : 2 * cos (c * t) ^ 2 + sin (c * t) ^ 2 ≤ 2 := by
        nlinarith [sin_sq_add_cos_sq (c * t), cos_sq_le_one (c * t)]
      have hden : 1 / 4 ≤ cos (c * t) * sqrt (cos (c * t)) := by nlinarith
      have hc2 : c ^ 2 / 4 ≤ 1 / L ^ 2 := by
        have h1 : c ^ 2 ≤ (2 / L) ^ 2 := pow_le_pow_left₀ hc_pos.le hc_le 2
        have h2 : (2 / L) ^ 2 / 4 = 1 / L ^ 2 := by ring
        linarith
      calc (c ^ 2 / 4) * (2 * cos (c * t) ^ 2 + sin (c * t) ^ 2) / (cos (c * t) * sqrt (cos (c * t)))
          ≤ (1 / L ^ 2) * 2 / (1 / 4) := div_le_div₀ (by positivity)
            (mul_le_mul hc2 hnum (by positivity) (by positivity)) (by norm_num) hden
        _ = 8 / L ^ 2 := by ring
        _ ≤ 1 := by rw [div_le_one (sq_pos_of_pos hLpos)]; nlinarith
    have hg_cont : ContDiff ℝ 2 g := ramp_contDiff (by linarith)
    have hg0 : |g t| ≤ 1 := by rw [abs_of_nonneg (smoothTransition.nonneg _)]; exact smoothTransition.le_one _
    have hg12 : |deriv g t| ≤ M1' ∧ |deriv (deriv g) t| ≤ M2' := by
      by_cases ht1 : |t| < 1
      · have hev : g =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          eventually_of_mem (Metric.ball_mem_nhds t (show 0 < 1 by norm_num)) fun x hx => by
            rw [Metric.mem_ball, Real.dist_eq] at hx
            exact smoothTransition.one_of_one_le (by linarith [abs_sub_abs_le_abs_sub x t])
        have hd1 : deriv g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hev.deriv.mono fun x hx => by simp [hx]
        rw [hev.deriv_eq, hd1.deriv_eq, deriv_const, deriv_const, abs_zero]
        exact ⟨le_max_right _ _, le_max_right _ _⟩
      · have ht1' : 1 ≤ |t| := not_lt.mp ht1
        rcases le_or_gt 0 t with htp | htn
        · have ht_pos : 0 < t := by rw [abs_of_nonneg htp] at ht1'; linarith
          have hev : g =ᶠ[𝓝 t] fun x => ϱ (L / 2 - x) :=
            eventually_of_mem (Ioi_mem_nhds ht_pos) fun x hx => by
              simp [g, abs_of_pos (Set.mem_Ioi.mp hx)]
          have hd1 : deriv g =ᶠ[𝓝 t] fun x => -deriv ϱ (L / 2 - x) :=
            hev.deriv.mono fun x hx => by
              rw [hx]
              have h1 : HasDerivAt (fun y => L / 2 - y) (-1) x := (hasDerivAt_id x).const_sub (L / 2)
              simpa [Function.comp_def] using ((smoothTransition.contDiff (n := 2)).differentiable (by norm_num) (L / 2 - x)).hasDerivAt.comp x h1 |>.deriv
          have hd2_val : deriv (deriv g) t = deriv (deriv ϱ) (L / 2 - t) := by
            rw [hd1.deriv_eq]
            have h1 : HasDerivAt (fun y => L / 2 - y) (-1) t := (hasDerivAt_id t).const_sub (L / 2)
            have h2 := ((contDiff_two_deriv_differentiable (smoothTransition.contDiff (n := 2)) (L / 2 - t)).hasDerivAt.comp t h1).neg
            simpa [Function.comp_def] using h2.deriv
          rw [hd1.self_of_nhds, abs_neg, hd2_val]
          exact ⟨hϱ_d1_all _, hϱ_d2_all _⟩
        · have hev : g =ᶠ[𝓝 t] fun x => ϱ (L / 2 + x) :=
            eventually_of_mem (Iio_mem_nhds htn) fun x hx => by
              simp [g, abs_of_neg (Set.mem_Iio.mp hx), sub_neg_eq_add]
          have hd1 : deriv g =ᶠ[𝓝 t] fun x => deriv ϱ (L / 2 + x) :=
            hev.deriv.mono fun x hx => by
              rw [hx]
              have h1 : HasDerivAt (fun y => L / 2 + y) 1 x := (hasDerivAt_id x).const_add (L / 2)
              simpa [Function.comp_def] using ((smoothTransition.contDiff (n := 2)).differentiable (by norm_num) (L / 2 + x)).hasDerivAt.comp x h1 |>.deriv
          have hd2_val : deriv (deriv g) t = deriv (deriv ϱ) (L / 2 + t) := by
            rw [hd1.deriv_eq]
            have h1 : HasDerivAt (fun y => L / 2 + y) 1 t := (hasDerivAt_id t).const_add (L / 2)
            have h2 := ((contDiff_two_deriv_differentiable (smoothTransition.contDiff (n := 2)) (L / 2 + t)).hasDerivAt.comp t h1).deriv
            simpa [Function.comp_def] using h2
          rw [hd1.self_of_nhds, hd2_val]
          exact ⟨hϱ_d1_all _, hϱ_d2_all _⟩
    have hprod_d1 : deriv (fun x => f x * g x) =ᶠ[𝓝 t] fun x => deriv f x * g x + f x * deriv g x :=
      eventually_of_mem (Metric.ball_mem_nhds t (show 0 < L / 8 by positivity)) fun x hx => by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact deriv_mul (hf_d1 x (by linarith [abs_sub_abs_le_abs_sub x t])).differentiableAt (hg_cont.differentiable (by norm_num) x)
    have hprod_d2 : deriv (deriv (phi l L)) t = deriv (deriv f) t * g t + 2 * (deriv f t * deriv g t) + f t * deriv (deriv g) t := by
      rw [hphi_eq, hprod_d1.deriv_eq]
      have hfd1 := (hf_d1 t (by linarith)).differentiableAt.hasDerivAt
      have hfd2 := (hf_d2 t habs).differentiableAt.hasDerivAt
      have hgd1 := (hg_cont.differentiable (by norm_num) t).hasDerivAt
      have hgd2 := (contDiff_two_deriv_differentiable hg_cont t).hasDerivAt
      have hd := ((hfd2.mul hgd1).add (hfd1.mul hgd2)).deriv
      change deriv (deriv f * g + f * deriv g) t = _
      rw [hd]; ring
    rw [hprod_d2]
    calc |deriv (deriv f) t * g t + 2 * (deriv f t * deriv g t) + f t * deriv (deriv g) t|
        ≤ |deriv (deriv f) t * g t + 2 * (deriv f t * deriv g t)| + |f t * deriv (deriv g) t| := abs_add_le _ _
      _ ≤ (|deriv (deriv f) t * g t| + |2 * (deriv f t * deriv g t)|) + |f t * deriv (deriv g) t| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |deriv (deriv f) t| * |g t| + 2 * (|deriv f t| * |deriv g t|) + |f t| * |deriv (deriv g) t| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 * 1 + 2 * ((1 / 2) * M1') + 1 * M2' := by
          have := mul_le_mul hf2 hg0 (abs_nonneg _) zero_le_one
          have := mul_le_mul hf1 hg12.1 (abs_nonneg _) (by norm_num)
          have := mul_le_mul hf0 hg12.2 (abs_nonneg _) zero_le_one
          linarith
      _ ≤ 1 + 2 * M1' + M2' := by linarith [le_max_right M1 0]
  have hcont : Continuous (fun t => |deriv (deriv (phi l L)) t|) :=
    (contDiff_two_deriv2_continuous (phi_contDiff hl0 hl1.le (by linarith))).abs
  calc ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (phi l L)) t|
      ≤ ∫ _t in (-(L / 2))..(L / 2), (1 + 2 * M1' + M2') :=
        intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _) intervalIntegrable_const hpt_bd
    _ = (1 + 2 * M1' + M2') * L := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma norm_phiHat_le_of_ibp {l L : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hL : 8 ≤ L)
    {Cφ : ℝ} (hCφ : ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (phi l L)) t| ≤ Cφ)
    {y r : ℝ} (hy : |y| ≤ 1 / 2) (hr : r ≠ 0) :
    ‖∫ t : ℝ, (phi l L t : ℂ) * Complex.exp (((y : ℂ) + Complex.I * (r : ℂ)) * (t : ℂ))‖ ≤
      exp (L / 4) * Cφ / r ^ 2 := by
  have hLpos : 0 < L := by linarith
  set w : ℂ := (y : ℂ) + Complex.I * (r : ℂ)
  have hw_ne : w ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [w] at this; exact hr this
  have hr_le_w : |r| ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    simpa [w] using this
  have hphiC : ContDiff ℝ 2 (phi l L) := phi_contDiff hl0 hl1 (by linarith)
  have hzero_bdy : ∀ s ∈ ({-(L / 2), L / 2} : Set ℝ),
      phi l L s = 0 ∧ deriv (phi l L) s = 0 := by
    intro s hs
    have habs : |s| = L / 2 := by
      rcases hs with rfl | rfl
      · rw [abs_neg, abs_of_pos (by linarith)]
      · rw [abs_of_pos (by linarith)]
    refine ⟨phi_eq_zero_of_ge habs.ge, ?_⟩
    -- deriv vanishes at ± L/2 since phi ≡ 0 on one side and phi is differentiable
    rcases hs with rfl | rfl
    · have hleft : ∀ x < -(L / 2), phi l L x = 0 := fun x hx =>
        phi_eq_zero_of_ge (by rw [abs_of_neg (by linarith)]; linarith)
      have hhd := (hphiC.differentiable (by norm_num) (-(L / 2))).hasDerivAt.hasDerivWithinAt (s := Iic (-(L / 2)))
      have hhd0 : HasDerivWithinAt (phi l L) 0 (Iic (-(L / 2))) (-(L / 2)) := by
        refine (hasDerivWithinAt_const (-(L / 2)) (Iic (-(L / 2))) (0 : ℝ)).congr ?_ (phi_eq_zero_of_ge (by rw [abs_neg, abs_of_pos (by linarith)]))
        intro x hx; rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hlt
        · exact phi_eq_zero_of_ge (by rw [abs_neg, abs_of_pos (by linarith)])
        · exact hleft x hlt
      exact (hhd.derivWithin (uniqueDiffOn_Iic _ _ (Set.mem_Iic.mpr le_rfl))).symm.trans
        (hhd0.derivWithin (uniqueDiffOn_Iic _ _ (Set.mem_Iic.mpr le_rfl)))
    · have hright : ∀ x > L / 2, phi l L x = 0 := fun x hx =>
        phi_eq_zero_of_ge (by rw [abs_of_pos (by linarith)]; linarith)
      have hhd := (hphiC.differentiable (by norm_num) (L / 2)).hasDerivAt.hasDerivWithinAt (s := Ici (L / 2))
      have hhd0 : HasDerivWithinAt (phi l L) 0 (Ici (L / 2)) (L / 2) := by
        refine (hasDerivWithinAt_const (L / 2) (Ici (L / 2)) (0 : ℝ)).congr ?_ (phi_eq_zero_of_ge (by rw [abs_of_pos (by linarith)]))
        intro x hx; rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hgt
        · exact phi_eq_zero_of_ge (by rw [abs_of_pos (by linarith)])
        · exact hright x hgt
      exact (hhd.derivWithin (uniqueDiffOn_Ici _ _ (Set.mem_Ici.mpr le_rfl))).symm.trans
        (hhd0.derivWithin (uniqueDiffOn_Ici _ _ (Set.mem_Ici.mpr le_rfl)))
  have h1 : ∫ t : ℝ, (phi l L t : ℂ) * Complex.exp (w * (t : ℂ)) =
      ∫ t in (-(L / 2))..(L / 2), (phi l L t : ℂ) * Complex.exp (w * (t : ℂ)) :=
    integral_eq_interval_of_supp hLpos _ (fun t ht => by simp [phi_eq_zero_of_ge ht])
  have hExpDeriv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp (w * (x : ℂ)) / w) (Complex.exp (w * (t : ℂ))) t := by
    intro t
    have h0 : HasDerivAt (fun x : ℝ => w * (x : ℂ)) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w
    have h1' := (Complex.hasDerivAt_exp (w * (t : ℂ))).comp t h0
    have h2 := h1'.div_const w
    simpa [mul_div_cancel_right₀ _ hw_ne] using h2
  have hPhiDeriv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => ((phi l L x : ℝ) : ℂ)) ((deriv (phi l L) t : ℝ) : ℂ) t := fun t => by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hphiC.differentiable (by norm_num) t).hasDerivAt
  have hPhi1Deriv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => ((deriv (phi l L) x : ℝ) : ℂ)) ((deriv (deriv (phi l L)) t : ℝ) : ℂ) t := fun t => by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (contDiff_two_deriv_differentiable hphiC t).hasDerivAt
  have hibp1 : ∫ t in (-(L / 2))..(L / 2), (phi l L t : ℂ) * Complex.exp (w * (t : ℂ)) =
      -(w⁻¹) * ∫ t in (-(L / 2))..(L / 2), ((deriv (phi l L) t  : ℝ) : ℂ) * Complex.exp (w * (t : ℂ)) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(L / 2)) (b := L / 2)
      (u := fun x => ((phi l L x : ℝ) : ℂ)) (v := fun x => Complex.exp (w * (x : ℂ)) / w)
      (u' := fun x => ((deriv (phi l L) x : ℝ) : ℂ)) (v' := fun x => Complex.exp (w * (x : ℂ)))
      (fun t _ => hPhiDeriv t) (fun t _ => hExpDeriv t)
      ((Complex.continuous_ofReal.comp (hphiC.continuous_deriv (by norm_num))).intervalIntegrable (μ := volume) _ _)
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (μ := volume) _ _)
    have hbl := (hzero_bdy (-(L / 2)) (Or.inl rfl)).1
    have hbr := (hzero_bdy (L / 2) (Or.inr rfl)).1
    rw [hbl, hbr] at h
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_sub] at h
    rw [h, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hibp2 : ∫ t in (-(L / 2))..(L / 2), ((deriv (phi l L) t  : ℝ) : ℂ) * Complex.exp (w * (t : ℂ)) =
      -(w⁻¹) * ∫ t in (-(L / 2))..(L / 2), ((deriv (deriv (phi l L)) t  : ℝ) : ℂ) * Complex.exp (w * (t : ℂ)) := by
    have hcont2 : Continuous (deriv (deriv (phi l L))) := contDiff_two_deriv2_continuous hphiC
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -(L / 2)) (b := L / 2)
      (u := fun x => ((deriv (phi l L) x : ℝ) : ℂ)) (v := fun x => Complex.exp (w * (x : ℂ)) / w)
      (u' := fun x => ((deriv (deriv (phi l L)) x : ℝ) : ℂ)) (v' := fun x => Complex.exp (w * (x : ℂ)))
      (fun t _ => hPhi1Deriv t) (fun t _ => hExpDeriv t)
      ((Complex.continuous_ofReal.comp hcont2).intervalIntegrable (μ := volume) _ _)
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (μ := volume) _ _)
    have hbl := (hzero_bdy (-(L / 2)) (Or.inl rfl)).2
    have hbr := (hzero_bdy (L / 2) (Or.inr rfl)).2
    rw [hbl, hbr] at h
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_sub] at h
    rw [h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [h1, hibp1, hibp2, ← mul_assoc, neg_mul_neg, show w⁻¹ * w⁻¹ = (w ^ 2)⁻¹ by rw [sq, mul_inv],
    norm_mul, norm_inv, norm_pow]
  have hcont2 : Continuous (deriv (deriv (phi l L))) := contDiff_two_deriv2_continuous hphiC
  have hint_bd : ‖∫ t in (-(L / 2))..(L / 2), ((deriv (deriv (phi l L)) t  : ℝ) : ℂ) * Complex.exp (w * (t : ℂ))‖ ≤
      exp (L / 4) * Cφ := by
    calc ‖∫ t in (-(L / 2))..(L / 2), ((deriv (deriv (phi l L)) t  : ℝ) : ℂ) * Complex.exp (w * (t : ℂ))‖
        ≤ ∫ t in (-(L / 2))..(L / 2), ‖((deriv (deriv (phi l L)) t  : ℝ) : ℂ) * Complex.exp (w * (t : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ t in (-(L / 2))..(L / 2), exp (L / 4) * |deriv (deriv (phi l L)) t| := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (((Complex.continuous_ofReal.comp hcont2).mul
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm.intervalIntegrable (μ := volume) _ _)
            ((continuous_const.mul hcont2.abs).intervalIntegrable (μ := volume) _ _)
            fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          apply exp_le_exp.mpr
          have hre : (w * (t : ℂ)).re = y * t := by simp [w, Complex.mul_re]
          rw [hre]
          have habs_t : |t| ≤ L / 2 := abs_le.mpr ht
          calc y * t ≤ |y * t| := le_abs_self _
            _ = |y| * |t| := abs_mul _ _
            _ ≤ (1 / 2) * (L / 2) := mul_le_mul hy habs_t (abs_nonneg _) (by norm_num)
            _ = L / 4 := by ring
      _ = exp (L / 4) * ∫ t in (-(L / 2))..(L / 2), |deriv (deriv (phi l L)) t| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ exp (L / 4) * Cφ := mul_le_mul_of_nonneg_left hCφ (by positivity)
  have hr2 : r ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hr_le_w 2
  have hinv_le : (‖w‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_ne_zero hr) hr2
  calc (‖w‖ ^ 2)⁻¹ * ‖∫ t in (-(L / 2))..(L / 2), ((deriv (deriv (phi l L)) t  : ℝ) : ℂ) * Complex.exp (w * (t : ℂ))‖
      ≤ (r ^ 2)⁻¹ * (exp (L / 4) * Cφ) :=
        mul_le_mul hinv_le hint_bd (norm_nonneg _) (by positivity)
    _ = exp (L / 4) * Cφ / r ^ 2 := by ring

/- --- Section 3: Grid sum & unit-window count (adapted from Anthropic's `zeta23`) -/

lemma inv_pow_four_step {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    h * ((a + h) ^ 4)⁻¹ ≤ ((a ^ 3)⁻¹ - ((a + h) ^ 3)⁻¹) / 3 := by
  have hah : 0 < a + h := by linarith
  rw [← sub_nonneg]
  have key : ((a ^ 3)⁻¹ - ((a + h) ^ 3)⁻¹) / 3 - h * ((a + h) ^ 4)⁻¹ =
      (6 * a ^ 2 * h ^ 2 + 4 * a * h ^ 3 + h ^ 4) / (3 * a ^ 3 * (a + h) ^ 4) := by
    field_simp; ring
  rw [key]; positivity

lemma sum_inv_pow_four_le_telescope {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (d : ℕ) :
    ∑ k ∈ range (d + 1), ((D + k * h) ^ 4)⁻¹ ≤
      (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_four_step (a := D + d * h) (h := h) (by positivity) hh
    have hstep' : ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 4)⁻¹ ≤
        (((D + d * h) ^ 3)⁻¹ - ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 3)⁻¹) / (3 * h) := by
      have e : D + ((d + 1 : ℕ) : ℝ) * h = D + d * h + h := by push_cast; ring
      rw [e, le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 3 by norm_num)]
    have hcomb : ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h) +
        (((D + d * h) ^ 3)⁻¹ - ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 3)⁻¹) / (3 * h) =
        ((D ^ 3)⁻¹ - ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 3)⁻¹) / (3 * h) := by ring
    linarith

lemma grid_sum_le {T L γ : ℝ} {d : ℕ} (hL : 2 ≤ L) (hT : 0 < T)
    (hd : (d : ℝ) * (2 * π / L) ≤ T) (hD : 1 ≤ distI T γ) :
    ∑ k : Fin d, (|γ - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ ≤ L * ((distI T γ) ^ 3)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (|γ - (T + (k : ℝ) * (2 * π / L))| ^ 4)⁻¹)]
  set h := 2 * π / L
  have hLpos : 0 < L := by linarith
  have hh : 0 < h := by positivity
  have hsum4 : ∀ {D : ℝ}, 1 ≤ D → ∑ k ∈ range d, ((D + k * h) ^ 4)⁻¹ ≤ L * (D ^ 3)⁻¹ := by
    intro D hD1
    have hD0 : 0 < D := by linarith
    have h1 : ∑ k ∈ range d, ((D + k * h) ^ 4)⁻¹ ≤ (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h) := by
      cases d with
      | zero => simp only [range_zero, sum_empty]; positivity
      | succ d =>
        have htel := sum_inv_pow_four_le_telescope hD0 hh d
        have hsub_div : ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h) =
            (D ^ 3)⁻¹ / (3 * h) - ((D + d * h) ^ 3)⁻¹ / (3 * h) := sub_div _ _ _
        have hnn : 0 ≤ ((D + d * h) ^ 3)⁻¹ / (3 * h) := by positivity
        linarith
    have h2 : (D ^ 4)⁻¹ ≤ (D ^ 3)⁻¹ := by
      apply inv_anti₀ (by positivity)
      calc D ^ 3 = D ^ 3 * 1 := by ring
        _ ≤ D ^ 3 * D := mul_le_mul_of_nonneg_left hD1 (by positivity)
        _ = D ^ 4 := by ring
    have h3 : (D ^ 3)⁻¹ / (3 * h) = (L / (6 * π)) * (D ^ 3)⁻¹ := by
      dsimp [h]; field_simp; ring
    have h4 : L / (6 * π) ≤ L / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [Real.two_le_pi])
    have hD3 : 0 ≤ (D ^ 3)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h4 hD3]
  have hside : 1 ≤ T - γ ∨ 1 ≤ γ - 2 * T := by
    unfold distI at hD
    rcases le_max_iff.mp hD with h0 | h1
    · exact absurd h0 (by norm_num)
    · exact le_max_iff.mp h1
  rcases hside with hlt | hgt
  · have hDeq : distI T γ = T - γ := distI_of_le hT.le (by linarith)
    rw [hDeq] at hD ⊢
    have hterm : ∀ k ∈ range d, (|γ - (T + k * h)| ^ 4)⁻¹ = ((T - γ + k * h) ^ 4)⁻¹ := by
      intro k _
      have hk : 0 ≤ (k : ℝ) * h := by positivity
      rw [abs_of_nonpos (by linarith)]; ring
    rw [sum_congr rfl hterm]
    exact hsum4 hD
  · have hDeq : distI T γ = γ - 2 * T := distI_of_ge hT.le (by linarith)
    rw [hDeq] at hD ⊢
    rw [← sum_range_reflect]
    have hterm : ∀ k ∈ range d,
        (|γ - (T + ((d - 1 - k : ℕ) : ℝ) * h)| ^ 4)⁻¹ ≤ ((γ - 2 * T + k * h) ^ 4)⁻¹ := by
      intro k hk
      have hkd : k < d := mem_range.mp hk
      have hcast : ((d - 1 - k : ℕ) : ℝ) = d - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have hk0 : 0 ≤ (k : ℝ) * h := by positivity
      have hle : T + ((d : ℝ) - 1 - k) * h ≤ 2 * T - h - k * h := by nlinarith
      have hpos : γ - 2 * T + k * h ≤ γ - (T + ((d : ℝ) - 1 - k) * h) := by linarith
      have hpos' : 0 < γ - 2 * T + k * h := by linarith
      rw [abs_of_pos (by linarith)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos'.le hpos 4)
    exact (sum_le_sum hterm).trans (hsum4 hD)

lemma inv_pow_three_step {a : ℝ} (ha : 0 < a) :
    ((a + 1) ^ 3)⁻¹ ≤ ((a ^ 2)⁻¹ - ((a + 1) ^ 2)⁻¹) / 2 := by
  rw [← sub_nonneg]
  have key : ((a ^ 2)⁻¹ - ((a + 1) ^ 2)⁻¹) / 2 - ((a + 1) ^ 3)⁻¹ =
      (3 * a + 1) / (2 * a ^ 2 * (a + 1) ^ 3) := by field_simp; ring
  rw [key]; positivity

lemma inv_pow_two_step {a : ℝ} (ha : 0 < a) :
    ((a + 1) ^ 2)⁻¹ ≤ a⁻¹ - (a + 1)⁻¹ := by
  rw [← sub_nonneg]
  have key : a⁻¹ - (a + 1)⁻¹ - ((a + 1) ^ 2)⁻¹ = 1 / (a * (a + 1) ^ 2) := by field_simp; ring
  rw [key]; positivity

lemma sum_inv_pow_three_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 3)⁻¹ ≤ (D ^ 3)⁻¹ + (D ^ 2)⁻¹ / 2 := by
  have htel : ∀ m : ℕ, ∑ i ∈ range (m + 1), ((D + i) ^ 3)⁻¹ ≤
      (D ^ 3)⁻¹ + ((D ^ 2)⁻¹ - ((D + m) ^ 2)⁻¹) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have hs := inv_pow_three_step (a := D + m) (by positivity)
      have e : D + ((m + 1 : ℕ) : ℝ) = D + m + 1 := by push_cast; ring
      rw [e]; linarith
  cases n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ m => linarith [htel m, show (0 : ℝ) ≤ ((D + m) ^ 2)⁻¹ by positivity]

lemma sum_inv_pow_two_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ + D⁻¹ := by
  have htel : ∀ m : ℕ, ∑ i ∈ range (m + 1), ((D + i) ^ 2)⁻¹ ≤
      (D ^ 2)⁻¹ + (D⁻¹ - (D + m)⁻¹) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have hs := inv_pow_two_step (a := D + m) (by positivity)
      have e : D + ((m + 1 : ℕ) : ℝ) = D + m + 1 := by push_cast; ring
      rw [e]; linarith
  cases n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ m => linarith [htel m, show (0 : ℝ) ≤ (D + m)⁻¹ by positivity]

lemma sum_window_weights_at_two (F : Finset ℕ) {B : ℝ} (hB : 2 ≤ B)
    (hF : ∀ j ∈ F, 1 ≤ j) :
    ∑ j ∈ F, ((max (2 : ℝ) j) ^ 3)⁻¹ * log (B + j) ≤
      log B + 1 := by
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ log B := log_nonneg (by linarith)
  set g : ℕ → ℝ := fun j => ((max (2 : ℝ) j) ^ 3)⁻¹ * log (B + j)
  have hg_nn : ∀ j, 0 ≤ g j := fun j =>
    mul_nonneg (by positivity) (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  set M : ℕ := F.sup id + 1
  have hsub : F ⊆ Finset.Ico 1 M := fun j hj =>
    Finset.mem_Ico.mpr ⟨hF j hj, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  calc ∑ j ∈ F, g j ≤ ∑ j ∈ Finset.Ico 1 M, g j :=
        sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hg_nn j
    _ = ∑ i ∈ range (M - 1), g (1 + i) := Finset.sum_Ico_eq_sum_range _ _ _
    _ ≤ log B + 1 := by
        cases hM : M - 1 with
        | zero => simp only [range_zero, sum_empty]; linarith
        | succ n =>
          rw [sum_range_succ']
          have hlog_add : ∀ x : ℝ, 0 ≤ x → log (B + x) ≤ log B + x / B := fun x hx => by
            have e : B + x = B * (1 + x / B) := by field_simp
            rw [e, log_mul hB0.ne' (by positivity)]
            linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x / B by positivity)]
          have hfirst : g (1 + 0) ≤ (1 / 8 : ℝ) * log B + 1 / (8 * B) := by
            simp only [g, add_zero, Nat.cast_one]
            rw [max_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
            have hl := hlog_add 1 zero_le_one
            have hinv : ((2 : ℝ) ^ 3)⁻¹ = 1 / 8 := by norm_num
            have hdiv : (1 / 8 : ℝ) * (1 / B) = 1 / (8 * B) := by ring
            rw [hinv]; nlinarith
          have hrest : ∀ i ∈ range n, g (1 + (i + 1)) ≤
              (((2 : ℝ) + i) ^ 3)⁻¹ * log B + (((2 : ℝ) + i) ^ 2)⁻¹ / B := by
            intro i _
            simp only [g]
            have hcast : ((1 + (i + 1) : ℕ) : ℝ) = (2 : ℝ) + (i : ℝ) := by push_cast; ring
            rw [hcast, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) i])]
            have hpos : (0 : ℝ) < (2 : ℝ) + (i : ℝ) := by positivity
            have hl := hlog_add ((2 : ℝ) + (i : ℝ)) hpos.le
            calc (((2 : ℝ) + (i : ℝ)) ^ 3)⁻¹ * log (B + ((2 : ℝ) + (i : ℝ)))
                ≤ (((2 : ℝ) + (i : ℝ)) ^ 3)⁻¹ * (log B + ((2 : ℝ) + (i : ℝ)) / B) :=
                  mul_le_mul_of_nonneg_left hl (by positivity)
              _ = (((2 : ℝ) + (i : ℝ)) ^ 3)⁻¹ * log B + (((2 : ℝ) + (i : ℝ)) ^ 2)⁻¹ / B := by
                  field_simp [hpos.ne', hB0.ne']
          have hsum_r : ∑ i ∈ range n, g (1 + (i + 1)) ≤
              ((2 ^ 3 : ℝ)⁻¹ + (2 ^ 2 : ℝ)⁻¹ / 2) * log B + ((2 ^ 2 : ℝ)⁻¹ + (2 : ℝ)⁻¹) / B := by
            calc ∑ i ∈ range n, g (1 + (i + 1))
                ≤ ∑ i ∈ range n, ((((2 : ℝ) + i) ^ 3)⁻¹ * log B + (((2 : ℝ) + i) ^ 2)⁻¹ / B) :=
                  sum_le_sum hrest
              _ = (∑ i ∈ range n, (((2 : ℝ) + i) ^ 3)⁻¹) * log B +
                  (∑ i ∈ range n, (((2 : ℝ) + i) ^ 2)⁻¹) / B := by
                  rw [sum_add_distrib, sum_mul, sum_div]
              _ ≤ ((2 ^ 3 : ℝ)⁻¹ + (2 ^ 2 : ℝ)⁻¹ / 2) * log B +
                  ((2 ^ 2 : ℝ)⁻¹ + (2 : ℝ)⁻¹) / B := by
                  gcongr
                  · exact sum_inv_pow_three_le two_pos n
                  · exact sum_inv_pow_two_le two_pos n
          have hB1 : 1 / B ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos hB
          have hB8 : 1 / (8 * B) ≤ 1 / 16 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have h34 : ((2 ^ 2 : ℝ)⁻¹ + (2 : ℝ)⁻¹) / B ≤ 3 / 8 := by
            rw [div_le_iff₀ hB0]; norm_num; linarith
          norm_num at hsum_r ⊢
          linarith

/- --- Section 4: Tail Frobenius norm bound from `hloc` and `hN` -/

lemma off_window_finset_sum_le
    {A₀ Cφ T L : ℝ} {d : ℕ}
    (hA₀1 : 1 ≤ A₀) (_hCφ0 : 0 ≤ Cφ) (hT10 : 10 < T)
    (hloc : ∀ t : ℝ, (N riemannZeta t (t + 1) : ℝ) ≤ A₀ * log (|t| + 3))
    (Z : Finset ℂ) (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T))
    (u : ℂ → Fin d → ℂ)
    (hu_parseval : ∀ z : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1},
      ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤ exp (L / 2))
    (hu_tail : ∀ z : {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1},
      1 ≤ distI T z.1.im →
      ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤ 2 * Cφ ^ 2 * exp (L / 2) * ((distI T z.1.im) ^ 3)⁻¹)
    (F : Finset {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1})
    (hF_out : ∀ z ∈ F, z.1 ∉ Z) :
    ∑ z ∈ F, (analyticOrderNatAt riemannZeta z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤
      (8 * Cφ ^ 2 * A₀ + 4 * A₀) * exp (L / 2) * log (4 * T) := by
  let Ztype := {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}
  let m := analyticOrderNatAt riemannZeta
  have sum_union_le : ∀ (a b : Finset Ztype) (f : Ztype → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ a ∪ b, f x ≤ (∑ x ∈ a, f x) + ∑ x ∈ b, f x := fun a b f hf => by
    have h := Finset.sum_union_inter (s₁ := a) (s₂ := b) (f := f)
    have hnn : 0 ≤ ∑ x ∈ a ∩ b, f x := sum_nonneg fun x _ => hf x
    linarith
  have hwin_sum : ∀ (a : ℝ) (s : Finset Ztype), (∀ z ∈ s, a < z.1.im ∧ z.1.im ≤ a + 1) →
      ∑ z ∈ s, (m z.1 : ℝ) ≤ A₀ * log (|a| + 3) := by
    intro a s hs
    have hfin : (nontrivialZeros riemannZeta a (a + 1)).Finite := by
      apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + (|a| + 1))).finite_riemannZeta_zeros).subset
      intro w hw
      refine ⟨?_, hw.1⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hw.2.1] at h
      have him : |w.im| ≤ |a| + 1 := abs_le.mpr ⟨by linarith [neg_abs_le a, hw.2.2.2.1],
        by linarith [le_abs_self a, hw.2.2.2.2]⟩
      linarith [hw.2.2.1]
    have hNeq : (N riemannZeta a (a + 1) : ℝ) = ∑ w ∈ hfin.toFinset, (m w : ℝ) := by
      unfold N Complex.zeroCountOn
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.cast_sum]
    refine le_trans ?_ (hloc a)
    rw [hNeq]
    let emb : Ztype ↪ ℂ := Function.Embedding.subtype _
    have hsub : s.map emb ⊆ hfin.toFinset := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
      rw [Set.Finite.mem_toFinset]
      exact ⟨z.2.1, z.2.2.1, z.2.2.2, (hs z hz).1, (hs z hz).2⟩
    calc ∑ z ∈ s, (m z.1 : ℝ) = ∑ w ∈ s.map emb, (m w : ℝ) :=
          (sum_map s emb (fun w => (m w : ℝ))).symm
      _ ≤ ∑ w ∈ hfin.toFinset, (m w : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  let F_lo := F.filter fun z => z.1.im ≤ T - 2
  let F_hi := F.filter fun z => 2 * T + 2 < z.1.im
  let F_col := F.filter fun z => T - 2 < z.1.im ∧ z.1.im ≤ 2 * T + 2
  have hsplit : ∑ z ∈ F, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 =
      (∑ z ∈ F_lo, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2) +
      (∑ z ∈ F_hi, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2) +
      (∑ z ∈ F_col, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2) := by
    have h1 : F = F_lo ∪ (F_hi ∪ F_col) := by
      ext z; simp only [Finset.mem_union, mem_filter, F_lo, F_hi, F_col]
      constructor
      · intro hz
        rcases le_or_gt z.1.im (T - 2) with h | h
        · exact Or.inl ⟨hz, h⟩
        · rcases lt_or_ge (2 * T + 2) z.1.im with h2 | h2
          · exact Or.inr (Or.inl ⟨hz, h2⟩)
          · exact Or.inr (Or.inr ⟨hz, h, h2⟩)
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hd1 : Disjoint F_lo (F_hi ∪ F_col) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_union, mem_filter, F_lo, F_hi, F_col] at h1 h2
      rcases h2 with h2 | h2 <;> linarith
    have hd2 : Disjoint F_hi F_col := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [mem_filter, F_hi, F_col] at h1 h2; linarith
    conv_lhs => rw [h1, sum_union hd1, sum_union hd2]
    ring
  have hlo_bd : ∑ z ∈ F_lo, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤
      2 * Cφ ^ 2 * exp (L / 2) * A₀ * (log (2 * T + 4) + 1) := by
    have h1 : ∑ z ∈ F_lo, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤
        2 * Cφ ^ 2 * exp (L / 2) * ∑ z ∈ F_lo, (m z.1 : ℝ) * ((T - z.1.im) ^ 3)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun z hz => ?_
      have hle : z.1.im ≤ T - 2 := (mem_filter.mp hz).2
      have hDeq : distI T z.1.im = T - z.1.im := distI_of_le (by linarith) (by linarith)
      have hu := hu_tail z (by rw [hDeq]; linarith)
      rw [hDeq] at hu
      calc (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2
          ≤ (m z.1 : ℝ) * (2 * Cφ ^ 2 * exp (L / 2) * ((T - z.1.im) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
        _ = 2 * Cφ ^ 2 * exp (L / 2) * ((m z.1 : ℝ) * ((T - z.1.im) ^ 3)⁻¹) := by ring
    refine h1.trans ?_
    rw [mul_assoc (2 * Cφ ^ 2 * exp (L / 2))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let key : Ztype → ℕ := fun z => ⌊T - z.1.im⌋₊
    rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := F_lo.image key)
      (fun z hz => Finset.mem_image_of_mem key hz)]
    have hfib : ∀ j ∈ F_lo.image key,
        ∑ z ∈ F_lo with key z = j, (m z.1 : ℝ) * ((T - z.1.im) ^ 3)⁻¹ ≤
          A₀ * (((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ * log ((2 * T + 4) + j)) := by
      intro j _
      have hM : (0 : ℝ) < max (2 : ℝ) (j : ℝ) := lt_max_of_lt_left two_pos
      calc ∑ z ∈ F_lo with key z = j, (m z.1 : ℝ) * ((T - z.1.im) ^ 3)⁻¹
          ≤ ∑ z ∈ F_lo with key z = j, (m z.1 : ℝ) * ((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ := by
            refine sum_le_sum fun z hz => ?_
            have hzf := mem_filter.mp hz
            have hle : z.1.im ≤ T - 2 := (mem_filter.mp hzf.1).2
            have hjle : (j : ℝ) ≤ T - z.1.im := by
              rw [← hzf.2]; exact Nat.floor_le (by linarith)
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact inv_anti₀ (pow_pos hM 3) (pow_le_pow_left₀ hM.le (max_le (by linarith) hjle) 3)
        _ = ((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ * ∑ z ∈ F_lo with key z = j, (m z.1 : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ * (A₀ * log ((2 * T + 4) + j)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hw := hwin_sum (T - j - 1) (F_lo.filter fun z => key z = j) fun z hz => by
              have hzf := mem_filter.mp hz
              have hle : z.1.im ≤ T - 2 := (mem_filter.mp hzf.1).2
              have hj1 : (j : ℝ) ≤ T - z.1.im := by rw [← hzf.2]; exact Nat.floor_le (by linarith)
              have hj2 : T - z.1.im < j + 1 := by rw [← hzf.2]; exact Nat.lt_floor_add_one _
              exact ⟨by linarith, by linarith⟩
            refine hw.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
            apply log_le_log (by positivity)
            have habs : |T - j - 1| ≤ T + j + 1 := by
              rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
            linarith
        _ = A₀ * (((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ * log ((2 * T + 4) + j)) := by ring
    refine (sum_le_sum hfib).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine sum_window_weights_at_two (F_lo.image key) (by linarith) fun j hj => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
    have hle : z.1.im ≤ T - 2 := (mem_filter.mp hz).2
    have h2 : (2 : ℕ) ≤ ⌊T - z.1.im⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact le_trans (by decide : 1 ≤ 2) h2
  have hhi_bd : ∑ z ∈ F_hi, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤
      2 * Cφ ^ 2 * exp (L / 2) * A₀ * (log (2 * T + 4) + 1) := by
    have h1 : ∑ z ∈ F_hi, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤
        2 * Cφ ^ 2 * exp (L / 2) * ∑ z ∈ F_hi, (m z.1 : ℝ) * ((z.1.im - 2 * T) ^ 3)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun z hz => ?_
      have hgt : 2 * T + 2 < z.1.im := (mem_filter.mp hz).2
      have hDeq : distI T z.1.im = z.1.im - 2 * T := distI_of_ge (by linarith) (by linarith)
      have hu := hu_tail z (by rw [hDeq]; linarith)
      rw [hDeq] at hu
      calc (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2
          ≤ (m z.1 : ℝ) * (2 * Cφ ^ 2 * exp (L / 2) * ((z.1.im - 2 * T) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
        _ = 2 * Cφ ^ 2 * exp (L / 2) * ((m z.1 : ℝ) * ((z.1.im - 2 * T) ^ 3)⁻¹) := by ring
    refine h1.trans ?_
    rw [mul_assoc (2 * Cφ ^ 2 * exp (L / 2))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let key : Ztype → ℕ := fun z => ⌈z.1.im - 2 * T⌉₊ - 1
    have hkey_prop : ∀ z ∈ F_hi, 2 ≤ key z ∧ (key z : ℝ) < z.1.im - 2 * T ∧ z.1.im - 2 * T ≤ (key z : ℝ) + 1 := by
      intro z hz
      have hgt : 2 * T + 2 < z.1.im := (mem_filter.mp hz).2
      have hceil_gt : 2 < ⌈z.1.im - 2 * T⌉₊ := by
        by_contra hle; push Not at hle
        have h1' : z.1.im - 2 * T ≤ (⌈z.1.im - 2 * T⌉₊ : ℝ) := Nat.le_ceil _
        have h2' : (⌈z.1.im - 2 * T⌉₊ : ℝ) ≤ 2 := by exact_mod_cast hle
        linarith
      have hge2 : 2 ≤ key z := by dsimp [key]; omega
      have hsucc : ((key z : ℕ) : ℝ) + 1 = (⌈z.1.im - 2 * T⌉₊ : ℝ) := by
        dsimp [key]; rw [Nat.cast_sub (by omega)]; simp
      have hhi' : z.1.im - 2 * T ≤ (key z : ℝ) + 1 := by rw [hsucc]; exact Nat.le_ceil _
      have hlo' : (key z : ℝ) < z.1.im - 2 * T := by
        by_contra hle; push Not at hle
        have hc : ⌈z.1.im - 2 * T⌉₊ ≤ key z := Nat.ceil_le.mpr hle
        dsimp [key] at hc; omega
      exact ⟨hge2, hlo', hhi'⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := F_hi.image key)
      (fun z hz => Finset.mem_image_of_mem key hz)]
    have hfib : ∀ j ∈ F_hi.image key,
        ∑ z ∈ F_hi with key z = j, (m z.1 : ℝ) * ((z.1.im - 2 * T) ^ 3)⁻¹ ≤
          A₀ * (((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ * log ((2 * T + 4) + j)) := by
      intro j _
      have hM : (0 : ℝ) < max (2 : ℝ) (j : ℝ) := lt_max_of_lt_left two_pos
      calc ∑ z ∈ F_hi with key z = j, (m z.1 : ℝ) * ((z.1.im - 2 * T) ^ 3)⁻¹
          ≤ ∑ z ∈ F_hi with key z = j, (m z.1 : ℝ) * ((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ := by
            refine sum_le_sum fun z hz => ?_
            have hzf := mem_filter.mp hz
            have hgt : 2 * T + 2 < z.1.im := (mem_filter.mp hzf.1).2
            have hp := hkey_prop z hzf.1
            have hjle : (j : ℝ) ≤ z.1.im - 2 * T := by rw [← hzf.2]; exact hp.2.1.le
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact inv_anti₀ (pow_pos hM 3) (pow_le_pow_left₀ hM.le (max_le (by linarith) hjle) 3)
        _ = ((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ * ∑ z ∈ F_hi with key z = j, (m z.1 : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ * (A₀ * log ((2 * T + 4) + j)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hw := hwin_sum (2 * T + j) (F_hi.filter fun z => key z = j) fun z hz => by
              have hzf := mem_filter.mp hz
              have hp := hkey_prop z hzf.1
              rw [hzf.2] at hp
              exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
            refine hw.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
            apply log_le_log (by positivity)
            rw [abs_of_pos (by positivity)]
            linarith
        _ = A₀ * (((max (2 : ℝ) (j : ℝ)) ^ 3)⁻¹ * log ((2 * T + 4) + j)) := by ring
    refine (sum_le_sum hfib).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine sum_window_weights_at_two (F_hi.image key) (by linarith) fun j hj => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
    exact le_trans (by decide : 1 ≤ 2) (hkey_prop z hz).1
  have hcol_bd : ∑ z ∈ F_col, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤
      4 * A₀ * exp (L / 2) * log (2 * T + 5) := by
    have h1 : ∑ z ∈ F_col, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤
        exp (L / 2) * ∑ z ∈ F_col, (m z.1 : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [mul_comm (exp (L / 2))]
      exact mul_le_mul_of_nonneg_left (hu_parseval z) (Nat.cast_nonneg _)
    refine h1.trans ?_
    have hcol_out : ∀ z ∈ F_col, z.1.im ≤ T ∨ 2 * T < z.1.im := by
      intro z hz
      have hzF : z ∈ F := (mem_filter.mp hz).1
      have hout : z.1 ∉ Z := hF_out z hzF
      by_contra h
      push Not at h
      have hmem : z.1 ∈ nontrivialZeros riemannZeta T (2 * T) :=
        ⟨z.2.1, z.2.2.1, z.2.2.2, h.1, h.2⟩
      rw [← hZ] at hmem
      exact hout hmem
    let s1 := F_col.filter fun z => T - 2 < z.1.im ∧ z.1.im ≤ T - 1
    let s2 := F_col.filter fun z => T - 1 < z.1.im ∧ z.1.im ≤ T
    let s3 := F_col.filter fun z => 2 * T < z.1.im ∧ z.1.im ≤ 2 * T + 1
    let s4 := F_col.filter fun z => 2 * T + 1 < z.1.im ∧ z.1.im ≤ 2 * T + 2
    have hsub : F_col ⊆ s1 ∪ (s2 ∪ (s3 ∪ s4)) := by
      intro z hz
      have hbd := (mem_filter.mp hz).2
      simp only [Finset.mem_union, mem_filter, s1, s2, s3, s4]
      rcases hcol_out z hz with hlo | hhi
      · rcases le_or_gt z.1.im (T - 1) with h1 | h1
        · exact Or.inl ⟨hz, hbd.1, h1⟩
        · exact Or.inr (Or.inl ⟨hz, h1, hlo⟩)
      · rcases le_or_gt z.1.im (2 * T + 1) with h2 | h2
        · exact Or.inr (Or.inr (Or.inl ⟨hz, hhi, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hz, h2, hbd.2⟩))
    have hsum_le : ∑ z ∈ F_col, (m z.1 : ℝ) ≤
        (∑ z ∈ s1, (m z.1 : ℝ)) + (∑ z ∈ s2, (m z.1 : ℝ)) +
        (∑ z ∈ s3, (m z.1 : ℝ)) + (∑ z ∈ s4, (m z.1 : ℝ)) := by
      have hu1 := sum_union_le s1 (s2 ∪ (s3 ∪ s4)) (fun z => (m z.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
      have hu2 := sum_union_le s2 (s3 ∪ s4) (fun z => (m z.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
      have hu3 := sum_union_le s3 s4 (fun z => (m z.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
      have hss := sum_le_sum_of_subset_of_nonneg hsub (f := fun z : Ztype => (m z.1 : ℝ))
        (fun _ _ _ => Nat.cast_nonneg _)
      linarith
    have hbound_s : ∀ (a : ℝ) (s : Finset Ztype), (∀ z ∈ s, a < z.1.im ∧ z.1.im ≤ a + 1) →
        |a| + 3 ≤ 2 * T + 5 → ∑ z ∈ s, (m z.1 : ℝ) ≤ A₀ * log (2 * T + 5) := by
      intro a s hs ha
      exact (hwin_sum a s hs).trans (mul_le_mul_of_nonneg_left
        (log_le_log (by positivity) ha) (by linarith))
    have hs1 : ∑ z ∈ s1, (m z.1 : ℝ) ≤ A₀ * log (2 * T + 5) :=
      hbound_s (T - 2) s1 (fun z hz => by have := (mem_filter.mp hz).2; exact ⟨this.1, by linarith [this.2]⟩)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have hs2 : ∑ z ∈ s2, (m z.1 : ℝ) ≤ A₀ * log (2 * T + 5) :=
      hbound_s (T - 1) s2 (fun z hz => by have := (mem_filter.mp hz).2; exact ⟨this.1, by linarith [this.2]⟩)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have hs3 : ∑ z ∈ s3, (m z.1 : ℝ) ≤ A₀ * log (2 * T + 5) :=
      hbound_s (2 * T) s3 (fun z hz => (mem_filter.mp hz).2)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have hs4 : ∑ z ∈ s4, (m z.1 : ℝ) ≤ A₀ * log (2 * T + 5) :=
      hbound_s (2 * T + 1) s4 (fun z hz => by have := (mem_filter.mp hz).2; exact ⟨this.1, by linarith [this.2]⟩)
        (by rw [abs_of_pos (by linarith)]; linarith)
    have htot : ∑ z ∈ F_col, (m z.1 : ℝ) ≤ 4 * A₀ * log (2 * T + 5) := by linarith
    calc exp (L / 2) * ∑ z ∈ F_col, (m z.1 : ℝ)
        ≤ exp (L / 2) * (4 * A₀ * log (2 * T + 5)) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = 4 * A₀ * exp (L / 2) * log (2 * T + 5) := by ring
  have hlog1 : log (2 * T + 4) ≤ log (4 * T) :=
    log_le_log (by linarith) (by linarith)
  have hlog2 : log (2 * T + 5) ≤ log (4 * T) :=
    log_le_log (by linarith) (by linarith)
  have h1_le_log : (1 : ℝ) ≤ log (4 * T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  have hC1 : 2 * Cφ ^ 2 * exp (L / 2) * A₀ * (log (2 * T + 4) + 1) ≤
      4 * Cφ ^ 2 * A₀ * exp (L / 2) * log (4 * T) := by
    calc 2 * Cφ ^ 2 * exp (L / 2) * A₀ * (log (2 * T + 4) + 1)
        ≤ 2 * Cφ ^ 2 * exp (L / 2) * A₀ * (2 * log (4 * T)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * Cφ ^ 2 * A₀ * exp (L / 2) * log (4 * T) := by ring
  have hC2 : 4 * A₀ * exp (L / 2) * log (2 * T + 5) ≤
      4 * A₀ * exp (L / 2) * log (4 * T) :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  calc ∑ z ∈ F, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2
      = (∑ z ∈ F_lo, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2) +
        (∑ z ∈ F_hi, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2) +
        (∑ z ∈ F_col, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2) := hsplit
    _ ≤ 4 * Cφ ^ 2 * A₀ * exp (L / 2) * log (4 * T) +
        4 * Cφ ^ 2 * A₀ * exp (L / 2) * log (4 * T) +
        4 * A₀ * exp (L / 2) * log (4 * T) := by linarith
    _ = (8 * Cφ ^ 2 * A₀ + 4 * A₀) * exp (L / 2) * log (4 * T) := by ring

theorem tail_frob_of_rvm
    (hloc : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (N riemannZeta t (t + 1) : ℝ) ≤ A₀ * log (|t| + 3))
    (hN_low : ∀ᶠ T : ℝ in atTop, T * (log T / (2 * π)) ≤ 3 / 2 * (N riemannZeta T (2 * T) : ℝ)) :
    OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H3_R1.H2]
  obtain ⟨A₀, hA₀1, hloc⟩ := hloc
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_l1_deriv2_bound_mul_L
  intro ε hε l ⟨hl0, hl1⟩
  have hL_top : Tendsto (fun T : ℝ => l * log (T / (2 * π))) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))).const_mul_atTop hl0
  let K0 : ℝ := 8 * Cφ ^ 2 * A₀ + 4 * A₀
  have hK0_pos : 0 < K0 := by positivity
  have ho_T : Tendsto (fun T : ℝ => K0 ^ 2 * T ^ l * log (4 * T) ^ 4 / (T * log T))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun T : ℝ => log (4 * T) ^ 4 / T ^ (1 - l)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => log u ^ 4 / u ^ (1 - l)) atTop (𝓝 0) := by
        have hpos : 0 < (1 - l) / 4 := by linarith
        have hlo := (isLittleO_log_rpow_atTop hpos).tendsto_div_nhds_zero
        have hsq := hlo.pow 4
        rw [zero_pow (by norm_num)] at hsq
        refine hsq.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [div_pow, ← rpow_natCast (u ^ ((1 - l) / 4)), ← rpow_mul hu.le]
        congr 2; ring
      have h4 : Tendsto (fun T : ℝ => 4 * T) atTop atTop :=
        tendsto_id.const_mul_atTop (by norm_num)
      have h2 := (h1.comp h4).const_mul ((4 : ℝ) ^ (1 - l))
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      simp only [Function.comp_apply]
      rw [mul_rpow (by norm_num) hT.le]
      have h4ne : ((4 : ℝ) ^ (1 - l)) ≠ 0 := (rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [h4ne]
    have hmul := (hpow.const_mul (K0 ^ 2)).mul
      (Tendsto.div_atTop (tendsto_const_nhds (x := (1 : ℝ))) tendsto_log_atTop)
    simp only [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := by linarith
    have hpow_eq : T ^ l / T = (T ^ (1 - l))⁻¹ := by
      rw [rpow_sub hT0, rpow_one, inv_div]
    have hTpow_ne : T ^ (1 - l) ≠ 0 := (rpow_pos_of_pos hT0 _).ne'
    have hlog_ne : log T ≠ 0 := (log_pos hT).ne'
    calc K0 ^ 2 * (log (4 * T) ^ 4 / T ^ (1 - l)) * (1 / log T)
        = K0 ^ 2 * log (4 * T) ^ 4 * (T ^ (1 - l))⁻¹ / log T := by ring
      _ = K0 ^ 2 * log (4 * T) ^ 4 * (T ^ l / T) / log T := by rw [← hpow_eq]
      _ = K0 ^ 2 * T ^ l * log (4 * T) ^ 4 / (T * log T) := by ring
  filter_upwards [
    hN_low,
    hL_top.eventually_ge_atTop 8,
    eventually_gt_atTop (10 : ℝ),
    ho_T.eventually (Iio_mem_nhds (show 0 < ε / (3 * π) by positivity))]
    with T hNT hL8 hT10 hsmall
  intro Z hZ
  let m := analyticOrderNatAt riemannZeta
  let L := l * log (T / (2 * π))
  let d := ⌊L * T / (2 * π)⌋₊
  let u : ℂ → Fin d → ℂ := fun z k =>
    (∫ t : ℝ, (phi l L t : ℂ) * Complex.exp
      ((z - 1 / 2 - Complex.I * ((T : ℂ) + (((k : ℕ) : ℝ) : ℂ) * (2 * (π : ℂ) / (L : ℂ)))) * (t : ℂ))) /
      (sqrt (L * ∫ t : ℝ, phi l L t ^ 2) : ℂ)
  have hLpos : 0 < L := by linarith
  have hInt_ge : L / 2 ≤ ∫ t : ℝ, phi l L t ^ 2 := integral_phi_sq_ge hl0 hl1.le hL8
  have hInt_pos : 0 < ∫ t : ℝ, phi l L t ^ 2 := by linarith
  have hexp_le : exp (L / 2) ≤ T ^ (l / 2) := by
    have h1 : L / 2 = (l / 2) * log (T / (2 * π)) := by dsimp [L]; ring
    rw [h1, ← log_rpow (by positivity), exp_log (by positivity)]
    exact rpow_le_rpow (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]) (by positivity)
  -- Per-zero squared norm bound on all nontrivial zeros
  let Ztype := {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}
  have hu_parseval : ∀ z : Ztype, ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤ exp (L / 2) := fun z =>
    sum_norm_u_sq_le_exp hLpos hInt_pos z.2.2.1 z.2.2.2
  have hu_tail : ∀ z : Ztype, 1 ≤ distI T z.1.im →
      ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤ 2 * (Cφ * sqrt L) ^ 2 * exp (L / 2) * ((distI T z.1.im) ^ 3)⁻¹ := by
    intro z hD
    have hgrid : ∑ k : Fin d, (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ ≤
        L * ((distI T z.1.im) ^ 3)⁻¹ := by
      refine grid_sum_le (by linarith) (by linarith) ?_ hD
      have hfl : (d : ℝ) ≤ L * T / (2 * π) := Nat.floor_le (by positivity)
      calc (d : ℝ) * (2 * π / L) ≤ (L * T / (2 * π)) * (2 * π / L) :=
            mul_le_mul_of_nonneg_right hfl (by positivity)
        _ = T := by field_simp [hLpos.ne', pi_ne_zero]
    have hpt : ∀ k : Fin d, ‖u z.1 k‖ ^ 2 ≤
        (2 / L ^ 2) * (exp (L / 4) * (Cφ * L)) ^ 2 * (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ := by
      intro k
      have hk_in : T ≤ T + (k : ℕ) * (2 * π / L) ∧ T + (k : ℕ) * (2 * π / L) < 2 * T := by
        have hfl : (d : ℝ) ≤ L * T / (2 * π) := Nat.floor_le (by positivity)
        have hkd : ((k : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast k.2
        have hdh : (d : ℝ) * (2 * π / L) ≤ T := by
          calc (d : ℝ) * (2 * π / L) ≤ (L * T / (2 * π)) * (2 * π / L) :=
                mul_le_mul_of_nonneg_right hfl (by positivity)
            _ = T := by field_simp [hLpos.ne', pi_ne_zero]
        constructor
        · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k : ℕ)) (show 0 ≤ 2 * π / L by positivity)]
        · have hh : 0 < 2 * π / L := by positivity
          nlinarith
      have hrne : z.1.im - (T + (k : ℕ) * (2 * π / L)) ≠ 0 := by
        unfold distI at hD
        rcases le_max_iff.mp hD with h0 | h1
        · linarith
        · rcases le_max_iff.mp h1 with hlt | hgt <;> linarith
      have hibp := norm_phiHat_le_of_ibp hl0 hl1.le hL8 (hCφ l ⟨hl0, hl1⟩ L hL8)
        (y := z.1.re - 1 / 2) (r := z.1.im - (T + (k : ℕ) * (2 * π / L)))
        (abs_le.mpr ⟨by linarith [z.2.2.1], by linarith [z.2.2.2]⟩) hrne
      have harg_eq : z.1 - 1 / 2 - Complex.I * ((T : ℂ) + (((k : ℕ) : ℝ) : ℂ) * (2 * (π : ℂ) / (L : ℂ))) =
          ((z.1.re - 1 / 2 : ℝ) : ℂ) + Complex.I * ((z.1.im - (T + (k : ℕ) * (2 * π / L)) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      have hnum_le : ‖∫ t : ℝ, (phi l L t : ℂ) * Complex.exp
          ((z.1 - 1 / 2 - Complex.I * ((T : ℂ) + (((k : ℕ) : ℝ) : ℂ) * (2 * (π : ℂ) / (L : ℂ)))) * (t : ℂ))‖ ≤
          exp (L / 4) * (Cφ * L) / (z.1.im - (T + (k : ℕ) * (2 * π / L))) ^ 2 := by
        rw [harg_eq]; exact hibp
      have hden_ge : L ^ 2 / 2 ≤ L * ∫ t : ℝ, phi l L t ^ 2 := by nlinarith
      have hsq_eq : ‖(sqrt (L * ∫ t : ℝ, phi l L t ^ 2) : ℂ)‖ ^ 2 = L * ∫ t : ℝ, phi l L t ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_sqrt (mul_pos hLpos hInt_pos).le]
      dsimp only [u]
      rw [norm_div, div_pow, hsq_eq]
      have hnum_sq : ‖∫ t : ℝ, (phi l L t : ℂ) * Complex.exp
          ((z.1 - 1 / 2 - Complex.I * ((T : ℂ) + (((k : ℕ) : ℝ) : ℂ) * (2 * (π : ℂ) / (L : ℂ)))) * (t : ℂ))‖ ^ 2 ≤
          (exp (L / 4) * (Cφ * L)) ^ 2 * (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ := by
        calc _ ≤ (exp (L / 4) * (Cφ * L) / (z.1.im - (T + (k : ℕ) * (2 * π / L))) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnum_le 2
          _ = (exp (L / 4) * (Cφ * L)) ^ 2 * (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ := by
              rw [div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, div_eq_mul_inv,
                show (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4) =
                  (z.1.im - (T + (k : ℕ) * (2 * π / L))) ^ 4 by
                    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]]
      calc _ ≤ ((exp (L / 4) * (Cφ * L)) ^ 2 * (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹) / (L ^ 2 / 2) :=
            div_le_div₀ (by positivity) hnum_sq (by positivity) hden_ge
        _ = (2 / L ^ 2) * (exp (L / 4) * (Cφ * L)) ^ 2 * (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ := by ring
    have hexp_sq : exp (L / 4) ^ 2 = exp (L / 2) := by
      rw [← exp_nat_mul]; congr 1; ring
    calc ∑ k : Fin d, ‖u z.1 k‖ ^ 2
        ≤ ∑ k : Fin d, (2 / L ^ 2) * (exp (L / 4) * (Cφ * L)) ^ 2 *
            (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ := sum_le_sum fun k _ => hpt k
      _ = (2 / L ^ 2) * (exp (L / 4) * (Cφ * L)) ^ 2 *
            ∑ k : Fin d, (|z.1.im - (T + (k : ℕ) * (2 * π / L))| ^ 4)⁻¹ := by rw [mul_sum]
      _ ≤ (2 / L ^ 2) * (exp (L / 4) * (Cφ * L)) ^ 2 * (L * ((distI T z.1.im) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left hgrid (by positivity)
      _ = 2 * (Cφ * sqrt L) ^ 2 * exp (L / 2) * ((distI T z.1.im) ^ 3)⁻¹ := by
            have hmul : (exp (L / 4) * (Cφ * L)) ^ 2 = exp (L / 2) * Cφ ^ 2 * L ^ 2 := by
              rw [mul_pow, mul_pow, hexp_sq]; ring
            have hsqL : (Cφ * sqrt L) ^ 2 = Cφ ^ 2 * L := by
              rw [mul_pow, sq_sqrt hLpos.le]
            rw [hmul, hsqL]; field_simp [hLpos.ne']
  have hL_le_log : L ≤ log (4 * T) := by
    have h1 : log (T / (2 * π)) ≤ log (4 * T) :=
      log_le_log (by positivity) (by
        have hpi : (1 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
        have : T / (2 * π) ≤ T := div_le_self (by linarith) hpi
        linarith)
    have hlog_nn : 0 ≤ log (4 * T) := log_nonneg (by linarith)
    dsimp [L]; nlinarith
  have hfin_bound : ∀ F : Finset Ztype, (∀ z ∈ F, z.1 ∉ Z) →
      ∑ z ∈ F, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 ≤
        K0 * exp (L / 2) * log (4 * T) ^ 2 := fun F hF_out => by
    have h1 := off_window_finset_sum_le hA₀1 (show 0 ≤ Cφ * sqrt L by positivity) hT10 hloc Z hZ u hu_parseval hu_tail F hF_out
    have hK_le : 8 * (Cφ * sqrt L) ^ 2 * A₀ + 4 * A₀ ≤ K0 * log (4 * T) := by
      rw [mul_pow, sq_sqrt hLpos.le]
      have hlog1 : 1 ≤ log (4 * T) := by linarith
      dsimp [K0]; nlinarith [show 0 ≤ Cφ ^ 2 * A₀ by positivity]
    calc _ ≤ (8 * (Cφ * sqrt L) ^ 2 * A₀ + 4 * A₀) * exp (L / 2) * log (4 * T) := h1
      _ ≤ (K0 * log (4 * T)) * exp (L / 2) * log (4 * T) := by
            have hlog_nn : 0 ≤ log (4 * T) := log_nonneg (by linarith)
            gcongr
      _ = K0 * exp (L / 2) * log (4 * T) ^ 2 := by ring
  -- Rank-1 Frobenius bound in EuclideanSpace ℂ (Fin d × Fin d)
  have hZ_sub : ∀ w ∈ Z, riemannZeta w = 0 ∧ 0 < w.re ∧ w.re < 1 := by
    intro w hw
    have hw' : w ∈ (Z : Set ℂ) := hw
    rw [hZ] at hw'
    exact ⟨hw'.1, hw'.2.1, hw'.2.2.1⟩
  let Zsub : Finset Ztype :=
    Z.attach.map ⟨fun w : {x : ℂ // x ∈ Z} => (⟨w.1, hZ_sub w.1 w.2⟩ : Ztype),
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : Ztype → ℂ) h)⟩
  have hmem_Zsub : ∀ z : Ztype, z ∈ Zsub ↔ z.1 ∈ Z := by
    intro z
    simp only [Zsub, Finset.mem_map]
    constructor
    · rintro ⟨⟨w, hw⟩, _, h⟩; cases h; exact hw
    · intro hz; exact ⟨⟨z.1, hz⟩, mem_attach _ _, rfl⟩
  let M : Ztype → EuclideanSpace ℂ (Fin d × Fin d) := fun z =>
    (WithLp.equiv 2 (Fin d × Fin d → ℂ)).symm (fun p => (m z.1 : ℂ) * u z.1 p.1 * u z.1 p.2)
  have hM_norm : ∀ z : Ztype, ‖M z‖ = (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 := by
    intro z
    have hrhs : 0 ≤ (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have hsq : ‖M z‖ ^ 2 = ((m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [M, WithLp.equiv_symm_apply]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ j k : Fin d, ‖(m z.1 : ℂ) * u z.1 j * u z.1 k‖ ^ 2 =
          (m z.1 : ℝ) ^ 2 * (‖u z.1 j‖ ^ 2 * ‖u z.1 k‖ ^ 2) := by
        intro j k
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        ring
      simp_rw [hterm, ← mul_sum, ← sum_mul]
      ring
    nlinarith [norm_nonneg (M z)]
  have hnorm_out_fin : ∀ F : Finset {z : Ztype // z ∉ Zsub},
      ∑ z ∈ F, ‖M z.1‖ ≤ K0 * exp (L / 2) * log (4 * T) ^ 2 := by
    intro F
    let emb : {z : Ztype // z ∉ Zsub} ↪ Ztype := Function.Embedding.subtype _
    have h1 : ∑ z ∈ F, ‖M z.1‖ = ∑ z ∈ F.map emb, (m z.1 : ℝ) * ∑ k : Fin d, ‖u z.1 k‖ ^ 2 := by
      rw [sum_map]
      exact sum_congr rfl fun z _ => hM_norm z.1
    rw [h1]
    refine hfin_bound (F.map emb) fun z hz => ?_
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
    exact fun hmem => w.2 ((hmem_Zsub w.1).mpr hmem)
  have hM_out_norm_sum : Summable (fun z : {z : Ztype // z ∉ Zsub} => ‖M z.1‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hnorm_out_fin
  have hM_out_tsum_le : ∑' z : {z : Ztype // z ∉ Zsub}, ‖M z.1‖ ≤
      K0 * exp (L / 2) * log (4 * T) ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hnorm_out_fin
  have hM_out_sum : Summable (fun z : {z : Ztype // z ∉ Zsub} => M z.1) :=
    hM_out_norm_sum.of_norm
  have hM_sum : Summable M := (Finset.summable_compl_iff Zsub).mp hM_out_sum
  have hdiff_eq : (∑' z : Ztype, M z) - ∑ z ∈ Zsub, M z = ∑' z : {z : Ztype // z ∉ Zsub}, M z.1 := by
    have h := hM_sum.sum_add_tsum_subtype_compl Zsub
    exact sub_eq_of_eq_add' h.symm
  have hdiff_norm : ‖(∑' z : Ztype, M z) - ∑ z ∈ Zsub, M z‖ ≤
      K0 * exp (L / 2) * log (4 * T) ^ 2 := by
    rw [hdiff_eq]
    exact (norm_tsum_le_tsum_norm hM_out_norm_sum).trans hM_out_tsum_le
  have hcoord : ∀ j k : Fin d,
      ((∑' z : Ztype, M z) - ∑ z ∈ Zsub, M z) (j, k) =
        (∑' z : Ztype, (m z.1 : ℂ) * u z.1 j * u z.1 k) - ∑ z ∈ Z, (m z : ℂ) * u z j * u z k := by
    intro j k
    change (EuclideanSpace.proj (j, k)) ((∑' z : Ztype, M z) - ∑ z ∈ Zsub, M z) = _
    rw [map_sub, (EuclideanSpace.proj (j, k)).map_tsum hM_sum, map_sum]
    congr 1
    simp only [Zsub, sum_map]
    exact sum_attach Z (fun w => (m w : ℂ) * u w j * u w k)
  have hfrob_le : ∑ j : Fin d, ∑ k : Fin d,
      ((∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re -
        (∑' z : Ztype, (m z.1 : ℂ) * u z.1 j * u z.1 k).re) ^ 2 ≤
      (K0 * exp (L / 2) * log (4 * T) ^ 2) ^ 2 := by
    have h1 : ∑ j : Fin d, ∑ k : Fin d,
        ((∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re -
          (∑' z : Ztype, (m z.1 : ℂ) * u z.1 j * u z.1 k).re) ^ 2 ≤
        ‖(∑' z : Ztype, M z) - ∑ z ∈ Zsub, M z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      rw [hcoord j k]
      have hre : ((∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re -
          (∑' z : Ztype, (m z.1 : ℂ) * u z.1 j * u z.1 k).re) ^ 2 =
          (((∑' z : Ztype, (m z.1 : ℂ) * u z.1 j * u z.1 k) -
            ∑ z ∈ Z, (m z : ℂ) * u z j * u z k).re) ^ 2 := by
        rw [Complex.sub_re]; ring
      rw [hre, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2)
  have hexp_sq : (exp (L / 2)) ^ 2 ≤ T ^ l := by
    calc (exp (L / 2)) ^ 2 ≤ (T ^ (l / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hexp_le 2
      _ = T ^ l := by rw [← rpow_natCast, ← rpow_mul (by linarith)]; congr 1; ring
  have hlogT_pos : 0 < log T := log_pos (by linarith)
  have hbound1 : (K0 * exp (L / 2) * log (4 * T) ^ 2) ^ 2 ≤
      K0 ^ 2 * T ^ l * log (4 * T) ^ 4 := by
    have hmul : (K0 * exp (L / 2) * log (4 * T) ^ 2) ^ 2 =
        K0 ^ 2 * (exp (L / 2)) ^ 2 * log (4 * T) ^ 4 := by ring
    rw [hmul]; gcongr
  have hsmall' : K0 ^ 2 * T ^ l * log (4 * T) ^ 4 ≤ (ε / (3 * π)) * (T * log T) := by
    have hs : K0 ^ 2 * T ^ l * log (4 * T) ^ 4 / (T * log T) < ε / (3 * π) := hsmall
    exact ((div_lt_iff₀ (mul_pos (by linarith) hlogT_pos)).mp hs).le
  have hN_bound : (ε / (3 * π)) * (T * log T) ≤ ε * (N riemannZeta T (2 * T) : ℝ) := by
    have hNT' : T * log T ≤ 3 * π * (N riemannZeta T (2 * T) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hNT (show (0 : ℝ) ≤ 2 * π by positivity)
      have hL : 2 * π * (T * (log T / (2 * π))) = T * log T := by
        field_simp [pi_ne_zero]
      have hR : 2 * π * (3 / 2 * (N riemannZeta T (2 * T) : ℝ)) =
          3 * π * (N riemannZeta T (2 * T) : ℝ) := by ring
      linarith
    calc (ε / (3 * π)) * (T * log T)
        ≤ (ε / (3 * π)) * (3 * π * (N riemannZeta T (2 * T) : ℝ)) :=
          mul_le_mul_of_nonneg_left hNT' (by positivity)
      _ = ε * (N riemannZeta T (2 * T) : ℝ) := by field_simp [pi_ne_zero]
  exact hfrob_le.trans (hbound1.trans (hsmall'.trans hN_bound))

end OMA.H3R1H2Tail

end

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1_H3_R1.H2 :=
  OMA.H3R1H2Tail.tail_frob_of_rvm OMA_RvM.zeta_local_zero_count
    ((OMA_RvM.rvm_dyadic 0).mono fun _ h => h.2)
