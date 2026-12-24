import OMAStatements.S_mo_196581

open Set Filter Complex
open scoped Topology
open OMA.S_mo_196581

namespace OMA_mo_196581_Proof

/-! ### 1. Connectedness of cofinite subsets of C and Identity Theorem helper -/

lemma isConnected_compl_of_finite {S : Set ℂ} (hS : S.Finite) : IsConnected Sᶜ := by
  refine Set.Countable.isConnected_compl_of_one_lt_rank ?_ hS.countable
  rw [Complex.rank_real_complex]
  norm_num

lemma frequently_real_nhdsWithin {S : Set ℂ} (hS : S.Finite) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∉ S) :
    ∃ᶠ t in 𝓝[≠] (x₀ : ℂ), t ∈ Sᶜ ∧ ∃ r : ℝ, t = (r : ℂ) := by
  have hS_closed : IsClosed S := hS.isClosed
  have hmem : Sᶜ ∈ 𝓝 (x₀ : ℂ) := hS_closed.isOpen_compl.mem_nhds hx₀
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  rcases hU with ⟨V, hVopen, hxV, hVU⟩
  have hopen : IsOpen (V ∩ Sᶜ) := hVopen.inter hS_closed.isOpen_compl
  have hx : (x₀ : ℂ) ∈ V ∩ Sᶜ := ⟨hxV, hx₀⟩
  rcases Metric.isOpen_iff.mp hopen (x₀ : ℂ) hx with ⟨ε, hεpos, hball⟩
  refine ⟨((x₀ + ε / 2 : ℝ) : ℂ), ?_, ?_⟩
  · apply hVU
    refine ⟨(hball ?_).1, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : ((x₀ + ε / 2 : ℝ) : ℂ) - (x₀ : ℂ) = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hεpos)]
      linarith
    · intro heq
      have hre := congr_arg Complex.re heq
      simp at hre
      linarith
  · refine ⟨(hball ?_).2, x₀ + ε / 2, rfl⟩
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : ((x₀ + ε / 2 : ℝ) : ℂ) - (x₀ : ℂ) = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hεpos)]
    linarith

lemma analyticOnNhd_eq_zero_of_real_zero {H : ℂ → ℂ} {S : Set ℂ} (hS : S.Finite)
    (hH : AnalyticOnNhd ℂ H Sᶜ) (hreal : ∀ r : ℝ, (r : ℂ) ∉ S → H (r : ℂ) = 0) :
    ∀ t : ℂ, t ∉ S → H t = 0 := by
  have hrealInf : Set.Infinite {r : ℝ | (r : ℂ) ∉ S} := by
    have hfin : {r : ℝ | (r : ℂ) ∈ S}.Finite := hS.preimage Complex.ofReal_injective.injOn
    exact Set.infinite_univ.sdiff hfin |>.mono fun r hr => by simpa using hr.2
  rcases hrealInf.nonempty with ⟨x₀, hx₀⟩
  have hfreq : ∃ᶠ t in 𝓝[≠] (x₀ : ℂ), H t = 0 := by
    refine (frequently_real_nhdsWithin hS hx₀).mono fun t ht => ?_
    rcases ht with ⟨htS, r, rfl⟩
    exact hreal r htS
  intro t ht
  exact hH.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (isConnected_compl_of_finite hS).isPreconnected hx₀ hfreq ht

/-! ### 2. Conjugation symmetry and polar decomposition of `riemannZeta` and `zetaDiff` -/

lemma hasDerivAt_conj_comp_conj {g : ℂ → ℂ} {s d : ℂ}
    (hg : HasDerivAt g d (starRingEnd ℂ s)) :
    HasDerivAt (fun w => starRingEnd ℂ (g (starRingEnd ℂ w))) (starRingEnd ℂ d) s := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  have htend : Tendsto (starRingEnd ℂ) (𝓝[≠] s) (𝓝[≠] (starRingEnd ℂ s)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    intro heq
    apply hw
    have := congr_arg (starRingEnd ℂ) heq
    simpa using this
  have hcomp : Tendsto (fun w => starRingEnd ℂ (slope g (starRingEnd ℂ s) (starRingEnd ℂ w)))
      (𝓝[≠] s) (𝓝 (starRingEnd ℂ d)) :=
    (hcont.continuousAt.tendsto.comp hg).comp htend
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w _
  simp only [slope_def_field, map_div₀, map_sub, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

lemma riemannZeta_ofReal_conj {x : ℝ} (hx : 1 < x) :
    starRingEnd ℂ (riemannZeta (x : ℂ)) = riemannZeta (x : ℂ) := by
  have hre : 1 < (x : ℂ).re := by simpa using hx
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hterm : ∀ n : ℕ, 1 / (n + 1 : ℂ) ^ (x : ℂ) = ((1 / ((n : ℝ) + 1) ^ x : ℝ) : ℂ) := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hn, Complex.ofReal_div, Complex.ofReal_one]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.conj_ofReal]

lemma riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  let F : ℂ → ℂ := fun w => starRingEnd ℂ (riemannZeta (starRingEnd ℂ w)) - riemannZeta w
  have hF_diff : DifferentiableOn ℂ F ({1} : Set ℂ)ᶜ := by
    intro w hw
    have hw1 : w ≠ 1 := by simpa using hw
    have hw1' : starRingEnd ℂ w ≠ 1 := by
      intro h
      apply hw1
      have := congr_arg (starRingEnd ℂ) h
      simpa using this
    have h1 : DifferentiableAt ℂ (fun u => starRingEnd ℂ (riemannZeta (starRingEnd ℂ u))) w :=
      (hasDerivAt_conj_comp_conj (differentiableAt_riemannZeta hw1').hasDerivAt).differentiableAt
    have h2 : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw1
    exact (h1.sub h2).differentiableWithinAt
  have hF_ana : AnalyticOnNhd ℂ F ({1} : Set ℂ)ᶜ :=
    hF_diff.analyticOnNhd isOpen_compl_singleton
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), F w = 0 := by
    have h2 : (2 : ℂ) ∉ ({1} : Set ℂ) := by norm_num
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hVopen, h2V, hVU⟩
    rcases Metric.isOpen_iff.mp hVopen (2 : ℂ) h2V with ⟨ε, hεpos, hball⟩
    let r : ℝ := 2 + min (ε / 2) (1 / 2)
    have hr_gt2 : 2 < r := by
      dsimp [r]
      have : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hεpos) (by norm_num)
      linarith
    have hr_gt1 : 1 < r := by linarith
    refine ⟨(r : ℂ), hVU ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : (r : ℂ) - (2 : ℂ) = ((min (ε / 2) (1 / 2) : ℝ) : ℂ) := by
        dsimp [r]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_min (half_pos hεpos) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
    · intro heq
      have hre := congr_arg Complex.re heq
      simp at hre
      linarith
    · dsimp [F]
      rw [Complex.conj_ofReal, riemannZeta_ofReal_conj hr_gt1, sub_self]
  have hzero : F s = 0 := by
    have h2mem : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ := by norm_num
    have hsmem : s ∈ ({1} : Set ℂ)ᶜ := by simpa using hs
    exact hF_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (isConnected_compl_of_finite (Set.finite_singleton (1 : ℂ))).isPreconnected
      h2mem hfreq hsmem
  have heq : starRingEnd ℂ (riemannZeta (starRingEnd ℂ s)) = riemannZeta s :=
    sub_eq_zero.mp hzero
  have h := congr_arg (starRingEnd ℂ) heq
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply] at h
  exact h

lemma zetaDiff_one_sub (s : ℂ) : zetaDiff (1 - s) = -zetaDiff s := by
  simp only [zetaDiff]
  have h : 1 - (1 - s) = s := by ring
  rw [h, neg_sub]

lemma zetaDiff_conj {s : ℂ} (h2 : s ≠ 2) (h1 : s ≠ -1) :
    zetaDiff (starRingEnd ℂ s) = starRingEnd ℂ (zetaDiff s) := by
  have hs2 : s / 2 ≠ 1 := by
    intro h
    apply h2
    linear_combination 2 * h
  have hs1 : (1 - s) / 2 ≠ 1 := by
    intro h
    apply h1
    linear_combination -2 * h
  simp only [zetaDiff, map_sub]
  have e1 : starRingEnd ℂ s / 2 = starRingEnd ℂ (s / 2) := by
    simp [map_div₀, map_ofNat]
  have e2 : (1 - starRingEnd ℂ s) / 2 = starRingEnd ℂ ((1 - s) / 2) := by
    simp [map_div₀, map_sub, map_ofNat]
  rw [e1, e2, riemannZeta_conj hs2, riemannZeta_conj hs1]

lemma f_one_sub (s : ℂ) : f (1 - s) = -f s := by
  simp [f, zetaDiff_one_sub]

lemma f_conj (s : ℂ) : f (starRingEnd ℂ s) = f s := by
  by_cases h2 : s = 2
  · subst h2; simp [map_ofNat]
  · by_cases h1 : s = -1
    · subst h1; simp [map_neg, map_one]
    · simp [f, zetaDiff_conj h2 h1]

lemma f_half_line (y : ℝ) : f ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = 0 := by
  set s : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have h1 : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [s]; ring
    · simp [s]
  have h2 : -f s = f s := by
    rw [← f_one_sub, h1, f_conj]
  linarith

lemma two_mul_f_eq_add_conj {s : ℂ} (h2 : s ≠ 2) (h1 : s ≠ -1) :
    (2 * f s : ℂ) = zetaDiff s + zetaDiff (starRingEnd ℂ s) := by
  rw [zetaDiff_conj h2 h1, Complex.add_conj]
  simp [f]

lemma exists_entire_zeta_sub_pole :
    ∃ ζ₀ : ℂ → ℂ, Differentiable ℂ ζ₀ ∧
      ∀ s : ℂ, s ≠ 1 → riemannZeta s = 1 / (s - 1) + ζ₀ s := by
  let g : ℂ → ℂ := fun s => riemannZeta s - 1 / (s - 1)
  have hg_diff : DifferentiableOn ℂ g (Set.univ \ {1}) := by
    intro s hs
    have hs1 : s ≠ 1 := by simpa using hs
    have h1 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
    have h2 : DifferentiableAt ℂ (fun u : ℂ => 1 / (u - 1)) s :=
      (differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hs1)
    exact (h1.sub h2).differentiableWithinAt
  have hg_o : (fun z => g z - g 1) =o[𝓝[≠] (1 : ℂ)] (fun z => (z - 1)⁻¹) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have htend : Tendsto (fun z : ℂ => ((z - 1) * riemannZeta z - 1) - (z - 1) * g 1)
          (𝓝[≠] 1) (𝓝 ((1 - 1) - (1 - 1) * g 1)) := by
        refine (riemannZeta_residue_one.sub tendsto_const_nhds).sub ?_
        exact ((continuousWithinAt_id.tendsto.sub tendsto_const_nhds).mul tendsto_const_nhds)
      simp only [sub_self, zero_mul] at htend
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      dsimp [g]
      field_simp [hz1]
    · filter_upwards [self_mem_nhdsWithin] with z hz hinv
      exact (inv_ne_zero (sub_ne_zero.mpr hz) hinv).elim
  have hup := Complex.differentiableOn_update_limUnder_of_isLittleO
    (Filter.univ_mem : (Set.univ : Set ℂ) ∈ 𝓝 (1 : ℂ)) hg_diff hg_o
  refine ⟨Function.update g 1 (limUnder (𝓝[≠] 1) g), differentiableOn_univ.mp hup, ?_⟩
  intro s hs
  rw [Function.update_of_ne hs]
  dsimp [g]
  ring

lemma exists_entire_sub_polar :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      ∀ s : ℂ, s ≠ 2 → s ≠ -1 →
        zetaDiff s = 2 / (s - 2) + 2 / (s + 1) + h s := by
  rcases exists_entire_zeta_sub_pole with ⟨ζ₀, hζ₀, hζ₀_eq⟩
  refine ⟨fun s => ζ₀ (s / 2) - ζ₀ ((1 - s) / 2), ?_, ?_⟩
  · have h1 : Differentiable ℂ (fun s : ℂ => ζ₀ (s / 2)) :=
      hζ₀.comp (differentiable_id.div_const 2)
    have h2 : Differentiable ℂ (fun s : ℂ => ζ₀ ((1 - s) / 2)) :=
      hζ₀.comp (((differentiable_const (1 : ℂ)).sub differentiable_id).div_const 2)
    exact h1.sub h2
  · intro s h2 h1
    have hs2 : s / 2 ≠ 1 := by
      intro h; apply h2; linear_combination 2 * h
    have hs1 : (1 - s) / 2 ≠ 1 := by
      intro h; apply h1; linear_combination -2 * h
    have hsub2 : s - 2 ≠ 0 := sub_ne_zero.mpr h2
    have hadd1 : s + 1 ≠ 0 := by
      intro h; apply h1; linear_combination h
    simp only [zetaDiff]
    rw [hζ₀_eq (s / 2) hs2, hζ₀_eq ((1 - s) / 2) hs1]
    have e1 : 1 / (s / 2 - 1) = 2 / (s - 2) := by
      have : s / 2 - 1 = (s - 2) / 2 := by ring
      rw [this]; field_simp [hsub2]
    have e2 : -(1 / ((1 - s) / 2 - 1)) = 2 / (s + 1) := by
      have : (1 - s) / 2 - 1 = -(s + 1) / 2 := by ring
      rw [this]; field_simp [hadd1]
    rw [e1]
    linear_combination e2

lemma polar_re_eq_zero_iff (s : ℂ) (h2 : s ≠ 2) (h1 : s ≠ -1) :
    ((2 / (s - 2) + 2 / (s + 1) : ℂ).re = 0 ↔
      s.re = 1 / 2 ∨ (s.re - 1 / 2) ^ 2 + s.im ^ 2 = 9 / 4) := by
  have hd2 : (s.re - 2) ^ 2 + s.im ^ 2 ≠ 0 := by
    intro h
    apply h2
    have hre : s.re - 2 = 0 := by nlinarith
    have him : s.im = 0 := by nlinarith
    apply Complex.ext <;> simp [sub_eq_zero.mp hre, him]
  have hd1 : (s.re + 1) ^ 2 + s.im ^ 2 ≠ 0 := by
    intro h
    apply h1
    have hre : s.re + 1 = 0 := by nlinarith
    have him : s.im = 0 := by nlinarith
    apply Complex.ext
    · simp; linarith
    · simp [him]
  have hre_calc :
      (2 / (s - 2) + 2 / (s + 1) : ℂ).re =
        2 * (s.re - 2) / ((s.re - 2) ^ 2 + s.im ^ 2) +
        2 * (s.re + 1) / ((s.re + 1) ^ 2 + s.im ^ 2) := by
    simp only [Complex.add_re, Complex.div_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.normSq_apply]
    ring
  rw [hre_calc]
  have hcomb :
      2 * (s.re - 2) / ((s.re - 2) ^ 2 + s.im ^ 2) +
        2 * (s.re + 1) / ((s.re + 1) ^ 2 + s.im ^ 2) =
      2 * (2 * s.re - 1) * ((s.re - 1 / 2) ^ 2 + s.im ^ 2 - 9 / 4) /
        (((s.re - 2) ^ 2 + s.im ^ 2) * ((s.re + 1) ^ 2 + s.im ^ 2)) := by
    field_simp [hd2, hd1]
    ring
  rw [hcomb, div_eq_zero_iff]
  have hden : ((s.re - 2) ^ 2 + s.im ^ 2) * ((s.re + 1) ^ 2 + s.im ^ 2) ≠ 0 :=
    mul_ne_zero hd2 hd1
  simp only [hden, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

/-! ### 3. Analyticity, pole residues, and growth bounds for `zetaDiff` -/

lemma differentiableAt_zetaDiff {s : ℂ} (h2 : s ≠ 2) (h1 : s ≠ -1) :
    DifferentiableAt ℂ zetaDiff s := by
  have hs2 : s / 2 ≠ 1 := by intro h; apply h2; linear_combination 2 * h
  have hs1 : (1 - s) / 2 ≠ 1 := by intro h; apply h1; linear_combination -2 * h
  have hd1 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (u / 2)) s :=
    (differentiableAt_riemannZeta hs2).comp s (differentiableAt_id.div_const 2)
  have hd2 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta ((1 - u) / 2)) s :=
    (differentiableAt_riemannZeta hs1).comp s
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).div_const 2)
  exact hd1.sub hd2

lemma tendsto_zetaDiff_mul_pole {c : ℂ} (hc : c = 2 ∨ c = -1) :
    Tendsto (fun s : ℂ => (s - c) * zetaDiff s) (𝓝[≠] c) (𝓝 2) := by
  rcases exists_entire_sub_polar with ⟨h, hh, h_eq⟩
  rcases hc with rfl | rfl
  · have htend : Tendsto (fun s : ℂ => 2 + (s - 2) * (2 / (s + 1) + h s))
        (𝓝[≠] 2) (𝓝 (2 + (2 - 2) * (2 / ((2 : ℂ) + 1) + h 2))) := by
      refine tendsto_const_nhds.add ((continuousWithinAt_id.tendsto.sub tendsto_const_nhds).mul ?_)
      have hdiv : ContinuousAt (fun s : ℂ => 2 / (s + 1)) 2 :=
        continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
      exact (hdiv.add hh.continuous.continuousAt).continuousWithinAt.tendsto
    simp only [sub_self, zero_mul, add_zero] at htend
    refine htend.congr' ?_
    have hne1 : ∀ᶠ s in 𝓝[≠] (2 : ℂ), s ≠ -1 := by
      have : ({-1} : Set ℂ)ᶜ ∈ 𝓝 (2 : ℂ) := isOpen_compl_singleton.mem_nhds (by norm_num)
      exact nhdsWithin_le_nhds this
    filter_upwards [self_mem_nhdsWithin, hne1] with s hs2 hs1
    have hs2' : s ≠ 2 := hs2
    rw [h_eq s hs2' hs1]
    have hsub : s - 2 ≠ 0 := sub_ne_zero.mpr hs2'
    field_simp [hsub]
    ring
  · have htend : Tendsto (fun s : ℂ => 2 + (s - (-1)) * (2 / (s - 2) + h s))
        (𝓝[≠] (-1)) (𝓝 (2 + ((-1) - (-1)) * (2 / ((-1 : ℂ) - 2) + h (-1)))) := by
      refine tendsto_const_nhds.add ((continuousWithinAt_id.tendsto.sub tendsto_const_nhds).mul ?_)
      have hdiv : ContinuousAt (fun s : ℂ => 2 / (s - 2)) (-1) :=
        continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by norm_num)
      exact (hdiv.add hh.continuous.continuousAt).continuousWithinAt.tendsto
    simp only [sub_self, zero_mul, add_zero] at htend
    refine htend.congr' ?_
    have hne2 : ∀ᶠ s in 𝓝[≠] (-1 : ℂ), s ≠ 2 := by
      have : ({2} : Set ℂ)ᶜ ∈ 𝓝 (-1 : ℂ) := isOpen_compl_singleton.mem_nhds (by norm_num)
      exact nhdsWithin_le_nhds this
    filter_upwards [self_mem_nhdsWithin, hne2] with s hs1 hs2
    have hs1' : s ≠ -1 := hs1
    rw [h_eq s hs2 hs1']
    have hadd : s + 1 ≠ 0 := by intro h; apply hs1'; linear_combination h
    have hsub : s - (-1) = s + 1 := by ring
    rw [hsub]
    field_simp [hadd]
    ring

lemma pole_of_sum_zero {z w : ℂ → ℂ} {t₀ : ℂ}
    (hz_cont : ContinuousAt z t₀) (hw_cont : ContinuousAt w t₀)
    (hz_pole : z t₀ = 2 ∨ z t₀ = -1)
    (hz_ne : ∀ᶠ t in 𝓝[≠] t₀, z t ≠ z t₀)
    (hsum : ∀ᶠ t in 𝓝[≠] t₀, zetaDiff (z t) + zetaDiff (w t) = 0) :
    w t₀ = 2 ∨ w t₀ = -1 := by
  by_contra hw_not
  push_neg at hw_not
  have hz_tend : Tendsto z (𝓝[≠] t₀) (𝓝[≠] (z t₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hz_cont.tendsto.mono_left nhdsWithin_le_nhds) hz_ne
  have h1 : Tendsto (fun t => (z t - z t₀) * zetaDiff (z t)) (𝓝[≠] t₀) (𝓝 2) :=
    (tendsto_zetaDiff_mul_pole hz_pole).comp hz_tend
  have hw_diff : ContinuousAt (fun t => zetaDiff (w t)) t₀ :=
    (differentiableAt_zetaDiff hw_not.1 hw_not.2).continuousAt.comp hw_cont
  have h2 : Tendsto (fun t => (z t - z t₀) * zetaDiff (w t)) (𝓝[≠] t₀) (𝓝 0) := by
    have hcont : ContinuousAt (fun t => (z t - z t₀) * zetaDiff (w t)) t₀ :=
      (hz_cont.sub continuousAt_const).mul hw_diff
    simpa [sub_self] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ))
  have hadd : Tendsto (fun t => (z t - z t₀) * (zetaDiff (z t) + zetaDiff (w t)))
      (𝓝[≠] t₀) (𝓝 (2 + 0)) := by
    simpa [mul_add] using h1.add h2
  have hzero : Tendsto (fun t => (z t - z t₀) * (zetaDiff (z t) + zetaDiff (w t)))
      (𝓝[≠] t₀) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsum] with t ht
    rw [ht, mul_zero]
  have h20 : (2 : ℂ) = 0 := by
    have := tendsto_nhds_unique hadd hzero
    simpa using this
  norm_num at h20

lemma deriv_sum_zero_of_simple_pole {z w : ℂ → ℂ} {t₀ dz dw : ℂ}
    (hz : HasDerivAt z dz t₀) (hw : HasDerivAt w dw t₀)
    (hdz : dz ≠ 0) (hdw : dw ≠ 0)
    (hz_pole : z t₀ = 2 ∨ z t₀ = -1) (hw_pole : w t₀ = 2 ∨ w t₀ = -1)
    (hsum : ∀ᶠ t in 𝓝[≠] t₀, zetaDiff (z t) + zetaDiff (w t) = 0) :
    dz + dw = 0 := by
  have hz_slope : Tendsto (fun t => (z t - z t₀) / (t - t₀)) (𝓝[≠] t₀) (𝓝 dz) :=
    (hasDerivAt_iff_tendsto_slope.mp hz).congr (fun t => slope_def_field z t₀ t)
  have hw_slope : Tendsto (fun t => (w t - w t₀) / (t - t₀)) (𝓝[≠] t₀) (𝓝 dw) :=
    (hasDerivAt_iff_tendsto_slope.mp hw).congr (fun t => slope_def_field w t₀ t)
  have hz_ne : ∀ᶠ t in 𝓝[≠] t₀, z t ≠ z t₀ := by
    have hne : ∀ᶠ t in 𝓝[≠] t₀, (z t - z t₀) / (t - t₀) ≠ 0 :=
      hz_slope.eventually_ne hdz
    filter_upwards [hne, self_mem_nhdsWithin] with t ht ht0 heq
    rw [heq, sub_self, zero_div] at ht
    exact ht rfl
  have hw_ne : ∀ᶠ t in 𝓝[≠] t₀, w t ≠ w t₀ := by
    have hne : ∀ᶠ t in 𝓝[≠] t₀, (w t - w t₀) / (t - t₀) ≠ 0 :=
      hw_slope.eventually_ne hdw
    filter_upwards [hne, self_mem_nhdsWithin] with t ht ht0 heq
    rw [heq, sub_self, zero_div] at ht
    exact ht rfl
  have hz_tend : Tendsto z (𝓝[≠] t₀) (𝓝[≠] (z t₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hz_ne
  have hw_tend : Tendsto w (𝓝[≠] t₀) (𝓝[≠] (w t₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hw_ne
  have hz_lim : Tendsto (fun t => (t - t₀) * zetaDiff (z t)) (𝓝[≠] t₀) (𝓝 (dz⁻¹ * 2)) := by
    have hprod := (hz_slope.inv₀ hdz).mul ((tendsto_zetaDiff_mul_pole hz_pole).comp hz_tend)
    refine hprod.congr' ?_
    filter_upwards [hz_ne, self_mem_nhdsWithin] with t hzt ht0
    have h1 : z t - z t₀ ≠ 0 := sub_ne_zero.mpr hzt
    have h2 : t - t₀ ≠ 0 := sub_ne_zero.mpr ht0
    dsimp only [Function.comp_apply]
    field_simp [h1, h2]
  have hw_lim : Tendsto (fun t => (t - t₀) * zetaDiff (w t)) (𝓝[≠] t₀) (𝓝 (dw⁻¹ * 2)) := by
    have hprod := (hw_slope.inv₀ hdw).mul ((tendsto_zetaDiff_mul_pole hw_pole).comp hw_tend)
    refine hprod.congr' ?_
    filter_upwards [hw_ne, self_mem_nhdsWithin] with t hwt ht0
    have h1 : w t - w t₀ ≠ 0 := sub_ne_zero.mpr hwt
    have h2 : t - t₀ ≠ 0 := sub_ne_zero.mpr ht0
    dsimp only [Function.comp_apply]
    field_simp [h1, h2]
  have hadd : Tendsto (fun t => (t - t₀) * (zetaDiff (z t) + zetaDiff (w t)))
      (𝓝[≠] t₀) (𝓝 (dz⁻¹ * 2 + dw⁻¹ * 2)) := by
    simpa [mul_add] using hz_lim.add hw_lim
  have hzero : Tendsto (fun t => (t - t₀) * (zetaDiff (z t) + zetaDiff (w t)))
      (𝓝[≠] t₀) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsum] with t ht
    rw [ht, mul_zero]
  have heq : dz⁻¹ * 2 + dw⁻¹ * 2 = 0 := tendsto_nhds_unique hadd hzero
  have hmul : dz * dw * (dz⁻¹ * 2 + dw⁻¹ * 2) = 0 := by rw [heq, mul_zero]
  have hsimp : dz * dw * (dz⁻¹ * 2 + dw⁻¹ * 2) = 2 * (dz + dw) := by
    field_simp [hdz, hdw]; ring
  rw [hsimp] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)

lemma pole_order_mismatch_contradiction {z w : ℂ → ℂ} {t₀ dz : ℂ}
    (hz : HasDerivAt z dz t₀) (hw : HasDerivAt w 0 t₀)
    (hdz : dz ≠ 0)
    (hz_pole : z t₀ = 2 ∨ z t₀ = -1) (hw_pole : w t₀ = 2 ∨ w t₀ = -1)
    (hw_ne : ∀ᶠ t in 𝓝[≠] t₀, w t ≠ w t₀)
    (hsum : ∀ᶠ t in 𝓝[≠] t₀, zetaDiff (z t) + zetaDiff (w t) = 0) :
    False := by
  have hz_slope : Tendsto (fun t => (z t - z t₀) / (t - t₀)) (𝓝[≠] t₀) (𝓝 dz) :=
    (hasDerivAt_iff_tendsto_slope.mp hz).congr (fun t => slope_def_field z t₀ t)
  have hw_slope : Tendsto (fun t => (w t - w t₀) / (t - t₀)) (𝓝[≠] t₀) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hw).congr (fun t => slope_def_field w t₀ t)
  have hz_ne : ∀ᶠ t in 𝓝[≠] t₀, z t ≠ z t₀ := by
    have hne : ∀ᶠ t in 𝓝[≠] t₀, (z t - z t₀) / (t - t₀) ≠ 0 := hz_slope.eventually_ne hdz
    filter_upwards [hne, self_mem_nhdsWithin] with t ht _ heq
    rw [heq, sub_self, zero_div] at ht
    exact ht rfl
  have hz_tend : Tendsto z (𝓝[≠] t₀) (𝓝[≠] (z t₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hz_ne
  have hw_tend : Tendsto w (𝓝[≠] t₀) (𝓝[≠] (w t₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hw_ne
  have hz_lim : Tendsto (fun t => (t - t₀) * zetaDiff (z t)) (𝓝[≠] t₀) (𝓝 (dz⁻¹ * 2)) := by
    have hprod := (hz_slope.inv₀ hdz).mul ((tendsto_zetaDiff_mul_pole hz_pole).comp hz_tend)
    refine hprod.congr' ?_
    filter_upwards [hz_ne, self_mem_nhdsWithin] with t hzt ht0
    have h1 : z t - z t₀ ≠ 0 := sub_ne_zero.mpr hzt
    have h2 : t - t₀ ≠ 0 := sub_ne_zero.mpr ht0
    dsimp only [Function.comp_apply]
    field_simp [h1, h2]
  have h1 : Tendsto (fun t => (w t - w t₀) * zetaDiff (z t)) (𝓝[≠] t₀) (𝓝 0) := by
    have hprod := hw_slope.mul hz_lim
    simp only [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have h2 : t - t₀ ≠ 0 := sub_ne_zero.mpr ht0
    field_simp [h2]
  have h2 : Tendsto (fun t => (w t - w t₀) * zetaDiff (w t)) (𝓝[≠] t₀) (𝓝 2) :=
    (tendsto_zetaDiff_mul_pole hw_pole).comp hw_tend
  have hadd : Tendsto (fun t => (w t - w t₀) * (zetaDiff (z t) + zetaDiff (w t)))
      (𝓝[≠] t₀) (𝓝 (0 + 2)) := by
    simpa [mul_add] using h1.add h2
  have hzero : Tendsto (fun t => (w t - w t₀) * (zetaDiff (z t) + zetaDiff (w t)))
      (𝓝[≠] t₀) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsum] with t ht
    rw [ht, mul_zero]
  have h20 : (2 : ℂ) = 0 := by
    have := tendsto_nhds_unique hadd hzero
    simpa using this
  norm_num at h20

lemma telescoping_inv_sum :
    HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ)) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
  simp_rw [hsum]
  have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa using tendsto_const_nhds.sub hlim

lemma zetaDiff_four_mul_add_five (n : ℕ) :
    1 ≤ (zetaDiff (4 * (n : ℂ) + 5)).re ∧ ‖zetaDiff (4 * (n : ℂ) + 5)‖ ≤ 2 := by
  let r : ℝ := 2 * (n : ℝ) + 5 / 2
  have hr2 : 2 ≤ r := by dsimp [r]; linarith
  have hr1 : 1 < r := by linarith
  have harg1 : (4 * (n : ℂ) + 5) / 2 = (r : ℂ) := by
    dsimp [r]; push_cast; ring
  have harg2 : (1 - (4 * (n : ℂ) + 5)) / 2 = -2 * ((n : ℂ) + 1) := by ring
  have hz_eq : zetaDiff (4 * (n : ℂ) + 5) = riemannZeta (r : ℂ) := by
    simp only [zetaDiff, harg1, harg2]
    have htriv := riemannZeta_neg_two_mul_nat_add_one n
    push_cast at htriv
    rw [htriv, sub_zero]
  rw [hz_eq]
  have hre : 1 < (r : ℂ).re := by simpa using hr1
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hterm : ∀ k : ℕ, 1 / (k + 1 : ℂ) ^ (r : ℂ) = ((1 / ((k : ℝ) + 1) ^ r : ℝ) : ℂ) := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hk, Complex.ofReal_div, Complex.ofReal_one]
  simp_rw [hterm, ← Complex.ofReal_tsum]
  set S : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ r
  have hsumm : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ r) := by
    have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ r) := Real.summable_one_div_nat_rpow.mpr hr1
    have hs1 : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ r) :=
      (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ r) 1).mpr hs
    exact hs1.congr fun k => by push_cast; rfl
  have hS_ge : 1 ≤ S := by
    have h0 : 1 / ((0 : ℕ) + 1 : ℝ) ^ r = 1 := by simp
    rw [← h0]
    exact hsumm.le_tsum 0 (fun k _ => by positivity)
  have hS_le : S ≤ 2 := by
    rw [show S = 1 / ((0 : ℕ) + 1 : ℝ) ^ r + ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ r from
      hsumm.tsum_eq_zero_add]
    have h0 : 1 / ((0 : ℕ) + 1 : ℝ) ^ r = 1 := by simp
    rw [h0]
    have htail_summ : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ r) :=
      (summable_nat_add_iff 1).mpr hsumm
    have hle : ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ r ≤
        ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
      refine Summable.tsum_le_tsum ?_ htail_summ telescoping_inv_sum.summable
      intro k
      push_cast
      have hge1 : (1 : ℝ) ≤ (k : ℝ) + 1 + 1 := by linarith
      have hpow : ((k : ℝ) + 1 + 1) ^ (2 : ℝ) ≤ ((k : ℝ) + 1 + 1) ^ r :=
        Real.rpow_le_rpow_of_exponent_le hge1 hr2
      have hsq : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 1 + 1) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_cast
        nlinarith
      have hpos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
      exact one_div_le_one_div_of_le hpos (hsq.trans hpow)
    rw [telescoping_inv_sum.tsum_eq] at hle
    linarith
  refine ⟨by simpa using hS_ge, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact hS_le

/-! ### 4. Helper Lemma 1: No non-trivial line in the zero locus -/

lemma no_nontrivial_line (x₀ y₀ u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) (hne : u ≠ 0 ∨ x₀ ≠ 1 / 2) :
    ∃ t : ℝ,
      ((x₀ + t * u : ℝ) : ℂ) + ((y₀ + t * v : ℝ) : ℂ) * Complex.I ≠ 2 ∧
      ((x₀ + t * u : ℝ) : ℂ) + ((y₀ + t * v : ℝ) : ℂ) * Complex.I ≠ -1 ∧
      f (((x₀ + t * u : ℝ) : ℂ) + ((y₀ + t * v : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  by_contra hall
  push_neg at hall
  let z₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
  let a : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have ha : a ≠ 0 := by
    intro h
    rcases huv with hu | hv
    · have := congr_arg Complex.re h; simp [a] at this; exact hu this
    · have := congr_arg Complex.im h; simp [a] at this; exact hv this
  have hca : starRingEnd ℂ a ≠ 0 := by
    intro h; apply ha; have := congr_arg (starRingEnd ℂ) h; simpa using this
  let z : ℂ → ℂ := fun t => z₀ + a * t
  let w : ℂ → ℂ := fun t => starRingEnd ℂ z₀ + starRingEnd ℂ a * t
  let S : Set ℂ := {t : ℂ | z t = 2 ∨ z t = -1 ∨ w t = 2 ∨ w t = -1}
  have hS_fin : S.Finite := by
    have hsub : S ⊆ {(2 - z₀) / a, (-1 - z₀) / a,
        (2 - starRingEnd ℂ z₀) / starRingEnd ℂ a,
        (-1 - starRingEnd ℂ z₀) / starRingEnd ℂ a} := by
      intro t ht
      rcases ht with h | h | h | h
      · left; dsimp [z] at h; field_simp [ha]; linear_combination h
      · right; left; dsimp [z] at h; field_simp [ha]; linear_combination h
      · right; right; left; dsimp [w] at h; field_simp [hca]; linear_combination h
      · right; right; right; dsimp [w] at h; rw [Set.mem_singleton_iff]; field_simp [hca]; linear_combination h
    exact (Set.toFinite _).subset hsub
  let H : ℂ → ℂ := fun t => zetaDiff (z t) + zetaDiff (w t)
  have hH_diff : DifferentiableOn ℂ H Sᶜ := by
    intro t ht
    have ht' : z t ≠ 2 ∧ z t ≠ -1 ∧ w t ≠ 2 ∧ w t ≠ -1 := by
      simpa [S, not_or] using ht
    have hz_d : DifferentiableAt ℂ z t :=
      (differentiableAt_const z₀).add ((differentiableAt_const a).mul differentiableAt_id)
    have hw_d : DifferentiableAt ℂ w t :=
      (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
    have h1 := (differentiableAt_zetaDiff ht'.1 ht'.2.1).comp t hz_d
    have h2 := (differentiableAt_zetaDiff ht'.2.2.1 ht'.2.2.2).comp t hw_d
    exact (h1.add h2).differentiableWithinAt
  have hH_ana : AnalyticOnNhd ℂ H Sᶜ :=
    hH_diff.analyticOnNhd hS_fin.isClosed.isOpen_compl
  have hH_real : ∀ r : ℝ, (r : ℂ) ∉ S → H (r : ℂ) = 0 := by
    intro r hr
    have hr' : z (r : ℂ) ≠ 2 ∧ z (r : ℂ) ≠ -1 ∧ w (r : ℂ) ≠ 2 ∧ w (r : ℂ) ≠ -1 := by
      simpa [S, not_or] using hr
    have hz_eq : z (r : ℂ) = ((x₀ + r * u : ℝ) : ℂ) + ((y₀ + r * v : ℝ) : ℂ) * Complex.I := by
      dsimp [z, z₀, a]; push_cast; ring
    have hw_eq : w (r : ℂ) = starRingEnd ℂ (z (r : ℂ)) := by
      dsimp [w, z]; simp [map_add, map_mul]
    have hf0 : f (z (r : ℂ)) = 0 := by
      rw [hz_eq]
      exact hall r (hz_eq ▸ hr'.1) (hz_eq ▸ hr'.2.1)
    dsimp [H]
    rw [hw_eq, ← two_mul_f_eq_add_conj hr'.1 hr'.2.1, hf0]
    simp
  have hH_zero : ∀ t : ℂ, t ∉ S → zetaDiff (z t) + zetaDiff (w t) = 0 :=
    analyticOnNhd_eq_zero_of_real_zero hS_fin hH_ana hH_real
  have h_ev : ∀ t₀ : ℂ, ∀ᶠ t in 𝓝[≠] t₀, zetaDiff (z t) + zetaDiff (w t) = 0 := by
    intro t₀
    have hopen : IsOpen (S \ {t₀})ᶜ := (hS_fin.subset Set.diff_subset).isClosed.isOpen_compl
    have hmem : (S \ {t₀})ᶜ ∈ 𝓝 t₀ := hopen.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht ht0
    apply hH_zero t
    intro htS
    exact ht ⟨htS, ht0⟩
  have hz_deriv : ∀ t, HasDerivAt z a t := fun t => by
    simpa [z] using ((hasDerivAt_id t).const_mul a).const_add z₀
  have hw_deriv : ∀ t, HasDerivAt w (starRingEnd ℂ a) t := fun t => by
    simpa [w] using ((hasDerivAt_id t).const_mul (starRingEnd ℂ a)).const_add (starRingEnd ℂ z₀)
  let t₂ : ℂ := (2 - z₀) / a
  have hzt₂ : z t₂ = 2 := by dsimp [z, t₂]; field_simp [ha]; ring
  have hwt₂_pole : w t₂ = 2 ∨ w t₂ = -1 := by
    refine pole_of_sum_zero (hz_deriv t₂).continuousAt (hw_deriv t₂).continuousAt
      (Or.inl hzt₂) ?_ (h_ev t₂)
    filter_upwards [self_mem_nhdsWithin] with t ht heq
    apply ht
    have : a * (t - t₂) = 0 := by dsimp [z] at heq; linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
  have ha_sum : a + starRingEnd ℂ a = 0 :=
    deriv_sum_zero_of_simple_pole (hz_deriv t₂) (hw_deriv t₂) ha hca
      (Or.inl hzt₂) hwt₂_pole (h_ev t₂)
  have hu0 : u = 0 := by
    have hre := congr_arg Complex.re ha_sum
    simp [a] at hre
    linarith
  have hca_eq : starRingEnd ℂ a = -a := eq_neg_of_add_eq_zero_right ha_sum
  have hsum_zw : ∀ t : ℂ, z t + w t = 2 * (x₀ : ℂ) := by
    intro t
    dsimp [z, w, z₀]
    rw [hca_eq]
    have : (x₀ : ℂ) + (y₀ : ℂ) * Complex.I +
        starRingEnd ℂ ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) = 2 * (x₀ : ℂ) := by
      simp [map_add, map_mul]; ring
    linear_combination this
  let tm1 : ℂ := (-1 - z₀) / a
  have hztm1 : z tm1 = -1 := by dsimp [z, tm1]; field_simp [ha]; ring
  have hwtm1_pole : w tm1 = 2 ∨ w tm1 = -1 := by
    refine pole_of_sum_zero (hz_deriv tm1).continuousAt (hw_deriv tm1).continuousAt
      (Or.inr hztm1) ?_ (h_ev tm1)
    filter_upwards [self_mem_nhdsWithin] with t ht heq
    apply ht
    have : a * (t - tm1) = 0 := by dsimp [z] at heq; linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
  have hx₀_eq : x₀ = 1 / 2 := by
    have h1 := hsum_zw t₂
    rw [hzt₂] at h1
    have h2 := hsum_zw tm1
    rw [hztm1] at h2
    have hre1 := congr_arg Complex.re h1
    have hre2 := congr_arg Complex.re h2
    rcases hwt₂_pole with hw2 | hw2 <;> rcases hwtm1_pole with hwm1 | hwm1 <;>
      rw [hw2] at hre1 <;> rw [hwm1] at hre2 <;> simp at hre1 hre2 <;> linarith
  rcases hne with hu | hx
  · exact hu hu0
  · exact hx hx₀_eq

/-! ### 5. Algebraic helpers for real quadratic curves -/

noncomputable def quadPolyC (A B C D E F : ℝ) (z w : ℂ) : ℂ :=
  let x : ℂ := (z + w) / 2
  let y : ℂ := (z - w) / (2 * Complex.I)
  (A : ℂ) * x ^ 2 + (B : ℂ) * x * y + (C : ℂ) * y ^ 2 +
    (D : ℂ) * x + (E : ℂ) * y + (F : ℂ)

lemma quadPolyC_conj (A B C D E F : ℝ) (x y : ℝ) :
    quadPolyC A B C D E F ((x : ℂ) + (y : ℂ) * Complex.I) ((x : ℂ) - (y : ℂ) * Complex.I) =
      (quadPoly A B C D E F x y : ℂ) := by
  dsimp only [quadPolyC, quadPoly]
  have hx : (((x : ℂ) + (y : ℂ) * Complex.I) + ((x : ℂ) - (y : ℂ) * Complex.I)) / 2 = (x : ℂ) := by
    ring
  have hy : (((x : ℂ) + (y : ℂ) * Complex.I) - ((x : ℂ) - (y : ℂ) * Complex.I)) /
      (2 * Complex.I) = (y : ℂ) := by
    field_simp [Complex.I_ne_zero]; ring
  rw [hx, hy]
  push_cast; ring

lemma quadPolyC_expanded (A B C D E F : ℝ) (z w : ℂ) :
    let α : ℂ := ((A - C : ℝ) : ℂ) / 4 + ((B : ℂ) / 4) * Complex.I
    let β : ℂ := ((A + C : ℝ) : ℂ) / 2
    let γ : ℂ := ((D : ℂ) + (E : ℂ) * Complex.I) / 2
    quadPolyC A B C D E F z w =
      α * w ^ 2 + (β * z + γ) * w + (starRingEnd ℂ α * z ^ 2 + starRingEnd ℂ γ * z + (F : ℂ)) := by
  dsimp only [quadPolyC]
  have hca : starRingEnd ℂ (((A - C : ℝ) : ℂ) / 4 + ((B : ℂ) / 4) * Complex.I) =
      ((A - C : ℝ) : ℂ) / 4 - ((B : ℂ) / 4) * Complex.I := by
    simp [map_add, map_div₀, map_mul, Complex.conj_I, map_ofNat]
    ring
  have hcg : starRingEnd ℂ (((D : ℂ) + (E : ℂ) * Complex.I) / 2) =
      ((D : ℂ) - (E : ℂ) * Complex.I) / 2 := by
    simp [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
    ring
  rw [hca, hcg]
  have hI2 : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [hI2]
  push_cast
  ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

lemma roots_in_pair_quadratic {c₁ c₀ : ℂ}
    (h : ∀ w : ℂ, w ^ 2 + c₁ * w + c₀ = 0 → w = 2 ∨ w = -1) :
    (c₁ = -4 ∧ c₀ = 4) ∨ (c₁ = -1 ∧ c₀ = -2) ∨ (c₁ = 2 ∧ c₀ = 1) := by
  let Δ : ℂ := c₁ ^ 2 - 4 * c₀
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ ^ 2 = Δ := IsAlgClosed.exists_pow_nat_eq Δ (by norm_num : 0 < 2)
  let r₁ : ℂ := (-c₁ + δ) / 2
  let r₂ : ℂ := (-c₁ - δ) / 2
  have hr₁ : r₁ ^ 2 + c₁ * r₁ + c₀ = 0 := by
    dsimp [r₁]
    linear_combination hδ / 4
  have hr₂ : r₂ ^ 2 + c₁ * r₂ + c₀ = 0 := by
    dsimp [r₂]
    linear_combination hδ / 4
  have hc₁ : c₁ = -(r₁ + r₂) := by dsimp [r₁, r₂]; ring
  have hc₀ : c₀ = r₁ * r₂ := by
    dsimp [r₁, r₂]
    linear_combination hδ / 4
  rcases h r₁ hr₁ with hr₁ | hr₁ <;> rcases h r₂ hr₂ with hr₂ | hr₂
  · left; rw [hc₁, hc₀, hr₁, hr₂]; norm_num
  · right; left; rw [hc₁, hc₀, hr₁, hr₂]; norm_num
  · right; left; rw [hc₁, hc₀, hr₁, hr₂]; norm_num
  · right; right; rw [hc₁, hc₀, hr₁, hr₂]; norm_num

lemma finite_roots_quadratic {a b c : ℂ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    {t : ℂ | a * t ^ 2 + b * t + c = 0}.Finite := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by tauto
      have : {t : ℂ | a * t ^ 2 + b * t + c = 0} = ∅ := by
        ext t; simp [ha, hb, hc]
      rw [this]; exact Set.finite_empty
    · have : {t : ℂ | a * t ^ 2 + b * t + c = 0} ⊆ {-c / b} := by
        intro t ht
        simp only [Set.mem_setOf_eq, ha, zero_mul, zero_add] at ht
        simp only [Set.mem_singleton_iff]
        field_simp [hb]; linear_combination ht
      exact (Set.finite_singleton _).subset this
  · let Δ : ℂ := b ^ 2 - 4 * a * c
    obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ ^ 2 = Δ := IsAlgClosed.exists_pow_nat_eq Δ (by norm_num : 0 < 2)
    have : {t : ℂ | a * t ^ 2 + b * t + c = 0} ⊆ {(-b + δ) / (2 * a), (-b - δ) / (2 * a)} := by
      intro t ht
      simp only [Set.mem_setOf_eq] at ht
      have hsq : (2 * a * t + b) ^ 2 = δ ^ 2 := by
        rw [hδ]; dsimp [Δ]; linear_combination 4 * a * ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
      · left; field_simp [ha]; linear_combination h1
      · right; rw [Set.mem_singleton_iff]; field_simp [ha]; linear_combination h1
    exact (Set.toFinite _).subset this

lemma finite_real_roots_quadratic {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite := by
  have hC : (a : ℂ) ≠ 0 ∨ (b : ℂ) ≠ 0 ∨ (c : ℂ) ≠ 0 := by
    rcases h with h | h | h
    · left; exact_mod_cast h
    · right; left; exact_mod_cast h
    · right; right; exact_mod_cast h
  have hfin := (finite_roots_quadratic hC).preimage Complex.ofReal_injective.injOn
  refine hfin.subset fun t ht => ?_
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at ht ⊢
  exact_mod_cast ht

/-! ### 6. Main non-algebraicity theorem for degree-2 curves -/

lemma noncircle_beta_ne_zero (A B C D E F : ℝ)
    (hinf : Set.Infinite {p : ℝ × ℝ | quadPoly A B C D E F p.1 p.2 = 0 ∧ p.1 ≠ 1 / 2})
    (no_line : ∀ (x₀ y₀ u v : ℝ), (u ≠ 0 ∨ v ≠ 0) → (u ≠ 0 ∨ x₀ ≠ 1 / 2) →
      (∀ t : ℝ, quadPoly A B C D E F (x₀ + t * u) (y₀ + t * v) = 0) → False)
    (hABC_ne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    (hα0 : ((A - C : ℝ) : ℂ) / 4 + ((B : ℂ) / 4) * Complex.I ≠ 0)
    (hβ0 : ((A + C : ℝ) : ℂ) / 2 ≠ 0)
    (h2_cls :
      let α : ℂ := ((A - C : ℝ) : ℂ) / 4 + ((B : ℂ) / 4) * Complex.I
      let β : ℂ := ((A + C : ℝ) : ℂ) / 2
      let γ : ℂ := ((D : ℂ) + (E : ℂ) * Complex.I) / 2
      let c₁ : ℂ := (β * 2 + γ) / α
      let c₀ : ℂ := (starRingEnd ℂ α * (2 : ℂ) ^ 2 + starRingEnd ℂ γ * 2 + (F : ℂ)) / α
      (c₁ = -4 ∧ c₀ = 4) ∨ (c₁ = -1 ∧ c₀ = -2) ∨ (c₁ = 2 ∧ c₀ = 1))
    (hm1_cls :
      let α : ℂ := ((A - C : ℝ) : ℂ) / 4 + ((B : ℂ) / 4) * Complex.I
      let β : ℂ := ((A + C : ℝ) : ℂ) / 2
      let γ : ℂ := ((D : ℂ) + (E : ℂ) * Complex.I) / 2
      let c₁ : ℂ := (β * (-1) + γ) / α
      let c₀ : ℂ := (starRingEnd ℂ α * (-1 : ℂ) ^ 2 + starRingEnd ℂ γ * (-1) + (F : ℂ)) / α
      (c₁ = -4 ∧ c₀ = 4) ∨ (c₁ = -1 ∧ c₀ = -2) ∨ (c₁ = 2 ∧ c₀ = 1)) :
    let α : ℂ := ((A - C : ℝ) : ℂ) / 4 + ((B : ℂ) / 4) * Complex.I
    (∀ z' w' : ℂ, quadPolyC A B C D E F z' w' = α * (w' ^ 2 + z' * w' + z' ^ 2 - 3 * w' - 3 * z')) ∨
    (∀ z' w' : ℂ, quadPolyC A B C D E F z' w' = α * (w' ^ 2 + z' * w' + z' ^ 2 - 3)) := by
  let α : ℂ := ((A - C : ℝ) : ℂ) / 4 + ((B : ℂ) / 4) * Complex.I
  let β : ℂ := ((A + C : ℝ) : ℂ) / 2
  let γ : ℂ := ((D : ℂ) + (E : ℂ) * Complex.I) / 2
  have hα : α ≠ 0 := hα0
  have hβ : β ≠ 0 := hβ0
  change (β * 2 + γ) / α = -4 ∧ (starRingEnd ℂ α * (2 : ℂ) ^ 2 + starRingEnd ℂ γ * 2 + (F : ℂ)) / α = 4 ∨
      (β * 2 + γ) / α = -1 ∧ (starRingEnd ℂ α * (2 : ℂ) ^ 2 + starRingEnd ℂ γ * 2 + (F : ℂ)) / α = -2 ∨
      (β * 2 + γ) / α = 2 ∧ (starRingEnd ℂ α * (2 : ℂ) ^ 2 + starRingEnd ℂ γ * 2 + (F : ℂ)) / α = 1 at h2_cls
  change (β * (-1) + γ) / α = -4 ∧ (starRingEnd ℂ α * (-1 : ℂ) ^ 2 + starRingEnd ℂ γ * (-1) + (F : ℂ)) / α = 4 ∨
      (β * (-1) + γ) / α = -1 ∧ (starRingEnd ℂ α * (-1 : ℂ) ^ 2 + starRingEnd ℂ γ * (-1) + (F : ℂ)) / α = -2 ∨
      (β * (-1) + γ) / α = 2 ∧ (starRingEnd ℂ α * (-1 : ℂ) ^ 2 + starRingEnd ℂ γ * (-1) + (F : ℂ)) / α = 1 at hm1_cls
  have hdiff_ne : (β * 2 + γ) / α ≠ (β * (-1) + γ) / α := by
    intro heq
    have := congr_arg (fun x => α * x) heq
    field_simp [hα] at this
    have : 3 * β = 0 := by linear_combination this
    exact hβ ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have hdiff_real : ∃ k : ℝ, k ≠ 0 ∧ (β * 2 + γ) / α - (β * (-1) + γ) / α = (k : ℂ) := by
    rcases h2_cls with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases hm1_cls with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩
    · exact (hdiff_ne (h1.trans h1'.symm)).elim
    · exact ⟨-3, by norm_num, by rw [h1, h1']; norm_num⟩
    · exact ⟨-6, by norm_num, by rw [h1, h1']; norm_num⟩
    · exact ⟨3, by norm_num, by rw [h1, h1']; norm_num⟩
    · exact (hdiff_ne (h1.trans h1'.symm)).elim
    · exact ⟨-3, by norm_num, by rw [h1, h1']; norm_num⟩
    · exact ⟨6, by norm_num, by rw [h1, h1']; norm_num⟩
    · exact ⟨3, by norm_num, by rw [h1, h1']; norm_num⟩
    · exact (hdiff_ne (h1.trans h1'.symm)).elim
  rcases hdiff_real with ⟨k, hk, hdk⟩
  have hα_eq_real : α = (((3 * ((A + C) / 2) / k : ℝ) : ℂ)) := by
    have h3β : 3 * β = (k : ℂ) * α := by
      have := congr_arg (fun x => α * x) hdk
      field_simp [hα] at this
      linear_combination this
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    dsimp [β] at h3β
    push_cast at h3β ⊢
    rw [eq_div_iff hkC]
    linear_combination -h3β
  have hB0 : B = 0 := by
    have him := congr_arg Complex.im hα_eq_real
    simp [α] at him
    linarith
  have hα_conj : starRingEnd ℂ α = α := by
    rw [hα_eq_real, Complex.conj_ofReal]
  have hγ_real : ∃ g : ℝ, γ = (g : ℂ) := by
    rcases h2_cls with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · refine ⟨-4 * (3 * ((A + C) / 2) / k) - (A + C), ?_⟩
      have : β * 2 + γ = -4 * α := by field_simp [hα] at h1; linear_combination h1
      rw [hα_eq_real] at this; dsimp [β] at this; push_cast at this ⊢; linear_combination this
    · refine ⟨-1 * (3 * ((A + C) / 2) / k) - (A + C), ?_⟩
      have : β * 2 + γ = -1 * α := by field_simp [hα] at h1; linear_combination h1
      rw [hα_eq_real] at this; dsimp [β] at this; push_cast at this ⊢; linear_combination this
    · refine ⟨2 * (3 * ((A + C) / 2) / k) - (A + C), ?_⟩
      have : β * 2 + γ = 2 * α := by field_simp [hα] at h1; linear_combination h1
      rw [hα_eq_real] at this; dsimp [β] at this; push_cast at this ⊢; linear_combination this
  rcases hγ_real with ⟨g, hg⟩
  have hE0 : E = 0 := by
    have him := congr_arg Complex.im hg
    simp [γ] at him
    exact him
  have hγ_conj : starRingEnd ℂ γ = γ := by rw [hg, Complex.conj_ofReal]
  have hsym : quadPolyC A B C D E F 2 (-1) = quadPolyC A B C D E F (-1) 2 := by
    have e1 := quadPolyC_expanded A B C D E F 2 (-1)
    have e2 := quadPolyC_expanded A B C D E F (-1) 2
    dsimp only at e1 e2
    rw [e1, e2]
    change α * (-1 : ℂ) ^ 2 + (β * 2 + γ) * (-1) +
        (starRingEnd ℂ α * (2 : ℂ) ^ 2 + starRingEnd ℂ γ * 2 + (F : ℂ)) =
      α * (2 : ℂ) ^ 2 + (β * (-1) + γ) * 2 +
        (starRingEnd ℂ α * (-1 : ℂ) ^ 2 + starRingEnd ℂ γ * (-1) + (F : ℂ))
    rw [hα_conj, hγ_conj]; ring
  have hval2 : ∀ w' : ℂ, quadPolyC A B C D E F 2 w' =
      α * (w' ^ 2 + (β * 2 + γ) / α * w' +
        (starRingEnd ℂ α * (2 : ℂ) ^ 2 + starRingEnd ℂ γ * 2 + (F : ℂ)) / α) := by
    intro w'
    have e := quadPolyC_expanded A B C D E F 2 w'
    dsimp only at e
    rw [e]
    change α * w' ^ 2 + (β * 2 + γ) * w' +
        (starRingEnd ℂ α * (2 : ℂ) ^ 2 + starRingEnd ℂ γ * 2 + (F : ℂ)) = _
    field_simp [hα]
  have hvalm1 : ∀ w' : ℂ, quadPolyC A B C D E F (-1) w' =
      α * (w' ^ 2 + (β * (-1) + γ) / α * w' +
        (starRingEnd ℂ α * (-1 : ℂ) ^ 2 + starRingEnd ℂ γ * (-1) + (F : ℂ)) / α) := by
    intro w'
    have e := quadPolyC_expanded A B C D E F (-1) w'
    dsimp only at e
    rw [e]
    change α * w' ^ 2 + (β * (-1) + γ) * w' +
        (starRingEnd ℂ α * (-1 : ℂ) ^ 2 + starRingEnd ℂ γ * (-1) + (F : ℂ)) = _
    field_simp [hα]
  rcases h2_cls with ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩ <;>
    rcases hm1_cls with ⟨h1', h0'⟩ | ⟨h1', h0'⟩ | ⟨h1', h0'⟩
  · exact (hdiff_ne (h1.trans h1'.symm)).elim
  · exfalso
    rw [hval2 (-1), hvalm1 2, h1, h0, h1', h0'] at hsym
    have : 9 * α = 0 := by linear_combination hsym
    exact hα ((mul_eq_zero.mp this).resolve_left (by norm_num))
  · exfalso
    have hb2 : β * 2 + γ = -4 * α := by field_simp [hα] at h1; linear_combination h1
    have hbm1 : β * (-1) + γ = 2 * α := by field_simp [hα] at h1'; linear_combination h1'
    have hβ_eq : β = -2 * α := by linear_combination (hb2 - hbm1) / 3
    have hγ0 : γ = 0 := by linear_combination (hb2 + 2 * hbm1) / 3
    have hA0 : A = 0 := by
      have hre := congr_arg Complex.re hβ_eq; simp [β, α] at hre; linarith
    have hD0 : D = 0 := by
      have hre := congr_arg Complex.re hγ0; simp [γ] at hre; linarith
    have hF0 : F = 0 := by
      rw [hα_conj, hγ_conj, hγ0] at h0
      field_simp [hα] at h0
      have : (F : ℂ) = 0 := by linear_combination h0
      exact_mod_cast this
    refine no_line 0 0 1 0 (Or.inl one_ne_zero) (Or.inl one_ne_zero) fun t => ?_
    simp [quadPoly, hA0, hB0, hD0, hE0, hF0]
  · -- Case (-1, -2) at c=2 and (-4, 4) at c=-1: α * (w^2 + z*w + z^2 - 3*w - 3*z)
    left
    have hb2 : β * 2 + γ = -α := by field_simp [hα] at h1; linear_combination h1
    have hbm1 : β * (-1) + γ = -4 * α := by field_simp [hα] at h1'; linear_combination h1'
    have hβ_eq : β = α := by linear_combination (hb2 - hbm1) / 3
    have hγ_eq : γ = -3 * α := by linear_combination (hb2 + 2 * hbm1) / 3
    have hF_eq : (F : ℂ) = 0 := by
      rw [hα_conj, hγ_conj, hγ_eq] at h0
      field_simp [hα] at h0
      linear_combination h0
    intro z' w'
    have e := quadPolyC_expanded A B C D E F z' w'
    dsimp only at e
    rw [e]
    change α * w' ^ 2 + (β * z' + γ) * w' +
        (starRingEnd ℂ α * z' ^ 2 + starRingEnd ℂ γ * z' + (F : ℂ)) = _
    rw [hα_conj, hγ_conj, hβ_eq, hγ_eq, hF_eq]; ring
  · exact (hdiff_ne (h1.trans h1'.symm)).elim
  · exfalso
    rw [hval2 (-1), hvalm1 2, h1, h0, h1', h0'] at hsym
    have : 9 * α = 0 := by linear_combination -hsym
    exact hα ((mul_eq_zero.mp this).resolve_left (by norm_num))
  · exfalso
    have hb2 : β * 2 + γ = 2 * α := by field_simp [hα] at h1; linear_combination h1
    have hbm1 : β * (-1) + γ = -4 * α := by field_simp [hα] at h1'; linear_combination h1'
    have hβ_eq : β = 2 * α := by linear_combination (hb2 - hbm1) / 3
    have hγ_eq : γ = -2 * α := by linear_combination (hb2 + 2 * hbm1) / 3
    have hC0 : C = 0 := by
      have hre := congr_arg Complex.re hβ_eq; simp [β, α] at hre; linarith
    have hA0 : A ≠ 0 := by
      rcases hABC_ne with h | h | h
      · exact h
      · exact (h hB0).elim
      · exact (h hC0).elim
    have hD_eq : D = -A := by
      have hre := congr_arg Complex.re hγ_eq; simp [γ, α, hC0] at hre; linarith
    have hF_eq : F = A / 4 := by
      rw [hα_conj, hγ_conj, hγ_eq] at h0
      field_simp [hα] at h0
      have hFα : (F : ℂ) = α := by linear_combination h0
      have hre := congr_arg Complex.re hFα
      simp [α, hC0] at hre
      linarith
    have hQ_eq : ∀ x y : ℝ, quadPoly A B C D E F x y = A * (x - 1 / 2) ^ 2 := by
      intro x y; simp only [quadPoly, hB0, hC0, hD_eq, hE0, hF_eq]; ring
    rcases hinf.nonempty with ⟨⟨x₁, y₁⟩, hQ₁, hx₁⟩
    rw [hQ_eq] at hQ₁
    have hsq : (x₁ - 1 / 2) ^ 2 = 0 := (mul_eq_zero.mp hQ₁).resolve_left hA0
    exact hx₁ (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · -- Case (2, 1) at c=2 and (-1, -2) at c=-1: α * (w^2 + z*w + z^2 - 3)
    right
    have hb2 : β * 2 + γ = 2 * α := by field_simp [hα] at h1; linear_combination h1
    have hbm1 : β * (-1) + γ = -α := by field_simp [hα] at h1'; linear_combination h1'
    have hβ_eq : β = α := by linear_combination (hb2 - hbm1) / 3
    have hγ_eq : γ = 0 := by linear_combination (hb2 + 2 * hbm1) / 3
    have hF_eq : (F : ℂ) = -3 * α := by
      rw [hα_conj, hγ_conj, hγ_eq] at h0
      field_simp [hα] at h0
      linear_combination h0
    intro z' w'
    have e := quadPolyC_expanded A B C D E F z' w'
    dsimp only at e
    rw [e]
    change α * w' ^ 2 + (β * z' + γ) * w' +
        (starRingEnd ℂ α * z' ^ 2 + starRingEnd ℂ γ * z' + (F : ℂ)) = _
    rw [hα_conj, hγ_conj, hβ_eq, hγ_eq, hF_eq]; ring
  · exact (hdiff_ne (h1.trans h1'.symm)).elim

lemma circle_case_contradiction (A B C d e : ℝ) (z₀ : ℂ)
    (hABC_ne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (hde_ne : d ≠ 0 ∨ e ≠ 0)
    (hα : ((A - C : ℝ) : ℂ) / 4 + ((B : ℂ) / 4) * Complex.I = 0)
    (S : Set ℂ) (hS_fin : S.Finite)
    (hS_def : S = {t : ℂ |
      ((A : ℂ) + (B : ℂ) * t + (C : ℂ) * t ^ 2) = 0 ∨
      (z₀ - (1 + Complex.I * t) * ((d : ℂ) + (e : ℂ) * t) /
        ((A : ℂ) + (B : ℂ) * t + (C : ℂ) * t ^ 2)) = 2 ∨
      (z₀ - (1 + Complex.I * t) * ((d : ℂ) + (e : ℂ) * t) /
        ((A : ℂ) + (B : ℂ) * t + (C : ℂ) * t ^ 2)) = -1 ∨
      (starRingEnd ℂ z₀ - (1 - Complex.I * t) * ((d : ℂ) + (e : ℂ) * t) /
        ((A : ℂ) + (B : ℂ) * t + (C : ℂ) * t ^ 2)) = 2 ∨
      (starRingEnd ℂ z₀ - (1 - Complex.I * t) * ((d : ℂ) + (e : ℂ) * t) /
        ((A : ℂ) + (B : ℂ) * t + (C : ℂ) * t ^ 2)) = -1})
    (hH_zero : ∀ t : ℂ, t ∉ S →
      zetaDiff (z₀ - (1 + Complex.I * t) * ((d : ℂ) + (e : ℂ) * t) /
        ((A : ℂ) + (B : ℂ) * t + (C : ℂ) * t ^ 2)) +
      zetaDiff (starRingEnd ℂ z₀ - (1 - Complex.I * t) * ((d : ℂ) + (e : ℂ) * t) /
        ((A : ℂ) + (B : ℂ) * t + (C : ℂ) * t ^ 2)) = 0) : False := by
  let p : ℂ → ℂ := fun t => (d : ℂ) + (e : ℂ) * t
  let q : ℂ → ℂ := fun t => (A : ℂ) + (B : ℂ) * t + (C : ℂ) * t ^ 2
  let z : ℂ → ℂ := fun t => z₀ - (1 + Complex.I * t) * p t / q t
  let w : ℂ → ℂ := fun t => starRingEnd ℂ z₀ - (1 - Complex.I * t) * p t / q t
  have hAC : A = C := by
    have hre := congr_arg Complex.re hα; simp at hre; linarith
  have hB0 : B = 0 := by
    have him := congr_arg Complex.im hα; simp at him; linarith
  have hA0 : A ≠ 0 := by
    rcases hABC_ne with h | h | h
    · exact h
    · exact (h hB0).elim
    · rw [hAC]; exact h
  have hAC_ne : (A : ℂ) ≠ 0 := by exact_mod_cast hA0
  have hdeC : (d : ℂ) + Complex.I * (e : ℂ) ≠ 0 := by
    intro h
    rcases hde_ne with hd | he
    · have hre := congr_arg Complex.re h; simp at hre; exact hd hre
    · have him := congr_arg Complex.im h; simp at him; exact he him
  have hq_fac : ∀ t : ℂ, q t = (A : ℂ) * (1 + Complex.I * t) * (1 - Complex.I * t) := by
    intro t; dsimp [q]; rw [hB0, ← hAC]
    push_cast
    linear_combination (A : ℂ) * t ^ 2 * Complex.I_sq
  have hz_mob : ∀ t : ℂ, q t ≠ 0 → z t = z₀ - p t / ((A : ℂ) * (1 - Complex.I * t)) := by
    intro t hqt
    have h1 : 1 + Complex.I * t ≠ 0 := by
      intro h; apply hqt; rw [hq_fac, h, mul_zero, zero_mul]
    have h2 : 1 - Complex.I * t ≠ 0 := by
      intro h; apply hqt; rw [hq_fac, h, mul_zero]
    dsimp [z]; rw [hq_fac]; field_simp [hAC_ne, h1, h2]
  have hw_mob : ∀ t : ℂ, q t ≠ 0 →
      w t = starRingEnd ℂ z₀ - p t / ((A : ℂ) * (1 + Complex.I * t)) := by
    intro t hqt
    have h1 : 1 + Complex.I * t ≠ 0 := by
      intro h; apply hqt; rw [hq_fac, h, mul_zero, zero_mul]
    have h2 : 1 - Complex.I * t ≠ 0 := by
      intro h; apply hqt; rw [hq_fac, h, mul_zero]
    dsimp [w]; rw [hq_fac]; field_simp [hAC_ne, h1, h2]
  let z_lim : ℂ := z₀ - ((d : ℂ) + (e : ℂ) * Complex.I) / (2 * (A : ℂ))
  let tOfW : ℂ → ℂ := fun W =>
    ((A : ℂ) * W + ((d : ℂ) - (A : ℂ) * starRingEnd ℂ z₀)) /
    (-Complex.I * (A : ℂ) * W + (Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)))
  have htOfW_props : ∀ (W : ℕ → ℂ),
      Tendsto (fun n => ‖W n‖) atTop atTop →
      Tendsto (fun n => tOfW (W n)) atTop (𝓝 Complex.I) ∧
      (∀ᶠ n in atTop, q (tOfW (W n)) ≠ 0 ∧ w (tOfW (W n)) = W n ∧
        tOfW (W n) ∉ S) ∧
      Tendsto (fun n => z (tOfW (W n))) atTop (𝓝 z_lim) := by
    intro W hW
    have hW_ne : ∀ᶠ n in atTop, W n ≠ 0 := by
      filter_upwards [hW.eventually_gt_atTop 1] with n hn h0
      rw [h0, norm_zero] at hn; linarith
    have hinvW : Tendsto (fun n => (W n)⁻¹) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hW)
    have ht_lim : Tendsto (fun n => tOfW (W n)) atTop (𝓝 Complex.I) := by
      have hnum : Tendsto (fun n => (A : ℂ) + ((d : ℂ) - (A : ℂ) * starRingEnd ℂ z₀) * (W n)⁻¹)
          atTop (𝓝 ((A : ℂ) + ((d : ℂ) - (A : ℂ) * starRingEnd ℂ z₀) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinvW)
      have hden : Tendsto (fun n => -Complex.I * (A : ℂ) +
            (Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)) * (W n)⁻¹)
          atTop (𝓝 (-Complex.I * (A : ℂ) +
            (Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinvW)
      have hden_ne : -Complex.I * (A : ℂ) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hAC_ne
      have hquot := hnum.div hden (by simpa using hden_ne)
      have hval : ((A : ℂ) + ((d : ℂ) - (A : ℂ) * starRingEnd ℂ z₀) * 0) /
          (-Complex.I * (A : ℂ) +
            (Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)) * 0) = Complex.I := by
        simp only [mul_zero, add_zero]
        field_simp [hAC_ne, Complex.I_ne_zero]
        linear_combination -Complex.I_sq
      rw [hval] at hquot
      refine hquot.congr' ?_
      filter_upwards [hW_ne] with n hn
      dsimp [tOfW]
      have hWne : W n ≠ 0 := hn
      have hden_eq : -Complex.I * (A : ℂ) * W n +
          (Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)) =
          W n * (-Complex.I * (A : ℂ) +
            (Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)) * (W n)⁻¹) := by
        field_simp [hWne]
      have hnum_eq : (A : ℂ) * W n + ((d : ℂ) - (A : ℂ) * starRingEnd ℂ z₀) =
          W n * ((A : ℂ) + ((d : ℂ) - (A : ℂ) * starRingEnd ℂ z₀) * (W n)⁻¹) := by
        field_simp [hWne]
      rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hWne]
    have hden_ne : ∀ᶠ n in atTop,
        -Complex.I * (A : ℂ) * W n + (Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)) ≠ 0 := by
      have h1 := hW.eventually_gt_atTop ((‖Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)‖ + 1) / ‖(A : ℂ)‖)
      filter_upwards [h1] with n hn heq
      have hnormA : 0 < ‖(A : ℂ)‖ := norm_pos_iff.mpr hAC_ne
      have hmul : ‖Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)‖ + 1 < ‖(A : ℂ)‖ * ‖W n‖ := by
        rwa [div_lt_iff₀' hnormA] at hn
      have hnorm_lhs : ‖-Complex.I * (A : ℂ) * W n‖ = ‖(A : ℂ)‖ * ‖W n‖ := by
        simp [norm_mul, Complex.norm_I]
      have h2 : -Complex.I * (A : ℂ) * W n = -(Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ)) :=
        eq_neg_of_add_eq_zero_left heq
      have h3 := congr_arg norm h2
      rw [hnorm_lhs, norm_neg] at h3
      linarith
    have h1plusI_ne : ∀ᶠ n in atTop, 1 + Complex.I * tOfW (W n) ≠ 0 := by
      filter_upwards [hden_ne] with n hdn h0
      dsimp only [tOfW] at h0
      have h0' := congr_arg (fun x =>
        (-Complex.I * (A : ℂ) * W n + (Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ))) * x) h0
      rw [mul_zero, mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ hdn] at h0'
      have h0'' : Complex.I * ((d : ℂ) + Complex.I * (e : ℂ)) = 0 := by
        linear_combination h0' + (e : ℂ) * Complex.I_sq
      exact hdeC ((mul_eq_zero.mp h0'').resolve_left Complex.I_ne_zero)
    have h1minusI_ne : ∀ᶠ n in atTop, 1 - Complex.I * tOfW (W n) ≠ 0 := by
      have htend : Tendsto (fun n => 1 - Complex.I * tOfW (W n)) atTop (𝓝 (1 - Complex.I * Complex.I)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_lim)
      have hval : (1 : ℂ) - Complex.I * Complex.I = 2 := by linear_combination -Complex.I_sq
      rw [hval] at htend
      exact htend.eventually_ne (by norm_num)
    have hq_ev : ∀ᶠ n in atTop, q (tOfW (W n)) ≠ 0 := by
      filter_upwards [h1plusI_ne, h1minusI_ne] with n h1 h2
      rw [hq_fac]
      exact mul_ne_zero (mul_ne_zero hAC_ne h1) h2
    have hw_ev : ∀ᶠ n in atTop, w (tOfW (W n)) = W n := by
      filter_upwards [hq_ev, hden_ne, h1plusI_ne] with n hqn hdn h1
      rw [hw_mob _ hqn]
      have h1' : (A : ℂ) * (1 + Complex.I * tOfW (W n)) ≠ 0 := mul_ne_zero hAC_ne h1
      suffices hnum_eq : p (tOfW (W n)) = (starRingEnd ℂ z₀ - W n) * ((A : ℂ) * (1 + Complex.I * tOfW (W n))) by
        rw [hnum_eq, mul_div_cancel_right₀ _ h1']
        ring
      let N : ℂ := (A : ℂ) * W n + ((d : ℂ) - (A : ℂ) * starRingEnd ℂ z₀)
      let D : ℂ := -Complex.I * (A : ℂ) * W n + (Complex.I * (A : ℂ) * starRingEnd ℂ z₀ - (e : ℂ))
      have hD : D ≠ 0 := hdn
      have ht_eq : tOfW (W n) = N / D := rfl
      have h_id : (p (N / D) - (starRingEnd ℂ z₀ - W n) * ((A : ℂ) * (1 + Complex.I * (N / D)))) * D = 0 := by
        dsimp only [p]
        have h2d : ((d : ℂ) + (e : ℂ) * (N / D) - (starRingEnd ℂ z₀ - W n) * ((A : ℂ) * (1 + Complex.I * (N / D)))) * D =
            (d : ℂ) * D + (e : ℂ) * N - (starRingEnd ℂ z₀ - W n) * (A : ℂ) * (D + Complex.I * N) := by
          field_simp [hD]
        rw [h2d]
        dsimp only [N, D]
        ring
      rw [ht_eq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h_id).resolve_right hD)
    have hz_lim_tend : Tendsto (fun n => z (tOfW (W n))) atTop (𝓝 z_lim) := by
      have hmob_tend : Tendsto (fun n => z₀ - p (tOfW (W n)) / ((A : ℂ) * (1 - Complex.I * tOfW (W n))))
          atTop (𝓝 (z₀ - ((d : ℂ) + (e : ℂ) * Complex.I) / ((A : ℂ) * (1 - Complex.I * Complex.I)))) := by
        refine tendsto_const_nhds.sub ?_
        refine (tendsto_const_nhds.add (tendsto_const_nhds.mul ht_lim)).div ?_ ?_
        · exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_lim))
        · have : (A : ℂ) * (1 - Complex.I * Complex.I) = 2 * (A : ℂ) := by
            linear_combination -(A : ℂ) * Complex.I_sq
          rw [this]
          exact mul_ne_zero (by norm_num) hAC_ne
      have hval : z₀ - ((d : ℂ) + (e : ℂ) * Complex.I) /
          ((A : ℂ) * (1 - Complex.I * Complex.I)) = z_lim := by
        dsimp [z_lim]
        have : (A : ℂ) * (1 - Complex.I * Complex.I) = 2 * (A : ℂ) := by
          linear_combination -(A : ℂ) * Complex.I_sq
        rw [this]
      rw [hval] at hmob_tend
      refine hmob_tend.congr' ?_
      filter_upwards [hq_ev] with n hqn
      exact (hz_mob _ hqn).symm
    have hnotS_ev : ∀ᶠ n in atTop, tOfW (W n) ∉ S := by
      have hne_I : ∀ᶠ n in atTop, tOfW (W n) ≠ Complex.I := by
        filter_upwards [h1plusI_ne] with n h1 heq
        apply h1
        rw [heq]
        linear_combination Complex.I_sq
      have hopen : IsOpen (S \ {Complex.I})ᶜ :=
        (hS_fin.subset Set.diff_subset).isClosed.isOpen_compl
      have hmem : ∀ᶠ n in atTop, tOfW (W n) ∈ (S \ {Complex.I})ᶜ :=
        ht_lim.eventually (hopen.mem_nhds (by simp))
      filter_upwards [hmem, hne_I] with n hn hne htS
      exact hn ⟨htS, hne⟩
    refine ⟨ht_lim, ?_, hz_lim_tend⟩
    filter_upwards [hq_ev, hw_ev, hnotS_ev] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let W₁ : ℕ → ℂ := fun n => 4 * (n : ℂ) + 5
  let W₂ : ℕ → ℂ := fun n => 1 - W₁ n
  have hW₁_inf : Tendsto (fun n => ‖W₁ n‖) atTop atTop := by
    have : ∀ n : ℕ, ‖W₁ n‖ = 4 * (n : ℝ) + 5 := by
      intro n
      have : W₁ n = ((4 * (n : ℝ) + 5 : ℝ) : ℂ) := by dsimp [W₁]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp_rw [this]
    exact Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
      tendsto_const_nhds
  have hW₂_inf : Tendsto (fun n => ‖W₂ n‖) atTop atTop := by
    have : ∀ n : ℕ, ‖W₂ n‖ = 4 * (n : ℝ) + 4 := by
      intro n
      have : W₂ n = ((-(4 * (n : ℝ) + 4) : ℝ) : ℂ) := by dsimp [W₂, W₁]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    simp_rw [this]
    exact Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
      tendsto_const_nhds
  rcases htOfW_props W₁ hW₁_inf with ⟨_, hev₁, hz₁⟩
  rcases htOfW_props W₂ hW₂_inf with ⟨_, hev₂, hz₂⟩
  by_cases hlim_pole : z_lim = 2 ∨ z_lim = -1
  · have hz₁_ne : ∀ᶠ n in atTop, z (tOfW (W₁ n)) ≠ z_lim := by
      filter_upwards [hev₁] with n ⟨_, _, hnotS⟩ heq
      apply hnotS
      rw [hS_def]
      rcases hlim_pole with h | h
      · right; left; exact heq.trans h
      · right; right; left; exact heq.trans h
    have hprod_2 : Tendsto (fun n => (z (tOfW (W₁ n)) - z_lim) * zetaDiff (z (tOfW (W₁ n))))
        atTop (𝓝 2) :=
      (tendsto_zetaDiff_mul_pole hlim_pole).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz₁ hz₁_ne)
    have hprod_0 : Tendsto (fun n => (z (tOfW (W₁ n)) - z_lim) * zetaDiff (z (tOfW (W₁ n))))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsub0 : Tendsto (fun n => ‖z (tOfW (W₁ n)) - z_lim‖ * 2) atTop (𝓝 0) := by
        have := (tendsto_zero_iff_norm_tendsto_zero.mp (sub_self z_lim ▸ hz₁.sub tendsto_const_nhds)).mul_const (2 : ℝ)
        simpa using this
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsub0
      filter_upwards [hev₁] with n ⟨_, hwn, hnotS⟩
      rw [norm_mul]
      have hsum0 := hH_zero (tOfW (W₁ n)) hnotS
      change zetaDiff (z (tOfW (W₁ n))) + zetaDiff (w (tOfW (W₁ n))) = 0 at hsum0
      rw [hwn] at hsum0
      have heq : zetaDiff (z (tOfW (W₁ n))) = -zetaDiff (W₁ n) :=
        eq_neg_of_add_eq_zero_left hsum0
      rw [heq, norm_neg]
      exact mul_le_mul_of_nonneg_left (zetaDiff_four_mul_add_five n).2 (norm_nonneg _)
    have h20 : (2 : ℂ) = 0 := tendsto_nhds_unique hprod_2 hprod_0
    norm_num at h20
  · push_neg at hlim_pole
    have hcont_g : ContinuousAt zetaDiff z_lim :=
      (differentiableAt_zetaDiff hlim_pole.1 hlim_pole.2).continuousAt
    have hre₁ : Tendsto (fun n => (zetaDiff (z (tOfW (W₁ n)))).re)
        atTop (𝓝 (zetaDiff z_lim).re) :=
      (Complex.continuous_re.continuousAt.comp hcont_g).tendsto.comp hz₁
    have hre₂ : Tendsto (fun n => (zetaDiff (z (tOfW (W₂ n)))).re)
        atTop (𝓝 (zetaDiff z_lim).re) :=
      (Complex.continuous_re.continuousAt.comp hcont_g).tendsto.comp hz₂
    have hle_neg1 : (zetaDiff z_lim).re ≤ -1 := by
      refine le_of_tendsto hre₁ ?_
      filter_upwards [hev₁] with n ⟨_, hwn, hnotS⟩
      have hsum0 := hH_zero (tOfW (W₁ n)) hnotS
      change zetaDiff (z (tOfW (W₁ n))) + zetaDiff (w (tOfW (W₁ n))) = 0 at hsum0
      rw [hwn] at hsum0
      have heq : zetaDiff (z (tOfW (W₁ n))) = -zetaDiff (W₁ n) :=
        eq_neg_of_add_eq_zero_left hsum0
      rw [heq, Complex.neg_re]
      linarith [(zetaDiff_four_mul_add_five n).1]
    have hge_pos1 : 1 ≤ (zetaDiff z_lim).re := by
      refine ge_of_tendsto hre₂ ?_
      filter_upwards [hev₂] with n ⟨_, hwn, hnotS⟩
      have hsum0 := hH_zero (tOfW (W₂ n)) hnotS
      change zetaDiff (z (tOfW (W₂ n))) + zetaDiff (w (tOfW (W₂ n))) = 0 at hsum0
      have heq : zetaDiff (z (tOfW (W₂ n))) = zetaDiff (W₁ n) := by
        have h1 : zetaDiff (W₂ n) = -zetaDiff (W₁ n) := zetaDiff_one_sub (W₁ n)
        rw [hwn, h1] at hsum0
        linear_combination hsum0
      rw [heq]
      exact (zetaDiff_four_mul_add_five n).1
    linarith

lemma no_degree_two_curve (A B C D E F : ℝ)
    (hinf : Set.Infinite {p : ℝ × ℝ | quadPoly A B C D E F p.1 p.2 = 0 ∧ p.1 ≠ 1 / 2}) :
    ∃ p : ℝ × ℝ,
      quadPoly A B C D E F p.1 p.2 = 0 ∧
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ 2 ∧
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ -1 ∧
      f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ≠ 0 := by
  by_contra hcontra
  push_neg at hcontra
  -- Helper: no non-trivial real line can lie in the zero set of Q
  have no_line : ∀ (x₀ y₀ u v : ℝ), (u ≠ 0 ∨ v ≠ 0) → (u ≠ 0 ∨ x₀ ≠ 1 / 2) →
      (∀ t : ℝ, quadPoly A B C D E F (x₀ + t * u) (y₀ + t * v) = 0) → False := by
    intro x₀ y₀ u v huv hne hQ
    rcases no_nontrivial_line x₀ y₀ u v huv hne with ⟨t, h2, h1, hfne⟩
    exact hfne (hcontra (x₀ + t * u, y₀ + t * v) (hQ t) h2 h1)
  -- Case 1: A = B = C = 0 (linear or identically zero)
  by_cases hABC : A = 0 ∧ B = 0 ∧ C = 0
  · rcases hABC with ⟨rfl, rfl, rfl⟩
    by_cases hDE : D = 0 ∧ E = 0
    · rcases hDE with ⟨rfl, rfl⟩
      rcases hinf.nonempty with ⟨p₀, hp₀, _⟩
      have hF : F = 0 := by simpa [quadPoly] using hp₀
      subst hF
      have hf5 : f (5 : ℂ) ≠ 0 := by
        have h := (zetaDiff_four_mul_add_five 0).1
        simp only [Nat.cast_zero, mul_zero, zero_add] at h
        intro hf0
        dsimp [f] at hf0
        linarith
      have h5 := hcontra (5, 0) (by simp [quadPoly]) (by norm_num) (by norm_num)
      simp only [Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, add_zero] at h5
      exact hf5 h5
    · have hDE' : -E ≠ 0 ∨ D ≠ 0 := by
        by_contra h; push_neg at h; exact hDE ⟨h.2, by linarith⟩
      rcases hinf.nonempty with ⟨⟨x₀, y₀⟩, hp₀, hx₀⟩
      refine no_line x₀ y₀ (-E) D hDE' (Or.inr hx₀) fun t => ?_
      simp only [quadPoly] at hp₀ ⊢
      linarith
  -- Case 2: (A, B, C) ≠ (0, 0, 0)
  have hABC_ne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by tauto
  -- Every vertical line x = x₀ (x₀ ≠ 1/2) meets Z(Q) in finitely many points
  have hvert_fin : ∀ x₀ : ℝ, x₀ ≠ 1 / 2 → {y : ℝ | quadPoly A B C D E F x₀ y = 0}.Finite := by
    intro x₀ hx₀
    by_cases hcoef : C ≠ 0 ∨ B * x₀ + E ≠ 0 ∨ A * x₀ ^ 2 + D * x₀ + F ≠ 0
    · refine (finite_real_roots_quadratic hcoef).subset fun y hy => ?_
      simp only [Set.mem_setOf_eq, quadPoly] at hy ⊢
      linarith
    · push_neg at hcoef
      exfalso
      refine no_line x₀ 0 0 1 (Or.inr one_ne_zero) (Or.inr hx₀) fun t => ?_
      simp only [quadPoly, mul_zero, add_zero, zero_add, mul_one]
      linear_combination hcoef.1 * t ^ 2 + hcoef.2.1 * t + hcoef.2.2
  -- Hence the x-projection of S_neq is infinite
  have hx_inf : Set.Infinite {x : ℝ | x ≠ 1 / 2 ∧ ∃ y : ℝ, quadPoly A B C D E F x y = 0} := by
    intro hfin
    apply hinf
    have hsub : {p : ℝ × ℝ | quadPoly A B C D E F p.1 p.2 = 0 ∧ p.1 ≠ 1 / 2} ⊆
        ⋃ x ∈ {x : ℝ | x ≠ 1 / 2 ∧ ∃ y : ℝ, quadPoly A B C D E F x y = 0},
          (fun y => (x, y)) '' {y : ℝ | quadPoly A B C D E F x y = 0} := by
      intro ⟨x, y⟩ ⟨hQ, hx⟩
      refine Set.mem_iUnion₂.mpr ⟨x, ⟨hx, y, hQ⟩, y, hQ, rfl⟩
    exact (hfin.biUnion fun x hx => (hvert_fin x hx.1).image _).subset hsub
  -- Complex coefficients of quadPolyC
  let α : ℂ := ((A - C : ℝ) : ℂ) / 4 + ((B : ℂ) / 4) * Complex.I
  let β : ℂ := ((A + C : ℝ) : ℂ) / 2
  let γ : ℂ := ((D : ℂ) + (E : ℂ) * Complex.I) / 2
  -- Neither quadPolyC 2 nor quadPolyC (-1) is identically zero in w
  have hQc_nontriv : ∀ c : ℝ, (∀ w : ℂ, quadPolyC A B C D E F (c : ℂ) w = 0) → False := by
    intro c hc
    have h0 := hc 0
    have h1 := hc 1
    have hm1 := hc (-1)
    have h2 : ∀ w : ℂ, α * w ^ 2 + (β * (c : ℂ) + γ) * w +
        (starRingEnd ℂ α * (c : ℂ) ^ 2 + starRingEnd ℂ γ * (c : ℂ) + (F : ℂ)) = 0 := by
      intro w; rw [← quadPolyC_expanded]; exact hc w
    have h_const : starRingEnd ℂ α * (c : ℂ) ^ 2 + starRingEnd ℂ γ * (c : ℂ) + (F : ℂ) = 0 := by
      simpa using h2 0
    have h_p1 := h2 1
    have h_m1 := h2 (-1)
    rw [h_const] at h_p1 h_m1
    have hα0 : α = 0 := by linear_combination (h_p1 + h_m1) / 2
    have hlin0 : β * (c : ℂ) + γ = 0 := by linear_combination (h_p1 - h_m1) / 2
    have hAC : A = C := by
      have hre := congr_arg Complex.re hα0; simp [α] at hre; linarith
    have hB0 : B = 0 := by
      have him := congr_arg Complex.im hα0; simp [α] at him; linarith
    have hA0 : A ≠ 0 := by
      rcases hABC_ne with h | h | h
      · exact h
      · exact (h hB0).elim
      · rw [hAC]; exact h
    have hlin_split : β * (c : ℂ) + γ =
        ((((A + C) / 2 * c + D / 2 : ℝ) : ℂ) + ((E / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp [β, γ]; push_cast; ring
    have hD : D = -2 * A * c := by
      rw [hlin_split] at hlin0
      have hre := congr_arg Complex.re hlin0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
      rw [← hAC] at hre; linear_combination 2 * hre
    have hE0 : E = 0 := by
      rw [hlin_split] at hlin0
      have him := congr_arg Complex.im hlin0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
      linarith
    have hF : F = A * c ^ 2 := by
      have hconst_split : starRingEnd ℂ α * (c : ℂ) ^ 2 + starRingEnd ℂ γ * (c : ℂ) + (F : ℂ) =
          (((D / 2 * c + F : ℝ) : ℂ)) := by
        rw [hα0, map_zero, zero_mul, zero_add]
        dsimp [γ]; rw [hE0]; simp [map_div₀, map_ofNat]
      rw [hconst_split] at h_const
      have hre : D / 2 * c + F = 0 := by exact_mod_cast h_const
      rw [hD] at hre; linarith
    have hQ_eq : ∀ x y : ℝ, quadPoly A B C D E F x y = A * ((x - c) ^ 2 + y ^ 2) := by
      intro x y; simp only [quadPoly, hAC, hB0, hD, hE0, hF]; ring
    apply hinf
    refine (Set.finite_singleton (c, (0 : ℝ))).subset ?_
    intro ⟨x, y⟩ ⟨hQ, _⟩
    rw [hQ_eq] at hQ
    have hsq : (x - c) ^ 2 + y ^ 2 = 0 := (mul_eq_zero.mp hQ).resolve_left hA0
    have hx : x = c := by nlinarith
    have hy : y = 0 := by nlinarith
    simp [hx, hy]
  -- Bad set of x₀ values is finite
  have hQc_fin : ∀ c : ℝ, {w : ℂ | quadPolyC A B C D E F (c : ℂ) w = 0}.Finite := by
    intro c
    have hne : α ≠ 0 ∨ β * (c : ℂ) + γ ≠ 0 ∨
        starRingEnd ℂ α * (c : ℂ) ^ 2 + starRingEnd ℂ γ * (c : ℂ) + (F : ℂ) ≠ 0 := by
      by_contra h
      push_neg at h
      refine hQc_nontriv c fun w => ?_
      dsimp only [α, β, γ] at h
      rw [quadPolyC_expanded, h.2.2, h.2.1, h.1]
      ring
    refine (finite_roots_quadratic hne).subset fun w hw => ?_
    simp only [Set.mem_setOf_eq] at hw ⊢
    rwa [← quadPolyC_expanded]
  let W2 : Set ℂ := {w : ℂ | quadPolyC A B C D E F 2 w = 0}
  let Wm1 : Set ℂ := {w : ℂ | quadPolyC A B C D E F (-1) w = 0}
  have hW2_fin : W2.Finite := by simpa [W2] using hQc_fin 2
  have hWm1_fin : Wm1.Finite := by simpa [Wm1] using hQc_fin (-1)
  let Fbad : Set ℂ := ({2, -1, 1 / 2} : Set ℂ) ∪
    ((fun w : ℂ => (2 + w) / 2) '' W2) ∪
    ((fun w : ℂ => (-1 + w) / 2) '' Wm1)
  have hFbad_fin : Fbad.Finite :=
    ((Set.toFinite _).union (hW2_fin.image _)).union (hWm1_fin.image _)
  have hFbad_real_fin : {x : ℝ | (x : ℂ) ∈ Fbad}.Finite :=
    hFbad_fin.preimage Complex.ofReal_injective.injOn
  -- Pick a good base point (x₀, y₀) on Z(Q) with x₀ ≠ 1/2 and x₀ ∉ Fbad
  obtain ⟨x₀, ⟨hx₀_half, y₀, hQ₀⟩, hx₀_good⟩ := (hx_inf.sdiff hFbad_real_fin).nonempty
  have hx₀_not_bad : (x₀ : ℂ) ∉ Fbad := hx₀_good
  -- Tangent linear form at (x₀, y₀)
  let d : ℝ := 2 * A * x₀ + B * y₀ + D
  let e : ℝ := B * x₀ + 2 * C * y₀ + E
  have hQ_shift : ∀ u v : ℝ,
      quadPoly A B C D E F (x₀ + u) (y₀ + v) =
        (A * u ^ 2 + B * u * v + C * v ^ 2) + (d * u + e * v) := by
    intro u v
    simp only [quadPoly, d, e] at hQ₀ ⊢
    linear_combination hQ₀
  -- Rule out singular point (d = 0 ∧ e = 0)
  have hde_ne : d ≠ 0 ∨ e ≠ 0 := by
    by_contra hde
    push_neg at hde
    obtain ⟨x₁, ⟨_, y₁, hQ₁⟩, hx₁_ne⟩ := (hx_inf.sdiff (Set.finite_singleton x₀)).nonempty
    have hu : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx₁_ne
    refine no_line x₀ y₀ (x₁ - x₀) (y₁ - y₀) (Or.inl hu) (Or.inl hu) fun t => ?_
    have hshift := hQ_shift (t * (x₁ - x₀)) (t * (y₁ - y₀))
    have h1 := hQ_shift (x₁ - x₀) (y₁ - y₀)
    have hxy : x₀ + (x₁ - x₀) = x₁ ∧ y₀ + (y₁ - y₀) = y₁ := ⟨by ring, by ring⟩
    rw [hxy.1, hxy.2, hQ₁, hde.1, hde.2] at h1
    rw [show x₀ + t * (x₁ - x₀) = x₀ + (t * (x₁ - x₀)) by rfl,
      show y₀ + t * (y₁ - y₀) = y₀ + (t * (y₁ - y₀)) by rfl, hshift, hde.1, hde.2]
    linear_combination -t ^ 2 * h1
  -- Rule out vertical tangent line (e = 0 ∧ C = 0)
  have heC_ne : e ≠ 0 ∨ C ≠ 0 := by
    by_contra h
    push_neg at h
    refine no_line x₀ y₀ 0 1 (Or.inr one_ne_zero) (Or.inr hx₀_half) fun t => ?_
    have hshift := hQ_shift 0 t
    simp only [mul_zero, add_zero, mul_one] at hshift ⊢
    rw [hshift, h.1, h.2]; ring
  -- Rule out common complex root of p(t) = d + e*t and q(t) = A + B*t + C*t^2
  let p : ℂ → ℂ := fun t => (d : ℂ) + (e : ℂ) * t
  let q : ℂ → ℂ := fun t => (A : ℂ) + (B : ℂ) * t + (C : ℂ) * t ^ 2
  have hpq_coprime : ∀ t : ℂ, p t = 0 → q t ≠ 0 := by
    intro t hp hq
    have he_ne : e ≠ 0 := by
      intro he0
      have hd0 : d = 0 := by
        have : (d : ℂ) = 0 := by simpa [p, he0] using hp
        exact_mod_cast this
      exact hde_ne.elim (fun h => h hd0) (fun h => h he0)
    let tr : ℝ := -d / e
    have ht_eq : t = (tr : ℂ) := by
      dsimp [p] at hp
      dsimp [tr]
      have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he_ne
      push_cast; field_simp [heC]; linear_combination hp
    have hqr : A + B * tr + C * tr ^ 2 = 0 := by
      rw [ht_eq] at hq
      dsimp [q] at hq
      exact_mod_cast hq
    have hpr : d + e * tr = 0 := by
      dsimp [tr]; field_simp [he_ne]; ring
    refine no_line x₀ y₀ 1 tr (Or.inl one_ne_zero) (Or.inl one_ne_zero) fun s => ?_
    have hshift := hQ_shift s (s * tr)
    rw [show x₀ + s * 1 = x₀ + s by ring, hshift]
    linear_combination s ^ 2 * hqr + s * hpr
  -- Rational parametrization z(t), w(t)
  let z₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
  let z : ℂ → ℂ := fun t => z₀ - (1 + Complex.I * t) * p t / q t
  let w : ℂ → ℂ := fun t => starRingEnd ℂ z₀ - (1 - Complex.I * t) * p t / q t
  have hQc_param : ∀ t : ℂ, q t ≠ 0 → quadPolyC A B C D E F (z t) (w t) = 0 := by
    intro t hqt
    have hcz : starRingEnd ℂ z₀ = (x₀ : ℂ) - (y₀ : ℂ) * Complex.I := by
      dsimp [z₀]; simp [map_add, map_mul, Complex.conj_I]; ring
    let u : ℂ := -p t / q t
    let v : ℂ := -t * p t / q t
    have hx_eq : (z t + w t) / 2 = (x₀ : ℂ) + u := by
      dsimp [z, w, u]; rw [hcz]; dsimp [z₀]; field_simp [hqt]; ring
    have hy_eq : (z t - w t) / (2 * Complex.I) = (y₀ : ℂ) + v := by
      dsimp [z, w, v]; rw [hcz]; dsimp [z₀]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      field_simp [hqt, h2I]; ring
    have hQ₀C : (A : ℂ) * (x₀ : ℂ) ^ 2 + (B : ℂ) * (x₀ : ℂ) * (y₀ : ℂ) +
        (C : ℂ) * (y₀ : ℂ) ^ 2 + (D : ℂ) * (x₀ : ℂ) + (E : ℂ) * (y₀ : ℂ) + (F : ℂ) = 0 := by
      exact_mod_cast hQ₀
    dsimp only [quadPolyC]
    rw [hx_eq, hy_eq]
    have hshiftC : (A : ℂ) * ((x₀ : ℂ) + u) ^ 2 + (B : ℂ) * ((x₀ : ℂ) + u) * ((y₀ : ℂ) + v) +
        (C : ℂ) * ((y₀ : ℂ) + v) ^ 2 + (D : ℂ) * ((x₀ : ℂ) + u) + (E : ℂ) * ((y₀ : ℂ) + v) +
        (F : ℂ) =
        ((A : ℂ) * u ^ 2 + (B : ℂ) * u * v + (C : ℂ) * v ^ 2) + ((d : ℂ) * u + (e : ℂ) * v) := by
      dsimp only [d, e]; push_cast; linear_combination hQ₀C
    rw [hshiftC]
    have hv_eq : v = t * u := by dsimp [u, v]; ring
    rw [hv_eq]
    have hfac : ((A : ℂ) * u ^ 2 + (B : ℂ) * u * (t * u) + (C : ℂ) * (t * u) ^ 2) +
        ((d : ℂ) * u + (e : ℂ) * (t * u)) = u * (u * q t + p t) := by
      dsimp only [p, q]; ring
    rw [hfac]
    have hzero : u * q t + p t = 0 := by
      dsimp [u]; field_simp [hqt]; ring
    rw [hzero, mul_zero]
  -- Neither z(t) nor w(t) is constant on {q t ≠ 0}
  have hz_not_const : ∀ c : ℂ, {t : ℂ | q t ≠ 0 ∧ z t = c}.Finite := by
    intro c
    -- z t = c  <->  (z₀ - c) * q t - (1 + I * t) * p t = 0
    let a₂ : ℂ := (z₀ - c) * (C : ℂ) - Complex.I * (e : ℂ)
    let a₁ : ℂ := (z₀ - c) * (B : ℂ) - ((e : ℂ) + Complex.I * (d : ℂ))
    let a₀ : ℂ := (z₀ - c) * (A : ℂ) - (d : ℂ)
    have hpoly_ne : a₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      rcases hall with ⟨ha₂, ha₁, ha₀⟩
      have hzero : ∀ t : ℂ, (z₀ - c) * q t = (1 + Complex.I * t) * p t := by
        intro t
        dsimp [q, p, a₂, a₁, a₀] at ha₂ ha₁ ha₀ ⊢
        linear_combination t ^ 2 * ha₂ + t * ha₁ + ha₀
      have hzc_ne : z₀ - c ≠ 0 := by
        intro hzc
        have h0 := hzero 0
        have h1 := hzero 1
        rw [hzc, zero_mul] at h0 h1
        have hd0 : (d : ℂ) = 0 := by simpa [p] using h0.symm
        have he0 : (e : ℂ) = 0 := by
          have : (1 + Complex.I) * (e : ℂ) = 0 := by
            simpa [p, hd0] using h1.symm
          exact (mul_eq_zero.mp this).resolve_left (by
            intro h; have := congr_arg Complex.re h; simp at this)
        exact hde_ne.elim (fun h => h (by exact_mod_cast hd0)) (fun h => h (by exact_mod_cast he0))
      have hqi : q Complex.I = 0 := by
        have hi := hzero Complex.I
        have h1i : (1 : ℂ) + Complex.I * Complex.I = 0 := by
          rw [show Complex.I * Complex.I = Complex.I ^ 2 by ring, Complex.I_sq]; ring
        rw [h1i, zero_mul] at hi
        exact (mul_eq_zero.mp hi).resolve_left hzc_ne
      have hB0 : B = 0 := by
        have him := congr_arg Complex.im hqi
        simp [q, Complex.I_sq] at him
        exact him
      have hAC : A = C := by
        have hre := congr_arg Complex.re hqi
        simp [q, Complex.I_sq] at hre
        linarith
      have hqmi : q (-Complex.I) = 0 := by
        simp [q, hB0, hAC, Complex.I_sq]
      have hpmi : p (-Complex.I) = 0 := by
        have hmi := hzero (-Complex.I)
        rw [hqmi, mul_zero] at hmi
        have hne : (1 : ℂ) + Complex.I * (-Complex.I) ≠ 0 := by
          have : (1 : ℂ) + Complex.I * (-Complex.I) = 2 := by
            linear_combination -Complex.I_sq
          rw [this]; norm_num
        exact (mul_eq_zero.mp hmi.symm).resolve_left hne
      exact hpq_coprime (-Complex.I) hpmi hqmi
    refine (finite_roots_quadratic hpoly_ne).subset fun t ⟨hqt, hzt⟩ => ?_
    simp only [Set.mem_setOf_eq]
    have hmul : (z₀ - c) * q t = (1 + Complex.I * t) * p t := by
      dsimp [z] at hzt
      have : (1 + Complex.I * t) * p t / q t = z₀ - c := by linear_combination -hzt
      field_simp [hqt] at this
      linear_combination -this
    dsimp [a₂, a₁, a₀, q, p] at hmul ⊢
    linear_combination hmul
  have hw_not_const : ∀ c : ℂ, {t : ℂ | q t ≠ 0 ∧ w t = c}.Finite := by
    intro c
    let a₂ : ℂ := (starRingEnd ℂ z₀ - c) * (C : ℂ) + Complex.I * (e : ℂ)
    let a₁ : ℂ := (starRingEnd ℂ z₀ - c) * (B : ℂ) - ((e : ℂ) - Complex.I * (d : ℂ))
    let a₀ : ℂ := (starRingEnd ℂ z₀ - c) * (A : ℂ) - (d : ℂ)
    have hpoly_ne : a₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      rcases hall with ⟨ha₂, ha₁, ha₀⟩
      have hzero : ∀ t : ℂ, (starRingEnd ℂ z₀ - c) * q t = (1 - Complex.I * t) * p t := by
        intro t
        dsimp [q, p, a₂, a₁, a₀] at ha₂ ha₁ ha₀ ⊢
        linear_combination t ^ 2 * ha₂ + t * ha₁ + ha₀
      have hwc_ne : starRingEnd ℂ z₀ - c ≠ 0 := by
        intro hwc
        have h0 := hzero 0
        have h1 := hzero 1
        rw [hwc, zero_mul] at h0 h1
        have hd0 : (d : ℂ) = 0 := by simpa [p] using h0.symm
        have he0 : (e : ℂ) = 0 := by
          have : (1 - Complex.I) * (e : ℂ) = 0 := by
            simpa [p, hd0] using h1.symm
          exact (mul_eq_zero.mp this).resolve_left (by
            intro h; have := congr_arg Complex.re h; simp at this)
        exact hde_ne.elim (fun h => h (by exact_mod_cast hd0)) (fun h => h (by exact_mod_cast he0))
      have hqmi : q (-Complex.I) = 0 := by
        have hmi := hzero (-Complex.I)
        have h1i : (1 : ℂ) - Complex.I * (-Complex.I) = 0 := by
          linear_combination Complex.I_sq
        rw [h1i, zero_mul] at hmi
        exact (mul_eq_zero.mp hmi).resolve_left hwc_ne
      have hB0 : B = 0 := by
        have him := congr_arg Complex.im hqmi
        simp [q, Complex.I_sq] at him
        exact him
      have hAC : A = C := by
        have hre := congr_arg Complex.re hqmi
        simp [q, Complex.I_sq] at hre
        linarith
      have hqi : q Complex.I = 0 := by
        simp [q, hB0, hAC, Complex.I_sq]
      have hpi : p Complex.I = 0 := by
        have hi := hzero Complex.I
        rw [hqi, mul_zero] at hi
        have hne : (1 : ℂ) - Complex.I * Complex.I ≠ 0 := by
          have : (1 : ℂ) - Complex.I * Complex.I = 2 := by
            linear_combination -Complex.I_sq
          rw [this]; norm_num
        exact (mul_eq_zero.mp hi.symm).resolve_left hne
      exact hpq_coprime Complex.I hpi hqi
    refine (finite_roots_quadratic hpoly_ne).subset fun t ⟨hqt, hwt⟩ => ?_
    simp only [Set.mem_setOf_eq]
    have hmul : (starRingEnd ℂ z₀ - c) * q t = (1 - Complex.I * t) * p t := by
      dsimp [w] at hwt
      have : (1 - Complex.I * t) * p t / q t = starRingEnd ℂ z₀ - c := by linear_combination -hwt
      field_simp [hqt] at this
      linear_combination -this
    dsimp [a₂, a₁, a₀, q, p] at hmul ⊢
    linear_combination hmul
  -- Set S of exceptional parameters is finite
  let S : Set ℂ := {t : ℂ | q t = 0 ∨ z t = 2 ∨ z t = -1 ∨ w t = 2 ∨ w t = -1}
  have hq_fin : {t : ℂ | q t = 0}.Finite := by
    have hC : (C : ℂ) ≠ 0 ∨ (B : ℂ) ≠ 0 ∨ (A : ℂ) ≠ 0 := by
      rcases hABC_ne with h | h | h
      · right; right; exact_mod_cast h
      · right; left; exact_mod_cast h
      · left; exact_mod_cast h
    refine (finite_roots_quadratic hC).subset fun t ht => ?_
    simp only [Set.mem_setOf_eq, q] at ht ⊢
    linear_combination ht
  have hS_fin : S.Finite := by
    have hsub : S ⊆ {t : ℂ | q t = 0} ∪
        {t : ℂ | q t ≠ 0 ∧ z t = 2} ∪ {t : ℂ | q t ≠ 0 ∧ z t = -1} ∪
        {t : ℂ | q t ≠ 0 ∧ w t = 2} ∪ {t : ℂ | q t ≠ 0 ∧ w t = -1} := by
      intro t ht
      by_cases hqt : q t = 0
      · left; left; left; left; exact hqt
      · rcases ht with h | h | h | h | h
        · exact (hqt h).elim
        · left; left; left; right; exact ⟨hqt, h⟩
        · left; left; right; exact ⟨hqt, h⟩
        · left; right; exact ⟨hqt, h⟩
        · right; exact ⟨hqt, h⟩
    exact ((((hq_fin.union (hz_not_const 2)).union (hz_not_const (-1))).union
      (hw_not_const 2)).union (hw_not_const (-1))).subset hsub
  -- Analytic continuation: zetaDiff(z(t)) + zetaDiff(w(t)) = 0 for all t ∉ S
  have hz_diffAt : ∀ t : ℂ, q t ≠ 0 → DifferentiableAt ℂ z t := by
    intro t hqt
    have hp_d : DifferentiableAt ℂ p t :=
      (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
    have hq_d : DifferentiableAt ℂ q t :=
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).add
        ((differentiableAt_const _).mul (differentiableAt_id.pow 2))
    have hnum : DifferentiableAt ℂ (fun u => (1 + Complex.I * u) * p u) t :=
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).mul hp_d
    exact (differentiableAt_const z₀).sub (hnum.div hq_d hqt)
  have hw_diffAt : ∀ t : ℂ, q t ≠ 0 → DifferentiableAt ℂ w t := by
    intro t hqt
    have hp_d : DifferentiableAt ℂ p t :=
      (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
    have hq_d : DifferentiableAt ℂ q t :=
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).add
        ((differentiableAt_const _).mul (differentiableAt_id.pow 2))
    have hnum : DifferentiableAt ℂ (fun u => (1 - Complex.I * u) * p u) t :=
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).mul hp_d
    exact (differentiableAt_const _).sub (hnum.div hq_d hqt)
  have hH_ana : AnalyticOnNhd ℂ (fun t => zetaDiff (z t) + zetaDiff (w t)) Sᶜ := by
    refine DifferentiableOn.analyticOnNhd ?_ hS_fin.isClosed.isOpen_compl
    intro t ht
    have ht' : q t ≠ 0 ∧ z t ≠ 2 ∧ z t ≠ -1 ∧ w t ≠ 2 ∧ w t ≠ -1 := by
      simpa [S, not_or] using ht
    exact (((differentiableAt_zetaDiff ht'.2.1 ht'.2.2.1).comp t (hz_diffAt t ht'.1)).add
      ((differentiableAt_zetaDiff ht'.2.2.2.1 ht'.2.2.2.2).comp t
        (hw_diffAt t ht'.1))).differentiableWithinAt
  have hH_zero : ∀ t : ℂ, t ∉ S → zetaDiff (z t) + zetaDiff (w t) = 0 := by
    refine analyticOnNhd_eq_zero_of_real_zero hS_fin hH_ana fun r hr => ?_
    have hr' : q (r : ℂ) ≠ 0 ∧ z (r : ℂ) ≠ 2 ∧ z (r : ℂ) ≠ -1 ∧
        w (r : ℂ) ≠ 2 ∧ w (r : ℂ) ≠ -1 := by
      simpa [S, not_or] using hr
    have hqr_ne : A + B * r + C * r ^ 2 ≠ 0 := by
      intro h; apply hr'.1; dsimp [q]; exact_mod_cast h
    let xr : ℝ := x₀ - (d + e * r) / (A + B * r + C * r ^ 2)
    let yr : ℝ := y₀ - r * (d + e * r) / (A + B * r + C * r ^ 2)
    have hzr : z (r : ℂ) = (xr : ℂ) + (yr : ℂ) * Complex.I := by
      dsimp [z, z₀, p, q, xr, yr]
      push_cast
      have hqC : (A : ℂ) + (B : ℂ) * (r : ℂ) + (C : ℂ) * (r : ℂ) ^ 2 ≠ 0 := hr'.1
      field_simp [hqC]; ring
    have hwr : w (r : ℂ) = starRingEnd ℂ (z (r : ℂ)) := by
      dsimp [w, z, p, q]
      simp only [map_sub, map_add, map_mul, map_div₀, map_pow, map_one, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    have hQxy : quadPoly A B C D E F xr yr = 0 := by
      have h := hQc_param (r : ℂ) hr'.1
      rw [hzr, hwr, hzr] at h
      have hcz : starRingEnd ℂ ((xr : ℂ) + (yr : ℂ) * Complex.I) =
          (xr : ℂ) - (yr : ℂ) * Complex.I := by
        simp [map_add, map_mul, Complex.conj_I]; ring
      rw [hcz, quadPolyC_conj] at h
      exact_mod_cast h
    have hf0 : f (z (r : ℂ)) = 0 := by
      rw [hzr]
      exact hcontra (xr, yr) hQxy (hzr ▸ hr'.2.1) (hzr ▸ hr'.2.2.1)
    rw [hwr, ← two_mul_f_eq_add_conj hr'.2.1 hr'.2.2.1, hf0]
    simp
  -- Split into Circle (α = 0) vs Non-circle (α ≠ 0)
  by_cases hα : α = 0
  · exact circle_case_contradiction A B C d e z₀ hABC_ne hde_ne hα S hS_fin rfl hH_zero
  · -- NON-CIRCLE CONIC CASE: α ≠ 0
    -- Every solution (c, ws) of quadPolyC c ws = 0 with c ∈ {2, -1} is attained at a finite ts
    have attain : ∀ (c : ℝ), (c = 2 ∨ c = -1) → ∀ ws : ℂ,
        quadPolyC A B C D E F (c : ℂ) ws = 0 →
        ∃ ts : ℂ, q ts ≠ 0 ∧ z ts = (c : ℂ) ∧ w ts = ws := by
      intro c hc ws hQw
      have hu_ne : ((c : ℂ) + ws) / 2 - (x₀ : ℂ) ≠ 0 := by
        intro h0
        have hx_eq : (x₀ : ℂ) = ((c : ℂ) + ws) / 2 := (sub_eq_zero.mp h0).symm
        apply hx₀_not_bad
        rw [hx_eq]
        rcases hc with rfl | rfl
        · left; right; exact ⟨ws, by simpa [W2] using hQw, by simp⟩
        · right; exact ⟨ws, by simpa [Wm1] using hQw, by simp⟩
      let us : ℂ := ((c : ℂ) + ws) / 2 - (x₀ : ℂ)
      let vs : ℂ := ((c : ℂ) - ws) / (2 * Complex.I) - (y₀ : ℂ)
      let ts : ℂ := vs / us
      have hus_ne : us ≠ 0 := hu_ne
      have hQ_uv : (A : ℂ) * us ^ 2 + (B : ℂ) * us * vs + (C : ℂ) * vs ^ 2 +
          ((d : ℂ) * us + (e : ℂ) * vs) = 0 := by
        have hQ₀C : (A : ℂ) * (x₀ : ℂ) ^ 2 + (B : ℂ) * (x₀ : ℂ) * (y₀ : ℂ) +
            (C : ℂ) * (y₀ : ℂ) ^ 2 + (D : ℂ) * (x₀ : ℂ) + (E : ℂ) * (y₀ : ℂ) + (F : ℂ) = 0 := by
          exact_mod_cast hQ₀
        have hx : ((c : ℂ) + ws) / 2 = (x₀ : ℂ) + us := by dsimp [us]; ring
        have hy : ((c : ℂ) - ws) / (2 * Complex.I) = (y₀ : ℂ) + vs := by dsimp [vs]; ring
        dsimp only [quadPolyC] at hQw
        rw [hx, hy] at hQw
        dsimp only [d, e]
        push_cast
        linear_combination hQw - hQ₀C
      have hv_eq : vs = ts * us := by dsimp [ts]; field_simp [hus_ne]
      have hlin : us * q ts + p ts = 0 := by
        rw [hv_eq] at hQ_uv
        have : us * (us * q ts + p ts) = 0 := by
          dsimp [q, p]; linear_combination hQ_uv
        exact (mul_eq_zero.mp this).resolve_left hu_ne
      have hqt_ne : q ts ≠ 0 := by
        intro hq0
        have hp0 : p ts = 0 := by rw [hq0, mul_zero, zero_add] at hlin; exact hlin
        exact hpq_coprime ts hp0 hq0
      have hu_eq : us = -p ts / q ts := by
        field_simp [hqt_ne]; linear_combination hlin
      refine ⟨ts, hqt_ne, ?_, ?_⟩
      · have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        have hcw : (c : ℂ) = ((x₀ : ℂ) + us) + ((y₀ : ℂ) + vs) * Complex.I := by
          dsimp [us, vs]; field_simp [h2I]; ring
        rw [hcw, hv_eq, hu_eq]
        dsimp [z, z₀]; field_simp [hqt_ne]; ring
      · have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        have hcw : ws = ((x₀ : ℂ) + us) - ((y₀ : ℂ) + vs) * Complex.I := by
          dsimp [us, vs]; field_simp [h2I]; ring
        have hcz : starRingEnd ℂ z₀ = (x₀ : ℂ) - (y₀ : ℂ) * Complex.I := by
          dsimp [z₀]; simp [map_add, map_mul, Complex.conj_I]; ring
        rw [hcw, hv_eq, hu_eq]
        dsimp [w]; rw [hcz]; field_simp [hqt_ne]; ring
    -- Therefore every root ws of quadPolyC c ws = 0 (c ∈ {2, -1}) must lie in {2, -1}
    have hroots_pole : ∀ (c : ℝ), (c = 2 ∨ c = -1) → ∀ ws : ℂ,
        quadPolyC A B C D E F (c : ℂ) ws = 0 → ws = 2 ∨ ws = -1 := by
      intro c hc ws hQw
      rcases attain c hc ws hQw with ⟨ts, hqt, hzt, hwt⟩
      have hz_pole : z ts = 2 ∨ z ts = -1 := by
        rw [hzt]; rcases hc with rfl | rfl <;> [left; right] <;> norm_num
      have hopen : IsOpen (S \ {ts})ᶜ :=
        (hS_fin.subset Set.diff_subset).isClosed.isOpen_compl
      have hsum_ev : ∀ᶠ t in 𝓝[≠] ts, zetaDiff (z t) + zetaDiff (w t) = 0 := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with t ht ht0
        exact hH_zero t fun htS => ht ⟨htS, ht0⟩
      have hz_ne_ev : ∀ᶠ t in 𝓝[≠] ts, z t ≠ z ts := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with t ht ht0 heq
        apply ht
        refine ⟨?_, ht0⟩
        rcases hz_pole with h | h
        · right; left; exact heq.trans h
        · right; right; left; exact heq.trans h
      have := pole_of_sum_zero (hz_diffAt ts hqt).continuousAt (hw_diffAt ts hqt).continuousAt
        hz_pole hz_ne_ev hsum_ev
      rwa [hwt] at this
    -- Apply quadratic root classification at c = 2 and c = -1
    have hmonic : ∀ (c : ℝ), (c = 2 ∨ c = -1) →
        let c₁ : ℂ := (β * (c : ℂ) + γ) / α
        let c₀ : ℂ := (starRingEnd ℂ α * (c : ℂ) ^ 2 + starRingEnd ℂ γ * (c : ℂ) + (F : ℂ)) / α
        (c₁ = -4 ∧ c₀ = 4) ∨ (c₁ = -1 ∧ c₀ = -2) ∨ (c₁ = 2 ∧ c₀ = 1) := by
      intro c hc
      refine roots_in_pair_quadratic fun ws hw => hroots_pole c hc ws ?_
      rw [quadPolyC_expanded]
      have hmul := congr_arg (fun x => α * x) hw
      simp only [mul_zero] at hmul
      have hsimp : α * (ws ^ 2 + (β * (c : ℂ) + γ) / α * ws +
          (starRingEnd ℂ α * (c : ℂ) ^ 2 + starRingEnd ℂ γ * (c : ℂ) + (F : ℂ)) / α) =
          α * ws ^ 2 + (β * (c : ℂ) + γ) * ws +
          (starRingEnd ℂ α * (c : ℂ) ^ 2 + starRingEnd ℂ γ * (c : ℂ) + (F : ℂ)) := by
        field_simp [hα]
      rwa [hsimp] at hmul
    have h2_cls := hmonic 2 (Or.inl rfl)
    have hm1_cls := hmonic (-1) (Or.inr rfl)
    simp only [Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one] at h2_cls hm1_cls
    -- Helper: at any ts with q ts ≠ 0 and x(ts) ≠ x₀, we cannot have z'(ts) = 0 and w'(ts) = 0
    have hnot_both_zero : ∀ (ts dz dw : ℂ), q ts ≠ 0 →
        HasDerivAt z dz ts → HasDerivAt w dw ts →
        (z ts + w ts) / 2 ≠ (x₀ : ℂ) → (dz = 0 ∧ dw = 0) → False := by
      intro ts dz dw hqt hdz hdw hx_ne ⟨hdz0, hdw0⟩
      let r : ℂ → ℂ := fun t => p t / q t
      have hr_diff : DifferentiableAt ℂ r ts := by
        have hp_d : DifferentiableAt ℂ p ts :=
          (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
        have hq_d : DifferentiableAt ℂ q ts :=
          ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).add
            ((differentiableAt_const _).mul (differentiableAt_id.pow 2))
        exact hp_d.div hq_d hqt
      have hcz : starRingEnd ℂ z₀ = (x₀ : ℂ) - (y₀ : ℂ) * Complex.I := by
        dsimp [z₀]; simp [map_add, map_mul, Complex.conj_I]; ring
      have hsum_eq : (fun t => (z t + w t) / 2) = fun t => (x₀ : ℂ) - r t := by
        funext t; dsimp [z, w, r]; rw [hcz]; dsimp [z₀]; ring
      have hdiff_eq : (fun t => (z t - w t) / (2 * Complex.I)) = fun t => (y₀ : ℂ) - t * r t := by
        funext t; dsimp [z, w, r]; rw [hcz]; dsimp [z₀]
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        field_simp [h2I]; ring
      have h1 : HasDerivAt (fun t => (x₀ : ℂ) - r t) ((dz + dw) / 2) ts := by
        rw [← hsum_eq]; exact (hdz.add hdw).div_const 2
      have h1' : HasDerivAt (fun t => (x₀ : ℂ) - r t) (-deriv r ts) ts :=
        hr_diff.hasDerivAt.const_sub (x₀ : ℂ)
      have hdr0 : deriv r ts = 0 := by
        have := h1.unique h1'
        rw [hdz0, hdw0] at this; simp at this; exact this
      have h2 : HasDerivAt (fun t => (y₀ : ℂ) - t * r t) ((dz - dw) / (2 * Complex.I)) ts := by
        rw [← hdiff_eq]; exact (hdz.sub hdw).div_const (2 * Complex.I)
      have h2' : HasDerivAt (fun t => (y₀ : ℂ) - t * r t) (-(1 * r ts + ts * deriv r ts)) ts :=
        ((hasDerivAt_id ts).mul hr_diff.hasDerivAt).const_sub (y₀ : ℂ)
      have hr0 : r ts = 0 := by
        have := h2.unique h2'
        rw [hdz0, hdw0, hdr0] at this; simp at this; exact this
      apply hx_ne
      have := congr_fun hsum_eq ts
      rw [this, hr0, sub_zero]
    -- Subcase A: β = 0 (rectangular hyperbola)
    by_cases hβ : β = 0
    · have hγ_eq : γ = -α := by
        have hsame : (β * 2 + γ) / α = (β * (-1) + γ) / α := by simp [hβ]
        -- Therefore c₀(2) = c₀(-1) as well!
        have hc0_eq : (starRingEnd ℂ α * (2 : ℂ) ^ 2 + starRingEnd ℂ γ * 2 + (F : ℂ)) / α =
            (starRingEnd ℂ α * (-1 : ℂ) ^ 2 + starRingEnd ℂ γ * (-1) + (F : ℂ)) / α := by
          rcases h2_cls with ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩ <;>
            rcases hm1_cls with ⟨h1', h0'⟩ | ⟨h1', h0'⟩ | ⟨h1', h0'⟩
          · rw [h0, h0']
          · rw [h1, h1'] at hsame; norm_num at hsame
          · rw [h1, h1'] at hsame; norm_num at hsame
          · rw [h1, h1'] at hsame; norm_num at hsame
          · rw [h0, h0']
          · rw [h1, h1'] at hsame; norm_num at hsame
          · rw [h1, h1'] at hsame; norm_num at hsame
          · rw [h1, h1'] at hsame; norm_num at hsame
          · rw [h0, h0']
        have hdiff : 3 * (starRingEnd ℂ α + starRingEnd ℂ γ) = 0 := by
          have := congr_arg (fun x => α * x) hc0_eq
          field_simp [hα] at this
          linear_combination this
        have hcg : starRingEnd ℂ γ = -starRingEnd ℂ α := by
          have : starRingEnd ℂ α + starRingEnd ℂ γ = 0 :=
            (mul_eq_zero.mp hdiff).resolve_left (by norm_num)
          exact eq_neg_of_add_eq_zero_right this
        have := congr_arg (starRingEnd ℂ) hcg
        simpa [map_neg] using this
      have hF_eq : (F : ℂ) = -2 * (α + starRingEnd ℂ α) := by
        have hval : (β * 2 + γ) / α = -1 := by
          rw [hβ, hγ_eq]; field_simp [hα]; ring
        have hc0 : (starRingEnd ℂ α * (2 : ℂ) ^ 2 + starRingEnd ℂ γ * 2 + (F : ℂ)) / α = -2 := by
          rcases h2_cls with ⟨h1, _⟩ | ⟨_, h0⟩ | ⟨h1, _⟩
          · rw [hval] at h1; norm_num at h1
          · exact h0
          · rw [hval] at h1; norm_num at h1
        have hcg : starRingEnd ℂ γ = -starRingEnd ℂ α := by rw [hγ_eq, map_neg]
        rw [hcg] at hc0
        field_simp [hα] at hc0
        linear_combination hc0
      have hQc_hyp : ∀ z' w' : ℂ, quadPolyC A B C D E F z' w' =
          α * (w' ^ 2 - w' - 2) + starRingEnd ℂ α * (z' ^ 2 - z' - 2) := by
        intro z' w'
        have e := quadPolyC_expanded A B C D E F z' w'
        dsimp only at e
        rw [e]
        change α * w' ^ 2 + (β * z' + γ) * w' +
            (starRingEnd ℂ α * z' ^ 2 + starRingEnd ℂ γ * z' + (F : ℂ)) = _
        rw [hβ, hγ_eq, hF_eq]
        have hcg : starRingEnd ℂ (-α) = -starRingEnd ℂ α := map_neg _ _
        rw [hcg]; ring
      -- Helper: differentiate quadPolyC(z t, w t) = 0 at ts
      have hderiv_rel : ∀ (ts dz dw : ℂ), q ts ≠ 0 →
          HasDerivAt z dz ts → HasDerivAt w dw ts →
          α * (2 * w ts - 1) * dw + starRingEnd ℂ α * (2 * z ts - 1) * dz = 0 := by
        intro ts dz dw hqt hdz hdw
        have hq_cont : ContinuousAt q ts :=
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
            (continuousAt_const.mul (continuousAt_id.pow 2)))
        have hzero_ev : (fun t => α * (w t ^ 2 - w t - 2) +
            starRingEnd ℂ α * (z t ^ 2 - z t - 2)) =ᶠ[𝓝 ts] fun _ => (0 : ℂ) := by
          filter_upwards [hq_cont.eventually_ne hqt] with t ht
          rw [← hQc_hyp, hQc_param t ht]
        have hd_lhs : HasDerivAt (fun t => α * (w t ^ 2 - w t - 2) +
            starRingEnd ℂ α * (z t ^ 2 - z t - 2))
            (α * (2 * w ts ^ (2 - 1) * dw - dw - 0) +
              starRingEnd ℂ α * (2 * z ts ^ (2 - 1) * dz - dz - 0)) ts := by
          have hdw2 := ((hdw.pow 2).sub hdw).sub (hasDerivAt_const ts (2 : ℂ))
          have hdz2 := ((hdz.pow 2).sub hdz).sub (hasDerivAt_const ts (2 : ℂ))
          exact (hdw2.const_mul α).add (hdz2.const_mul (starRingEnd ℂ α))
        have hd0 : HasDerivAt (fun t => α * (w t ^ 2 - w t - 2) +
            starRingEnd ℂ α * (z t ^ 2 - z t - 2)) 0 ts :=
          (hasDerivAt_const ts (0 : ℂ)).congr_of_eventuallyEq hzero_ev
        have heq := hd_lhs.unique hd0
        simpa [pow_one] using (by linear_combination heq :
          α * (2 * w ts - 1) * dw + starRingEnd ℂ α * (2 * z ts - 1) * dz = 0)
      have hcα : starRingEnd ℂ α ≠ 0 := by
        intro h; apply hα; have := congr_arg (starRingEnd ℂ) h; simpa using this
      -- Step 1: at (z, w) = (2, 2), get α = conj α
      have hQ22 : quadPolyC A B C D E F 2 2 = 0 := by rw [hQc_hyp]; ring
      rcases attain 2 (Or.inl rfl) 2 (by simpa using hQ22) with ⟨t₁, hqt₁, hzt₁, hwt₁⟩
      simp only [Complex.ofReal_ofNat] at hzt₁
      have hdz₁ := (hz_diffAt t₁ hqt₁).hasDerivAt
      have hdw₁ := (hw_diffAt t₁ hqt₁).hasDerivAt
      have hrel₁ := hderiv_rel t₁ (deriv z t₁) (deriv w t₁) hqt₁ hdz₁ hdw₁
      rw [hzt₁, hwt₁] at hrel₁
      have hrel₁' : α * deriv w t₁ + starRingEnd ℂ α * deriv z t₁ = 0 := by
        have : (3 : ℂ) * (α * deriv w t₁ + starRingEnd ℂ α * deriv z t₁) = 0 := by
          linear_combination hrel₁
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hx₁_ne : (z t₁ + w t₁) / 2 ≠ (x₀ : ℂ) := by
        rw [hzt₁, hwt₁]
        intro h; apply hx₀_not_bad
        have : (x₀ : ℂ) = 2 := by linear_combination -h
        rw [this]; left; left; left; rfl
      have hdz₁_ne : deriv z t₁ ≠ 0 := by
        intro h0
        have hw0 : deriv w t₁ = 0 := by
          rw [h0, mul_zero, add_zero] at hrel₁'
          exact (mul_eq_zero.mp hrel₁').resolve_left hα
        exact hnot_both_zero t₁ _ _ hqt₁ hdz₁ hdw₁ hx₁_ne ⟨h0, hw0⟩
      have hdw₁_ne : deriv w t₁ ≠ 0 := by
        intro h0
        have hz0 : deriv z t₁ = 0 := by
          rw [h0, mul_zero, zero_add] at hrel₁'
          exact (mul_eq_zero.mp hrel₁').resolve_left hcα
        exact hnot_both_zero t₁ _ _ hqt₁ hdz₁ hdw₁ hx₁_ne ⟨hz0, h0⟩
      have hsum_ev₁ : ∀ᶠ t in 𝓝[≠] t₁, zetaDiff (z t) + zetaDiff (w t) = 0 := by
        have hopen : IsOpen (S \ {t₁})ᶜ :=
          (hS_fin.subset Set.sdiff_subset).isClosed.isOpen_compl
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with t ht ht0
        exact hH_zero t fun htS => ht ⟨htS, ht0⟩
      have hsum_d₁ : deriv z t₁ + deriv w t₁ = 0 :=
        deriv_sum_zero_of_simple_pole hdz₁ hdw₁ hdz₁_ne hdw₁_ne
          (Or.inl hzt₁) (Or.inl hwt₁) hsum_ev₁
      have hα_real : starRingEnd ℂ α = α := by
        have : (starRingEnd ℂ α - α) * deriv z t₁ = 0 := by
          linear_combination hrel₁' - α * hsum_d₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdz₁_ne)
      -- Step 2: at (z, w) = (2, -1), get contradiction
      have hQ2m1 : quadPolyC A B C D E F 2 (-1) = 0 := by rw [hQc_hyp]; ring
      rcases attain 2 (Or.inl rfl) (-1) (by simpa using hQ2m1) with ⟨t₂, hqt₂, hzt₂, hwt₂⟩
      simp only [Complex.ofReal_ofNat] at hzt₂
      have hdz₂ := (hz_diffAt t₂ hqt₂).hasDerivAt
      have hdw₂ := (hw_diffAt t₂ hqt₂).hasDerivAt
      have hrel₂ := hderiv_rel t₂ (deriv z t₂) (deriv w t₂) hqt₂ hdz₂ hdw₂
      rw [hzt₂, hwt₂, hα_real] at hrel₂
      have hrel₂' : deriv z t₂ = deriv w t₂ := by
        have : 3 * α * (deriv z t₂ - deriv w t₂) = 0 := by linear_combination hrel₂
        have h3α : 3 * α ≠ 0 := mul_ne_zero (by norm_num) hα
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h3α)
      have hx₂_ne : (z t₂ + w t₂) / 2 ≠ (x₀ : ℂ) := by
        rw [hzt₂, hwt₂]
        intro h; apply hx₀_not_bad
        have : (x₀ : ℂ) = 1 / 2 := by linear_combination -h
        rw [this]; left; left; right; right; rfl
      have hdz₂_ne : deriv z t₂ ≠ 0 := by
        intro h0
        have hw0 : deriv w t₂ = 0 := by rw [← hrel₂', h0]
        exact hnot_both_zero t₂ _ _ hqt₂ hdz₂ hdw₂ hx₂_ne ⟨h0, hw0⟩
      have hdw₂_ne : deriv w t₂ ≠ 0 := by rw [← hrel₂']; exact hdz₂_ne
      have hsum_ev₂ : ∀ᶠ t in 𝓝[≠] t₂, zetaDiff (z t) + zetaDiff (w t) = 0 := by
        have hopen : IsOpen (S \ {t₂})ᶜ :=
          (hS_fin.subset Set.sdiff_subset).isClosed.isOpen_compl
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with t ht ht0
        exact hH_zero t fun htS => ht ⟨htS, ht0⟩
      have hsum_d₂ : deriv z t₂ + deriv w t₂ = 0 :=
        deriv_sum_zero_of_simple_pole hdz₂ hdw₂ hdz₂_ne hdw₂_ne
          (Or.inl hzt₂) (Or.inr hwt₂) hsum_ev₂
      rw [← hrel₂'] at hsum_d₂
      have : 2 * deriv z t₂ = 0 := by linear_combination hsum_d₂
      exact hdz₂_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
    · -- Subcase B: β ≠ 0
      rcases noncircle_beta_ne_zero A B C D E F hinf no_line hABC_ne hα hβ h2_cls hm1_cls with hhyp1 | hhyp2
      · -- Hyperbola 1: α * (w^2 + z*w + z^2 - 3*w - 3*z) = 0, check (z, w) = (2, -1)
        have hQ2m1 : quadPolyC A B C D E F 2 (-1) = 0 := by rw [hhyp1]; ring
        rcases attain 2 (Or.inl rfl) (-1) (by simpa using hQ2m1) with ⟨ts, hqt, hzt, hwt⟩
        simp only [Complex.ofReal_ofNat] at hzt
        have hdz := (hz_diffAt ts hqt).hasDerivAt
        have hdw := (hw_diffAt ts hqt).hasDerivAt
        have hq_cont : ContinuousAt q ts :=
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
            (continuousAt_const.mul (continuousAt_id.pow 2)))
        have hzero_ev : (fun t => w t ^ 2 + z t * w t + z t ^ 2 - 3 * w t - 3 * z t) =ᶠ[𝓝 ts]
            fun _ => (0 : ℂ) := by
          filter_upwards [hq_cont.eventually_ne hqt] with t ht
          have h := hQc_param t ht
          rw [hhyp1] at h
          exact (mul_eq_zero.mp h).resolve_left hα
        have hd_lhs : HasDerivAt (fun t => w t ^ 2 + z t * w t + z t ^ 2 - 3 * w t - 3 * z t)
            (2 * w ts ^ (2 - 1) * deriv w ts + (deriv z ts * w ts + z ts * deriv w ts) +
              2 * z ts ^ (2 - 1) * deriv z ts - 3 * deriv w ts - 3 * deriv z ts) ts :=
          ((((hdw.pow 2).add (hdz.mul hdw)).add (hdz.pow 2)).sub (hdw.const_mul 3)).sub
            (hdz.const_mul 3)
        have hd0 : HasDerivAt (fun t => w t ^ 2 + z t * w t + z t ^ 2 - 3 * w t - 3 * z t) 0 ts :=
          (hasDerivAt_const ts (0 : ℂ)).congr_of_eventuallyEq hzero_ev
        have hrel := hd_lhs.unique hd0
        rw [hzt, hwt] at hrel
        have hdw0 : deriv w ts = 0 := by
          have : (-3 : ℂ) * deriv w ts = 0 := by simpa [pow_one] using (by linear_combination hrel : (-3 : ℂ) * deriv w ts = 0)
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        have hx_ne : (z ts + w ts) / 2 ≠ (x₀ : ℂ) := by
          rw [hzt, hwt]; intro h; apply hx₀_not_bad
          have : (x₀ : ℂ) = 1 / 2 := by linear_combination -h
          rw [this]; left; left; right; right; rfl
        have hdz_ne : deriv z ts ≠ 0 := fun h0 =>
          hnot_both_zero ts _ _ hqt hdz hdw hx_ne ⟨h0, hdw0⟩
        have hopen : IsOpen (S \ {ts})ᶜ := (hS_fin.subset Set.sdiff_subset).isClosed.isOpen_compl
        have hsum_ev : ∀ᶠ t in 𝓝[≠] ts, zetaDiff (z t) + zetaDiff (w t) = 0 := by
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with t ht ht0
          exact hH_zero t fun htS => ht ⟨htS, ht0⟩
        have hw_ne : ∀ᶠ t in 𝓝[≠] ts, w t ≠ w ts := by
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with t ht ht0 heq
          apply ht; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (heq.trans hwt)))), ht0⟩
        exact pole_order_mismatch_contradiction hdz (hdw0 ▸ hdw) hdz_ne (Or.inl hzt) (Or.inr hwt) hw_ne hsum_ev
      · -- Hyperbola 2: α * (w^2 + z*w + z^2 - 3) = 0, check (z, w) = (-1, 2)
        have hQm12 : quadPolyC A B C D E F (-1) 2 = 0 := by rw [hhyp2]; ring
        rcases attain (-1) (Or.inr rfl) 2 (by simpa using hQm12) with ⟨ts, hqt, hzt, hwt⟩
        simp only [Complex.ofReal_neg, Complex.ofReal_one] at hzt
        have hdz := (hz_diffAt ts hqt).hasDerivAt
        have hdw := (hw_diffAt ts hqt).hasDerivAt
        have hq_cont : ContinuousAt q ts :=
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
            (continuousAt_const.mul (continuousAt_id.pow 2)))
        have hzero_ev : (fun t => w t ^ 2 + z t * w t + z t ^ 2 - 3) =ᶠ[𝓝 ts]
            fun _ => (0 : ℂ) := by
          filter_upwards [hq_cont.eventually_ne hqt] with t ht
          have h := hQc_param t ht
          rw [hhyp2] at h
          exact (mul_eq_zero.mp h).resolve_left hα
        have hd_lhs : HasDerivAt (fun t => w t ^ 2 + z t * w t + z t ^ 2 - 3)
            (2 * w ts ^ (2 - 1) * deriv w ts + (deriv z ts * w ts + z ts * deriv w ts) +
              2 * z ts ^ (2 - 1) * deriv z ts - 0) ts :=
          (((hdw.pow 2).add (hdz.mul hdw)).add (hdz.pow 2)).sub (hasDerivAt_const ts (3 : ℂ))
        have hd0 : HasDerivAt (fun t => w t ^ 2 + z t * w t + z t ^ 2 - 3) 0 ts :=
          (hasDerivAt_const ts (0 : ℂ)).congr_of_eventuallyEq hzero_ev
        have hrel := hd_lhs.unique hd0
        rw [hzt, hwt] at hrel
        have hdw0 : deriv w ts = 0 := by
          have : (3 : ℂ) * deriv w ts = 0 := by simpa [pow_one] using (by linear_combination hrel : (3 : ℂ) * deriv w ts = 0)
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        have hx_ne : (z ts + w ts) / 2 ≠ (x₀ : ℂ) := by
          rw [hzt, hwt]; intro h; apply hx₀_not_bad
          have : (x₀ : ℂ) = 1 / 2 := by linear_combination -h
          rw [this]; left; left; right; right; rfl
        have hdz_ne : deriv z ts ≠ 0 := fun h0 =>
          hnot_both_zero ts _ _ hqt hdz hdw hx_ne ⟨h0, hdw0⟩
        have hopen : IsOpen (S \ {ts})ᶜ := (hS_fin.subset Set.sdiff_subset).isClosed.isOpen_compl
        have hsum_ev : ∀ᶠ t in 𝓝[≠] ts, zetaDiff (z t) + zetaDiff (w t) = 0 := by
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with t ht ht0
          exact hH_zero t fun htS => ht ⟨htS, ht0⟩
        have hw_ne : ∀ᶠ t in 𝓝[≠] ts, w t ≠ w ts := by
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin] with t ht ht0 heq
          apply ht; exact ⟨Or.inr (Or.inr (Or.inr (Or.inl (heq.trans hwt)))), ht0⟩
        exact pole_order_mismatch_contradiction hdz (hdw0 ▸ hdw) hdz_ne (Or.inr hzt) (Or.inl hwt) hw_ne hsum_ev

theorem main_proof :
    (∀ s : ℂ, f (1 - s) = -f s) ∧
    (∀ s : ℂ, f (starRingEnd ℂ s) = f s) ∧
    (∀ y : ℝ, f ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) = 0) ∧
    (∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      ∀ s : ℂ, s ≠ 2 → s ≠ -1 →
        zetaDiff s = 2 / (s - 2) + 2 / (s + 1) + h s) ∧
    (∀ s : ℂ, s ≠ 2 → s ≠ -1 →
      ((2 / (s - 2) + 2 / (s + 1) : ℂ).re = 0 ↔
        s.re = 1 / 2 ∨ (s.re - 1 / 2) ^ 2 + s.im ^ 2 = 9 / 4)) ∧
    (∀ A B C D E F : ℝ,
      Set.Infinite {p : ℝ × ℝ | quadPoly A B C D E F p.1 p.2 = 0 ∧ p.1 ≠ 1 / 2} →
      ∃ p : ℝ × ℝ,
        quadPoly A B C D E F p.1 p.2 = 0 ∧
        (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ 2 ∧
        (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ -1 ∧
        f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ≠ 0) :=
  ⟨f_one_sub, f_conj, f_half_line, exists_entire_sub_polar, polar_re_eq_zero_iff,
    no_degree_two_curve⟩

end OMA_mo_196581_Proof

theorem OMA.solution : type_of% @OMA.S_mo_196581.main :=
  OMA_mo_196581_Proof.main_proof
