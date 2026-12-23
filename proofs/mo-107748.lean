import OMAStatements.S_mo_107748
import Mathlib

/-!
Source: https://mathoverflow.net/questions/107748
Credit: @kent234535
-/

namespace OMA.P_mo_107748

open OMA.S_mo_107748

section Helpers

open Filter Topology

private lemma mem_closure_of_val_mem_closure {Ambient : Type*} [TopologicalSpace Ambient]
    {S : Set Ambient} {Ω : Set S} {z : S} (hz : z.1 ∈ closure (Subtype.val '' Ω)) :
    z ∈ closure Ω := by
  rw [mem_closure_iff]
  intro U hU hzU
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  rcases mem_closure_iff.mp hz V hV hzU with ⟨_, hxV, w, hwΩ, rfl⟩
  exact ⟨w, hxV, hwΩ⟩

private lemma closure_defining_nonpos {Ambient M : Type*} [TopologicalSpace Ambient]
    [TopologicalSpace M] (val : M → Ambient) (hval_cont : Continuous val)
    {Ω : Set M} {U : Set Ambient} (hU : IsOpen U) {g : Ambient → ℝ}
    (hg : ContinuousOn g U) (hdef : ∀ y : M, val y ∈ U → (y ∈ Ω ↔ g (val y) < 0))
    {y : M} (hy : y ∈ closure Ω) (hyU : val y ∈ U) :
    g (val y) ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have h_ev : ∀ᶠ z in 𝓝 (val y), z ∈ U ∧ 0 < g z :=
    Filter.Eventually.and (hU.mem_nhds hyU)
      ((hg.continuousAt (hU.mem_nhds hyU)).eventually (Ioi_mem_nhds hlt))
  have h_evM : ∀ᶠ z in 𝓝 y, val z ∈ U ∧ 0 < g (val z) :=
    hval_cont.continuousAt.tendsto.eventually h_ev
  rcases ((mem_closure_iff_frequently.mp hy).and_eventually h_evM).exists with
    ⟨z, hzΩ, hzU, hgz⟩
  have hlt0 : g (val z) < 0 := (hdef z hzU).mp hzΩ
  linarith

private lemma nonneg_fderiv_of_path {Ambient M : Type*} [NormedAddCommGroup Ambient]
    [NormedSpace ℝ Ambient] [TopologicalSpace M]
    (val : M → Ambient) (hval_cont : Continuous val)
    {Ω : Set M} {U : Set Ambient} (hU : IsOpen U) {g : Ambient → ℝ}
    (hg_cd : ContDiffOn ℝ ⊤ g U) (hdef : ∀ y : M, val y ∈ U → (y ∈ Ω ↔ g (val y) < 0))
    {q : M} (hqU : val q ∈ U) (hgq : g (val q) = 0)
    (γ : ℝ → Ambient) (v : Ambient)
    (hγ1 : γ 1 = val q) (hγ_deriv : HasDerivAt γ v 1)
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ y : M, val y = γ t ∧ y ∈ closure Ω) :
    0 ≤ fderiv ℝ g (val q) v := by
  have hg_cont : ContinuousOn g U := hg_cd.continuousOn
  have hg_diff : DifferentiableAt ℝ g (val q) :=
    (hg_cd.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hqU)
  have hfd1 : HasFDerivAt g (fderiv ℝ g (val q)) (γ 1) := by
    simpa [hγ1] using hg_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t => g (γ t)) (fderiv ℝ g (val q) v) 1 :=
    hfd1.comp_hasDerivAt 1 hγ_deriv
  have htend : Tendsto (slope (fun t => g (γ t)) 1) (𝓝[<] 1) (𝓝 (fderiv ℝ g (val q) v)) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 1 (fun _ ht => ne_of_lt ht))
  have hγ_cont : ContinuousAt γ 1 := hγ_deriv.continuousAt
  have hγU : ∀ᶠ t in 𝓝 (1 : ℝ), γ t ∈ U :=
    hγ_cont.tendsto.eventually (by simpa [hγ1] using hU.mem_nhds hqU)
  have h_pos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have h_U_lt : ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ U := nhdsWithin_le_nhds hγU
  have h_lt1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  have h_nonneg : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 ≤ slope (fun s => g (γ s)) 1 t := by
    filter_upwards [h_pos, h_U_lt, h_lt1] with t ht0 htU ht1
    rcases hγ_mem t ⟨ht0.le, ht1.le⟩ with ⟨y, hy_eq, hy_cl⟩
    have hyU : val y ∈ U := by simpa [hy_eq] using htU
    have hg_le : g (γ t) ≤ 0 := by
      simpa [hy_eq] using closure_defining_nonpos val hval_cont hU hg_cont hdef hy_cl hyU
    rw [slope_def_field, hγ1, hgq, sub_zero]
    exact div_nonneg_of_nonpos hg_le (sub_neg.mpr ht1).le
  exact ge_of_tendsto htend h_nonneg

private lemma euclidean_case (n : ℕ) : EuclideanStarShapedCase n := by
  intro p Ω ν hΩ_open _ hpΩ hstar hfront q hq_fr
  rcases hfront q hq_fr with ⟨_, U, g, c, hU, hqU, hg_cd, hgq, hdef, hc, hgrad⟩
  have hq_not_mem : q ∉ Ω := fun hq => hq_fr.2 (hΩ_open.interior_eq.symm ▸ hq)
  have hqp : q ≠ p := fun h => hq_not_mem (h ▸ hpΩ)
  have hnorm_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ y : Euc n, y = geodesicR p q t ∧ y ∈ closure Ω := by
    intro t ht
    refine ⟨geodesicR p q t, rfl, ?_⟩
    have hcont : Continuous (fun y : Euc n => geodesicR p y t) :=
      continuous_const.add (continuous_id.const_smul t)
    have htend : Tendsto (fun y : Euc n => geodesicR p y t) (𝓝[Ω] q) (𝓝 (geodesicR p q t)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    haveI : (𝓝[Ω] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hq_fr.1
    have h_ev : ∀ᶠ y : Euc n in 𝓝[Ω] q, geodesicR p y t ∈ closure Ω := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact subset_closure (hstar y hy t ht)
    exact isClosed_closure.mem_of_tendsto htend h_ev
  have hderiv : HasDerivAt (geodesicR p q) (q - p) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - t) • p) ((-1 : ℝ) • p) 1 := by
      simpa using ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).smul_const p
    have h2 : HasDerivAt (fun t : ℝ => t • q) ((1 : ℝ) • q) 1 :=
      (hasDerivAt_id 1).smul_const q
    exact (h1.fun_add h2).congr_deriv (by
      rw [neg_one_smul, one_smul, add_comm, sub_eq_add_neg])
  have hf_nonneg : 0 ≤ fderiv ℝ g q (q - p) :=
    nonneg_fderiv_of_path id continuous_id hU hg_cd hdef hqU hgq
      (geodesicR p q) (q - p) (by simp [geodesicR]) hderiv hγ_mem
  have hinner : @inner ℝ (Euc n) _ (radialR p q) (ν q) =
      (1 / ‖q - p‖) * (c * fderiv ℝ g q (q - p)) := by
    rw [radialR, real_inner_smul_left, real_inner_comm, hgrad (q - p)]
  rw [hinner]
  exact mul_nonneg (one_div_nonneg.mpr hnorm_pos.le) (mul_nonneg hc.le hf_nonneg)

private lemma sphere_case (n : ℕ) : SphereStarShapedCase n := by
  intro p Ω ν hΩ_open _ hpΩ _ hstar hfront q hq_fr hq_ne_neg
  rcases hfront q hq_fr with ⟨_, _, U, g, c, hU, hqU, hg_cd, hgq, hdef, hc, hgrad⟩
  have hq_not_mem : q ∉ Ω := fun hq => hq_fr.2 (hΩ_open.interior_eq.symm ▸ hq)
  have hqp : q.1 ≠ p.1 := fun h => hq_not_mem (Subtype.ext h ▸ hpΩ)
  have hp_norm : ‖p.1‖ = 1 := p.2
  have hq_norm : ‖q.1‖ = 1 := q.2
  set a : ℝ := @inner ℝ (Euc (n + 1)) _ p.1 q.1
  have ha_le : a ≤ 1 := by
    have := abs_real_inner_le_norm p.1 q.1
    rw [hp_norm, hq_norm, mul_one] at this
    exact (abs_le.mp this).2
  have ha_ge : -1 ≤ a := by
    have := abs_real_inner_le_norm p.1 q.1
    rw [hp_norm, hq_norm, mul_one] at this
    exact (abs_le.mp this).1
  have ha_lt : a < 1 := by
    refine lt_of_le_of_ne ha_le fun heq => hqp.symm ?_
    dsimp [a] at heq
    have hsq : ‖p.1 - q.1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hp_norm, hq_norm, heq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have ha_gt : -1 < a := by
    refine lt_of_le_of_ne ha_ge fun heq => hq_ne_neg ?_
    dsimp [a] at heq
    have hsq : ‖q.1 + p.1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hq_norm, hp_norm, real_inner_comm, ← heq]; ring
    have hzero : q.1 + p.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact eq_neg_of_add_eq_zero_left hzero
  set θ : ℝ := Real.arccos a
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr ha_lt
  have hθ_lt_pi : θ < Real.pi := Real.arccos_lt_pi.mpr ha_gt
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcosθ : Real.cos θ = a := Real.cos_arccos ha_ge ha_le
  let γ : ℝ → Euc (n + 1) := fun t =>
    (Real.sin ((1 - t) * θ) / Real.sin θ) • p.1 + (Real.sin (t * θ) / Real.sin θ) • q.1
  have hγ_sphere : ∀ t, γ t ∈ SphereModel n := by
    intro t
    rw [SphereModel, Set.mem_setOf_eq]
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      dsimp [γ]
      rw [norm_add_sq_real, norm_smul, norm_smul, hp_norm, hq_norm,
        real_inner_smul_left, real_inner_smul_right]
      have hsub : Real.sin ((1 - t) * θ) =
          Real.sin θ * Real.cos (t * θ) - Real.cos θ * Real.sin (t * θ) := by
        have := Real.sin_sub θ (t * θ)
        rwa [show θ - t * θ = (1 - t) * θ by ring] at this
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have ha_eq : @inner ℝ (Euc (n + 1)) _ p.1 q.1 = Real.cos θ := hcosθ.symm
      rw [ha_eq, hsub]
      simp only [Real.norm_eq_abs, sq_abs, mul_one]
      have hsin_ne : Real.sin θ ≠ 0 := hsinθ_pos.ne'
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq (t * θ), hsc]
    nlinarith [norm_nonneg (γ t)]
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ y : SphereModel n, y.1 = γ t ∧ y ∈ closure Ω := by
    intro t ht
    refine ⟨⟨γ t, hγ_sphere t⟩, rfl, mem_closure_of_val_mem_closure ?_⟩
    let φ : SphereModel n → Euc (n + 1) := fun y =>
      let θy := Real.arccos (@inner ℝ (Euc (n + 1)) _ p.1 y.1)
      (Real.sin ((1 - t) * θy) / Real.sin θy) • p.1 +
        (Real.sin (t * θy) / Real.sin θy) • y.1
    have hφ_cont : ContinuousAt φ q := by
      have h_in : ContinuousAt (fun y : SphereModel n => @inner ℝ (Euc (n + 1)) _ p.1 y.1) q :=
        (continuous_const.inner continuous_subtype_val).continuousAt
      have hθy : ContinuousAt (fun y : SphereModel n =>
          Real.arccos (@inner ℝ (Euc (n + 1)) _ p.1 y.1)) q :=
        Real.continuous_arccos.continuousAt.comp h_in
      have hsin_ne : Real.sin (Real.arccos (@inner ℝ (Euc (n + 1)) _ p.1 q.1)) ≠ 0 :=
        hsinθ_pos.ne'
      exact (((Real.continuous_sin.continuousAt.comp
          (continuousAt_const.mul hθy)).div (Real.continuous_sin.continuousAt.comp hθy)
          hsin_ne).smul continuousAt_const).add
        (((Real.continuous_sin.continuousAt.comp
          (continuousAt_const.mul hθy)).div (Real.continuous_sin.continuousAt.comp hθy)
          hsin_ne).smul continuous_subtype_val.continuousAt)
    have hne_ev : ∀ᶠ y : SphereModel n in 𝓝[Ω] q, y.1 ≠ p.1 := by
      have ho : IsOpen {y : SphereModel n | y.1 ≠ p.1} :=
        isOpen_ne.preimage continuous_subtype_val
      exact nhdsWithin_le_nhds (ho.mem_nhds hqp)
    have h_geod_ev : (fun y : SphereModel n => φ y) =ᶠ[𝓝[Ω] q]
        (fun y => geodesicS p y t) := by
      filter_upwards [hne_ev] with y hy
      simp [geodesicS, Ne.symm hy, φ]
    have htend_φ : Tendsto φ (𝓝[Ω] q) (𝓝 (γ t)) :=
      hφ_cont.tendsto.mono_left nhdsWithin_le_nhds
    have htend_geod : Tendsto (fun y : SphereModel n => geodesicS p y t) (𝓝[Ω] q) (𝓝 (γ t)) :=
      htend_φ.congr' h_geod_ev
    have h_ev_cl : ∀ᶠ y : SphereModel n in 𝓝[Ω] q,
        geodesicS p y t ∈ closure (Subtype.val '' Ω) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact subset_closure (hstar y hy t ht)
    haveI : (𝓝[Ω] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hq_fr.1
    exact isClosed_closure.mem_of_tendsto htend_geod h_ev_cl
  let v : Euc (n + 1) := a • q.1 - p.1
  have hv_tan : @inner ℝ (Euc (n + 1)) _ q.1 v = 0 := by
    dsimp [v]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hq_norm,
      real_inner_comm]
    ring
  have hv_norm_sq : ‖v‖ ^ 2 = 1 - a ^ 2 := by
    dsimp [v]
    rw [norm_sub_sq_real, norm_smul, hq_norm, hp_norm, real_inner_smul_left, real_inner_comm]
    simp only [Real.norm_eq_abs, sq_abs, mul_one]
    ring
  have hv_pos : 0 < ‖v‖ := by
    nlinarith [norm_nonneg v, show 0 < 1 - a ^ 2 by nlinarith]
  have hderiv : HasDerivAt γ ((θ / Real.sin θ) • v) 1 := by
    have hd1 : HasDerivAt (fun t : ℝ => Real.sin ((1 - t) * θ) / Real.sin θ)
        ((-θ) / Real.sin θ) 1 := by
      have harg : HasDerivAt (fun t : ℝ => (1 - t) * θ) (-θ) 1 := by
        simpa using ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).mul_const θ
      have hsin : HasDerivAt (fun t : ℝ => Real.sin ((1 - t) * θ))
          (Real.cos ((1 - 1) * θ) * (-θ)) 1 := harg.sin
      rw [sub_self, zero_mul, Real.cos_zero, one_mul] at hsin
      exact hsin.div_const (Real.sin θ)
    have hd2 : HasDerivAt (fun t : ℝ => Real.sin (t * θ) / Real.sin θ)
        ((a * θ) / Real.sin θ) 1 := by
      have harg : HasDerivAt (fun t : ℝ => t * θ) θ 1 := by
        simpa using (hasDerivAt_id 1).mul_const θ
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * θ))
          (Real.cos (1 * θ) * θ) 1 := harg.sin
      rw [one_mul, hcosθ] at hsin
      exact hsin.div_const (Real.sin θ)
    refine ((hd1.smul_const p.1).fun_add (hd2.smul_const q.1)).congr_deriv ?_
    dsimp [v]
    have h1 : -θ / Real.sin θ = -(θ / Real.sin θ) := by ring
    have h2 : a * θ / Real.sin θ = (θ / Real.sin θ) * a := by ring
    rw [h1, h2, neg_smul, ← smul_smul, add_comm (-((θ / Real.sin θ) • p.1)),
      ← sub_eq_add_neg, ← smul_sub]
  have hγ1 : γ 1 = q.1 := by
    dsimp [γ]
    simp [hsinθ_pos.ne']
  have hf_nonneg : 0 ≤ fderiv ℝ g q.1 ((θ / Real.sin θ) • v) :=
    nonneg_fderiv_of_path Subtype.val continuous_subtype_val hU hg_cd hdef hqU hgq
      γ ((θ / Real.sin θ) • v) hγ1 hderiv hγ_mem
  have hf_v : 0 ≤ fderiv ℝ g q.1 v := by
    rw [map_smul, smul_eq_mul] at hf_nonneg
    exact nonneg_of_mul_nonneg_right hf_nonneg (div_pos hθ_pos hsinθ_pos)
  have hinner : @inner ℝ (Euc (n + 1)) _ (radialS p q) (ν q) =
      (1 / ‖v‖) * (c * fderiv ℝ g q.1 v) := by
    change @inner ℝ (Euc (n + 1)) _ ((1 / ‖v‖) • v) (ν q) = _
    rw [real_inner_smul_left, real_inner_comm, hgrad v hv_tan]
  rw [hinner]
  exact mul_nonneg (one_div_nonneg.mpr hv_pos.le) (mul_nonneg hc.le hf_v)

private lemma lorentzDot_comm {n : ℕ} (u v : Euc (n + 1)) :
    lorentzDot u v = lorentzDot v u := by
  simp only [lorentzDot]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_; ring

private lemma lorentzDot_smul_left {n : ℕ} (c : ℝ) (u v : Euc (n + 1)) :
    lorentzDot (c • u) v = c * lorentzDot u v := by
  simp only [lorentzDot, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma lorentzDot_smul_right {n : ℕ} (c : ℝ) (u v : Euc (n + 1)) :
    lorentzDot u (c • v) = c * lorentzDot u v := by
  rw [lorentzDot_comm, lorentzDot_smul_left, lorentzDot_comm]

private lemma lorentzDot_add_left {n : ℕ} (u₁ u₂ v : Euc (n + 1)) :
    lorentzDot (u₁ + u₂) v = lorentzDot u₁ v + lorentzDot u₂ v := by
  simp only [lorentzDot, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma lorentzDot_add_right {n : ℕ} (u v₁ v₂ : Euc (n + 1)) :
    lorentzDot u (v₁ + v₂) = lorentzDot u v₁ + lorentzDot u v₂ := by
  rw [lorentzDot_comm, lorentzDot_add_left, lorentzDot_comm v₁ u, lorentzDot_comm v₂ u]

private lemma lorentzDot_sub_left {n : ℕ} (u₁ u₂ v : Euc (n + 1)) :
    lorentzDot (u₁ - u₂) v = lorentzDot u₁ v - lorentzDot u₂ v := by
  simp only [lorentzDot, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma lorentzDot_sub_right {n : ℕ} (u v₁ v₂ : Euc (n + 1)) :
    lorentzDot u (v₁ - v₂) = lorentzDot u v₁ - lorentzDot u v₂ := by
  rw [lorentzDot_comm, lorentzDot_sub_left, lorentzDot_comm v₁ u, lorentzDot_comm v₂ u]

private lemma continuous_euc_coord {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun x : Euc (n + 1) => x i) :=
  PiLp.continuous_apply 2 (fun _ => ℝ) i

private lemma continuous_lorentzDot_left {n : ℕ} (p : Euc (n + 1)) :
    Continuous (fun q : Euc (n + 1) => lorentzDot p q) := by
  unfold lorentzDot
  refine (continuous_const.mul (continuous_euc_coord 0)).neg.add ?_
  exact continuous_finset_sum Finset.univ fun i _ =>
    continuous_const.mul (continuous_euc_coord i.succ)

private lemma hyperbolic_case (n : ℕ) : HyperbolicStarShapedCase n := by
  intro p Ω ν hΩ_open _ hpΩ hstar hfront q hq_fr
  rcases hfront q hq_fr with ⟨_, _, U, g, c, hU, hqU, hg_cd, hgq, hdef, hc, hgrad⟩
  have hq_not_mem : q ∉ Ω := fun hq => hq_fr.2 (hΩ_open.interior_eq.symm ▸ hq)
  have hqp : q.1 ≠ p.1 := fun h => hq_not_mem (Subtype.ext h ▸ hpΩ)
  have hp0 : 0 < p.1 0 := p.2.1
  have hq0 : 0 < q.1 0 := q.2.1
  have hpL : lorentzDot p.1 p.1 = -1 := p.2.2
  have hqL : lorentzDot q.1 q.1 = -1 := q.2.2
  set a : ℝ := -lorentzDot p.1 q.1
  have ha_gt : 1 < a := by
    let P : ℝ := ∑ i : Fin n, (p.1 i.succ) ^ 2
    let Q : ℝ := ∑ i : Fin n, (q.1 i.succ) ^ 2
    let R : ℝ := ∑ i : Fin n, p.1 i.succ * q.1 i.succ
    have hp0_sq : (p.1 0) ^ 2 = 1 + P := by
      have := hpL
      simp only [lorentzDot] at this
      linarith [show p.1 0 * p.1 0 = (p.1 0) ^ 2 by ring,
        show (∑ i : Fin n, p.1 i.succ * p.1 i.succ) = P by
          refine Finset.sum_congr rfl fun i _ => by ring]
    have hq0_sq : (q.1 0) ^ 2 = 1 + Q := by
      have := hqL
      simp only [lorentzDot] at this
      linarith [show q.1 0 * q.1 0 = (q.1 0) ^ 2 by ring,
        show (∑ i : Fin n, q.1 i.succ * q.1 i.succ) = Q by
          refine Finset.sum_congr rfl fun i _ => by ring]
    have hCS : R ^ 2 ≤ P * Q := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n => p.1 i.succ) (fun i : Fin n => q.1 i.succ)
    have hdiff_ne : ∃ i : Fin n, p.1 i.succ ≠ q.1 i.succ := by
      by_contra hall
      push Not at hall
      apply hqp.symm
      ext j
      refine Fin.cases ?_ (fun i => hall i) j
      have hPQ : P = Q := Finset.sum_congr rfl fun i _ => by rw [hall i]
      have hsq : (p.1 0) ^ 2 = (q.1 0) ^ 2 := by rw [hp0_sq, hq0_sq, hPQ]
      nlinarith
    have hdiff_pos : 0 < ∑ i : Fin n, (p.1 i.succ - q.1 i.succ) ^ 2 := by
      rcases hdiff_ne with ⟨i₀, hi₀⟩
      exact Finset.sum_pos' (fun i _ => sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
    have hdiff_eq : ∑ i : Fin n, (p.1 i.succ - q.1 i.succ) ^ 2 = P + Q - 2 * R := by
      simp only [P, Q, R, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsq_lt : (1 + R) ^ 2 < (p.1 0 * q.1 0) ^ 2 := by
      have : (p.1 0 * q.1 0) ^ 2 = (1 + P) * (1 + Q) := by rw [mul_pow, hp0_sq, hq0_sq]
      nlinarith
    have hpq0 : 0 < p.1 0 * q.1 0 := mul_pos hp0 hq0
    have hlt_abs : 1 + R < p.1 0 * q.1 0 := by
      nlinarith [sq_nonneg (p.1 0 * q.1 0 - (1 + R)), sq_nonneg (p.1 0 * q.1 0 + (1 + R))]
    have ha_eq : a = p.1 0 * q.1 0 - R := by
      simp only [a, lorentzDot, R]
      ring
    linarith
  set s : ℝ := Real.sqrt (a ^ 2 - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = a ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  set d : ℝ := Real.log (a + s)
  have has_gt1 : 1 < a + s := by linarith
  have hd_pos : 0 < d := Real.log_pos has_gt1
  have hexp_d : Real.exp d = a + s := Real.exp_log (by linarith)
  have hexp_neg_d : Real.exp (-d) = a - s := by
    rw [Real.exp_neg, hexp_d]
    have hmul : (a + s) * (a - s) = 1 := by nlinarith
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hcosh_d : Real.cosh d = a := by
    rw [Real.cosh_eq, hexp_d, hexp_neg_d]; ring
  have hsinh_d : Real.sinh d = s := by
    rw [Real.sinh_eq, hexp_d, hexp_neg_d]; ring
  let γ : ℝ → Euc (n + 1) := fun t =>
    (Real.sinh ((1 - t) * d) / Real.sinh d) • p.1 +
      (Real.sinh (t * d) / Real.sinh d) • q.1
  have hγ_hyp : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ HyperbolicModel n := by
    intro t ht
    rw [HyperbolicModel, Set.mem_setOf_eq]
    refine ⟨?_, ?_⟩
    · have h1 : 0 ≤ Real.sinh ((1 - t) * d) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr ht.2) hd_pos.le)
      have h2 : 0 ≤ Real.sinh (t * d) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hd_pos.le)
      have hpos : 0 < Real.sinh ((1 - t) * d) ∨ 0 < Real.sinh (t * d) := by
        rcases lt_or_eq_of_le ht.2 with ht1 | rfl
        · left; exact Real.sinh_pos_iff.mpr (mul_pos (sub_pos.mpr ht1) hd_pos)
        · right; rw [one_mul]; exact Real.sinh_pos_iff.mpr hd_pos
      dsimp [γ]
      have hα : 0 ≤ Real.sinh ((1 - t) * d) / Real.sinh d :=
        div_nonneg h1 (hsinh_d ▸ hs_pos.le)
      have hβ : 0 ≤ Real.sinh (t * d) / Real.sinh d :=
        div_nonneg h2 (hsinh_d ▸ hs_pos.le)
      rcases hpos with hpos1 | hpos2
      · have hαp : 0 < Real.sinh ((1 - t) * d) / Real.sinh d :=
          div_pos hpos1 (hsinh_d ▸ hs_pos)
        linarith [mul_pos hαp hp0, mul_nonneg hβ hq0.le]
      · have hβp : 0 < Real.sinh (t * d) / Real.sinh d :=
          div_pos hpos2 (hsinh_d ▸ hs_pos)
        linarith [mul_nonneg hα hp0.le, mul_pos hβp hq0]
    · dsimp [γ]
      simp only [lorentzDot_add_left, lorentzDot_add_right,
        lorentzDot_smul_left, lorentzDot_smul_right,
        hpL, hqL, lorentzDot_comm q.1 p.1, show lorentzDot p.1 q.1 = -a by simp [a]]
      have hsub : Real.sinh ((1 - t) * d) =
          Real.sinh d * Real.cosh (t * d) - Real.cosh d * Real.sinh (t * d) := by
        have := Real.sinh_sub d (t * d)
        rwa [show d - t * d = (1 - t) * d by ring] at this
      rw [hsub]
      have hsne : Real.sinh d ≠ 0 := (hsinh_d ▸ hs_pos).ne'
      have hc1 : Real.cosh d ^ 2 - Real.sinh d ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq d
      have hc2 : Real.cosh (t * d) ^ 2 - Real.sinh (t * d) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq (t * d)
      rw [hcosh_d] at hc1 ⊢
      field_simp
      nlinarith [hc1, hc2]
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ y : HyperbolicModel n, y.1 = γ t ∧ y ∈ closure Ω := by
    intro t ht
    refine ⟨⟨γ t, hγ_hyp t ht⟩, rfl, mem_closure_of_val_mem_closure ?_⟩
    let φ : HyperbolicModel n → Euc (n + 1) := fun y =>
      let ay := -lorentzDot p.1 y.1
      let dy := Real.log (ay + Real.sqrt (ay ^ 2 - 1))
      (Real.sinh ((1 - t) * dy) / Real.sinh dy) • p.1 +
        (Real.sinh (t * dy) / Real.sinh dy) • y.1
    have hφ_cont : ContinuousAt φ q := by
      have ha_cont : ContinuousAt (fun y : HyperbolicModel n => -lorentzDot p.1 y.1) q :=
        (continuous_lorentzDot_left p.1).comp continuous_subtype_val |>.neg.continuousAt
      have harg_cont : ContinuousAt (fun y : HyperbolicModel n =>
          let ay := -lorentzDot p.1 y.1
          ay + Real.sqrt (ay ^ 2 - 1)) q :=
        ha_cont.add ((ha_cont.pow 2 |>.sub continuousAt_const).sqrt)
      have harg_ne : a + Real.sqrt (a ^ 2 - 1) ≠ 0 := by linarith
      have hd_cont : ContinuousAt (fun y : HyperbolicModel n =>
          let ay := -lorentzDot p.1 y.1
          Real.log (ay + Real.sqrt (ay ^ 2 - 1))) q :=
        harg_cont.log harg_ne
      have hsinh_ne : Real.sinh d ≠ 0 := (hsinh_d ▸ hs_pos).ne'
      exact (((Real.continuous_sinh.continuousAt.comp
          (continuousAt_const.mul hd_cont)).div (Real.continuous_sinh.continuousAt.comp hd_cont)
          hsinh_ne).smul continuousAt_const).add
        (((Real.continuous_sinh.continuousAt.comp
          (continuousAt_const.mul hd_cont)).div (Real.continuous_sinh.continuousAt.comp hd_cont)
          hsinh_ne).smul continuous_subtype_val.continuousAt)
    have hne_ev : ∀ᶠ y : HyperbolicModel n in 𝓝[Ω] q, y.1 ≠ p.1 := by
      have ho : IsOpen {y : HyperbolicModel n | y.1 ≠ p.1} :=
        isOpen_ne.preimage continuous_subtype_val
      exact nhdsWithin_le_nhds (ho.mem_nhds hqp)
    have h_geod_ev : (fun y : HyperbolicModel n => φ y) =ᶠ[𝓝[Ω] q]
        (fun y => geodesicH p y t) := by
      filter_upwards [hne_ev] with y hy
      simp [geodesicH, Ne.symm hy, φ]
    have htend_φ : Tendsto φ (𝓝[Ω] q) (𝓝 (γ t)) :=
      hφ_cont.tendsto.mono_left nhdsWithin_le_nhds
    have htend_geod : Tendsto (fun y : HyperbolicModel n => geodesicH p y t) (𝓝[Ω] q) (𝓝 (γ t)) :=
      htend_φ.congr' h_geod_ev
    have h_ev_cl : ∀ᶠ y : HyperbolicModel n in 𝓝[Ω] q,
        geodesicH p y t ∈ closure (Subtype.val '' Ω) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact subset_closure (hstar y hy t ht)
    haveI : (𝓝[Ω] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hq_fr.1
    exact isClosed_closure.mem_of_tendsto htend_geod h_ev_cl
  let v : Euc (n + 1) := a • q.1 - p.1
  have hv_tan : lorentzDot q.1 v = 0 := by
    dsimp [v]
    rw [lorentzDot_sub_right, lorentzDot_smul_right, hqL,
      lorentzDot_comm q.1 p.1, show lorentzDot p.1 q.1 = -a by simp [a]]
    ring
  have hv_norm_sq : lorentzDot v v = a ^ 2 - 1 := by
    dsimp [v]
    rw [lorentzDot_sub_left, lorentzDot_sub_right, lorentzDot_sub_right,
      lorentzDot_smul_left, lorentzDot_smul_right, lorentzDot_smul_right,
      lorentzDot_smul_left, hqL, hpL, lorentzDot_comm q.1 p.1,
      show lorentzDot p.1 q.1 = -a by simp [a]]
    ring
  have hv_pos : 0 < Real.sqrt (lorentzDot v v) := by
    rw [hv_norm_sq]; exact hs_pos
  have hderiv : HasDerivAt γ ((d / Real.sinh d) • v) 1 := by
    have hd1 : HasDerivAt (fun t : ℝ => Real.sinh ((1 - t) * d) / Real.sinh d)
        ((-d) / Real.sinh d) 1 := by
      have harg : HasDerivAt (fun t : ℝ => (1 - t) * d) (-d) 1 := by
        simpa using ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).mul_const d
      have hsinh : HasDerivAt (fun t : ℝ => Real.sinh ((1 - t) * d))
          (Real.cosh ((1 - 1) * d) * (-d)) 1 := harg.sinh
      rw [sub_self, zero_mul, Real.cosh_zero, one_mul] at hsinh
      exact hsinh.div_const (Real.sinh d)
    have hd2 : HasDerivAt (fun t : ℝ => Real.sinh (t * d) / Real.sinh d)
        ((a * d) / Real.sinh d) 1 := by
      have harg : HasDerivAt (fun t : ℝ => t * d) d 1 := by
        simpa using (hasDerivAt_id 1).mul_const d
      have hsinh : HasDerivAt (fun t : ℝ => Real.sinh (t * d))
          (Real.cosh (1 * d) * d) 1 := harg.sinh
      rw [one_mul, hcosh_d] at hsinh
      exact hsinh.div_const (Real.sinh d)
    refine ((hd1.smul_const p.1).fun_add (hd2.smul_const q.1)).congr_deriv ?_
    dsimp [v]
    have h1 : -d / Real.sinh d = -(d / Real.sinh d) := by ring
    have h2 : a * d / Real.sinh d = (d / Real.sinh d) * a := by ring
    rw [h1, h2, neg_smul, ← smul_smul, add_comm (-((d / Real.sinh d) • p.1)),
      ← sub_eq_add_neg, ← smul_sub]
  have hγ1 : γ 1 = q.1 := by
    dsimp [γ]
    simp [(hsinh_d ▸ hs_pos).ne']
  have hf_nonneg : 0 ≤ fderiv ℝ g q.1 ((d / Real.sinh d) • v) :=
    nonneg_fderiv_of_path Subtype.val continuous_subtype_val hU hg_cd hdef hqU hgq
      γ ((d / Real.sinh d) • v) hγ1 hderiv hγ_mem
  have hf_v : 0 ≤ fderiv ℝ g q.1 v := by
    rw [map_smul, smul_eq_mul] at hf_nonneg
    exact nonneg_of_mul_nonneg_right hf_nonneg (div_pos hd_pos (hsinh_d ▸ hs_pos))
  have hinner : lorentzDot (radialH p q) (ν q) =
      (1 / Real.sqrt (lorentzDot v v)) * (c * fderiv ℝ g q.1 v) := by
    change lorentzDot ((1 / Real.sqrt (lorentzDot v v)) • v) (ν q) = _
    rw [lorentzDot_smul_left, lorentzDot_comm v (ν q), hgrad v hv_tan]
  rw [hinner]
  exact mul_nonneg (one_div_nonneg.mpr hv_pos.le) (mul_nonneg hc.le hf_v)

end Helpers

lemma main_proof : OMA.S_mo_107748.statement := by
  intro n _
  exact ⟨euclidean_case n, sphere_case n, hyperbolic_case n⟩

end OMA.P_mo_107748

theorem OMA.solution : type_of% @OMA.S_mo_107748.main :=
  OMA.P_mo_107748.main_proof
