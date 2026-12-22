import OMAStatements.S_mo_410413
import Mathlib

open Set Filter
open scoped Topology
open OMA.S_mo_410413

namespace P410

lemma c2o (f : ℝ → ℝ) (n : ℕ) (H : criterion f n) : original f n := by
  obtain ⟨hin, J, σ, w, e, -, hσ, -, ⟨hsrc, htgt, -, hw, -⟩, hk⟩ := H
  refine ⟨hin, σ ∘ e.symm, ?_, ?_⟩
  · have hb := e.symm.bijOn
    rw [e.symm_source, e.symm_target, hsrc, htgt] at hb
    exact hσ.comp hb
  · intro k hkn s hs
    obtain ⟨v, hv⟩ := hk k hkn
    have hsT : ∀ s' ∈ ray, s' ∈ e.target := fun s' hs' => htgt ▸ hs'
    have hJ : ∀ s' ∈ ray, e.symm s' ∈ J := fun s' hs' => hsrc ▸ e.map_target (hsT s' hs')
    have hsym : ∀ s' ∈ ray, HasDerivAt e.symm (w (e.symm s'))⁻¹ s' := fun s' hs' =>
      e.hasDerivAt_symm (hsT s' hs') (hw _ (hJ s' hs')).1.ne' (hw _ (hJ s' hs')).2
    have hD : ∀ s' ∈ ray, HasDerivAt (profile f k ∘ (σ ∘ e.symm)) (v (e.symm s')) s' := by
      intro s' hs'
      have h1 := ((hv _ (hJ s' hs')).1).comp s' (hsym s' hs')
      have hne := (hw _ (hJ s' hs')).1.ne'
      exact h1.congr_deriv (by field_simp)
    obtain ⟨a, ha, hva⟩ := (hv _ (hJ s hs)).2
    refine ⟨v (e.symm s), a * (w (e.symm s))⁻¹, hD s hs, ?_, ?_⟩
    · have h2 : HasDerivAt (v ∘ e.symm) (a * (w (e.symm s))⁻¹) s := hva.comp s (hsym s hs)
      apply h2.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds hs] with s' hs'
      exact (hD s' hs').deriv
    · exact mul_pos ha (inv_pos.2 (hw _ (hJ s hs)).1)

lemma GI (φ d : ℝ → ℝ) (hφ : ∀ s ∈ ray, HasDerivAt φ (d s) s) (hd : ∀ s ∈ ray, 0 < d s)
    (hdc : ContinuousOn d ray) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, Convex ℝ (φ '' ray) ∧ BijOn e (φ '' ray) ray ∧
      (∀ t ∈ φ '' ray, φ (e t) = t) ∧ clock (φ '' ray) (fun t => (d (e t))⁻¹) e := by
  have cont : ContinuousOn φ ray := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ ray := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0) cont
    intro x hx
    rw [interior_Ioi] at hx
    rw [(hφ x hx).deriv]; exact hd x hx
  set g := Function.invFunOn φ ray with hgdef
  set J := φ '' ray with hJdef
  have hgJ : ∀ t ∈ J, g t ∈ ray ∧ φ (g t) = t := fun t ht => Function.invFunOn_pos ht
  have hgφ : ∀ s ∈ ray, g (φ s) = s := fun s hs => hmono.injOn.leftInvOn_invFunOn hs
  have hJopen : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : (0 : ℝ) < s := hs
    have hab : s / 2 ≤ s + s / 2 := by linarith
    have hsub : Icc (s / 2) (s + s / 2) ⊆ ray := fun x hx => by
      show 0 < x; linarith [hx.1]
    have h1 := intermediate_value_Icc hab (cont.mono hsub)
    have l1 : φ (s / 2) < φ s :=
      hmono (show (0:ℝ) < s / 2 by linarith) hs (by linarith)
    have l2 : φ s < φ (s + s / 2) :=
      hmono hs (show (0:ℝ) < s + s / 2 by linarith) (by linarith)
    apply Filter.mem_of_superset (Ioo_mem_nhds l1 l2)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h1 (Ioo_subset_Icc_self hy)
    exact ⟨x, hsub hx, rfl⟩
  have hJconv : Convex ℝ J := by
    have : IsPreconnected J := isPreconnected_Ioi.image φ cont
    exact (isPreconnected_iff_ordConnected.1 this).convex
  have gmono : MonotoneOn g J := by
    intro t1 ht1 t2 ht2 hle
    by_contra hlt
    push Not at hlt
    have := hmono (hgJ t2 ht2).1 (hgJ t1 ht1).1 hlt
    rw [(hgJ t1 ht1).2, (hgJ t2 ht2).2] at this
    linarith
  have gimg : g '' J = ray := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩; exact (hgJ t ht).1
    · intro hs; exact ⟨φ s, ⟨s, hs, rfl⟩, hgφ s hs⟩
  have gcont : ContinuousOn g J := fun t ht =>
    (continuousAt_of_monotoneOn_of_image_mem_nhds gmono (hJopen.mem_nhds ht)
      (by rw [gimg]; exact isOpen_Ioi.mem_nhds (hgJ t ht).1)).continuousWithinAt
  let E : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := φ
      invFun := g
      source := ray
      target := J
      map_source' := fun s hs => ⟨s, hs, rfl⟩
      map_target' := fun t ht => (hgJ t ht).1
      left_inv' := hgφ
      right_inv' := fun t ht => (hgJ t ht).2
      open_source := isOpen_Ioi
      open_target := hJopen
      continuousOn_toFun := cont
      continuousOn_invFun := gcont }
  have hEs : ∀ t, E.symm t = g t := fun t => rfl
  have hder : ∀ t ∈ J, HasDerivAt E.symm (d (g t))⁻¹ t := by
    intro t ht
    exact E.hasDerivAt_symm ht (hd _ (hgJ t ht).1).ne' (hφ _ (hgJ t ht).1)
  have wcont : ContinuousOn (fun t => (d (E.symm t))⁻¹) J := by
    apply ContinuousOn.inv₀
    · exact hdc.comp gcont (fun t ht => (hgJ t ht).1)
    · intro t ht; exact (hd _ (hgJ t ht).1).ne'
  refine ⟨E.symm, hJconv, ?_, fun t ht => (hgJ t ht).2, rfl, rfl, wcont,
    fun t ht => ⟨inv_pos.2 (hd _ (hgJ t ht).1), hder t ht⟩, ?_⟩
  · refine ⟨fun t ht => (hgJ t ht).1, fun t1 ht1 t2 ht2 h12 => ?_, fun s hs => ⟨φ s, ⟨s, hs, rfl⟩, hgφ s hs⟩⟩
    have := congrArg φ h12
    simp only [hEs] at this
    rw [(hgJ t1 ht1).2, (hgJ t2 ht2).2] at this
    exact this
  · refine ⟨φ 1, ⟨1, by norm_num [ray], rfl⟩, fun t ht => ?_⟩
    have hsub : uIcc (φ 1) t ⊆ J :=
      hJconv.ordConnected.uIcc_subset ⟨1, by norm_num [ray], rfl⟩ ht
    show E.symm t = E.symm (φ 1) + ∫ y in φ 1..t, (d (g y))⁻¹
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hder x (hsub hx))
      ((wcont.mono hsub).intervalIntegrable)]
    ring

lemma fin (f : ℝ → ℝ) (n : ℕ) (hin : innerExists f n) (h : ℝ → ℝ) (hb : BijOn h ray ray)
    (hpos : ∀ k ≤ n, ∀ s ∈ ray, positiveSecond (profile f k ∘ h) s)
    (φ d q : ℝ → ℝ) (hφ : ∀ s ∈ ray, HasDerivAt φ (d s) s) (hd : ∀ s ∈ ray, 0 < d s)
    (hdc : ContinuousOn d ray) (hq : ∀ s ∈ ray, profile f 0 (h s) = q (φ s))
    (hH : height (φ '' ray) q) : criterion f n := by
  obtain ⟨e, hconv, hbij, hφe, hcl⟩ := GI φ d hφ hd hdc
  have hw := hcl.2.2.2.1
  refine ⟨hin, φ '' ray, h ∘ e, fun t => (d (e t))⁻¹, e, hconv, hb.comp hbij, ?_, hcl, ?_⟩
  · have heq : ∀ t ∈ φ '' ray, (profile f 0 ∘ (h ∘ e)) t = q t := fun t ht => by
      simp only [Function.comp]; rw [hq _ (hbij.mapsTo ht), hφe t ht]
    rcases hH with H | H | ⟨h0, m, H⟩
    · left; intro t ht; rw [heq t ht, H t ht]
    · right; left; intro t ht; rw [heq t ht, H t ht]
    · right; right; exact ⟨h0, m, fun t ht => by rw [heq t ht, H t ht]⟩
  · intro k hk
    refine ⟨fun t => deriv (profile f k ∘ h) (e t), fun t ht => ?_⟩
    obtain ⟨a, b, ha, hbd, hb0⟩ := hpos k hk (e t) (hbij.mapsTo ht)
    have he := (hw t ht).2
    constructor
    · exact (ha.comp t he).congr_deriv (by simp only []; rw [ha.deriv]; ring)
    · exact ⟨b * (d (e t))⁻¹, mul_pos hb0 (hw t ht).1, hbd.comp t he⟩

lemma ucase (G G' bb : ℝ → ℝ) (hG : ∀ s ∈ ray, HasDerivAt G (G' s) s)
    (hG2 : ∀ s ∈ ray, HasDerivAt G' (bb s) s) (hbb : ∀ s ∈ ray, 0 < bb s)
    (s0 : ℝ) (hs0 : s0 ∈ ray) (hz : G' s0 = 0) :
    ∃ φ d : ℝ → ℝ, (∀ s ∈ ray, HasDerivAt φ (d s) s) ∧ (∀ s ∈ ray, 0 < d s) ∧
      ContinuousOn d ray ∧ φ s0 = 0 ∧ ∀ s ∈ ray, G s = G s0 + φ s ^ 2 := by
  set m := G s0 with hm
  set b0 := bb s0 with hb0def
  have hb0 : 0 < b0 := hbb s0 hs0
  have hs0' : (0:ℝ) < s0 := hs0
  have Gcont : ContinuousOn G ray := fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have G'cont : ContinuousOn G' ray := fun x hx => (hG2 x hx).continuousAt.continuousWithinAt
  have G'mono : StrictMonoOn G' ray := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0) G'cont
    intro x hx; rw [interior_Ioi] at hx; rw [(hG2 x hx).deriv]; exact hbb x hx
  have Gneg : ∀ s ∈ ray, s < s0 → G' s < 0 := fun s hs hlt => hz ▸ G'mono hs hs0 hlt
  have Gpos : ∀ s ∈ ray, s0 < s → 0 < G' s := fun s hs hlt => hz ▸ G'mono hs0 hs hlt
  have Ggt : ∀ s ∈ ray, s ≠ s0 → m < G s := by
    intro s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti : StrictAntiOn G (Ioc 0 s0) := by
        apply strictAntiOn_of_deriv_neg (convex_Ioc 0 s0) (Gcont.mono Ioc_subset_Ioi_self)
        intro x hx; rw [interior_Ioc] at hx
        rw [(hG x hx.1).deriv]; exact Gneg x hx.1 hx.2
      exact hanti ⟨hs, hlt.le⟩ ⟨hs0, le_rfl⟩ hlt
    · have hmono : StrictMonoOn G (Ici s0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici s0)
          (Gcont.mono (fun x hx => lt_of_lt_of_le hs0' hx))
        intro x hx; rw [interior_Ici] at hx
        rw [(hG x (lt_trans hs0' hx)).deriv]; exact Gpos x (lt_trans hs0' hx) hx
      exact hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hgt.le) hgt
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun s =>
      if s < s0 then -Real.sqrt (G s - m) else Real.sqrt (G s - m) := ⟨_, rfl⟩
  have φlt : ∀ s, s < s0 → φ s = -Real.sqrt (G s - m) := fun s h => by simp [hφdef, h]
  have φge : ∀ s, ¬ s < s0 → φ s = Real.sqrt (G s - m) := fun s h => by simp [hφdef, h]
  have hφ0 : φ s0 = 0 := by rw [φge s0 (lt_irrefl _), sub_self, Real.sqrt_zero]
  have φne : ∀ s ∈ ray, s ≠ s0 → φ s ≠ 0 := by
    intro s hs hne
    have hp : 0 < Real.sqrt (G s - m) := Real.sqrt_pos.2 (sub_pos.2 (Ggt s hs hne))
    by_cases hlt : s < s0
    · rw [φlt s hlt]; exact neg_ne_zero.2 hp.ne'
    · rw [φge s hlt]; exact hp.ne'
  have hφd : ∀ s ∈ ray, s ≠ s0 → HasDerivAt φ (G' s / (2 * φ s)) s := by
    intro s hs hne
    have hpos' : 0 < G s - m := sub_pos.2 (Ggt s hs hne)
    have hsq := ((hG s hs).sub_const m).sqrt hpos'.ne'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ev : φ =ᶠ[𝓝 s] fun x => -Real.sqrt (G x - m) := by
        filter_upwards [Iio_mem_nhds hlt] with x hx using φlt x hx
      rw [φlt s hlt]
      exact (hsq.neg.congr_deriv (by rw [mul_neg, div_neg])).congr_of_eventuallyEq ev
    · have ev : φ =ᶠ[𝓝 s] fun x => Real.sqrt (G x - m) := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx using φge x (not_lt.2 hx.le)
      rw [φge s (not_lt.2 hgt.le)]
      exact hsq.congr_of_eventuallyEq ev
  have hray : ∀ᶠ x in 𝓝[≠] s0, x ∈ ray :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioi.mem_nhds hs0)
  have hQ : Tendsto (fun x => (G x - m) / (x - s0) ^ 2) (𝓝[≠] s0) (𝓝 (b0 / 2)) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (f' := G') (g' := fun x => 2 * (x - s0))
    · filter_upwards [hray] with x hx using (hG x hx).sub_const m
    · exact Eventually.of_forall fun x => by
        have := ((hasDerivAt_id x).sub_const s0).pow 2
        exact this.congr_deriv (by simp)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hx)
    · have := (hG s0 hs0).continuousAt.sub_const m
      simp only [hm, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have : Tendsto (fun x : ℝ => (x - s0) ^ 2) (𝓝 s0) (𝓝 ((s0 - s0) ^ 2)) :=
        ((continuous_id.sub continuous_const).pow 2).tendsto s0
      rw [sub_self, zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hs := (hasDerivAt_iff_tendsto_slope.1 (hG2 s0 hs0)).div_const 2
      refine hs.congr' (Eventually.of_forall fun x => ?_)
      simp only [slope_def_field, hz, sub_zero]
      rw [div_div, mul_comm (x - s0) 2]
  have hslope : Tendsto (slope φ s0) (𝓝[≠] s0) (𝓝 (Real.sqrt (b0 / 2))) := by
    have h1 := (Real.continuous_sqrt.tendsto (b0 / 2)).comp hQ
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hray] with x hx hxr
    have hx' : x ≠ s0 := hx
    simp only [Function.comp, slope_def_field, hφ0, sub_zero]
    have ha : 0 ≤ G x - m := sub_nonneg.2 (Ggt x hxr hx').le
    rw [Real.sqrt_div ha, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hx' with hlt | hgt
    · rw [φlt x hlt, abs_of_neg (sub_neg.2 hlt), div_neg, neg_div]
    · rw [φge x (not_lt.2 hgt.le), abs_of_pos (sub_pos.2 hgt)]
  have hφds0 : HasDerivAt φ (Real.sqrt (b0 / 2)) s0 := hasDerivAt_iff_tendsto_slope.2 hslope
  obtain ⟨d, hddef⟩ : ∃ d : ℝ → ℝ, d = fun s =>
      if s = s0 then Real.sqrt (b0 / 2) else G' s / (2 * φ s) := ⟨_, rfl⟩
  have d0 : d s0 = Real.sqrt (b0 / 2) := by simp [hddef]
  have dne : ∀ s, s ≠ s0 → d s = G' s / (2 * φ s) := fun s h => by simp [hddef, h]
  have hr0 : 0 < Real.sqrt (b0 / 2) := Real.sqrt_pos.2 (half_pos hb0)
  refine ⟨φ, d, ?_, ?_, ?_, hφ0, ?_⟩
  · intro s hs
    by_cases hss : s = s0
    · rw [hss, d0]; exact hφds0
    · rw [dne s hss]; exact hφd s hs hss
  · intro s hs
    by_cases hss : s = s0
    · rw [hss, d0]; exact hr0
    · rw [dne s hss]
      have hp : 0 < Real.sqrt (G s - m) := Real.sqrt_pos.2 (sub_pos.2 (Ggt s hs hss))
      rcases lt_or_gt_of_ne hss with hlt | hgt
      · rw [φlt s hlt]
        exact div_pos_of_neg_of_neg (Gneg s hs hlt) (by linarith)
      · rw [φge s (not_lt.2 hgt.le)]
        exact div_pos (Gpos s hs hgt) (by linarith)
  · intro s hs
    apply ContinuousAt.continuousWithinAt
    by_cases hss : s = s0
    · rw [hss, ← continuousWithinAt_compl_self, ContinuousWithinAt, d0]
      have hnum := hasDerivAt_iff_tendsto_slope.1 (hG2 s0 hs0)
      have hlim := hnum.div (hslope.const_mul 2) (mul_ne_zero two_ne_zero hr0.ne')
      have hval : b0 / (2 * Real.sqrt (b0 / 2)) = Real.sqrt (b0 / 2) := by
        have hr := Real.sq_sqrt (half_pos hb0).le
        rw [div_eq_iff (mul_ne_zero two_ne_zero hr0.ne')]
        linear_combination (-2) * hr
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hray] with x hx hxr
      have hx' : x ≠ s0 := hx
      have hsub : x - s0 ≠ 0 := sub_ne_zero.2 hx'
      have hφx := φne x hxr hx'
      simp only [Pi.div_apply, slope_def_field, hz, hφ0, sub_zero]
      rw [dne x hx']
      field_simp
    · have ev : (fun x => G' x / (2 * φ x)) =ᶠ[𝓝 s] d := by
        filter_upwards [eventually_ne_nhds hss] with x hx using (dne x hx).symm
      exact ((hG2 s hs).continuousAt.div (continuousAt_const.mul (hφd s hs hss).continuousAt)
        (mul_ne_zero two_ne_zero (φne s hs hss))).congr ev
  · intro s hs
    by_cases hss : s = s0
    · rw [hss, hφ0]; ring
    · have ha : 0 ≤ G s - m := sub_nonneg.2 (Ggt s hs hss).le
      by_cases hlt : s < s0
      · rw [φlt s hlt, neg_sq, Real.sq_sqrt ha]; ring
      · rw [φge s hlt, Real.sq_sqrt ha]; ring

lemma o2c (f : ℝ → ℝ) (n : ℕ) (H : original f n) : criterion f n := by
  obtain ⟨hin, h, hb, hpos⟩ := H
  set G := profile f 0 ∘ h with hGdef
  have h0 := fun s (hs : s ∈ ray) => hpos 0 (Nat.zero_le n) s hs
  choose a b ha hbd hb0 using h0
  have hG : ∀ s ∈ ray, HasDerivAt G (deriv G s) s := fun s hs =>
    (ha s hs).differentiableAt.hasDerivAt
  have G'cont : ContinuousOn (deriv G) ray := fun x hx =>
    (hbd x hx).continuousAt.continuousWithinAt
  have hone : (1 : ℝ) ∈ ray := by norm_num [ray]
  by_cases hz : ∃ s0 ∈ ray, deriv G s0 = 0
  · obtain ⟨s0, hs0, hz0⟩ := hz
    obtain ⟨φ, d, hφ, hd, hdc, hφ0, hGφ⟩ := ucase G (deriv G) (fun s => if hs : s ∈ ray then b s hs else 1)
      hG (fun s hs => by simpa [hs] using hbd s hs) (fun s hs => by simpa [hs] using hb0 s hs) s0 hs0 hz0
    exact fin f n hin h hb hpos φ d (fun t => G s0 + t ^ 2) hφ hd hdc (fun s hs => hGφ s hs)
      (Or.inr (Or.inr ⟨⟨s0, hs0, hφ0⟩, G s0, fun t _ => rfl⟩))
  · push Not at hz
    have ivt : ∀ s ∈ ray, ∀ s' ∈ ray, deriv G s < 0 → 0 < deriv G s' → False := by
      intro s hs s' hs' h1 h2
      have hsub : uIcc s s' ⊆ ray := ordConnected_Ioi.uIcc_subset hs hs'
      have := intermediate_value_uIcc (G'cont.mono hsub)
      obtain ⟨c, hc, hc0⟩ := this (show (0:ℝ) ∈ uIcc (deriv G s) (deriv G s') from
        mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩))
      exact hz c (hsub hc) hc0
    rcases lt_or_gt_of_ne (hz 1 hone) with hneg1 | hpos1
    · have hall : ∀ s ∈ ray, deriv G s < 0 := by
        intro s hs
        rcases lt_or_gt_of_ne (hz s hs) with h' | h'
        · exact h'
        · exact (ivt 1 hone s hs hneg1 h').elim
      exact fin f n hin h hb hpos (fun s => -G s) (fun s => -deriv G s) (fun t => -t)
        (fun s hs => (hG s hs).neg) (fun s hs => neg_pos.2 (hall s hs)) G'cont.neg
        (fun s hs => by simp [G]) (Or.inr (Or.inl fun t _ => rfl))
    · have hall : ∀ s ∈ ray, 0 < deriv G s := by
        intro s hs
        rcases lt_or_gt_of_ne (hz s hs) with h' | h'
        · exact (ivt s hs 1 hone h' hpos1).elim
        · exact h'
      exact fin f n hin h hb hpos G (deriv G) (fun t => t)
        hG hall G'cont (fun s hs => rfl) (Or.inl fun t _ => rfl)

end P410

theorem OMA.solution : type_of% @OMA.S_mo_410413.main := by
  intro f n
  exact ⟨P410.o2c f n, P410.c2o f n⟩
