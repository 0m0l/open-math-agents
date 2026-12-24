import OMAStatements.S_mo_282833
import Mathlib

open Filter Topology

private lemma hasDerivAt_fst_of_hasFDerivAt {f : ℂ × ℂ → ℂ} {L : (ℂ × ℂ) →L[ℂ] ℂ} {p q : ℂ}
    (hf : HasFDerivAt f L (p, q)) :
    HasDerivAt (fun z ↦ f (z, q)) (L (1, 0)) p := by
  have hg : HasDerivAt (fun z : ℂ ↦ (z, q)) (1, 0) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p q)
  exact hf.comp_hasDerivAt p hg

private lemma hasDerivAt_snd_of_hasFDerivAt {f : ℂ × ℂ → ℂ} {L : (ℂ × ℂ) →L[ℂ] ℂ} {p q : ℂ}
    (hf : HasFDerivAt f L (p, q)) :
    HasDerivAt (fun w ↦ f (p, w)) (L (0, 1)) q := by
  have hg : HasDerivAt (fun w : ℂ ↦ (p, w)) (0, 1) q :=
    (hasDerivAt_const q p).prodMk (hasDerivAt_id q)
  exact hf.comp_hasDerivAt q hg

private lemma analyticAt_partial₁ {g : ℂ → ℂ → ℂ} {x₀ : ℂ × ℂ}
    (hg : AnalyticAt ℂ (Function.uncurry g) x₀) :
    AnalyticAt ℂ (fun x : ℂ × ℂ ↦ fderiv ℂ (Function.uncurry g) x (1, 0)) x₀ :=
  by let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ)); exact (ev.analyticAt (fderiv ℂ (Function.uncurry g) x₀)).comp (hg.fderiv)

private lemma analyticAt_partial₂ {g : ℂ → ℂ → ℂ} {x₀ : ℂ × ℂ}
    (hg : AnalyticAt ℂ (Function.uncurry g) x₀) :
    AnalyticAt ℂ (fun x : ℂ × ℂ ↦ fderiv ℂ (Function.uncurry g) x (0, 1)) x₀ :=
  by let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ)); exact (ev.analyticAt (fderiv ℂ (Function.uncurry g) x₀)).comp (hg.fderiv)

private lemma analyticAt_logDeriv₁ {g : ℂ → ℂ → ℂ} {x₀ : ℂ × ℂ}
    (hg : AnalyticAt ℂ (Function.uncurry g) x₀) (hne : g x₀.1 x₀.2 ≠ 0) :
    AnalyticAt ℂ (fun x : ℂ × ℂ ↦ logDeriv (fun z ↦ g z x.2) x.1) x₀ := by
  let h : ℂ × ℂ → ℂ := fun x ↦ fderiv ℂ (Function.uncurry g) x (1, 0) * (Function.uncurry g x)⁻¹
  have hh : AnalyticAt ℂ h x₀ := (analyticAt_partial₁ hg).mul (hg.inv hne)
  have heq : (fun x : ℂ × ℂ ↦ logDeriv (fun z ↦ g z x.2) x.1) =ᶠ[𝓝 x₀] h := by
    filter_upwards [hg.eventually_analyticAt] with x hx
    have hd : HasDerivAt (fun z ↦ g z x.2) (fderiv ℂ (Function.uncurry g) x (1, 0)) x.1 :=
      hasDerivAt_fst_of_hasFDerivAt hx.differentiableAt.hasFDerivAt
    simp only [logDeriv_apply, hd.deriv, h, div_eq_mul_inv]
    rfl
  exact hh.congr heq.symm

private lemma analyticAt_mixed_logDeriv {g : ℂ → ℂ → ℂ} {x₀ : ℂ × ℂ}
    (hg : AnalyticAt ℂ (Function.uncurry g) x₀) (hne : g x₀.1 x₀.2 ≠ 0) :
    AnalyticAt ℂ (fun x : ℂ × ℂ ↦ deriv (fun w ↦ logDeriv (fun z ↦ g z w) x.1) x.2) x₀ := by
  let h : ℂ × ℂ → ℂ := fun x ↦ logDeriv (fun z ↦ g z x.2) x.1
  have hh : AnalyticAt ℂ h x₀ := analyticAt_logDeriv₁ hg hne
  let B : ℂ × ℂ → ℂ := fun x ↦ fderiv ℂ h x (0, 1)
  have hB : AnalyticAt ℂ B x₀ := analyticAt_partial₂ (g := fun p q ↦ h (p, q)) hh
  have heq : (fun x : ℂ × ℂ ↦ deriv (fun w ↦ logDeriv (fun z ↦ g z w) x.1) x.2) =ᶠ[𝓝 x₀] B := by
    filter_upwards [hh.eventually_analyticAt] with x hx
    have hd : HasDerivAt (fun w ↦ h (x.1, w)) (fderiv ℂ h x (0, 1)) x.2 :=
      hasDerivAt_snd_of_hasFDerivAt hx.differentiableAt.hasFDerivAt
    exact hd.deriv
  exact hB.congr heq.symm

private lemma logDeriv_eventually_eq {f₁ f₂ : ℂ → ℂ} {p : ℂ} (h : f₁ =ᶠ[𝓝 p] f₂) :
    logDeriv f₁ p = logDeriv f₂ p := by
  simp only [logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

private lemma logDeriv_exp_mul_const (c a p : ℂ) (hc : c ≠ 0) :
    logDeriv (fun z : ℂ ↦ c * Complex.exp (a * z)) p = a := by
  have hd : HasDerivAt (fun z : ℂ ↦ c * Complex.exp (a * z))
      (c * (Complex.exp (a * p) * (a * 1))) p :=
    ((hasDerivAt_id p).const_mul a).cexp.const_mul c
  have hne : c * Complex.exp (a * p) ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
  rw [logDeriv_apply, hd.deriv]
  field_simp [hne]

theorem OMA.solution : type_of% @OMA.S_mo_282833.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Off-diagonal pole cancellation
    intro θ g p₀ q₀ m hg hne hθ
    have hlog_eq : ∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, q₀), x.1 ≠ p₀ →
        logDeriv (fun z ↦ θ z x.2) x.1 = (m : ℂ) / (x.1 - p₀) + logDeriv (fun z ↦ g z x.2) x.1 := by
      have hne_ev : ∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, q₀), g x.1 x.2 ≠ 0 :=
        hg.continuousAt.eventually_ne hne
      have hU : ∃ U ∈ 𝓝 (p₀, q₀), IsOpen U ∧
          (∀ x ∈ U, θ x.1 x.2 = (x.1 - p₀) ^ m * g x.1 x.2) ∧
          (∀ x ∈ U, AnalyticAt ℂ (Function.uncurry g) x) ∧
          (∀ x ∈ U, g x.1 x.2 ≠ 0) := by
        have hall := hθ.and (hg.eventually_analyticAt.and hne_ev)
        obtain ⟨U, hUsub, hUopen, hUmem⟩ := mem_nhds_iff.mp hall
        exact ⟨U, hUopen.mem_nhds hUmem, hUopen,
          fun x hx ↦ (hUsub hx).1,
          fun x hx ↦ (hUsub hx).2.1,
          fun x hx ↦ (hUsub hx).2.2⟩
      obtain ⟨U, hU_nhds, hUopen, hUθ, hUan, hUne⟩ := hU
      filter_upwards [hU_nhds] with x hx hp
      have hslice : ∀ᶠ z in 𝓝 x.1, (z, x.2) ∈ U :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually (hUopen.mem_nhds hx)
      have hev_z : (fun z ↦ θ z x.2) =ᶠ[𝓝 x.1] (fun z ↦ (z - p₀) ^ m * g z x.2) := by
        filter_upwards [hslice] with z hz
        exact hUθ (z, x.2) hz
      rw [logDeriv_eventually_eq hev_z]
      have hsub_ne : x.1 - p₀ ≠ 0 := sub_ne_zero.mpr hp
      have hd_pow : HasDerivAt (fun z : ℂ ↦ (z - p₀) ^ m) ((m : ℂ) * (x.1 - p₀) ^ (m - 1) * 1) x.1 :=
        ((hasDerivAt_id x.1).sub_const p₀).pow m
      have hd_g : DifferentiableAt ℂ (fun z ↦ g z x.2) x.1 :=
        (hasDerivAt_fst_of_hasFDerivAt (hUan x hx).differentiableAt.hasFDerivAt).differentiableAt
      have hmul := logDeriv_mul (f := fun z ↦ (z - p₀) ^ m) (g := fun z ↦ g z x.2) x.1
        (pow_ne_zero m hsub_ne) (hUne x hx) hd_pow.differentiableAt hd_g
      rw [hmul]
      congr 1
      rw [logDeriv_apply, hd_pow.deriv]
      cases m with
      | zero => simp
      | succ k =>
        push_cast
        have hpow : (x.1 - p₀) ^ (k + 1) = (x.1 - p₀) ^ k * (x.1 - p₀) := pow_succ _ _
        simp only [mul_one, hpow]
        field_simp [hsub_ne, pow_ne_zero k hsub_ne]
    constructor
    · exact ⟨fun p q ↦ logDeriv (fun z ↦ g z q) p, analyticAt_logDeriv₁ hg hne, hlog_eq⟩
    · refine ⟨fun p q ↦ deriv (fun w ↦ logDeriv (fun z ↦ g z w) p) q,
        analyticAt_mixed_logDeriv hg hne, ?_⟩
      obtain ⟨V, hVsub, hVopen, hVmem⟩ := mem_nhds_iff.mp hlog_eq
      filter_upwards [hVopen.mem_nhds hVmem] with x hx hp
      have hslice : ∀ᶠ w in 𝓝 x.2, (x.1, w) ∈ V :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually (hVopen.mem_nhds hx)
      have hev_w : (fun w ↦ logDeriv (fun z ↦ θ z w) x.1) =ᶠ[𝓝 x.2]
          (fun w ↦ (m : ℂ) / (x.1 - p₀) + logDeriv (fun z ↦ g z w) x.1) := by
        filter_upwards [hslice] with w hw
        exact hVsub hw hp
      rw [hev_w.deriv_eq, deriv_const_add]
  · -- Part 2: Diagonal double pole
    intro θ g p₀ hg hne hθ
    have hne_ev : ∀ᶠ x : ℂ × ℂ in 𝓝 (p₀, p₀), g x.1 x.2 ≠ 0 :=
      hg.continuousAt.eventually_ne hne
    have hall := hθ.and (hg.eventually_analyticAt.and hne_ev)
    obtain ⟨U, hUsub, hUopen, hUmem⟩ := mem_nhds_iff.mp hall
    have hlog_eq : ∀ x ∈ U, x.1 ≠ x.2 →
        logDeriv (fun z ↦ θ z x.2) x.1 = (x.1 - x.2)⁻¹ + logDeriv (fun z ↦ g z x.2) x.1 := by
      intro x hx hneq
      have hslice : ∀ᶠ z in 𝓝 x.1, (z, x.2) ∈ U :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually (hUopen.mem_nhds hx)
      have hev_z : (fun z ↦ θ z x.2) =ᶠ[𝓝 x.1] (fun z ↦ (z - x.2) * g z x.2) := by
        filter_upwards [hslice] with z hz
        exact (hUsub hz).1
      rw [logDeriv_eventually_eq hev_z]
      have hsub_ne : x.1 - x.2 ≠ 0 := sub_ne_zero.mpr hneq
      have hd_lin : HasDerivAt (fun z : ℂ ↦ z - x.2) 1 x.1 := (hasDerivAt_id x.1).sub_const x.2
      have hd_g : DifferentiableAt ℂ (fun z ↦ g z x.2) x.1 :=
        (hasDerivAt_fst_of_hasFDerivAt (hUsub hx).2.1.differentiableAt.hasFDerivAt).differentiableAt
      have hmul := logDeriv_mul (f := fun z ↦ z - x.2) (g := fun z ↦ g z x.2) x.1
        hsub_ne (hUsub hx).2.2 hd_lin.differentiableAt hd_g
      rw [hmul]
      congr 1
      rw [logDeriv_apply, hd_lin.deriv, one_div]
    refine ⟨fun p q ↦ deriv (fun w ↦ logDeriv (fun z ↦ g z w) p) q,
      analyticAt_mixed_logDeriv hg hne, ?_⟩
    filter_upwards [hUopen.mem_nhds hUmem] with x hx hneq
    have hslice_U : ∀ᶠ w in 𝓝 x.2, (x.1, w) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hUopen.mem_nhds hx)
    have hslice_ne : ∀ᶠ w in 𝓝 x.2, x.1 ≠ w :=
      Filter.Eventually.mono (isOpen_compl_singleton.mem_nhds (Ne.symm hneq)) fun _ hw ↦ Ne.symm hw
    have hev_w : (fun w ↦ logDeriv (fun z ↦ θ z w) x.1) =ᶠ[𝓝 x.2]
        (fun w ↦ (x.1 - w)⁻¹ + logDeriv (fun z ↦ g z w) x.1) := by
      filter_upwards [hslice_U, hslice_ne] with w hw hwn
      exact hlog_eq (x.1, w) hw hwn
    rw [hev_w.deriv_eq]
    have hd_inv : HasDerivAt (fun w : ℂ ↦ (x.1 - w)⁻¹) (((x.1 - x.2) ^ 2)⁻¹) x.2 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ x.1 - w) (-1) x.2 :=
        ((hasDerivAt_const x.2 x.1).sub (hasDerivAt_id x.2)).congr_deriv (by ring)
      exact (h1.inv (sub_ne_zero.mpr hneq)).congr_deriv (by ring)
    have hh_an : AnalyticAt ℂ (fun y : ℂ × ℂ ↦ logDeriv (fun z ↦ g z y.2) y.1) x :=
      analyticAt_logDeriv₁ (hUsub hx).2.1 (hUsub hx).2.2
    have hd_r : HasDerivAt (fun w ↦ logDeriv (fun z ↦ g z w) x.1)
        (deriv (fun w ↦ logDeriv (fun z ↦ g z w) x.1) x.2) x.2 :=
      (hasDerivAt_snd_of_hasFDerivAt hh_an.differentiableAt.hasFDerivAt).differentiableAt.hasDerivAt
    exact (hd_inv.add hd_r).deriv
  · -- Part 3: Quasi-periodicity in p
    intro θ p q ω a c hc hθ hreg
    obtain ⟨U, hUsub, hUopen, hUmem⟩ := mem_nhds_iff.mp hθ
    have hslice_U : ∀ᶠ w in 𝓝 q, (p, w) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hUopen.mem_nhds hUmem)
    have hev_w : (fun w ↦ logDeriv (fun z ↦ θ z w) (p + ω)) =ᶠ[𝓝 q]
        (fun w ↦ a + logDeriv (fun z ↦ θ z w) p) := by
      filter_upwards [hslice_U, hreg] with w hw ⟨hd, hne⟩
      have hshift : logDeriv (fun z ↦ θ z w) (p + ω) = logDeriv (fun z ↦ θ (z + ω) w) p := by
        rw [logDeriv_apply, logDeriv_apply, ← deriv_comp_add_const]
      rw [hshift]
      have hslice_z : ∀ᶠ z in 𝓝 p, (z, w) ∈ U :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually (hUopen.mem_nhds hw)
      have hev_z : (fun z ↦ θ (z + ω) w) =ᶠ[𝓝 p] (fun z ↦ (c w * Complex.exp (a * z)) * θ z w) := by
        filter_upwards [hslice_z] with z hz
        exact hUsub hz
      rw [logDeriv_eventually_eq hev_z]
      have hd_e : DifferentiableAt ℂ (fun z : ℂ ↦ c w * Complex.exp (a * z)) p :=
        (((hasDerivAt_id p).const_mul a).cexp.const_mul (c w)).differentiableAt
      have he_ne : c w * Complex.exp (a * p) ≠ 0 := mul_ne_zero (hc w) (Complex.exp_ne_zero _)
      have hmul := logDeriv_mul (f := fun z ↦ c w * Complex.exp (a * z)) (g := fun z ↦ θ z w) p
        he_ne hne hd_e hd
      rw [hmul, logDeriv_exp_mul_const (c w) a p (hc w)]
    rw [hev_w.deriv_eq, deriv_const_add]
  · -- Part 4: Quasi-periodicity in q
    intro θ p q ω a c hc hθ hreg
    obtain ⟨U, hUsub, hUopen, hUmem⟩ := mem_nhds_iff.mp hθ
    have hslice_U : ∀ᶠ w in 𝓝 q, (p, w) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hUopen.mem_nhds hUmem)
    have hshift : deriv (fun w ↦ logDeriv (fun z ↦ θ z w) p) (q + ω) =
        deriv (fun w ↦ logDeriv (fun z ↦ θ z (w + ω)) p) q :=
      (deriv_comp_add_const (fun w ↦ logDeriv (fun z ↦ θ z w) p) ω q).symm
    rw [hshift]
    have hev_w : (fun w ↦ logDeriv (fun z ↦ θ z (w + ω)) p) =ᶠ[𝓝 q]
        (fun w ↦ a + logDeriv (fun z ↦ θ z w) p) := by
      filter_upwards [hslice_U, hreg] with w hw ⟨hd, hne⟩
      have hslice_z : ∀ᶠ z in 𝓝 p, (z, w) ∈ U :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually (hUopen.mem_nhds hw)
      have hev_z : (fun z ↦ θ z (w + ω)) =ᶠ[𝓝 p] (fun z ↦ (c w * Complex.exp (a * z)) * θ z w) := by
        filter_upwards [hslice_z] with z hz
        exact hUsub hz
      rw [logDeriv_eventually_eq hev_z]
      have hd_e : DifferentiableAt ℂ (fun z : ℂ ↦ c w * Complex.exp (a * z)) p :=
        (((hasDerivAt_id p).const_mul a).cexp.const_mul (c w)).differentiableAt
      have he_ne : c w * Complex.exp (a * p) ≠ 0 := mul_ne_zero (hc w) (Complex.exp_ne_zero _)
      have hmul := logDeriv_mul (f := fun z ↦ c w * Complex.exp (a * z)) (g := fun z ↦ θ z w) p
        he_ne hne hd_e hd
      rw [hmul, logDeriv_exp_mul_const (c w) a p (hc w)]
    rw [hev_w.deriv_eq, deriv_const_add]
