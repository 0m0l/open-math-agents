import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2.R1 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2
-- Credit: @meat-daemon-404

/-!
# Right-hand logarithmic-derivative lower bound from non-vanishing and rank-order inequality

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H2` (the eventual real-part bound
`finrank ℤ E(K) - 1/2 ≤ Re((x - 1) * logDeriv L x)` as `x → 1⁺`) to two canonical hypotheses:

1. `H1` (Finite meromorphic order at `1`): `meromorphicOrderAt L 1 ≠ ⊤` for any meromorphic
   continuation `L` of `E` over a number field `K`.
2. `H2` (One-sided weak BSD inequality over number fields):
   `(Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1`.

In `main` we prove unconditionally that for any function `L` meromorphic at `1` with finite order
`m : ℤ`, `((x : ℂ) - 1) * logDeriv L (x : ℂ)` converges to `(m : ℂ)` as `x → 1⁺` by expanding
`L z = (z - 1)^m * g z` with `g` analytic and `g 1 ≠ 0`. Since `r - 1/2 < r ≤ m`, the lower
bound holds eventually on `𝓝[>] 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R1

open Filter Topology

/-- Non-vanishing of the meromorphic germ of `L` at `s = 1` over every number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

/-- One-sided weak BSD inequality over every number field `K`: `rank E(K) ≤ ord_{s=1} L(E, s)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

lemma tendsto_sub_one_mul_logDeriv_re {L : ℂ → ℂ} (hL : MeromorphicAt L 1) {m : ℤ}
    (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) :
    Tendsto (fun x : ℝ ↦ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re) (𝓝[>] (1 : ℝ)) (𝓝 (m : ℝ)) := by
  obtain ⟨g, hg, hne, he⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  have hofReal : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_inj.ne.mpr (ne_of_gt hx)
  have hlim_g : Tendsto (fun z : ℂ ↦ (m : ℂ) + (z - 1) * (deriv g z / g z))
      (𝓝[≠] (1 : ℂ)) (𝓝 (m : ℂ)) := by
    have h1 : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
      have h : Tendsto (fun z : ℂ ↦ z - 1) (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ) - 1)) := tendsto_id.sub tendsto_const_nhds
      simpa using h.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℂ ↦ deriv g z / g z) (𝓝[≠] (1 : ℂ)) (𝓝 (deriv g 1 / g 1)) :=
      ((hg.deriv.continuousAt.tendsto.div hg.continuousAt.tendsto hne)).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun z : ℂ ↦ (z - 1) * (deriv g z / g z)) (𝓝[≠] (1 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa using h1.mul h2
    simpa using tendsto_const_nhds.add h3
  have he_nhds : ∀ᶠ z in 𝓝[≠] (1 : ℂ), L =ᶠ[𝓝 z] (fun w ↦ (w - 1) ^ m * g w) := by
    obtain ⟨V, hVU, hVopen, h1V⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
    have hVopen' : IsOpen (V \ {(1 : ℂ)}) := hVopen.sdiff isClosed_singleton
    have hmem : V \ {(1 : ℂ)} ∈ 𝓝[≠] (1 : ℂ) := by
      rw [mem_nhdsWithin]
      exact ⟨V, hVopen, h1V, fun z hz => ⟨hz.1, hz.2⟩⟩
    filter_upwards [hmem] with z hz
    filter_upwards [hVopen'.mem_nhds hz] with w hw
    simpa [smul_eq_mul] using hVU hw.1 hw.2
  have hg_an : ∀ᶠ z in 𝓝[≠] (1 : ℂ), AnalyticAt ℂ g z :=
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hg_ne : ∀ᶠ z in 𝓝[≠] (1 : ℂ), g z ≠ 0 :=
    (hg.continuousAt.tendsto.eventually_ne hne).filter_mono nhdsWithin_le_nhds
  have hcongr : (fun z : ℂ ↦ (z - 1) * logDeriv L z) =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun z : ℂ ↦ (m : ℂ) + (z - 1) * (deriv g z / g z)) := by
    filter_upwards [he_nhds, hg_an, hg_ne, self_mem_nhdsWithin] with z hz_eq hgz hgn hz1
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hpow_d : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ m) ((m : ℂ) * (z - 1) ^ (m - 1)) z := by
      simpa [Function.comp_def] using (hasDerivAt_zpow m (z - 1) (Or.inl hsub)).comp z ((hasDerivAt_id z).sub_const (1 : ℂ))
    have hg_d : HasDerivAt g (deriv g z) z := hgz.differentiableAt.hasDerivAt
    have hprod_d : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ m * g w)
        ((m : ℂ) * (z - 1) ^ (m - 1) * g z + (z - 1) ^ m * deriv g z) z :=
      hpow_d.mul hg_d
    have hL_d : deriv L z = (m : ℂ) * (z - 1) ^ (m - 1) * g z + (z - 1) ^ m * deriv g z := by
      rw [hz_eq.deriv_eq, hprod_d.deriv]
    have hLz : L z = (z - 1) ^ m * g z := hz_eq.self_of_nhds
    have hpow_ne : (z - 1) ^ m ≠ 0 := zpow_ne_zero m hsub
    have hpow_mul : (z - 1) * (z - 1) ^ (m - 1) = (z - 1) ^ m := by
      rw [← zpow_one_add₀ hsub (m - 1), add_sub_cancel]
    simp only [logDeriv_apply, hL_d, hLz]
    field_simp [hpow_ne, hgn]
    calc (z - 1) * ((m : ℂ) * (z - 1) ^ (m - 1) * g z + (z - 1) ^ m * deriv g z)
        = (m : ℂ) * ((z - 1) * (z - 1) ^ (m - 1)) * g z + (z - 1) * (z - 1) ^ m * deriv g z := by
          ring
      _ = (m : ℂ) * (z - 1) ^ m * g z + (z - 1) * (z - 1) ^ m * deriv g z := by rw [hpow_mul]
      _ = (z - 1) ^ m * ((m : ℂ) * g z + (z - 1) * deriv g z) := by ring
  have hlim_L : Tendsto (fun z : ℂ ↦ (z - 1) * logDeriv L z) (𝓝[≠] (1 : ℂ)) (𝓝 (m : ℂ)) :=
    hlim_g.congr' hcongr.symm
  have hlim_re := (Complex.continuous_re.tendsto (m : ℂ)).comp (hlim_L.comp hofReal)
  simpa only [Function.comp_def, Complex.intCast_re] using hlim_re

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4.H2 := by
  intro hnt hord K _ _ _ E _ L hL
  have htop : meromorphicOrderAt L 1 ≠ ⊤ := hnt K E L hL
  let m : ℤ := (meromorphicOrderAt L 1).untop₀
  have hm : meromorphicOrderAt L 1 = (m : WithTop ℤ) := (WithTop.coe_untop₀_of_ne_top htop).symm
  have hle : (Module.finrank ℤ E.Point : ℤ) ≤ m := by
    have h := hord K E L hL
    rw [hm] at h
    exact_mod_cast h
  have hlt : (Module.finrank ℤ E.Point : ℝ) - 1 / 2 < (m : ℝ) := by
    have hle' : (Module.finrank ℤ E.Point : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    linarith
  have hlim := tendsto_sub_one_mul_logDeriv_re (hL.1 1) hm
  filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with x hx
  exact le_of_lt hx

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R1
