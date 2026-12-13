import OMAStatements.S_mo_196114
import Mathlib

namespace OMA.P_mo_196114
open OMA.S_mo_196114 Filter Topology

theorem fac (x : ℂ → ℂ) (hx : AnalyticAt ℂ x 0) (h0 : x 0 = 0) :
    ∃ x1 : ℂ → ℂ, AnalyticAt ℂ x1 0 ∧ ∀ ζ, x ζ = ζ * x1 ζ := by
  obtain ⟨p, hp⟩ := hx
  refine ⟨dslope x 0, hp.has_fpower_series_dslope_fslope.analyticAt, fun ζ => ?_⟩
  have := sub_smul_dslope x 0 ζ
  rw [h0, sub_zero, sub_zero, smul_eq_mul] at this
  exact this.symm

noncomputable def D (p : C4) : C4 →L[ℂ] ℂ :=
  ((((2 : ℕ) : ℂ) * p 0 ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0 +
    (((4 : ℕ) : ℂ) * p 1 ^ (4 - 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1) +
    (((4 : ℕ) : ℂ) * p 2 ^ (4 - 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2 +
    (((3 : ℕ) : ℂ) * p 3 ^ (3 - 1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3

theorem hd (p : C4) : HasFDerivAt g (D p) p := by
  have h0 := (hasDerivAt_pow 2 (p 0)).comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℂ) 0 p)
  have h1 := (hasDerivAt_pow 4 (p 1)).comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℂ) 1 p)
  have h2 := (hasDerivAt_pow 4 (p 2)).comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℂ) 2 p)
  have h3 := (hasDerivAt_pow 3 (p 3)).comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℂ) 3 p)
  exact ((h0.add h1).add h2).add h3

theorem fd (p : C4) : fderiv ℂ g p = D p := (hd p).fderiv

end OMA.P_mo_196114

open OMA.S_mo_196114 OMA.P_mo_196114 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  have hD0 : fderiv ℂ g 0 = 0 := by
    rw [fd]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [D]
  refine ⟨by simp [g], hD0, ?_, ?_, ?_⟩
  · intro p _ hp
    rw [fd] at hp
    have e : ∀ i : Fin 4, D p (Pi.single i 1) = 0 := fun i => by rw [hp]; rfl
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp [D, Pi.single_apply] at e0 e1 e2 e3
    funext i
    fin_cases i <;> simp_all
  · intro t
    refine ⟨fun _ => t, ?_, rfl⟩
    show fderiv ℂ g 0 (fun _ => t) = 0
    rw [hD0]
    rfl
  · rintro ⟨f, hf, hf0, hev⟩
    have hx : AnalyticAt ℂ (fun ζ => f ζ 0) 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0).analyticAt _).comp hf
    have hy : AnalyticAt ℂ (fun ζ => f ζ 1) 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1).analyticAt _).comp hf
    have hz : AnalyticAt ℂ (fun ζ => f ζ 2) 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2).analyticAt _).comp hf
    obtain ⟨x1, hx1, ex⟩ := fac _ hx (by simp [hf0])
    obtain ⟨y1, hy1, ey⟩ := fac _ hy (by simp [hf0])
    obtain ⟨z1, hz1, ez⟩ := fac _ hz (by simp [hf0])
    have hev' : ∀ᶠ ζ in 𝓝[≠] (0:ℂ), x1 ζ ^ 2 + ζ ^ 2 * (y1 ζ ^ 4 + z1 ζ ^ 4) + ζ = 0 := by
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with ζ hζ hne
      obtain ⟨hg, hh⟩ := hζ
      simp only [g, h] at hg hh
      have ex' : f ζ 0 = ζ * x1 ζ := ex ζ
      have ey' : f ζ 1 = ζ * y1 ζ := ey ζ
      have ez' : f ζ 2 = ζ * z1 ζ := ez ζ
      rw [hh, ex', ey', ez'] at hg
      have : ζ ^ 2 * (x1 ζ ^ 2 + ζ ^ 2 * (y1 ζ ^ 4 + z1 ζ ^ 4) + ζ) = 0 := by
        rw [← hg]; ring
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hne)
    have hc : ContinuousAt (fun ζ : ℂ => x1 ζ ^ 2 + ζ ^ 2 * (y1 ζ ^ 4 + z1 ζ ^ 4) + ζ) 0 :=
      ((hx1.continuousAt.pow 2).add ((continuousAt_id.pow 2).mul
        ((hy1.continuousAt.pow 4).add (hz1.continuousAt.pow 4)))).add continuousAt_id
    have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    have h1 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev'.mono fun ζ h => h.symm))
    have hx10 : x1 0 = 0 := by
      simp only [zero_pow two_ne_zero, zero_mul, add_zero] at h1
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h1
    obtain ⟨x2, hx2, ex2⟩ := fac x1 hx1 hx10
    have hev2 : ∀ᶠ ζ in 𝓝[≠] (0:ℂ), ζ * (x2 ζ ^ 2 + y1 ζ ^ 4 + z1 ζ ^ 4) + 1 = 0 := by
      filter_upwards [hev', self_mem_nhdsWithin] with ζ hζ hne
      rw [ex2 ζ] at hζ
      have : ζ * (ζ * (x2 ζ ^ 2 + y1 ζ ^ 4 + z1 ζ ^ 4) + 1) = 0 := by
        rw [← hζ]; ring
      exact (mul_eq_zero.mp this).resolve_left hne
    have hc2 : ContinuousAt (fun ζ : ℂ => ζ * (x2 ζ ^ 2 + y1 ζ ^ 4 + z1 ζ ^ 4) + 1) 0 :=
      (continuousAt_id.mul (((hx2.continuousAt.pow 2).add (hy1.continuousAt.pow 4)).add
        (hz1.continuousAt.pow 4))).add continuousAt_const
    have hlim2 := hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    have h2 := tendsto_nhds_unique hlim2 (tendsto_const_nhds.congr' (hev2.mono fun ζ h => h.symm))
    simp at h2
