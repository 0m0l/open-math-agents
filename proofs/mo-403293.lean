import OMAStatements.S_mo_403293
import Mathlib

namespace OMA.MO403293

open OMA.S_mo_403293

open OMA.S_mo_403293

open Set Real Filter
open scoped Topology

theorem second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x : ℝ} (hmin : IsLocalMin f x)
    (hf : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra hneg
  have hneg' : deriv (deriv f) x < 0 := not_le.mp hneg
  have hd0 : deriv f x = 0 := hmin.deriv_eq_zero
  have hmax : IsLocalMax f x := isLocalMax_of_deriv_deriv_neg hneg' hd0 hf
  have hconst : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmin, hmax] with y h1 h2
    exact le_antisymm h2 h1
  have h1 : deriv f =ᶠ[𝓝 x] deriv (fun _ : ℝ => f x) := hconst.deriv
  have h2 : deriv (deriv f) x = deriv (deriv (fun _ : ℝ => f x)) x := h1.deriv_eq
  rw [h2] at hneg'
  simp at hneg'

theorem deriv_nonpos_of_min_left {f : ℝ → ℝ} {a x : ℝ} (hax : a < x)
    (hd : DifferentiableAt ℝ f x) (hmin : ∀ y ∈ Icc a x, f x ≤ f y) : deriv f x ≤ 0 := by
  by_contra hpos
  have hpos' : 0 < deriv f x := not_le.mp hpos
  have ht : Tendsto (slope f x) (𝓝[≠] x) (𝓝 (deriv f x)) :=
    hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hev : ∀ᶠ y in 𝓝[≠] x, 0 < slope f x y := ht.eventually (lt_mem_nhds hpos')
  have hmono : 𝓝[<] x ≤ 𝓝[≠] x := nhdsWithin_mono x (fun y hy => ne_of_lt hy)
  have hev2 : ∀ᶠ y in 𝓝[<] x, 0 < slope f x y := hev.filter_mono hmono
  have hev3 : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo a x := Ioo_mem_nhdsLT hax
  obtain ⟨y, hy1, hy2⟩ := (hev2.and hev3).exists
  have h1 : f x ≤ f y := hmin y ⟨hy2.1.le, hy2.2.le⟩
  rw [slope_def_field] at hy1
  have h2 : (f y - f x) / (y - x) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hy2.2])
  linarith

theorem main' : 
    ∀ γ : ℝ, 0 < γ → ∀ ε : ℝ, 0 ≤ ε →
    ¬ ∃ u : ℝ → ℝ → ℝ, MO403293Solution γ ε u
    := by
  intro γ hγ ε hε
  rintro ⟨u, hc, hnn, -, hb, hpde⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 / (2 + 4 * ε) := ⟨_, rfl⟩
  have h24 : (0 : ℝ) < 2 + 4 * ε := by linarith
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos one_pos h24
  have hlam1 : lam + 2 * lam * ε < 1 := by
    have h1 : lam * (2 + 4 * ε) = 1 := by
      rw [hlam]
      exact div_mul_cancel₀ 1 h24.ne'
    nlinarith
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  -- a radius close to the boundary where the solution is small on the ray ψ = π
  have hcw : ContinuousWithinAt (fun p : ℝ × ℝ => u p.1 p.2) (Ioc 0 1 ×ˢ univ) ((1 : ℝ), π) :=
    hc (1, π) ⟨⟨zero_lt_one, le_refl 1⟩, mem_univ _⟩
  obtain ⟨r1, hr1a, hr1b, hr1c⟩ : ∃ r1 : ℝ, 3 / 4 ≤ r1 ∧ r1 < 1 ∧ u r1 π < lam / 4 := by
    obtain ⟨d, hd, h2⟩ := Metric.continuousWithinAt_iff.mp hcw (lam / 4) (by linarith)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max (3 / 4) (1 - d / 2) := ⟨_, rfl⟩
    have hm1 : 3 / 4 ≤ m := by
      rw [hm]
      exact le_max_left _ _
    have hm2 : 1 - d / 2 ≤ m := by
      rw [hm]
      exact le_max_right _ _
    have hm3 : m < 1 := by
      rw [hm]
      exact max_lt (by norm_num) (by linarith)
    refine ⟨m, hm1, hm3, ?_⟩
    have hmem : ((m, π) : ℝ × ℝ) ∈ (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
      ⟨⟨by linarith, hm3.le⟩, mem_univ _⟩
    have hdist : dist ((m, π) : ℝ × ℝ) ((1 : ℝ), π) < d := by
      rw [Prod.dist_eq]
      show max (dist m 1) (dist π π) < d
      rw [dist_self, Real.dist_eq, max_eq_left (abs_nonneg _), abs_lt]
      constructor <;> linarith
    have h5 : dist (u m π) (u 1 π) < lam / 4 := h2 hmem hdist
    rw [Real.dist_eq, hb π, sub_zero] at h5
    exact (abs_lt.mp h5).2
  -- minimise the barrier function on a compact rectangle
  have hK : IsCompact (Icc (1 / 2 : ℝ) r1 ×ˢ Icc (π - 1) (π + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (1 / 2 : ℝ) r1 ×ˢ Icc (π - 1) (π + 1) ⊆ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro p hp
    have h1 : 1 / 2 ≤ p.1 := hp.1.1
    have h2 : p.1 ≤ r1 := hp.1.2
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hgc : ContinuousOn
      (fun p : ℝ × ℝ => u p.1 p.2 - lam * (p.1 - 1 / 2) + lam * ((p.2 - π) * (p.2 - π)))
      (Icc (1 / 2 : ℝ) r1 ×ˢ Icc (π - 1) (π + 1)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2)
        (Icc (1 / 2 : ℝ) r1 ×ˢ Icc (π - 1) (π + 1)) := hc.mono hsub
    have h2 : Continuous (fun p : ℝ × ℝ => lam * (p.1 - 1 / 2)) := by fun_prop
    have h3 : Continuous (fun p : ℝ × ℝ => lam * ((p.2 - π) * (p.2 - π))) := by fun_prop
    exact (h1.sub h2.continuousOn).add h3.continuousOn
  have hKne : (Icc (1 / 2 : ℝ) r1 ×ˢ Icc (π - 1) (π + 1)).Nonempty :=
    ⟨(r1, π), ⟨⟨by linarith, le_refl _⟩, ⟨by linarith, by linarith⟩⟩⟩
  obtain ⟨⟨rs, ps⟩, hmem, hmin⟩ := hK.exists_isMinOn hKne hgc
  have hrs1 : 1 / 2 ≤ rs := hmem.1.1
  have hrs2 : rs ≤ r1 := hmem.1.2
  have hps1 : π - 1 ≤ ps := hmem.2.1
  have hps2 : ps ≤ π + 1 := hmem.2.2
  have hmin' : ∀ r ψ : ℝ, 1 / 2 ≤ r → r ≤ r1 → π - 1 ≤ ψ → ψ ≤ π + 1 →
      u rs ps - lam * (rs - 1 / 2) + lam * ((ps - π) * (ps - π))
        ≤ u r ψ - lam * (r - 1 / 2) + lam * ((ψ - π) * (ψ - π)) := by
    intro r ψ h1 h2 h3 h4
    exact isMinOn_iff.mp hmin (r, ψ) ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hneg : u rs ps - lam * (rs - 1 / 2) + lam * ((ps - π) * (ps - π)) < 0 := by
    have h := hmin' r1 π (by linarith) le_rfl (by linarith) (by linarith)
    have h2 : 0 ≤ lam * (r1 - 3 / 4) := mul_nonneg hlam0.le (by linarith)
    rw [sub_self, mul_zero, mul_zero, add_zero] at h
    nlinarith
  have hu0 : 0 ≤ u rs ps := hnn rs ⟨by linarith, by linarith⟩ ps
  have hsq0 : 0 ≤ lam * ((ps - π) * (ps - π)) := mul_nonneg hlam0.le (mul_self_nonneg _)
  have hrs3 : 1 / 2 < rs := by
    by_contra h
    have h1 : 0 ≤ lam * (1 / 2 - rs) := mul_nonneg hlam0.le (by linarith [not_lt.mp h])
    nlinarith
  have hsq : (ps - π) * (ps - π) < 1 / 2 := by
    have h1 : lam * ((ps - π) * (ps - π)) < lam * (1 / 2) := by
      have h2 : 0 ≤ lam * (1 - rs) := mul_nonneg hlam0.le (by linarith)
      nlinarith
    exact lt_of_mul_lt_mul_left h1 hlam0.le
  have hps3 : π - 1 < ps := by
    by_contra h
    have h1 : ps - π ≤ -1 := by linarith [not_lt.mp h]
    nlinarith
  have hps4 : ps < π + 1 := by
    by_contra h
    have h1 : 1 ≤ ps - π := by linarith [not_lt.mp h]
    nlinarith
  have hrsI : rs ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hdr, -, hdd, heq⟩ := hpde rs hrsI ps
  -- the angular direction: first and second order conditions
  have hq : ∀ ψ : ℝ, HasDerivAt (fun ψ : ℝ => lam * ((ψ - π) * (ψ - π)))
      (lam * (1 * (ψ - π) + (ψ - π) * 1)) ψ :=
    fun ψ => (((hasDerivAt_id' ψ).sub_const π).mul ((hasDerivAt_id' ψ).sub_const π)).const_mul lam
  have hF : ∀ ψ : ℝ, HasDerivAt (fun ψ => u rs ψ + lam * ((ψ - π) * (ψ - π)))
      (deriv (u rs) ψ + lam * (1 * (ψ - π) + (ψ - π) * 1)) ψ :=
    fun ψ => ((hpde rs hrsI ψ).2.1.hasDerivAt).add (hq ψ)
  have hlm : IsLocalMin (fun ψ => u rs ψ + lam * ((ψ - π) * (ψ - π))) ps := by
    filter_upwards [Icc_mem_nhds hps3 hps4] with ψ hψ
    have h := hmin' rs ψ hrs1 hrs2 hψ.1 hψ.2
    show u rs ps + lam * ((ps - π) * (ps - π)) ≤ u rs ψ + lam * ((ψ - π) * (ψ - π))
    linarith
  have hB : deriv (u rs) ps + lam * (1 * (ps - π) + (ps - π) * 1) = 0 :=
    (hF ps).deriv.symm.trans hlm.deriv_eq_zero
  have hC : -(2 * lam * ε) ≤ ε * deriv (deriv (u rs)) ps := by
    rcases hε.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hdF : deriv (fun ψ => u rs ψ + lam * ((ψ - π) * (ψ - π))) =
          fun ψ => deriv (u rs) ψ + lam * (1 * (ψ - π) + (ψ - π) * 1) :=
        funext fun ψ => (hF ψ).deriv
      have h2 := second_deriv_nonneg_of_isLocalMin hlm (hF ps).continuousAt
      rw [hdF] at h2
      have hlin : HasDerivAt (fun ψ : ℝ => lam * (1 * (ψ - π) + (ψ - π) * 1))
          (lam * (1 * 1 + 1 * 1)) ps :=
        ((((hasDerivAt_id' ps).sub_const π).const_mul 1).add
          (((hasDerivAt_id' ps).sub_const π).mul_const 1)).const_mul lam
      have h3 : HasDerivAt (fun ψ => deriv (u rs) ψ + lam * (1 * (ψ - π) + (ψ - π) * 1))
          (deriv (deriv (u rs)) ps + lam * (1 * 1 + 1 * 1)) ps :=
        ((hdd hpos).hasDerivAt).add hlin
      rw [h3.deriv] at h2
      nlinarith [mul_nonneg hpos.le h2]
  -- the radial direction: one-sided condition
  have hG : HasDerivAt (fun s => u s ps - lam * (s - 1 / 2))
      (deriv (fun s => u s ps) rs - lam * 1) rs :=
    hdr.hasDerivAt.sub (((hasDerivAt_id' rs).sub_const (1 / 2)).const_mul lam)
  have hA0 : deriv (fun s => u s ps - lam * (s - 1 / 2)) rs ≤ 0 := by
    refine deriv_nonpos_of_min_left hrs3 hG.differentiableAt ?_
    intro y hy
    have h := hmin' y ps hy.1 (hy.2.trans hrs2) hps1 hps2
    show u rs ps - lam * (rs - 1 / 2) ≤ u y ps - lam * (y - 1 / 2)
    linarith
  rw [hG.deriv] at hA0
  -- signs of the trigonometric coefficients
  have hcos : cos ps < 0 := by
    have h1 : 0 < cos (ps - π) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [Real.cos_sub_pi] at h1
    linarith
  have hsin : 0 ≤ (ps - π) * sin (ps - π) := by
    rcases le_total 0 (ps - π) with h | h
    · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))
    · exact mul_nonneg_of_nonpos_of_nonpos h
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith))
  rw [Real.sin_sub_pi] at hsin
  have hBval : deriv (u rs) ps = -(lam * (1 * (ps - π) + (ps - π) * 1)) := by linarith
  have hsB : 0 ≤ sin ps * deriv (u rs) ps := by
    rw [hBval]
    nlinarith [mul_nonneg hlam0.le hsin]
  have hrs0 : 0 < rs := by linarith
  have hmid : 0 ≤ γ / rs * (sin ps * deriv (u rs) ps) :=
    mul_nonneg (div_pos hγ hrs0).le hsB
  have h1 : 0 ≤ cos ps * (deriv (fun s => u s ps) rs - lam * 1) :=
    mul_nonneg_of_nonpos_of_nonpos hcos.le hA0
  have h2 : 0 ≤ lam * (cos ps + 1) :=
    mul_nonneg hlam0.le (by linarith [Real.neg_one_le_cos ps])
  nlinarith [heq, hC, hlam1, h1, h2, hmid]

end OMA.MO403293

theorem OMA.solution : type_of% @OMA.S_mo_403293.main := by
  exact OMA.MO403293.main'
