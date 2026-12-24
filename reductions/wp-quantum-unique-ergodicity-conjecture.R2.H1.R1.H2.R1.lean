import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1
import Mathlib

/-!
Quantum unique ergodicity in dimension `d ≥ 3`: codimension-one obstruction.

Target: `OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1.H2` (`3 ≤ d`, `1 ≤ e`).

Proved unconditionally: for `e ≤ d + 1` the hypotheses are contradictory. A compact
`d`-manifold smoothly embedded in `ℝ^e` with `e ≤ d + 1` has no point where the Gauss-equation
numerator `⟪B(u,u), B(v,v)⟫ - ‖B(u,v)‖²` is negative for all independent `u, v`. Proof (farthest
point lemma): at a point `x₀` maximizing `‖embed x‖`, in the chart at `x₀` write
`F = embed ∘ chart.symm` and `N = F z₀`. First-order optimality gives `N ⊥ range (DF)`, and the
second-order test along lines gives `‖DF u‖² + ⟪N, D²F(u,u)⟫ ≤ 0`. So `⟪N, B(u,u)⟫ < 0` for `u ≠ 0`,
because `DF` is injective (read off from the immersion normal form). The normal space
`(range DF)ᗮ` has dimension `e - d ≤ 1`, hence equals `span {N}`. Then the Gauss numerator equals
`(b₁₁ b₂₂ - b₁₂²)/‖N‖² ≥ 0` for the negative semidefinite form `b(u,v) = ⟪N, D²F(u,v)⟫`.

Remaining cases:
1. `H1`: codimension between 2 and `d - 1` (`d + 2 ≤ e ≤ 2d - 1`, the range of Otsuki's lemma).
2. `H2`: codimension at least `d` (`e ≥ 2d`).
-/

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H2_R1

open Filter Topology Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold RealInnerProductSpace

private theorem second_deriv_nonpos {g g' : ℝ → ℝ} {c : ℝ} (hmax : IsLocalMax g 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (g' t) t) (h2 : HasDerivAt g' c 0) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have hg0 : g' 0 = 0 := hmax.hasDerivAt_eq_zero hd.self_of_nhds
  have hslope := h2.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g' t := by
    have := hslope.eventually (lt_mem_nhds hc)
    filter_upwards [this, self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    have htp : (0:ℝ) < t := htpos
    exact (pos_iff_pos_of_mul_pos ht).mp (inv_pos.mpr htp)
  have hall : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g' t ∧ HasDerivAt g (g' t) t ∧ g t ≤ g 0 :=
    hpos.and ((hd.filter_mono nhdsWithin_le_nhds).and (Filter.Eventually.filter_mono nhdsWithin_le_nhds hmax))
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  have hε0 : (0:ℝ) < ε := hε
  set t := ε / 2 with ht
  have ht0 : 0 < t := by positivity
  have htε : t < ε := by linarith
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h; exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hsub ⟨h, lt_of_le_of_lt hs.2 htε⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g g' ht0 hcont
    (fun s hs => (hsub ⟨hs.1, hs.2.trans htε⟩).2.1)
  have h1 := (hsub ⟨hξ.1, hξ.2.trans htε⟩).1
  have h3 := (hsub ⟨ht0, htε⟩).2.2
  rw [hξeq, sub_zero] at h1
  have : 0 < g t - g 0 := by
    have := mul_pos h1 ht0
    rwa [div_mul_cancel₀ _ ht0.ne'] at this
  linarith


private theorem gauss_nonneg {d e : ℕ} (he : e ≤ d + 1) (D : Coordinates d →L[ℝ] EuclideanSpace ℝ (Fin e))
    (hD : Function.Injective D) (D2 : Coordinates d →L[ℝ] Coordinates d →L[ℝ] EuclideanSpace ℝ (Fin e))
    (hsymm : ∀ u v, D2 u v = D2 v u) (N : EuclideanSpace ℝ (Fin e))
    (hN : ∀ w, ⟪N, D w⟫ = 0) (h2 : ∀ u, ‖D u‖ ^ 2 + ⟪N, D2 u u⟫ ≤ 0) (u v : Coordinates d) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    let K := LinearMap.range D.toLinearMap
    let B := fun a b => D2 a b - K.starProjection (D2 a b)
    0 ≤ ⟪B u u, B v v⟫ - ‖B u v‖ ^ 2 := by
  intro K B
  have hK : Module.finrank ℝ K = d := by
    have := LinearMap.finrank_range_of_inj (f := D.toLinearMap) hD
    simpa using this
  have hW : Module.finrank ℝ Kᗮ ≤ 1 := by
    have := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hK] at this
    omega
  have hNW : N ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    rw [real_inner_comm]; exact hN w
  have hBW : ∀ a b, B a b ∈ Kᗮ := fun a b => K.sub_starProjection_mem_orthogonal _
  have hq : ∀ a b, ⟪N, B a b⟫ = ⟪N, D2 a b⟫ := by
    intro a b
    simp only [B, inner_sub_right]
    rw [real_inner_comm (K.starProjection _) N,
      Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem _) hNW, sub_zero]
  have hDpos : ∀ w, w ≠ 0 → 0 < ‖D w‖ ^ 2 := by
    intro w hw
    have : D w ≠ 0 := fun h => hw (hD (by rw [h, map_zero]))
    positivity
  have hneg : ∀ w, w ≠ 0 → ⟪N, D2 w w⟫ < 0 := fun w hw => by linarith [h2 w, hDpos w hw]
  have hN0 : N ≠ 0 := by
    intro h; have := hneg u hu; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
  -- Kᗮ is the line spanned by N
  have hspan : Kᗮ = Submodule.span ℝ {N} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem]; exact hNW
    · rw [finrank_span_singleton hN0]; exact hW
  have hline : ∀ y ∈ Kᗮ, y = (⟪N, y⟫ / ‖N‖ ^ 2) • N := by
    intro y hy
    rw [hspan, Submodule.mem_span_singleton] at hy
    obtain ⟨a, rfl⟩ := hy
    have hn : ‖N‖ ^ 2 ≠ 0 := by positivity
    rw [inner_smul_right, real_inner_self_eq_norm_sq, mul_div_assoc, div_self hn, mul_one]
  set b11 := ⟪N, D2 u u⟫
  set b22 := ⟪N, D2 v v⟫
  set b12 := ⟪N, D2 u v⟫
  have hexp : ⟪B u u, B v v⟫ - ‖B u v‖ ^ 2 = (b11 * b22 - b12 ^ 2) / ‖N‖ ^ 2 := by
    rw [hline _ (hBW u u), hline _ (hBW v v), hline _ (hBW u v), hq, hq, hq]
    rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hr : ‖N‖ ≠ 0 := norm_ne_zero_iff.mpr hN0
    generalize ‖N‖ = r at hr ⊢
    field_simp
    ring
  rw [hexp]
  apply div_nonneg _ (by positivity)
  -- negative semidefiniteness along b22 • u - b12 • v
  have hb22 : b22 < 0 := hneg v hv
  have hq2 : ∀ s t : ℝ, ⟪N, D2 (s • u + t • v) (s • u + t • v)⟫ =
      s ^ 2 * b11 + 2 * s * t * b12 + t ^ 2 * b22 := by
    intro s t
    simp only [b11, b12, b22]
    simp [inner_add_right, inner_smul_right, hsymm v u]
    ring
  have hsemi : ∀ s t : ℝ, s ^ 2 * b11 + 2 * s * t * b12 + t ^ 2 * b22 ≤ 0 := by
    intro s t
    rw [← hq2]
    have := h2 (s • u + t • v)
    nlinarith [sq_nonneg ‖D (s • u + t • v)‖]
  have := hsemi b22 (-b12)
  nlinarith

private theorem farthest {d e : ℕ} (F : Coordinates d → EuclideanSpace ℝ (Fin e)) (z₀ : Coordinates d)
    (hF : ContDiffAt ℝ 3 F z₀) (hmax : IsLocalMax (fun z => ⟪F z, F z⟫) z₀) :
    (∀ w, ⟪F z₀, fderiv ℝ F z₀ w⟫ = 0) ∧
    (∀ u, ‖fderiv ℝ F z₀ u‖ ^ 2 + ⟪F z₀, fderiv ℝ (fderiv ℝ F) z₀ u u⟫ ≤ 0) ∧
    (∀ u v, fderiv ℝ (fderiv ℝ F) z₀ u v = fderiv ℝ (fderiv ℝ F) z₀ v u) ∧
    (∀ u v, fderiv ℝ (fun w => fderiv ℝ F w v) z₀ u = fderiv ℝ (fderiv ℝ F) z₀ u v) := by
  have hev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 3 F z := hF.eventually (by simp)
  have hdiff : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (fderiv ℝ F z) z :=
    hev.mono fun z hz => (hz.differentiableAt (by norm_num)).hasFDerivAt
  have hF2 : ContDiffAt ℝ 2 (fderiv ℝ F) z₀ := hF.fderiv_right (by norm_num)
  have hDd : DifferentiableAt ℝ (fderiv ℝ F) z₀ := hF2.differentiableAt (by norm_num)
  have happ : ∀ u v, fderiv ℝ (fun w => fderiv ℝ F w v) z₀ u = fderiv ℝ (fderiv ℝ F) z₀ u v := by
    intro u v
    rw [fderiv_clm_apply hDd (differentiableAt_const v)]
    simp
  refine ⟨?_, ?_, ?_, happ⟩
  · intro w
    have h0 := hmax.fderiv_eq_zero
    have hd := (hdiff.self_of_nhds).inner ℝ (hdiff.self_of_nhds)
    rw [hd.fderiv] at h0
    have := congrArg (fun L => L w) h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at this
    rw [real_inner_comm (F z₀)] at this
    change _ = (0:ℝ) at this
    linarith
  · intro u
    let p : ℝ → Coordinates d := fun t => z₀ + t • u
    have hp : ∀ t, HasDerivAt p u t := fun t => by
      simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const u).const_add z₀
    have hp0 : p 0 = z₀ := by simp [p]
    have hpt : Tendsto p (𝓝 0) (𝓝 z₀) := by
      have := (hp 0).continuousAt.tendsto; rwa [hp0] at this
    let g : ℝ → ℝ := fun t => ⟪F (p t), F (p t)⟫
    let g' : ℝ → ℝ := fun t => 2 * ⟪F (p t), fderiv ℝ F (p t) u⟫
    have hgmax : IsLocalMax g 0 := by
      have := hpt.eventually hmax
      filter_upwards [this] with t ht
      simpa [g, hp0] using ht
    have hgd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (g' t) t := by
      filter_upwards [hpt.eventually hdiff] with t ht
      have hA : HasDerivAt (fun s => F (p s)) (fderiv ℝ F (p t) u) t :=
        ht.comp_hasDerivAt t (hp t)
      refine (hA.inner ℝ hA).congr_deriv ?_
      simp only [g']
      rw [real_inner_comm (fderiv ℝ F (p t) u)]; ring
    have hA0 : HasDerivAt (fun s => F (p s)) (fderiv ℝ F z₀ u) 0 := by
      have h' : HasFDerivAt F (fderiv ℝ F z₀) (p 0) := by rw [hp0]; exact hdiff.self_of_nhds
      exact h'.comp_hasDerivAt (0:ℝ) (hp 0)
    have hB0 : HasDerivAt (fun s => fderiv ℝ F (p s) u)
        (fderiv ℝ (fun w => fderiv ℝ F w u) z₀ u) 0 := by
      have hdB : DifferentiableAt ℝ (fun w => fderiv ℝ F w u) z₀ :=
        hDd.clm_apply (differentiableAt_const u)
      have h' : HasFDerivAt (fun w => fderiv ℝ F w u)
          (fderiv ℝ (fun w => fderiv ℝ F w u) z₀) (p 0) := by rw [hp0]; exact hdB.hasFDerivAt
      exact h'.comp_hasDerivAt (0:ℝ) (hp 0)
    have hg'0 := (hA0.inner ℝ hB0).const_mul 2
    simp only [hp0] at hg'0
    have hc := second_deriv_nonpos hgmax hgd hg'0
    rw [happ] at hc
    rw [← real_inner_self_eq_norm_sq]
    rw [real_inner_comm (fderiv ℝ F z₀ u) (fderiv ℝ F z₀ u)] at hc
    linarith
  · exact fun u v => (hF.isSymmSndFDerivAt (by norm_num [minSmoothness])) u v

private theorem immersion_inj {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    (embed : M → Ambient e)
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed) (x₀ : M) :
    ContDiffAt ℝ ∞ (embed ∘ (chartAt (Coordinates d) x₀).symm) (chartAt (Coordinates d) x₀ x₀) ∧
    Function.Injective
      (fderiv ℝ (embed ∘ (chartAt (Coordinates d) x₀).symm) (chartAt (Coordinates d) x₀ x₀)) := by
  set c := chartAt (Coordinates d) x₀ with hc
  set z₀ := c x₀ with hz₀
  have hx₀ : x₀ ∈ c.source := mem_chart_source _ x₀
  have hz₀t : z₀ ∈ c.target := c.map_source hx₀
  have hcz : c.symm z₀ = x₀ := c.left_inv hx₀
  have h := hemb.isImmersion.isImmersionAt x₀
  set φ := h.domChart
  set ψ := h.codChart
  have hφ := h.domChart_mem_maximalAtlas
  have hψ := h.codChart_mem_maximalAtlas
  have hxφ : x₀ ∈ φ.source := h.mem_domChart_source
  have hxψ : embed x₀ ∈ ψ.source := h.mem_codChart_source
  have hsymm : ContMDiffAt 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) ∞ c.symm z₀ :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz₀t)
  -- F = embed ∘ c.symm is smooth at z₀
  have hF : ContDiffAt ℝ ∞ (embed ∘ c.symm) z₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hemb.isImmersion.contMDiff (c.symm z₀)).comp z₀ hsymm
  -- τ = φ ∘ c.symm is smooth at z₀
  have hτ : ContDiffAt ℝ ∞ (φ ∘ c.symm) z₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp z₀ ?_ hsymm
    rw [hcz]
    exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hxφ)
  -- τ' = c ∘ φ.symm is smooth at φ x₀
  have hτ' : ContDiffAt ℝ ∞ (c ∘ φ.symm) (φ x₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp (φ x₀) ?_
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hxφ)))
    rw [φ.left_inv hxφ]
    exact contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx₀)
  have hψd : ContDiffAt ℝ ∞ ψ (embed x₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hxψ)
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the neighbourhood where everything is defined
  have hnb : ∀ᶠ z in 𝓝 z₀, z ∈ c.target ∧ c.symm z ∈ φ.source := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ c.target := c.open_target.mem_nhds hz₀t
    have hcont : ContinuousAt c.symm z₀ := c.continuousAt_symm hz₀t
    have h2 : ∀ᶠ z in 𝓝 z₀, c.symm z ∈ φ.source :=
      hcont.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [hcz]; exact hxφ))
    exact h1.and h2
  let L : Coordinates d →L[ℝ] Ambient e :=
    (h.equiv : _ →L[ℝ] Ambient e).comp (ContinuousLinearMap.inl ℝ (Coordinates d) h.complement)
  have hL : Function.Injective L := by
    intro a b hab
    have := h.equiv.injective hab
    exact (Prod.ext_iff.mp this).1
  have hE1 : (ψ ∘ (embed ∘ c.symm)) =ᶠ[𝓝 z₀] (L ∘ (φ ∘ c.symm)) := by
    filter_upwards [hnb] with z hz
    have hy : φ (c.symm z) ∈ (φ.extend 𝓘(ℝ, Coordinates d)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      simp only [modelWithCornersSelf_coe_symm, Set.preimage_id_eq]
      exact ⟨φ.map_source hz.2, by simp⟩
    have := h.writtenInCharts hy
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at this
    have e : h.domChart.symm (φ (c.symm z)) = c.symm z := φ.left_inv hz.2
    rw [e] at this
    show h.codChart (embed (c.symm z)) = L (φ (c.symm z))
    rw [this]; rfl
  have hE2 : (c ∘ φ.symm) ∘ (φ ∘ c.symm) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hnb] with z hz
    simp [φ.left_inv hz.2, c.right_inv hz.1]
  refine ⟨hF, ?_⟩
  set DF := fderiv ℝ (embed ∘ c.symm) z₀
  have hDF : HasFDerivAt (embed ∘ c.symm) DF z₀ := (hF.differentiableAt hne).hasFDerivAt
  have hDτ := (hτ.differentiableAt hne).hasFDerivAt
  have hDτ' := (hτ'.differentiableAt hne).hasFDerivAt
  have hDψ := (hψd.differentiableAt hne).hasFDerivAt
  have hFz : (embed ∘ c.symm) z₀ = embed x₀ := by simp [hcz]
  have hτz : (φ ∘ c.symm) z₀ = φ x₀ := by simp [hcz]
  have hc1 : HasFDerivAt (ψ ∘ (embed ∘ c.symm))
      ((fderiv ℝ ψ (embed x₀)).comp DF) z₀ := by
    have hDψ' : HasFDerivAt ψ (fderiv ℝ ψ (embed x₀)) ((embed ∘ c.symm) z₀) := by
      rw [hFz]; exact hDψ
    exact hDψ'.comp z₀ hDF
  have hc2 : HasFDerivAt (ψ ∘ (embed ∘ c.symm))
      (L.comp (fderiv ℝ (φ ∘ c.symm) z₀)) z₀ :=
    (L.hasFDerivAt.comp z₀ hDτ).congr_of_eventuallyEq hE1
  have hc3 : HasFDerivAt ((c ∘ φ.symm) ∘ (φ ∘ c.symm))
      ((fderiv ℝ (c ∘ φ.symm) (φ x₀)).comp (fderiv ℝ (φ ∘ c.symm) z₀)) z₀ := by
    have hDτ'' : HasFDerivAt (c ∘ φ.symm) (fderiv ℝ (c ∘ φ.symm) (φ x₀)) ((φ ∘ c.symm) z₀) := by
      rw [hτz]; exact hDτ'
    exact hDτ''.comp z₀ hDτ
  have hc4 : HasFDerivAt ((c ∘ φ.symm) ∘ (φ ∘ c.symm)) (ContinuousLinearMap.id ℝ _) z₀ :=
    (hasFDerivAt_id z₀).congr_of_eventuallyEq hE2
  have e12 := hc1.unique hc2
  have e34 := hc3.unique hc4
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 : L (fderiv ℝ (φ ∘ c.symm) z₀ u) = 0 := by
    have := congrArg (fun T => T u) e12
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [← this]; simp [hu]
  have h2 : fderiv ℝ (φ ∘ c.symm) z₀ u = 0 := hL (by rw [h1, map_zero])
  have := congrArg (fun T => T u) e34
  simp only [ContinuousLinearMap.comp_apply, h2, map_zero] at this
  simpa using this.symm

private theorem low_codim_false {d e : ℕ} (hd : 2 ≤ d) (he : e ≤ d + 1) {M : Type} [TopologicalSpace M]
    [CompactSpace M] [Nonempty M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] (embed : M → Ambient e)
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    (hneg : NegativelyCurved (d := d) embed) : False := by
  have hcont : Continuous embed := hemb.isEmbedding.continuous
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((hcont.inner hcont).continuousOn : ContinuousOn (fun x => ⟪embed x, embed x⟫) Set.univ)
  set c := chartAt (Coordinates d) x₀ with hc
  have hcz : c.symm (c x₀) = x₀ := c.left_inv (mem_chart_source _ x₀)
  obtain ⟨hF, hinj⟩ := immersion_inj embed hemb x₀
  have hmax : IsLocalMax (fun z => ⟪(embed ∘ c.symm) z, (embed ∘ c.symm) z⟫) (c x₀) := by
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [Function.comp_apply, hcz]
    exact hx₀max (Set.mem_univ _)
  obtain ⟨hN, h2, hsym, happ⟩ := farthest (embed ∘ c.symm) (c x₀) (hF.of_le (by norm_cast)) hmax
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let u : Coordinates d := coordinateVector i₀
  let v : Coordinates d := coordinateVector i₁
  have hu : u ≠ 0 := by
    intro hu0
    have h1 : u i₀ = 0 := congrFun hu0 i₀
    simp [u, coordinateVector] at h1
  have hv : v ∉ Submodule.span ℝ {u} := by
    intro hspan
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hspan
    have h1 : (a • u) i₁ = v i₁ := congrFun ha i₁
    simp [u, v, coordinateVector, i₀, i₁] at h1
  have hv0 : v ≠ 0 := fun h => hv (h ▸ Submodule.zero_mem _)
  have hcurv := hneg x₀ u v hu hv
  have hg := gauss_nonneg he _ hinj _ hsym _ hN h2 u v hu hv0
  simp only [secondFundamentalForm] at hcurv
  rw [← hc] at hcurv
  rw [happ u u, happ v v, happ u v] at hcurv
  dsimp only at hg
  linarith

/-- Quantum limits of negatively curved `d`-manifolds (`d ≥ 3`) embedded in `ℝ^e`,
`d + 2 ≤ e ≤ 2d - 1` (non-`L¹`-trivial sequences). -/
def H1 : Prop :=
  ∀ (d e : ℕ), 3 ≤ d → d + 2 ≤ e → e ≤ 2 * d - 1 →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := d) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := d) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) embed (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
      ¬ Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0) →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ a : M → ℝ, Continuous a →
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m))) →
      m = (μ Set.univ)⁻¹ • μ

/-- Quantum limits of negatively curved `d`-manifolds (`d ≥ 3`) embedded in `ℝ^e`, `e ≥ 2d`
(non-`L¹`-trivial sequences). -/
def H2 : Prop :=
  ∀ (d e : ℕ), 3 ≤ d → 2 * d ≤ e →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := d) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := d) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) embed (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
      ¬ Tendsto (fun n => ∫ x, |(f n x) ^ 2 - 1| ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds 0) →
    ∀ m : Measure M, IsProbabilityMeasure m →
      (∀ a : M → ℝ, Continuous a →
        Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ)) atTop (nhds (∫ x, a x ∂m))) →
      m = (μ Set.univ)⁻¹ • μ

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 d e hd he M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hind hpos hfin f energy heig hen
    hnorm hnot m hm hlim
  have hne : Nonempty M := by
    by_contra hemp
    have huniv : (Set.univ : Set M) = ∅ := by
      ext x
      exact ⟨fun _ => (hemp ⟨x⟩).elim, False.elim⟩
    rw [huniv, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  rcases Nat.lt_or_ge e (d + 2) with hlt | hge
  · exact (low_codim_false (by omega) (by omega) embed hemb hneg).elim
  · rcases Nat.lt_or_ge e (2 * d) with hlt' | hge'
    · exact h1 d e hd hge (by omega) M embed hemb hneg μ hind hpos hfin f energy heig hen hnorm
        hnot m hm hlim
    · exact h2 d e hd hge' M embed hemb hneg μ hind hpos hfin f energy heig hen hnorm hnot m hm
        hlim

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R2_H1_R1_H2_R1
