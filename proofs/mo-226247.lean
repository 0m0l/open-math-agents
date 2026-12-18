import OMAStatements.S_mo_226247
import Mathlib

-- Problem: mo-226247
-- Upstream: https://mathoverflow.net/questions/226247
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter Topology Set in
theorem OMA.aux_cont {X E ι : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    (c : ι → OpenPartialHomeomorph E X) (hc : ∀ x, ∃ i, x ∈ (c i).target) (f : X → ℂ)
    (hf : ∀ i, ContinuousOn (fun z => f (c i z)) (c i).source) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := hc x
  have h1 : ContinuousOn (fun y => f (c i ((c i).symm y))) (c i).target :=
    (hf i).comp (c i).continuousOn_symm (fun y hy => (c i).map_target hy)
  have h2 := h1.continuousAt ((c i).open_target.mem_nhds hi)
  refine h2.congr ?_
  filter_upwards [(c i).open_target.mem_nhds hi] with y hy
  simp only [(c i).right_inv hy]

open Filter Topology Set in
theorem OMA.aux_zero {X E ι : Type} [TopologicalSpace X] [ConnectedSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ι → OpenPartialHomeomorph E X) (v : ι → E → ℂ)
    (hc : ∀ x, ∃ i, x ∈ (c i).target) (hpc : ∀ i, IsPreconnected (c i).source)
    (hv : ∀ i z, z ∈ (c i).source → v i z ≠ 0) (s : X → ℂ)
    (hs : ∀ i, AnalyticOnNhd ℂ (fun z => s (c i z) * v i z) (c i).source)
    (x1 : X) (hx1 : ∀ᶠ y in 𝓝 x1, s y = 0) : ∀ x, s x = 0 := by
  have K : ∀ i y, y ∈ (c i).target → (∀ᶠ y' in 𝓝 y, s y' = 0) →
      ∀ y' ∈ (c i).target, ∀ᶠ y'' in 𝓝 y', s y'' = 0 := by
    intro i y hy hz
    have hz0 : (c i).symm y ∈ (c i).source := (c i).map_target hy
    have hcont : Tendsto (c i) (𝓝 ((c i).symm y)) (𝓝 y) := by
      have := (c i).continuousAt hz0
      rw [ContinuousAt, (c i).right_inv hy] at this
      exact this
    have hF : (fun z => s (c i z) * v i z) =ᶠ[𝓝 ((c i).symm y)] 0 := by
      filter_upwards [hcont.eventually hz] with w hw
      simp [hw]
    have hE := (hs i).eqOn_zero_of_preconnected_of_eventuallyEq_zero (hpc i) hz0 hF
    have hT : ∀ y' ∈ (c i).target, s y' = 0 := by
      intro y' hy'
      have h1 := hE ((c i).map_target hy')
      simp only [Pi.zero_apply, (c i).right_inv hy'] at h1
      exact (mul_eq_zero.mp h1).resolve_right (hv i _ ((c i).map_target hy'))
    intro y' hy'
    filter_upwards [(c i).open_target.mem_nhds hy'] with w hw
    exact hT w hw
  let Z : Set X := {x | ∀ᶠ y in 𝓝 x, s y = 0}
  have hO : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact hx.eventually_nhds
  have hC : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i, hi⟩ := hc x
    filter_upwards [(c i).open_target.mem_nhds hi] with y hy hyZ
    exact hx (K i y hy hyZ x hi)
  have hU : Z = univ := IsClopen.eq_univ ⟨hC, hO⟩ ⟨x1, hx1⟩
  intro x
  have : x ∈ Z := hU ▸ mem_univ x
  exact this.self_of_nhds

open Filter Topology Set in
theorem OMA.aux_const {X E ι : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ι → OpenPartialHomeomorph E X)
    (hc : ∀ x, ∃ i, x ∈ (c i).target) (hpc : ∀ i, IsPreconnected (c i).source)
    (g : X → ℂ) (hg : ∀ i, AnalyticOnNhd ℂ (fun z => g (c i z)) (c i).source) :
    ∃ x0, ∀ x, g x = g x0 := by
  have hgc : Continuous g := OMA.aux_cont c hc g (fun i => (hg i).continuousOn)
  obtain ⟨x0, -, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_norm.comp hgc).continuousOn
  refine ⟨x0, ?_⟩
  let S : Set X := {x | g x = g x0}
  have hC : IsClosed S := isClosed_eq hgc continuous_const
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i, hi⟩ := hc x
    have hz : (c i).symm x ∈ (c i).source := (c i).map_target hi
    have hmax : IsMaxOn (norm ∘ (fun z => g (c i z))) (c i).source ((c i).symm x) := by
      intro w _
      have hx' : g x = g x0 := hx
      simp only [Function.comp_apply, (c i).right_inv hi]
      rw [hx']
      exact hm (mem_univ _)
    have hE := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (hpc i) (c i).open_source
      (hg i).differentiableOn hz hmax
    filter_upwards [(c i).open_target.mem_nhds hi] with y hy
    have h1 := hE ((c i).map_target hy)
    simp only [Function.const_apply, (c i).right_inv hy, (c i).right_inv hi] at h1
    show g y = g x0
    rw [h1]; exact hx
  have hU : S = univ := IsClopen.eq_univ ⟨hC, hO⟩ ⟨x0, rfl⟩
  intro x
  have : x ∈ S := hU ▸ mem_univ x
  exact this

open Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_mo_226247.main := by
  intro X E ι _ _ _ _ _ _ c u hc hpc hu s hs hex
  obtain ⟨x1, hx1⟩ := hex
  constructor
  · rintro ⟨t, ht, x2, hx2⟩
    have hg : ∀ i, AnalyticOnNhd ℂ (fun z => s (c i z) * t (c i z)) (c i).source := by
      intro i
      refine ((hs i).mul (ht i)).congr (c i).open_source ?_
      intro z hz
      have := hu i z hz
      simp only
      field_simp
    obtain ⟨x0, hx0⟩ := OMA.aux_const c hc hpc (fun x => s x * t x) hg
    by_cases h0 : s x0 * t x0 = 0
    · exfalso
      obtain ⟨i, hi⟩ := hc x1
      have hz : (c i).symm x1 ∈ (c i).source := (c i).map_target hi
      have hF := ((hs i) _ hz).continuousAt
      have hne : s (c i ((c i).symm x1)) * u i ((c i).symm x1) ≠ 0 := by
        rw [(c i).right_inv hi]; exact mul_ne_zero hx1 (hu i _ hz)
      have hev := hF.eventually_ne hne
      have hG : (fun z => t (c i z) * (u i z)⁻¹) =ᶠ[𝓝 ((c i).symm x1)] 0 := by
        filter_upwards [hev] with w hw
        have h2 : s (c i w) * t (c i w) = 0 := by rw [hx0]; exact h0
        have h3 : s (c i w) ≠ 0 := left_ne_zero_of_mul hw
        simp [(mul_eq_zero.mp h2).resolve_left h3]
      have ht' : ∀ j, AnalyticOnNhd ℂ (fun z => t (c j z) * (u j z)⁻¹) (c j).source := by
        intro j; simpa only [div_eq_mul_inv] using ht j
      have hE := (ht' i).eqOn_zero_of_preconnected_of_eventuallyEq_zero (hpc i) hz hG
      have hT : ∀ y ∈ (c i).target, t y = 0 := by
        intro y hy
        have h1 := hE ((c i).map_target hy)
        simp only [Pi.zero_apply, (c i).right_inv hy] at h1
        exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero (hu i _ ((c i).map_target hy)))
      have hev2 : ∀ᶠ y in 𝓝 x1, t y = 0 := by
        filter_upwards [(c i).open_target.mem_nhds hi] with y hy
        exact hT y hy
      exact hx2 (OMA.aux_zero c (fun j z => (u j z)⁻¹) hc hpc
        (fun j z hz => inv_ne_zero (hu j z hz)) t ht' x1 hev2 x2)
    · intro x hx
      apply h0
      rw [← hx0 x, hx, zero_mul]
  · intro hs0
    refine ⟨fun x => (s x)⁻¹, ?_, x1, inv_ne_zero hx1⟩
    intro i
    refine ((hs i).inv (fun z hz => mul_ne_zero (hs0 _) (hu i z hz))).congr (c i).open_source ?_
    intro z hz
    simp only [Pi.inv_apply]
    rw [div_eq_mul_inv, mul_inv]
