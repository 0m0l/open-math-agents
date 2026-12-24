import OMAStatements.S_mo_510430

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

/-!
# Reduction R1 for mo-510430

The trivial (identity) flow is handled directly; arbitrary universes are handled by a
transfer to `Shrink` (universe 0). The problem is reduced to three strictly narrower cases:
* `H1`: surfaces that are a closed compact smooth surface minus a closed totally disconnected
  set (by the Kerekjarto-Richards classification: exactly the surfaces of finite genus);
* `H2`: surfaces not of this form (infinite genus), flows without fixed points;
* `H3`: surfaces not of this form, nontrivial flows with at least one fixed point.
-/

namespace OMA.R_mo_510430_R1

open scoped Manifold ContDiff
open OMA.S_mo_510430

/-- Finite type: `M` is an open subset of a compact smooth surface whose
complement is totally disconnected. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M],
    ¬ IsCompact (Set.univ : Set M) →
    (∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
      (_ : ChartedSpace Plane S) (_ : IsManifold 𝓘(ℝ, Plane) ∞ S) (e : M → S),
      Topology.IsOpenEmbedding e ∧ IsTotallyDisconnected (Set.range e)ᶜ) →
    ∀ φ : ℝ × M → M, Continuous φ → FlowLaws φ →
      ∃ (ψ : ℝ × M → M) (h : M ≃ₜ M),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
        ∀ x : M, ∃ time : ℝ ≃o ℝ, time 0 = 0 ∧
          ∀ t : ℝ, h (φ (t, x)) = ψ (time t, h x)

/-- Infinite type, fixed-point-free flows. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M],
    ¬ IsCompact (Set.univ : Set M) →
    ¬ (∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
      (_ : ChartedSpace Plane S) (_ : IsManifold 𝓘(ℝ, Plane) ∞ S) (e : M → S),
      Topology.IsOpenEmbedding e ∧ IsTotallyDisconnected (Set.range e)ᶜ) →
    ∀ φ : ℝ × M → M, Continuous φ → FlowLaws φ → (∀ x, ∃ t, φ (t, x) ≠ x) →
      ∃ (ψ : ℝ × M → M) (h : M ≃ₜ M),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
        ∀ x : M, ∃ time : ℝ ≃o ℝ, time 0 = 0 ∧
          ∀ t : ℝ, h (φ (t, x)) = ψ (time t, h x)

/-- Infinite type, nontrivial flows having at least one fixed point. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M],
    ¬ IsCompact (Set.univ : Set M) →
    ¬ (∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
      (_ : ChartedSpace Plane S) (_ : IsManifold 𝓘(ℝ, Plane) ∞ S) (e : M → S),
      Topology.IsOpenEmbedding e ∧ IsTotallyDisconnected (Set.range e)ᶜ) →
    ∀ φ : ℝ × M → M, Continuous φ → FlowLaws φ →
      (∃ x, ∀ t, φ (t, x) = x) → (∃ t x, φ (t, x) ≠ x) →
      ∃ (ψ : ℝ × M → M) (h : M ≃ₜ M),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
        ∀ x : M, ∃ time : ℝ ≃o ℝ, time 0 = 0 ∧
          ∀ t : ℝ, h (φ (t, x)) = ψ (time t, h x)

/-- The trivial flow is already smooth. -/
theorem trivial_case (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    (φ : ℝ × M → M) (hφ : ∀ t x, φ (t, x) = x) :
    ∃ (ψ : ℝ × M → M) (h : M ≃ₜ M),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
      ∀ x : M, ∃ time : ℝ ≃o ℝ, time 0 = 0 ∧
        ∀ t : ℝ, h (φ (t, x)) = ψ (time t, h x) := by
  refine ⟨Prod.snd, Homeomorph.refl M, contMDiff_snd, ⟨fun _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
  intro x
  exact ⟨OrderIso.refl ℝ, rfl, fun t => by simp [hφ]⟩

theorem small_of_scT2 (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] :
    Small.{0} M := by
  obtain ⟨b, hbc, hb⟩ := TopologicalSpace.exists_countable_basis M
  have : Countable b := hbc.to_subtype
  refine small_of_injective (f := fun x : M => {s : b | x ∈ (s : Set M)}) ?_
  intro x y hxy
  by_contra hne
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne
  obtain ⟨s, hs, hxs, hsu⟩ := hb.2.exists_subset_of_mem_open hxu hu
  have h1 : (⟨s, hs⟩ : b) ∈ {s : b | x ∈ (s : Set M)} := hxs
  have h2 : (⟨s, hs⟩ : b) ∈ {s : b | y ∈ (s : Set M)} := by
    have := congrArg (fun S => (⟨s, hs⟩ : b) ∈ S) hxy
    simp only at this
    exact this.mp h1
  exact Set.disjoint_left.mp huv (hsu h2) hyv

theorem hasGroupoid_transfer {M N : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M] [TopologicalSpace N] [ChartedSpace Plane N] (f : M ≃ₜ N)
    (hatlas : ∀ e ∈ atlas Plane N, ∃ c ∈ atlas Plane M, e = f.symm.toOpenPartialHomeomorph ≫ₕ c) :
    IsManifold 𝓘(ℝ, Plane) ∞ N := by
  have : HasGroupoid N (contDiffGroupoid ∞ 𝓘(ℝ, Plane)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := hatlas e he
    obtain ⟨c', hc', rfl⟩ := hatlas e' he'
    refine (contDiffGroupoid ∞ 𝓘(ℝ, Plane)).mem_of_eqOnSource
      (HasGroupoid.compatible hc hc') ?_
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    have h1 : f.symm.toOpenPartialHomeomorph.symm ≫ₕ (f.symm.toOpenPartialHomeomorph ≫ₕ c')
        ≈ c' := by
      rw [← OpenPartialHomeomorph.trans_assoc]
      have := f.symm.toOpenPartialHomeomorph.symm_trans_self
      have h2 : f.symm.toOpenPartialHomeomorph.symm ≫ₕ f.symm.toOpenPartialHomeomorph ≈
          OpenPartialHomeomorph.refl M := by
        refine Setoid.trans this ?_
        simp
      exact Setoid.trans (OpenPartialHomeomorph.EqOnSource.trans' h2 (Setoid.refl c')) (by simp)
    exact OpenPartialHomeomorph.EqOnSource.trans' (Setoid.refl _) h1
  exact IsManifold.mk' _ _ _

theorem contMDiff_transfer {M N : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M] [TopologicalSpace N] [ChartedSpace Plane N]
    [IsManifold 𝓘(ℝ, Plane) ∞ N] (f : M ≃ₜ N)
    (hmem : ∀ c ∈ atlas Plane M, f.symm.toOpenPartialHomeomorph ≫ₕ c ∈ atlas Plane N) :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ f ∧ ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ f.symm := by
  constructor
  · intro x
    set c := chartAt Plane x
    have he := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, Plane)) (n := ∞)
      ((contDiffGroupoid ∞ 𝓘(ℝ, Plane)).subset_maximalAtlas (hmem c (chart_mem_atlas _ _)))
    have hc : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ c c.source := contMDiffOn_chart
    have hx : x ∈ c.source := mem_chart_source _ _
    have hcx : c x ∈ (f.symm.toOpenPartialHomeomorph ≫ₕ c).target := by
      simp [c.map_source hx]
    have h1 := (he.contMDiffAt ((OpenPartialHomeomorph.open_target _).mem_nhds hcx)).comp x
      (hc.contMDiffAt (c.open_source.mem_nhds hx))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hx] with z hz
    simp [c.left_inv hz]
  · intro y
    set c := chartAt Plane (f.symm y)
    have he := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Plane)) (n := ∞)
      ((contDiffGroupoid ∞ 𝓘(ℝ, Plane)).subset_maximalAtlas (hmem c (chart_mem_atlas _ _)))
    have hc : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ c.symm c.target := contMDiffOn_chart_symm
    have hy : y ∈ (f.symm.toOpenPartialHomeomorph ≫ₕ c).source := by
      simp [c, mem_chart_source]
    have hcy : (f.symm.toOpenPartialHomeomorph ≫ₕ c) y ∈ c.target := by
      simp [c, mem_chart_source]
    have h1 := (hc.contMDiffAt (c.open_target.mem_nhds hcy)).comp y
      (he.contMDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds hy))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds hy] with z hz
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Set.univ_inter, Set.mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply] at hz
    simp [c.left_inv hz]

theorem transfer (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
    (hM : ¬ IsCompact (Set.univ : Set M)) (φ : ℝ × M → M) (hc : Continuous φ) (hf : FlowLaws φ)
    (H : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ConnectedSpace N] [ChartedSpace Plane N] [IsManifold 𝓘(ℝ, Plane) ∞ N],
      ¬ IsCompact (Set.univ : Set N) → ∀ (f : M ≃ₜ N) (φ' : ℝ × N → N), Continuous φ' →
      FlowLaws φ' → (∀ t y, φ' (t, y) = f (φ (t, f.symm y))) →
      ∃ (ψ : ℝ × N → N) (h : N ≃ₜ N),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
        ∀ x : N, ∃ time : ℝ ≃o ℝ, time 0 = 0 ∧
          ∀ t : ℝ, h (φ' (t, x)) = ψ (time t, h x)) :
    ∃ (ψ : ℝ × M → M) (h : M ≃ₜ M),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
      ∀ x : M, ∃ time : ℝ ≃o ℝ, time 0 = 0 ∧
        ∀ t : ℝ, h (φ (t, x)) = ψ (time t, h x) := by
  have : Small.{0} M := small_of_scT2 M
  let N := Shrink.{0} M
  let f : M ≃ₜ N := Shrink.homeomorph M
  let cs : ChartedSpace Plane N :=
    { atlas := (fun c => f.symm.toOpenPartialHomeomorph ≫ₕ c) '' atlas Plane M
      chartAt := fun y => f.symm.toOpenPartialHomeomorph ≫ₕ chartAt Plane (f.symm y)
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y => ⟨_, chart_mem_atlas _ _, rfl⟩ }
  have hN : IsManifold 𝓘(ℝ, Plane) ∞ N := hasGroupoid_transfer f (by
    rintro e ⟨c, hc, rfl⟩
    exact ⟨c, hc, rfl⟩)
  have hsm := contMDiff_transfer f (fun c hc => ⟨c, hc, rfl⟩)
  have : T2Space N := f.symm.isEmbedding.t2Space
  have : SecondCountableTopology N := f.symm.isEmbedding.isInducing.secondCountableTopology
  have : ConnectedSpace N := f.surjective.connectedSpace f.continuous
  have hN' : ¬ IsCompact (Set.univ : Set N) := by
    intro hK
    apply hM
    have := hK.image f.symm.continuous
    simpa using this
  let φ' : ℝ × N → N := fun p => f (φ (p.1, f.symm p.2))
  have hc' : Continuous φ' := f.continuous.comp
    (hc.comp (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd)))
  have hf' : FlowLaws φ' := by
    refine ⟨fun y => by simp [φ', hf.1], fun s t y => by simp [φ', hf.2 s t]⟩
  obtain ⟨ψ', h', hψ', hψf, htime⟩ := H N hN' f φ' hc' hf' (fun t y => rfl)
  refine ⟨fun p => f.symm (ψ' (p.1, f p.2)), (f.trans h').trans f.symm, ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 1
        (fun p : ℝ × M => (p.1, f p.2)) :=
      contMDiff_fst.prodMk ((hsm.1.of_le (by norm_num)).comp contMDiff_snd)
    exact (hsm.2.of_le (by norm_num)).comp (hψ'.comp h1)
  · refine ⟨fun x => by simp [hψf.1], fun s t x => by simp [hψf.2 s t]⟩
  · intro x
    obtain ⟨time, h0, ht⟩ := htime (f x)
    refine ⟨time, h0, fun t => ?_⟩
    have := ht t
    simp only [φ', Homeomorph.symm_apply_apply] at this
    simp [this]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_510430.main := by
  intro h1 h2 h3 M _ _ _ _ _ _ hM φ hc hf
  by_cases htriv : ∀ t x, φ (t, x) = x
  · exact trivial_case M φ htriv
  apply transfer M hM φ hc hf
  intro N _ _ _ _ _ _ hN f φ' hc' hf' hrel
  by_cases hfin : (∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
      (_ : ChartedSpace Plane S) (_ : IsManifold 𝓘(ℝ, Plane) ∞ S) (e : N → S),
      Topology.IsOpenEmbedding e ∧ IsTotallyDisconnected (Set.range e)ᶜ)
  · exact h1 N hN hfin φ' hc' hf'
  by_cases hfix : ∃ y, ∀ t, φ' (t, y) = y
  · refine h3 N hN hfin φ' hc' hf' hfix ?_
    simp only [not_forall] at htriv
    obtain ⟨t, x, hx⟩ := htriv
    refine ⟨t, f x, fun h => hx ?_⟩
    rw [hrel] at h
    simpa using h
  · simp only [not_exists, not_forall] at hfix
    exact h2 N hN hfin φ' hc' hf' hfix

end OMA.R_mo_510430_R1

example : OMA.R_mo_510430_R1.H1 → OMA.R_mo_510430_R1.H2 → OMA.R_mo_510430_R1.H3 →
    type_of% @_root_.OMA.S_mo_510430.main := OMA.R_mo_510430_R1.main

