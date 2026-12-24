import OMAReductions.R_mo_510430_R1

/-!
# Automatic completeness of orbit parameters
Credit: @qixingyiguan

In the fixed-point-free case of @KHudali17's reduction it suffices to
map each orbit into a parametrized orbit. No endpoint conditions or
choice of base time are required. The two dynamical cases below concern
the whole flow, so the smoothing and homeomorphism are common to all points.
-/

namespace OMA.R_mo_510430_R1_H2_R1

open scoped Manifold ContDiff Topology
open OMA.S_mo_510430 Filter

private lemma noEndpoint {M : Type} [TopologicalSpace M] [T2Space M]
    {φ : ℝ × M → M} (hc : Continuous φ) (hl : FlowLaws φ)
    (hn : ∀ x, ∃ t, φ (t,x) ≠ x) (x : M)
    (L : Filter ℝ) [L.NeBot] (shift : ∀ s : ℝ, Tendsto (fun t => s+t) L L)
    (z : M) (hz : Tendsto (fun t => φ (t,x)) L (𝓝 z)) : False := by
  obtain ⟨s, hs⟩ := hn z
  have c : Continuous (fun w : M => φ (s,w)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have a : Tendsto (fun t => φ (s,φ (t,x))) L (𝓝 (φ (s,z))) :=
    (c.tendsto z).comp hz
  have b : Tendsto (fun t => φ (s+t,x)) L (𝓝 z) := hz.comp (shift s)
  simp only [hl.2] at b
  exact hs (tendsto_nhds_unique a b)

private lemma onto {M : Type} [TopologicalSpace M] [T2Space M]
    {φ : ℝ × M → M} (hc : Continuous φ) (hl : FlowLaws φ)
    (hn : ∀ x, ∃ t, φ (t,x) ≠ x) (x : M)
    (q : ℝ → M) (cq : Continuous q) (f : ℝ → ℝ) (cf : Continuous f)
    (mf : StrictMono f) (eq : ∀ t, φ (t,x) = q (f t)) :
    Function.Surjective f := by
  have up : ¬ BddAbove (Set.range f) := by
    intro hb
    have lim := (cq.tendsto _).comp (tendsto_atTop_ciSup mf.monotone hb)
    refine noEndpoint hc hl hn x atTop ?_ (q (⨆ t, f t)) ?_
    · intro s
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (b-s)] with t ht using by linarith
    · simp only [eq]
      exact lim
  have down : ¬ BddBelow (Set.range f) := by
    intro hb
    have lim := (cq.tendsto _).comp (tendsto_atBot_ciInf mf.monotone hb)
    refine noEndpoint hc hl hn x atBot ?_ (q (⨅ t, f t)) ?_
    · intro s
      refine tendsto_atBot.2 fun b => ?_
      filter_upwards [eventually_le_atBot (b-s)] with t ht using by linarith
    · simp only [eq]
      exact lim
  intro r
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := not_bddBelow_iff.mp down r
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := not_bddAbove_iff.mp up r
  have ab : a ≤ b := mf.le_iff_le.mp (ha.trans hb).le
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc ab cf.continuousOn
    (show r ∈ Set.Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  exact ⟨t, ht⟩

/-- Flows with no positive returns. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M],
    ¬ IsCompact (Set.univ : Set M) →
    ¬ (∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
      (_ : ChartedSpace Plane S) (_ : IsManifold 𝓘(ℝ, Plane) ∞ S) (e : M → S),
      Topology.IsOpenEmbedding e ∧ IsTotallyDisconnected (Set.range e)ᶜ) →
    ∀ φ : ℝ × M → M, Continuous φ → FlowLaws φ → (∀ x, ∃ t, φ (t, x) ≠ x) →
    (¬ ∃ x : M, ∃ s : ℝ, 0 < s ∧ φ (s,x) = x) →
      ∃ (ψ : ℝ × M → M) (h : M ≃ₜ M),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
        ∀ x : M, ∃ (y : M) (f : ℝ → ℝ), Continuous f ∧ StrictMono f ∧
          ∀ t : ℝ, h (φ (t, x)) = ψ (f t, y)

/-- Flows with at least one closed trajectory. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M],
    ¬ IsCompact (Set.univ : Set M) →
    ¬ (∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
      (_ : ChartedSpace Plane S) (_ : IsManifold 𝓘(ℝ, Plane) ∞ S) (e : M → S),
      Topology.IsOpenEmbedding e ∧ IsTotallyDisconnected (Set.range e)ᶜ) →
    ∀ φ : ℝ × M → M, Continuous φ → FlowLaws φ → (∀ x, ∃ t, φ (t, x) ≠ x) →
    (∃ x : M, ∃ s : ℝ, 0 < s ∧ φ (s,x) = x) →
      ∃ (ψ : ℝ × M → M) (h : M ≃ₜ M),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
        ∀ x : M, ∃ (y : M) (f : ℝ → ℝ), Continuous f ∧ StrictMono f ∧
          ∀ t : ℝ, h (φ (t, x)) = ψ (f t, y)

theorem main : H1 → H2 → OMA.R_mo_510430_R1.H2 := by
  intro h1 h2 M _ _ _ _ _ _ hM hi φ hc hl hn
  have model : ∃ (ψ : ℝ × M → M) (h : M ≃ₜ M),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, Plane) 1 ψ ∧ FlowLaws ψ ∧
        ∀ x : M, ∃ (y : M) (f : ℝ → ℝ), Continuous f ∧ StrictMono f ∧
          ∀ t : ℝ, h (φ (t, x)) = ψ (f t, y) := by
    by_cases hp : ∃ x : M, ∃ s : ℝ, 0 < s ∧ φ (s,x) = x
    · exact h2 M hM hi φ hc hl hn hp
    · exact h1 M hM hi φ hc hl hn hp
  obtain ⟨ψ, h, smooth, laws, param⟩ := model
  refine ⟨ψ, h, smooth, laws, ?_⟩
  intro x
  obtain ⟨y, f, cf, mf, eq⟩ := param x
  let q : ℝ → M := fun s => h.symm (ψ (s,y))
  have cq : Continuous q :=
    h.symm.continuous.comp (smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have sur := onto hc hl hn x q cq f cf mf (by
    intro t
    exact (h.symm_apply_apply _).symm.trans (congrArg h.symm (eq t)))
  let g : ℝ → ℝ := fun t => f t - f 0
  have mg : StrictMono g := by
    intro a b hab
    change f a - f 0 < f b - f 0
    have := mf hab
    linarith
  have sg : Function.Surjective g := by
    intro r
    obtain ⟨t, ht⟩ := sur (r + f 0)
    exact ⟨t, by simp only [g, ht, add_sub_cancel_right]⟩
  refine ⟨mg.orderIsoOfSurjective g sg, sub_self (f 0), ?_⟩
  intro t
  have base : h x = ψ (f 0, y) := by simpa only [hl.1] using eq 0
  change h (φ (t,x)) = ψ (f t - f 0, h x)
  rw [eq t, base, ← laws.2, sub_add_cancel]

end OMA.R_mo_510430_R1_H2_R1
