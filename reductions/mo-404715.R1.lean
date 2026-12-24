import OMAStatements.S_mo_404715
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Instances.Shrink

namespace OMA.R_mo_404715_R1

open scoped ContDiff Manifold

/-- The closed case: a compact connected manifold with a Lorentzian metric has a complete one. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M],
    Nonempty (OMA.S_mo_404715.LorentzMetric (EuclideanSpace ℝ (Fin n)) M) →
      ∃ g : OMA.S_mo_404715.LorentzMetric (EuclideanSpace ℝ (Fin n)) M,
        OMA.S_mo_404715.GeodesicallyComplete g

/-- A noncompact connected manifold has a smooth function without critical points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M],
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ x, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f x ≠ 0

/-- A manifold with a smooth function without critical points has a complete Lorentzian metric. -/
def H3 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M],
    (∃ f : M → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ x, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) f x ≠ 0) →
      ∃ g : OMA.S_mo_404715.LorentzMetric (EuclideanSpace ℝ (Fin n)) M,
        OMA.S_mo_404715.GeodesicallyComplete g

section Transport

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

open OMA.S_mo_404715

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
lemma mfderiv_leftInv {φ : M → N} {ψ : N → M}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ) (hψ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ)
    (h1 : ∀ x, ψ (φ x) = x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x v) : E) = v := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ x := hφ.mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ψ (φ x) := hψ.mdifferentiableAt (by simp)
  have h3 := mfderiv_comp x hd2 hd1
  have h4 : ψ ∘ φ = id := funext h1
  rw [h4, mfderiv_id] at h3
  have h5 := congrArg (fun L ↦ L v) h3
  exact h5.symm

lemma exists_pullback {φ : M → N} {ψ : N → M}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ) (hψ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ)
    (h1 : ∀ x, ψ (φ x) = x) (h2 : ∀ y, φ (ψ y) = y) (g : LorentzMetric F N) :
    ∃ g' : LorentzMetric E M,
      ∀ v, g'.quadratic v = g.quadratic (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) φ v) := by
  refine ⟨⟨fun v ↦ g.quadratic (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) φ v), ?_, ?_⟩, fun v ↦ rfl⟩
  · exact g.smooth.comp (hφ.contMDiff_tangentMap (by simp))
  · intro x
    obtain ⟨B, hs, hq, t, ht, hpos⟩ := g.signature (φ x)
    let L : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, F) (φ x) :=
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x).toLinearMap
    have hinj : ∀ v, L v = 0 → v = 0 := by
      intro v hv
      have h := mfderiv_leftInv hφ hψ h1 x v
      have hv' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x v = 0 := hv
      rw [hv'] at h
      exact h.symm.trans (map_zero _)
    have hsurj : ∃ s, L s = t := by
      have h := mfderiv_leftInv hψ hφ h2 (φ x)
      rw [h1 x] at h
      exact ⟨_, h t⟩
    obtain ⟨s, hsL⟩ := hsurj
    refine ⟨B.compl₁₂ L L, fun u v ↦ hs _ _, fun v ↦ hq _, s, ?_, ?_⟩
    · change B (L s) (L s) < 0
      rw [hsL]; exact ht
    · intro v hv hv0
      change 0 < B (L v) (L v)
      refine hpos _ (fun h ↦ hv (hinj v h)) ?_
      change B (L s) (L v) = 0 at hv0
      rwa [hsL] at hv0

lemma complete_transport {φ : M → N} {ψ : N → M}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ) (hψ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ)
    (h1 : ∀ x, ψ (φ x) = x) (h2 : ∀ y, φ (ψ y) = y) (g : LorentzMetric F N)
    (hg : GeodesicallyComplete g) : ∃ g' : LorentzMetric E M, GeodesicallyComplete g' := by
  obtain ⟨g', hg'⟩ := exists_pullback hφ hψ h1 h2 g
  refine ⟨g', fun v ↦ ?_⟩
  have hvel : ∀ (γ : ℝ → M), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ → ∀ t,
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) φ (velocity γ t) = velocity (E := F) (φ ∘ γ) t := by
    intro γ hγ t
    have h := mfderiv_comp t (hφ.mdifferentiableAt (x := γ t) (by simp))
      (hγ.mdifferentiableAt (x := t) (by simp))
    unfold velocity tangentMap
    rw [h]
    rfl
  obtain ⟨γ, ⟨hγs, hγ⟩, hγ0⟩ := hg (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) φ v)
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (ψ ∘ γ) := hψ.comp hγs
  have hcomp : φ ∘ (ψ ∘ γ) = γ := funext fun t ↦ h2 _
  refine ⟨ψ ∘ γ, ⟨hs, ?_⟩, ?_⟩
  · intro a b hab V hV hV0 hVe
    have h := hγ a b hab (φ ∘ V) (hφ.comp hV) (fun t ↦ by simp [hV0, h2])
      (fun s ↦ by simp [(hVe s).1, (hVe s).2, h2])
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hVs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun u ↦ V (s, u)) :=
      hV.comp (contMDiff_const.prodMk_space contMDiff_id)
    change g'.quadratic _ = _
    rw [hg', hvel _ hVs]
    rfl
  · have h := hvel _ hs 0
    rw [hcomp, hγ0] at h
    have hinj : Function.Injective (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) φ) := by
      refine Function.LeftInverse.injective (g := tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) ψ) fun w ↦ ?_
      have h3 := tangentMap_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, E))
        (hψ.mdifferentiable (by simp)) (hφ.mdifferentiable (by simp))
      have h4 : ψ ∘ φ = id := funext h1
      rw [h4, tangentMap_id] at h3
      exact (congrFun h3 w).symm
    exact hinj h

end Transport

lemma small_of_secondCountable (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] : Small.{0} M := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis M
  have : Countable b := hbc.to_subtype
  have hinj : Function.Injective (fun x : M ↦ {s : b | x ∈ (s : Set M)}) := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hne
    obtain ⟨s, hs, hxs, hsU⟩ := hb.exists_subset_of_mem_open hxU hU
    have h : (⟨s, hs⟩ : b) ∈ {s : b | x ∈ (s : Set M)} := hxs
    have hxy' : {s : b | x ∈ (s : Set M)} = {s : b | y ∈ (s : Set M)} := hxy
    rw [hxy'] at h
    exact Set.disjoint_left.mp hd (hsU h) hyV
  exact small_of_injective hinj

lemma exists_model (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] :
    ∃ (n : ℕ) (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N) (φ : M ≃ₜ N),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ φ.symm := by
  have : Small.{0} M := small_of_secondCountable M
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let φ : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let ch : OpenPartialHomeomorph M E →
      OpenPartialHomeomorph (Shrink.{0} M) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    fun c ↦ φ.symm.toOpenPartialHomeomorph.trans (c.trans L.toHomeomorph.toOpenPartialHomeomorph)
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (Shrink.{0} M) :=
    { atlas := ch '' atlas E M
      chartAt := fun y ↦ ch (chartAt E (φ.symm y))
      mem_chart_source := by intro y; simp [ch]
      chart_mem_atlas := fun y ↦ ⟨_, chart_mem_atlas E _, rfl⟩ }
  have hch : ∀ y : Shrink.{0} M, chartAt (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y =
      ch (chartAt E (φ.symm y)) := fun _ ↦ rfl
  have key : ∀ c ∈ atlas E M, ∀ c' ∈ atlas E M,
      ContDiffOn ℝ ∞ (c' ∘ c.symm) (c.symm ≫ₕ c').source := by
    intro c hc c' hc'
    have h := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E)) hc hc'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
    simpa [contDiffPregroupoid] using h.1
  have hman : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ (Shrink.{0} M) := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    have h := key c hc c' hc'
    have h2 : ContDiffOn ℝ ∞ (L ∘ (c' ∘ c.symm) ∘ L.symm) (L.symm ⁻¹' (c.symm ≫ₕ c').source) :=
      L.contDiff.comp_contDiffOn (h.comp L.symm.contDiff.contDiffOn (fun x hx ↦ hx))
    refine (h2.mono ?_).congr ?_
    · intro x hx
      simp [ch] at hx ⊢
      exact hx
    · intro x hx
      simp [ch]
  refine ⟨_, Shrink.{0} M, inferInstance, cs, hman, φ, ?_, ?_⟩
  · rw [contMDiff_iff]
    refine ⟨φ.continuous, fun x y ↦ ?_⟩
    have h := L.contDiff.comp_contDiffOn (key _ (chart_mem_atlas E x) _ (chart_mem_atlas E (φ.symm y)))
    refine (h.mono ?_).congr ?_
    · intro z hz
      simpa [extChartAt, hch, ch] using hz
    · intro z hz
      simp [extChartAt, hch, ch]
  · rw [contMDiff_iff]
    refine ⟨φ.symm.continuous, fun x y ↦ ?_⟩
    have h := (key _ (chart_mem_atlas E (φ.symm x)) _ (chart_mem_atlas E y)).comp
      L.symm.contDiff.contDiffOn (s := L.symm ⁻¹' ((chartAt E (φ.symm x)).symm ≫ₕ (chartAt E y)).source) (fun x hx ↦ hx)
    refine (h.mono ?_).congr ?_
    · intro z hz
      simpa [extChartAt, hch, ch] using hz
    · intro z hz
      simp [extChartAt, hch, ch]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_404715.main := by
  intro h1 h2 h3 E M _ _ _ _ _ _ _ _ _ hg
  obtain ⟨n, N, _, _, _, φ, hφ, hψ⟩ := exists_model E M
  have : T2Space N := φ.t2Space
  have : SecondCountableTopology N := φ.symm.secondCountableTopology
  have : ConnectedSpace N := φ.surjective.connectedSpace φ.continuous
  have hN : Nonempty (OMA.S_mo_404715.LorentzMetric (EuclideanSpace ℝ (Fin n)) N) := by
    obtain ⟨g⟩ := hg
    obtain ⟨g', -⟩ := exists_pullback hψ hφ φ.apply_symm_apply φ.symm_apply_apply g
    exact ⟨g'⟩
  have key : ∃ g : OMA.S_mo_404715.LorentzMetric (EuclideanSpace ℝ (Fin n)) N,
      OMA.S_mo_404715.GeodesicallyComplete g := by
    by_cases hc : CompactSpace N
    · exact h1 n N hN
    · have : NoncompactSpace N := not_compactSpace_iff.mp hc
      exact h3 n N (h2 n N)
  obtain ⟨g, hgc⟩ := key
  exact complete_transport hφ hψ φ.symm_apply_apply φ.apply_symm_apply g hgc

end OMA.R_mo_404715_R1