import OMAStatements.S_mo_323044

/-! Watts, *Diffeologies, Differential Spaces, and Symplectic Geometry*,
arXiv:1208.3634, develops the general comparison. For the two-point example
we use all plots on one side and plots continuous into the Sierpiński
topology on the other. A step plot forces the same smooth functions. -/

open Set TopologicalSpace OMA.S_mo_323044
open scoped ContDiff

private theorem functions_plot_open {X : Type} (P : Plots X) (s : Set X)
    (hs : (functionTopology (functions P)).IsOpen s) : plotOpen P s := by
  intro n U hU p hp
  letI : TopologicalSpace X := functionTopology (functions P)
  have hc : ContinuousOn p U := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨g, hg, V, hV, rfl⟩
    exact hV.preimage (continuousOn_iff_continuous_domRestrict.mp (hg n U hU p hp).continuousOn)
  exact hc.isOpen_inter_preimage hU hs

private theorem functions_sikorski {X : Type} (P : Plots X) : IsSikorski (functions P) := by
  constructor
  · intro n f h hf hh m U hU p hp
    exact hh.contDiffOn.comp (contDiffOn_pi.mpr (fun i => hf i m U hU p hp)) (mapsTo_univ _ _)
  · intro g hlocal n U hU p hp x hx
    obtain ⟨V, hV, hxV, f, hf, hEq⟩ := hlocal (p x)
    have hOpen := functions_plot_open P V hV n U hU p hp
    have hMem : x ∈ U ∩ p ⁻¹' V := ⟨hx, hxV⟩
    have hSmooth : ContDiffOn ℝ ∞ (g ∘ p) (U ∩ p ⁻¹' V) :=
      ((hf n U hU p hp).mono inter_subset_left).congr (fun y hy => hEq hy.2)
    exact ((hSmooth x hMem).contDiffAt (hOpen.mem_nhds hMem)).contDiffWithinAt

private theorem plots_diffeology {X : Type} (F : Family X) : IsDiffeology (plots F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U _ x g _
    exact contDiffOn_const
  · intro n U _ p q hEq hp g hg
    exact (hp g hg).congr (fun x hx => congrArg g (hEq hx).symm)
  · intro n m U V _ _ p f hmap hf hp g hg
    exact (hp g hg).comp hf hmap
  · intro n U _ p hlocal g hg x hx
    obtain ⟨V, hV, hxV, _, hp⟩ := hlocal x hx
    exact (((hp g hg) x hxV).contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt

private def allPlots : Plots Bool := fun _ _ _ => True

private def sierpinskiPlots : Plots Bool :=
  fun _ U p => IsOpen (U ∩ p ⁻¹' ({true} : Set Bool))

private theorem sierpinski_diffeology : IsDiffeology sierpinskiPlots := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U hU x
    cases x <;> simp [sierpinskiPlots, hU]
  · intro n U _ p q hEq hp
    change IsOpen (U ∩ q ⁻¹' ({true} : Set Bool))
    have hSet : U ∩ q ⁻¹' ({true} : Set Bool) = U ∩ p ⁻¹' {true} := by
      ext x
      exact and_congr_right fun hx => by simp [hEq hx]
    rwa [hSet]
  · intro n m U V _ hV p f hmap hf hp
    change IsOpen (V ∩ (p ∘ f) ⁻¹' ({true} : Set Bool))
    have hOpen := hf.continuousOn.isOpen_inter_preimage hV hp
    have hSet : V ∩ (p ∘ f) ⁻¹' ({true} : Set Bool) = V ∩ f ⁻¹' (U ∩ p ⁻¹' {true}) := by
      ext x
      refine and_congr_right fun hx => ?_
      simp [hmap hx, Function.comp_def]
    rwa [hSet]
  · intro n U _ p hlocal
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨V, _, hxV, hVU, hp⟩ := hlocal x hx.1
    exact ⟨V ∩ p ⁻¹' {true}, fun y hy => ⟨hVU hy.1, hy.2⟩, hp, ⟨hxV, hx.2⟩⟩

private theorem sierpinski_const (g : Bool → ℝ) (hg : functions sierpinskiPlots g) :
    g false = g true := by
  let step : E 1 → Bool := fun x => decide (0 < x 0)
  have hStep : sierpinskiPlots 1 univ step := by
    change IsOpen (univ ∩ step ⁻¹' ({true} : Set Bool))
    simpa [step, preimage] using isOpen_Ioi.preimage (continuous_apply (0 : Fin 1))
  have hc : Continuous (g ∘ step) := continuousOn_univ.mp
    (hg 1 univ isOpen_univ step hStep).continuousOn
  have hf : (range (g ∘ step)).Finite := (finite_range g).subset (by
    rintro _ ⟨x, rfl⟩
    exact ⟨step x, rfl⟩)
  by_contra hne
  have hNontriv : (range (g ∘ step)).Nontrivial := by
    refine ⟨g false, ⟨fun _ => 0, by simp [step]⟩, g true, ⟨fun _ => 1, by simp [step]⟩, hne⟩
  exact (isPreconnected_range hc).infinite_of_nontrivial hNontriv hf

theorem OMA.solution : type_of% @OMA.S_mo_323044.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X P _
    exact ⟨functions_sikorski P, functions_plot_open P⟩
  · intro X F _
    exact plots_diffeology F
  · intro X P F
    exact ⟨fun h n U hU p hp g hg => h g hg n U hU p hp,
      fun h g hg n U hU p hp => h n U hU p hp g hg⟩
  · refine ⟨allPlots, sierpinskiPlots, ⟨?_, ?_, ?_, ?_⟩, sierpinski_diffeology, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ _ _ => trivial
    · exact fun _ _ _ _ _ _ _ => trivial
    · exact fun _ _ _ _ _ _ _ _ _ _ _ => trivial
    · exact fun _ _ _ _ _ => trivial
    · funext g
      apply propext
      constructor
      · intro h n U hU p _
        exact h n U hU p trivial
      · intro h n U hU p hp
        have hEq : g ∘ p = fun _ => g false := by
          funext x
          cases hpx : p x <;> simp [hpx, sierpinski_const g h]
        rw [hEq]
        exact contDiffOn_const
    · exact fun _ _ _ _ hp => hp
    · intro hOpen
      let needle : E 1 → Bool := fun x => decide (x 0 = 0)
      have ho := hOpen 1 univ isOpen_univ needle trivial
      have hc : Continuous (fun t : ℝ => fun _ : Fin 1 => t) := continuous_pi fun _ => continuous_id
      apply not_isOpen_singleton (0 : ℝ)
      simpa [needle, preimage] using ho.preimage hc
    · intro hOpen
      have hTop : (⊤ : TopologicalSpace Bool) ≤ functionTopology (functions sierpinskiPlots) := by
        apply le_generateFrom_iff_subset_isOpen.mpr
        rintro _ ⟨g, hg, V, hV, rfl⟩
        apply (TopologicalSpace.isOpen_top_iff _).mpr
        have hEq := sierpinski_const g hg
        by_cases h : g false ∈ V
        · right
          ext x
          cases x <;> simp [← hEq, h]
        · left
          ext x
          cases x <;> simp [← hEq, h]
      have ho := (TopologicalSpace.isOpen_top_iff _).mp (hTop _ hOpen)
      rcases ho with h | h
      · exact Set.singleton_ne_empty true h
      · have hv : false ∈ ({true} : Set Bool) := h.symm ▸ mem_univ false
        simp at hv
