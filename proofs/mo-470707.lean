import OMAStatements.S_mo_470707

open OMA.S_mo_470707

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace OMA.P_mo_470707

theorem helper {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : M → Type*) [iG : ∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [iM : ∀ x, Module ℝ (W x)] [TopologicalSpace (TotalSpace F W)] [FiberBundle F W]
    [iV : VectorBundle ℝ F W] (t : ∀ x, Set (W x)) (ht : ∀ x, Convex ℝ (t x))
    (Hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s_loc : (x : M) → W x,
      ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun x => TotalSpace.mk' F x (s_loc x)) U ∧
        ∀ y ∈ U, s_loc y ∈ t y) :
    ∃ S : (x : M) → W x, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x => TotalSpace.mk' F x (S x)) ∧
      ∀ x, S x ∈ t x := by
  obtain ⟨S, hS⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
    (F_fiber := F) W t ht Hloc
  exact ⟨fun y => S y, S.contMDiff, hS⟩

end OMA.P_mo_470707

theorem OMA.solution : type_of% @OMA.S_mo_470707.main := by
  intro E H M F _ _ _ _ I _ _ _ _ _ _ _ _ V iG0 iM0 _ _ _ _ _ γ s hs
  let t : ∀ y : Square, Set ((γ *ᵖ V) y) := fun y =>
    {v | ∀ u : unitInterval, y = (u, 0) →
      TotalSpace.mk' F (E := γ *ᵖ V) y v = TotalSpace.mk' F (E := γ *ᵖ V) (u, 0) (s u)}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y v hv w hw a b _ _ hab u hu
    subst hu
    have h1 : v = s u := TotalSpace.mk_inj.mp (hv u rfl)
    have h2 : w = s u := TotalSpace.mk_inj.mp (hw u rfl)
    rw [h1, h2, ← add_smul, hab, one_smul]
  have Hloc : ∀ x₀ : Square, ∃ U ∈ 𝓝 x₀, ∃ s_loc : (x : Square) → (γ *ᵖ V) x,
      ContMDiffOn squareModel (squareModel.prod 𝓘(ℝ, F)) ∞
        (fun x => TotalSpace.mk' F (E := γ *ᵖ V) x (s_loc x)) U ∧ ∀ y ∈ U, s_loc y ∈ t y := by
    intro x₀
    by_cases h0 : x₀.2 = 0
    · let e := trivializationAt F (γ *ᵖ V) x₀
      have : MemTrivializationAtlas e :=
        inferInstanceAs (MemTrivializationAtlas (trivializationAt F (γ *ᵖ V) x₀))
      have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F (γ *ᵖ V) x₀
      have hc : Continuous (fun y : Square => ((y.1, 0) : Square)) :=
        Continuous.prodMk continuous_fst continuous_const
      refine ⟨e.baseSet ∩ (fun y : Square => ((y.1, 0) : Square)) ⁻¹' e.baseSet, ?_,
        fun y => e.symm y (e (TotalSpace.mk' F (E := γ *ᵖ V) (y.1, 0) (s y.1))).2, ?_, ?_⟩
      · apply IsOpen.mem_nhds (e.open_baseSet.inter (e.open_baseSet.preimage hc))
        refine ⟨hx₀, ?_⟩
        have hx : ((x₀.1, 0) : Square) = x₀ := Prod.ext rfl h0.symm
        show ((x₀.1, 0) : Square) ∈ e.baseSet
        rw [hx]
        exact hx₀
      · have hσ : ContMDiff squareModel (squareModel.prod 𝓘(ℝ, F)) ∞
            (fun x : Square => TotalSpace.mk' F (E := γ *ᵖ V) (x.1, 0) (s x.1)) :=
          hs.comp contMDiff_fst
        have hmaps : MapsTo (fun x : Square => TotalSpace.mk' F (E := γ *ᵖ V) (x.1, 0) (s x.1))
            (e.baseSet ∩ (fun y : Square => ((y.1, 0) : Square)) ⁻¹' e.baseSet) e.source :=
          fun z hz => e.mem_source.2 hz.2
        have key : ContMDiffOn squareModel 𝓘(ℝ, F) ∞
            (fun x : Square => (e (TotalSpace.mk' F (E := γ *ᵖ V) (x.1, 0) (s x.1))).2)
            (e.baseSet ∩ (fun y : Square => ((y.1, 0) : Square)) ⁻¹' e.baseSet) :=
          ((e.contMDiffOn_iff hmaps).1 hσ.contMDiffOn).2
        intro y hy
        rw [e.contMDiffWithinAt_section _ hy.1]
        refine (key y hy).congr (fun z hz => ?_) ?_
        · simp only [e.apply_mk_symm hz.1]
        · simp only [e.apply_mk_symm hy.1]
      · intro y hy u hu
        subst hu
        exact TotalSpace.mk_inj.mpr (e.symm_apply_apply_mk hy.1 (s u))
    · refine ⟨{y : Square | y.2 ≠ 0}, ?_, fun _ => 0, ?_, ?_⟩
      · exact (isOpen_ne_fun continuous_snd continuous_const).mem_nhds h0
      · exact (contMDiff_zeroSection ℝ (γ *ᵖ V)).contMDiffOn
      · intro y hy u hu
        subst hu
        exact absurd rfl hy
  have hVB : VectorBundle ℝ F (γ *ᵖ V) := inferInstance
  obtain ⟨S, hSm, hS⟩ := OMA.P_mo_470707.helper (F := F) squareModel (γ *ᵖ V)
    (iG := fun x => iG0 (γ x))
    (iM := fun x => iM0 (γ x)) (iV := hVB) t ht Hloc
  exact ⟨S, hSm, fun u => TotalSpace.mk_inj.mp (hS (u, 0) u rfl)⟩
