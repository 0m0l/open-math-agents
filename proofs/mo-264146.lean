import OMAStatements.S_mo_264146

open OMA.S_mo_264146

theorem locEq_refl_aux {X : Type} [TopologicalSpace X] (x : X) : LocEq x x :=
  ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, Set.mem_univ x, Set.mem_univ x,
    Homeomorph.refl _, rfl⟩

theorem locEq_symm_aux {X : Type} [TopologicalSpace X] {x y : X} (h : LocEq x y) : LocEq y x := by
  obtain ⟨U, V, hU, hV, hx, hy, φ, hφ⟩ := h
  refine ⟨V, U, hV, hU, hy, hx, φ.symm, ?_⟩
  have : φ.symm ⟨y, hy⟩ = ⟨x, hx⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext hφ.symm
  rw [this]

theorem locEq_isolated_aux {X : Type} [TopologicalSpace X] {x y : X}
    (hx : IsOpen ({x} : Set X)) (hy : IsOpen ({y} : Set X)) : LocEq x y := by
  refine ⟨{x}, {y}, hx, hy, Set.mem_singleton x, Set.mem_singleton y,
    Homeomorph.homeomorphOfUnique _ _, ?_⟩
  exact Set.mem_singleton_iff.mp
    ((Homeomorph.homeomorphOfUnique ({x} : Set X) ({y} : Set X)) ⟨x, Set.mem_singleton x⟩).2

theorem not_locEq_aux {X : Type} [TopologicalSpace X] {x y : X}
    (hx : ¬ IsOpen ({x} : Set X)) (hy : IsOpen ({y} : Set X)) : ¬ LocEq x y := by
  rintro ⟨U, V, hU, hV, hxU, hyV, φ, hφ⟩
  apply hx
  have h1 : IsOpen ({⟨y, hyV⟩} : Set V) := by
    have : ({⟨y, hyV⟩} : Set V) = Subtype.val ⁻¹' ({y} : Set X) := by
      ext z
      simp [Subtype.ext_iff]
    rw [this]
    exact hy.preimage continuous_subtype_val
  have h2 : IsOpen (φ ⁻¹' ({⟨y, hyV⟩} : Set V)) := h1.preimage φ.continuous
  have h3 : φ ⁻¹' ({⟨y, hyV⟩} : Set V) = {⟨x, hxU⟩} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      have : φ z = φ ⟨x, hxU⟩ := by
        rw [hz]
        exact (Subtype.ext hφ).symm
      exact φ.injective this
    · intro hz
      rw [hz]
      exact Subtype.ext hφ
  rw [h3] at h2
  have h4 := hU.isOpenMap_subtype_val _ h2
  simpa using h4

theorem top_not_open_aux : ¬ IsOpen ({⊤} : Set ℕ∞) := by
  intro h
  have h1 : ({⊤} : Set ℕ∞) ∈ nhds (⊤ : ℕ∞) := h.mem_nhds rfl
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℕ∞) ∈ ({⊤} : Set ℕ∞) :=
    ENat.tendsto_natCast_nhds_top h1
  obtain ⟨n, hn⟩ := h2.exists
  exact ENat.natCast_ne_top n (Set.mem_singleton_iff.mp hn)

theorem class_top_aux : {z : ℕ∞ | LocEq (⊤ : ℕ∞) z} = {⊤} := by
  ext z
  show LocEq (⊤ : ℕ∞) z ↔ z ∈ ({⊤} : Set ℕ∞)
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hz
    exact not_locEq_aux top_not_open_aux (ENat.isOpen_singleton hz) h
  · rintro rfl
    exact locEq_refl_aux _

theorem class_zero_aux : {z : ℕ∞ | LocEq (0 : ℕ∞) z} = {⊤}ᶜ := by
  ext z
  show LocEq (0 : ℕ∞) z ↔ z ∈ ({⊤} : Set ℕ∞)ᶜ
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · intro h hz
    subst hz
    exact not_locEq_aux top_not_open_aux (ENat.isOpen_singleton (by simp))
      (locEq_symm_aux h) |>.elim
  · intro hz
    exact locEq_isolated_aux (ENat.isOpen_singleton (by simp)) (ENat.isOpen_singleton hz)

theorem locEq_line_circle_aux : LocEq (Sum.inl (0 : ℝ) : ℝ ⊕ Circle) (Sum.inr 1) := by
  obtain ⟨e, he0, he⟩ := isLocalHomeomorph_circleExp (0 : ℝ)
  have hs : IsOpen (Sum.inl '' e.source : Set (ℝ ⊕ Circle)) :=
    isOpenMap_inl _ e.open_source
  have ht : IsOpen (Sum.inr '' e.target : Set (ℝ ⊕ Circle)) :=
    isOpenMap_inr _ e.open_target
  have hx : (Sum.inl 0 : ℝ ⊕ Circle) ∈ (Sum.inl '' e.source : Set (ℝ ⊕ Circle)) :=
    ⟨0, he0, rfl⟩
  have h1 : e 0 = 1 := by
    have := congrFun he 0
    simpa using this.symm
  have hy : (Sum.inr 1 : ℝ ⊕ Circle) ∈ (Sum.inr '' e.target : Set (ℝ ⊕ Circle)) :=
    ⟨1, h1 ▸ e.map_source he0, rfl⟩
  refine ⟨_, _, hs, ht, hx, hy,
    ((Topology.IsEmbedding.inl).homeomorphImage e.source).symm.trans
      (e.toHomeomorphSourceTarget.trans ((Topology.IsEmbedding.inr).homeomorphImage e.target)),
    ?_⟩
  have hsym : (((Topology.IsEmbedding.inl).homeomorphImage e.source).symm
      ⟨Sum.inl 0, hx⟩) = ⟨0, he0⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext rfl
  simp only [Homeomorph.trans_apply, hsym]
  have h2 : (e.toHomeomorphSourceTarget ⟨0, he0⟩ : Circle) = 1 := by
    simpa using h1
  have h3 : e.toHomeomorphSourceTarget ⟨0, he0⟩ = ⟨1, h1 ▸ e.map_source he0⟩ :=
    Subtype.ext h2
  rw [h3]
  rfl

theorem no_homeo_aux : ¬ ∃ h : (ℝ ⊕ Circle) ≃ₜ (ℝ ⊕ Circle), h (Sum.inl 0) = Sum.inr 1 := by
  rintro ⟨h, hh⟩
  set S : Set (ℝ ⊕ Circle) := h.symm '' Set.range Sum.inr with hS
  have hSopen : IsOpen S := h.symm.isOpenMap _ (isOpen_range_inr : IsOpen (Set.range (Sum.inr : Circle → ℝ ⊕ Circle)))
  have hSclosed : IsClosed S := h.symm.isClosedMap _ (isClosed_range_inr : IsClosed (Set.range (Sum.inr : Circle → ℝ ⊕ Circle)))
  have hScomp : IsCompact S := (isCompact_range (continuous_inr : Continuous (Sum.inr : Circle → ℝ ⊕ Circle))).image h.symm.continuous
  have hmem : (Sum.inl 0 : ℝ ⊕ Circle) ∈ S :=
    ⟨Sum.inr 1, ⟨1, rfl⟩, by rw [Homeomorph.symm_apply_eq]; exact hh.symm⟩
  have hcl : IsClopen (Sum.inl ⁻¹' S : Set ℝ) :=
    ⟨hSclosed.preimage continuous_inl, hSopen.preimage continuous_inl⟩
  have huniv : (Sum.inl ⁻¹' S : Set ℝ) = Set.univ := hcl.eq_univ ⟨0, hmem⟩
  have hsub : Set.range (Sum.inl : ℝ → ℝ ⊕ Circle) ⊆ S := by
    rintro _ ⟨r, rfl⟩
    have : r ∈ (Sum.inl ⁻¹' S : Set ℝ) := by rw [huniv]; trivial
    exact this
  have hcomp : IsCompact (Set.range (Sum.inl : ℝ → ℝ ⊕ Circle)) :=
    hScomp.of_isClosed_subset isClosed_range_inl hsub
  have : IsCompact (Set.univ : Set ℝ) := by
    rw [(Topology.IsEmbedding.inl : Topology.IsEmbedding (Sum.inl : ℝ → ℝ ⊕ Circle)).isCompact_iff, Set.image_univ]
    exact hcomp
  exact NoncompactSpace.noncompact_univ this

theorem OMA.solution : type_of% @OMA.S_mo_264146.main := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, locEq_line_circle_aux, no_homeo_aux⟩
  · rw [class_top_aux]; exact top_not_open_aux
  · rw [class_top_aux]; exact isClosed_singleton
  · rw [class_zero_aux]; exact isOpen_compl_singleton
  · rw [class_zero_aux, isClosed_compl_iff]; exact top_not_open_aux
