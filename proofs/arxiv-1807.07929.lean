import OMAStatements.S_arxiv_1807_07929

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_07929.main := by
  intro G _ _ _ _ _ Γ _ _ u
  let q : G → G ⧸ Γ := QuotientGroup.mk
  -- The images of interiors of compact neighborhoods cover the coset space.
  choose V hVcompact hVnhds using fun g : G => exists_compact_mem_nhds g
  have hcover : (univ : Set (G ⧸ Γ)) ⊆ ⋃ g, q '' interior (V g) := by
    intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_iUnion.mpr ⟨g, g, mem_interior_iff_mem_nhds.mpr (hVnhds g), rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun g => q '' interior (V g))
    (fun g => QuotientGroup.isOpenMap_coe _ isOpen_interior) hcover
  let K : Set G := ⋃ g ∈ t, V g
  have hKcompact : IsCompact K := t.isCompact_biUnion (fun g _ => hVcompact g)
  have hrep (g : G) : ∃ k : K, ∃ γ : Γ, g = (k : G) * (γ : G) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ (q g)))
    obtain ⟨hit, k, hk, hq⟩ := mem_iUnion.mp hi
    have hkK : k ∈ K :=
      mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hit, interior_subset hk⟩⟩
    refine ⟨⟨k, hkK⟩, ⟨k⁻¹ * g, QuotientGroup.eq.mp hq⟩, ?_⟩
    change g = k * (k⁻¹ * g)
    group
  let C : Set G := Subtype.val '' conjugatesOf u
  have hΓ : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  have hC : IsClosed C :=
    hΓ.isClosedMap_subtype_val _ (isClosed_discrete _)
  -- The closed relation on K × G records which representatives conjugate
  -- an element back into the subgroup's conjugacy class.
  let f : K × G → G := fun p => (p.1 : G)⁻¹ * p.2 * (p.1 : G)
  have hf : Continuous f := by fun_prop
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  suffices conjugatesOf (u : G) = Prod.snd '' (f ⁻¹' C) by
    rw [this]
    exact isClosedMap_snd_of_compactSpace _ (hC.preimage hf)
  ext x
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := isConj_iff.mp hx
    obtain ⟨k, γ, hγ⟩ := hrep g
    refine ⟨(k, x), ⟨γ * u * γ⁻¹, isConj_iff.mpr ⟨γ, rfl⟩, ?_⟩, rfl⟩
    change (γ : G) * (u : G) * (γ : G)⁻¹ = (k : G)⁻¹ * x * (k : G)
    rw [← hg, hγ]
    group
  · rintro ⟨⟨k, y⟩, ⟨v, hv, heq⟩, rfl⟩
    obtain ⟨γ, hγ⟩ := isConj_iff.mp hv
    have h : (γ : G) * (u : G) * (γ : G)⁻¹ = (k : G)⁻¹ * y * (k : G) :=
      (congrArg (fun w : Γ => (w : G)) hγ).trans heq
    refine isConj_iff.mpr ⟨(k : G) * (γ : G), ?_⟩
    calc
      _ = (k : G) * ((γ : G) * (u : G) * (γ : G)⁻¹) * (k : G)⁻¹ := by group
      _ = y := by rw [h]; group
