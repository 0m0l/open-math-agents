import OMAStatements.S_mo_292403
import Mathlib

/-!
# Proof of MO-292403: Connected components in qcqs schemes are local

We prove a purely topological theorem for any spectral space `X` and compact open subset `U ⊆ X`:
if `Z ⊆ U` is closed in `X` and is a connected component of `U`, then `Z` is a connected component
of `X`. The proof uses the compactness of the constructible topology on spectral spaces.
-/

namespace OMA.P_mo_292403

open Topology TopologicalSpace

private lemma isClosed_constructible_of_isClosed {X : Type*} [TopologicalSpace X]
    [PrespectralSpace X] {s : Set X} (hs : IsClosed s) :
    IsClosed[constructibleTopology X] s := by
  have heq : sᶜ = ⋃₀ {U : Set X | IsOpen U ∧ IsCompact U ∧ U ⊆ sᶜ} := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
    refine ⟨fun hx => ?_, fun ⟨U, ⟨_, _, hUs⟩, hxU⟩ => hUs hxU⟩
    obtain ⟨U, ⟨hUo, hUc⟩, hxU, hUs⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hx hs.isOpen_compl
    exact ⟨U, ⟨hUo, hUc, hUs⟩, hxU⟩
  refine @IsClosed.mk _ (constructibleTopology X) s ?_
  rw [heq]
  exact @isOpen_sUnion _ (constructibleTopology X) _ fun U hU =>
    hU.2.1.isOpen_constructibleTopology_of_isOpen hU.1

private lemma isClosed_constructible_of_isCompact_of_isOpen {X : Type*} [TopologicalSpace X]
    {s : Set X} (hc : IsCompact s) (ho : IsOpen s) :
    IsClosed[constructibleTopology X] s := by
  refine @IsClosed.mk _ (constructibleTopology X) s ?_
  have hc' : IsCompact sᶜᶜ := by simpa using hc
  exact hc'.isOpen_constructibleTopology_of_isClosed ho.isClosed_compl

private lemma nonempty_sInter_constructible {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    {S : Set (Set X)}
    (hS_closed : ∀ t ∈ S, IsClosed[constructibleTopology X] t)
    (hS_fip : ∀ F ⊆ S, F.Finite → (⋂₀ F).Nonempty) :
    (⋂₀ S).Nonempty := by
  let e : X → WithConstructibleTopology X := WithTopology.toTopology (constructibleTopology X)
  let S' : Set (Set (WithConstructibleTopology X)) := (fun t => e '' t) '' S
  have hS'_closed : ∀ t' ∈ S', IsClosed t' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [WithConstructibleTopology.isClosed_iff]
    rw [Set.preimage_image_eq _ (WithTopology.toTopology_injective _)]
    exact hS_closed t ht
  have hS'_fip : ∀ F' ⊆ S', F'.Finite → (⋂₀ F').Nonempty := by
    intro F' hF' hF'_fin
    let F : Set (Set X) := {t ∈ S | e '' t ∈ F'}
    have hF_sub : F ⊆ S := fun _ ht => ht.1
    have hF_fin : F.Finite := by
      refine (hF'_fin.preimage ?_).subset (fun _ ht => ht.2)
      intro a _ b _ hab
      exact (WithTopology.toTopology_injective _).image_injective hab
    obtain ⟨x, hx⟩ := hS_fip F hF_sub hF_fin
    refine ⟨e x, ?_⟩
    intro t' ht'
    obtain ⟨t, htS, rfl⟩ := hF' ht'
    exact ⟨x, hx t ⟨htS, ht'⟩, rfl⟩
  obtain ⟨y, hy⟩ := CompactSpace.nonempty_sInter hS'_closed hS'_fip
  refine ⟨WithTopology.ofTopology y, fun t ht => ?_⟩
  obtain ⟨x, hxt, hxy⟩ := hy (e '' t) ⟨t, ht, rfl⟩
  have hx : x = WithTopology.ofTopology y := by
    rw [← hxy]
  rwa [← hx]

private lemma sInter_finite_mem_of_inter_closed {X : Type*} {𝒞 : Set (Set X)}
    (huniv : Set.univ ∈ 𝒞) (hinter : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ∩ B ∈ 𝒞)
    {F : Set (Set X)} (hF : F ⊆ 𝒞) (hF_fin : F.Finite) :
    ⋂₀ F ∈ 𝒞 := by
  refine Set.Finite.induction_on (motive := fun s _ => s ⊆ 𝒞 → ⋂₀ s ∈ 𝒞) F hF_fin ?_ ?_ hF
  · intro _
    simpa using huniv
  · intro a s _ _ ih hF
    rw [Set.sInter_insert]
    exact hinter a (hF (Set.mem_insert a s)) (⋂₀ s)
      (ih (fun x hx => hF (Set.mem_insert_of_mem a hx)))

private lemma exists_mem_disjoint_of_sInter_empty_constructible {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    {𝒞 : Set (Set X)} (huniv : Set.univ ∈ 𝒞) (hinter : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ∩ B ∈ 𝒞)
    (h𝒞_closed : ∀ W ∈ 𝒞, IsClosed[constructibleTopology X] W)
    {K : Set X} (hK_closed : IsClosed[constructibleTopology X] K)
    (hempty : (⋂₀ 𝒞) ∩ K = ∅) :
    ∃ W ∈ 𝒞, W ∩ K = ∅ := by
  by_contra h
  push Not at h
  have hS := nonempty_sInter_constructible (S := insert K 𝒞)
    (by
      intro t ht
      rcases ht with rfl | ht
      · exact hK_closed
      · exact h𝒞_closed t ht)
    (by
      intro F hF hF_fin
      let F' := F \ {K}
      have hF'_sub : F' ⊆ 𝒞 := by
        intro t ht
        rcases hF ht.1 with rfl | htC
        · exact (ht.2 rfl).elim
        · exact htC
      have hW_mem : ⋂₀ F' ∈ 𝒞 :=
        sInter_finite_mem_of_inter_closed huniv hinter hF'_sub hF_fin.sdiff
      obtain ⟨x, hxW, hxK⟩ := h (⋂₀ F') hW_mem
      refine ⟨x, fun t htF => ?_⟩
      by_cases htK : t = K
      · rwa [htK]
      · exact hxW t ⟨htF, htK⟩)
  obtain ⟨x, hx⟩ := hS
  have hxK : x ∈ K := hx K (Set.mem_insert K 𝒞)
  have hxQ : x ∈ ⋂₀ 𝒞 := fun W hW => hx W (Set.mem_insert_of_mem K hW)
  have : x ∈ (⋂₀ 𝒞) ∩ K := ⟨hxQ, hxK⟩
  rw [hempty] at this
  exact this

/-- In any spectral space, the connected component of a point equals the intersection of all
clopen subsets containing it. -/
private lemma connectedComponent_eq_sInter_isClopen {Y : Type*} [TopologicalSpace Y]
    [SpectralSpace Y] (y₀ : Y) :
    connectedComponent y₀ = ⋂₀ {W : Set Y | IsClopen W ∧ y₀ ∈ W} := by
  let 𝒞 : Set (Set Y) := {W : Set Y | IsClopen W ∧ y₀ ∈ W}
  let Q : Set Y := ⋂₀ 𝒞
  have huniv : Set.univ ∈ 𝒞 := ⟨isClopen_univ, Set.mem_univ y₀⟩
  have hinter : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ∩ B ∈ 𝒞 := fun A hA B hB =>
    ⟨hA.1.inter hB.1, ⟨hA.2, hB.2⟩⟩
  have h𝒞_closed_c : ∀ W ∈ 𝒞, IsClosed[constructibleTopology Y] W := fun W hW =>
    isClosed_constructible_of_isClosed hW.1.isClosed
  have hQ_closed : IsClosed Q := isClosed_sInter fun W hW => hW.1.isClosed
  have hy₀Q : y₀ ∈ Q := fun W hW => hW.2
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx W hW
    exact hW.1.connectedComponent_subset hW.2 hx
  · refine IsPreconnected.subset_connectedComponent ?_ hy₀Q
    by_contra hnot
    rw [IsPreconnected] at hnot
    push Not at hnot
    obtain ⟨O₁, O₂, hO₁, hO₂, hQsub, hQO₁, hQO₂, hdisj⟩ := hnot
    have hQO₁_eq : Q ∩ O₁ = Q \ O₂ := by
      ext x
      constructor
      · rintro ⟨hxQ, hxO₁⟩
        refine ⟨hxQ, fun hxO₂ => ?_⟩
        have : x ∈ Q ∩ (O₁ ∩ O₂) := ⟨hxQ, hxO₁, hxO₂⟩
        rw [hdisj] at this
        exact this
      · rintro ⟨hxQ, hxO₂⟩
        exact ⟨hxQ, (hQsub hxQ).resolve_right hxO₂⟩
    have hQO₂_eq : Q ∩ O₂ = Q \ O₁ := by
      ext x
      constructor
      · rintro ⟨hxQ, hxO₂⟩
        refine ⟨hxQ, fun hxO₁ => ?_⟩
        have : x ∈ Q ∩ (O₁ ∩ O₂) := ⟨hxQ, hxO₁, hxO₂⟩
        rw [hdisj] at this
        exact this
      · rintro ⟨hxQ, hxO₁⟩
        exact ⟨hxQ, (hQsub hxQ).resolve_left hxO₁⟩
    have hQO₁_cpt : IsCompact (Q ∩ O₁) := by
      rw [hQO₁_eq]
      exact (hQ_closed.inter hO₂.isClosed_compl).isCompact
    have hQO₂_cpt : IsCompact (Q ∩ O₂) := by
      rw [hQO₂_eq]
      exact (hQ_closed.inter hO₁.isClosed_compl).isCompact
    obtain ⟨V₁, hV₁c, hV₁o, hQO₁V₁, hV₁O₁⟩ :=
      PrespectralSpace.exists_isCompact_and_isOpen_between hQO₁_cpt hO₁ Set.inter_subset_right
    obtain ⟨V₂, hV₂c, hV₂o, hQO₂V₂, hV₂O₂⟩ :=
      PrespectralSpace.exists_isCompact_and_isOpen_between hQO₂_cpt hO₂ Set.inter_subset_right
    have hQV : Q ⊆ V₁ ∪ V₂ := by
      intro x hx
      rcases hQsub hx with hx₁ | hx₂
      · exact Or.inl (hQO₁V₁ ⟨hx, hx₁⟩)
      · exact Or.inr (hQO₂V₂ ⟨hx, hx₂⟩)
    have hQ_compl_empty : Q ∩ (V₁ ∪ V₂)ᶜ = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and,
        not_not]
      exact fun hx => hQV hx
    have hQ_inter_empty : Q ∩ (V₁ ∩ V₂) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxQ, hxV₁, hxV₂⟩
      have : x ∈ Q ∩ (O₁ ∩ O₂) := ⟨hxQ, hV₁O₁ hxV₁, hV₂O₂ hxV₂⟩
      rw [hdisj] at this
      exact this
    obtain ⟨W₁, hW₁, hW₁_empty⟩ :=
      exists_mem_disjoint_of_sInter_empty_constructible huniv hinter h𝒞_closed_c
        (isClosed_constructible_of_isClosed (hV₁o.union hV₂o).isClosed_compl) hQ_compl_empty
    have hV₁₂c : IsCompact (V₁ ∩ V₂) :=
      QuasiSeparatedSpace.inter_isCompact V₁ V₂ hV₁o hV₁c hV₂o hV₂c
    obtain ⟨W₂, hW₂, hW₂_empty⟩ :=
      exists_mem_disjoint_of_sInter_empty_constructible huniv hinter h𝒞_closed_c
        (isClosed_constructible_of_isCompact_of_isOpen hV₁₂c (hV₁o.inter hV₂o)) hQ_inter_empty
    let W₀ : Set Y := W₁ ∩ W₂
    have hW₀ : W₀ ∈ 𝒞 := hinter W₁ hW₁ W₂ hW₂
    have hW₀_sub : W₀ ⊆ V₁ ∪ V₂ := by
      intro x hx
      by_contra hnx
      have : x ∈ W₁ ∩ (V₁ ∪ V₂)ᶜ := ⟨hx.1, hnx⟩
      rw [hW₁_empty] at this
      exact this
    have hW₀_disj : W₀ ∩ (V₁ ∩ V₂) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hxW₂⟩, hxV₁, hxV₂⟩
      have : x ∈ W₂ ∩ (V₁ ∩ V₂) := ⟨hxW₂, hxV₁, hxV₂⟩
      rw [hW₂_empty] at this
      exact this
    have hW₀V₁_clopen : IsClopen (W₀ ∩ V₁) := by
      refine ⟨?_, hW₀.1.isOpen.inter hV₁o⟩
      rw [← isOpen_compl_iff]
      have hcompl : (W₀ ∩ V₁)ᶜ = W₀ᶜ ∪ (W₀ ∩ V₂) := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]
        constructor
        · intro hx
          by_cases hxW₀ : x ∈ W₀
          · right
            refine ⟨hxW₀, (hW₀_sub hxW₀).resolve_left fun hxV₁ => hx ⟨hxW₀, hxV₁⟩⟩
          · exact Or.inl hxW₀
        · rintro (hxW₀ | ⟨hxW₀, hxV₂⟩) ⟨hxW₀', hxV₁⟩
          · exact hxW₀ hxW₀'
          · have : x ∈ W₀ ∩ (V₁ ∩ V₂) := ⟨hxW₀, hxV₁, hxV₂⟩
            rw [hW₀_disj] at this
            exact this
      rw [hcompl]
      exact hW₀.1.isClosed.isOpen_compl.union (hW₀.1.isOpen.inter hV₂o)
    have hW₀V₂_clopen : IsClopen (W₀ ∩ V₂) := by
      refine ⟨?_, hW₀.1.isOpen.inter hV₂o⟩
      rw [← isOpen_compl_iff]
      have hcompl : (W₀ ∩ V₂)ᶜ = W₀ᶜ ∪ (W₀ ∩ V₁) := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]
        constructor
        · intro hx
          by_cases hxW₀ : x ∈ W₀
          · right
            refine ⟨hxW₀, (hW₀_sub hxW₀).resolve_right fun hxV₂ => hx ⟨hxW₀, hxV₂⟩⟩
          · exact Or.inl hxW₀
        · rintro (hxW₀ | ⟨hxW₀, hxV₁⟩) ⟨hxW₀', hxV₂⟩
          · exact hxW₀ hxW₀'
          · have : x ∈ W₀ ∩ (V₁ ∩ V₂) := ⟨hxW₀, hxV₁, hxV₂⟩
            rw [hW₀_disj] at this
            exact this
      rw [hcompl]
      exact hW₀.1.isClosed.isOpen_compl.union (hW₀.1.isOpen.inter hV₁o)
    rcases hQV hy₀Q with hy₀V₁ | hy₀V₂
    · have hmem : W₀ ∩ V₁ ∈ 𝒞 := ⟨hW₀V₁_clopen, ⟨hW₀.2, hy₀V₁⟩⟩
      obtain ⟨z, hzQ, hzO₂⟩ := hQO₂
      have hzW₀V₁ : z ∈ W₀ ∩ V₁ := hzQ (W₀ ∩ V₁) hmem
      have hzV₂ : z ∈ V₂ := hQO₂V₂ ⟨hzQ, hzO₂⟩
      have : z ∈ W₀ ∩ (V₁ ∩ V₂) := ⟨hzW₀V₁.1, hzW₀V₁.2, hzV₂⟩
      rw [hW₀_disj] at this
      exact this
    · have hmem : W₀ ∩ V₂ ∈ 𝒞 := ⟨hW₀V₂_clopen, ⟨hW₀.2, hy₀V₂⟩⟩
      obtain ⟨z, hzQ, hzO₁⟩ := hQO₁
      have hzW₀V₂ : z ∈ W₀ ∩ V₂ := hzQ (W₀ ∩ V₂) hmem
      have hzV₁ : z ∈ V₁ := hQO₁V₁ ⟨hzQ, hzO₁⟩
      have : z ∈ W₀ ∩ (V₁ ∩ V₂) := ⟨hzW₀V₂.1, hzV₁, hzW₀V₂.2⟩
      rw [hW₀_disj] at this
      exact this

/-- General spectral space theorem: if `U` is a compact open subset of a spectral space `X`
and `Z ⊆ U` is closed in `X` and a connected component of `U`, then `Z` is a connected
component of `X`. -/
private lemma spectral_connectedComponent_of_compactOpen {X : Type*} [TopologicalSpace X]
    [SpectralSpace X] {U Z : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (hZc : IsClosed Z) (hZU : Z ⊆ U)
    (hZcomp : ∃ x ∈ U, connectedComponentIn U x = Z) :
    ∃ x : X, connectedComponent x = Z := by
  obtain ⟨x₀, hx₀U, hx₀Z⟩ := hZcomp
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  have : SpectralSpace U := hUo.isOpenEmbedding_subtypeVal.spectralSpace
  let u₀ : U := ⟨x₀, hx₀U⟩
  let 𝒞U : Set (Set U) := {V : Set U | IsClopen V ∧ u₀ ∈ V}
  let 𝒞 : Set (Set X) := (fun V : Set U => (Subtype.val '' V : Set X)) '' 𝒞U
  have hU_mem : U ∈ 𝒞 := by
    refine ⟨Set.univ, ⟨isClopen_univ, Set.mem_univ u₀⟩, ?_⟩
    simp
  have h𝒞_inter : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ∩ B ∈ 𝒞 := by
    rintro _ ⟨V₁, hV₁, rfl⟩ _ ⟨V₂, hV₂, rfl⟩
    refine ⟨V₁ ∩ V₂, ⟨hV₁.1.inter hV₂.1, ⟨hV₁.2, hV₂.2⟩⟩, ?_⟩
    exact Set.image_inter Subtype.val_injective
  have h𝒞_fin_inter : ∀ F ⊆ 𝒞, F.Finite → ∃ W ∈ 𝒞, W ⊆ ⋂₀ F := by
    intro F hF hF_fin
    refine Set.Finite.induction_on (motive := fun s _ => s ⊆ 𝒞 → ∃ W ∈ 𝒞, W ⊆ ⋂₀ s)
      F hF_fin ?_ ?_ hF
    · intro _
      exact ⟨U, hU_mem, by simp⟩
    · intro a s _ _ ih hF
      obtain ⟨W, hW, hWs⟩ := ih (fun t ht => hF (Set.mem_insert_of_mem a ht))
      refine ⟨a ∩ W, h𝒞_inter a (hF (Set.mem_insert a s)) W hW, ?_⟩
      rw [Set.sInter_insert]
      exact Set.inter_subset_inter_right a hWs
  have hZ_eq_sInter : Z = ⋂₀ 𝒞 := by
    have h1 : Z = Subtype.val '' connectedComponent u₀ := by
      rw [← hx₀Z, connectedComponentIn_eq_image hx₀U]
    rw [h1, connectedComponent_eq_sInter_isClopen u₀]
    ext y
    constructor
    · rintro ⟨⟨y, hyU⟩, hy, rfl⟩
      rintro _ ⟨V, hV, rfl⟩
      exact ⟨⟨y, hyU⟩, hy V hV, rfl⟩
    · intro hy
      have hyU : y ∈ U := hy U hU_mem
      refine ⟨⟨y, hyU⟩, fun V hV => ?_, rfl⟩
      obtain ⟨v, hvV, hvy⟩ := hy (Subtype.val '' V) ⟨V, hV, rfl⟩
      have hv_eq : v = ⟨y, hyU⟩ := Subtype.ext hvy
      rwa [← hv_eq]
  have h𝒞_open_cpt : ∀ W ∈ 𝒞, IsOpen W ∧ IsCompact W := by
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨hUo.isOpenMap_subtype_val V hV.1.isOpen,
      hV.1.isClosed.isCompact.image continuous_subtype_val⟩
  have h_exists_cl : ∃ W ∈ 𝒞, closure W ⊆ U := by
    by_contra hnot
    push Not at hnot
    have hne_cl : ∀ W ∈ 𝒞, (closure W ∩ Uᶜ).Nonempty := fun W hW => by
      obtain ⟨x, hxcl, hxU⟩ := Set.not_subset.mp (hnot W hW)
      exact ⟨x, hxcl, hxU⟩
    let ℱ₁ : Set (Set X) := insert Uᶜ ((fun W => closure W) '' 𝒞)
    have hℱ₁_closed : ∀ t ∈ ℱ₁, IsClosed t := by
      rintro t (rfl | ⟨W, _, rfl⟩)
      · exact hUo.isClosed_compl
      · exact isClosed_closure
    have hℱ₁_fip : ∀ F ⊆ ℱ₁, F.Finite → (⋂₀ F).Nonempty := by
      intro F hF hF_fin
      have hsub : F \ {Uᶜ} ⊆ (fun W => closure W) '' 𝒞 := by
        intro t ht
        rcases hF ht.1 with rfl | ht'
        · exact (ht.2 rfl).elim
        · exact ht'
      have hW_exists : ∀ S : Set (Set X), S ⊆ (fun W => closure W) '' 𝒞 → S.Finite →
          ∃ W ∈ 𝒞, ∀ t ∈ S, closure W ⊆ t := by
        intro S hS hS_fin
        refine Set.Finite.induction_on
          (motive := fun s _ => s ⊆ (fun W => closure W) '' 𝒞 → ∃ W ∈ 𝒞, ∀ t ∈ s, closure W ⊆ t)
          S hS_fin ?_ ?_ hS
        · intro _
          exact ⟨U, hU_mem, by simp⟩
        · intro a s _ _ ih hS
          obtain ⟨W₁, hW₁, hW₁a⟩ := hS (Set.mem_insert a s)
          obtain ⟨W₂, hW₂, hW₂s⟩ := ih (fun t ht => hS (Set.mem_insert_of_mem a ht))
          refine ⟨W₁ ∩ W₂, h𝒞_inter W₁ hW₁ W₂ hW₂, fun t ht => ?_⟩
          rcases ht with rfl | hts
          · rw [← hW₁a]
            exact closure_mono Set.inter_subset_left
          · exact (closure_mono Set.inter_subset_right).trans (hW₂s t hts)
      obtain ⟨W, hW, hWsub⟩ := hW_exists (F \ {Uᶜ}) hsub hF_fin.sdiff
      obtain ⟨x, hxW, hxUc⟩ := hne_cl W hW
      refine ⟨x, fun t htF => ?_⟩
      by_cases htUc : t = Uᶜ
      · rwa [htUc]
      · exact hWsub t ⟨htF, htUc⟩ hxW
    obtain ⟨x, hx⟩ := CompactSpace.nonempty_sInter hℱ₁_closed hℱ₁_fip
    have hxUc : x ∈ Uᶜ := hx Uᶜ (Set.mem_insert Uᶜ _)
    have hx_cl : ∀ W ∈ 𝒞, x ∈ closure W := fun W hW =>
      hx (closure W) (Set.mem_insert_of_mem Uᶜ ⟨W, hW, rfl⟩)
    let 𝒪 : Set (Set X) := {O : Set X | IsOpen O ∧ IsCompact O ∧ x ∈ O}
    let ℬ : Set (Set X) := 𝒞 ∪ 𝒪
    have hℬ_closed : ∀ t ∈ ℬ, IsClosed[constructibleTopology X] t := by
      rintro t (ht | ht)
      · have h := h𝒞_open_cpt t ht
        exact isClosed_constructible_of_isCompact_of_isOpen h.2 h.1
      · exact isClosed_constructible_of_isCompact_of_isOpen ht.2.1 ht.1
    have hℬ_fip : ∀ F ⊆ ℬ, F.Finite → (⋂₀ F).Nonempty := by
      intro F hF hF_fin
      let FC : Set (Set X) := F ∩ 𝒞
      let FO : Set (Set X) := F \ 𝒞
      have hFC_sub : FC ⊆ 𝒞 := Set.inter_subset_right
      have hFC_fin : FC.Finite := hF_fin.subset Set.inter_subset_left
      obtain ⟨W, hW, hWFC⟩ := h𝒞_fin_inter FC hFC_sub hFC_fin
      have hFO_sub : FO ⊆ 𝒪 := by
        intro t ht
        rcases hF ht.1 with htC | htO
        · exact (ht.2 htC).elim
        · exact htO
      have hFO_fin : FO.Finite := hF_fin.sdiff
      have hFO_open : IsOpen (⋂₀ FO) := hFO_fin.isOpen_sInter fun O hO => (hFO_sub hO).1
      have hx_FO : x ∈ ⋂₀ FO := fun O hO => (hFO_sub hO).2.2
      obtain ⟨y, hyFO, hyW⟩ := mem_closure_iff.mp (hx_cl W hW) (⋂₀ FO) hFO_open hx_FO
      refine ⟨y, fun t htF => ?_⟩
      by_cases htC : t ∈ 𝒞
      · exact hWFC hyW t ⟨htF, htC⟩
      · exact hyFO t ⟨htF, htC⟩
    obtain ⟨z, hz⟩ := nonempty_sInter_constructible hℬ_closed hℬ_fip
    have hzZ : z ∈ Z := by
      rw [hZ_eq_sInter]
      exact fun W hW => hz W (Or.inl hW)
    have hx_cl_z : x ∈ closure ({z} : Set X) := by
      rw [mem_closure_iff]
      intro V hVo hxV
      obtain ⟨O, ⟨hOo, hOc⟩, hxO, hOV⟩ :=
        PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxV hVo
      have hzO : z ∈ O := hz O (Or.inr ⟨hOo, hOc, hxO⟩)
      exact ⟨z, hOV hzO, rfl⟩
    have hxZ : x ∈ Z := by
      have hsub : closure ({z} : Set X) ⊆ Z :=
        hZc.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hzZ)
      exact hsub hx_cl_z
    exact hxUc (hZU hxZ)
  obtain ⟨W, hW, hW_cl_sub⟩ := h_exists_cl
  obtain ⟨V, hV, rfl⟩ := hW
  have hW_open : IsOpen (Subtype.val '' V : Set X) :=
    hUo.isOpenMap_subtype_val V hV.1.isOpen
  have hW_closed : IsClosed (Subtype.val '' V : Set X) := by
    obtain ⟨F, hFc, hFV⟩ := isClosed_induced_iff.mp hV.1.isClosed
    have hW_eq : (Subtype.val '' V : Set X) = F ∩ U := by
      ext y
      constructor
      · rintro ⟨⟨y, hyU⟩, hyV, rfl⟩
        have hyF : y ∈ F := by
          change (⟨y, hyU⟩ : U) ∈ Subtype.val ⁻¹' F
          rwa [hFV]
        exact ⟨hyF, hyU⟩
      · rintro ⟨hyF, hyU⟩
        refine ⟨⟨y, hyU⟩, ?_, rfl⟩
        rw [← hFV]
        exact hyF
    have hcl_sub : closure (Subtype.val '' V : Set X) ⊆ Subtype.val '' V := by
      intro y hy
      rw [hW_eq]
      refine ⟨?_, hW_cl_sub hy⟩
      have hsubF : (Subtype.val '' V : Set X) ⊆ F := by
        rw [hW_eq]
        exact Set.inter_subset_left
      exact hFc.closure_subset_iff.mpr hsubF hy
    exact closure_eq_iff_isClosed.mp (Set.Subset.antisymm hcl_sub subset_closure)
  have hW_clopen : IsClopen (Subtype.val '' V : Set X) := ⟨hW_closed, hW_open⟩
  have hx₀W : x₀ ∈ (Subtype.val '' V : Set X) := ⟨u₀, hV.2, rfl⟩
  refine ⟨x₀, Set.Subset.antisymm ?_ ?_⟩
  · have hcc_sub_U : connectedComponent x₀ ⊆ U := by
      refine (hW_clopen.connectedComponent_subset hx₀W).trans ?_
      rintro _ ⟨⟨y, hyU⟩, _, rfl⟩
      exact hyU
    rw [← hx₀Z]
    exact isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent hcc_sub_U
  · rw [← hx₀Z]
    exact isPreconnected_connectedComponentIn.subset_connectedComponent (mem_connectedComponentIn hx₀U)

end OMA.P_mo_292403

theorem OMA.solution : type_of% @OMA.S_mo_292403.main := by
  intro X _ _ U Z hU hZc hZU hZcomp
  have : SpectralSpace X := {}
  exact OMA.P_mo_292403.spectral_connectedComponent_of_compactOpen U.isOpen hU.isCompact hZc hZU hZcomp
