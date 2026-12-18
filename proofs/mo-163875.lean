import OMAStatements.S_mo_163875
import Mathlib

namespace OMA.H163875
open OMA.S_mo_163875 Set

lemma filt_fip {X : Type} [TopologicalSpace X] {F : Set (Set X)} (hF : IsOpenFilter F)
    (t : Finset (Set X)) (ht : (↑t : Set (Set X)) ⊆ F) (U0 : Set X) (hU0 : U0 ∈ F) :
    U0 ∩ ⋂₀ (↑t : Set (Set X)) ∈ F := by
  induction t using Finset.induction_on with
  | empty => simpa using hU0
  | insert a s ha ih =>
    rw [Finset.coe_insert] at ht ⊢
    rw [sInter_insert]
    have h1 := ih (fun x hx => ht (mem_insert_of_mem _ hx))
    have h2 := hF.2.2.2.1 _ h1 a (ht (mem_insert _ _))
    have e : U0 ∩ (a ∩ ⋂₀ (↑s : Set (Set X))) = U0 ∩ ⋂₀ (↑s : Set (Set X)) ∩ a := by
      ext x; simp only [mem_inter_iff]; tauto
    rw [e]; exact h2

theorem X : type_of% @OMA.S_mo_163875.main := by
  intro X _
  tfae_have 1 → 2 := by
    intro h1 𝒰 hU hfip
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨𝒟, hD, hDf, hDu⟩ := h1 (compl '' 𝒰) (by
      rintro _ ⟨U, hU', rfl⟩; exact (hU U hU').isClosed_compl) (by
      rw [sUnion_eq_compl_sInter_compl, compl_eq_univ_sdiff]
      have : compl '' (compl '' 𝒰) = 𝒰 := by rw [image_image]; simp
      rw [this, hne]; simp)
    have h := hfip (compl '' 𝒟) (by
      rintro _ ⟨C, hC, rfl⟩
      obtain ⟨U, hU', rfl⟩ := hD hC
      simpa using hU') (hDf.image _)
    rw [sInter_eq_compl_sUnion_compl] at h
    have : compl '' (compl '' 𝒟) = 𝒟 := by rw [image_image]; simp
    rw [this, hDu] at h
    simp at h
  tfae_have 2 → 5 := by
    intro h2
    by_contra hno
    push_neg at hno
    have hX : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      exact hno ∅ finite_empty (fun x => (IsEmpty.false x).elim)
    obtain ⟨y, hy⟩ := h2 (range fun x : X => (closure {x})ᶜ)
      (by rintro _ ⟨x, rfl⟩; exact isClosed_closure.isOpen_compl) (by
        intro 𝒱 hV hVf
        have hc : ∀ V ∈ 𝒱, ∃ x : X, (closure {x})ᶜ = V := fun V hV' => hV hV'
        choose f hf using hc
        have hS := hVf.dependent_image f
        have hnd := hno _ hS
        rw [dense_iff_closure_eq] at hnd
        obtain ⟨z, hz⟩ : ∃ z, z ∉ closure {y : X | ∃ V hV, f V hV = y} := by
          by_contra hh; push_neg at hh; exact hnd (eq_univ_of_forall hh)
        refine ⟨z, fun V hV' => ?_⟩
        rw [← hf V hV']
        intro hz'
        exact hz (closure_mono (singleton_subset_iff.2 (show f V hV' ∈ {y : X | ∃ V hV, f V hV = y} from ⟨V, hV', rfl⟩)) hz'))
    have := hy _ ⟨y, rfl⟩
    exact this (subset_closure rfl)
  tfae_have 5 → 1 := by
    rintro ⟨S, hSf, hSd⟩ 𝒞 hC hCu
    have hc : ∀ s : X, ∃ C ∈ 𝒞, s ∈ C := by
      intro s
      have : s ∈ ⋃₀ 𝒞 := by rw [hCu]; trivial
      simpa using this
    choose c hc1 hc2 using hc
    refine ⟨c '' S, by rintro _ ⟨s, _, rfl⟩; exact hc1 s, hSf.image c, ?_⟩
    rw [sUnion_image]
    have hcl : IsClosed (⋃ s ∈ S, c s) := hSf.isClosed_biUnion (fun s _ => hC _ (hc1 s))
    have hsub : S ⊆ ⋃ s ∈ S, c s := fun s hs => mem_biUnion hs (hc2 s)
    have := closure_minimal hsub hcl
    rw [hSd.closure_eq] at this
    exact eq_univ_of_univ_subset this
  tfae_have 2 → 3 := by
    intro h2 F hF
    apply h2 F hF.1
    intro 𝒱 hV hVf
    obtain ⟨t, rfl⟩ := hVf.exists_finset_coe
    obtain ⟨U0, hU0⟩ := hF.2.1
    have hm := filt_fip hF t hV U0 hU0
    have hne : U0 ∩ ⋂₀ (↑t : Set (Set X)) ≠ ∅ := fun h => hF.2.2.1 (h ▸ hm)
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    exact ⟨x, hx.2⟩
  tfae_have 3 → 2 := by
    intro h3 𝒰 hU hfip
    let F : Set (Set X) := {V | IsOpen V ∧ ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ ⋂₀ 𝒱 ⊆ V}
    have hF : IsOpenFilter F := by
      refine ⟨fun V hV => hV.1, ⟨univ, isOpen_univ, ∅, empty_subset _, finite_empty, by simp⟩, ?_, ?_, ?_⟩
      · rintro ⟨_, 𝒱, hV, hVf, hsub⟩
        obtain ⟨x, hx⟩ := hfip 𝒱 hV hVf
        exact hsub hx
      · rintro U ⟨hUo, 𝒱, hV, hVf, hsub⟩ W ⟨hWo, 𝒲, hW, hWf, hsub'⟩
        refine ⟨hUo.inter hWo, 𝒱 ∪ 𝒲, union_subset hV hW, hVf.union hWf, ?_⟩
        rw [sInter_union]; exact inter_subset_inter hsub hsub'
      · rintro U ⟨_, 𝒱, hV, hVf, hsub⟩ W hWo hUW
        exact ⟨hWo, 𝒱, hV, hVf, hsub.trans hUW⟩
    obtain ⟨x, hx⟩ := h3 F hF
    refine ⟨x, fun U hU' => hx U ⟨hU U hU', {U}, singleton_subset_iff.2 hU', finite_singleton U, by simp⟩⟩
  tfae_have 3 → 4 := fun h3 F hF => h3 F hF.1
  tfae_have 4 → 3 := by
    intro h4 F hF
    obtain ⟨m, hFm, hm⟩ := zorn_subset_nonempty {G : Set (Set X) | IsOpenFilter G} (by
      intro c hc hch hcne
      refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
      obtain ⟨G0, hG0⟩ := hcne
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro U ⟨G, hG, hUG⟩; exact (hc hG).1 U hUG
      · obtain ⟨U, hU⟩ := (hc hG0).2.1; exact ⟨U, G0, hG0, hU⟩
      · rintro ⟨G, hG, h⟩; exact (hc hG).2.2.1 h
      · rintro U ⟨G1, hG1, hU⟩ V ⟨G2, hG2, hV⟩
        rcases hch.total hG1 hG2 with h | h
        · exact ⟨G2, hG2, (hc hG2).2.2.2.1 U (h hU) V hV⟩
        · exact ⟨G1, hG1, (hc hG1).2.2.2.1 U hU V (h hV)⟩
      · rintro U ⟨G, hG, hU⟩ V hVo hUV
        exact ⟨G, hG, (hc hG).2.2.2.2 U hU V hVo hUV⟩) F hF
    obtain ⟨x, hx⟩ := h4 m ⟨hm.1, fun G hG hmG => le_antisymm (hm.2 hG hmG) hmG⟩
    exact ⟨x, fun U hU => hx U (hFm hU)⟩
  tfae_finish
end OMA.H163875

theorem OMA.solution : type_of% @OMA.S_mo_163875.main := OMA.H163875.X
