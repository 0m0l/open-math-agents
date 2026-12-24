import OMAStatements.S_arxiv_2110_06314
import Mathlib

open OMA.S_arxiv_2110_06314

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_06314.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α RCode D _ _ _ GenExt Code L c hcard
    have hBcard : ∀ d : D, Cardinal.mk (Bset Code L c d) < Cardinal.aleph 2 := by
      intro d
      calc Cardinal.mk ↥(c '' (Code ∩ L d))
          ≤ Cardinal.mk ↥(Code ∩ L d) := Cardinal.mk_image_le
        _ ≤ Cardinal.mk ↥(L d) := Cardinal.mk_le_mk_of_subset Set.inter_subset_right
        _ ≤ Cardinal.aleph 1 := hcard d
        _ < Cardinal.aleph 2 := Cardinal.aleph_lt_aleph.mpr (by norm_num)
    refine ⟨hBcard, ?_⟩
    intro B hcor2 hdich
    let F : Filter (Pomega2 α) :=
      { sets := {E | ConeMem B E}
        univ_sets := by
          obtain ⟨d₀⟩ := ‹Nonempty D›
          exact ⟨d₀, fun _ _ => Set.mem_univ _⟩
        sets_of_superset := by
          intro E₁ E₂ ⟨d₀, hd₀⟩ hsub
          exact ⟨d₀, fun d hd => hsub (hd₀ d hd)⟩
        inter_sets := by
          intro E₁ E₂ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
          obtain ⟨d₀, h₁, h₂⟩ := directed_of (· ≤ ·) d₁ d₂
          exact ⟨d₀, fun d hd => ⟨hd₁ d (h₁.trans hd), hd₂ d (h₂.trans hd)⟩⟩ }
    have hbot : Filter.NeBot F := by
      refine Filter.neBot_iff.mpr ?_
      intro hempty
      have h : (∅ : Set (Pomega2 α)) ∈ F := by
        rw [hempty]
        simp
      obtain ⟨d₀, hd₀⟩ := h
      exact hd₀ d₀ le_rfl
    let U : Ultrafilter (Pomega2 α) :=
      { toFilter := F
        neBot' := hbot
        le_of_le := fun G hG hGF E hEG => by
          rcases hdich E with h | h
          · exact h
          · exfalso
            have h1 : E ∩ Eᶜ ∈ G := Filter.inter_mem hEG (hGF h)
            exact hG.ne (Filter.empty_mem_iff_bot.mp (Set.inter_compl_self E ▸ h1)) }
    have hUmem : ∀ E : Set (Pomega2 α), E ∈ U ↔ ConeMem B E := fun _ => Iff.rfl
    refine ⟨U, ⟨hUmem, ?_, ?_⟩, ?_⟩
    · intro ι E y W hW hgen
      rw [hUmem]
      refine ⟨y, fun d hd => ?_⟩
      refine Set.mem_iInter.mpr fun ξ => ?_
      obtain ⟨u, hdu, z, hzW, hzu⟩ := hgen d hd ξ
      have hBu : B u ∈ E ξ := hW ξ z hzW u hzu
      rwa [hcor2 d u hdu] at hBu
    · intro S₀ y W hW hgen
      rw [hUmem]
      refine ⟨y, fun d hd a ha => ?_⟩
      obtain ⟨u, hdu, z, hzW, hzL⟩ := hgen d hd ⟨a, ha⟩
      obtain ⟨hzCode, hcz⟩ := hW ⟨a, ha⟩ z hzW
      have ha_mem : a ∈ (B u).1 := ⟨z, ⟨hzCode, hzL⟩, hcz⟩
      rwa [hcor2 d u hdu] at ha_mem
    · intro U' hU'
      ext E
      exact (hU'.1 E).trans (hUmem E).symm
  · intro α U hcomp hfine S₀
    have heq : {X : Pomega2 α | S₀.1 ⊆ X.1} = ⋂ a : S₀.1, {X : Pomega2 α | a.1 ∈ X.1} := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.subset_def, Subtype.forall]
    rw [heq]
    exact hcomp S₀.1 S₀.2 (fun a => {X : Pomega2 α | a.1 ∈ X.1}) (fun a => hfine a.1)
  · intro α U hα hsup X₀ hX₀
    have hlt : Cardinal.mk X₀.1 < Cardinal.mk α := lt_of_lt_of_le X₀.2 hα
    have hne : (X₀.1ᶜ : Set α).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      have hmk : Cardinal.mk X₀.1 = Cardinal.mk α := by rw [h]; exact Cardinal.mk_univ
      exact (ne_of_lt hlt) hmk
    obtain ⟨a, ha⟩ := hne
    have hsingle_card : Cardinal.mk ({a} : Set α) < Cardinal.aleph 2 := by
      calc Cardinal.mk ({a} : Set α) = 1 := Cardinal.mk_singleton a
        _ < Cardinal.aleph0 := Cardinal.one_lt_aleph0
        _ = Cardinal.aleph 0 := Cardinal.aleph_zero.symm
        _ ≤ Cardinal.aleph 2 := Cardinal.aleph_le_aleph.mpr (by norm_num)
    have ha_mem : {X : Pomega2 α | a ∈ X.1} ∈ U := by
      have := hsup ⟨{a}, hsingle_card⟩
      simpa [Set.singleton_subset_iff] using this
    have hinter : ({X₀} ∩ {X : Pomega2 α | a ∈ X.1} : Set (Pomega2 α)) ∈ U :=
      Filter.inter_mem hX₀ ha_mem
    have hempty : ({X₀} ∩ {X : Pomega2 α | a ∈ X.1} : Set (Pomega2 α)) = ∅ := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hX
      subst hX
      exact ha
    rw [hempty] at hinter
    exact U.empty_notMem hinter
