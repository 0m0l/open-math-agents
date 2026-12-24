import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1`:
Colors `(n - 1)`-degenerate `L_{≥3}` greedily, then extends to `L_2` via:
1. High-Slack Degeneracy of `L_2` (generalizing High-Slack Pinch),
2. Subcubic Vizing list-edge-coloring (`Δ(G_2) ≤ 3`, generalizing Full Theorem A), or
3. Bipartite `G_2` Galvin kernel (`Δ(G_2) + t(u) + t(v) ≤ n`, via König + `color_from_two_ranks`). -/

section
open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def adjacent {α β : Type*} (e f : α × β) : Prop :=
  e.1 = f.1 ∨ e.2 = f.2


end E19PairwiseBCollision


/- Part A of the unconditional all-`n` proof of `R2.H2.R1.H2.R1.H1`:
1. `directs₂`, `kernel₂`, `color_from_two_ranks` (independent row/column preference Galvin kernel)
2. `greedy_match_into` (universal greedy bipartite matching)
3. `exists_derangement` (cyclic shift on `D₀` for `2 ≤ |D₀|`)
4. `exists_top_matching_phi` (`φ : D₀ → B` covering `B₀ ∪ B₁` and separating `C₀`)
5. `exists_push_low_inj` (relabeling `Fin m` so a vertex misses `m - 1`)
6. `greedy_color_pair_edges` and `k_shared_color_extension` (`k`-shared-color extension for arbitrary `k ≤ |C₀|`). -/


namespace E19H2R1H1

open E19PairwiseBCollision

/-- Orientation of `L(E)` from independent row preference `r₁` and column preference `r₂`
(smaller rank = more preferred). -/
private def directs₂ {α β : Type*} (r₁ r₂ : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1 = f.1 ∧ r₁ f < r₁ e) ∨ (e.2 = f.2 ∧ r₂ f < r₂ e)

/-- Gale-Shapley kernel existence for arbitrary independent row/column ranks `r₁, r₂`. -/
private theorem kernel₂ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f) :
    ∀ T ⊆ E, ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs₂ r₁ r₂ e f) := by
  intro T
  induction T using Finset.strongInduction with | H T ih => ?_
  intro hTE
  let A := T.filter (fun e => ∀ f ∈ T, f.1 = e.1 → r₁ e ≤ r₁ f)
  have hA : A ⊆ T := filter_subset _ _
  by_cases hbad : ∃ e ∈ A, ∃ f ∈ T, f.2 = e.2 ∧ r₂ e < r₂ f
  · obtain ⟨e, he, f, hf, hfe, hlt⟩ := hbad
    have hef : e ≠ f := fun h => by rw [h] at hlt; omega
    obtain ⟨K, hK, hki, hkd⟩ := ih (T.erase f) (erase_ssubset hf) ((erase_subset _ _).trans hTE)
    refine ⟨K, hK.trans (erase_subset _ _), hki, ?_⟩
    intro g hg hgK
    by_cases hgf : g = f
    · subst g
      by_cases heK : e ∈ K
      · exact ⟨e, heK, Or.inr ⟨hfe, hlt⟩⟩
      · obtain ⟨u, hu, hd⟩ := hkd e (mem_erase.2 ⟨hef, hA he⟩) heK
        rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
        · have hh := (mem_filter.1 he).2 u
            (erase_subset _ _ (hK hu)) h.symm
          omega
        · exact ⟨u, hu, Or.inr ⟨hfe.trans h, h'.trans hlt⟩⟩
    · exact hkd g (mem_erase.2 ⟨hgf, hg⟩) hgK
  · refine ⟨A, hA, ?_, ?_⟩
    · intro e he f hf hne hadj
      rcases hadj with h | h
      · have hdiff := hr₁ e (hTE (hA he)) f (hTE (hA hf)) hne h
        have h₁ := (mem_filter.1 he).2 f (hA hf) h.symm
        have h₂ := (mem_filter.1 hf).2 e (hA he) h
        omega
      · have hdiff := hr₂ e (hTE (hA he)) f (hTE (hA hf)) hne h
        rcases lt_or_gt_of_ne hdiff with hlt | hlt
        · exact hbad ⟨e, he, f, hA hf, h.symm, hlt⟩
        · exact hbad ⟨f, hf, e, hA he, h, hlt⟩
    · intro e he heA
      let S := T.filter (fun f => f.1 = e.1)
      have heS : e ∈ S := mem_filter.2 ⟨he, rfl⟩
      obtain ⟨f, hf, hmin⟩ := exists_min_image S r₁ ⟨e, heS⟩
      obtain ⟨hfT, hfe⟩ := mem_filter.1 hf
      have hfA : f ∈ A := mem_filter.2 ⟨hfT, fun g hg hgf =>
        hmin g (mem_filter.2 ⟨hg, hgf.trans hfe⟩)⟩
      have hne : e ≠ f := fun h => heA (h.symm ▸ hfA)
      have hdiff := hr₁ e (hTE he) f (hTE hfT) hne hfe.symm
      exact ⟨f, hfA, Or.inl ⟨hfe.symm, lt_of_le_of_ne (hmin e heS) hdiff.symm⟩⟩

/-- Bondy-Boppana-Siegel / Galvin list edge-coloring from two independent row/column ranks `r₁, r₂`. -/
private theorem color_from_two_ranks {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ) (defaultColor : γ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f)
    (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, (E.filter (directs₂ r₁ r₂ e)).card < (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  have aux : ∀ T ⊆ E, ∀ ls : α × β → Finset γ,
      (∀ e ∈ T, (T.filter (directs₂ r₁ r₂ e)).card < (ls e).card) →
      ∃ c : α × β → γ, (∀ e ∈ T, c e ∈ ls e) ∧
        ∀ e ∈ T, ∀ f ∈ T, e ≠ f → adjacent e f → c e ≠ c f := by
    intro T
    induction T using Finset.strongInduction with | H T ih => ?_
    intro hTE ls hs
    by_cases ht : T.Nonempty
    · obtain ⟨e, he⟩ := ht
      obtain ⟨a, ha⟩ := card_pos.1
        (show 0 < (ls e).card from Nat.zero_lt_of_lt (hs e he))
      let W := T.filter (fun f => a ∈ ls f)
      have heW : e ∈ W := mem_filter.2 ⟨he, ha⟩
      obtain ⟨K, hKW, hki, hkd⟩ := kernel₂ E r₁ r₂ hr₁ hr₂ W
        ((filter_subset _ _).trans hTE)
      have hKT : K ⊆ T := hKW.trans (filter_subset _ _)
      have hKne : K.Nonempty := by
        by_cases heK : e ∈ K
        · exact ⟨e, heK⟩
        · obtain ⟨f, hf, _⟩ := hkd e heW heK
          exact ⟨f, hf⟩
      let R := T \ K
      have hR : R ⊆ T := sdiff_subset
      let ls' : α × β → Finset γ := fun f => (ls f).erase a
      have hRls : ∀ f ∈ R, (R.filter (directs₂ r₁ r₂ f)).card < (ls' f).card := by
        intro f hfR
        have hfT : f ∈ T := hR hfR
        have hfK : f ∉ K := (mem_sdiff.1 hfR).2
        have hfbound := hs f hfT
        by_cases ha_in : a ∈ ls f
        · have hfW : f ∈ W := mem_filter.2 ⟨hfT, ha_in⟩
          obtain ⟨g, hgK, hdir⟩ := hkd f hfW hfK
          have hgT : g ∈ T := hKT hgK
          have hg_in_Tfilt : g ∈ T.filter (directs₂ r₁ r₂ f) := mem_filter.2 ⟨hgT, hdir⟩
          have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ (T.filter (directs₂ r₁ r₂ f)).erase g := by
            intro u hu
            obtain ⟨huR, hud⟩ := mem_filter.1 hu
            refine mem_erase.2 ⟨fun hug => (mem_sdiff.1 huR).2 (hug ▸ hgK),
              mem_filter.2 ⟨hR huR, hud⟩⟩
          have hc1 : (R.filter (directs₂ r₁ r₂ f)).card ≤ ((T.filter (directs₂ r₁ r₂ f)).erase g).card :=
            card_le_card hsub
          have hc2 := card_erase_add_one hg_in_Tfilt
          have hc3 := card_erase_add_one ha_in
          dsimp only [ls']; omega
        · have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ T.filter (directs₂ r₁ r₂ f) :=
            filter_subset_filter _ hR
          have hc1 := card_le_card hsub
          have hc2 : (ls' f).card = (ls f).card := by
            dsimp only [ls']; rw [erase_eq_of_notMem ha_in]
          omega
      obtain ⟨cR, hcR_mem, hcR_prop⟩ := ih R (sdiff_ssubset hKT hKne) (hR.trans hTE) ls' hRls
      let c : α × β → γ := fun f => if f ∈ K then a else cR f
      refine ⟨c, ?_, ?_⟩
      · intro f hfT
        by_cases hfK : f ∈ K
        · dsimp only [c]; rw [if_pos hfK]; exact (mem_filter.1 (hKW hfK)).2
        · dsimp only [c]; rw [if_neg hfK]
          exact mem_of_mem_erase (hcR_mem f (mem_sdiff.2 ⟨hfT, hfK⟩))
      · intro f₁ hf₁ f₂ hf₂ hne hadj
        by_cases h1 : f₁ ∈ K <;> by_cases h2 : f₂ ∈ K
        · exact (hki f₁ h1 f₂ h2 hne hadj).elim
        · dsimp only [c]; rw [if_pos h1, if_neg h2]
          have hmem := hcR_mem f₂ (mem_sdiff.2 ⟨hf₂, h2⟩)
          exact (mem_erase.1 hmem).1.symm
        · dsimp only [c]; rw [if_neg h1, if_pos h2]
          have hmem := hcR_mem f₁ (mem_sdiff.2 ⟨hf₁, h1⟩)
          exact (mem_erase.1 hmem).1
        · dsimp only [c]; rw [if_neg h1, if_neg h2]
          exact hcR_prop f₁ (mem_sdiff.2 ⟨hf₁, h1⟩) f₂ (mem_sdiff.2 ⟨hf₂, h2⟩) hne hadj
    · rw [not_nonempty_iff_eq_empty] at ht
      exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
  exact aux E Subset.rfl lists hl

end E19H2R1H1


namespace E19H2R1H2Proof

open E19PairwiseBCollision E19H2R1H1

private theorem color_of_degenerate {n : ℕ} (hn : 0 < n) (F : Finset (Finset (Fin n)))
    (hdeg : ∀ S ⊆ F, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < n) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  have aux : ∀ S ⊆ F,
      ∃ c : Finset (Fin n) → Fin n,
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
    intro S
    induction S using Finset.strongInduction with | H S ih => ?_
    intro hSF
    by_cases hne : S.Nonempty
    · obtain ⟨a, haS, hadeg⟩ := hdeg S hSF hne
      obtain ⟨c, hc⟩ := ih (S.erase a) (erase_ssubset haS) ((erase_subset a S).trans hSF)
      let neigh := (S.erase a).filter (fun b => (a ∩ b).Nonempty)
      have hforb_lt : (neigh.image c).card < n := card_image_le.trans_lt hadeg
      have hpos : 0 < (univ \ neigh.image c).card := by
        have h1 := card_sdiff_add_card_eq_card (subset_univ (neigh.image c))
        rw [card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨col, hcol⟩ := card_pos.1 hpos
      have hcol_not : col ∉ neigh.image c := (mem_sdiff.1 hcol).2
      let c' (x : Finset (Fin n)) : Fin n := if x = a then col else c x
      refine ⟨c', fun x hxS y hyS hxy hmeet => ?_⟩
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact (hxy (hxa.trans hya.symm)).elim
      · dsimp only [c']; rw [if_pos hxa, if_neg hya]
        intro heq
        exact hcol_not (mem_image.2 ⟨y, mem_filter.2 ⟨mem_erase.2 ⟨hya, hyS⟩, hxa ▸ hmeet⟩, heq.symm⟩)
      · dsimp only [c']; rw [if_neg hxa, if_pos hya]
        intro heq
        have hmeet' : (a ∩ x).Nonempty := by rw [← hya, inter_comm]; exact hmeet
        exact hcol_not (mem_image.2 ⟨x, mem_filter.2 ⟨mem_erase.2 ⟨hxa, hxS⟩, hmeet'⟩, heq⟩)
      · dsimp only [c']; rw [if_neg hxa, if_neg hya]
        exact hc x (mem_erase.2 ⟨hxa, hxS⟩) y (mem_erase.2 ⟨hya, hyS⟩) hxy hmeet
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨fun _ => ⟨0, hn⟩, by simp [hne]⟩
  exact aux F Subset.rfl

private theorem extend_of_high_slack_degenerate {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcol3 : ∃ c3 : Finset (Fin n) → Fin n,
      ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b)
    (hdeg2 : ∀ E ⊆ L.filter (fun a => a.card = 2), E.Nonempty →
      ∃ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
        (E.filter fun f => u ∈ f).card + (E.filter fun f => v ∈ f).card +
        ((L.filter fun a => 3 ≤ a.card).filter fun a => u ∈ a).card +
        ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ n + 1) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  obtain ⟨c3, hc3⟩ := hcol3
  have aux : ∀ E ⊆ L2,
      ∃ cE : Finset (Fin n) → Fin n,
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE e₁ ≠ cE e₂) ∧
        (∀ e ∈ E, ∀ a ∈ L3, (e ∩ a).Nonempty → cE e ≠ c3 a) := by
    intro E
    induction E using Finset.strongInduction with | H E ih => ?_
    intro hEL2
    by_cases hne : E.Nonempty
    · obtain ⟨e, heE, u, hue, v, hve, huv, hslack⟩ := hdeg2 E hEL2 hne
      have he2 : e.card = 2 := (mem_filter.1 (hEL2 heE)).2
      have he_eq : e = {u, v} := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ e := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv, he2])).symm
      obtain ⟨cE, hcE, hcE3⟩ := ih (E.erase e) (erase_ssubset heE) ((erase_subset e E).trans hEL2)
      let neighE := (E.erase e).filter (fun f => (e ∩ f).Nonempty)
      let neigh3 := L3.filter (fun a => (e ∩ a).Nonempty)
      let forb := neighE.image cE ∪ neigh3.image c3
      have hneighE_sub : neighE ⊆ (E.filter fun f => u ∈ f).erase e ∪ (E.filter fun f => v ∈ f).erase e := by
        intro f hf
        obtain ⟨hfer, ⟨x, hx⟩⟩ := mem_filter.1 hf
        obtain ⟨hfe, hfE⟩ := mem_erase.1 hfer
        obtain ⟨hxe, hxf⟩ := mem_inter.1 hx
        rw [he_eq] at hxe
        simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact mem_union_left _ (mem_erase.2 ⟨hfe, mem_filter.2 ⟨hfE, hxf⟩⟩)
        · exact mem_union_right _ (mem_erase.2 ⟨hfe, mem_filter.2 ⟨hfE, hxf⟩⟩)
      have hneigh3_sub : neigh3 ⊆ L3.filter (fun a => u ∈ a) ∪ L3.filter (fun a => v ∈ a) := by
        intro a ha
        obtain ⟨ha3, ⟨x, hx⟩⟩ := mem_filter.1 ha
        obtain ⟨hxe, hxa⟩ := mem_inter.1 hx
        rw [he_eq] at hxe
        simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact mem_union_left _ (mem_filter.2 ⟨ha3, hxa⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨ha3, hxa⟩)
      have hEu_pos := card_erase_add_one (mem_filter.2 ⟨heE, hue⟩ : e ∈ E.filter fun f => u ∈ f)
      have hEv_pos := card_erase_add_one (mem_filter.2 ⟨heE, hve⟩ : e ∈ E.filter fun f => v ∈ f)
      have hforb_lt : forb.card < n := by
        have h1 := card_union_le (neighE.image cE) (neigh3.image c3)
        have h2 : (neighE.image cE).card ≤ neighE.card := card_image_le
        have h3 : (neigh3.image c3).card ≤ neigh3.card := card_image_le
        have h4 := (card_le_card hneighE_sub).trans (card_union_le _ _)
        have h5 := (card_le_card hneigh3_sub).trans (card_union_le _ _)
        dsimp only [forb, L3] at h5 hslack ⊢
        omega
      have hpos : 0 < (univ \ forb).card := by
        have h1 := card_sdiff_add_card_eq_card (subset_univ forb)
        rw [card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨col, hcol⟩ := card_pos.1 hpos
      have hcol_not : col ∉ forb := (mem_sdiff.1 hcol).2
      let cE' (f : Finset (Fin n)) : Fin n := if f = e then col else cE f
      refine ⟨cE', ?_, ?_⟩
      · intro f₁ hf₁ f₂ hf₂ hne12 hmeet
        by_cases h1 : f₁ = e <;> by_cases h2 : f₂ = e
        · exact (hne12 (h1.trans h2.symm)).elim
        · dsimp only [cE']; rw [if_pos h1, if_neg h2]
          intro heq
          exact hcol_not (mem_union_left _ (mem_image.2
            ⟨f₂, mem_filter.2 ⟨mem_erase.2 ⟨h2, hf₂⟩, h1 ▸ hmeet⟩, heq.symm⟩))
        · dsimp only [cE']; rw [if_neg h1, if_pos h2]
          intro heq
          have hmeet' : (e ∩ f₁).Nonempty := by rw [← h2, inter_comm]; exact hmeet
          exact hcol_not (mem_union_left _ (mem_image.2
            ⟨f₁, mem_filter.2 ⟨mem_erase.2 ⟨h1, hf₁⟩, hmeet'⟩, heq⟩))
        · dsimp only [cE']; rw [if_neg h1, if_neg h2]
          exact hcE f₁ (mem_erase.2 ⟨h1, hf₁⟩) f₂ (mem_erase.2 ⟨h2, hf₂⟩) hne12 hmeet
      · intro f hf a ha3 hmeet
        by_cases hfe : f = e
        · dsimp only [cE']; rw [if_pos hfe]
          intro heq
          exact hcol_not (mem_union_right _ (mem_image.2
            ⟨a, mem_filter.2 ⟨ha3, hfe ▸ hmeet⟩, heq.symm⟩))
        · dsimp only [cE']; rw [if_neg hfe]
          exact hcE3 f (mem_erase.2 ⟨hfe, hf⟩) a ha3 hmeet
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨fun _ => ⟨0, hn⟩, by simp [hne], by simp [hne]⟩
  obtain ⟨c2, hc2, hc23⟩ := aux L2 Subset.rfl
  let c : L → Fin n := fun a => if 3 ≤ a.1.card then c3 a.1 else c2 a.1
  refine ⟨c, fun A B hne hmeet hceq => ?_⟩
  have hsplit : ∀ a ∈ L, a ∈ L3 ∨ a ∈ L2 := fun a ha => by
    have := hsize a ha
    by_cases h3 : 3 ≤ a.card
    · exact Or.inl (mem_filter.2 ⟨ha, h3⟩)
    · exact Or.inr (mem_filter.2 ⟨ha, by omega⟩)
  dsimp only [c] at hceq
  by_cases hA : 3 ≤ A.1.card <;> by_cases hB : 3 ≤ B.1.card
  · rw [if_pos hA, if_pos hB] at hceq
    exact hc3 A.1 A.2 hA B.1 B.2 hB (fun h => hne (Subtype.ext h)) hmeet hceq
  · rw [if_pos hA, if_neg hB] at hceq
    have hBL2 : B.1 ∈ L2 := (hsplit B.1 B.2).resolve_left (fun h => hB (mem_filter.1 h).2)
    exact hc23 B.1 hBL2 A.1 (mem_filter.2 ⟨A.2, hA⟩) (by rwa [inter_comm]) hceq.symm
  · rw [if_neg hA, if_pos hB] at hceq
    have hAL2 : A.1 ∈ L2 := (hsplit A.1 A.2).resolve_left (fun h => hA (mem_filter.1 h).2)
    exact hc23 A.1 hAL2 B.1 (mem_filter.2 ⟨B.2, hB⟩) hmeet hceq
  · rw [if_neg hA, if_neg hB] at hceq
    have hAL2 : A.1 ∈ L2 := (hsplit A.1 A.2).resolve_left (fun h => hA (mem_filter.1 h).2)
    have hBL2 : B.1 ∈ L2 := (hsplit B.1 B.2).resolve_left (fun h => hB (mem_filter.1 h).2)
    exact hc2 A.1 hAL2 B.1 hBL2 (fun h => hne (Subtype.ext h)) hmeet hceq

private theorem extend_of_bipartite_galvin {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcol3 : ∃ c3 : Finset (Fin n) → Fin n,
      ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b)
    (A : Finset (Fin n)) (hbip : ∀ e ∈ L.filter (fun a => a.card = 2), (e ∩ A).card = 1)
    (D : ℕ) (hD : ∀ v : Fin n, ((L.filter (fun a => a.card = 2)).filter fun e => v ∈ e).card ≤ D)
    (hgalv : ∀ e ∈ L.filter (fun a => a.card = 2), ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      D + ((L.filter (fun a => 3 ≤ a.card)).filter fun a => u ∈ a).card +
      ((L.filter (fun a => 3 ≤ a.card)).filter fun a => v ∈ a).card ≤ n) :
    ∃ c : L → Fin n, ∀ X Y : L, X ≠ Y → (X.val ∩ Y.val).Nonempty → c X ≠ c Y := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  obtain ⟨c3, hc3⟩ := hcol3
  by_cases hL2e : L2 = ∅
  · refine ⟨fun X => c3 X.1, fun X Y hne hmeet => ?_⟩
    have hX3 : 3 ≤ X.1.card := by
      have := hsize X.1 X.2
      by_contra hlt
      have : X.1 ∈ L2 := mem_filter.2 ⟨X.2, by omega⟩
      rw [hL2e] at this; exact notMem_empty _ this
    have hY3 : 3 ≤ Y.1.card := by
      have := hsize Y.1 Y.2
      by_contra hlt
      have : Y.1 ∈ L2 := mem_filter.2 ⟨Y.2, by omega⟩
      rw [hL2e] at this; exact notMem_empty _ this
    exact hc3 X.1 X.2 hX3 Y.1 Y.2 hY3 (fun h => hne (Subtype.ext h)) hmeet
  have hD_pos : 1 ≤ D := by
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hL2e
    have he2 : e.card = 2 := (mem_filter.1 he).2
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < e.card)
    have hpos : 1 ≤ (L2.filter fun f => u ∈ f).card := card_pos.2 ⟨e, mem_filter.2 ⟨he, hu⟩⟩
    have hDu : (L2.filter fun f => u ∈ f).card ≤ D := hD u
    omega
  let B := univ \ A
  let G : Finset (Fin n × Fin n) := (A ×ˢ B).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L2)
  have hG_sub : G ⊆ A ×ˢ B := filter_subset _ _
  have hrow_le : ∀ x : Fin n, (G.filter fun p => p.1 = x).card ≤ D := by
    intro x
    have himg : (G.filter fun p => p.1 = x).image (fun p => ({p.1, p.2} : Finset (Fin n))) ⊆
        L2.filter (fun e => x ∈ e) := fun e he => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 he
      obtain ⟨hpG, hp1⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨(mem_filter.1 hpG).2, mem_insert.2 (Or.inl hp1.symm)⟩
    have hinj : Set.InjOn (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
        (↑(G.filter fun p => p.1 = x) : Set (Fin n × Fin n)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := mem_filter.1 (mem_coe.1 hp₁)
      have h2 := mem_filter.1 (mem_coe.1 hp₂)
      have hfst : p₁.1 = p₂.1 := h1.2.trans h2.2.symm
      have hp1A : p₁.1 ∈ A := (mem_product.1 (hG_sub h1.1)).1
      have hp1B : p₁.2 ∉ A := (mem_sdiff.1 (mem_product.1 (hG_sub h1.1)).2).2
      have hp2B : p₂.2 ∉ A := (mem_sdiff.1 (mem_product.1 (hG_sub h2.1)).2).2
      dsimp only at heq
      have hmem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.1 hmem with h | h
      · exact (hp1B (h ▸ hfst ▸ hp1A)).elim
      · exact Prod.ext hfst (mem_singleton.1 h)
    rw [← card_image_of_injOn hinj]
    exact (card_le_card himg).trans (hD x)
  have hcol_le : ∀ y : Fin n, (G.filter fun p => p.2 = y).card ≤ D := by
    intro y
    have himg : (G.filter fun p => p.2 = y).image (fun p => ({p.1, p.2} : Finset (Fin n))) ⊆
        L2.filter (fun e => y ∈ e) := fun e he => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 he
      obtain ⟨hpG, hp2⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨(mem_filter.1 hpG).2, mem_insert_of_mem (mem_singleton.2 hp2.symm)⟩
    have hinj : Set.InjOn (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
        (↑(G.filter fun p => p.2 = y) : Set (Fin n × Fin n)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := mem_filter.1 (mem_coe.1 hp₁)
      have h2 := mem_filter.1 (mem_coe.1 hp₂)
      have hsnd : p₁.2 = p₂.2 := h1.2.trans h2.2.symm
      have hp1A : p₁.1 ∈ A := (mem_product.1 (hG_sub h1.1)).1
      have hp2B : p₂.2 ∉ A := (mem_sdiff.1 (mem_product.1 (hG_sub h2.1)).2).2
      dsimp only at heq
      have hmem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ mem_insert_self _ _
      rcases mem_insert.1 hmem with h | h
      · exact Prod.ext h hsnd
      · exact (hp2B (mem_singleton.1 h ▸ hp1A)).elim
    rw [← card_image_of_injOn hinj]
    exact (card_le_card himg).trans (hD y)
  obtain ⟨cK, hcKL, hcKR⟩ := E19AsympBlock.bipartite_edge_coloring G D hrow_le hcol_le
  let r₁ (p : Fin n × Fin n) : ℕ := if h : p ∈ G then (cK ⟨p, h⟩).val else 0
  let r₂ (p : Fin n × Fin n) : ℕ := if h : p ∈ G then (D - 1) - (cK ⟨p, h⟩).val else 0
  let lists (p : Fin n × Fin n) : Finset (Fin n) :=
    univ \ ((L3.filter fun a => p.1 ∈ a).image c3 ∪ (L3.filter fun a => p.2 ∈ a).image c3)
  let z0 : Fin n := ⟨0, hn⟩
  have hdeg : ∀ p ∈ G, (G.filter (directs₂ r₁ r₂ p)).card < (lists p).card := by
    intro p hpG
    have hpA : p.1 ∈ A := (mem_product.1 (hG_sub hpG)).1
    have hpB : p.2 ∉ A := (mem_sdiff.1 (mem_product.1 (hG_sub hpG)).2).2
    have hne12 : p.1 ≠ p.2 := fun h => hpB (h ▸ hpA)
    have hpairL2 : ({p.1, p.2} : Finset (Fin n)) ∈ L2 := (mem_filter.1 hpG).2
    have hL_ge : D ≤ (lists p).card := by
      have h1 := card_sdiff_add_card_eq_card
        (subset_univ ((L3.filter fun a => p.1 ∈ a).image c3 ∪ (L3.filter fun a => p.2 ∈ a).image c3))
      rw [card_univ, Fintype.card_fin] at h1
      have h2 := card_union_le ((L3.filter fun a => p.1 ∈ a).image c3) ((L3.filter fun a => p.2 ∈ a).image c3)
      have h3 : ((L3.filter fun a => p.1 ∈ a).image c3).card ≤ (L3.filter fun a => p.1 ∈ a).card := card_image_le
      have h4 : ((L3.filter fun a => p.2 ∈ a).image c3).card ≤ (L3.filter fun a => p.2 ∈ a).card := card_image_le
      have h5 := hgalv {p.1, p.2} hpairL2 p.1 (mem_insert_self _ _) p.2
        (mem_insert_of_mem (mem_singleton_self _)) hne12
      dsimp only [lists, L3] at *; omega
    have hout1 : (G.filter fun q => q.1 = p.1 ∧ r₁ q < r₁ p).card ≤ r₁ p := by
      let S := (G.filter fun q => q.1 = p.1 ∧ r₁ q < r₁ p).image r₁
      have hcard_eq : S.card = (G.filter fun q => q.1 = p.1 ∧ r₁ q < r₁ p).card := by
        refine card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
        have h1 := mem_filter.1 (mem_coe.1 hq₁)
        have h2 := mem_filter.1 (mem_coe.1 hq₂)
        by_contra hne
        have hc : cK ⟨q₁, h1.1⟩ = cK ⟨q₂, h2.1⟩ := by
          apply Fin.ext; dsimp only [r₁] at heq; rw [dif_pos h1.1, dif_pos h2.1] at heq; exact heq
        exact hcKL ⟨q₁, h1.1⟩ ⟨q₂, h2.1⟩ (fun h => hne (congrArg (Subtype.val : ↥G → Fin n × Fin n) h))
          (h1.2.1.trans h2.2.1.symm) hc
      rw [← hcard_eq]
      exact (card_le_card fun k hk => by
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
        exact mem_range.2 (mem_filter.1 hq).2.2).trans (by rw [card_range])
    have hout2 : (G.filter fun q => q.2 = p.2 ∧ r₂ q < r₂ p).card ≤ r₂ p := by
      let S := (G.filter fun q => q.2 = p.2 ∧ r₂ q < r₂ p).image r₂
      have hcard_eq : S.card = (G.filter fun q => q.2 = p.2 ∧ r₂ q < r₂ p).card := by
        refine card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
        have h1 := mem_filter.1 (mem_coe.1 hq₁)
        have h2 := mem_filter.1 (mem_coe.1 hq₂)
        by_contra hne
        have hc : cK ⟨q₁, h1.1⟩ = cK ⟨q₂, h2.1⟩ := by
          apply Fin.ext; dsimp only [r₂] at heq; rw [dif_pos h1.1, dif_pos h2.1] at heq
          have hlt1 := (cK ⟨q₁, h1.1⟩).isLt; have hlt2 := (cK ⟨q₂, h2.1⟩).isLt; omega
        exact hcKR ⟨q₁, h1.1⟩ ⟨q₂, h2.1⟩ (fun h => hne (congrArg (Subtype.val : ↥G → Fin n × Fin n) h))
          (h1.2.1.trans h2.2.1.symm) hc
      rw [← hcard_eq]
      exact (card_le_card fun k hk => by
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
        exact mem_range.2 (mem_filter.1 hq).2.2).trans (by rw [card_range])
    have hdir_sub : G.filter (directs₂ r₁ r₂ p) ⊆
        G.filter (fun q => q.1 = p.1 ∧ r₁ q < r₁ p) ∪ G.filter (fun q => q.2 = p.2 ∧ r₂ q < r₂ p) := by
      intro q hq
      obtain ⟨hqG, hdir⟩ := mem_filter.1 hq
      rcases hdir with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
      · exact mem_union_left _ (mem_filter.2 ⟨hqG, h1.symm, hlt⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hqG, h2.symm, hlt⟩)
    have hdir_le := (card_le_card hdir_sub).trans (card_union_le _ _)
    have hsum_r : r₁ p + r₂ p = D - 1 := by
      dsimp only [r₁, r₂]; rw [dif_pos hpG, dif_pos hpG]; have := (cK ⟨p, hpG⟩).isLt; omega
    omega
  obtain ⟨cG, hcG_mem, hcG_prop⟩ := color_from_two_ranks G r₁ r₂ z0
    (fun p hp q hq hne h1 => by
      intro heq; dsimp only [r₁] at heq; rw [dif_pos hp, dif_pos hq] at heq
      exact hcKL ⟨p, hp⟩ ⟨q, hq⟩ (fun h => hne (congrArg (Subtype.val : ↥G → Fin n × Fin n) h)) h1 (Fin.ext heq))
    (fun p hp q hq hne h2 => by
      intro heq; dsimp only [r₂] at heq; rw [dif_pos hp, dif_pos hq] at heq
      have hlt1 := (cK ⟨p, hp⟩).isLt; have hlt2 := (cK ⟨q, hq⟩).isLt
      exact hcKR ⟨p, hp⟩ ⟨q, hq⟩ (fun h => hne (congrArg (Subtype.val : ↥G → Fin n × Fin n) h)) h2 (Fin.ext (by omega)))
    lists hdeg
  have hrep_ex : ∀ e ∈ L2, ∃ p ∈ G, e = {p.1, p.2} := by
    intro e he
    have he2 : e.card = 2 := (mem_filter.1 he).2
    have h1A : (e ∩ A).card = 1 := hbip e he
    have h1B : (e \ A).card = 1 := by
      have := card_sdiff_add_card_inter e A; omega
    obtain ⟨u, hu⟩ := card_eq_one.1 h1A
    obtain ⟨v, hv⟩ := card_eq_one.1 h1B
    have hu_mem : u ∈ e ∩ A := hu ▸ mem_singleton_self u
    have hv_mem : v ∈ e \ A := hv ▸ mem_singleton_self v
    have huv : u ≠ v := fun h => (mem_sdiff.1 hv_mem).2 (h ▸ (mem_inter.1 hu_mem).2)
    have he_eq : e = {u, v} := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ e := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_inter.1 hu_mem).1
        · exact (mem_sdiff.1 hv_mem).1
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv, he2])).symm
    refine ⟨(u, v), mem_filter.2 ⟨mem_product.2
      ⟨(mem_inter.1 hu_mem).2, mem_sdiff.2 ⟨mem_univ v, (mem_sdiff.1 hv_mem).2⟩⟩,
      he_eq ▸ he⟩, he_eq⟩
  let c2 (e : Finset (Fin n)) : Fin n := if h : e ∈ L2 then cG (hrep_ex e h).choose else z0
  let c : L → Fin n := fun X => if 3 ≤ X.1.card then c3 X.1 else c2 X.1
  have hsplit : ∀ a ∈ L, a ∈ L3 ∨ a ∈ L2 := fun a ha => by
    have := hsize a ha
    by_cases h3 : 3 ≤ a.card
    · exact Or.inl (mem_filter.2 ⟨ha, h3⟩)
    · exact Or.inr (mem_filter.2 ⟨ha, by omega⟩)
  have hc23 : ∀ e ∈ L2, ∀ a ∈ L3, (e ∩ a).Nonempty → c2 e ≠ c3 a := by
    intro e he a ha3 ⟨w, hw⟩ heq
    dsimp only [c2] at heq; rw [dif_pos he] at heq
    set p := (hrep_ex e he).choose
    have hpG : p ∈ G := (hrep_ex e he).choose_spec.1
    have hpe : e = {p.1, p.2} := (hrep_ex e he).choose_spec.2
    have hnot := (mem_sdiff.1 (hcG_mem p hpG)).2
    have hwe : w ∈ ({p.1, p.2} : Finset (Fin n)) := hpe ▸ (mem_inter.1 hw).1
    have hwa : w ∈ a := (mem_inter.1 hw).2
    rcases mem_insert.1 hwe with rfl | h2
    · exact hnot (mem_union_left _ (mem_image.2 ⟨a, mem_filter.2 ⟨ha3, hwa⟩, heq.symm⟩))
    · rw [mem_singleton.1 h2] at hwa
      exact hnot (mem_union_right _ (mem_image.2 ⟨a, mem_filter.2 ⟨ha3, hwa⟩, heq.symm⟩))
  refine ⟨c, fun X Y hne hmeet hceq => ?_⟩
  dsimp only [c] at hceq
  by_cases hX : 3 ≤ X.1.card <;> by_cases hY : 3 ≤ Y.1.card
  · rw [if_pos hX, if_pos hY] at hceq
    exact hc3 X.1 X.2 hX Y.1 Y.2 hY (fun h => hne (Subtype.ext h)) hmeet hceq
  · rw [if_pos hX, if_neg hY] at hceq
    have hYL2 : Y.1 ∈ L2 := (hsplit Y.1 Y.2).resolve_left (fun h => hY (mem_filter.1 h).2)
    exact hc23 Y.1 hYL2 X.1 (mem_filter.2 ⟨X.2, hX⟩) (by rwa [inter_comm]) hceq.symm
  · rw [if_neg hX, if_pos hY] at hceq
    have hXL2 : X.1 ∈ L2 := (hsplit X.1 X.2).resolve_left (fun h => hX (mem_filter.1 h).2)
    exact hc23 X.1 hXL2 Y.1 (mem_filter.2 ⟨Y.2, hY⟩) hmeet hceq
  · rw [if_neg hX, if_neg hY] at hceq
    have hXL2 : X.1 ∈ L2 := (hsplit X.1 X.2).resolve_left (fun h => hX (mem_filter.1 h).2)
    have hYL2 : Y.1 ∈ L2 := (hsplit Y.1 Y.2).resolve_left (fun h => hY (mem_filter.1 h).2)
    dsimp only [c2] at hceq; rw [dif_pos hXL2, dif_pos hYL2] at hceq
    set p := (hrep_ex X.1 hXL2).choose
    set q := (hrep_ex Y.1 hYL2).choose
    have hpG : p ∈ G := (hrep_ex X.1 hXL2).choose_spec.1
    have hqG : q ∈ G := (hrep_ex Y.1 hYL2).choose_spec.1
    have hpe : X.1 = {p.1, p.2} := (hrep_ex X.1 hXL2).choose_spec.2
    have hqe : Y.1 = {q.1, q.2} := (hrep_ex Y.1 hYL2).choose_spec.2
    have hpq_ne : p ≠ q := fun h => hne (Subtype.ext (hpe.trans (h ▸ hqe.symm)))
    obtain ⟨w, hw⟩ := hmeet
    have hwX : w ∈ ({p.1, p.2} : Finset (Fin n)) := hpe ▸ (mem_inter.1 hw).1
    have hwY : w ∈ ({q.1, q.2} : Finset (Fin n)) := hqe ▸ (mem_inter.1 hw).2
    have hpA : p.1 ∈ A := (mem_product.1 (hG_sub hpG)).1
    have hpB : p.2 ∉ A := (mem_sdiff.1 (mem_product.1 (hG_sub hpG)).2).2
    have hqA : q.1 ∈ A := (mem_product.1 (hG_sub hqG)).1
    have hqB : q.2 ∉ A := (mem_sdiff.1 (mem_product.1 (hG_sub hqG)).2).2
    have hadj : adjacent p q := by
      rcases mem_insert.1 hwX with rfl | h1 <;> rcases mem_insert.1 hwY with h2 | h2
      · exact Or.inl h2
      · exact (hqB (mem_singleton.1 h2 ▸ hpA)).elim
      · exact (hpB (mem_singleton.1 h1 ▸ h2 ▸ hqA)).elim
      · exact Or.inr ((mem_singleton.1 h1).symm.trans (mem_singleton.1 h2))
    exact hcG_prop p hpG q hqG hpq_ne hadj hceq

end E19H2R1H2Proof

end

open private extend_of_deg2_le_three from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1 in
open Finset E19H2R1H2Proof in
open scoped Classical in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n L hn13 hsize hlin hcov
  dsimp only
  intro hdeg3 hcase
  obtain ⟨c3, hc3⟩ := color_of_degenerate (by omega : 0 < n) (L.filter fun a => 3 ≤ a.card) hdeg3
  have hcol3 : ∃ c3 : Finset (Fin n) → Fin n,
      ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b :=
    ⟨c3, fun a haL ha3 b hbL hb3 => hc3 a (mem_filter.2 ⟨haL, ha3⟩) b (mem_filter.2 ⟨hbL, hb3⟩)⟩
  rcases hcase with hE1 | hE2 | ⟨A, hbip, D, hD, hgalv⟩
  · exact extend_of_high_slack_degenerate (by omega) L hsize hcol3 hE1
  · have hdeg3' : ∀ v : Fin n, (L.filter fun a => a.card = 2 ∧ v ∈ a).card ≤ 3 := fun v => by
      have heq : (L.filter fun a => a.card = 2).filter (fun e => v ∈ e) = L.filter (fun a => a.card = 2 ∧ v ∈ a) := by
        ext a; simp [and_assoc]
      rw [← heq]; exact hE2 v
    exact extend_of_deg2_le_three n L hsize hlin hcov hdeg3' hcol3
  · exact extend_of_bipartite_galvin (by omega) L hsize hcol3 A hbip D hD hgalv
