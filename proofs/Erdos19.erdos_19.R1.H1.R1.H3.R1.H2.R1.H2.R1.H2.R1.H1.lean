import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`:
Proves exact `|S3*| = n + 2` `n`-colorability via Non-Uniform Fisher + disjoint-pair/triple dichotomy,
greedily peels `L_{≥3} \ S3*`, then extends to `L_2` via maximal High-Slack core `E*` (Subcubic or Bipartite Galvin). -/

section
open Finset
open scoped Classical
open private vizing_edge_coloring list_color_subcubic_edges deg2_add_two_t_le pairwise_inter_card_le from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1 OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1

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


namespace E19TargetBEngine

open E19PairwiseBCollision E19H2R1H1

/-- Greedy `k`-coloring of any `(k - 1)`-degenerate hypergraph `F`. -/
private theorem color_of_k_degenerate {n k : ℕ} (hk : 0 < k) (F : Finset (Finset (Fin n)))
    (hdeg : ∀ S ⊆ F, S.Nonempty → ∃ a ∈ S, ((S.erase a).filter fun b => (a ∩ b).Nonempty).card < k) :
    ∃ c : Finset (Fin n) → Fin k,
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  have aux : ∀ S ⊆ F,
      ∃ c : Finset (Fin n) → Fin k,
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
    intro S
    induction S using Finset.strongInduction with | H S ih => ?_
    intro hSF
    by_cases hne : S.Nonempty
    · obtain ⟨a, haS, hadeg⟩ := hdeg S hSF hne
      obtain ⟨c, hc⟩ := ih (S.erase a) (erase_ssubset haS) ((erase_subset a S).trans hSF)
      let neigh := (S.erase a).filter (fun b => (a ∩ b).Nonempty)
      have hforb_lt : (neigh.image c).card < k := card_image_le.trans_lt hadeg
      have hpos : 0 < (univ \ neigh.image c).card := by
        have h1 := card_sdiff_add_card_eq_card (subset_univ (neigh.image c))
        rw [card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨col, hcol⟩ := card_pos.1 hpos
      have hcol_not : col ∉ neigh.image c := (mem_sdiff.1 hcol).2
      let c' (x : Finset (Fin n)) : Fin k := if x = a then col else c x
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
      exact ⟨fun _ => ⟨0, hk⟩, by simp [hne]⟩
  exact aux F Subset.rfl

/-- Extend a proper `n`-coloring of `L3 ∪ E*` to all of `L` whenever `E* ⊆ L2` is a maximal High-Slack core
(i.e. every strictly larger `F` with `E* ⊂ F ⊆ L2` has an edge `e ∈ F \ E*` with `deg_F(u) + deg_F(v) + t(u) + t(v) ≤ n + 1`). -/
private theorem extend_from_high_slack_core {n : ℕ} (_hn : 0 < n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : Finset (Fin n) → Fin n)
    (hc3 : ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b)
    (E0 : Finset (Finset (Fin n))) (hE0L2 : E0 ⊆ L.filter (fun a => a.card = 2))
    (hE0_max : ∀ F ⊆ L.filter (fun a => a.card = 2), E0 ⊆ F → E0 ≠ F →
      ∃ e ∈ F \ E0, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧
        (F.filter fun f => u ∈ f).card + (F.filter fun f => v ∈ f).card +
        ((L.filter fun a => 3 ≤ a.card).filter fun a => u ∈ a).card +
        ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ n + 1)
    (cE0 : Finset (Fin n) → Fin n)
    (hcE0 : ∀ e₁ ∈ E0, ∀ e₂ ∈ E0, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE0 e₁ ≠ cE0 e₂)
    (hcE03 : ∀ e ∈ E0, ∀ a ∈ L.filter (fun a => 3 ≤ a.card), (e ∩ a).Nonempty → cE0 e ≠ c3 a) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  have aux : ∀ F ⊆ L2, E0 ⊆ F →
      ∃ cF : Finset (Fin n) → Fin n,
        (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cF e₁ ≠ cF e₂) ∧
        (∀ e ∈ F, ∀ a ∈ L3, (e ∩ a).Nonempty → cF e ≠ c3 a) := by
    intro F
    induction F using Finset.strongInduction with | H F ih => ?_
    intro hFL2 hE0F
    by_cases hEq : E0 = F
    · rw [← hEq]; exact ⟨cE0, hcE0, hcE03⟩
    · obtain ⟨e, heFE, u, hue, v, hve, huv, hslack⟩ := hE0_max F hFL2 hE0F hEq
      obtain ⟨heF, henot0⟩ := mem_sdiff.1 heFE
      have he2 : e.card = 2 := (mem_filter.1 (hFL2 heF)).2
      have he_eq : e = {u, v} := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ e := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv, he2])).symm
      have hE0_sub_er : E0 ⊆ F.erase e := fun f hf =>
        mem_erase.2 ⟨fun h => henot0 (h ▸ hf), hE0F hf⟩
      obtain ⟨cF, hcF, hcF3⟩ := ih (F.erase e) (erase_ssubset heF) ((erase_subset e F).trans hFL2) hE0_sub_er
      let neighF := (F.erase e).filter (fun f => (e ∩ f).Nonempty)
      let neigh3 := L3.filter (fun a => (e ∩ a).Nonempty)
      let forb := neighF.image cF ∪ neigh3.image c3
      have hneighF_sub : neighF ⊆ (F.filter fun f => u ∈ f).erase e ∪ (F.filter fun f => v ∈ f).erase e := by
        intro f hf
        obtain ⟨hfer, ⟨x, hx⟩⟩ := mem_filter.1 hf
        obtain ⟨hfe, hfF⟩ := mem_erase.1 hfer
        obtain ⟨hxe, hxf⟩ := mem_inter.1 hx
        rw [he_eq] at hxe
        simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact mem_union_left _ (mem_erase.2 ⟨hfe, mem_filter.2 ⟨hfF, hxf⟩⟩)
        · exact mem_union_right _ (mem_erase.2 ⟨hfe, mem_filter.2 ⟨hfF, hxf⟩⟩)
      have hneigh3_sub : neigh3 ⊆ L3.filter (fun a => u ∈ a) ∪ L3.filter (fun a => v ∈ a) := by
        intro a ha
        obtain ⟨ha3, ⟨x, hx⟩⟩ := mem_filter.1 ha
        obtain ⟨hxe, hxa⟩ := mem_inter.1 hx
        rw [he_eq] at hxe
        simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact mem_union_left _ (mem_filter.2 ⟨ha3, hxa⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨ha3, hxa⟩)
      have hFu_pos := card_erase_add_one (mem_filter.2 ⟨heF, hue⟩ : e ∈ F.filter fun f => u ∈ f)
      have hFv_pos := card_erase_add_one (mem_filter.2 ⟨heF, hve⟩ : e ∈ F.filter fun f => v ∈ f)
      have hforb_lt : forb.card < n := by
        have h1 := card_union_le (neighF.image cF) (neigh3.image c3)
        have h2 : (neighF.image cF).card ≤ neighF.card := card_image_le
        have h3 : (neigh3.image c3).card ≤ neigh3.card := card_image_le
        have h4 := (card_le_card hneighF_sub).trans (card_union_le _ _)
        have h5 := (card_le_card hneigh3_sub).trans (card_union_le _ _)
        dsimp only [forb, L3] at h5 hslack ⊢; omega
      have hpos : 0 < (univ \ forb).card := by
        have h1 := card_sdiff_add_card_eq_card (subset_univ forb)
        rw [card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨col, hcol⟩ := card_pos.1 hpos
      have hcol_not : col ∉ forb := (mem_sdiff.1 hcol).2
      let cF' (f : Finset (Fin n)) : Fin n := if f = e then col else cF f
      refine ⟨cF', ?_, ?_⟩
      · intro f₁ hf₁ f₂ hf₂ hne12 hmeet
        by_cases h1 : f₁ = e <;> by_cases h2 : f₂ = e
        · exact (hne12 (h1.trans h2.symm)).elim
        · dsimp only [cF']; rw [if_pos h1, if_neg h2]
          intro heq
          exact hcol_not (mem_union_left _ (mem_image.2
            ⟨f₂, mem_filter.2 ⟨mem_erase.2 ⟨h2, hf₂⟩, h1 ▸ hmeet⟩, heq.symm⟩))
        · dsimp only [cF']; rw [if_neg h1, if_pos h2]
          intro heq
          have hmeet' : (e ∩ f₁).Nonempty := by rw [← h2, inter_comm]; exact hmeet
          exact hcol_not (mem_union_left _ (mem_image.2
            ⟨f₁, mem_filter.2 ⟨mem_erase.2 ⟨h1, hf₁⟩, hmeet'⟩, heq⟩))
        · dsimp only [cF']; rw [if_neg h1, if_neg h2]
          exact hcF f₁ (mem_erase.2 ⟨h1, hf₁⟩) f₂ (mem_erase.2 ⟨h2, hf₂⟩) hne12 hmeet
      · intro f hf a ha3 hmeet
        by_cases hfe : f = e
        · dsimp only [cF']; rw [if_pos hfe]
          intro heq
          exact hcol_not (mem_union_right _ (mem_image.2
            ⟨a, mem_filter.2 ⟨ha3, hfe ▸ hmeet⟩, heq.symm⟩))
        · dsimp only [cF']; rw [if_neg hfe]
          exact hcF3 f (mem_erase.2 ⟨hfe, hf⟩) a ha3 hmeet
  obtain ⟨c2, hc2, hc23⟩ := aux L2 Subset.rfl hE0L2
  let c : L → Fin n := fun a => if 3 ≤ a.1.card then c3 a.1 else c2 a.1
  have hsplit : ∀ a ∈ L, a ∈ L3 ∨ a ∈ L2 := fun a ha => by
    have := hsize a ha
    by_cases h3 : 3 ≤ a.card
    · exact Or.inl (mem_filter.2 ⟨ha, h3⟩)
    · exact Or.inr (mem_filter.2 ⟨ha, by omega⟩)
  refine ⟨c, fun A B hne hmeet hceq => ?_⟩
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

/-- Color a subcubic subset `E0 ⊆ L2` avoiding `c3(L3)` via Vizing + Subcubic list-edge-coloring. -/
private theorem color_subcubic_subset {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : Finset (Fin n) → Fin n)
    (E0 : Finset (Finset (Fin n))) (hE0L2 : E0 ⊆ L.filter (fun a => a.card = 2))
    (hdeg3 : ∀ v : Fin n, (E0.filter fun e => v ∈ e).card ≤ 3) :
    ∃ cE0 : Finset (Fin n) → Fin n,
      (∀ e₁ ∈ E0, ∀ e₂ ∈ E0, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE0 e₁ ≠ cE0 e₂) ∧
      (∀ e ∈ E0, ∀ a ∈ L.filter (fun a => 3 ≤ a.card), (e ∩ a).Nonempty → cE0 e ≠ c3 a) := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  have h2E0 : ∀ e ∈ E0, e.card = 2 := fun e he => (mem_filter.1 (hE0L2 he)).2
  let avail : Finset (Fin n) → Finset (Fin n) := fun e =>
    univ \ ((L3.filter fun a => (e ∩ a).Nonempty).image c3)
  have hlist : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      2 + (E0.filter fun e' => u ∈ e').card + (E0.filter fun e' => v ∈ e').card ≤ 2 * (avail e).card := by
    intro e he u hu v hv huv
    have he_eq : e = {u, v} := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ e := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair huv, h2E0 e he])).symm
    let forb := (L3.filter fun a => (e ∩ a).Nonempty).image c3
    have hsub_forb : L3.filter (fun a => (e ∩ a).Nonempty) ⊆
        (L3.filter fun a => u ∈ a) ∪ (L3.filter fun a => v ∈ a) := by
      intro a ha
      obtain ⟨ha3, ⟨x, hx⟩⟩ := mem_filter.1 ha
      obtain ⟨hxe, hxa⟩ := mem_inter.1 hx
      rw [he_eq] at hxe; simp only [mem_insert, mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact mem_union_left _ (mem_filter.2 ⟨ha3, hxa⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨ha3, hxa⟩)
    have hforb_le : forb.card ≤ (L3.filter fun a => u ∈ a).card + (L3.filter fun a => v ∈ a).card :=
      card_image_le.trans ((card_le_card hsub_forb).trans (card_union_le _ _))
    have hav_card : (avail e).card = n - forb.card := by
      dsimp only [avail, forb]
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hEu : (E0.filter fun f => u ∈ f).card ≤ (L2.filter fun f => u ∈ f).card :=
      card_le_card (filter_subset_filter _ hE0L2)
    have hEv : (E0.filter fun f => v ∈ f).card ≤ (L2.filter fun f => v ∈ f).card :=
      card_le_card (filter_subset_filter _ hE0L2)
    have hu1 := deg2_add_two_t_le hsize hlin hcov u
    have hv1 := deg2_add_two_t_le hsize hlin hcov v
    have hn2 : 2 ≤ n := by
      have := u.isLt; have := v.isLt
      have hne_val : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
    dsimp only [L2, L3] at *; omega
  obtain ⟨c2, hc2_mem, hc2⟩ :=
    list_color_subcubic_edges hn
      (fun E' h2E hdeg => vizing_edge_coloring E' 3 h2E hdeg)
      E0.card E0 avail rfl h2E0 hdeg3 hlist
  refine ⟨c2, hc2, fun e he a ha hmeet hceq => ?_⟩
  have hnot : c2 e ∉ (L3.filter fun b => (e ∩ b).Nonempty).image c3 :=
    (mem_sdiff.1 (hc2_mem e he)).2
  exact hnot (hceq ▸ mem_image_of_mem c3 (mem_filter.2 ⟨ha, hmeet⟩))

/-- Color a bipartite subset `E0 ⊆ L2` avoiding `c3(L3)` via König + Galvin `color_from_two_ranks`. -/
private theorem color_bipartite_galvin_subset {n : ℕ} (hn : 0 < n) (L : Finset (Finset (Fin n)))
    (c3 : Finset (Fin n) → Fin n)
    (E0 : Finset (Finset (Fin n))) (hE0L2 : E0 ⊆ L.filter (fun a => a.card = 2))
    (A : Finset (Fin n)) (hbip : ∀ e ∈ E0, (e ∩ A).card = 1)
    (D : ℕ) (hD : ∀ v : Fin n, (E0.filter fun e => v ∈ e).card ≤ D)
    (hgalv : ∀ e ∈ E0, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      D + ((L.filter fun a => 3 ≤ a.card).filter fun a => u ∈ a).card +
      ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ n) :
    ∃ cE0 : Finset (Fin n) → Fin n,
      (∀ e₁ ∈ E0, ∀ e₂ ∈ E0, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE0 e₁ ≠ cE0 e₂) ∧
      (∀ e ∈ E0, ∀ a ∈ L.filter (fun a => 3 ≤ a.card), (e ∩ a).Nonempty → cE0 e ≠ c3 a) := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let z0 : Fin n := ⟨0, hn⟩
  by_cases hE0e : E0 = ∅
  · exact ⟨fun _ => z0, by simp [hE0e], by simp [hE0e]⟩
  have hD_pos : 1 ≤ D := by
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hE0e
    have he2 : e.card = 2 := (mem_filter.1 (hE0L2 he)).2
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < e.card)
    have hpos : 1 ≤ (E0.filter fun f => u ∈ f).card := card_pos.2 ⟨e, mem_filter.2 ⟨he, hu⟩⟩
    have hDu : (E0.filter fun f => u ∈ f).card ≤ D := hD u; omega
  let B := univ \ A
  let G : Finset (Fin n × Fin n) := (A ×ˢ B).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ E0)
  have hG_sub : G ⊆ A ×ˢ B := filter_subset _ _
  have hrow_le : ∀ x : Fin n, (G.filter fun p => p.1 = x).card ≤ D := by
    intro x
    have himg : (G.filter fun p => p.1 = x).image (fun p => ({p.1, p.2} : Finset (Fin n))) ⊆
        E0.filter (fun e => x ∈ e) := fun e he => by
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
        E0.filter (fun e => y ∈ e) := fun e he => by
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
  have hdeg : ∀ p ∈ G, (G.filter (directs₂ r₁ r₂ p)).card < (lists p).card := by
    intro p hpG
    have hpA : p.1 ∈ A := (mem_product.1 (hG_sub hpG)).1
    have hpB : p.2 ∉ A := (mem_sdiff.1 (mem_product.1 (hG_sub hpG)).2).2
    have hne12 : p.1 ≠ p.2 := fun h => hpB (h ▸ hpA)
    have hpairE0 : ({p.1, p.2} : Finset (Fin n)) ∈ E0 := (mem_filter.1 hpG).2
    have hL_ge : D ≤ (lists p).card := by
      have h1 := card_sdiff_add_card_eq_card
        (subset_univ ((L3.filter fun a => p.1 ∈ a).image c3 ∪ (L3.filter fun a => p.2 ∈ a).image c3))
      rw [card_univ, Fintype.card_fin] at h1
      have h2 := card_union_le ((L3.filter fun a => p.1 ∈ a).image c3) ((L3.filter fun a => p.2 ∈ a).image c3)
      have h3 : ((L3.filter fun a => p.1 ∈ a).image c3).card ≤ (L3.filter fun a => p.1 ∈ a).card := card_image_le
      have h4 : ((L3.filter fun a => p.2 ∈ a).image c3).card ≤ (L3.filter fun a => p.2 ∈ a).card := card_image_le
      have h5 := hgalv {p.1, p.2} hpairE0 p.1 (mem_insert_self _ _) p.2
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
  have hrep_ex : ∀ e ∈ E0, ∃ p ∈ G, e = {p.1, p.2} := by
    intro e he
    have he2 : e.card = 2 := (mem_filter.1 (hE0L2 he)).2
    have h1A : (e ∩ A).card = 1 := hbip e he
    have h1B : (e \ A).card = 1 := by have := card_sdiff_add_card_inter e A; omega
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
  let cE0 (e : Finset (Fin n)) : Fin n := if h : e ∈ E0 then cG (hrep_ex e h).choose else z0
  refine ⟨cE0, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne hmeet heq
    dsimp only [cE0] at heq; rw [dif_pos he₁, dif_pos he₂] at heq
    set p := (hrep_ex e₁ he₁).choose
    set q := (hrep_ex e₂ he₂).choose
    have hpG : p ∈ G := (hrep_ex e₁ he₁).choose_spec.1
    have hqG : q ∈ G := (hrep_ex e₂ he₂).choose_spec.1
    have hpe : e₁ = {p.1, p.2} := (hrep_ex e₁ he₁).choose_spec.2
    have hqe : e₂ = {q.1, q.2} := (hrep_ex e₂ he₂).choose_spec.2
    have hpq_ne : p ≠ q := fun h => hne (hpe.trans (h ▸ hqe.symm))
    obtain ⟨w, hw⟩ := hmeet
    have hw1 : w ∈ ({p.1, p.2} : Finset (Fin n)) := hpe ▸ (mem_inter.1 hw).1
    have hw2 : w ∈ ({q.1, q.2} : Finset (Fin n)) := hqe ▸ (mem_inter.1 hw).2
    have hpA : p.1 ∈ A := (mem_product.1 (hG_sub hpG)).1
    have hpB : p.2 ∉ A := (mem_sdiff.1 (mem_product.1 (hG_sub hpG)).2).2
    have hqA : q.1 ∈ A := (mem_product.1 (hG_sub hqG)).1
    have hqB : q.2 ∉ A := (mem_sdiff.1 (mem_product.1 (hG_sub hqG)).2).2
    have hadj : adjacent p q := by
      rcases mem_insert.1 hw1 with rfl | h1 <;> rcases mem_insert.1 hw2 with h2 | h2
      · exact Or.inl h2
      · exact (hqB (mem_singleton.1 h2 ▸ hpA)).elim
      · exact (hpB (mem_singleton.1 h1 ▸ h2 ▸ hqA)).elim
      · exact Or.inr ((mem_singleton.1 h1).symm.trans (mem_singleton.1 h2))
    exact hcG_prop p hpG q hqG hpq_ne hadj heq
  · intro e he a ha3 ⟨w, hw⟩ heq
    dsimp only [cE0] at heq; rw [dif_pos he] at heq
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

/-- Color `E0 ⊆ L2` via Vizing into colors `{k, ..., k + D}` disjoint from `{0, ..., k - 1}`! -/
private theorem color_disjoint_vizing_subset {n k D : ℕ} (hkD : k + D + 1 ≤ n)
    (L : Finset (Finset (Fin n)))
    (c3k : Finset (Fin n) → Fin k)
    (E0 : Finset (Finset (Fin n))) (hE0L2 : E0 ⊆ L.filter (fun a => a.card = 2))
    (hD : ∀ v : Fin n, (E0.filter fun e => v ∈ e).card ≤ D) :
    let c3 : Finset (Fin n) → Fin n := fun a => ⟨(c3k a).val, by have := (c3k a).isLt; omega⟩
    ∃ cE0 : Finset (Fin n) → Fin n,
      (∀ e₁ ∈ E0, ∀ e₂ ∈ E0, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → cE0 e₁ ≠ cE0 e₂) ∧
      (∀ e ∈ E0, ∀ a ∈ L.filter (fun a => 3 ≤ a.card), (e ∩ a).Nonempty → cE0 e ≠ c3 a) := by
  intro c3
  have h2E0 : ∀ e ∈ E0, e.card = 2 := fun e he => (mem_filter.1 (hE0L2 he)).2
  obtain ⟨col, hprop⟩ := vizing_edge_coloring E0 D h2E0 hD
  let cE0 (e : Finset (Fin n)) : Fin n :=
    if h : e ∈ E0 then ⟨k + (col ⟨e, h⟩).val, by have := (col ⟨e, h⟩).isLt; omega⟩
    else ⟨k, by omega⟩
  refine ⟨cE0, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne hmeet heq
    dsimp only [cE0] at heq; rw [dif_pos he₁, dif_pos he₂] at heq
    have hval : (col ⟨e₁, he₁⟩).val = (col ⟨e₂, he₂⟩).val := by have := Fin.mk.inj heq; omega
    exact hprop ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ (fun h => hne (congrArg Subtype.val h)) hmeet (Fin.ext hval)
  · intro e he a _ _ heq
    dsimp only [cE0, c3] at heq; rw [dif_pos he] at heq
    have h1 := Fin.mk.inj heq; have h2 := (c3k a).isLt; omega

end E19TargetBEngine

namespace E19FisherNAdd2


/-- Exact `|S| = n + 2` `n`-colorability theorem: EVERY linear family `S` of `n + 2` blocks of size `≥ 2`
on `Fin n` (`n ≥ 2`) admits a proper `n`-coloring (via Non-Uniform Fisher + disjoint-pair/triple dichotomy). -/
private theorem color_linear_card_n_add_2 {n : ℕ} (hn : 2 ≤ n) (S : Finset (Finset (Fin n)))
    (hcard : S.card = n + 2)
    (hsize : ∀ a ∈ S, 2 ≤ a.card)
    (hlin : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  -- Step 1: Must exist a disjoint pair (a0, b0) in S (else Fisher gives n + 2 ≤ n)
  have hpair_ex : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Disjoint a b := by
    by_contra hno
    push Not at hno
    have h1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card = 1 := fun a ha b hb hne => by
      have hne_d : ¬ Disjoint a b := hno a ha b hb hne
      have hpos : 1 ≤ (a ∩ b).card := card_pos.2 (not_disjoint_iff_nonempty_inter.1 hne_d)
      have hle1 := hlin a ha b hb hne; omega
    have hfish := pairwise_inter_card_le S hsize h1; omega
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, hdisj₀⟩ := hpair_ex
  -- Step 2: Check if there is a disjoint pair in S.erase a0 (must exist by Fisher on S.erase a0 of card n + 1!)
  have hex_not_a0 : ∃ x ∈ S.erase a₀, ∃ y ∈ S.erase a₀, x ≠ y ∧ Disjoint x y := by
    by_contra hno; push Not at hno
    have h1 : ∀ a ∈ S.erase a₀, ∀ b ∈ S.erase a₀, a ≠ b → (a ∩ b).card = 1 := fun a ha b hb hne => by
      have hpos : 1 ≤ (a ∩ b).card := card_pos.2 (not_disjoint_iff_nonempty_inter.1 (hno a ha b hb hne))
      have hle1 := hlin a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hne; omega
    have hfish := pairwise_inter_card_le (S.erase a₀) (fun a ha => hsize a (mem_of_mem_erase ha)) h1
    rw [card_erase_of_mem ha₀] at hfish; omega
  -- Step 3: Check if there is a disjoint pair in S.erase b0 (must exist by Fisher on S.erase b0 of card n + 1!)
  have hex_not_b0 : ∃ x ∈ S.erase b₀, ∃ y ∈ S.erase b₀, x ≠ y ∧ Disjoint x y := by
    by_contra hno; push Not at hno
    have h1 : ∀ a ∈ S.erase b₀, ∀ b ∈ S.erase b₀, a ≠ b → (a ∩ b).card = 1 := fun a ha b hb hne => by
      have hpos : 1 ≤ (a ∩ b).card := card_pos.2 (not_disjoint_iff_nonempty_inter.1 (hno a ha b hb hne))
      have hle1 := hlin a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hne; omega
    have hfish := pairwise_inter_card_le (S.erase b₀) (fun a ha => hsize a (mem_of_mem_erase ha)) h1
    rw [card_erase_of_mem hb₀] at hfish; omega
  -- Either we have 2 disjoint pairs {p1,q1} and {p2,q2} (4 distinct blocks), OR a disjoint triple {a0, b0, c0}!
  have htrich :
      (∃ a₁ ∈ S, ∃ b₁ ∈ S, ∃ a₂ ∈ S, ∃ b₂ ∈ S,
        a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂ ∧ Disjoint a₁ b₁ ∧ Disjoint a₂ b₂) ∨
      (∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ a₃ ∈ S,
        a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ Disjoint a₁ a₂ ∧ Disjoint a₁ a₃ ∧ Disjoint a₂ a₃) := by
    obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁, hd₁⟩ := hex_not_a0
    obtain ⟨hx1ne, hx1S⟩ := mem_erase.1 hx₁
    obtain ⟨hy1ne, hy1S⟩ := mem_erase.1 hy₁
    by_cases h1 : x₁ ≠ b₀ ∧ y₁ ≠ b₀
    · exact Or.inl ⟨a₀, ha₀, b₀, hb₀, x₁, hx1S, y₁, hy1S, hab₀, hx1ne.symm, hy1ne.symm, h1.1.symm, h1.2.symm, hxy₁, hdisj₀, hd₁⟩
    · -- One of x₁, y₁ equals b₀, so there exists z₁ ∈ S \ {a₀, b₀} disjoint from b₀!
      have hz1 : ∃ z₁ ∈ S, z₁ ≠ a₀ ∧ z₁ ≠ b₀ ∧ Disjoint b₀ z₁ := by
        by_cases hxb : x₁ = b₀
        · exact ⟨y₁, hy1S, hy1ne, hxb ▸ hxy₁.symm, hxb ▸ hd₁⟩
        · have hyb : y₁ = b₀ := by tauto
          exact ⟨x₁, hx1S, hx1ne, hxb, hyb ▸ hd₁.symm⟩
      obtain ⟨z₁, hz1S, hz1a, hz1b, hdz1⟩ := hz1
      obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂, hd₂⟩ := hex_not_b0
      obtain ⟨hx2ne, hx2S⟩ := mem_erase.1 hx₂
      obtain ⟨hy2ne, hy2S⟩ := mem_erase.1 hy₂
      by_cases h2 : x₂ ≠ a₀ ∧ y₂ ≠ a₀
      · exact Or.inl ⟨a₀, ha₀, b₀, hb₀, x₂, hx2S, y₂, hy2S, hab₀, h2.1.symm, h2.2.symm, hx2ne.symm, hy2ne.symm, hxy₂, hdisj₀, hd₂⟩
      · have hz2 : ∃ z₂ ∈ S, z₂ ≠ a₀ ∧ z₂ ≠ b₀ ∧ Disjoint a₀ z₂ := by
          by_cases hxa : x₂ = a₀
          · exact ⟨y₂, hy2S, hxa ▸ hxy₂.symm, hy2ne, hxa ▸ hd₂⟩
          · have hya : y₂ = a₀ := by tauto
            exact ⟨x₂, hx2S, hxa, hx2ne, hya ▸ hd₂.symm⟩
        obtain ⟨z₂, hz2S, hz2a, hz2b, hdz2⟩ := hz2
        by_cases hz : z₁ = z₂
        · exact Or.inr ⟨a₀, ha₀, b₀, hb₀, z₁, hz1S, hab₀, hz1a.symm, hz1b.symm, hdisj₀, hz ▸ hdz2, hdz1⟩
        · exact Or.inl ⟨a₀, ha₀, z₂, hz2S, b₀, hb₀, z₁, hz1S, hz2a.symm, hab₀, hz1a.symm, hz2b, Ne.symm hz, hz1b.symm, hdz2, hdz1⟩
  rcases htrich with
    ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, h1, h2, h3, h4, h5, h6, hd1, hd2⟩ |
    ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23, hd12, hd13, hd23⟩
  · -- Color {a₁, b₁} ↦ 0, {a₂, b₂} ↦ 1, remaining n - 2 blocks ↦ 2..n-1
    let rem := S \ {a₁, b₁, a₂, b₂}
    have hfour_sub : ({a₁, b₁, a₂, b₂} : Finset (Finset (Fin n))) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hfour_card : ({a₁, b₁, a₂, b₂} : Finset (Finset (Fin n))).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [h1, h2, h3, h4, h5, h6]
    have hrem_card : rem.card = n - 2 := by
      have := card_sdiff_add_card_eq_card hfour_sub; dsimp only [rem]; omega
    let erem := rem.equivFin
    let c (x : Finset (Fin n)) : Fin n :=
      if x = a₁ ∨ x = b₁ then ⟨0, by omega⟩
      else if x = a₂ ∨ x = b₂ then ⟨1, by omega⟩
      else if h : x ∈ rem then ⟨2 + (erem ⟨x, h⟩).val, by have := (erem ⟨x, h⟩).isLt; omega⟩
      else ⟨0, by omega⟩
    refine ⟨c, fun x hxS y hyS hxy hmeet heq => ?_⟩
    have hx_rem : ¬ (x = a₁ ∨ x = b₁) → ¬ (x = a₂ ∨ x = b₂) → x ∈ rem := fun hA hB =>
      mem_sdiff.2 ⟨hxS, by simp [hA, hB]⟩
    have hy_rem : ¬ (y = a₁ ∨ y = b₁) → ¬ (y = a₂ ∨ y = b₂) → y ∈ rem := fun hA hB =>
      mem_sdiff.2 ⟨hyS, by simp [hA, hB]⟩
    dsimp only [c] at heq
    by_cases hx1 : x = a₁ ∨ x = b₁ <;> by_cases hy1 : y = a₁ ∨ y = b₁
    · rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
      · exact hxy rfl
      · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd1)
      · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd1.symm)
      · exact hxy rfl
    · rw [if_pos hx1, if_neg hy1] at heq
      by_cases hy2 : y = a₂ ∨ y = b₂
      · rw [if_pos hy2] at heq; have := Fin.mk.inj heq; omega
      · rw [if_neg hy2, dif_pos (hy_rem hy1 hy2)] at heq; have := Fin.mk.inj heq; omega
    · rw [if_neg hx1, if_pos hy1] at heq
      by_cases hx2 : x = a₂ ∨ x = b₂
      · rw [if_pos hx2] at heq; have := Fin.mk.inj heq; omega
      · rw [if_neg hx2, dif_pos (hx_rem hx1 hx2)] at heq; have := Fin.mk.inj heq; omega
    · rw [if_neg hx1, if_neg hy1] at heq
      by_cases hx2 : x = a₂ ∨ x = b₂ <;> by_cases hy2 : y = a₂ ∨ y = b₂
      · rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
        · exact hxy rfl
        · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd2)
        · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd2.symm)
        · exact hxy rfl
      · rw [if_pos hx2, if_neg hy2, dif_pos (hy_rem hy1 hy2)] at heq; have := Fin.mk.inj heq; omega
      · rw [if_neg hx2, dif_pos (hx_rem hx1 hx2), if_pos hy2] at heq; have := Fin.mk.inj heq; omega
      · rw [if_neg hx2, dif_pos (hx_rem hx1 hx2), if_neg hy2, dif_pos (hy_rem hy1 hy2)] at heq
        have hval : (erem ⟨x, hx_rem hx1 hx2⟩).val = (erem ⟨y, hy_rem hy1 hy2⟩).val := by
          have := Fin.mk.inj heq; omega
        exact hxy (congrArg Subtype.val (erem.injective (Fin.ext hval)))
  · -- Color {a₁, a₂, a₃} ↦ 0, remaining n - 1 blocks ↦ 1..n-1
    let rem := S \ {a₁, a₂, a₃}
    have hthree_sub : ({a₁, a₂, a₃} : Finset (Finset (Fin n))) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hthree_card : ({a₁, a₂, a₃} : Finset (Finset (Fin n))).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [h12, h13, h23]
    have hrem_card : rem.card = n - 1 := by
      have := card_sdiff_add_card_eq_card hthree_sub; dsimp only [rem]; omega
    let erem := rem.equivFin
    let c (x : Finset (Fin n)) : Fin n :=
      if x = a₁ ∨ x = a₂ ∨ x = a₃ then ⟨0, by omega⟩
      else if h : x ∈ rem then ⟨1 + (erem ⟨x, h⟩).val, by have := (erem ⟨x, h⟩).isLt; omega⟩
      else ⟨0, by omega⟩
    refine ⟨c, fun x hxS y hyS hxy hmeet heq => ?_⟩
    have hx_rem : ¬ (x = a₁ ∨ x = a₂ ∨ x = a₃) → x ∈ rem := fun hA =>
      mem_sdiff.2 ⟨hxS, by simp [hA]⟩
    have hy_rem : ¬ (y = a₁ ∨ y = a₂ ∨ y = a₃) → y ∈ rem := fun hA =>
      mem_sdiff.2 ⟨hyS, by simp [hA]⟩
    dsimp only [c] at heq
    by_cases hx1 : x = a₁ ∨ x = a₂ ∨ x = a₃ <;> by_cases hy1 : y = a₁ ∨ y = a₂ ∨ y = a₃
    · rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
      · exact hxy rfl
      · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd12)
      · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd13)
      · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd12.symm)
      · exact hxy rfl
      · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd23)
      · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd13.symm)
      · exact hmeet.ne_empty (disjoint_iff_inter_eq_empty.1 hd23.symm)
      · exact hxy rfl
    · rw [if_pos hx1, if_neg hy1, dif_pos (hy_rem hy1)] at heq; have := Fin.mk.inj heq; omega
    · rw [if_neg hx1, dif_pos (hx_rem hx1), if_pos hy1] at heq; have := Fin.mk.inj heq; omega
    · rw [if_neg hx1, dif_pos (hx_rem hx1), if_neg hy1, dif_pos (hy_rem hy1)] at heq
      have hval : (erem ⟨x, hx_rem hx1⟩).val = (erem ⟨y, hy_rem hy1⟩).val := by
        have := Fin.mk.inj heq; omega
      exact hxy (congrArg Subtype.val (erem.injective (Fin.ext hval)))

/-- Peel `L3 \ S3` greedily back onto any proper `n`-coloring of `S3`. -/
private theorem extend_L3_from_core {n : ℕ} (_hn : 0 < n) (L3 S3 : Finset (Finset (Fin n)))
    (hS3L3 : S3 ⊆ L3)
    (hS3_peel : ∀ T ⊆ L3, S3 ⊆ T → S3 ≠ T →
      ∃ a ∈ T \ S3, ((T.erase a).filter fun b => (a ∩ b).Nonempty).card < n)
    (cS : Finset (Fin n) → Fin n)
    (hcS : ∀ a ∈ S3, ∀ b ∈ S3, a ≠ b → (a ∩ b).Nonempty → cS a ≠ cS b) :
    ∃ c3 : Finset (Fin n) → Fin n,
      ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b := by
  have aux : ∀ T ⊆ L3, S3 ⊆ T →
      ∃ cT : Finset (Fin n) → Fin n,
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).Nonempty → cT a ≠ cT b := by
    intro T
    induction T using Finset.strongInduction with | H T ih => ?_
    intro hTL3 hST
    by_cases hEq : S3 = T
    · rw [← hEq]; exact ⟨cS, hcS⟩
    · obtain ⟨a, haTS, hadeg⟩ := hS3_peel T hTL3 hST hEq
      obtain ⟨haT, hanotS⟩ := mem_sdiff.1 haTS
      have hS_sub_er : S3 ⊆ T.erase a := fun b hb =>
        mem_erase.2 ⟨fun h => hanotS (h ▸ hb), hST hb⟩
      obtain ⟨cT, hcT⟩ := ih (T.erase a) (erase_ssubset haT) ((erase_subset a T).trans hTL3) hS_sub_er
      let neigh := (T.erase a).filter (fun b => (a ∩ b).Nonempty)
      have hforb_lt : (neigh.image cT).card < n := card_image_le.trans_lt hadeg
      have hpos : 0 < (univ \ neigh.image cT).card := by
        have h1 := card_sdiff_add_card_eq_card (subset_univ (neigh.image cT))
        rw [card_univ, Fintype.card_fin] at h1; omega
      obtain ⟨col, hcol⟩ := card_pos.1 hpos
      have hcol_not : col ∉ neigh.image cT := (mem_sdiff.1 hcol).2
      let cT' (x : Finset (Fin n)) : Fin n := if x = a then col else cT x
      refine ⟨cT', fun x hxT y hyT hxy hmeet => ?_⟩
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact (hxy (hxa.trans hya.symm)).elim
      · dsimp only [cT']; rw [if_pos hxa, if_neg hya]
        intro heq
        exact hcol_not (mem_image.2 ⟨y, mem_filter.2 ⟨mem_erase.2 ⟨hya, hyT⟩, hxa ▸ hmeet⟩, heq.symm⟩)
      · dsimp only [cT']; rw [if_neg hxa, if_pos hya]
        intro heq
        have hmeet' : (a ∩ x).Nonempty := by rw [← hya, inter_comm]; exact hmeet
        exact hcol_not (mem_image.2 ⟨x, mem_filter.2 ⟨mem_erase.2 ⟨hxa, hxT⟩, hmeet'⟩, heq⟩)
      · dsimp only [cT']; rw [if_neg hxa, if_neg hya]
        exact hcT x (mem_erase.2 ⟨hxa, hxT⟩) y (mem_erase.2 ⟨hya, hyT⟩) hxy hmeet
  exact aux L3 Subset.rfl hS3L3

end E19FisherNAdd2


open E19TargetBEngine E19FisherNAdd2 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L hn13 hsize hlin hcov
  dsimp only
  rintro ⟨S3, hS3L3, hS3_eq, hS3_peel⟩ ⟨E0, hE0L2, hE0_peel, hcase⟩
  obtain ⟨cS, hcS⟩ := color_linear_card_n_add_2 (by omega) S3 hS3_eq
    (fun a ha => hsize a (mem_filter.1 (hS3L3 ha)).1)
    (fun a ha b hb => hlin a (mem_filter.1 (hS3L3 ha)).1 b (mem_filter.1 (hS3L3 hb)).1)
  obtain ⟨c3, hc3⟩ := extend_L3_from_core (by omega) (L.filter fun a => 3 ≤ a.card) S3 hS3L3 hS3_peel cS hcS
  have hc3' : ∀ a ∈ L, 3 ≤ a.card → ∀ b ∈ L, 3 ≤ b.card → a ≠ b → (a ∩ b).Nonempty → c3 a ≠ c3 b :=
    fun a haL ha3 b hbL hb3 => hc3 a (mem_filter.2 ⟨haL, ha3⟩) b (mem_filter.2 ⟨hbL, hb3⟩)
  rcases hcase with hsub3 | ⟨A, hbip, D, hD, hgalv⟩
  · obtain ⟨cE0, hcE0, hcE03⟩ := color_subcubic_subset (by omega) L hsize hlin hcov c3 E0 hE0L2 hsub3
    exact extend_from_high_slack_core (by omega) L hsize c3 hc3' E0 hE0L2 hE0_peel cE0 hcE0 hcE03
  · obtain ⟨cE0, hcE0, hcE03⟩ := color_bipartite_galvin_subset (by omega) L c3 E0 hE0L2 A hbip D hD hgalv
    exact extend_from_high_slack_core (by omega) L hsize c3 hc3' E0 hE0L2 hE0_peel cE0 hcE0 hcE03

end
