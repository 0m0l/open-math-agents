import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1
open Finset renaming mem_filter → 𝒜,mem_univ → 𝒞,univ → 𝒢,mem_image → 𝒥,mem_erase → 𝒩,disjoint_left → 𝒪,card_erase_of_mem → 𝒬,mem_image_of_mem → 𝒯,mem_union_left → 𝒰,one_le_card → 𝒱,card_le_card → 𝒲,mem_union → 𝒳,mem_biUnion → 𝒵,mem_insert → 𝒷,sum_congr → 𝒸,mem_singleton → 𝒹,mem_sdiff → 𝒻,mem_union_right → 𝒽,card_union_of_disjoint → 𝒾,exists_max_image → 𝒿,filter_subset → 𝓀,sum_add_distrib → 𝓁,notMem_empty → 𝓃,card_univ → 𝓅,card_union_le → 𝓇,card_biUnion → 𝓈,card_pos → 𝓉,card_image_of_injective → 𝓍,inter_eq_left → 𝓎,card_le_card_of_injOn → 𝓏,erase_subset → 𝓐,card_sdiff → 𝓑,card_erase_le → 𝓔,union_subset → 𝓖,card_pair → 𝓗,card_bij → 𝓘,exists_subset_card_eq → 𝓙,mem_coe → 𝓚,mem_Ioc → 𝓛,mem_insert_of_mem → 𝓜,exists_min_image → 𝓠,mem_insert_self → 𝓢,disjoint_right → 𝓣,sum_singleton → 𝓦,card_image_le → 𝓧,sum_coe_sort → 𝓩,sum_empty → 𝓫,max'_mem → 𝓬,le_max' → 𝓭,sum_union → 𝓶,sum_pair → 𝓷,sum_insert → 𝓸,sum_erase_add → 𝓹,not_nonempty_iff_eq_empty → 𝓺,min'_mem → 𝓻,min'_le → 𝓼,insert_subset_iff → 𝓽,induction → 𝓾,exists_mem_notMem_of_card_lt_card → 𝓿,empty_subset → 𝔀,card_singleton → 𝔁,card_insert_of_notMem → 𝔂,card_eq_zero → 𝔃,card_empty → 𝔄,card_biUnion_le → 𝔅,Ioc → 𝔇
open Fintype renaming card → 𝒦,card_coe → 𝒶,equivOfCardEq → 𝓆,card_fin → 𝓌,one_lt_card_iff → 𝓒,bijective_iff_injective_and_card → 𝓓,card_sigma → 𝓨,card_sum → 𝓱,card_pos_iff → 𝓲
open Function renaming Injective → 𝓂
open List renaming getElem?_cons_succ → 𝓋,getElem?_cons_zero → 𝔈
open Nat renaming sub_add_cancel → 𝓊,strong_induction_on → 𝓥,add_le_add_left → 𝓪,zero_le → 𝓰
open Option.some renaming inj → 𝒴


/-!
Step SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H2:
Sharpened Dross-Havet Theorem — Every oriented tree on n >= 2 vertices with 3k <= n + 3 leaves
embeds in every tournament on 2n - 2 vertices (strictly improving Dross & Havet 2021: 3k <= n -> 3k <= n + 3).
Credit: @iskamag
-/

namespace ProofWork.DrossHavetStep

open SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1

lemma exists_smallest_subset {m : ℕ} (A : Finset (Fin m)) :
    ∀ (d : ℕ), d ≤ A.card →
      ∃ S ⊆ A, S.card = d ∧ ∀ x ∈ S, ∀ y ∈ A, y ∉ S → x < y := by
  intro d
  induction d with
  | zero =>
    intro _; exact ⟨∅, 𝔀                   A, rfl, fun _ hx => absurd hx (𝓃                   _)⟩
  | succ d' ih =>
    intro hle
    obtain ⟨S', hS'sub, hS'card, hS'min⟩ := ih (by omega)
    have hne : (A \ S').Nonempty := by
      refine 𝓉.mp               ?_
      rw [𝓑                , 𝓎.mpr                    hS'sub]
      omega
    let z := (A \ S').min' hne
    have hz_mem : z ∈ A \ S' := 𝓻               (A \ S') hne
    have hzA : z ∈ A := (𝒻.mp                hz_mem).1
    have hznot : z ∉ S' := (𝒻.mp                hz_mem).2
    refine ⟨insert z S', 𝓽.mpr                        ⟨hzA, hS'sub⟩,
      by rw [𝔂                            hznot, hS'card], ?_⟩
    intro x hx y hyA hynot
    have hy_not_z : y ≠ z := fun h => hynot (h ▸ 𝓢                      z S')
    have hy_not_S' : y ∉ S' := fun h => hynot (𝓜                        h)
    rcases 𝒷.mp                 hx with rfl | hxS'
    · have hle_zy : z ≤ y := 𝓼              (A \ S') y (𝒻.mpr                ⟨hyA, hy_not_S'⟩)
      exact lt_of_le_of_ne hle_zy hy_not_z.symm
    · exact hS'min x hxS' y hyA hy_not_S'

-- Dross-Havet (2021) Theorem 12 with online sibling oracle!
lemma online_greedy_out_arborescence
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hRank : ∃ rank : W → ℕ, ∀ u v, D.Adj u v → rank u < rank v)
    (hInDeg : ∀ w u1 u2 : W, D.Adj u1 w → D.Adj u2 w → u1 = u2)
    (r : W) (hroot : ∀ w : W, (∀ u, ¬ D.Adj u w) ↔ w = r)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {σ : Fin (𝒦            V) ≃ V}
    (hR : ∀ i j : Fin (𝒦            V), i < j →
      j.val - i.val ≤ 2 * (𝒢.filter           (fun k : Fin (𝒦            V) =>
        i < k ∧ k ≤ j ∧ G.Adj (σ i) (σ k))).card)
    (hm : 𝒦            W + (𝒢.filter           (fun w : W => ∀ u, ¬ D.Adj w u)).card ≤
      𝒦            V + 1)
    (oracle : ∀ (a : W) (S : Finset (Fin (𝒦            V))),
      S.card = (𝒢.filter           (fun c : W => D.Adj a c)).card →
      ↥(𝒢.filter           (fun c : W => D.Adj a c)) ≃ ↥S) :
    ∃ (f : W → Fin (𝒦            V)),
      𝓂                  f ∧
      (∀ (hmpos : 0 < 𝒦            V), f r = ⟨0, hmpos⟩) ∧
      (∀ u v : W, D.Adj u v → G.Adj (σ (f u)) (σ (f v))) ∧
      (∀ (a : W), ∃ (S : Finset (Fin (𝒦            V)))
        (hSc : S.card = (𝒢.filter           (fun c : W => D.Adj a c)).card),
        ∀ (c : W) (hc : D.Adj a c),
          f c = (oracle a S hSc ⟨c, 𝒜.mpr                 ⟨𝒞               _, hc⟩⟩).1) := by
  classical
  let m := 𝒦            V
  obtain ⟨rank, hrank⟩ := hRank
  have hW_pos : 1 ≤ 𝒦            W := 𝓲.mpr                    ⟨r⟩
  have hk_pos : 1 ≤ (𝒢.filter           (fun w : W => ∀ u, ¬ D.Adj w u)).card := by
    obtain ⟨w, _, hwmax⟩ := 𝒿                       (𝒢           : Finset W) rank ⟨r, 𝒞               _⟩
    refine 𝒱.mpr                  ⟨w, 𝒜.mpr                 ⟨𝒞               _, fun u hu => ?_⟩⟩
    have := hrank w u hu; have := hwmax u (𝒞               _); omega
  have hm_pos : 0 < m := by omega
  have hbuild : ∀ t : ℕ, t ≤ m →
      ∃ g : Fin m → Option W,
        g ⟨0, hm_pos⟩ = some r ∧
        (∀ i1 i2 : Fin m, ∀ w : W, g i1 = some w → g i2 = some w → i1 = i2) ∧
        (∀ j : Fin m, ∀ w : W, g j = some w →
          w = r ∨ ∃ i : Fin m, i.val < t ∧ i < j ∧ ∃ p : W, g i = some p ∧ D.Adj p w ∧ G.Adj (σ i) (σ j)) ∧
        (∀ i : Fin m, i.val < t → ∀ a : W, g i = some a →
          (∃ (S : Finset (Fin m)) (hSc : S.card = (𝒢.filter           (fun c : W => D.Adj a c)).card),
            (∀ s ∈ S, i < s ∧ G.Adj (σ i) (σ s)) ∧
            (∀ (c : W) (hc : D.Adj a c),
              g (oracle a S hSc ⟨c, 𝒜.mpr                 ⟨𝒞               _, hc⟩⟩).1 = some c) ∧
            (∀ j : Fin m, i < j → G.Adj (σ i) (σ j) →
              (g j = none ∨ ∃ w : W, g j = some w ∧ ∃ i' : Fin m, i < i' ∧ i' < j ∧ ∃ p : W, g i' = some p ∧ D.Adj p w) →
              ∀ s ∈ S, s < j)) ∨
          ((∃ c : W, D.Adj a c ∧ ∀ j : Fin m, g j ≠ some c) ∧
            (∀ j : Fin m, i < j → G.Adj (σ i) (σ j) →
              ∃ w : W, g j = some w ∧
                (w = r ∨ ∃ i' : Fin m, i' ≤ i ∧ i' < j ∧ ∃ p : W, g i' = some p ∧ D.Adj p w)))) := by
    intro t
    induction t with
    | zero =>
      intro _
      let g0 : Fin m → Option W := fun i => if i.val = 0 then some r else none
      refine ⟨g0, by simp [g0], ?_, ?_, ?_⟩
      · intro i1 i2 w h1 h2
        dsimp only [g0] at h1 h2
        split_ifs at h1 h2
        all_goals simp_all [Fin.ext_iff]
      · intro j w hj
        dsimp only [g0] at hj
        split_ifs at hj
        all_goals simp_all
      · intro i hi; omega
    | succ t' ih =>
      intro ht
      obtain ⟨g, hroot0, hinj, hpar, hproc⟩ := ih (by omega)
      let it : Fin m := ⟨t', by omega⟩
      cases hgit : g it with
      | none =>
        refine ⟨g, hroot0, hinj, ?_, ?_⟩
        · intro j w hj
          rcases hpar j w hj with rfl | ⟨i, hit', hij, p, hgi, hDpw, hGij⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i, by omega, hij, p, hgi, hDpw, hGij⟩
        · intro i hilt a hgia
          by_cases hieq : i.val = t'
          · have hiit : i = it := Fin.ext hieq
            rw [hiit, hgit] at hgia; cases hgia
          · exact hproc i (by omega) a hgia
      | some a =>
        let avail := 𝒢.filter           (fun j : Fin m => it < j ∧ g j = none ∧ G.Adj (σ it) (σ j))
        let Ch := 𝒢.filter           (fun c : W => D.Adj a c)
        have hCh_fresh : ∀ c ∈ Ch, ∀ j : Fin m, g j ≠ some c := by
          intro c hc j hgj
          have hDac : D.Adj a c := (𝒜.mp                 hc).2
          rcases hpar j c hgj with hcr | ⟨i, hit', _, p, hgi, hDpc, _⟩
          · exact ((hroot c).mpr hcr) a hDac
          · have hpa : p = a := hInDeg c p a hDpc hDac
            subst hpa
            have hi_eq : i = it := hinj i it p hgi hgit
            have hv : i.val = t' := congrArg Fin.val hi_eq
            omega
        have hstep_lift : ∀ (S : Finset (Fin m)) (hSsub : S ⊆ avail)
            (assign : ↥S → W) (hassign_inj : 𝓂                  assign)
            (hassign_Ch : ∀ s : ↥S, assign s ∈ Ch),
            let g' : Fin m → Option W := fun j => if hj : j ∈ S then some (assign ⟨j, hj⟩) else g j
            g' ⟨0, hm_pos⟩ = some r ∧
            (∀ i1 i2 : Fin m, ∀ w : W, g' i1 = some w → g' i2 = some w → i1 = i2) ∧
            (∀ j : Fin m, ∀ w : W, g' j = some w →
              w = r ∨ ∃ i : Fin m, i.val < t' + 1 ∧ i < j ∧ ∃ p : W, g' i = some p ∧ D.Adj p w ∧ G.Adj (σ i) (σ j)) ∧
            (∀ i : Fin m, i.val < t' → ∀ a0 : W, g' i = some a0 →
              (∃ (S0 : Finset (Fin m)) (hSc0 : S0.card = (𝒢.filter           (fun c : W => D.Adj a0 c)).card),
                (∀ s ∈ S0, i < s ∧ G.Adj (σ i) (σ s)) ∧
                (∀ (c : W) (hc : D.Adj a0 c),
                  g' (oracle a0 S0 hSc0 ⟨c, 𝒜.mpr                 ⟨𝒞               _, hc⟩⟩).1 = some c) ∧
                (∀ j : Fin m, i < j → G.Adj (σ i) (σ j) →
                  (g' j = none ∨ ∃ w : W, g' j = some w ∧ ∃ i' : Fin m, i < i' ∧ i' < j ∧ ∃ p : W, g' i' = some p ∧ D.Adj p w) →
                  ∀ s ∈ S0, s < j)) ∨
              ((∃ c : W, D.Adj a0 c ∧ ∀ j : Fin m, g' j ≠ some c) ∧
                (∀ j : Fin m, i < j → G.Adj (σ i) (σ j) →
                  ∃ w : W, g' j = some w ∧
                    (w = r ∨ ∃ i' : Fin m, i' ≤ i ∧ i' < j ∧ ∃ p : W, g' i' = some p ∧ D.Adj p w)))) := by
          intro S hSsub assign hassign_inj hassign_Ch g'
          have hS_none : ∀ s ∈ S, g s = none := fun s hs => (𝒜.mp                 (hSsub hs)).2.2.1
          have hS_gt : ∀ s ∈ S, it < s := fun s hs => (𝒜.mp                 (hSsub hs)).2.1
          have hS_adj : ∀ s ∈ S, G.Adj (σ it) (σ s) := fun s hs => (𝒜.mp                 (hSsub hs)).2.2.2
          have hg'_of_some : ∀ j w, g j = some w → g' j = some w := by
            intro j w hj
            have hnot : j ∉ S := fun h => by rw [hS_none j h] at hj; cases hj
            simp only [g', hnot, ↓reduceDIte, hj]
          have hg'_it : g' it = some a := hg'_of_some it a hgit
          have hg'_0 : g' ⟨0, hm_pos⟩ = some r := hg'_of_some ⟨0, hm_pos⟩ r hroot0
          have hg'_inj : ∀ i1 i2 : Fin m, ∀ w : W, g' i1 = some w → g' i2 = some w → i1 = i2 := by
            intro i1 i2 w h1 h2
            by_cases hs1 : i1 ∈ S <;> by_cases hs2 : i2 ∈ S
            · simp only [g', hs1, hs2, ↓reduceDIte] at h1 h2
              have heq := hassign_inj ((𝒴               h1).trans (𝒴               h2).symm)
              exact congrArg (fun z : ↥S => z.1) heq
            · simp only [g', hs1, hs2, ↓reduceDIte] at h1 h2
              have hw : w = assign ⟨i1, hs1⟩ := (𝒴               h1).symm
              exact absurd (hw ▸ h2) (hCh_fresh (assign ⟨i1, hs1⟩) (hassign_Ch ⟨i1, hs1⟩) i2)
            · simp only [g', hs1, hs2, ↓reduceDIte] at h1 h2
              have hw : w = assign ⟨i2, hs2⟩ := (𝒴               h2).symm
              exact absurd (hw ▸ h1) (hCh_fresh (assign ⟨i2, hs2⟩) (hassign_Ch ⟨i2, hs2⟩) i1)
            · simp only [g', hs1, hs2, ↓reduceDIte] at h1 h2
              exact hinj i1 i2 w h1 h2
          have hg'_par : ∀ j : Fin m, ∀ w : W, g' j = some w →
              w = r ∨ ∃ i : Fin m, i.val < t' + 1 ∧ i < j ∧ ∃ p : W, g' i = some p ∧ D.Adj p w ∧ G.Adj (σ i) (σ j) := by
            intro j w hj
            by_cases hs : j ∈ S
            · simp only [g', hs, ↓reduceDIte] at hj
              have hw : assign ⟨j, hs⟩ = w := 𝒴               hj
              refine Or.inr ⟨it, by dsimp only [it]; omega, hS_gt j hs, a, hg'_it, ?_, hS_adj j hs⟩
              rw [← hw]; exact (𝒜.mp                 (hassign_Ch ⟨j, hs⟩)).2
            · simp only [g', hs, ↓reduceDIte] at hj
              rcases hpar j w hj with rfl | ⟨i, hit', hij, p, hgi, hDpw, hGij⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨i, by omega, hij, p, hg'_of_some i p hgi, hDpw, hGij⟩
          refine ⟨hg'_0, hg'_inj, hg'_par, ?_⟩
          intro i hit' a0 hgia0
          have hi_notS : i ∉ S := fun hs => by
            have := hS_gt i hs; have : t' < i.val := this; omega
          simp only [g', hi_notS, ↓reduceDIte] at hgia0
          rcases hproc i hit' a0 hgia0 with ⟨S0, hSc0, hS0_gt, hS0_or, hS0_min⟩ | ⟨⟨c0, hDc0, hc0_un⟩, hpart_cov⟩
          · left
            refine ⟨S0, hSc0, hS0_gt,
              fun c hc => hg'_of_some _ c (hS0_or c hc), ?_⟩
            intro j hij hGij hcond s0 hs0
            rcases hcond with hnone | ⟨w, hgjw, i', hii', hi'j, p, hgi'p, hDpw⟩
            · have hgj_none : g j = none := by
                by_cases hsj : j ∈ S
                · simp only [g', hsj, ↓reduceDIte] at hnone; cases hnone
                · simpa [g', hsj] using hnone
              exact hS0_min j hij hGij (Or.inl hgj_none) s0 hs0
            · by_cases hsj : j ∈ S
              · exact hS0_min j hij hGij (Or.inl (hS_none j hsj)) s0 hs0
              · simp only [g', hsj, ↓reduceDIte] at hgjw
                rcases hpar j w hgjw with rfl | ⟨i1, _, hi1j, p1, hgi1, hDp1w, _⟩
                · exact absurd hDpw ((hroot w).mpr rfl p)
                · have hp_eq : p1 = p := hInDeg w p1 p hDp1w hDpw
                  subst hp_eq
                  have hi1_eq : i1 = i' := hg'_inj i1 i' p1 (hg'_of_some i1 p1 hgi1) hgi'p
                  subst hi1_eq
                  exact hS0_min j hij hGij (Or.inr ⟨w, hgjw, i1, hii', hi1j, p1, hgi1, hDp1w⟩) s0 hs0
          · right
            refine ⟨⟨c0, hDc0, ?_⟩, ?_⟩
            · intro j hgj
              by_cases hsj : j ∈ S
              · simp only [g', hsj, ↓reduceDIte] at hgj
                have hc0_eq : assign ⟨j, hsj⟩ = c0 := 𝒴               hgj
                have hDac0 : D.Adj a c0 := hc0_eq ▸ (𝒜.mp                 (hassign_Ch ⟨j, hsj⟩)).2
                have ha_eq : a0 = a := hInDeg c0 a0 a hDc0 hDac0
                subst ha_eq
                have hi_eq : i = it := hinj i it a0 hgia0 hgit
                have hv : i.val = t' := congrArg Fin.val hi_eq
                omega
              · simp only [g', hsj, ↓reduceDIte] at hgj
                exact hc0_un j hgj
            · intro j hij hGij
              obtain ⟨w, hgj, hrest⟩ := hpart_cov j hij hGij
              refine ⟨w, hg'_of_some j w hgj, ?_⟩
              rcases hrest with rfl | ⟨i', hi'i, hi'j, p, hgi', hDpw⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨i', hi'i, hi'j, p, hg'_of_some i' p hgi', hDpw⟩
        by_cases hfit : Ch.card ≤ avail.card
        · obtain ⟨S, hSsub, hScard, hSmin⟩ := exists_smallest_subset avail Ch.card hfit
          let e := oracle a S hScard
          let assign : ↥S → W := fun s => (e.symm s).1
          have hassign_inj : 𝓂                  assign := fun s1 s2 h =>
            e.symm.injective (Subtype.ext h)
          have hassign_Ch : ∀ s : ↥S, assign s ∈ Ch := fun s => (e.symm s).2
          obtain ⟨h0', hinj', hpar', hproc_prev⟩ := hstep_lift S hSsub assign hassign_inj hassign_Ch
          let g' : Fin m → Option W := fun j => if hj : j ∈ S then some (assign ⟨j, hj⟩) else g j
          refine ⟨g', h0', hinj', hpar', ?_⟩
          intro i hilt a1 hgia1
          by_cases hilt' : i.val < t'
          · exact hproc_prev i hilt' a1 hgia1
          · have hi_eq : i = it := Fin.ext (by dsimp only [it]; omega)
            subst hi_eq
            have hit_notS : it ∉ S := fun hs => by
              have := (𝒜.mp                 (hSsub hs)).2.1; exact lt_irrefl it this
            simp only [g', hit_notS, ↓reduceDIte, hgit] at hgia1
            have ha1 : a = a1 := 𝒴               hgia1
            subst ha1
            left
            refine ⟨S, hScard,
              fun s hs => ⟨(𝒜.mp                 (hSsub hs)).2.1, (𝒜.mp                 (hSsub hs)).2.2.2⟩,
              ?_, ?_⟩
            · intro c hc
              have hs_mem : (oracle a S hScard ⟨c, 𝒜.mpr                 ⟨𝒞               _, hc⟩⟩).1 ∈ S :=
                (oracle a S hScard _).2
              dsimp only [g', assign]
              rw [dif_pos hs_mem]
              congr 1
              exact congrArg (fun z : ↥Ch => z.1)
                (e.symm_apply_apply ⟨c, 𝒜.mpr                 ⟨𝒞               _, hc⟩⟩)
            · intro j hitj hGij hcond s hs
              rcases hcond with hnone | ⟨w, hgjw, i', hiti', hi'j, p, hgi'p, hDpw⟩
              · have hgj_notS : j ∉ S := fun hjS => by simp only [g', hjS, ↓reduceDIte] at hnone; cases hnone
                have hgj_none : g j = none := by simpa [g', hgj_notS] using hnone
                exact hSmin s hs j (𝒜.mpr                 ⟨𝒞               _, hitj, hgj_none, hGij⟩) hgj_notS
              · exfalso
                rcases hpar' j w hgjw with rfl | ⟨i1, hi1t, _, p1, hgi1, hDp1w, _⟩
                · exact absurd hDpw ((hroot w).mpr rfl p)
                · have hp_eq : p1 = p := hInDeg w p1 p hDp1w hDpw
                  subst hp_eq
                  have hi1_eq : i1 = i' := hinj' i1 i' p1 hgi1 hgi'p
                  have hv1 : i1.val = i'.val := congrArg Fin.val hi1_eq
                  have hv2 : t' < i'.val := hiti'
                  omega
        · have hlt : avail.card ≤ Ch.card := by omega
          obtain ⟨Ch0, hCh0sub, hCh0card⟩ := 𝓙                            hlt
          let e0 : avail ≃ Ch0 := 𝓆                     (by simp [hCh0card])
          let assign : ↥avail → W := fun s => (e0 s).1
          have hassign_inj : 𝓂                  assign := fun s1 s2 h => e0.injective (Subtype.ext h)
          have hassign_Ch : ∀ s : ↥avail, assign s ∈ Ch := fun s => hCh0sub (e0 s).2
          obtain ⟨h0', hinj', hpar', hproc_prev⟩ :=
            hstep_lift avail (Finset.Subset.refl avail) assign hassign_inj hassign_Ch
          let g' : Fin m → Option W := fun j => if hj : j ∈ avail then some (assign ⟨j, hj⟩) else g j
          refine ⟨g', h0', hinj', hpar', ?_⟩
          intro i hilt a1 hgia1
          by_cases hilt' : i.val < t'
          · exact hproc_prev i hilt' a1 hgia1
          · have hi_eq : i = it := Fin.ext (by dsimp only [it]; omega)
            subst hi_eq
            have hit_notA : it ∉ avail := fun hs => lt_irrefl it (𝒜.mp                 hs).2.1
            simp only [g', hit_notA, ↓reduceDIte, hgit] at hgia1
            have ha1 : a = a1 := 𝒴               hgia1
            subst ha1
            right
            have hmiss : ∃ c ∈ Ch, c ∉ Ch0 := 𝓿                                        (by omega)
            obtain ⟨c0, hc0Ch, hc0not⟩ := hmiss
            refine ⟨⟨c0, (𝒜.mp                 hc0Ch).2, ?_⟩, ?_⟩
            · intro j hgj
              by_cases hjA : j ∈ avail
              · simp only [g', hjA, ↓reduceDIte] at hgj
                have hEq : (e0 ⟨j, hjA⟩).1 = c0 := 𝒴               hgj
                exact hc0not (hEq ▸ (e0 ⟨j, hjA⟩).2)
              · simp only [g', hjA, ↓reduceDIte] at hgj
                exact hCh_fresh c0 hc0Ch j hgj
            · intro j hitj hGij
              by_cases hjA : j ∈ avail
              · simp only [g', hjA, ↓reduceDIte]
                refine ⟨assign ⟨j, hjA⟩, rfl, Or.inr ⟨it, le_refl _, hitj, a, ?_,
                  (𝒜.mp                 (hassign_Ch ⟨j, hjA⟩)).2⟩⟩
                simp only [hit_notA, ↓reduceDIte, hgit]
              · cases hgj : g j with
                | none =>
                  exact absurd (𝒜.mpr                 ⟨𝒞               _, hitj, hgj, hGij⟩) hjA
                | some w =>
                  refine ⟨w, by simp only [g', hjA, ↓reduceDIte, hgj], ?_⟩
                  rcases hpar j w hgj with rfl | ⟨i1, hi1t, hi1j, p1, hgi1, hDp1w, _⟩
                  · exact Or.inl rfl
                  · have hi1_notA : i1 ∉ avail := fun hs => by
                      have : t' < i1.val := (𝒜.mp                 hs).2.1; omega
                    exact Or.inr ⟨i1, by change i1.val ≤ t'; omega, hi1j, p1,
                      by dsimp only [g']; rw [dif_neg hi1_notA]; exact hgi1, hDp1w⟩
  obtain ⟨g, hroot0, hinj, hpar, hproc⟩ := hbuild m (le_refl m)
  have hActive_cov : ∀ (ℓ k : Fin m) (a : W), ℓ < k → g ℓ = some a →
      (∃ c : W, D.Adj a c ∧ ∀ j : Fin m, j ≤ k → g j ≠ some c) →
      ∀ j : Fin m, ℓ < j → j ≤ k → G.Adj (σ ℓ) (σ j) →
      ∃ w : W, g j = some w ∧
        (w = r ∨ ∃ i' : Fin m, i' ≤ ℓ ∧ i' < j ∧ ∃ p : W, g i' = some p ∧ D.Adj p w) := by
    intro ℓ k a hℓk hgℓ ⟨c, hDac, hc_after⟩ j hℓj hjk hGℓj
    rcases hproc ℓ ℓ.isLt a hgℓ with ⟨S, hSc, hS_gt, hS_or, hS_min⟩ | ⟨_, hpart_cov⟩
    · let s0 := oracle a S hSc ⟨c, 𝒜.mpr                 ⟨𝒞               _, hDac⟩⟩
      have hgs0 : g s0.1 = some c := hS_or c hDac
      have hs0_gt_k : k < s0.1 := by
        by_contra hle; push Not at hle
        exact hc_after s0.1 hle hgs0
      have hgj_not_none : g j ≠ none := fun hnone => by
        have hlt := hS_min j hℓj hGℓj (Or.inl hnone) s0.1 s0.2
        have h1 : s0.1.val < j.val := hlt
        have h2 : j.val ≤ k.val := hjk
        have h3 : k.val < s0.1.val := hs0_gt_k
        omega
      cases hgj : g j with
      | none => exact absurd hgj hgj_not_none
      | some w =>
        refine ⟨w, rfl, ?_⟩
        rcases hpar j w hgj with rfl | ⟨i', _, hi'j, p, hgi', hDpw, _⟩
        · exact Or.inl rfl
        · by_cases hi'le : i' ≤ ℓ
          · exact Or.inr ⟨i', hi'le, hi'j, p, hgi', hDpw⟩
          · exfalso
            push Not at hi'le
            have hlt := hS_min j hℓj hGℓj (Or.inr ⟨w, hgj, i', hi'le, hi'j, p, hgi', hDpw⟩) s0.1 s0.2
            have h1 : s0.1.val < j.val := hlt
            have h2 : j.val ≤ k.val := hjk
            have h3 : k.val < s0.1.val := hs0_gt_k
            omega
    · exact hpart_cov j hℓj hGℓj
  have hall_emb : ∀ w : W, ∃ j : Fin m, g j = some w := by
    by_contra hnot_all
    push Not at hnot_all
    let F := 𝒢.filter           (fun j : Fin m => g j = none)
    let Hit := 𝒢.filter           (fun j : Fin m => (g j).isSome)
    let Lout := 𝒢.filter           (fun w : W => ∀ u : W, ¬ D.Adj w u)
    let Lhit := 𝒢.filter           (fun j : Fin m => ∃ w ∈ Lout, g j = some w)
    have hLhit_lt : Lhit.card + 1 ≤ Lout.card := by
      have hex_unemb_leaf : ∃ w ∈ Lout, ∀ j : Fin m, g j ≠ some w := by
        obtain ⟨u0, hu0⟩ := hnot_all
        let Un := 𝒢.filter           (fun w : W => ∀ j : Fin m, g j ≠ some w)
        obtain ⟨w, hwUn, hwmax⟩ := 𝒿                       Un rank
          ⟨u0, 𝒜.mpr                 ⟨𝒞               _, hu0⟩⟩
        have hw_no_g : ∀ j : Fin m, g j ≠ some w := (𝒜.mp                 hwUn).2
        refine ⟨w, 𝒜.mpr                 ⟨𝒞               _, fun u hu => ?_⟩, hw_no_g⟩
        have hu_un : u ∈ Un := by
          refine 𝒜.mpr                 ⟨𝒞               _, fun j hju => ?_⟩
          rcases hpar j u hju with hur | ⟨i, _, _, p, hgi, hDpu, _⟩
          · exact ((hroot u).mpr hur) w hu
          · exact hw_no_g i (hInDeg u p w hDpu hu ▸ hgi)
        have := hrank w u hu; have := hwmax u hu_un; omega
      obtain ⟨w0, hw0L, hw0_no⟩ := hex_unemb_leaf
      have hcard_le : Lhit.card ≤ (Lout.erase w0).card := by
        refine 𝓏                            (fun j => (g j).getD w0) ?_ ?_
        · intro j hj
          dsimp only
          obtain ⟨w, hwL, hgj⟩ := (𝒜.mp                 hj).2
          have hval : (g j).getD w0 = w := by simp [hgj]
          rw [hval]
          exact 𝓚.mpr              (𝒩.mpr                ⟨fun heq => hw0_no j (heq ▸ hgj), hwL⟩)
        · intro j1 hj1 j2 hj2 hEq
          dsimp only at hEq
          obtain ⟨w1, _, hgj1⟩ := (𝒜.mp                 hj1).2
          obtain ⟨w2, _, hgj2⟩ := (𝒜.mp                 hj2).2
          have h1 : (g j1).getD w0 = w1 := by simp [hgj1]
          have h2 : (g j2).getD w0 = w2 := by simp [hgj2]
          rw [h1, h2] at hEq
          exact hinj j1 j2 w1 hgj1 (hEq.symm ▸ hgj2)
      rw [𝒬                        hw0L] at hcard_le
      have hLout_pos : 1 ≤ Lout.card := hk_pos
      omega
    have hex_act : ∀ k ∈ F, ∃ ℓ : Fin m, ℓ < k ∧ ∃ a : W, g ℓ = some a ∧
        ∃ c : W, D.Adj a c ∧ ∀ j : Fin m, j ≤ k → g j ≠ some c := by
      intro k hk
      obtain ⟨u0, hu0⟩ := hnot_all
      let Unk := 𝒢.filter           (fun w : W => ∀ j : Fin m, j ≤ k → g j ≠ some w)
      obtain ⟨c, hcUnk, hcmin⟩ := 𝓠                       Unk rank
        ⟨u0, 𝒜.mpr                 ⟨𝒞               _, fun j _ => hu0 j⟩⟩
      have hc_after : ∀ j : Fin m, j ≤ k → g j ≠ some c := (𝒜.mp                 hcUnk).2
      have hcr : c ≠ r := fun h => hc_after ⟨0, hm_pos⟩ (𝓰           k.val) (h ▸ hroot0)
      have hex_par : ∃ a : W, D.Adj a c := by
        by_contra hno; push Not at hno; exact hcr ((hroot c).mp hno)
      obtain ⟨a, hDac⟩ := hex_par
      have ha_not_Unk : a ∉ Unk := fun haU => by
        have := hrank a c hDac; have := hcmin a haU; omega
      have ha_emb : ∃ ℓ : Fin m, ℓ ≤ k ∧ g ℓ = some a := by
        by_contra hno; push Not at hno
        exact ha_not_Unk (𝒜.mpr                 ⟨𝒞               _, hno⟩)
      obtain ⟨ℓ, hℓle, hgℓ⟩ := ha_emb
      have hℓlt : ℓ < k := lt_of_le_of_ne hℓle (fun h => by
        have hgk : g k = none := (𝒜.mp                 hk).2
        rw [h, hgk] at hgℓ; cases hgℓ)
      exact ⟨ℓ, hℓlt, a, hgℓ, c, hDac, hc_after⟩
    have hact_max : ∀ k : Fin m, k ∈ F →
        ∃ ℓ : Fin m, ℓ < k ∧
          (∃ a : W, g ℓ = some a ∧ ∃ c : W, D.Adj a c ∧ ∀ j : Fin m, j ≤ k → g j ≠ some c) ∧
          (∀ ℓ' : Fin m, ℓ' < k →
            (∃ a : W, g ℓ' = some a ∧ ∃ c : W, D.Adj a c ∧ ∀ j : Fin m, j ≤ k → g j ≠ some c) →
            ℓ' ≤ ℓ) := by
      intro k hk
      let S := 𝒢.filter           (fun ℓ : Fin m => ℓ < k ∧
        ∃ a : W, g ℓ = some a ∧ ∃ c : W, D.Adj a c ∧ ∀ j : Fin m, j ≤ k → g j ≠ some c)
      obtain ⟨ℓ0, hℓ0lt, hℓ0act⟩ := hex_act k hk
      have hSne : S.Nonempty := ⟨ℓ0, 𝒜.mpr                 ⟨𝒞               _, hℓ0lt, hℓ0act⟩⟩
      let ℓ := S.max' hSne
      have hℓmem := 𝒜.mp                 (𝓬               S hSne)
      exact ⟨ℓ, hℓmem.2.1, hℓmem.2.2, fun ℓ' hℓ'lt hℓ'act =>
        𝓭              S ℓ' (𝒜.mpr                 ⟨𝒞               _, hℓ'lt, hℓ'act⟩)⟩
    choose aF haF_lt haF_act haF_max using hact_max
    have hI_bound : ∀ (k : Fin m) (hk : k ∈ F),
        (F.filter (fun j : Fin m => aF k hk < j ∧ j ≤ k)).card ≤
        (Lhit.filter (fun j : Fin m => aF k hk < j ∧ j ≤ k)).card := by
      intro k hk
      let ℓ := aF k hk
      obtain ⟨a0, hgℓ, hact0⟩ := haF_act k hk
      let Np := 𝒢.filter           (fun j : Fin m => ℓ < j ∧ j ≤ k ∧ G.Adj (σ ℓ) (σ j))
      let Nm := 𝒢.filter           (fun j : Fin m => ℓ < j ∧ j ≤ k ∧ ¬ G.Adj (σ ℓ) (σ j))
      have hF_sub : F.filter (fun j : Fin m => ℓ < j ∧ j ≤ k) ⊆ Nm := by
        intro j hj
        simp only [F, Nm, 𝒜                , 𝒞              , true_and] at hj ⊢
        refine ⟨hj.2.1, hj.2.2, fun hGℓj => ?_⟩
        obtain ⟨w, hgjw, _⟩ := hActive_cov ℓ k a0 (haF_lt k hk) hgℓ hact0 j hj.2.1 hj.2.2 hGℓj
        rw [hj.1] at hgjw; cases hgjw
      have hM2 := hR ℓ k (haF_lt k hk)
      have hcard_int : (𝒢.filter           (fun j : Fin m => ℓ < j ∧ j ≤ k)).card = k.val - ℓ.val := by
        have hbij : (𝒢.filter           (fun j : Fin m => ℓ < j ∧ j ≤ k)).card =
            (𝔇          ℓ.val k.val).card := by
          refine 𝓘               (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj; simp only [𝒜                , 𝒞              , true_and] at hj
            exact 𝓛.mpr              ⟨hj.1, hj.2⟩
          · intro j1 _ j2 _ h; exact Fin.ext h
          · intro n hn
            have h1 := (𝓛.mp              hn).1
            have h2 := (𝓛.mp              hn).2
            refine ⟨⟨n, by have := k.isLt; omega⟩, ?_, rfl⟩
            simp only [𝒜                , 𝒞              , true_and]
            exact ⟨by change ℓ.val < n; omega, by change n ≤ k.val; omega⟩
        rw [hbij, Nat.card_Ioc]
      have hsplit : Np.card + Nm.card = k.val - ℓ.val := by
        have h := card_filter_add_card_filter_not_eq
          (𝒢.filter           (fun j : Fin m => ℓ < j ∧ j ≤ k)) (fun j => G.Adj (σ ℓ) (σ j))
        have heq1 : (𝒢.filter           (fun j : Fin m => ℓ < j ∧ j ≤ k)).filter (fun j => G.Adj (σ ℓ) (σ j)) = Np := by
          ext j; simp only [Np, 𝒜                , 𝒞              , true_and]; tauto
        have heq2 : (𝒢.filter           (fun j : Fin m => ℓ < j ∧ j ≤ k)).filter (fun j => ¬ G.Adj (σ ℓ) (σ j)) = Nm := by
          ext j; simp only [Nm, 𝒜                , 𝒞              , true_and]; tauto
        rw [heq1, heq2, hcard_int] at h; exact h
      change k.val - ℓ.val ≤ 2 * Np.card at hM2
      have hNm_le_Np : Nm.card ≤ Np.card := by omega
      have hreach_leaf : ∀ (d : ℕ) (j : Fin m) (w : W),
          (∀ u : W, rank u ≤ d + rank w) → ℓ < j → j ≤ k → g j = some w →
          ∃ jL : Fin m, ℓ < jL ∧ jL ≤ k ∧ ∃ wL ∈ Lout, g jL = some wL ∧ Relation.ReflTransGen D.Adj w wL := by
        intro d
        induction d with
        | zero =>
          intro j w hmax hℓj hjk hgj
          refine ⟨j, hℓj, hjk, w, 𝒜.mpr                 ⟨𝒞               _, fun u hu => ?_⟩, hgj, .refl⟩
          have := hrank w u hu; have := hmax u; omega
        | succ d' ih =>
          intro j w hmax hℓj hjk hgj
          by_cases hwL : ∀ u : W, ¬ D.Adj w u
          · exact ⟨j, hℓj, hjk, w, 𝒜.mpr                 ⟨𝒞               _, hwL⟩, hgj, .refl⟩
          · push Not at hwL
            obtain ⟨c, hDwc⟩ := hwL
            have hc_in : ∃ jc : Fin m, jc ≤ k ∧ g jc = some c := by
              by_contra hno; push Not at hno
              have hjlt : j < k := lt_of_le_of_ne hjk (fun heq => by
                have hgk : g k = none := (𝒜.mp                 hk).2
                rw [heq, hgk] at hgj; cases hgj)
              have hle := haF_max k hk j hjlt ⟨w, hgj, c, hDwc, hno⟩
              exact not_lt_of_ge hle hℓj
            obtain ⟨jc, hjck, hgjc⟩ := hc_in
            have hj_lt_jc : j < jc := by
              rcases hpar jc c hgjc with hcr | ⟨i1, _, hi1jc, p1, hgi1, hDp1c, _⟩
              · exact absurd hDwc ((hroot c).mpr hcr w)
              · have hp_eq : p1 = w := hInDeg c p1 w hDp1c hDwc
                subst hp_eq
                have hi1_eq : i1 = j := hinj i1 j p1 hgi1 hgj
                exact hi1_eq ▸ hi1jc
            obtain ⟨jL, hℓjL, hjLk, wL, hwLL, hgjL, hpath⟩ := ih jc c
              (fun u => by have := hrank w c hDwc; have := hmax u; omega)
              (lt_trans hℓj hj_lt_jc) hjck hgjc
            exact ⟨jL, hℓjL, hjLk, wL, hwLL, hgjL, .head hDwc hpath⟩
      have hex_max_rank : ∃ M : ℕ, ∀ u : W, rank u ≤ M := by
        obtain ⟨u, _, humax⟩ := 𝒿                       (𝒢           : Finset W) rank ⟨r, 𝒞               _⟩
        exact ⟨rank u, fun v => humax v (𝒞               _)⟩
      obtain ⟨M, hM⟩ := hex_max_rank
      have hNp_map : ∀ j : Fin m, j ∈ Np →
          ∃ jL : Fin m, jL ∈ Lhit.filter (fun x : Fin m => ℓ < x ∧ x ≤ k) ∧
            ∃ w wL : W, g j = some w ∧ g jL = some wL ∧ Relation.ReflTransGen D.Adj w wL := by
        intro j hj
        have hj' := 𝒜.mp                 hj
        obtain ⟨w, hgjw, _⟩ := hActive_cov ℓ k a0 (haF_lt k hk) hgℓ hact0 j hj'.2.1 hj'.2.2.1 hj'.2.2.2
        obtain ⟨jL, hℓjL, hjLk, wL, hwLL, hgjL, hpath⟩ :=
          hreach_leaf M j w (fun u => by have := hM u; omega) hj'.2.1 hj'.2.2.1 hgjw
        exact ⟨jL, 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒞               _, wL, hwLL, hgjL⟩,
          hℓjL, hjLk⟩, w, wL, hgjw, hgjL, hpath⟩
      choose phiL hphiL_mem hphiL_rel using hNp_map
      have hNp_le_L : Np.card ≤ (Lhit.filter (fun j : Fin m => ℓ < j ∧ j ≤ k)).card := by
        refine 𝓏                            (fun j => if hj : j ∈ Np then phiL j hj else j) ?_ ?_
        · intro j hj
          have hj' : j ∈ Np := hj
          dsimp only; rw [dif_pos hj']
          exact 𝓚.mpr              (hphiL_mem j hj')
        · intro j1 hj1 j2 hj2 hEq
          have hj1' : j1 ∈ Np := hj1
          have hj2' : j2 ∈ Np := hj2
          dsimp only at hEq; rw [dif_pos hj1', dif_pos hj2'] at hEq
          obtain ⟨w1, wL1, hgw1, hgwL1, hp1⟩ := hphiL_rel j1 hj1'
          obtain ⟨w2, wL2, hgw2, hgwL2, hp2⟩ := hphiL_rel j2 hj2'
          rw [hEq] at hgwL1
          have hwL_eq : wL1 = wL2 := 𝒴               (hgwL1.symm.trans hgwL2)
          subst hwL_eq
          have hno_anc : ∀ (ja jb : Fin m) (hja : ja ∈ Np) (hjb : jb ∈ Np) (wa wb : W),
              g ja = some wa → g jb = some wb → wa ≠ wb → ¬ Relation.ReflTransGen D.Adj wa wb := by
            intro ja jb hja hjb wa wb hgwa hgwb hne hpath
            have hjb' := 𝒜.mp                 hjb
            obtain ⟨wb', hgwb', hpar_b⟩ :=
              hActive_cov ℓ k a0 (haF_lt k hk) hgℓ hact0 jb hjb'.2.1 hjb'.2.2.1 hjb'.2.2.2
            have hwb_eq : wb' = wb := 𝒴               (hgwb'.symm.trans hgwb)
            subst hwb_eq
            cases hpath with
            | refl => exact hne rfl
            | tail hwa_u hu_wb =>
              rename_i u
              rcases hpar_b with hwbr | ⟨i', hi'ℓ, _, p', hgi', hDp'⟩
              · exact ((hroot wb').mpr hwbr) u hu_wb
              · have hp'_eq : p' = u := hInDeg wb' p' u hDp' hu_wb
                subst hp'_eq
                have hanc_le : ∀ (x y : W), Relation.ReflTransGen D.Adj x y →
                    ∀ (ix iy : Fin m), g ix = some x → g iy = some y → ix ≤ iy := by
                  intro x y hxy
                  induction hxy with
                  | refl => intro ix iy hx hy; exact (hinj ix iy x hx hy).le
                  | @tail z1 z2 _ hstep ihxy =>
                    intro ix iz2 hx hz2
                    rcases hpar iz2 z2 hz2 with hz2r | ⟨iz1, _, hlt12, pz, hgiz1, hDpz, _⟩
                    · exact absurd hstep ((hroot z2).mpr hz2r z1)
                    · have hpz : pz = z1 := hInDeg z2 pz z1 hDpz hstep
                      subst hpz
                      exact le_trans (ihxy ix iz1 hx hgiz1) hlt12.le
                have hja_le : ja ≤ i' := hanc_le wa p' hwa_u ja i' hgwa hgi'
                have hja_gt : ℓ < ja := (𝒜.mp                 hja).2.1
                exact not_lt_of_ge (le_trans hja_le hi'ℓ) hja_gt
          rcases branching_ancestors_comparable hInDeg hp1 hp2 with h12 | h21
          · by_cases hw12 : w1 = w2
            · exact hinj j1 j2 w1 hgw1 (hw12 ▸ hgw2)
            · exact absurd h12 (hno_anc j1 j2 hj1' hj2' w1 w2 hgw1 hgw2 hw12)
          · by_cases hw21 : w2 = w1
            · exact hinj j1 j2 w1 hgw1 (hw21.symm ▸ hgw2)
            · exact absurd h21 (hno_anc j2 j1 hj2' hj1' w2 w1 hgw2 hgw1 hw21)
      have hF_le_Nm := 𝒲                   hF_sub
      change (F.filter (fun j : Fin m => ℓ < j ∧ j ≤ k)).card ≤
        (Lhit.filter (fun j : Fin m => ℓ < j ∧ j ≤ k)).card
      omega
    have hF_le_Lhit : ∀ (b : ℕ),
        (F.filter (fun j : Fin m => j.val < b)).card ≤
        (Lhit.filter (fun j : Fin m => j.val < b)).card := by
      intro b
      induction b using 𝓥                       with
      | h b ih =>
        by_cases hne : (F.filter (fun j : Fin m => j.val < b)).Nonempty
        · let k := (F.filter (fun j : Fin m => j.val < b)).max' hne
          have hk_mem := 𝒜.mp                 (𝓬               _ hne)
          have hkF : k ∈ F := hk_mem.1
          have hkb : k.val < b := hk_mem.2
          let ℓ := aF k hkF
          have hℓk : ℓ < k := haF_lt k hkF
          have hih := ih (ℓ.val + 1) (by have : ℓ.val < k.val := hℓk; omega)
          have hIb := hI_bound k hkF
          have hF_split : F.filter (fun j : Fin m => j.val < b) ⊆
              F.filter (fun j : Fin m => j.val < ℓ.val + 1) ∪
              F.filter (fun j : Fin m => ℓ < j ∧ j ≤ k) := by
            intro j hj
            have hj' := 𝒜.mp                 hj
            have hjk : j ≤ k := 𝓭              _ j hj
            by_cases hjℓ : j.val < ℓ.val + 1
            · exact 𝒰                     _ (𝒜.mpr                 ⟨hj'.1, hjℓ⟩)
            · exact 𝒽                      _ (𝒜.mpr                 ⟨hj'.1, by change ℓ.val < j.val; omega, hjk⟩)
          have hL_sub : Lhit.filter (fun j : Fin m => j.val < ℓ.val + 1) ∪
              Lhit.filter (fun j : Fin m => ℓ < j ∧ j ≤ k) ⊆
              Lhit.filter (fun j : Fin m => j.val < b) := by
            intro j hj
            rcases 𝒳.mp                hj with h1 | h2
            · have h1' := 𝒜.mp                 h1
              have : ℓ.val < k.val := hℓk
              exact 𝒜.mpr                 ⟨h1'.1, by omega⟩
            · have h2' := 𝒜.mp                 h2
              have : j.val ≤ k.val := h2'.2.2
              exact 𝒜.mpr                 ⟨h2'.1, by omega⟩
          have hL_disj : Disjoint (Lhit.filter (fun j : Fin m => j.val < ℓ.val + 1))
              (Lhit.filter (fun j : Fin m => ℓ < j ∧ j ≤ k)) :=
            𝒪.mpr                    (fun j h1 h2 => by
              have h1' := (𝒜.mp                 h1).2
              have h2' : ℓ.val < j.val := (𝒜.mp                 h2).2.1
              omega)
          have h1 := 𝒲                   hF_split
          have h2 := 𝓇                    (F.filter (fun j : Fin m => j.val < ℓ.val + 1))
            (F.filter (fun j : Fin m => ℓ < j ∧ j ≤ k))
          have h3 := 𝒲                   hL_sub
          rw [𝒾                             hL_disj] at h3
          change (F.filter (fun j : Fin m => ℓ < j ∧ j ≤ k)).card ≤
            (Lhit.filter (fun j : Fin m => ℓ < j ∧ j ≤ k)).card at hIb
          omega
        · rw [𝓺.mp                                hne, 𝔄                ]; exact 𝓰           _
    have hF_all := hF_le_Lhit m
    have hF_eq : F.filter (fun j : Fin m => j.val < m) = F := by
      ext j; simp only [𝒜                , and_iff_left_iff_imp]; intro _; exact j.isLt
    have hL_eq : Lhit.filter (fun j : Fin m => j.val < m) = Lhit := by
      ext j; simp only [𝒜                , and_iff_left_iff_imp]; intro _; exact j.isLt
    rw [hF_eq, hL_eq] at hF_all
    obtain ⟨u0, hu0⟩ := hnot_all
    have hHit_lt : Hit.card + 1 ≤ 𝒦            W := by
      have hle : Hit.card ≤ (𝒢.erase           u0).card := by
        refine 𝓏                            (fun j => (g j).getD u0) ?_ ?_
        · intro j hj
          dsimp only
          have hsome := (𝒜.mp                 hj).2
          cases hgj : g j with
          | none => simp [hgj] at hsome
          | some w =>
            dsimp only [Option.getD]
            exact 𝓚.mpr              (𝒩.mpr                ⟨fun heq => hu0 j (heq ▸ hgj), 𝒞               _⟩)
        · intro j1 hj1 j2 hj2 hEq
          dsimp only at hEq
          have hs1 := (𝒜.mp                 hj1).2
          have hs2 := (𝒜.mp                 hj2).2
          cases hgj1 : g j1 with
          | none => simp [hgj1] at hs1
          | some w1 =>
            cases hgj2 : g j2 with
            | none => simp [hgj2] at hs2
            | some w2 =>
              simp only [hgj1, hgj2, Option.getD_some] at hEq
              exact hinj j1 j2 w1 hgj1 (hEq.symm ▸ hgj2)
      rw [𝒬                        (𝒞               u0), 𝓅               ] at hle
      omega
    have hHit_F : Hit.card + F.card = m := by
      have h := card_filter_add_card_filter_not_eq (𝒢           : Finset (Fin m)) (fun j => (g j).isSome)
      have heq : (𝒢           : Finset (Fin m)).filter (fun j => ¬ (g j).isSome) = F := by
        ext j; simp only [F, 𝒜                , 𝒞              , true_and, Option.not_isSome_iff_eq_none]
      rw [heq, 𝓅               , 𝓌               ] at h; exact h
    change 𝒦            W + Lout.card ≤ m + 1 at hm
    omega
  choose f hf using hall_emb
  refine ⟨f, fun u v h => 𝒴               ((hf u).symm.trans (h ▸ hf v)), ?_, ?_, ?_⟩
  · intro _; exact hinj (f r) ⟨0, hm_pos⟩ r (hf r) hroot0
  · intro u v hDuv
    rcases hpar (f v) v (hf v) with hvr | ⟨i, _, _, p, hgi, hDpv, hGiv⟩
    · exact absurd hDuv ((hroot v).mpr hvr u)
    · have hpu : p = u := hInDeg v p u hDpv hDuv
      subst hpu
      have hif : i = f p := hinj i (f p) p hgi (hf p)
      exact hif ▸ hGiv
  · intro a
    rcases hproc (f a) (f a).isLt a (hf a) with ⟨S, hSc, _, hS_or, _⟩ | ⟨⟨c, _, hc_un⟩, _⟩
    · refine ⟨S, hSc, fun c hc => ?_⟩
      exact hinj (f c) _ c (hf c) (hS_or c hc)
    · exact absurd (hf c) (hc_un (f c))

-- ============================================================================
-- STAGE 2A: Tree Parent Uniqueness, Finset Partition, and Dross-Havet Lemma 15
-- ============================================================================

lemma tree_exists_unique_parent {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (r w : W) (hwr : w ≠ r) :
    ∃! p : W, T.Adj p w ∧ T.dist r p < T.dist r w := by
  classical
  have hex : ∃ p : W, T.Adj p w ∧ T.dist r p < T.dist r w := by
    obtain ⟨pwalk, _, hp_len⟩ := (hT.connected r w).exists_path_of_dist
    have hpos : 0 < T.dist r w := by
      by_contra h0
      have hdist0 : T.dist r w = 0 := by omega
      have hrw : r = w := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hdist0).resolve_right
        (not_not.mpr (hT.connected r w))
      exact hwr hrw.symm
    have hrev_len : pwalk.reverse.length = T.dist r w := by simpa using hp_len
    generalize hq : pwalk.reverse = q at hrev_len
    cases q with
    | nil => simp only [SimpleGraph.dist_self] at hpos; omega
    | @cons _ p _ hTwp q' =>
      have hTpw : T.Adj p w := hTwp.symm
      have hqlen : q'.length + 1 = T.dist r w := by simp at hrev_len; omega
      have hle : T.dist r p ≤ q'.length := by
        have := SimpleGraph.dist_le q'.reverse; simpa using this
      exact ⟨p, hTpw, by omega⟩
  obtain ⟨p, hTpw, hdist_p⟩ := hex
  refine ⟨p, ⟨hTpw, hdist_p⟩, fun p' ⟨hTp'w, hdist_p'⟩ => ?_⟩
  -- Uniqueness: shortest path r ~> p extended by w equals shortest path r ~> p' extended by w!
  obtain ⟨q1, hq1p, hq1len⟩ := (hT.connected r p).exists_path_of_dist
  obtain ⟨q2, hq2p, hq2len⟩ := (hT.connected r p').exists_path_of_dist
  have hw_not_q1 : w ∉ q1.support := fun hw => by
    have hle : T.dist r w ≤ (q1.takeUntil w hw).length := SimpleGraph.dist_le _
    have hlt : (q1.takeUntil w hw).length ≤ q1.length := SimpleGraph.Walk.length_takeUntil_le_length q1 hw
    omega
  have hw_not_q2 : w ∉ q2.support := fun hw => by
    have hle : T.dist r w ≤ (q2.takeUntil w hw).length := SimpleGraph.dist_le _
    have hlt : (q2.takeUntil w hw).length ≤ q2.length := SimpleGraph.Walk.length_takeUntil_le_length q2 hw
    omega
  let w1 : T.Walk w r := SimpleGraph.Walk.cons hTpw.symm q1.reverse
  let w2 : T.Walk w r := SimpleGraph.Walk.cons hTp'w.symm q2.reverse
  have hw1p : w1.IsPath := SimpleGraph.Walk.IsPath.cons hq1p.reverse (by simpa using hw_not_q1)
  have hw2p : w2.IsPath := SimpleGraph.Walk.IsPath.cons hq2p.reverse (by simpa using hw_not_q2)
  have heq : w1 = w2 := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path w r).elim ⟨w1, hw1p⟩ ⟨w2, hw2p⟩)
  -- Second vertex of w1 is p, second vertex of w2 is p'!
  have hsnd := congrArg (fun q : T.Walk w r => q.support[1]?) heq
  simp only [w1, w2, SimpleGraph.Walk.support_cons, 𝓋                      ] at hsnd
  have h1 : q1.reverse.support[0]? = some p := by
    cases hq : q1.reverse <;> simp [SimpleGraph.Walk.support_nil, SimpleGraph.Walk.support_cons]
  have h2 : q2.reverse.support[0]? = some p' := by
    cases hq : q2.reverse <;> simp [SimpleGraph.Walk.support_nil, SimpleGraph.Walk.support_cons]
  rw [h1, h2] at hsnd
  exact (𝒴               hsnd).symm

lemma finset_partition_by_sizes {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (sz : ι → ℕ) :
    ∀ (S : Finset α), (∑ i ∈ I, sz i) = S.card →
      ∃ P : ι → Finset α,
        (∀ i ∈ I, P i ⊆ S) ∧
        (∀ i ∈ I, (P i).card = sz i) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j)) ∧
        (∀ x ∈ S, ∃ i ∈ I, x ∈ P i) := by
  classical
  induction I using 𝓾                with
  | empty =>
    intro S hS
    simp only [𝓫               ] at hS
    have hSe : S = ∅ := 𝔃.mp                   hS.symm
    exact ⟨fun _ => ∅, fun _ h => absurd h (𝓃                   _),
      fun _ h => absurd h (𝓃                   _),
      fun _ h => absurd h (𝓃                   _),
      fun x hx => absurd (hSe ▸ hx) (𝓃                   x)⟩
  | @insert a I' ha ih =>
    intro S hS
    rw [𝓸                 ha] at hS
    obtain ⟨Pa, hPasub, hPacard⟩ := 𝓙                            (by omega : sz a ≤ S.card)
    have hS'card : (∑ i ∈ I', sz i) = (S \ Pa).card := by
      rw [𝓑                , 𝓎.mpr                    hPasub]; omega
    obtain ⟨P', hP'sub, hP'card, hP'disj, hP'cov⟩ := ih (S \ Pa) hS'card
    let P : ι → Finset α := fun i => if i = a then Pa else P' i
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases 𝒷.mp                 hi with rfl | hi'
      · simp only [P, ↓reduceIte]; exact hPasub
      · have hne : i ≠ a := fun h => ha (h ▸ hi')
        simp only [P, hne, ↓reduceIte]
        exact fun x hx => (𝒻.mp                (hP'sub i hi' hx)).1
    · intro i hi
      rcases 𝒷.mp                 hi with rfl | hi'
      · simp only [P, ↓reduceIte]; exact hPacard
      · have hne : i ≠ a := fun h => ha (h ▸ hi')
        simp only [P, hne, ↓reduceIte]; exact hP'card i hi'
    · intro i hi j hj hij
      rcases 𝒷.mp                 hi with rfl | hi' <;>
      rcases 𝒷.mp                 hj with rfl | hj'
      · exact absurd rfl hij
      · have hne : j ≠ i := fun h => ha (h ▸ hj')
        simp only [P, ↓reduceIte, hne]
        exact 𝒪.mpr                    (fun x hxa hxj => (𝒻.mp                (hP'sub j hj' hxj)).2 hxa)
      · have hne : i ≠ j := fun h => ha (h ▸ hi')
        simp only [P, ↓reduceIte, hne]
        exact 𝓣.mpr                     (fun x hxa hxi => (𝒻.mp                (hP'sub i hi' hxi)).2 hxa)
      · have hni : i ≠ a := fun h => ha (h ▸ hi')
        have hnj : j ≠ a := fun h => ha (h ▸ hj')
        simp only [P, hni, hnj, ↓reduceIte]
        exact hP'disj i hi' j hj' hij
    · intro x hx
      by_cases hxa : x ∈ Pa
      · exact ⟨a, 𝓢                      a I', by simp only [P, ↓reduceIte]; exact hxa⟩
      · obtain ⟨i, hi', hxi⟩ := hP'cov x (𝒻.mpr                ⟨hx, hxa⟩)
        have hni : i ≠ a := fun h => ha (h ▸ hi')
        exact ⟨i, 𝓜                        hi', by simp only [P, hni, ↓reduceIte]; exact hxi⟩

lemma exists_step_of_reflTransGen_step {α : Type*} {R : α → α → Prop} {a b c : α}
    (hab : R a b) (hbc : Relation.ReflTransGen R b c) : ∃ x, R x c := by
  induction hbc with
  | refl => exact ⟨a, hab⟩
  | tail _ hlast _ => exact ⟨_, hlast⟩

section Stage2
open Classical

-- Core structural lemma for downward forest of an oriented tree (T, D) rooted at r!
lemma down_forest_structure {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {D : Digraph W} [DecidableRel D.Adj]
    (hO : D.IsOrientation T) (r : W) :
    let DownAdj : W → W → Prop := fun x y => D.Adj x y ∧ T.dist r y < T.dist r x
    let DownRoots : Finset W := 𝒢.filter           (fun c : W =>
      (∃ x : W, DownAdj x c) ∧ (∀ p : W, ¬ DownAdj c p))
    let compDown : W → Finset W := fun c =>
      𝒢.filter           (fun w : W => Relation.ReflTransGen DownAdj w c)
    -- (1) Unique DownAdj out-neighbor (must be tree parent)
    (∀ x y1 y2 : W, DownAdj x y1 → DownAdj x y2 → y1 = y2) ∧
    -- (2) ReflTransGen DownAdj decreases dist
    (∀ x y : W, Relation.ReflTransGen DownAdj x y → T.dist r y ≤ T.dist r x ∧ (T.dist r y = T.dist r x → x = y)) ∧
    -- (3) Every vertex w reaches a unique maximal vertex topDown w (with no outgoing DownAdj)
    (∀ w : W, ∃! c : W, Relation.ReflTransGen DownAdj w c ∧ ∀ p : W, ¬ DownAdj c p) ∧
    -- (4) Distinct DownRoots have disjoint compDowns
    (∀ c1 ∈ DownRoots, ∀ c2 ∈ DownRoots, c1 ≠ c2 → Disjoint (compDown c1) (compDown c2)) ∧
    -- (5) Inside compDown c, every arc of D is a DownAdj arc!
    (∀ c ∈ DownRoots, ∀ x ∈ compDown c, ∀ y ∈ compDown c, D.Adj x y → DownAdj x y) := by
  intro DownAdj DownRoots compDown
  have huniq_down : ∀ x y1 y2 : W, DownAdj x y1 → DownAdj x y2 → y1 = y2 := by
    intro x y1 y2 h1 h2
    have hxr : x ≠ r := fun h => by subst h; have := h1.2; simp only [SimpleGraph.dist_self] at this; omega
    obtain ⟨p, _, hpu⟩ := tree_exists_unique_parent hT r x hxr
    exact (hpu y1 ⟨(hO.1 x y1 h1.1).symm, h1.2⟩).trans (hpu y2 ⟨(hO.1 x y2 h2.1).symm, h2.2⟩).symm
  have hdist_le : ∀ x y : W, Relation.ReflTransGen DownAdj x y →
      T.dist r y ≤ T.dist r x ∧ (T.dist r y = T.dist r x → x = y) := by
    intro x y hxy
    induction hxy with
    | refl => exact ⟨le_refl _, fun _ => rfl⟩
    | @tail b c hxb hbc ih =>
      have hlt : T.dist r c < T.dist r b := hbc.2
      exact ⟨by omega, fun heq => by omega⟩
  have htop : ∀ w : W, ∃! c : W, Relation.ReflTransGen DownAdj w c ∧ ∀ p : W, ¬ DownAdj c p := by
    intro w
    have hex : ∀ d : ℕ, ∀ x : W, T.dist r x = d →
        ∃ c : W, Relation.ReflTransGen DownAdj x c ∧ ∀ p : W, ¬ DownAdj c p := by
      intro d
      induction d using 𝓥                       with
      | h d ih =>
        intro x hxd
        by_cases hstep : ∃ p : W, DownAdj x p
        · obtain ⟨p, hxp⟩ := hstep
          obtain ⟨c, hpc, hcn⟩ := ih (T.dist r p) (by omega) p rfl
          exact ⟨c, .head hxp hpc, hcn⟩
        · push Not at hstep
          exact ⟨x, .refl, hstep⟩
    obtain ⟨c, hwc, hcn⟩ := hex (T.dist r w) w rfl
    refine ⟨c, ⟨hwc, hcn⟩, fun c' ⟨hwc', hc'n⟩ => ?_⟩
    -- Follow both paths from w: by huniq_down, one extends the other!
    have hcomp : ∀ (a b1 b2 : W), Relation.ReflTransGen DownAdj a b1 → Relation.ReflTransGen DownAdj a b2 →
        Relation.ReflTransGen DownAdj b1 b2 ∨ Relation.ReflTransGen DownAdj b2 b1 := by
      intro a b1 b2 h1 h2
      induction h1 using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl h2
      | @head x y hxy _ ih =>
        rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨x', hxx', hx'b2⟩
        · exact Or.inr (.head hxy ‹_›)
        · have hyx' : y = x' := huniq_down x y x' hxy hxx'
          subst hyx'
          exact ih hx'b2
    rcases hcomp w c c' hwc hwc' with h12 | h21
    · rcases Relation.ReflTransGen.cases_head h12 with rfl | ⟨_, hstep, _⟩
      · rfl
      · exact absurd hstep (hcn _)
    · rcases Relation.ReflTransGen.cases_head h21 with rfl | ⟨_, hstep, _⟩
      · rfl
      · exact absurd hstep (hc'n _)
  have hdisj : ∀ c1 ∈ DownRoots, ∀ c2 ∈ DownRoots, c1 ≠ c2 → Disjoint (compDown c1) (compDown c2) := by
    intro c1 hc1 c2 hc2 hne
    refine 𝒪.mpr                    (fun w hw1 hw2 => ?_)
    have h1 := (𝒜.mp                 hw1).2
    have h2 := (𝒜.mp                 hw2).2
    have hc1n := (𝒜.mp                 hc1).2.2
    have hc2n := (𝒜.mp                 hc2).2.2
    obtain ⟨c0, _, hc0u⟩ := htop w
    exact hne ((hc0u c1 ⟨h1, hc1n⟩).trans (hc0u c2 ⟨h2, hc2n⟩).symm)
  have hclosed : ∀ c ∈ DownRoots, ∀ x ∈ compDown c, ∀ y ∈ compDown c, D.Adj x y → DownAdj x y := by
    intro c _ x hx y hy hDxy
    have hTxy : T.Adj x y := hO.1 x y hDxy
    rcases hT.dist_eq_dist_add_one_of_adj r hTxy with h1 | h2
    · exact ⟨hDxy, by omega⟩
    · exfalso
      have hx_path : Relation.ReflTransGen DownAdj x c := (𝒜.mp                 hx).2
      have hy_path : Relation.ReflTransGen DownAdj y c := (𝒜.mp                 hy).2
      rcases Relation.ReflTransGen.cases_head hy_path with rfl | ⟨z, hyz, _⟩
      · have := (hdist_le x _ hx_path).1; omega
      · have hyr : y ≠ r := fun h => by subst h; simp only [SimpleGraph.dist_self] at h2; omega
        obtain ⟨p, _, hpu⟩ := tree_exists_unique_parent hT r y hyr
        have hz_eq : z = p := hpu z ⟨(hO.1 y z hyz.1).symm, hyz.2⟩
        have hx_eq : x = p := hpu x ⟨hTxy, by omega⟩
        rw [hx_eq, ← hz_eq] at hDxy
        exact not_adj_rev_of_isOrientation hO hyz.1 hDxy
  exact ⟨huniq_down, hdist_le, htop, hdisj, hclosed⟩

-- Dross-Havet (2021) Lemma 15 (lem:t_tree): If r has in-degree 0,
-- then D embeds in every tournament on m >= n + k - 1 + gamma_r^down vertices!
lemma dross_havet_rooted_source {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : 𝒦            W = n) {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T)
    (r : W) (hr_src : ∀ x : W, ¬ D.Adj x r)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament)
    (hm : n + (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card +
      (∑ c ∈ 𝒢.filter           (fun c : W =>
          (∃ x : W, D.Adj x c ∧ T.dist r c < T.dist r x) ∧
          (∀ p : W, ¬ (D.Adj c p ∧ T.dist r p < T.dist r c))),
        ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r y < T.dist r x) w c)).card +
         ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r y < T.dist r x) w c)).filter
           (fun w => ∀ x : W, ¬ (D.Adj x w ∧ T.dist r w < T.dist r x))).card - 2)) ≤
      𝒦            V + 1) :
    Embeds D G := by
  let DownAdj : W → W → Prop := fun x y => D.Adj x y ∧ T.dist r y < T.dist r x
  let UpAdj : W → W → Prop := fun x y => D.Adj x y ∧ T.dist r x < T.dist r y
  let DownRoots : Finset W := 𝒢.filter           (fun c : W =>
    (∃ x : W, DownAdj x c) ∧ (∀ p : W, ¬ DownAdj c p))
  let compDown : W → Finset W := fun c =>
    𝒢.filter           (fun w : W => Relation.ReflTransGen DownAdj w c)
  let inLeavesDown : W → Finset W := fun c =>
    (compDown c).filter (fun w => ∀ x : W, ¬ DownAdj x w)
  obtain ⟨huniq_down, hdist_le, htop, hdisj_comp, hclosed_comp⟩ := down_forest_structure hT hO r
  -- For every c ∈ DownRoots: c ≠ r, and c has a unique parent f_c with UpAdj f_c c!
  have hc_ne_r : ∀ c ∈ DownRoots, c ≠ r := by
    intro c hc hcr; subst hcr
    obtain ⟨x, hx⟩ := (𝒜.mp                 hc).2.1
    exact hr_src x hx.1
  have hup_uniq : ∀ v u1 u2 : W, UpAdj u1 v → UpAdj u2 v → u1 = u2 := by
    intro v u1 u2 h1 h2
    have hvr : v ≠ r := fun h => by subst h; have := h1.2; simp only [SimpleGraph.dist_self] at this; omega
    obtain ⟨p, _, hpu⟩ := tree_exists_unique_parent hT r v hvr
    exact (hpu u1 ⟨hO.1 u1 v h1.1, h1.2⟩).trans (hpu u2 ⟨hO.1 u2 v h2.1, h2.2⟩).symm
  have hc_up_par : ∀ c ∈ DownRoots, ∃! f : W, UpAdj f c := by
    intro c hc
    obtain ⟨f, ⟨hTfc, hdist_fc⟩, hfu⟩ := tree_exists_unique_parent hT r c (hc_ne_r c hc)
    have hDfc : D.Adj f c := by
      rcases adj_or_rev_of_isOrientation hO hTfc with h | h
      · exact h
      · exact absurd ⟨h, hdist_fc⟩ ((𝒜.mp                 hc).2.2 f)
    exact ⟨f, ⟨hDfc, hdist_fc⟩, fun f' hf' => hfu f' ⟨hO.1 f' c hf'.1, hf'.2⟩⟩
  -- For every c ∈ DownRoots: 2 <= (compDown c).card and 1 <= (inLeavesDown c).card <= (compDown c).card - 1!
  have hc_sizes : ∀ c ∈ DownRoots,
      2 ≤ (compDown c).card ∧ 1 ≤ (inLeavesDown c).card ∧ (inLeavesDown c).card < (compDown c).card := by
    intro c hc
    obtain ⟨x0, hx0⟩ := (𝒜.mp                 hc).2.1
    have hc_mem : c ∈ compDown c := 𝒜.mpr                 ⟨𝒞               _, .refl⟩
    have hx0_mem : x0 ∈ compDown c := 𝒜.mpr                 ⟨𝒞               _, .single hx0⟩
    have hx0_ne : x0 ≠ c := fun h => by subst h; exact lt_irrefl _ hx0.2
    have hcard_ge2 : 2 ≤ (compDown c).card := by
      have hsub : ({x0, c} : Finset W) ⊆ compDown c := by
        intro w hw; simp only [𝒷                , 𝒹                   ] at hw
        rcases hw with rfl | rfl <;> assumption
      have := 𝒲                   hsub; rw [𝓗                hx0_ne] at this; exact this
    obtain ⟨wmax, hwmax_mem, hwmax⟩ := 𝒿                       (compDown c) (T.dist r) ⟨c, hc_mem⟩
    have h1 : 1 ≤ (inLeavesDown c).card := by
      refine 𝒱.mpr                  ⟨wmax, 𝒜.mpr                 ⟨hwmax_mem, fun y hy => ?_⟩⟩
      have hy_mem : y ∈ compDown c :=
        𝒜.mpr                 ⟨𝒞               _, .head hy (𝒜.mp                 hwmax_mem).2⟩
      have := hwmax y hy_mem; have := hy.2; omega
    have hlt : (inLeavesDown c).card < (compDown c).card := by
      have hsub : inLeavesDown c ⊆ (compDown c).erase c := by
        intro w hw; have hw' := 𝒜.mp                 hw
        refine 𝒩.mpr                ⟨fun hwc => hw'.2 x0 (hwc ▸ hx0), hw'.1⟩
      have := 𝒲                   hsub
      rw [𝒬                        hc_mem] at this; omega
    exact ⟨hcard_ge2, h1, hlt⟩
  -- Build the equivalent out-arborescence W' = W ⊕ Σ (c : DownRoots), Fin ((inLeavesDown c).card - 1)!
  let W' := W ⊕ Σ (c : ↥DownRoots), Fin ((inLeavesDown c.1).card - 1)
  let inAnyComp : W → Prop := fun w => ∃ c ∈ DownRoots, w ∈ compDown c
  have hcomp_uniq : ∀ w c1 c2, c1 ∈ DownRoots → w ∈ compDown c1 → c2 ∈ DownRoots → w ∈ compDown c2 → c1 = c2 := by
    intro w c1 c2 hc1 hw1 hc2 hw2
    by_contra hne
    exact 𝒪.mp                    (hdisj_comp c1 hc1 c2 hc2 hne) hw1 hw2
  let D' : Digraph W' := ⟨fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v =>
        (¬ inAnyComp v ∧ UpAdj u v) ∨ (∃ c ∈ DownRoots, v ∈ compDown c ∧ UpAdj u c)
    | Sum.inl u, Sum.inr ⟨c, _⟩ => UpAdj u c.1
    | Sum.inr _, _ => False⟩
  -- Rank function on W'
  let rk' : W' → ℕ := fun a => match a with
    | Sum.inl w => T.dist r w
    | Sum.inr ⟨c, _⟩ => T.dist r c.1
  have hRank' : ∀ a b : W', D'.Adj a b → rk' a < rk' b := by
    intro a b hab
    cases a with
    | inr p => exact False.elim hab
    | inl u =>
      cases b with
      | inr p => exact hab.2
      | inl v =>
        rcases hab with ⟨_, huv⟩ | ⟨c, _, hvc, huc⟩
        · exact huv.2
        · have hle := (hdist_le v c (𝒜.mp                 hvc).2).1
          have hlt := huc.2; dsimp only [rk']; omega
  have hInDeg' : ∀ b a1 a2 : W', D'.Adj a1 b → D'.Adj a2 b → a1 = a2 := by
    intro b a1 a2 h1 h2
    cases a1 with
    | inr _ => exact False.elim h1
    | inl u1 =>
      cases a2 with
      | inr _ => exact False.elim h2
      | inl u2 =>
        congr 1
        cases b with
        | inr p => exact hup_uniq p.1.1 u1 u2 h1 h2
        | inl v =>
          rcases h1 with ⟨hno, huv1⟩ | ⟨c1, hc1, hvc1, huc1⟩ <;>
          rcases h2 with ⟨hno2, huv2⟩ | ⟨c2, hc2, hvc2, huc2⟩
          · exact hup_uniq v u1 u2 huv1 huv2
          · exact absurd ⟨c2, hc2, hvc2⟩ hno
          · exact absurd ⟨c1, hc1, hvc1⟩ hno2
          · have hc_eq := hcomp_uniq v c1 c2 hc1 hvc1 hc2 hvc2
            subst hc_eq; exact hup_uniq c1 u1 u2 huc1 huc2
  have hroot' : ∀ b : W', (∀ a : W', ¬ D'.Adj a b) ↔ b = Sum.inl r := by
    intro b
    constructor
    · intro hno
      cases b with
      | inr p =>
        obtain ⟨f, hfc, _⟩ := hc_up_par p.1.1 p.1.2
        exact absurd hfc (hno (Sum.inl f))
      | inl v =>
        by_contra hvr
        have hvr' : v ≠ r := fun h => hvr (congrArg Sum.inl h)
        by_cases hcomp : inAnyComp v
        · obtain ⟨c, hc, hvc⟩ := hcomp
          obtain ⟨f, hfc, _⟩ := hc_up_par c hc
          exact hno (Sum.inl f) (Or.inr ⟨c, hc, hvc, hfc⟩)
        · obtain ⟨p, ⟨hTpv, hdist_pv⟩, _⟩ := tree_exists_unique_parent hT r v hvr'
          rcases adj_or_rev_of_isOrientation hO hTpv with hDpv | hDvp
          · exact hno (Sum.inl p) (Or.inl ⟨hcomp, hDpv, hdist_pv⟩)
          · -- DownAdj v p implies v belongs to compDown (topDown v) where topDown v ∈ DownRoots!
            obtain ⟨c, ⟨hvc, hcn⟩, _⟩ := htop v
            have hc_has_in : ∃ x : W, DownAdj x c := by
              cases hvc using Relation.ReflTransGen.head_induction_on with
              | refl => exact absurd ⟨hDvp, hdist_pv⟩ (hcn p)
              | head hstep hrest => exact exists_step_of_reflTransGen_step hstep hrest
            have hcDR : c ∈ DownRoots := 𝒜.mpr                 ⟨𝒞               _, hc_has_in, hcn⟩
            exact hcomp ⟨c, hcDR, 𝒜.mpr                 ⟨𝒞               _, hvc⟩⟩
    · rintro rfl a ha
      cases a with
      | inr _ => exact ha
      | inl u =>
        rcases ha with ⟨_, hur⟩ | ⟨c, hc, hrc, _⟩
        · exact hr_src u hur.1
        · have hle := (hdist_le r c (𝒜.mp                 hrc).2)
          have hrr0 : T.dist r r = 0 := SimpleGraph.dist_self
          have hcr : c = r := (hle.2 (by have := hle.1; omega)).symm
          exact hc_ne_r c hc hcr
  -- Cardinality bound: Fintype.card W' + |OutLeaves(D')| <= n + k + gammaDown <= Fintype.card V + 1!
  have hcardW' : 𝒦            W' = n + ∑ c ∈ DownRoots, ((inLeavesDown c).card - 1) := by
    rw [𝓱               , hW, 𝓨                 ]
    simp only [𝓌               ]
    rw [← 𝓩                   DownRoots]
  have hleavesD' : (𝒢.filter           (fun a : W' => ∀ b : W', ¬ D'.Adj a b)).card ≤
      (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card +
      (∑ c ∈ DownRoots, ((compDown c).card - (inLeavesDown c).card)) +
      (∑ c ∈ DownRoots, ((inLeavesDown c).card - 1)) := by
    let LeavesW := 𝒢.filter           (fun w : W =>
      (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
    let NonLeafDown := DownRoots.biUnion (fun c => compDown c \ inLeavesDown c)
    let Dummies : Finset W' := 𝒢.filter           (fun a : W' => match a with | Sum.inl _ => False | Sum.inr _ => True)
    have hsub : 𝒢.filter           (fun a : W' => ∀ b : W', ¬ D'.Adj a b) ⊆
        (LeavesW.image Sum.inl ∪ NonLeafDown.image Sum.inl) ∪ Dummies := by
      intro a ha
      have hno := (𝒜.mp                 ha).2
      cases a with
      | inr p =>
        exact 𝒽                      _ (𝒜.mpr                 ⟨𝒞               _, trivial⟩)
      | inl u =>
        refine 𝒰                     _ ?_
        by_cases huL : u ∈ LeavesW
        · exact 𝒰                     _ (𝒯                       _ huL)
        · refine 𝒽                      _ (𝒯                       _ ?_)
          -- u has no upward outgoing arc!
          have hno_up : ∀ v : W, ¬ UpAdj u v := by
            intro v huv
            by_cases hvcomp : inAnyComp v
            · obtain ⟨c, hc, hvc⟩ := hvcomp
              -- Since UpAdj u v (T.dist r u < T.dist r v) and v ∈ compDown c, we MUST have v = c!
              have hvc_eq : v = c := by
                have hpath := (𝒜.mp                 hvc).2
                rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨z, hvz, _⟩
                · rfl
                · have hvr : v ≠ r := fun h => by subst h; have := huv.2; simp only [SimpleGraph.dist_self] at this; omega
                  obtain ⟨p, _, hpu⟩ := tree_exists_unique_parent hT r v hvr
                  have hu_eq : u = p := hpu u ⟨hO.1 u v huv.1, huv.2⟩
                  have hz_eq : z = p := hpu z ⟨(hO.1 v z hvz.1).symm, hvz.2⟩
                  exact absurd (hu_eq ▸ hz_eq ▸ hvz.1) (not_adj_rev_of_isOrientation hO huv.1)
              subst hvc_eq
              exact hno (Sum.inl v) (Or.inr ⟨v, hc, hvc, huv⟩)
            · exact hno (Sum.inl v) (Or.inl ⟨hvcomp, huv⟩)
          -- Since u ∉ LeavesW and n >= 2, u has degree >= 2 in T, hence has a child x in (T, r)!
          have hex_child : ∃ x : W, T.Adj u x ∧ T.dist r u < T.dist r x := by
            have hdeg_ge2 : 2 ≤ (𝒢.filter           (fun z : W => T.Adj u z)).card := by
              have hdeg_eq : (𝒢.filter           (fun z : W => D.Adj u z ∨ D.Adj z u)).card =
                  (𝒢.filter           (fun z : W => T.Adj u z)).card := by
                congr 1; ext z; simp only [𝒜                , 𝒞              , true_and]
                exact ⟨fun h => by rcases h with h1 | h2; exact hO.1 u z h1; exact (hO.1 z u h2).symm,
                  fun h => adj_or_rev_of_isOrientation hO h⟩
              have hne1 : (𝒢.filter           (fun z : W => T.Adj u z)).card ≠ 1 := fun h1 =>
                huL (𝒜.mpr                 ⟨𝒞               _, hdeg_eq.trans h1⟩)
              have hpos : 1 ≤ (𝒢.filter           (fun z : W => T.Adj u z)).card := by
                obtain ⟨v1, v2, hv12⟩ := 𝓒.mp                       (by omega : 1 < 𝒦            W)
                have hex_ne : ∃ v0 : W, v0 ≠ u := by
                  by_cases h1 : v1 = u; exact ⟨v2, fun h => hv12 (h1.trans h.symm)⟩; exact ⟨v1, h1⟩
                obtain ⟨v0, hv0⟩ := hex_ne
                obtain ⟨p⟩ := hT.connected u v0
                cases p with
                | nil => exact absurd rfl hv0
                | @cons _ w _ hadj _ => exact 𝒱.mpr                  ⟨w, 𝒜.mpr                 ⟨𝒞               _, hadj⟩⟩
              omega
            by_cases hur : u = r
            · subst hur
              obtain ⟨x, hx⟩ := 𝓉.mp               (by omega : 0 < (𝒢.filter           (fun z : W => T.Adj u z)).card)
              have hTux := (𝒜.mp                 hx).2
              refine ⟨x, hTux, ?_⟩
              have huu0 : T.dist u u = 0 := SimpleGraph.dist_self
              rcases hT.dist_eq_dist_add_one_of_adj u hTux with h1 | h2 <;> omega
            · obtain ⟨p, ⟨hTpu, hdist_pu⟩, hpu⟩ := tree_exists_unique_parent hT r u hur
              have hne : ((𝒢.filter           (fun z : W => T.Adj u z)).erase p).Nonempty := by
                refine 𝓉.mp               ?_
                have hp_mem : p ∈ 𝒢.filter           (fun z : W => T.Adj u z) :=
                  𝒜.mpr                 ⟨𝒞               _, hTpu.symm⟩
                rw [𝒬                        hp_mem]; omega
              obtain ⟨x, hx⟩ := hne
              have hxne : x ≠ p := (𝒩.mp                hx).1
              have hTux : T.Adj u x := (𝒜.mp                 (𝒩.mp                hx).2).2
              rcases hT.dist_eq_dist_add_one_of_adj r hTux with h1 | h2
              · exact absurd (hpu x ⟨hTux.symm, by omega⟩) hxne
              · exact ⟨x, hTux, by omega⟩
          obtain ⟨x, hTux, hdist_ux⟩ := hex_child
          have hDxu : DownAdj x u := by
            rcases adj_or_rev_of_isOrientation hO hTux with h | h
            · exact absurd ⟨h, hdist_ux⟩ (hno_up x)
            · exact ⟨h, hdist_ux⟩
          obtain ⟨c, ⟨huc, hcn⟩, _⟩ := htop u
          have hc_has : ∃ y : W, DownAdj y c := by
            cases huc using Relation.ReflTransGen.head_induction_on with
            | refl => exact ⟨x, hDxu⟩
            | head hstep hrest => exact exists_step_of_reflTransGen_step hstep hrest
          have hcDR : c ∈ DownRoots := 𝒜.mpr                 ⟨𝒞               _, hc_has, hcn⟩
          refine 𝒵.mpr                  ⟨c, hcDR, 𝒻.mpr                ⟨𝒜.mpr                 ⟨𝒞               _, huc⟩, ?_⟩⟩
          intro hu_inL; exact (𝒜.mp                 hu_inL).2 x hDxu
    have hDummies_card : Dummies.card = ∑ c ∈ DownRoots, ((inLeavesDown c).card - 1) := by
      have hbij : Dummies.card = 𝒦            (Σ (c : ↥DownRoots), Fin ((inLeavesDown c.1).card - 1)) := by
        refine 𝓘               (fun a ha => match a, ha with
          | Sum.inr p, _ => p
          | Sum.inl _, ha => False.elim (𝒜.mp                 ha).2) ?_ ?_ ?_
        · intro _ _; exact 𝒞               _
        · intro a1 ha1 a2 ha2 h
          cases a1 with
          | inl _ => exact False.elim (𝒜.mp                 ha1).2
          | inr p1 =>
            cases a2 with
            | inl _ => exact False.elim (𝒜.mp                 ha2).2
            | inr p2 => exact congrArg Sum.inr h
        · intro p _; exact ⟨Sum.inr p, 𝒜.mpr                 ⟨𝒞               _, trivial⟩, rfl⟩
      rw [hbij, 𝓨                 ]
      simp only [𝓌               ]
      rw [← 𝓩                   DownRoots]
    have hNLD_card : NonLeafDown.card ≤ ∑ c ∈ DownRoots, ((compDown c).card - (inLeavesDown c).card) := by
      calc NonLeafDown.card ≤ ∑ c ∈ DownRoots, (compDown c \ inLeavesDown c).card := 𝔅                     
        _ = ∑ c ∈ DownRoots, ((compDown c).card - (inLeavesDown c).card) := by
          refine 𝒸                rfl (fun c _ => ?_)
          rw [𝓑                , 𝓎.mpr                    (𝓀                    _ _)]
    have hc1 := 𝒲                   hsub
    have hc2 := 𝓇                    (LeavesW.image (Sum.inl : W → W') ∪ NonLeafDown.image (Sum.inl : W → W')) Dummies
    have hc3 := 𝓇                    (LeavesW.image (Sum.inl : W → W')) (NonLeafDown.image (Sum.inl : W → W'))
    have hc4 := 𝓧                    (f := (Sum.inl : W → W')) (s := LeavesW)
    have hc5 := 𝓧                    (f := (Sum.inl : W → W')) (s := NonLeafDown)
    change (𝒢.filter           (fun a : W' => ∀ b : W', ¬ D'.Adj a b)).card ≤
      LeavesW.card + (∑ c ∈ DownRoots, ((compDown c).card - (inLeavesDown c).card)) +
      (∑ c ∈ DownRoots, ((inLeavesDown c).card - 1))
    omega
  have hm' : 𝒦            W' + (𝒢.filter           (fun a : W' => ∀ b : W', ¬ D'.Adj a b)).card ≤
      𝒦            V + 1 := by
    have hsum_combine :
        (∑ c ∈ DownRoots, ((inLeavesDown c).card - 1)) +
        (∑ c ∈ DownRoots, ((compDown c).card - (inLeavesDown c).card)) +
        (∑ c ∈ DownRoots, ((inLeavesDown c).card - 1)) =
        ∑ c ∈ DownRoots, ((compDown c).card + (inLeavesDown c).card - 2) := by
      rw [← 𝓁                     , ← 𝓁                     ]
      refine 𝒸                rfl (fun c hc => ?_)
      have ⟨h1, h2, h3⟩ := hc_sizes c hc
      omega
    have hm_loc : n + (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card +
        (∑ c ∈ DownRoots, ((compDown c).card + (inLeavesDown c).card - 2)) ≤ 𝒦            V + 1 := hm
    omega
  -- Step 2: Construct the online sibling oracle!
  obtain ⟨σ, hR, _⟩ := exists_median_order G hG
  -- Helper: embed an in-arborescence compDown c into any subtournament T_c of size n_c + k_c - 1!
  have hembed_comp : ∀ (c : W) (hc : c ∈ DownRoots) (Tc : Finset (Fin (𝒦            V))),
      Tc.card = (compDown c).card + ((inLeavesDown c).card - 1) →
      ∃ fc : ↥(compDown c) → Fin (𝒦            V),
        𝓂                  fc ∧ (∀ x, fc x ∈ Tc) ∧
        (∀ x y : ↥(compDown c), D.Adj x.1 y.1 → G.Adj (σ (fc x)) (σ (fc y))) := by
    intro c hc Tc hTccard
    let DcRev : Digraph ↥(compDown c) := ⟨fun x y => DownAdj y.1 x.1⟩
    let GTcRev : Digraph ↥Tc := ⟨fun i j => G.Adj (σ j.1) (σ i.1)⟩
    have hGTcRev_tourn : GTcRev.IsTournament :=
      ⟨fun i => hG.1 (σ i.1), fun i j hij =>
        hG.2 (σ j.1) (σ i.1) (fun h => hij (Subtype.ext (σ.injective h.symm)))⟩
    obtain ⟨σc, hRc, _⟩ := exists_median_order GTcRev hGTcRev_tourn
    have hRank_c : ∃ rk : ↥(compDown c) → ℕ, ∀ x y, DcRev.Adj x y → rk x < rk y :=
      ⟨fun x => T.dist r x.1, fun x y h => h.2⟩
    have hInDeg_c : ∀ y x1 x2 : ↥(compDown c), DcRev.Adj x1 y → DcRev.Adj x2 y → x1 = x2 :=
      fun y x1 x2 h1 h2 => Subtype.ext (huniq_down y.1 x1.1 x2.1 h1 h2)
    have hc_mem : c ∈ compDown c := 𝒜.mpr                 ⟨𝒞               _, .refl⟩
    have hroot_c : ∀ x : ↥(compDown c), (∀ y : ↥(compDown c), ¬ DcRev.Adj y x) ↔ x = ⟨c, hc_mem⟩ := by
      intro x
      constructor
      · intro hno
        rcases x with ⟨x0, hx0⟩
        have hpath := (𝒜.mp                 hx0).2
        rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨z, hxz, hzc⟩
        · rfl
        · exact absurd hxz (hno ⟨z, 𝒜.mpr                 ⟨𝒞               _, hzc⟩⟩)
      · rintro rfl y hy
        exact (𝒜.mp                 hc).2.2 y.1 hy
    have hleaves_c : (𝒢.filter           (fun x : ↥(compDown c) => ∀ y : ↥(compDown c), ¬ DcRev.Adj x y)).card =
        (inLeavesDown c).card := by
      refine 𝓘               (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        refine 𝒜.mpr                 ⟨x.2, fun y hy => ?_⟩
        have hy_mem : y ∈ compDown c :=
          𝒜.mpr                 ⟨𝒞               _, .head hy (𝒜.mp                 x.2).2⟩
        exact (𝒜.mp                 hx).2 ⟨y, hy_mem⟩ hy
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro w hw
        have hw' := 𝒜.mp                 hw
        exact ⟨⟨w, hw'.1⟩, 𝒜.mpr                 ⟨𝒞               _, fun y hy => hw'.2 y.1 hy⟩, rfl⟩
    have hmc : 𝒦            ↥(compDown c) +
        (𝒢.filter           (fun x : ↥(compDown c) => ∀ y : ↥(compDown c), ¬ DcRev.Adj x y)).card ≤
        𝒦            ↥Tc + 1 := by
      rw [𝒶               , 𝒶               , hleaves_c, hTccard]
      have ⟨_, h2, _⟩ := hc_sizes c hc
      omega
    obtain ⟨fc0, hfc0_inj, _, hfc0_adj, _⟩ := online_greedy_out_arborescence DcRev hRank_c hInDeg_c
      ⟨c, hc_mem⟩ hroot_c GTcRev hRc hmc
      (fun _ S hS => 𝓆                     (by rw [𝒶               , 𝒶               , hS]))
    refine ⟨fun x => (σc (fc0 x)).1, fun x1 x2 h => hfc0_inj (σc.injective (Subtype.ext h)),
      fun x => (σc (fc0 x)).2, fun x y hDxy => ?_⟩
    exact hfc0_adj y x (hclosed_comp c hc x.1 x.2 y.1 y.2 hDxy)
  -- Build the oracle on every vertex a : W'!
  have horacle_ex : ∀ (a : W') (S : Finset (Fin (𝒦            V))),
      S.card = (𝒢.filter           (fun b : W' => D'.Adj a b)).card →
      ∃ e : ↥(𝒢.filter           (fun b : W' => D'.Adj a b)) ≃ ↥S,
        ∀ (u : W) (ha : a = Sum.inl u),
          ∀ (c : W) (hc : c ∈ DownRoots) (huc : UpAdj u c),
            ∀ (x y : W) (hx : x ∈ compDown c) (hy : y ∈ compDown c),
              D.Adj x y →
              G.Adj (σ (e ⟨Sum.inl x, by subst ha; exact 𝒜.mpr                 ⟨𝒞               _, Or.inr ⟨c, hc, hx, huc⟩⟩⟩).1)
                    (σ (e ⟨Sum.inl y, by subst ha; exact 𝒜.mpr                 ⟨𝒞               _, Or.inr ⟨c, hc, hy, huc⟩⟩⟩).1) := by
    intro a S hSc
    cases a with
    | inr p =>
      exact ⟨𝓆                     (by rw [𝒶               , 𝒶               , hSc]), fun _ h => by cases h⟩
    | inl u =>
      let Ch := 𝒢.filter           (fun b : W' => D'.Adj (Sum.inl u) b)
      let Att := DownRoots.filter (fun c => UpAdj u c)
      let Singles := 𝒢.filter           (fun v : W => ¬ inAnyComp v ∧ UpAdj u v)
      -- Index the partition pieces by Option ↥Att: none = Singles, some c = compDown c ∪ dummies c!
      let piece : Option ↥Att → Finset W' := fun o =>
        match o with
        | none => Singles.image Sum.inl
        | some ⟨c, hc⟩ =>
          (compDown c).image Sum.inl ∪
          (𝒢           : Finset (Fin ((inLeavesDown c).card - 1))).image
            (fun j => Sum.inr ⟨⟨c, (𝒜.mp                 hc).1⟩, j⟩)
      have hpiece_disj : ∀ o1 o2 : Option ↥Att, o1 ≠ o2 → Disjoint (piece o1) (piece o2) := by
        intro o1 o2 hne
        cases o1 with
        | none =>
          cases o2 with
          | none => exact absurd rfl hne
          | some c2 =>
            refine 𝒪.mpr                    (fun b hb1 hb2 => ?_)
            obtain ⟨v, hv, rfl⟩ := 𝒥.mp                hb1
            rcases 𝒳.mp                hb2 with hb2l | hb2r
            · obtain ⟨w, hw, hEq⟩ := 𝒥.mp                hb2l
              have hwv : w = v := Sum.inl.inj hEq
              exact (𝒜.mp                 hv).2.1 ⟨c2.1, (𝒜.mp                 c2.2).1, hwv ▸ hw⟩
            · obtain ⟨_, _, hEq⟩ := 𝒥.mp                hb2r; cases hEq
        | some c1 =>
          cases o2 with
          | none =>
            refine 𝓣.mpr                     (fun b hb2 hb1 => ?_)
            obtain ⟨v, hv, rfl⟩ := 𝒥.mp                hb2
            rcases 𝒳.mp                hb1 with hb1l | hb1r
            · obtain ⟨w, hw, hEq⟩ := 𝒥.mp                hb1l
              have hwv : w = v := Sum.inl.inj hEq
              exact (𝒜.mp                 hv).2.1 ⟨c1.1, (𝒜.mp                 c1.2).1, hwv ▸ hw⟩
            · obtain ⟨_, _, hEq⟩ := 𝒥.mp                hb1r; cases hEq
          | some c2 =>
            have hc12 : c1.1 ≠ c2.1 := fun h => hne (congrArg some (Subtype.ext h))
            refine 𝒪.mpr                    (fun b hb1 hb2 => ?_)
            rcases 𝒳.mp                hb1 with hb1l | hb1r <;>
            rcases 𝒳.mp                hb2 with hb2l | hb2r
            · obtain ⟨w1, hw1, rfl⟩ := 𝒥.mp                hb1l
              obtain ⟨w2, hw2, hEq⟩ := 𝒥.mp                hb2l
              have hw : w2 = w1 := Sum.inl.inj hEq
              exact 𝒪.mp                   
                (hdisj_comp c1.1 (𝒜.mp                 c1.2).1 c2.1 (𝒜.mp                 c2.2).1 hc12)
                hw1 (hw ▸ hw2)
            · obtain ⟨_, _, rfl⟩ := 𝒥.mp                hb1l
              obtain ⟨_, _, hEq⟩ := 𝒥.mp                hb2r; cases hEq
            · obtain ⟨_, _, rfl⟩ := 𝒥.mp                hb1r
              obtain ⟨_, _, hEq⟩ := 𝒥.mp                hb2l; cases hEq
            · obtain ⟨j1, _, rfl⟩ := 𝒥.mp                hb1r
              obtain ⟨j2, _, hEq⟩ := 𝒥.mp                hb2r
              have hsig := Sum.inr.inj hEq
              exact hc12 (congrArg (fun p : Σ c : ↥DownRoots, Fin ((inLeavesDown c.1).card - 1) => p.1.1) hsig).symm
      have hCh_eq : Ch = 𝒢.biUnion           piece := by
        ext b
        simp only [Ch, 𝒜                , 𝒞              , true_and, 𝒵                 ]
        cases b with
        | inl v =>
          constructor
          · intro h
            rcases h with ⟨hno, huv⟩ | ⟨c, hc, hvc, huc⟩
            · exact ⟨none, 𝒯                       _ (𝒜.mpr                 ⟨𝒞               _, hno, huv⟩)⟩
            · exact ⟨some ⟨c, 𝒜.mpr                 ⟨hc, huc⟩⟩,
                𝒰                     _ (𝒯                       _ hvc)⟩
          · rintro ⟨o, ho⟩
            cases o with
            | none =>
              obtain ⟨w, hw, hEq⟩ := 𝒥.mp                ho
              have hvw : w = v := Sum.inl.inj hEq
              subst hvw; exact Or.inl (𝒜.mp                 hw).2
            | some c =>
              rcases 𝒳.mp                ho with hol | hor
              · obtain ⟨w, hw, hEq⟩ := 𝒥.mp                hol
                have hvw : w = v := Sum.inl.inj hEq
                subst hvw
                exact Or.inr ⟨c.1, (𝒜.mp                 c.2).1, hw, (𝒜.mp                 c.2).2⟩
              · obtain ⟨_, _, hEq⟩ := 𝒥.mp                hor; cases hEq
        | inr p =>
          constructor
          · intro hup
            refine ⟨some ⟨p.1.1, 𝒜.mpr                 ⟨p.1.2, hup⟩⟩,
              𝒽                      _ (𝒥.mpr                ⟨p.2, 𝒞               _, rfl⟩)⟩
          · rintro ⟨o, ho⟩
            cases o with
            | none => obtain ⟨_, _, hEq⟩ := 𝒥.mp                ho; cases hEq
            | some c =>
              rcases 𝒳.mp                ho with hol | hor
              · obtain ⟨_, _, hEq⟩ := 𝒥.mp                hol; cases hEq
              · obtain ⟨j, _, hEq⟩ := 𝒥.mp                hor
                have hc_eq : c.1 = p.1.1 :=
                  congrArg (fun q : Σ c : ↥DownRoots, Fin ((inLeavesDown c.1).card - 1) => q.1.1) (Sum.inr.inj hEq)
                change UpAdj u p.1.1
                exact hc_eq ▸ (𝒜.mp                 c.2).2
      have hsum_sz : (∑ o : Option ↥Att, (piece o).card) = S.card := by
        rw [hSc, show (𝒢.filter           (fun b : W' => D'.Adj (Sum.inl u) b)).card = Ch.card from rfl,
          hCh_eq, 𝓈                   (fun o1 _ o2 _ h => hpiece_disj o1 o2 h)]
      obtain ⟨P, hPsub, hPcard, hPdisj, hPcov⟩ := finset_partition_by_sizes 𝒢           (fun o => (piece o).card) S hsum_sz
      -- For each piece o, construct a bijection piece o ≃ P o (using hembed_comp for o = some c)!
      have hpiece_bij : ∀ o : Option ↥Att,
          ∃ eo : ↥(piece o) ≃ ↥(P o),
            ∀ (c : ↥Att) (ho : o = some c),
              ∀ (x y : W) (hx : x ∈ compDown c.1) (hy : y ∈ compDown c.1), D.Adj x y →
                G.Adj (σ (eo ⟨Sum.inl x, by subst ho; exact 𝒰                     _ (𝒯                       _ hx)⟩).1)
                      (σ (eo ⟨Sum.inl y, by subst ho; exact 𝒰                     _ (𝒯                       _ hy)⟩).1) := by
        intro o
        cases o with
        | none =>
          exact ⟨𝓆                     (by rw [𝒶               , 𝒶               , hPcard none (𝒞               _)]), fun _ h => by cases h⟩
        | some c =>
          have hcDR : c.1 ∈ DownRoots := (𝒜.mp                 c.2).1
          have hpiece_card : (piece (some c)).card = (compDown c.1).card + ((inLeavesDown c.1).card - 1) := by
            dsimp only [piece]
            rw [𝒾                            , 𝓍                              _ (fun _ _ h => Sum.inl.inj h),
              𝓍                              _ (fun j1 j2 h => by
                have h1 := Sum.inr.inj h; exact eq_of_heq (Sigma.ext_iff.mp h1).2),
              𝓅               , 𝓌               ]
            refine 𝒪.mpr                    (fun b h1 h2 => ?_)
            obtain ⟨_, _, rfl⟩ := 𝒥.mp                h1
            obtain ⟨_, _, hEq⟩ := 𝒥.mp                h2; cases hEq
          have hPccard : (P (some c)).card = (compDown c.1).card + ((inLeavesDown c.1).card - 1) :=
            (hPcard (some c) (𝒞               _)).trans hpiece_card
          obtain ⟨fc, hfc_inj, hfc_mem, hfc_adj⟩ := hembed_comp c.1 hcDR (P (some c)) hPccard
          let imgc : Finset (Fin (𝒦            V)) := 𝒢.image           fc
          have himgc_sub : imgc ⊆ P (some c) := fun j hj => by
            obtain ⟨x, _, rfl⟩ := 𝒥.mp                hj; exact hfc_mem x
          have himgc_card : imgc.card = (compDown c.1).card := by
            rw [𝓍                              _ hfc_inj, 𝓅               , 𝒶               ]
          have hrem_card : (P (some c) \ imgc).card = (inLeavesDown c.1).card - 1 := by
            rw [𝓑                , 𝓎.mpr                    himgc_sub, hPccard, himgc_card]; omega
          let edum : Fin ((inLeavesDown c.1).card - 1) ≃ ↥(P (some c) \ imgc) :=
            𝓆                     (by rw [𝓌               , 𝒶               , hrem_card])
          let fwd : ↥(piece (some c)) → ↥(P (some c)) := fun b =>
            match b with
            | ⟨Sum.inl w, hm⟩ =>
              have hw : w ∈ compDown c.1 := by
                rcases 𝒳.mp                hm with hl | hr
                · obtain ⟨w', hw', hEq⟩ := 𝒥.mp                hl; exact Sum.inl.inj hEq ▸ hw'
                · obtain ⟨_, _, hEq⟩ := 𝒥.mp                hr; cases hEq
              ⟨fc ⟨w, hw⟩, hfc_mem ⟨w, hw⟩⟩
            | ⟨Sum.inr p, hm⟩ =>
              have hp : p.1.1 = c.1 := by
                rcases 𝒳.mp                hm with hl | hr
                · obtain ⟨_, _, hEq⟩ := 𝒥.mp                hl; cases hEq
                · obtain ⟨j, _, hEq⟩ := 𝒥.mp                hr
                  exact (congrArg (fun q : Σ c0 : ↥DownRoots, Fin ((inLeavesDown c0.1).card - 1) => q.1.1) (Sum.inr.inj hEq)).symm
              let j : Fin ((inLeavesDown c.1).card - 1) := hp ▸ p.2
              ⟨(edum j).1, (𝒻.mp                (edum j).2).1⟩
          have hfwd_inj : 𝓂                  fwd := by
            rintro ⟨w1 | p1, hm1⟩ ⟨w2 | p2, hm2⟩ hEq
            · dsimp only [fwd] at hEq
              have hw := hfc_inj (congrArg Subtype.val hEq)
              exact Subtype.ext (congrArg (fun z : ↥(compDown c.1) => Sum.inl z.1) hw)
            · exfalso
              dsimp only [fwd] at hEq
              have hw1 : w1 ∈ compDown c.1 := by
                rcases 𝒳.mp                hm1 with hl | hr
                · obtain ⟨w', hw', hE⟩ := 𝒥.mp                hl; exact Sum.inl.inj hE ▸ hw'
                · obtain ⟨_, _, hE⟩ := 𝒥.mp                hr; cases hE
              have hv := congrArg (fun z : ↥(P (some c)) => z.1) hEq
              dsimp only at hv
              have hm_img : fc ⟨w1, hw1⟩ ∈ imgc := 𝒯                       fc (𝒞               (⟨w1, hw1⟩ : ↥(compDown c.1)))
              rw [hv] at hm_img
              exact (𝒻.mp                (edum _).2).2 hm_img
            · exfalso
              dsimp only [fwd] at hEq
              have hw2 : w2 ∈ compDown c.1 := by
                rcases 𝒳.mp                hm2 with hl | hr
                · obtain ⟨w', hw', hE⟩ := 𝒥.mp                hl; exact Sum.inl.inj hE ▸ hw'
                · obtain ⟨_, _, hE⟩ := 𝒥.mp                hr; cases hE
              have hv := congrArg (fun z : ↥(P (some c)) => z.1) hEq
              dsimp only at hv
              have hm_img : fc ⟨w2, hw2⟩ ∈ imgc := 𝒯                       fc (𝒞               (⟨w2, hw2⟩ : ↥(compDown c.1)))
              rw [← hv] at hm_img
              exact (𝒻.mp                (edum _).2).2 hm_img
            · dsimp only [fwd] at hEq
              have hj := edum.injective (Subtype.ext (congrArg (fun z : ↥(P (some c)) => z.1) hEq))
              have hp1 : p1.1 = ⟨c.1, hcDR⟩ := by
                rcases 𝒳.mp                hm1 with hl | hr
                · obtain ⟨_, _, hE⟩ := 𝒥.mp                hl; cases hE
                · obtain ⟨_, _, hE⟩ := 𝒥.mp                hr
                  exact Subtype.ext (congrArg (fun q : Σ c0 : ↥DownRoots, Fin ((inLeavesDown c0.1).card - 1) => q.1.1) (Sum.inr.inj hE)).symm
              have hp2 : p2.1 = ⟨c.1, hcDR⟩ := by
                rcases 𝒳.mp                hm2 with hl | hr
                · obtain ⟨_, _, hE⟩ := 𝒥.mp                hl; cases hE
                · obtain ⟨_, _, hE⟩ := 𝒥.mp                hr
                  exact Subtype.ext (congrArg (fun q : Σ c0 : ↥DownRoots, Fin ((inLeavesDown c0.1).card - 1) => q.1.1) (Sum.inr.inj hE)).symm
              rcases p1 with ⟨c1', j1'⟩; rcases p2 with ⟨c2', j2'⟩
              dsimp only at hp1 hp2
              subst hp1; subst hp2
              have hj' : j1' = j2' := hj
              subst hj'
              rfl
          let eo : ↥(piece (some c)) ≃ ↥(P (some c)) :=
            Equiv.ofBijective fwd ((𝓓                                        fwd).mpr
              ⟨hfwd_inj, by rw [𝒶               , 𝒶               , hPcard (some c) (𝒞               _)]⟩)
          refine ⟨eo, fun c' hc' x y hx hy hDxy => ?_⟩
          have hc_eq : c = c' := 𝒴               hc'
          subst hc_eq
          exact hfc_adj ⟨x, hx⟩ ⟨y, hy⟩ hDxy
      choose eP heP_adj using hpiece_bij
      -- Assemble all eP into a single bijection Ch ≃ S!
      have hex_piece : ∀ b : ↥Ch, ∃! o : Option ↥Att, b.1 ∈ piece o := by
        intro b
        have hb : b.1 ∈ 𝒢.biUnion           piece := hCh_eq ▸ b.2
        obtain ⟨o, _, hbo⟩ := 𝒵.mp                  hb
        exact ⟨o, hbo, fun o' hbo' => by
          by_contra hne; exact 𝒪.mp                    (hpiece_disj o' o hne) hbo' hbo⟩
      choose pieceOf hpieceOf_mem hpieceOf_uniq using hex_piece
      let fwdAll : ↥Ch → ↥S := fun b =>
        ⟨(eP (pieceOf b) ⟨b.1, hpieceOf_mem b⟩).1,
          hPsub (pieceOf b) (𝒞               _) (eP (pieceOf b) ⟨b.1, hpieceOf_mem b⟩).2⟩
      have hfwdAll_inj : 𝓂                  fwdAll := by
        intro b1 b2 hEq
        have hv : (eP (pieceOf b1) ⟨b1.1, hpieceOf_mem b1⟩).1 =
            (eP (pieceOf b2) ⟨b2.1, hpieceOf_mem b2⟩).1 := congrArg Subtype.val hEq
        have ho_eq : pieceOf b1 = pieceOf b2 := by
          by_contra hne
          exact 𝒪.mp                    (hPdisj (pieceOf b1) (𝒞               _) (pieceOf b2) (𝒞               _) hne)
            (eP (pieceOf b1) ⟨b1.1, hpieceOf_mem b1⟩).2 (hv ▸ (eP (pieceOf b2) ⟨b2.1, hpieceOf_mem b2⟩).2)
        have hcast : ∀ (o1 o2 : Option ↥Att) (h : o1 = o2) (x : W') (hx : x ∈ piece o2),
            (eP o2 ⟨x, hx⟩).1 = (eP o1 ⟨x, h ▸ hx⟩).1 := by rintro o _ rfl _ _; rfl
        have hb_eq : (⟨b1.1, hpieceOf_mem b1⟩ : ↥(piece (pieceOf b1))) =
            ⟨b2.1, ho_eq ▸ hpieceOf_mem b2⟩ := by
          apply (eP (pieceOf b1)).injective
          apply Subtype.ext
          rw [hv, hcast (pieceOf b1) (pieceOf b2) ho_eq b2.1 (hpieceOf_mem b2)]
        exact Subtype.ext (congrArg (fun z : ↥(piece (pieceOf b1)) => z.1) hb_eq)
      let eAll : ↥Ch ≃ ↥S := Equiv.ofBijective fwdAll ((𝓓                                        fwdAll).mpr
        ⟨hfwdAll_inj, by rw [𝒶               , 𝒶               , hSc]⟩)
      refine ⟨eAll, fun u' hu' c hc huc x y hx hy hDxy => ?_⟩
      have hu_eq : u = u' := Sum.inl.inj hu'
      subst hu_eq
      let cAtt : ↥Att := ⟨c, 𝒜.mpr                 ⟨hc, huc⟩⟩
      let bx : ↥Ch := ⟨Sum.inl x, 𝒜.mpr                 ⟨𝒞               _, Or.inr ⟨c, hc, hx, huc⟩⟩⟩
      let by_ : ↥Ch := ⟨Sum.inl y, 𝒜.mpr                 ⟨𝒞               _, Or.inr ⟨c, hc, hy, huc⟩⟩⟩
      have hpx : pieceOf bx = some cAtt :=
        (hpieceOf_uniq bx (some cAtt) (𝒰                     _ (𝒯                       _ hx))).symm
      have hpy : pieceOf by_ = some cAtt :=
        (hpieceOf_uniq by_ (some cAtt) (𝒰                     _ (𝒯                       _ hy))).symm
      have heqx : (eAll bx).1 = (eP (some cAtt) ⟨Sum.inl x, 𝒰                     _ (𝒯                       _ hx)⟩).1 := by
        change (eP (pieceOf bx) ⟨bx.1, hpieceOf_mem bx⟩).1 = _
        generalize_proofs hp1; revert hp1; rw [hpx]; intro; rfl
      have heqy : (eAll by_).1 = (eP (some cAtt) ⟨Sum.inl y, 𝒰                     _ (𝒯                       _ hy)⟩).1 := by
        change (eP (pieceOf by_) ⟨by_.1, hpieceOf_mem by_⟩).1 = _
        generalize_proofs hp2; revert hp2; rw [hpy]; intro; rfl
      rw [heqx, heqy]
      exact heP_adj (some cAtt) cAtt rfl x y hx hy hDxy
  choose oracle horacle_adj using horacle_ex
  -- Step 3: Run online_greedy_out_arborescence on (W', D') and restrict to W!
  obtain ⟨f', hf'_inj, _, hf'_adj, hf'_or⟩ := online_greedy_out_arborescence D' ⟨rk', hRank'⟩ hInDeg'
    (Sum.inl r) hroot' G hR hm' oracle
  refine ⟨⟨fun w => σ (f' (Sum.inl w)), ?_⟩, fun u v h => Sum.inl.inj (hf'_inj (σ.injective h))⟩
  intro x y hDxy
  have hTxy : T.Adj x y := hO.1 x y hDxy
  rcases hT.dist_eq_dist_add_one_of_adj r hTxy with hdown | hup
  · -- DownAdj x y: x and y lie in the same compDown c for c = topDown x ∈ DownRoots!
    have hDxy_down : DownAdj x y := ⟨hDxy, by omega⟩
    obtain ⟨c, ⟨hxc, hcn⟩, _⟩ := htop x
    have hc_has : ∃ z : W, DownAdj z c := by
      cases hxc using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hDxy_down (hcn y)
      | head hstep hrest => exact exists_step_of_reflTransGen_step hstep hrest
    have hcDR : c ∈ DownRoots := 𝒜.mpr                 ⟨𝒞               _, hc_has, hcn⟩
    have hx_comp : x ∈ compDown c := 𝒜.mpr                 ⟨𝒞               _, hxc⟩
    have hy_comp : y ∈ compDown c := by
      rcases Relation.ReflTransGen.cases_head hxc with rfl | ⟨z, hxz, hzc⟩
      · exact absurd hDxy_down (hcn y)
      · have hzy : z = y := huniq_down x z y hxz hDxy_down
        exact 𝒜.mpr                 ⟨𝒞               _, hzy ▸ hzc⟩
    obtain ⟨u, huc, _⟩ := hc_up_par c hcDR
    obtain ⟨S, hSc, hfor⟩ := hf'_or (Sum.inl u)
    have hfx := hfor (Sum.inl x) (Or.inr ⟨c, hcDR, hx_comp, huc⟩)
    have hfy := hfor (Sum.inl y) (Or.inr ⟨c, hcDR, hy_comp, huc⟩)
    rw [hfx, hfy]
    exact horacle_adj (Sum.inl u) S hSc u rfl c hcDR huc x y hx_comp hy_comp hDxy
  · -- UpAdj x y: D'.Adj (Sum.inl x) (Sum.inl y) holds directly!
    have hDxy_up : UpAdj x y := ⟨hDxy, by omega⟩
    by_cases hycomp : inAnyComp y
    · obtain ⟨c, hcDR, hyc⟩ := hycomp
      have hyc_eq : y = c := by
        have hpath := (𝒜.mp                 hyc).2
        rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨z, hyz, _⟩
        · rfl
        · have hyr : y ≠ r := fun h => by subst h; have := hup; simp only [SimpleGraph.dist_self] at this; omega
          obtain ⟨p, _, hpu⟩ := tree_exists_unique_parent hT r y hyr
          have hx_eq : x = p := hpu x ⟨hTxy, by omega⟩
          have hz_eq : z = p := hpu z ⟨(hO.1 y z hyz.1).symm, hyz.2⟩
          exact absurd (hx_eq ▸ hz_eq ▸ hyz.1) (not_adj_rev_of_isOrientation hO hDxy)
      subst hyc_eq
      exact hf'_adj (Sum.inl x) (Sum.inl y) (Or.inr ⟨y, hcDR, hyc, hDxy_up⟩)
    · exact hf'_adj (Sum.inl x) (Sum.inl y) (Or.inl ⟨hycomp, hDxy_up⟩)

-- ============================================================================
-- Stage 2B: Gamma sum bound, optimal root is a source, Theorem 4 & Corollary 5
-- ============================================================================

-- Tree re-rooting lemma across an edge s ~ r: every other edge {x, y} != {s, r}
-- preserves the relative distance ordering between s and r!
lemma tree_dist_lt_iff_of_adj_root {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {s r x y : W}
    (hTsr : T.Adj s r) (hTxy : T.Adj x y)
    (hne1 : ¬ (x = s ∧ y = r)) (hne2 : ¬ (x = r ∧ y = s)) :
    T.dist s y < T.dist s x ↔ T.dist r y < T.dist r x := by
  have himp : ∀ (a b u v : W), T.Adj a b → T.Adj u v → ¬ (u = a ∧ v = b) →
      T.dist b v < T.dist b u → T.dist a v < T.dist a u := by
    intro a b u v hTab hTuv hne hlt_b
    rcases hT.dist_eq_dist_add_one_of_adj a hTuv with h1 | h2
    · omega
    · exfalso
      have hbu : T.dist b u = T.dist b v + 1 := by
        rcases hT.dist_eq_dist_add_one_of_adj b hTuv with h3 | h4 <;> omega
      have hdu : T.dist u b = T.dist u a + 1 ∨ T.dist u a = T.dist u b + 1 :=
        hT.dist_eq_dist_add_one_of_adj u hTab.symm
      have hdv : T.dist v b = T.dist v a + 1 ∨ T.dist v a = T.dist v b + 1 :=
        hT.dist_eq_dist_add_one_of_adj v hTab.symm
      rw [SimpleGraph.dist_comm (u := u) (v := b), SimpleGraph.dist_comm (u := u) (v := a)] at hdu
      rw [SimpleGraph.dist_comm (u := v) (v := b), SimpleGraph.dist_comm (u := v) (v := a)] at hdv
      have h_eq : T.dist b v = T.dist a u ∧ T.dist a v = T.dist b v + 1 := by omega
      -- Build two distinct paths from v to a: one via b (if q : b ~> v), one via u (u ~> a)!
      obtain ⟨q, hqp, hqlen⟩ := (hT.connected b v).exists_path_of_dist
      have ha_not_q : a ∉ q.support := fun ha => by
        have hle : T.dist a v ≤ (q.dropUntil a ha).length := SimpleGraph.dist_le _
        have hlt : (q.dropUntil a ha).length ≤ q.length := SimpleGraph.Walk.length_dropUntil_le_length q ha
        omega
      let w1 : T.Walk a v := SimpleGraph.Walk.cons hTab q
      have hw1p : w1.IsPath := SimpleGraph.Walk.IsPath.cons hqp ha_not_q
      obtain ⟨q2, hq2p, hq2len⟩ := (hT.connected a u).exists_path_of_dist
      have hv_not_q2 : v ∉ q2.support := fun hv => by
        have hle : T.dist a v ≤ (q2.takeUntil v hv).length := SimpleGraph.dist_le _
        have hlt : (q2.takeUntil v hv).length ≤ q2.length := SimpleGraph.Walk.length_takeUntil_le_length q2 hv
        omega
      let w2 : T.Walk v a := SimpleGraph.Walk.cons hTuv.symm q2.reverse
      have hw2p : w2.IsPath := SimpleGraph.Walk.IsPath.cons hq2p.reverse (by simpa using hv_not_q2)
      have heq : w1.reverse = w2 := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path v a).elim ⟨w1.reverse, hw1p.reverse⟩ ⟨w2, hw2p⟩)
      have hsnd := congrArg (fun p : T.Walk v a => p.support[1]?) heq
      have h2_snd : w2.support[1]? = some u := by
        simp only [w2, SimpleGraph.Walk.support_cons, 𝓋                      ]
        cases hq2 : q2.reverse <;> simp [SimpleGraph.Walk.support_nil, SimpleGraph.Walk.support_cons]
      rw [h2_snd] at hsnd
      -- Inspect q.reverse to find w1.reverse.support[1]?
      have hqrev_len : q.reverse.length = T.dist b v := by simpa using hqlen
      cases hqr : q.reverse with
      | nil =>
        -- Here v has been unified with b! So q = nil and w1.reverse = cons hTab.symm nil.
        have hqnil : q = SimpleGraph.Walk.nil := by
          have := congrArg SimpleGraph.Walk.reverse hqr
          simpa using this
        have hw1r : w1.reverse = SimpleGraph.Walk.cons hTab.symm SimpleGraph.Walk.nil := by
          simp only [w1, hqnil, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_nil,
            SimpleGraph.Walk.nil_append]
        rw [hw1r] at hsnd
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          𝓋                      , 𝔈                      ] at hsnd
        exact hne ⟨(𝒴               hsnd).symm, rfl⟩
      | @cons _ z _ hTvz q' =>
        have hw1r : w1.reverse = SimpleGraph.Walk.cons hTvz (q'.concat hTab.symm) := by
          simp only [w1, SimpleGraph.Walk.reverse_cons, hqr, SimpleGraph.Walk.cons_append,
            SimpleGraph.Walk.concat_eq_append]
        rw [hw1r] at hsnd
        simp only [SimpleGraph.Walk.support_cons, 𝓋                      ] at hsnd
        have hzu : z = u := by
          have h0 : (q'.concat hTab.symm).support[0]? = some z := by
            cases hqc : q'.concat hTab.symm <;> simp [SimpleGraph.Walk.support_nil, SimpleGraph.Walk.support_cons]
          rw [h0] at hsnd
          exact 𝒴               hsnd
        subst hzu
        have hq'len : q'.length + 1 = T.dist b v := by
          rw [hqr, SimpleGraph.Walk.length_cons] at hqrev_len; omega
        have hdz : T.dist b z ≤ q'.length := by
          have := SimpleGraph.dist_le q'.reverse; simpa using this
        omega
  exact ⟨fun h => himp r s x y hTsr.symm hTxy hne2 h, fun h => himp s r x y hTsr hTxy hne1 h⟩

-- Dross-Havet gamma sum bound (sharpened by 1 for leaf OR mixed roots!):
-- If r is a leaf OR r has both an in-neighbor and an out-neighbor, then
-- gamma_r^down(D) + gamma_r^down(D_rev) <= n + k - 3!
lemma dross_havet_gamma_sum_le_of_leaf_or_mixed {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : 𝒦            W = n) {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T)
    (r : W)
    (hr_good : (𝒢.filter           (fun z : W => D.Adj r z ∨ D.Adj z r)).card = 1 ∨
      ((∃ s : W, D.Adj s r) ∧ (∃ t : W, D.Adj r t))) :
    (∑ c ∈ 𝒢.filter           (fun c : W =>
        (∃ x : W, D.Adj x c ∧ T.dist r c < T.dist r x) ∧
        (∀ p : W, ¬ (D.Adj c p ∧ T.dist r p < T.dist r c))),
      ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r y < T.dist r x) w c)).card +
       ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r y < T.dist r x) w c)).filter
         (fun w => ∀ x : W, ¬ (D.Adj x w ∧ T.dist r w < T.dist r x))).card - 2)) +
    (∑ c ∈ 𝒢.filter           (fun c : W =>
        (∃ x : W, D.Adj c x ∧ T.dist r c < T.dist r x) ∧
        (∀ p : W, ¬ (D.Adj p c ∧ T.dist r p < T.dist r c))),
      ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r y < T.dist r x) w c)).card +
       ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r y < T.dist r x) w c)).filter
         (fun w => ∀ x : W, ¬ (D.Adj w x ∧ T.dist r w < T.dist r x))).card - 2)) ≤
      n + (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card - 3 := by
  let Drev : Digraph W := ⟨fun x y => D.Adj y x⟩
  have hOrev : Drev.IsOrientation T :=
    ⟨fun x y h => (hO.1 y x h).symm, fun x y h => hO.2 y x h.symm⟩
  let DownAdj : W → W → Prop := fun x y => D.Adj x y ∧ T.dist r y < T.dist r x
  let UpAdj : W → W → Prop := fun x y => Drev.Adj x y ∧ T.dist r y < T.dist r x
  let DownRoots : Finset W := 𝒢.filter           (fun c : W => (∃ x, DownAdj x c) ∧ ∀ p, ¬ DownAdj c p)
  let UpRoots : Finset W := 𝒢.filter           (fun c : W => (∃ x, UpAdj x c) ∧ ∀ p, ¬ UpAdj c p)
  let compD : W → Finset W := fun c => 𝒢.filter           (fun w => Relation.ReflTransGen DownAdj w c)
  let compU : W → Finset W := fun c => 𝒢.filter           (fun w => Relation.ReflTransGen UpAdj w c)
  let leavesD : W → Finset W := fun c => (compD c).filter (fun w => ∀ x, ¬ DownAdj x w)
  let leavesU : W → Finset W := fun c => (compU c).filter (fun w => ∀ x, ¬ UpAdj x w)
  obtain ⟨huniqD, hdistD, _, hdisjD, _⟩ := down_forest_structure hT hO r
  obtain ⟨huniqU, hdistU, _, hdisjU, _⟩ := down_forest_structure hT hOrev r
  -- Basic size bounds for each component in DownRoots and UpRoots
  have hsz_gen : ∀ (D0 : Digraph W) [DecidableRel D0.Adj] (hO0 : D0.IsOrientation T),
      let adj0 : W → W → Prop := fun x y => D0.Adj x y ∧ T.dist r y < T.dist r x
      let roots0 := 𝒢.filter           (fun c : W => (∃ x, adj0 x c) ∧ ∀ p, ¬ adj0 c p)
      let comp0 : W → Finset W := fun c => 𝒢.filter           (fun w => Relation.ReflTransGen adj0 w c)
      let leaves0 : W → Finset W := fun c => (comp0 c).filter (fun w => ∀ x, ¬ adj0 x w)
      ∀ c ∈ roots0, c ∈ comp0 c ∧ 1 ≤ (comp0 c).card ∧ 1 ≤ (leaves0 c).card ∧ c ∉ leaves0 c := by
    intro D0 _ hO0 adj0 roots0 comp0 leaves0 c hc
    obtain ⟨x0, hx0⟩ := (𝒜.mp                 hc).2.1
    have hcm : c ∈ comp0 c := 𝒜.mpr                 ⟨𝒞               _, .refl⟩
    obtain ⟨wmax, hwmax, hmax⟩ := 𝒿                       (comp0 c) (T.dist r) ⟨c, hcm⟩
    have hl1 : 1 ≤ (leaves0 c).card := by
      refine 𝒱.mpr                  ⟨wmax, 𝒜.mpr                 ⟨hwmax, fun y hy => ?_⟩⟩
      have hym : y ∈ comp0 c := 𝒜.mpr                 ⟨𝒞               _, .head hy (𝒜.mp                 hwmax).2⟩
      have := hmax y hym; have := hy.2; omega
    have hcnl : c ∉ leaves0 c := fun h => (𝒜.mp                 h).2 x0 hx0
    exact ⟨hcm, 𝒱.mpr                  ⟨c, hcm⟩, hl1, hcnl⟩
  have hszD := hsz_gen D hO
  have hszU := hsz_gen Drev hOrev
  -- Helper: any w ∈ (compD c).erase c has an outgoing DownAdj to its parent; similarly for compU.
  -- Hence (compD c).erase c and (compU c').erase c' are ALL pairwise disjoint subsets of univ.erase r!
  have hhas_step_D : ∀ c ∈ DownRoots, ∀ w ∈ (compD c).erase c, ∃ p, DownAdj w p := by
    intro c _ w hw
    have hne : w ≠ c := (𝒩.mp                hw).1
    have hp := (𝒜.mp                 (𝒩.mp                hw).2).2
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨p, hwp, _⟩
    · exact absurd rfl hne
    · exact ⟨p, hwp⟩
  have hhas_step_U : ∀ c ∈ UpRoots, ∀ w ∈ (compU c).erase c, ∃ p, UpAdj w p := by
    intro c _ w hw
    have hne : w ≠ c := (𝒩.mp                hw).1
    have hp := (𝒜.mp                 (𝒩.mp                hw).2).2
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨p, hwp, _⟩
    · exact absurd rfl hne
    · exact ⟨p, hwp⟩
  have hno_both_step : ∀ w p1 p2, DownAdj w p1 → UpAdj w p2 → False := by
    intro w p1 p2 h1 h2
    have hwr : w ≠ r := fun h => by subst h; have := h1.2; simp only [SimpleGraph.dist_self] at this; omega
    obtain ⟨p, _, hpu⟩ := tree_exists_unique_parent hT r w hwr
    have hp1 : p1 = p := hpu p1 ⟨(hO.1 w p1 h1.1).symm, h1.2⟩
    have hp2 : p2 = p := hpu p2 ⟨(hOrev.1 w p2 h2.1).symm, h2.2⟩
    exact not_adj_rev_of_isOrientation hO h1.1 (hp1 ▸ hp2 ▸ h2.1)
  -- Part 1: Sum of (|comp| - 1) <= n - 1!
  let NonRootD := DownRoots.biUnion (fun c => (compD c).erase c)
  let NonRootU := UpRoots.biUnion (fun c => (compU c).erase c)
  have hPart1 : (∑ c ∈ DownRoots, ((compD c).card - 1)) + (∑ c ∈ UpRoots, ((compU c).card - 1)) ≤ n - 1 := by
    have hD_eq : NonRootD.card = ∑ c ∈ DownRoots, ((compD c).card - 1) := by
      rw [𝓈                  ]
      · refine 𝒸                rfl (fun c hc => 𝒬                        (hszD c hc).1)
      · intro c1 hc1 c2 hc2 hne
        exact (hdisjD c1 hc1 c2 hc2 hne).mono (𝓐                   _ _) (𝓐                   _ _)
    have hU_eq : NonRootU.card = ∑ c ∈ UpRoots, ((compU c).card - 1) := by
      rw [𝓈                  ]
      · refine 𝒸                rfl (fun c hc => 𝒬                        (hszU c hc).1)
      · intro c1 hc1 c2 hc2 hne
        exact (hdisjU c1 hc1 c2 hc2 hne).mono (𝓐                   _ _) (𝓐                   _ _)
    have hdisj_DU : Disjoint NonRootD NonRootU := by
      refine 𝒪.mpr                    (fun w hw1 hw2 => ?_)
      obtain ⟨c1, hc1, hw1'⟩ := 𝒵.mp                  hw1
      obtain ⟨c2, hc2, hw2'⟩ := 𝒵.mp                  hw2
      obtain ⟨p1, hp1⟩ := hhas_step_D c1 hc1 w hw1'
      obtain ⟨p2, hp2⟩ := hhas_step_U c2 hc2 w hw2'
      exact hno_both_step w p1 p2 hp1 hp2
    have hsub : NonRootD ∪ NonRootU ⊆ 𝒢.erase           r := by
      intro w hw
      refine 𝒩.mpr                ⟨?_, 𝒞               _⟩
      intro hwr
      have hrr0 : T.dist r r = 0 := SimpleGraph.dist_self
      rcases 𝒳.mp                hw with h1 | h2
      · obtain ⟨c1, hc1, hw1'⟩ := 𝒵.mp                  h1
        obtain ⟨p1, hp1⟩ := hhas_step_D c1 hc1 w hw1'
        have := hp1.2; rw [hwr] at this; omega
      · obtain ⟨c2, hc2, hw2'⟩ := 𝒵.mp                  h2
        obtain ⟨p2, hp2⟩ := hhas_step_U c2 hc2 w hw2'
        have := hp2.2; rw [hwr] at this; omega
    have hcard := 𝒲                   hsub
    rw [𝒾                             hdisj_DU, hD_eq, hU_eq,
      𝒬                        (𝒞               r), 𝓅               , hW] at hcard
    exact hcard
  -- Part 2: Sum of (|leaves| - 1) <= k - 2 (since r is a leaf and r ∉ AllLD ∪ AllLU)!
  let LeavesW := 𝒢.filter           (fun w : W =>
    (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let AllLD := DownRoots.biUnion leavesD
  let AllLU := UpRoots.biUnion leavesU
  have hPart2 : (∑ c ∈ DownRoots, ((leavesD c).card - 1)) + (∑ c ∈ UpRoots, ((leavesU c).card - 1)) + 2 ≤
      LeavesW.card := by
    have hLD_eq : AllLD.card = ∑ c ∈ DownRoots, (leavesD c).card := by
      rw [𝓈                  ]
      intro c1 hc1 c2 hc2 hne
      exact (hdisjD c1 hc1 c2 hc2 hne).mono (𝓀                    _ _) (𝓀                    _ _)
    have hLU_eq : AllLU.card = ∑ c ∈ UpRoots, (leavesU c).card := by
      rw [𝓈                  ]
      intro c1 hc1 c2 hc2 hne
      exact (hdisjU c1 hc1 c2 hc2 hne).mono (𝓀                    _ _) (𝓀                    _ _)
    have hdisj_L : Disjoint AllLD AllLU := by
      refine 𝒪.mpr                    (fun w hw1 hw2 => ?_)
      obtain ⟨c1, hc1, hw1'⟩ := 𝒵.mp                  hw1
      obtain ⟨c2, hc2, hw2'⟩ := 𝒵.mp                  hw2
      have hne1 : w ≠ c1 := fun h => (hszD c1 hc1).2.2.2 (h ▸ hw1')
      have hne2 : w ≠ c2 := fun h => (hszU c2 hc2).2.2.2 (h ▸ hw2')
      obtain ⟨p1, hp1⟩ := hhas_step_D c1 hc1 w (𝒩.mpr                ⟨hne1, (𝒜.mp                 hw1').1⟩)
      obtain ⟨p2, hp2⟩ := hhas_step_U c2 hc2 w (𝒩.mpr                ⟨hne2, (𝒜.mp                 hw2').1⟩)
      exact hno_both_step w p1 p2 hp1 hp2
    -- Every w ∈ AllLD ∪ AllLU satisfies w ≠ r, hence belongs to LeavesW.erase r ∪ (DownRoots.erase r ∪ UpRoots.erase r)!
    have hsub_L : AllLD ∪ AllLU ⊆ LeavesW.erase r ∪ (DownRoots.erase r ∪ UpRoots.erase r) := by
      intro w hw
      have hwr : w ≠ r := by
        intro hweq
        have hrr0 : T.dist r r = 0 := SimpleGraph.dist_self
        rcases 𝒳.mp                hw with h1 | h2
        · obtain ⟨c1, hc1, hw1'⟩ := 𝒵.mp                  h1
          have hne1 : w ≠ c1 := fun h => (hszD c1 hc1).2.2.2 (h ▸ hw1')
          obtain ⟨p1, hp1⟩ := hhas_step_D c1 hc1 w (𝒩.mpr                ⟨hne1, (𝒜.mp                 hw1').1⟩)
          have := hp1.2; rw [hweq] at this; omega
        · obtain ⟨c2, hc2, hw2'⟩ := 𝒵.mp                  h2
          have hne2 : w ≠ c2 := fun h => (hszU c2 hc2).2.2.2 (h ▸ hw2')
          obtain ⟨p2, hp2⟩ := hhas_step_U c2 hc2 w (𝒩.mpr                ⟨hne2, (𝒜.mp                 hw2').1⟩)
          have := hp2.2; rw [hweq] at this; omega
      by_cases hwL : w ∈ LeavesW
      · exact 𝒰                     _ (𝒩.mpr                ⟨hwr, hwL⟩)
      · refine 𝒽                      _ ?_
        -- w has a tree-child x (since w ∉ LeavesW and w ≠ r)!
        have hex_child : ∃ x : W, T.Adj w x ∧ T.dist r w < T.dist r x := by
          have hdeg_eq : (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card =
              (𝒢.filter           (fun z : W => T.Adj w z)).card := by
            congr 1; ext z; simp only [𝒜                , 𝒞              , true_and]
            exact ⟨fun h => by rcases h with h1 | h2; exact hO.1 w z h1; exact (hO.1 z w h2).symm,
              fun h => adj_or_rev_of_isOrientation hO h⟩
          have hne1 : (𝒢.filter           (fun z : W => T.Adj w z)).card ≠ 1 := fun h1 =>
            hwL (𝒜.mpr                 ⟨𝒞               _, hdeg_eq.trans h1⟩)
          obtain ⟨p, ⟨hTpw, hdist_pw⟩, hpu⟩ := tree_exists_unique_parent hT r w hwr
          have hp_mem : p ∈ 𝒢.filter           (fun z : W => T.Adj w z) :=
            𝒜.mpr                 ⟨𝒞               _, hTpw.symm⟩
          have hpos : 1 ≤ (𝒢.filter           (fun z : W => T.Adj w z)).card :=
            𝒱.mpr                  ⟨p, hp_mem⟩
          have hrem : ((𝒢.filter           (fun z : W => T.Adj w z)).erase p).Nonempty := by
            refine 𝓉.mp               ?_; rw [𝒬                        hp_mem]; omega
          obtain ⟨x, hx⟩ := hrem
          have hxne : x ≠ p := (𝒩.mp                hx).1
          have hTwx : T.Adj w x := (𝒜.mp                 (𝒩.mp                hx).2).2
          rcases hT.dist_eq_dist_add_one_of_adj r hTwx with h1 | h2
          · exact absurd (hpu x ⟨hTwx.symm, by omega⟩) hxne
          · exact ⟨x, hTwx, by omega⟩
        obtain ⟨x, hTwx, hdist_wx⟩ := hex_child
        rcases 𝒳.mp                hw with h1 | h2
        · -- w ∈ AllLD → w ∈ UpRoots.erase r!
          obtain ⟨c1, hc1, hw1'⟩ := 𝒵.mp                  h1
          have hne1 : w ≠ c1 := fun h => (hszD c1 hc1).2.2.2 (h ▸ hw1')
          obtain ⟨p1, hp1⟩ := hhas_step_D c1 hc1 w (𝒩.mpr                ⟨hne1, (𝒜.mp                 hw1').1⟩)
          have hno_in_D : ∀ y, ¬ DownAdj y w := (𝒜.mp                 hw1').2
          have hUxw : UpAdj x w := by
            rcases adj_or_rev_of_isOrientation hO hTwx with h | h
            · exact ⟨h, hdist_wx⟩
            · exact absurd ⟨h, hdist_wx⟩ (hno_in_D x)
          refine 𝒽                      _ (𝒩.mpr                ⟨hwr, 𝒜.mpr                 ⟨𝒞               _, ⟨x, hUxw⟩, ?_⟩⟩)
          intro p2 hp2; exact hno_both_step w p1 p2 hp1 hp2
        · -- w ∈ AllLU → w ∈ DownRoots.erase r!
          obtain ⟨c2, hc2, hw2'⟩ := 𝒵.mp                  h2
          have hne2 : w ≠ c2 := fun h => (hszU c2 hc2).2.2.2 (h ▸ hw2')
          obtain ⟨p2, hp2⟩ := hhas_step_U c2 hc2 w (𝒩.mpr                ⟨hne2, (𝒜.mp                 hw2').1⟩)
          have hno_in_U : ∀ y, ¬ UpAdj y w := (𝒜.mp                 hw2').2
          have hDxw : DownAdj x w := by
            rcases adj_or_rev_of_isOrientation hO hTwx with h | h
            · exact absurd ⟨h, hdist_wx⟩ (hno_in_U x)
            · exact ⟨h, hdist_wx⟩
          refine 𝒰                     _ (𝒩.mpr                ⟨hwr, 𝒜.mpr                 ⟨𝒞               _, ⟨x, hDxw⟩, ?_⟩⟩)
          intro p1 hp1; exact hno_both_step w p1 p2 hp1 hp2
    -- Since n >= 2, r has a neighbor x, so r ∈ DownRoots ∨ r ∈ UpRoots!
    have hr_in_root : r ∈ DownRoots ∨ r ∈ UpRoots := by
      obtain ⟨v1, v2, hv12⟩ := 𝓒.mp                       (by omega : 1 < 𝒦            W)
      have hex_ne : ∃ v0 : W, v0 ≠ r := by
        by_cases h1 : v1 = r; exact ⟨v2, fun h => hv12 (h1.trans h.symm)⟩; exact ⟨v1, h1⟩
      obtain ⟨v0, hv0⟩ := hex_ne
      obtain ⟨p⟩ := hT.connected r v0
      cases p with
      | nil => exact absurd rfl hv0
      | @cons _ x _ hTrx _ =>
        have hrr0 : T.dist r r = 0 := SimpleGraph.dist_self
        have hlt : T.dist r r < T.dist r x := by
          rcases hT.dist_eq_dist_add_one_of_adj r hTrx with h1 | h2 <;> omega
        rcases adj_or_rev_of_isOrientation hO hTrx with h | h
        · exact Or.inr (𝒜.mpr                 ⟨𝒞               _, ⟨x, h, hlt⟩, fun q hq => by have := hq.2; omega⟩)
        · exact Or.inl (𝒜.mpr                 ⟨𝒞               _, ⟨x, h, hlt⟩, fun q hq => by have := hq.2; omega⟩)
    have herase_le : (DownRoots.erase r).card + (UpRoots.erase r).card + 1 ≤ DownRoots.card + UpRoots.card := by
      rcases hr_in_root with hrD | hrU
      · rw [𝒬                        hrD]
        have h1 : 1 ≤ DownRoots.card := 𝒱.mpr                  ⟨r, hrD⟩
        have h2 : (UpRoots.erase r).card ≤ UpRoots.card := 𝓔                   
        omega
      · rw [𝒬                        hrU]
        have h1 : 1 ≤ UpRoots.card := 𝒱.mpr                  ⟨r, hrU⟩
        have h2 : (DownRoots.erase r).card ≤ DownRoots.card := 𝓔                   
        omega
    have hsumD_sub : (∑ c ∈ DownRoots, ((leavesD c).card - 1)) + DownRoots.card = ∑ c ∈ DownRoots, (leavesD c).card := by
      have h1 : DownRoots.card = ∑ _c ∈ DownRoots, (1 : ℕ) := by simp
      rw [h1, ← 𝓁                     ]
      refine 𝒸                rfl (fun c hc => ?_)
      have hl : 1 ≤ (leavesD c).card := (hszD c hc).2.2.1
      exact 𝓊                  hl
    have hsumU_sub : (∑ c ∈ UpRoots, ((leavesU c).card - 1)) + UpRoots.card = ∑ c ∈ UpRoots, (leavesU c).card := by
      have h1 : UpRoots.card = ∑ _c ∈ UpRoots, (1 : ℕ) := by simp
      rw [h1, ← 𝓁                     ]
      refine 𝒸                rfl (fun c hc => ?_)
      have hl : 1 ≤ (leavesU c).card := (hszU c hc).2.2.1
      exact 𝓊                  hl
    have hsave : (LeavesW.erase r).card + (DownRoots.erase r).card + (UpRoots.erase r).card + 2 ≤
        LeavesW.card + DownRoots.card + UpRoots.card := by
      rcases hr_good with hr_leaf | ⟨⟨s, hsr⟩, ⟨t, hrt⟩⟩
      · have hr_memL : r ∈ LeavesW := 𝒜.mpr                 ⟨𝒞               _, hr_leaf⟩
        have hLer_card : (LeavesW.erase r).card + 1 = LeavesW.card := by
          rw [𝒬                        hr_memL]
          exact 𝓊                  (𝒱.mpr                  ⟨r, hr_memL⟩)
        exact (by intros; omega : ∀ a b c d e f : ℕ, a + 1 = d → b + c + 1 ≤ e + f → a + b + c + 2 ≤ d + e + f)
          _ _ _ _ _ _ hLer_card herase_le
      · have hrr0 : T.dist r r = 0 := SimpleGraph.dist_self
        have hlt_s : T.dist r r < T.dist r s := by
          rcases hT.dist_eq_dist_add_one_of_adj r (hO.1 s r hsr).symm with h1 | h2 <;> omega
        have hlt_t : T.dist r r < T.dist r t := by
          rcases hT.dist_eq_dist_add_one_of_adj r (hO.1 r t hrt) with h1 | h2 <;> omega
        have hrD : r ∈ DownRoots :=
          𝒜.mpr                 ⟨𝒞               _, ⟨s, hsr, hlt_s⟩, fun q hq => by have := hq.2; omega⟩
        have hrU : r ∈ UpRoots :=
          𝒜.mpr                 ⟨𝒞               _, ⟨t, hrt, hlt_t⟩, fun q hq => by have := hq.2; omega⟩
        have hDer : (DownRoots.erase r).card + 1 = DownRoots.card := by
          rw [𝒬                        hrD]; exact 𝓊                  (𝒱.mpr                  ⟨r, hrD⟩)
        have hUer : (UpRoots.erase r).card + 1 = UpRoots.card := by
          rw [𝒬                        hrU]; exact 𝓊                  (𝒱.mpr                  ⟨r, hrU⟩)
        have hLer : (LeavesW.erase r).card ≤ LeavesW.card := 𝓔                   
        exact (by intros; omega : ∀ a b c d e f : ℕ, a ≤ d → b + 1 = e → c + 1 = f → a + b + c + 2 ≤ d + e + f)
          _ _ _ _ _ _ hLer hDer hUer
    have hc1 := 𝒲                   hsub_L
    have hc2 := 𝓇                    (LeavesW.erase r) (DownRoots.erase r ∪ UpRoots.erase r)
    have hc3 := 𝓇                    (DownRoots.erase r) (UpRoots.erase r)
    rw [𝒾                             hdisj_L, hLD_eq, hLU_eq] at hc1
    have harith : ∀ a b c d e f g h i j k : ℕ,
        a + c = e → b + d = f → e + f ≤ g → g ≤ h + i → i ≤ j + k →
        h + j + k + 2 ≤ LeavesW.card + c + d → a + b + 2 ≤ LeavesW.card := by
      intros; omega
    exact harith _ _ _ _ _ _ _ _ _ _ _ hsumD_sub hsumU_sub hc1 hc2 hc3 hsave
  -- Combine Part 1 + Part 2 using Finset.sum_congr (avoiding DecidablePred definitional unfolding)!
  have hsplitD : (∑ c ∈ DownRoots, ((compD c).card + (leavesD c).card - 2)) =
      (∑ c ∈ DownRoots, ((compD c).card - 1)) + (∑ c ∈ DownRoots, ((leavesD c).card - 1)) := by
    rw [← 𝓁                     ]
    refine 𝒸                rfl (fun c hc => ?_)
    have h1 : 1 ≤ (compD c).card := (hszD c hc).2.1
    have h2 : 1 ≤ (leavesD c).card := (hszD c hc).2.2.1
    omega
  have hsplitU : (∑ c ∈ UpRoots, ((compU c).card + (leavesU c).card - 2)) =
      (∑ c ∈ UpRoots, ((compU c).card - 1)) + (∑ c ∈ UpRoots, ((leavesU c).card - 1)) := by
    rw [← 𝓁                     ]
    refine 𝒸                rfl (fun c hc => ?_)
    have h1 : 1 ≤ (compU c).card := (hszU c hc).2.1
    have h2 : 1 ≤ (leavesU c).card := (hszU c hc).2.2.1
    omega
  have hgoalD : (∑ c ∈ 𝒢.filter           (fun c : W =>
        (∃ x : W, D.Adj x c ∧ T.dist r c < T.dist r x) ∧
        (∀ p : W, ¬ (D.Adj c p ∧ T.dist r p < T.dist r c))),
      ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r y < T.dist r x) w c)).card +
       ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r y < T.dist r x) w c)).filter
         (fun w => ∀ x : W, ¬ (D.Adj x w ∧ T.dist r w < T.dist r x))).card - 2)) =
      ∑ c ∈ DownRoots, ((compD c).card + (leavesD c).card - 2) := by
    refine 𝒸                (by ext c; simp only [DownRoots, DownAdj, 𝒜                , 𝒞              , true_and]) (fun c _ => ?_)
    congr 1
  have hgoalU : (∑ c ∈ 𝒢.filter           (fun c : W =>
        (∃ x : W, D.Adj c x ∧ T.dist r c < T.dist r x) ∧
        (∀ p : W, ¬ (D.Adj p c ∧ T.dist r p < T.dist r c))),
      ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r y < T.dist r x) w c)).card +
       ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r y < T.dist r x) w c)).filter
         (fun w => ∀ x : W, ¬ (D.Adj w x ∧ T.dist r w < T.dist r x))).card - 2)) =
      ∑ c ∈ UpRoots, ((compU c).card + (leavesU c).card - 2) := by
    refine 𝒸                (by ext c; simp only [UpRoots, UpAdj, Drev, 𝒜                , 𝒞              , true_and]) (fun c _ => ?_)
    congr 1
  have hfin : ∀ a b c d k : ℕ, 2 ≤ n → a + b ≤ n - 1 → c + d + 2 ≤ k → (a + c) + (b + d) ≤ n + k - 3 := by
    intros; omega
  rw [hgoalD, hgoalU, hsplitD, hsplitU]
  exact hfin _ _ _ _ _ hn hPart1 hPart2

-- Re-rooting monotonicity: if D.Adj s r, then gamma_s^down(D) < gamma_r^down(D)!
lemma dross_havet_gamma_lt_of_in_neighbor
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T)
    {s r : W} (hDsr : D.Adj s r) :
    let gammaAt : W → ℕ := fun r0 =>
      ∑ c ∈ 𝒢.filter           (fun c : W =>
          (∃ x : W, D.Adj x c ∧ T.dist r0 c < T.dist r0 x) ∧
          (∀ p : W, ¬ (D.Adj c p ∧ T.dist r0 p < T.dist r0 c))),
        ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).card +
         ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).filter
           (fun w => ∀ x : W, ¬ (D.Adj x w ∧ T.dist r0 w < T.dist r0 x))).card - 2)
    gammaAt s < gammaAt r := by
  intro gammaAt
  have hTsr : T.Adj s r := hO.1 s r hDsr
  have hsr_ne : s ≠ r := T.ne_of_adj hTsr
  let adjR : W → W → Prop := fun x y => D.Adj x y ∧ T.dist r y < T.dist r x
  let adjS : W → W → Prop := fun x y => D.Adj x y ∧ T.dist s y < T.dist s x
  let rootsR := 𝒢.filter           (fun c : W => (∃ x, adjR x c) ∧ ∀ p, ¬ adjR c p)
  let rootsS := 𝒢.filter           (fun c : W => (∃ x, adjS x c) ∧ ∀ p, ¬ adjS c p)
  let compR : W → Finset W := fun c => 𝒢.filter           (fun w => Relation.ReflTransGen adjR w c)
  let compS : W → Finset W := fun c => 𝒢.filter           (fun w => Relation.ReflTransGen adjS w c)
  let leavesR : W → Finset W := fun c => (compR c).filter (fun w => ∀ x, ¬ adjR x w)
  let leavesS : W → Finset W := fun c => (compS c).filter (fun w => ∀ x, ¬ adjS x w)
  obtain ⟨huniqR, _, _, hdisjR, _⟩ := down_forest_structure hT hO r
  obtain ⟨_, _, htopS, _, _⟩ := down_forest_structure hT hO s
  have hrr0 : T.dist r r = 0 := SimpleGraph.dist_self
  have hss0 : T.dist s s = 0 := SimpleGraph.dist_self
  have hadjR_sr : adjR s r := ⟨hDsr, by rcases hT.dist_eq_dist_add_one_of_adj r hTsr with h1 | h2 <;> omega⟩
  have hnot_adjS_sr : ¬ adjS s r := fun h => by have := h.2; omega
  -- Key characterization: adjS x y ↔ adjR x y ∧ ¬ (x = s ∧ y = r)!
  have hadjS_iff : ∀ x y : W, adjS x y ↔ adjR x y ∧ ¬ (x = s ∧ y = r) := by
    intro x y
    by_cases h1 : x = s ∧ y = r
    · rcases h1 with ⟨rfl, rfl⟩; exact ⟨fun h => absurd h hnot_adjS_sr, fun h => absurd ⟨rfl, rfl⟩ h.2⟩
    · by_cases h2 : x = r ∧ y = s
      · rcases h2 with ⟨rfl, rfl⟩
        exact ⟨fun h => absurd h.1 (not_adj_rev_of_isOrientation hO hDsr),
          fun h => absurd h.1.1 (not_adj_rev_of_isOrientation hO hDsr)⟩
      · constructor
        · intro h; exact ⟨⟨h.1, (tree_dist_lt_iff_of_adj_root hT hTsr (hO.1 x y h.1) h1 h2).mp h.2⟩, h1⟩
        · intro h; exact ⟨h.1.1, (tree_dist_lt_iff_of_adj_root hT hTsr (hO.1 x y h.1.1) h1 h2).mpr h.1.2⟩
  have hr_rootR : r ∈ rootsR :=
    𝒜.mpr                 ⟨𝒞               _, ⟨s, hadjR_sr⟩, fun p hp => by have := hp.2; omega⟩
  have hno_out_rS : ∀ p, ¬ adjS r p := fun p hp => by
    have := ((hadjS_iff r p).mp hp).1.2; omega
  have hno_out_sS : ∀ p, ¬ adjS s p := fun p hp => by
    have h1 := (hadjS_iff s p).mp hp
    exact h1.2 ⟨rfl, huniqR s p r h1.1 hadjR_sr⟩
  -- Every c ∈ rootsR.erase r is also in rootsS with identical comp and leaves!
  have hpath_imp : ∀ x y, Relation.ReflTransGen adjS x y → Relation.ReflTransGen adjR x y :=
    Relation.ReflTransGen.mono (fun x y h => ((hadjS_iff x y).mp h).1)
  have hother_eq : ∀ c ∈ rootsR.erase r,
      c ∈ rootsS ∧ compS c = compR c ∧ leavesS c = leavesR c := by
    intro c hc
    have hcr : c ≠ r := (𝒩.mp                hc).1
    have hcR : c ∈ rootsR := (𝒩.mp                hc).2
    have hdisj_cr : Disjoint (compR c) (compR r) := hdisjR c hcR r hr_rootR hcr
    have hs_in_r : s ∈ compR r := 𝒜.mpr                 ⟨𝒞               _, .single hadjR_sr⟩
    have hr_in_r : r ∈ compR r := 𝒜.mpr                 ⟨𝒞               _, .refl⟩
    have hnot_sr : ∀ w ∈ compR c, w ≠ s ∧ w ≠ r := fun w hw =>
      ⟨fun h => 𝒪.mp                    hdisj_cr hw (h ▸ hs_in_r),
       fun h => 𝒪.mp                    hdisj_cr hw (h ▸ hr_in_r)⟩
    have hcS : c ∈ rootsS := by
      obtain ⟨x, hxc⟩ := (𝒜.mp                 hcR).2.1
      refine 𝒜.mpr                 ⟨𝒞               _,
        ⟨x, (hadjS_iff x c).mpr ⟨hxc, fun h => hcr h.2⟩⟩,
        fun p hp => (𝒜.mp                 hcR).2.2 p ((hadjS_iff c p).mp hp).1⟩
    have hcomp_eq : compS c = compR c := by
      ext w
      simp only [compS, compR, 𝒜                , 𝒞              , true_and]
      refine ⟨hpath_imp w c, fun hp => ?_⟩
      induction hp using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head a b hab hbc ih =>
        have ha_mem : a ∈ compR c := 𝒜.mpr                 ⟨𝒞               _, .head hab hbc⟩
        have ha_ne_s : a ≠ s := (hnot_sr a ha_mem).1
        exact .head ((hadjS_iff a b).mpr ⟨hab, fun h => ha_ne_s h.1⟩) ih
    have hleaves_eq : leavesS c = leavesR c := by
      ext w
      simp only [leavesS, leavesR, hcomp_eq, 𝒜                ]
      refine ⟨fun ⟨hw, hno⟩ => ⟨hw, fun x hxw => hno x ((hadjS_iff x w).mpr ⟨hxw, fun h => (hnot_sr w hw).2 h.2⟩)⟩,
        fun ⟨hw, hno⟩ => ⟨hw, fun x hxw => hno x ((hadjS_iff x w).mp hxw).1⟩⟩
    exact ⟨hcS, hcomp_eq, hleaves_eq⟩
  -- Every c ∈ rootsS belongs to rootsR.erase r ∪ ({r, s} ∩ rootsS)!
  have hrootsS_sub : rootsS ⊆ rootsR.erase r ∪ ({r, s} : Finset W).filter (fun c => c ∈ rootsS) := by
    intro c hcS
    by_cases hcr : c = r
    · exact 𝒽                      _ (𝒜.mpr                 ⟨by simp [hcr], hcS⟩)
    · by_cases hcs : c = s
      · exact 𝒽                      _ (𝒜.mpr                 ⟨by simp [hcs], hcS⟩)
      · refine 𝒰                     _ (𝒩.mpr                ⟨hcr, 𝒜.mpr                 ⟨𝒞               _, ?_, ?_⟩⟩)
        · obtain ⟨x, hxc⟩ := (𝒜.mp                 hcS).2.1
          exact ⟨x, ((hadjS_iff x c).mp hxc).1⟩
        · intro p hp
          exact (𝒜.mp                 hcS).2.2 p ((hadjS_iff c p).mpr ⟨hp, fun h => hcs h.1⟩)
  have hrootsS_eq : rootsS = rootsR.erase r ∪ ({r, s} : Finset W).filter (fun c => c ∈ rootsS) := by
    refine Finset.Subset.antisymm hrootsS_sub (𝓖                   ?_ (fun c hc => (𝒜.mp                 hc).2))
    intro c hc; exact (hother_eq c hc).1
  have hdisj_rs : Disjoint (rootsR.erase r) (({r, s} : Finset W).filter (fun c => c ∈ rootsS)) := by
    refine 𝒪.mpr                    (fun c hc1 hc2 => ?_)
    have hcr : c ≠ r := (𝒩.mp                hc1).1
    have hmem := (𝒜.mp                 hc2).1
    simp only [𝒷                , 𝒹                   ] at hmem
    rcases hmem with rfl | rfl
    · exact hcr rfl
    · exact (𝒜.mp                 (𝒩.mp                hc1).2).2.2 r hadjR_sr
  -- Compare compS r, compS s inside compR r, and leavesS r, leavesS s inside leavesR r!
  have hAr_sub : compS r ⊆ compR r := fun w hw =>
    𝒜.mpr                 ⟨𝒞               _, hpath_imp w r (𝒜.mp                 hw).2⟩
  have hAs_sub : compS s ⊆ compR r := fun w hw =>
    𝒜.mpr                 ⟨𝒞               _, (hpath_imp w s (𝒜.mp                 hw).2).tail hadjR_sr⟩
  have hdisj_ArAs : Disjoint (compS r) (compS s) := by
    refine 𝒪.mpr                    (fun w hwr hws => ?_)
    obtain ⟨c0, _, hc0u⟩ := htopS w
    exact hsr_ne.symm ((hc0u r ⟨(𝒜.mp                 hwr).2, hno_out_rS⟩).trans
      (hc0u s ⟨(𝒜.mp                 hws).2, hno_out_sS⟩).symm)
  have hr_in_Ar : r ∈ compS r := 𝒜.mpr                 ⟨𝒞               _, .refl⟩
  have hs_in_As : s ∈ compS s := 𝒜.mpr                 ⟨𝒞               _, .refl⟩
  have hcard_ArAs : (compS r).card + (compS s).card ≤ (compR r).card := by
    rw [← 𝒾                             hdisj_ArAs]
    exact 𝒲                   (𝓖                   hAr_sub hAs_sub)
  have hAr_pos : 1 ≤ (compS r).card := 𝒱.mpr                  ⟨r, hr_in_Ar⟩
  have hAs_pos : 1 ≤ (compS s).card := 𝒱.mpr                  ⟨s, hs_in_As⟩
  have hLr_sub : r ∈ rootsS → leavesS r ⊆ leavesR r := by
    intro hrS w hw
    have hw' := 𝒜.mp                 hw
    have hwr : w ≠ r := by
      rintro rfl; obtain ⟨x, hxr⟩ := (𝒜.mp                 hrS).2.1; exact hw'.2 x hxr
    exact 𝒜.mpr                 ⟨hAr_sub hw'.1, fun x hxw => hw'.2 x ((hadjS_iff x w).mpr ⟨hxw, fun h => hwr h.2⟩)⟩
  have hLs_sub : leavesS s ⊆ leavesR r := by
    intro w hw
    have hw' := 𝒜.mp                 hw
    have hwr : w ≠ r := fun h => 𝒪.mp                    hdisj_ArAs hr_in_Ar (h ▸ hw'.1)
    exact 𝒜.mpr                 ⟨hAs_sub hw'.1, fun x hxw => hw'.2 x ((hadjS_iff x w).mpr ⟨hxw, fun h => hwr h.2⟩)⟩
  have hdisj_LrLs : Disjoint (leavesS r) (leavesS s) :=
    hdisj_ArAs.mono (𝓀                    _ _) (𝓀                    _ _)
  have hA_ge2 : 2 ≤ (compR r).card := by omega
  have hL_ge1 : 1 ≤ (leavesR r).card := by
    obtain ⟨wmax, hwmax, hmax⟩ := 𝒿                       (compR r) (T.dist r) ⟨r, hAr_sub hr_in_Ar⟩
    refine 𝒱.mpr                  ⟨wmax, 𝒜.mpr                 ⟨hwmax, fun y hy => ?_⟩⟩
    have hym : y ∈ compR r := 𝒜.mpr                 ⟨𝒞               _, .head hy (𝒜.mp                 hwmax).2⟩
    have := hmax y hym; have := hy.2; omega
  -- Rewrite gammaAt s and gammaAt r!
  have hgammaR : gammaAt r = (∑ c ∈ rootsR.erase r, ((compR c).card + (leavesR c).card - 2)) +
      ((compR r).card + (leavesR r).card - 2) := by
    change (∑ c ∈ rootsR, ((compR c).card + (leavesR c).card - 2)) = _
    rw [← 𝓹                    _ _ hr_rootR]
  have hgammaS : gammaAt s = (∑ c ∈ rootsR.erase r, ((compR c).card + (leavesR c).card - 2)) +
      ∑ c ∈ ({r, s} : Finset W).filter (fun c => c ∈ rootsS), ((compS c).card + (leavesS c).card - 2) := by
    change (∑ c ∈ rootsS, ((compS c).card + (leavesS c).card - 2)) = _
    conv_lhs => rw [hrootsS_eq]
    rw [𝓶                hdisj_rs]
    congr 1
    refine 𝒸                rfl (fun c hc => ?_)
    have ⟨_, h1, h2⟩ := hother_eq c hc; rw [h1, h2]
  have htail_lt : (∑ c ∈ ({r, s} : Finset W).filter (fun c => c ∈ rootsS), ((compS c).card + (leavesS c).card - 2)) <
      (compR r).card + (leavesR r).card - 2 := by
    by_cases hrS : r ∈ rootsS <;> by_cases hsS : s ∈ rootsS
    · have hfilt : ({r, s} : Finset W).filter (fun c => c ∈ rootsS) = {r, s} := by
        ext c; simp only [𝒜                , 𝒷                , 𝒹                   ]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
      rw [hfilt, 𝓷               hsr_ne.symm]
      have hLsum : (leavesS r).card + (leavesS s).card ≤ (leavesR r).card := by
        rw [← 𝒾                             hdisj_LrLs]
        exact 𝒲                   (𝓖                   (hLr_sub hrS) hLs_sub)
      have hAr_ge2 : 2 ≤ (compS r).card := by
        obtain ⟨x, hxr⟩ := (𝒜.mp                 hrS).2.1
        have hxr_ne : x ≠ r := fun h => by subst h; exact lt_irrefl _ hxr.2
        have hx_mem : x ∈ compS r := 𝒜.mpr                 ⟨𝒞               _, .single hxr⟩
        have hsub : ({x, r} : Finset W) ⊆ compS r := by
          intro w hw; simp only [𝒷                , 𝒹                   ] at hw
          rcases hw with rfl | rfl <;> assumption
        have := 𝒲                   hsub; rw [𝓗                hxr_ne] at this; exact this
      have hAs_ge2 : 2 ≤ (compS s).card := by
        obtain ⟨x, hxs⟩ := (𝒜.mp                 hsS).2.1
        have hxs_ne : x ≠ s := fun h => by subst h; exact lt_irrefl _ hxs.2
        have hx_mem : x ∈ compS s := 𝒜.mpr                 ⟨𝒞               _, .single hxs⟩
        have hsub : ({x, s} : Finset W) ⊆ compS s := by
          intro w hw; simp only [𝒷                , 𝒹                   ] at hw
          rcases hw with rfl | rfl <;> assumption
        have := 𝒲                   hsub; rw [𝓗                hxs_ne] at this; exact this
      omega
    · have hfilt : ({r, s} : Finset W).filter (fun c => c ∈ rootsS) = {r} := by
        ext c; simp only [𝒜                , 𝒷                , 𝒹                   ]
        exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun h => hsS (h ▸ h2)), fun h => ⟨Or.inl h, h ▸ hrS⟩⟩
      rw [hfilt, 𝓦                   ]
      have hLle := 𝒲                   (hLr_sub hrS)
      omega
    · have hfilt : ({r, s} : Finset W).filter (fun c => c ∈ rootsS) = {s} := by
        ext c; simp only [𝒜                , 𝒷                , 𝒹                   ]
        exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left (fun h => hrS (h ▸ h2)), fun h => ⟨Or.inr h, h ▸ hsS⟩⟩
      rw [hfilt, 𝓦                   ]
      have hLle := 𝒲                   hLs_sub
      omega
    · have hfilt : ({r, s} : Finset W).filter (fun c => c ∈ rootsS) = ∅ := by
        ext c; simp only [𝒜                , 𝒷                , 𝒹                   , 𝓃                  , iff_false]
        rintro ⟨rfl | rfl, h2⟩ <;> contradiction
      rw [hfilt, 𝓫               ]; omega
  omega

-- Shared wrapper: if ANY root r1 achieves gammaD r1 <= g or gammaU r1 <= g,
-- and n + k + g <= Fintype.card V + 1, then D embeds in G!
lemma dross_havet_embed_of_exists_gamma_le {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : 𝒦            W = n) {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament) (g : ℕ)
    (hm : n + (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card + g ≤
      𝒦            V + 1)
    (hex : ∃ r1 : W,
      (∑ c ∈ 𝒢.filter           (fun c : W =>
          (∃ x : W, D.Adj x c ∧ T.dist r1 c < T.dist r1 x) ∧
          (∀ p : W, ¬ (D.Adj c p ∧ T.dist r1 p < T.dist r1 c))),
        ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r1 y < T.dist r1 x) w c)).card +
         ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r1 y < T.dist r1 x) w c)).filter
           (fun w => ∀ x : W, ¬ (D.Adj x w ∧ T.dist r1 w < T.dist r1 x))).card - 2)) ≤ g ∨
      (∑ c ∈ 𝒢.filter           (fun c : W =>
          (∃ x : W, D.Adj c x ∧ T.dist r1 c < T.dist r1 x) ∧
          (∀ p : W, ¬ (D.Adj p c ∧ T.dist r1 p < T.dist r1 c))),
        ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r1 y < T.dist r1 x) w c)).card +
         ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r1 y < T.dist r1 x) w c)).filter
           (fun w => ∀ x : W, ¬ (D.Adj w x ∧ T.dist r1 w < T.dist r1 x))).card - 2)) ≤ g) :
    Embeds D G := by
  let Drev : Digraph W := ⟨fun x y => D.Adj y x⟩
  have hOrev : Drev.IsOrientation T :=
    ⟨fun x y h => (hO.1 y x h).symm, fun x y h => hO.2 y x h.symm⟩
  let gammaD : W → ℕ := fun r0 =>
    ∑ c ∈ 𝒢.filter           (fun c : W =>
        (∃ x : W, D.Adj x c ∧ T.dist r0 c < T.dist r0 x) ∧
        (∀ p : W, ¬ (D.Adj c p ∧ T.dist r0 p < T.dist r0 c))),
      ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).card +
       ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).filter
         (fun w => ∀ x : W, ¬ (D.Adj x w ∧ T.dist r0 w < T.dist r0 x))).card - 2)
  let gammaU : W → ℕ := fun r0 =>
    ∑ c ∈ 𝒢.filter           (fun c : W =>
        (∃ x : W, Drev.Adj x c ∧ T.dist r0 c < T.dist r0 x) ∧
        (∀ p : W, ¬ (Drev.Adj c p ∧ T.dist r0 p < T.dist r0 c))),
      ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => Drev.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).card +
       ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => Drev.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).filter
         (fun w => ∀ x : W, ¬ (Drev.Adj x w ∧ T.dist r0 w < T.dist r0 x))).card - 2)
  have hW_ne : (𝒢           : Finset W).Nonempty := 𝓉.mp               (by rw [𝓅               , hW]; omega)
  obtain ⟨r0, _, hr0_min⟩ := 𝓠                       𝒢           (fun r => min (gammaD r) (gammaU r)) hW_ne
  obtain ⟨r1, hr1⟩ := hex
  have hmin_le : min (gammaD r0) (gammaU r0) ≤ g := by
    have h1 := hr0_min r1 (𝒞               r1)
    rcases hr1 with hD | hU
    · exact le_trans h1 (le_trans (min_le_left _ _) hD)
    · have hU_eq : gammaU r1 = (∑ c ∈ 𝒢.filter           (fun c : W =>
            (∃ x : W, D.Adj c x ∧ T.dist r1 c < T.dist r1 x) ∧
            (∀ p : W, ¬ (D.Adj p c ∧ T.dist r1 p < T.dist r1 c))),
          ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r1 y < T.dist r1 x) w c)).card +
           ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r1 y < T.dist r1 x) w c)).filter
             (fun w => ∀ x : W, ¬ (D.Adj w x ∧ T.dist r1 w < T.dist r1 x))).card - 2)) := by
        refine 𝒸                (by ext c; simp only [Drev, 𝒜                , 𝒞              , true_and]) (fun c _ => ?_)
        congr 1
      exact le_trans h1 (le_trans (min_le_right _ _) (hU_eq ▸ hU))
  let k := (𝒢.filter           (fun w : W =>
      (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card
  have hcontra : ∀ a b c : ℕ, a < b → b ≤ c → c ≤ a → False := by intros; omega
  by_cases hle : gammaD r0 ≤ gammaU r0
  · have hr0_src : ∀ x : W, ¬ D.Adj x r0 := by
      intro x hxr
      have hlt : gammaD x < gammaD r0 := dross_havet_gamma_lt_of_in_neighbor D hT hO hxr
      have hmin : min (gammaD r0) (gammaU r0) ≤ min (gammaD x) (gammaU x) := hr0_min x (𝒞               x)
      rw [min_eq_left hle] at hmin
      exact hcontra _ _ _ hlt hmin (min_le_left _ _)
    have hgr0 : gammaD r0 ≤ g := (min_eq_left hle) ▸ hmin_le
    exact dross_havet_rooted_source hn D hW hT hO r0 hr0_src G hG
      (le_trans (𝓪                   hgr0 (n + k)) hm)
  · have hlt_rev : gammaU r0 ≤ gammaD r0 := Nat.le_of_not_ge hle
    have hr0_src : ∀ x : W, ¬ Drev.Adj x r0 := by
      intro x hxr
      have hlt : gammaU x < gammaU r0 := dross_havet_gamma_lt_of_in_neighbor Drev hT hOrev hxr
      have hmin : min (gammaD r0) (gammaU r0) ≤ min (gammaD x) (gammaU x) := hr0_min x (𝒞               x)
      rw [min_eq_right hlt_rev] at hmin
      exact hcontra _ _ _ hlt hmin (min_le_right _ _)
    let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
    have hGrev : Grev.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩
    have hleaves_eq : (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => Drev.Adj w z ∨ Drev.Adj z w)).card = 1)).card = k := by
      congr 1; ext w; simp only [𝒜                , 𝒞              , true_and]
      have : (𝒢.filter           (fun z : W => Drev.Adj w z ∨ Drev.Adj z w)) =
          (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)) := by
        ext z; simp only [Drev, 𝒜                , 𝒞              , true_and]; exact or_comm
      rw [this]
    have hgr0 : gammaU r0 ≤ g := (min_eq_right hlt_rev) ▸ hmin_le
    have hm_rev : n + (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => Drev.Adj w z ∨ Drev.Adj z w)).card = 1)).card + gammaU r0 ≤
        𝒦            V + 1 := by
      rw [hleaves_eq]; exact le_trans (𝓪                   hgr0 (n + k)) hm
    obtain ⟨⟨fn, hfn⟩, hfinj⟩ := dross_havet_rooted_source hn Drev hW hT hOrev r0 hr0_src Grev hGrev hm_rev
    exact ⟨⟨fn, fun hxy => hfn hxy⟩, hfinj⟩

-- Sharpened Dross-Havet (2021) Theorem 4 (1 full vertex stronger for ALL n, k!):
-- Every oriented tree on n >= 2 vertices with k leaves embeds in every tournament on
-- m >= n + k - 1 + (n + k - 4) / 2 vertices!
theorem embeds_dross_havet_three_halves {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : 𝒦            W = n) (hTree : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament)
    (hm : n + (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card - 1 +
      (n + (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card - 4) / 2 ≤
      𝒦            V) :
    Embeds D G := by
  obtain ⟨T, hT, hO⟩ := hTree
  let Drev : Digraph W := ⟨fun x y => D.Adj y x⟩
  have hOrev : Drev.IsOrientation T :=
    ⟨fun x y h => (hO.1 y x h).symm, fun x y h => hO.2 y x h.symm⟩
  have hW_ne : (𝒢           : Finset W).Nonempty := 𝓉.mp               (by rw [𝓅               , hW]; omega)
  have ⟨v0, _⟩ := hW_ne
  obtain ⟨r1, _, hr1_max⟩ := 𝒿                       𝒢           (T.dist v0) hW_ne
  have hr1_ne_v0 : r1 ≠ v0 := by
    intro hEq
    obtain ⟨u1, u2, hu12⟩ := 𝓒.mp                       (by omega : 1 < 𝒦            W)
    have hex : ∃ u : W, u ≠ v0 := by
      by_cases h1 : u1 = v0; exact ⟨u2, fun h => hu12 (h1.trans h.symm)⟩; exact ⟨u1, h1⟩
    obtain ⟨u, huv⟩ := hex
    have hle := hr1_max u (𝒞               u)
    rw [hEq, SimpleGraph.dist_self] at hle
    have h0 : T.dist v0 u = 0 := by omega
    exact huv ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (not_not.mpr (hT.connected v0 u))).symm
  obtain ⟨s, ⟨hTsr1, _⟩, hpu⟩ := tree_exists_unique_parent hT v0 r1 hr1_ne_v0
  have hr1_leaf : (𝒢.filter           (fun z : W => D.Adj r1 z ∨ D.Adj z r1)).card = 1 := by
    have hfilt_eq : 𝒢.filter           (fun z : W => D.Adj r1 z ∨ D.Adj z r1) = {s} := by
      ext z
      simp only [𝒜                , 𝒞              , true_and, 𝒹                   ]
      constructor
      · intro hz
        have hTr1z : T.Adj r1 z := by
          rcases hz with h1 | h2; exact hO.1 r1 z h1; exact (hO.1 z r1 h2).symm
        have hle := hr1_max z (𝒞               z)
        rcases hT.dist_eq_dist_add_one_of_adj v0 hTr1z with h1 | h2
        · exact hpu z ⟨hTr1z.symm, by omega⟩
        · omega
      · rintro rfl; exact adj_or_rev_of_isOrientation hO hTsr1.symm
    rw [hfilt_eq, 𝔁                    ]
  let k := (𝒢.filter           (fun w : W =>
      (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card
  have hk_ge1 : 1 ≤ k := 𝒱.mpr                  ⟨r1, 𝒜.mpr                 ⟨𝒞               _, hr1_leaf⟩⟩
  let gD : W → ℕ := fun r0 =>
    ∑ c ∈ 𝒢.filter           (fun c : W =>
        (∃ x : W, D.Adj x c ∧ T.dist r0 c < T.dist r0 x) ∧
        (∀ p : W, ¬ (D.Adj c p ∧ T.dist r0 p < T.dist r0 c))),
      ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).card +
       ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).filter
         (fun w => ∀ x : W, ¬ (D.Adj x w ∧ T.dist r0 w < T.dist r0 x))).card - 2)
  let gU : W → ℕ := fun r0 =>
    ∑ c ∈ 𝒢.filter           (fun c : W =>
        (∃ x : W, D.Adj c x ∧ T.dist r0 c < T.dist r0 x) ∧
        (∀ p : W, ¬ (D.Adj p c ∧ T.dist r0 p < T.dist r0 c))),
      ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r0 y < T.dist r0 x) w c)).card +
       ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => D.Adj y x ∧ T.dist r0 y < T.dist r0 x) w c)).filter
         (fun w => ∀ x : W, ¬ (D.Adj w x ∧ T.dist r0 w < T.dist r0 x))).card - 2)
  have hsum_r1 : gD r1 + gU r1 ≤ n + k - 3 :=
    dross_havet_gamma_sum_le_of_leaf_or_mixed hn D hW hT hO r1 (Or.inl hr1_leaf)
  have hex_g : ∃ r0 : W, gD r0 ≤ (n + k - 4) / 2 ∨ gU r0 ≤ (n + k - 4) / 2 := by
    by_cases hlt1 : gD r1 < gU r1
    · exact ⟨r1, Or.inl ((by intros; omega : ∀ a b : ℕ, a < b → a + b ≤ n + k - 3 → a ≤ (n + k - 4) / 2) _ _ hlt1 hsum_r1)⟩
    · by_cases hlt2 : gU r1 < gD r1
      · exact ⟨r1, Or.inr ((by intros; omega : ∀ a b : ℕ, b < a → a + b ≤ n + k - 3 → b ≤ (n + k - 4) / 2) _ _ hlt2 hsum_r1)⟩
      · have heq : gD r1 = gU r1 := (by intros; omega : ∀ a b : ℕ, ¬ a < b → ¬ b < a → a = b) _ _ hlt1 hlt2
        rcases adj_or_rev_of_isOrientation hO hTsr1 with hDsr1 | hDr1s
        · have hlt_s : gD s < gD r1 := dross_havet_gamma_lt_of_in_neighbor D hT hO hDsr1
          exact ⟨s, Or.inl ((by intros; omega : ∀ a b c : ℕ, a < b → b = c → b + c ≤ n + k - 3 → a ≤ (n + k - 4) / 2) _ _ _ hlt_s heq hsum_r1)⟩
        · have hlt_s_raw := dross_havet_gamma_lt_of_in_neighbor Drev hT hOrev hDr1s
          have hgU_eq : ∀ r0 : W, gU r0 =
              (∑ c ∈ 𝒢.filter           (fun c : W =>
                  (∃ x : W, Drev.Adj x c ∧ T.dist r0 c < T.dist r0 x) ∧
                  (∀ p : W, ¬ (Drev.Adj c p ∧ T.dist r0 p < T.dist r0 c))),
                ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => Drev.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).card +
                 ((𝒢.filter           (fun w : W => Relation.ReflTransGen (fun x y => Drev.Adj x y ∧ T.dist r0 y < T.dist r0 x) w c)).filter
                   (fun w => ∀ x : W, ¬ (Drev.Adj x w ∧ T.dist r0 w < T.dist r0 x))).card - 2)) := by
            intro r0
            refine 𝒸                (by ext c; simp only [Drev, 𝒜                , 𝒞              , true_and]) (fun c _ => ?_)
            congr 1
          have hlt_s : gU s < gU r1 := by rw [hgU_eq s, hgU_eq r1]; exact hlt_s_raw
          exact ⟨s, Or.inr ((by intros; omega : ∀ a b c : ℕ, a < c → b = c → b + c ≤ n + k - 3 → a ≤ (n + k - 4) / 2) _ _ _ hlt_s heq hsum_r1)⟩
  have hm' : n + k + (n + k - 4) / 2 ≤ 𝒦            V + 1 :=
    (by intros; omega : ∀ m : ℕ, 2 ≤ n → 1 ≤ k → n + k - 1 + (n + k - 4) / 2 ≤ m → n + k + (n + k - 4) / 2 ≤ m + 1)
      _ hn hk_ge1 hm
  exact dross_havet_embed_of_exists_gamma_le hn D hW hT hO G hG ((n + k - 4) / 2) hm' hex_g

-- Sharpened Dross-Havet Corollary 5: Every oriented tree on n >= 2 vertices with 3k <= n + 3
-- embeds in every tournament on 2n - 2 vertices!
-- (Subsumes ALL k = 2 paths for n >= 3, ALL k = 3 trees for n >= 6 [Ceroi-Havet 2004],
--  ALL k = 4 trees for n >= 9, and ALL 3k <= n [Dross-Havet 2021]!)
theorem embeds_dross_havet_3k_le_n_add_3 {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : 𝒦            W = n) (hTree : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : 𝒦            V = 2 * n - 2) (hG : G.IsTournament)
    (hk : 3 * (𝒢.filter           (fun w : W =>
        (𝒢.filter           (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card ≤ n + 3) :
    Embeds D G :=
  embeds_dross_havet_three_halves hn D hW hTree G hG (by omega)


end Stage2

end ProofWork.DrossHavetStep

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1.H2 := by
  intro n hn10 W _ _ D _ hW hTree _hNotH4 _hk5 _h3k_gt h3k_le _hInt5 V _ _ G _ hV hG
  exact ProofWork.DrossHavetStep.embeds_dross_havet_3k_le_n_add_3 (by omega) D hW hTree G hV hG h3k_le
