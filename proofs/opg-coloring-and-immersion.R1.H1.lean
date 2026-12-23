import OMAReductions.R_opg_coloring_and_immersion_R1
import Mathlib
open Bool renaming and_eq_true → 𝓧,false_eq_true → 𝔩,not_eq_true' → 𝕱,not_eq_true → 𝕲
open Finset renaming univ → 𝒜,card_insert_of_notMem → 𝒞,mem_filter → 𝒥,mem_univ → 𝒦,sum_congr → 𝒩,mem_singleton → 𝒪,sum_le_sum → 𝒬,mem_insert → 𝒯,mem_erase → 𝒰,disjoint_left → 𝒱,card_erase_of_mem → 𝒳,card_le_card → 𝒴,mem_image → 𝒵,add_sum_erase → 𝒶,subset_univ → 𝒸,sum_insert → 𝒹,card_singleton → 𝒽,mem_image_of_mem → 𝒾,sum_le_sum_of_subset → 𝒿,sum_image → 𝓃,mem_insert_of_mem → 𝓅,mem_of_mem_erase → 𝓆,sum_add_distrib → 𝓉,mem_insert_self → 𝓊,mem_sdiff → 𝓌,card_pos → 𝓐,mem_union_left → 𝓑,sum_subtype → 𝓒,sum_eq_zero → 𝓓,notMem_empty → 𝓢,sum_union → 𝓥,card_univ → 𝓦,single_le_sum → 𝓨,mem_union → 𝓪,exists_ne_zero_of_sum_ne_zero → 𝓯,sum_comm → 𝓰,mem_union_right → 𝓲,subset_insert → 𝓵,erase_subset → 𝓶,disjoint_union_left → 𝓸,sum_filter → 𝓺,card_empty → 𝓻,sum_sdiff → 𝓼,mem_inter → 𝓽,notMem_erase → 𝔅,nodup_toList → 𝔇,induction_on → 𝔈,card_le_two → 𝔊,card_eq_sum_card_fiberwise → 𝔎,mem_toList → 𝔏,card_sdiff → 𝔐,card_union_of_disjoint → 𝔒,sum_pair → 𝔓,filter_subset_filter → 𝔔,erase_eq_of_notMem → 𝔚,sum_singleton → 𝔟,inter_eq_left → 𝔡,filter_insert → 𝔢,card_eq_zero → 𝔣,sum_subset → 𝔥,mem_attach → 𝔦,sum_empty → 𝔨,card_bij → 𝔬,sum_ite_eq' → 𝕂,sum_eq_single → 𝕃,sum_boole → 𝕄,pair_comm → 𝕆,not_nonempty_iff_eq_empty → 𝕊,nonempty_iff_ne_empty → 𝕌,length_toList → 𝕍,inter_univ → 𝕎,insert_erase → 𝕏,filter_subset → 𝕐,filter_congr → 𝕒,disjoint_right → 𝕓,coe_toList → 𝕔,card_pair → 𝕕,card_image_of_injective → 𝕖,card_image_le → 𝕗,card_erase_lt_of_mem → 𝕘,card_erase_le → 𝕙,card_eq_two → 𝕚,card_eq_three → 𝕛,card_eq_one → 𝕜,card_attach → 𝕝
open Finset.Subset renaming rfl → 𝔛,refl → 𝔰
open Fintype renaming card → 𝒢,sum_option → 𝔉,card_fin → 𝔑,equivFin → 𝔶,card_subtype → 𝔷,card_pos_iff → 𝔸,card_option → 𝔹,card_congr → 𝔾
open Function renaming Injective → 𝒷,update → 𝓴,update_self → 𝔁,update_of_ne → 𝔜,injective_id → 𝔵
open List renaming getLast?_map → 𝒻,mem_iff_append → 𝓀,getLast?_append_of_ne_nil → 𝓁,head?_map → 𝓇,map_cons → 𝓈,mem_cons → 𝓋,getLast?_concat → 𝓍,head?_append_of_ne_nil → 𝓎,mem_singleton → 𝓖,mem_cons_self → 𝓗,eq_nil_of_length_eq_zero → 𝓙,nodup_cons → 𝓛,count_cons → 𝓜,map_eq_nil_iff → 𝓣,mem_cons_of_mem → 𝓩,length_cons → 𝓫,count_pos_iff → 𝓭,getLast?_singleton → 𝓱,append_assoc → 𝓳,map_congr_left → 𝓷,perm_append_singleton → 𝓹,filter_cons → 𝓾,cons_append → 𝓿,mem_map → 𝔀,head?_cons → 𝔂,mem_of_mem_erase → 𝔃,perm_cons_erase → 𝔄,sum_cons → 𝔍,sum_append → 𝔗,map_append → 𝔘,getLast?_cons_of_ne_nil → 𝔙,getLast? → 𝔞,mem_append_left → 𝔤,count_reverse → 𝔧,reverse_cons → 𝔪,nodup_append → 𝔫,mem_filter → 𝔭,append_nil → 𝔮,map_map → 𝔯,count → 𝔱,nodup_singleton → 𝕞,nodup_nil → 𝕟,nodup_iff_count_le_one → 𝕠,mem_of_head? → 𝕡,mem_of_getLast? → 𝕢,mem_flatMap → 𝕣,map_reverse → 𝕤,map_flatMap → 𝕥,length_map → 𝕦,head?_reverse → 𝕧,getLast?_reverse → 𝕨,flatMap_cons → 𝕩,count_nil → 𝕪,count_map_of_injective → 𝕫,count_eq_zero → 𝕬,count_cons_self → 𝕭,count_append → 𝕮,append_ne_nil_of_right_ne_nil → 𝕯
open Matrix renaming cons_val_zero → 𝓘,cons_val_one → 𝓠,cons_val → 𝓬
open Nat renaming pos_of_ne_zero → 𝒲,zero_le → 𝓚,le_zero → 𝔖
open Option renaming ne_none_iff_exists' → 𝓮,some → 𝓂,some_injective → 𝕀,isSome_iff_exists → 𝕁
open Option.some renaming inj → 𝓏,injEq → 𝓔


-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

/-!
# Coloring and Immersion for `3 ≤ t ≤ 7`

Proof of `OMA.R_opg_coloring_and_immersion_R1.H1`: every finite simple graph `G` with
`χ(G) ≥ t` (`3 ≤ t ≤ 7`) immerses `K_t`.

Follows DeVos, Kawarabayashi, Mohar, and Okamura (2010), *Immersing small complete graphs*,
Ars Math. Contemp. 3, 139–146:
1. Every graph with `χ(G) ≥ t` contains a nonempty induced subgraph of minimum degree `≥ t - 1`.
2. For `t = 3`, minimum degree `≥ 2` directly gives a cycle, hence a `K_3`-immersion.
3. For `t = d + 1` with `d ∈ {3, 4, 5, 6}`, Theorem 4 proves by strong induction on `|V| + 2|E|`
   that every loopless multigraph on `≥ d` vertices with all degrees `≥ d` except possibly one
   special vertex `u`, and at most `d - 2` proper parallel classes all incident to `u`, immerses
   `K_{d+1}`.
-/

namespace OMA.P_opg_coloring_and_immersion_H1

open OMA.S_opg_coloring_and_immersion

/-! ## Module 1: Chromatic Reduction, `t = 3`, and Multigraph Immersion Primitives -/

section ChromaticAndThree
open Classical

/-- Auxiliary: an immersion of `K_t` in an induced subgraph `G.induce S` lifts to `G`. -/
private lemma immersesComplete_of_induce {V : Type} {G : SimpleGraph V} {S : Set V} {t : ℕ}
    (h : ImmersesComplete (G.induce S) t) : ImmersesComplete G t := by
  obtain ⟨φ, hφ, P, hPpath, hPdisj⟩ := h
  let f : G.induce S →g G := SimpleGraph.Embedding.induce S |>.toHom
  have hf_inj : 𝒷                  f := Subtype.val_injective
  refine ⟨fun i => f (φ i), hf_inj.comp hφ, fun i j => (P i j).map f, ?_, ?_⟩
  · intro i j hij
    exact SimpleGraph.Walk.IsPath.map hf_inj (hPpath i j hij)
  · intro i j i' j' hij hij' hne
    dsimp only
    rw [SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_map]
    intro e he1 he2
    rw [𝔀           ] at he1 he2
    obtain ⟨e1, he1m, rfl⟩ := he1
    obtain ⟨e2, he2m, hEq⟩ := he2
    have hmap_inj : 𝒷                  (Sym2.map (⇑f)) := Sym2.map.injective hf_inj
    have : e1 = e2 := hmap_inj hEq.symm
    exact hPdisj i j i' j' hij hij' hne (this ▸ he1m) he2m

/-- Every `S : Finset V` whose induced subgraph is not `(t - 1)`-colorable contains a nonempty
subset `T ⊆ S` of minimum internal degree `≥ t - 1`. -/
private lemma exists_min_deg_subset {V : Type} (G : SimpleGraph V) (t : ℕ) :
    ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n →
      ¬ (G.induce (S : Set V)).Colorable (t - 1) →
      ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ ∀ v ∈ T, t - 1 ≤ (T.filter (G.Adj v)).card := by
  intro n
  induction n with
  | zero =>
    intro S hS hnc
    have hSe : S = ∅ := 𝔣.mp                   (𝔖.mp           hS)
    exfalso
    apply hnc
    refine ⟨SimpleGraph.Coloring.mk (fun x => False.elim (by simpa [hSe] using x.2)) ?_⟩
    intro x _ _
    exact False.elim (by simpa [hSe] using x.2)
  | succ n ih =>
    intro S hS hnc
    by_cases hmin : ∀ v ∈ S, t - 1 ≤ (S.filter (G.Adj v)).card
    · have hne : S.Nonempty := by
        by_contra hempty
        rw [𝕊                               ] at hempty
        apply hnc
        refine ⟨SimpleGraph.Coloring.mk (fun x => False.elim (by simpa [hempty] using x.2)) ?_⟩
        intro x _ _; exact False.elim (by simpa [hempty] using x.2)
      exact ⟨S, 𝔰                  S, hne, hmin⟩
    · push Not at hmin
      obtain ⟨v, hvS, hvdeg⟩ := hmin
      let S' : Finset V := S.erase v
      have hS'card : S'.card ≤ n := by
        dsimp only [S']
        have := 𝕘                           hvS
        omega
      by_cases hnc' : ¬ (G.induce (S' : Set V)).Colorable (t - 1)
      · obtain ⟨T, hTS', hTne, hTmin⟩ := ih S' hS'card hnc'
        exact ⟨T, hTS'.trans (𝓶                   v S), hTne, hTmin⟩
      · push Not at hnc'
        exfalso
        obtain ⟨c⟩ := hnc'
        let nb : Finset V := S'.filter (G.Adj v)
        let used : Finset (Fin (t - 1)) :=
          nb.attach.image (fun x => c ⟨x.1, (𝒥.mp                 x.2).1⟩)
        have hused_lt : used.card < (𝒜           : Finset (Fin (t - 1))).card := by
          have h1 : used.card ≤ nb.attach.card := 𝕗                   
          have h2 : nb.attach.card = nb.card := 𝕝                 
          have h3 : nb.card ≤ (S.filter (G.Adj v)).card :=
            𝒴                   (𝔔                           _ (𝓶                   v S))
          rw [𝓦               , 𝔑               ]
          omega
        have hex : ∃ col : Fin (t - 1), col ∉ used := by
          by_contra hall
          push Not at hall
          have hsub : (𝒜           : Finset (Fin (t - 1))) ⊆ used := fun col _ => hall col
          have := 𝒴                   hsub
          omega
        obtain ⟨col, hcol⟩ := hex
        apply hnc
        refine ⟨SimpleGraph.Coloring.mk
          (fun x => if hx : x.1 = v then col else c ⟨x.1, 𝒰.mpr                ⟨hx, x.2⟩⟩) ?_⟩
        intro x y hxy
        have hadj : G.Adj x.1 y.1 := hxy
        by_cases hx : x.1 = v <;> by_cases hy : y.1 = v
        · rw [hx, hy] at hadj; exact False.elim (G.loopless.irrefl v hadj)
        · simp only [dif_pos hx, dif_neg hy]
          intro heq
          apply hcol
          rw [𝒵               ]
          have hym : y.1 ∈ nb := 𝒥.mpr                 ⟨𝒰.mpr                ⟨hy, y.2⟩, hx ▸ hadj⟩
          exact ⟨⟨y.1, hym⟩, 𝔦                 _ _, heq.symm⟩
        · simp only [dif_neg hx, dif_pos hy]
          intro heq
          apply hcol
          rw [𝒵               ]
          have hxm : x.1 ∈ nb := 𝒥.mpr                 ⟨𝒰.mpr                ⟨hx, x.2⟩, hy ▸ hadj.symm⟩
          exact ⟨⟨x.1, hxm⟩, 𝔦                 _ _, heq⟩
        · simp only [dif_neg hx, dif_neg hy]
          exact c.valid hadj

/-- Chromatic number `≥ t` (`1 ≤ t`) yields a nonempty induced subgraph of minimum degree `≥ t - 1`. -/
private lemma exists_min_deg_of_chromatic {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (ht : 1 ≤ t) (hχ : (t : ℕ∞) ≤ G.chromaticNumber) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, t - 1 ≤ (S.filter (G.Adj v)).card := by
  have hnc : ¬ (G.induce ((𝒜           : Finset V) : Set V)).Colorable (t - 1) := by
    intro ⟨c⟩
    have hcG : G.Colorable (t - 1) :=
      ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, 𝒦               v⟩)
        (fun {a b} hab => c.valid hab)⟩
    have hle : (t : ℕ∞) ≤ ((t - 1 : ℕ) : ℕ∞) := hχ.trans hcG.chromaticNumber_le
    have hnat : t ≤ t - 1 := by exact_mod_cast hle
    omega
  obtain ⟨T, _, hne, hdeg⟩ := exists_min_deg_subset G t (𝒜           : Finset V).card 𝒜           le_rfl hnc
  exact ⟨T, hne, hdeg⟩

/-- Simple-graph adjacency chain on a list of vertices. -/
private def SAdjChain {V : Type} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.Adj a b ∧ SAdjChain G (b :: rest)

private lemma sAdjChain_append_right {V : Type} {G : SimpleGraph V} :
    ∀ {L1 L2 : List V}, SAdjChain G (L1 ++ L2) → SAdjChain G L2
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: b :: rest, _, h => sAdjChain_append_right (L1 := b :: rest) h.2

private lemma sAdjChain_append_left {V : Type} {G : SimpleGraph V} :
    ∀ {L1 L2 : List V}, SAdjChain G (L1 ++ L2) → SAdjChain G L1
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: rest, _, h => ⟨h.1, sAdjChain_append_left (L1 := b :: rest) h.2⟩

/-- Convert a nonempty `SAdjChain` into a `SimpleGraph.Walk` with the same support. -/
private def walkOfSChain {V : Type} {G : SimpleGraph V} :
    ∀ (a : V) (rest : List V) (b : V),
      (a :: rest).getLast? = some b → SAdjChain G (a :: rest) → G.Walk a b
  | a, [], b, hlast, _ => by
    simp only [𝓱                      , 𝓔                ] at hlast
    subst hlast
    exact SimpleGraph.Walk.nil
  | a, c :: rest, b, hlast, hch =>
    SimpleGraph.Walk.cons hch.1 (walkOfSChain c rest b (by simpa using hlast) hch.2)

private lemma walkOfSChain_support {V : Type} {G : SimpleGraph V} :
    ∀ (a : V) (rest : List V) (b : V) (hlast : (a :: rest).getLast? = some b)
      (hch : SAdjChain G (a :: rest)),
      (walkOfSChain a rest b hlast hch).support = a :: rest
  | a, [], b, hlast, _ => by
    simp only [𝓱                      , 𝓔                ] at hlast
    subst hlast; rfl
  | a, c :: rest, b, hlast, hch => by
    simp only [walkOfSChain, SimpleGraph.Walk.support_cons]
    rw [walkOfSChain_support c rest b _ hch.2]

/-- Part 1: Every nonempty finite simple graph of minimum degree `≥ 2` immerses `K_3`. -/
private lemma immerses_three_of_min_deg {V : Type} [Fintype V] (G : SimpleGraph V)
    (hne : Nonempty V) (hmin : ∀ v : V, 2 ≤ (𝒜.filter           (G.Adj v)).card) :
    ImmersesComplete G 3 := by
  -- Extend a simple path `a :: rest` from its head until a neighbor lies in `rest`
  have hcycle : ∃ (a b w : V) (mid : List V),
      a ≠ b ∧ a ≠ w ∧ b ≠ w ∧ G.Adj a b ∧ G.Adj a w ∧
      (b :: mid).Nodup ∧ a ∉ (b :: mid) ∧
      (b :: mid).getLast? = some w ∧ SAdjChain G (b :: mid) := by
    suffices ∀ fuel : ℕ, ∀ (a : V) (rest : List V),
        𝒢            V - (a :: rest).length ≤ fuel →
        (a :: rest).Nodup → SAdjChain G (a :: rest) →
        ∃ (a' b w : V) (mid : List V),
          a' ≠ b ∧ a' ≠ w ∧ b ≠ w ∧ G.Adj a' b ∧ G.Adj a' w ∧
          (b :: mid).Nodup ∧ a' ∉ (b :: mid) ∧
          (b :: mid).getLast? = some w ∧ SAdjChain G (b :: mid) by
      obtain ⟨v0⟩ := hne
      exact this (𝒢            V) v0 [] (by omega) (𝕞                    v0) trivial
    intro fuel
    induction fuel with
    | zero =>
      intro a rest hfuel hnd hch
      have hlen : (a :: rest).length = 𝒢            V := by
        have hle := hnd.length_le_card
        simp only [𝓫               ] at hfuel hle ⊢
        omega
      have hmem_all : ∀ x : V, x ∈ a :: rest := by
        intro x
        by_contra hx
        have hnd' : (x :: a :: rest).Nodup := 𝓛.mpr               ⟨hx, hnd⟩
        have := hnd'.length_le_card
        simp only [𝓫               ] at this hlen
        omega
      cases rest with
      | nil =>
        have h2 := hmin a
        have hlt : (𝒜.filter           (G.Adj a)).card ≤ (𝒜           : Finset V).card :=
          𝒴                   (𝕐                    _ _)
        rw [𝓦               ] at hlt
        simp at hlen
        omega
      | cons b rest' =>
        have h2 := hmin a
        have hex : ∃ w, G.Adj a w ∧ w ≠ b := by
          have hsub : (𝒜.filter           (G.Adj a)).erase b |>.Nonempty := by
            rw [𝕌                           ]
            intro he
            have := 𝕙                    (s := 𝒜.filter           (G.Adj a)) (a := b)
            have h1 : ((𝒜.filter           (G.Adj a)).erase b).card = 0 := by rw [he]; rfl
            by_cases hb : b ∈ 𝒜.filter           (G.Adj a)
            · rw [𝒳                        hb] at h1; omega
            · rw [𝔚                         hb] at h1; omega
          obtain ⟨w, hw⟩ := hsub
          rw [𝒰               , 𝒥                ] at hw
          exact ⟨w, hw.2.2, hw.1⟩
        obtain ⟨w, haw, hwb⟩ := hex
        have hw_mem := hmem_all w
        simp only [𝓋            ] at hw_mem
        have hw_in : w ∈ rest' := by
          rcases hw_mem with rfl | rfl | h
          · exact absurd haw (G.loopless.irrefl w)
          · exact absurd rfl hwb
          · exact h
        obtain ⟨P1, P2, hP⟩ := 𝓀.mp                   hw_in
        have hnd_br : (b :: rest').Nodup := (𝓛.mp               hnd).2
        have ha_not_br : a ∉ b :: rest' := (𝓛.mp               hnd).1
        have hmid_eq : b :: rest' = (b :: P1 ++ [w]) ++ P2 := by simp [hP]
        have hnd_mid : (b :: P1 ++ [w]).Nodup := by
          have := hmid_eq ▸ hnd_br
          exact (𝔫.mp                 this).1
        have ha_not_mid : a ∉ b :: P1 ++ [w] := fun h =>
          ha_not_br (hmid_eq ▸ 𝔤                    P2 h)
        have hch_mid : SAdjChain G (b :: P1 ++ [w]) :=
          sAdjChain_append_left (L2 := P2) (hmid_eq ▸ hch.2)
        refine ⟨a, b, w, P1 ++ [w], G.ne_of_adj hch.1, G.ne_of_adj haw, hwb.symm,
          hch.1, haw, hnd_mid, ha_not_mid, by rw [← 𝓿               , 𝓍                   ], hch_mid⟩
    | succ fuel ih =>
      intro a rest hfuel hnd hch
      cases rest with
      | nil =>
        have h2 := hmin a
        have hne_nb : (𝒜.filter           (G.Adj a)).Nonempty :=
          𝓐.mp               (by omega)
        obtain ⟨w, hw⟩ := hne_nb
        rw [𝒥                ] at hw
        have hwa : w ≠ a := G.ne_of_adj hw.2.symm
        have hnd' : (w :: [a]).Nodup := 𝓛.mpr               ⟨by simp [hwa], hnd⟩
        have hch' : SAdjChain G (w :: [a]) := ⟨hw.2.symm, trivial⟩
        exact ih w [a] (by simp at hfuel ⊢; omega) hnd' hch'
      | cons b rest' =>
        have h2 := hmin a
        have hex : ∃ w, G.Adj a w ∧ w ≠ b := by
          have hsub : ((𝒜.filter           (G.Adj a)).erase b).Nonempty := by
            apply 𝓐.mp              
            by_cases hb : b ∈ 𝒜.filter           (G.Adj a)
            · rw [𝒳                        hb]; omega
            · rw [𝔚                         hb]; omega
          obtain ⟨w, hw⟩ := hsub
          rw [𝒰               , 𝒥                ] at hw
          exact ⟨w, hw.2.2, hw.1⟩
        obtain ⟨w, haw, hwb⟩ := hex
        by_cases hwin : w ∈ rest'
        · obtain ⟨P1, P2, hP⟩ := 𝓀.mp                   hwin
          have hnd_br : (b :: rest').Nodup := (𝓛.mp               hnd).2
          have ha_not_br : a ∉ b :: rest' := (𝓛.mp               hnd).1
          have hmid_eq : b :: rest' = (b :: P1 ++ [w]) ++ P2 := by simp [hP]
          have hnd_mid : (b :: P1 ++ [w]).Nodup :=
            (𝔫.mp                 (hmid_eq ▸ hnd_br)).1
          have ha_not_mid : a ∉ b :: P1 ++ [w] := fun h =>
            ha_not_br (hmid_eq ▸ 𝔤                    P2 h)
          have hch_mid : SAdjChain G (b :: P1 ++ [w]) :=
            sAdjChain_append_left (L2 := P2) (hmid_eq ▸ hch.2)
          exact ⟨a, b, w, P1 ++ [w], G.ne_of_adj hch.1, G.ne_of_adj haw, hwb.symm,
            hch.1, haw, hnd_mid, ha_not_mid, by rw [← 𝓿               , 𝓍                   ], hch_mid⟩
        · have hw_not : w ∉ a :: b :: rest' := by
            simp only [𝓋            , not_or]
            exact ⟨G.ne_of_adj haw.symm, hwb, hwin⟩
          have hnd' : (w :: a :: b :: rest').Nodup := 𝓛.mpr               ⟨hw_not, hnd⟩
          have hch' : SAdjChain G (w :: a :: b :: rest') := ⟨haw.symm, hch⟩
          exact ih w (a :: b :: rest') (by simp at hfuel ⊢; omega) hnd' hch'
  obtain ⟨a, b, w, mid, hab, haw, hbw, hadj_ab, hadj_aw, hnd_mid, ha_not, hlast_mid, hch_mid⟩ := hcycle
  let φ : Fin 3 → V := ![a, b, w]
  have hφ : 𝒷                  φ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [φ] at hij ⊢
    all_goals first | exact absurd hij hab | exact absurd hij haw | exact absurd hij hbw
                    | exact absurd hij.symm hab | exact absurd hij.symm haw | exact absurd hij.symm hbw
  let W01 : G.Walk a b := SimpleGraph.Walk.cons hadj_ab SimpleGraph.Walk.nil
  let W02 : G.Walk a w := SimpleGraph.Walk.cons hadj_aw SimpleGraph.Walk.nil
  let W12 : G.Walk b w := walkOfSChain b mid w hlast_mid hch_mid
  have hP01 : W01.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hab])
  have hP02 : W02.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [haw])
  have hP12 : W12.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, walkOfSChain_support]
    exact hnd_mid
  let P : ∀ i j : Fin 3, G.Walk (φ i) (φ j) := fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => W01
    | ⟨0, _⟩, ⟨2, _⟩ => W02
    | ⟨1, _⟩, ⟨2, _⟩ => W12
    | ⟨1, _⟩, ⟨0, _⟩ => W01.reverse
    | ⟨2, _⟩, ⟨0, _⟩ => W02.reverse
    | ⟨2, _⟩, ⟨1, _⟩ => W12.reverse
    | ⟨0, _⟩, ⟨0, _⟩ => SimpleGraph.Walk.nil
    | ⟨1, _⟩, ⟨1, _⟩ => SimpleGraph.Walk.nil
    | ⟨2, _⟩, ⟨2, _⟩ => SimpleGraph.Walk.nil
  have ha_not_W12 : ∀ e ∈ W12.edges, a ∉ e := by
    have haux : ∀ {u v : V} (W : G.Walk u v) (e : Sym2 V), e ∈ W.edges → a ∈ e → a ∈ W.support := by
      intro u v W
      induction W with
      | nil => intro e he; simp at he
      | cons hadj W' ih =>
        intro e he hae
        simp only [SimpleGraph.Walk.edges_cons, 𝓋            ] at he
        rcases he with rfl | he'
        · simp only [Sym2.mem_iff] at hae
          rw [SimpleGraph.Walk.support_cons]
          rcases hae with rfl | rfl
          · exact 𝓗                 
          · exact 𝓩                    _ (SimpleGraph.Walk.start_mem_support _)
        · rw [SimpleGraph.Walk.support_cons]
          exact 𝓩                    _ (ih e he' hae)
    intro e he hae
    have hmem : a ∈ W12.support := haux W12 e he hae
    rw [walkOfSChain_support] at hmem
    exact ha_not hmem
  have hW01_edges : W01.edges = [s(a, b)] := rfl
  have hW02_edges : W02.edges = [s(a, w)] := rfl
  refine ⟨φ, hφ, P, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact hP01
    · exact hP02
    · exact hP12
  · intro i j i' j' hij hij' hne
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp at hij hij' hne
    · intro e h1 h2
      change e ∈ W01.edges at h1; change e ∈ W02.edges at h2
      rw [hW01_edges, 𝓖                 ] at h1
      rw [hW02_edges, 𝓖                 ] at h2
      rw [h1, Sym2.eq_iff] at h2
      rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact hbw h
      · exact haw h
    · intro e h1 h2
      change e ∈ W01.edges at h1; change e ∈ W12.edges at h2
      rw [hW01_edges, 𝓖                 ] at h1
      exact ha_not_W12 e h2 (h1 ▸ Sym2.mem_mk_left a b)
    · intro e h1 h2
      change e ∈ W02.edges at h1; change e ∈ W01.edges at h2
      rw [hW02_edges, 𝓖                 ] at h1
      rw [hW01_edges, 𝓖                 ] at h2
      rw [h1, Sym2.eq_iff] at h2
      rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact hbw h.symm
      · exact hab h
    · intro e h1 h2
      change e ∈ W02.edges at h1; change e ∈ W12.edges at h2
      rw [hW02_edges, 𝓖                 ] at h1
      exact ha_not_W12 e h2 (h1 ▸ Sym2.mem_mk_left a w)
    · intro e h1 h2
      change e ∈ W12.edges at h1; change e ∈ W01.edges at h2
      rw [hW01_edges, 𝓖                 ] at h2
      exact ha_not_W12 e h1 (h2 ▸ Sym2.mem_mk_left a b)
    · intro e h1 h2
      change e ∈ W12.edges at h1; change e ∈ W02.edges at h2
      rw [hW02_edges, 𝓖                 ] at h2
      exact ha_not_W12 e h1 (h2 ▸ Sym2.mem_mk_left a w)

end ChromaticAndThree

/-! ## Multigraph Immersion Framework -/

section MultigraphCore
open Classical

/-- Finite loopless multigraph on vertex type `V`. -/
private structure MGraph (V : Type) where
  mult : V → V → ℕ
  symm : ∀ x y, mult x y = mult y x
  loopless : ∀ x, mult x x = 0

namespace MGraph

private def adj {V : Type} (G : MGraph V) (x y : V) : Prop := 0 < G.mult x y

private lemma adj_symm {V : Type} {G : MGraph V} {x y : V} (h : G.adj x y) : G.adj y x := by
  simpa [adj, G.symm x y] using h

private lemma adj_ne {V : Type} {G : MGraph V} {x y : V} (h : G.adj x y) : x ≠ y := by
  intro heq; subst heq; simp [adj, G.loopless] at h

private def emult {V : Type} (G : MGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨G.mult, G.symm⟩

@[simp]
private lemma emult_mk {V : Type} (G : MGraph V) (x y : V) : G.emult s(x, y) = G.mult x y := rfl

private def deg {V : Type} [Fintype V] (G : MGraph V) (v : V) : ℕ :=
  ∑ w : V, G.mult v w

private def nbhd {V : Type} [Fintype V] (G : MGraph V) (v : V) : Finset V :=
  𝒜.filter           (fun w => 0 < G.mult v w)

private def edgeSum {V : Type} [Fintype V] (G : MGraph V) : ℕ :=
  ∑ v : V, G.deg v

private def parClasses {V : Type} [Fintype V] (G : MGraph V) (u : V) : Finset V :=
  𝒜.filter           (fun v => 2 ≤ G.mult u v)

private lemma mem_nbhd {V : Type} [Fintype V] {G : MGraph V} {v w : V} :
    w ∈ G.nbhd v ↔ 0 < G.mult v w := by
  simp [nbhd]

private lemma not_mem_nbhd_self {V : Type} [Fintype V] (G : MGraph V) (v : V) :
    v ∉ G.nbhd v := by
  simp [nbhd, G.loopless]

private lemma mem_parClasses {V : Type} [Fintype V] {G : MGraph V} {u v : V} :
    v ∈ G.parClasses u ↔ 2 ≤ G.mult u v := by
  simp [parClasses]

private lemma two_mul_parClasses_le_deg {V : Type} [Fintype V] (G : MGraph V) (u : V) :
    2 * (G.parClasses u).card ≤ G.deg u := by
  calc 2 * (G.parClasses u).card
      = ∑ _v ∈ G.parClasses u, 2 := by simp [mul_comm]
    _ ≤ ∑ v ∈ G.parClasses u, G.mult u v := 𝒬                 (fun v hv => mem_parClasses.mp hv)
    _ ≤ ∑ v ∈ (𝒜           : Finset V), G.mult u v :=
        𝒿                           (𝒸                  _)

private lemma deg_eq_sum_nbhd {V : Type} [Fintype V] (G : MGraph V) (v : V) :
    G.deg v = ∑ w ∈ G.nbhd v, G.mult v w := by
  unfold deg
  symm
  apply 𝔥                 (𝒸                  _)
  intro w _ hw
  rw [mem_nbhd] at hw
  omega

private lemma nbhd_card_le_deg {V : Type} [Fintype V] (G : MGraph V) (v : V) :
    (G.nbhd v).card ≤ G.deg v := by
  rw [deg_eq_sum_nbhd]
  calc (G.nbhd v).card = ∑ _w ∈ G.nbhd v, 1 := by simp
    _ ≤ ∑ w ∈ G.nbhd v, G.mult v w := 𝒬                 (fun w hw => mem_nbhd.mp hw)

private lemma deg_eq_nbhd_card_of_simple_at {V : Type} [Fintype V] {G : MGraph V} {v : V}
    (h : ∀ w, G.mult v w ≤ 1) : G.deg v = (G.nbhd v).card := by
  rw [deg_eq_sum_nbhd]
  calc ∑ w ∈ G.nbhd v, G.mult v w = ∑ _w ∈ G.nbhd v, 1 :=
        𝒩                rfl (fun w hw => by have h1 := mem_nbhd.mp hw; have h2 := h w; omega)
    _ = (G.nbhd v).card := by simp

private noncomputable def ofSimple {V : Type} (G : SimpleGraph V) : MGraph V where
  mult x y := if G.Adj x y then 1 else 0
  symm x y := by by_cases h : G.Adj x y <;> simp [h, SimpleGraph.adj_comm]
  loopless x := by simp

private def induceSub {V : Type} (G : MGraph V) (P : V → Prop) : MGraph {x : V // P x} where
  mult x y := G.mult x.1 y.1
  symm x y := G.symm x.1 y.1
  loopless x := G.loopless x.1

private noncomputable def delEdge {V : Type} (G : MGraph V) (a b : V) : MGraph V where
  mult x y := if s(x, y) = s(a, b) then G.mult x y - 1 else G.mult x y
  symm x y := by
    have hs : s(x, y) = s(y, x) := Sym2.eq_swap
    rw [hs, G.symm x y]
  loopless x := by
    split_ifs <;> simp [G.loopless]

private noncomputable def lift {V : Type} (G : MGraph V) (v a b : V) : MGraph V where
  mult x y :=
    if x = y then 0
    else if s(x, y) = s(a, v) then G.mult x y - 1
    else if s(x, y) = s(v, b) then G.mult x y - 1
    else if s(x, y) = s(a, b) then G.mult x y + 1
    else G.mult x y
  symm x y := by
    have hs : s(x, y) = s(y, x) := Sym2.eq_swap
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [if_neg hxy, if_neg hyx, hs, G.symm x y]
  loopless x := by simp

private def contract {V : Type} [Fintype V] (G : MGraph V) (X : Finset V) :
    MGraph (Option {q : V // q ∉ X}) where
  mult x y :=
    match x, y with
    | none, none => 0
    | none, some q => ∑ p ∈ X, G.mult p q.1
    | some p, none => ∑ q ∈ X, G.mult p.1 q
    | some p, some q => G.mult p.1 q.1
  symm x y := by
    cases x <;> cases y <;> simp [G.symm]
  loopless x := by
    cases x with
    | none => rfl
    | some p => exact G.loopless p.1

/-! ### Degree and `edgeSum` formulas for `delEdge`, `lift`, `induceSub`, `contract` -/

private lemma delEdge_le {V : Type} (G : MGraph V) (a b x y : V) :
    (G.delEdge a b).mult x y ≤ G.mult x y := by
  dsimp [delEdge]; split_ifs <;> omega

private lemma delEdge_deg {V : Type} [Fintype V] (G : MGraph V) {a b : V}
    (hab : a ≠ b) (hmult : 1 ≤ G.mult a b) (z : V) :
    (G.delEdge a b).deg z = if z = a ∨ z = b then G.deg z - 1 else G.deg z := by
  unfold deg delEdge
  dsimp only
  by_cases hza : z = a
  · subst hza
    rw [if_pos (Or.inl rfl)]
    have hsum := 𝒶                    (s := (𝒜           : Finset V))
      (f := fun w => if s(z, w) = s(z, b) then G.mult z w - 1 else G.mult z w) (a := b) (𝒦               b)
    have hsumG := 𝒶                    (s := (𝒜           : Finset V))
      (f := fun w => G.mult z w) (a := b) (𝒦               b)
    have hrest : ∑ w ∈ 𝒜.erase           b,
        (if s(z, w) = s(z, b) then G.mult z w - 1 else G.mult z w) =
        ∑ w ∈ 𝒜.erase           b, G.mult z w := by
      apply 𝒩                rfl
      intro w hw
      have hwb : w ≠ b := (𝒰.mp                hw).1
      have hne : s(z, w) ≠ s(z, b) := by
        rw [ne_eq, Sym2.eq_iff]; push Not
        exact ⟨fun _ => hwb, fun h => absurd h hab⟩
      simp [hne]
    simp only [↓reduceIte] at hsum
    omega
  · by_cases hzb : z = b
    · subst hzb
      rw [if_pos (Or.inr rfl)]
      have hsum := 𝒶                    (s := (𝒜           : Finset V))
        (f := fun w => if s(z, w) = s(a, z) then G.mult z w - 1 else G.mult z w) (a := a) (𝒦               a)
      have hsumG := 𝒶                    (s := (𝒜           : Finset V))
        (f := fun w => G.mult z w) (a := a) (𝒦               a)
      have hrest : ∑ w ∈ 𝒜.erase           a,
          (if s(z, w) = s(a, z) then G.mult z w - 1 else G.mult z w) =
          ∑ w ∈ 𝒜.erase           a, G.mult z w := by
        apply 𝒩                rfl
        intro w hw
        have hwa : w ≠ a := (𝒰.mp                hw).1
        have hne : s(z, w) ≠ s(a, z) := by
          rw [ne_eq, Sym2.eq_iff]; push Not
          exact ⟨fun h => absurd h.symm hab, fun _ => hwa⟩
        simp [hne]
      have hsym : s(z, a) = s(a, z) := Sym2.eq_swap
      simp only [hsym, ↓reduceIte] at hsum
      have hba : 1 ≤ G.mult z a := by rwa [G.symm]
      omega
    · rw [if_neg (by tauto)]
      apply 𝒩                rfl
      intro w _
      have hne : s(z, w) ≠ s(a, b) := by
        rw [ne_eq, Sym2.eq_iff]; push Not
        exact ⟨fun h => absurd h hza, fun h => absurd h hzb⟩
      simp [hne]

private lemma delEdge_edgeSum {V : Type} [Fintype V] (G : MGraph V) {a b : V}
    (hab : a ≠ b) (hmult : 1 ≤ G.mult a b) :
    (G.delEdge a b).edgeSum + 2 = G.edgeSum := by
  unfold edgeSum
  have h1 : ∀ z : V, (G.delEdge a b).deg z + (if z = a ∨ z = b then 1 else 0) = G.deg z := by
    intro z
    rw [delEdge_deg G hab hmult z]
    split_ifs with hz
    · rcases hz with hza | hzb
      · subst z
        have hle : G.mult a b ≤ G.deg a := 𝓨                    (fun _ _ => 𝓚           _) (𝒦               b)
        omega
      · subst z
        have hle : G.mult b a ≤ G.deg b := 𝓨                    (fun _ _ => 𝓚           _) (𝒦               a)
        rw [G.symm] at hle; omega
    · omega
  have hsum : ∑ z : V, ((G.delEdge a b).deg z + (if z = a ∨ z = b then 1 else 0)) = ∑ z : V, G.deg z :=
    𝒩                rfl (fun z _ => h1 z)
  rw [𝓉                     ] at hsum
  have h2 : ∑ z : V, (if z = a ∨ z = b then (1 : ℕ) else 0) = 2 := by
    have hfilt : (𝒜.filter           (fun z : V => z = a ∨ z = b)) = {a, b} := by
      ext z; simp
    rw [← 𝓺                , hfilt, 𝔓               hab]
  omega

private lemma lift_mult_av {V : Type} (G : MGraph V) {v a b : V} (hav : a ≠ v) :
    (G.lift v a b).mult a v = G.mult a v - 1 := by
  simp only [lift, if_neg hav, ↓reduceIte]

private lemma lift_mult_vb {V : Type} (G : MGraph V) {v a b : V} (hvb : v ≠ b) (hab : a ≠ b) :
    (G.lift v a b).mult v b = G.mult v b - 1 := by
  have hne : s(v, b) ≠ s(a, v) := by
    rw [ne_eq, Sym2.eq_iff]; push Not
    exact ⟨fun _ => hvb.symm, fun _ => hab.symm⟩
  simp only [lift, if_neg hvb, if_neg hne, ↓reduceIte]

private lemma lift_mult_ab {V : Type} (G : MGraph V) {v a b : V}
    (hav : a ≠ v) (hvb : v ≠ b) (hab : a ≠ b) :
    (G.lift v a b).mult a b = G.mult a b + 1 := by
  have h1 : s(a, b) ≠ s(a, v) := by
    rw [ne_eq, Sym2.eq_iff]; push Not
    exact ⟨fun _ => hvb.symm, fun h => absurd h hav⟩
  have h2 : s(a, b) ≠ s(v, b) := by
    rw [ne_eq, Sym2.eq_iff]; push Not
    exact ⟨fun h => absurd h hav, fun _ => hvb.symm⟩
  simp only [lift, if_neg hab, if_neg h1, if_neg h2, ↓reduceIte]

private lemma lift_mult_other {V : Type} (G : MGraph V) {v a b x y : V}
    (h1 : s(x, y) ≠ s(a, v)) (h2 : s(x, y) ≠ s(v, b)) (h3 : s(x, y) ≠ s(a, b)) :
    (G.lift v a b).mult x y = G.mult x y := by
  by_cases hxy : x = y
  · subst hxy; simp [lift, G.loopless]
  · simp only [lift, if_neg hxy, if_neg h1, if_neg h2, if_neg h3]

private lemma lift_deg {V : Type} [Fintype V] (G : MGraph V) {v a b : V}
    (hav : a ≠ v) (hvb : v ≠ b) (hab : a ≠ b)
    (hm1 : 1 ≤ G.mult a v) (hm2 : 1 ≤ G.mult v b) (z : V) :
    (G.lift v a b).deg z = if z = v then G.deg v - 2 else G.deg z := by
  have hS_sub : ({a, b, v} : Finset V) ⊆ 𝒜           := 𝒸                  _
  have hsplit : ∀ f : V → ℕ, ∑ w : V, f w = f a + f b + f v + ∑ w ∈ 𝒜           \ {a, b, v}, f w := by
    intro f
    have h1 := (𝓼                hS_sub (f := f)).symm
    have h2 : ∑ w ∈ ({a, b, v} : Finset V), f w = f a + f b + f v := by
      rw [𝒹                 (by simp [hab, hav]), 𝒹                 (by simp [hvb.symm]), 𝔟                   ]
      omega
    omega
  have hrest : ∀ z : V, ∑ w ∈ 𝒜           \ {a, b, v}, (G.lift v a b).mult z w =
      ∑ w ∈ 𝒜           \ {a, b, v}, G.mult z w := by
    intro z
    apply 𝒩                rfl
    intro w hw
    simp only [𝓌               , 𝒦              , 𝒯                , 𝒪                   , true_and, not_or] at hw
    apply lift_mult_other
    · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hw.2.2, fun _ => hw.1⟩
    · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hw.2.1, fun _ => hw.2.2⟩
    · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hw.2.1, fun _ => hw.1⟩
  unfold deg
  by_cases hzv : z = v
  · subst hzv
    rw [if_pos rfl, hsplit (fun w => (G.lift z a b).mult z w), hsplit (fun w => G.mult z w), hrest z]
    have hma : (G.lift z a b).mult z a = G.mult a z - 1 := by
      rw [(G.lift z a b).symm]; exact lift_mult_av G hav
    have hmb : (G.lift z a b).mult z b = G.mult z b - 1 := lift_mult_vb G hvb hab
    have hmz : (G.lift z a b).mult z z = 0 := (G.lift z a b).loopless z
    have hGz : G.mult z z = 0 := G.loopless z
    have hGza : G.mult z a = G.mult a z := G.symm z a
    rw [hma, hmb, hmz, hGz, hGza]
    omega
  · rw [if_neg hzv, hsplit (fun w => (G.lift v a b).mult z w), hsplit (fun w => G.mult z w), hrest z]
    by_cases hza : z = a
    · subst hza
      have hma : (G.lift v z b).mult z z = 0 := (G.lift v z b).loopless z
      have hGa : G.mult z z = 0 := G.loopless z
      have hmb : (G.lift v z b).mult z b = G.mult z b + 1 := lift_mult_ab G hav hvb hab
      have hmv : (G.lift v z b).mult z v = G.mult z v - 1 := lift_mult_av G hav
      rw [hma, hGa, hmb, hmv]; omega
    · by_cases hzb : z = b
      · subst hzb
        have hma : (G.lift v a z).mult z a = G.mult a z + 1 := by
          rw [(G.lift v a z).symm]; exact lift_mult_ab G hav hvb hab
        have hmb : (G.lift v a z).mult z z = 0 := (G.lift v a z).loopless z
        have hGb : G.mult z z = 0 := G.loopless z
        have hmv : (G.lift v a z).mult z v = G.mult v z - 1 := by
          rw [(G.lift v a z).symm]; exact lift_mult_vb G hvb hab
        have hGza : G.mult z a = G.mult a z := G.symm z a
        have hGzv : G.mult z v = G.mult v z := G.symm z v
        rw [hma, hmb, hGb, hmv, hGza, hGzv]; omega
      · have h1 : (G.lift v a b).mult z a = G.mult z a := by
          apply lift_mult_other
          · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hza, fun h => absurd h hzv⟩
          · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hzv, fun h => absurd h hzb⟩
          · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hza, fun h => absurd h hzb⟩
        have h2 : (G.lift v a b).mult z b = G.mult z b := by
          apply lift_mult_other
          · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hza, fun h => absurd h hzv⟩
          · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hzv, fun h => absurd h hzb⟩
          · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hza, fun h => absurd h hzb⟩
        have h3 : (G.lift v a b).mult z v = G.mult z v := by
          apply lift_mult_other
          · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hza, fun h => absurd h hzv⟩
          · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hzv, fun h => absurd h hzb⟩
          · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hza, fun h => absurd h hzb⟩
        rw [h1, h2, h3]

private lemma lift_edgeSum {V : Type} [Fintype V] (G : MGraph V) {v a b : V}
    (hav : a ≠ v) (hvb : v ≠ b) (hab : a ≠ b)
    (hm1 : 1 ≤ G.mult a v) (hm2 : 1 ≤ G.mult v b) :
    (G.lift v a b).edgeSum + 2 = G.edgeSum := by
  unfold edgeSum
  have hv2 : 2 ≤ G.deg v := by
    have h1 : G.mult v a + G.mult v b ≤ G.deg v := by
      unfold deg
      have hsub : ({a, b} : Finset V) ⊆ 𝒜           := 𝒸                  _
      calc G.mult v a + G.mult v b
          = ∑ w ∈ ({a, b} : Finset V), G.mult v w := by rw [𝔓               hab]
        _ ≤ ∑ w ∈ 𝒜          , G.mult v w := 𝒿                           hsub
    rw [G.symm v a] at h1; omega
  have hstep : ∀ z : V, (G.lift v a b).deg z + (if z = v then 2 else 0) = G.deg z := by
    intro z
    rw [lift_deg G hav hvb hab hm1 hm2 z]
    split_ifs with h
    · subst h; omega
    · omega
  have hsum : ∑ z : V, ((G.lift v a b).deg z + (if z = v then 2 else 0)) = ∑ z : V, G.deg z :=
    𝒩                rfl (fun z _ => hstep z)
  rw [𝓉                     ] at hsum
  simp only [𝕂                 , 𝒦              , ↓reduceIte] at hsum
  omega

private lemma induceSub_edgeSum_le {V : Type} [Fintype V] (G : MGraph V) (P : V → Prop) [DecidablePred P] :
    (G.induceSub P).edgeSum ≤ G.edgeSum := by
  unfold edgeSum deg induceSub
  dsimp only
  have hsub_le : ∀ f : V → ℕ, (∑ x : {v : V // P v}, f x.1) ≤ ∑ x : V, f x := by
    intro f
    have h1 : ∑ x ∈ 𝒜.filter           P, f x = ∑ x : {v : V // P v}, f x.1 :=
      𝓒                  (𝒜.filter           P) (by intro x; simp) f
    rw [← h1]
    exact 𝒿                           (𝒸                  _)
  calc ∑ x : {v : V // P v}, ∑ y : {v : V // P v}, G.mult x.1 y.1
      ≤ ∑ x : {v : V // P v}, ∑ y : V, G.mult x.1 y := by
        apply 𝒬                ; intro x _
        exact hsub_le (fun y => G.mult x.1 y)
    _ ≤ ∑ x : V, ∑ y : V, G.mult x y :=
        hsub_le (fun x => ∑ y : V, G.mult x y)

private lemma contract_deg_some {V : Type} [Fintype V] (G : MGraph V) (X : Finset V)
    (q : {v : V // v ∉ X}) :
    (G.contract X).deg (some q) = G.deg q.1 := by
  unfold deg contract
  rw [𝔉                 ]
  dsimp only
  have hsub : ∑ p : {v : V // v ∉ X}, G.mult q.1 p.1 = ∑ p ∈ 𝒜           \ X, G.mult q.1 p :=
    (𝓒                  (𝒜           \ X) (by intro x; simp) (fun p => G.mult q.1 p)).symm
  rw [hsub]
  have hsplit := 𝓼                (s₁ := X) (s₂ := 𝒜          ) (f := fun p => G.mult q.1 p) (𝒸                  X)
  omega

private lemma contract_deg_none {V : Type} [Fintype V] (G : MGraph V) (X : Finset V) :
    (G.contract X).deg none = ∑ p ∈ X, ∑ q ∈ 𝒜           \ X, G.mult p q := by
  unfold deg contract
  rw [𝔉                 ]
  dsimp only
  simp only [zero_add]
  rw [𝓰              ]
  apply 𝒩                rfl
  intro p _
  exact (𝓒                  (𝒜           \ X) (by intro x; simp) (fun q => G.mult p q)).symm

private lemma contract_edgeSum_le {V : Type} [Fintype V] (G : MGraph V) (X : Finset V) :
    (G.contract X).edgeSum ≤ G.edgeSum := by
  unfold edgeSum
  rw [𝔉                 , contract_deg_none]
  have hsome : ∑ q : {v : V // v ∉ X}, (G.contract X).deg (some q) =
      ∑ q ∈ 𝒜           \ X, G.deg q := by
    trans ∑ q : {v : V // v ∉ X}, G.deg q.1
    · exact 𝒩                rfl (fun q _ => contract_deg_some G X q)
    · exact (𝓒                  (𝒜           \ X) (by intro x; simp) (fun q => G.deg q)).symm
  rw [hsome]
  have hX : ∑ p ∈ X, ∑ q ∈ 𝒜           \ X, G.mult p q ≤ ∑ p ∈ X, G.deg p := by
    apply 𝒬                
    intro p _
    exact 𝒿                           (𝒸                  _)
  have hsplit := 𝓼                (s₁ := X) (s₂ := 𝒜          ) (f := fun p => G.deg p) (𝒸                  X)
  omega

end MGraph

/-! ### Walk Lists, `MImmersesComplete`, and Core Immersion-Preserving Lemmas -/

private def listEdges {V : Type} : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: listEdges (b :: rest)

private def MAdjChain {V : Type} (G : MGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => 0 < G.mult a b ∧ MAdjChain G (b :: rest)

private def MIsWalk {V : Type} (G : MGraph V) (a b : V) (L : List V) : Prop :=
  L.head? = some a ∧ L.getLast? = some b ∧ MAdjChain G L

private def ltPairs (t : ℕ) : Finset (Fin t × Fin t) :=
  𝒜.filter           (fun p => p.1 < p.2)

/-- Multigraph immersion of `K_t`: injective branch map `φ` and edge-capacity-respecting walks. -/
private def MImmersesComplete {V : Type} (G : MGraph V) (t : ℕ) : Prop :=
  ∃ φ : Fin t → V, 𝒷                  φ ∧
    ∃ P : Fin t → Fin t → List V,
      (∀ i j, i < j → MIsWalk G (φ i) (φ j) (P i j)) ∧
      (∀ e : Sym2 V, (∑ p ∈ ltPairs t, (listEdges (P p.1 p.2)).count e) ≤ G.emult e)

private lemma exists_snoc {α : Type} : ∀ {L : List α}, L ≠ [] → ∃ A x, L = A ++ [x]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨A, x, h⟩ := exists_snoc (L := b :: rest) (by simp)
    exact ⟨a :: A, x, by simp [h]⟩

private lemma listEdges_map {V W : Type} (f : V → W) :
    ∀ L : List V, listEdges (L.map f) = (listEdges L).map (Sym2.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simpa [𝓈            , listEdges] using listEdges_map f (b :: rest)

private lemma mAdjChain_map {V W : Type} {G' : MGraph V} {G : MGraph W} (f : V → W)
    (hle : ∀ x y, G'.mult x y ≤ G.mult (f x) (f y)) :
    ∀ {L : List V}, MAdjChain G' L → MAdjChain G (L.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: _, h =>
    ⟨lt_of_lt_of_le h.1 (hle a b), mAdjChain_map f hle h.2⟩

private lemma listEdges_append_cons {V : Type} :
    ∀ (A : List V) (x : V) (B : List V),
      listEdges (A ++ x :: B) = listEdges (A ++ [x]) ++ listEdges (x :: B)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, x, B => by
    simpa [𝓿               , listEdges] using listEdges_append_cons (b :: rest) x B

private lemma listEdges_reverse {V : Type} :
    ∀ L : List V, listEdges L.reverse = (listEdges L).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have h1 : (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] := by simp
    have h2 : listEdges ((b :: rest).reverse ++ [a]) =
        listEdges (b :: rest).reverse ++ [s(b, a)] := by
      have hne : (b :: rest).reverse ≠ [] := by simp
      obtain ⟨init, last, hEq⟩ := exists_snoc hne
      have hlast : last = b := by
        have := congrArg 𝔞             hEq
        simp at this
        exact this.symm
      subst last
      rw [hEq]
      have : init ++ [b] ++ [a] = init ++ b :: [a] := by simp
      rw [this, listEdges_append_cons]
      simp [listEdges]
    rw [h1, h2, listEdges_reverse (b :: rest), listEdges, 𝔪                , Sym2.eq_swap]

private lemma count_listEdges_reverse {V : Type} (L : List V) (e : Sym2 V) :
    (listEdges L.reverse).count e = (listEdges L).count e := by
  rw [listEdges_reverse, 𝔧                 ]

private lemma mAdjChain_reverse {V : Type} {G : MGraph V} :
    ∀ {L : List V}, MAdjChain G L → MAdjChain G L.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    have hrec := mAdjChain_reverse h.2
    have h1 : (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] := by simp
    rw [h1]
    have hne : (b :: rest).reverse ≠ [] := by simp
    obtain ⟨init, last, hEq⟩ := exists_snoc hne
    have hlast : last = b := by
      have := congrArg 𝔞             hEq; simp at this; exact this.symm
    subst last
    rw [hEq] at hrec ⊢
    have haux : ∀ M : List V, MAdjChain G (M ++ [b]) → 0 < G.mult b a → MAdjChain G ((M ++ [b]) ++ [a]) := by
      intro M
      induction M with
      | nil => intro _ hba; exact ⟨hba, trivial⟩
      | cons x t ih =>
        intro hM hba
        cases t with
        | nil => exact ⟨hM.1, hba, trivial⟩
        | cons y t' => exact ⟨hM.1, ih hM.2 hba⟩
    exact haux init hrec (by rw [G.symm]; exact h.1)

private lemma mAdjChain_append_cons {V : Type} {G : MGraph V} :
    ∀ (A : List V) (x : V) (B : List V),
      MAdjChain G (A ++ [x]) → MAdjChain G (x :: B) → MAdjChain G (A ++ x :: B)
  | [], _, _, _, hB => hB
  | [_], _, _, hA, hB => ⟨hA.1, hB⟩
  | _ :: b :: rest, x, B, hA, hB => ⟨hA.1, mAdjChain_append_cons (b :: rest) x B hA.2 hB⟩

/-- Convert a multigraph walk in `ofSimple G` to a `SimpleGraph.Walk` with identical `.edges`. -/
private def walkOfOfSimple {V : Type} {G : SimpleGraph V} :
    ∀ (a : V) (rest : List V) (b : V),
      (a :: rest).getLast? = some b → MAdjChain (MGraph.ofSimple G) (a :: rest) → G.Walk a b
  | a, [], b, hlast, _ => by
    simp only [𝓱                      , 𝓔                ] at hlast
    subst hlast; exact SimpleGraph.Walk.nil
  | a, c :: rest, b, hlast, hch =>
    have hac : G.Adj a c := by
      have h1 := hch.1
      dsimp [MGraph.ofSimple] at h1
      split_ifs at h1 with hadj
      · exact hadj
      · omega
    SimpleGraph.Walk.cons hac (walkOfOfSimple c rest b (by simpa using hlast) hch.2)

private lemma walkOfOfSimple_edges {V : Type} {G : SimpleGraph V} :
    ∀ (a : V) (rest : List V) (b : V) (hlast : (a :: rest).getLast? = some b)
      (hch : MAdjChain (MGraph.ofSimple G) (a :: rest)),
      (walkOfOfSimple a rest b hlast hch).edges = listEdges (a :: rest)
  | a, [], b, hlast, _ => by
    simp only [𝓱                      , 𝓔                ] at hlast
    subst hlast; rfl
  | a, c :: rest, b, hlast, hch => by
    simp only [walkOfOfSimple, SimpleGraph.Walk.edges_cons, listEdges]
    rw [walkOfOfSimple_edges c rest b _ hch.2]

/-- Multigraph immersion of `K_t` in `ofSimple G` implies `ImmersesComplete G t`. -/
private lemma immersesComplete_of_MImmerses {V : Type} {G : SimpleGraph V} {t : ℕ}
    (h : MImmersesComplete (MGraph.ofSimple G) t) : ImmersesComplete G t := by
  obtain ⟨φ, hφ, P, hPwalk, hPcap⟩ := h
  have hmk : ∀ i j : Fin t, i < j →
      ∃ W : G.Walk (φ i) (φ j), W.IsPath ∧ ∀ e ∈ W.edges, e ∈ listEdges (P i j) := by
    intro i j hij
    obtain ⟨hhead, hlast, hch⟩ := hPwalk i j hij
    cases hP : P i j with
    | nil => simp [hP] at hhead
    | cons a rest =>
      rw [hP] at hhead hlast hch
      simp only [𝔂              , 𝓔                ] at hhead
      subst hhead
      let W0 : G.Walk (φ i) (φ j) := walkOfOfSimple (φ i) rest (φ j) hlast hch
      refine ⟨W0.bypass, W0.bypass_isPath, fun e he => ?_⟩
      have he0 : e ∈ W0.edges := SimpleGraph.Walk.edges_bypass_subset_edges W0 he
      rwa [walkOfOfSimple_edges] at he0
  let Wlt : ∀ (i j : Fin t), i < j → G.Walk (φ i) (φ j) :=
    fun i j hij => (hmk i j hij).choose
  let W : ∀ i j : Fin t, G.Walk (φ i) (φ j) := fun i j =>
    if h1 : i < j then Wlt i j h1
    else if h2 : j < i then (Wlt j i h2).reverse
    else (show φ i = φ j from congrArg φ (le_antisymm (not_lt.mp h2) (not_lt.mp h1))) ▸
      SimpleGraph.Walk.nil
  refine ⟨φ, hφ, W, ?_, ?_⟩
  · intro i j hij
    simp only [W, dif_pos hij]
    exact (hmk i j hij).choose_spec.1
  · intro i j i' j' hij hij' hne e he1 he2
    simp only [W, dif_pos hij, dif_pos hij'] at he1 he2
    have hm1 : e ∈ listEdges (P i j) := (hmk i j hij).choose_spec.2 e he1
    have hm2 : e ∈ listEdges (P i' j') := (hmk i' j' hij').choose_spec.2 e he2
    have hc1 : 1 ≤ (listEdges (P i j)).count e := 𝓭.mpr                  hm1
    have hc2 : 1 ≤ (listEdges (P i' j')).count e := 𝓭.mpr                  hm2
    have hmem1 : (i, j) ∈ ltPairs t := 𝒥.mpr                 ⟨𝒦               _, hij⟩
    have hmem2 : (i', j') ∈ ltPairs t := 𝒥.mpr                 ⟨𝒦               _, hij'⟩
    have hpair : ({(i, j), (i', j')} : Finset (Fin t × Fin t)) ⊆ ltPairs t := by
      intro x hx; simp only [𝒯                , 𝒪                   ] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_ge : 2 ≤ ∑ p ∈ ltPairs t, (listEdges (P p.1 p.2)).count e := by
      calc 2 ≤ (listEdges (P i j)).count e + (listEdges (P i' j')).count e := by omega
        _ = ∑ p ∈ ({(i, j), (i', j')} : Finset (Fin t × Fin t)), (listEdges (P p.1 p.2)).count e := by
            rw [𝔓               hne]
        _ ≤ ∑ p ∈ ltPairs t, (listEdges (P p.1 p.2)).count e :=
            𝒿                           hpair
    have hcap := hPcap e
    have hle1 : (MGraph.ofSimple G).emult e ≤ 1 := by
      induction e using Sym2.ind with
      | _ x y => dsimp [MGraph.emult, MGraph.ofSimple]; split_ifs <;> omega
    omega

/-- Embedding / subgraph monotonicity for `MImmersesComplete`. -/
private lemma immerses_of_subgraph {V' V : Type} {G' : MGraph V'} {G : MGraph V} {t : ℕ}
    (f : V' → V) (hf : 𝒷                  f)
    (hle : ∀ x y, G'.mult x y ≤ G.mult (f x) (f y))
    (h : MImmersesComplete G' t) : MImmersesComplete G t := by
  obtain ⟨φ, hφ, P, hPwalk, hPcap⟩ := h
  refine ⟨f ∘ φ, hf.comp hφ, fun i j => (P i j).map f, ?_, ?_⟩
  · intro i j hij
    obtain ⟨hhead, hlast, hch⟩ := hPwalk i j hij
    refine ⟨by simp [𝓇             , hhead], by simp [𝒻                , hlast],
            mAdjChain_map f hle hch⟩
  · intro e
    by_cases hex : ∃ e' : Sym2 V', Sym2.map f e' = e
    · obtain ⟨e', rfl⟩ := hex
      have hmap_inj : 𝒷                  (Sym2.map f) := Sym2.map.injective hf
      have hcnt : ∀ L : List V', (listEdges (L.map f)).count (Sym2.map f e') = (listEdges L).count e' := by
        intro L
        rw [listEdges_map, 𝕫                           _ _ hmap_inj]
      have hsum : ∑ p ∈ ltPairs t, (listEdges ((P p.1 p.2).map f)).count (Sym2.map f e') =
          ∑ p ∈ ltPairs t, (listEdges (P p.1 p.2)).count e' :=
        𝒩                rfl (fun p _ => hcnt (P p.1 p.2))
      rw [hsum]
      refine le_trans (hPcap e') ?_
      induction e' using Sym2.ind with
      | _ x y => exact hle x y
    · have hzero : ∀ L : List V', (listEdges (L.map f)).count e = 0 := by
        intro L
        rw [listEdges_map, 𝕬                 , 𝔀           ]
        rintro ⟨e', _, rfl⟩
        exact hex ⟨e', rfl⟩
      have hsum : ∑ p ∈ ltPairs t, (listEdges ((P p.1 p.2).map f)).count e = 0 :=
        𝓓                  (fun p _ => hzero (P p.1 p.2))
      rw [hsum]; exact 𝓚           _

/-- A clique of size `≥ t` in `G` yields `MImmersesComplete G t`. -/
private lemma immerses_of_clique {V : Type} [Fintype V] {G : MGraph V} {t : ℕ}
    (S : Finset V) (hcard : t ≤ S.card)
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ G.mult x y) :
    MImmersesComplete G t := by
  have heq := (𝔶                S).symm
  let φ : Fin t → V := fun i => (heq ⟨i.val, lt_of_lt_of_le i.isLt (by simpa using hcard)⟩).1
  have hφ_mem : ∀ i, φ i ∈ S := fun i => (heq _).2
  have hφ_inj : 𝒷                  φ := by
    intro i j hij
    have hsub : heq ⟨i.val, _⟩ = heq ⟨j.val, _⟩ := Subtype.ext hij
    have hfin := heq.injective hsub
    exact Fin.ext (Fin.mk.inj hfin)
  refine ⟨φ, hφ_inj, fun i j => [φ i, φ j], ?_, ?_⟩
  · intro i j hij
    refine ⟨rfl, rfl, hclique (φ i) (hφ_mem i) (φ j) (hφ_mem j) (fun h => ne_of_lt hij (hφ_inj h)), trivial⟩
  · intro e
    -- At most one pair `(i, j)` with `i < j` has `s(φ i, φ j) = e`
    have hcount_le : ∀ p ∈ ltPairs t, (listEdges [φ p.1, φ p.2]).count e = if s(φ p.1, φ p.2) = e then 1 else 0 := by
      intro p _
      simp only [listEdges, 𝓜              , 𝕪             , beq_iff_eq]
      by_cases h : s(φ p.1, φ p.2) = e <;> simp [h]
    rw [𝒩                rfl hcount_le]
    by_cases hex : ∃ p ∈ ltPairs t, s(φ p.1, φ p.2) = e
    · obtain ⟨p0, hp0, he0⟩ := hex
      have huniq : ∀ p ∈ ltPairs t, s(φ p.1, φ p.2) = e → p = p0 := by
        intro p hp hep
        rw [← he0, Sym2.eq_iff] at hep
        have hlt1 : p.1 < p.2 := (𝒥.mp                 hp).2
        have hlt0 : p0.1 < p0.2 := (𝒥.mp                 hp0).2
        rcases hep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (hφ_inj h1) (hφ_inj h2)
        · have : p.1 = p0.2 := hφ_inj h1
          have : p.2 = p0.1 := hφ_inj h2
          omega
      have hsum1 : (∑ p ∈ ltPairs t, if s(φ p.1, φ p.2) = e then 1 else 0) = 1 := by
        rw [𝕃                    p0]
        · simp [he0]
        · intro p hp hpne; rw [if_neg (fun h => hpne (huniq p hp h))]
        · intro h; exact absurd hp0 h
      rw [hsum1, ← he0]
      have hlt0 : p0.1 < p0.2 := (𝒥.mp                 hp0).2
      exact hclique (φ p0.1) (hφ_mem p0.1) (φ p0.2) (hφ_mem p0.2) (fun h => ne_of_lt hlt0 (hφ_inj h))
    · push Not at hex
      have hsum0 : (∑ p ∈ ltPairs t, if s(φ p.1, φ p.2) = e then 1 else 0) = 0 :=
        𝓓                  (fun p hp => if_neg (hex p hp))
      rw [hsum0]; exact 𝓚           _

/-- Replace the first occurrence of edge `s(a, b)` in a walk `L` by the 2-step detour through `v`. -/
private noncomputable def replaceOneEdge {V : Type} (a b v : V) : List V → List V
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if s(x, y) = s(a, b) then x :: v :: y :: rest
    else x :: replaceOneEdge a b v (y :: rest)

private lemma replaceOneEdge_head {V : Type} (a b v : V) :
    ∀ L : List V, (replaceOneEdge a b v L).head? = L.head?
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by unfold replaceOneEdge; split_ifs <;> rfl

private lemma replaceOneEdge_last {V : Type} (a b v : V) :
    ∀ L : List V, (replaceOneEdge a b v L).getLast? = L.getLast?
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    unfold replaceOneEdge
    split_ifs with h
    · simp
    · have ih := replaceOneEdge_last a b v (y :: rest)
      have hne : replaceOneEdge a b v (y :: rest) ≠ [] := by
        intro he
        have hh := replaceOneEdge_head a b v (y :: rest)
        rw [he] at hh; simp at hh
      simp [𝔙                            hne, ih]

private lemma replaceOneEdge_edges_spec {V : Type} (a b v : V) :
    ∀ (L : List V), s(a, b) ∈ listEdges L →
      ∀ e : Sym2 V,
        (listEdges (replaceOneEdge a b v L)).count e + (if e = s(a, b) then 1 else 0) =
        (listEdges L).count e + (if e = s(a, v) then 1 else 0) + (if e = s(v, b) then 1 else 0)
  | [], h => by simp [listEdges] at h
  | [_], h => by simp [listEdges] at h
  | x :: y :: rest, h => by
    intro e
    by_cases hxy : s(x, y) = s(a, b)
    · rw [replaceOneEdge, if_pos hxy]
      simp only [listEdges, 𝓜              , beq_iff_eq]
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst x; subst y
        by_cases he1 : e = s(a, b) <;> by_cases he2 : e = s(a, v) <;> by_cases he3 : e = s(v, b) <;>
          (simp_all [eq_comm]; try omega)
      · subst x; subst y
        have hs1 : s(b, v) = s(v, b) := Sym2.eq_swap
        have hs2 : s(v, a) = s(a, v) := Sym2.eq_swap
        have hs3 : s(b, a) = s(a, b) := Sym2.eq_swap
        rw [hs1, hs2, hs3]
        by_cases he1 : e = s(a, b) <;> by_cases he2 : e = s(a, v) <;> by_cases he3 : e = s(v, b) <;>
          (simp_all [eq_comm]; try omega)
    · rw [replaceOneEdge, if_neg hxy]
      have hmem : s(a, b) ∈ listEdges (y :: rest) := by
        simp only [listEdges, 𝓋            ] at h
        exact h.resolve_left (fun heq => hxy heq.symm)
      have hhead : ∃ rest', replaceOneEdge a b v (y :: rest) = y :: rest' := by
        cases hEq : replaceOneEdge a b v (y :: rest) with
        | nil =>
          have := replaceOneEdge_head a b v (y :: rest)
          rw [hEq] at this; simp at this
        | cons u rest' =>
          have := replaceOneEdge_head a b v (y :: rest)
          rw [hEq] at this; simp only [𝔂              , 𝓔                ] at this
          subst u; exact ⟨rest', rfl⟩
      obtain ⟨rest', hEq⟩ := hhead
      have hlist : listEdges (x :: replaceOneEdge a b v (y :: rest)) =
          s(x, y) :: listEdges (replaceOneEdge a b v (y :: rest)) := by
        rw [hEq]; rfl
      rw [hlist, listEdges, 𝓜              , 𝓜              ]
      have ih := replaceOneEdge_edges_spec a b v (y :: rest) hmem e
      omega

private lemma mAdjChain_of_edges_pos {V : Type} {G : MGraph V} :
    ∀ {L : List V}, (∀ e ∈ listEdges L, 0 < G.emult e) → MAdjChain G L
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: rest, h =>
    ⟨h s(x, y) (by simp [listEdges]),
     mAdjChain_of_edges_pos (fun e he => h e (by simp [listEdges, he]))⟩

/-- Single-lift preservation: `MImmersesComplete (G.lift v a b) t → MImmersesComplete G t`. -/
private lemma immerses_of_lift {V : Type} {G : MGraph V} {v a b : V} {t : ℕ}
    (hav : a ≠ v) (hvb : v ≠ b) (hab : a ≠ b)
    (hm1 : 1 ≤ G.mult a v) (hm2 : 1 ≤ G.mult v b)
    (h : MImmersesComplete (G.lift v a b) t) : MImmersesComplete G t := by
  obtain ⟨φ, hφ, P, hPwalk, hPcap⟩ := h
  -- Check if total usage of `s(a, b)` exceeds `G.mult a b`
  by_cases hle_ab : (∑ p ∈ ltPairs t, (listEdges (P p.1 p.2)).count s(a, b)) ≤ G.mult a b
  · -- No replacement needed! Every edge `e` already fits in `G.emult e`
    have hcapG : ∀ e : Sym2 V, (∑ p ∈ ltPairs t, (listEdges (P p.1 p.2)).count e) ≤ G.emult e := by
      intro e
      by_cases he : e = s(a, b)
      · subst he; exact hle_ab
      · refine le_trans (hPcap e) ?_
        induction e using Sym2.ind with
        | _ x y =>
          dsimp [MGraph.emult, MGraph.lift]
          split_ifs <;> omega
    refine ⟨φ, hφ, P, ?_, hcapG⟩
    intro i j hij
    obtain ⟨hhead, hlast, _⟩ := hPwalk i j hij
    refine ⟨hhead, hlast, mAdjChain_of_edges_pos (fun e he => ?_)⟩
    have hc : 1 ≤ (listEdges (P i j)).count e := 𝓭.mpr                  he
    have hmem : (i, j) ∈ ltPairs t := 𝒥.mpr                 ⟨𝒦               _, hij⟩
    have h1 := 𝓨                    (f := fun p : Fin t × Fin t => (listEdges (P p.1 p.2)).count e)
      (fun _ _ => 𝓚           _) hmem
    dsimp only at h1
    have h2 := hcapG e
    omega
  · -- Total usage of `s(a, b)` equals `G.mult a b + 1 ≥ 1`: replace ONE occurrence in some walk `p0`!
    have hsum_pos : 0 < ∑ p ∈ ltPairs t, (listEdges (P p.1 p.2)).count s(a, b) := by omega
    obtain ⟨p0, hp0_mem, hp0_pos⟩ := 𝓯                                    (Nat.ne_of_gt hsum_pos)
    have hp0_in : s(a, b) ∈ listEdges (P p0.1 p0.2) := 𝓭.mp                  (𝒲                  hp0_pos)
    let P' : Fin t → Fin t → List V := fun i j =>
      if (i, j) = p0 then replaceOneEdge a b v (P i j) else P i j
    have hcapG : ∀ e : Sym2 V, (∑ p ∈ ltPairs t, (listEdges (P' p.1 p.2)).count e) ≤ G.emult e := by
      intro e
      have hdiff : (∑ p ∈ ltPairs t, (listEdges (P' p.1 p.2)).count e) + (if e = s(a, b) then 1 else 0) =
          (∑ p ∈ ltPairs t, (listEdges (P p.1 p.2)).count e) +
          (if e = s(a, v) then 1 else 0) + (if e = s(v, b) then 1 else 0) := by
        have h1 := 𝒶                    (s := ltPairs t)
          (f := fun p : Fin t × Fin t => (listEdges (P' p.1 p.2)).count e) hp0_mem
        have h2 := 𝒶                    (s := ltPairs t)
          (f := fun p : Fin t × Fin t => (listEdges (P p.1 p.2)).count e) hp0_mem
        have hrest : ∑ p ∈ (ltPairs t).erase p0, (listEdges (P' p.1 p.2)).count e =
            ∑ p ∈ (ltPairs t).erase p0, (listEdges (P p.1 p.2)).count e := by
          apply 𝒩                rfl
          intro p hp
          have hne : (p.1, p.2) ≠ p0 := (𝒰.mp                hp).1
          simp [P', hne]
        have hp0_eq : P' p0.1 p0.2 = replaceOneEdge a b v (P p0.1 p0.2) := by simp [P']
        have hspec := replaceOneEdge_edges_spec a b v (P p0.1 p0.2) hp0_in e
        rw [hp0_eq] at h1
        omega
      have hcap0 := hPcap e
      have hne_av_vb : s(a, v) ≠ s(v, b) := by
        rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hav, fun h => absurd h hab⟩
      have hne_av_ab : s(a, v) ≠ s(a, b) := by
        rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hvb, fun h => absurd h hab⟩
      have hne_vb_ab : s(v, b) ≠ s(a, b) := by
        rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hav.symm, fun h => absurd h hvb⟩
      by_cases he1 : e = s(a, b)
      · subst he1
        have hG'ab : (G.lift v a b).emult s(a, b) = G.mult a b + 1 := MGraph.lift_mult_ab G hav hvb hab
        simp only [↓reduceIte, if_neg hne_av_ab.symm, if_neg hne_vb_ab.symm] at hdiff
        rw [hG'ab] at hcap0
        simp only [MGraph.emult_mk]
        omega
      · by_cases he2 : e = s(a, v)
        · subst he2
          have hG'av : (G.lift v a b).emult s(a, v) = G.mult a v - 1 := MGraph.lift_mult_av G hav
          simp only [if_neg he1, ↓reduceIte, if_neg hne_av_vb] at hdiff
          rw [hG'av] at hcap0
          simp only [MGraph.emult_mk]
          omega
        · by_cases he3 : e = s(v, b)
          · subst he3
            have hG'vb : (G.lift v a b).emult s(v, b) = G.mult v b - 1 := MGraph.lift_mult_vb G hvb hab
            simp only [if_neg he1, if_neg he2, ↓reduceIte] at hdiff
            rw [hG'vb] at hcap0
            simp only [MGraph.emult_mk]
            omega
          · simp only [if_neg he1, if_neg he2, if_neg he3] at hdiff
            have hG'e : (G.lift v a b).emult e = G.emult e := by
              induction e using Sym2.ind with
              | _ x y => exact MGraph.lift_mult_other G he2 he3 he1
            rw [hG'e] at hcap0
            omega
    refine ⟨φ, hφ, P', ?_, hcapG⟩
    intro i j hij
    obtain ⟨hhead, hlast, _⟩ := hPwalk i j hij
    refine ⟨?_, ?_, mAdjChain_of_edges_pos (fun e he => ?_)⟩
    · dsimp [P']; split_ifs
      · rw [replaceOneEdge_head]; exact hhead
      · exact hhead
    · dsimp [P']; split_ifs
      · rw [replaceOneEdge_last]; exact hlast
      · exact hlast
    · have hc : 1 ≤ (listEdges (P' i j)).count e := 𝓭.mpr                  he
      have hmem : (i, j) ∈ ltPairs t := 𝒥.mpr                 ⟨𝒦               _, hij⟩
      have h1 := 𝓨                    (f := fun p : Fin t × Fin t => (listEdges (P' p.1 p.2)).count e)
        (fun _ _ => 𝓚           _) hmem
      dsimp only at h1
      have h2 := hcapG e
      omega

/-- Iterate `s` consecutive lifts of `(a, v, b)` when `s ≤ G.mult a v` and `s ≤ G.mult v b`. -/
private lemma exists_multi_lift {V : Type} [Fintype V] (G : MGraph V) {v a b : V}
    (hav : a ≠ v) (hvb : v ≠ b) (hab : a ≠ b) :
    ∀ s : ℕ, s ≤ G.mult a v → s ≤ G.mult v b →
      ∃ G1 : MGraph V,
        G1.mult a v = G.mult a v - s ∧
        G1.mult v b = G.mult v b - s ∧
        G1.mult a b = G.mult a b + s ∧
        (∀ x y, s(x, y) ≠ s(a, v) → s(x, y) ≠ s(v, b) → s(x, y) ≠ s(a, b) → G1.mult x y = G.mult x y) ∧
        (∀ z, G1.deg z = if z = v then G.deg v - 2 * s else G.deg z) ∧
        G1.edgeSum + 2 * s = G.edgeSum ∧
        (∀ t, MImmersesComplete G1 t → MImmersesComplete G t) := by
  intro s
  induction s with
  | zero =>
    intro _ _
    refine ⟨G, by simp, by simp, by simp, fun _ _ _ _ _ => rfl,
      fun z => by by_cases h : z = v <;> simp [h], by simp, fun _ h => h⟩
  | succ s ih =>
    intro hm1 hm2
    obtain ⟨G1, h1av, h1vb, h1ab, h1oth, h1deg, h1es, h1imm⟩ := ih (by omega) (by omega)
    let G2 := G1.lift v a b
    have hm1' : 1 ≤ G1.mult a v := by omega
    have hm2' : 1 ≤ G1.mult v b := by omega
    refine ⟨G2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [G2]; rw [MGraph.lift_mult_av G1 hav]; omega
    · dsimp only [G2]; rw [MGraph.lift_mult_vb G1 hvb hab]; omega
    · dsimp only [G2]; rw [MGraph.lift_mult_ab G1 hav hvb hab]; omega
    · intro x y h1 h2 h3
      dsimp only [G2]; rw [MGraph.lift_mult_other G1 h1 h2 h3, h1oth x y h1 h2 h3]
    · intro z
      dsimp only [G2]; rw [MGraph.lift_deg G1 hav hvb hab hm1' hm2' z]
      by_cases hzv : z = v
      · subst z; rw [if_pos rfl, if_pos rfl, h1deg v, if_pos rfl]; omega
      · rw [if_neg hzv, if_neg hzv, h1deg z, if_neg hzv]
    · dsimp only [G2]; have := MGraph.lift_edgeSum G1 hav hvb hab hm1' hm2'
      omega
    · intro t h2
      exact h1imm t (immerses_of_lift hav hvb hab hm1' hm2' h2)

/-- Reusable star-lifting lemma (used in BOTH Claim 7 and Final Contradiction!):
Given `u : V`, `Nu : Finset V` (`u ∉ Nu`), if every `v ∈ Nu` satisfies:
`∑ q ∈ Finset.univ \ insert u Nu, G.mult v q ≤ G.mult u v` and `∀ q ∉ insert u Nu, G.mult v q ≤ 1`,
then `G` lifts into a graph `G1` (preserving immersion) where every edge `v - q` (`v ∈ Nu, q ∉ insert u Nu`)
is lifted onto `u - q`, so deleting `Nu` gives `G'` with `mult' u q = G.mult u q + ∑ v ∈ Nu, G.mult v q`! -/
private lemma lift_all_out_edges {V : Type} [Fintype V] (u : V) (Nu : Finset V) (hu_not : u ∉ Nu) :
    ∀ S : Finset V, S ⊆ Nu →
      ∀ G : MGraph V,
        (∀ v ∈ S, ∑ q ∈ 𝒜           \ insert u Nu, G.mult v q ≤ G.mult u v) →
        (∀ v ∈ S, ∀ q ∈ 𝒜           \ insert u Nu, G.mult v q ≤ 1) →
        ∃ G1 : MGraph V,
          (∀ x ∈ 𝒜           \ insert u Nu, ∀ y ∈ 𝒜           \ insert u Nu, G1.mult x y = G.mult x y) ∧
          (∀ q ∈ 𝒜           \ insert u Nu, G1.mult u q = G.mult u q + ∑ v ∈ S, G.mult v q) ∧
          (∀ v ∈ S, ∀ q ∈ 𝒜           \ insert u Nu, G1.mult v q = 0) ∧
          (∀ v ∈ Nu \ S, ∀ q ∈ 𝒜           \ insert u Nu, G1.mult v q = G.mult v q) ∧
          (∀ q ∈ 𝒜           \ insert u Nu, G1.deg q = G.deg q) ∧
          G1.edgeSum ≤ G.edgeSum ∧
          (∀ t, MImmersesComplete G1 t → MImmersesComplete G t) := by
  intro S
  induction S using 𝔈                   with
  | empty =>
    intro _ G _ _
    exact ⟨G, fun _ _ _ _ => rfl, fun _ _ => by simp, fun _ h => False.elim (𝓢                   _ h),
      fun _ _ _ _ => rfl, fun _ _ => rfl, le_rfl, fun _ h => h⟩
  | @insert v0 S' hv0_not ih =>
    intro hsub G hcap hsimp
    have hv0_Nu : v0 ∈ Nu := hsub (𝓊                      v0 S')
    have hv0_ne_u : v0 ≠ u := fun h => hu_not (h ▸ hv0_Nu)
    -- Inner induction over outside neighbors `T` of `v0`
    have hinner : ∀ T : Finset V, T ⊆ 𝒜           \ insert u Nu →
        ∀ H : MGraph V,
          (∑ q ∈ T, H.mult v0 q ≤ H.mult u v0) →
          (∀ q ∈ T, H.mult v0 q ≤ 1) →
          ∃ H1 : MGraph V,
            (∀ x ∈ 𝒜           \ insert u Nu, ∀ y ∈ 𝒜           \ insert u Nu, H1.mult x y = H.mult x y) ∧
            (∀ q ∈ 𝒜           \ insert u Nu, H1.mult u q = H.mult u q + if q ∈ T then H.mult v0 q else 0) ∧
            (∀ q ∈ 𝒜           \ insert u Nu, H1.mult v0 q = if q ∈ T then 0 else H.mult v0 q) ∧
            (∀ w ∈ Nu, w ≠ v0 → ∀ q ∈ 𝒜           \ insert u Nu, H1.mult w q = H.mult w q) ∧
            (∀ w ∈ Nu, w ≠ v0 → H1.mult u w = H.mult u w) ∧
            (∀ q ∈ 𝒜           \ insert u Nu, H1.deg q = H.deg q) ∧
            H1.edgeSum ≤ H.edgeSum ∧
            (∀ t, MImmersesComplete H1 t → MImmersesComplete H t) := by
      intro T
      induction T using 𝔈                   with
      | empty =>
        intro _ H _ _
        exact ⟨H, fun _ _ _ _ => rfl, fun _ _ => by simp, fun _ _ => by simp,
          fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, le_rfl, fun _ h => h⟩
      | @insert q0 T' hq0_not ihT =>
        intro hTsub H hHcap hHsimp
        have hq0_out : q0 ∈ 𝒜           \ insert u Nu := hTsub (𝓊                      q0 T')
        have hq0_ne_u : q0 ≠ u := fun h => by simp [h] at hq0_out
        have hq0_not_Nu : q0 ∉ Nu := fun h => by simp [h] at hq0_out
        have hq0_ne_v0 : q0 ≠ v0 := fun h => hq0_not_Nu (h ▸ hv0_Nu)
        have hsum_ins : ∑ q ∈ insert q0 T', H.mult v0 q = H.mult v0 q0 + ∑ q ∈ T', H.mult v0 q :=
          𝒹                 hq0_not
        by_cases hmq0 : H.mult v0 q0 = 0
        · have hcap' : ∑ q ∈ T', H.mult v0 q ≤ H.mult u v0 := by omega
          obtain ⟨H1, h1oo, h1uq, h1v0, h1w, h1uw, h1deg, h1es, h1imm⟩ :=
            ihT ((𝓵                    q0 T').trans hTsub) H hcap'
              (fun q hq => hHsimp q (𝓅                        hq))
          refine ⟨H1, h1oo, ?_, ?_, h1w, h1uw, h1deg, h1es, h1imm⟩
          · intro q hq
            rw [h1uq q hq]
            by_cases hqq : q = q0
            · subst hqq; simp [hq0_not, hmq0]
            · simp [hqq]
          · intro q hq
            rw [h1v0 q hq]
            by_cases hqq : q = q0
            · subst hqq; simp [hq0_not, hmq0]
            · simp [hqq]
        · have hmq0_eq1 : H.mult v0 q0 = 1 := by
            have := hHsimp q0 (𝓊                      q0 T'); omega
          have hmuv0 : 1 ≤ H.mult u v0 := by omega
          let H0 := H.lift v0 u q0
          have hH0_uv0 : H0.mult u v0 = H.mult u v0 - 1 := MGraph.lift_mult_av H hv0_ne_u.symm
          have hH0_v0q0 : H0.mult v0 q0 = 0 := by
            rw [MGraph.lift_mult_vb H hq0_ne_v0.symm hq0_ne_u.symm]; omega
          have hH0_uq0 : H0.mult u q0 = H.mult u q0 + 1 :=
            MGraph.lift_mult_ab H hv0_ne_u.symm hq0_ne_v0.symm hq0_ne_u.symm
          have hH0_oth : ∀ x y : V,
              s(x, y) ≠ s(u, v0) → s(x, y) ≠ s(v0, q0) → s(x, y) ≠ s(u, q0) →
              H0.mult x y = H.mult x y := fun _ _ h1 h2 h3 => MGraph.lift_mult_other H h1 h2 h3
          have hH0_v0q : ∀ q ∈ 𝒜           \ insert u Nu, q ≠ q0 → H0.mult v0 q = H.mult v0 q := by
            intro q hq hqq
            have hqu : q ≠ u := fun h => by simp [h] at hq
            have hqNu : q ∉ Nu := fun h => by simp [h] at hq
            have hqv0 : q ≠ v0 := fun h => hqNu (h ▸ hv0_Nu)
            apply hH0_oth
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hv0_ne_u, fun _ => hqu⟩
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hqq, fun h => absurd h hq0_ne_v0.symm⟩
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hv0_ne_u, fun h => absurd h hq0_ne_v0.symm⟩
          have hH0_cap : ∑ q ∈ T', H0.mult v0 q ≤ H0.mult u v0 := by
            have hEq : ∑ q ∈ T', H0.mult v0 q = ∑ q ∈ T', H.mult v0 q :=
              𝒩                rfl (fun q hq => hH0_v0q q (hTsub (𝓅                        hq))
                (fun heq => hq0_not (heq ▸ hq)))
            omega
          have hH0_simp : ∀ q ∈ T', H0.mult v0 q ≤ 1 := by
            intro q hq
            rw [hH0_v0q q (hTsub (𝓅                        hq)) (fun heq => hq0_not (heq ▸ hq))]
            exact hHsimp q (𝓅                        hq)
          obtain ⟨H1, h1oo, h1uq, h1v0, h1w, h1uw, h1deg, h1es, h1imm⟩ :=
            ihT ((𝓵                    q0 T').trans hTsub) H0 hH0_cap hH0_simp
          refine ⟨H1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx y hy
            rw [h1oo x hx y hy]
            have hxu : x ≠ u := fun h => by simp [h] at hx
            have hyu : y ≠ u := fun h => by simp [h] at hy
            have hxv0 : x ≠ v0 := fun h => by simp [h, hv0_Nu] at hx
            have hyv0 : y ≠ v0 := fun h => by simp [h, hv0_Nu] at hy
            apply hH0_oth
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hxu, fun h => absurd h hxv0⟩
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hxv0, fun _ => hyv0⟩
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hxu, fun _ => hyu⟩
          · intro q hq
            rw [h1uq q hq]
            by_cases hqq : q = q0
            · subst hqq
              simp only [𝓊                     , ↓reduceIte, hq0_not, add_zero, hH0_uq0, hmq0_eq1]
            · simp only [𝒯                , hqq, false_or]
              have huq : H0.mult u q = H.mult u q := by
                have hqNu : q ∉ Nu := fun h => by simp [h] at hq
                have hqv0 : q ≠ v0 := fun h => hqNu (h ▸ hv0_Nu)
                apply hH0_oth
                · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hqv0, fun h => absurd h hv0_ne_u.symm⟩
                · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hv0_ne_u.symm, fun h => absurd h hq0_ne_u.symm⟩
                · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hqq, fun h => absurd h hq0_ne_u.symm⟩
              rw [huq, hH0_v0q q hq hqq]
          · intro q hq
            rw [h1v0 q hq]
            by_cases hqq : q = q0
            · subst hqq; simp [hq0_not, hH0_v0q0]
            · simp only [𝒯                , hqq, false_or]
              split_ifs
              · rfl
              · exact hH0_v0q q hq hqq
          · intro w hw hne q hq
            rw [h1w w hw hne q hq]
            have hwu : w ≠ u := fun h => hu_not (h ▸ hw)
            have hqu : q ≠ u := fun h => by simp [h] at hq
            have hqNu : q ∉ Nu := fun h => by simp [h] at hq
            have hqv0 : q ≠ v0 := fun h => hqNu (h ▸ hv0_Nu)
            have hwq0 : w ≠ q0 := fun h => hq0_not_Nu (h ▸ hw)
            apply hH0_oth
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hwu, fun h => absurd h hne⟩
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hne, fun h => absurd h hwq0⟩
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hwu, fun h => absurd h hwq0⟩
          · intro w hw hne
            rw [h1uw w hw hne]
            have hwq0 : w ≠ q0 := fun h => hq0_not_Nu (h ▸ hw)
            apply hH0_oth
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hne, fun h => absurd h hv0_ne_u.symm⟩
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hv0_ne_u.symm, fun h => absurd h hq0_ne_u.symm⟩
            · rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hwq0, fun h => absurd h hq0_ne_u.symm⟩
          · intro q hq
            rw [h1deg q hq, MGraph.lift_deg H hv0_ne_u.symm hq0_ne_v0.symm hq0_ne_u.symm hmuv0 (by omega) q]
            have hqv0 : q ≠ v0 := fun h => by simp [h, hv0_Nu] at hq
            simp [hqv0]
          · have h2 := MGraph.lift_edgeSum H hv0_ne_u.symm hq0_ne_v0.symm hq0_ne_u.symm hmuv0 (by omega)
            dsimp only [H0] at h1es
            omega
          · intro t ht
            exact immerses_of_lift hv0_ne_u.symm hq0_ne_v0.symm hq0_ne_u.symm hmuv0 (by omega) (h1imm t ht)
    -- Apply `hinner` with `T = Finset.univ \ insert u Nu`, then apply outer IH on `S'`!
    obtain ⟨H1, h1oo, h1uq, h1v0, h1w, h1uw, h1deg, h1es, h1imm⟩ :=
      hinner (𝒜           \ insert u Nu) 𝔛                 G
        (hcap v0 (𝓊                      v0 S'))
        (hsimp v0 (𝓊                      v0 S'))
    have hS'_sub : S' ⊆ Nu := (𝓵                    v0 S').trans hsub
    have hH1_cap : ∀ v ∈ S', ∑ q ∈ 𝒜           \ insert u Nu, H1.mult v q ≤ H1.mult u v := by
      intro v hv
      have hv_ne : v ≠ v0 := fun h => hv0_not (h ▸ hv)
      have hv_Nu : v ∈ Nu := hS'_sub hv
      rw [h1uw v hv_Nu hv_ne]
      have hEq : ∑ q ∈ 𝒜           \ insert u Nu, H1.mult v q = ∑ q ∈ 𝒜           \ insert u Nu, G.mult v q :=
        𝒩                rfl (fun q hq => h1w v hv_Nu hv_ne q hq)
      rw [hEq]
      exact hcap v (𝓅                        hv)
    have hH1_simp : ∀ v ∈ S', ∀ q ∈ 𝒜           \ insert u Nu, H1.mult v q ≤ 1 := by
      intro v hv q hq
      have hv_ne : v ≠ v0 := fun h => hv0_not (h ▸ hv)
      rw [h1w v (hS'_sub hv) hv_ne q hq]
      exact hsimp v (𝓅                        hv) q hq
    obtain ⟨G1, hG1oo, hG1uq, hG1S', hG1rem, hG1deg, hG1es, hG1imm⟩ := ih hS'_sub H1 hH1_cap hH1_simp
    refine ⟨G1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy; rw [hG1oo x hx y hy, h1oo x hx y hy]
    · intro q hq
      rw [hG1uq q hq, h1uq q hq, if_pos hq, 𝒹                 hv0_not]
      have hEq : ∑ v ∈ S', H1.mult v q = ∑ v ∈ S', G.mult v q :=
        𝒩                rfl (fun v hv => h1w v (hS'_sub hv) (fun h => hv0_not (h ▸ hv)) q hq)
      rw [hEq]; omega
    · intro v hv q hq
      rw [𝒯                ] at hv
      rcases hv with hvv0 | hv'
      · subst v
        have hv0_in : v0 ∈ Nu \ S' := 𝓌.mpr                ⟨hv0_Nu, hv0_not⟩
        rw [hG1rem v0 hv0_in q hq, h1v0 q hq, if_pos hq]
      · exact hG1S' v hv' q hq
    · intro v hv q hq
      rw [𝓌               , 𝒯                , not_or] at hv
      have hv_in : v ∈ Nu \ S' := 𝓌.mpr                ⟨hv.1, hv.2.2⟩
      rw [hG1rem v hv_in q hq, h1w v hv.1 hv.2.1 q hq]
    · intro q hq; rw [hG1deg q hq, h1deg q hq]
    · omega
    · intro t ht; exact h1imm t (hG1imm t ht)

end MultigraphCore

/-! ## Module 2: Exhaustively Kernel-Verified Finite Gadgets & Gadget Replacement Lemma -/

section ComputableGadgets

private def checkAdjChain {k : ℕ} (H : Fin k → Fin k → Bool) : List (Fin k) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => H a b && checkAdjChain H (b :: rest)

private def checkWalk {k : ℕ} (H : Fin k → Fin k → Bool) (a b : Fin k) (L : List (Fin k)) : Bool :=
  (L.head? == some a) && (L.getLast? == some b) && checkAdjChain H L

private def canonEdge {k : ℕ} (a b : Fin k) : Fin k × Fin k :=
  if Nat.ble a.val b.val then (a, b) else (b, a)

private def walkCanonEdges {k : ℕ} : List (Fin k) → List (Fin k × Fin k)
  | [] => []
  | [_] => []
  | a :: b :: rest => canonEdge a b :: walkCanonEdges (b :: rest)

private def allWalksMatch {k : ℕ} (H : Fin k → Fin k → Bool) :
    List (Fin k × Fin k) → List (List (Fin k)) → Bool
  | [], [] => true
  | (a, b) :: ps, L :: Ls => checkWalk H a b L && allWalksMatch H ps Ls
  | _, _ => false

private def listNodupBool {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupBool xs

private def checkWitnessPairs {k : ℕ} (H : Fin k → Fin k → Bool)
    (reqs : List (Fin k × Fin k)) (Ls : List (List (Fin k))) : Bool :=
  allWalksMatch H reqs Ls && listNodupBool (Ls.flatMap walkCanonEdges)

private def decAt {k : ℕ} (rem : Fin k → ℕ) (u : Fin k) : Fin k → ℕ :=
  fun a => if a == u then rem a - 1 else rem a

private def dec2 {k : ℕ} (rem : Fin k → ℕ) (u v : Fin k) : Fin k → ℕ :=
  decAt (decAt rem u) v

private def checkAllB_step {k : ℕ}
    (cont : (Fin k → ℕ) → List (Fin k × Fin k) → ℕ →
      List (List (List (Fin k))) → Option (List (List (List (Fin k)))))
    (u v : Fin k) :
    ℕ → (Fin k → ℕ) → List (Fin k × Fin k) →
    List (List (List (Fin k))) → Option (List (List (List (Fin k))))
  | 0, rem, acc, ws => cont rem acc 0 ws
  | f' + 1, rem, acc, ws =>
    match cont rem acc (f' + 1) ws with
    | none => none
    | some ws1 =>
      if (rem u != 0) && (rem v != 0) then
        checkAllB_step cont u v f' (dec2 rem u v) ((u, v) :: acc) ws1
      else some ws1

private def checkAllB {k : ℕ} (H : Fin k → Fin k → Bool) :
    List (Fin k × Fin k) → (Fin k → ℕ) → List (Fin k × Fin k) → ℕ →
    List (List (List (Fin k))) → Option (List (List (List (Fin k))))
  | [], _, acc, _, w :: ws => if checkWitnessPairs H acc w then some ws else none
  | [], _, _, _, [] => none
  | (u, v) :: rest, rem, acc, fuel, ws =>
    checkAllB_step (checkAllB H rest) u v fuel rem acc ws

private def checkAllAB_step {k : ℕ}
    (cont : (Fin k → ℕ) → List (Fin k) → List (Fin k × Fin k) → ℕ →
      List (Fin k × List (List (Fin k)) × List (List (Fin k))) →
      Option (List (Fin k × List (List (Fin k)) × List (List (Fin k)))))
    (u v : Fin k) :
    ℕ → (Fin k → ℕ) → List (Fin k) → List (Fin k × Fin k) →
    List (Fin k × List (List (Fin k)) × List (List (Fin k))) →
    Option (List (Fin k × List (List (Fin k)) × List (List (Fin k))))
  | 0, rem, accT, accP, ws => cont rem accT accP 0 ws
  | f' + 1, rem, accT, accP, ws =>
    match cont rem accT accP (f' + 1) ws with
    | none => none
    | some ws1 =>
      if (rem u != 0) && (rem v != 0) then
        checkAllAB_step cont u v f' (dec2 rem u v) accT ((u, v) :: accP) ws1
      else some ws1

private def checkAllAB {k : ℕ} (H : Fin k → Fin k → Bool) :
    List (Fin k × Fin k) → (Fin k → ℕ) → List (Fin k) → List (Fin k × Fin k) → ℕ →
    List (Fin k × List (List (Fin k)) × List (List (Fin k))) →
    Option (List (Fin k × List (List (Fin k)) × List (List (Fin k))))
  | [], _, accT, accP, _, (x, tLs, pLs) :: ws =>
    if (tLs.length == accT.length) &&
       checkWitnessPairs H (accT.map (fun t => (x, t)) ++ accP) (tLs ++ pLs)
    then some ws else none
  | [], _, _, _, _, [] => none
  | (u, v) :: rest, rem, accT, accP, fuel, ws =>
    checkAllAB_step (checkAllAB H rest) u v fuel rem accT accP ws

private def checkAllA_step {k : ℕ}
    (base : (Fin k → ℕ) → List (Fin k) →
      List (Fin k × List (List (Fin k)) × List (List (Fin k))) →
      Option (List (Fin k × List (List (Fin k)) × List (List (Fin k)))))
    (cont : (Fin k → ℕ) → List (Fin k) → ℕ →
      List (Fin k × List (List (Fin k)) × List (List (Fin k))) →
      Option (List (Fin k × List (List (Fin k)) × List (List (Fin k)))))
    (v : Fin k) :
    ℕ → (Fin k → ℕ) → List (Fin k) →
    List (Fin k × List (List (Fin k)) × List (List (Fin k))) →
    Option (List (Fin k × List (List (Fin k)) × List (List (Fin k))))
  | 0, rem, accT, ws => base rem accT ws
  | need' + 1, rem, accT, ws =>
    match cont rem accT (need' + 1) ws with
    | none => none
    | some ws1 =>
      if rem v != 0 then
        checkAllA_step base cont v need' (decAt rem v) (v :: accT) ws1
      else some ws1

private def checkAllA {k : ℕ} (H : Fin k → Fin k → Bool)
    (allPairs : List (Fin k × Fin k)) (pfuel : ℕ) :
    List (Fin k) → (Fin k → ℕ) → List (Fin k) → ℕ →
    List (Fin k × List (List (Fin k)) × List (List (Fin k))) →
    Option (List (Fin k × List (List (Fin k)) × List (List (Fin k))))
  | [], rem, accT, 0, ws => checkAllAB H allPairs rem accT [] pfuel ws
  | [], _, _, _ + 1, ws => some ws
  | v :: rest, rem, accT, need, ws =>
    checkAllA_step (fun r t w => checkAllAB H allPairs r t [] pfuel w)
      (checkAllA H allPairs pfuel rest) v need rem accT ws

-- Gadget 1: K_4 on Fin 4, cap = [0, 2, 2, 2], d = 5
private def g1Adj (a b : Fin 4) : Bool := a != b
private def g1Cap : Fin 4 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2
private def g1Pairs : List (Fin 4 × Fin 4) := [(1, 2), (1, 3), (2, 3)]
private def g1Verts : List (Fin 4) := [1, 2, 3]

-- Gadget 2: K_5 on Fin 5, cap = [0, 2, 2, 2, 2], d = 6
private def g2Adj (a b : Fin 5) : Bool := a != b
private def g2Cap : Fin 5 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 2
private def g2Pairs : List (Fin 5 × Fin 5) :=
  [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
private def g2Verts : List (Fin 5) := [1, 2, 3, 4]

-- Gadget 3: K_4 on {0,1,2,3} + K_{3,2} between {1,2,3} and {4,5}, cap = [0, 1, 1, 1, 3, 3], d = 6
private def g3Adj (a b : Fin 6) : Bool :=
  (a != b) && ((Nat.ble a.val 3 && Nat.ble b.val 3) ||
               (Nat.ble 1 a.val && Nat.ble a.val 3 && Nat.ble 4 b.val) ||
               (Nat.ble 1 b.val && Nat.ble b.val 3 && Nat.ble 4 a.val))
private def g3Cap : Fin 6 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 3
private def g3Pairs : List (Fin 6 × Fin 6) :=
  [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
private def g3Verts : List (Fin 6) := [1, 2, 3, 4, 5]

private def g1WitB : List (List (List (Fin 4))) :=
[
  [],
  [[2, 3]],
  [[2, 3], [2, 0, 3]],
  [[1, 3]],
  [[2, 3], [1, 3]],
  [[1, 3], [1, 0, 3]],
  [[1, 2]],
  [[2, 3], [1, 2]],
  [[1, 3], [1, 2]],
  [[2, 3], [1, 3], [1, 2]],
  [[1, 2], [1, 0, 2]]
]

private def g1WitA : List (Fin 4 × List (List (Fin 4)) × List (List (Fin 4))) :=
[
  (2, [[2, 3], [2, 0, 3], [2], [2], [2, 1]], []),
  (1, [[1, 3], [1, 0, 3], [1, 2], [1], [1]], []),
  (1, [[1, 3], [1, 2], [1, 0, 2], [1], [1]], [])
]

private def g2WitB : List (List (List (Fin 5))) :=
[
  [],
  [[3, 4]],
  [[3, 4], [3, 0, 4]],
  [[2, 4]],
  [[3, 4], [2, 4]],
  [[2, 4], [2, 0, 4]],
  [[2, 3]],
  [[3, 4], [2, 3]],
  [[2, 4], [2, 3]],
  [[3, 4], [2, 4], [2, 3]],
  [[2, 3], [2, 0, 3]],
  [[1, 4]],
  [[3, 4], [1, 4]],
  [[2, 4], [1, 4]],
  [[2, 3], [1, 4]],
  [[3, 4], [2, 3], [1, 4]],
  [[2, 4], [2, 3], [1, 4]],
  [[2, 3], [2, 0, 3], [1, 4]],
  [[1, 4], [1, 0, 4]],
  [[2, 3], [1, 4], [1, 0, 4]],
  [[2, 3], [2, 0, 3], [1, 4], [1, 0, 4]],
  [[1, 3]],
  [[3, 4], [1, 3]],
  [[2, 4], [1, 3]],
  [[3, 4], [2, 4], [1, 3]],
  [[2, 4], [2, 0, 4], [1, 3]],
  [[2, 3], [1, 3]],
  [[2, 4], [2, 3], [1, 3]],
  [[1, 4], [1, 3]],
  [[3, 4], [1, 4], [1, 3]],
  [[2, 4], [1, 4], [1, 3]],
  [[2, 3], [1, 4], [1, 3]],
  [[2, 4], [2, 3], [1, 4], [1, 3]],
  [[1, 3], [1, 0, 3]],
  [[2, 4], [1, 3], [1, 0, 3]],
  [[2, 4], [2, 0, 4], [1, 3], [1, 0, 3]],
  [[1, 2]],
  [[3, 4], [1, 2]],
  [[3, 4], [3, 0, 4], [1, 2]],
  [[2, 4], [1, 2]],
  [[3, 4], [2, 4], [1, 2]],
  [[2, 3], [1, 2]],
  [[3, 4], [2, 3], [1, 2]],
  [[1, 4], [1, 2]],
  [[3, 4], [1, 4], [1, 2]],
  [[2, 4], [1, 4], [1, 2]],
  [[2, 3], [1, 4], [1, 2]],
  [[3, 4], [2, 3], [1, 4], [1, 2]],
  [[1, 3], [1, 2]],
  [[3, 4], [1, 3], [1, 2]],
  [[2, 4], [1, 3], [1, 2]],
  [[3, 4], [2, 4], [1, 3], [1, 2]],
  [[2, 3], [1, 3], [1, 2]],
  [[1, 2], [1, 0, 2]],
  [[3, 4], [1, 2], [1, 0, 2]],
  [[3, 4], [3, 0, 4], [1, 2], [1, 0, 2]]
]

private def g2WitA : List (Fin 5 × List (List (Fin 5)) × List (List (Fin 5))) :=
[
  (2, [[2, 4], [2, 0, 4], [2, 3], [2, 1, 3], [2], [2]], []),
  (3, [[3, 4], [3, 0, 4], [3], [3], [3, 2], [3, 1]], []),
  (3, [[3, 4], [3, 0, 4], [3], [3], [3, 2], [3, 1]], [[1, 2]]),
  (2, [[2, 4], [2, 0, 4], [2, 3], [2], [2], [2, 1]], []),
  (2, [[2, 4], [2, 0, 4], [2, 3], [2], [2], [2, 1]], [[1, 3]]),
  (2, [[2, 4], [2, 3], [2, 0, 3], [2], [2], [2, 1]], []),
  (2, [[2, 4], [2, 3], [2, 0, 3], [2], [2], [2, 1]], [[1, 4]]),
  (1, [[1, 4], [1, 0, 4], [1, 3], [1, 2, 3], [1], [1]], []),
  (1, [[1, 4], [1, 0, 4], [1, 3], [1, 2], [1], [1]], []),
  (1, [[1, 4], [1, 0, 4], [1, 3], [1, 2], [1], [1]], [[2, 3]]),
  (1, [[1, 4], [1, 3], [1, 0, 3], [1, 2], [1], [1]], []),
  (1, [[1, 4], [1, 3], [1, 0, 3], [1, 2], [1], [1]], [[2, 4]]),
  (1, [[1, 4], [1, 0, 4], [1, 2], [1, 3, 2], [1], [1]], []),
  (1, [[1, 4], [1, 3], [1, 2], [1, 0, 2], [1], [1]], []),
  (1, [[1, 4], [1, 3], [1, 2], [1, 0, 2], [1], [1]], [[3, 4]]),
  (1, [[1, 3], [1, 0, 3], [1, 2], [1, 4, 2], [1], [1]], [])
]

private def g3WitB : List (List (List (Fin 6))) :=
[
  [],
  [[4, 1, 5]],
  [[4, 1, 5], [4, 2, 5]],
  [[4, 1, 5], [4, 2, 5], [4, 3, 5]],
  [[3, 5]],
  [[4, 1, 5], [3, 5]],
  [[4, 1, 5], [4, 2, 5], [3, 5]],
  [[3, 4]],
  [[4, 1, 5], [3, 4]],
  [[4, 1, 5], [4, 2, 5], [3, 4]],
  [[2, 5]],
  [[4, 1, 5], [2, 5]],
  [[4, 1, 5], [4, 2, 5], [2, 3, 5]],
  [[3, 5], [2, 5]],
  [[4, 1, 5], [3, 5], [2, 5]],
  [[3, 4], [2, 5]],
  [[4, 1, 5], [3, 4], [2, 5]],
  [[4, 1, 5], [4, 2, 5], [3, 4], [2, 3, 5]],
  [[2, 4]],
  [[4, 1, 5], [2, 4]],
  [[4, 1, 5], [4, 2, 5], [2, 3, 4]],
  [[3, 5], [2, 4]],
  [[4, 1, 5], [3, 5], [2, 4]],
  [[4, 1, 5], [4, 2, 5], [3, 5], [2, 3, 4]],
  [[3, 4], [2, 4]],
  [[4, 1, 5], [3, 4], [2, 4]],
  [[2, 3]],
  [[4, 1, 5], [2, 3]],
  [[4, 1, 5], [4, 2, 5], [2, 3]],
  [[4, 1, 5], [4, 2, 5], [4, 3, 5], [2, 3]],
  [[1, 5]],
  [[4, 1, 5], [1, 2, 5]],
  [[4, 1, 5], [4, 2, 5], [1, 3, 5]],
  [[3, 5], [1, 5]],
  [[4, 1, 5], [3, 5], [1, 2, 5]],
  [[3, 4], [1, 5]],
  [[4, 1, 5], [3, 4], [1, 2, 5]],
  [[4, 1, 5], [4, 2, 5], [3, 4], [1, 3, 5]],
  [[2, 5], [1, 5]],
  [[4, 1, 5], [2, 5], [1, 3, 5]],
  [[3, 5], [2, 5], [1, 5]],
  [[3, 4], [2, 5], [1, 5]],
  [[4, 1, 5], [3, 4], [2, 5], [1, 3, 5]],
  [[2, 4], [1, 5]],
  [[4, 1, 5], [2, 4], [1, 2, 5]],
  [[4, 1, 5], [4, 2, 5], [2, 3, 4], [1, 3, 5]],
  [[3, 5], [2, 4], [1, 5]],
  [[4, 1, 5], [3, 5], [2, 4], [1, 2, 5]],
  [[3, 4], [2, 4], [1, 5]],
  [[4, 1, 5], [3, 4], [2, 4], [1, 2, 5]],
  [[2, 3], [1, 5]],
  [[4, 1, 5], [2, 3], [1, 2, 5]],
  [[4, 1, 5], [4, 2, 5], [2, 3], [1, 3, 5]],
  [[1, 4]],
  [[4, 1, 5], [1, 2, 4]],
  [[4, 1, 5], [4, 2, 5], [1, 3, 4]],
  [[3, 5], [1, 4]],
  [[4, 1, 5], [3, 5], [1, 2, 4]],
  [[4, 1, 5], [4, 2, 5], [3, 5], [1, 3, 4]],
  [[3, 4], [1, 4]],
  [[4, 1, 5], [3, 4], [1, 2, 4]],
  [[2, 5], [1, 4]],
  [[4, 1, 5], [2, 5], [1, 2, 4]],
  [[4, 1, 5], [4, 2, 5], [2, 3, 5], [1, 3, 4]],
  [[3, 5], [2, 5], [1, 4]],
  [[4, 1, 5], [3, 5], [2, 5], [1, 2, 4]],
  [[3, 4], [2, 5], [1, 4]],
  [[4, 1, 5], [3, 4], [2, 5], [1, 2, 4]],
  [[2, 4], [1, 4]],
  [[4, 1, 5], [2, 4], [1, 3, 4]],
  [[3, 5], [2, 4], [1, 4]],
  [[4, 1, 5], [3, 5], [2, 4], [1, 3, 4]],
  [[3, 4], [2, 4], [1, 4]],
  [[2, 3], [1, 4]],
  [[4, 1, 5], [2, 3], [1, 2, 4]],
  [[4, 1, 5], [4, 2, 5], [2, 3], [1, 3, 4]],
  [[1, 3]],
  [[4, 1, 5], [1, 3]],
  [[4, 1, 5], [4, 2, 5], [1, 3]],
  [[4, 1, 5], [4, 2, 5], [4, 3, 5], [1, 3]],
  [[2, 5], [1, 3]],
  [[4, 1, 5], [2, 5], [1, 3]],
  [[4, 1, 5], [4, 2, 5], [2, 3, 5], [1, 3]],
  [[2, 4], [1, 3]],
  [[4, 1, 5], [2, 4], [1, 3]],
  [[4, 1, 5], [4, 2, 5], [2, 3, 4], [1, 3]],
  [[1, 2]],
  [[4, 1, 5], [1, 2]],
  [[4, 1, 5], [4, 2, 5], [1, 2]],
  [[4, 1, 5], [4, 2, 5], [4, 3, 5], [1, 2]],
  [[3, 5], [1, 2]],
  [[4, 1, 5], [3, 5], [1, 2]],
  [[4, 1, 5], [4, 2, 5], [3, 5], [1, 2]],
  [[3, 4], [1, 2]],
  [[4, 1, 5], [3, 4], [1, 2]],
  [[4, 1, 5], [4, 2, 5], [3, 4], [1, 2]]
]

private def g3WitA : List (Fin 6 × List (List (Fin 6)) × List (List (Fin 6))) :=
[
  (4, [[4, 1, 5], [4, 2, 5], [4, 3, 5], [4], [4], [4]], []),
  (4, [[4, 1, 5], [4, 2, 5], [4, 3, 5], [4], [4], [4]], [[2, 3]]),
  (4, [[4, 1, 5], [4, 2, 5], [4, 3, 5], [4], [4], [4]], [[1, 3]]),
  (4, [[4, 1, 5], [4, 2, 5], [4, 3, 5], [4], [4], [4]], [[1, 2]]),
  (3, [[3, 5], [3, 1, 5], [3, 2, 5], [3, 4], [3, 0, 1, 4], [3]], []),
  (3, [[3, 5], [3, 1, 5], [3, 2, 5], [3, 4], [3, 0, 1, 4], [3]], [[2, 4]]),
  (3, [[3, 5], [3, 1, 5], [3, 2, 5], [3, 4], [3, 0, 1, 4], [3]], [[1, 2, 4]]),
  (3, [[3, 5], [3, 1, 5], [3, 2, 5], [3, 4], [3, 0, 1, 4], [3]], [[1, 2]]),
  (3, [[3, 5], [3, 1, 5], [3, 4], [3, 2, 4], [3, 0, 1, 4], [3]], []),
  (3, [[3, 5], [3, 1, 5], [3, 4], [3, 2, 4], [3, 0, 1, 4], [3]], [[2, 5]]),
  (3, [[3, 5], [3, 1, 5], [3, 4], [3, 2, 4], [3, 0, 1, 4], [3]], [[1, 2, 5]]),
  (3, [[3, 5], [3, 1, 5], [3, 4], [3, 2, 4], [3, 0, 1, 4], [3]], [[1, 2]]),
  (2, [[2, 5], [2, 1, 5], [2, 3, 5], [2, 4], [2, 0, 1, 4], [2]], []),
  (2, [[2, 5], [2, 1, 5], [2, 3, 5], [2, 4], [2, 0, 1, 4], [2]], [[3, 4]]),
  (2, [[2, 5], [2, 1, 5], [2, 3, 5], [2, 4], [2, 0, 1, 4], [2]], [[1, 3, 4]]),
  (2, [[2, 5], [2, 1, 5], [2, 3, 5], [2, 4], [2, 0, 1, 4], [2]], [[1, 3]]),
  (2, [[2, 5], [2, 1, 5], [2, 4], [2, 3, 4], [2, 0, 1, 4], [2]], []),
  (2, [[2, 5], [2, 1, 5], [2, 4], [2, 3, 4], [2, 0, 1, 4], [2]], [[3, 5]]),
  (2, [[2, 5], [2, 1, 5], [2, 4], [2, 3, 4], [2, 0, 1, 4], [2]], [[1, 3, 5]]),
  (2, [[2, 5], [2, 1, 5], [2, 4], [2, 3, 4], [2, 0, 1, 4], [2]], [[1, 3]]),
  (2, [[2, 5], [2, 1, 5], [2, 3, 5], [2, 4], [2, 0, 3], [2]], []),
  (2, [[2, 5], [2, 1, 5], [2, 3, 5], [2, 4], [2, 0, 3], [2]], [[1, 4]]),
  (2, [[2, 5], [2, 1, 5], [2, 4], [2, 3, 4], [2, 0, 3], [2]], []),
  (2, [[2, 5], [2, 1, 5], [2, 4], [2, 3, 4], [2, 0, 3], [2]], [[4, 1, 3, 5]]),
  (2, [[2, 5], [2, 1, 5], [2, 4], [2, 3, 4], [2, 0, 3], [2]], [[1, 3, 5]]),
  (2, [[2, 5], [2, 1, 5], [2, 4], [2, 3, 4], [2, 0, 3], [2]], [[1, 4]]),
  (2, [[2, 5], [2, 4], [2, 1, 4], [2, 3, 4], [2, 0, 3], [2]], []),
  (2, [[2, 5], [2, 4], [2, 1, 4], [2, 3, 4], [2, 0, 3], [2]], [[1, 5]]),
  (1, [[1, 5], [1, 2, 5], [1, 3, 5], [1, 4], [1, 0, 2, 4], [1]], []),
  (1, [[1, 5], [1, 2, 5], [1, 3, 5], [1, 4], [1, 0, 2, 4], [1]], [[3, 4]]),
  (1, [[1, 5], [1, 2, 5], [1, 3, 5], [1, 4], [1, 0, 2, 4], [1]], [[2, 3, 4]]),
  (1, [[1, 5], [1, 2, 5], [1, 3, 5], [1, 4], [1, 0, 2, 4], [1]], [[2, 3]]),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 2, 4], [1]], []),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 2, 4], [1]], [[3, 5]]),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 2, 4], [1]], [[2, 3, 5]]),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 2, 4], [1]], [[2, 3]]),
  (1, [[1, 5], [1, 2, 5], [1, 3, 5], [1, 4], [1, 0, 3], [1]], []),
  (1, [[1, 5], [1, 2, 5], [1, 3, 5], [1, 4], [1, 0, 3], [1]], [[2, 4]]),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 3], [1]], []),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 3], [1]], [[4, 2, 3, 5]]),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 3], [1]], [[2, 3, 5]]),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 3], [1]], [[2, 4]]),
  (1, [[1, 5], [1, 4], [1, 2, 4], [1, 3, 4], [1, 0, 3], [1]], []),
  (1, [[1, 5], [1, 4], [1, 2, 4], [1, 3, 4], [1, 0, 3], [1]], [[2, 5]]),
  (1, [[1, 5], [1, 2, 5], [1, 3, 5], [1, 4], [1, 0, 2], [1]], []),
  (1, [[1, 5], [1, 2, 5], [1, 3, 5], [1, 4], [1, 0, 2], [1]], [[3, 4]]),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 2], [1]], []),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 2], [1]], [[4, 2, 3, 5]]),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 2], [1]], [[3, 5]]),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3, 4], [1, 0, 2], [1]], [[3, 2, 4]]),
  (1, [[1, 5], [1, 4], [1, 2, 4], [1, 3, 4], [1, 0, 2], [1]], []),
  (1, [[1, 5], [1, 4], [1, 2, 4], [1, 3, 4], [1, 0, 2], [1]], [[3, 5]]),
  (1, [[1, 5], [1, 2, 5], [1, 3, 5], [1, 0, 3], [1, 4, 2], [1]], []),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3], [1, 0, 2], [1]], []),
  (1, [[1, 5], [1, 2, 5], [1, 4], [1, 3], [1, 0, 2], [1]], [[4, 3, 5]]),
  (1, [[1, 5], [1, 4], [1, 2, 4], [1, 3], [1, 0, 2], [1]], []),
  (1, [[1, 5], [1, 4], [1, 2, 4], [1, 3], [1, 0, 2], [1]], [[4, 3, 5]]),
  (1, [[1, 4], [1, 2, 4], [1, 3, 4], [1, 0, 3], [1, 5, 2], [1]], [])
]

private lemma g1_checkB_ok : (checkAllB g1Adj g1Pairs g1Cap [] 3 g1WitB).isSome = true := by decide
private lemma g1_checkA_ok : (checkAllA g1Adj g1Pairs 0 g1Verts g1Cap [] 5 g1WitA).isSome = true := by decide
private lemma g2_checkB_ok : (checkAllB g2Adj g2Pairs g2Cap [] 4 g2WitB).isSome = true := by decide
private lemma g2_checkA_ok : (checkAllA g2Adj g2Pairs 1 g2Verts g2Cap [] 6 g2WitA).isSome = true := by decide
private lemma g3_checkB_ok : (checkAllB g3Adj g3Pairs g3Cap [] 4 g3WitB).isSome = true := by decide
private lemma g3_checkA_ok : (checkAllA g3Adj g3Pairs 1 g3Verts g3Cap [] 6 g3WitA).isSome = true := by decide

end ComputableGadgets

section GadgetSoundness
open Classical

private def BoolAdjChain {k : ℕ} (H : Fin k → Fin k → Bool) : List (Fin k) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => H a b = true ∧ BoolAdjChain H (b :: rest)

private def BoolIsWalk {k : ℕ} (H : Fin k → Fin k → Bool) (a b : Fin k) (L : List (Fin k)) : Prop :=
  L.head? = some a ∧ L.getLast? = some b ∧ BoolAdjChain H L

private def MatchWalks {k : ℕ} (H : Fin k → Fin k → Bool) :
    List (Fin k × Fin k) → List (List (Fin k)) → Prop
  | [], [] => True
  | (a, b) :: ps, L :: Ls => BoolIsWalk H a b L ∧ MatchWalks H ps Ls
  | _, _ => False

private def endpointCount {k : ℕ} (ps : List (Fin k × Fin k)) (a : Fin k) : ℕ :=
  (ps.map (fun p => (if p.1 = a then 1 else 0) + (if p.2 = a then 1 else 0))).sum

private def GadgetRoutable {k : ℕ} (H : Fin k → Fin k → Bool) (cap : Fin k → ℕ) (d : ℕ) : Prop :=
  (∀ ps : List (Fin k × Fin k), (∀ a, endpointCount ps a ≤ cap a) →
    ∃ Ls : List (List (Fin k)), MatchWalks H ps Ls ∧
      ∀ e : Sym2 (Fin k), (Ls.map (fun L => (listEdges L).count e)).sum ≤ 1) ∧
  (∀ (terms : List (Fin k)) (ps : List (Fin k × Fin k)),
    terms.length = d → (∀ a, terms.count a + endpointCount ps a ≤ cap a) →
    ∃ (x : Fin k) (tLs pLs : List (List (Fin k))),
      MatchWalks H (terms.map (fun t => (x, t))) tLs ∧
      MatchWalks H ps pLs ∧
      ∀ e : Sym2 (Fin k), ((tLs ++ pLs).map (fun L => (listEdges L).count e)).sum ≤ 1)

private lemma boolAdjChain_reverse {k : ℕ} {H : Fin k → Fin k → Bool}
    (hsym : ∀ a b, H a b = H b a) :
    ∀ {L : List (Fin k)}, BoolAdjChain H L → BoolAdjChain H L.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    have hrec := boolAdjChain_reverse hsym h.2
    have h1 : (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] := by simp
    rw [h1]
    obtain ⟨init, last, hEq⟩ := exists_snoc (L := (b :: rest).reverse) (by simp)
    have hlast : last = b := by
      have := congrArg 𝔞             hEq; simp at this; exact this.symm
    subst last
    rw [hEq] at hrec ⊢
    have haux : ∀ M : List (Fin k), BoolAdjChain H (M ++ [b]) → H b a = true →
        BoolAdjChain H ((M ++ [b]) ++ [a]) := by
      intro M
      induction M with
      | nil => intro _ hba; exact ⟨hba, trivial⟩
      | cons x t ih =>
        intro hM hba
        cases t with
        | nil => exact ⟨hM.1, hba, trivial⟩
        | cons y t' => exact ⟨hM.1, ih hM.2 hba⟩
    exact haux init hrec (by rw [hsym]; exact h.1)

private lemma boolIsWalk_reverse {k : ℕ} {H : Fin k → Fin k → Bool}
    (hsym : ∀ a b, H a b = H b a) {a b : Fin k} {L : List (Fin k)}
    (h : BoolIsWalk H a b L) : BoolIsWalk H b a L.reverse :=
  ⟨by rw [𝕧                 ]; exact h.2.1,
   by rw [𝕨                    ]; exact h.1,
   boolAdjChain_reverse hsym h.2.2⟩

private lemma checkAdjChain_sound {k : ℕ} (H : Fin k → Fin k → Bool) :
    ∀ L : List (Fin k), checkAdjChain H L = true → BoolAdjChain H L
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    simp only [checkAdjChain, 𝓧               ] at h
    exact ⟨h.1, checkAdjChain_sound H (b :: rest) h.2⟩

private lemma checkWalk_sound {k : ℕ} (H : Fin k → Fin k → Bool) (a b : Fin k) (L : List (Fin k))
    (h : checkWalk H a b L = true) : BoolIsWalk H a b L := by
  simp only [checkWalk, 𝓧               , beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, checkAdjChain_sound H L h.2⟩

private lemma allWalksMatch_sound {k : ℕ} (H : Fin k → Fin k → Bool) :
    ∀ (reqs : List (Fin k × Fin k)) (Ls : List (List (Fin k))),
      allWalksMatch H reqs Ls = true → MatchWalks H reqs Ls
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [allWalksMatch] at h
  | _ :: _, [], h => by simp [allWalksMatch] at h
  | (a, b) :: ps, L :: Ls, h => by
    simp only [allWalksMatch, 𝓧               ] at h
    exact ⟨checkWalk_sound H a b L h.1, allWalksMatch_sound H ps Ls h.2⟩

private lemma listNodupBool_sound {α : Type} [BEq α] [LawfulBEq α] :
    ∀ L : List α, listNodupBool L = true → L.Nodup
  | [], _ => 𝕟             
  | x :: xs, h => by
    simp only [listNodupBool, 𝓧               , 𝕱                ] at h
    have hnot : x ∉ xs := by
      intro hm
      have htrue : xs.contains x = true := by simp [hm]
      rw [h.1] at htrue; simp at htrue
    exact 𝓛.mpr               ⟨hnot, listNodupBool_sound xs h.2⟩

private lemma canonEdge_sym2 {k : ℕ} (a b : Fin k) :
    s((canonEdge a b).1, (canonEdge a b).2) = s(a, b) := by
  unfold canonEdge
  split_ifs
  · rfl
  · exact Sym2.eq_swap

private lemma canonEdge_le {k : ℕ} (a b : Fin k) : (canonEdge a b).1.val ≤ (canonEdge a b).2.val := by
  unfold canonEdge
  by_cases h : Nat.ble a.val b.val = true
  · simp only [h, ↓reduceIte]; exact Nat.le_of_ble_eq_true h
  · have hle : ¬ a.val ≤ b.val := fun hle => h (Nat.ble_eq.mpr hle)
    simp only [𝕲               ] at h
    simp only [h, 𝔩                 , ↓reduceIte]
    omega

private lemma walkCanonEdges_map_sym2 {k : ℕ} :
    ∀ L : List (Fin k), (walkCanonEdges L).map (fun p => s(p.1, p.2)) = listEdges L
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [walkCanonEdges, 𝓈            , listEdges, canonEdge_sym2]
    rw [walkCanonEdges_map_sym2 (b :: rest)]

private lemma walkCanonEdges_le {k : ℕ} :
    ∀ (L : List (Fin k)) (p : Fin k × Fin k), p ∈ walkCanonEdges L → p.1.val ≤ p.2.val
  | [], _, h => by simp [walkCanonEdges] at h
  | [_], _, h => by simp [walkCanonEdges] at h
  | a :: b :: rest, p, h => by
    simp only [walkCanonEdges, 𝓋            ] at h
    rcases h with rfl | h'
    · exact canonEdge_le a b
    · exact walkCanonEdges_le (b :: rest) p h'

private lemma count_flatMap_eq_sum {α β : Type} [DecidableEq β] (f : α → List β) (b : β) :
    ∀ L : List α, (L.flatMap f).count b = (L.map (fun x => (f x).count b)).sum
  | [] => rfl
  | x :: xs => by
    simp only [𝕩                , 𝕮                , 𝓈            , 𝔍            ]
    rw [count_flatMap_eq_sum f b xs]

private lemma checkWitnessPairs_sound {k : ℕ} {H : Fin k → Fin k → Bool}
    {reqs : List (Fin k × Fin k)} {Ls : List (List (Fin k))}
    (h : checkWitnessPairs H reqs Ls = true) :
    MatchWalks H reqs Ls ∧
    ∀ e : Sym2 (Fin k), (Ls.map (fun L => (listEdges L).count e)).sum ≤ 1 := by
  simp only [checkWitnessPairs, 𝓧               ] at h
  refine ⟨allWalksMatch_sound H reqs Ls h.1, ?_⟩
  have hnd_canon : (Ls.flatMap walkCanonEdges).Nodup := listNodupBool_sound _ h.2
  have hle_all : ∀ p ∈ Ls.flatMap walkCanonEdges, p.1.val ≤ p.2.val := by
    intro p hp
    rw [𝕣               ] at hp
    obtain ⟨L, _, hL⟩ := hp
    exact walkCanonEdges_le L p hL
  have hnd_edges : ((Ls.flatMap walkCanonEdges).map (fun p => s(p.1, p.2))).Nodup := by
    apply List.Nodup.map_on _ hnd_canon
    intro p hp q hq heq
    have hp_le := hle_all p hp
    have hq_le := hle_all q hq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have : p.1 = p.2 := Fin.ext (by have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega)
      exact Prod.ext (by rw [this, ← h2]) (by rw [← this, h1])
  have hmap_eq : (Ls.flatMap walkCanonEdges).map (fun p => s(p.1, p.2)) = Ls.flatMap listEdges := by
    rw [𝕥               ]
    congr 1; funext L; exact walkCanonEdges_map_sym2 L
  rw [hmap_eq] at hnd_edges
  intro e
  rw [← count_flatMap_eq_sum]
  exact 𝕠.mp                           hnd_edges e

private lemma matchWalks_append {k : ℕ} {H : Fin k → Fin k → Bool} :
    ∀ {ps1 ps2 : List (Fin k × Fin k)} {Ls1 Ls2 : List (List (Fin k))},
      Ls1.length = ps1.length →
      MatchWalks H (ps1 ++ ps2) (Ls1 ++ Ls2) →
      MatchWalks H ps1 Ls1 ∧ MatchWalks H ps2 Ls2
  | [], _, [], _, _, h => ⟨trivial, h⟩
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _ => by simp at hlen
  | (a, b) :: ps1, ps2, L :: Ls1, Ls2, hlen, h => by
    simp only [𝓫               , Nat.add_right_cancel_iff] at hlen
    have ⟨h1, h2⟩ := matchWalks_append hlen h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

private lemma matchWalks_length {k : ℕ} {H : Fin k → Fin k → Bool} :
    ∀ {ps : List (Fin k × Fin k)} {Ls : List (List (Fin k))},
      MatchWalks H ps Ls → Ls.length = ps.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | (_, _) :: ps, _ :: Ls, h => by simp [matchWalks_length h.2]

private lemma matchWalks_perm {k : ℕ} {H : Fin k → Fin k → Bool} :
    ∀ {ps1 ps2 : List (Fin k × Fin k)}, ps1.Perm ps2 →
      ∀ {Ls1 : List (List (Fin k))}, MatchWalks H ps1 Ls1 →
      ∃ Ls2 : List (List (Fin k)), MatchWalks H ps2 Ls2 ∧ Ls2.Perm Ls1
  | _, _, .nil, [], _ => ⟨[], trivial, .nil⟩
  | _, _, .nil, _ :: _, h => False.elim h
  | _, _, .cons (a, b) hperm, [], h => False.elim h
  | _, _, .cons (a, b) hperm, L :: Ls1, h => by
    obtain ⟨Ls2, hm2, hp2⟩ := matchWalks_perm hperm h.2
    exact ⟨L :: Ls2, ⟨h.1, hm2⟩, .cons L hp2⟩
  | _, _, .swap (a, b) (c, d) ps, L1 :: L2 :: Ls, h =>
    ⟨L2 :: L1 :: Ls, ⟨h.2.1, h.1, h.2.2⟩, .swap L1 L2 Ls⟩
  | _, _, .swap _ _ _, [], h => False.elim h
  | _, _, .swap _ _ _, [_], h => False.elim h.2
  | _, _, .trans h1 h2, Ls1, hm1 => by
    obtain ⟨Ls2, hm2, hp1⟩ := matchWalks_perm h1 hm1
    obtain ⟨Ls3, hm3, hp2⟩ := matchWalks_perm h2 hm2
    exact ⟨Ls3, hm3, hp2.trans hp1⟩

private lemma endpointCount_perm {k : ℕ} {ps1 ps2 : List (Fin k × Fin k)}
    (h : ps1.Perm ps2) (a : Fin k) : endpointCount ps1 a = endpointCount ps2 a :=
  (h.map _).sum_eq

private lemma endpointCount_cons {k : ℕ} (p : Fin k × Fin k) (ps : List (Fin k × Fin k)) (a : Fin k) :
    endpointCount (p :: ps) a = (if p.1 = a then 1 else 0) + (if p.2 = a then 1 else 0) + endpointCount ps a := by
  simp [endpointCount]

private lemma decAt_apply {k : ℕ} (rem : Fin k → ℕ) (u a : Fin k) :
    decAt rem u a = if a = u then rem a - 1 else rem a := by
  unfold decAt; by_cases h : a = u <;> simp [h]

-- Direct clean soundness proofs for `checkAllB`, `checkAllAB`, `checkAllA`!
private lemma checkAllB_step_spec {k : ℕ} {H : Fin k → Fin k → Bool}
    (rest : List (Fin k × Fin k)) (u v : Fin k) (huv : u ≠ v)
    (ihRest : ∀ fuel rem acc ps ws wsOut,
      checkAllB H rest rem acc fuel ws = some wsOut →
      ps.length ≤ fuel → (∀ p ∈ ps, p ∈ rest) → (∀ a, endpointCount ps a ≤ rem a) →
      ∃ ps' w, ps'.Perm ps ∧ checkWitnessPairs H (ps' ++ acc) w = true) :
    ∀ fuel rem acc ps ws wsOut,
      checkAllB_step (checkAllB H rest) u v fuel rem acc ws = some wsOut →
      ps.length ≤ fuel → (∀ p ∈ ps, p ∈ (u, v) :: rest) → (∀ a, endpointCount ps a ≤ rem a) →
      ∃ ps' w, ps'.Perm ps ∧ checkWitnessPairs H (ps' ++ acc) w = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem acc ps ws wsOut hchk hlen hmem hcap
    have hps : ps = [] := 𝓙                             (𝔖.mp           hlen)
    subst hps
    exact ihRest 0 rem acc [] ws wsOut hchk le_rfl (by simp) (fun a => by simp [endpointCount])
  | succ f' ihF =>
    intro rem acc ps ws wsOut hchk hlen hmem hcap
    unfold checkAllB_step at hchk
    cases h1 : checkAllB H rest rem acc (f' + 1) ws with
    | none => rw [h1] at hchk; simp at hchk
    | some ws1 =>
      rw [h1] at hchk; dsimp only at hchk
      by_cases hin : (u, v) ∈ ps
      · let ps1 := ps.erase (u, v)
        have hperm : ps.Perm ((u, v) :: ps1) := 𝔄                    hin
        have hlen1 : ps1.length ≤ f' := by
          have := hperm.length_eq; simp only [𝓫               ] at this; omega
        have hmem1 : ∀ p ∈ ps1, p ∈ (u, v) :: rest := fun p hp => hmem p (𝔃                     hp)
        have hu_ge : 1 ≤ rem u := by
          have h1 := hcap u; rw [endpointCount_perm hperm u, endpointCount_cons] at h1
          simp only [↓reduceIte] at h1; omega
        have hv_ge : 1 ≤ rem v := by
          have h1 := hcap v; rw [endpointCount_perm hperm v, endpointCount_cons] at h1
          simp only [↓reduceIte] at h1; omega
        have hcond : ((rem u != 0) && (rem v != 0)) = true := by
          simp only [𝓧               , bne_iff_ne]; omega
        rw [if_pos hcond] at hchk
        have hcap1 : ∀ a, endpointCount ps1 a ≤ dec2 rem u v a := by
          intro a
          have h1 := hcap a; rw [endpointCount_perm hperm a, endpointCount_cons] at h1
          unfold dec2; rw [decAt_apply, decAt_apply]
          by_cases hau : a = u
          · subst a; simp [huv] at h1 ⊢; omega
          · by_cases hav : a = v
            · subst a; simp [huv.symm] at h1 ⊢; omega
            · simp [hau, hav] at h1 ⊢; omega
        obtain ⟨ps1', w, hp1', hw⟩ := ihF (dec2 rem u v) ((u, v) :: acc) ps1 ws1 wsOut hchk hlen1 hmem1 hcap1
        refine ⟨ps1' ++ [(u, v)], w, ?_, ?_⟩
        · exact (𝓹                          (u, v) ps1').trans ((hp1'.cons (u, v)).trans hperm.symm)
        · simpa [𝓳                ] using hw
      · have hmem_rest : ∀ p ∈ ps, p ∈ rest := fun p hp => by
          have hm := hmem p hp
          simp only [𝓋            ] at hm
          exact hm.resolve_left (fun heq => hin (heq ▸ hp))
        exact ihRest (f' + 1) rem acc ps ws ws1 h1 hlen hmem_rest hcap

private lemma checkAllB_sound {k : ℕ} (H : Fin k → Fin k → Bool) :
    ∀ (allPairs : List (Fin k × Fin k)), (∀ p ∈ allPairs, p.1 ≠ p.2) →
      ∀ (fuel : ℕ) (rem : Fin k → ℕ) (acc ps : List (Fin k × Fin k))
        (ws wsOut : List (List (List (Fin k)))),
        checkAllB H allPairs rem acc fuel ws = some wsOut →
        ps.length ≤ fuel → (∀ p ∈ ps, p ∈ allPairs) → (∀ a, endpointCount ps a ≤ rem a) →
        ∃ ps' w, ps'.Perm ps ∧ checkWitnessPairs H (ps' ++ acc) w = true
  | [], _, fuel, rem, acc, ps, ws, wsOut, hchk, _, hmem, _ => by
    have hps : ps = [] := by
      cases ps with
      | nil => rfl
      | cons p _ => exact False.elim (by simpa using hmem p 𝓗                 )
    subst hps
    cases ws with
    | nil => simp [checkAllB] at hchk
    | cons w ws' =>
      simp only [checkAllB] at hchk
      split_ifs at hchk with hw
      exact ⟨[], w, .nil, hw⟩
  | (u, v) :: rest, hneq, fuel, rem, acc, ps, ws, wsOut, hchk, hlen, hmem, hcap =>
    checkAllB_step_spec rest u v (hneq (u, v) 𝓗                 )
      (checkAllB_sound H rest (fun p hp => hneq p (𝓩                    _ hp)))
      fuel rem acc ps ws wsOut hchk hlen hmem hcap

private lemma checkAllAB_step_spec {k : ℕ} {H : Fin k → Fin k → Bool}
    (rest : List (Fin k × Fin k)) (u v : Fin k) (huv : u ≠ v)
    (ihRest : ∀ fuel rem accT accP ps ws wsOut,
      checkAllAB H rest rem accT accP fuel ws = some wsOut →
      ps.length ≤ fuel → (∀ p ∈ ps, p ∈ rest) → (∀ a, endpointCount ps a ≤ rem a) →
      ∃ ps' x tLs pLs, ps'.Perm ps ∧ tLs.length = accT.length ∧
        checkWitnessPairs H (accT.map (fun t => (x, t)) ++ (ps' ++ accP)) (tLs ++ pLs) = true) :
    ∀ fuel rem accT accP ps ws wsOut,
      checkAllAB_step (checkAllAB H rest) u v fuel rem accT accP ws = some wsOut →
      ps.length ≤ fuel → (∀ p ∈ ps, p ∈ (u, v) :: rest) → (∀ a, endpointCount ps a ≤ rem a) →
      ∃ ps' x tLs pLs, ps'.Perm ps ∧ tLs.length = accT.length ∧
        checkWitnessPairs H (accT.map (fun t => (x, t)) ++ (ps' ++ accP)) (tLs ++ pLs) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem accT accP ps ws wsOut hchk hlen hmem hcap
    have hps : ps = [] := 𝓙                             (𝔖.mp           hlen)
    subst hps
    exact ihRest 0 rem accT accP [] ws wsOut hchk le_rfl (by simp) (fun a => by simp [endpointCount])
  | succ f' ihF =>
    intro rem accT accP ps ws wsOut hchk hlen hmem hcap
    unfold checkAllAB_step at hchk
    cases h1 : checkAllAB H rest rem accT accP (f' + 1) ws with
    | none => rw [h1] at hchk; simp at hchk
    | some ws1 =>
      rw [h1] at hchk; dsimp only at hchk
      by_cases hin : (u, v) ∈ ps
      · let ps1 := ps.erase (u, v)
        have hperm : ps.Perm ((u, v) :: ps1) := 𝔄                    hin
        have hlen1 : ps1.length ≤ f' := by
          have := hperm.length_eq; simp only [𝓫               ] at this; omega
        have hmem1 : ∀ p ∈ ps1, p ∈ (u, v) :: rest := fun p hp => hmem p (𝔃                     hp)
        have hu_ge : 1 ≤ rem u := by
          have h1 := hcap u; rw [endpointCount_perm hperm u, endpointCount_cons] at h1
          simp only [↓reduceIte] at h1; omega
        have hv_ge : 1 ≤ rem v := by
          have h1 := hcap v; rw [endpointCount_perm hperm v, endpointCount_cons] at h1
          simp only [↓reduceIte] at h1; omega
        have hcond : ((rem u != 0) && (rem v != 0)) = true := by
          simp only [𝓧               , bne_iff_ne]; omega
        rw [if_pos hcond] at hchk
        have hcap1 : ∀ a, endpointCount ps1 a ≤ dec2 rem u v a := by
          intro a
          have h1 := hcap a; rw [endpointCount_perm hperm a, endpointCount_cons] at h1
          unfold dec2; rw [decAt_apply, decAt_apply]
          by_cases hau : a = u
          · subst a; simp [huv] at h1 ⊢; omega
          · by_cases hav : a = v
            · subst a; simp [huv.symm] at h1 ⊢; omega
            · simp [hau, hav] at h1 ⊢; omega
        obtain ⟨ps1', x, tLs, pLs, hp1', htl, hw⟩ :=
          ihF (dec2 rem u v) accT ((u, v) :: accP) ps1 ws1 wsOut hchk hlen1 hmem1 hcap1
        refine ⟨ps1' ++ [(u, v)], x, tLs, pLs, ?_, htl, ?_⟩
        · exact (𝓹                          (u, v) ps1').trans ((hp1'.cons (u, v)).trans hperm.symm)
        · simpa [𝓳                ] using hw
      · have hmem_rest : ∀ p ∈ ps, p ∈ rest := fun p hp => by
          have hm := hmem p hp
          simp only [𝓋            ] at hm
          exact hm.resolve_left (fun heq => hin (heq ▸ hp))
        exact ihRest (f' + 1) rem accT accP ps ws ws1 h1 hlen hmem_rest hcap

private lemma checkAllAB_sound {k : ℕ} (H : Fin k → Fin k → Bool) :
    ∀ (allPairs : List (Fin k × Fin k)), (∀ p ∈ allPairs, p.1 ≠ p.2) →
      ∀ (fuel : ℕ) (rem : Fin k → ℕ) (accT : List (Fin k)) (accP ps : List (Fin k × Fin k))
        (ws wsOut : List (Fin k × List (List (Fin k)) × List (List (Fin k)))),
        checkAllAB H allPairs rem accT accP fuel ws = some wsOut →
        ps.length ≤ fuel → (∀ p ∈ ps, p ∈ allPairs) → (∀ a, endpointCount ps a ≤ rem a) →
        ∃ ps' x tLs pLs, ps'.Perm ps ∧ tLs.length = accT.length ∧
          checkWitnessPairs H (accT.map (fun t => (x, t)) ++ (ps' ++ accP)) (tLs ++ pLs) = true
  | [], _, fuel, rem, accT, accP, ps, ws, wsOut, hchk, _, hmem, _ => by
    have hps : ps = [] := by
      cases ps with
      | nil => rfl
      | cons p _ => exact False.elim (by simpa using hmem p 𝓗                 )
    subst hps
    cases ws with
    | nil => simp [checkAllAB] at hchk
    | cons w ws' =>
      rcases w with ⟨x, tLs, pLs⟩
      simp only [checkAllAB] at hchk
      split_ifs at hchk with hw
      simp only [𝓧               , beq_iff_eq] at hw
      exact ⟨[], x, tLs, pLs, .nil, hw.1, hw.2⟩
  | (u, v) :: rest, hneq, fuel, rem, accT, accP, ps, ws, wsOut, hchk, hlen, hmem, hcap =>
    checkAllAB_step_spec rest u v (hneq (u, v) 𝓗                 )
      (checkAllAB_sound H rest (fun p hp => hneq p (𝓩                    _ hp)))
      fuel rem accT accP ps ws wsOut hchk hlen hmem hcap

private lemma checkAllA_step_spec {k : ℕ} {H : Fin k → Fin k → Bool}
    (allPairs : List (Fin k × Fin k)) (hneq : ∀ p ∈ allPairs, p.1 ≠ p.2) (pfuel : ℕ)
    (rest : List (Fin k)) (v : Fin k)
    (ihRest : ∀ need rem accT terms ps ws wsOut,
      checkAllA H allPairs pfuel rest rem accT need ws = some wsOut →
      terms.length = need → (∀ t ∈ terms, t ∈ rest) →
      ps.length ≤ pfuel → (∀ p ∈ ps, p ∈ allPairs) →
      (∀ a, terms.count a + endpointCount ps a ≤ rem a) →
      ∃ terms' ps' x tLs pLs, terms'.Perm terms ∧ ps'.Perm ps ∧
        tLs.length = (terms' ++ accT).length ∧
        checkWitnessPairs H ((terms' ++ accT).map (fun t => (x, t)) ++ ps') (tLs ++ pLs) = true) :
    ∀ need rem accT terms ps ws wsOut,
      checkAllA_step (fun r t w => checkAllAB H allPairs r t [] pfuel w)
        (checkAllA H allPairs pfuel rest) v need rem accT ws = some wsOut →
      terms.length = need → (∀ t ∈ terms, t ∈ v :: rest) →
      ps.length ≤ pfuel → (∀ p ∈ ps, p ∈ allPairs) →
      (∀ a, terms.count a + endpointCount ps a ≤ rem a) →
      ∃ terms' ps' x tLs pLs, terms'.Perm terms ∧ ps'.Perm ps ∧
        tLs.length = (terms' ++ accT).length ∧
        checkWitnessPairs H ((terms' ++ accT).map (fun t => (x, t)) ++ ps') (tLs ++ pLs) = true := by
  intro need
  induction need with
  | zero =>
    intro rem accT terms ps ws wsOut hchk hlen _ hplen hpmem hcap
    have ht : terms = [] := 𝓙                             hlen
    subst ht
    obtain ⟨ps', x, tLs, pLs, hp', htl, hw⟩ :=
      checkAllAB_sound H allPairs hneq pfuel rem accT [] ps ws wsOut hchk hplen hpmem
        (fun a => by simpa using hcap a)
    exact ⟨[], ps', x, tLs, pLs, .nil, hp', by simpa using htl, by simpa using hw⟩
  | succ n' ihN =>
    intro rem accT terms ps ws wsOut hchk hlen htmem hplen hpmem hcap
    unfold checkAllA_step at hchk
    cases h1 : checkAllA H allPairs pfuel rest rem accT (n' + 1) ws with
    | none => rw [h1] at hchk; simp at hchk
    | some ws1 =>
      rw [h1] at hchk; dsimp only at hchk
      by_cases hin : v ∈ terms
      · let terms1 := terms.erase v
        have hperm : terms.Perm (v :: terms1) := 𝔄                    hin
        have hlen1 : terms1.length = n' := by
          have := hperm.length_eq; simp only [𝓫               ] at this; omega
        have htmem1 : ∀ t ∈ terms1, t ∈ v :: rest := fun t ht => htmem t (𝔃                     ht)
        have hv_ge : 1 ≤ rem v := by
          have h1 := hcap v; rw [hperm.count_eq v, 𝕭                   ] at h1; omega
        have hcond : (rem v != 0) = true := by simp only [bne_iff_ne]; omega
        rw [if_pos hcond] at hchk
        have hcap1 : ∀ a, terms1.count a + endpointCount ps a ≤ decAt rem v a := by
          intro a
          have h1 := hcap a
          rw [hperm.count_eq a] at h1
          simp only [𝓜              , beq_iff_eq] at h1
          rw [decAt_apply]
          by_cases hav : a = v
          · subst a; simp at h1 ⊢; omega
          · have hne : v ≠ a := fun h => hav h.symm
            simp [hav, hne] at h1 ⊢; omega
        obtain ⟨terms1', ps', x, tLs, pLs, htp', hpp', htl, hw⟩ :=
          ihN (decAt rem v) (v :: accT) terms1 ps ws1 wsOut hchk hlen1 htmem1 hplen hpmem hcap1
        refine ⟨terms1' ++ [v], ps', x, tLs, pLs, ?_, hpp', ?_, ?_⟩
        · exact (𝓹                          v terms1').trans ((htp'.cons v).trans hperm.symm)
        · simpa [𝓳                ] using htl
        · simpa [𝓳                ] using hw
      · have htmem_rest : ∀ t ∈ terms, t ∈ rest := fun t ht => by
          have hm := htmem t ht; simp only [𝓋            ] at hm
          exact hm.resolve_left (fun heq => hin (heq ▸ ht))
        exact ihRest (n' + 1) rem accT terms ps ws ws1 h1 hlen htmem_rest hplen hpmem hcap

private lemma checkAllA_sound {k : ℕ} (H : Fin k → Fin k → Bool)
    (allPairs : List (Fin k × Fin k)) (hneq : ∀ p ∈ allPairs, p.1 ≠ p.2) (pfuel : ℕ) :
    ∀ (verts : List (Fin k)) (need : ℕ) (rem : Fin k → ℕ) (accT terms : List (Fin k))
      (ps : List (Fin k × Fin k))
      (ws wsOut : List (Fin k × List (List (Fin k)) × List (List (Fin k)))),
      checkAllA H allPairs pfuel verts rem accT need ws = some wsOut →
      terms.length = need → (∀ t ∈ terms, t ∈ verts) →
      ps.length ≤ pfuel → (∀ p ∈ ps, p ∈ allPairs) →
      (∀ a, terms.count a + endpointCount ps a ≤ rem a) →
      ∃ terms' ps' x tLs pLs, terms'.Perm terms ∧ ps'.Perm ps ∧
        tLs.length = (terms' ++ accT).length ∧
        checkWitnessPairs H ((terms' ++ accT).map (fun t => (x, t)) ++ ps') (tLs ++ pLs) = true
  | [], 0, rem, accT, terms, ps, ws, wsOut, hchk, hlen, _, hplen, hpmem, hcap => by
    have ht : terms = [] := 𝓙                             hlen
    subst ht
    obtain ⟨ps', x, tLs, pLs, hp', htl, hw⟩ :=
      checkAllAB_sound H allPairs hneq pfuel rem accT [] ps ws wsOut hchk hplen hpmem
        (fun a => by simpa using hcap a)
    exact ⟨[], ps', x, tLs, pLs, .nil, hp', by simpa using htl, by simpa using hw⟩
  | [], n' + 1, _, _, terms, _, _, _, _, hlen, htmem, _, _, _ => by
    cases terms with
    | nil => simp at hlen
    | cons t _ => exact False.elim (by simpa using htmem t 𝓗                 )
  | v :: rest, need, rem, accT, terms, ps, ws, wsOut, hchk, hlen, htmem, hplen, hpmem, hcap =>
    checkAllA_step_spec allPairs hneq pfuel rest v
      (checkAllA_sound H allPairs hneq pfuel rest)
      need rem accT terms ps ws wsOut hchk hlen htmem hplen hpmem hcap

/-- Canonicalize an arbitrary pair list (handling self-pairs and reversed pairs) into a
routing from any routing of the canonical non-self pairs. -/
private lemma lift_pair_routing {k : ℕ} {H : Fin k → Fin k → Bool}
    (hsym : ∀ a b, H a b = H b a) :
    ∀ (ps : List (Fin k × Fin k)) (Ls : List (List (Fin k))),
      MatchWalks H ((ps.filter (fun p => p.1 ≠ p.2)).map (fun p => if p.1.val < p.2.val then p else (p.2, p.1))) Ls →
      ∃ Ls' : List (List (Fin k)),
        MatchWalks H ps Ls' ∧
        ∀ e : Sym2 (Fin k), (Ls'.map (fun L => (listEdges L).count e)).sum =
          (Ls.map (fun L => (listEdges L).count e)).sum
  | [], [], _ => ⟨[], trivial, fun _ => rfl⟩
  | [], _ :: _, h => False.elim h
  | (a, b) :: rest, Ls, h => by
    by_cases hab : a = b
    · subst b
      simp only [𝓾               , ne_eq, not_true_eq_false, decide_false, 𝔩                 , ↓reduceIte] at h
      obtain ⟨Ls', hm', hsum'⟩ := lift_pair_routing hsym rest Ls h
      refine ⟨[a] :: Ls', ⟨⟨rfl, rfl, trivial⟩, hm'⟩, fun e => ?_⟩
      simp [listEdges, hsum' e]
    · simp only [𝓾               , ne_eq, hab, not_false_eq_true, decide_true, ↓reduceIte, 𝓈            ] at h
      cases Ls with
      | nil => exact False.elim h
      | cons L Ls_rest =>
        by_cases hlt : a.val < b.val
        · simp only [if_pos hlt] at h
          obtain ⟨Ls', hm', hsum'⟩ := lift_pair_routing hsym rest Ls_rest h.2
          refine ⟨L :: Ls', ⟨h.1, hm'⟩, fun e => by simp [hsum' e]⟩
        · simp only [if_neg hlt] at h
          obtain ⟨Ls', hm', hsum'⟩ := lift_pair_routing hsym rest Ls_rest h.2
          refine ⟨L.reverse :: Ls', ⟨boolIsWalk_reverse hsym h.1, hm'⟩, fun e => ?_⟩
          simp only [𝓈            , 𝔍            , listEdges_reverse, 𝔧                 , hsum' e]

private lemma endpointCount_filter_canon_le {k : ℕ} :
    ∀ (ps : List (Fin k × Fin k)) (a : Fin k),
      endpointCount ((ps.filter (fun p => p.1 ≠ p.2)).map (fun p => if p.1.val < p.2.val then p else (p.2, p.1))) a ≤
      endpointCount ps a
  | [], _ => le_rfl
  | (x, y) :: rest, a => by
    have ih := endpointCount_filter_canon_le rest a
    by_cases hxy : x = y
    · subst y
      have hf : ((x, x) :: rest).filter (fun p => p.1 ≠ p.2) = rest.filter (fun p => p.1 ≠ p.2) := by
        rw [𝓾               , if_neg (by simp)]
      rw [hf, endpointCount_cons]
      omega
    · have hf : ((x, y) :: rest).filter (fun p => p.1 ≠ p.2) = (x, y) :: rest.filter (fun p => p.1 ≠ p.2) := by
        rw [𝓾               , if_pos (by simp [hxy])]
      rw [hf, 𝓈            , endpointCount_cons, endpointCount_cons]
      by_cases hlt : x.val < y.val <;> simp only [hlt, ↓reduceIte] <;> omega

private lemma sum_endpointCount {k : ℕ} :
    ∀ ps : List (Fin k × Fin k), ∑ a : Fin k, endpointCount ps a = 2 * ps.length
  | [] => by simp [endpointCount]
  | (x, y) :: rest => by
    have h1 : ∀ a : Fin k, endpointCount ((x, y) :: rest) a =
        ((if x = a then 1 else 0) + (if y = a then 1 else 0)) + endpointCount rest a :=
      endpointCount_cons (x, y) rest
    simp_rw [h1, 𝓉                     ]
    have hx : ∑ a : Fin k, (if x = a then (1 : ℕ) else 0) = 1 := by simp
    have hy : ∑ a : Fin k, (if y = a then (1 : ℕ) else 0) = 1 := by simp
    rw [hx, hy, sum_endpointCount rest]
    simp; omega

private lemma sum_count_eq_length {k : ℕ} :
    ∀ L : List (Fin k), ∑ a : Fin k, L.count a = L.length
  | [] => by simp
  | x :: xs => by
    simp only [𝓜              , beq_iff_eq, 𝓉                     , 𝓫               ]
    have hx : ∑ a : Fin k, (if x = a then (1 : ℕ) else 0) = 1 := by simp
    rw [sum_count_eq_length xs, hx]

/-- Master bridge: converts the two `decide`-verified boolean checks into `GadgetRoutable H cap d`. -/
private lemma gadgetRoutable_of_checks {k d bfuel pfuel : ℕ}
    {H : Fin k → Fin k → Bool} {cap : Fin k → ℕ}
    {verts : List (Fin k)} {allPairs : List (Fin k × Fin k)}
    {witB : List (List (List (Fin k)))}
    {witA : List (Fin k × List (List (Fin k)) × List (List (Fin k)))}
    (hsym : ∀ a b, H a b = H b a)
    (hneq : ∀ p ∈ allPairs, p.1 ≠ p.2)
    (hverts : ∀ a : Fin k, 1 ≤ cap a → a ∈ verts)
    (hpairs : ∀ a b : Fin k, a.val < b.val → 1 ≤ cap a → 1 ≤ cap b → (a, b) ∈ allPairs)
    (hbfuel : ∑ a : Fin k, cap a ≤ 2 * bfuel + 1)
    (hpfuel : ∑ a : Fin k, cap a ≤ d + 2 * pfuel + 1)
    (hB : (checkAllB H allPairs cap [] bfuel witB).isSome = true)
    (hA : (checkAllA H allPairs pfuel verts cap [] d witA).isSome = true) :
    GadgetRoutable H cap d := by
  rw [𝕁                       ] at hB hA
  obtain ⟨wsOutB, hB'⟩ := hB
  obtain ⟨wsOutA, hA'⟩ := hA
  constructor
  · -- Demand B
    intro ps hcap
    let cps := (ps.filter (fun p => p.1 ≠ p.2)).map (fun p => if p.1.val < p.2.val then p else (p.2, p.1))
    have hc_cap : ∀ a, endpointCount cps a ≤ cap a := fun a =>
      le_trans (endpointCount_filter_canon_le ps a) (hcap a)
    have hc_len : cps.length ≤ bfuel := by
      have h1 := sum_endpointCount cps
      have h2 : ∑ a : Fin k, endpointCount cps a ≤ ∑ a : Fin k, cap a :=
        𝒬                 (fun a _ => hc_cap a)
      omega
    have hc_mem : ∀ p ∈ cps, p ∈ allPairs := by
      intro p hp
      rw [𝔀           ] at hp
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hp
      rw [𝔭              ] at hxy
      have hne : x ≠ y := by simpa using hxy.2
      have hx_cap : 1 ≤ cap x := by
        have h1 := hcap x
        have hmem : (x, y) ∈ ps := hxy.1
        obtain ⟨A, B, hEq⟩ := 𝓀.mp                   hmem
        have : 1 ≤ endpointCount ps x := by
          rw [hEq]; simp [endpointCount]; omega
        omega
      have hy_cap : 1 ≤ cap y := by
        have h1 := hcap y
        obtain ⟨A, B, hEq⟩ := 𝓀.mp                   hxy.1
        have : 1 ≤ endpointCount ps y := by
          rw [hEq]; simp [endpointCount]; omega
        omega
      by_cases hlt : x.val < y.val
      · simp only [if_pos hlt]; exact hpairs x y hlt hx_cap hy_cap
      · simp only [if_neg hlt]
        have hlt' : y.val < x.val := by
          have : x.val ≠ y.val := fun h => hne (Fin.ext h); omega
        exact hpairs y x hlt' hy_cap hx_cap
    obtain ⟨cps', w, hperm, hw⟩ := checkAllB_sound H allPairs hneq bfuel cap [] cps witB wsOutB hB' hc_len hc_mem hc_cap
    rw [𝔮              ] at hw
    obtain ⟨hm_w, hdisj_w⟩ := checkWitnessPairs_sound hw
    obtain ⟨Ls, hm_Ls, hLs_perm⟩ := matchWalks_perm hperm hm_w
    obtain ⟨Ls', hm_Ls', hsum_Ls'⟩ := lift_pair_routing hsym ps Ls hm_Ls
    refine ⟨Ls', hm_Ls', fun e => ?_⟩
    rw [hsum_Ls' e, (hLs_perm.map _).sum_eq]
    exact hdisj_w e
  · -- Demand A
    intro terms ps htlen hcap
    let cps := (ps.filter (fun p => p.1 ≠ p.2)).map (fun p => if p.1.val < p.2.val then p else (p.2, p.1))
    have hc_cap : ∀ a, terms.count a + endpointCount cps a ≤ cap a := fun a => by
      dsimp only [cps]; have := endpointCount_filter_canon_le ps a; have := hcap a; omega
    have hc_len : cps.length ≤ pfuel := by
      have h1 := sum_endpointCount cps
      have h2 := sum_count_eq_length terms
      have h3 : ∑ a : Fin k, (terms.count a + endpointCount cps a) ≤ ∑ a : Fin k, cap a :=
        𝒬                 (fun a _ => hc_cap a)
      rw [𝓉                     ] at h3
      omega
    have ht_mem : ∀ t ∈ terms, t ∈ verts := fun t ht => by
      have h1 := hcap t
      have h2 : 1 ≤ terms.count t := 𝓭.mpr                  ht
      exact hverts t (by omega)
    have hc_mem : ∀ p ∈ cps, p ∈ allPairs := by
      intro p hp
      rw [𝔀           ] at hp
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hp
      rw [𝔭              ] at hxy
      have hne : x ≠ y := by simpa using hxy.2
      have hx_cap : 1 ≤ cap x := by
        have h1 := hcap x
        obtain ⟨A, B, hEq⟩ := 𝓀.mp                   hxy.1
        have : 1 ≤ endpointCount ps x := by rw [hEq]; simp [endpointCount]; omega
        omega
      have hy_cap : 1 ≤ cap y := by
        have h1 := hcap y
        obtain ⟨A, B, hEq⟩ := 𝓀.mp                   hxy.1
        have : 1 ≤ endpointCount ps y := by rw [hEq]; simp [endpointCount]; omega
        omega
      by_cases hlt : x.val < y.val
      · simp only [if_pos hlt]; exact hpairs x y hlt hx_cap hy_cap
      · simp only [if_neg hlt]
        have hlt' : y.val < x.val := by have : x.val ≠ y.val := fun h => hne (Fin.ext h); omega
        exact hpairs y x hlt' hy_cap hx_cap
    obtain ⟨terms', cps', x, tLs, pLs, htperm, hpperm, htl, hw⟩ :=
      checkAllA_sound H allPairs hneq pfuel verts d cap [] terms cps witA wsOutA hA'
        htlen ht_mem hc_len hc_mem hc_cap
    rw [𝔮              ] at htl hw
    obtain ⟨hm_all, hdisj_all⟩ := checkWitnessPairs_sound hw
    have htl_map : tLs.length = (terms'.map (fun t => (x, t))).length := by simp [htl]
    obtain ⟨hm_t', hm_p'⟩ := matchWalks_append htl_map hm_all
    obtain ⟨tLs2, hm_t2, ht2_perm⟩ := matchWalks_perm (htperm.map (fun t => (x, t))) hm_t'
    obtain ⟨pLs2, hm_p2, hp2_perm⟩ := matchWalks_perm hpperm hm_p'
    obtain ⟨pLs', hm_p', hsum_p'⟩ := lift_pair_routing hsym ps pLs2 hm_p2
    refine ⟨x, tLs2, pLs', hm_t2, hm_p', fun e => ?_⟩
    simp only [𝔘              , 𝔗              ]
    rw [hsum_p' e, (ht2_perm.map _).sum_eq, (hp2_perm.map _).sum_eq]
    simpa [𝔘              , 𝔗              ] using hdisj_all e

end GadgetSoundness

private lemma gadget1_routable : GadgetRoutable g1Adj g1Cap 5 :=
  gadgetRoutable_of_checks (bfuel := 3) (pfuel := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    g1_checkB_ok g1_checkA_ok

private lemma gadget2_routable : GadgetRoutable g2Adj g2Cap 6 :=
  gadgetRoutable_of_checks (bfuel := 4) (pfuel := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    g2_checkB_ok g2_checkA_ok

private lemma gadget3_routable : GadgetRoutable g3Adj g3Cap 6 :=
  gadgetRoutable_of_checks (bfuel := 4) (pfuel := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    g3_checkB_ok g3_checkA_ok

private lemma g1Adj_symm : ∀ a b : Fin 4, g1Adj a b = g1Adj b a := by decide
private lemma g2Adj_symm : ∀ a b : Fin 5, g2Adj a b = g2Adj b a := by decide
private lemma g3Adj_symm : ∀ a b : Fin 6, g3Adj a b = g3Adj b a := by decide
private lemma g1Cap_sum : ∑ a : Fin 4, g1Cap a = 6 := by decide
private lemma g2Cap_sum : ∑ a : Fin 5, g2Cap a = 8 := by decide
private lemma g3Cap_sum : ∑ a : Fin 6, g3Cap a = 9 := by decide

section GadgetReplacement
open Classical

private lemma listEdges_append_of_last_head {V : Type} {L1 L2 : List V} {a b : V}
    (h1 : L1.getLast? = some a) (h2 : L2.head? = some b) :
    listEdges (L1 ++ L2) = listEdges L1 ++ s(a, b) :: listEdges L2 := by
  have hne1 : L1 ≠ [] := by intro h; rw [h] at h1; simp at h1
  obtain ⟨A, x, hEq1⟩ := exists_snoc hne1
  have hx : x = a := by rw [hEq1, 𝓍                   ] at h1; exact 𝓏               h1
  subst x
  cases L2 with
  | nil => simp at h2
  | cons y B =>
    simp only [𝔂              , 𝓔                ] at h2
    subst y
    rw [hEq1]
    have hassoc : (A ++ [a]) ++ (b :: B) = A ++ a :: (b :: B) := by simp
    rw [hassoc, listEdges_append_cons A a (b :: B)]
    rfl

private lemma mAdjChain_append_of_last_head {V : Type} {G : MGraph V} {L1 L2 : List V} {a b : V}
    (h1 : L1.getLast? = some a) (h2 : L2.head? = some b)
    (hc1 : MAdjChain G L1) (hc2 : MAdjChain G L2) (hab : 0 < G.mult a b) :
    MAdjChain G (L1 ++ L2) := by
  have hne1 : L1 ≠ [] := by intro h; rw [h] at h1; simp at h1
  obtain ⟨A, x, hEq1⟩ := exists_snoc hne1
  have hx : x = a := by rw [hEq1, 𝓍                   ] at h1; exact 𝓏               h1
  subst x
  cases L2 with
  | nil => simp at h2
  | cons y B =>
    simp only [𝔂              , 𝓔                ] at h2
    subst y
    rw [hEq1] at hc1 ⊢
    have hassoc : (A ++ [a]) ++ (b :: B) = A ++ a :: (b :: B) := by simp
    rw [hassoc]
    exact mAdjChain_append_cons A a (b :: B) hc1 ⟨hab, hc2⟩

private lemma mAdjChain_append_left {V : Type} {G : MGraph V} :
    ∀ {L1 L2 : List V}, MAdjChain G (L1 ++ L2) → MAdjChain G L1
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: rest, _, h => ⟨h.1, mAdjChain_append_left (L1 := b :: rest) h.2⟩

private lemma mAdjChain_append_right {V : Type} {G : MGraph V} :
    ∀ {L1 L2 : List V}, MAdjChain G (L1 ++ L2) → MAdjChain G L2
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: b :: rest, _, h => mAdjChain_append_right (L1 := b :: rest) h.2

/-- Decidable-instance-independent list multiplicity (zero `BEq` mismatch!). -/
private noncomputable def ecount {α : Type} (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => (if x = a then 1 else 0) + ecount a xs

private lemma ecount_eq_listCount_dec {α : Type} (dec : DecidableEq α) (a : α) :
    ∀ L : List α, @𝔱          α (@instBEqOfDecidableEq α dec) a L = ecount a L
  | [] => rfl
  | x :: xs => by
    have h1 := ecount_eq_listCount_dec dec a xs
    change (@𝔱          α (@instBEqOfDecidableEq α dec) a (x :: xs)) = _
    rw [𝓜              , ecount, h1]
    by_cases hxa : x = a
    · subst x
      have hbeq : @BEq.beq α (@instBEqOfDecidableEq α dec) a a = true := by
        dsimp [BEq.beq, instBEqOfDecidableEq]; exact decide_eq_true rfl
      rw [if_pos hbeq, if_pos rfl]; omega
    · have hbeq : @BEq.beq α (@instBEqOfDecidableEq α dec) x a = false := by
        dsimp [BEq.beq, instBEqOfDecidableEq]; exact decide_eq_false hxa
      rw [if_neg (by simp [hbeq]), if_neg hxa]; omega

private lemma sum_map_toList {α : Type} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, 𝕔                ]; rfl

private lemma ecount_eq_listCount {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ L : List α, ecount a L = L.count a
  | [] => rfl
  | x :: xs => by
    simp only [ecount, 𝓜              , beq_iff_eq]
    rw [ecount_eq_listCount a xs]; omega

private lemma ecount_append {α : Type} (a : α) :
    ∀ L1 L2 : List α, ecount a (L1 ++ L2) = ecount a L1 + ecount a L2
  | [], _ => by simp [ecount]
  | x :: xs, L2 => by simp only [𝓿               , ecount, ecount_append a xs L2]; omega

private lemma ecount_reverse {α : Type} (a : α) :
    ∀ L : List α, ecount a L.reverse = ecount a L
  | [] => rfl
  | x :: xs => by
    simp only [𝔪                , ecount_append, ecount, add_zero, ecount_reverse a xs]
    omega

private lemma ecount_eq_zero {α : Type} {a : α} :
    ∀ {L : List α}, a ∉ L → ecount a L = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [𝓋            , not_or] at h
    simp only [ecount, if_neg (Ne.symm h.1), zero_add]
    exact ecount_eq_zero h.2

private lemma ecount_pos_mem {α : Type} {a : α} :
    ∀ {L : List α}, 0 < ecount a L → a ∈ L
  | [], h => by simp [ecount] at h
  | x :: xs, h => by
    simp only [ecount] at h
    by_cases hxa : x = a
    · subst x; exact 𝓗                 
    · simp only [if_neg hxa, zero_add] at h
      exact 𝓩                    _ (ecount_pos_mem h)

private lemma ecount_map_of_injective {α β : Type} (f : α → β) (hf : 𝒷                  f) (a : α) :
    ∀ L : List α, ecount (f a) (L.map f) = ecount a L
  | [] => rfl
  | x :: xs => by
    simp only [𝓈            , ecount, ecount_map_of_injective f hf a xs]
    by_cases hxa : x = a
    · subst x; simp
    · have hne : f x ≠ f a := fun h => hxa (hf h)
      simp [hxa, hne]

/-- `x` does not appear twice in `L` (avoids any `BEq` instance mismatch). -/
private def NoDouble {α : Type} (x : α) (L : List α) : Prop :=
  ¬ ∃ A B C : List α, L = A ++ x :: (B ++ x :: C)

/-- Shortcut any walk so a chosen vertex `x` appears at most once without increasing edge counts. -/
private lemma exists_shortcut_at {V : Type} {G : MGraph V} (x : V) :
    ∀ n : ℕ, ∀ {a b : V} (L : List V), L.length ≤ n → MIsWalk G a b L →
      ∃ L' : List V, MIsWalk G a b L' ∧ NoDouble x L' ∧
        ∀ e : Sym2 V, ecount e (listEdges L') ≤ ecount e (listEdges L) := by
  intro n
  induction n with
  | zero =>
    intro a b L hlen hw
    have : L = [] := 𝓙                             (𝔖.mp           hlen)
    subst this; exact absurd hw.1 (by simp)
  | succ n ih =>
    intro a b L hlen hw
    by_cases hnd : NoDouble x L
    · exact ⟨L, hw, hnd, fun _ => le_rfl⟩
    · unfold NoDouble at hnd; push Not at hnd
      obtain ⟨A0, B0, C0, hEq⟩ := hnd
      let L1 := A0 ++ x :: C0
      have hL1_len : L1.length ≤ n := by
        have : L.length = A0.length + B0.length + C0.length + 2 := by rw [hEq]; simp; omega
        have : L1.length = A0.length + C0.length + 1 := by simp [L1]; omega
        omega
      have hL1_head : L1.head? = some a := by
        cases A0 with
        | nil => simpa [L1, hEq] using hw.1
        | cons u us => simpa [L1, hEq] using hw.1
      have hL1_last : L1.getLast? = some b := by
        have h1 : L.getLast? = (x :: C0).getLast? := by
          rw [hEq]
          have : A0 ++ x :: (B0 ++ x :: C0) = (A0 ++ x :: B0) ++ (x :: C0) := by simp
          rw [this, 𝓁                              _ (by simp)]
        have h2 : L1.getLast? = (x :: C0).getLast? := by
          dsimp only [L1]; rw [𝓁                              _ (by simp)]
        rw [h2, ← h1]; exact hw.2.1
      have hL1_ch : MAdjChain G L1 := by
        have hAx : MAdjChain G (A0 ++ [x]) := by
          have : L = (A0 ++ [x]) ++ (B0 ++ x :: C0) := by rw [hEq]; simp
          exact mAdjChain_append_left (this ▸ hw.2.2)
        have hxC : MAdjChain G (x :: C0) := by
          have : L = (A0 ++ x :: B0) ++ (x :: C0) := by rw [hEq]; simp
          exact mAdjChain_append_right (this ▸ hw.2.2)
        exact mAdjChain_append_cons A0 x C0 hAx hxC
      have hL1_edges : ∀ e : Sym2 V, ecount e (listEdges L1) ≤ ecount e (listEdges L) := by
        intro e
        have hE1 : listEdges L1 = listEdges (A0 ++ [x]) ++ listEdges (x :: C0) :=
          listEdges_append_cons A0 x C0
        have hE : listEdges L = listEdges (A0 ++ [x]) ++ listEdges (x :: B0 ++ [x]) ++ listEdges (x :: C0) := by
          rw [hEq, listEdges_append_cons A0 x (B0 ++ x :: C0)]
          have hsub : x :: (B0 ++ x :: C0) = (x :: B0) ++ x :: C0 := rfl
          rw [hsub, listEdges_append_cons (x :: B0) x C0, 𝓳                ]
        rw [hE1, hE, ecount_append, ecount_append, ecount_append]
        omega
      obtain ⟨L', hw', hc', hed'⟩ := ih L1 hL1_len ⟨hL1_head, hL1_last, hL1_ch⟩
      exact ⟨L', hw', hc', fun e => le_trans (hed' e) (hL1_edges e)⟩

private lemma option_list_of_not_mem_none {W : Type} :
    ∀ L : List (Option W), none ∉ L → ∃ M : List W, L = M.map some
  | [], _ => ⟨[], rfl⟩
  | none :: _, h => absurd 𝓗                  h
  | some q :: rest, h => by
    obtain ⟨M, hM⟩ := option_list_of_not_mem_none rest (fun hm => h (𝓩                    _ hm))
    exact ⟨q :: M, by simp [hM]⟩

private lemma listEdges_map_some_ecount_none {W : Type} (M : List W) (q : W) :
    ecount s(none, some q) (listEdges (M.map some)) = 0 := by
  apply ecount_eq_zero
  rw [listEdges_map, 𝔀           ]
  rintro ⟨e, _, heq⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h

private lemma listEdges_map_some_ecount_some {W : Type} (M : List W) (q1 q2 : W) :
    ecount s(some q1, some q2) (listEdges (M.map some)) = ecount s(q1, q2) (listEdges M) := by
  rw [listEdges_map]
  have hinj : 𝒷                  (Sym2.map (𝓂           : W → Option W)) :=
    Sym2.map.injective (𝕀                     W)
  exact ecount_map_of_injective (Sym2.map some) hinj s(q1, q2) (listEdges M)

private lemma listEdges_map_val_ecount {V : Type} {X : Finset V} (M : List {q : V // q ∉ X})
    (q1 q2 : {q : V // q ∉ X}) :
    ecount s(q1.1, q2.1) (listEdges (M.map Subtype.val)) = ecount s(q1, q2) (listEdges M) := by
  rw [listEdges_map]
  have hinj : 𝒷                  (Sym2.map (Subtype.val : {q : V // q ∉ X} → V)) :=
    Sym2.map.injective Subtype.val_injective
  exact ecount_map_of_injective (Sym2.map Subtype.val) hinj s(q1, q2) (listEdges M)

private lemma listEdges_map_val_mem_not_X {V : Type} {X : Finset V} :
    ∀ (M : List {q : V // q ∉ X}) (e : Sym2 V), e ∈ listEdges (M.map Subtype.val) → ∀ v ∈ e, v ∉ X
  | [], _, h => by simp [listEdges] at h
  | [_], _, h => by simp [listEdges] at h
  | q1 :: q2 :: rest, e, h => by
    simp only [𝓈            , listEdges, 𝓋            ] at h
    rcases h with rfl | h'
    · intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl; exact q1.2; exact q2.2
    · exact listEdges_map_val_mem_not_X (q2 :: rest) e h'

private lemma listEdges_map_g_mem_X {V : Type} {k : ℕ} (g : Fin k → V) :
    ∀ (L : List (Fin k)) (e : Sym2 V), e ∈ listEdges (L.map g) →
      ∀ v ∈ e, v ∈ (𝒜.image           g)
  | [], _, h => by simp [listEdges] at h
  | [_], _, h => by simp [listEdges] at h
  | a :: b :: rest, e, h => by
    simp only [𝓈            , listEdges, 𝓋            ] at h
    rcases h with rfl | h'
    · intro v hv; rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> exact 𝒾                       g (𝒦               _)
    · exact listEdges_map_g_mem_X g (b :: rest) e h'

private lemma mAdjChain_contract_outer {V : Type} [Fintype V] {G : MGraph V} {X : Finset V} :
    ∀ {M : List {q : V // q ∉ X}}, MAdjChain (G.contract X) (M.map some) → MAdjChain G (M.map Subtype.val)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: q2 :: rest, h => ⟨h.1, mAdjChain_contract_outer (M := q2 :: rest) h.2⟩

private lemma boolAdjChain_to_mAdjChain {V : Type} {k : ℕ} {G : MGraph V}
    {g : Fin k → V} {H : Fin k → Fin k → Bool}
    (hH_sub : ∀ a b, H a b = true → 1 ≤ G.mult (g a) (g b)) :
    ∀ {L : List (Fin k)}, BoolAdjChain H L → MAdjChain G (L.map g)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨by have := hH_sub a b h.1; omega, boolAdjChain_to_mAdjChain hH_sub h.2⟩

private lemma boolAdjChain_edges_true {k : ℕ} {H : Fin k → Fin k → Bool}
    (hsym : ∀ a b, H a b = H b a) :
    ∀ {L : List (Fin k)}, BoolAdjChain H L → ∀ a b : Fin k, s(a, b) ∈ listEdges L → H a b = true
  | [], _, _, _, h => by simp [listEdges] at h
  | [_], _, _, _, h => by simp [listEdges] at h
  | x :: y :: rest, hc, a, b, h => by
    simp only [listEdges, 𝓋            ] at h
    rcases h with heq | h'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc.1
      · rw [hsym]; exact hc.1
    · exact boolAdjChain_edges_true hsym hc.2 a b h'

/-! ### Clean Walk-Decomposition Structures (Zero nested `choose_spec`!) -/

private structure StartDec {V : Type} [Fintype V] (G : MGraph V) (X : Finset V)
    (t : Option {q : V // q ∉ X}) (L : List (Option {q : V // q ∉ X})) where
  q0 : {q : V // q ∉ X}
  qt : {q : V // q ∉ X}
  M : List {q : V // q ∉ X}
  ht : t = some qt
  hhead : M.head? = some q0
  hlast : M.getLast? = some qt
  hchain : MAdjChain G (M.map Subtype.val)
  hcnt_none : ∀ q : {q : V // q ∉ X}, ecount s(none, some q) (listEdges L) = if q = q0 then 1 else 0
  hcnt_some : ∀ q1 q2 : {q : V // q ∉ X},
    ecount s(q1.1, q2.1) (listEdges (M.map Subtype.val)) = ecount s(some q1, some q2) (listEdges L)

private structure EndDec {V : Type} [Fintype V] (G : MGraph V) (X : Finset V)
    (s : Option {q : V // q ∉ X}) (L : List (Option {q : V // q ∉ X})) where
  qs : {q : V // q ∉ X}
  q0 : {q : V // q ∉ X}
  M : List {q : V // q ∉ X}
  hs : s = some qs
  hhead : M.head? = some qs
  hlast : M.getLast? = some q0
  hchain : MAdjChain G (M.map Subtype.val)
  hcnt_none : ∀ q : {q : V // q ∉ X}, ecount s(none, some q) (listEdges L) = if q = q0 then 1 else 0
  hcnt_some : ∀ q1 q2 : {q : V // q ∉ X},
    ecount s(q1.1, q2.1) (listEdges (M.map Subtype.val)) = ecount s(some q1, some q2) (listEdges L)

private structure MidDec {V : Type} [Fintype V] (G : MGraph V) (X : Finset V)
    (s t : Option {q : V // q ∉ X}) (L : List (Option {q : V // q ∉ X})) where
  qs : {q : V // q ∉ X}
  qt : {q : V // q ∉ X}
  q1 : {q : V // q ∉ X}
  q2 : {q : V // q ∉ X}
  M1 : List {q : V // q ∉ X}
  M2 : List {q : V // q ∉ X}
  hs : s = some qs
  ht : t = some qt
  hhead1 : M1.head? = some qs
  hlast1 : M1.getLast? = some q1
  hhead2 : M2.head? = some q2
  hlast2 : M2.getLast? = some qt
  hchain1 : MAdjChain G (M1.map Subtype.val)
  hchain2 : MAdjChain G (M2.map Subtype.val)
  hcnt_none : ∀ q : {q : V // q ∉ X},
    ecount s(none, some q) (listEdges L) = (if q = q1 then 1 else 0) + (if q = q2 then 1 else 0)
  hcnt_some : ∀ q1' q2' : {q : V // q ∉ X},
    ecount s(q1'.1, q2'.1) (listEdges (M1.map Subtype.val)) +
    ecount s(q1'.1, q2'.1) (listEdges (M2.map Subtype.val)) =
    ecount s(some q1', some q2') (listEdges L)

private structure OutDec {V : Type} [Fintype V] (G : MGraph V) (X : Finset V)
    (s t : Option {q : V // q ∉ X}) (L : List (Option {q : V // q ∉ X})) where
  qs : {q : V // q ∉ X}
  qt : {q : V // q ∉ X}
  M : List {q : V // q ∉ X}
  hs : s = some qs
  ht : t = some qt
  hhead : M.head? = some qs
  hlast : M.getLast? = some qt
  hchain : MAdjChain G (M.map Subtype.val)
  hcnt_none : ∀ q : {q : V // q ∉ X}, ecount s(none, some q) (listEdges L) = 0
  hcnt_some : ∀ q1 q2 : {q : V // q ∉ X},
    ecount s(q1.1, q2.1) (listEdges (M.map Subtype.val)) = ecount s(some q1, some q2) (listEdges L)

private lemma classify_start {V : Type} [Fintype V] {G : MGraph V} {X : Finset V}
    {t : Option {q : V // q ∉ X}} {L : List (Option {q : V // q ∉ X})}
    (hw : MIsWalk (G.contract X) none t L) (hnd : NoDouble none L) (hne : t ≠ none) :
    Nonempty (StartDec G X t L) := by
  obtain ⟨qt, rfl⟩ := 𝓮.mp                          hne
  cases L with
  | nil => exact absurd hw.1 (by simp)
  | cons a rest =>
    have ha : a = none := 𝓏               hw.1
    subst a
    have hnone_not : none ∉ rest := fun hm => by
      obtain ⟨B, C, rfl⟩ := 𝓀.mp                   hm
      exact hnd ⟨[], B, C, rfl⟩
    obtain ⟨M, rfl⟩ := option_list_of_not_mem_none rest hnone_not
    cases M with
    | nil => exact absurd hw.2.1 (by simp)
    | cons q0 Mrest =>
      have hlastM : (q0 :: Mrest).getLast? = some qt := by
        have h1 := hw.2.1
        rw [𝔙                            (by simp), 𝒻                ] at h1
        cases hL : (q0 :: Mrest).getLast? with
        | none => rw [hL] at h1; simp at h1
        | some x => rw [hL] at h1; simp at h1; simp [h1]
      refine ⟨⟨q0, qt, q0 :: Mrest, rfl, rfl, hlastM, mAdjChain_contract_outer hw.2.2.2, ?_, ?_⟩⟩
      · intro q
        rw [𝓈            , listEdges, ecount]
        have h0 := listEdges_map_some_ecount_none (q0 :: Mrest) q
        rw [𝓈            ] at h0; rw [h0, add_zero]
        by_cases hqq : q = q0
        · subst hqq; simp
        · have hne_e : s(none, some q0) ≠ s(none, some q) := by
            rw [ne_eq, Sym2.eq_iff]; push Not
            exact ⟨fun _ => fun h => hqq (𝓏               h).symm, fun h => by simp at h⟩
          simp [hne_e, hqq]
      · intro q1 q2
        rw [listEdges_map_val_ecount, ← listEdges_map_some_ecount_some, 𝓈            , listEdges, ecount]
        have hne_e : s(none, some q0) ≠ s(some q1, some q2) := by
          rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
        simp [hne_e]

private lemma classify_end {V : Type} [Fintype V] {G : MGraph V} {X : Finset V}
    {s : Option {q : V // q ∉ X}} {L : List (Option {q : V // q ∉ X})}
    (hw : MIsWalk (G.contract X) s none L) (hnd : NoDouble none L) (hne : s ≠ none) :
    Nonempty (EndDec G X s L) := by
  obtain ⟨qs, rfl⟩ := 𝓮.mp                          hne
  have hLne : L ≠ [] := by intro h; have := hw.1; rw [h] at this; simp at this
  obtain ⟨pref, last, rfl⟩ := exists_snoc hLne
  have hlast : last = none := by
    have := hw.2.1; rw [𝓍                   ] at this; exact 𝓏               this
  subst last
  have hnone_not : none ∉ pref := fun hm => by
    obtain ⟨A, B, rfl⟩ := 𝓀.mp                   hm
    exact hnd ⟨A, B, [], by simp⟩
  obtain ⟨M, rfl⟩ := option_list_of_not_mem_none pref hnone_not
  have hMne : M ≠ [] := by intro h; subst h; exact absurd hw.1 (by simp)
  obtain ⟨_, q0, hMeq⟩ := exists_snoc hMne
  have hheadM : M.head? = some qs := by
    have h1 := hw.1
    rw [𝓎                           _ (by simp [hMne]), 𝓇             ] at h1
    cases hH : M.head? with
    | none => rw [hH] at h1; simp at h1
    | some x => rw [hH] at h1; simp at h1; simp [h1]
  have hlastM : M.getLast? = some q0 := by rw [hMeq, 𝓍                   ]
  have hch_M : MAdjChain (G.contract X) (M.map some) := mAdjChain_append_left (L2 := [none]) hw.2.2
  have hed_eq : listEdges (M.map some ++ [none]) = listEdges (M.map some) ++ [s(some q0, none)] := by
    rw [listEdges_append_of_last_head (a := some q0) (b := none)
      (by rw [𝒻                , hlastM]; rfl) rfl]; rfl
  refine ⟨⟨qs, q0, M, rfl, hheadM, hlastM, mAdjChain_contract_outer hch_M, ?_, ?_⟩⟩
  · intro q
    rw [hed_eq, ecount_append, listEdges_map_some_ecount_none, zero_add, ecount, ecount, add_zero]
    by_cases hqq : q = q0
    · subst hqq; simp [Sym2.eq_swap]
    · have hne_e : s(some q0, none) ≠ s(none, some q) := by
        rw [ne_eq, Sym2.eq_iff]; push Not
        exact ⟨fun h => by simp at h, fun h _ => hqq (𝓏               h).symm⟩
      simp [hne_e, hqq]
  · intro q1 q2
    rw [listEdges_map_val_ecount, ← listEdges_map_some_ecount_some, hed_eq, ecount_append, ecount, ecount]
    have hne_e : s(some q0, none) ≠ s(some q1, some q2) := by
      rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => by simp, fun _ => by simp⟩
    simp [hne_e]

private lemma classify_mid {V : Type} [Fintype V] {G : MGraph V} {X : Finset V}
    {s t : Option {q : V // q ∉ X}} {L : List (Option {q : V // q ∉ X})}
    (hw : MIsWalk (G.contract X) s t L) (hnd : NoDouble none L)
    (hs : s ≠ none) (ht : t ≠ none) (hin : none ∈ L) :
    Nonempty (MidDec G X s t L) := by
  obtain ⟨qs, rfl⟩ := 𝓮.mp                          hs
  obtain ⟨qt, rfl⟩ := 𝓮.mp                          ht
  obtain ⟨A, B, rfl⟩ := 𝓀.mp                   hin
  have hA_not : none ∉ A := fun hm => by
    obtain ⟨A1, A2, rfl⟩ := 𝓀.mp                   hm
    exact hnd ⟨A1, A2, B, by simp⟩
  have hB_not : none ∉ B := fun hm => by
    obtain ⟨B1, B2, rfl⟩ := 𝓀.mp                   hm
    exact hnd ⟨A, B1, B2, rfl⟩
  obtain ⟨M1, rfl⟩ := option_list_of_not_mem_none A hA_not
  obtain ⟨M2, rfl⟩ := option_list_of_not_mem_none B hB_not
  have hM1ne : M1 ≠ [] := by intro h; subst h; exact absurd hw.1 (by simp)
  have hM2ne : M2 ≠ [] := by intro h; subst h; exact absurd hw.2.1 (by simp)
  obtain ⟨_, q1, hM1snoc⟩ := exists_snoc hM1ne
  obtain ⟨q2, M2r, hM2c⟩ : ∃ q2 M2r, M2 = q2 :: M2r := by
    cases M2 with | nil => exact absurd rfl hM2ne | cons x xs => exact ⟨x, xs, rfl⟩
  have hM1head : M1.head? = some qs := by
    have h1 := hw.1
    rw [𝓎                           _ (by simp [hM1ne]), 𝓇             ] at h1
    cases hH : M1.head? with
    | none => rw [hH] at h1; simp at h1
    | some x => rw [hH] at h1; simp at h1; simp [h1]
  have hM1last : M1.getLast? = some q1 := by rw [hM1snoc, 𝓍                   ]
  have hM2head : M2.head? = some q2 := by rw [hM2c]; rfl
  have hEq2 : M1.map some ++ none :: M2.map some = (M1.map some ++ [none]) ++ M2.map some := by simp
  have hM2last : M2.getLast? = some qt := by
    have h1 := hw.2.1
    rw [hEq2, 𝓁                              _ (by simp [hM2ne]), 𝒻                ] at h1
    cases hL : M2.getLast? with
    | none => rw [hL] at h1; simp at h1
    | some x => rw [hL] at h1; simp at h1; simp [h1]
  have hch1 : MAdjChain (G.contract X) (M1.map some) :=
    mAdjChain_append_left (L2 := none :: M2.map some) hw.2.2
  have hch2 : MAdjChain (G.contract X) (M2.map some) :=
    mAdjChain_append_right (L1 := M1.map some ++ [none]) (hEq2 ▸ hw.2.2)
  have hed_eq : listEdges (M1.map some ++ none :: M2.map some) =
      listEdges (M1.map some) ++ [s(some q1, none), s(none, some q2)] ++ listEdges (M2.map some) := by
    rw [hEq2]
    have h1 := listEdges_append_of_last_head (L1 := M1.map some ++ [none]) (L2 := M2.map some)
      (a := none) (b := some q2) (by simp) (by rw [𝓇             , hM2head]; rfl)
    have h2 := listEdges_append_of_last_head (L1 := M1.map some) (L2 := [none])
      (a := some q1) (b := none) (by rw [𝒻                , hM1last]; rfl) rfl
    rw [h1, h2]; simp [listEdges]
  refine ⟨⟨qs, qt, q1, q2, M1, M2, rfl, rfl, hM1head, hM1last, hM2head, hM2last,
    mAdjChain_contract_outer hch1, mAdjChain_contract_outer hch2, ?_, ?_⟩⟩
  · intro q
    rw [hed_eq, ecount_append, ecount_append, listEdges_map_some_ecount_none,
      listEdges_map_some_ecount_none, zero_add, add_zero, ecount, ecount, ecount, add_zero]
    congr 1
    · by_cases hqq : q = q1
      · subst hqq; simp [Sym2.eq_swap]
      · have hne_e : s(some q1, none) ≠ s(none, some q) := by
          rw [ne_eq, Sym2.eq_iff]; push Not
          exact ⟨fun h => by simp at h, fun h _ => hqq (𝓏               h).symm⟩
        simp [hne_e, hqq]
    · by_cases hqq : q = q2
      · subst hqq; simp
      · have hne_e : s(none, some q2) ≠ s(none, some q) := by
          rw [ne_eq, Sym2.eq_iff]; push Not
          exact ⟨fun _ => fun h => hqq (𝓏               h).symm, fun h => by simp at h⟩
        simp [hne_e, hqq]
  · intro q1' q2'
    rw [listEdges_map_val_ecount M1, listEdges_map_val_ecount M2,
      ← listEdges_map_some_ecount_some M1, ← listEdges_map_some_ecount_some M2,
      hed_eq, ecount_append, ecount_append, ecount, ecount, ecount]
    have hne1 : s(some q1, none) ≠ s(some q1', some q2') := by
      rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => by simp, fun _ => by simp⟩
    have hne2 : s(none, some q2) ≠ s(some q1', some q2') := by
      rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    simp [hne1, hne2]

private lemma classify_out {V : Type} [Fintype V] {G : MGraph V} {X : Finset V}
    {s t : Option {q : V // q ∉ X}} {L : List (Option {q : V // q ∉ X})}
    (hw : MIsWalk (G.contract X) s t L) (hnot : none ∉ L) :
    Nonempty (OutDec G X s t L) := by
  obtain ⟨M, rfl⟩ := option_list_of_not_mem_none L hnot
  have hMne : M ≠ [] := by intro h; subst h; exact absurd hw.1 (by simp)
  obtain ⟨qs, Mr, hMc⟩ : ∃ qs Mr, M = qs :: Mr := by
    cases M with | nil => exact absurd rfl hMne | cons x xs => exact ⟨x, xs, rfl⟩
  obtain ⟨_, qt, hMsnoc⟩ := exists_snoc hMne
  have hheadM : M.head? = some qs := by rw [hMc]; rfl
  have hlastM : M.getLast? = some qt := by rw [hMsnoc, 𝓍                   ]
  have hqs : s = some qs := by
    have := hw.1; rw [𝓇             , hheadM] at this; exact (𝓏               this).symm
  have hqt : t = some qt := by
    have := hw.2.1; rw [𝒻                , hlastM] at this; exact (𝓏               this).symm
  exact ⟨⟨qs, qt, M, hqs, hqt, hheadM, hlastM, mAdjChain_contract_outer hw.2.2,
    fun q => listEdges_map_some_ecount_none M q,
    fun q1 q2 => by rw [listEdges_map_val_ecount, listEdges_map_some_ecount_some]⟩⟩

/-- Assign each tagged boundary incidence to a gadget vertex `a : Fin k` respecting edge capacities. -/
private lemma assignPorts {V τ : Type} [Fintype V] [DecidableEq τ] {k : ℕ} (hk : 0 < k)
    (G : MGraph V) (g : Fin k → V) (X : Finset V)
    (S : Finset τ) (qOf : τ → {q : V // q ∉ X})
    (hcap : ∀ q : {q : V // q ∉ X}, (S.filter (fun t => qOf t = q)).card ≤ ∑ a : Fin k, G.mult (g a) q.1) :
    ∃ aOf : τ → Fin k,
      ∀ (a : Fin k) (q : {q : V // q ∉ X}),
        (S.filter (fun t => aOf t = a ∧ qOf t = q)).card ≤ G.mult (g a) q.1 := by
  induction S using 𝔈                   with
  | empty => exact ⟨fun _ => ⟨0, hk⟩, fun _ _ => by simp⟩
  | @insert t0 S' ht0 ih =>
    have hcap' : ∀ q : {q : V // q ∉ X}, (S'.filter (fun t => qOf t = q)).card ≤ ∑ a : Fin k, G.mult (g a) q.1 :=
      fun q => le_trans (𝒴                   (𝔔                           _ (𝓵                    t0 S'))) (hcap q)
    obtain ⟨aOf, haOf⟩ := ih hcap'
    let q0 := qOf t0
    have hsum_eq : ∑ a : Fin k, (S'.filter (fun t => aOf t = a ∧ qOf t = q0)).card =
        (S'.filter (fun t => qOf t = q0)).card := by
      have hcard := 𝔎                                
        (s := S'.filter (fun t => qOf t = q0)) (t := (𝒜           : Finset (Fin k)))
        (f := aOf) (fun _ _ => 𝒦               _)
      rw [hcard]; apply 𝒩                rfl; intro a _; congr 1; ext t; simp; tauto
    have hlt_sum : ∑ a : Fin k, (S'.filter (fun t => aOf t = a ∧ qOf t = q0)).card <
        ∑ a : Fin k, G.mult (g a) q0.1 := by
      have h1 := hcap q0
      have h2 : ((insert t0 S').filter (fun t => qOf t = q0)).card =
          (S'.filter (fun t => qOf t = q0)).card + 1 := by
        rw [𝔢                   , if_pos rfl, 𝒞                            (by simp [ht0])]
      omega
    have hex : ∃ a0 : Fin k, (S'.filter (fun t => aOf t = a0 ∧ qOf t = q0)).card < G.mult (g a0) q0.1 := by
      by_contra hall; push Not at hall
      have hge := 𝒬                 (s := (𝒜           : Finset (Fin k))) (fun a _ => hall a)
      omega
    obtain ⟨a0, ha0⟩ := hex
    refine ⟨𝓴               aOf t0 a0, fun a q => ?_⟩
    have hfilt_S' : S'.filter (fun t => 𝓴               aOf t0 a0 t = a ∧ qOf t = q) =
        S'.filter (fun t => aOf t = a ∧ qOf t = q) := by
      apply 𝕒                  ; intro t ht
      have hne : t ≠ t0 := fun h => ht0 (h ▸ ht)
      simp [𝓴              , hne]
    rw [𝔢                   ]
    split_ifs with hcond
    · rw [𝒞                            (by simp [ht0]), hfilt_S']
      simp only [𝔁                   ] at hcond
      rcases hcond with ⟨rfl, hq⟩
      have : q = q0 := hq.symm; subst this; omega
    · rw [hfilt_S']; exact haOf a q

/-- Convert `MatchWalks H (xs.map f) Ls` on a `Nodup` list `xs` into a walk lookup function `W`. -/
private lemma walkMap_of_matchWalks {α : Type} {k : ℕ} {H : Fin k → Fin k → Bool}
    (f : α → Fin k × Fin k) :
    ∀ (xs : List α) (Ls : List (List (Fin k))),
      xs.Nodup → MatchWalks H (xs.map f) Ls →
      ∃ W : α → List (Fin k),
        (∀ p ∈ xs, BoolIsWalk H (f p).1 (f p).2 (W p)) ∧
        (∀ e : Sym2 (Fin k),
          (xs.map (fun p => ecount e (listEdges (W p)))).sum =
          (Ls.map (fun L => ecount e (listEdges L))).sum)
  | [], [], _, _ => ⟨fun _ => [], fun _ h => by simp at h, fun _ => rfl⟩
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | p0 :: xs', L0 :: Ls', hnd, hm => by
    rw [𝓛              ] at hnd
    obtain ⟨W', hW', hsum'⟩ := walkMap_of_matchWalks f xs' Ls' hnd.2 hm.2
    refine ⟨𝓴               W' p0 L0, ?_, ?_⟩
    · intro p hp
      simp only [𝓋            ] at hp
      rcases hp with rfl | hp'
      · simp only [𝔁                   ]; exact hm.1
      · have hne : p ≠ p0 := fun h => hnd.1 (h ▸ hp')
        rw [𝔜                     hne]; exact hW' p hp'
    · intro e
      simp only [𝓈            , 𝔍            , 𝔁                   ]
      have hmap : xs'.map (fun p => ecount e (listEdges (𝓴               W' p0 L0 p))) =
          xs'.map (fun p => ecount e (listEdges (W' p))) := by
        apply 𝓷                  ; intro p hp
        have hne : p ≠ p0 := fun h => hnd.1 (h ▸ hp)
        rw [𝔜                     hne]
      rw [hmap, hsum' e]

private lemma ltPairs_incident_card (d : ℕ) (i0 : Fin (d + 1)) :
    ((ltPairs (d + 1)).filter (fun p => p.1 = i0 ∨ p.2 = i0)).card = d := by
  have hbij : ((ltPairs (d + 1)).filter (fun p => p.1 = i0 ∨ p.2 = i0)).card =
      ((𝒜           : Finset (Fin (d + 1))).erase i0).card := by
    apply 𝔬               (fun p _ => if p.1 = i0 then p.2 else p.1)
    · intro p hp
      rw [𝒥                ] at hp
      have hlt : p.1 < p.2 := (𝒥.mp                 hp.1).2
      rw [𝒰               ]
      split_ifs with h1
      · exact ⟨ne_of_gt (h1 ▸ hlt), 𝒦               _⟩
      · have h2 : p.2 = i0 := hp.2.resolve_left h1
        exact ⟨ne_of_lt (h2 ▸ hlt), 𝒦               _⟩
    · intro p1 hp1 p2 hp2 heq
      rw [𝒥                ] at hp1 hp2
      have hlt1 : p1.1 < p1.2 := (𝒥.mp                 hp1.1).2
      have hlt2 : p2.1 < p2.2 := (𝒥.mp                 hp2.1).2
      split_ifs at heq with h1 h2 h2
      · exact Prod.ext (h1.trans h2.symm) heq
      · have h2' : p2.2 = i0 := hp2.2.resolve_left h2
        have : i0 < p2.1 := by rw [← heq, ← h1]; exact hlt1
        have : p2.1 < i0 := h2' ▸ hlt2
        omega
      · have h1' : p1.2 = i0 := hp1.2.resolve_left h1
        have : i0 < p1.1 := by rw [heq, ← h2]; exact hlt2
        have : p1.1 < i0 := h1' ▸ hlt1
        omega
      · have h1' : p1.2 = i0 := hp1.2.resolve_left h1
        have h2' : p2.2 = i0 := hp2.2.resolve_left h2
        exact Prod.ext heq (h1'.trans h2'.symm)
    · intro j hj
      rw [𝒰               ] at hj
      by_cases hlt : i0 < j
      · exact ⟨(i0, j), 𝒥.mpr                 ⟨𝒥.mpr                 ⟨𝒦               _, hlt⟩, Or.inl rfl⟩, by simp⟩
      · have hlt' : j < i0 := lt_of_le_of_ne (not_lt.mp hlt) hj.1
        exact ⟨(j, i0), 𝒥.mpr                 ⟨𝒥.mpr                 ⟨𝒦               _, hlt'⟩, Or.inr rfl⟩, by simp [hj.1]⟩
  rw [hbij, 𝒳                        (𝒦               i0), 𝓦               , 𝔑               ]
  omega

/-- **Gadget Replacement Lemma (Claims 8 & 10):**
If `X = image g` (`g : Fin k → V` injective) induces a subgraph containing `H`, every vertex `g a`
has at most `cap a` edges leaving `X`, and `GadgetRoutable H cap d` holds, then ANY `K_{d+1}`
immersion in `G.contract X` lifts to a `K_{d+1}` immersion in `G`! -/
private lemma gadget_replacement_lemma {V : Type} [Fintype V] {k d : ℕ} (hk : 0 < k)
    (G : MGraph V) (g : Fin k → V) (hg_inj : 𝒷                  g)
    (X : Finset V) (hX : X = 𝒜.image           g)
    (H : Fin k → Fin k → Bool) (hH_symm : ∀ a b, H a b = H b a)
    (hH_sub : ∀ a b, H a b = true → 1 ≤ G.mult (g a) (g b))
    (cap : Fin k → ℕ)
    (hcap_out : ∀ a : Fin k, ∑ q ∈ 𝒜           \ X, G.mult (g a) q ≤ cap a)
    (hroute : GadgetRoutable H cap d)
    (himm : MImmersesComplete (G.contract X) (d + 1)) :
    MImmersesComplete G (d + 1) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨fun _ => g ⟨0, hk⟩, fun a b _ => Fin.ext (by omega), fun _ _ => [], ?_, ?_⟩
    · intro i j hij; fin_cases i; fin_cases j; simp at hij
    · intro e
      have hlt0 : ltPairs 1 = ∅ := by ext ⟨i, j⟩; fin_cases i; fin_cases j; simp [ltPairs]
      rw [hlt0, 𝔨               ]; exact 𝓚           _
  obtain ⟨φ', hφ'_inj, P0, hP0_walk, hP0_cap_raw⟩ := himm
  have hP0_cap : ∀ e : Sym2 (Option {q : V // q ∉ X}),
      (∑ p ∈ ltPairs (d + 1), ecount e (listEdges (P0 p.1 p.2))) ≤ (G.contract X).emult e := fun e => by
    refine le_trans (le_of_eq ?_) (hP0_cap_raw e)
    apply 𝒩                rfl
    intro p _
    exact (ecount_eq_listCount_dec _ e _).symm
  have hw0_ex : Nonempty {q : V // q ∉ X} := by
    have hne : φ' ⟨0, by omega⟩ ≠ φ' ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hφ'_inj h); simp at this
    cases h0 : φ' ⟨0, by omega⟩ with
    | some w => exact ⟨w⟩
    | none =>
      cases h1 : φ' ⟨1, by omega⟩ with
      | some w => exact ⟨w⟩
      | none => exact absurd (h0.trans h1.symm) hne
  obtain ⟨w0⟩ := hw0_ex
  -- Step 1: Shortcut walks at `none` (opaque `Q` via `obtain` for zero `whnf` overhead!)
  obtain ⟨Q, hQ_walk, hQ_nd, hQ_cap⟩ :
      ∃ Q : Fin (d + 1) → Fin (d + 1) → List (Option {q : V // q ∉ X}),
        (∀ i j, i < j → MIsWalk (G.contract X) (φ' i) (φ' j) (Q i j)) ∧
        (∀ i j, i < j → NoDouble none (Q i j)) ∧
        (∀ e : Sym2 (Option {q : V // q ∉ X}),
          (∑ p ∈ ltPairs (d + 1), ecount e (listEdges (Q p.1 p.2))) ≤ (G.contract X).emult e) := by
    have hQ_ex : ∀ i j : Fin (d + 1), i < j →
        ∃ L : List (Option {q : V // q ∉ X}), MIsWalk (G.contract X) (φ' i) (φ' j) L ∧ NoDouble none L ∧
          ∀ e, ecount e (listEdges L) ≤ ecount e (listEdges (P0 i j)) :=
      fun i j hij => exists_shortcut_at none (P0 i j).length (P0 i j) le_rfl (hP0_walk i j hij)
    refine ⟨fun i j => if h : i < j then (hQ_ex i j h).choose else [],
      fun i j hij => by dsimp only; rw [dif_pos hij]; exact (hQ_ex i j hij).choose_spec.1,
      fun i j hij => by dsimp only; rw [dif_pos hij]; exact (hQ_ex i j hij).choose_spec.2.1,
      fun e => le_trans (𝒬                 (fun p hp => by
        have hij : p.1 < p.2 := (𝒥.mp                 hp).2
        dsimp only; rw [dif_pos hij]; exact (hQ_ex p.1 p.2 hij).choose_spec.2.2 e)) (hP0_cap e)⟩
  -- Step 2: Partition `ltPairs (d + 1)` and extract opaque structures `ds, de, dm, dout`
  let Idx := Fin (d + 1) × Fin (d + 1)
  let T_start : Finset Idx := (ltPairs (d + 1)).filter (fun p => φ' p.1 = none)
  let T_end : Finset Idx := (ltPairs (d + 1)).filter (fun p => φ' p.2 = none)
  let T_mid : Finset Idx := (ltPairs (d + 1)).filter (fun p => φ' p.1 ≠ none ∧ φ' p.2 ≠ none ∧ none ∈ Q p.1 p.2)
  let T_out : Finset Idx := (ltPairs (d + 1)).filter (fun p => none ∉ Q p.1 p.2)
  obtain ⟨ds⟩ : Nonempty (∀ p, p ∈ T_start → StartDec G X (φ' p.2) (Q p.1 p.2)) :=
    ⟨fun p hp => Classical.choice (by
      rw [𝒥                ] at hp
      have hij := (𝒥.mp                 hp.1).2
      exact classify_start (hp.2 ▸ hQ_walk p.1 p.2 hij) (hQ_nd p.1 p.2 hij)
        (fun h => ne_of_lt hij (hφ'_inj (hp.2.trans h.symm))))⟩
  obtain ⟨de⟩ : Nonempty (∀ p, p ∈ T_end → EndDec G X (φ' p.1) (Q p.1 p.2)) :=
    ⟨fun p hp => Classical.choice (by
      rw [𝒥                ] at hp
      have hij := (𝒥.mp                 hp.1).2
      exact classify_end (hp.2 ▸ hQ_walk p.1 p.2 hij) (hQ_nd p.1 p.2 hij)
        (fun h => ne_of_lt hij (hφ'_inj (h.trans hp.2.symm))))⟩
  obtain ⟨dm⟩ : Nonempty (∀ p, p ∈ T_mid → MidDec G X (φ' p.1) (φ' p.2) (Q p.1 p.2)) :=
    ⟨fun p hp => Classical.choice (by
      rw [𝒥                ] at hp
      have hij := (𝒥.mp                 hp.1).2
      exact classify_mid (hQ_walk p.1 p.2 hij) (hQ_nd p.1 p.2 hij) hp.2.1 hp.2.2.1 hp.2.2.2)⟩
  obtain ⟨dout⟩ : Nonempty (∀ p, p ∈ T_out → OutDec G X (φ' p.1) (φ' p.2) (Q p.1 p.2)) :=
    ⟨fun p hp => Classical.choice (by
      rw [𝒥                ] at hp
      exact classify_out (hQ_walk p.1 p.2 (𝒥.mp                 hp.1).2) hp.2)⟩
  have hpart_disj_se : Disjoint T_start T_end := by
    rw [𝒱                   ]; intro p h1 h2; rw [𝒥                ] at h1 h2
    exact ne_of_lt (𝒥.mp                 h1.1).2 (hφ'_inj (h1.2.trans h2.2.symm))
  have hpart_disj_sm : Disjoint T_start T_mid := by
    rw [𝒱                   ]; intro p h1 h2; rw [𝒥                ] at h1 h2; exact h2.2.1 h1.2
  have hpart_disj_em : Disjoint T_end T_mid := by
    rw [𝒱                   ]; intro p h1 h2; rw [𝒥                ] at h1 h2; exact h2.2.2.1 h1.2
  have hpart_disj_so : Disjoint T_start T_out := by
    rw [𝒱                   ]; intro p h1 h2; rw [𝒥                ] at h1 h2
    exact h2.2 (𝕡                 (h1.2 ▸ (hQ_walk p.1 p.2 (𝒥.mp                 h1.1).2).1))
  have hpart_disj_eo : Disjoint T_end T_out := by
    rw [𝒱                   ]; intro p h1 h2; rw [𝒥                ] at h1 h2
    exact h2.2 (𝕢                    (h1.2 ▸ (hQ_walk p.1 p.2 (𝒥.mp                 h1.1).2).2.1))
  have hpart_disj_mo : Disjoint T_mid T_out := by
    rw [𝒱                   ]; intro p h1 h2; rw [𝒥                ] at h1 h2; exact h2.2 h1.2.2.2
  have hpart_union : T_start ∪ T_end ∪ T_mid ∪ T_out = ltPairs (d + 1) := by
    ext p; simp only [𝓪               , T_start, T_end, T_mid, T_out, 𝒥                ]
    constructor
    · rintro (((h | h) | h) | h) <;> exact h.1
    · intro hp
      by_cases h1 : φ' p.1 = none
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
      · by_cases h2 : φ' p.2 = none
        · exact Or.inl (Or.inl (Or.inr ⟨hp, h2⟩))
        · by_cases h3 : none ∈ Q p.1 p.2
          · exact Or.inl (Or.inr ⟨hp, h1, h2, h3⟩)
          · exact Or.inr ⟨hp, h3⟩
  have hsum_part : ∀ f : Idx → ℕ, ∑ p ∈ ltPairs (d + 1), f p =
      (∑ p ∈ T_start, f p) + (∑ p ∈ T_end, f p) + (∑ p ∈ T_mid, f p) + (∑ p ∈ T_out, f p) := fun f => by
    rw [← hpart_union, 𝓥               , 𝓥               , 𝓥                hpart_disj_se]
    · exact 𝓸.mpr                          ⟨hpart_disj_sm, hpart_disj_em⟩
    · exact 𝓸.mpr                          ⟨𝓸.mpr                          ⟨hpart_disj_so, hpart_disj_eo⟩, hpart_disj_mo⟩
  -- Step 3: Build tag set `S` and opaque `qOf` (zero `whnf` unfolding!)
  let Tag := Idx × Bool
  let S : Finset Tag :=
    (T_start.image (·, false)) ∪ (T_end.image (·, false)) ∪
    (T_mid.image (·, false)) ∪ (T_mid.image (·, true))
  obtain ⟨qOf, hqOf_start, hqOf_end, hqOf_mid1, hqOf_mid2⟩ :
      ∃ qOf : Tag → {q : V // q ∉ X},
        (∀ p (hp : p ∈ T_start), qOf (p, false) = (ds p hp).q0) ∧
        (∀ p (hp : p ∈ T_end), qOf (p, false) = (de p hp).q0) ∧
        (∀ p (hp : p ∈ T_mid), qOf (p, false) = (dm p hp).q1) ∧
        (∀ p (hp : p ∈ T_mid), qOf (p, true) = (dm p hp).q2) := by
    refine ⟨fun tag =>
      if hs : tag.2 = false ∧ tag.1 ∈ T_start then (ds tag.1 hs.2).q0
      else if he : tag.2 = false ∧ tag.1 ∈ T_end then (de tag.1 he.2).q0
      else if hm : tag.2 = false ∧ tag.1 ∈ T_mid then (dm tag.1 hm.2).q1
      else if hm2 : tag.2 = true ∧ tag.1 ∈ T_mid then (dm tag.1 hm2.2).q2
      else w0, ?_, ?_, ?_, ?_⟩
    · intro p hp; dsimp only; rw [dif_pos ⟨rfl, hp⟩]
    · intro p hp
      have hns : p ∉ T_start := fun h => 𝒱.mp                    hpart_disj_se h hp
      dsimp only; rw [dif_neg (fun h => hns h.2), dif_pos ⟨rfl, hp⟩]
    · intro p hp
      have hns : p ∉ T_start := fun h => 𝒱.mp                    hpart_disj_sm h hp
      have hne : p ∉ T_end := fun h => 𝒱.mp                    hpart_disj_em h hp
      dsimp only; rw [dif_neg (fun h => hns h.2), dif_neg (fun h => hne h.2), dif_pos ⟨rfl, hp⟩]
    · intro p hp
      dsimp only; rw [dif_neg (by simp), dif_neg (by simp), dif_neg (by simp), dif_pos ⟨rfl, hp⟩]
  have hS_d1 : Disjoint (T_start.image (·, false)) (T_end.image (·, false)) := by
    rw [𝒱                   ]; intro tag h1 h2
    rw [𝒵               ] at h1 h2; obtain ⟨p1, hp1, rfl⟩ := h1; obtain ⟨p2, hp2, heq⟩ := h2
    have : p1 = p2 := congrArg Prod.fst heq.symm; subst this
    exact 𝒱.mp                    hpart_disj_se hp1 hp2
  have hS_d2 : Disjoint ((T_start.image (·, false)) ∪ (T_end.image (·, false))) (T_mid.image (·, false)) := by
    rw [𝒱                   ]; intro tag h1 h2
    rw [𝓪               , 𝒵               , 𝒵               ] at h1; rw [𝒵               ] at h2
    obtain ⟨p2, hp2, rfl⟩ := h2
    rcases h1 with ⟨p1, hp1, heq⟩ | ⟨p1, hp1, heq⟩
    · have : p1 = p2 := congrArg Prod.fst heq; subst this; exact 𝒱.mp                    hpart_disj_sm hp1 hp2
    · have : p1 = p2 := congrArg Prod.fst heq; subst this; exact 𝒱.mp                    hpart_disj_em hp1 hp2
  have hS_d3 : Disjoint ((T_start.image (·, false)) ∪ (T_end.image (·, false)) ∪ (T_mid.image (·, false)))
      (T_mid.image (·, true)) := by
    rw [𝒱                   ]; intro tag h1 h2
    rw [𝒵               ] at h2; obtain ⟨_, _, rfl⟩ := h2
    simp only [𝓪               , 𝒵               ] at h1
    rcases h1 with ((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) <;>
      exact absurd (congrArg Prod.snd heq) (by simp)
  have hsum_S : ∀ f : Tag → ℕ, (∑ tag ∈ S, f tag) =
      (∑ p ∈ T_start, f (p, false)) + (∑ p ∈ T_end, f (p, false)) +
      (∑ p ∈ T_mid, (f (p, false) + f (p, true))) := fun f => by
    dsimp only [S]
    rw [𝓥                hS_d3, 𝓥                hS_d2, 𝓥                hS_d1,
      𝓃                (fun _ _ _ _ h => congrArg Prod.fst h),
      𝓃                (fun _ _ _ _ h => congrArg Prod.fst h),
      𝓃                (fun _ _ _ _ h => congrArg Prod.fst h),
      𝓃                (fun _ _ _ _ h => congrArg Prod.fst h),
      𝓉                     ]
    omega
  have hcap_q : ∀ q : {q : V // q ∉ X}, (S.filter (fun tag => qOf tag = q)).card ≤ ∑ a : Fin k, G.mult (g a) q.1 := by
    intro q
    have hcard_eq : (S.filter (fun tag => qOf tag = q)).card = ∑ tag ∈ S, if qOf tag = q then 1 else 0 := by
      rw [← 𝓺                ]; simp
    rw [hcard_eq, hsum_S]
    have h1 : ∑ p ∈ T_start, (if qOf (p, false) = q then 1 else 0) =
        ∑ p ∈ T_start, ecount s(none, some q) (listEdges (Q p.1 p.2)) :=
      𝒩                rfl (fun p hp => by
        rw [hqOf_start p hp, (ds p hp).hcnt_none q]
        by_cases h : q = (ds p hp).q0
        · subst h; simp
        · simp [h, Ne.symm h])
    have h2 : ∑ p ∈ T_end, (if qOf (p, false) = q then 1 else 0) =
        ∑ p ∈ T_end, ecount s(none, some q) (listEdges (Q p.1 p.2)) :=
      𝒩                rfl (fun p hp => by
        rw [hqOf_end p hp, (de p hp).hcnt_none q]
        by_cases h : q = (de p hp).q0
        · subst h; simp
        · simp [h, Ne.symm h])
    have h3 : ∑ p ∈ T_mid, ((if qOf (p, false) = q then 1 else 0) + (if qOf (p, true) = q then 1 else 0)) =
        ∑ p ∈ T_mid, ecount s(none, some q) (listEdges (Q p.1 p.2)) :=
      𝒩                rfl (fun p hp => by
        rw [hqOf_mid1 p hp, hqOf_mid2 p hp, (dm p hp).hcnt_none q]
        congr 1
        · by_cases ha : q = (dm p hp).q1
          · rw [ha]
          · simp [ha, Ne.symm ha]
        · by_cases hb : q = (dm p hp).q2
          · rw [hb]
          · simp [hb, Ne.symm hb])
    have h4 : ∑ p ∈ T_out, ecount s(none, some q) (listEdges (Q p.1 p.2)) = 0 :=
      𝓓                  (fun p hp => (dout p hp).hcnt_none q)
    have htot := hsum_part (fun p => ecount s(none, some q) (listEdges (Q p.1 p.2)))
    have hle := hQ_cap s(none, some q)
    have hcmult : (G.contract X).emult s(none, some q) = ∑ a : Fin k, G.mult (g a) q.1 := by
      simp only [MGraph.emult_mk, MGraph.contract, hX]
      exact 𝓃                (fun a _ b _ hab => hg_inj hab)
    omega
  obtain ⟨aOf, haOf⟩ := assignPorts hk G g X S qOf hcap_q
  have haOf_cap : ∀ a : Fin k, (S.filter (fun tag => aOf tag = a)).card ≤ cap a := fun a => by
    have hfib : (S.filter (fun tag => aOf tag = a)).card =
        ∑ q : {q : V // q ∉ X}, (S.filter (fun tag => aOf tag = a ∧ qOf tag = q)).card := by
      rw [𝔎                                 (t := (𝒜           : Finset {q : V // q ∉ X})) (f := qOf) (fun _ _ => 𝒦               _)]
      apply 𝒩                rfl; intro q _; congr 1; ext tag; simp; tauto
    rw [hfib]
    refine le_trans (𝒬                 (fun q _ => haOf a q)) ?_
    rw [(𝓒                  (𝒜           \ X) (by intro x; simp) (fun q => G.mult (g a) q)).symm]
    exact hcap_out a
  have haOf_pos : ∀ tag ∈ S, 0 < G.mult (g (aOf tag)) (qOf tag).1 := fun tag htag => by
    have h1 : 1 ≤ (S.filter (fun t => aOf t = aOf tag ∧ qOf t = qOf tag)).card :=
      𝓐.mpr               ⟨tag, 𝒥.mpr                 ⟨htag, rfl, rfl⟩⟩
    have h2 := haOf (aOf tag) (qOf tag); omega
  -- Step 4: Call `GadgetRoutable H cap d`
  let T_term : Finset Idx := T_start ∪ T_end
  let tList : List Idx := T_term.toList
  let mList : List Idx := T_mid.toList
  let tTerms : List (Fin k) := tList.map (fun p => aOf (p, false))
  let mPairs : List (Fin k × Fin k) := mList.map (fun p => (aOf (p, false), aOf (p, true)))
  have hcount_eq : ∀ a : Fin k, tTerms.count a + endpointCount mPairs a =
      (S.filter (fun tag => aOf tag = a)).card := fun a => by
    have hcard_eq : (S.filter (fun tag => aOf tag = a)).card = ∑ tag ∈ S, if aOf tag = a then 1 else 0 := by
      rw [← 𝓺                ]; simp
    rw [hcard_eq, hsum_S]
    have ht : tTerms.count a = (∑ p ∈ T_start, if aOf (p, false) = a then 1 else 0) +
        (∑ p ∈ T_end, if aOf (p, false) = a then 1 else 0) := by
      have h1 : tTerms.count a = (tList.map (fun p => if aOf (p, false) = a then 1 else 0)).sum := by
        dsimp only [tTerms]
        induction tList with
        | nil => rfl
        | cons p ps ih => simp only [𝓈            , 𝓜              , beq_iff_eq, 𝔍            ]; omega
      dsimp only [tList] at h1
      rw [h1, sum_map_toList, 𝓥                hpart_disj_se]
    have hm : endpointCount mPairs a =
        ∑ p ∈ T_mid, ((if aOf (p, false) = a then 1 else 0) + (if aOf (p, true) = a then 1 else 0)) := by
      have h1 : endpointCount mPairs a =
          (mList.map (fun p => (if aOf (p, false) = a then 1 else 0) + (if aOf (p, true) = a then 1 else 0))).sum := by
        dsimp only [endpointCount, mPairs]; rw [𝔯           ]; rfl
      dsimp only [mList] at h1
      rw [h1, sum_map_toList]
    omega
  have hrout_ex : ∃ (x : Fin k) (W_term W_mid : Idx → List (Fin k)),
      (∀ p ∈ T_term, BoolIsWalk H x (aOf (p, false)) (W_term p)) ∧
      (∀ p ∈ T_mid, BoolIsWalk H (aOf (p, false)) (aOf (p, true)) (W_mid p)) ∧
      (∀ e : Sym2 (Fin k),
        (∑ p ∈ T_term, ecount e (listEdges (W_term p))) +
        (∑ p ∈ T_mid, ecount e (listEdges (W_mid p))) ≤ 1) := by
    by_cases hnone : ∃ i0 : Fin (d + 1), φ' i0 = none
    · obtain ⟨i0, hi0⟩ := hnone
      have htlen : tTerms.length = d := by
        have hT_eq : T_term = (ltPairs (d + 1)).filter (fun p => p.1 = i0 ∨ p.2 = i0) := by
          ext p; simp only [T_term, T_start, T_end, 𝓪               , 𝒥                ]
          constructor
          · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
            · exact ⟨hp, Or.inl (hφ'_inj (h1.trans hi0.symm))⟩
            · exact ⟨hp, Or.inr (hφ'_inj (h2.trans hi0.symm))⟩
          · rintro ⟨hp, h1 | h2⟩
            · exact Or.inl ⟨hp, h1 ▸ hi0⟩
            · exact Or.inr ⟨hp, h2 ▸ hi0⟩
        dsimp only [tTerms, tList]
        rw [𝕦              , 𝕍                   , hT_eq, ltPairs_incident_card]
      obtain ⟨x, tLs, mLs, hmT, hmM, hdisj⟩ :=
        hroute.2 tTerms mPairs htlen (fun a => (hcount_eq a).symm ▸ haOf_cap a)
      have hmT' : MatchWalks H (tList.map (fun p => (x, aOf (p, false)))) tLs := by
        dsimp only [tTerms] at hmT
        rwa [𝔯           ] at hmT
      obtain ⟨W_term, hWt, hWt_sum⟩ := walkMap_of_matchWalks (fun p => (x, aOf (p, false))) tList tLs
        (𝔇                   T_term) hmT'
      obtain ⟨W_mid, hWm, hWm_sum⟩ := walkMap_of_matchWalks (fun p => (aOf (p, false), aOf (p, true))) mList mLs
        (𝔇                   T_mid) hmM
      refine ⟨x, W_term, W_mid, fun p hp => hWt p (𝔏.mpr                 hp),
        fun p hp => hWm p (𝔏.mpr                 hp), fun e => ?_⟩
      dsimp only [tList] at hWt_sum
      dsimp only [mList] at hWm_sum
      rw [← sum_map_toList, ← sum_map_toList, hWt_sum e, hWm_sum e]
      have heq1 : (tLs.map (fun L => ecount e (listEdges L))).sum = (tLs.map (fun L => (listEdges L).count e)).sum := by
        congr 1; apply 𝓷                  ; intro L _; exact ecount_eq_listCount e _
      have heq2 : (mLs.map (fun L => ecount e (listEdges L))).sum = (mLs.map (fun L => (listEdges L).count e)).sum := by
        congr 1; apply 𝓷                  ; intro L _; exact ecount_eq_listCount e _
      rw [heq1, heq2]
      simpa [𝔘              , 𝔗              ] using hdisj e
    · push Not at hnone
      have hT_empty : T_term = ∅ := by
        ext p; simp only [T_term, T_start, T_end, 𝓪               , 𝒥                , 𝓢                  , iff_false]
        rintro (⟨_, h1⟩ | ⟨_, h2⟩); exact hnone p.1 h1; exact hnone p.2 h2
      obtain ⟨mLs, hmM, hdisj⟩ := hroute.1 mPairs (fun a => by have := hcount_eq a; have := haOf_cap a; omega)
      obtain ⟨W_mid, hWm, hWm_sum⟩ := walkMap_of_matchWalks (fun p => (aOf (p, false), aOf (p, true))) mList mLs
        (𝔇                   T_mid) hmM
      refine ⟨⟨0, hk⟩, fun _ => [], W_mid, fun p hp => False.elim (by simp [hT_empty] at hp),
        fun p hp => hWm p (𝔏.mpr                 hp), fun e => ?_⟩
      dsimp only [mList] at hWm_sum
      rw [hT_empty, 𝔨               , zero_add, ← sum_map_toList, hWm_sum e]
      have heq2 : (mLs.map (fun L => ecount e (listEdges L))).sum = (mLs.map (fun L => (listEdges L).count e)).sum := by
        congr 1; apply 𝓷                  ; intro L _; exact ecount_eq_listCount e _
      rw [heq2]; exact hdisj e
  obtain ⟨x, W_term, W_mid, hWt, hWm, hWdisj⟩ := hrout_ex
  -- Step 5: Construct `φ` and glued walks `mkWalk` in `G`!
  let φ : Fin (d + 1) → V := fun i => match φ' i with | none => g x | some q => q.1
  have hφ_inj : 𝒷                  φ := by
    have hgx_mem : g x ∈ X := by rw [hX]; exact 𝒾                       g (𝒦               x)
    intro i j hij; dsimp only [φ] at hij
    cases h1 : φ' i with
    | none =>
      cases h2 : φ' j with
      | none => exact hφ'_inj (h1.trans h2.symm)
      | some q2 =>
        rw [h1, h2] at hij; dsimp only at hij
        exact absurd (hij ▸ hgx_mem) q2.2
    | some q1 =>
      cases h2 : φ' j with
      | none =>
        rw [h1, h2] at hij; dsimp only at hij
        exact absurd (hij.symm ▸ hgx_mem) q1.2
      | some q2 =>
        rw [h1, h2] at hij; dsimp only at hij
        exact hφ'_inj (by rw [h1, h2]; exact congrArg some (Subtype.ext hij))
  let mkWalk : Idx → List V := fun p =>
    if hs : p ∈ T_start then (W_term p).map g ++ (ds p hs).M.map Subtype.val
    else if he : p ∈ T_end then (de p he).M.map Subtype.val ++ ((W_term p).reverse).map g
    else if hm : p ∈ T_mid then (dm p hm).M1.map Subtype.val ++ ((W_mid p).map g ++ (dm p hm).M2.map Subtype.val)
    else if ho : p ∈ T_out then (dout p ho).M.map Subtype.val
    else []
  have hmk_start : ∀ p (hp : p ∈ T_start), MIsWalk G (φ p.1) (φ p.2) (mkWalk p) ∧
      ∀ e : Sym2 V, ecount e (listEdges (mkWalk p)) =
        ecount e (listEdges ((W_term p).map g)) +
        (if s(g (aOf (p, false)), (qOf (p, false)).1) = e then 1 else 0) +
        ecount e (listEdges ((ds p hp).M.map Subtype.val)) := by
    intro p hp; dsimp only [mkWalk]; rw [dif_pos hp]
    have hwt := hWt p (𝓑                     T_end hp)
    have hp1 : φ p.1 = g x := by simp only [φ, (𝒥.mp                 hp).2]
    have hp2 : φ p.2 = (ds p hp).qt.1 := by simp only [φ, (ds p hp).ht]
    have hneW : (W_term p).map g ≠ [] := by intro h; have := hwt.1; simp [𝓣.mp                   h] at this
    have hneM : (ds p hp).M.map Subtype.val ≠ [] := by intro h; have := (ds p hp).hhead; simp [𝓣.mp                   h] at this
    have hlastW : ((W_term p).map g).getLast? = some (g (aOf (p, false))) := by rw [𝒻                , hwt.2.1]; rfl
    have hheadM : ((ds p hp).M.map Subtype.val).head? = some (ds p hp).q0.1 := by rw [𝓇             , (ds p hp).hhead]; rfl
    have htagS : (p, false) ∈ S := 𝓑                     _ (𝓑                     _ (𝓑                     _ (𝒾                       _ hp)))
    have hcross : 0 < G.mult (g (aOf (p, false))) (ds p hp).q0.1 := by rw [← hqOf_start p hp]; exact haOf_pos (p, false) htagS
    refine ⟨⟨?_, ?_, mAdjChain_append_of_last_head hlastW hheadM
      (boolAdjChain_to_mAdjChain hH_sub hwt.2.2) (ds p hp).hchain hcross⟩, fun e => ?_⟩
    · rw [𝓎                           _ hneW, 𝓇             , hwt.1, hp1]; rfl
    · rw [𝓁                              _ hneM, 𝒻                , (ds p hp).hlast, hp2]; rfl
    · rw [listEdges_append_of_last_head hlastW hheadM, ecount_append, ecount, hqOf_start p hp]
      by_cases he : s(g (aOf (p, false)), (ds p hp).q0.1) = e <;> simp [he, Nat.add_assoc]
  have hmk_end : ∀ p (hp : p ∈ T_end), MIsWalk G (φ p.1) (φ p.2) (mkWalk p) ∧
      ∀ e : Sym2 V, ecount e (listEdges (mkWalk p)) =
        ecount e (listEdges ((W_term p).map g)) +
        (if s(g (aOf (p, false)), (qOf (p, false)).1) = e then 1 else 0) +
        ecount e (listEdges ((de p hp).M.map Subtype.val)) := by
    intro p hp
    have hns : p ∉ T_start := fun h => 𝒱.mp                    hpart_disj_se h hp
    dsimp only [mkWalk]; rw [dif_neg hns, dif_pos hp]
    have hwt := boolIsWalk_reverse hH_symm (hWt p (𝓲                      T_start hp))
    have hp1 : φ p.1 = (de p hp).qs.1 := by simp only [φ, (de p hp).hs]
    have hp2 : φ p.2 = g x := by simp only [φ, (𝒥.mp                 hp).2]
    have hneW : ((W_term p).reverse).map g ≠ [] := by intro h; have := hwt.1; simp [𝓣.mp                   h] at this
    have hneM : (de p hp).M.map Subtype.val ≠ [] := by intro h; have := (de p hp).hhead; simp [𝓣.mp                   h] at this
    have hlastM : ((de p hp).M.map Subtype.val).getLast? = some (de p hp).q0.1 := by rw [𝒻                , (de p hp).hlast]; rfl
    have hheadW : (((W_term p).reverse).map g).head? = some (g (aOf (p, false))) := by rw [𝓇             , hwt.1]; rfl
    have htagS : (p, false) ∈ S := 𝓑                     _ (𝓑                     _ (𝓲                      _ (𝒾                       _ hp)))
    have hcross : 0 < G.mult (de p hp).q0.1 (g (aOf (p, false))) := by rw [G.symm, ← hqOf_end p hp]; exact haOf_pos (p, false) htagS
    refine ⟨⟨?_, ?_, mAdjChain_append_of_last_head hlastM hheadW
      (de p hp).hchain (boolAdjChain_to_mAdjChain hH_sub hwt.2.2) hcross⟩, fun e => ?_⟩
    · rw [𝓎                           _ hneM, 𝓇             , (de p hp).hhead, hp1]; rfl
    · rw [𝓁                              _ hneW, 𝒻                , hwt.2.1, hp2]; rfl
    · rw [listEdges_append_of_last_head hlastM hheadW, ecount_append, ecount,
        𝕤               , listEdges_reverse, ecount_reverse, hqOf_end p hp]
      have hsw : s((de p hp).q0.1, g (aOf (p, false))) = s(g (aOf (p, false)), (de p hp).q0.1) := Sym2.eq_swap
      rw [hsw]
      by_cases he : s(g (aOf (p, false)), (de p hp).q0.1) = e <;> simp [he] <;> omega
  have hmk_mid : ∀ p (hp : p ∈ T_mid), MIsWalk G (φ p.1) (φ p.2) (mkWalk p) ∧
      ∀ e : Sym2 V, ecount e (listEdges (mkWalk p)) =
        ecount e (listEdges ((W_mid p).map g)) +
        (if s(g (aOf (p, false)), (qOf (p, false)).1) = e then 1 else 0) +
        (if s(g (aOf (p, true)), (qOf (p, true)).1) = e then 1 else 0) +
        ecount e (listEdges ((dm p hp).M1.map Subtype.val)) +
        ecount e (listEdges ((dm p hp).M2.map Subtype.val)) := by
    intro p hp
    have hns : p ∉ T_start := fun h => 𝒱.mp                    hpart_disj_sm h hp
    have hne : p ∉ T_end := fun h => 𝒱.mp                    hpart_disj_em h hp
    dsimp only [mkWalk]; rw [dif_neg hns, dif_neg hne, dif_pos hp]
    have hwm := hWm p hp
    have hp1 : φ p.1 = (dm p hp).qs.1 := by simp only [φ, (dm p hp).hs]
    have hp2 : φ p.2 = (dm p hp).qt.1 := by simp only [φ, (dm p hp).ht]
    have hneW : (W_mid p).map g ≠ [] := by intro h; have := hwm.1; simp [𝓣.mp                   h] at this
    have hneM1 : (dm p hp).M1.map Subtype.val ≠ [] := by intro h; have := (dm p hp).hhead1; simp [𝓣.mp                   h] at this
    have hneM2 : (dm p hp).M2.map Subtype.val ≠ [] := by intro h; have := (dm p hp).hhead2; simp [𝓣.mp                   h] at this
    have hlastM1 : ((dm p hp).M1.map Subtype.val).getLast? = some (dm p hp).q1.1 := by rw [𝒻                , (dm p hp).hlast1]; rfl
    have hheadW : ((W_mid p).map g).head? = some (g (aOf (p, false))) := by rw [𝓇             , hwm.1]; rfl
    have hlastW : ((W_mid p).map g).getLast? = some (g (aOf (p, true))) := by rw [𝒻                , hwm.2.1]; rfl
    have hheadM2 : ((dm p hp).M2.map Subtype.val).head? = some (dm p hp).q2.1 := by rw [𝓇             , (dm p hp).hhead2]; rfl
    have htag1 : (p, false) ∈ S := 𝓑                     _ (𝓲                      _ (𝒾                       _ hp))
    have htag2 : (p, true) ∈ S := 𝓲                      _ (𝒾                       _ hp)
    have hcross1 : 0 < G.mult (dm p hp).q1.1 (g (aOf (p, false))) := by rw [G.symm, ← hqOf_mid1 p hp]; exact haOf_pos (p, false) htag1
    have hcross2 : 0 < G.mult (g (aOf (p, true))) (dm p hp).q2.1 := by rw [← hqOf_mid2 p hp]; exact haOf_pos (p, true) htag2
    have hch_right := mAdjChain_append_of_last_head hlastW hheadM2 (boolAdjChain_to_mAdjChain hH_sub hwm.2.2)
      (dm p hp).hchain2 hcross2
    have hhead_right : ((W_mid p).map g ++ (dm p hp).M2.map Subtype.val).head? = some (g (aOf (p, false))) := by
      rw [𝓎                           _ hneW]; exact hheadW
    refine ⟨⟨?_, ?_, mAdjChain_append_of_last_head hlastM1 hhead_right (dm p hp).hchain1 hch_right hcross1⟩, fun e => ?_⟩
    · rw [𝓎                           _ hneM1, 𝓇             , (dm p hp).hhead1, hp1]; rfl
    · rw [𝓁                              _ (𝕯                                  _ hneM2),
        𝓁                              _ hneM2, 𝒻                , (dm p hp).hlast2, hp2]; rfl
    · rw [listEdges_append_of_last_head hlastM1 hhead_right, listEdges_append_of_last_head hlastW hheadM2,
        ecount_append, ecount, ecount_append, ecount, hqOf_mid1 p hp, hqOf_mid2 p hp]
      have hsw : s((dm p hp).q1.1, g (aOf (p, false))) = s(g (aOf (p, false)), (dm p hp).q1.1) := Sym2.eq_swap
      rw [hsw]
      by_cases he1 : s(g (aOf (p, false)), (dm p hp).q1.1) = e <;>
        by_cases he2 : s(g (aOf (p, true)), (dm p hp).q2.1) = e <;>
        (simp [he1, he2]; try omega)
  have hmk_out : ∀ p (hp : p ∈ T_out), MIsWalk G (φ p.1) (φ p.2) (mkWalk p) ∧
      ∀ e : Sym2 V, ecount e (listEdges (mkWalk p)) = ecount e (listEdges ((dout p hp).M.map Subtype.val)) := by
    intro p hp
    have hns : p ∉ T_start := fun h => 𝒱.mp                    hpart_disj_so h hp
    have hne : p ∉ T_end := fun h => 𝒱.mp                    hpart_disj_eo h hp
    have hnm : p ∉ T_mid := fun h => 𝒱.mp                    hpart_disj_mo h hp
    dsimp only [mkWalk]; rw [dif_neg hns, dif_neg hne, dif_neg hnm, dif_pos hp]
    have hp1 : φ p.1 = (dout p hp).qs.1 := by simp only [φ, (dout p hp).hs]
    have hp2 : φ p.2 = (dout p hp).qt.1 := by simp only [φ, (dout p hp).ht]
    refine ⟨⟨by rw [𝓇             , (dout p hp).hhead, hp1]; rfl,
             by rw [𝒻                , (dout p hp).hlast, hp2]; rfl, (dout p hp).hchain⟩, fun _ => rfl⟩
  -- Step 6: Verify `MImmersesComplete G (d + 1)`
  refine ⟨φ, hφ_inj, fun i j => mkWalk (i, j), ?_, ?_⟩
  · intro i j hij
    have hp : (i, j) ∈ ltPairs (d + 1) := 𝒥.mpr                 ⟨𝒦               _, hij⟩
    rw [← hpart_union] at hp; simp only [𝓪               ] at hp
    rcases hp with ((h | h) | h) | h
    · exact (hmk_start (i, j) h).1
    · exact (hmk_end (i, j) h).1
    · exact (hmk_mid (i, j) h).1
    · exact (hmk_out (i, j) h).1
  · intro e
    have hEq_cnt : ∑ p ∈ ltPairs (d + 1), (listEdges (mkWalk (p.1, p.2))).count e =
        ∑ p ∈ ltPairs (d + 1), ecount e (listEdges (mkWalk p)) :=
      𝒩                rfl (fun p _ => (ecount_eq_listCount e _).symm)
    rw [hEq_cnt, hsum_part (fun p => ecount e (listEdges (mkWalk p)))]
    induction e using Sym2.ind with
    | _ u1 u2 =>
      simp only [MGraph.emult_mk]
      have hcross_cap : ∀ (a : Fin k) (q : {q : V // q ∉ X}),
          (∑ p ∈ T_start, ecount s(g a, q.1) (listEdges (mkWalk p))) +
          (∑ p ∈ T_end, ecount s(g a, q.1) (listEdges (mkWalk p))) +
          (∑ p ∈ T_mid, ecount s(g a, q.1) (listEdges (mkWalk p))) +
          (∑ p ∈ T_out, ecount s(g a, q.1) (listEdges (mkWalk p))) ≤ G.mult (g a) q.1 := by
        intro a q
        have hno_in : ∀ L : List (Fin k), ecount s(g a, q.1) (listEdges (L.map g)) = 0 := fun L =>
          ecount_eq_zero (fun hm => q.2 (hX.symm ▸ listEdges_map_g_mem_X g L s(g a, q.1) hm q.1 (Sym2.mem_mk_right _ _)))
        have hno_out : ∀ M : List {q : V // q ∉ X}, ecount s(g a, q.1) (listEdges (M.map Subtype.val)) = 0 := fun M =>
          ecount_eq_zero (fun hm => listEdges_map_val_mem_not_X M s(g a, q.1) hm (g a) (Sym2.mem_mk_left _ _)
            (hX.symm ▸ 𝒾                       g (𝒦               a)))
        have hcross_iff : ∀ (a' : Fin k) (q' : {q : V // q ∉ X}),
            s(g a', q'.1) = s(g a, q.1) ↔ (a' = a ∧ q' = q) := fun a' q' => by
          rw [Sym2.eq_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨hg_inj h1, Subtype.ext h2⟩
            · exact absurd (hX.symm ▸ h1 ▸ 𝒾                       g (𝒦               a')) q.2
          · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
        have hS1 : ∑ p ∈ T_start, ecount s(g a, q.1) (listEdges (mkWalk p)) =
            ∑ p ∈ T_start, if aOf (p, false) = a ∧ qOf (p, false) = q then 1 else 0 :=
          𝒩                rfl (fun p hp => by rw [(hmk_start p hp).2, hno_in, hno_out]; simp only [hcross_iff]; omega)
        have hS2 : ∑ p ∈ T_end, ecount s(g a, q.1) (listEdges (mkWalk p)) =
            ∑ p ∈ T_end, if aOf (p, false) = a ∧ qOf (p, false) = q then 1 else 0 :=
          𝒩                rfl (fun p hp => by rw [(hmk_end p hp).2, hno_in, hno_out]; simp only [hcross_iff]; omega)
        have hS3 : ∑ p ∈ T_mid, ecount s(g a, q.1) (listEdges (mkWalk p)) =
            ∑ p ∈ T_mid, ((if aOf (p, false) = a ∧ qOf (p, false) = q then 1 else 0) +
                          (if aOf (p, true) = a ∧ qOf (p, true) = q then 1 else 0)) :=
          𝒩                rfl (fun p hp => by rw [(hmk_mid p hp).2, hno_in, hno_out, hno_out]; simp only [hcross_iff]; omega)
        have hS4 : ∑ p ∈ T_out, ecount s(g a, q.1) (listEdges (mkWalk p)) = 0 :=
          𝓓                  (fun p hp => by rw [(hmk_out p hp).2, hno_out])
        rw [hS1, hS2, hS3, hS4, add_zero, ← hsum_S (fun tag => if aOf tag = a ∧ qOf tag = q then 1 else 0)]
        have hcard_eq : (∑ tag ∈ S, if aOf tag = a ∧ qOf tag = q then 1 else 0) =
            (S.filter (fun tag => aOf tag = a ∧ qOf tag = q)).card := by rw [← 𝓺                ]; simp
        rw [hcard_eq]; exact haOf a q
      by_cases hu1 : u1 ∈ X <;> by_cases hu2 : u2 ∈ X
      · -- Both in `X`
        obtain ⟨a1, _, rfl⟩ := 𝒵.mp                (hX ▸ hu1)
        obtain ⟨a2, _, rfl⟩ := 𝒵.mp                (hX ▸ hu2)
        have hno_out : ∀ M : List {q : V // q ∉ X}, ecount s(g a1, g a2) (listEdges (M.map Subtype.val)) = 0 := fun M =>
          ecount_eq_zero (fun hm => listEdges_map_val_mem_not_X M s(g a1, g a2) hm (g a1) (Sym2.mem_mk_left _ _) hu1)
        have hno_cross : ∀ (a : Fin k) (q : {q : V // q ∉ X}), s(g a, q.1) ≠ s(g a1, g a2) := fun a q heq => by
          rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact q.2 (h ▸ hu2)
          · exact q.2 (h ▸ hu1)
        have hmap_cnt : ∀ L : List (Fin k),
            ecount s(g a1, g a2) (listEdges (L.map g)) = ecount s(a1, a2) (listEdges L) := fun L => by
          rw [listEdges_map]
          exact ecount_map_of_injective (Sym2.map g) (Sym2.map.injective hg_inj) s(a1, a2) (listEdges L)
        have hS1 : ∑ p ∈ T_start, ecount s(g a1, g a2) (listEdges (mkWalk p)) =
            ∑ p ∈ T_start, ecount s(a1, a2) (listEdges (W_term p)) :=
          𝒩                rfl (fun p hp => by rw [(hmk_start p hp).2, hno_out, if_neg (hno_cross _ _), hmap_cnt]; omega)
        have hS2 : ∑ p ∈ T_end, ecount s(g a1, g a2) (listEdges (mkWalk p)) =
            ∑ p ∈ T_end, ecount s(a1, a2) (listEdges (W_term p)) :=
          𝒩                rfl (fun p hp => by rw [(hmk_end p hp).2, hno_out, if_neg (hno_cross _ _), hmap_cnt]; omega)
        have hS3 : ∑ p ∈ T_mid, ecount s(g a1, g a2) (listEdges (mkWalk p)) =
            ∑ p ∈ T_mid, ecount s(a1, a2) (listEdges (W_mid p)) :=
          𝒩                rfl (fun p hp => by
            rw [(hmk_mid p hp).2, hno_out, hno_out, if_neg (hno_cross _ _), if_neg (hno_cross _ _), hmap_cnt]; omega)
        have hS4 : ∑ p ∈ T_out, ecount s(g a1, g a2) (listEdges (mkWalk p)) = 0 :=
          𝓓                  (fun p hp => by rw [(hmk_out p hp).2, hno_out])
        rw [hS1, hS2, hS3, hS4, add_zero, ← 𝓥                hpart_disj_se]
        have hle1 := hWdisj s(a1, a2)
        dsimp only [T_term] at hle1
        by_cases hzero : (∑ p ∈ T_start ∪ T_end, ecount s(a1, a2) (listEdges (W_term p))) +
            (∑ p ∈ T_mid, ecount s(a1, a2) (listEdges (W_mid p))) = 0
        · rw [hzero]; exact 𝓚           _
        · have hHtrue : H a1 a2 = true := by
            by_cases htpos : ∑ p ∈ T_start ∪ T_end, ecount s(a1, a2) (listEdges (W_term p)) ≠ 0
            · obtain ⟨p, hp, hpos⟩ := 𝓯                                    htpos
              exact boolAdjChain_edges_true hH_symm (hWt p hp).2.2 a1 a2 (ecount_pos_mem (𝒲                  hpos))
            · obtain ⟨p, hp, hpos⟩ := 𝓯                                    (by omega : ∑ p ∈ T_mid, ecount s(a1, a2) (listEdges (W_mid p)) ≠ 0)
              exact boolAdjChain_edges_true hH_symm (hWm p hp).2.2 a1 a2 (ecount_pos_mem (𝒲                  hpos))
          have hmult1 := hH_sub a1 a2 hHtrue; omega
      · -- `u1 ∈ X, u2 ∉ X`
        obtain ⟨a1, _, rfl⟩ := 𝒵.mp                (hX ▸ hu1)
        exact hcross_cap a1 ⟨u2, hu2⟩
      · -- `u1 ∉ X, u2 ∈ X`
        obtain ⟨a2, _, rfl⟩ := 𝒵.mp                (hX ▸ hu2)
        have hswap : s(u1, g a2) = s(g a2, u1) := Sym2.eq_swap
        rw [hswap, G.symm u1 (g a2)]
        exact hcross_cap a2 ⟨u1, hu1⟩
      · -- Both `∉ X`
        let q1 : {q : V // q ∉ X} := ⟨u1, hu1⟩
        let q2 : {q : V // q ∉ X} := ⟨u2, hu2⟩
        have hno_in : ∀ L : List (Fin k), ecount s(u1, u2) (listEdges (L.map g)) = 0 := fun L =>
          ecount_eq_zero (fun hm => hu1 (hX.symm ▸ listEdges_map_g_mem_X g L s(u1, u2) hm u1 (Sym2.mem_mk_left _ _)))
        have hno_cross : ∀ (a : Fin k) (q : {q : V // q ∉ X}), s(g a, q.1) ≠ s(u1, u2) := fun a q heq => by
          rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hu1 (hX.symm ▸ h ▸ 𝒾                       g (𝒦               a))
          · exact hu2 (hX.symm ▸ h ▸ 𝒾                       g (𝒦               a))
        have hS1 : ∑ p ∈ T_start, ecount s(u1, u2) (listEdges (mkWalk p)) =
            ∑ p ∈ T_start, ecount s(some q1, some q2) (listEdges (Q p.1 p.2)) :=
          𝒩                rfl (fun p hp => by rw [(hmk_start p hp).2, hno_in, if_neg (hno_cross _ _), (ds p hp).hcnt_some q1 q2]; omega)
        have hS2 : ∑ p ∈ T_end, ecount s(u1, u2) (listEdges (mkWalk p)) =
            ∑ p ∈ T_end, ecount s(some q1, some q2) (listEdges (Q p.1 p.2)) :=
          𝒩                rfl (fun p hp => by rw [(hmk_end p hp).2, hno_in, if_neg (hno_cross _ _), (de p hp).hcnt_some q1 q2]; omega)
        have hS3 : ∑ p ∈ T_mid, ecount s(u1, u2) (listEdges (mkWalk p)) =
            ∑ p ∈ T_mid, ecount s(some q1, some q2) (listEdges (Q p.1 p.2)) :=
          𝒩                rfl (fun p hp => by
            have hmid := (dm p hp).hcnt_some q1 q2
            dsimp only [q1, q2] at hmid
            rw [(hmk_mid p hp).2, hno_in, if_neg (hno_cross _ _), if_neg (hno_cross _ _), ← hmid]; omega)
        have hS4 : ∑ p ∈ T_out, ecount s(u1, u2) (listEdges (mkWalk p)) =
            ∑ p ∈ T_out, ecount s(some q1, some q2) (listEdges (Q p.1 p.2)) :=
          𝒩                rfl (fun p hp => by rw [(hmk_out p hp).2, (dout p hp).hcnt_some q1 q2])
        rw [hS1, hS2, hS3, hS4, ← hsum_part (fun p => ecount s(some q1, some q2) (listEdges (Q p.1 p.2)))]
        exact hQ_cap s(some q1, some q2)

end GadgetReplacement

/-! ## Module 3: Theorem 4 (DeVos–Kawarabayashi–Mohar–Okamura 2010) -/

section Theorem4
open Classical

/-- Structural hypothesis of Theorem 4 for `d ∈ {3, 4, 5, 6}` and special vertex `u`. -/
private structure Valid (d : ℕ) {V : Type} [Fintype V] (G : MGraph V) (u : V) : Prop where
  hd_ge : 3 ≤ d
  hd_le : d ≤ 6
  hcard : d ≤ 𝒢            V
  hdeg : ∀ v, v ≠ u → d ≤ G.deg v
  hsimp : ∀ x y, x ≠ u → y ≠ u → G.mult x y ≤ 1
  hpar : (G.parClasses u).card ≤ d - 2

private def IHAt (N d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : MGraph V) (u : V),
    𝒢            V + G.edgeSum < N → Valid d G u → MImmersesComplete G (d + 1)

/-! ### Reusable Cardinality, Subgraph, Contraction, and Star-Lift Helpers -/

private lemma card_univ_sdiff {V : Type} [Fintype V] (X : Finset V) :
    (𝒜           \ X).card + X.card = 𝒢            V := by
  rw [𝔐                , 𝕎                , 𝓦               ]
  have hle : X.card ≤ 𝒢            V := by simpa using 𝒴                   (𝒸                  X)
  omega

private lemma card_subtype_notMem {V : Type} [Fintype V] (X : Finset V) :
    𝒢            {x : V // x ∉ X} + X.card = 𝒢            V := by
  have h1 : 𝒢            {x : V // x ∉ X} = (𝒜           \ X).card := by
    rw [𝔷                   ]; congr 1; ext x; simp
  rw [h1]
  exact card_univ_sdiff X

private lemma card_subtype_ne {V : Type} [Fintype V] (u : V) :
    𝒢            {x : V // x ≠ u} + 1 = 𝒢            V := by
  have h1 : 𝒢            {x : V // x ≠ u} = 𝒢            {x : V // x ∉ ({u} : Finset V)} := by
    apply 𝔾                 
    exact Equiv.subtypeEquivRight (fun x => by simp)
  rw [h1]
  simpa using card_subtype_notMem ({u} : Finset V)

private lemma induceSub_deg_eq_of_zero {V : Type} [Fintype V] (G : MGraph V)
    (P : V → Prop) [DecidablePred P] (x : {v : V // P v}) (hzero : ∀ y, ¬ P y → G.mult x.1 y = 0) :
    (G.induceSub P).deg x = G.deg x.1 := by
  unfold MGraph.deg MGraph.induceSub
  dsimp only
  have h1 : ∑ y : {v : V // P v}, G.mult x.1 y.1 = ∑ y ∈ 𝒜.filter           P, G.mult x.1 y :=
    (𝓒                  (𝒜.filter           P) (by intro y; simp) (fun y => G.mult x.1 y)).symm
  rw [h1]
  apply 𝔥                 (𝒸                  _)
  intro y _ hy
  rw [𝒥                ] at hy
  exact hzero y (fun hP => hy ⟨𝒦               y, hP⟩)

private lemma finset_card_eq_two {α : Type} {S : Finset α} (h : S.card = 2) :
    ∃ a b : α, a ≠ b ∧ S = {a, b} := by
  rw [𝕚                 ] at h; exact h

private lemma finset_card_eq_three {α : Type} {S : Finset α} (h : S.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} := by
  rw [𝕛                   ] at h; exact h

private lemma finset_card_eq_four {α : Type} {S : Finset α} (h : S.card = 4) :
    ∃ a b c e : α, a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧ S = {a, b, c, e} := by
  have hne : S.Nonempty := 𝓐.mp               (by omega)
  obtain ⟨a, ha⟩ := hne
  have hcard' : (S.erase a).card = 3 := by rw [𝒳                        ha]; omega
  obtain ⟨b, c, e, hbc, hbe, hce, hEq⟩ := finset_card_eq_three hcard'
  have hab : a ≠ b := fun h => by
    have : a ∈ S.erase a := hEq ▸ h ▸ by simp
    exact (𝔅                   a S) this
  have hac : a ≠ c := fun h => by
    have : a ∈ S.erase a := hEq ▸ h ▸ by simp
    exact (𝔅                   a S) this
  have hae : a ≠ e := fun h => by
    have : a ∈ S.erase a := hEq ▸ h ▸ by simp
    exact (𝔅                   a S) this
  refine ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, ?_⟩
  rw [← 𝕏                   ha, hEq]

private lemma deg_split_set {V : Type} [Fintype V] (G : MGraph V) (X : Finset V) (v : V) :
    G.deg v = (∑ x ∈ X, G.mult v x) + (∑ q ∈ 𝒜           \ X, G.mult v q) := by
  unfold MGraph.deg
  have h := 𝓼                (s₁ := X) (s₂ := 𝒜          ) (f := fun w => G.mult v w) (𝒸                  X)
  omega

/-- Reusable contraction validity + strict size drop helper (used in Claim 8 & Claim 10!). -/
private lemma contract_valid_and_smaller {V : Type} [Fintype V] {d : ℕ} {G : MGraph V} {u : V}
    (hV : Valid d G u) (X : Finset V) (huX : u ∈ X) (hX2 : 2 ≤ X.card)
    (hdeg_none : (G.contract X).deg none ≤ 2 * (d - 2) + 1)
    (hcard_out : d ≤ 𝒢            {q : V // q ∉ X} + 1) :
    Valid d (G.contract X) none ∧
    𝒢            (Option {q : V // q ∉ X}) + (G.contract X).edgeSum < 𝒢            V + G.edgeSum := by
  have hcard_opt : 𝒢            (Option {q : V // q ∉ X}) = 𝒢            {q : V // q ∉ X} + 1 :=
    𝔹                  
  refine ⟨⟨hV.hd_ge, hV.hd_le, by omega, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    cases x with
    | none => exact absurd rfl hx
    | some q =>
      rw [MGraph.contract_deg_some]
      exact hV.hdeg q.1 (fun h => q.2 (h ▸ huX))
  · intro x y hx hy
    cases x with
    | none => exact absurd rfl hx
    | some p =>
      cases y with
      | none => exact absurd rfl hy
      | some q =>
        exact hV.hsimp p.1 q.1 (fun h => p.2 (h ▸ huX)) (fun h => q.2 (h ▸ huX))
  · have h2 := (G.contract X).two_mul_parClasses_le_deg none
    omega
  · have h1 := card_subtype_notMem X
    have h2 := MGraph.contract_edgeSum_le G X
    omega

/-- Reusable star-lift reduction (used in BOTH Claim 7 AND Final Contradiction!):
lifts all outside edges from `Nu = G.nbhd u` onto `u`, then deletes `Nu`. -/
private lemma contradiction_of_star_lift {V : Type} [Fintype V] {d : ℕ} {G : MGraph V} {u : V}
    (hV : Valid d G u) (ih : IHAt (𝒢            V + G.edgeSum) d)
    (hnot : ¬ MImmersesComplete G (d + 1))
    (hNu_pos : 1 ≤ (G.nbhd u).card)
    (hcap_each : ∀ v ∈ G.nbhd u, ∑ q ∈ 𝒜           \ insert u (G.nbhd u), G.mult v q ≤ G.mult u v)
    (hsum_out : ∑ v ∈ G.nbhd u, ∑ q ∈ 𝒜           \ insert u (G.nbhd u), G.mult v q ≤ 2 * (d - 2) + 1)
    (hcard_rem : d ≤ 𝒢            {x : V // x ∉ G.nbhd u}) : False := by
  let Nu := G.nbhd u
  have hu_not : u ∉ Nu := MGraph.not_mem_nbhd_self G u
  have hsimp_each : ∀ v ∈ Nu, ∀ q ∈ 𝒜           \ insert u Nu, G.mult v q ≤ 1 := by
    intro v hv q hq
    have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
    have hqu : q ≠ u := fun h => by simp [h] at hq
    exact hV.hsimp v q hvu hqu
  obtain ⟨G1, h1oo, h1uq, h1v0, _, h1deg, h1es, h1imm⟩ :=
    lift_all_out_edges u Nu hu_not Nu 𝔛                 G hcap_each hsimp_each
  let V' := {x : V // x ∉ Nu}
  let G' := G1.induceSub (fun x => x ∉ Nu)
  let u' : V' := ⟨u, hu_not⟩
  have hvalid' : Valid d G' u' := by
    refine ⟨hV.hd_ge, hV.hd_le, hcard_rem, ?_, ?_, ?_⟩
    · intro x hx
      have hxu : x.1 ≠ u := fun h => hx (Subtype.ext h)
      have hx_out : x.1 ∈ 𝒜           \ insert u Nu := by
        simp [hxu, x.2]
      have hdeg_eq : G'.deg x = G1.deg x.1 := by
        apply induceSub_deg_eq_of_zero G1 (fun y => y ∉ Nu) x
        intro y hy
        push Not at hy
        rw [G1.symm]
        exact h1v0 y hy x.1 hx_out
      rw [hdeg_eq, h1deg x.1 hx_out]
      exact hV.hdeg x.1 hxu
    · intro x y hx hy
      have hxu : x.1 ≠ u := fun h => hx (Subtype.ext h)
      have hyu : y.1 ≠ u := fun h => hy (Subtype.ext h)
      have hx_out : x.1 ∈ 𝒜           \ insert u Nu := by simp [hxu, x.2]
      have hy_out : y.1 ∈ 𝒜           \ insert u Nu := by simp [hyu, y.2]
      change G1.mult x.1 y.1 ≤ 1
      rw [h1oo x.1 hx_out y.1 hy_out]
      exact hV.hsimp x.1 y.1 hxu hyu
    · have h2 := G'.two_mul_parClasses_le_deg u'
      have hdegu' : G'.deg u' ≤ 2 * (d - 2) + 1 := by
        unfold MGraph.deg G' MGraph.induceSub
        dsimp only [u']
        have hsub : ∑ y : V', G1.mult u y.1 = ∑ y ∈ 𝒜           \ Nu, G1.mult u y :=
          (𝓒                  (𝒜           \ Nu) (by intro y; simp) (fun y => G1.mult u y)).symm
        rw [hsub]
        have hu_mem : u ∈ 𝒜           \ Nu := by simp [hu_not]
        have hsplit := 𝒶                    (s := 𝒜           \ Nu) (f := fun y => G1.mult u y) hu_mem
        have hrest_eq : (𝒜           \ Nu).erase u = 𝒜           \ insert u Nu := by
          ext y; simp
        have hsum_out' : ∑ y ∈ 𝒜           \ insert u Nu, G1.mult u y =
            ∑ y ∈ 𝒜           \ insert u Nu, ∑ v ∈ Nu, G.mult v y := by
          apply 𝒩                rfl
          intro y hy
          rw [h1uq y hy]
          have hu_y0 : G.mult u y = 0 := by
            by_contra hne
            have : y ∈ Nu := MGraph.mem_nbhd.mpr (𝒲                  hne)
            simp [this] at hy
          omega
        rw [← hsplit, G1.loopless u, zero_add, hrest_eq, hsum_out', 𝓰              ]
        exact hsum_out
      omega
  have hsmaller : 𝒢            V' + G'.edgeSum < 𝒢            V + G.edgeSum := by
    dsimp only [V', G']
    have h1 := card_subtype_notMem Nu
    have h2 := MGraph.induceSub_edgeSum_le G1 (fun x => x ∉ Nu)
    dsimp only [Nu] at h1 h2 ⊢
    omega
  have himm' : MImmersesComplete G' (d + 1) := ih V' G' u' hsmaller hvalid'
  exact hnot (h1imm (d + 1) (immerses_of_subgraph Subtype.val Subtype.val_injective (fun _ _ => le_rfl) himm'))

/-! ### Claims (1)–(8) of Theorem 4 -/

/-- **(1) `|V| ≥ d + 1`.** -/
private lemma claim1_card_ge {V : Type} [Fintype V] {d : ℕ} {G : MGraph V} {u : V}
    (hV : Valid d G u) : d + 1 ≤ 𝒢            V := by
  have hpar_sub : G.parClasses u ⊆ 𝒜.erase           u := by
    intro v hv
    rw [𝒰               ]
    refine ⟨?_, 𝒦               v⟩
    intro hvu; subst hvu
    have := MGraph.mem_parClasses.mp hv
    rw [G.loopless] at this; omega
  have hex : ∃ v ∈ 𝒜.erase           u, v ∉ G.parClasses u := by
    by_contra hall; push Not at hall
    have hle := 𝒴                   (show 𝒜.erase           u ⊆ G.parClasses u from hall)
    rw [𝒳                        (𝒦               u), 𝓦               ] at hle
    have := hV.hcard; have := hV.hpar; have := hV.hd_ge; omega
  obtain ⟨v, hv_er, hv_npar⟩ := hex
  have hvu : v ≠ u := (𝒰.mp                hv_er).1
  have hsimp_v : ∀ w, G.mult v w ≤ 1 := by
    intro w
    by_cases hwu : w = u
    · rw [hwu, G.symm]
      have : ¬ 2 ≤ G.mult u v := fun h => hv_npar (MGraph.mem_parClasses.mpr h)
      omega
    · exact hV.hsimp v w hvu hwu
  have hdeg_v := hV.hdeg v hvu
  rw [MGraph.deg_eq_nbhd_card_of_simple_at hsimp_v] at hdeg_v
  have hle : (insert v (G.nbhd v)).card ≤ 𝒢            V := by
    simpa using 𝒴                   (𝒸                  (insert v (G.nbhd v)))
  rw [𝒞                            (MGraph.not_mem_nbhd_self G v)] at hle
  omega

/-- **(3) `∀ v ∈ N(u), deg(v) = d`.** -/
private lemma claim3_deg_nbhd {V : Type} [Fintype V] {d : ℕ} {G : MGraph V} {u : V}
    (hV : Valid d G u) (ih : IHAt (𝒢            V + G.edgeSum) d)
    (hnot : ¬ MImmersesComplete G (d + 1)) :
    ∀ v ∈ G.nbhd u, G.deg v = d := by
  intro v hv
  have hvu : v ≠ u := fun h => MGraph.not_mem_nbhd_self G u (h ▸ hv)
  have hge := hV.hdeg v hvu
  by_contra hne
  have hgt : d < G.deg v := by omega
  have hmuv : 1 ≤ G.mult u v := MGraph.mem_nbhd.mp hv
  let G' := G.delEdge u v
  have hvalid' : Valid d G' u := by
    refine ⟨hV.hd_ge, hV.hd_le, hV.hcard, ?_, ?_, ?_⟩
    · intro z hz
      rw [MGraph.delEdge_deg G hvu.symm hmuv z]
      split_ifs with h
      · rcases h with hzu | hzv
        · exact absurd hzu hz
        · subst z; omega
      · exact hV.hdeg z hz
    · intro x y hx hy
      exact le_trans (MGraph.delEdge_le G u v x y) (hV.hsimp x y hx hy)
    · have hsub : G'.parClasses u ⊆ G.parClasses u := fun w hw => by
        rw [MGraph.mem_parClasses] at hw ⊢
        exact le_trans hw (MGraph.delEdge_le G u v u w)
      exact le_trans (𝒴                   hsub) hV.hpar
  have hsm : 𝒢            V + G'.edgeSum < 𝒢            V + G.edgeSum := by
    dsimp only [G']; have := MGraph.delEdge_edgeSum G hvu.symm hmuv; omega
  have himm' := ih V G' u hsm hvalid'
  exact hnot (immerses_of_subgraph id 𝔵                     (fun x y => MGraph.delEdge_le G u v x y) himm')

/-- **(4) `∀ v ≠ u, deg(v) ≤ d + 1`.** -/
private lemma claim4_deg_le {V : Type} [Fintype V] {d : ℕ} {G : MGraph V} {u : V}
    (hV : Valid d G u) (ih : IHAt (𝒢            V + G.edgeSum) d)
    (hnot : ¬ MImmersesComplete G (d + 1))
    (hc3 : ∀ v ∈ G.nbhd u, G.deg v = d) :
    ∀ v, v ≠ u → G.deg v ≤ d + 1 := by
  intro v hvu
  by_contra hgt; push Not at hgt
  have hv_not_Nu : v ∉ G.nbhd u := fun hv => by have := hc3 v hv; omega
  have hmuv0 : G.mult u v = 0 := by
    by_contra hne; exact hv_not_Nu (MGraph.mem_nbhd.mpr (𝒲                  hne))
  have hsimp_v : ∀ w, G.mult v w ≤ 1 := by
    intro w
    by_cases hwu : w = u
    · subst w; rw [G.symm, hmuv0]; omega
    · exact hV.hsimp v w hvu hwu
  have hnb_card : d + 2 ≤ (G.nbhd v).card := by
    rw [← MGraph.deg_eq_nbhd_card_of_simple_at hsimp_v]; omega
  by_cases hcl : ∀ w1 ∈ G.nbhd v, ∀ w2 ∈ G.nbhd v, w1 ≠ w2 → 1 ≤ G.mult w1 w2
  · exact hnot (immerses_of_clique (G.nbhd v) (by omega) hcl)
  · push Not at hcl
    obtain ⟨w1, hw1, w2, hw2, hw12, hmw12⟩ := hcl
    have hw12_0 : G.mult w1 w2 = 0 := by omega
    have hw1v : w1 ≠ v := fun h => MGraph.not_mem_nbhd_self G v (h ▸ hw1)
    have hw2v : w2 ≠ v := fun h => MGraph.not_mem_nbhd_self G v (h ▸ hw2)
    have hw1u : w1 ≠ u := fun h => by
      have := MGraph.mem_nbhd.mp hw1; rw [h, G.symm, hmuv0] at this; omega
    have hw2u : w2 ≠ u := fun h => by
      have := MGraph.mem_nbhd.mp hw2; rw [h, G.symm, hmuv0] at this; omega
    have hm1 : 1 ≤ G.mult w1 v := by rw [G.symm]; exact MGraph.mem_nbhd.mp hw1
    have hm2 : 1 ≤ G.mult v w2 := MGraph.mem_nbhd.mp hw2
    let G' := G.lift v w1 w2
    have hvalid' : Valid d G' u := by
      refine ⟨hV.hd_ge, hV.hd_le, hV.hcard, ?_, ?_, ?_⟩
      · intro z hz
        rw [MGraph.lift_deg G hw1v hw2v.symm hw12 hm1 hm2 z]
        split_ifs with h
        · subst z; omega
        · exact hV.hdeg z hz
      · intro x y hx hy
        by_cases h1 : s(x, y) = s(w1, w2)
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [MGraph.lift_mult_ab G hw1v hw2v.symm hw12, hw12_0]
          · rw [G'.symm, MGraph.lift_mult_ab G hw1v hw2v.symm hw12, hw12_0]
        · dsimp only [G', MGraph.lift]
          have hxy_le : G.mult x y ≤ 1 := hV.hsimp x y hx hy
          split_ifs <;> omega
      · have hsub : G'.parClasses u ⊆ G.parClasses u := fun z hz => by
          rw [MGraph.mem_parClasses] at hz ⊢
          have hne_w1w2 : s(u, z) ≠ s(w1, w2) := by
            rw [ne_eq, Sym2.eq_iff]; push Not
            exact ⟨fun h => absurd h.symm hw1u, fun h => absurd h.symm hw2u⟩
          dsimp only [G', MGraph.lift] at hz
          split_ifs at hz <;> omega
        exact le_trans (𝒴                   hsub) hV.hpar
    have hsm : 𝒢            V + G'.edgeSum < 𝒢            V + G.edgeSum := by
      dsimp only [G']; have := MGraph.lift_edgeSum G hw1v hw2v.symm hw12 hm1 hm2; omega
    exact hnot (immerses_of_lift hw1v hw2v.symm hw12 hm1 hm2 (ih V G' u hsm hvalid'))

/-- **(5) `N(u)` is a clique.** -/
private lemma claim5_nbhd_clique {V : Type} [Fintype V] {d : ℕ} {G : MGraph V} {u : V}
    (hV : Valid d G u) (ih : IHAt (𝒢            V + G.edgeSum) d)
    (hnot : ¬ MImmersesComplete G (d + 1)) :
    ∀ v1 ∈ G.nbhd u, ∀ v2 ∈ G.nbhd u, v1 ≠ v2 → 1 ≤ G.mult v1 v2 := by
  intro v1 hv1 v2 hv2 hv12
  by_contra hlt; push Not at hlt
  have hm0 : G.mult v1 v2 = 0 := by omega
  have hv1u : v1 ≠ u := fun h => MGraph.not_mem_nbhd_self G u (h ▸ hv1)
  have hv2u : v2 ≠ u := fun h => MGraph.not_mem_nbhd_self G u (h ▸ hv2)
  have hm1 : 1 ≤ G.mult v1 u := by rw [G.symm]; exact MGraph.mem_nbhd.mp hv1
  have hm2 : 1 ≤ G.mult u v2 := MGraph.mem_nbhd.mp hv2
  let G' := G.lift u v1 v2
  have hvalid' : Valid d G' u := by
    refine ⟨hV.hd_ge, hV.hd_le, hV.hcard, ?_, ?_, ?_⟩
    · intro z hz
      rw [MGraph.lift_deg G hv1u hv2u.symm hv12 hm1 hm2 z, if_neg hz]
      exact hV.hdeg z hz
    · intro x y hx hy
      by_cases h1 : s(x, y) = s(v1, v2)
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [MGraph.lift_mult_ab G hv1u hv2u.symm hv12, hm0]
        · rw [G'.symm, MGraph.lift_mult_ab G hv1u hv2u.symm hv12, hm0]
      · dsimp only [G', MGraph.lift]
        have := hV.hsimp x y hx hy
        split_ifs <;> omega
    · have hsub : G'.parClasses u ⊆ G.parClasses u := fun z hz => by
        rw [MGraph.mem_parClasses] at hz ⊢
        have hne : s(u, z) ≠ s(v1, v2) := by
          rw [ne_eq, Sym2.eq_iff]; push Not
          exact ⟨fun h => absurd h.symm hv1u, fun h => absurd h.symm hv2u⟩
        dsimp only [G', MGraph.lift] at hz
        split_ifs at hz <;> omega
      exact le_trans (𝒴                   hsub) hV.hpar
  have hsm : 𝒢            V + G'.edgeSum < 𝒢            V + G.edgeSum := by
    dsimp only [G']; have := MGraph.lift_edgeSum G hv1u hv2u.symm hv12 hm1 hm2; omega
  exact hnot (immerses_of_lift hv1u hv2u.symm hv12 hm1 hm2 (ih V G' u hsm hvalid'))

/-- **(6) `3 ≤ |N(u)|`.** -/
private lemma claim6_nbhd_ge3 {V : Type} [Fintype V] {d : ℕ} {G : MGraph V} {u : V}
    (hV : Valid d G u) (ih : IHAt (𝒢            V + G.edgeSum) d)
    (hnot : ¬ MImmersesComplete G (d + 1)) (hc1 : d + 1 ≤ 𝒢            V) :
    3 ≤ (G.nbhd u).card := by
  by_contra hlt; push Not at hlt
  let V' := {x : V // x ≠ u}
  have hcard' : d ≤ 𝒢            V' := by dsimp only [V']; have := card_subtype_ne u; omega
  have hlt2 : (G.nbhd u).card = 0 ∨ (G.nbhd u).card = 1 ∨ (G.nbhd u).card = 2 := by omega
  rcases hlt2 with h0 | h1 | h2
  · -- `|N(u)| = 0`: delete `u`, pick any `u' : V'`
    have hV'ne : Nonempty V' := 𝔸.mp                    (by have := hV.hd_ge; omega)
    obtain ⟨u'⟩ := hV'ne
    let G' := G.induceSub (fun x => x ≠ u)
    have hvalid' : Valid d G' u' := by
      refine ⟨hV.hd_ge, hV.hd_le, hcard', ?_, ?_, ?_⟩
      · intro x _
        have hdeg_eq : G'.deg x = G.deg x.1 := induceSub_deg_eq_of_zero G (fun y => y ≠ u) x
          (fun y hy => by
            push Not at hy; subst y
            by_contra hpos
            have : x.1 ∈ G.nbhd u := MGraph.mem_nbhd.mpr (by rw [G.symm]; omega)
            rw [𝔣.mp                   h0] at this; exact 𝓢                   _ this)
        rw [hdeg_eq]; exact hV.hdeg x.1 x.2
      · intro x y _ _; exact hV.hsimp x.1 y.1 x.2 y.2
      · have hemp : G'.parClasses u' = ∅ := by
          ext x; simp only [MGraph.mem_parClasses, 𝓢                  , iff_false]
          have := hV.hsimp u'.1 x.1 u'.2 x.2; change ¬ 2 ≤ G.mult u'.1 x.1; omega
        rw [hemp, 𝓻                ]; exact 𝓚           _
    have hsm : 𝒢            V' + G'.edgeSum < 𝒢            V + G.edgeSum := by
      dsimp only [V', G']; have := card_subtype_ne u; have := MGraph.induceSub_edgeSum_le G (fun x => x ≠ u); omega
    exact hnot (immerses_of_subgraph Subtype.val Subtype.val_injective (fun _ _ => le_rfl) (ih V' G' u' hsm hvalid'))
  · -- `|N(u)| = 1`: delete `u`, set `u' := ⟨v1, _⟩`
    obtain ⟨v1, hv1_eq⟩ := 𝕜.mp                  h1
    have hv1u : v1 ≠ u := fun h => MGraph.not_mem_nbhd_self G u (by rw [hv1_eq, h]; simp)
    let G' := G.induceSub (fun x => x ≠ u)
    let u' : V' := ⟨v1, hv1u⟩
    have hvalid' : Valid d G' u' := by
      refine ⟨hV.hd_ge, hV.hd_le, hcard', ?_, ?_, ?_⟩
      · intro x hx
        have hxv1 : x.1 ≠ v1 := fun h => hx (Subtype.ext h)
        have hdeg_eq : G'.deg x = G.deg x.1 := induceSub_deg_eq_of_zero G (fun y => y ≠ u) x
          (fun y hy => by
            push Not at hy; subst y
            by_contra hpos
            have : x.1 ∈ G.nbhd u := MGraph.mem_nbhd.mpr (by rw [G.symm]; omega)
            rw [hv1_eq, 𝒪                   ] at this; exact hxv1 this)
        rw [hdeg_eq]; exact hV.hdeg x.1 x.2
      · intro x y _ _; exact hV.hsimp x.1 y.1 x.2 y.2
      · have hemp : G'.parClasses u' = ∅ := by
          ext x; simp only [MGraph.mem_parClasses, 𝓢                  , iff_false]
          have := hV.hsimp u'.1 x.1 u'.2 x.2; change ¬ 2 ≤ G.mult u'.1 x.1; omega
        rw [hemp, 𝓻                ]; exact 𝓚           _
    have hsm : 𝒢            V' + G'.edgeSum < 𝒢            V + G.edgeSum := by
      dsimp only [V', G']; have := card_subtype_ne u; have := MGraph.induceSub_edgeSum_le G (fun x => x ≠ u); omega
    exact hnot (immerses_of_subgraph Subtype.val Subtype.val_injective (fun _ _ => le_rfl) (ih V' G' u' hsm hvalid'))
  · -- `|N(u)| = 2`: say `N(u) = {v1, v2}` with `s = mult u v1 ≤ mult u v2`; do `s` lifts then delete `u`!
    obtain ⟨a, b, hab, hNu_eq⟩ := finset_card_eq_two h2
    obtain ⟨v1, v2, hv12, hNu_eq', hle_st⟩ :
        ∃ v1 v2 : V, v1 ≠ v2 ∧ G.nbhd u = {v1, v2} ∧ G.mult u v1 ≤ G.mult u v2 := by
      by_cases hle : G.mult u a ≤ G.mult u b
      · exact ⟨a, b, hab, hNu_eq, hle⟩
      · exact ⟨b, a, hab.symm, by rw [hNu_eq, 𝕆               ], by omega⟩
    have hv1u : v1 ≠ u := fun h => MGraph.not_mem_nbhd_self G u (by rw [hNu_eq', h]; simp)
    have hv2u : v2 ≠ u := fun h => MGraph.not_mem_nbhd_self G u (by rw [hNu_eq', h]; simp)
    let s := G.mult u v1
    obtain ⟨G1, h1av, _, h1ab, h1oth, h1deg, h1es, h1imm⟩ :=
      exists_multi_lift G hv1u hv2u.symm hv12 s (by rw [G.symm]) hle_st
    let G' := G1.induceSub (fun x => x ≠ u)
    let u' : V' := ⟨v2, hv2u⟩
    have hvalid' : Valid d G' u' := by
      refine ⟨hV.hd_ge, hV.hd_le, hcard', ?_, ?_, ?_⟩
      · intro x hx
        have hxv2 : x.1 ≠ v2 := fun h => hx (Subtype.ext h)
        have hdeg_eq : G'.deg x = G1.deg x.1 := induceSub_deg_eq_of_zero G1 (fun y => y ≠ u) x
          (fun y hy => by
            push Not at hy; subst y
            by_cases hxv1 : x.1 = v1
            · subst hxv1; rw [h1av, G.symm]; omega
            · have hne1 : s(x.1, u) ≠ s(v1, u) := by
                rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hxv1, fun h => absurd h x.2⟩
              have hne2 : s(x.1, u) ≠ s(u, v2) := by
                rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h x.2, fun h => absurd h hxv2⟩
              have hne3 : s(x.1, u) ≠ s(v1, v2) := by
                rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hv2u.symm, fun _ => hv1u.symm⟩
              rw [h1oth x.1 u hne1 hne2 hne3]
              by_contra hpos
              have : x.1 ∈ G.nbhd u := MGraph.mem_nbhd.mpr (by rw [G.symm]; omega)
              rw [hNu_eq', 𝒯                , 𝒪                   ] at this
              rcases this with h | h; exact hxv1 h; exact hxv2 h)
        rw [hdeg_eq, h1deg x.1, if_neg x.2]
        exact hV.hdeg x.1 x.2
      · intro x y hx hy
        have hxv2 : x.1 ≠ v2 := fun h => hx (Subtype.ext h)
        have hyv2 : y.1 ≠ v2 := fun h => hy (Subtype.ext h)
        change G1.mult x.1 y.1 ≤ 1
        have hne1 : s(x.1, y.1) ≠ s(v1, u) := by
          rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => y.2, fun h => absurd h x.2⟩
        have hne2 : s(x.1, y.1) ≠ s(u, v2) := by
          rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h x.2, fun _ => y.2⟩
        have hne3 : s(x.1, y.1) ≠ s(v1, v2) := by
          rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hyv2, fun h => absurd h hxv2⟩
        rw [h1oth x.1 y.1 hne1 hne2 hne3]
        exact hV.hsimp x.1 y.1 x.2 y.2
      · have hsub : G'.parClasses u' ⊆ {⟨v1, hv1u⟩} := by
          intro x hx
          rw [𝒪                   ]
          by_contra hxv1
          have hxv1' : x.1 ≠ v1 := fun h => hxv1 (Subtype.ext h)
          have hne1 : s(v2, x.1) ≠ s(v1, u) := by
            rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => x.2, fun h => absurd h hv2u⟩
          have hne2 : s(v2, x.1) ≠ s(u, v2) := by
            rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hv2u, fun _ => x.2⟩
          have hne3 : s(v2, x.1) ≠ s(v1, v2) := by
            rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hv12.symm, fun _ => hxv1'⟩
          have hge2 : 2 ≤ G'.mult u' x := MGraph.mem_parClasses.mp hx
          change 2 ≤ G1.mult v2 x.1 at hge2
          rw [h1oth v2 x.1 hne1 hne2 hne3] at hge2
          have := hV.hsimp v2 x.1 hv2u x.2; omega
        have hle1 : (G'.parClasses u').card ≤ 1 := le_trans (𝒴                   hsub) (by simp)
        have := hV.hd_ge; omega
    have hsm : 𝒢            V' + G'.edgeSum < 𝒢            V + G.edgeSum := by
      dsimp only [V', G']; have := card_subtype_ne u; have := MGraph.induceSub_edgeSum_le G1 (fun x => x ≠ u); omega
    exact hnot (h1imm (d + 1) (immerses_of_subgraph Subtype.val Subtype.val_injective (fun _ _ => le_rfl) (ih V' G' u' hsm hvalid')))

/-- **(7) `|N(u)| ≤ d - 2`.** (Immediately kills `d = 3` and `d = 4` together with Claim 6!) -/
private lemma claim7_nbhd_le {V : Type} [Fintype V] {d : ℕ} {G : MGraph V} {u : V}
    (hV : Valid d G u) (ih : IHAt (𝒢            V + G.edgeSum) d)
    (hnot : ¬ MImmersesComplete G (d + 1)) (hc1 : d + 1 ≤ 𝒢            V)
    (hc3 : ∀ v ∈ G.nbhd u, G.deg v = d)
    (hc5 : ∀ v1 ∈ G.nbhd u, ∀ v2 ∈ G.nbhd u, v1 ≠ v2 → 1 ≤ G.mult v1 v2) :
    (G.nbhd u).card ≤ d - 2 := by
  by_contra hgt; push Not at hgt
  by_cases hge : d ≤ (G.nbhd u).card
  · -- `insert u (G.nbhd u)` is a clique of size `≥ d + 1`!
    have hcl : ∀ x ∈ insert u (G.nbhd u), ∀ y ∈ insert u (G.nbhd u), x ≠ y → 1 ≤ G.mult x y := by
      intro x hx y hy hxy
      rw [𝒯                ] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact MGraph.mem_nbhd.mp hy
      · rw [G.symm]; exact MGraph.mem_nbhd.mp hx
      · exact hc5 x hx y hy hxy
    have hcard_cl : d + 1 ≤ (insert u (G.nbhd u)).card := by
      rw [𝒞                            (MGraph.not_mem_nbhd_self G u)]; omega
    exact hnot (immerses_of_clique (insert u (G.nbhd u)) hcard_cl hcl)
  · -- `|N(u)| = d - 1`: every `v ∈ N(u)` has `≤ 1` outside edge ⇒ use `contradiction_of_star_lift`!
    have hNu_card : (G.nbhd u).card = d - 1 := by have := hV.hd_ge; omega
    let Nu := G.nbhd u
    let Ncu := insert u Nu
    have hu_not : u ∉ Nu := MGraph.not_mem_nbhd_self G u
    have hNcu_card : Ncu.card = d := by
      dsimp only [Ncu]
      rw [𝒞                            hu_not]
      dsimp only [Nu]
      have := hV.hd_ge; omega
    have hout_le1 : ∀ v ∈ Nu, ∑ q ∈ 𝒜           \ Ncu, G.mult v q ≤ 1 := by
      intro v hv
      have hdeg := hc3 v hv
      rw [deg_split_set G Ncu v] at hdeg
      have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
      have hin_ge : d - 1 ≤ ∑ x ∈ Ncu, G.mult v x := by
        have hsub : insert u (Nu.erase v) ⊆ Ncu := by
          intro x hx; rw [𝒯                ] at hx ⊢
          rcases hx with rfl | hx; exact Or.inl rfl; exact Or.inr (𝓆                       hx)
        have h1 : ∑ x ∈ insert u (Nu.erase v), G.mult v x ≤ ∑ x ∈ Ncu, G.mult v x :=
          𝒿                           hsub
        have h2 : ∑ x ∈ insert u (Nu.erase v), G.mult v x ≥ (insert u (Nu.erase v)).card := by
          calc (insert u (Nu.erase v)).card = ∑ _x ∈ insert u (Nu.erase v), 1 := by simp
            _ ≤ ∑ x ∈ insert u (Nu.erase v), G.mult v x := by
                apply 𝒬                ; intro x hx
                rw [𝒯                ] at hx
                rcases hx with rfl | hx
                · rw [G.symm]; exact MGraph.mem_nbhd.mp hv
                · exact hc5 v hv x (𝓆                       hx) (𝒰.mp                hx).1.symm
        have hcard_in : (insert u (Nu.erase v)).card = d - 1 := by
          rw [𝒞                            (fun h => hu_not (𝓆                       h)),
            𝒳                        hv]
          dsimp only [Nu]; have := hV.hd_ge; omega
        omega
      omega
    have hsum_out : ∑ v ∈ Nu, ∑ q ∈ 𝒜           \ Ncu, G.mult v q ≤ d - 1 := by
      calc ∑ v ∈ Nu, ∑ q ∈ 𝒜           \ Ncu, G.mult v q
          ≤ ∑ _v ∈ Nu, 1 := 𝒬                 (fun v hv => hout_le1 v hv)
        _ = Nu.card := by simp
        _ = d - 1 := hNu_card
    -- Prove `r := |V \ Ncu| ≥ d - 1`, so `|V \ Nu| = r + 1 ≥ d`!
    let r := (𝒜           \ Ncu).card
    have hr_add : r + d = 𝒢            V := by
      dsimp only [r]; have := card_univ_sdiff Ncu; omega
    have hr_ge : d - 1 ≤ r := by
      by_contra hr_lt; push Not at hr_lt
      have hr_pos : 1 ≤ r := by omega
      have heach : ∀ q ∈ 𝒜           \ Ncu, d + 1 - r ≤ ∑ v ∈ Nu, G.mult v q := by
        intro q hq
        have hqu : q ≠ u := fun h => by simp [Ncu, h] at hq
        have hq_not_Nu : q ∉ Nu := fun h => by simp [Ncu, h] at hq
        have hmuq0 : G.mult q u = 0 := by
          rw [G.symm]; by_contra hne; exact hq_not_Nu (MGraph.mem_nbhd.mpr (𝒲                  hne))
        have hdegq := hV.hdeg q hqu
        rw [deg_split_set G Ncu q] at hdegq
        have hin_eq : ∑ x ∈ Ncu, G.mult q x = ∑ v ∈ Nu, G.mult v q := by
          dsimp only [Ncu]
          rw [𝒹                 hu_not, hmuq0, zero_add]
          exact 𝒩                rfl (fun v _ => G.symm q v)
        have hout_q : ∑ x ∈ 𝒜           \ Ncu, G.mult q x ≤ r - 1 := by
          have h1 := 𝒶                    (s := 𝒜           \ Ncu) (f := fun x => G.mult q x) hq
          rw [G.loopless q, zero_add] at h1
          rw [← h1]
          calc ∑ x ∈ (𝒜           \ Ncu).erase q, G.mult q x
              ≤ ∑ _x ∈ (𝒜           \ Ncu).erase q, 1 := by
                apply 𝒬                ; intro x hx
                have hxu : x ≠ u := fun h => by
                  have := 𝓆                       hx; simp [Ncu, h] at this
                exact hV.hsimp q x hqu hxu
            _ = ((𝒜           \ Ncu).erase q).card := by simp
            _ = r - 1 := by rw [𝒳                        hq]
        omega
      have htot_ge : r * (d + 1 - r) ≤ ∑ v ∈ Nu, ∑ q ∈ 𝒜           \ Ncu, G.mult v q := by
        rw [𝓰              ]
        calc r * (d + 1 - r) = ∑ _q ∈ 𝒜           \ Ncu, (d + 1 - r) := by simp [r]
          _ ≤ ∑ q ∈ 𝒜           \ Ncu, ∑ v ∈ Nu, G.mult v q := 𝒬                 heach
      have hquad : d ≤ r * (d + 1 - r) := by
        have h1 : 1 ≤ r := hr_pos
        have h2 : r ≤ d - 2 := by omega
        have h3 : (r - 1) * (d - r) ≥ 0 := 𝓚           _
        zify [show r ≤ d + 1 by omega, show 1 ≤ r by omega, show r ≤ d by omega] at h1 h2 ⊢
        nlinarith
      omega
    have hcard_rem : d ≤ 𝒢            {x : V // x ∉ Nu} := by
      have := card_subtype_notMem Nu; dsimp only [Nu] at this ⊢; have := hV.hd_ge; omega
    exact contradiction_of_star_lift hV ih hnot (by have := hV.hd_ge; omega)
      (fun v hv => le_trans (hout_le1 v hv) (MGraph.mem_nbhd.mp hv))
      (by dsimp only [Nu, Ncu] at hsum_out; have := hV.hd_ge; omega) hcard_rem

/-- **(8) `d = 6 ∧ |N(u)| = 3`.** (Applies Gadget 1 for `(5, 3)` and Gadget 2 for `(6, 4)`!) -/
private lemma claim8_d6_nbhd3 {V : Type} [Fintype V] {d : ℕ} {G : MGraph V} {u : V}
    (hV : Valid d G u) (ih : IHAt (𝒢            V + G.edgeSum) d)
    (hnot : ¬ MImmersesComplete G (d + 1)) (hc1 : d + 1 ≤ 𝒢            V)
    (hc3 : ∀ v ∈ G.nbhd u, G.deg v = d)
    (hc5 : ∀ v1 ∈ G.nbhd u, ∀ v2 ∈ G.nbhd u, v1 ≠ v2 → 1 ≤ G.mult v1 v2)
    (hc6 : 3 ≤ (G.nbhd u).card) (hc7 : (G.nbhd u).card ≤ d - 2) :
    d = 6 ∧ (G.nbhd u).card = 3 := by
  have hd56 : d = 5 ∨ d = 6 := by have := hV.hd_le; omega
  rcases hd56 with rfl | rfl
  · -- Case `d = 5, |N(u)| = 3`: contract `N[u]` (`K_4`) and apply **Gadget 1**!
    exfalso
    have hNu3 : (G.nbhd u).card = 3 := by omega
    obtain ⟨v1, v2, v3, hv12, hv13, hv23, hNu_eq⟩ := finset_card_eq_three hNu3
    have hu_not : u ∉ G.nbhd u := MGraph.not_mem_nbhd_self G u
    have hv1u : v1 ≠ u := fun h => hu_not (by rw [hNu_eq, h]; simp)
    have hv2u : v2 ≠ u := fun h => hu_not (by rw [hNu_eq, h]; simp)
    have hv3u : v3 ≠ u := fun h => hu_not (by rw [hNu_eq, h]; simp)
    let g : Fin 4 → V := ![u, v1, v2, v3]
    have hg_inj : 𝒷                  g := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
      all_goals first | exact absurd hab hv1u.symm | exact absurd hab hv2u.symm | exact absurd hab hv3u.symm
                      | exact absurd hab hv1u | exact absurd hab hv2u | exact absurd hab hv3u
                      | exact absurd hab hv12 | exact absurd hab hv13 | exact absurd hab hv23
                      | exact absurd hab.symm hv12 | exact absurd hab.symm hv13 | exact absurd hab.symm hv23
    let X : Finset V := insert u (G.nbhd u)
    have hX_eq : X = 𝒜.image           g := by
      ext z; simp only [X, hNu_eq, 𝒯                , 𝒪                   , 𝒵               , 𝒦              , true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g]
    have hX_card : X.card = 4 := by dsimp only [X]; rw [𝒞                            hu_not, hNu3]
    have hH_sub : ∀ a b : Fin 4, g1Adj a b = true → 1 ≤ G.mult (g a) (g b) := by
      intro a b hab
      have hne : a ≠ b := by simpa [g1Adj] using hab
      have hv1m : v1 ∈ G.nbhd u := by rw [hNu_eq]; simp
      have hv2m : v2 ∈ G.nbhd u := by rw [hNu_eq]; simp
      have hv3m : v3 ∈ G.nbhd u := by rw [hNu_eq]; simp
      fin_cases a <;> fin_cases b <;> simp [g] at hne ⊢
      · exact MGraph.mem_nbhd.mp hv1m
      · exact MGraph.mem_nbhd.mp hv2m
      · exact MGraph.mem_nbhd.mp hv3m
      · rw [G.symm]; exact MGraph.mem_nbhd.mp hv1m
      · exact hc5 v1 hv1m v2 hv2m hv12
      · exact hc5 v1 hv1m v3 hv3m hv13
      · rw [G.symm]; exact MGraph.mem_nbhd.mp hv2m
      · exact hc5 v2 hv2m v1 hv1m hv12.symm
      · exact hc5 v2 hv2m v3 hv3m hv23
      · rw [G.symm]; exact MGraph.mem_nbhd.mp hv3m
      · exact hc5 v3 hv3m v1 hv1m hv13.symm
      · exact hc5 v3 hv3m v2 hv2m hv23.symm
    have hcap_out : ∀ a : Fin 4, ∑ q ∈ 𝒜           \ X, G.mult (g a) q ≤ g1Cap a := by
      intro a
      by_cases ha0 : a = 0
      · subst ha0
        have hz : ∑ q ∈ 𝒜           \ X, G.mult u q = 0 := by
          apply 𝓓                 ; intro q hq
          by_contra hne
          have : q ∈ X := 𝓅                        (MGraph.mem_nbhd.mpr (𝒲                  hne))
          simp [this] at hq
        simpa [g, g1Cap] using hz
      · have hvm : g a ∈ G.nbhd u := by fin_cases a <;> simp [g, hNu_eq] at ha0 ⊢
        have hdeg := hc3 (g a) hvm
        rw [deg_split_set G X (g a)] at hdeg
        have hin3 : 3 ≤ ∑ x ∈ X, G.mult (g a) x := by
          rw [hX_eq, 𝓃                (fun x _ y _ h => hg_inj h)]
          calc 3 = (𝒜.erase           a).card := by simp
            _ = ∑ _x ∈ 𝒜.erase           a, 1 := by simp
            _ ≤ ∑ x ∈ 𝒜.erase           a, G.mult (g a) (g x) := by
                apply 𝒬                ; intro x hx
                exact hH_sub a x (by simp [g1Adj, (𝒰.mp                hx).1.symm])
            _ ≤ ∑ x ∈ 𝒜          , G.mult (g a) (g x) := 𝒿                           (𝓶                   _ _)
        have hcap2 : g1Cap a = 2 := by fin_cases a <;> simp [g1Cap] at ha0 ⊢
        omega
    have hdeg_none : (G.contract X).deg none ≤ 6 := by
      rw [MGraph.contract_deg_none]
      have hrew : ∑ p ∈ X, ∑ q ∈ 𝒜           \ X, G.mult p q =
          ∑ a : Fin 4, ∑ q ∈ 𝒜           \ X, G.mult (g a) q := by
        let f : V → ℕ := fun p => ∑ q ∈ 𝒜           \ X, G.mult p q
        change ∑ p ∈ X, f p = ∑ a : Fin 4, f (g a)
        rw [hX_eq, 𝓃                (fun a _ b _ h => hg_inj h)]
      rw [hrew]
      calc ∑ a : Fin 4, ∑ q ∈ 𝒜           \ X, G.mult (g a) q
          ≤ ∑ a : Fin 4, g1Cap a := 𝒬                 (fun a _ => hcap_out a)
        _ = 6 := g1Cap_sum
    -- Cardinality check: `r = |V \ X| ≥ 4`!
    let r := (𝒜           \ X).card
    have hr_add : r + 4 = 𝒢            V := by
      dsimp only [r]; have := card_univ_sdiff X; omega
    have hr_ge4 : 4 ≤ r := by
      by_contra hr_lt; push Not at hr_lt
      have hr_pos : 2 ≤ r := by omega
      have heach : ∀ q ∈ 𝒜           \ X, 6 - r ≤ ∑ v ∈ G.nbhd u, G.mult v q := by
        intro q hq
        have hqu : q ≠ u := fun h => by simp [X, h] at hq
        have hq_not_Nu : q ∉ G.nbhd u := fun h => by simp [X, h] at hq
        have hmuq0 : G.mult q u = 0 := by
          rw [G.symm]; by_contra hne; exact hq_not_Nu (MGraph.mem_nbhd.mpr (𝒲                  hne))
        have hdegq := hV.hdeg q hqu
        rw [deg_split_set G X q] at hdegq
        have hin_eq : ∑ x ∈ X, G.mult q x = ∑ v ∈ G.nbhd u, G.mult v q := by
          dsimp only [X]; rw [𝒹                 hu_not, hmuq0, zero_add]
          exact 𝒩                rfl (fun v _ => G.symm q v)
        have hout_q : ∑ x ∈ 𝒜           \ X, G.mult q x ≤ r - 1 := by
          have h1 := 𝒶                    (s := 𝒜           \ X) (f := fun x => G.mult q x) hq
          rw [G.loopless q, zero_add] at h1; rw [← h1]
          calc ∑ x ∈ (𝒜           \ X).erase q, G.mult q x
              ≤ ∑ _x ∈ (𝒜           \ X).erase q, 1 := 𝒬                 (fun x hx =>
                hV.hsimp q x hqu (fun h => by have := 𝓆                       hx; simp [X, h] at this))
            _ = r - 1 := by simp [𝒳                        hq, r]
        omega
      have htot : r * (6 - r) ≤ (G.contract X).deg none := by
        rw [MGraph.contract_deg_none]
        have h1 : ∑ p ∈ X, ∑ q ∈ 𝒜           \ X, G.mult p q =
            ∑ q ∈ 𝒜           \ X, ∑ v ∈ G.nbhd u, G.mult v q := by
          rw [𝓰              ]; apply 𝒩                rfl; intro q hq
          dsimp only [X]; rw [𝒹                 hu_not]
          have : G.mult u q = 0 := by
            by_contra hne; have : q ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hne)
            simp [X, this] at hq
          omega
        rw [h1]
        calc r * (6 - r) = ∑ _q ∈ 𝒜           \ X, (6 - r) := by simp [r]
          _ ≤ ∑ q ∈ 𝒜           \ X, ∑ v ∈ G.nbhd u, G.mult v q := 𝒬                 heach
      have : r = 2 ∨ r = 3 := by omega
      rcases this with hr2 | hr3
      · rw [hr2] at htot; omega
      · rw [hr3] at htot; omega
    have hcard_out : 5 ≤ 𝒢            {q : V // q ∉ X} + 1 := by
      have := card_subtype_notMem X; omega
    obtain ⟨hval', hsm'⟩ := contract_valid_and_smaller hV X (𝓊                      u _) (by omega)
      (by omega) hcard_out
    have himm' := ih _ (G.contract X) none hsm' hval'
    exact hnot (gadget_replacement_lemma (by omega) G g hg_inj X hX_eq g1Adj g1Adj_symm hH_sub g1Cap hcap_out gadget1_routable himm')
  · -- Case `d = 6`: either `|N(u)| = 3` (done!) or `|N(u)| = 4` (contract `K_5`, apply **Gadget 2**!)
    by_cases hNu3 : (G.nbhd u).card = 3
    · exact ⟨rfl, hNu3⟩
    · exfalso
      have hNu4 : (G.nbhd u).card = 4 := by omega
      obtain ⟨v1, v2, v3, v4, hv12, hv13, hv14, hv23, hv24, hv34, hNu_eq⟩ := finset_card_eq_four hNu4
      have hu_not : u ∉ G.nbhd u := MGraph.not_mem_nbhd_self G u
      have hv1u : v1 ≠ u := fun h => hu_not (by rw [hNu_eq, h]; simp)
      have hv2u : v2 ≠ u := fun h => hu_not (by rw [hNu_eq, h]; simp)
      have hv3u : v3 ≠ u := fun h => hu_not (by rw [hNu_eq, h]; simp)
      have hv4u : v4 ≠ u := fun h => hu_not (by rw [hNu_eq, h]; simp)
      let g : Fin 5 → V := ![u, v1, v2, v3, v4]
      have hg_inj : 𝒷                  g := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
        all_goals first | exact absurd hab hv1u.symm | exact absurd hab hv2u.symm
                        | exact absurd hab hv3u.symm | exact absurd hab hv4u.symm
                        | exact absurd hab hv1u | exact absurd hab hv2u
                        | exact absurd hab hv3u | exact absurd hab hv4u
                        | exact absurd hab hv12 | exact absurd hab hv13 | exact absurd hab hv14
                        | exact absurd hab hv23 | exact absurd hab hv24 | exact absurd hab hv34
                        | exact absurd hab.symm hv12 | exact absurd hab.symm hv13 | exact absurd hab.symm hv14
                        | exact absurd hab.symm hv23 | exact absurd hab.symm hv24 | exact absurd hab.symm hv34
      let X : Finset V := insert u (G.nbhd u)
      have hX_eq : X = 𝒜.image           g := by
        ext z; simp only [X, hNu_eq, 𝒯                , 𝒪                   , 𝒵               , 𝒦              , true_and]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g]
      have hX_card : X.card = 5 := by dsimp only [X]; rw [𝒞                            hu_not, hNu4]
      have hH_sub : ∀ a b : Fin 5, g2Adj a b = true → 1 ≤ G.mult (g a) (g b) := by
        intro a b hab
        have hne : a ≠ b := by simpa [g2Adj] using hab
        have hv1m : v1 ∈ G.nbhd u := by rw [hNu_eq]; simp
        have hv2m : v2 ∈ G.nbhd u := by rw [hNu_eq]; simp
        have hv3m : v3 ∈ G.nbhd u := by rw [hNu_eq]; simp
        have hv4m : v4 ∈ G.nbhd u := by rw [hNu_eq]; simp
        fin_cases a <;> fin_cases b <;> simp [g] at hne ⊢
        · exact MGraph.mem_nbhd.mp hv1m
        · exact MGraph.mem_nbhd.mp hv2m
        · exact MGraph.mem_nbhd.mp hv3m
        · exact MGraph.mem_nbhd.mp hv4m
        · rw [G.symm]; exact MGraph.mem_nbhd.mp hv1m
        · exact hc5 v1 hv1m v2 hv2m hv12
        · exact hc5 v1 hv1m v3 hv3m hv13
        · exact hc5 v1 hv1m v4 hv4m hv14
        · rw [G.symm]; exact MGraph.mem_nbhd.mp hv2m
        · exact hc5 v2 hv2m v1 hv1m hv12.symm
        · exact hc5 v2 hv2m v3 hv3m hv23
        · exact hc5 v2 hv2m v4 hv4m hv24
        · rw [G.symm]; exact MGraph.mem_nbhd.mp hv3m
        · exact hc5 v3 hv3m v1 hv1m hv13.symm
        · exact hc5 v3 hv3m v2 hv2m hv23.symm
        · exact hc5 v3 hv3m v4 hv4m hv34
        · rw [G.symm]; exact MGraph.mem_nbhd.mp hv4m
        · exact hc5 v4 hv4m v1 hv1m hv14.symm
        · exact hc5 v4 hv4m v2 hv2m hv24.symm
        · exact hc5 v4 hv4m v3 hv3m hv34.symm
      have hcap_out : ∀ a : Fin 5, ∑ q ∈ 𝒜           \ X, G.mult (g a) q ≤ g2Cap a := by
        intro a
        by_cases ha0 : a = 0
        · subst ha0
          have hz : ∑ q ∈ 𝒜           \ X, G.mult u q = 0 := by
            apply 𝓓                 ; intro q hq
            by_contra hne
            have : q ∈ X := 𝓅                        (MGraph.mem_nbhd.mpr (𝒲                  hne))
            simp [this] at hq
          simpa [g, g2Cap] using hz
        · have hvm : g a ∈ G.nbhd u := by fin_cases a <;> simp [g, hNu_eq] at ha0 ⊢
          have hdeg := hc3 (g a) hvm
          rw [deg_split_set G X (g a)] at hdeg
          have hin4 : 4 ≤ ∑ x ∈ X, G.mult (g a) x := by
            rw [hX_eq, 𝓃                (fun x _ y _ h => hg_inj h)]
            calc 4 = (𝒜.erase           a).card := by simp
              _ = ∑ _x ∈ 𝒜.erase           a, 1 := by simp
              _ ≤ ∑ x ∈ 𝒜.erase           a, G.mult (g a) (g x) := by
                  apply 𝒬                ; intro x hx
                  exact hH_sub a x (by simp [g2Adj, (𝒰.mp                hx).1.symm])
              _ ≤ ∑ x ∈ 𝒜          , G.mult (g a) (g x) := 𝒿                           (𝓶                   _ _)
          have hcap2 : g2Cap a = 2 := by fin_cases a <;> simp [g2Cap] at ha0 ⊢
          omega
      have hdeg_none : (G.contract X).deg none ≤ 8 := by
        rw [MGraph.contract_deg_none]
        have hrew : ∑ p ∈ X, ∑ q ∈ 𝒜           \ X, G.mult p q =
            ∑ a : Fin 5, ∑ q ∈ 𝒜           \ X, G.mult (g a) q := by
          let f : V → ℕ := fun p => ∑ q ∈ 𝒜           \ X, G.mult p q
          change ∑ p ∈ X, f p = ∑ a : Fin 5, f (g a)
          rw [hX_eq, 𝓃                (fun a _ b _ h => hg_inj h)]
        rw [hrew]
        calc ∑ a : Fin 5, ∑ q ∈ 𝒜           \ X, G.mult (g a) q
            ≤ ∑ a : Fin 5, g2Cap a := 𝒬                 (fun a _ => hcap_out a)
          _ = 8 := g2Cap_sum
      let r := (𝒜           \ X).card
      have hr_add : r + 5 = 𝒢            V := by
        dsimp only [r]; have := card_univ_sdiff X; omega
      have hr_ge5 : 5 ≤ r := by
        by_contra hr_lt; push Not at hr_lt
        have hr_pos : 2 ≤ r := by omega
        have heach : ∀ q ∈ 𝒜           \ X, 7 - r ≤ ∑ v ∈ G.nbhd u, G.mult v q := by
          intro q hq
          have hqu : q ≠ u := fun h => by simp [X, h] at hq
          have hq_not_Nu : q ∉ G.nbhd u := fun h => by simp [X, h] at hq
          have hmuq0 : G.mult q u = 0 := by
            rw [G.symm]; by_contra hne; exact hq_not_Nu (MGraph.mem_nbhd.mpr (𝒲                  hne))
          have hdegq := hV.hdeg q hqu
          rw [deg_split_set G X q] at hdegq
          have hin_eq : ∑ x ∈ X, G.mult q x = ∑ v ∈ G.nbhd u, G.mult v q := by
            dsimp only [X]; rw [𝒹                 hu_not, hmuq0, zero_add]
            exact 𝒩                rfl (fun v _ => G.symm q v)
          have hout_q : ∑ x ∈ 𝒜           \ X, G.mult q x ≤ r - 1 := by
            have h1 := 𝒶                    (s := 𝒜           \ X) (f := fun x => G.mult q x) hq
            rw [G.loopless q, zero_add] at h1; rw [← h1]
            calc ∑ x ∈ (𝒜           \ X).erase q, G.mult q x
                ≤ ∑ _x ∈ (𝒜           \ X).erase q, 1 := 𝒬                 (fun x hx =>
                  hV.hsimp q x hqu (fun h => by have := 𝓆                       hx; simp [X, h] at this))
              _ = r - 1 := by simp [𝒳                        hq, r]
          omega
        have htot : r * (7 - r) ≤ (G.contract X).deg none := by
          rw [MGraph.contract_deg_none]
          have h1 : ∑ p ∈ X, ∑ q ∈ 𝒜           \ X, G.mult p q =
              ∑ q ∈ 𝒜           \ X, ∑ v ∈ G.nbhd u, G.mult v q := by
            rw [𝓰              ]; apply 𝒩                rfl; intro q hq
            dsimp only [X]; rw [𝒹                 hu_not]
            have : G.mult u q = 0 := by
              by_contra hne; have : q ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hne)
              simp [X, this] at hq
            omega
          rw [h1]
          calc r * (7 - r) = ∑ _q ∈ 𝒜           \ X, (7 - r) := by simp [r]
            _ ≤ ∑ q ∈ 𝒜           \ X, ∑ v ∈ G.nbhd u, G.mult v q := 𝒬                 heach
        have : r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases this with hr2 | hr3 | hr4
        · rw [hr2] at htot; omega
        · rw [hr3] at htot; omega
        · rw [hr4] at htot; omega
      have hcard_out : 6 ≤ 𝒢            {q : V // q ∉ X} + 1 := by
        have := card_subtype_notMem X; omega
      obtain ⟨hval', hsm'⟩ := contract_valid_and_smaller hV X (𝓊                      u _) (by omega)
        (by omega) hcard_out
      have himm' := ih _ (G.contract X) none hsm' hval'
      exact hnot (gadget_replacement_lemma (by omega) G g hg_inj X hX_eq g2Adj g2Adj_symm hH_sub g2Cap hcap_out gadget2_routable himm')

/-! ### Helpers & Claims (9)–(12) and Final Contradiction (`d = 6, |N(u)| = 3`) -/

private lemma sym2_ne_of_not_mem_left {V : Type} {x y a b : V} (h1 : x ≠ a) (h2 : x ≠ b) :
    s(x, y) ≠ s(a, b) := by
  rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

private lemma sym2_ne_of_not_mem_right {V : Type} {x y a b : V} (h1 : y ≠ a) (h2 : y ≠ b) :
    s(x, y) ≠ s(a, b) := by
  rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => h2, fun _ => h1⟩

private lemma lift_mult_le_of_ne_ab {V : Type} (G : MGraph V) {v a b x y : V}
    (hne : s(x, y) ≠ s(a, b)) : (G.lift v a b).mult x y ≤ G.mult x y := by
  dsimp only [MGraph.lift]
  split_ifs <;> omega

private lemma mult_eq_one_and_zero_of_deg_eq_card {V : Type} [Fintype V] (G : MGraph V) (v : V)
    (S : Finset V) (hsub : ∀ x ∈ S, 1 ≤ G.mult v x) (hdeg : G.deg v = S.card) :
    (∀ x ∈ S, G.mult v x = 1) ∧ (∀ x, x ∉ S → G.mult v x = 0) := by
  have hsplit := deg_split_set G S v
  have hS_ge : S.card ≤ ∑ x ∈ S, G.mult v x := by
    calc S.card = ∑ _x ∈ S, 1 := by simp
      _ ≤ ∑ x ∈ S, G.mult v x := 𝒬                 hsub
  have hS_eq : ∑ x ∈ S, G.mult v x = S.card := by omega
  have hout_zero : ∑ q ∈ 𝒜           \ S, G.mult v q = 0 := by omega
  constructor
  · intro x hx
    have h1 := 𝒶                    (s := S) (f := fun y => G.mult v y) hx
    have hrest : (S.erase x).card ≤ ∑ y ∈ S.erase x, G.mult v y := by
      calc (S.erase x).card = ∑ _y ∈ S.erase x, 1 := by simp
        _ ≤ ∑ y ∈ S.erase x, G.mult v y :=
            𝒬                 (fun y hy => hsub y (𝓆                       hy))
    have hcx : (S.erase x).card + 1 = S.card := by
      rw [𝒳                        hx]; have := 𝓐.mpr               ⟨x, hx⟩; omega
    have hmx := hsub x hx
    omega
  · intro x hx
    have hmem : x ∈ 𝒜           \ S := by simp [hx]
    have hle := 𝓨                    (f := fun q => G.mult v q) (fun _ _ => 𝓚           _) hmem
    omega

private lemma induceSub_deg_add_sum {V : Type} [Fintype V] (G : MGraph V) (S : Finset V)
    (x : {v : V // v ∉ S}) :
    (G.induceSub (fun v => v ∉ S)).deg x + ∑ y ∈ S, G.mult x.1 y = G.deg x.1 := by
  unfold MGraph.deg MGraph.induceSub
  dsimp only
  have h1 : ∑ y : {v : V // v ∉ S}, G.mult x.1 y.1 = ∑ y ∈ 𝒜           \ S, G.mult x.1 y :=
    (𝓒                  (𝒜           \ S) (by intro y; simp) (fun y => G.mult x.1 y)).symm
  rw [h1]
  have h2 := deg_split_set G S x.1
  unfold MGraph.deg at h2
  omega

private lemma mult_zero_of_deg_zero {V : Type} [Fintype V] (G : MGraph V) {v : V}
    (h0 : G.deg v = 0) (x : V) : G.mult x v = 0 := by
  rw [G.symm]
  have hle : G.mult v x ≤ G.deg v := 𝓨                    (fun _ _ => 𝓚           _) (𝒦               x)
  omega

/-- **(9) Cannot have a unique parallel class at `u` when `d = 6, |N(u)| = 3`.** -/
private lemma claim9_no_unique_par {V : Type} [Fintype V] {G : MGraph V} {u v1 v2 v3 : V}
    (hV : Valid 6 G u) (ih : IHAt (𝒢            V + G.edgeSum) 6)
    (hnot : ¬ MImmersesComplete G 7) (hc1 : 7 ≤ 𝒢            V)
    (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
    (hNu : G.nbhd u = {v1, v2, v3})
    (hm2 : G.mult u v2 = 1) (hm3 : G.mult u v3 = 1) :
    G.mult u v1 = 1 := by
  have hu_not : u ∉ G.nbhd u := MGraph.not_mem_nbhd_self G u
  have hv1m : v1 ∈ G.nbhd u := by rw [hNu]; simp
  have hv2m : v2 ∈ G.nbhd u := by rw [hNu]; simp
  have hv3m : v3 ∈ G.nbhd u := by rw [hNu]; simp
  have hv1u : v1 ≠ u := fun h => hu_not (h ▸ hv1m)
  have hv2u : v2 ≠ u := fun h => hu_not (h ▸ hv2m)
  have hv3u : v3 ≠ u := fun h => hu_not (h ▸ hv3m)
  have hm1_pos : 1 ≤ G.mult u v1 := MGraph.mem_nbhd.mp hv1m
  by_contra hne1
  have hm1_ge2 : 2 ≤ G.mult u v1 := by omega
  have hm1_v1u : 1 ≤ G.mult v1 u := by rw [G.symm]; omega
  let G1 := G.lift u v1 v2
  have h1_v1u : 1 ≤ G1.mult v1 u := by
    dsimp only [G1]; rw [MGraph.lift_mult_av G hv1u, G.symm]; omega
  have h1_uv3 : 1 ≤ G1.mult u v3 := by
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hv13.symm hv3u)
      (sym2_ne_of_not_mem_right hv3u hv23.symm) (sym2_ne_of_not_mem_left hv1u.symm hv2u.symm)]
    omega
  let G2 := G1.lift u v1 v3
  let V' := {x : V // x ≠ u}
  let G' := G2.induceSub (fun x => x ≠ u)
  let u' : V' := ⟨v1, hv1u⟩
  have h2_uv2 : G2.mult u v2 = 0 := by
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hv12.symm hv2u)
      (sym2_ne_of_not_mem_right hv2u hv23) (sym2_ne_of_not_mem_left hv1u.symm hv3u.symm)]
    dsimp only [G1]; rw [MGraph.lift_mult_vb G hv2u.symm hv12]; omega
  have h2_uv3 : G2.mult u v3 = 0 := by
    dsimp only [G2]; rw [MGraph.lift_mult_vb G1 hv3u.symm hv13]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hv13.symm hv3u)
      (sym2_ne_of_not_mem_right hv3u hv23.symm) (sym2_ne_of_not_mem_left hv1u.symm hv2u.symm)]
    omega
  have hvalid' : Valid 6 G' u' := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · have := card_subtype_ne u; omega
    · intro x hx
      have hxv1 : x.1 ≠ v1 := fun h => hx (Subtype.ext h)
      have hdeg_eq : G'.deg x = G2.deg x.1 := by
        apply induceSub_deg_eq_of_zero G2 (fun y => y ≠ u) x
        intro y hy; push Not at hy; subst y
        rw [G2.symm]
        by_cases h2 : x.1 = v2
        · rw [h2]; exact h2_uv2
        · by_cases h3 : x.1 = v3
          · rw [h3]; exact h2_uv3
          · dsimp only [G2]
            rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hxv1 x.2)
              (sym2_ne_of_not_mem_right x.2 h3) (sym2_ne_of_not_mem_left hv1u.symm hv3u.symm)]
            dsimp only [G1]
            rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hxv1 x.2)
              (sym2_ne_of_not_mem_right x.2 h2) (sym2_ne_of_not_mem_left hv1u.symm hv2u.symm)]
            by_contra hpos
            have : x.1 ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hpos)
            rw [hNu] at this; simp [hxv1, h2, h3] at this
      rw [hdeg_eq]
      dsimp only [G2]
      rw [MGraph.lift_deg G1 hv1u hv3u.symm hv13 h1_v1u h1_uv3 x.1, if_neg x.2]
      dsimp only [G1]
      rw [MGraph.lift_deg G hv1u hv2u.symm hv12 hm1_v1u (by omega) x.1, if_neg x.2]
      exact hV.hdeg x.1 x.2
    · intro x y hx hy
      have hxv1 : x.1 ≠ v1 := fun h => hx (Subtype.ext h)
      have hyv1 : y.1 ≠ v1 := fun h => hy (Subtype.ext h)
      change G2.mult x.1 y.1 ≤ 1
      have hle2 : G2.mult x.1 y.1 ≤ G1.mult x.1 y.1 :=
        lift_mult_le_of_ne_ab G1 (by rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hxv1, fun _ => hyv1⟩)
      have hle1 : G1.mult x.1 y.1 ≤ G.mult x.1 y.1 :=
        lift_mult_le_of_ne_ab G (by rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h hxv1, fun _ => hyv1⟩)
      have := hV.hsimp x.1 y.1 x.2 y.2
      omega
    · have hsub : G'.parClasses u' ⊆ {⟨v2, hv2u⟩, ⟨v3, hv3u⟩} := by
        intro x hx
        have hge2 : 2 ≤ G'.mult u' x := MGraph.mem_parClasses.mp hx
        change 2 ≤ G2.mult v1 x.1 at hge2
        simp only [𝒯                , 𝒪                   ]
        by_contra hnot23; push Not at hnot23
        have hxv2 : x.1 ≠ v2 := fun h => hnot23.1 (Subtype.ext h)
        have hxv3 : x.1 ≠ v3 := fun h => hnot23.2 (Subtype.ext h)
        have hle2 : G2.mult v1 x.1 ≤ G1.mult v1 x.1 :=
          lift_mult_le_of_ne_ab G1 (by rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hxv3, fun h => absurd h hv13⟩)
        have hle1 : G1.mult v1 x.1 ≤ G.mult v1 x.1 :=
          lift_mult_le_of_ne_ab G (by rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => hxv2, fun h => absurd h hv12⟩)
        have := hV.hsimp v1 x.1 hv1u x.2
        omega
      have hcard2 : (G'.parClasses u').card ≤ 2 := le_trans (𝒴                   hsub) (𝔊                 )
      omega
  have hsm : 𝒢            V' + G'.edgeSum < 𝒢            V + G.edgeSum := by
    dsimp only [V', G']
    have h1 := card_subtype_ne u
    have h2 := MGraph.induceSub_edgeSum_le G2 (fun x => x ≠ u)
    have h3 : G2.edgeSum + 2 = G1.edgeSum := MGraph.lift_edgeSum G1 hv1u hv3u.symm hv13 h1_v1u h1_uv3
    have h4 : G1.edgeSum + 2 = G.edgeSum := MGraph.lift_edgeSum G hv1u hv2u.symm hv12 hm1_v1u (by omega)
    omega
  have himm' := ih V' G' u' hsm hvalid'
  have himm2 : MImmersesComplete G2 7 :=
    immerses_of_subgraph Subtype.val Subtype.val_injective (fun _ _ => le_rfl) himm'
  have himm1 : MImmersesComplete G1 7 :=
    immerses_of_lift hv1u hv3u.symm hv13 h1_v1u h1_uv3 himm2
  exact hnot (immerses_of_lift hv1u hv2u.symm hv12 hm1_v1u (by omega) himm1)

/-- **(10) No bad common-neighbor pair `w1, w2 ∈ (⋂ N(v_i)) \ {u}` with `w1 ~ w2` or `deg w1 = deg w2 = 6`.**
Contracts `X = {u, v1, v2, v3, w1, w2}` and applies **Gadget 3**! -/
private lemma claim10_no_bad_pair {V : Type} [Fintype V] {G : MGraph V} {u v1 v2 v3 w1 w2 : V}
    (hV : Valid 6 G u) (ih : IHAt (𝒢            V + G.edgeSum) 6)
    (hnot : ¬ MImmersesComplete G 7) (hc1 : 7 ≤ 𝒢            V)
    (hc3 : ∀ v ∈ G.nbhd u, G.deg v = 6) (hc4 : ∀ v, v ≠ u → G.deg v ≤ 7)
    (hc5 : ∀ a ∈ G.nbhd u, ∀ b ∈ G.nbhd u, a ≠ b → 1 ≤ G.mult a b)
    (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
    (hNu : G.nbhd u = {v1, v2, v3})
    (hw12 : w1 ≠ w2) (hw1u : w1 ≠ u) (hw2u : w2 ≠ u)
    (hw1_1 : 1 ≤ G.mult v1 w1) (hw1_2 : 1 ≤ G.mult v2 w1) (hw1_3 : 1 ≤ G.mult v3 w1)
    (hw2_1 : 1 ≤ G.mult v1 w2) (hw2_2 : 1 ≤ G.mult v2 w2) (hw2_3 : 1 ≤ G.mult v3 w2)
    (hbad : 1 ≤ G.mult w1 w2 ∨ (G.deg w1 = 6 ∧ G.deg w2 = 6)) :
    False := by
  have hu_not : u ∉ G.nbhd u := MGraph.not_mem_nbhd_self G u
  have hv1m : v1 ∈ G.nbhd u := by rw [hNu]; simp
  have hv2m : v2 ∈ G.nbhd u := by rw [hNu]; simp
  have hv3m : v3 ∈ G.nbhd u := by rw [hNu]; simp
  have hv1u : v1 ≠ u := fun h => hu_not (h ▸ hv1m)
  have hv2u : v2 ≠ u := fun h => hu_not (h ▸ hv2m)
  have hv3u : v3 ≠ u := fun h => hu_not (h ▸ hv3m)
  have hw1v1 : w1 ≠ v1 := fun h => by rw [h, G.loopless] at hw1_1; omega
  have hw1v2 : w1 ≠ v2 := fun h => by rw [h, G.loopless] at hw1_2; omega
  have hw1v3 : w1 ≠ v3 := fun h => by rw [h, G.loopless] at hw1_3; omega
  have hw2v1 : w2 ≠ v1 := fun h => by rw [h, G.loopless] at hw2_1; omega
  have hw2v2 : w2 ≠ v2 := fun h => by rw [h, G.loopless] at hw2_2; omega
  have hw2v3 : w2 ≠ v3 := fun h => by rw [h, G.loopless] at hw2_3; omega
  let g : Fin 6 → V := ![u, v1, v2, v3, w1, w2]
  have hg_inj : 𝒷                  g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
    all_goals first | exact absurd hab hv1u.symm | exact absurd hab hv2u.symm | exact absurd hab hv3u.symm
                    | exact absurd hab hw1u.symm | exact absurd hab hw2u.symm
                    | exact absurd hab hv1u | exact absurd hab hv2u | exact absurd hab hv3u
                    | exact absurd hab hw1u | exact absurd hab hw2u
                    | exact absurd hab hv12 | exact absurd hab hv13 | exact absurd hab hv23
                    | exact absurd hab.symm hv12 | exact absurd hab.symm hv13 | exact absurd hab.symm hv23
                    | exact absurd hab hw1v1.symm | exact absurd hab hw1v2.symm | exact absurd hab hw1v3.symm
                    | exact absurd hab hw2v1.symm | exact absurd hab hw2v2.symm | exact absurd hab hw2v3.symm
                    | exact absurd hab hw1v1 | exact absurd hab hw1v2 | exact absurd hab hw1v3
                    | exact absurd hab hw2v1 | exact absurd hab hw2v2 | exact absurd hab hw2v3
                    | exact absurd hab hw12 | exact absurd hab.symm hw12
  let X : Finset V := 𝒜.image           g
  have hX_card : X.card = 6 := by
    dsimp only [X]; rw [𝕖                              _ hg_inj, 𝓦               , 𝔑               ]
  have huX : u ∈ X := 𝒵.mpr                ⟨0, 𝒦               0, rfl⟩
  have hH_sub : ∀ a b : Fin 6, g3Adj a b = true → 1 ≤ G.mult (g a) (g b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [g3Adj, g] at hab ⊢
    · exact MGraph.mem_nbhd.mp hv1m
    · exact MGraph.mem_nbhd.mp hv2m
    · exact MGraph.mem_nbhd.mp hv3m
    · rw [G.symm]; exact MGraph.mem_nbhd.mp hv1m
    · exact hc5 v1 hv1m v2 hv2m hv12
    · exact hc5 v1 hv1m v3 hv3m hv13
    · exact hw1_1
    · exact hw2_1
    · rw [G.symm]; exact MGraph.mem_nbhd.mp hv2m
    · exact hc5 v2 hv2m v1 hv1m hv12.symm
    · exact hc5 v2 hv2m v3 hv3m hv23
    · exact hw1_2
    · exact hw2_2
    · rw [G.symm]; exact MGraph.mem_nbhd.mp hv3m
    · exact hc5 v3 hv3m v1 hv1m hv13.symm
    · exact hc5 v3 hv3m v2 hv2m hv23.symm
    · exact hw1_3
    · exact hw2_3
    · rw [G.symm]; exact hw1_1
    · rw [G.symm]; exact hw1_2
    · rw [G.symm]; exact hw1_3
    · rw [G.symm]; exact hw2_1
    · rw [G.symm]; exact hw2_2
    · rw [G.symm]; exact hw2_3
  have hcap_out : ∀ a : Fin 6, ∑ q ∈ 𝒜           \ X, G.mult (g a) q ≤ g3Cap a := by
    intro a
    have hsumX : ∀ y : V, ∑ x ∈ X, G.mult y x = ∑ b : Fin 6, G.mult y (g b) := fun y => by
      dsimp only [X]; exact 𝓃                (fun x _ z _ h => hg_inj h)
    fin_cases a
    · -- `u`: 0 edges outside `X`
      have hz : ∑ q ∈ 𝒜           \ X, G.mult u q = 0 := by
        apply 𝓓                 ; intro q hq
        by_contra hne
        have hqm : q ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hne)
        have hqX : q ∈ X := by
          rw [hNu] at hqm
          simp only [𝒯                , 𝒪                   ] at hqm
          rcases hqm with rfl | rfl | rfl
          · exact 𝒵.mpr                ⟨1, 𝒦               _, rfl⟩
          · exact 𝒵.mpr                ⟨2, 𝒦               _, rfl⟩
          · exact 𝒵.mpr                ⟨3, 𝒦               _, rfl⟩
        simp [hqX] at hq
      simpa [g, g3Cap] using hz
    · -- `v1`: deg 6, 5 neighbors in `X` ⇒ ≤ 1 out
      have hdeg := hc3 v1 hv1m
      rw [deg_split_set G X v1, hsumX v1] at hdeg
      have hin5 : 5 ≤ ∑ b : Fin 6, G.mult v1 (g b) := by
        rw [Fin.sum_univ_six]; simp only [g, Fin.isValue, 𝓘                   , 𝓠                  , 𝓬              ]
        have := MGraph.mem_nbhd.mp hv1m; rw [G.symm] at this
        have := hc5 v1 hv1m v2 hv2m hv12; have := hc5 v1 hv1m v3 hv3m hv13; omega
      simpa [g, g3Cap] using (show ∑ q ∈ 𝒜           \ X, G.mult v1 q ≤ 1 by omega)
    · -- `v2`: deg 6, 5 neighbors in `X` ⇒ ≤ 1 out
      have hdeg := hc3 v2 hv2m
      rw [deg_split_set G X v2, hsumX v2] at hdeg
      have hin5 : 5 ≤ ∑ b : Fin 6, G.mult v2 (g b) := by
        rw [Fin.sum_univ_six]; simp only [g, Fin.isValue, 𝓘                   , 𝓠                  , 𝓬              ]
        have := MGraph.mem_nbhd.mp hv2m; rw [G.symm] at this
        have := hc5 v2 hv2m v1 hv1m hv12.symm; have := hc5 v2 hv2m v3 hv3m hv23; omega
      simpa [g, g3Cap] using (show ∑ q ∈ 𝒜           \ X, G.mult v2 q ≤ 1 by omega)
    · -- `v3`: deg 6, 5 neighbors in `X` ⇒ ≤ 1 out
      have hdeg := hc3 v3 hv3m
      rw [deg_split_set G X v3, hsumX v3] at hdeg
      have hin5 : 5 ≤ ∑ b : Fin 6, G.mult v3 (g b) := by
        rw [Fin.sum_univ_six]; simp only [g, Fin.isValue, 𝓘                   , 𝓠                  , 𝓬              ]
        have := MGraph.mem_nbhd.mp hv3m; rw [G.symm] at this
        have := hc5 v3 hv3m v1 hv1m hv13.symm; have := hc5 v3 hv3m v2 hv2m hv23.symm; omega
      simpa [g, g3Cap] using (show ∑ q ∈ 𝒜           \ X, G.mult v3 q ≤ 1 by omega)
    · -- `w1`: either `w1 ~ w2` (4 in `X`, deg ≤ 7) or `deg w1 = 6` (3 in `X`) ⇒ ≤ 3 out
      have hdeg7 := hc4 w1 hw1u
      have hsp := deg_split_set G X w1
      rw [hsumX w1, Fin.sum_univ_six] at hsp; simp only [g, Fin.isValue, 𝓘                   , 𝓠                  , 𝓬              ] at hsp
      have h1 : 1 ≤ G.mult w1 v1 := by rw [G.symm]; exact hw1_1
      have h2 : 1 ≤ G.mult w1 v2 := by rw [G.symm]; exact hw1_2
      have h3 : 1 ≤ G.mult w1 v3 := by rw [G.symm]; exact hw1_3
      have hout3 : ∑ q ∈ 𝒜           \ X, G.mult w1 q ≤ 3 := by
        rcases hbad with h12 | ⟨hd1, _⟩ <;> omega
      simpa [g, g3Cap] using hout3
    · -- `w2`: either `w1 ~ w2` (4 in `X`, deg ≤ 7) or `deg w2 = 6` (3 in `X`) ⇒ ≤ 3 out
      have hdeg7 := hc4 w2 hw2u
      have hsp := deg_split_set G X w2
      rw [hsumX w2, Fin.sum_univ_six] at hsp; simp only [g, Fin.isValue, 𝓘                   , 𝓠                  , 𝓬              ] at hsp
      have h1 : 1 ≤ G.mult w2 v1 := by rw [G.symm]; exact hw2_1
      have h2 : 1 ≤ G.mult w2 v2 := by rw [G.symm]; exact hw2_2
      have h3 : 1 ≤ G.mult w2 v3 := by rw [G.symm]; exact hw2_3
      have hout3 : ∑ q ∈ 𝒜           \ X, G.mult w2 q ≤ 3 := by
        rcases hbad with h12 | ⟨_, hd2⟩
        · rw [G.symm] at h12; omega
        · omega
      simpa [g, g3Cap] using hout3
  have hdeg_none : (G.contract X).deg none ≤ 9 := by
    rw [MGraph.contract_deg_none]
    have hrew : ∑ p ∈ X, ∑ q ∈ 𝒜           \ X, G.mult p q =
        ∑ a : Fin 6, ∑ q ∈ 𝒜           \ X, G.mult (g a) q := by
      let f : V → ℕ := fun p => ∑ q ∈ 𝒜           \ X, G.mult p q
      change ∑ p ∈ X, f p = ∑ a : Fin 6, f (g a)
      dsimp only [X]; exact 𝓃                (fun a _ b _ h => hg_inj h)
    rw [hrew]
    calc ∑ a : Fin 6, ∑ q ∈ 𝒜           \ X, G.mult (g a) q
        ≤ ∑ a : Fin 6, g3Cap a := 𝒬                 (fun a _ => hcap_out a)
      _ = 9 := g3Cap_sum
  -- Cardinality check: `r = |V \ X| ≥ 5`!
  let r := (𝒜           \ X).card
  have hr_add : r + 6 = 𝒢            V := by
    dsimp only [r]; have := card_univ_sdiff X; omega
  have hr_ge5 : 5 ≤ r := by
    by_contra hr_lt; push Not at hr_lt
    have hr_ge1 : 1 ≤ r := by omega
    have hNu_out_le3 : ∑ q ∈ 𝒜           \ X, (G.mult v1 q + G.mult v2 q + G.mult v3 q) ≤ 3 := by
      rw [𝓉                     , 𝓉                     ]
      have h1 := hcap_out 1; have h2 := hcap_out 2; have h3 := hcap_out 3
      simp only [g, g3Cap, Fin.isValue, 𝓘                   , 𝓠                  , 𝓬              ] at h1 h2 h3; omega
    have heach : ∀ q ∈ 𝒜           \ X, 5 - r ≤ G.mult v1 q + G.mult v2 q + G.mult v3 q := by
      intro q hq
      have hqX : q ∉ X := (𝓌.mp                hq).2
      have hqu : q ≠ u := fun h => hqX (h ▸ huX)
      have hmuq0 : G.mult q u = 0 := by
        rw [G.symm]; by_contra hne
        have hqm : q ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hne)
        rw [hNu] at hqm; simp only [𝒯                , 𝒪                   ] at hqm
        rcases hqm with rfl | rfl | rfl
        · exact hqX (𝒵.mpr                ⟨1, 𝒦               _, rfl⟩)
        · exact hqX (𝒵.mpr                ⟨2, 𝒦               _, rfl⟩)
        · exact hqX (𝒵.mpr                ⟨3, 𝒦               _, rfl⟩)
      have hdegq := hV.hdeg q hqu
      rw [deg_split_set G X q] at hdegq
      have hin_eq : ∑ x ∈ X, G.mult q x =
          G.mult v1 q + G.mult v2 q + G.mult v3 q + G.mult q w1 + G.mult q w2 := by
        have hsumX : ∑ x ∈ X, G.mult q x = ∑ b : Fin 6, G.mult q (g b) := by
          dsimp only [X]; exact 𝓃                (fun x _ y _ h => hg_inj h)
        rw [hsumX, Fin.sum_univ_six]; simp only [g, Fin.isValue, 𝓘                   , 𝓠                  , 𝓬              ]
        rw [hmuq0, G.symm q v1, G.symm q v2, G.symm q v3]; omega
      have hqw1 : G.mult q w1 ≤ 1 := hV.hsimp q w1 hqu hw1u
      have hqw2 : G.mult q w2 ≤ 1 := hV.hsimp q w2 hqu hw2u
      have hout_q : ∑ y ∈ 𝒜           \ X, G.mult q y ≤ r - 1 := by
        have h1 := 𝒶                    (s := 𝒜           \ X) (f := fun y => G.mult q y) hq
        rw [G.loopless q, zero_add] at h1; rw [← h1]
        calc ∑ y ∈ (𝒜           \ X).erase q, G.mult q y
            ≤ ∑ _y ∈ (𝒜           \ X).erase q, 1 := 𝒬                 (fun y hy =>
              hV.hsimp q y hqu (fun h => (𝓌.mp                (𝓆                       hy)).2 (h ▸ huX)))
          _ = r - 1 := by simp [𝒳                        hq, r]
      omega
    have htot : r * (5 - r) ≤ 3 := by
      calc r * (5 - r) = ∑ _q ∈ 𝒜           \ X, (5 - r) := by simp [r]
        _ ≤ ∑ q ∈ 𝒜           \ X, (G.mult v1 q + G.mult v2 q + G.mult v3 q) := 𝒬                 heach
        _ ≤ 3 := hNu_out_le3
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with hr1 | hr2 | hr3 | hr4
    · rw [hr1] at htot; omega
    · rw [hr2] at htot; omega
    · rw [hr3] at htot; omega
    · rw [hr4] at htot; omega
  have hcard_out : 6 ≤ 𝒢            {q : V // q ∉ X} + 1 := by
    have := card_subtype_notMem X; omega
  obtain ⟨hval', hsm'⟩ := contract_valid_and_smaller hV X huX (by omega) (by omega) hcard_out
  have himm' := ih _ (G.contract X) none hsm' hval'
  exact hnot (gadget_replacement_lemma (by omega) G g hg_inj X rfl g3Adj g3Adj_symm hH_sub g3Cap hcap_out gadget3_routable himm')

/-- **(11) `|(N(v1) ∩ N(v2) ∩ N(v3)) \ {u}| ≤ 2`.** -/
private lemma claim11_common_nbhd_le2 {V : Type} [Fintype V] {G : MGraph V} {u v1 v2 v3 : V}
    (hV : Valid 6 G u) (ih : IHAt (𝒢            V + G.edgeSum) 6)
    (hnot : ¬ MImmersesComplete G 7) (hc1 : 7 ≤ 𝒢            V)
    (hc3 : ∀ v ∈ G.nbhd u, G.deg v = 6) (hc4 : ∀ v, v ≠ u → G.deg v ≤ 7)
    (hc5 : ∀ a ∈ G.nbhd u, ∀ b ∈ G.nbhd u, a ≠ b → 1 ≤ G.mult a b)
    (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
    (hNu : G.nbhd u = {v1, v2, v3}) :
    ((G.nbhd v1 ∩ G.nbhd v2 ∩ G.nbhd v3).erase u).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  let C := (G.nbhd v1 ∩ G.nbhd v2 ∩ G.nbhd v3).erase u
  have hC3 : 3 ≤ C.card := hgt
  obtain ⟨a, ha⟩ := 𝓐.mp               (show 0 < C.card by omega)
  obtain ⟨b, hb⟩ := 𝓐.mp               (show 0 < (C.erase a).card by rw [𝒳                        ha]; omega)
  obtain ⟨c, hc⟩ := 𝓐.mp               (show 0 < ((C.erase a).erase b).card by
    rw [𝒳                        hb, 𝒳                        ha]; omega)
  have hba : b ≠ a := (𝒰.mp                hb).1
  have hbC : b ∈ C := (𝒰.mp                hb).2
  have hcb : c ≠ b := (𝒰.mp                hc).1
  have hca : c ≠ a := (𝒰.mp                (𝒰.mp                hc).2).1
  have hcC : c ∈ C := (𝒰.mp                (𝒰.mp                hc).2).2
  -- Extract common-neighborhood memberships for any `w ∈ C`
  have hC_spec : ∀ w ∈ C, w ≠ u ∧ 1 ≤ G.mult v1 w ∧ 1 ≤ G.mult v2 w ∧ 1 ≤ G.mult v3 w := by
    intro w hw
    have h1 := 𝒰.mp                hw
    have h2 := 𝓽.mp                h1.2
    have h3 := 𝓽.mp                h2.1
    exact ⟨h1.1, MGraph.mem_nbhd.mp h3.1, MGraph.mem_nbhd.mp h3.2, MGraph.mem_nbhd.mp h2.2⟩
  -- Permute `{a, b, c}` to `{w1, w2, w3}` so that `G.deg w2 = 7 ∧ G.deg w3 = 7`!
  have hdeg67 : ∀ w ∈ C, G.deg w = 6 ∨ G.deg w = 7 := fun w hw => by
    have hwu := (hC_spec w hw).1
    have := hV.hdeg w hwu; have := hc4 w hwu; omega
  have hnot_both6 : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ (G.deg x = 6 ∧ G.deg y = 6) := by
    intro x hx y hy hxy h66
    obtain ⟨hxu, hx1, hx2, hx3⟩ := hC_spec x hx
    obtain ⟨hyu, hy1, hy2, hy3⟩ := hC_spec y hy
    exact claim10_no_bad_pair hV ih hnot hc1 hc3 hc4 hc5 hv12 hv13 hv23 hNu hxy hxu hyu
      hx1 hx2 hx3 hy1 hy2 hy3 (Or.inr h66)
  obtain ⟨w1, w2, w3, hw1C, hw2C, hw3C, hw12, hw13, hw23, hdw2, hdw3⟩ :
      ∃ w1 w2 w3 : V, w1 ∈ C ∧ w2 ∈ C ∧ w3 ∈ C ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
        G.deg w2 = 7 ∧ G.deg w3 = 7 := by
    rcases hdeg67 a ha with ha6 | ha7
    · have hb7 : G.deg b = 7 := by rcases hdeg67 b hbC with hb6 | hb7; exact absurd ⟨ha6, hb6⟩ (hnot_both6 a ha b hbC hba.symm); exact hb7
      have hc7 : G.deg c = 7 := by rcases hdeg67 c hcC with hc6 | hc7; exact absurd ⟨ha6, hc6⟩ (hnot_both6 a ha c hcC hca.symm); exact hc7
      exact ⟨a, b, c, ha, hbC, hcC, hba.symm, hca.symm, hcb.symm, hb7, hc7⟩
    · rcases hdeg67 b hbC with hb6 | hb7
      · have hc7 : G.deg c = 7 := by rcases hdeg67 c hcC with hc6 | hc7; exact absurd ⟨hb6, hc6⟩ (hnot_both6 b hbC c hcC hcb.symm); exact hc7
        exact ⟨b, a, c, hbC, ha, hcC, hba, hcb.symm, hca.symm, ha7, hc7⟩
      · exact ⟨c, a, b, hcC, ha, hbC, hca, hcb, hba.symm, ha7, hb7⟩
  obtain ⟨hw1u, hw1_1, hw1_2, hw1_3⟩ := hC_spec w1 hw1C
  obtain ⟨hw2u, hw2_1, hw2_2, hw2_3⟩ := hC_spec w2 hw2C
  obtain ⟨hw3u, hw3_1, hw3_2, hw3_3⟩ := hC_spec w3 hw3C
  -- By Claim (10), `{w1, w2, w3}` is an independent set!
  have hm_w1w2 : G.mult w1 w2 = 0 := by
    by_contra hne
    exact claim10_no_bad_pair hV ih hnot hc1 hc3 hc4 hc5 hv12 hv13 hv23 hNu hw12 hw1u hw2u
      hw1_1 hw1_2 hw1_3 hw2_1 hw2_2 hw2_3 (Or.inl (𝒲                  hne))
  have hm_w1w3 : G.mult w1 w3 = 0 := by
    by_contra hne
    exact claim10_no_bad_pair hV ih hnot hc1 hc3 hc4 hc5 hv12 hv13 hv23 hNu hw13 hw1u hw3u
      hw1_1 hw1_2 hw1_3 hw3_1 hw3_2 hw3_3 (Or.inl (𝒲                  hne))
  have hm_w2w3 : G.mult w2 w3 = 0 := by
    by_contra hne
    exact claim10_no_bad_pair hV ih hnot hc1 hc3 hc4 hc5 hv12 hv13 hv23 hNu hw23 hw2u hw3u
      hw2_1 hw2_2 hw2_3 hw3_1 hw3_2 hw3_3 (Or.inl (𝒲                  hne))
  have hu_not : u ∉ G.nbhd u := MGraph.not_mem_nbhd_self G u
  have hv1m : v1 ∈ G.nbhd u := by rw [hNu]; simp
  have hv2m : v2 ∈ G.nbhd u := by rw [hNu]; simp
  have hv3m : v3 ∈ G.nbhd u := by rw [hNu]; simp
  have hv1u : v1 ≠ u := fun h => hu_not (h ▸ hv1m)
  have hv2u : v2 ≠ u := fun h => hu_not (h ▸ hv2m)
  have hv3u : v3 ≠ u := fun h => hu_not (h ▸ hv3m)
  have hw1v1 : w1 ≠ v1 := fun h => by rw [h, G.loopless] at hw1_1; omega
  have hw1v2 : w1 ≠ v2 := fun h => by rw [h, G.loopless] at hw1_2; omega
  have hw1v3 : w1 ≠ v3 := fun h => by rw [h, G.loopless] at hw1_3; omega
  have hw2v1 : w2 ≠ v1 := fun h => by rw [h, G.loopless] at hw2_1; omega
  have hw2v2 : w2 ≠ v2 := fun h => by rw [h, G.loopless] at hw2_2; omega
  have hw2v3 : w2 ≠ v3 := fun h => by rw [h, G.loopless] at hw2_3; omega
  have hw3v1 : w3 ≠ v1 := fun h => by rw [h, G.loopless] at hw3_1; omega
  have hw3v2 : w3 ≠ v2 := fun h => by rw [h, G.loopless] at hw3_2; omega
  have hw3v3 : w3 ≠ v3 := fun h => by rw [h, G.loopless] at hw3_3; omega
  -- Exact neighborhood of `v1, v2, v3`: each has `deg = 6`, so 0 edges outside `{u, v1, v2, v3, w1, w2, w3}`!
  have hv1_spec := mult_eq_one_and_zero_of_deg_eq_card G v1 ({u, v2, v3, w1, w2, w3} : Finset V)
    (fun x hx => by
      simp only [𝒯                , 𝒪                   ] at hx
      rcases hx with hx | hx | hx | hx | hx | hx <;> rw [hx]
      · rw [G.symm]; exact MGraph.mem_nbhd.mp hv1m
      · exact hc5 v1 hv1m v2 hv2m hv12
      · exact hc5 v1 hv1m v3 hv3m hv13
      · exact hw1_1
      · exact hw2_1
      · exact hw3_1)
    (by
      rw [hc3 v1 hv1m]
      rw [𝒞                            (by simp [hv2u.symm, hv3u.symm, hw1u.symm, hw2u.symm, hw3u.symm])]
      rw [𝒞                            (by simp [hv23, hw1v2.symm, hw2v2.symm, hw3v2.symm])]
      rw [𝒞                            (by simp [hw1v3.symm, hw2v3.symm, hw3v3.symm])]
      rw [𝒞                            (by simp [hw12, hw13])]
      rw [𝒞                            (by simp [hw23]), 𝒽                    ])
  have hv2_spec := mult_eq_one_and_zero_of_deg_eq_card G v2 ({u, v1, v3, w1, w2, w3} : Finset V)
    (fun x hx => by
      simp only [𝒯                , 𝒪                   ] at hx
      rcases hx with hx | hx | hx | hx | hx | hx <;> rw [hx]
      · rw [G.symm]; exact MGraph.mem_nbhd.mp hv2m
      · exact hc5 v2 hv2m v1 hv1m hv12.symm
      · exact hc5 v2 hv2m v3 hv3m hv23
      · exact hw1_2
      · exact hw2_2
      · exact hw3_2)
    (by
      rw [hc3 v2 hv2m]
      rw [𝒞                            (by simp [hv1u.symm, hv3u.symm, hw1u.symm, hw2u.symm, hw3u.symm])]
      rw [𝒞                            (by simp [hv13, hw1v1.symm, hw2v1.symm, hw3v1.symm])]
      rw [𝒞                            (by simp [hw1v3.symm, hw2v3.symm, hw3v3.symm])]
      rw [𝒞                            (by simp [hw12, hw13])]
      rw [𝒞                            (by simp [hw23]), 𝒽                    ])
  have hv3_spec := mult_eq_one_and_zero_of_deg_eq_card G v3 ({u, v1, v2, w1, w2, w3} : Finset V)
    (fun x hx => by
      simp only [𝒯                , 𝒪                   ] at hx
      rcases hx with hx | hx | hx | hx | hx | hx <;> rw [hx]
      · rw [G.symm]; exact MGraph.mem_nbhd.mp hv3m
      · exact hc5 v3 hv3m v1 hv1m hv13.symm
      · exact hc5 v3 hv3m v2 hv2m hv23.symm
      · exact hw1_3
      · exact hw2_3
      · exact hw3_3)
    (by
      rw [hc3 v3 hv3m]
      rw [𝒞                            (by simp [hv1u.symm, hv2u.symm, hw1u.symm, hw2u.symm, hw3u.symm])]
      rw [𝒞                            (by simp [hv12, hw1v1.symm, hw2v1.symm, hw3v1.symm])]
      rw [𝒞                            (by simp [hw1v2.symm, hw2v2.symm, hw3v2.symm])]
      rw [𝒞                            (by simp [hw12, hw13])]
      rw [𝒞                            (by simp [hw23]), 𝒽                    ])
  -- Perform the 3 disjoint lifts: `(v1, w1, w2)`, `(v2, w2, w3)`, `(v3, w3, w1)`!
  have h1_m1 : 1 ≤ G.mult w1 v1 := by rw [G.symm]; exact hw1_1
  let G1 := G.lift v1 w1 w2
  have h2_m1 : 1 ≤ G1.mult w2 v2 := by
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hw1v2.symm hv12.symm)
      (sym2_ne_of_not_mem_right hv12.symm hw2v2.symm) (sym2_ne_of_not_mem_right hw1v2.symm hw2v2.symm)]
    rw [G.symm]; exact hw2_2
  have h2_m2 : 1 ≤ G1.mult v2 w3 := by
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hw1v2.symm hv12.symm)
      (sym2_ne_of_not_mem_left hv12.symm hw2v2.symm) (sym2_ne_of_not_mem_left hw1v2.symm hw2v2.symm)]
    exact hw3_2
  let G2 := G1.lift v2 w2 w3
  have h3_m1 : 1 ≤ G2.mult w3 v3 := by
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hw2v3.symm hv23.symm)
      (sym2_ne_of_not_mem_right hv23.symm hw3v3.symm) (sym2_ne_of_not_mem_right hw2v3.symm hw3v3.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hw1v3.symm hv13.symm)
      (sym2_ne_of_not_mem_right hv13.symm hw2v3.symm) (sym2_ne_of_not_mem_right hw1v3.symm hw2v3.symm)]
    rw [G.symm]; exact hw3_3
  have h3_m2 : 1 ≤ G2.mult v3 w1 := by
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_left hw2v3.symm hv23.symm)
      (sym2_ne_of_not_mem_left hv23.symm hw3v3.symm) (sym2_ne_of_not_mem_left hw2v3.symm hw3v3.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hw1v3.symm hv13.symm)
      (sym2_ne_of_not_mem_left hv13.symm hw2v3.symm) (sym2_ne_of_not_mem_left hw1v3.symm hw2v3.symm)]
    exact hw1_3
  let G3 := G2.lift v3 w3 w1
  let Sdel : Finset V := {u, v1, v2, v3}
  have hSdel_card : Sdel.card = 4 := by
    dsimp only [Sdel]
    rw [𝒞                            (by simp [hv1u.symm, hv2u.symm, hv3u.symm]),
      𝒞                            (by simp [hv12, hv13]),
      𝒞                            (by simp [hv23]), 𝒽                    ]
  have hw1_notS : w1 ∉ Sdel := by simp [Sdel, hw1u, hw1v1, hw1v2, hw1v3]
  have hw2_notS : w2 ∉ Sdel := by simp [Sdel, hw2u, hw2v1, hw2v2, hw2v3]
  have hw3_notS : w3 ∉ Sdel := by simp [Sdel, hw3u, hw3v1, hw3v2, hw3v3]
  let V' := {x : V // x ∉ Sdel}
  let G' := G3.induceSub (fun x => x ∉ Sdel)
  let u' : V' := ⟨w1, hw1_notS⟩
  -- `G'` is completely simple: `∀ x y : V', G3.mult x.1 y.1 ≤ 1`!
  have hG3_simp : ∀ x y : V, x ∉ Sdel → y ∉ Sdel → G3.mult x y ≤ 1 := by
    intro x y hx hy
    have hxu : x ≠ u := fun h => hx (by simp [Sdel, h])
    have hyu : y ≠ u := fun h => hy (by simp [Sdel, h])
    have hxv1 : x ≠ v1 := fun h => hx (by simp [Sdel, h])
    have hyv1 : y ≠ v1 := fun h => hy (by simp [Sdel, h])
    have hxv2 : x ≠ v2 := fun h => hx (by simp [Sdel, h])
    have hyv2 : y ≠ v2 := fun h => hy (by simp [Sdel, h])
    have hxv3 : x ≠ v3 := fun h => hx (by simp [Sdel, h])
    have hyv3 : y ≠ v3 := fun h => hy (by simp [Sdel, h])
    by_cases h12 : s(x, y) = s(w1, w2)
    · rw [Sym2.eq_iff] at h12
      have hG3_w1w2 : G3.mult w1 w2 = 1 := by
        dsimp only [G3]
        rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_left hw13 hw1v3)
          (sym2_ne_of_not_mem_right hw2v3 hw12.symm) (sym2_ne_of_not_mem_right hw23 hw12.symm)]
        dsimp only [G2]
        rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_left hw12 hw1v2)
          (sym2_ne_of_not_mem_left hw1v2 hw13) (sym2_ne_of_not_mem_left hw12 hw13)]
        dsimp only [G1]; rw [MGraph.lift_mult_ab G hw1v1 hw2v1.symm hw12, hm_w1w2]
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · rw [G3.symm]; omega
    · by_cases h23 : s(x, y) = s(w2, w3)
      · rw [Sym2.eq_iff] at h23
        have hG3_w2w3 : G3.mult w2 w3 = 1 := by
          dsimp only [G3]
          rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_left hw23 hw2v3)
            (sym2_ne_of_not_mem_left hw2v3 hw12.symm) (sym2_ne_of_not_mem_left hw23 hw12.symm)]
          dsimp only [G2]; rw [MGraph.lift_mult_ab G1 hw2v2 hw3v2.symm hw23]
          dsimp only [G1]
          rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hw13.symm hw3v1)
            (sym2_ne_of_not_mem_right hw3v1 hw23.symm) (sym2_ne_of_not_mem_right hw13.symm hw23.symm)]
          omega
        rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · omega
        · rw [G3.symm]; omega
      · by_cases h31 : s(x, y) = s(w3, w1)
        · rw [Sym2.eq_iff] at h31
          have hG3_w3w1 : G3.mult w3 w1 = 1 := by
            dsimp only [G3]; rw [MGraph.lift_mult_ab G2 hw3v3 hw1v3.symm hw13.symm]
            dsimp only [G2]
            rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hw12 hw1v2)
              (sym2_ne_of_not_mem_right hw1v2 hw13) (sym2_ne_of_not_mem_right hw12 hw13)]
            dsimp only [G1]
            rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hw13.symm hw3v1)
              (sym2_ne_of_not_mem_left hw3v1 hw23.symm) (sym2_ne_of_not_mem_left hw13.symm hw23.symm)]
            rw [G.symm]; omega
          rcases h31 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · rw [G3.symm]; omega
        · have hle3 := lift_mult_le_of_ne_ab G2 (v := v3) (a := w3) (b := w1) h31 (x := x) (y := y)
          have hle2 := lift_mult_le_of_ne_ab G1 (v := v2) (a := w2) (b := w3) h23 (x := x) (y := y)
          have hle1 := lift_mult_le_of_ne_ab G (v := v1) (a := w1) (b := w2) h12 (x := x) (y := y)
          have := hV.hsimp x y hxu hyu
          change (G2.lift v3 w3 w1).mult x y ≤ 1
          have h2eq : G2.mult x y = (G1.lift v2 w2 w3).mult x y := rfl
          have h1eq : G1.mult x y = (G.lift v1 w1 w2).mult x y := rfl
          omega
  -- `|V'| ≥ 7 ≥ 6`: `w2` has `4` neighbors outside `Sdel ∪ {w1, w2, w3}`!
  have hcard' : 6 ≤ 𝒢            V' := by
    have hsimp_w2 : ∀ z, G.mult w2 z ≤ 1 := by
      intro z
      by_cases hzu : z = u
      · rw [hzu, G.symm]
        have : w2 ∉ G.nbhd u := by rw [hNu]; simp [hw2v1, hw2v2, hw2v3]
        rw [MGraph.mem_nbhd] at this; omega
      · exact hV.hsimp w2 z hw2u hzu
    have hnb_w2 : (G.nbhd w2).card = 7 := by
      rw [← MGraph.deg_eq_nbhd_card_of_simple_at hsimp_w2]; exact hdw2
    let W3 : Finset V := {w1, w2, w3}
    have hW3_card : W3.card = 3 := by
      dsimp only [W3]
      rw [𝒞                            (by simp [hw12, hw13]),
        𝒞                            (by simp [hw23]), 𝒽                    ]
    have hdisj : Disjoint W3 (G.nbhd w2 \ {v1, v2, v3}) := by
      rw [𝒱                   ]
      intro z hzW hzN
      have hzN' := MGraph.mem_nbhd.mp (𝓌.mp                hzN).1
      simp only [W3, 𝒯                , 𝒪                   ] at hzW
      rcases hzW with rfl | rfl | rfl
      · rw [G.symm] at hzN'; omega
      · rw [G.loopless] at hzN'; omega
      · omega
    have hsub_out : W3 ∪ (G.nbhd w2 \ {v1, v2, v3}) ⊆ 𝒜           \ Sdel := by
      intro z hz
      rw [𝓌               ]; refine ⟨𝒦               z, ?_⟩
      rw [𝓪               ] at hz
      rcases hz with hzW | hzN
      · simp only [W3, 𝒯                , 𝒪                   ] at hzW
        rcases hzW with rfl | rfl | rfl <;> assumption
      · obtain ⟨hz_nb, hz_notv⟩ := 𝓌.mp                hzN
        simp only [Sdel, 𝒯                , 𝒪                   ]
        rintro (h | h | h | h)
        · rw [h] at hz_nb; have hpos := MGraph.mem_nbhd.mp hz_nb
          rw [G.symm] at hpos
          have : w2 ∈ G.nbhd u := MGraph.mem_nbhd.mpr hpos
          rw [hNu] at this; simp [hw2v1, hw2v2, hw2v3] at this
        · simp [h] at hz_notv
        · simp [h] at hz_notv
        · simp [h] at hz_notv
    have hsub3 : ({v1, v2, v3} : Finset V) ⊆ G.nbhd w2 := by
      intro z hz; simp only [𝒯                , 𝒪                   ] at hz
      rw [MGraph.mem_nbhd, G.symm]
      rcases hz with rfl | rfl | rfl
      · exact hw2_1
      · exact hw2_2
      · exact hw2_3
    have hdiff4 : (G.nbhd w2 \ {v1, v2, v3}).card = 4 := by
      rw [𝔐                , 𝔡.mpr                    hsub3, hnb_w2,
        𝒞                            (by simp [hv12, hv13]),
        𝒞                            (by simp [hv23]), 𝒽                    ]
    have hle := 𝒴                   hsub_out
    rw [𝔒                             hdisj, hW3_card, hdiff4] at hle
    have h1 := card_subtype_notMem Sdel
    have h2 := card_univ_sdiff Sdel
    dsimp only [V']; omega
  -- Helper: `G3.mult x u = 0` for all `x ∉ Sdel`
  have hG3_u0 : ∀ x, x ∉ Sdel → G3.mult x u = 0 := by
    intro x hx
    have hxu : x ≠ u := fun h => hx (by simp [Sdel, h])
    dsimp only [G3]
    rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_right hw3u.symm hv3u.symm)
      (sym2_ne_of_not_mem_right hv3u.symm hw1u.symm) (sym2_ne_of_not_mem_right hw3u.symm hw1u.symm)]
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hw2u.symm hv2u.symm)
      (sym2_ne_of_not_mem_right hv2u.symm hw3u.symm) (sym2_ne_of_not_mem_right hw2u.symm hw3u.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hw1u.symm hv1u.symm)
      (sym2_ne_of_not_mem_right hv1u.symm hw2u.symm) (sym2_ne_of_not_mem_right hw1u.symm hw2u.symm)]
    rw [G.symm]; by_contra hne
    have : x ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hne)
    rw [hNu] at this; simp only [𝒯                , 𝒪                   ] at this
    rcases this with rfl | rfl | rfl <;> exact hx (by simp [Sdel])
  have hvalid' : Valid 6 G' u' := by
    refine ⟨by omega, by omega, hcard', ?_, ?_, ?_⟩
    · intro x hx
      have hxw1 : x.1 ≠ w1 := fun h => hx (Subtype.ext h)
      have hxu : x.1 ≠ u := fun h => x.2 (by simp [Sdel, h])
      have hxv1 : x.1 ≠ v1 := fun h => x.2 (by simp [Sdel, h])
      have hxv2 : x.1 ≠ v2 := fun h => x.2 (by simp [Sdel, h])
      have hxv3 : x.1 ≠ v3 := fun h => x.2 (by simp [Sdel, h])
      have hdeg_add := induceSub_deg_add_sum G3 Sdel x
      have hG3_deg : G3.deg x.1 = G.deg x.1 := by
        dsimp only [G3]; rw [MGraph.lift_deg G2 hw3v3 hw1v3.symm hw13.symm h3_m1 h3_m2 x.1, if_neg hxv3]
        dsimp only [G2]; rw [MGraph.lift_deg G1 hw2v2 hw3v2.symm hw23 h2_m1 h2_m2 x.1, if_neg hxv2]
        dsimp only [G1]; rw [MGraph.lift_deg G hw1v1 hw2v1.symm hw12 h1_m1 hw2_1 x.1, if_neg hxv1]
      have hS_sum : ∑ y ∈ Sdel, G3.mult x.1 y =
          G3.mult x.1 u + G3.mult x.1 v1 + G3.mult x.1 v2 + G3.mult x.1 v3 := by
        dsimp only [Sdel]
        rw [𝒹                 (by simp [hv1u.symm, hv2u.symm, hv3u.symm]),
          𝒹                 (by simp [hv12, hv13]),
          𝒹                 (by simp [hv23]), 𝔟                   ]; omega
      have hmu0 : G3.mult x.1 u = 0 := hG3_u0 x.1 x.2
      by_cases hxw2 : x.1 = w2
      · rw [hxw2] at hS_sum hmu0 hG3_deg hdeg_add
        have hv1_0 : G3.mult w2 v1 = 0 := by
          dsimp only [G3]
          rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_right hw3v1.symm hv13)
            (sym2_ne_of_not_mem_right hv13 hw1v1.symm) (sym2_ne_of_not_mem_right hw3v1.symm hw1v1.symm)]
          dsimp only [G2]
          rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hw2v1.symm hv12)
            (sym2_ne_of_not_mem_right hv12 hw3v1.symm) (sym2_ne_of_not_mem_right hw2v1.symm hw3v1.symm)]
          dsimp only [G1]; rw [G1.symm, MGraph.lift_mult_vb G hw2v1.symm hw12]
          have := hv1_spec.1 w2 (by simp); omega
        have hv2_0 : G3.mult w2 v2 = 0 := by
          dsimp only [G3]
          rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_right hw3v2.symm hv23)
            (sym2_ne_of_not_mem_right hv23 hw1v2.symm) (sym2_ne_of_not_mem_right hw3v2.symm hw1v2.symm)]
          dsimp only [G2]; rw [MGraph.lift_mult_av G1 hw2v2]
          dsimp only [G1]
          rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hw1v2.symm hv12.symm)
            (sym2_ne_of_not_mem_right hv12.symm hw2v2.symm) (sym2_ne_of_not_mem_right hw1v2.symm hw2v2.symm)]
          rw [G.symm]; have := hv2_spec.1 w2 (by simp); omega
        have hv3_1 : G3.mult w2 v3 = 1 := by
          dsimp only [G3]
          rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_left hw23 hw2v3)
            (sym2_ne_of_not_mem_left hw2v3 hw12.symm) (sym2_ne_of_not_mem_left hw23 hw12.symm)]
          dsimp only [G2]
          rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hw2v3.symm hv23.symm)
            (sym2_ne_of_not_mem_right hv23.symm hw3v3.symm) (sym2_ne_of_not_mem_right hw2v3.symm hw3v3.symm)]
          dsimp only [G1]
          rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hw1v3.symm hv13.symm)
            (sym2_ne_of_not_mem_right hv13.symm hw2v3.symm) (sym2_ne_of_not_mem_right hw1v3.symm hw2v3.symm)]
          rw [G.symm]; exact hv3_spec.1 w2 (by simp)
        dsimp only [G']; omega
      · by_cases hxw3 : x.1 = w3
        · rw [hxw3] at hS_sum hmu0 hG3_deg hdeg_add
          have hv1_1 : G3.mult w3 v1 = 1 := by
            dsimp only [G3]
            rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_right hw3v1.symm hv13)
              (sym2_ne_of_not_mem_right hv13 hw1v1.symm) (sym2_ne_of_not_mem_right hw3v1.symm hw1v1.symm)]
            dsimp only [G2]
            rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hw2v1.symm hv12)
              (sym2_ne_of_not_mem_right hv12 hw3v1.symm) (sym2_ne_of_not_mem_right hw2v1.symm hw3v1.symm)]
            dsimp only [G1]
            rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hw13.symm hw3v1)
              (sym2_ne_of_not_mem_left hw3v1 hw23.symm) (sym2_ne_of_not_mem_left hw13.symm hw23.symm)]
            rw [G.symm]; exact hv1_spec.1 w3 (by simp)
          have hv2_0 : G3.mult w3 v2 = 0 := by
            dsimp only [G3]
            rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_right hw3v2.symm hv23)
              (sym2_ne_of_not_mem_right hv23 hw1v2.symm) (sym2_ne_of_not_mem_right hw3v2.symm hw1v2.symm)]
            dsimp only [G2]; rw [G2.symm, MGraph.lift_mult_vb G1 hw3v2.symm hw23]
            dsimp only [G1]
            rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hw1v2.symm hv12.symm)
              (sym2_ne_of_not_mem_left hv12.symm hw2v2.symm) (sym2_ne_of_not_mem_left hw1v2.symm hw2v2.symm)]
            have := hv2_spec.1 w3 (by simp); omega
          have hv3_0 : G3.mult w3 v3 = 0 := by
            dsimp only [G3]; rw [MGraph.lift_mult_av G2 hw3v3]
            dsimp only [G2]
            rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hw2v3.symm hv23.symm)
              (sym2_ne_of_not_mem_right hv23.symm hw3v3.symm) (sym2_ne_of_not_mem_right hw2v3.symm hw3v3.symm)]
            dsimp only [G1]
            rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hw1v3.symm hv13.symm)
              (sym2_ne_of_not_mem_right hv13.symm hw2v3.symm) (sym2_ne_of_not_mem_right hw1v3.symm hw2v3.symm)]
            rw [G.symm]; have := hv3_spec.1 w3 (by simp); omega
          dsimp only [G']; omega
        · -- `x.1 ∉ {u, v1, v2, v3, w1, w2, w3}`: 0 edges to `Sdel`!
          have hv1_0 : G3.mult x.1 v1 = 0 := by
            have hle3 := lift_mult_le_of_ne_ab G2 (v := v3) (a := w3) (b := w1) (x := x.1) (y := v1) (sym2_ne_of_not_mem_left hxw3 hxw1)
            have hle2 := lift_mult_le_of_ne_ab G1 (v := v2) (a := w2) (b := w3) (x := x.1) (y := v1) (sym2_ne_of_not_mem_left hxw2 hxw3)
            have hle1 := lift_mult_le_of_ne_ab G (v := v1) (a := w1) (b := w2) (x := x.1) (y := v1) (sym2_ne_of_not_mem_left hxw1 hxw2)
            have h0 : G.mult x.1 v1 = 0 := by rw [G.symm]; exact hv1_spec.2 x.1 (by simp [hxu, hxv2, hxv3, hxw1, hxw2, hxw3])
            change (G2.lift v3 w3 w1).mult x.1 v1 = 0
            have h2eq : G2.mult x.1 v1 = (G1.lift v2 w2 w3).mult x.1 v1 := rfl
            have h1eq : G1.mult x.1 v1 = (G.lift v1 w1 w2).mult x.1 v1 := rfl
            omega
          have hv2_0 : G3.mult x.1 v2 = 0 := by
            have hle3 := lift_mult_le_of_ne_ab G2 (v := v3) (a := w3) (b := w1) (x := x.1) (y := v2) (sym2_ne_of_not_mem_left hxw3 hxw1)
            have hle2 := lift_mult_le_of_ne_ab G1 (v := v2) (a := w2) (b := w3) (x := x.1) (y := v2) (sym2_ne_of_not_mem_left hxw2 hxw3)
            have hle1 := lift_mult_le_of_ne_ab G (v := v1) (a := w1) (b := w2) (x := x.1) (y := v2) (sym2_ne_of_not_mem_left hxw1 hxw2)
            have h0 : G.mult x.1 v2 = 0 := by rw [G.symm]; exact hv2_spec.2 x.1 (by simp [hxu, hxv1, hxv3, hxw1, hxw2, hxw3])
            change (G2.lift v3 w3 w1).mult x.1 v2 = 0
            have h2eq : G2.mult x.1 v2 = (G1.lift v2 w2 w3).mult x.1 v2 := rfl
            have h1eq : G1.mult x.1 v2 = (G.lift v1 w1 w2).mult x.1 v2 := rfl
            omega
          have hv3_0 : G3.mult x.1 v3 = 0 := by
            have hle3 := lift_mult_le_of_ne_ab G2 (v := v3) (a := w3) (b := w1) (x := x.1) (y := v3) (sym2_ne_of_not_mem_left hxw3 hxw1)
            have hle2 := lift_mult_le_of_ne_ab G1 (v := v2) (a := w2) (b := w3) (x := x.1) (y := v3) (sym2_ne_of_not_mem_left hxw2 hxw3)
            have hle1 := lift_mult_le_of_ne_ab G (v := v1) (a := w1) (b := w2) (x := x.1) (y := v3) (sym2_ne_of_not_mem_left hxw1 hxw2)
            have h0 : G.mult x.1 v3 = 0 := by rw [G.symm]; exact hv3_spec.2 x.1 (by simp [hxu, hxv1, hxv2, hxw1, hxw2, hxw3])
            change (G2.lift v3 w3 w1).mult x.1 v3 = 0
            have h2eq : G2.mult x.1 v3 = (G1.lift v2 w2 w3).mult x.1 v3 := rfl
            have h1eq : G1.mult x.1 v3 = (G.lift v1 w1 w2).mult x.1 v3 := rfl
            omega
          have hdeg_x := hV.hdeg x.1 hxu
          dsimp only [G']; omega
    · intro x y _ _; exact hG3_simp x.1 y.1 x.2 y.2
    · have hemp : G'.parClasses u' = ∅ := by
        ext x; simp only [MGraph.mem_parClasses, 𝓢                  , iff_false]
        change ¬ 2 ≤ G3.mult w1 x.1
        have := hG3_simp w1 x.1 hw1_notS x.2; omega
      rw [hemp, 𝓻                ]; omega
  have hsm : 𝒢            V' + G'.edgeSum < 𝒢            V + G.edgeSum := by
    dsimp only [V', G']
    have h1 := card_subtype_notMem Sdel
    have h2 := MGraph.induceSub_edgeSum_le G3 (fun x => x ∉ Sdel)
    have h3 : G3.edgeSum + 2 = G2.edgeSum := MGraph.lift_edgeSum G2 hw3v3 hw1v3.symm hw13.symm h3_m1 h3_m2
    have h4 : G2.edgeSum + 2 = G1.edgeSum := MGraph.lift_edgeSum G1 hw2v2 hw3v2.symm hw23 h2_m1 h2_m2
    have h5 : G1.edgeSum + 2 = G.edgeSum := MGraph.lift_edgeSum G hw1v1 hw2v1.symm hw12 h1_m1 hw2_1
    omega
  have himm' := ih V' G' u' hsm hvalid'
  have himm3 : MImmersesComplete G3 7 :=
    immerses_of_subgraph Subtype.val Subtype.val_injective (fun _ _ => le_rfl) himm'
  have himm2 : MImmersesComplete G2 7 := immerses_of_lift hw3v3 hw1v3.symm hw13.symm h3_m1 h3_m2 himm3
  have himm1 : MImmersesComplete G1 7 := immerses_of_lift hw2v2 hw3v2.symm hw23 h2_m1 h2_m2 himm2
  exact hnot (immerses_of_lift hw1v1 hw2v1.symm hw12 h1_m1 hw2_1 himm1)

private lemma sym2_ne_of_ne_fst {V : Type} {x y a b : V} (h1 : x ≠ a) (h2 : y ≠ a) :
    s(x, y) ≠ s(a, b) := by
  rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun h => absurd h h1, fun _ => h2⟩

private lemma sym2_ne_of_ne_snd {V : Type} {x y a b : V} (h1 : x ≠ b) (h2 : y ≠ b) :
    s(x, y) ≠ s(a, b) := by
  rw [ne_eq, Sym2.eq_iff]; push Not; exact ⟨fun _ => h2, fun h => absurd h h1⟩

private lemma lift_mult_le_one_of_zero {V : Type} (G : MGraph V) {v a b x y : V}
    (h0 : G.mult a b = 0) (hle : G.mult x y ≤ 1) :
    (G.lift v a b).mult x y ≤ 1 := by
  dsimp only [MGraph.lift]
  split_ifs with hxy h1 h2 h3
  · omega
  · omega
  · omega
  · rw [Sym2.eq_iff] at h3
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · rw [G.symm]; omega
  · exact hle

/-- Subcase 12.1: `N(v3) = {u, a, b, x1, x2, x3}` with `a ≁ x1` and `b ≁ x2`. -/
private lemma claim12_sub1 {V : Type} [Fintype V] {G : MGraph V} {u a b v3 x1 x2 x3 : V}
    (hV : Valid 6 G u) (ih : IHAt (𝒢            V + G.edgeSum) 6)
    (hnot : ¬ MImmersesComplete G 7) (hc1 : 7 ≤ 𝒢            V)
    (hdeg_v3 : G.deg v3 = 6)
    (hNu : G.nbhd u = {a, b, v3})
    (hab : a ≠ b) (hav3 : a ≠ v3) (hbv3 : b ≠ v3)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3)
    (hx1u : x1 ≠ u) (hx2u : x2 ≠ u) (hx3u : x3 ≠ u)
    (hx1a : x1 ≠ a) (hx2a : x2 ≠ a) (hx3a : x3 ≠ a)
    (hx1b : x1 ≠ b) (hx2b : x2 ≠ b) (hx3b : x3 ≠ b)
    (hx1v3 : x1 ≠ v3) (hx2v3 : x2 ≠ v3) (hx3v3 : x3 ≠ v3)
    (hm_v3u : G.mult v3 u = 1) (hm_v3a : G.mult v3 a = 1) (hm_v3b : G.mult v3 b = 1)
    (hm_v3x1 : G.mult v3 x1 = 1) (hm_v3x2 : G.mult v3 x2 = 1) (hm_v3x3 : G.mult v3 x3 = 1)
    (hax1 : G.mult a x1 = 0) (hbx2 : G.mult b x2 = 0) :
    False := by
  have hu_not : u ∉ G.nbhd u := MGraph.not_mem_nbhd_self G u
  have hau : a ≠ u := fun h => hu_not (by rw [hNu, h]; simp)
  have hbu : b ≠ u := fun h => hu_not (by rw [hNu, h]; simp)
  have hv3u : v3 ≠ u := fun h => hu_not (by rw [hNu, h]; simp)
  have hux3 : G.mult u x3 = 0 := by
    by_contra hne
    have : x3 ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hne)
    rw [hNu] at this; simp [hx3a, hx3b, hx3v3] at this
  have hm_av3 : 1 ≤ G.mult a v3 := by rw [G.symm]; omega
  let G1 := G.lift v3 a x1
  have h1_bv3 : 1 ≤ G1.mult b v3 := by
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hab.symm hbv3)
      (sym2_ne_of_not_mem_left hbv3 hx1b.symm) (sym2_ne_of_not_mem_left hab.symm hx1b.symm), G.symm]
    omega
  have h1_v3x2 : 1 ≤ G1.mult v3 x2 := by
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hx2a hx2v3)
      (sym2_ne_of_not_mem_right hx2v3 hx12.symm) (sym2_ne_of_not_mem_right hx2a hx12.symm)]
    omega
  let G2 := G1.lift v3 b x2
  have h2_uv3 : 1 ≤ G2.mult u v3 := by
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_left hbu.symm hv3u.symm)
      (sym2_ne_of_not_mem_left hv3u.symm hx2u.symm) (sym2_ne_of_not_mem_left hbu.symm hx2u.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hau.symm hv3u.symm)
      (sym2_ne_of_not_mem_left hv3u.symm hx1u.symm) (sym2_ne_of_not_mem_left hau.symm hx1u.symm), G.symm]
    omega
  have h2_v3x3 : 1 ≤ G2.mult v3 x3 := by
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hx3b hx3v3)
      (sym2_ne_of_not_mem_right hx3v3 hx23.symm) (sym2_ne_of_not_mem_right hx3b hx23.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hx3a hx3v3)
      (sym2_ne_of_not_mem_right hx3v3 hx13.symm) (sym2_ne_of_not_mem_right hx3a hx13.symm)]
    omega
  let G3 := G2.lift v3 u x3
  have hG3_deg_v3 : G3.deg v3 = 0 := by
    dsimp only [G3]
    rw [MGraph.lift_deg G2 hv3u.symm hx3v3.symm hx3u.symm h2_uv3 h2_v3x3 v3, if_pos rfl]
    dsimp only [G2]
    rw [MGraph.lift_deg G1 hbv3 hx2v3.symm hx2b.symm h1_bv3 h1_v3x2 v3, if_pos rfl]
    dsimp only [G1]
    rw [MGraph.lift_deg G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) v3, if_pos rfl]
    omega
  have hG3_deg_ne : ∀ z, z ≠ v3 → G3.deg z = G.deg z := by
    intro z hz
    dsimp only [G3]
    rw [MGraph.lift_deg G2 hv3u.symm hx3v3.symm hx3u.symm h2_uv3 h2_v3x3 z, if_neg hz]
    dsimp only [G2]
    rw [MGraph.lift_deg G1 hbv3 hx2v3.symm hx2b.symm h1_bv3 h1_v3x2 z, if_neg hz]
    dsimp only [G1]
    rw [MGraph.lift_deg G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) z, if_neg hz]
  have h1_bx2 : G1.mult b x2 = 0 := by
    have hle := lift_mult_le_of_ne_ab G (v := v3) (a := a) (b := x1) (x := b) (y := x2)
      (sym2_ne_of_not_mem_left hab.symm hx1b.symm)
    change G1.mult b x2 ≤ G.mult b x2 at hle; omega
  have h2_ux3 : G2.mult u x3 = 0 := by
    have hle2 := lift_mult_le_of_ne_ab G1 (v := v3) (a := b) (b := x2) (x := u) (y := x3)
      (sym2_ne_of_not_mem_left hbu.symm hx2u.symm)
    have hle1 := lift_mult_le_of_ne_ab G (v := v3) (a := a) (b := x1) (x := u) (y := x3)
      (sym2_ne_of_not_mem_left hau.symm hx1u.symm)
    change G2.mult u x3 ≤ G1.mult u x3 at hle2
    change G1.mult u x3 ≤ G.mult u x3 at hle1; omega
  let V' := {x : V // x ≠ v3}
  let G' := G3.induceSub (fun x => x ≠ v3)
  let u' : V' := ⟨u, hv3u.symm⟩
  have hvalid' : Valid 6 G' u' := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · have := card_subtype_ne v3; omega
    · intro x hx
      have hxu : x.1 ≠ u := fun h => hx (Subtype.ext h)
      have hdeg_eq : G'.deg x = G3.deg x.1 := by
        apply induceSub_deg_eq_of_zero G3 (fun y => y ≠ v3) x
        intro y hy; push Not at hy; subst y
        exact mult_zero_of_deg_zero G3 hG3_deg_v3 x.1
      rw [hdeg_eq, hG3_deg_ne x.1 x.2]
      exact hV.hdeg x.1 hxu
    · intro x y hx hy
      have hxu : x.1 ≠ u := fun h => hx (Subtype.ext h)
      have hyu : y.1 ≠ u := fun h => hy (Subtype.ext h)
      change G3.mult x.1 y.1 ≤ 1
      have hle3 : G3.mult x.1 y.1 ≤ G2.mult x.1 y.1 :=
        lift_mult_le_of_ne_ab G2 (sym2_ne_of_ne_fst hxu hyu)
      have hle2 : G2.mult x.1 y.1 ≤ 1 :=
        lift_mult_le_one_of_zero G1 h1_bx2
          (lift_mult_le_one_of_zero G hax1 (hV.hsimp x.1 y.1 hxu hyu))
      omega
    · have hsub : G'.parClasses u' ⊆ {⟨a, hav3⟩, ⟨b, hbv3⟩} := by
        intro x hx
        have hge2 : 2 ≤ G'.mult u' x := MGraph.mem_parClasses.mp hx
        change 2 ≤ G3.mult u x.1 at hge2
        simp only [𝒯                , 𝒪                   ]
        by_contra hnab; push Not at hnab
        have hxa : x.1 ≠ a := fun h => hnab.1 (Subtype.ext h)
        have hxb : x.1 ≠ b := fun h => hnab.2 (Subtype.ext h)
        have h0 : G.mult u x.1 = 0 := by
          by_contra hne
          have : x.1 ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hne)
          rw [hNu] at this; simp [hxa, hxb, x.2] at this
        have hle2 : G2.mult u x.1 ≤ G1.mult u x.1 :=
          lift_mult_le_of_ne_ab G1 (sym2_ne_of_not_mem_left hbu.symm hx2u.symm)
        have hle1 : G1.mult u x.1 ≤ G.mult u x.1 :=
          lift_mult_le_of_ne_ab G (sym2_ne_of_not_mem_left hau.symm hx1u.symm)
        have hle3 : G3.mult u x.1 ≤ 1 := lift_mult_le_one_of_zero G2 h2_ux3 (by omega)
        omega
      have hcard2 : (G'.parClasses u').card ≤ 2 := le_trans (𝒴                   hsub) 𝔊                 
      omega
  have hsm : 𝒢            V' + G'.edgeSum < 𝒢            V + G.edgeSum := by
    dsimp only [V', G']
    have h1 := card_subtype_ne v3
    have h2 := MGraph.induceSub_edgeSum_le G3 (fun x => x ≠ v3)
    have h3 : G3.edgeSum + 2 = G2.edgeSum := MGraph.lift_edgeSum G2 hv3u.symm hx3v3.symm hx3u.symm h2_uv3 h2_v3x3
    have h4 : G2.edgeSum + 2 = G1.edgeSum := MGraph.lift_edgeSum G1 hbv3 hx2v3.symm hx2b.symm h1_bv3 h1_v3x2
    have h5 : G1.edgeSum + 2 = G.edgeSum := MGraph.lift_edgeSum G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega)
    omega
  have himm' := ih V' G' u' hsm hvalid'
  have himm3 : MImmersesComplete G3 7 :=
    immerses_of_subgraph Subtype.val Subtype.val_injective (fun _ _ => le_rfl) himm'
  have himm2 : MImmersesComplete G2 7 :=
    immerses_of_lift hv3u.symm hx3v3.symm hx3u.symm h2_uv3 h2_v3x3 himm3
  have himm1 : MImmersesComplete G1 7 :=
    immerses_of_lift hbv3 hx2v3.symm hx2b.symm h1_bv3 h1_v3x2 himm2
  exact hnot (immerses_of_lift hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) himm1)

/-- Subcase 12.2: `N(v3) = {u, a, b, x1, x2, x3}` with `a ≁ x1` and `a ≁ x2`. -/
private lemma claim12_sub2 {V : Type} [Fintype V] {G : MGraph V} {u a b v3 x1 x2 x3 : V}
    (hV : Valid 6 G u) (ih : IHAt (𝒢            V + G.edgeSum) 6)
    (hnot : ¬ MImmersesComplete G 7) (hc1 : 7 ≤ 𝒢            V)
    (hc3 : ∀ v ∈ G.nbhd u, G.deg v = 6)
    (hc5 : ∀ v ∈ G.nbhd u, ∀ w ∈ G.nbhd u, v ≠ w → 1 ≤ G.mult v w)
    (hNu : G.nbhd u = {a, b, v3})
    (hab : a ≠ b) (hav3 : a ≠ v3) (hbv3 : b ≠ v3)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3)
    (hx1u : x1 ≠ u) (hx2u : x2 ≠ u) (hx3u : x3 ≠ u)
    (hx1a : x1 ≠ a) (hx2a : x2 ≠ a) (hx3a : x3 ≠ a)
    (hx1b : x1 ≠ b) (hx2b : x2 ≠ b) (hx3b : x3 ≠ b)
    (hx1v3 : x1 ≠ v3) (hx2v3 : x2 ≠ v3) (hx3v3 : x3 ≠ v3)
    (hm_v3u : G.mult v3 u = 1) (hm_v3a : G.mult v3 a = 1) (hm_v3b : G.mult v3 b = 1)
    (hm_v3x1 : G.mult v3 x1 = 1) (hm_v3x2 : G.mult v3 x2 = 1) (hm_v3x3 : G.mult v3 x3 = 1)
    (hax1 : G.mult a x1 = 0) (hax2 : G.mult a x2 = 0) :
    False := by
  have hu_not : u ∉ G.nbhd u := MGraph.not_mem_nbhd_self G u
  have ham : a ∈ G.nbhd u := by rw [hNu]; simp
  have hbm : b ∈ G.nbhd u := by rw [hNu]; simp
  have hv3m : v3 ∈ G.nbhd u := by rw [hNu]; simp
  have hau : a ≠ u := fun h => hu_not (h ▸ ham)
  have hbu : b ≠ u := fun h => hu_not (h ▸ hbm)
  have hv3u : v3 ≠ u := fun h => hu_not (h ▸ hv3m)
  have hdeg_v3 : G.deg v3 = 6 := hc3 v3 hv3m
  have hdeg_a : G.deg a = 6 := hc3 a ham
  have hdeg_b : G.deg b = 6 := hc3 b hbm
  -- By Subcase 12.1, `b` must be adjacent to all three of `x1, x2, x3`.
  have hbx1 : 1 ≤ G.mult b x1 := by
    by_contra hlt
    exact claim12_sub1 hV ih hnot hc1 hdeg_v3 hNu hab hav3 hbv3 hx12.symm hx23 hx13
      hx2u hx1u hx3u hx2a hx1a hx3a hx2b hx1b hx3b hx2v3 hx1v3 hx3v3
      hm_v3u hm_v3a hm_v3b hm_v3x2 hm_v3x1 hm_v3x3 hax2 (by omega)
  have hbx2 : 1 ≤ G.mult b x2 := by
    by_contra hlt
    exact claim12_sub1 hV ih hnot hc1 hdeg_v3 hNu hab hav3 hbv3 hx12 hx13 hx23
      hx1u hx2u hx3u hx1a hx2a hx3a hx1b hx2b hx3b hx1v3 hx2v3 hx3v3
      hm_v3u hm_v3a hm_v3b hm_v3x1 hm_v3x2 hm_v3x3 hax1 (by omega)
  have hbx3 : 1 ≤ G.mult b x3 := by
    by_contra hlt
    exact claim12_sub1 hV ih hnot hc1 hdeg_v3 hNu hab hav3 hbv3 hx13 hx12 hx23.symm
      hx1u hx3u hx2u hx1a hx3a hx2a hx1b hx3b hx2b hx1v3 hx3v3 hx2v3
      hm_v3u hm_v3a hm_v3b hm_v3x1 hm_v3x3 hm_v3x2 hax1 (by omega)
  -- `b` has 6 distinct neighbors `{u, a, v3, x1, x2, x3}` and `deg b = 6`, so `mult u b = 1`.
  let Sb : Finset V := {u, a, v3, x1, x2, x3}
  have hSb_card : Sb.card = 6 := by
    dsimp only [Sb]
    rw [𝒞                            (by simp [hau.symm, hv3u.symm, hx1u.symm, hx2u.symm, hx3u.symm]),
      𝒞                            (by simp [hav3, hx1a.symm, hx2a.symm, hx3a.symm]),
      𝒞                            (by simp [hx1v3.symm, hx2v3.symm, hx3v3.symm]),
      𝒞                            (by simp [hx12, hx13]),
      𝒞                            (by simp [hx23]), 𝒽                    ]
  have hSb_sub : ∀ y ∈ Sb, 1 ≤ G.mult b y := by
    intro y hy
    simp only [Sb, 𝒯                , 𝒪                   ] at hy
    rcases hy with hy | hy | hy | hy | hy | hy <;> rw [hy]
    · rw [G.symm]; exact MGraph.mem_nbhd.mp hbm
    · exact hc5 b hbm a ham hab.symm
    · rw [G.symm]; omega
    · exact hbx1
    · exact hbx2
    · exact hbx3
  have hm_bu : G.mult b u = 1 :=
    (mult_eq_one_and_zero_of_deg_eq_card G b Sb hSb_sub (by omega)).1 u (by simp [Sb])
  have hm_ub : G.mult u b = 1 := by rw [G.symm]; exact hm_bu
  have hm_uv3 : G.mult u v3 = 1 := by rw [G.symm]; exact hm_v3u
  -- By Claim (9), `mult u a = 1` as well, so `G` is completely simple and `deg u = 3`!
  have hm_ua : G.mult u a = 1 :=
    claim9_no_unique_par hV ih hnot hc1 hab hav3 hbv3 hNu hm_ub hm_uv3
  have hsimp_u : ∀ w, G.mult u w ≤ 1 := by
    intro w
    by_cases hwa : w = a
    · subst hwa; omega
    · by_cases hwb : w = b
      · subst hwb; omega
      · by_cases hw3 : w = v3
        · subst hw3; omega
        · have : G.mult u w = 0 := by
            by_contra hne
            have : w ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hne)
            rw [hNu] at this; simp [hwa, hwb, hw3] at this
          omega
  have hNu_card : (G.nbhd u).card = 3 := by
    rw [hNu, 𝒞                            (by simp [hab, hav3]),
      𝒞                            (by simp [hbv3]), 𝒽                    ]
  have hdeg_u : G.deg u = 3 := by
    rw [MGraph.deg_eq_nbhd_card_of_simple_at hsimp_u, hNu_card]
  -- Since `a` is simple of degree 6 and misses `a, x1, x2`, we have `9 ≤ |V|`.
  have hcard9 : 9 ≤ 𝒢            V := by
    have hsimp_a : ∀ w, G.mult a w ≤ 1 := by
      intro w
      by_cases hwu : w = u
      · subst hwu; rw [G.symm]; omega
      · exact hV.hsimp a w hau hwu
    have hna6 : (G.nbhd a).card = 6 := by
      rw [← MGraph.deg_eq_nbhd_card_of_simple_at hsimp_a, hdeg_a]
    have hdisj : Disjoint (G.nbhd a) ({a, x1, x2} : Finset V) := by
      rw [𝕓                    ]
      intro y hy
      simp only [𝒯                , 𝒪                   ] at hy
      rcases hy with hy | hy | hy <;> rw [hy]
      · exact MGraph.not_mem_nbhd_self G a
      · intro hm; have := MGraph.mem_nbhd.mp hm; omega
      · intro hm; have := MGraph.mem_nbhd.mp hm; omega
    have htri : ({a, x1, x2} : Finset V).card = 3 := by
      rw [𝒞                            (by simp [hx1a.symm, hx2a.symm]),
        𝒞                            (by simp [hx12]), 𝒽                    ]
    have hle := 𝒴                   (𝒸                  (G.nbhd a ∪ {a, x1, x2}))
    rw [𝔒                             hdisj, 𝓦               ] at hle
    omega
  -- Four lifts: `a-v3-x1`, `b-v3-x3`, `a-u-v3`, `a-v3-x2`, then delete `{u, v3}` with special vertex `b`.
  have hm_av3 : 1 ≤ G.mult a v3 := by rw [G.symm]; omega
  let G1 := G.lift v3 a x1
  have h1_bv3 : 1 ≤ G1.mult b v3 := by
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hab.symm hbv3)
      (sym2_ne_of_not_mem_left hbv3 hx1b.symm) (sym2_ne_of_not_mem_left hab.symm hx1b.symm), G.symm]
    omega
  have h1_v3x3 : 1 ≤ G1.mult v3 x3 := by
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hx3a hx3v3)
      (sym2_ne_of_not_mem_right hx3v3 hx13.symm) (sym2_ne_of_not_mem_right hx3a hx13.symm)]
    omega
  let G2 := G1.lift v3 b x3
  have h2_au : 1 ≤ G2.mult a u := by
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hbu.symm hv3u.symm)
      (sym2_ne_of_not_mem_right hv3u.symm hx3u.symm) (sym2_ne_of_not_mem_right hbu.symm hx3u.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hau.symm hv3u.symm)
      (sym2_ne_of_not_mem_right hv3u.symm hx1u.symm) (sym2_ne_of_not_mem_right hau.symm hx1u.symm), G.symm]
    omega
  have h2_uv3 : 1 ≤ G2.mult u v3 := by
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_left hbu.symm hv3u.symm)
      (sym2_ne_of_not_mem_left hv3u.symm hx3u.symm) (sym2_ne_of_not_mem_left hbu.symm hx3u.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hau.symm hv3u.symm)
      (sym2_ne_of_not_mem_left hv3u.symm hx1u.symm) (sym2_ne_of_not_mem_left hau.symm hx1u.symm)]
    omega
  let G3 := G2.lift u a v3
  have h3_av3 : 1 ≤ G3.mult a v3 := by
    dsimp only [G3]; rw [MGraph.lift_mult_ab G2 hau hv3u.symm hav3]; omega
  have h3_v3x2 : 1 ≤ G3.mult v3 x2 := by
    dsimp only [G3]
    rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_right hx2a hx2u)
      (sym2_ne_of_not_mem_right hx2u hx2v3) (sym2_ne_of_not_mem_right hx2a hx2v3)]
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hx2b hx2v3)
      (sym2_ne_of_not_mem_right hx2v3 hx23) (sym2_ne_of_not_mem_right hx2b hx23)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hx2a hx2v3)
      (sym2_ne_of_not_mem_right hx2v3 hx12.symm) (sym2_ne_of_not_mem_right hx2a hx12.symm)]
    omega
  let G4 := G3.lift v3 a x2
  have hG4_deg_v3 : G4.deg v3 = 0 := by
    dsimp only [G4]
    rw [MGraph.lift_deg G3 hav3 hx2v3.symm hx2a.symm h3_av3 h3_v3x2 v3, if_pos rfl]
    dsimp only [G3]
    rw [MGraph.lift_deg G2 hau hv3u.symm hav3 h2_au h2_uv3 v3, if_neg hv3u]
    dsimp only [G2]
    rw [MGraph.lift_deg G1 hbv3 hx3v3.symm hx3b.symm h1_bv3 h1_v3x3 v3, if_pos rfl]
    dsimp only [G1]
    rw [MGraph.lift_deg G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) v3, if_pos rfl]
    omega
  have hG4_deg_u : G4.deg u = 1 := by
    dsimp only [G4]
    rw [MGraph.lift_deg G3 hav3 hx2v3.symm hx2a.symm h3_av3 h3_v3x2 u, if_neg hv3u.symm]
    dsimp only [G3]
    rw [MGraph.lift_deg G2 hau hv3u.symm hav3 h2_au h2_uv3 u, if_pos rfl]
    dsimp only [G2]
    rw [MGraph.lift_deg G1 hbv3 hx3v3.symm hx3b.symm h1_bv3 h1_v3x3 u, if_neg hv3u.symm]
    dsimp only [G1]
    rw [MGraph.lift_deg G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) u, if_neg hv3u.symm]
    omega
  have hG4_ub : 1 ≤ G4.mult u b := by
    dsimp only [G4]
    rw [MGraph.lift_mult_other G3 (sym2_ne_of_not_mem_left hau.symm hv3u.symm)
      (sym2_ne_of_not_mem_left hv3u.symm hx2u.symm) (sym2_ne_of_not_mem_left hau.symm hx2u.symm)]
    dsimp only [G3]
    rw [MGraph.lift_mult_other G2 (sym2_ne_of_not_mem_right hab.symm hbu)
      (sym2_ne_of_not_mem_right hbu hbv3) (sym2_ne_of_not_mem_right hab.symm hbv3)]
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_left hbu.symm hv3u.symm)
      (sym2_ne_of_not_mem_left hv3u.symm hx3u.symm) (sym2_ne_of_not_mem_left hbu.symm hx3u.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hau.symm hv3u.symm)
      (sym2_ne_of_not_mem_left hv3u.symm hx1u.symm) (sym2_ne_of_not_mem_left hau.symm hx1u.symm)]
    omega
  have hG4_u_zero : ∀ x, x ≠ b → G4.mult u x = 0 := by
    intro x hxb
    have h0 := (mult_eq_one_and_zero_of_deg_eq_card G4 u {b}
      (fun y hy => by simp only [𝒪                   ] at hy; subst hy; exact hG4_ub)
      (by simp [hG4_deg_u])).2 x (by simp [hxb])
    exact h0
  have hG4_deg_other : ∀ z, z ≠ u → z ≠ v3 → G4.deg z = G.deg z := by
    intro z hzu hzv3
    dsimp only [G4]
    rw [MGraph.lift_deg G3 hav3 hx2v3.symm hx2a.symm h3_av3 h3_v3x2 z, if_neg hzv3]
    dsimp only [G3]
    rw [MGraph.lift_deg G2 hau hv3u.symm hav3 h2_au h2_uv3 z, if_neg hzu]
    dsimp only [G2]
    rw [MGraph.lift_deg G1 hbv3 hx3v3.symm hx3b.symm h1_bv3 h1_v3x3 z, if_neg hzv3]
    dsimp only [G1]
    rw [MGraph.lift_deg G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) z, if_neg hzv3]
  have h3_ax2 : G3.mult a x2 = 0 := by
    have hle3 := lift_mult_le_of_ne_ab G2 (v := u) (a := a) (b := v3) (x := a) (y := x2)
      (sym2_ne_of_ne_snd hav3 hx2v3)
    have hle2 := lift_mult_le_of_ne_ab G1 (v := v3) (a := b) (b := x3) (x := a) (y := x2)
      (sym2_ne_of_ne_fst hab hx2b)
    have hle1 := lift_mult_le_of_ne_ab G (v := v3) (a := a) (b := x1) (x := a) (y := x2)
      (sym2_ne_of_ne_snd hx1a.symm hx12.symm)
    change G3.mult a x2 ≤ G2.mult a x2 at hle3
    change G2.mult a x2 ≤ G1.mult a x2 at hle2
    change G1.mult a x2 ≤ G.mult a x2 at hle1; omega
  let Sdel : Finset V := {u, v3}
  have hSdel_card : Sdel.card = 2 := by
    dsimp only [Sdel]; rw [𝕕                hv3u.symm]
  let V' := {x : V // x ∉ Sdel}
  let G' := G4.induceSub (fun x => x ∉ Sdel)
  let u' : V' := ⟨b, by simp [Sdel, hbu, hbv3]⟩
  have hvalid' : Valid 6 G' u' := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · have := card_subtype_notMem Sdel; omega
    · intro x hx
      have hxb : x.1 ≠ b := fun h => hx (Subtype.ext h)
      have hxu : x.1 ≠ u := fun h => x.2 (by simp [Sdel, h])
      have hxv3 : x.1 ≠ v3 := fun h => x.2 (by simp [Sdel, h])
      have hdeg_eq : G'.deg x = G4.deg x.1 := by
        apply induceSub_deg_eq_of_zero G4 (fun y => y ∉ Sdel) x
        intro y hy; push Not at hy
        simp only [Sdel, 𝒯                , 𝒪                   ] at hy
        rcases hy with rfl | rfl
        · rw [G4.symm]; exact hG4_u_zero x.1 hxb
        · exact mult_zero_of_deg_zero G4 hG4_deg_v3 x.1
      rw [hdeg_eq, hG4_deg_other x.1 hxu hxv3]
      exact hV.hdeg x.1 hxu
    · intro x y hx hy
      have hxb : x.1 ≠ b := fun h => hx (Subtype.ext h)
      have hyb : y.1 ≠ b := fun h => hy (Subtype.ext h)
      have hxu : x.1 ≠ u := fun h => x.2 (by simp [Sdel, h])
      have hyu : y.1 ≠ u := fun h => y.2 (by simp [Sdel, h])
      have hxv3 : x.1 ≠ v3 := fun h => x.2 (by simp [Sdel, h])
      have hyv3 : y.1 ≠ v3 := fun h => y.2 (by simp [Sdel, h])
      change G4.mult x.1 y.1 ≤ 1
      have hle3 : G3.mult x.1 y.1 ≤ G2.mult x.1 y.1 :=
        lift_mult_le_of_ne_ab G2 (sym2_ne_of_ne_snd hxv3 hyv3)
      have hle2 : G2.mult x.1 y.1 ≤ G1.mult x.1 y.1 :=
        lift_mult_le_of_ne_ab G1 (sym2_ne_of_ne_fst hxb hyb)
      have hle1 : G1.mult x.1 y.1 ≤ 1 :=
        lift_mult_le_one_of_zero G hax1 (hV.hsimp x.1 y.1 hxu hyu)
      exact lift_mult_le_one_of_zero G3 h3_ax2 (by omega)
    · have hsub : G'.parClasses u' ⊆ {⟨x3, by simp [Sdel, hx3u, hx3v3]⟩} := by
        intro x hx
        have hge2 : 2 ≤ G'.mult u' x := MGraph.mem_parClasses.mp hx
        change 2 ≤ G4.mult b x.1 at hge2
        simp only [𝒪                   ]
        by_contra hnx3
        have hxx3 : x.1 ≠ x3 := fun h => hnx3 (Subtype.ext h)
        have hxu : x.1 ≠ u := fun h => x.2 (by simp [Sdel, h])
        have hle4 : G4.mult b x.1 ≤ G3.mult b x.1 :=
          lift_mult_le_of_ne_ab G3 (sym2_ne_of_not_mem_left hab.symm hx2b.symm)
        have hle3 : G3.mult b x.1 ≤ G2.mult b x.1 :=
          lift_mult_le_of_ne_ab G2 (sym2_ne_of_not_mem_left hab.symm hbv3)
        have hle2 : G2.mult b x.1 ≤ G1.mult b x.1 :=
          lift_mult_le_of_ne_ab G1 (sym2_ne_of_ne_snd hx3b.symm hxx3)
        have hle1 : G1.mult b x.1 ≤ G.mult b x.1 :=
          lift_mult_le_of_ne_ab G (sym2_ne_of_not_mem_left hab.symm hx1b.symm)
        have hsimp_bx := hV.hsimp b x.1 hbu hxu
        omega
      have hcard1 : (G'.parClasses u').card ≤ 1 := by
        simpa using 𝒴                   hsub
      omega
  have hsm : 𝒢            V' + G'.edgeSum < 𝒢            V + G.edgeSum := by
    dsimp only [V', G']
    have h1 := card_subtype_notMem Sdel
    have h2 := MGraph.induceSub_edgeSum_le G4 (fun x => x ∉ Sdel)
    have h3 : G4.edgeSum + 2 = G3.edgeSum := MGraph.lift_edgeSum G3 hav3 hx2v3.symm hx2a.symm h3_av3 h3_v3x2
    have h4 : G3.edgeSum + 2 = G2.edgeSum := MGraph.lift_edgeSum G2 hau hv3u.symm hav3 h2_au h2_uv3
    have h5 : G2.edgeSum + 2 = G1.edgeSum := MGraph.lift_edgeSum G1 hbv3 hx3v3.symm hx3b.symm h1_bv3 h1_v3x3
    have h6 : G1.edgeSum + 2 = G.edgeSum := MGraph.lift_edgeSum G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega)
    omega
  have himm' := ih V' G' u' hsm hvalid'
  have himm4 : MImmersesComplete G4 7 :=
    immerses_of_subgraph Subtype.val Subtype.val_injective (fun _ _ => le_rfl) himm'
  have himm3 : MImmersesComplete G3 7 :=
    immerses_of_lift hav3 hx2v3.symm hx2a.symm h3_av3 h3_v3x2 himm4
  have himm2 : MImmersesComplete G2 7 :=
    immerses_of_lift hau hv3u.symm hav3 h2_au h2_uv3 himm3
  have himm1 : MImmersesComplete G1 7 :=
    immerses_of_lift hbv3 hx3v3.symm hx3b.symm h1_bv3 h1_v3x3 himm2
  exact hnot (immerses_of_lift hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) himm1)

/-- Subcase 12.3: `N(v3) = {u, a, b, x1, x2, x3}` with `a ≁ x1` and `a, b ~ x2, x3`. -/
private lemma claim12_sub3 {V : Type} [Fintype V] {G : MGraph V} {u a b v3 x1 x2 x3 : V}
    (hV : Valid 6 G u) (ih : IHAt (𝒢            V + G.edgeSum) 6)
    (hnot : ¬ MImmersesComplete G 7) (hc1 : 7 ≤ 𝒢            V)
    (hc3 : ∀ v ∈ G.nbhd u, G.deg v = 6) (hc4 : ∀ v, v ≠ u → G.deg v ≤ 7)
    (hc5 : ∀ v ∈ G.nbhd u, ∀ w ∈ G.nbhd u, v ≠ w → 1 ≤ G.mult v w)
    (hNu : G.nbhd u = {a, b, v3})
    (hab : a ≠ b) (hav3 : a ≠ v3) (hbv3 : b ≠ v3)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3)
    (hx1u : x1 ≠ u) (hx2u : x2 ≠ u) (hx3u : x3 ≠ u)
    (hx1a : x1 ≠ a) (hx2a : x2 ≠ a) (hx3a : x3 ≠ a)
    (hx1b : x1 ≠ b) (hx2b : x2 ≠ b) (hx3b : x3 ≠ b)
    (hx1v3 : x1 ≠ v3) (hx2v3 : x2 ≠ v3) (hx3v3 : x3 ≠ v3)
    (hm_v3u : G.mult v3 u = 1) (hm_v3a : G.mult v3 a = 1) (hm_v3b : G.mult v3 b = 1)
    (hm_v3x1 : G.mult v3 x1 = 1) (hm_v3x2 : G.mult v3 x2 = 1) (hm_v3x3 : G.mult v3 x3 = 1)
    (hax1 : G.mult a x1 = 0)
    (hax2 : 1 ≤ G.mult a x2) (hax3 : 1 ≤ G.mult a x3)
    (hbx2 : 1 ≤ G.mult b x2) (hbx3 : 1 ≤ G.mult b x3) :
    False := by
  have hu_not : u ∉ G.nbhd u := MGraph.not_mem_nbhd_self G u
  have hau : a ≠ u := fun h => hu_not (by rw [hNu, h]; simp)
  have hbu : b ≠ u := fun h => hu_not (by rw [hNu, h]; simp)
  have hv3u : v3 ≠ u := fun h => hu_not (by rw [hNu, h]; simp)
  have hdeg_v3 : G.deg v3 = 6 := hc3 v3 (by rw [hNu]; simp)
  -- By Claim (10), `x2 ≁ x3`.
  have hx2x3 : G.mult x2 x3 = 0 := by
    by_contra hne
    exact claim10_no_bad_pair hV ih hnot hc1 hc3 hc4 hc5 hab hav3 hbv3 hNu hx23 hx2u hx3u
      hax2 hbx2 (by omega) hax3 hbx3 (by omega) (Or.inl (by omega))
  -- Three lifts at `v3`: `a-v3-x1`, `x2-v3-x3`, `u-v3-b`.
  have hm_av3 : 1 ≤ G.mult a v3 := by rw [G.symm]; omega
  let G1 := G.lift v3 a x1
  have h1_x2v3 : 1 ≤ G1.mult x2 v3 := by
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hx2a hx2v3)
      (sym2_ne_of_not_mem_left hx2v3 hx12.symm) (sym2_ne_of_not_mem_left hx2a hx12.symm), G.symm]
    omega
  have h1_v3x3 : 1 ≤ G1.mult v3 x3 := by
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hx3a hx3v3)
      (sym2_ne_of_not_mem_right hx3v3 hx13.symm) (sym2_ne_of_not_mem_right hx3a hx13.symm)]
    omega
  let G2 := G1.lift v3 x2 x3
  have h2_uv3 : 1 ≤ G2.mult u v3 := by
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_left hx2u.symm hv3u.symm)
      (sym2_ne_of_not_mem_left hv3u.symm hx3u.symm) (sym2_ne_of_not_mem_left hx2u.symm hx3u.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_left hau.symm hv3u.symm)
      (sym2_ne_of_not_mem_left hv3u.symm hx1u.symm) (sym2_ne_of_not_mem_left hau.symm hx1u.symm), G.symm]
    omega
  have h2_v3b : 1 ≤ G2.mult v3 b := by
    dsimp only [G2]
    rw [MGraph.lift_mult_other G1 (sym2_ne_of_not_mem_right hx2b.symm hbv3)
      (sym2_ne_of_not_mem_right hbv3 hx3b.symm) (sym2_ne_of_not_mem_right hx2b.symm hx3b.symm)]
    dsimp only [G1]
    rw [MGraph.lift_mult_other G (sym2_ne_of_not_mem_right hab.symm hbv3)
      (sym2_ne_of_not_mem_right hbv3 hx1b.symm) (sym2_ne_of_not_mem_right hab.symm hx1b.symm)]
    omega
  let G3 := G2.lift v3 u b
  have hG3_deg_v3 : G3.deg v3 = 0 := by
    dsimp only [G3]
    rw [MGraph.lift_deg G2 hv3u.symm hbv3.symm hbu.symm h2_uv3 h2_v3b v3, if_pos rfl]
    dsimp only [G2]
    rw [MGraph.lift_deg G1 hx2v3 hx3v3.symm hx23 h1_x2v3 h1_v3x3 v3, if_pos rfl]
    dsimp only [G1]
    rw [MGraph.lift_deg G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) v3, if_pos rfl]
    omega
  have hG3_deg_ne : ∀ z, z ≠ v3 → G3.deg z = G.deg z := by
    intro z hz
    dsimp only [G3]
    rw [MGraph.lift_deg G2 hv3u.symm hbv3.symm hbu.symm h2_uv3 h2_v3b z, if_neg hz]
    dsimp only [G2]
    rw [MGraph.lift_deg G1 hx2v3 hx3v3.symm hx23 h1_x2v3 h1_v3x3 z, if_neg hz]
    dsimp only [G1]
    rw [MGraph.lift_deg G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) z, if_neg hz]
  have h1_x2x3 : G1.mult x2 x3 = 0 := by
    have hle := lift_mult_le_of_ne_ab G (v := v3) (a := a) (b := x1) (x := x2) (y := x3)
      (sym2_ne_of_not_mem_left hx2a hx12.symm)
    change G1.mult x2 x3 ≤ G.mult x2 x3 at hle; omega
  let V' := {x : V // x ≠ v3}
  let G' := G3.induceSub (fun x => x ≠ v3)
  let u' : V' := ⟨u, hv3u.symm⟩
  have hvalid' : Valid 6 G' u' := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    · have := card_subtype_ne v3; omega
    · intro x hx
      have hxu : x.1 ≠ u := fun h => hx (Subtype.ext h)
      have hdeg_eq : G'.deg x = G3.deg x.1 := by
        apply induceSub_deg_eq_of_zero G3 (fun y => y ≠ v3) x
        intro y hy; push Not at hy; subst y
        exact mult_zero_of_deg_zero G3 hG3_deg_v3 x.1
      rw [hdeg_eq, hG3_deg_ne x.1 x.2]
      exact hV.hdeg x.1 hxu
    · intro x y hx hy
      have hxu : x.1 ≠ u := fun h => hx (Subtype.ext h)
      have hyu : y.1 ≠ u := fun h => hy (Subtype.ext h)
      change G3.mult x.1 y.1 ≤ 1
      have hle3 : G3.mult x.1 y.1 ≤ G2.mult x.1 y.1 :=
        lift_mult_le_of_ne_ab G2 (sym2_ne_of_ne_fst hxu hyu)
      have hle2 : G2.mult x.1 y.1 ≤ 1 :=
        lift_mult_le_one_of_zero G1 h1_x2x3
          (lift_mult_le_one_of_zero G hax1 (hV.hsimp x.1 y.1 hxu hyu))
      omega
    · have hsub : G'.parClasses u' ⊆ {⟨a, hav3⟩, ⟨b, hbv3⟩} := by
        intro x hx
        have hge2 : 2 ≤ G'.mult u' x := MGraph.mem_parClasses.mp hx
        change 2 ≤ G3.mult u x.1 at hge2
        simp only [𝒯                , 𝒪                   ]
        by_contra hnab; push Not at hnab
        have hxa : x.1 ≠ a := fun h => hnab.1 (Subtype.ext h)
        have hxb : x.1 ≠ b := fun h => hnab.2 (Subtype.ext h)
        have h0 : G.mult u x.1 = 0 := by
          by_contra hne
          have : x.1 ∈ G.nbhd u := MGraph.mem_nbhd.mpr (𝒲                  hne)
          rw [hNu] at this; simp [hxa, hxb, x.2] at this
        have hle3 : G3.mult u x.1 ≤ G2.mult u x.1 :=
          lift_mult_le_of_ne_ab G2 (sym2_ne_of_ne_snd hbu.symm hxb)
        have hle2 : G2.mult u x.1 ≤ G1.mult u x.1 :=
          lift_mult_le_of_ne_ab G1 (sym2_ne_of_not_mem_left hx2u.symm hx3u.symm)
        have hle1 : G1.mult u x.1 ≤ G.mult u x.1 :=
          lift_mult_le_of_ne_ab G (sym2_ne_of_not_mem_left hau.symm hx1u.symm)
        omega
      have hcard2 : (G'.parClasses u').card ≤ 2 := le_trans (𝒴                   hsub) 𝔊                 
      omega
  have hsm : 𝒢            V' + G'.edgeSum < 𝒢            V + G.edgeSum := by
    dsimp only [V', G']
    have h1 := card_subtype_ne v3
    have h2 := MGraph.induceSub_edgeSum_le G3 (fun x => x ≠ v3)
    have h3 : G3.edgeSum + 2 = G2.edgeSum := MGraph.lift_edgeSum G2 hv3u.symm hbv3.symm hbu.symm h2_uv3 h2_v3b
    have h4 : G2.edgeSum + 2 = G1.edgeSum := MGraph.lift_edgeSum G1 hx2v3 hx3v3.symm hx23 h1_x2v3 h1_v3x3
    have h5 : G1.edgeSum + 2 = G.edgeSum := MGraph.lift_edgeSum G hav3 hx1v3.symm hx1a.symm hm_av3 (by omega)
    omega
  have himm' := ih V' G' u' hsm hvalid'
  have himm3 : MImmersesComplete G3 7 :=
    immerses_of_subgraph Subtype.val Subtype.val_injective (fun _ _ => le_rfl) himm'
  have himm2 : MImmersesComplete G2 7 :=
    immerses_of_lift hv3u.symm hbv3.symm hbu.symm h2_uv3 h2_v3b himm3
  have himm1 : MImmersesComplete G1 7 :=
    immerses_of_lift hx2v3 hx3v3.symm hx23 h1_x2v3 h1_v3x3 himm2
  exact hnot (immerses_of_lift hav3 hx1v3.symm hx1a.symm hm_av3 (by omega) himm1)

/-- **(12) Every `v ∈ N(u)` satisfies `|N(v)| ≤ 5`.** -/
private lemma claim12_nbhd_le5 {V : Type} [Fintype V] {G : MGraph V} {u v1 v2 v3 : V}
    (hV : Valid 6 G u) (ih : IHAt (𝒢            V + G.edgeSum) 6)
    (hnot : ¬ MImmersesComplete G 7) (hc1 : 7 ≤ 𝒢            V)
    (hc3 : ∀ v ∈ G.nbhd u, G.deg v = 6) (hc4 : ∀ v, v ≠ u → G.deg v ≤ 7)
    (hc5 : ∀ a ∈ G.nbhd u, ∀ b ∈ G.nbhd u, a ≠ b → 1 ≤ G.mult a b)
    (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
    (hNu : G.nbhd u = {v1, v2, v3}) :
    (G.nbhd v3).card ≤ 5 := by
  by_contra hgt; push Not at hgt
  have hu_not : u ∉ G.nbhd u := MGraph.not_mem_nbhd_self G u
  have hv1m : v1 ∈ G.nbhd u := by rw [hNu]; simp
  have hv2m : v2 ∈ G.nbhd u := by rw [hNu]; simp
  have hv3m : v3 ∈ G.nbhd u := by rw [hNu]; simp
  have hv1u : v1 ≠ u := fun h => hu_not (h ▸ hv1m)
  have hv2u : v2 ≠ u := fun h => hu_not (h ▸ hv2m)
  have hv3u : v3 ≠ u := fun h => hu_not (h ▸ hv3m)
  have hdeg_v3 : G.deg v3 = 6 := hc3 v3 hv3m
  have hcard_le6 : (G.nbhd v3).card ≤ 6 := hdeg_v3 ▸ MGraph.nbhd_card_le_deg G v3
  have hcard_v3 : (G.nbhd v3).card = 6 := by omega
  have hsub_tri : ({u, v1, v2} : Finset V) ⊆ G.nbhd v3 := by
    intro x hx
    simp only [𝒯                , 𝒪                   ] at hx
    rw [MGraph.mem_nbhd]
    rcases hx with hx | hx | hx <;> rw [hx]
    · rw [G.symm]; exact MGraph.mem_nbhd.mp hv3m
    · exact hc5 v3 hv3m v1 hv1m hv13.symm
    · exact hc5 v3 hv3m v2 hv2m hv23.symm
  have htri_card : ({u, v1, v2} : Finset V).card = 3 := by
    rw [𝒞                            (by simp [hv1u.symm, hv2u.symm]),
      𝒞                            (by simp [hv12]), 𝒽                    ]
  have hrem_card : (G.nbhd v3 \ {u, v1, v2}).card = 3 := by
    rw [𝔐                , 𝔡.mpr                    hsub_tri]; omega
  obtain ⟨w1, w2, w3, hw12, hw13, hw23, hrem_eq⟩ := finset_card_eq_three hrem_card
  have hw_info : ∀ w ∈ ({w1, w2, w3} : Finset V),
      w ∈ G.nbhd v3 ∧ w ≠ u ∧ w ≠ v1 ∧ w ≠ v2 ∧ w ≠ v3 := by
    intro w hw
    have hm : w ∈ G.nbhd v3 \ {u, v1, v2} := hrem_eq ▸ hw
    rw [𝓌               ] at hm
    have hnot3 := hm.2
    simp only [𝒯                , 𝒪                   , not_or] at hnot3
    have hne3 : w ≠ v3 := fun h => MGraph.not_mem_nbhd_self G v3 (h ▸ hm.1)
    exact ⟨hm.1, hnot3.1, hnot3.2.1, hnot3.2.2, hne3⟩
  obtain ⟨hw1_m, hw1u, hw1v1, hw1v2, hw1v3⟩ := hw_info w1 (by simp)
  obtain ⟨hw2_m, hw2u, hw2v1, hw2v2, hw2v3⟩ := hw_info w2 (by simp)
  obtain ⟨hw3_m, hw3u, hw3v1, hw3v2, hw3v3⟩ := hw_info w3 (by simp)
  have hm_v3_eq1 : ∀ x ∈ G.nbhd v3, G.mult v3 x = 1 :=
    (mult_eq_one_and_zero_of_deg_eq_card G v3 (G.nbhd v3)
      (fun x hx => MGraph.mem_nbhd.mp hx) (by omega)).1
  have hm_v3u : G.mult v3 u = 1 := hm_v3_eq1 u (hsub_tri (by simp))
  have hm_v3v1 : G.mult v3 v1 = 1 := hm_v3_eq1 v1 (hsub_tri (by simp))
  have hm_v3v2 : G.mult v3 v2 = 1 := hm_v3_eq1 v2 (hsub_tri (by simp))
  have hm_v3w1 : G.mult v3 w1 = 1 := hm_v3_eq1 w1 hw1_m
  have hm_v3w2 : G.mult v3 w2 = 1 := hm_v3_eq1 w2 hw2_m
  have hm_v3w3 : G.mult v3 w3 = 1 := hm_v3_eq1 w3 hw3_m
  -- Combined helper: no `a ∈ {v1, v2}` can miss any `x1 ∈ {w1, w2, w3}`.
  have hno_zero : ∀ (a b x1 x2 x3 : V),
      G.nbhd u = {a, b, v3} →
      a ≠ b → a ≠ v3 → b ≠ v3 →
      x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      x1 ≠ u → x2 ≠ u → x3 ≠ u →
      x1 ≠ a → x2 ≠ a → x3 ≠ a →
      x1 ≠ b → x2 ≠ b → x3 ≠ b →
      x1 ≠ v3 → x2 ≠ v3 → x3 ≠ v3 →
      G.mult v3 a = 1 → G.mult v3 b = 1 →
      G.mult v3 x1 = 1 → G.mult v3 x2 = 1 → G.mult v3 x3 = 1 →
      1 ≤ G.mult a x1 := by
    intro a b x1 x2 x3 hNu' hab hav3 hbv3 hx12 hx13 hx23
      hx1u hx2u hx3u hx1a hx2a hx3a hx1b hx2b hx3b hx1v3 hx2v3 hx3v3
      hm_a hm_b hm_x1 hm_x2 hm_x3
    by_contra hlt
    have hax1 : G.mult a x1 = 0 := by omega
    by_cases hax2 : G.mult a x2 = 0
    · exact claim12_sub2 hV ih hnot hc1 hc3 hc5 hNu' hab hav3 hbv3 hx12 hx13 hx23
        hx1u hx2u hx3u hx1a hx2a hx3a hx1b hx2b hx3b hx1v3 hx2v3 hx3v3
        hm_v3u hm_a hm_b hm_x1 hm_x2 hm_x3 hax1 hax2
    · by_cases hax3 : G.mult a x3 = 0
      · exact claim12_sub2 hV ih hnot hc1 hc3 hc5 hNu' hab hav3 hbv3 hx13 hx12 hx23.symm
          hx1u hx3u hx2u hx1a hx3a hx2a hx1b hx3b hx2b hx1v3 hx3v3 hx2v3
          hm_v3u hm_a hm_b hm_x1 hm_x3 hm_x2 hax1 hax3
      · by_cases hbx2 : G.mult b x2 = 0
        · exact claim12_sub1 hV ih hnot hc1 hdeg_v3 hNu' hab hav3 hbv3 hx12 hx13 hx23
            hx1u hx2u hx3u hx1a hx2a hx3a hx1b hx2b hx3b hx1v3 hx2v3 hx3v3
            hm_v3u hm_a hm_b hm_x1 hm_x2 hm_x3 hax1 hbx2
        · by_cases hbx3 : G.mult b x3 = 0
          · exact claim12_sub1 hV ih hnot hc1 hdeg_v3 hNu' hab hav3 hbv3 hx13 hx12 hx23.symm
              hx1u hx3u hx2u hx1a hx3a hx2a hx1b hx3b hx2b hx1v3 hx3v3 hx2v3
              hm_v3u hm_a hm_b hm_x1 hm_x3 hm_x2 hax1 hbx3
          · exact claim12_sub3 hV ih hnot hc1 hc3 hc4 hc5 hNu' hab hav3 hbv3 hx12 hx13 hx23
              hx1u hx2u hx3u hx1a hx2a hx3a hx1b hx2b hx3b hx1v3 hx2v3 hx3v3
              hm_v3u hm_a hm_b hm_x1 hm_x2 hm_x3 hax1 (by omega) (by omega) (by omega) (by omega)
  have hNu_sw : G.nbhd u = {v2, v1, v3} := by rw [hNu]; ext x; simp; tauto
  have h1w1 : 1 ≤ G.mult v1 w1 :=
    hno_zero v1 v2 w1 w2 w3 hNu hv12 hv13 hv23 hw12 hw13 hw23
      hw1u hw2u hw3u hw1v1 hw2v1 hw3v1 hw1v2 hw2v2 hw3v2 hw1v3 hw2v3 hw3v3
      hm_v3v1 hm_v3v2 hm_v3w1 hm_v3w2 hm_v3w3
  have h1w2 : 1 ≤ G.mult v1 w2 :=
    hno_zero v1 v2 w2 w1 w3 hNu hv12 hv13 hv23 hw12.symm hw23 hw13
      hw2u hw1u hw3u hw2v1 hw1v1 hw3v1 hw2v2 hw1v2 hw3v2 hw2v3 hw1v3 hw3v3
      hm_v3v1 hm_v3v2 hm_v3w2 hm_v3w1 hm_v3w3
  have h1w3 : 1 ≤ G.mult v1 w3 :=
    hno_zero v1 v2 w3 w1 w2 hNu hv12 hv13 hv23 hw13.symm hw23.symm hw12
      hw3u hw1u hw2u hw3v1 hw1v1 hw2v1 hw3v2 hw1v2 hw2v2 hw3v3 hw1v3 hw2v3
      hm_v3v1 hm_v3v2 hm_v3w3 hm_v3w1 hm_v3w2
  have h2w1 : 1 ≤ G.mult v2 w1 :=
    hno_zero v2 v1 w1 w2 w3 hNu_sw hv12.symm hv23 hv13 hw12 hw13 hw23
      hw1u hw2u hw3u hw1v2 hw2v2 hw3v2 hw1v1 hw2v1 hw3v1 hw1v3 hw2v3 hw3v3
      hm_v3v2 hm_v3v1 hm_v3w1 hm_v3w2 hm_v3w3
  have h2w2 : 1 ≤ G.mult v2 w2 :=
    hno_zero v2 v1 w2 w1 w3 hNu_sw hv12.symm hv23 hv13 hw12.symm hw23 hw13
      hw2u hw1u hw3u hw2v2 hw1v2 hw3v2 hw2v1 hw1v1 hw3v1 hw2v3 hw1v3 hw3v3
      hm_v3v2 hm_v3v1 hm_v3w2 hm_v3w1 hm_v3w3
  have h2w3 : 1 ≤ G.mult v2 w3 :=
    hno_zero v2 v1 w3 w1 w2 hNu_sw hv12.symm hv23 hv13 hw13.symm hw23.symm hw12
      hw3u hw1u hw2u hw3v2 hw1v2 hw2v2 hw3v1 hw1v1 hw2v1 hw3v3 hw1v3 hw2v3
      hm_v3v2 hm_v3v1 hm_v3w3 hm_v3w1 hm_v3w2
  -- Therefore `{w1, w2, w3} ⊆ (N(v1) ∩ N(v2) ∩ N(v3)) \ {u}`, contradicting Claim (11)!
  have hsubC : ({w1, w2, w3} : Finset V) ⊆ (G.nbhd v1 ∩ G.nbhd v2 ∩ G.nbhd v3).erase u := by
    intro w hw
    simp only [𝒯                , 𝒪                   ] at hw
    rw [𝒰               , 𝓽               , 𝓽               ]
    rcases hw with rfl | rfl | rfl
    · exact ⟨hw1u, ⟨MGraph.mem_nbhd.mpr h1w1, MGraph.mem_nbhd.mpr h2w1⟩, hw1_m⟩
    · exact ⟨hw2u, ⟨MGraph.mem_nbhd.mpr h1w2, MGraph.mem_nbhd.mpr h2w2⟩, hw2_m⟩
    · exact ⟨hw3u, ⟨MGraph.mem_nbhd.mpr h1w3, MGraph.mem_nbhd.mpr h2w3⟩, hw3_m⟩
  have hcard3 : ({w1, w2, w3} : Finset V).card = 3 := by
    rw [𝒞                            (by simp [hw12, hw13]),
      𝒞                            (by simp [hw23]), 𝒽                    ]
  have hc11 := claim11_common_nbhd_le2 hV ih hnot hc1 hc3 hc4 hc5 hv12 hv13 hv23 hNu
  have hle := 𝒴                   hsubC
  omega

/-- **Theorem 4 (DeVos–Kawarabayashi–Mohar–Okamura 2010):**
For `d ∈ {3, 4, 5, 6}`, every valid multigraph `(G, u)` immerses `K_{d+1}`. -/
private lemma theorem4 {d : ℕ} :
    ∀ N : ℕ, ∀ (V : Type) [Fintype V] (G : MGraph V) (u : V),
      𝒢            V + G.edgeSum = N → Valid d G u → MImmersesComplete G (d + 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih_raw =>
    intro V _ G u hN hV
    by_contra hnot
    have ih : IHAt (𝒢            V + G.edgeSum) d :=
      fun V' _ G' u' hlt hval => ih_raw (𝒢            V' + G'.edgeSum) (hN ▸ hlt) V' G' u' rfl hval
    have hc1 : d + 1 ≤ 𝒢            V := claim1_card_ge hV
    have hc3 : ∀ v ∈ G.nbhd u, G.deg v = d := claim3_deg_nbhd hV ih hnot
    have hc4 : ∀ v, v ≠ u → G.deg v ≤ d + 1 := claim4_deg_le hV ih hnot hc3
    have hc5 : ∀ a ∈ G.nbhd u, ∀ b ∈ G.nbhd u, a ≠ b → 1 ≤ G.mult a b := claim5_nbhd_clique hV ih hnot
    have hc6 : 3 ≤ (G.nbhd u).card := claim6_nbhd_ge3 hV ih hnot hc1
    have hc7 : (G.nbhd u).card ≤ d - 2 := claim7_nbhd_le hV ih hnot hc1 hc3 hc5
    obtain ⟨rfl, hNu3⟩ := claim8_d6_nbhd3 hV ih hnot hc1 hc3 hc5 hc6 hc7
    obtain ⟨v1, v2, v3, hv12, hv13, hv23, hNu⟩ := finset_card_eq_three hNu3
    have hNu_231 : G.nbhd u = {v2, v3, v1} := by rw [hNu]; ext x; simp; tauto
    have hNu_312 : G.nbhd u = {v3, v1, v2} := by rw [hNu]; ext x; simp; tauto
    have hc12_v3 : (G.nbhd v3).card ≤ 5 :=
      claim12_nbhd_le5 hV ih hnot hc1 hc3 hc4 hc5 hv12 hv13 hv23 hNu
    have hc12_v1 : (G.nbhd v1).card ≤ 5 :=
      claim12_nbhd_le5 hV ih hnot hc1 hc3 hc4 hc5 hv23 hv12.symm hv13.symm hNu_231
    have hc12_v2 : (G.nbhd v2).card ≤ 5 :=
      claim12_nbhd_le5 hV ih hnot hc1 hc3 hc4 hc5 hv13.symm hv23.symm hv12 hNu_312
    have hc12 : ∀ v ∈ G.nbhd u, (G.nbhd v).card ≤ 5 := by
      intro v hv; rw [hNu] at hv
      simp only [𝒯                , 𝒪                   ] at hv
      rcases hv with rfl | rfl | rfl
      · exact hc12_v1
      · exact hc12_v2
      · exact hc12_v3
    -- Every `v ∈ N(u)` has `deg v = 6` and `|N(v)| ≤ 5`, hence `mult u v ≥ 2` and `≤ 2` outside edges.
    let Nu := G.nbhd u
    let Ncu := insert u Nu
    let Out := 𝒜           \ Ncu
    have hNu_card : Nu.card = 3 := hNu3
    have hu_not : u ∉ Nu := MGraph.not_mem_nbhd_self G u
    have hmult_ge2 : ∀ v ∈ Nu, 2 ≤ G.mult u v := by
      intro v hv
      have hvu : v ≠ u := fun h => hu_not (h ▸ hv)
      have hdeg_v : G.deg v = 6 := hc3 v hv
      have hu_mem_nv : u ∈ G.nbhd v := by
        rw [MGraph.mem_nbhd, G.symm]; exact MGraph.mem_nbhd.mp hv
      have hsum_v : G.deg v = G.mult v u + ∑ w ∈ (G.nbhd v).erase u, G.mult v w := by
        rw [MGraph.deg_eq_sum_nbhd, ← 𝒶                    _ _ hu_mem_nv]
      have her_le : ∑ w ∈ (G.nbhd v).erase u, G.mult v w ≤ ((G.nbhd v).erase u).card := by
        calc ∑ w ∈ (G.nbhd v).erase u, G.mult v w
            ≤ ∑ _w ∈ (G.nbhd v).erase u, 1 :=
              𝒬                 (fun w hw => hV.hsimp v w hvu (𝒰.mp                hw).1)
          _ = ((G.nbhd v).erase u).card := by simp
      have hcard_er : ((G.nbhd v).erase u).card + 1 = (G.nbhd v).card := by
        rw [𝒳                        hu_mem_nv]
        have := 𝓐.mpr               ⟨u, hu_mem_nv⟩; omega
      have hnv5 : (G.nbhd v).card ≤ 5 := hc12 v hv
      rw [G.symm] at hsum_v
      omega
    have hout_le2 : ∀ v ∈ Nu, ∑ q ∈ Out, G.mult v q ≤ 2 ∧ ∑ q ∈ Out, G.mult v q ≤ G.mult u v := by
      intro v hv
      have hdeg_v : G.deg v = 6 := hc3 v hv
      have hsplit := deg_split_set G Ncu v
      have hNcu_ge : G.mult u v + 2 ≤ ∑ x ∈ Ncu, G.mult v x := by
        have h1 : ∑ x ∈ Ncu, G.mult v x = G.mult v u + ∑ x ∈ Nu, G.mult v x :=
          𝒹                 hu_not
        have h2 : ∑ x ∈ Nu, G.mult v x = G.mult v v + ∑ x ∈ Nu.erase v, G.mult v x :=
          (𝒶                    _ _ hv).symm
        have h3 : (Nu.erase v).card ≤ ∑ x ∈ Nu.erase v, G.mult v x := by
          calc (Nu.erase v).card = ∑ _x ∈ Nu.erase v, 1 := by simp
            _ ≤ ∑ x ∈ Nu.erase v, G.mult v x :=
              𝒬                 (fun x hx => hc5 v hv x (𝒰.mp                hx).2 (𝒰.mp                hx).1.symm)
        have h4 : (Nu.erase v).card = 2 := by rw [𝒳                        hv]; omega
        rw [G.symm v u] at h1
        rw [G.loopless v] at h2
        omega
      have hm2 := hmult_ge2 v hv
      dsimp only [Out]; omega
    have hsum_out6 : ∑ v ∈ Nu, ∑ q ∈ Out, G.mult v q ≤ 6 := by
      calc ∑ v ∈ Nu, ∑ q ∈ Out, G.mult v q
          ≤ ∑ _v ∈ Nu, 2 := 𝒬                 (fun v hv => (hout_le2 v hv).1)
        _ = Nu.card * 2 := by simp
        _ = 6 := by omega
    -- Lower bound `|Out| ≥ 5`, hence `|V \ N(u)| ≥ 6`.
    have hNcu_card : Ncu.card = 4 := by
      dsimp only [Ncu]; rw [𝒞                            hu_not]; omega
    have hOut_ge5 : 5 ≤ Out.card := by
      by_contra hlt; push Not at hlt
      have hOut_pos : 1 ≤ Out.card := by
        have := card_univ_sdiff Ncu; dsimp only [Out]; omega
      have hq_lb : ∀ q ∈ Out, 6 ≤ (∑ v ∈ Nu, G.mult v q) + (Out.card - 1) := by
        intro q hq
        have hqu : q ≠ u := fun h => by simp [Out, Ncu, h] at hq
        have hq_not_Nu : q ∉ Nu := fun h => by simp [Out, Ncu, h] at hq
        have hdeg_q : 6 ≤ G.deg q := hV.hdeg q hqu
        have hsplit := deg_split_set G Ncu q
        have hqu0 : G.mult q u = 0 := by
          by_contra hne
          have : q ∈ Nu := MGraph.mem_nbhd.mpr (by rw [G.symm]; exact 𝒲                  hne)
          exact hq_not_Nu this
        have hNcu_eq : ∑ x ∈ Ncu, G.mult q x = ∑ v ∈ Nu, G.mult v q := by
          dsimp only [Ncu]
          rw [𝒹                 hu_not, hqu0, zero_add]
          exact 𝒩                rfl (fun v _ => G.symm q v)
        have hOut_le : ∑ y ∈ Out, G.mult q y ≤ Out.card - 1 := by
          rw [← 𝒶                    _ _ hq, G.loopless q, zero_add]
          calc ∑ y ∈ Out.erase q, G.mult q y
              ≤ ∑ _y ∈ Out.erase q, 1 := 𝒬                 (fun y hy => by
                have hyu : y ≠ u := fun h => by
                  have hym : y ∈ Out := 𝒰.mp                hy |>.2
                  simp [Out, Ncu, h] at hym
                exact hV.hsimp q y hqu hyu)
            _ = (Out.erase q).card := by simp
            _ = Out.card - 1 := 𝒳                        hq
        dsimp only [Out] at hOut_le ⊢
        omega
      have hOut_ge4 : 4 ≤ Out.card := by
        obtain ⟨q0, hq0⟩ := 𝓐.mp               (by omega : 0 < Out.card)
        have hq0u : q0 ≠ u := fun h => by simp [Out, Ncu, h] at hq0
        have hsum_le3 : ∑ v ∈ Nu, G.mult v q0 ≤ 3 := by
          calc ∑ v ∈ Nu, G.mult v q0
              ≤ ∑ _v ∈ Nu, 1 := 𝒬                 (fun v hv =>
                hV.hsimp v q0 (fun h => hu_not (h ▸ hv)) hq0u)
            _ = Nu.card := by simp
            _ = 3 := hNu_card
        have hlb0 := hq_lb q0 hq0
        omega
      have hOut_eq4 : Out.card = 4 := by omega
      have hsum_lb : Out.card * (7 - Out.card) ≤ ∑ q ∈ Out, ∑ v ∈ Nu, G.mult v q := by
        calc Out.card * (7 - Out.card)
            = ∑ _q ∈ Out, (7 - Out.card) := by simp
          _ ≤ ∑ q ∈ Out, ∑ v ∈ Nu, G.mult v q := 𝒬                 (fun q hq => by
              have := hq_lb q hq; omega)
      rw [𝓰              , hOut_eq4] at hsum_lb
      omega
    have hcard_rem : 6 ≤ 𝒢            {x : V // x ∉ Nu} := by
      have h1 := card_subtype_notMem Nu
      have h2 := card_univ_sdiff Ncu
      dsimp only [Out] at hOut_ge5
      omega
    exact contradiction_of_star_lift hV ih hnot (by omega)
      (fun v hv => (hout_le2 v hv).2) (by dsimp only [Nu, Ncu, Out] at hsum_out6; omega) hcard_rem

/-- Main theorem inside the namespace: chromatic number `≥ t` (`3 ≤ t ≤ 7`) forces `K_t`-immersion. -/
protected theorem main_H1 : OMA.R_opg_coloring_and_immersion_R1.H1 := by
  intro t ht3 ht7 V _ G hχ
  obtain ⟨S, hSne, hSmin⟩ := exists_min_deg_of_chromatic G t (by omega) hχ
  apply immersesComplete_of_induce (S := (S : Set V))
  let W := {x : V // x ∈ (S : Set V)}
  let H : SimpleGraph W := G.induce (S : Set V)
  have hneW : Nonempty W := by
    obtain ⟨v0, hv0⟩ := hSne
    exact ⟨⟨v0, hv0⟩⟩
  have hminW : ∀ v : W, t - 1 ≤ (𝒜.filter           (H.Adj v)).card := by
    intro v
    have hcard_eq : (𝒜.filter           (H.Adj v)).card = (S.filter (G.Adj v.1)).card := by
      apply 𝔬               (fun (w : W) _ => w.1)
      · intro w hw
        rw [𝒥                ] at hw ⊢
        exact ⟨w.2, hw.2⟩
      · intro w1 _ w2 _ h
        exact Subtype.ext h
      · intro y hy
        rw [𝒥                ] at hy
        exact ⟨⟨y, hy.1⟩, 𝒥.mpr                 ⟨𝒦               _, hy.2⟩, rfl⟩
    rw [hcard_eq]
    exact hSmin v.1 v.2
  by_cases ht_eq3 : t = 3
  · subst ht_eq3
    exact immerses_three_of_min_deg H hneW hminW
  · let d := t - 1
    have hd_ge : 3 ≤ d := by omega
    have hd_le : d ≤ 6 := by omega
    have ht_eq : t = d + 1 := by omega
    rw [ht_eq]
    apply immersesComplete_of_MImmerses
    obtain ⟨u0⟩ := hneW
    have hcardW : d ≤ 𝒢            W := by
      have hdeg0 := hminW u0
      have hle := 𝒴                   (𝒸                  (𝒜.filter           (H.Adj u0)))
      rw [𝓦               ] at hle
      omega
    have hvalid : Valid d (MGraph.ofSimple H) u0 := by
      refine ⟨hd_ge, hd_le, hcardW, ?_, ?_, ?_⟩
      · intro v _
        have hdeg_eq : (MGraph.ofSimple H).deg v = (𝒜.filter           (H.Adj v)).card := by
          unfold MGraph.deg MGraph.ofSimple
          simp only [𝕄               , Nat.cast_id]
          rfl
        rw [hdeg_eq]
        exact hminW v
      · intro x y _ _
        dsimp only [MGraph.ofSimple]; split_ifs <;> omega
      · have hemp : (MGraph.ofSimple H).parClasses u0 = ∅ := by
          ext x
          simp only [MGraph.mem_parClasses, 𝓢                  , iff_false]
          dsimp only [MGraph.ofSimple]; split_ifs <;> omega
        rw [hemp, 𝓻                ]; omega
    exact theorem4 (𝒢            W + (MGraph.ofSimple H).edgeSum) W (MGraph.ofSimple H) u0 rfl hvalid

end Theorem4

end OMA.P_opg_coloring_and_immersion_H1

theorem OMA.solution : OMA.R_opg_coloring_and_immersion_R1.H1 :=
  OMA.P_opg_coloring_and_immersion_H1.main_H1
