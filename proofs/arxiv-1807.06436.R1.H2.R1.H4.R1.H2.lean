import OMAReductions.R_arxiv_1807_06436_R1_H2_R1_H4_R1
open Bool renaming and_eq_true → 𝒶,or_eq_true → 𝓯,not_eq_true' → 𝔸,eq_true_of_not_eq_false → 𝔹
open Finset renaming mem_filter → 𝒜,mem_singleton → 𝒞,univ → 𝒢,mem_insert → 𝒥,mem_erase → 𝒦,mem_univ → 𝒩,mem_map → 𝒪,mem_map_of_mem → 𝒯,mem_sdiff → 𝒰,sdiff_subset → 𝒱,mem_insert_of_mem → 𝒲,disjoint_left → 𝒳,card_le_card → 𝒴,mem_insert_self → 𝒵,card_pair → 𝒷,card_pos → 𝒸,mem_product → 𝒹,eq_of_subset_of_card_le → 𝒾,card_erase_of_mem → 𝒿,card_insert_of_notMem → 𝓃,singleton_subset_iff → 𝓇,card_union_of_disjoint → 𝓈,mem_image → 𝓊,mem_singleton_self → 𝓌,card_fin → 𝓏,mem_union → 𝓐,card_map → 𝓒,filter_subset → 𝓓,card_insert_le → 𝓗,card_image_le → 𝓙,sum_const → 𝓚,card_le_one → 𝓜,mem_of_mem_erase → 𝓠,sum_le_sum → 𝓡,card_sdiff_add_card_inter → 𝓢,card_singleton → 𝓥,sum_singleton → 𝓦,filter_subset_filter → 𝓧,subset_univ → 𝓨,sum_pair → 𝓬,add_sum_erase → 𝓰,disjoint_map → 𝓲,card_eq_two → 𝓳,union_sdiff_of_subset → 𝓹,exists_subset_card_eq → 𝓺,mem_union_right → 𝓾,eq_univ_of_card → 𝓿,inter_eq_right → 𝔀,disjoint_sdiff → 𝔁,card_eq_three → 𝔃,notMem_empty → 𝔅,erase_subset → 𝔇,card_eq_zero → 𝔈,sum_union → 𝔏,sum_congr → 𝔐,map_map → 𝔒,card → 𝔔,union_subset → 𝔙,union_empty → 𝔚,subset_union_right → 𝔛,subset_union_left → 𝔜,not_nonempty_iff_eq_empty → 𝔞,mem_union_left → 𝔟,max'_mem → 𝔡,le_max' → 𝔢,inter_subset_right → 𝔣,insert_subset_iff → 𝔤,filter_union → 𝔥,erase_insert → 𝔦,disjoint_right → 𝔧,disjoint_insert_right → 𝔨,disjoint_insert_left → 𝔩,card_union_le → 𝔪,card_image_of_injective → 𝔫,card_image_of_injOn → 𝔬,card_bij → 𝔭
open Finset.Nonempty renaming card_pos → 𝓵
open Finset.Subset renaming antisymm → 𝓖
open Fintype renaming equivFinOfCardEq → 𝓩,card_coe → 𝓶,card_fin → 𝔎
open Function renaming Injective → 𝓆
open List renaming mem_cons_self → 𝒻,pairwise_singleton → 𝓁,mem_cons → 𝓂,not_mem_nil → 𝓅,mem_cons_of_mem → 𝓉,mem_singleton → 𝓋,pairwise_cons → 𝓎,mem_toFinset → 𝓑,nodup_cons → 𝓔,all_eq_true → 𝓛,nodup_nil → 𝓣,map_cons → 𝓪,mem_map → 𝓭,sum_cons → 𝓴,pairwise_map → 𝓷,any_eq_true → 𝓸,mem_filter → 𝓻,toFinset_card_of_nodup → 𝓼,map_map → 𝔂,mem_append_right → 𝔄,pairwise_append → 𝔉,mem_append_left → 𝔊,mem_map_of_mem → 𝔍,all_cons → 𝔓,sum_nil → 𝔖,map_nil → 𝔗,toFinset_card_le → 𝔮,sum_append → 𝔯,nodup_map_iff_inj_on → 𝔰,nodup_append → 𝔱,mem_iff_getElem → 𝔲,mem_append → 𝔳,map_append → 𝔴,length_map → 𝔵,getElem_mem → 𝔶,append_of_mem → 𝔷
open List.Nodup renaming of_map → 𝓱,getElem_inj_iff → 𝔘
open Nat renaming succ_pos → 𝒬,eq_of_beq_eq_true → 𝒽,mod_lt → 𝓀,mod_eq_of_lt → 𝓍,le_of_ble_eq_true → 𝓘,lt_succ_self → 𝓫,mod_self → 𝓮


-- Credit: @devallibus

/-!
# Proof of `OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H2` (`σ(G) = 2` Non-Redundant Complement Theorem)

We prove unconditionally in Lean 4 that for every graph `G` on `n ≥ 9` vertices with
`HasSaving G 2`, `¬ HasSaving G 3`, and `∃ v₀, ¬ HasSavingAvoid v₀ G 2`, its complement `Gᶜ`
satisfies `HasSaving Gᶜ (n - 4)`.

The proof combines:
1. The lift-stable `n = 8` base theorem `OMA.H1Proof.sigma_two_compl_eight` (`ComplLiftable Gᶜ 4`).
2. Degree-`≤ 1` vertex peeling (`complLiftableN_lift_of_deg_le_one`), lifting `ComplLiftableN` from
   `m - 4 ≥ 4` to `m - 3` across either a dense block or two disjoint `C_4` blocks.
3. Exact 2-core structural refutation (`two_del_of_two_core` + `ham_path_endgame_false`) using
   degree-2 non-redundancy propagation (`nonred_of_deg_two_nbr`) at a maximum-degree vertex of
   `{v | ¬ HasSavingAvoid v G 2}`.
-/

namespace OMA.H1Proof

open SimpleGraph OMA.R_arxiv_1807_06436_R1_H2_R1 OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1

/- ============================================================================
   SECTION 1: Lift-Stable Complement Blocks, Edge-Cover Lemma & Cycle Builders
   ============================================================================ -/

abbrev IsElemN {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
  ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), 𝒢.map           f = B ∧ w = (k + 3) / 2 ∧
    ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩)

abbrev HasSavingN {n : ℕ} (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, IsElemN K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum

abbrev DenseElem {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F

abbrev C4Elem {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  w = 2 ∧ ∃ f : Fin (1 + 3) ↪ Fin n, 𝒢.map           f = B ∧
    ∀ i : Fin (1 + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (1 + 3), 𝓀          _ (𝒬            _)⟩)

abbrev LiftableElem {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  DenseElem K B w ∨ C4Elem K B w

def ComplLiftable {n : ℕ} (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, LiftableElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum

lemma isElemN_of_liftable {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w : ℕ}
    (h : LiftableElem K B w) : IsElemN K B w := by
  rcases h with hd | ⟨rfl, f, hB, hadj⟩
  · exact Or.inl hd
  · exact Or.inr ⟨1, f, hB, rfl, hadj⟩

lemma hasSavingN_of_complLiftable {n : ℕ} {K : SimpleGraph (Fin n)} {s : ℕ}
    (h : ComplLiftable K s) : HasSavingN K s := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  exact ⟨L, hpw, fun p hp => isElemN_of_liftable (hall p hp), hsum⟩

lemma liftableElem_map_of_comap {m n : ℕ} {K : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n)
    {B : Finset (Fin m)} {w : ℕ} (h : LiftableElem (K.comap f) B w) :
    LiftableElem K (B.map f) w := by
  classical
  rcases h with ⟨h3, hw, F', hF'c, hF'm⟩ | ⟨rfl, g, rfl, hadj⟩
  · let F : Finset (Sym2 (Fin n)) := F'.image (Sym2.map f)
    have hcard : (B.map f).card = B.card := 𝓒               f
    have hFle : F.card ≤ F'.card := 𝓙                   
    refine Or.inl ⟨by omega, by omega, F, by omega, fun u hu v hv huv hn => ?_⟩
    obtain ⟨i, hi, rfl⟩ := 𝒪.mp              hu
    obtain ⟨j, hj, rfl⟩ := 𝒪.mp              hv
    exact 𝓊.mpr                ⟨s(i, j), hF'm i hi j hj (fun h => huv (congrArg f h)) hn, rfl⟩
  · refine Or.inr ⟨rfl, g.trans f, ?_, fun i => hadj i⟩
    rw [𝔒             ]

lemma complLiftable_of_comap {m n : ℕ} {K : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n) {s : ℕ}
    (h : ComplLiftable (K.comap f) s) : ComplLiftable K s := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  refine ⟨L.map (fun p => (p.1.map f, p.2)), ?_, ?_, ?_⟩
  · rw [𝓷                ]
    refine hpw.imp ?_
    intro a b hd
    exact (𝓲                   f).mpr hd
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := 𝓭.mp            hp
    exact liftableElem_map_of_comap f (hall q hq)
  · have hm : (L.map (fun p => (p.1.map f, p.2))).map Prod.snd = L.map Prod.snd := by
      rw [𝔂           ]; rfl
    rwa [hm]

abbrev edgesOn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card

lemma edgesOn_le_of_cover {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (E : Finset (Sym2 (Fin n)))
    (hcov : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b → s(a, b) ∈ E) :
    edgesOn G S ≤ E.card := by
  classical
  set P := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hinj : Set.InjOn (fun p : Fin n × Fin n => (s(p.1, p.2) : Sym2 (Fin n))) ↑P := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    have hlt₁ := (𝒜.mp                 h₁).2.1
    have hlt₂ := (𝒜.mp                 h₂).2.1
    obtain ⟨rfl, rfl⟩ := sym2_pair_lt_inj hlt₁ hlt₂ heq
    rfl
  have hsub : P.image (fun p => s(p.1, p.2)) ⊆ E := by
    intro z hz
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := 𝓊.mp                hz
    obtain ⟨habS, hlt, hadj⟩ := 𝒜.mp                 hp
    obtain ⟨ha, hb⟩ := 𝒹.mp                  habS
    exact hcov a ha b hb (ne_of_lt hlt) hadj
  calc P.card = (P.image (fun p => s(p.1, p.2))).card := (𝔬                          hinj).symm
    _ ≤ E.card := 𝒴                   hsub

lemma complLiftable_of_two_del {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 8 ≤ n) {u v : Fin n} (huv : u ≠ v)
    (hedges : edgesOn G (((𝒢           : Finset (Fin n)).erase u).erase v) ≤ n - 5) :
    ComplLiftable Gᶜ (n - 4) := by
  classical
  set B := ((𝒢           : Finset (Fin n)).erase u).erase v
  have hBcard : B.card = n - 2 := by
    rw [𝒿                        (𝒦.mpr                ⟨huv.symm, 𝒩               v⟩),
        𝒿                        (𝒩               u), 𝓏              ]
    omega
  set P := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let F : Finset (Sym2 (Fin n)) := P.image (fun p => s(p.1, p.2))
  have hFle : F.card ≤ P.card := 𝓙                   
  have hP_le : P.card ≤ n - 5 := hedges
  refine ⟨[(B, n - 4)], 𝓁                       _ _, ?_, by simp⟩
  intro p hp
  rw [𝓋                 ] at hp; subst hp
  dsimp only
  refine Or.inl ⟨by omega, by omega, F, by omega, fun a ha b hb hab hnGc => ?_⟩
  have hadj : G.Adj a b := by
    by_contra hnG
    exact hnGc ((G.compl_adj a b).mpr ⟨hab, hnG⟩)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact 𝓊.mpr                ⟨(a, b), 𝒜.mpr                 ⟨𝒹.mpr                  ⟨ha, hb⟩, hlt, hadj⟩, rfl⟩
  · exact absurd rfl hab
  · rw [Sym2.eq_swap]
    exact 𝓊.mpr                ⟨(b, a), 𝒜.mpr                 ⟨𝒹.mpr                  ⟨hb, ha⟩, hgt, hadj.symm⟩, rfl⟩

lemma denseElem_compl_4set_of_single_pair {n : ℕ} (G : SimpleGraph (Fin n))
    {Q : Finset (Fin n)} (hQ4 : Q.card = 4) (x₀ y₀ : Fin n)
    (hcov : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v → s(u, v) = s(x₀, y₀)) :
    LiftableElem Gᶜ Q 2 := by
  classical
  refine Or.inl ⟨by omega, by omega, {s(x₀, y₀)}, by simp [hQ4], fun u hu v hv huv hnGc => ?_⟩
  have hadj : G.Adj u v := by
    by_contra hnG
    exact hnGc ((G.compl_adj u v).mpr ⟨huv, hnG⟩)
  rw [𝒞                   ]
  exact hcov u hu v hv huv hadj

lemma card_four_of_disj_pairs {n : ℕ} {a₀ a₁ p₀ p₁ : Fin n}
    (ha : a₀ ≠ a₁) (hp : p₀ ≠ p₁)
    (hd : Disjoint ({a₀, a₁} : Finset (Fin n)) ({p₀, p₁} : Finset (Fin n))) :
    ({a₀, a₁, p₀, p₁} : Finset (Fin n)).card = 4 := by
  have heq : ({a₀, a₁, p₀, p₁} : Finset (Fin n)) = ({a₀, a₁} : Finset (Fin n)) ∪ {p₀, p₁} := by
    ext x; simp; tauto
  rw [heq, 𝓈                             hd, 𝒷                ha, 𝒷                hp]

lemma liftableElem_compl_of_zero_cross {n : ℕ} (G : SimpleGraph (Fin n))
    {a₀ a₁ p₀ p₁ : Fin n} (ha : a₀ ≠ a₁) (hp : p₀ ≠ p₁)
    (hd : Disjoint ({a₀, a₁} : Finset (Fin n)) ({p₀, p₁} : Finset (Fin n)))
    (hcross : ∀ x ∈ ({a₀, a₁} : Finset (Fin n)), ∀ y ∈ ({p₀, p₁} : Finset (Fin n)), ¬ G.Adj x y) :
    LiftableElem Gᶜ ({a₀, a₁, p₀, p₁} : Finset (Fin n)) 2 := by
  classical
  have hcard := card_four_of_disj_pairs ha hp hd
  have ha0p0 : a₀ ≠ p₀ := by
    rintro rfl; exact 𝒳.mp                    hd (𝒵                      _ _) (𝒵                      _ _)
  have ha0p1 : a₀ ≠ p₁ := by
    rintro rfl; exact 𝒳.mp                    hd (𝒵                      _ _)
      (𝒲                        (𝓌                         _))
  have ha1p0 : a₁ ≠ p₀ := by
    rintro rfl; exact 𝒳.mp                    hd
      (𝒲                        (𝓌                         _)) (𝒵                      _ _)
  have ha1p1 : a₁ ≠ p₁ := by
    rintro rfl; exact 𝒳.mp                    hd
      (𝒲                        (𝓌                         _))
      (𝒲                        (𝓌                         _))
  by_cases hadj_a : G.Adj a₀ a₁
  · by_cases hadj_p : G.Adj p₀ p₁
    · have hc1 : Gᶜ.Adj a₀ p₀ := (G.compl_adj a₀ p₀).mpr ⟨ha0p0, hcross a₀ (by simp) p₀ (by simp)⟩
      have hc2 : Gᶜ.Adj p₀ a₁ := (G.compl_adj p₀ a₁).mpr ⟨ha1p0.symm, fun h => hcross a₁ (by simp) p₀ (by simp) h.symm⟩
      have hc3 : Gᶜ.Adj a₁ p₁ := (G.compl_adj a₁ p₁).mpr ⟨ha1p1, hcross a₁ (by simp) p₁ (by simp)⟩
      have hc4 : Gᶜ.Adj p₁ a₀ := (G.compl_adj p₁ a₀).mpr ⟨ha0p1.symm, fun h => hcross a₀ (by simp) p₁ (by simp) h.symm⟩
      let f : Fin (1 + 3) ↪ Fin n :=
        ⟨fun i => if i.1 = 0 then a₀ else if i.1 = 1 then p₀ else if i.1 = 2 then a₁ else p₁, by
          intro i j hij
          dsimp at hij
          have := i.2; have := j.2
          split_ifs at hij
          · exact Fin.ext (by omega)
          · exact absurd hij ha0p0
          · exact absurd hij ha
          · exact absurd hij ha0p1
          · exact absurd hij.symm ha0p0
          · exact Fin.ext (by omega)
          · exact absurd hij.symm ha1p0
          · exact absurd hij hp
          · exact absurd hij.symm ha
          · exact absurd hij ha1p0
          · exact Fin.ext (by omega)
          · exact absurd hij ha1p1
          · exact absurd hij.symm ha0p1
          · exact absurd hij.symm hp
          · exact absurd hij.symm ha1p1
          · exact Fin.ext (by omega)⟩
      refine Or.inr ⟨rfl, f, ?_, fun i => ?_⟩
      · ext x
        simp only [𝒪             , 𝒩              , true_and, 𝒥                , 𝒞                   ]
        constructor
        · rintro ⟨i, rfl⟩
          have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
          rcases hi with h | h | h | h
          · have : i = 0 := Fin.ext h; subst this; simp [f]
          · have : i = 1 := Fin.ext h; subst this; simp [f]
          · have : i = 2 := Fin.ext h; subst this; simp [f]
          · have : i = 3 := Fin.ext h; subst this; simp [f]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, by simp [f]⟩
          · exact ⟨2, by simp [f]⟩
          · exact ⟨1, by simp [f]⟩
          · exact ⟨3, by simp [f]⟩
      · have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
        rcases hi with h | h | h | h
        · have : i = 0 := Fin.ext h; subst this; exact hc1
        · have : i = 1 := Fin.ext h; subst this; exact hc2
        · have : i = 2 := Fin.ext h; subst this; exact hc3
        · have : i = 3 := Fin.ext h; subst this; exact hc4
    · refine denseElem_compl_4set_of_single_pair G hcard a₀ a₁ (fun u hu v hv huv hadj => ?_)
      simp only [𝒥                , 𝒞                   ] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact absurd hadj (hcross _ (by simp) _ (by simp))
      · exact absurd hadj (hcross _ (by simp) _ (by simp))
      · exact Sym2.eq_swap
      · exact absurd rfl huv
      · exact absurd hadj (hcross _ (by simp) _ (by simp))
      · exact absurd hadj (hcross _ (by simp) _ (by simp))
      · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
      · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
      · exact absurd rfl huv
      · exact absurd hadj hadj_p
      · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
      · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
      · exact absurd hadj.symm hadj_p
      · exact absurd rfl huv
  · refine denseElem_compl_4set_of_single_pair G hcard p₀ p₁ (fun u hu v hv huv hadj => ?_)
    simp only [𝒥                , 𝒞                   ] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl huv
    · exact absurd hadj hadj_a
    · exact absurd hadj (hcross _ (by simp) _ (by simp))
    · exact absurd hadj (hcross _ (by simp) _ (by simp))
    · exact absurd hadj.symm hadj_a
    · exact absurd rfl huv
    · exact absurd hadj (hcross _ (by simp) _ (by simp))
    · exact absurd hadj (hcross _ (by simp) _ (by simp))
    · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
    · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
    · exact absurd rfl huv
    · rfl
    · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
    · exact absurd hadj.symm (hcross _ (by simp) _ (by simp))
    · exact Sym2.eq_swap
    · exact absurd rfl huv

lemma liftableElem_compl_of_one_edge {n : ℕ} (G : SimpleGraph (Fin n))
    {a₀ a₁ z r : Fin n} (ha : a₀ ≠ a₁) (hp : z ≠ r)
    (hd : Disjoint ({a₀, a₁} : Finset (Fin n)) ({z, r} : Finset (Fin n)))
    (hna : ¬ G.Adj a₀ a₁) (hnzr : ¬ G.Adj z r)
    (hza0 : ¬ G.Adj z a₀) (hza1 : ¬ G.Adj z a₁) (hra1 : ¬ G.Adj r a₁) :
    LiftableElem Gᶜ ({a₀, a₁, z, r} : Finset (Fin n)) 2 := by
  have hcard := card_four_of_disj_pairs ha hp hd
  refine denseElem_compl_4set_of_single_pair G hcard r a₀ (fun u hu v hv huv hadj => ?_)
  simp only [𝒥                , 𝒞                   ] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  · exact absurd rfl huv
  · exact absurd hadj hna
  · exact absurd hadj.symm hza0
  · exact Sym2.eq_swap
  · exact absurd hadj.symm hna
  · exact absurd rfl huv
  · exact absurd hadj.symm hza1
  · exact absurd hadj.symm hra1
  · exact absurd hadj hza0
  · exact absurd hadj hza1
  · exact absurd rfl huv
  · exact absurd hadj hnzr
  · rfl
  · exact absurd hadj hra1
  · exact absurd hadj.symm hnzr
  · exact absurd rfl huv

lemma complLiftable_of_two_4sets {n : ℕ} {G : SimpleGraph (Fin n)} {B₁ B₂ : Finset (Fin n)}
    (hd : Disjoint B₁ B₂) (h₁ : LiftableElem Gᶜ B₁ 2) (h₂ : LiftableElem Gᶜ B₂ 2) :
    ComplLiftable Gᶜ 4 := by
  refine ⟨[(B₁, 2), (B₂, 2)], ?_, ?_, by simp⟩
  · rw [𝓎                 ]
    exact ⟨fun p hp => by rw [𝓋                 ] at hp; subst hp; exact hd,
      𝓁                       _ _⟩
  · intro p hp
    simp only [𝓂            , 𝓅               , or_false] at hp
    rcases hp with rfl | rfl
    · exact h₁
    · exact h₂

/- ============================================================================
   SECTION 1B: Fast Cycle & Two-Block Saving Builders + Relabeling Bijections
   ============================================================================ -/

def listGetEmb {k n : ℕ} (L : List (Fin n)) (hlen : L.length = k) (hnd : L.Nodup) :
    Fin k ↪ Fin n :=
  ⟨fun i => L[i.1]'(by omega), fun i j hij => by
    have hidx := (𝔘                          hnd).mp hij
    exact Fin.ext hidx⟩

lemma mem_map_listGetEmb {k n : ℕ} (L : List (Fin n)) (hlen : L.length = k) (hnd : L.Nodup)
    (x : Fin n) : x ∈ 𝒢.map           (listGetEmb L hlen hnd) ↔ x ∈ L := by
  simp only [𝒪             , 𝒩              , true_and, listGetEmb]
  constructor
  · rintro ⟨i, rfl⟩
    exact 𝔶                _
  · intro hx
    obtain ⟨idx, hlt, rfl⟩ := 𝔲.mp                    hx
    exact ⟨⟨idx, hlen ▸ hlt⟩, rfl⟩

lemma hasSaving_of_c6 {n : ℕ} (G : SimpleGraph (Fin n)) {v₀ v₁ v₂ v₃ v₄ v₅ : Fin n}
    (hnodup : ([v₀, v₁, v₂, v₃, v₄, v₅] : List (Fin n)).Nodup)
    (a0 : G.Adj v₀ v₁) (a1 : G.Adj v₁ v₂) (a2 : G.Adj v₂ v₃)
    (a3 : G.Adj v₃ v₄) (a4 : G.Adj v₄ v₅) (a5 : G.Adj v₅ v₀) :
    HasSavingN G 3 := by
  let f := listGetEmb [v₀, v₁, v₂, v₃, v₄, v₅] (k := 3 + 3) rfl hnodup
  refine cycle_saving_single G 3 f (fun i => ?_)
  have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by have := i.2; omega
  rcases hi with h | h | h | h | h | h
  · have : i = 0 := Fin.ext h; subst this; exact a0
  · have : i = 1 := Fin.ext h; subst this; exact a1
  · have : i = 2 := Fin.ext h; subst this; exact a2
  · have : i = 3 := Fin.ext h; subst this; exact a3
  · have : i = 4 := Fin.ext h; subst this; exact a4
  · have : i = 5 := Fin.ext h; subst this; exact a5

lemma hasSaving_of_c7 {n : ℕ} (G : SimpleGraph (Fin n)) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : Fin n}
    (hnodup : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆] : List (Fin n)).Nodup)
    (a0 : G.Adj v₀ v₁) (a1 : G.Adj v₁ v₂) (a2 : G.Adj v₂ v₃)
    (a3 : G.Adj v₃ v₄) (a4 : G.Adj v₄ v₅) (a5 : G.Adj v₅ v₆) (a6 : G.Adj v₆ v₀) :
    HasSavingN G 3 := by
  let f := listGetEmb [v₀, v₁, v₂, v₃, v₄, v₅, v₆] (k := 4 + 3) rfl hnodup
  refine cycle_saving_single G 4 f (fun i => ?_)
  have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 ∨ i.1 = 6 := by
    have := i.2; omega
  rcases hi with h | h | h | h | h | h | h
  · have : i = 0 := Fin.ext h; subst this; exact a0
  · have : i = 1 := Fin.ext h; subst this; exact a1
  · have : i = 2 := Fin.ext h; subst this; exact a2
  · have : i = 3 := Fin.ext h; subst this; exact a3
  · have : i = 4 := Fin.ext h; subst this; exact a4
  · have : i = 5 := Fin.ext h; subst this; exact a5
  · have : i = 6 := Fin.ext h; subst this; exact a6

lemma hasSaving_of_c8 {n : ℕ} (G : SimpleGraph (Fin n)) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin n}
    (hnodup : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : List (Fin n)).Nodup)
    (a0 : G.Adj v₀ v₁) (a1 : G.Adj v₁ v₂) (a2 : G.Adj v₂ v₃) (a3 : G.Adj v₃ v₄)
    (a4 : G.Adj v₄ v₅) (a5 : G.Adj v₅ v₆) (a6 : G.Adj v₆ v₇) (a7 : G.Adj v₇ v₀) :
    HasSavingN G 3 := by
  let f := listGetEmb [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] (k := 5 + 3) rfl hnodup
  have hc := cycle_saving_single G 5 f (fun i => by
    have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 ∨ i.1 = 6 ∨ i.1 = 7 := by
      have := i.2; omega
    rcases hi with h | h | h | h | h | h | h | h
    · have : i = 0 := Fin.ext h; subst this; exact a0
    · have : i = 1 := Fin.ext h; subst this; exact a1
    · have : i = 2 := Fin.ext h; subst this; exact a2
    · have : i = 3 := Fin.ext h; subst this; exact a3
    · have : i = 4 := Fin.ext h; subst this; exact a4
    · have : i = 5 := Fin.ext h; subst this; exact a5
    · have : i = 6 := Fin.ext h; subst this; exact a6
    · have : i = 7 := Fin.ext h; subst this; exact a7)
  exact hasSaving_le_of_le (by omega : 3 ≤ (5 + 3) / 2) hc

lemma hasSaving_of_k3_c4 {n : ℕ} (G : SimpleGraph (Fin n)) {x₀ x₁ x₂ y₀ y₁ y₂ y₃ : Fin n}
    (tx0 : G.Adj x₀ x₁) (tx1 : G.Adj x₁ x₂) (tx2 : G.Adj x₂ x₀)
    (cy0 : G.Adj y₀ y₁) (cy1 : G.Adj y₁ y₂) (cy2 : G.Adj y₂ y₃) (cy3 : G.Adj y₃ y₀)
    (hnd2 : ([y₀, y₁, y₂, y₃] : List (Fin n)).Nodup)
    (hdisj : Disjoint ({x₀, x₁, x₂} : Finset (Fin n)) ({y₀, y₁, y₂, y₃} : Finset (Fin n))) :
    HasSavingN G 3 := by
  obtain ⟨f1, hm1, _, hadj1⟩ := exists_tri_emb G tx0 tx1 tx2
  let f2 := listGetEmb [y₀, y₁, y₂, y₃] (k := 1 + 3) rfl hnd2
  have hm2 : 𝒢.map           f2 = {y₀, y₁, y₂, y₃} := by
    ext z
    rw [mem_map_listGetEmb]
    simp
  refine ⟨[(𝒢.map           f1, 1), (𝒢.map           f2, 2)], ?_, ?_, by simp⟩
  · rw [𝓎                 ]
    exact ⟨fun p hp => by rw [𝓋                 ] at hp; subst hp; dsimp; rwa [hm1, hm2],
      𝓁                       _ _⟩
  · intro p hp
    simp only [𝓂            , 𝓅               , or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr ⟨0, f1, rfl, rfl, hadj1⟩
    · refine Or.inr ⟨1, f2, rfl, rfl, fun i => ?_⟩
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
      rcases hi with h | h | h | h
      · have : i = 0 := Fin.ext h; subst this; exact cy0
      · have : i = 1 := Fin.ext h; subst this; exact cy1
      · have : i = 2 := Fin.ext h; subst this; exact cy2
      · have : i = 3 := Fin.ext h; subst this; exact cy3

lemma hasSaving_of_k3_c5 {n : ℕ} (G : SimpleGraph (Fin n)) {x₀ x₁ x₂ y₀ y₁ y₂ y₃ y₄ : Fin n}
    (tx0 : G.Adj x₀ x₁) (tx1 : G.Adj x₁ x₂) (tx2 : G.Adj x₂ x₀)
    (cy0 : G.Adj y₀ y₁) (cy1 : G.Adj y₁ y₂) (cy2 : G.Adj y₂ y₃)
    (cy3 : G.Adj y₃ y₄) (cy4 : G.Adj y₄ y₀)
    (hnd2 : ([y₀, y₁, y₂, y₃, y₄] : List (Fin n)).Nodup)
    (hdisj : Disjoint ({x₀, x₁, x₂} : Finset (Fin n)) ({y₀, y₁, y₂, y₃, y₄} : Finset (Fin n))) :
    HasSavingN G 3 := by
  obtain ⟨f1, hm1, _, hadj1⟩ := exists_tri_emb G tx0 tx1 tx2
  let f2 := listGetEmb [y₀, y₁, y₂, y₃, y₄] (k := 2 + 3) rfl hnd2
  have hm2 : 𝒢.map           f2 = {y₀, y₁, y₂, y₃, y₄} := by
    ext z
    rw [mem_map_listGetEmb]
    simp
  refine ⟨[(𝒢.map           f1, 1), (𝒢.map           f2, 2)], ?_, ?_, by simp⟩
  · rw [𝓎                 ]
    exact ⟨fun p hp => by rw [𝓋                 ] at hp; subst hp; dsimp; rwa [hm1, hm2],
      𝓁                       _ _⟩
  · intro p hp
    simp only [𝓂            , 𝓅               , or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr ⟨0, f1, rfl, rfl, hadj1⟩
    · refine Or.inr ⟨2, f2, rfl, rfl, fun i => ?_⟩
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 := by have := i.2; omega
      rcases hi with h | h | h | h | h
      · have : i = 0 := Fin.ext h; subst this; exact cy0
      · have : i = 1 := Fin.ext h; subst this; exact cy1
      · have : i = 2 := Fin.ext h; subst this; exact cy2
      · have : i = 3 := Fin.ext h; subst this; exact cy3
      · have : i = 4 := Fin.ext h; subst this; exact cy4

lemma hasSaving_of_d5 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {B : Finset (Fin n)} (hB5 : B.card = 5) (hedges : 8 ≤ edgesOn G B) :
    HasSavingN G 3 := by
  classical
  have hsum := two_mul_edges_add_compl_eq G B
  have hsum5 := hsum
  rw [hB5] at hsum5
  dsimp only [edgesOn] at hedges
  have hc_le : ((B ×ˢ B).filter (fun p => p.1 < p.2 ∧ Gᶜ.Adj p.1 p.2)).card + 3 ≤ B.card := by
    omega
  have helem := isElem_compl_of_edgesOn_le Gᶜ (by omega : 3 ≤ B.card) hc_le
  rw [compl_compl] at helem
  have hw3 : B.card - 2 = 3 := by omega
  rw [hw3] at helem
  exact ⟨[(B, 3)], 𝓁                       _ _, fun p hp => by
    rw [𝓋                 ] at hp; subst hp; exact helem, by simp⟩

lemma extend_emb_to_bij8 {k : ℕ} (hk : k ≤ 8) (f : Fin k ↪ Fin 8) :
    ∃ e : Fin 8 ↪ Fin 8, 𝒢.map           e = 𝒢           ∧
      ∀ i : Fin k, e ⟨i.1, by omega⟩ = f i := by
  classical
  let M := 𝒢.map           f
  let R := (𝒢           : Finset (Fin 8)) \ M
  have hMcard : M.card = k := by dsimp [M]; rw [𝓒              , 𝓏              ]
  have hRcard : R.card = 8 - k := by
    have h1 := 𝓢                                (𝒢           : Finset (Fin 8)) M
    rw [𝔀.mpr                     (𝓨                  _), 𝓏              , hMcard] at h1
    change R.card + k = 8 at h1
    omega
  let eqR : Fin (8 - k) ≃ {x : Fin 8 // x ∈ R} :=
    (𝓩                        (by rw [𝓶               , hRcard])).symm
  let g : Fin 8 → Fin 8 := fun i =>
    if hi : i.1 < k then f ⟨i.1, hi⟩ else (eqR ⟨i.1 - k, by omega⟩).1
  have hginj : 𝓆                  g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj (f.injective hij))
    · exfalso
      have hmemR := (eqR ⟨j.1 - k, by omega⟩).2
      have hmemM : f ⟨i.1, hi⟩ ∈ M := 𝒯                     f (𝒩               _)
      exact (𝒰.mp                hmemR).2 (hij ▸ hmemM)
    · exfalso
      have hmemR := (eqR ⟨i.1 - k, by omega⟩).2
      have hmemM : f ⟨j.1, hj⟩ ∈ M := 𝒯                     f (𝒩               _)
      exact (𝒰.mp                hmemR).2 (hij.symm ▸ hmemM)
    · have hsub := eqR.injective (Subtype.ext hij)
      have := Fin.mk.inj hsub
      exact Fin.ext (by omega)
  let e : Fin 8 ↪ Fin 8 := ⟨g, hginj⟩
  have hmap : 𝒢.map           e = 𝒢           := by
    apply 𝓿                     
    rw [𝓒              , 𝓏              , 𝔎               ]
  exact ⟨e, hmap, fun i => dif_pos i.2⟩

lemma edgesOn_erase2_comap_ge {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (e : Fin 8 ↪ Fin 8) (hmap : 𝒢.map           e = 𝒢          )
    [DecidableRel (G.comap e).Adj]
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v)) :
    ∀ i j : Fin 8, i ≠ j →
      4 ≤ edgesOn (G.comap e) (((𝒢           : Finset (Fin 8)).erase i).erase j) := by
  intro i j hij
  let S₀ := ((𝒢           : Finset (Fin 8)).erase i).erase j
  let S := ((𝒢           : Finset (Fin 8)).erase (e i)).erase (e j)
  have heij : e i ≠ e j := fun h => hij (e.injective h)
  have hS_eq : S₀.map e = S := by
    ext x
    simp only [S₀, S, 𝒪             , 𝒦               , 𝒩              , and_true]
    constructor
    · rintro ⟨a, ⟨haj, hai⟩, rfl⟩
      exact ⟨fun h => haj (e.injective h), fun h => hai (e.injective h)⟩
    · rintro ⟨hxej, hxei⟩
      have hxuniv : x ∈ 𝒢.map           e := by rw [hmap]; exact 𝒩               x
      obtain ⟨a, _, rfl⟩ := 𝒪.mp              hxuniv
      exact ⟨a, ⟨fun h => hxej (congrArg e h), fun h => hxei (congrArg e h)⟩, rfl⟩
  let P₀ := (S₀ ×ˢ S₀).filter (fun p => p.1 < p.2 ∧ (G.comap e).Adj p.1 p.2)
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hcard_eq : P₀.card = P.card := by
    refine 𝔭               (fun p _ => if e p.1 < e p.2 then (e p.1, e p.2) else (e p.2, e p.1))
      (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ heq => ?_) (fun q hp => ?_)
    · rcases p with ⟨a, b⟩
      obtain ⟨habS, hlt, hadj⟩ := 𝒜.mp                 hp
      obtain ⟨ha, hb⟩ := 𝒹.mp                  habS
      have haS : e a ∈ S := by rw [← hS_eq]; exact 𝒯                     e ha
      have hbS : e b ∈ S := by rw [← hS_eq]; exact 𝒯                     e hb
      have hne : e a ≠ e b := fun h => (ne_of_lt hlt) (e.injective h)
      dsimp only
      by_cases h1 : e a < e b
      · rw [if_pos h1]
        exact 𝒜.mpr                 ⟨𝒹.mpr                  ⟨haS, hbS⟩, h1, hadj⟩
      · rw [if_neg h1]
        have hgt : e b < e a := lt_of_le_of_ne (not_lt.mp h1) hne.symm
        exact 𝒜.mpr                 ⟨𝒹.mpr                  ⟨hbS, haS⟩, hgt, hadj.symm⟩
    · rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      obtain ⟨_, hlt₁, _⟩ := 𝒜.mp                 h₁
      obtain ⟨_, hlt₂, _⟩ := 𝒜.mp                 h₂
      dsimp only at heq
      split_ifs at heq with c1 c2 c2
      · obtain ⟨r1, r2⟩ := Prod.mk.inj heq
        exact Prod.ext (e.injective r1) (e.injective r2)
      · obtain ⟨r1, r2⟩ := Prod.mk.inj heq
        have h1' := e.injective r1; subst h1'
        have h2' := e.injective r2; subst h2'
        exact absurd hlt₁ (lt_asymm hlt₂)
      · obtain ⟨r1, r2⟩ := Prod.mk.inj heq
        have h1' := e.injective r1; subst h1'
        have h2' := e.injective r2; subst h2'
        exact absurd hlt₁ (lt_asymm hlt₂)
      · obtain ⟨r1, r2⟩ := Prod.mk.inj heq
        exact Prod.ext (e.injective r2) (e.injective r1)
    · rcases q with ⟨x, y⟩
      obtain ⟨hxyS, hlt, hadj⟩ := 𝒜.mp                 hp
      obtain ⟨hx, hy⟩ := 𝒹.mp                  hxyS
      rw [← hS_eq] at hx hy
      obtain ⟨a, ha, rfl⟩ := 𝒪.mp              hx
      obtain ⟨b, hb, rfl⟩ := 𝒪.mp              hy
      have hab : a ≠ b := fun h => (ne_of_lt hlt) (congrArg e h)
      rcases lt_trichotomy a b with h1 | rfl | h1
      · refine ⟨(a, b), 𝒜.mpr                 ⟨𝒹.mpr                  ⟨ha, hb⟩, h1, hadj⟩, ?_⟩
        dsimp only; rw [if_pos hlt]
      · exact absurd rfl hab
      · have hn : ¬ e b < e a := not_lt.mpr (le_of_lt hlt)
        refine ⟨(b, a), 𝒜.mpr                 ⟨𝒹.mpr                  ⟨hb, ha⟩, h1, hadj.symm⟩, ?_⟩
        dsimp only; rw [if_neg hn]
  change 4 ≤ P₀.card
  rw [hcard_eq]
  exact hno2del (e i) (e j) heij

lemma edgesOn_erase2_le_three_contra {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    {u v : Fin 8} (huv : u ≠ v) (e₁ e₂ e₃ : Sym2 (Fin 8))
    (hcov : ∀ a ∈ ((𝒢           : Finset (Fin 8)).erase u).erase v,
            ∀ b ∈ ((𝒢           : Finset (Fin 8)).erase u).erase v,
            a ≠ b → G.Adj a b → s(a, b) = e₁ ∨ s(a, b) = e₂ ∨ s(a, b) = e₃) : False := by
  let E : Finset (Sym2 (Fin 8)) := {e₁, e₂, e₃}
  have hE3 : E.card ≤ 3 :=
    (𝓗                     _ _).trans
      (Nat.add_le_add_right ((𝓗                     _ _).trans (by simp)) 1)
  have hle := edgesOn_le_of_cover G (((𝒢           : Finset (Fin 8)).erase u).erase v) E
    (fun a ha b hb hab hadj => by
      simp only [E, 𝒥                , 𝒞                   ]
      exact hcov a ha b hb hab hadj)
  have hge := hno2del u v huv
  omega

/- ============================================================================
   SECTION 2: The `C_4`-Free Branch (`¬ ∃ C_4 → False`)
   ============================================================================ -/

lemma no_dense_ge_two_of_no_c4 {G : SimpleGraph (Fin 8)}
    (hnG3 : ¬ HasSavingN G 3)
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G.Adj a₀ a₁ → G.Adj a₁ a₂ → G.Adj a₂ a₃ → G.Adj a₃ a₀ → False)
    {B : Finset (Fin 8)} {w : ℕ} (hd : DenseElem G B w) (hw2 : 2 ≤ w) : False := by
  classical
  have hw_eq : w = 2 := by
    by_contra hne
    exact hnG3 ⟨[(B, w)], 𝓁                       _ _, fun p hp => by
      rw [𝓋                 ] at hp; subst hp; exact Or.inl hd, by simp; omega⟩
  subst hw_eq
  obtain ⟨_, hBcard_eq, F, hFcard, hFmem⟩ := hd
  have hB4 : B.card = 4 := by omega
  have hF1 : F.card ≤ 1 := by omega
  let eqB : Fin 4 ≃ {x : Fin 8 // x ∈ B} :=
    (𝓩                        (by rw [𝓶               , hB4])).symm
  let x₀ := (eqB 0).1; let x₁ := (eqB 1).1; let x₂ := (eqB 2).1; let x₃ := (eqB 3).1
  have hx0 : x₀ ∈ B := (eqB 0).2; have hx1 : x₁ ∈ B := (eqB 1).2
  have hx2 : x₂ ∈ B := (eqB 2).2; have hx3 : x₃ ∈ B := (eqB 3).2
  have hn01 : x₀ ≠ x₁ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn02 : x₀ ≠ x₂ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn03 : x₀ ≠ x₃ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn12 : x₁ ≠ x₂ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn13 : x₁ ≠ x₃ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hn23 : x₂ ≠ x₃ := fun h => by have := eqB.injective (Subtype.ext h); omega
  have hat_most_one_nonedge : ∀ {a b c d : Fin 8}, a ∈ B → b ∈ B → c ∈ B → d ∈ B →
      a ≠ b → c ≠ d → (s(a, b) : Sym2 (Fin 8)) ≠ s(c, d) → ¬ G.Adj a b → G.Adj c d := by
    intro a b c d ha hb hc hd hab hcd hne hnab
    by_contra hncd
    have hsub : ({s(a, b), s(c, d)} : Finset (Sym2 (Fin 8))) ⊆ F := by
      intro z hz; simp only [𝒥                , 𝒞                   ] at hz
      rcases hz with rfl | rfl
      · exact hFmem a ha b hb hab hnab
      · exact hFmem c hc d hd hcd hncd
    have hle := 𝒴                   hsub
    rw [𝒷                hne] at hle
    omega
  by_cases ha01 : G.Adj x₀ x₁
  · by_cases ha23 : G.Adj x₂ x₃
    · by_cases ha12 : G.Adj x₁ x₂
      · by_cases ha30 : G.Adj x₃ x₀
        · exact hnoc4 x₀ x₁ x₂ x₃ (by simp [hn01, hn02, hn03, hn12, hn13, hn23]) ha01 ha12 ha23 ha30
        · have ha02 : G.Adj x₀ x₂ := hat_most_one_nonedge hx3 hx0 hx0 hx2 hn03.symm hn02
            (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn03 h1.symm; exact hn23 h1.symm) ha30
          have ha13 : G.Adj x₁ x₃ := hat_most_one_nonedge hx3 hx0 hx1 hx3 hn03.symm hn13
            (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn13 h1.symm; exact hn01 h2) ha30
          exact hnoc4 x₀ x₁ x₃ x₂ (by simp [hn01, hn03, hn02, hn13, hn12, hn23.symm]) ha01 ha13 ha23.symm ha02.symm
      · have ha02 : G.Adj x₀ x₂ := hat_most_one_nonedge hx1 hx2 hx0 hx2 hn12 hn02
          (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn01 h1.symm; exact hn12 h1) ha12
        have ha13 : G.Adj x₁ x₃ := hat_most_one_nonedge hx1 hx2 hx1 hx3 hn12 hn13
          (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hn23 h2; exact hn13 h1) ha12
        exact hnoc4 x₀ x₁ x₃ x₂ (by simp [hn01, hn03, hn02, hn13, hn12, hn23.symm]) ha01 ha13 ha23.symm ha02.symm
    · have ha02 : G.Adj x₀ x₂ := hat_most_one_nonedge hx2 hx3 hx0 hx2 hn23 hn02
        (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hn02 h1.symm; exact hn03 h2.symm) ha23
      have ha21 : G.Adj x₂ x₁ := hat_most_one_nonedge hx2 hx3 hx2 hx1 hn23 hn12.symm
        (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hn13 h2.symm; exact hn12 h1.symm) ha23
      have ha13 : G.Adj x₁ x₃ := hat_most_one_nonedge hx2 hx3 hx1 hx3 hn23 hn13
        (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hn12 h1.symm; exact hn23 h1) ha23
      have ha30 : G.Adj x₃ x₀ := hat_most_one_nonedge hx2 hx3 hx3 hx0 hn23 hn03.symm
        (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hn23 h1; exact hn02 h1.symm) ha23
      exact hnoc4 x₀ x₂ x₁ x₃ (by simp [hn02, hn01, hn03, hn12.symm, hn23, hn13]) ha02 ha21 ha13 ha30
  · have ha02 : G.Adj x₀ x₂ := hat_most_one_nonedge hx0 hx1 hx0 hx2 hn01 hn02
      (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hn12 h2; exact hn02 h1) ha01
    have ha21 : G.Adj x₂ x₁ := hat_most_one_nonedge hx0 hx1 hx2 hx1 hn01 hn12.symm
      (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn02 h1; exact hn12 h2) ha01
    have ha13 : G.Adj x₁ x₃ := hat_most_one_nonedge hx0 hx1 hx1 hx3 hn01 hn13
      (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn01 h1; exact hn03 h1) ha01
    have ha30 : G.Adj x₃ x₀ := hat_most_one_nonedge hx0 hx1 hx3 hx0 hn01 hn03.symm
      (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hn03 h1; exact hn13 h2) ha01
    exact hnoc4 x₀ x₂ x₁ x₃ (by simp [hn02, hn01, hn03, hn12.symm, hn23, hn13]) ha02 ha21 ha13 ha30

lemma exists_tri_of_isElem_one {G : SimpleGraph (Fin 8)} {B : Finset (Fin 8)}
    (h : IsElemN G B 1) :
    ∃ a b c : Fin 8, ({a, b, c} : Finset (Fin 8)) = B ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  rcases h with ⟨_, hB3_eq, F, hFc, hFm⟩ | ⟨k, f, rfl, hk, hadj⟩
  · have hB3 : B.card = 3 := by omega
    have hF0 : F = ∅ := 𝔈.mp                   (by omega)
    let eqB : Fin 3 ≃ {x : Fin 8 // x ∈ B} :=
      (𝓩                        (by rw [𝓶               , hB3])).symm
    let a := (eqB 0).1; let b := (eqB 1).1; let c := (eqB 2).1
    have hab : a ≠ b := fun h => by have := eqB.injective (Subtype.ext h); omega
    have hbc : b ≠ c := fun h => by have := eqB.injective (Subtype.ext h); omega
    have hca : c ≠ a := fun h => by have := eqB.injective (Subtype.ext h); omega
    have hclq : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      by_contra hn
      have hm := hFm x hx y hy hxy hn
      rw [hF0] at hm
      exact 𝔅                   _ hm
    refine ⟨a, b, c, ?_, hclq a (eqB 0).2 b (eqB 1).2 hab,
      hclq b (eqB 1).2 c (eqB 2).2 hbc, hclq c (eqB 2).2 a (eqB 0).2 hca⟩
    apply 𝒾                             
    · intro x hx
      simp only [𝒥                , 𝒞                   ] at hx
      rcases hx with rfl | rfl | rfl
      · exact (eqB 0).2
      · exact (eqB 1).2
      · exact (eqB 2).2
    · have hc3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
        rw [𝓃                            (by simp [hab, hca.symm]), 𝒷                hbc]
      omega
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨f 0, f 1, f 2, ?_, by simpa using hadj 0, by simpa using hadj 1, by simpa using hadj 2⟩
    ext x
    simp only [𝒥                , 𝒞                   , 𝒪             , 𝒩              , true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp

lemma classify_packing_of_no_c4 {G : SimpleGraph (Fin 8)}
    (hG2 : HasSavingN G 2) (hnG3 : ¬ HasSavingN G 3)
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G.Adj a₀ a₁ → G.Adj a₁ a₂ → G.Adj a₂ a₃ → G.Adj a₃ a₀ → False) :
    (∃ f : Fin 5 ↪ Fin 8,
      ∀ i : Fin 5, G.Adj (f i) (f ⟨(i.1 + 1) % 5, 𝓀          _ (by omega)⟩)) ∨
    (∃ f : Fin 6 ↪ Fin 8,
      G.Adj (f 0) (f 1) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 2) (f 0) ∧
      G.Adj (f 3) (f 4) ∧ G.Adj (f 4) (f 5) ∧ G.Adj (f 5) (f 3)) := by
  obtain ⟨L, hpw, hall, hsum⟩ := hG2
  have hsum2 : (L.map Prod.snd).sum = 2 := by
    by_contra hne
    exact hnG3 ⟨L, hpw, hall, by omega⟩
  rcases L with _ | ⟨p₁, L'⟩
  · simp at hsum2
  · have hp1_pos := isElem_pos (hall p₁ 𝒻                 )
    rcases L' with _ | ⟨p₂, L''⟩
    · simp only [𝓪            , 𝔗           , 𝓴            , 𝔖           , add_zero] at hsum2
      have helem1 := hall p₁ 𝒻                 
      rw [hsum2] at helem1
      rcases helem1 with hd | ⟨k, f, _, hk, hadj⟩
      · exact False.elim (no_dense_ge_two_of_no_c4 hnG3 hnoc4 hd (le_refl 2))
      · have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl
        · exfalso
          refine hnoc4 (f 0) (f 1) (f 2) (f 3) ?_
            (by simpa using hadj 0) (by simpa using hadj 1)
            (by simpa using hadj 2) (by simpa using hadj 3)
          simp [f.injective.ne]
        · exact Or.inl ⟨f, hadj⟩
    · have hp2_pos := isElem_pos (hall p₂ (𝓉                    _ 𝒻                 ))
      rcases L'' with _ | ⟨p₃, _⟩
      · simp only [𝓪            , 𝔗           , 𝓴            , 𝔖           , add_zero] at hsum2
        have hw1 : p₁.2 = 1 := by omega
        have hw2 : p₂.2 = 1 := by omega
        have he1 := hall p₁ 𝒻                 
        have he2 := hall p₂ (𝓉                    _ 𝒻                 )
        rw [hw1] at he1; rw [hw2] at he2
        obtain ⟨a₀, a₁, a₂, hB1, ha01, ha12, ha20⟩ := exists_tri_of_isElem_one he1
        obtain ⟨b₀, b₁, b₂, hB2, hb01, hb12, hb20⟩ := exists_tri_of_isElem_one he2
        rw [𝓎                 ] at hpw
        have hdisj : Disjoint ({a₀, a₁, a₂} : Finset (Fin 8)) ({b₀, b₁, b₂} : Finset (Fin 8)) := by
          rw [hB1, hB2]
          exact hpw.1 p₂ 𝒻                 
        have hnd : ([a₀, a₁, a₂, b₀, b₁, b₂] : List (Fin 8)).Nodup := by
          have ha01n := G.ne_of_adj ha01; have ha12n := G.ne_of_adj ha12; have ha20n := G.ne_of_adj ha20
          have hb01n := G.ne_of_adj hb01; have hb12n := G.ne_of_adj hb12; have hb20n := G.ne_of_adj hb20
          have hd_ne : ∀ x ∈ ({a₀, a₁, a₂} : Finset (Fin 8)),
              ∀ y ∈ ({b₀, b₁, b₂} : Finset (Fin 8)), x ≠ y :=
            fun x hx y hy h => 𝒳.mp                    hdisj hx (h ▸ hy)
          simp [ha01n, ha12n, ha20n.symm, hb01n, hb12n, hb20n.symm,
            hd_ne a₀ (by simp) b₀ (by simp), hd_ne a₀ (by simp) b₁ (by simp), hd_ne a₀ (by simp) b₂ (by simp),
            hd_ne a₁ (by simp) b₀ (by simp), hd_ne a₁ (by simp) b₁ (by simp), hd_ne a₁ (by simp) b₂ (by simp),
            hd_ne a₂ (by simp) b₀ (by simp), hd_ne a₂ (by simp) b₁ (by simp), hd_ne a₂ (by simp) b₂ (by simp)]
        let f := listGetEmb [a₀, a₁, a₂, b₀, b₁, b₂] (k := 6) rfl hnd
        exact Or.inr ⟨f, ha01, ha12, ha20, hb01, hb12, hb20⟩
      · have hp3_pos := isElem_pos
          (hall p₃ (𝓉                    _ (𝓉                    _ 𝒻                 )))
        simp only [𝓪            , 𝓴            ] at hsum2
        omega

def t1RemEdge (u : Fin 8) : Sym2 (Fin 8) :=
  if u = 0 then s(1, 2) else if u = 1 then s(0, 2) else s(0, 1)

def t2RemEdge (v : Fin 8) : Sym2 (Fin 8) :=
  if v = 3 then s(4, 5) else if v = 4 then s(3, 5) else s(3, 4)

lemma sym2_eq_t1RemEdge {u x y : Fin 8} (hu : u ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hx : x ∈ ({0, 1, 2} : Finset (Fin 8))) (hy : y ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hxu : x ≠ u) (hyu : y ≠ u) (hxy : x ≠ y) : s(x, y) = t1RemEdge u := by
  simp only [𝒥                , 𝒞                   ] at hu hx hy
  rcases hu with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxu | exact absurd rfl hyu | exact absurd rfl hxy |
      rfl | exact Sym2.eq_swap

lemma sym2_eq_t2RemEdge {v x y : Fin 8} (hv : v ∈ ({3, 4, 5} : Finset (Fin 8)))
    (hx : x ∈ ({3, 4, 5} : Finset (Fin 8))) (hy : y ∈ ({3, 4, 5} : Finset (Fin 8)))
    (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y) : s(x, y) = t2RemEdge v := by
  simp only [𝒥                , 𝒞                   ] at hv hx hy
  rcases hv with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxv | exact absurd rfl hyv | exact absurd rfl hxy |
      rfl | exact Sym2.eq_swap

lemma t1_third {x y : Fin 8} (hx : x ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hy : y ∈ ({0, 1, 2} : Finset (Fin 8))) (hxy : x ≠ y) :
    ∃ z ∈ ({0, 1, 2} : Finset (Fin 8)), z ≠ x ∧ z ≠ y := by
  simp only [𝒥                , 𝒞                   ] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨2, by simp, by decide, by decide⟩
  · exact ⟨1, by simp, by decide, by decide⟩
  · exact ⟨2, by simp, by decide, by decide⟩
  · exact absurd rfl hxy
  · exact ⟨0, by simp, by decide, by decide⟩
  · exact ⟨1, by simp, by decide, by decide⟩
  · exact ⟨0, by simp, by decide, by decide⟩
  · exact absurd rfl hxy

lemma t2_third {x y : Fin 8} (hx : x ∈ ({3, 4, 5} : Finset (Fin 8)))
    (hy : y ∈ ({3, 4, 5} : Finset (Fin 8))) (hxy : x ≠ y) :
    ∃ z ∈ ({3, 4, 5} : Finset (Fin 8)), z ≠ x ∧ z ≠ y := by
  simp only [𝒥                , 𝒞                   ] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨5, by simp, by decide, by decide⟩
  · exact ⟨4, by simp, by decide, by decide⟩
  · exact ⟨5, by simp, by decide, by decide⟩
  · exact absurd rfl hxy
  · exact ⟨3, by simp, by decide, by decide⟩
  · exact ⟨4, by simp, by decide, by decide⟩
  · exact ⟨3, by simp, by decide, by decide⟩
  · exact absurd rfl hxy

lemma fin8_part_tri (x : Fin 8) :
    x ∈ ({0, 1, 2} : Finset (Fin 8)) ∨ x ∈ ({3, 4, 5} : Finset (Fin 8)) ∨ (x = 6 ∨ x = 7) := by
  fin_cases x <;> simp

lemma twok3_del_contra {G₀ : SimpleGraph (Fin 8)} [DecidableRel G₀.Adj]
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G₀ (((𝒢           : Finset (Fin 8)).erase u).erase v))
    {u v : Fin 8} (hu : u ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hv : v ∈ ({3, 4, 5} : Finset (Fin 8))) (e_extra : Sym2 (Fin 8))
    (hrest : ∀ x y : Fin 8, x ≠ u → x ≠ v → y ≠ u → y ≠ v → x ≠ y → G₀.Adj x y →
      ¬ (x ∈ ({0, 1, 2} : Finset (Fin 8)) ∧ y ∈ ({0, 1, 2} : Finset (Fin 8))) →
      ¬ (x ∈ ({3, 4, 5} : Finset (Fin 8)) ∧ y ∈ ({3, 4, 5} : Finset (Fin 8))) →
      s(x, y) = e_extra) : False := by
  have huv : u ≠ v := by
    simp only [𝒥                , 𝒞                   ] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
  refine edgesOn_erase2_le_three_contra hno2del huv (t1RemEdge u) (t2RemEdge v) e_extra
    (fun x hx y hy hxy hadj => ?_)
  obtain ⟨hxv, hxu_er⟩ := 𝒦.mp                hx
  obtain ⟨hxu, _⟩ := 𝒦.mp                hxu_er
  obtain ⟨hyv, hyu_er⟩ := 𝒦.mp                hy
  obtain ⟨hyu, _⟩ := 𝒦.mp                hyu_er
  by_cases ht1 : x ∈ ({0, 1, 2} : Finset (Fin 8)) ∧ y ∈ ({0, 1, 2} : Finset (Fin 8))
  · exact Or.inl (sym2_eq_t1RemEdge hu ht1.1 ht1.2 hxu hyu hxy)
  · by_cases ht2 : x ∈ ({3, 4, 5} : Finset (Fin 8)) ∧ y ∈ ({3, 4, 5} : Finset (Fin 8))
    · exact Or.inr (Or.inl (sym2_eq_t2RemEdge hv ht2.1 ht2.2 hxv hyv hxy))
    · exact Or.inr (Or.inr (hrest x y hxu hxv hyu hyv hxy hadj ht1 ht2))

lemma nodup4_of_mem_parts {a b c d : Fin 8}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ([a, b, c, d] : List (Fin 8)).Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

lemma nodup6_explicit {v₀ v₁ v₂ v₃ v₄ v₅ : Fin 8}
    (n01 : v₀ ≠ v₁) (n02 : v₀ ≠ v₂) (n03 : v₀ ≠ v₃) (n04 : v₀ ≠ v₄) (n05 : v₀ ≠ v₅)
    (n12 : v₁ ≠ v₂) (n13 : v₁ ≠ v₃) (n14 : v₁ ≠ v₄) (n15 : v₁ ≠ v₅)
    (n23 : v₂ ≠ v₃) (n24 : v₂ ≠ v₄) (n25 : v₂ ≠ v₅)
    (n34 : v₃ ≠ v₄) (n35 : v₃ ≠ v₅) (n45 : v₄ ≠ v₅) :
    ([v₀, v₁, v₂, v₃, v₄, v₅] : List (Fin 8)).Nodup := by
  simp [n01, n02, n03, n04, n05, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45]

lemma ne_of_t1_t2 {a b : Fin 8} (ha : a ∈ ({0, 1, 2} : Finset (Fin 8)))
    (hb : b ∈ ({3, 4, 5} : Finset (Fin 8))) : a ≠ b := by
  simp only [𝒥                , 𝒞                   ] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

lemma ne_of_t1_r {a r : Fin 8} (ha : a ∈ ({0, 1, 2} : Finset (Fin 8))) (hr : r = 6 ∨ r = 7) :
    a ≠ r := by
  simp only [𝒥                , 𝒞                   ] at ha
  rcases ha with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> decide

lemma ne_of_t2_r {b r : Fin 8} (hb : b ∈ ({3, 4, 5} : Finset (Fin 8))) (hr : r = 6 ∨ r = 7) :
    b ≠ r := by
  simp only [𝒥                , 𝒞                   ] at hb
  rcases hb with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> decide

lemma twok3_std_false {G₀ : SimpleGraph (Fin 8)} [DecidableRel G₀.Adj]
    (hnG3 : ¬ HasSavingN G₀ 3)
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G₀.Adj a₀ a₁ → G₀.Adj a₁ a₂ → G₀.Adj a₂ a₃ → G₀.Adj a₃ a₀ → False)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G₀ (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (ht01 : G₀.Adj 0 1) (ht12 : G₀.Adj 1 2) (ht20 : G₀.Adj 2 0)
    (ht34 : G₀.Adj 3 4) (ht45 : G₀.Adj 4 5) (ht53 : G₀.Adj 5 3) : False := by
  classical
  have hclq1 : ∀ {x y : Fin 8}, x ∈ ({0, 1, 2} : Finset (Fin 8)) →
      y ∈ ({0, 1, 2} : Finset (Fin 8)) → x ≠ y → G₀.Adj x y :=
    fun hx hy hxy => adj_of_both_mem_tri G₀ ht01 ht12 ht20 hx hy hxy
  have hclq2 : ∀ {x y : Fin 8}, x ∈ ({3, 4, 5} : Finset (Fin 8)) →
      y ∈ ({3, 4, 5} : Finset (Fin 8)) → x ≠ y → G₀.Adj x y :=
    fun hx hy hxy => adj_of_both_mem_tri G₀ ht34 ht45 ht53 hx hy hxy
  have hcross_uniq : ∀ {a₁ a₂ b₁ b₂ : Fin 8},
      a₁ ∈ ({0, 1, 2} : Finset (Fin 8)) → a₂ ∈ ({0, 1, 2} : Finset (Fin 8)) →
      b₁ ∈ ({3, 4, 5} : Finset (Fin 8)) → b₂ ∈ ({3, 4, 5} : Finset (Fin 8)) →
      G₀.Adj a₁ b₁ → G₀.Adj a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hadj1 hadj2
    by_cases ha : a₁ = a₂
    · subst ha
      refine ⟨rfl, ?_⟩
      by_contra hb
      obtain ⟨b₃, hb3, hb31, hb32⟩ := t2_third hb1 hb2 hb
      exact hnoc4 a₁ b₁ b₃ b₂
        (nodup4_of_mem_parts (ne_of_t1_t2 ha1 hb1) (ne_of_t1_t2 ha1 hb3) (ne_of_t1_t2 ha1 hb2)
          hb31.symm hb hb32)
        hadj1 (hclq2 hb1 hb3 hb31.symm) (hclq2 hb3 hb2 hb32) hadj2.symm
    · by_cases hb : b₁ = b₂
      · subst hb
        exfalso
        obtain ⟨a₃, ha3, ha31, ha32⟩ := t1_third ha1 ha2 ha
        exact hnoc4 b₁ a₁ a₃ a₂
          (nodup4_of_mem_parts (ne_of_t1_t2 ha1 hb1).symm (ne_of_t1_t2 ha3 hb1).symm
            (ne_of_t1_t2 ha2 hb1).symm ha31.symm ha ha32)
          hadj1.symm (hclq1 ha1 ha3 ha31.symm) (hclq1 ha3 ha2 ha32) hadj2
      · exfalso
        exact hnoc4 a₁ b₁ b₂ a₂
          (nodup4_of_mem_parts (ne_of_t1_t2 ha1 hb1) (ne_of_t1_t2 ha1 hb2) ha
            hb (ne_of_t1_t2 ha2 hb1).symm (ne_of_t1_t2 ha2 hb2).symm)
          hadj1 (hclq2 hb1 hb2 hb) hadj2.symm (hclq1 ha2 ha1 (Ne.symm ha))
  have hr_t1_uniq : ∀ {r a₁ a₂ : Fin 8}, (r = 6 ∨ r = 7) →
      a₁ ∈ ({0, 1, 2} : Finset (Fin 8)) → a₂ ∈ ({0, 1, 2} : Finset (Fin 8)) →
      G₀.Adj r a₁ → G₀.Adj r a₂ → a₁ = a₂ := by
    intro r a₁ a₂ hr ha1 ha2 h1 h2
    by_contra hne
    obtain ⟨a₃, ha3, ha31, ha32⟩ := t1_third ha1 ha2 hne
    exact hnoc4 r a₁ a₃ a₂
      (nodup4_of_mem_parts (ne_of_t1_r ha1 hr).symm (ne_of_t1_r ha3 hr).symm
        (ne_of_t1_r ha2 hr).symm ha31.symm hne ha32)
      h1 (hclq1 ha1 ha3 ha31.symm) (hclq1 ha3 ha2 ha32) h2.symm
  have hr_t2_uniq : ∀ {r b₁ b₂ : Fin 8}, (r = 6 ∨ r = 7) →
      b₁ ∈ ({3, 4, 5} : Finset (Fin 8)) → b₂ ∈ ({3, 4, 5} : Finset (Fin 8)) →
      G₀.Adj r b₁ → G₀.Adj r b₂ → b₁ = b₂ := by
    intro r b₁ b₂ hr hb1 hb2 h1 h2
    by_contra hne
    obtain ⟨b₃, hb3, hb31, hb32⟩ := t2_third hb1 hb2 hne
    exact hnoc4 r b₁ b₃ b₂
      (nodup4_of_mem_parts (ne_of_t2_r hb1 hr).symm (ne_of_t2_r hb3 hr).symm
        (ne_of_t2_r hb2 hr).symm hb31.symm hne hb32)
      h1 (hclq2 hb1 hb3 hb31.symm) (hclq2 hb3 hb2 hb32) h2.symm
  have h_no_r_both_and_disj_bridge : ∀ {r a b a' b' : Fin 8}, (r = 6 ∨ r = 7) →
      a ∈ ({0, 1, 2} : Finset (Fin 8)) → a' ∈ ({0, 1, 2} : Finset (Fin 8)) →
      b ∈ ({3, 4, 5} : Finset (Fin 8)) → b' ∈ ({3, 4, 5} : Finset (Fin 8)) →
      a ≠ a' → b ≠ b' → G₀.Adj r a → G₀.Adj r b → G₀.Adj a' b' → False := by
    intro r a b a' b' hr ha ha' hb hb' haa' hbb' hra hrb hab'
    obtain ⟨a₃, ha3, ha3a, ha3a'⟩ := t1_third ha ha' haa'
    refine hnG3 (hasSaving_of_c6 G₀ ?_ hra (hclq1 ha ha3 ha3a.symm) (hclq1 ha3 ha' ha3a')
      hab' (hclq2 hb' hb hbb'.symm) hrb.symm)
    exact nodup6_explicit
      (ne_of_t1_r ha hr).symm (ne_of_t1_r ha3 hr).symm (ne_of_t1_r ha' hr).symm
      (ne_of_t2_r hb' hr).symm (ne_of_t2_r hb hr).symm
      ha3a.symm haa' (ne_of_t1_t2 ha hb') (ne_of_t1_t2 ha hb)
      ha3a' (ne_of_t1_t2 ha3 hb') (ne_of_t1_t2 ha3 hb)
      (ne_of_t1_t2 ha' hb') (ne_of_t1_t2 ha' hb) hbb'.symm
  -- Representative selectors for the ≤1 bridge and ≤1 neighbor of 6, 7 in T₁, T₂
  have hex_br : ∃ a_br ∈ ({0, 1, 2} : Finset (Fin 8)), ∃ b_br ∈ ({3, 4, 5} : Finset (Fin 8)),
      ∀ a ∈ ({0, 1, 2} : Finset (Fin 8)), ∀ b ∈ ({3, 4, 5} : Finset (Fin 8)),
        G₀.Adj a b → a = a_br ∧ b = b_br := by
    by_cases h : ∃ a ∈ ({0, 1, 2} : Finset (Fin 8)), ∃ b ∈ ({3, 4, 5} : Finset (Fin 8)), G₀.Adj a b
    · obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := h
      exact ⟨a₀, ha₀, b₀, hb₀, fun a ha b hb hab => hcross_uniq ha ha₀ hb hb₀ hab hab₀⟩
    · push Not at h
      exact ⟨0, by simp, 3, by simp, fun a ha b hb hab => False.elim (h a ha b hb hab)⟩
  obtain ⟨a_br, ha_br, b_br, hb_br, hbr⟩ := hex_br
  have hex_r_nb : ∀ r : Fin 8, r = 6 ∨ r = 7 →
      (∃ a_r ∈ ({0, 1, 2} : Finset (Fin 8)), ∀ a ∈ ({0, 1, 2} : Finset (Fin 8)), G₀.Adj r a → a = a_r) ∧
      (∃ b_r ∈ ({3, 4, 5} : Finset (Fin 8)), ∀ b ∈ ({3, 4, 5} : Finset (Fin 8)), G₀.Adj r b → b = b_r) := by
    intro r hr
    constructor
    · by_cases h : ∃ a ∈ ({0, 1, 2} : Finset (Fin 8)), G₀.Adj r a
      · obtain ⟨a₀, ha₀, hra₀⟩ := h
        exact ⟨a₀, ha₀, fun a ha hra => hr_t1_uniq hr ha ha₀ hra hra₀⟩
      · push Not at h
        exact ⟨a_br, ha_br, fun a ha hra => False.elim (h a ha hra)⟩
    · by_cases h : ∃ b ∈ ({3, 4, 5} : Finset (Fin 8)), G₀.Adj r b
      · obtain ⟨b₀, hb₀, hrb₀⟩ := h
        exact ⟨b₀, hb₀, fun b hb hrb => hr_t2_uniq hr hb hb₀ hrb hrb₀⟩
      · push Not at h
        exact ⟨b_br, hb_br, fun b hb hrb => False.elim (h b hb hrb)⟩
  obtain ⟨⟨a₆, ha₆, h6a⟩, ⟨b₆, hb₆, h6b⟩⟩ := hex_r_nb 6 (Or.inl rfl)
  obtain ⟨⟨a₇, ha₇, h7a⟩, ⟨b₇, hb₇, h7b⟩⟩ := hex_r_nb 7 (Or.inr rfl)
  -- Helper classifying any non-internal edge `(x, y)` in `(univ.erase u).erase v`
  have hnon_int_cases : ∀ {x y : Fin 8}, G₀.Adj x y →
      ¬ (x ∈ ({0, 1, 2} : Finset (Fin 8)) ∧ y ∈ ({0, 1, 2} : Finset (Fin 8))) →
      ¬ (x ∈ ({3, 4, 5} : Finset (Fin 8)) ∧ y ∈ ({3, 4, 5} : Finset (Fin 8))) →
      (s(x, y) = s(a_br, b_br) ∧ G₀.Adj a_br b_br) ∨
      (s(x, y) = s(6, a₆) ∧ G₀.Adj 6 a₆) ∨ (s(x, y) = s(6, b₆) ∧ G₀.Adj 6 b₆) ∨
      (s(x, y) = s(7, a₇) ∧ G₀.Adj 7 a₇) ∨ (s(x, y) = s(7, b₇) ∧ G₀.Adj 7 b₇) ∨
      (s(x, y) = s(6, 7) ∧ G₀.Adj 6 7) := by
    intro x y hxy hnt1 hnt2
    have hneq := G₀.ne_of_adj hxy
    rcases fin8_part_tri x with hx1 | hx2 | hxr <;> rcases fin8_part_tri y with hy1 | hy2 | hyr
    · exact absurd ⟨hx1, hy1⟩ hnt1
    · obtain ⟨rfl, rfl⟩ := hbr x hx1 y hy2 hxy
      exact Or.inl ⟨rfl, hxy⟩
    · rcases hyr with rfl | rfl
      · have rfl_x := h6a x hx1 hxy.symm; subst rfl_x
        exact Or.inr (Or.inl ⟨Sym2.eq_swap, hxy.symm⟩)
      · have rfl_x := h7a x hx1 hxy.symm; subst rfl_x
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hxy.symm⟩)))
    · obtain ⟨rfl, rfl⟩ := hbr y hy1 x hx2 hxy.symm
      exact Or.inl ⟨Sym2.eq_swap, hxy.symm⟩
    · exact absurd ⟨hx2, hy2⟩ hnt2
    · rcases hyr with rfl | rfl
      · have rfl_x := h6b x hx2 hxy.symm; subst rfl_x
        exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hxy.symm⟩))
      · have rfl_x := h7b x hx2 hxy.symm; subst rfl_x
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hxy.symm⟩))))
    · rcases hxr with rfl | rfl
      · have rfl_y := h6a y hy1 hxy; subst rfl_y
        exact Or.inr (Or.inl ⟨rfl, hxy⟩)
      · have rfl_y := h7a y hy1 hxy; subst rfl_y
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hxy⟩)))
    · rcases hxr with rfl | rfl
      · have rfl_y := h6b y hy2 hxy; subst rfl_y
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hxy⟩))
      · have rfl_y := h7b y hy2 hxy; subst rfl_y
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hxy⟩))))
    · rcases hxr with rfl | rfl <;> rcases hyr with rfl | rfl
      · exact absurd rfl hneq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hxy⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, hxy.symm⟩))))
      · exact absurd rfl hneq
  by_cases h67 : G₀.Adj 6 7
  · -- When 6 ~ 7: 6 and 7 cannot touch distinct vertices in T₁ or in T₂
    have ha67_eq : G₀.Adj 6 a₆ → G₀.Adj 7 a₇ → a₆ = a₇ := by
      intro h1 h2
      by_contra hne
      exact hnoc4 6 a₆ a₇ 7
        (nodup4_of_mem_parts (ne_of_t1_r ha₆ (Or.inl rfl)).symm
          (ne_of_t1_r ha₇ (Or.inl rfl)).symm (by decide) hne
          (ne_of_t1_r ha₆ (Or.inr rfl)) (ne_of_t1_r ha₇ (Or.inr rfl)))
        h1 (hclq1 ha₆ ha₇ hne) h2.symm h67.symm
    have hb67_eq : G₀.Adj 6 b₆ → G₀.Adj 7 b₇ → b₆ = b₇ := by
      intro h1 h2
      by_contra hne
      exact hnoc4 6 b₆ b₇ 7
        (nodup4_of_mem_parts (ne_of_t2_r hb₆ (Or.inl rfl)).symm
          (ne_of_t2_r hb₇ (Or.inl rfl)).symm (by decide) hne
          (ne_of_t2_r hb₆ (Or.inr rfl)) (ne_of_t2_r hb₇ (Or.inr rfl)))
        h1 (hclq2 hb₆ hb₇ hne) h2.symm h67.symm
    -- Also cannot have 6 ~ a, 7 ~ b (or 7 ~ a, 6 ~ b) AND bridge a_br ~ b_br!
    have hno_67_bridge : ∀ {r₁ r₂ a b : Fin 8},
        ((r₁ = 6 ∧ r₂ = 7) ∨ (r₁ = 7 ∧ r₂ = 6)) →
        a ∈ ({0, 1, 2} : Finset (Fin 8)) → b ∈ ({3, 4, 5} : Finset (Fin 8)) →
        G₀.Adj r₁ a → G₀.Adj r₂ b → G₀.Adj a_br b_br → False := by
      intro r₁ r₂ a b hr ha hb hra hrb habr
      have hr1 : r₁ = 6 ∨ r₁ = 7 := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hr2 : r₂ = 6 ∨ r₂ = 7 := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hrne : r₁ ≠ r₂ := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hadjr : G₀.Adj r₁ r₂ := by
        rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h67
        · exact h67.symm
      by_cases ha_eq : a = a_br
      · subst ha_eq
        by_cases hb_eq : b = b_br
        · subst hb_eq
          exact hnoc4 r₁ a b r₂
            (nodup4_of_mem_parts (ne_of_t1_r ha hr1).symm (ne_of_t2_r hb hr1).symm hrne
              (ne_of_t1_t2 ha hb) (ne_of_t1_r ha hr2) (ne_of_t2_r hb hr2))
            hra habr hrb.symm hadjr.symm
        · obtain ⟨b₃, hb3, hb3_br, hb3_b⟩ := t2_third hb_br hb (Ne.symm hb_eq)
          refine hnG3 (hasSaving_of_c6 G₀ ?_ hra habr (hclq2 hb_br hb3 hb3_br.symm)
            (hclq2 hb3 hb hb3_b) hrb.symm hadjr.symm)
          exact nodup6_explicit
            (ne_of_t1_r ha hr1).symm (ne_of_t2_r hb_br hr1).symm (ne_of_t2_r hb3 hr1).symm
            (ne_of_t2_r hb hr1).symm hrne
            (ne_of_t1_t2 ha hb_br) (ne_of_t1_t2 ha hb3) (ne_of_t1_t2 ha hb) (ne_of_t1_r ha hr2)
            hb3_br.symm (Ne.symm hb_eq) (ne_of_t2_r hb_br hr2)
            hb3_b (ne_of_t2_r hb3 hr2) (ne_of_t2_r hb hr2)
      · by_cases hb_eq : b = b_br
        · subst hb_eq
          obtain ⟨a₃, ha3, ha3_a, ha3_br⟩ := t1_third ha ha_br ha_eq
          refine hnG3 (hasSaving_of_c6 G₀ ?_ hra (hclq1 ha ha3 ha3_a.symm) (hclq1 ha3 ha_br ha3_br)
            habr hrb.symm hadjr.symm)
          exact nodup6_explicit
            (ne_of_t1_r ha hr1).symm (ne_of_t1_r ha3 hr1).symm (ne_of_t1_r ha_br hr1).symm
            (ne_of_t2_r hb hr1).symm hrne
            ha3_a.symm ha_eq (ne_of_t1_t2 ha hb) (ne_of_t1_r ha hr2)
            ha3_br (ne_of_t1_t2 ha3 hb) (ne_of_t1_r ha3 hr2)
            (ne_of_t1_t2 ha_br hb) (ne_of_t1_r ha_br hr2) (ne_of_t2_r hb hr2)
        · refine hnG3 (hasSaving_of_c6 G₀ ?_ hra (hclq1 ha ha_br ha_eq) habr
            (hclq2 hb_br hb (Ne.symm hb_eq)) hrb.symm hadjr.symm)
          exact nodup6_explicit
            (ne_of_t1_r ha hr1).symm (ne_of_t1_r ha_br hr1).symm (ne_of_t2_r hb_br hr1).symm
            (ne_of_t2_r hb hr1).symm hrne
            ha_eq (ne_of_t1_t2 ha hb_br) (ne_of_t1_t2 ha hb) (ne_of_t1_r ha hr2)
            (ne_of_t1_t2 ha_br hb_br) (ne_of_t1_t2 ha_br hb) (ne_of_t1_r ha_br hr2)
            (Ne.symm hb_eq) (ne_of_t2_r hb_br hr2) (ne_of_t2_r hb hr2)
    let u := if G₀.Adj 6 a₆ then a₆ else if G₀.Adj 7 a₇ then a₇ else a_br
    let v := if G₀.Adj 6 b₆ then b₆ else if G₀.Adj 7 b₇ then b₇ else b_br
    have hu : u ∈ ({0, 1, 2} : Finset (Fin 8)) := by dsimp [u]; split_ifs <;> assumption
    have hv : v ∈ ({3, 4, 5} : Finset (Fin 8)) := by dsimp [v]; split_ifs <;> assumption
    refine twok3_del_contra hno2del hu hv s(6, 7) (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
    have hit_pair : ∀ {p q : Fin 8}, s(x, y) = s(p, q) → (p = u ∨ p = v ∨ q = u ∨ q = v) → False := by
      intro p q heq hpq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpq with h | h | h | h
      · exact hxu h
      · exact hxv h
      · exact hyu h
      · exact hyv h
      · exact hyu h
      · exact hyv h
      · exact hxu h
      · exact hxv h
    rcases hnon_int_cases hadj hnt1 hnt2 with
      ⟨he, hbr_adj⟩ | ⟨he, h6a_adj⟩ | ⟨he, h6b_adj⟩ | ⟨he, h7a_adj⟩ | ⟨he, h7b_adj⟩ | ⟨he, _⟩
    · exfalso
      by_cases h1 : G₀.Adj 6 a₆ ∨ G₀.Adj 7 a₇
      · by_cases h2 : G₀.Adj 6 b₆ ∨ G₀.Adj 7 b₇
        · by_cases hu_br : a_br = u
          · exact hit_pair he (Or.inl hu_br)
          · by_cases hv_br : b_br = v
            · exact hit_pair he (Or.inr (Or.inr (Or.inr hv_br)))
            · rcases h1 with h6a' | h7a' <;> rcases h2 with h6b' | h7b'
              · have hu_eq : u = a₆ := if_pos h6a'
                have hv_eq : v = b₆ := if_pos h6b'
                exact h_no_r_both_and_disj_bridge (Or.inl rfl) ha₆ ha_br hb₆ hb_br
                  (by omega) (by omega) h6a' h6b' hbr_adj
              · exact hno_67_bridge (Or.inl ⟨rfl, rfl⟩) ha₆ hb₇ h6a' h7b' hbr_adj
              · exact hno_67_bridge (Or.inr ⟨rfl, rfl⟩) ha₇ hb₆ h7a' h6b' hbr_adj
              · have hn6a : ¬ G₀.Adj 6 a₆ := fun h => by
                  have := ha67_eq h h7a'
                  exact hno_67_bridge (Or.inl ⟨rfl, rfl⟩) ha₆ hb₇ h h7b' hbr_adj
                have hn6b : ¬ G₀.Adj 6 b₆ := fun h =>
                  hno_67_bridge (Or.inr ⟨rfl, rfl⟩) ha₇ hb₆ h7a' h hbr_adj
                have hu_eq : u = a₇ := (if_neg hn6a).trans (if_pos h7a')
                have hv_eq : v = b₇ := (if_neg hn6b).trans (if_pos h7b')
                exact h_no_r_both_and_disj_bridge (Or.inr rfl) ha₇ ha_br hb₇ hb_br
                  (by omega) (by omega) h7a' h7b' hbr_adj
        · push Not at h2
          have hv_eq : v = b_br := by dsimp [v]; rw [if_neg h2.1, if_neg h2.2]
          exact hit_pair he (Or.inr (Or.inr (Or.inr hv_eq.symm)))
      · push Not at h1
        have hu_eq : u = a_br := by dsimp [u]; rw [if_neg h1.1, if_neg h1.2]
        exact hit_pair he (Or.inl hu_eq.symm)
    · exfalso; exact hit_pair he (Or.inr (Or.inr (Or.inl (if_pos h6a_adj).symm)))
    · exfalso; exact hit_pair he (Or.inr (Or.inr (Or.inr (if_pos h6b_adj).symm)))
    · exfalso
      have ha_eq : a₇ = u := by
        dsimp [u]; split_ifs with h
        · exact (ha67_eq h h7a_adj).symm
        · rfl
      exact hit_pair he (Or.inr (Or.inr (Or.inl ha_eq)))
    · exfalso
      have hb_eq : b₇ = v := by
        dsimp [v]; split_ifs with h
        · exact (hb67_eq h h7b_adj).symm
        · rfl
      exact hit_pair he (Or.inr (Or.inr (Or.inr hb_eq)))
    · exact he
  · -- When ¬ (6 ~ 7): 0 edges in {6, 7}, so we may leave 1 cross edge as `e_extra`!
    have hit_pair_uv : ∀ {u v x y p q : Fin 8}, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
        s(x, y) = s(p, q) → (p = u ∨ p = v ∨ q = u ∨ q = v) → False := by
      intro u v x y p q hxu hxv hyu hyv heq hpq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpq with h | h | h | h
      · exact hxu h
      · exact hxv h
      · exact hyu h
      · exact hyv h
      · exact hyu h
      · exact hyv h
      · exact hxu h
      · exact hxv h
    by_cases h6_both : G₀.Adj 6 a₆ ∧ G₀.Adj 6 b₆
    · by_cases h7_both : G₀.Adj 7 a₇ ∧ G₀.Adj 7 b₇
      · -- Both 6 and 7 touch both T₁ and T₂: cannot have a₆ ≠ a₇ ∧ b₆ ≠ b₇ (C₆), nor both = (C₄)
        have hor_eq : a₆ = a₇ ∨ b₆ = b₇ := by
          by_contra hne
          push Not at hne
          refine hnG3 (hasSaving_of_c6 G₀ ?_ h6_both.1 (hclq1 ha₆ ha₇ hne.1) h7_both.1.symm
            h7_both.2 (hclq2 hb₇ hb₆ hne.2.symm) h6_both.2.symm)
          exact nodup6_explicit
            (ne_of_t1_r ha₆ (Or.inl rfl)).symm (ne_of_t1_r ha₇ (Or.inl rfl)).symm (by decide)
            (ne_of_t2_r hb₇ (Or.inl rfl)).symm (ne_of_t2_r hb₆ (Or.inl rfl)).symm
            hne.1 (ne_of_t1_r ha₆ (Or.inr rfl)) (ne_of_t1_t2 ha₆ hb₇) (ne_of_t1_t2 ha₆ hb₆)
            (ne_of_t1_r ha₇ (Or.inr rfl)) (ne_of_t1_t2 ha₇ hb₇) (ne_of_t1_t2 ha₇ hb₆)
            (ne_of_t2_r hb₇ (Or.inr rfl)).symm (ne_of_t2_r hb₆ (Or.inr rfl)).symm hne.2.symm
        rcases hor_eq with ha_eq | hb_eq
        · subst ha_eq
          have hb_ne : b₆ ≠ b₇ := fun h => by
            subst h
            exact hnoc4 6 a₆ 7 b₆
              (nodup4_of_mem_parts (ne_of_t1_r ha₆ (Or.inl rfl)).symm (by decide)
                (ne_of_t2_r hb₆ (Or.inl rfl)).symm (ne_of_t1_r ha₆ (Or.inr rfl))
                (ne_of_t1_t2 ha₆ hb₆) (ne_of_t2_r hb₆ (Or.inr rfl)).symm)
              h6_both.1 h7_both.1.symm h7_both.2 h6_both.2.symm
          by_cases hbr_b7 : G₀.Adj a_br b_br ∧ a_br ≠ a₆ ∧ b_br = b₇
          · refine twok3_del_contra hno2del ha₆ hb₇ s(6, b₆)
              (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
            rcases hnon_int_cases hadj hnt1 hnt2 with
              ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hbr_b7.2.2)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exact he
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exact absurd h67' h67
          · refine twok3_del_contra hno2del ha₆ hb₆ s(7, b₇)
              (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
            rcases hnon_int_cases hadj hnt1 hnt2 with
              ⟨he, hbr_adj⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
            · exfalso
              by_cases ha_br6 : a_br = a₆
              · exact hit_pair_uv hxu hxv hyu hyv he (Or.inl ha_br6)
              · by_cases hb_br6 : b_br = b₆
                · exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hb_br6)))
                · by_cases hb_br7 : b_br = b₇
                  · exact hbr_b7 ⟨hbr_adj, ha_br6, hb_br7⟩
                  · exact h_no_r_both_and_disj_bridge (Or.inr rfl) ha₆ ha_br hb₇ hb_br
                      (Ne.symm ha_br6) (Ne.symm hb_br7) h7_both.1 h7_both.2 hbr_adj
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exact he
            · exact absurd h67' h67
        · subst hb_eq
          have ha_ne : a₆ ≠ a₇ := fun h => by
            subst h
            exact hnoc4 6 a₆ 7 b₆
              (nodup4_of_mem_parts (ne_of_t1_r ha₆ (Or.inl rfl)).symm (by decide)
                (ne_of_t2_r hb₆ (Or.inl rfl)).symm (ne_of_t1_r ha₆ (Or.inr rfl))
                (ne_of_t1_t2 ha₆ hb₆) (ne_of_t2_r hb₆ (Or.inr rfl)).symm)
              h6_both.1 h7_both.1.symm h7_both.2 h6_both.2.symm
          by_cases hbr_a7 : G₀.Adj a_br b_br ∧ b_br ≠ b₆ ∧ a_br = a₇
          · refine twok3_del_contra hno2del ha₇ hb₆ s(6, a₆)
              (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
            rcases hnon_int_cases hadj hnt1 hnt2 with
              ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inl hbr_a7.2.2)
            · exact he
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exact absurd h67' h67
          · refine twok3_del_contra hno2del ha₆ hb₆ s(7, a₇)
              (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
            rcases hnon_int_cases hadj hnt1 hnt2 with
              ⟨he, hbr_adj⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
            · exfalso
              by_cases hb_br6 : b_br = b₆
              · exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hb_br6)))
              · by_cases ha_br6 : a_br = a₆
                · exact hit_pair_uv hxu hxv hyu hyv he (Or.inl ha_br6)
                · by_cases ha_br7 : a_br = a₇
                  · exact hbr_a7 ⟨hbr_adj, hb_br6, ha_br7⟩
                  · exact h_no_r_both_and_disj_bridge (Or.inr rfl) ha₇ ha_br hb₆ hb_br
                      (Ne.symm ha_br7) (Ne.symm hb_br6) h7_both.1 h7_both.2 hbr_adj
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exact he
            · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
            · exact absurd h67' h67
      · -- 6 touches both, 7 misses at least one of T₁, T₂: delete (a₆, b₆), leaving at most 7's ≤1 edge!
        let e7 : Sym2 (Fin 8) := if G₀.Adj 7 a₇ then s(7, a₇) else s(7, b₇)
        refine twok3_del_contra hno2del ha₆ hb₆ e7 (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
        rcases hnon_int_cases hadj hnt1 hnt2 with
          ⟨he, hbr_adj⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, h7a_adj⟩ | ⟨he, h7b_adj⟩ | ⟨_, h67'⟩
        · exfalso
          by_cases ha_br6 : a_br = a₆
          · exact hit_pair_uv hxu hxv hyu hyv he (Or.inl ha_br6)
          · by_cases hb_br6 : b_br = b₆
            · exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hb_br6)))
            · exact h_no_r_both_and_disj_bridge (Or.inl rfl) ha₆ ha_br hb₆ hb_br
                (Ne.symm ha_br6) (Ne.symm hb_br6) h6_both.1 h6_both.2 hbr_adj
        · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
        · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
        · dsimp [e7]; rw [if_pos h7a_adj]; exact he
        · have hn7a : ¬ G₀.Adj 7 a₇ := fun h => h7_both ⟨h, h7b_adj⟩
          dsimp [e7]; rw [if_neg hn7a]; exact he
        · exact absurd h67' h67
    · -- 6 misses at least one of T₁, T₂!
      let e6 : Sym2 (Fin 8) := if G₀.Adj 6 a₆ then s(6, a₆) else s(6, b₆)
      by_cases h7_both : G₀.Adj 7 a₇ ∧ G₀.Adj 7 b₇
      · refine twok3_del_contra hno2del ha₇ hb₇ e6 (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
        rcases hnon_int_cases hadj hnt1 hnt2 with
          ⟨he, hbr_adj⟩ | ⟨he, h6a_adj⟩ | ⟨he, h6b_adj⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, h67'⟩
        · exfalso
          by_cases ha_br7 : a_br = a₇
          · exact hit_pair_uv hxu hxv hyu hyv he (Or.inl ha_br7)
          · by_cases hb_br7 : b_br = b₇
            · exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hb_br7)))
            · exact h_no_r_both_and_disj_bridge (Or.inr rfl) ha₇ ha_br hb₇ hb_br
                (Ne.symm ha_br7) (Ne.symm hb_br7) h7_both.1 h7_both.2 hbr_adj
        · dsimp [e6]; rw [if_pos h6a_adj]; exact he
        · have hn6a : ¬ G₀.Adj 6 a₆ := fun h => h6_both ⟨h, h6b_adj⟩
          dsimp [e6]; rw [if_neg hn6a]; exact he
        · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl rfl)))
        · exfalso; exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr rfl)))
        · exact absurd h67' h67
      · -- Both 6 and 7 have ≤1 cross edge! Delete (a_br, b7_or_6) to kill bridge + 7's edge, leaving e6!
        let u := if G₀.Adj 7 a₇ then a₇ else a_br
        let v := if G₀.Adj 7 a₇ then b_br else b₇
        have hu : u ∈ ({0, 1, 2} : Finset (Fin 8)) := by dsimp [u]; split_ifs <;> assumption
        have hv : v ∈ ({3, 4, 5} : Finset (Fin 8)) := by dsimp [v]; split_ifs <;> assumption
        refine twok3_del_contra hno2del hu hv e6 (fun x y hxu hxv hyu hyv hxy hadj hnt1 hnt2 => ?_)
        rcases hnon_int_cases hadj hnt1 hnt2 with
          ⟨he, _⟩ | ⟨he, h6a_adj⟩ | ⟨he, h6b_adj⟩ | ⟨he, h7a_adj⟩ | ⟨he, h7b_adj⟩ | ⟨_, h67'⟩
        · exfalso
          by_cases h7a' : G₀.Adj 7 a₇
          · have hv_eq : b_br = v := (if_pos h7a').symm
            exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hv_eq)))
          · have hu_eq : a_br = u := (if_neg h7a').symm
            exact hit_pair_uv hxu hxv hyu hyv he (Or.inl hu_eq)
        · dsimp [e6]; rw [if_pos h6a_adj]; exact he
        · have hn6a : ¬ G₀.Adj 6 a₆ := fun h => h6_both ⟨h, h6b_adj⟩
          dsimp [e6]; rw [if_neg hn6a]; exact he
        · exfalso
          have hu_eq : a₇ = u := (if_pos h7a_adj).symm
          exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inl hu_eq)))
        · exfalso
          have hn7a : ¬ G₀.Adj 7 a₇ := fun h => h7_both ⟨h, h7b_adj⟩
          have hv_eq : b₇ = v := (if_neg hn7a).symm
          exact hit_pair_uv hxu hxv hyu hyv he (Or.inr (Or.inr (Or.inr hv_eq)))
        · exact absurd h67' h67

def c5RemThree (m₀ : Fin 8) : Sym2 (Fin 8) × Sym2 (Fin 8) × Sym2 (Fin 8) :=
  if m₀ = 0 then (s(1, 2), s(2, 3), s(3, 4))
  else if m₀ = 1 then (s(2, 3), s(3, 4), s(4, 0))
  else if m₀ = 2 then (s(3, 4), s(4, 0), s(0, 1))
  else if m₀ = 3 then (s(4, 0), s(0, 1), s(1, 2))
  else (s(0, 1), s(1, 2), s(2, 3))

def c5RemTwo (m₀ m₁ : Fin 8) : Sym2 (Fin 8) × Sym2 (Fin 8) :=
  let ok (x y : Fin 8) : Prop := x ≠ m₀ ∧ x ≠ m₁ ∧ y ≠ m₀ ∧ y ≠ m₁
  if ok 0 1 then
    (s(0, 1),
      if ok 1 2 then s(1, 2)
      else if ok 2 3 then s(2, 3)
      else if ok 3 4 then s(3, 4)
      else s(4, 0))
  else if ok 1 2 then
    (s(1, 2),
      if ok 2 3 then s(2, 3)
      else if ok 3 4 then s(3, 4)
      else s(4, 0))
  else if ok 2 3 then
    (s(2, 3), if ok 3 4 then s(3, 4) else s(4, 0))
  else (s(3, 4), s(4, 0))

lemma c5_edge_mem_remThree {m₀ x y : Fin 8}
    (hm₀ : m₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)))
    (hxm : x ≠ m₀) (hym : y ≠ m₀)
    (he : s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(2, 3) ∨
          s(x, y) = s(3, 4) ∨ s(x, y) = s(4, 0)) :
    s(x, y) = (c5RemThree m₀).1 ∨ s(x, y) = (c5RemThree m₀).2.1 ∨
      s(x, y) = (c5RemThree m₀).2.2 := by
  have hnot_inc : ∀ {a b : Fin 8}, s(x, y) = s(a, b) → (m₀ = a ∨ m₀ = b) → False := by
    intro a b heq hm
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm with h | h
    · exact hxm h.symm
    · exact hym h.symm
    · exact hym h.symm
    · exact hxm h.symm
  simp only [𝒥                , 𝒞                   ] at hm₀
  rcases hm₀ with rfl | rfl | rfl | rfl | rfl <;> rcases he with h | h | h | h | h
  · exact False.elim (hnot_inc h (Or.inl rfl))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inl rfl))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inl rfl))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inl rfl))
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (hnot_inc h (Or.inr rfl))
  · exact False.elim (hnot_inc h (Or.inl rfl))

lemma c5_edge_mem_remTwo_idx : ∀ (i j e : Fin 5), i ≠ j →
    let m₀ : Fin 8 := ⟨i.1, by omega⟩
    let m₁ : Fin 8 := ⟨j.1, by omega⟩
    let a : Fin 8 := ⟨e.1, by omega⟩
    let b : Fin 8 := ⟨(e.1 + 1) % 5, by omega⟩
    a ≠ m₀ → a ≠ m₁ → b ≠ m₀ → b ≠ m₁ →
    s(a, b) = (c5RemTwo m₀ m₁).1 ∨ s(a, b) = (c5RemTwo m₀ m₁).2 := by
  decide

lemma c5_edge_mem_remTwo {m₀ m₁ x y : Fin 8}
    (hm₀ : m₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)))
    (hm₁ : m₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8))) (hm01 : m₀ ≠ m₁)
    (hx0 : x ≠ m₀) (hx1 : x ≠ m₁) (hy0 : y ≠ m₀) (hy1 : y ≠ m₁)
    (he : s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(2, 3) ∨
          s(x, y) = s(3, 4) ∨ s(x, y) = s(4, 0)) :
    s(x, y) = (c5RemTwo m₀ m₁).1 ∨ s(x, y) = (c5RemTwo m₀ m₁).2 := by
  have hm0_lt : m₀.1 < 5 := by
    simp only [𝒥                , 𝒞                   ] at hm₀
    rcases hm₀ with rfl | rfl | rfl | rfl | rfl <;> decide
  have hm1_lt : m₁.1 < 5 := by
    simp only [𝒥                , 𝒞                   ] at hm₁
    rcases hm₁ with rfl | rfl | rfl | rfl | rfl <;> decide
  let i : Fin 5 := ⟨m₀.1, hm0_lt⟩
  let j : Fin 5 := ⟨m₁.1, hm1_lt⟩
  have hij : i ≠ j := fun h => hm01 (Fin.ext (Fin.mk.inj h))
  have hnot_inc : ∀ {a b : Fin 8}, s(x, y) = s(a, b) → a ≠ m₀ ∧ a ≠ m₁ ∧ b ≠ m₀ ∧ b ≠ m₁ := by
    intro a b heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx0, hx1, hy0, hy1⟩
    · exact ⟨hy0, hy1, hx0, hx1⟩
  rcases he with h | h | h | h | h
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 0 hij h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 1 hij h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 2 hij h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 3 hij h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := hnot_inc h
    rw [h]; exact c5_edge_mem_remTwo_idx i j 4 hij h1 h2 h3 h4

lemma fin8_part_c5 (x : Fin 8) :
    x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∨ x ∈ ({5, 6, 7} : Finset (Fin 8)) := by
  fin_cases x <;> simp

lemma ne_of_m5_r3 {m r : Fin 8} (hm : m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)))
    (hr : r ∈ ({5, 6, 7} : Finset (Fin 8))) : m ≠ r := by
  simp only [𝒥                , 𝒞                   ] at hm hr
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> decide

lemma c5_std_false {G₀ : SimpleGraph (Fin 8)} [DecidableRel G₀.Adj]
    (hnG3 : ¬ HasSavingN G₀ 3)
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G₀.Adj a₀ a₁ → G₀.Adj a₁ a₂ → G₀.Adj a₂ a₃ → G₀.Adj a₃ a₀ → False)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G₀ (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (hc01 : G₀.Adj 0 1) (hc12 : G₀.Adj 1 2) (hc23 : G₀.Adj 2 3)
    (hc34 : G₀.Adj 3 4) (hc40 : G₀.Adj 4 0) : False := by
  classical
  -- 1. All 5 chords on {0, 1, 2, 3, 4} are absent
  have hn02 : ¬ G₀.Adj 0 2 := fun h => hnoc4 0 2 3 4 (by decide) h hc23 hc34 hc40
  have hn13 : ¬ G₀.Adj 1 3 := fun h => hnoc4 1 3 4 0 (by decide) h hc34 hc40 hc01
  have hn24 : ¬ G₀.Adj 2 4 := fun h => hnoc4 2 4 0 1 (by decide) h hc40 hc01 hc12
  have hn30 : ¬ G₀.Adj 3 0 := fun h => hnoc4 3 0 1 2 (by decide) h hc01 hc12 hc23
  have hn41 : ¬ G₀.Adj 4 1 := fun h => hnoc4 4 1 2 3 (by decide) h hc12 hc23 hc34
  have hc5_only : ∀ {x y : Fin 8}, x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      y ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → G₀.Adj x y →
      s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(2, 3) ∨
        s(x, y) = s(3, 4) ∨ s(x, y) = s(4, 0) := by
    intro x y hx hy hxy
    have hneq := G₀.ne_of_adj hxy
    simp only [𝒥                , 𝒞                   ] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hneq
    · exact Or.inl rfl
    · exact absurd hxy hn02
    · exact absurd hxy.symm hn30
    · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hneq
    · exact Or.inr (Or.inl rfl)
    · exact absurd hxy hn13
    · exact absurd hxy.symm hn41
    · exact absurd hxy.symm hn02
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact absurd rfl hneq
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hxy hn24
    · exact absurd hxy hn30
    · exact absurd hxy.symm hn13
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact absurd rfl hneq
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact absurd hxy hn41
    · exact absurd hxy.symm hn24
    · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
    · exact absurd rfl hneq
  -- 2. Every r ∈ {5, 6, 7} has at most 1 neighbor in {0, 1, 2, 3, 4}
  have hr_m_uniq : ∀ {r a b : Fin 8}, r ∈ ({5, 6, 7} : Finset (Fin 8)) →
      a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      G₀.Adj r a → G₀.Adj r b → a = b := by
    intro r a b hr ha hb hra hrb
    by_contra hne
    have hnd6 : ∀ (x₀ x₁ x₂ x₃ x₄ : Fin 8), ([x₀, x₁, x₂, x₃, x₄] : List (Fin 8)).Nodup →
        x₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → x₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        x₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → x₃ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        x₄ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        ([r, x₀, x₁, x₂, x₃, x₄] : List (Fin 8)).Nodup := by
      intro x₀ x₁ x₂ x₃ x₄ hnd hx0 hx1 hx2 hx3 hx4
      rw [𝓔              ]
      refine ⟨?_, hnd⟩
      simp [(ne_of_m5_r3 hx0 hr).symm, (ne_of_m5_r3 hx1 hr).symm, (ne_of_m5_r3 hx2 hr).symm,
        (ne_of_m5_r3 hx3 hr).symm, (ne_of_m5_r3 hx4 hr).symm]
    have hnd4 : ∀ (x₀ x₁ x₂ : Fin 8), ([x₀, x₁, x₂] : List (Fin 8)).Nodup →
        x₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → x₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        x₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
        ([r, x₀, x₁, x₂] : List (Fin 8)).Nodup := by
      intro x₀ x₁ x₂ hnd hx0 hx1 hx2
      rw [𝓔              ]
      refine ⟨?_, hnd⟩
      simp [(ne_of_m5_r3 hx0 hr).symm, (ne_of_m5_r3 hx1 hr).symm, (ne_of_m5_r3 hx2 hr).symm]
    simp only [𝒥                , 𝒞                   ] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact hne rfl
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 1 2 3 4 0 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc12 hc23 hc34 hc40 hra.symm)
    · exact hnoc4 r 0 1 2 (hnd4 0 1 2 (by decide) (by simp) (by simp) (by simp)) hra hc01 hc12 hrb.symm
    · exact hnoc4 r 3 4 0 (hnd4 3 4 0 (by decide) (by simp) (by simp) (by simp)) hrb hc34 hc40 hra.symm
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 0 1 2 3 4 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc01 hc12 hc23 hc34 hrb.symm)
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 1 2 3 4 0 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc12 hc23 hc34 hc40 hrb.symm)
    · exact hne rfl
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 2 3 4 0 1 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc23 hc34 hc40 hc01 hra.symm)
    · exact hnoc4 r 1 2 3 (hnd4 1 2 3 (by decide) (by simp) (by simp) (by simp)) hra hc12 hc23 hrb.symm
    · exact hnoc4 r 4 0 1 (hnd4 4 0 1 (by decide) (by simp) (by simp) (by simp)) hrb hc40 hc01 hra.symm
    · exact hnoc4 r 0 1 2 (hnd4 0 1 2 (by decide) (by simp) (by simp) (by simp)) hrb hc01 hc12 hra.symm
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 2 3 4 0 1 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc23 hc34 hc40 hc01 hrb.symm)
    · exact hne rfl
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 3 4 0 1 2 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc34 hc40 hc01 hc12 hra.symm)
    · exact hnoc4 r 2 3 4 (hnd4 2 3 4 (by decide) (by simp) (by simp) (by simp)) hra hc23 hc34 hrb.symm
    · exact hnoc4 r 3 4 0 (hnd4 3 4 0 (by decide) (by simp) (by simp) (by simp)) hra hc34 hc40 hrb.symm
    · exact hnoc4 r 1 2 3 (hnd4 1 2 3 (by decide) (by simp) (by simp) (by simp)) hrb hc12 hc23 hra.symm
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 3 4 0 1 2 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc34 hc40 hc01 hc12 hrb.symm)
    · exact hne rfl
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 4 0 1 2 3 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc40 hc01 hc12 hc23 hra.symm)
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 0 1 2 3 4 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hrb hc01 hc12 hc23 hc34 hra.symm)
    · exact hnoc4 r 4 0 1 (hnd4 4 0 1 (by decide) (by simp) (by simp) (by simp)) hra hc40 hc01 hrb.symm
    · exact hnoc4 r 2 3 4 (hnd4 2 3 4 (by decide) (by simp) (by simp) (by simp)) hrb hc23 hc34 hra.symm
    · exact hnG3 (hasSaving_of_c6 G₀ (hnd6 4 0 1 2 3 (by decide) (by simp) (by simp) (by simp) (by simp) (by simp)) hra hc40 hc01 hc12 hc23 hrb.symm)
    · exact hne rfl
  -- 3. Any two distinct vertices a ≠ b in {0..4} have a 4-vertex or 5-vertex path in {0..4}!
  have hex_long_arc : ∀ {a b : Fin 8}, a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → a ≠ b →
      (∃ x₁ x₂ : Fin 8, x₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧
        x₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧ ([a, x₁, x₂, b] : List (Fin 8)).Nodup ∧
        G₀.Adj a x₁ ∧ G₀.Adj x₁ x₂ ∧ G₀.Adj x₂ b) ∨
      (∃ x₁ x₂ x₃ : Fin 8, x₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧
        x₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧ x₃ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∧
        ([a, x₁, x₂, x₃, b] : List (Fin 8)).Nodup ∧
        G₀.Adj a x₁ ∧ G₀.Adj x₁ x₂ ∧ G₀.Adj x₂ x₃ ∧ G₀.Adj x₃ b) := by
    intro a b ha hb hne
    simp only [𝒥                , 𝒞                   ] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inr ⟨4, 3, 2, by simp, by simp, by simp, by decide, hc40.symm, hc34.symm, hc23.symm, hc12.symm⟩
    · exact Or.inl ⟨4, 3, by simp, by simp, by decide, hc40.symm, hc34.symm, hc23.symm⟩
    · exact Or.inl ⟨1, 2, by simp, by simp, by decide, hc01, hc12, hc23⟩
    · exact Or.inr ⟨1, 2, 3, by simp, by simp, by simp, by decide, hc01, hc12, hc23, hc34⟩
    · exact Or.inr ⟨2, 3, 4, by simp, by simp, by simp, by decide, hc12, hc23, hc34, hc40⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨0, 4, 3, by simp, by simp, by simp, by decide, hc01.symm, hc40.symm, hc34.symm, hc23.symm⟩
    · exact Or.inl ⟨0, 4, by simp, by simp, by decide, hc01.symm, hc40.symm, hc34.symm⟩
    · exact Or.inl ⟨2, 3, by simp, by simp, by decide, hc12, hc23, hc34⟩
    · exact Or.inl ⟨3, 4, by simp, by simp, by decide, hc23, hc34, hc40⟩
    · exact Or.inr ⟨3, 4, 0, by simp, by simp, by simp, by decide, hc23, hc34, hc40, hc01⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨1, 0, 4, by simp, by simp, by simp, by decide, hc12.symm, hc01.symm, hc40.symm, hc34.symm⟩
    · exact Or.inl ⟨1, 0, by simp, by simp, by decide, hc12.symm, hc01.symm, hc40.symm⟩
    · exact Or.inl ⟨2, 1, by simp, by simp, by decide, hc23.symm, hc12.symm, hc01.symm⟩
    · exact Or.inl ⟨4, 0, by simp, by simp, by decide, hc34, hc40, hc01⟩
    · exact Or.inr ⟨4, 0, 1, by simp, by simp, by simp, by decide, hc34, hc40, hc01, hc12⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨2, 1, 0, by simp, by simp, by simp, by decide, hc23.symm, hc12.symm, hc01.symm, hc40.symm⟩
    · exact Or.inr ⟨3, 2, 1, by simp, by simp, by simp, by decide, hc34.symm, hc23.symm, hc12.symm, hc01.symm⟩
    · exact Or.inl ⟨3, 2, by simp, by simp, by decide, hc34.symm, hc23.symm, hc12.symm⟩
    · exact Or.inl ⟨0, 1, by simp, by simp, by decide, hc40, hc01, hc12⟩
    · exact Or.inr ⟨0, 1, 2, by simp, by simp, by simp, by decide, hc40, hc01, hc12, hc23⟩
    · exact absurd rfl hne
  -- 4. Edge in {5,6,7} forces equal M-neighbors; P₃ in {5,6,7} forbids both ends touching M!
  have hr_edge_eq : ∀ {r₁ r₂ a b : Fin 8},
      r₁ ∈ ({5, 6, 7} : Finset (Fin 8)) → r₂ ∈ ({5, 6, 7} : Finset (Fin 8)) →
      a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      G₀.Adj r₁ r₂ → G₀.Adj r₁ a → G₀.Adj r₂ b → a = b := by
    intro r₁ r₂ a b hr1 hr2 ha hb hr12 hra hrb
    have hrne := G₀.ne_of_adj hr12
    by_contra hne
    rcases hex_long_arc ha hb hne with ⟨x₁, x₂, hx1, hx2, hnd, p1, p2, p3⟩ |
      ⟨x₁, x₂, x₃, hx1, hx2, hx3, hnd, p1, p2, p3, p4⟩
    · refine hnG3 (hasSaving_of_c6 G₀ ?_ hra p1 p2 p3 hrb.symm hr12.symm)
      simp only [𝓔              , 𝓂            , 𝓅               , or_false, not_or] at hnd ⊢
      exact ⟨⟨(ne_of_m5_r3 ha hr1).symm, (ne_of_m5_r3 hx1 hr1).symm,
          (ne_of_m5_r3 hx2 hr1).symm, (ne_of_m5_r3 hb hr1).symm, hrne⟩,
        ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, ne_of_m5_r3 ha hr2⟩,
        ⟨hnd.2.1.1, hnd.2.1.2, ne_of_m5_r3 hx1 hr2⟩,
        ⟨hnd.2.2.1, ne_of_m5_r3 hx2 hr2⟩,
        ne_of_m5_r3 hb hr2, ⟨not_false, 𝓣             ⟩⟩
    · refine hnG3 (hasSaving_of_c7 G₀ ?_ hra p1 p2 p3 p4 hrb.symm hr12.symm)
      simp only [𝓔              , 𝓂            , 𝓅               , or_false, not_or] at hnd ⊢
      exact ⟨⟨(ne_of_m5_r3 ha hr1).symm, (ne_of_m5_r3 hx1 hr1).symm, (ne_of_m5_r3 hx2 hr1).symm,
          (ne_of_m5_r3 hx3 hr1).symm, (ne_of_m5_r3 hb hr1).symm, hrne⟩,
        ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2, ne_of_m5_r3 ha hr2⟩,
        ⟨hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2, ne_of_m5_r3 hx1 hr2⟩,
        ⟨hnd.2.2.1.1, hnd.2.2.1.2, ne_of_m5_r3 hx2 hr2⟩,
        ⟨hnd.2.2.2.1, ne_of_m5_r3 hx3 hr2⟩,
        ne_of_m5_r3 hb hr2, ⟨not_false, 𝓣             ⟩⟩
  have hr_p3_false : ∀ {r₁ rm r₂ a b : Fin 8},
      r₁ ∈ ({5, 6, 7} : Finset (Fin 8)) → rm ∈ ({5, 6, 7} : Finset (Fin 8)) →
      r₂ ∈ ({5, 6, 7} : Finset (Fin 8)) → r₁ ≠ r₂ →
      a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      G₀.Adj r₁ rm → G₀.Adj rm r₂ → G₀.Adj r₁ a → G₀.Adj r₂ b → False := by
    intro r₁ rm r₂ a b hr1 hrm hr2 hr12 ha hb h1m hm2 hra hrb
    have h1m_ne := G₀.ne_of_adj h1m
    have hm2_ne := G₀.ne_of_adj hm2
    by_cases hab : a = b
    · subst hab
      exact hnoc4 a r₁ rm r₂
        (nodup4_of_mem_parts (ne_of_m5_r3 ha hr1) (ne_of_m5_r3 ha hrm) (ne_of_m5_r3 ha hr2)
          h1m_ne hr12 hm2_ne)
        hra.symm h1m hm2 hrb
    · rcases hex_long_arc ha hb hab with ⟨x₁, x₂, hx1, hx2, hnd, p1, p2, p3⟩ |
        ⟨x₁, x₂, x₃, hx1, hx2, hx3, hnd, p1, p2, p3, p4⟩
      · refine hnG3 (hasSaving_of_c7 G₀ ?_ hra p1 p2 p3 hrb.symm hm2.symm h1m.symm)
        simp only [𝓔              , 𝓂            , 𝓅               , or_false, not_or] at hnd ⊢
        exact ⟨⟨(ne_of_m5_r3 ha hr1).symm, (ne_of_m5_r3 hx1 hr1).symm, (ne_of_m5_r3 hx2 hr1).symm,
            (ne_of_m5_r3 hb hr1).symm, hr12, h1m_ne⟩,
          ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, ne_of_m5_r3 ha hr2, ne_of_m5_r3 ha hrm⟩,
          ⟨hnd.2.1.1, hnd.2.1.2, ne_of_m5_r3 hx1 hr2, ne_of_m5_r3 hx1 hrm⟩,
          ⟨hnd.2.2.1, ne_of_m5_r3 hx2 hr2, ne_of_m5_r3 hx2 hrm⟩,
          ⟨ne_of_m5_r3 hb hr2, ne_of_m5_r3 hb hrm⟩,
          hm2_ne.symm, ⟨not_false, 𝓣             ⟩⟩
      · refine hnG3 (hasSaving_of_c8 G₀ ?_ hra p1 p2 p3 p4 hrb.symm hm2.symm h1m.symm)
        simp only [𝓔              , 𝓂            , 𝓅               , or_false, not_or] at hnd ⊢
        exact ⟨⟨(ne_of_m5_r3 ha hr1).symm, (ne_of_m5_r3 hx1 hr1).symm, (ne_of_m5_r3 hx2 hr1).symm,
            (ne_of_m5_r3 hx3 hr1).symm, (ne_of_m5_r3 hb hr1).symm, hr12, h1m_ne⟩,
          ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2, ne_of_m5_r3 ha hr2, ne_of_m5_r3 ha hrm⟩,
          ⟨hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2, ne_of_m5_r3 hx1 hr2, ne_of_m5_r3 hx1 hrm⟩,
          ⟨hnd.2.2.1.1, hnd.2.2.1.2, ne_of_m5_r3 hx2 hr2, ne_of_m5_r3 hx2 hrm⟩,
          ⟨hnd.2.2.2.1, ne_of_m5_r3 hx3 hr2, ne_of_m5_r3 hx3 hrm⟩,
          ⟨ne_of_m5_r3 hb hr2, ne_of_m5_r3 hb hrm⟩,
          hm2_ne.symm, ⟨not_false, 𝓣             ⟩⟩
  -- 5. No triangle on {5, 6, 7}
  have hno_tri_r : ¬ (G₀.Adj 5 6 ∧ G₀.Adj 6 7 ∧ G₀.Adj 7 5) := by
    rintro ⟨h56, h67, h75⟩
    exact hnG3 (hasSaving_of_k3_c5 G₀ h56 h67 h75 hc01 hc12 hc23 hc34 hc40 (by decide) (by decide))
  -- Representative M-neighbor for each r ∈ {5, 6, 7}
  have hex_mr : ∀ r ∈ ({5, 6, 7} : Finset (Fin 8)),
      ∃ m_r ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)),
        ∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r m → m = m_r := by
    intro r hr
    by_cases h : ∃ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r m
    · obtain ⟨m₀, hm₀, hrm₀⟩ := h
      exact ⟨m₀, hm₀, fun m hm hrm => hr_m_uniq hr hm hm₀ hrm hrm₀⟩
    · push Not at h
      exact ⟨0, by simp, fun m hm hrm => False.elim (h m hm hrm)⟩
  obtain ⟨m₅, hm₅, h5m⟩ := hex_mr 5 (by simp)
  obtain ⟨m₆, hm₆, h6m⟩ := hex_mr 6 (by simp)
  obtain ⟨m₇, hm₇, h7m⟩ := hex_mr 7 (by simp)
  -- Helper for 2-edge path `r₁ - rm - r₂` in {5, 6, 7}
  have hp3_case_contra : ∀ {r₁ rm r₂ mr₁ mrm mr₂ : Fin 8},
      ({r₁, rm, r₂} : Finset (Fin 8)) = {5, 6, 7} →
      r₁ ≠ rm → rm ≠ r₂ → r₁ ≠ r₂ →
      mr₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      mrm ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      mr₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₁ m → m = mr₁) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj rm m → m = mrm) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₂ m → m = mr₂) →
      G₀.Adj r₁ rm → G₀.Adj rm r₂ → ¬ G₀.Adj r₁ r₂ → False := by
    intro r₁ rm r₂ mr₁ mrm mr₂ hset h1m hm2 h12 hmr1 hmrm hmr2 u1 um u2 a1m am2 hn12
    have hr1_in : r₁ ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    have hrm_in : rm ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    have hr2_in : r₂ ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    let m₀ := if G₀.Adj rm mrm then mrm else if G₀.Adj r₁ mr₁ then mr₁ else mr₂
    have hm₀ : m₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by dsimp [m₀]; split_ifs <;> assumption
    have hmr_ne : m₀ ≠ rm := ne_of_m5_r3 hm₀ hrm_in
    refine edgesOn_erase2_le_three_contra hno2del hmr_ne
      (c5RemThree m₀).1 (c5RemThree m₀).2.1 (c5RemThree m₀).2.2 (fun x hx y hy hxy hadj => ?_)
    obtain ⟨hx_rm, hx_er⟩ := 𝒦.mp                hx
    obtain ⟨hx_m0, _⟩ := 𝒦.mp                hx_er
    obtain ⟨hy_rm, hy_er⟩ := 𝒦.mp                hy
    obtain ⟨hy_m0, _⟩ := 𝒦.mp                hy_er
    have hkill_cross : ∀ {r z : Fin 8}, r ∈ ({5, 6, 7} : Finset (Fin 8)) → r ≠ rm →
        z ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → z ≠ m₀ → ¬ G₀.Adj r z := by
      intro r z hr hr_ne hz hz_ne hrz
      have hr_cases : r = r₁ ∨ r = r₂ := by
        have hr' : r ∈ ({r₁, rm, r₂} : Finset (Fin 8)) := by rwa [hset]
        simp only [𝒥                , 𝒞                   ] at hr'
        rcases hr' with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hr_ne
        · exact Or.inr rfl
      rcases hr_cases with rfl | rfl
      · have hz_eq := u1 z hz hrz; subst hz_eq
        dsimp [m₀] at hz_ne
        split_ifs at hz_ne with h_rm
        · exact hz_ne (hr_edge_eq hr1_in hrm_in hmr1 hmrm a1m hrz h_rm)
        · exact hz_ne rfl
      · have hz_eq := u2 z hz hrz; subst hz_eq
        dsimp [m₀] at hz_ne
        split_ifs at hz_ne with h_rm h_r1
        · exact hz_ne (hr_edge_eq hr2_in hrm_in hmr2 hmrm am2.symm hrz h_rm)
        · exact hr_p3_false hr1_in hrm_in hr2_in h12 hmr1 hmr2 a1m am2 h_r1 hrz
        · exact hz_ne rfl
    rcases fin8_part_c5 x with hxm | hxr <;> rcases fin8_part_c5 y with hym | hyr
    · exact c5_edge_mem_remThree hm₀ hx_m0 hy_m0 (hc5_only hxm hym hadj)
    · exfalso; exact hkill_cross hyr hy_rm hxm hx_m0 hadj.symm
    · exfalso; exact hkill_cross hxr hx_rm hym hy_m0 hadj
    · exfalso
      have hx' : x ∈ ({r₁, rm, r₂} : Finset (Fin 8)) := by rwa [hset]
      have hy' : y ∈ ({r₁, rm, r₂} : Finset (Fin 8)) := by rwa [hset]
      simp only [𝒥                , 𝒞                   ] at hx' hy'
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      · exact hxy rfl
      · exact hy_rm rfl
      · exact hn12 hadj
      · exact hx_rm rfl
      · exact hx_rm rfl
      · exact hx_rm rfl
      · exact hn12 hadj.symm
      · exact hy_rm rfl
      · exact hxy rfl
  -- Helper for 1-edge in {5, 6, 7}: `r₁ ~ r₂`, isolated `r₃`
  have h1edge_case_contra : ∀ {r₁ r₂ r₃ mr₁ mr₂ mr₃ : Fin 8},
      ({r₁, r₂, r₃} : Finset (Fin 8)) = {5, 6, 7} →
      r₁ ≠ r₂ → r₂ ≠ r₃ → r₁ ≠ r₃ →
      mr₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      mr₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      mr₃ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₁ m → m = mr₁) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₂ m → m = mr₂) →
      (∀ m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), G₀.Adj r₃ m → m = mr₃) →
      G₀.Adj r₁ r₂ → ¬ G₀.Adj r₁ r₃ → ¬ G₀.Adj r₂ r₃ → False := by
    intro r₁ r₂ r₃ mr₁ mr₂ mr₃ hset h12 h23 h13 hmr1 hmr2 hmr3 u1 u2 u3 a12 hn13 hn23
    have hr1_in : r₁ ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    have hr2_in : r₂ ∈ ({5, 6, 7} : Finset (Fin 8)) := by rw [← hset]; simp
    let m₀ := if G₀.Adj r₁ mr₁ then mr₁ else mr₂
    have hm₀ : m₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by dsimp [m₀]; split_ifs <;> assumption
    have h12_cross : ∀ {r z : Fin 8}, (r = r₁ ∨ r = r₂) →
        z ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) → z ≠ m₀ → ¬ G₀.Adj r z := by
      intro r z hr hz hz_ne hrz
      rcases hr with rfl | rfl
      · have hz_eq := u1 z hz hrz; subst hz_eq
        exact hz_ne (if_pos hrz).symm
      · have hz_eq := u2 z hz hrz; subst hz_eq
        dsimp [m₀] at hz_ne
        split_ifs at hz_ne with h1
        · exact hz_ne (hr_edge_eq hr2_in hr1_in hmr2 hmr1 a12.symm hrz h1)
        · exact hz_ne rfl
    by_cases h3_diff : G₀.Adj r₃ mr₃ ∧ mr₃ ≠ m₀
    · refine edgesOn_erase2_le_three_contra hno2del h3_diff.2.symm
        (c5RemTwo m₀ mr₃).1 (c5RemTwo m₀ mr₃).2 s(r₁, r₂) (fun x hx y hy hxy hadj => ?_)
      obtain ⟨hx_m3, hx_er⟩ := 𝒦.mp                hx
      obtain ⟨hx_m0, _⟩ := 𝒦.mp                hx_er
      obtain ⟨hy_m3, hy_er⟩ := 𝒦.mp                hy
      obtain ⟨hy_m0, _⟩ := 𝒦.mp                hy_er
      rcases fin8_part_c5 x with hxm | hxr <;> rcases fin8_part_c5 y with hym | hyr
      · rcases c5_edge_mem_remTwo hm₀ hmr3 h3_diff.2.symm hx_m0 hx_m3 hy_m0 hy_m3
          (hc5_only hxm hym hadj) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exfalso
        have hy' : y ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [𝒥                , 𝒞                   ] at hy'
        rcases hy' with rfl | rfl | rfl
        · exact h12_cross (Or.inl rfl) hxm hx_m0 hadj.symm
        · exact h12_cross (Or.inr rfl) hxm hx_m0 hadj.symm
        · exact hx_m3 (u3 x hxm hadj.symm)
      · exfalso
        have hx' : x ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [𝒥                , 𝒞                   ] at hx'
        rcases hx' with rfl | rfl | rfl
        · exact h12_cross (Or.inl rfl) hym hy_m0 hadj
        · exact h12_cross (Or.inr rfl) hym hy_m0 hadj
        · exact hy_m3 (u3 y hym hadj)
      · have hx' : x ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        have hy' : y ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [𝒥                , 𝒞                   ] at hx' hy'
        rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj hn13
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact absurd rfl hxy
        · exact absurd hadj hn23
        · exact absurd hadj.symm hn13
        · exact absurd hadj.symm hn23
        · exact absurd rfl hxy
    · -- All cross edges hit m₀: delete (m₀, r₁)
      have hmr_ne : m₀ ≠ r₁ := ne_of_m5_r3 hm₀ hr1_in
      refine edgesOn_erase2_le_three_contra hno2del hmr_ne
        (c5RemThree m₀).1 (c5RemThree m₀).2.1 (c5RemThree m₀).2.2 (fun x hx y hy hxy hadj => ?_)
      obtain ⟨hx_r1, hx_er⟩ := 𝒦.mp                hx
      obtain ⟨hx_m0, _⟩ := 𝒦.mp                hx_er
      obtain ⟨hy_r1, hy_er⟩ := 𝒦.mp                hy
      obtain ⟨hy_m0, _⟩ := 𝒦.mp                hy_er
      rcases fin8_part_c5 x with hxm | hxr <;> rcases fin8_part_c5 y with hym | hyr
      · exact c5_edge_mem_remThree hm₀ hx_m0 hy_m0 (hc5_only hxm hym hadj)
      · exfalso
        have hy' : y ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [𝒥                , 𝒞                   ] at hy'
        rcases hy' with rfl | rfl | rfl
        · exact hy_r1 rfl
        · exact h12_cross (Or.inr rfl) hxm hx_m0 hadj.symm
        · have hxeq := u3 x hxm hadj.symm; subst hxeq
          exact h3_diff ⟨hadj.symm, hx_m0⟩
      · exfalso
        have hx' : x ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [𝒥                , 𝒞                   ] at hx'
        rcases hx' with rfl | rfl | rfl
        · exact hx_r1 rfl
        · exact h12_cross (Or.inr rfl) hym hy_m0 hadj
        · have hyeq := u3 y hym hadj; subst hyeq
          exact h3_diff ⟨hadj, hy_m0⟩
      · exfalso
        have hx' : x ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        have hy' : y ∈ ({r₁, r₂, r₃} : Finset (Fin 8)) := by rwa [hset]
        simp only [𝒥                , 𝒞                   ] at hx' hy'
        rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
        · exact hxy rfl
        · exact hx_r1 rfl
        · exact hx_r1 rfl
        · exact hy_r1 rfl
        · exact hxy rfl
        · exact hn23 hadj
        · exact hy_r1 rfl
        · exact hn23 hadj.symm
        · exact hxy rfl
  -- Now dispatch on the 8 boolean combinations of Adj(5,6), Adj(6,7), Adj(5,7)
  by_cases a56 : G₀.Adj 5 6 <;> by_cases a67 : G₀.Adj 6 7 <;> by_cases a57 : G₀.Adj 5 7
  · exact hno_tri_r ⟨a56, a67, a57.symm⟩
  · exact hp3_case_contra rfl (by decide) (by decide) (by decide)
      hm₅ hm₆ hm₇ h5m h6m h7m a56 a67 a57
  · exact hp3_case_contra (by decide) (by decide) (by decide) (by decide)
      hm₆ hm₅ hm₇ h6m h5m h7m a56.symm a57 a67
  · exact h1edge_case_contra rfl (by decide) (by decide) (by decide)
      hm₅ hm₆ hm₇ h5m h6m h7m a56 a57 a67
  · exact hp3_case_contra (by decide) (by decide) (by decide) (by decide)
      hm₅ hm₇ hm₆ h5m h7m h6m a57 a67.symm a56
  · exact h1edge_case_contra (by decide) (by decide) (by decide) (by decide)
      hm₆ hm₇ hm₅ h6m h7m h5m a67 (fun h => a56 h.symm) (fun h => a57 h.symm)
  · exact h1edge_case_contra (by decide) (by decide) (by decide) (by decide)
      hm₅ hm₇ hm₆ h5m h7m h6m a57 a56 (fun h => a67 h.symm)
  · -- 0 edges in {5, 6, 7}: pick m₀ = m₅, m₁ = (m₆ if m₆ ≠ m₅ else any other ∈ {0..4}), e_extra = s(7, m₇)
    let m₁ : Fin 8 := if m₆ = m₅ then (if m₅ = 0 then 1 else 0) else m₆
    have hm₁ : m₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by
      dsimp [m₁]; split_ifs
      · simp
      · simp
      · exact hm₆
    have hm51 : m₅ ≠ m₁ := by
      dsimp [m₁]; split_ifs with h1 h2
      · subst h2; decide
      · exact h2
      · exact Ne.symm h1
    have hm6_in : m₆ = m₅ ∨ m₆ = m₁ := by
      by_cases h1 : m₆ = m₅
      · exact Or.inl h1
      · refine Or.inr ?_
        dsimp [m₁]; rw [if_neg h1]
    refine edgesOn_erase2_le_three_contra hno2del hm51
      (c5RemTwo m₅ m₁).1 (c5RemTwo m₅ m₁).2 s(7, m₇) (fun x hx y hy hxy hadj => ?_)
    obtain ⟨hx_m1, hx_er⟩ := 𝒦.mp                hx
    obtain ⟨hx_m5, _⟩ := 𝒦.mp                hx_er
    obtain ⟨hy_m1, hy_er⟩ := 𝒦.mp                hy
    obtain ⟨hy_m5, _⟩ := 𝒦.mp                hy_er
    rcases fin8_part_c5 x with hxm | hxr <;> rcases fin8_part_c5 y with hym | hyr
    · rcases c5_edge_mem_remTwo hm₅ hm₁ hm51 hx_m5 hx_m1 hy_m5 hy_m1 (hc5_only hxm hym hadj) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · simp only [𝒥                , 𝒞                   ] at hyr
      rcases hyr with rfl | rfl | rfl
      · exfalso; exact hx_m5 (h5m x hxm hadj.symm)
      · exfalso
        have hxeq := h6m x hxm hadj.symm; subst hxeq
        rcases hm6_in with h | h
        · exact hx_m5 h
        · exact hx_m1 h
      · have hxeq := h7m x hxm hadj.symm; subst hxeq
        exact Or.inr (Or.inr Sym2.eq_swap)
    · simp only [𝒥                , 𝒞                   ] at hxr
      rcases hxr with rfl | rfl | rfl
      · exfalso; exact hy_m5 (h5m y hym hadj)
      · exfalso
        have hyeq := h6m y hym hadj; subst hyeq
        rcases hm6_in with h | h
        · exact hy_m5 h
        · exact hy_m1 h
      · have hyeq := h7m y hym hadj; subst hyeq
        exact Or.inr (Or.inr rfl)
    · exfalso
      simp only [𝒥                , 𝒞                   ] at hxr hyr
      rcases hxr with rfl | rfl | rfl <;> rcases hyr with rfl | rfl | rfl
      · exact hxy rfl
      · exact a56 hadj
      · exact a57 hadj
      · exact a56 hadj.symm
      · exact hxy rfl
      · exact a67 hadj
      · exact a57 hadj.symm
      · exact a67 hadj.symm
      · exact hxy rfl

lemma no_c4_false {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hG2 : HasSavingN G 2) (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (hnoc4 : ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
      G.Adj a₀ a₁ → G.Adj a₁ a₂ → G.Adj a₂ a₃ → G.Adj a₃ a₀ → False) : False := by
  classical
  have hcomap_s3 : ∀ (e : Fin 8 ↪ Fin 8), ¬ HasSavingN (G.comap e) 3 := by
    intro e hs3
    exact hnG3 (hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap e (fun _ => 𝒩               _) hs3))
  have hcomap_noc4 : ∀ (e : Fin 8 ↪ Fin 8),
      ∀ a₀ a₁ a₂ a₃ : Fin 8, ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup →
        (G.comap e).Adj a₀ a₁ → (G.comap e).Adj a₁ a₂ →
        (G.comap e).Adj a₂ a₃ → (G.comap e).Adj a₃ a₀ → False := by
    intro e a₀ a₁ a₂ a₃ hnd h01 h12 h23 h30
    have hnd_e : ([e a₀, e a₁, e a₂, e a₃] : List (Fin 8)).Nodup := by
      have hm : ([e a₀, e a₁, e a₂, e a₃] : List (Fin 8)) = [a₀, a₁, a₂, a₃].map e := rfl
      rw [hm]
      exact hnd.map e.injective
    exact hnoc4 (e a₀) (e a₁) (e a₂) (e a₃) hnd_e h01 h12 h23 h30
  rcases classify_packing_of_no_c4 hG2 hnG3 hnoc4 with ⟨f, hf⟩ | ⟨f, h01, h12, h20, h34, h45, h53⟩
  · obtain ⟨e, hmap, he⟩ := extend_emb_to_bij8 (by omega : 5 ≤ 8) f
    have hno2_0 := edgesOn_erase2_comap_ge e hmap hno2del
    have he0 : e 0 = f 0 := he 0; have he1 : e 1 = f 1 := he 1
    have he2 : e 2 = f 2 := he 2; have he3 : e 3 = f 3 := he 3; have he4 : e 4 = f 4 := he 4
    have hc01 : (G.comap e).Adj 0 1 := by change G.Adj (e 0) (e 1); rw [he0, he1]; simpa using hf 0
    have hc12 : (G.comap e).Adj 1 2 := by change G.Adj (e 1) (e 2); rw [he1, he2]; simpa using hf 1
    have hc23 : (G.comap e).Adj 2 3 := by change G.Adj (e 2) (e 3); rw [he2, he3]; simpa using hf 2
    have hc34 : (G.comap e).Adj 3 4 := by change G.Adj (e 3) (e 4); rw [he3, he4]; simpa using hf 3
    have hc40 : (G.comap e).Adj 4 0 := by change G.Adj (e 4) (e 0); rw [he4, he0]; simpa using hf 4
    exact c5_std_false (hcomap_s3 e) (hcomap_noc4 e) hno2_0 hc01 hc12 hc23 hc34 hc40
  · obtain ⟨e, hmap, he⟩ := extend_emb_to_bij8 (by omega : 6 ≤ 8) f
    have hno2_0 := edgesOn_erase2_comap_ge e hmap hno2del
    have he0 : e 0 = f 0 := he 0; have he1 : e 1 = f 1 := he 1; have he2 : e 2 = f 2 := he 2
    have he3 : e 3 = f 3 := he 3; have he4 : e 4 = f 4 := he 4; have he5 : e 5 = f 5 := he 5
    have ht01 : (G.comap e).Adj 0 1 := by change G.Adj (e 0) (e 1); rw [he0, he1]; exact h01
    have ht12 : (G.comap e).Adj 1 2 := by change G.Adj (e 1) (e 2); rw [he1, he2]; exact h12
    have ht20 : (G.comap e).Adj 2 0 := by change G.Adj (e 2) (e 0); rw [he2, he0]; exact h20
    have ht34 : (G.comap e).Adj 3 4 := by change G.Adj (e 3) (e 4); rw [he3, he4]; exact h34
    have ht45 : (G.comap e).Adj 4 5 := by change G.Adj (e 4) (e 5); rw [he4, he5]; exact h45
    have ht53 : (G.comap e).Adj 5 3 := by change G.Adj (e 5) (e 3); rw [he5, he3]; exact h53
    exact twok3_std_false (hcomap_s3 e) (hcomap_noc4 e) hno2_0 ht01 ht12 ht20 ht34 ht45 ht53


/- ============================================================================
   SECTION 3: The `C_4` Branch via Kernel-Checked Witness Decision Trees
   ============================================================================ -/

lemma complLiftable_compl_of_comap {m n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n) {s : ℕ}
    (h : ComplLiftable (G.comap f)ᶜ s) : ComplLiftable Gᶜ s := by
  have heq : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext x y
    simp [SimpleGraph.compl_adj, f.injective.eq_iff]
  rw [heq] at h
  exact complLiftable_of_comap f h

lemma map_univ_eq_univ8 (e : Fin 8 ↪ Fin 8) : 𝒢.map           e = 𝒢           := by
  apply 𝓿                     
  rw [𝓒              , 𝓏              , 𝔎               ]

lemma disj_finset_of_nodup_append {n : ℕ} {L₁ L₂ : List (Fin n)} (hnd : (L₁ ++ L₂).Nodup) :
    L₁.Nodup ∧ L₂.Nodup ∧ Disjoint L₁.toFinset L₂.toFinset := by
  classical
  obtain ⟨h1, h2, h3⟩ := 𝔱.mp                 hnd
  refine ⟨h1, h2, 𝒳.mpr                    (fun x hx1 hx2 => ?_)⟩
  exact h3 x (𝓑.mp                 hx1) x (𝓑.mp                 hx2) rfl

lemma hasSaving_of_c4_c4 {n : ℕ} (G : SimpleGraph (Fin n))
    {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : Fin n}
    (hnd : ([x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃] : List (Fin n)).Nodup)
    (cx0 : G.Adj x₀ x₁) (cx1 : G.Adj x₁ x₂) (cx2 : G.Adj x₂ x₃) (cx3 : G.Adj x₃ x₀)
    (cy0 : G.Adj y₀ y₁) (cy1 : G.Adj y₁ y₂) (cy2 : G.Adj y₂ y₃) (cy3 : G.Adj y₃ y₀) :
    HasSavingN G 3 := by
  classical
  have hsplit : ([x₀, x₁, x₂, x₃] ++ [y₀, y₁, y₂, y₃] : List (Fin n)).Nodup := hnd
  obtain ⟨hnd1, hnd2, hdisjL⟩ := disj_finset_of_nodup_append hsplit
  let f1 := listGetEmb [x₀, x₁, x₂, x₃] (k := 1 + 3) rfl hnd1
  let f2 := listGetEmb [y₀, y₁, y₂, y₃] (k := 1 + 3) rfl hnd2
  have hm1 : 𝒢.map           f1 = ([x₀, x₁, x₂, x₃] : List (Fin n)).toFinset := by
    ext z; rw [mem_map_listGetEmb, 𝓑                ]
  have hm2 : 𝒢.map           f2 = ([y₀, y₁, y₂, y₃] : List (Fin n)).toFinset := by
    ext z; rw [mem_map_listGetEmb, 𝓑                ]
  refine ⟨[(𝒢.map           f1, 2), (𝒢.map           f2, 2)], ?_, ?_, by simp⟩
  · rw [𝓎                 ]
    exact ⟨fun p hp => by rw [𝓋                 ] at hp; subst hp; dsimp; rwa [hm1, hm2],
      𝓁                       _ _⟩
  · intro p hp
    simp only [𝓂            , 𝓅               , or_false] at hp
    rcases hp with rfl | rfl
    · refine Or.inr ⟨1, f1, rfl, rfl, fun i => ?_⟩
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
      rcases hi with h | h | h | h
      · have : i = 0 := Fin.ext h; subst this; exact cx0
      · have : i = 1 := Fin.ext h; subst this; exact cx1
      · have : i = 2 := Fin.ext h; subst this; exact cx2
      · have : i = 3 := Fin.ext h; subst this; exact cx3
    · refine Or.inr ⟨1, f2, rfl, rfl, fun i => ?_⟩
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
      rcases hi with h | h | h | h
      · have : i = 0 := Fin.ext h; subst this; exact cy0
      · have : i = 1 := Fin.ext h; subst this; exact cy1
      · have : i = 2 := Fin.ext h; subst this; exact cy2
      · have : i = 3 := Fin.ext h; subst this; exact cy3

lemma compl2_of_nodup8 {n : ℕ} (G : SimpleGraph (Fin n))
    {a₀ a₁ p₀ p₁ b₀ b₁ q₀ q₁ : Fin n}
    (hnd : ([a₀, a₁, p₀, p₁, b₀, b₁, q₀, q₁] : List (Fin n)).Nodup)
    (na0p0 : ¬ G.Adj a₀ p₀) (na0p1 : ¬ G.Adj a₀ p₁)
    (na1p0 : ¬ G.Adj a₁ p₀) (na1p1 : ¬ G.Adj a₁ p₁)
    (nb0q0 : ¬ G.Adj b₀ q₀) (nb0q1 : ¬ G.Adj b₀ q₁)
    (nb1q0 : ¬ G.Adj b₁ q₀) (nb1q1 : ¬ G.Adj b₁ q₁) :
    ComplLiftable Gᶜ 4 := by
  classical
  have hsplit : ([a₀, a₁, p₀, p₁] ++ [b₀, b₁, q₀, q₁] : List (Fin n)).Nodup := hnd
  obtain ⟨hndA, hndB, hdisjAB⟩ := disj_finset_of_nodup_append hsplit
  have hsplitA : ([a₀, a₁] ++ [p₀, p₁] : List (Fin n)).Nodup := hndA
  obtain ⟨hnda, hndp, hdisjA⟩ := disj_finset_of_nodup_append hsplitA
  have hsplitB : ([b₀, b₁] ++ [q₀, q₁] : List (Fin n)).Nodup := hndB
  obtain ⟨hndb, hndq, hdisjB⟩ := disj_finset_of_nodup_append hsplitB
  have ha : a₀ ≠ a₁ := by simpa using hnda
  have hp : p₀ ≠ p₁ := by simpa using hndp
  have hb : b₀ ≠ b₁ := by simpa using hndb
  have hq : q₀ ≠ q₁ := by simpa using hndq
  have hdA : Disjoint ({a₀, a₁} : Finset (Fin n)) {p₀, p₁} := by
    convert hdisjA <;> (ext z; simp)
  have hdB : Disjoint ({b₀, b₁} : Finset (Fin n)) {q₀, q₁} := by
    convert hdisjB <;> (ext z; simp)
  have hd4 : Disjoint ({a₀, a₁, p₀, p₁} : Finset (Fin n)) {b₀, b₁, q₀, q₁} := by
    convert hdisjAB <;> (ext z; simp)
  have hB1 := liftableElem_compl_of_zero_cross G ha hp hdA (fun x hx y hy => by
    simp only [𝒥                , 𝒞                   ] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact na0p0
    · exact na0p1
    · exact na1p0
    · exact na1p1)
  have hB2 := liftableElem_compl_of_zero_cross G hb hq hdB (fun x hx y hy => by
    simp only [𝒥                , 𝒞                   ] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact nb0q0
    · exact nb0q1
    · exact nb1q0
    · exact nb1q1)
  exact complLiftable_of_two_4sets hd4 hB1 hB2

lemma compl10_of_nodup8 {n : ℕ} (G : SimpleGraph (Fin n))
    {a₀ a₁ z r b₀ b₁ q₀ q₁ : Fin n}
    (hnd : ([a₀, a₁, z, r, b₀, b₁, q₀, q₁] : List (Fin n)).Nodup)
    (hna : ¬ G.Adj a₀ a₁) (hnzr : ¬ G.Adj z r)
    (hza0 : ¬ G.Adj z a₀) (hza1 : ¬ G.Adj z a₁) (hra1 : ¬ G.Adj r a₁)
    (nb0q0 : ¬ G.Adj b₀ q₀) (nb0q1 : ¬ G.Adj b₀ q₁)
    (nb1q0 : ¬ G.Adj b₁ q₀) (nb1q1 : ¬ G.Adj b₁ q₁) :
    ComplLiftable Gᶜ 4 := by
  classical
  have hsplit : ([a₀, a₁, z, r] ++ [b₀, b₁, q₀, q₁] : List (Fin n)).Nodup := hnd
  obtain ⟨hndA, hndB, hdisjAB⟩ := disj_finset_of_nodup_append hsplit
  have hsplitA : ([a₀, a₁] ++ [z, r] : List (Fin n)).Nodup := hndA
  obtain ⟨hnda, hndp, hdisjA⟩ := disj_finset_of_nodup_append hsplitA
  have hsplitB : ([b₀, b₁] ++ [q₀, q₁] : List (Fin n)).Nodup := hndB
  obtain ⟨hndb, hndq, hdisjB⟩ := disj_finset_of_nodup_append hsplitB
  have ha : a₀ ≠ a₁ := by simpa using hnda
  have hp : z ≠ r := by simpa using hndp
  have hb : b₀ ≠ b₁ := by simpa using hndb
  have hq : q₀ ≠ q₁ := by simpa using hndq
  have hdA : Disjoint ({a₀, a₁} : Finset (Fin n)) {z, r} := by
    convert hdisjA <;> (ext w; simp)
  have hdB : Disjoint ({b₀, b₁} : Finset (Fin n)) {q₀, q₁} := by
    convert hdisjB <;> (ext w; simp)
  have hd4 : Disjoint ({a₀, a₁, z, r} : Finset (Fin n)) {b₀, b₁, q₀, q₁} := by
    convert hdisjAB <;> (ext w; simp)
  have hB1 := liftableElem_compl_of_one_edge G ha hp hdA hna hnzr hza0 hza1 hra1
  have hB2 := liftableElem_compl_of_zero_cross G hb hq hdB (fun x hx y hy => by
    simp only [𝒥                , 𝒞                   ] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact nb0q0
    · exact nb0q1
    · exact nb1q0
    · exact nb1q1)
  exact complLiftable_of_two_4sets hd4 hB1 hB2

inductive DTree where
  | br (u v : Nat) (lo hi : DTree)
  | del2 (u v : Nat)
  | c6 (a b c d e f : Nat)
  | c7 (a b c d e f g : Nat)
  | k3c4 (x y z a b c d : Nat)
  | c4c4 (a b c d : Nat)
  | d5 (a b c d e : Nat)
  | compl2 (a0 a1 p0 p1 b0 b1 q0 q1 : Nat)
  | compl10 (a0 a1 z r b0 b1 q0 q1 : Nat)

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !Nat.beq x y) && nodupNat xs

def allLt8 (L : List Nat) : Bool := L.all (fun x => Nat.ble (x + 1) 8)

def memSym (u v : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: xs => (Nat.beq u a && Nat.beq v b) || (Nat.beq u b && Nat.beq v a) || memSym u v xs

def pairs8Nat : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),
   (1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,6),(2,7),
   (3,4),(3,5),(3,6),(3,7),
   (4,5),(4,6),(4,7),
   (5,6),(5,7),
   (6,7)]

def countMaxEdges (u v : Nat) (neg : List (Nat × Nat)) : Nat :=
  (pairs8Nat.filter fun (a, b) =>
    !Nat.beq a u && !Nat.beq a v && !Nat.beq b u && !Nat.beq b v && !memSym a b neg).length

def countPosIn5 (vs : List Nat) (pos : List (Nat × Nat)) : Nat :=
  (pairs8Nat.filter fun (a, b) =>
    vs.any (Nat.beq a) && vs.any (Nat.beq b) && memSym a b pos).length

def verifyDTree (pos neg : List (Nat × Nat)) : DTree → Bool
  | .br u v lo hi =>
      Nat.ble (u + 1) 8 && Nat.ble (v + 1) 8 &&
      verifyDTree pos ((u, v) :: neg) lo && verifyDTree ((u, v) :: pos) neg hi
  | .del2 u v =>
      Nat.ble (u + 1) 8 && Nat.ble (v + 1) 8 && !Nat.beq u v &&
      Nat.ble (countMaxEdges u v neg) 3
  | .c6 a b c d e f =>
      allLt8 [a,b,c,d,e,f] && nodupNat [a,b,c,d,e,f] &&
      memSym a b pos && memSym b c pos && memSym c d pos &&
      memSym d e pos && memSym e f pos && memSym f a pos
  | .c7 a b c d e f g =>
      allLt8 [a,b,c,d,e,f,g] && nodupNat [a,b,c,d,e,f,g] &&
      memSym a b pos && memSym b c pos && memSym c d pos &&
      memSym d e pos && memSym e f pos && memSym f g pos && memSym g a pos
  | .k3c4 x y z a b c d =>
      allLt8 [x,y,z,a,b,c,d] && nodupNat [x,y,z,a,b,c,d] &&
      memSym x y pos && memSym y z pos && memSym z x pos &&
      memSym a b pos && memSym b c pos && memSym c d pos && memSym d a pos
  | .c4c4 a b c d =>
      allLt8 [a,b,c,d] && nodupNat [0,1,2,3,a,b,c,d] &&
      memSym 0 1 pos && memSym 1 2 pos && memSym 2 3 pos && memSym 3 0 pos &&
      memSym a b pos && memSym b c pos && memSym c d pos && memSym d a pos
  | .d5 a b c d e =>
      allLt8 [a,b,c,d,e] && nodupNat [a,b,c,d,e] &&
      Nat.ble 8 (countPosIn5 [a,b,c,d,e] pos)
  | .compl2 a0 a1 p0 p1 b0 b1 q0 q1 =>
      allLt8 [a0,a1,p0,p1,b0,b1,q0,q1] && nodupNat [a0,a1,p0,p1,b0,b1,q0,q1] &&
      memSym a0 p0 neg && memSym a0 p1 neg && memSym a1 p0 neg && memSym a1 p1 neg &&
      memSym b0 q0 neg && memSym b0 q1 neg && memSym b1 q0 neg && memSym b1 q1 neg
  | .compl10 a0 a1 z r b0 b1 q0 q1 =>
      allLt8 [a0,a1,z,r,b0,b1,q0,q1] && nodupNat [a0,a1,z,r,b0,b1,q0,q1] &&
      memSym a0 a1 neg && memSym z r neg && memSym z a0 neg && memSym z a1 neg && memSym r a1 neg &&
      memSym b0 q0 neg && memSym b0 q1 neg && memSym b1 q0 neg && memSym b1 q1 neg

def toFin8 (k : Nat) : Fin 8 := ⟨k % 8, 𝓀          _ (by omega)⟩

lemma toFin8_val {k : Nat} (hk : k < 8) : (toFin8 k).1 = k := 𝓍                hk

lemma toFin8_eq_self (x : Fin 8) : toFin8 x.1 = x := Fin.ext (toFin8_val x.2)

lemma toFin8_inj {a b : Nat} (ha : a < 8) (hb : b < 8) (h : toFin8 a = toFin8 b) : a = b := by
  have hv := congrArg Fin.val h
  rwa [toFin8_val ha, toFin8_val hb] at hv

lemma lt8_of_ble {x : Nat} (h : Nat.ble (x + 1) 8 = true) : x < 8 := by
  have := 𝓘                     h
  omega

lemma nodup_of_nodupNat {L : List Nat} (hnd : nodupNat L = true) : L.Nodup := by
  induction L with
  | nil => exact 𝓣             
  | cons x xs ih =>
    dsimp only [nodupNat] at hnd
    rw [𝒶               ] at hnd
    rw [𝓔              ]
    refine ⟨fun hx => ?_, ih hnd.2⟩
    have h1 := 𝓛.mp                hnd.1 x hx
    simp at h1

lemma nodup_map_toFin8 {L : List Nat} (hlt : allLt8 L = true) (hnd : nodupNat L = true) :
    (L.map toFin8).Nodup := by
  induction L with
  | nil => exact 𝓣             
  | cons x xs ih =>
    dsimp only [allLt8] at hlt
    rw [𝔓            , 𝒶               ] at hlt
    dsimp only [nodupNat] at hnd
    rw [𝒶               ] at hnd
    rw [𝓪            , 𝓔              ]
    refine ⟨fun hmem => ?_, ih hlt.2 hnd.2⟩
    obtain ⟨y, hy, heq⟩ := 𝓭.mp            hmem
    have hx8 := lt8_of_ble hlt.1
    have hy8 := lt8_of_ble (𝓛.mp                hlt.2 y hy)
    have hxy := toFin8_inj hx8 hy8 heq.symm
    subst hxy
    have hneq := 𝓛.mp                hnd.1 x hy
    simp at hneq

lemma adj_of_memSym_pos {G : SimpleGraph (Fin 8)} {pos : List (Nat × Nat)}
    (hpos : ∀ p ∈ pos, p.1 < 8 ∧ p.2 < 8 ∧ G.Adj (toFin8 p.1) (toFin8 p.2))
    {u v : Nat} (hm : memSym u v pos = true) : G.Adj (toFin8 u) (toFin8 v) := by
  induction pos with
  | nil => simp [memSym] at hm
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    dsimp only [memSym] at hm
    rw [𝓯              , 𝓯              ] at hm
    rcases hm with (h1 | h2) | h3
    · rw [𝒶               ] at h1
      rw [𝒽                     h1.1, 𝒽                     h1.2]
      exact (hpos (a, b) 𝒻                 ).2.2
    · rw [𝒶               ] at h2
      rw [𝒽                     h2.1, 𝒽                     h2.2]
      exact (hpos (a, b) 𝒻                 ).2.2.symm
    · exact ih (fun p hp => hpos p (𝓉                    _ hp)) h3

lemma not_adj_of_memSym_neg {G : SimpleGraph (Fin 8)} {neg : List (Nat × Nat)}
    (hneg : ∀ p ∈ neg, p.1 < 8 → p.2 < 8 → ¬ G.Adj (toFin8 p.1) (toFin8 p.2))
    {u v : Nat} (hu : u < 8) (hv : v < 8) (hm : memSym u v neg = true) :
    ¬ G.Adj (toFin8 u) (toFin8 v) := by
  induction neg with
  | nil => simp [memSym] at hm
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    dsimp only [memSym] at hm
    rw [𝓯              , 𝓯              ] at hm
    rcases hm with (h1 | h2) | h3
    · rw [𝒶               ] at h1
      have ha := 𝒽                     h1.1; subst ha
      have hb := 𝒽                     h1.2; subst hb
      exact hneg (u, v) 𝒻                  hu hv
    · rw [𝒶               ] at h2
      have hb := 𝒽                     h2.1; subst hb
      have ha := 𝒽                     h2.2; subst ha
      intro hadj
      exact hneg (v, u) 𝒻                  hv hu hadj.symm
    · exact ih (fun p hp => hneg p (𝓉                    _ hp)) h3

lemma check_mem_pairs8Nat :
    ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all (fun i =>
      ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all (fun j =>
        !Nat.ble (i + 1) j || pairs8Nat.any (fun p => Nat.beq p.1 i && Nat.beq p.2 j))) = true := by
  decide

lemma mem_pairs8Nat_of_lt (a b : Fin 8) (hlt : a < b) : (a.1, b.1) ∈ pairs8Nat := by
  have ha : a.1 ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat) := by
    have := a.2; simp only [𝓂            , 𝓅               , or_false]; omega
  have hb : b.1 ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat) := by
    have := b.2; simp only [𝓂            , 𝓅               , or_false]; omega
  have h1 := 𝓛.mp                (𝓛.mp                check_mem_pairs8Nat a.1 ha) b.1 hb
  have hble : Nat.ble (a.1 + 1) b.1 = true := Nat.ble_eq.mpr hlt
  have h1' : pairs8Nat.any (fun p => Nat.beq p.1 a.1 && Nat.beq p.2 b.1) = true := by
    rw [hble] at h1; exact h1
  obtain ⟨⟨x, y⟩, hmem, hxy⟩ := 𝓸.mp                h1'
  rw [𝒶               ] at hxy
  rw [← 𝒽                     hxy.1, ← 𝒽                     hxy.2]
  exact hmem

lemma not_beq_of_ne {a b : Nat} (h : a ≠ b) : (!Nat.beq a b) = true := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (𝒽                     h') h

lemma pairs8Nat_props :
    nodupNat (pairs8Nat.map (fun p => p.1 * 8 + p.2)) = true ∧
    pairs8Nat.all (fun p => Nat.ble (p.1 + 1) p.2 && Nat.ble (p.2 + 1) 8) = true := by
  decide

lemma dtree_del2_false {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    {neg : List (Nat × Nat)}
    (hneg : ∀ p ∈ neg, p.1 < 8 → p.2 < 8 → ¬ G.Adj (toFin8 p.1) (toFin8 p.2))
    {u v : Nat} (hu : u < 8) (hv : v < 8) (hne : (!Nat.beq u v) = true)
    (hcnt : Nat.ble (countMaxEdges u v neg) 3 = true) : False := by
  classical
  have huv_nat : u ≠ v := by rintro rfl; simp at hne
  have huv : toFin8 u ≠ toFin8 v := fun h => huv_nat (toFin8_inj hu hv h)
  let S := ((𝒢           : Finset (Fin 8)).erase (toFin8 u)).erase (toFin8 v)
  let P := (S ×ˢ S).filter (fun q => q.1 < q.2 ∧ G.Adj q.1 q.2)
  let L := pairs8Nat.filter fun (a, b) =>
    !Nat.beq a u && !Nat.beq a v && !Nat.beq b u && !Nat.beq b v && !memSym a b neg
  have hinj : 𝓆                  (fun q : Fin 8 × Fin 8 => (q.1.1, q.2.1)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsub : P.image (fun q => (q.1.1, q.2.1)) ⊆ L.toFinset := by
    intro z hz
    obtain ⟨⟨x, y⟩, hxyP, rfl⟩ := 𝓊.mp                hz
    obtain ⟨hxyS, hlt, hadj⟩ := 𝒜.mp                 hxyP
    obtain ⟨hxS, hyS⟩ := 𝒹.mp                  hxyS
    have hxv : x ≠ toFin8 v := (𝒦.mp                hxS).1
    have hxu : x ≠ toFin8 u := (𝒦.mp                (𝒦.mp                hxS).2).1
    have hyv : y ≠ toFin8 v := (𝒦.mp                hyS).1
    have hyu : y ≠ toFin8 u := (𝒦.mp                (𝒦.mp                hyS).2).1
    have hx_ne_u : (!Nat.beq x.1 u) = true :=
      not_beq_of_ne (fun h => hxu (by rw [← toFin8_eq_self x, h]))
    have hx_ne_v : (!Nat.beq x.1 v) = true :=
      not_beq_of_ne (fun h => hxv (by rw [← toFin8_eq_self x, h]))
    have hy_ne_u : (!Nat.beq y.1 u) = true :=
      not_beq_of_ne (fun h => hyu (by rw [← toFin8_eq_self y, h]))
    have hy_ne_v : (!Nat.beq y.1 v) = true :=
      not_beq_of_ne (fun h => hyv (by rw [← toFin8_eq_self y, h]))
    have hnmem : (!memSym x.1 y.1 neg) = true := by
      rw [𝔸                ]
      by_contra htr
      have htr' : memSym x.1 y.1 neg = true := 𝔹                            htr
      have hnG := not_adj_of_memSym_neg hneg x.2 y.2 htr'
      rw [toFin8_eq_self x, toFin8_eq_self y] at hnG
      exact hnG hadj
    rw [𝓑                ]
    refine 𝓻.mpr               ⟨mem_pairs8Nat_of_lt x y hlt, ?_⟩
    simp [hx_ne_u, hx_ne_v, hy_ne_u, hy_ne_v, hnmem]
  have h1 : P.card = (P.image (fun q => (q.1.1, q.2.1))).card :=
    (𝔫                              P hinj).symm
  have h2 : (P.image (fun q => (q.1.1, q.2.1))).card ≤ L.toFinset.card := 𝒴                   hsub
  have h3 : L.toFinset.card ≤ L.length := 𝔮                     L
  have h4 : L.length ≤ 3 := 𝓘                     hcnt
  have h5 : 4 ≤ P.card := hno2del (toFin8 u) (toFin8 v) huv
  omega

lemma dtree_d5_false {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    {pos : List (Nat × Nat)}
    (hpos : ∀ p ∈ pos, p.1 < 8 ∧ p.2 < 8 ∧ G.Adj (toFin8 p.1) (toFin8 p.2))
    {a b c d e : Nat}
    (hlt : allLt8 [a, b, c, d, e] = true) (hnd : nodupNat [a, b, c, d, e] = true)
    (hcnt : Nat.ble 8 (countPosIn5 [a, b, c, d, e] pos) = true) : False := by
  classical
  let vs : List Nat := [a, b, c, d, e]
  let vsF : List (Fin 8) := vs.map toFin8
  have hndF : vsF.Nodup := nodup_map_toFin8 hlt hnd
  let B : Finset (Fin 8) := vsF.toFinset
  have hB5 : B.card = 5 := by
    rw [𝓼                           hndF]
    rfl
  have hpairs_nd : pairs8Nat.Nodup :=
    𝓱                 (fun p : Nat × Nat => p.1 * 8 + p.2) (nodup_of_nodupNat pairs8Nat_props.1)
  let L := pairs8Nat.filter fun (x, y) =>
    vs.any (Nat.beq x) && vs.any (Nat.beq y) && memSym x y pos
  have hL_nd : L.Nodup := hpairs_nd.filter _
  let toPair8 : Nat × Nat → Fin 8 × Fin 8 := fun p => (toFin8 p.1, toFin8 p.2)
  have hL_lt : ∀ p ∈ L, p.1 < p.2 ∧ p.2 < 8 := by
    intro p hp
    have hm := (𝓻.mp               hp).1
    have hb := 𝓛.mp                pairs8Nat_props.2 p hm
    rw [𝒶               ] at hb
    exact ⟨𝓘                     hb.1, 𝓘                     hb.2⟩
  have hLP_nd : (L.map toPair8).Nodup := by
    refine (𝔰                         hL_nd).mpr (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    obtain ⟨h1_lt, h1_8⟩ := hL_lt p₁ hp₁
    obtain ⟨h2_lt, h2_8⟩ := hL_lt p₂ hp₂
    obtain ⟨r1, r2⟩ := Prod.mk.inj heq
    exact Prod.ext (toFin8_inj (by omega) (by omega) r1) (toFin8_inj h1_8 h2_8 r2)
  have hsub : (L.map toPair8).toFinset ⊆ (B ×ˢ B).filter (fun q => q.1 < q.2 ∧ G.Adj q.1 q.2) := by
    intro q hq
    rw [𝓑                ] at hq
    obtain ⟨⟨x, y⟩, hxyL, rfl⟩ := 𝓭.mp            hq
    obtain ⟨hxy_lt, hy_8⟩ := hL_lt (x, y) hxyL
    have hx_8 : x < 8 := by omega
    have hflt := (𝓻.mp               hxyL).2
    dsimp only at hflt
    rw [𝒶               , 𝒶               ] at hflt
    obtain ⟨⟨hx_vs, hy_vs⟩, hmem_pos⟩ := hflt
    obtain ⟨zx, hzx, hxeq⟩ := 𝓸.mp                hx_vs
    obtain ⟨zy, hzy, hyeq⟩ := 𝓸.mp                hy_vs
    have hxB : toFin8 x ∈ B := by
      rw [𝒽                     hxeq]
      exact 𝓑.mpr                 (𝔍                   hzx)
    have hyB : toFin8 y ∈ B := by
      rw [𝒽                     hyeq]
      exact 𝓑.mpr                 (𝔍                   hzy)
    have hltF : toFin8 x < toFin8 y := by
      change (toFin8 x).1 < (toFin8 y).1
      rw [toFin8_val hx_8, toFin8_val hy_8]
      exact hxy_lt
    have hadj := adj_of_memSym_pos hpos hmem_pos
    exact 𝒜.mpr                 ⟨𝒹.mpr                  ⟨hxB, hyB⟩, hltF, hadj⟩
  have hlen8 : 8 ≤ L.length := 𝓘                     hcnt
  have hcard_ge : 8 ≤ edgesOn G B := by
    have hc1 := 𝓼                           hLP_nd
    rw [𝔵              ] at hc1
    have hc2 := 𝒴                   hsub
    dsimp only [edgesOn]
    omega
  exact hnG3 (hasSaving_of_d5 G hB5 hcard_ge)

lemma allLt8_cons {x : Nat} {xs : List Nat} (h : allLt8 (x :: xs) = true) :
    x < 8 ∧ allLt8 xs = true := by
  dsimp only [allLt8] at h
  rw [𝔓            , 𝒶               ] at h
  exact ⟨lt8_of_ble h.1, h.2⟩

lemma dtree_sound {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (t : DTree) :
    ∀ (pos neg : List (Nat × Nat)),
      (∀ p ∈ pos, p.1 < 8 ∧ p.2 < 8 ∧ G.Adj (toFin8 p.1) (toFin8 p.2)) →
      (∀ p ∈ neg, p.1 < 8 → p.2 < 8 → ¬ G.Adj (toFin8 p.1) (toFin8 p.2)) →
      verifyDTree pos neg t = true →
      ComplLiftable Gᶜ 4 := by
  induction t with
  | br u v lo hi ih_lo ih_hi =>
    intro pos neg hpos hneg hver
    dsimp only [verifyDTree] at hver
    simp only [𝒶               ] at hver
    obtain ⟨⟨⟨hu_b, hv_b⟩, hlo⟩, hhi⟩ := hver
    have hu := lt8_of_ble hu_b
    have hv := lt8_of_ble hv_b
    by_cases hadj : G.Adj (toFin8 u) (toFin8 v)
    · refine ih_hi ((u, v) :: pos) neg (fun p hp => ?_) hneg hhi
      rcases 𝓂.mp             hp with rfl | hp'
      · exact ⟨hu, hv, hadj⟩
      · exact hpos p hp'
    · refine ih_lo pos ((u, v) :: neg) hpos (fun p hp hp1 hp2 => ?_) hlo
      rcases 𝓂.mp             hp with rfl | hp'
      · exact hadj
      · exact hneg p hp' hp1 hp2
  | del2 u v =>
    intro pos neg _ hneg hver
    dsimp only [verifyDTree] at hver
    simp only [𝒶               ] at hver
    obtain ⟨⟨⟨hu_b, hv_b⟩, hne⟩, hcnt⟩ := hver
    exact False.elim (dtree_del2_false hno2del hneg (lt8_of_ble hu_b) (lt8_of_ble hv_b) hne hcnt)
  | c6 a b c d e f =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [𝒶               ] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, m0⟩, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩ := hver
    have hndF := nodup_map_toFin8 hlt hnd
    exact False.elim (hnG3 (hasSaving_of_c6 G hndF
      (adj_of_memSym_pos hpos m0) (adj_of_memSym_pos hpos m1) (adj_of_memSym_pos hpos m2)
      (adj_of_memSym_pos hpos m3) (adj_of_memSym_pos hpos m4) (adj_of_memSym_pos hpos m5)))
  | c7 a b c d e f g =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [𝒶               ] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, m0⟩, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩ := hver
    have hndF := nodup_map_toFin8 hlt hnd
    exact False.elim (hnG3 (hasSaving_of_c7 G hndF
      (adj_of_memSym_pos hpos m0) (adj_of_memSym_pos hpos m1) (adj_of_memSym_pos hpos m2)
      (adj_of_memSym_pos hpos m3) (adj_of_memSym_pos hpos m4) (adj_of_memSym_pos hpos m5)
      (adj_of_memSym_pos hpos m6)))
  | k3c4 x y z a b c d =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [𝒶               ] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, t0⟩, t1⟩, t2⟩, c0⟩, c1⟩, c2⟩, c3⟩ := hver
    have hndF : ([toFin8 x, toFin8 y, toFin8 z] ++ [toFin8 a, toFin8 b, toFin8 c, toFin8 d]).Nodup :=
      nodup_map_toFin8 hlt hnd
    obtain ⟨_, hnd2, hdisjL⟩ := disj_finset_of_nodup_append hndF
    have hdisj : Disjoint ({toFin8 x, toFin8 y, toFin8 z} : Finset (Fin 8))
        {toFin8 a, toFin8 b, toFin8 c, toFin8 d} := by
      convert hdisjL <;> (ext w; simp)
    exact False.elim (hnG3 (hasSaving_of_k3_c4 G
      (adj_of_memSym_pos hpos t0) (adj_of_memSym_pos hpos t1) (adj_of_memSym_pos hpos t2)
      (adj_of_memSym_pos hpos c0) (adj_of_memSym_pos hpos c1) (adj_of_memSym_pos hpos c2)
      (adj_of_memSym_pos hpos c3) hnd2 hdisj))
  | c4c4 a b c d =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [𝒶               ] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt4, hnd8⟩, x0⟩, x1⟩, x2⟩, x3⟩, y0⟩, y1⟩, y2⟩, y3⟩ := hver
    have hlt8 : allLt8 [0, 1, 2, 3, a, b, c, d] = true := by
      dsimp only [allLt8] at hlt4 ⊢
      simpa using hlt4
    have hndF := nodup_map_toFin8 hlt8 hnd8
    exact False.elim (hnG3 (hasSaving_of_c4_c4 G hndF
      (adj_of_memSym_pos hpos x0) (adj_of_memSym_pos hpos x1)
      (adj_of_memSym_pos hpos x2) (adj_of_memSym_pos hpos x3)
      (adj_of_memSym_pos hpos y0) (adj_of_memSym_pos hpos y1)
      (adj_of_memSym_pos hpos y2) (adj_of_memSym_pos hpos y3)))
  | d5 a b c d e =>
    intro pos neg hpos _ hver
    dsimp only [verifyDTree] at hver
    simp only [𝒶               ] at hver
    obtain ⟨⟨hlt, hnd⟩, hcnt⟩ := hver
    exact False.elim (dtree_d5_false hnG3 hpos hlt hnd hcnt)
  | compl2 a0 a1 p0 p1 b0 b1 q0 q1 =>
    intro pos neg _ hneg hver
    dsimp only [verifyDTree] at hver
    simp only [𝒶               ] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩ := hver
    have hndF := nodup_map_toFin8 hlt hnd
    obtain ⟨ha0, hlt⟩ := allLt8_cons hlt; obtain ⟨ha1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hp0, hlt⟩ := allLt8_cons hlt; obtain ⟨hp1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hb0, hlt⟩ := allLt8_cons hlt; obtain ⟨hb1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hq0, hlt⟩ := allLt8_cons hlt; obtain ⟨hq1, _⟩ := allLt8_cons hlt
    exact compl2_of_nodup8 G hndF
      (not_adj_of_memSym_neg hneg ha0 hp0 n1) (not_adj_of_memSym_neg hneg ha0 hp1 n2)
      (not_adj_of_memSym_neg hneg ha1 hp0 n3) (not_adj_of_memSym_neg hneg ha1 hp1 n4)
      (not_adj_of_memSym_neg hneg hb0 hq0 n5) (not_adj_of_memSym_neg hneg hb0 hq1 n6)
      (not_adj_of_memSym_neg hneg hb1 hq0 n7) (not_adj_of_memSym_neg hneg hb1 hq1 n8)
  | compl10 a0 a1 z r b0 b1 q0 q1 =>
    intro pos neg _ hneg hver
    dsimp only [verifyDTree] at hver
    simp only [𝒶               ] at hver
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hnd⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩ := hver
    have hndF := nodup_map_toFin8 hlt hnd
    obtain ⟨ha0, hlt⟩ := allLt8_cons hlt; obtain ⟨ha1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hz, hlt⟩ := allLt8_cons hlt; obtain ⟨hr, hlt⟩ := allLt8_cons hlt
    obtain ⟨hb0, hlt⟩ := allLt8_cons hlt; obtain ⟨hb1, hlt⟩ := allLt8_cons hlt
    obtain ⟨hq0, hlt⟩ := allLt8_cons hlt; obtain ⟨hq1, _⟩ := allLt8_cons hlt
    exact compl10_of_nodup8 G hndF
      (not_adj_of_memSym_neg hneg ha0 ha1 n1) (not_adj_of_memSym_neg hneg hz hr n2)
      (not_adj_of_memSym_neg hneg hz ha0 n3) (not_adj_of_memSym_neg hneg hz ha1 n4)
      (not_adj_of_memSym_neg hneg hr ha1 n5)
      (not_adj_of_memSym_neg hneg hb0 hq0 n6) (not_adj_of_memSym_neg hneg hb0 hq1 n7)
      (not_adj_of_memSym_neg hneg hb1 hq0 n8) (not_adj_of_memSym_neg hneg hb1 hq1 n9)

def treeA : DTree := (.br 3 7 (.br 1 7 (.br 6 7 (.br 4 5 (.br 5 7 (.br 4 6 (.del2 0 2) (.br 5 6 (.del2 0 2) (.br 1 3 
  (.del2 0 2) (.br 4 7 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) 
  (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 1 2 3 0 4 6 5)) (.c6 0 1 2 4 6 5))) (.br 0 4 
  (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 0 1 3 2 4 6 5)) (.c6 0 1 2 5 6 4))) (.br 2 6 (.br 2 5 
  (.br 2 4 (.br 0 6 (.br 0 5 (.compl2 1 3 4 7 0 2 5 6) (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 1 2 3 0 4 6 5))) 
  (.k3c4 1 2 3 0 6 4 7)) (.c6 0 1 3 2 4 7)) (.c7 0 3 2 5 6 4 7)) (.c6 0 1 2 6 4 7))) (.br 0 6 (.br 0 5 
  (.br 2 6 (.br 2 5 (.compl2 1 3 4 7 0 2 5 6) (.br 0 4 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 0 1 3 2 4 6 5)) 
  (.c6 0 1 2 5 6 4))) (.k3c4 0 1 3 2 6 4 7)) (.c7 0 3 2 7 4 6 5)) (.c7 0 1 3 2 7 4 6))))))) (.br 5 6 
  (.br 4 7 (.del2 0 2) (.br 1 3 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.br 2 5 (.br 0 5 
  (.compl2 1 3 4 7 0 2 5 6) (.br 2 4 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 1 2 3 0 4 7 5)) (.c7 0 1 3 2 4 7 5))) 
  (.br 0 4 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 0 1 3 2 4 7 5)) (.c6 0 1 2 5 7 4))) (.br 2 7 
  (.br 2 5 (.br 2 4 (.br 0 7 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.k3c4 1 2 3 0 4 7 5))) (.k3c4 1 2 3 0 6 4 7)) (.c6 0 1 3 2 4 6)) (.c7 0 3 2 5 7 4 6)) (.c7 0 1 3 2 7 4 6))) 
  (.br 0 7 (.br 0 5 (.br 2 7 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.k3c4 0 1 3 2 4 7 5)) (.c6 0 1 2 5 7 4))) (.k3c4 0 1 3 2 6 4 7)) (.c7 0 3 2 6 4 7 5)) (.c6 0 1 2 6 4 7)))))) 
  (.br 4 7 (.br 1 3 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 1 2 3 0 4 6 5)) (.c6 0 1 2 5 6 4))) (.br 0 5 
  (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 4 6 5)) (.c6 0 1 2 4 6 5))) (.br 2 6 (.br 2 4 
  (.br 2 5 (.br 0 6 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.br 0 5 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 1 2 3 0 4 6 5))) 
  (.k3c4 1 2 3 0 6 5 7)) (.c6 0 1 3 2 5 7)) (.c7 0 3 2 4 6 5 7)) (.c6 0 1 2 6 5 7))) (.br 0 6 (.br 0 4 
  (.br 2 6 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.br 0 5 (.br 2 5 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 0 1 3 2 4 6 5)) 
  (.c6 0 1 2 4 6 5))) (.k3c4 0 1 3 2 6 5 7)) (.c7 0 3 2 7 5 6 4)) (.c7 0 1 3 2 7 5 6))))) (.br 4 6 
  (.br 1 3 (.del2 0 2) (.br 2 6 (.br 0 6 (.br 2 4 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.br 2 5 (.br 0 5 
  (.compl2 1 3 4 7 0 2 5 6) (.k3c4 1 2 3 0 4 7 5)) (.c6 0 1 2 5 7 4))) (.br 0 5 (.br 2 5 (.compl2 1 3 4 7 0 2 5 6) 
  (.k3c4 0 1 3 2 4 7 5)) (.c7 0 1 3 2 4 7 5))) (.br 2 7 (.br 2 4 (.br 2 5 (.br 0 7 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 1 2 3 0 4 7 5))) (.k3c4 1 2 3 0 6 5 7)) (.c6 0 1 3 2 5 6)) 
  (.c7 0 3 2 4 7 5 6)) (.c7 0 1 3 2 7 5 6))) (.br 0 7 (.br 0 4 (.br 2 7 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 4 7 5)) (.c7 0 1 3 2 4 7 5))) (.k3c4 0 1 3 2 6 5 7)) 
  (.c7 0 3 2 6 5 7 4)) (.c6 0 1 2 6 5 7)))) (.c4c4 4 6 5 7))))) (.br 5 7 (.br 5 6 (.br 4 7 (.del2 0 2) 
  (.br 1 3 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) 
  (.br 2 5 (.del2 0 4) (.c7 0 1 3 2 5 4 6))) (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 5 4 6)) 
  (.c7 0 1 3 2 6 4 5))) (.br 2 6 (.br 2 5 (.del2 0 4) (.c6 0 1 2 5 4 7)) (.c6 0 1 2 6 4 7))) (.br 0 6 
  (.br 0 5 (.br 2 6 (.br 2 5 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 0 1 3 2 5 4 7)) (.k3c4 0 1 3 2 6 4 7)) 
  (.c6 0 1 2 7 4 5)) (.c7 0 1 3 2 7 4 6)))))) (.br 4 6 (.br 1 3 (.del2 0 2) (.br 4 7 (.del2 0 2) 
  (.br 2 7 (.br 0 7 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.k3c4 1 2 3 0 4 5 6)) (.c6 0 1 2 4 5 6))) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 0 1 3 2 4 5 6)) 
  (.c7 0 1 3 2 6 5 4))) (.br 2 5 (.br 2 6 (.br 2 4 (.br 0 5 (.br 0 6 (.compl2 1 3 4 7 0 2 5 6) (.br 0 4 
  (.compl2 1 3 6 7 0 2 4 5) (.k3c4 1 2 3 0 4 5 6))) (.k3c4 1 2 3 0 5 4 7)) (.c6 0 1 3 2 4 7)) (.c7 0 3 2 6 5 4 7)) 
  (.c6 0 1 2 5 4 7))) (.br 0 5 (.br 0 6 (.br 2 5 (.br 2 6 (.compl2 1 3 4 7 0 2 5 6) (.br 0 4 (.br 2 4 
  (.compl2 1 3 6 7 0 2 4 5) (.k3c4 0 1 3 2 4 5 6)) (.c6 0 1 3 2 7 4))) (.k3c4 0 1 3 2 5 4 7)) (.c7 0 3 2 7 4 5 6)) 
  (.c6 0 1 2 7 4 5))))) (.k3c4 4 5 6 0 1 2 3))) (.br 4 7 (.br 5 6 (.br 1 3 (.del2 0 2) (.br 4 6 
  (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) 
  (.k3c4 1 2 3 0 5 4 6)) (.c7 0 1 3 2 5 4 6))) (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 5 4 6)) 
  (.c7 0 1 3 2 6 4 5))) (.br 2 4 (.br 2 6 (.br 2 5 (.br 0 4 (.br 0 6 (.compl2 1 3 5 7 0 2 4 6) (.br 0 5 
  (.compl2 1 3 6 7 0 2 4 5) (.k3c4 1 2 3 0 5 4 6))) (.k3c4 1 2 3 0 4 5 7)) (.c6 0 1 3 2 5 7)) (.c7 0 3 2 6 4 5 7)) 
  (.c7 0 1 3 2 4 5 7))) (.br 0 4 (.br 0 6 (.br 2 4 (.br 2 6 (.compl2 1 3 5 7 0 2 4 6) (.br 0 5 (.br 2 5 
  (.compl2 1 3 6 7 0 2 4 5) (.k3c4 0 1 3 2 5 4 6)) (.c6 0 1 3 2 7 5))) (.k3c4 0 1 3 2 4 5 7)) (.c7 0 3 2 7 5 4 6)) 
  (.c7 0 1 3 2 7 5 4))))) (.br 4 6 (.br 1 3 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) 
  (.br 2 4 (.del2 0 5) (.c6 0 1 2 4 5 6))) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 0 1 3 2 4 5 6)) 
  (.c7 0 1 3 2 6 5 4))) (.br 2 6 (.br 2 4 (.del2 0 5) (.c7 0 1 3 2 4 5 7)) (.c6 0 1 2 6 5 7))) (.br 0 6 
  (.br 0 4 (.br 2 6 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 0 1 3 2 4 5 7)) (.k3c4 0 1 3 2 6 5 7)) 
  (.c7 0 1 3 2 7 5 4)) (.c7 0 1 3 2 7 5 6)))) (.k3c4 4 5 6 0 1 2 3))) (.k3c4 4 5 7 0 1 2 3)))) (.br 5 7 
  (.br 4 7 (.br 5 6 (.br 4 6 (.del2 0 2) (.br 1 3 (.del2 0 2) (.br 4 5 (.del2 0 2) (.br 2 7 (.br 0 7 
  (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 5 4 6)) 
  (.c7 0 1 3 2 6 4 5))) (.br 0 6 (.br 2 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 5 4 6)) (.c7 0 1 3 2 5 4 6))) 
  (.br 2 4 (.br 2 5 (.br 2 6 (.br 0 4 (.br 0 5 (.compl2 1 3 6 7 0 2 4 5) (.br 0 6 (.compl2 1 3 5 7 0 2 4 6) 
  (.k3c4 1 2 3 0 5 4 6))) (.k3c4 1 2 3 0 4 6 7)) (.c6 0 1 3 2 6 7)) (.c7 0 3 2 5 4 6 7)) (.c6 0 1 2 4 6 7))) 
  (.br 0 4 (.br 0 5 (.br 2 4 (.br 2 5 (.compl2 1 3 6 7 0 2 4 5) (.br 0 6 (.br 2 6 (.compl2 1 3 5 7 0 2 4 6) 
  (.k3c4 0 1 3 2 5 4 6)) (.c7 0 1 3 2 5 4 6))) (.k3c4 0 1 3 2 4 6 7)) (.c7 0 3 2 7 6 4 5)) (.c7 0 1 3 2 7 6 4)))))) 
  (.br 4 6 (.br 1 3 (.del2 0 2) (.br 4 5 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 4 5 6)) (.c7 0 1 3 2 6 5 4))) (.br 0 6 
  (.br 2 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 4 5 6)) (.c6 0 1 2 4 5 6))) (.br 2 5 (.br 2 4 
  (.br 2 6 (.br 0 5 (.br 0 4 (.compl2 1 3 6 7 0 2 4 5) (.br 0 6 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 1 2 3 0 4 5 6))) 
  (.k3c4 1 2 3 0 5 6 7)) (.c6 0 1 3 2 6 7)) (.c7 0 3 2 4 5 6 7)) (.c7 0 1 3 2 5 6 7))) (.br 0 5 
  (.br 0 4 (.br 2 5 (.br 2 4 (.compl2 1 3 6 7 0 2 4 5) (.br 0 6 (.br 2 6 (.compl2 1 3 4 7 0 2 5 6) 
  (.k3c4 0 1 3 2 4 5 6)) (.c6 0 1 2 4 5 6))) (.k3c4 0 1 3 2 5 6 7)) (.c7 0 3 2 7 6 5 4)) (.c6 0 1 2 7 6 5))))) 
  (.br 4 5 (.br 1 3 (.del2 0 2) (.br 2 7 (.br 0 7 (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 2 4 
  (.del2 0 6) (.c6 0 1 2 4 6 5))) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 0 1 3 2 4 6 5)) 
  (.c6 0 1 2 5 6 4))) (.br 2 5 (.br 2 4 (.del2 0 6) (.c6 0 1 2 4 6 7)) (.c7 0 1 3 2 5 6 7))) (.br 0 5 
  (.br 0 4 (.br 2 5 (.br 2 4 (.compl2 1 3 6 7 0 2 4 5) (.k3c4 0 1 3 2 4 6 7)) (.k3c4 0 1 3 2 5 6 7)) 
  (.c7 0 1 3 2 7 6 4)) (.c6 0 1 2 7 6 5)))) (.k3c4 4 5 6 0 1 2 3)))) (.br 4 6 (.br 5 6 (.br 1 3 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.br 2 6 (.br 0 6 (.br 2 5 (.br 0 5 (.compl2 1 3 4 7 0 2 5 6) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 5 4 7)) (.c6 0 1 2 7 4 5))) (.br 0 7 
  (.br 2 7 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 5 4 7)) (.c6 0 1 2 5 4 7))) (.br 2 4 (.br 2 5 
  (.br 2 7 (.br 0 4 (.br 0 5 (.compl2 1 3 6 7 0 2 4 5) (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.k3c4 1 2 3 0 5 4 7))) 
  (.k3c4 1 2 3 0 4 7 6)) (.c6 0 1 3 2 7 6)) (.c7 0 3 2 5 4 7 6)) (.c7 0 1 3 2 4 7 6))) (.br 0 4 
  (.br 0 5 (.br 2 4 (.br 2 5 (.compl2 1 3 6 7 0 2 4 5) (.br 0 7 (.br 2 7 (.compl2 1 3 5 6 0 2 4 7) 
  (.k3c4 0 1 3 2 5 4 7)) (.c6 0 1 2 5 4 7))) (.k3c4 0 1 3 2 4 7 6)) (.c7 0 3 2 6 7 4 5)) (.c6 0 1 2 6 7 4))))) 
  (.br 4 5 (.br 1 3 (.del2 0 2) (.br 2 5 (.br 0 5 (.br 2 4 (.br 0 4 (.compl2 1 3 6 7 0 2 4 5) (.br 2 6 
  (.br 0 6 (.compl2 1 3 4 7 0 2 5 6) (.k3c4 1 2 3 0 4 7 6)) (.c6 0 1 2 6 7 4))) (.br 0 6 (.br 2 6 
  (.compl2 1 3 4 7 0 2 5 6) (.k3c4 0 1 3 2 4 7 6)) (.c7 0 1 3 2 4 7 6))) (.br 2 7 (.br 2 4 (.br 2 6 
  (.br 0 7 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 4 7 6))) 
  (.k3c4 1 2 3 0 5 6 7)) (.c6 0 1 3 2 6 5)) (.c7 0 3 2 4 7 6 5)) (.c6 0 1 2 7 6 5))) (.br 0 7 (.br 0 4 
  (.br 2 7 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.br 0 6 (.br 2 6 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 4 7 6)) 
  (.c6 0 1 3 2 5 6))) (.k3c4 0 1 3 2 5 6 7)) (.c7 0 3 2 5 6 7 4)) (.c7 0 1 3 2 5 6 7)))) (.c4c4 4 5 6 7))) 
  (.k3c4 4 6 7 0 1 2 3))) (.br 5 6 (.br 4 6 (.br 4 7 (.br 1 3 (.del2 0 2) (.br 4 5 (.del2 0 2) (.br 2 6 
  (.br 0 6 (.br 2 4 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.br 2 7 (.br 0 7 (.compl2 1 3 4 5 0 2 6 7) 
  (.k3c4 1 2 3 0 4 5 7)) (.c7 0 1 3 2 7 5 4))) (.br 0 7 (.br 2 7 (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 4 5 7)) 
  (.c7 0 1 3 2 4 5 7))) (.br 2 5 (.br 2 4 (.br 2 7 (.br 0 5 (.br 0 4 (.compl2 1 3 6 7 0 2 4 5) (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.k3c4 1 2 3 0 4 5 7))) (.k3c4 1 2 3 0 5 7 6)) (.c6 0 1 3 2 7 6)) (.c7 0 3 2 4 5 7 6)) 
  (.c6 0 1 2 5 7 6))) (.br 0 5 (.br 0 4 (.br 2 5 (.br 2 4 (.compl2 1 3 6 7 0 2 4 5) (.br 0 7 (.br 2 7 
  (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 4 5 7)) (.c6 0 1 3 2 6 7))) (.k3c4 0 1 3 2 5 7 6)) (.c7 0 3 2 6 7 5 4)) 
  (.c7 0 1 3 2 6 7 5))))) (.br 4 5 (.br 1 3 (.del2 0 2) (.br 2 6 (.br 0 6 (.br 2 5 (.br 0 5 (.compl2 1 3 4 7 0 2 5 6) 
  (.br 2 4 (.del2 0 7) (.c7 0 1 3 2 4 7 5))) (.br 0 4 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.k3c4 0 1 3 2 4 7 5)) 
  (.c6 0 1 2 5 7 4))) (.br 2 5 (.br 2 4 (.del2 0 7) (.c7 0 1 3 2 4 7 6)) (.c6 0 1 2 5 7 6))) (.br 0 5 
  (.br 0 4 (.br 2 5 (.br 2 4 (.compl2 1 3 6 7 0 2 4 5) (.k3c4 0 1 3 2 4 7 6)) (.k3c4 0 1 3 2 5 7 6)) 
  (.c6 0 1 2 6 7 4)) (.c7 0 1 3 2 6 7 5)))) (.k3c4 4 5 7 0 1 2 3))) (.br 4 5 (.br 4 7 (.br 1 3 (.del2 0 2) 
  (.br 2 5 (.br 0 5 (.br 2 4 (.br 0 4 (.compl2 1 3 6 7 0 2 4 5) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.k3c4 1 2 3 0 4 6 7)) (.c7 0 1 3 2 7 6 4))) (.br 0 7 (.br 2 7 (.compl2 1 3 4 6 0 2 5 7) (.k3c4 0 1 3 2 4 6 7)) 
  (.c6 0 1 2 4 6 7))) (.br 2 6 (.br 2 4 (.br 2 7 (.br 0 6 (.br 0 4 (.compl2 1 3 5 7 0 2 4 6) (.br 0 7 
  (.compl2 1 3 4 5 0 2 6 7) (.k3c4 1 2 3 0 4 6 7))) (.k3c4 1 2 3 0 5 7 6)) (.c6 0 1 3 2 7 5)) (.c7 0 3 2 4 6 7 5)) 
  (.c7 0 1 3 2 6 7 5))) (.br 0 6 (.br 0 4 (.br 2 6 (.br 2 4 (.compl2 1 3 5 7 0 2 4 6) (.br 0 7 (.br 2 7 
  (.compl2 1 3 4 5 0 2 6 7) (.k3c4 0 1 3 2 4 6 7)) (.c6 0 1 2 4 6 7))) (.k3c4 0 1 3 2 5 7 6)) (.c7 0 3 2 5 7 6 4)) 
  (.c6 0 1 2 5 7 6)))) (.k3c4 4 6 7 0 1 2 3)) (.c4c4 4 5 7 6))) (.k3c4 5 6 7 0 1 2 3)))) (.br 6 7 
  (.br 5 7 (.br 4 7 (.br 1 3 (.br 5 6 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.k3c4 4 5 6 0 1 2 3)))) 
  (.br 2 7 (.br 0 7 (.br 0 2 (.br 2 6 (.compl10 0 2 7 6 1 3 4 5) (.br 0 5 (.compl10 2 0 7 5 1 3 4 6) 
  (.br 2 4 (.compl10 0 2 7 4 1 3 5 6) (.br 5 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 4 5)) (.c6 0 1 3 2 6 5))))) 
  (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 2 4 
  (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) (.br 5 6 (.del2 0 1) (.br 4 6 (.del2 0 1) (.k3c4 1 2 3 0 4 6 5)))) 
  (.br 4 6 (.br 4 5 (.del2 0 1) (.c6 0 1 3 2 4 5)) (.c6 0 1 3 2 4 6)))) (.br 5 6 (.br 0 5 (.br 4 6 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) (.d5 0 1 2 3 5)) (.c6 0 1 3 2 5 6)))) (.br 0 6 
  (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.br 0 4 (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.br 5 6 
  (.del2 1 2) (.br 4 6 (.del2 1 2) (.k3c4 0 1 3 2 4 6 5)))) (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 5 4)) 
  (.c6 0 1 3 2 6 4)))) (.br 5 6 (.br 2 5 (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 6 4 5))) 
  (.d5 0 1 2 3 5)) (.c6 0 1 3 2 6 5))) (.d5 0 1 2 3 6)))) (.br 0 2 (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 2 4 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 5 6 
  (.del2 0 1) (.br 4 6 (.del2 0 1) (.k3c4 1 2 3 0 4 6 5)))) (.br 4 6 (.br 4 5 (.del2 0 1) (.c6 0 5 4 2 1 7)) 
  (.c6 0 1 3 2 4 6)))) (.br 5 6 (.br 0 5 (.br 4 5 (.del2 0 2) (.br 4 6 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) 
  (.c6 0 5 2 3 1 7)) (.c6 0 1 3 2 5 6)))) (.br 0 6 (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 5 6 (.br 4 6 (.del2 0 2) (.br 0 4 (.br 4 5 (.del2 0 2) (.k3c4 0 1 7 2 5 4 6)) (.c6 0 4 6 2 1 7))) 
  (.k3c4 2 5 6 0 3 1 7))) (.br 5 6 (.br 2 5 (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 5 4 6 2 1 7))) 
  (.c6 0 5 2 3 1 7)) (.c6 0 5 6 2 1 7))) (.c6 0 6 2 3 1 7))) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) (.br 0 4 
  (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) (.br 5 6 (.del2 1 2) (.br 4 6 (.del2 1 2) (.k3c4 0 1 3 2 4 6 5)))) 
  (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 7 2 5 4)) (.c6 0 1 7 2 6 4)))) (.br 5 6 (.br 2 5 (.br 4 5 
  (.del2 0 2) (.br 4 6 (.del2 0 2) (.c7 0 1 7 2 6 4 5))) (.c6 0 3 1 7 2 5)) (.c6 0 1 7 2 6 5)))) 
  (.br 2 6 (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 2 4 (.br 4 5 
  (.del2 0 1) (.k3c4 1 2 7 0 5 4 6)) (.c6 0 1 3 2 4 6))) (.k3c4 0 5 6 1 3 2 7))) (.br 5 6 (.br 0 5 
  (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) (.c6 0 3 1 7 2 5)) (.c6 0 1 3 2 5 6))) 
  (.c6 0 3 1 7 2 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 4 (.br 0 4 (.br 4 6 (.br 4 5 (.br 1 3 
  (.del2 0 2) (.br 5 6 (.del2 0 2) (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.br 0 2 (.br 2 6 
  (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.del2 0 1) (.c6 0 1 3 2 5 6))) (.br 0 5 (.br 2 5 
  (.compl10 0 2 5 7 1 3 4 6) (.k3c4 2 5 6 0 3 1 7)) (.c6 0 5 6 2 1 7))) (.d5 0 1 2 3 7))) (.br 0 7 
  (.br 0 2 (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) (.br 0 5 (.del2 1 2) (.c6 0 1 7 2 6 5))) 
  (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.k3c4 0 5 6 1 3 2 7)) (.c6 0 1 3 2 5 6))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))))) (.br 2 5 (.br 0 5 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.compl10 2 0 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c7 0 3 2 1 7 4 5)) (.c7 0 1 7 4 5 2 3))) (.br 2 6 (.br 0 6 
  (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 4 5 (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.br 0 2 
  (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 (.br 5 6 (.br 2 7 (.br 0 7 (.del2 1 4) (.br 0 2 (.del2 1 4) 
  (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.del2 1 4) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) 
  (.c7 0 3 2 1 7 4 5)) (.c7 0 1 7 4 5 2 3)))) (.c7 0 3 2 1 7 4 6)) (.c7 0 1 7 4 6 2 3))) (.c6 0 3 2 1 7 4)) 
  (.c6 0 1 7 4 2 3))) (.br 2 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 4 7 (.br 1 3 (.del2 0 2) (.br 4 6 
  (.del2 0 2) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 2 4 (.del2 0 1) (.c6 0 1 3 2 4 6))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 6 0 3 1 7)) 
  (.c6 0 4 6 2 1 7))) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 0 4 (.del2 1 2) (.c6 0 1 7 2 6 4))) (.br 2 4 (.br 0 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 0 4 6 1 3 2 7)) 
  (.c6 0 1 3 2 4 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) 
  (.br 4 6 (.br 2 6 (.del2 0 7) (.br 0 6 (.del2 2 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.c6 0 6 2 3 1 7)) (.c6 0 3 1 7 2 6)))) (.br 2 6 (.br 0 6 (.br 0 2 (.del2 1 7) (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 6)) (.c6 1 3 2 6 4 7)))) 
  (.c6 0 3 2 1 7 4)) (.c6 0 1 7 4 2 3))) (.br 2 6 (.br 0 6 (.br 4 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 4 6 (.br 2 4 
  (.br 0 4 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c6 0 3 2 1 7 4)) (.c6 0 1 7 4 2 3)) (.c4c4 4 6 5 7))) (.c7 0 3 2 1 7 5 6)) 
  (.c7 0 1 7 5 6 2 3))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 5 6 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.d5 0 1 2 3 7))) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 4 7 1 3 5 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 6 (.br 0 6 
  (.br 4 6 (.br 2 7 (.br 0 7 (.del2 1 5) (.br 0 2 (.del2 1 5) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.del2 1 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 1 7 5 6)) (.c6 1 3 2 6 5 7)))) 
  (.k3c4 4 5 7 0 1 2 3)) (.c7 0 3 2 1 7 5 4)) (.c7 0 1 7 5 4 2 3))) (.c6 0 3 2 1 7 5)) (.c6 0 1 7 5 2 3))) 
  (.br 2 6 (.br 0 6 (.br 5 6 (.br 4 6 (.br 5 7 (.br 4 7 (.br 1 3 (.del2 0 2) (.br 4 5 (.del2 0 2) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 5 0 2 6 7) (.br 0 2 (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 4 (.del2 0 1) (.c6 0 5 4 2 1 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 5 0 3 1 7)) 
  (.c6 0 1 3 2 5 4))) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) 
  (.br 0 4 (.del2 1 2) (.c6 0 1 7 2 5 4))) (.br 2 4 (.br 0 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 0 4 5 1 3 2 7)) 
  (.c7 0 3 1 7 2 4 5))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 4 5 (.br 2 5 (.del2 0 7) (.br 0 5 (.del2 2 7) (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) 
  (.c6 0 5 2 3 1 7)) (.c6 0 3 1 7 2 5)))) (.br 2 5 (.br 0 5 (.br 0 2 (.del2 1 7) (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 5)) (.c7 0 1 7 4 5 2 3)))) 
  (.c6 0 3 2 1 7 4)) (.c6 0 1 7 4 2 3))) (.br 2 5 (.br 0 5 (.br 4 5 (.br 1 3 (.del2 0 7) (.br 2 4 
  (.del2 0 7) (.br 4 7 (.br 0 4 (.del2 2 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.c6 0 4 2 3 1 7)) 
  (.c6 0 3 1 7 2 4))) (.c6 0 1 7 4 2 3)))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 1 3 (.del2 0 7) (.br 0 2 
  (.del2 1 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 7 0 1 2 3)) 
  (.c7 0 3 2 1 7 5 4)) (.c7 0 1 7 5 4 2 3))) (.c6 0 3 2 1 7 5)) (.c6 0 1 7 5 2 3))) (.br 2 4 (.br 0 4 
  (.br 4 7 (.br 5 7 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.compl10 2 0 4 7 1 3 5 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 4 5 (.br 2 5 (.br 0 5 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c6 0 3 2 1 7 5)) 
  (.c6 0 1 7 5 2 3)) (.c4c4 4 5 7 6))) (.k3c4 4 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 4)) (.c7 0 1 7 6 4 2 3))) 
  (.br 2 5 (.br 0 5 (.br 5 7 (.br 4 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 4 6 (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 
  (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 4 5 (.br 2 7 
  (.br 0 7 (.del2 1 6) (.br 0 2 (.del2 1 6) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.del2 1 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 1 7 6 4)) (.c7 0 1 7 6 4 2 3)))) (.br 4 5 (.br 4 6 
  (.br 2 4 (.br 0 4 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c6 0 3 2 1 7 4)) (.c6 0 1 7 4 2 3)) (.k3c4 4 6 7 0 1 2 3)) 
  (.c4c4 4 5 6 7))) (.k3c4 5 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 5)) (.c7 0 1 7 6 5 2 3))) (.c6 0 3 2 1 7 6)) 
  (.c6 0 1 7 6 2 3)))) (.br 6 7 (.br 5 7 (.br 4 7 (.br 1 7 (.br 1 3 (.br 5 6 (.del2 0 2) (.br 4 6 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.k3c4 4 5 6 0 1 2 3)))) (.br 2 7 (.br 0 7 (.br 0 2 (.br 2 6 
  (.compl10 0 2 7 6 1 3 4 5) (.br 0 5 (.compl10 2 0 7 5 1 3 4 6) (.br 2 4 (.compl10 0 2 7 4 1 3 5 6) 
  (.br 5 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 4 5)) (.c6 0 1 3 2 6 5))))) (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) 
  (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) (.br 2 4 (.br 0 4 (.compl2 1 3 5 6 0 2 4 7) (.br 5 6 
  (.del2 0 3) (.br 4 6 (.del2 0 3) (.k3c4 1 2 3 0 4 6 5)))) (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 4 5)) 
  (.c6 0 1 3 2 4 6)))) (.br 5 6 (.br 0 5 (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) 
  (.d5 0 1 2 3 5)) (.c6 0 1 3 2 5 6)))) (.br 0 6 (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) (.br 0 4 
  (.br 2 4 (.compl2 1 3 5 6 0 2 4 7) (.br 5 6 (.del2 2 3) (.br 4 6 (.del2 2 3) (.k3c4 0 1 3 2 4 6 5)))) 
  (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 5 4)) (.c6 0 1 3 2 6 4)))) (.br 5 6 (.br 2 5 (.br 4 6 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 6 4 5))) (.d5 0 1 2 3 5)) (.c6 0 1 3 2 6 5))) (.d5 0 1 2 3 6)))) 
  (.br 0 2 (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 4 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 5 6 (.del2 0 3) (.br 4 6 (.del2 0 3) (.k3c4 1 2 3 0 4 6 5)))) 
  (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 5 4 2 3 7)) (.c7 0 6 4 2 1 3 7)))) (.br 5 6 (.br 0 5 (.br 4 5 
  (.del2 0 2) (.br 4 6 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) (.c6 0 5 2 1 3 7)) (.c6 0 1 3 2 5 6)))) 
  (.br 0 6 (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 0 4 (.br 4 5 
  (.del2 0 2) (.k3c4 0 1 3 2 5 4 6)) (.c7 0 4 6 2 1 3 7))) (.k3c4 2 5 6 0 1 3 7))) (.br 5 6 (.br 2 5 
  (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 5 4 6 2 3 7))) (.c6 0 5 2 1 3 7)) (.c7 0 5 6 2 1 3 7))) 
  (.c6 0 6 2 1 3 7))) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) (.br 0 4 (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) (.br 5 6 
  (.del2 2 3) (.br 4 6 (.del2 2 3) (.k3c4 0 1 3 2 4 6 5)))) (.br 4 6 (.br 4 5 (.del2 0 2) (.c6 0 1 3 2 5 4)) 
  (.c6 0 3 7 2 6 4)))) (.br 5 6 (.br 2 5 (.br 4 5 (.del2 0 2) (.br 4 6 (.del2 0 2) (.c7 0 3 7 2 6 4 5))) 
  (.c6 0 1 3 7 2 5)) (.c6 0 3 7 2 6 5)))) (.br 2 6 (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) 
  (.br 5 6 (.br 4 6 (.del2 0 2) (.br 2 4 (.br 4 5 (.del2 0 2) (.k3c4 2 3 7 0 5 4 6)) (.c6 0 3 7 2 4 6))) 
  (.k3c4 0 5 6 1 2 7 3))) (.br 5 6 (.br 0 5 (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 3 2 5 4 6))) 
  (.c6 0 1 3 7 2 5)) (.c6 0 1 3 2 5 6))) (.c6 0 1 3 7 2 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) 
  (.br 2 7 (.br 0 7 (.br 0 2 (.br 2 6 (.compl10 0 2 7 6 1 3 4 5) (.br 0 6 (.compl10 2 0 7 6 1 3 4 5) 
  (.c6 0 1 7 3 2 6))) (.br 1 3 (.br 2 6 (.br 0 6 (.compl2 1 3 4 5 0 2 6 7) (.br 2 5 (.br 0 5 (.compl2 1 3 4 6 0 2 5 7) 
  (.br 5 6 (.br 2 4 (.br 0 4 (.compl10 3 1 5 6 0 2 4 7) (.br 4 6 (.del2 0 1) (.k3c4 0 4 6 1 2 3 7))) 
  (.br 4 6 (.del2 0 2) (.c7 0 1 7 3 2 4 6))) (.k3c4 0 5 6 1 2 3 7))) (.br 5 6 (.br 0 5 (.br 2 4 
  (.br 0 4 (.compl10 3 1 5 6 0 2 4 7) (.br 4 6 (.del2 0 2) (.k3c4 0 4 6 1 2 3 7))) (.br 4 6 (.del2 0 2) 
  (.c7 0 1 7 3 2 4 6))) (.c6 0 1 7 3 2 5)) (.c7 0 1 7 3 2 5 6)))) (.br 0 6 (.br 0 5 (.br 2 5 (.compl2 1 3 4 6 0 2 5 7) 
  (.br 5 6 (.br 0 4 (.br 2 4 (.compl10 3 1 5 6 0 2 4 7) (.br 4 6 (.del2 0 2) (.k3c4 2 4 6 0 1 7 3))) 
  (.br 4 6 (.del2 0 2) (.c7 0 1 7 3 2 6 4))) (.k3c4 2 5 6 0 1 7 3))) (.br 5 6 (.br 2 5 (.br 2 4 
  (.br 0 4 (.compl10 3 1 5 6 0 2 4 7) (.br 4 6 (.del2 0 2) (.c7 0 1 7 3 2 6 4))) (.br 4 6 (.del2 0 2) 
  (.k3c4 2 4 6 0 1 7 3))) (.c6 0 1 7 3 2 5)) (.c7 0 1 7 3 2 6 5))) (.c6 0 1 7 3 2 6))) (.d5 0 1 2 3 7))) 
  (.br 1 3 (.br 0 2 (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 5 6 (.br 4 6 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 0 4 6 1 2 3 7)) 
  (.c7 0 1 7 3 2 4 6))) (.k3c4 0 5 6 1 2 3 7))) (.br 5 6 (.br 0 5 (.br 4 6 (.del2 0 2) (.br 4 5 
  (.del2 0 2) (.c7 0 6 4 5 2 3 7))) (.c6 0 1 7 3 2 5)) (.c6 0 6 5 2 3 7)))) (.br 0 6 (.br 0 5 (.br 2 5 
  (.compl10 0 2 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 0 4 (.br 4 5 (.del2 0 2) (.k3c4 0 1 7 2 5 4 6)) 
  (.c7 0 1 7 3 2 6 4))) (.k3c4 2 5 6 0 1 7 3))) (.br 5 6 (.br 2 5 (.br 4 6 (.del2 0 2) (.br 4 5 
  (.del2 0 2) (.c7 0 5 4 6 2 1 7))) (.c6 0 1 7 3 2 5)) (.c7 0 1 7 3 2 6 5))) (.c6 0 1 7 3 2 6))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 7 (.br 0 2 (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 0 4 (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) 
  (.k3c4 2 4 6 0 1 7 3)) (.c7 0 1 7 3 2 6 4))) (.k3c4 2 5 6 0 1 7 3))) (.br 5 6 (.br 2 5 (.br 4 6 
  (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 1 7 2 6 4 5))) (.c6 0 1 7 3 2 5)) (.c7 0 1 7 3 2 6 5)))) 
  (.br 2 6 (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.br 5 6 (.br 4 6 (.del2 0 2) (.br 2 4 (.br 4 5 
  (.del2 0 2) (.k3c4 2 3 7 0 5 4 6)) (.c6 0 3 7 2 4 6))) (.k3c4 0 5 6 1 2 3 7))) (.br 5 6 (.br 0 5 
  (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.c7 0 3 7 2 5 4 6))) (.c6 0 1 7 3 2 5)) (.c6 0 1 7 2 5 6))) 
  (.c6 0 1 7 3 2 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 4 (.br 0 4 (.br 4 6 
  (.br 4 5 (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.br 1 7 (.br 1 3 (.del2 0 2) (.br 0 2 (.br 5 6 
  (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.del2 0 3) (.c6 0 1 3 2 5 6))) 
  (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.k3c4 2 5 6 0 1 3 7)) (.c7 0 5 6 2 1 3 7)))) (.d5 0 1 2 3 7))) 
  (.br 1 3 (.br 0 2 (.br 5 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.del2 0 7) 
  (.c6 0 6 5 2 3 7))) (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.k3c4 2 5 6 0 1 7 3)) (.c7 0 1 7 3 2 6 5)))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.del2 0 2) (.br 0 7 (.br 0 2 (.br 5 6 (.del2 0 2) 
  (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) (.br 0 5 (.del2 2 3) (.c6 0 3 7 2 6 5))) (.br 2 5 
  (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.k3c4 0 5 6 1 2 7 3)) (.c6 0 1 3 2 5 6)))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 7 (.br 0 2 (.br 5 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 2 5 (.del2 0 7) (.c6 0 1 7 2 5 6))) (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) (.k3c4 2 5 6 0 1 7 3)) 
  (.c7 0 1 7 3 2 6 5)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 5 (.br 0 5 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.br 1 7 (.br 1 3 
  (.compl10 3 1 6 7 0 2 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.compl10 3 1 6 7 0 2 4 5) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 
  (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.c7 0 1 2 3 7 4 5)) (.c7 0 1 2 5 4 7 3))) 
  (.br 2 6 (.br 0 6 (.br 5 6 (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 1 3 (.br 1 7 (.compl10 3 1 5 7 0 2 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 3 (.br 1 7 
  (.compl10 3 1 5 7 0 2 4 6) (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 5 (.br 0 5 
  (.br 4 5 (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.br 1 7 
  (.br 1 3 (.compl10 3 1 5 7 0 2 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.compl10 3 1 5 7 0 2 4 6) 
  (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 7 4 6 5)) 
  (.c6 2 3 7 4 6 5))) (.c7 0 1 2 3 7 4 6)) (.c7 0 1 2 6 4 7 3))) (.c6 0 1 2 3 7 4)) (.c6 0 1 2 4 7 3))) 
  (.br 2 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 4 7 (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 1 7 
  (.br 1 3 (.del2 0 2) (.br 0 2 (.br 4 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 2 4 (.del2 0 3) (.c7 0 6 4 2 1 3 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 6 0 1 3 7)) 
  (.c7 0 4 6 2 1 3 7)))) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 2 (.br 4 6 (.del2 0 2) (.br 2 6 (.br 0 6 
  (.compl10 0 2 6 7 1 3 4 5) (.br 2 4 (.del2 0 7) (.c7 0 1 7 3 2 4 6))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) 
  (.k3c4 2 4 6 0 1 7 3)) (.c7 0 1 7 3 2 6 4)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 
  (.del2 0 2) (.br 0 7 (.br 0 2 (.br 4 6 (.del2 0 2) (.br 0 6 (.br 2 6 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 0 4 (.del2 2 3) (.c6 0 3 7 2 6 4))) (.br 2 4 (.br 0 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 0 4 6 1 2 7 3)) 
  (.c6 0 3 7 2 4 6)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 7 (.br 0 2 (.br 4 6 (.del2 0 2) 
  (.br 2 6 (.br 0 6 (.compl10 2 0 6 7 1 3 4 5) (.br 2 4 (.del2 0 7) (.c6 0 3 7 2 4 6))) (.br 0 4 
  (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 2 4 6 0 1 7 3)) (.c7 0 1 7 3 2 6 4)))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 4 (.br 0 4 (.br 4 6 (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.br 1 7 (.br 2 6 (.del2 0 3) (.br 0 6 (.del2 1 7) (.c6 0 6 2 1 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.br 1 7 (.br 0 6 (.del2 1 7) (.br 2 6 (.del2 0 7) 
  (.c6 0 1 3 7 2 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 6 (.br 0 6 (.br 0 2 
  (.del2 1 7) (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)))) (.c7 0 1 2 3 7 4 6)) (.c7 0 1 2 6 4 7 3))) (.c6 0 1 2 3 7 4)) (.c6 0 1 2 4 7 3))) 
  (.br 2 6 (.br 0 6 (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 1 3 (.br 1 7 (.br 4 7 (.compl10 3 1 4 7 0 2 5 6) (.br 4 6 (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3)) 
  (.k3c4 0 1 2 4 6 5 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 4 6 (.br 0 2 (.br 0 7 (.compl10 2 0 6 7 1 3 4 5) 
  (.br 1 3 (.br 1 7 (.br 4 7 (.del2 0 2) (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 1 3 (.br 1 7 (.br 4 7 (.del2 0 2) (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 4 (.br 2 4 (.br 4 7 (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) 
  (.br 0 7 (.br 0 2 (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c4c4 4 6 5 7)) (.c6 2 3 7 5 6 4)) 
  (.c6 0 3 7 5 6 4)))) (.c7 0 1 2 3 7 5 6)) (.c7 0 1 2 6 5 7 3))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 4 6 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.br 1 3 (.br 1 7 
  (.compl10 3 1 6 7 0 2 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 3 (.br 1 7 (.compl10 3 1 6 7 0 2 4 5) 
  (.br 0 2 (.br 0 7 (.compl10 2 0 4 7 1 3 5 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 
  (.compl10 2 0 4 7 1 3 5 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 6 (.br 0 6 (.br 5 6 (.br 2 7 
  (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) (.br 0 7 (.br 0 2 
  (.compl10 2 0 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.compl10 2 0 6 7 1 3 4 5) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 7 5 4 6)) (.c6 2 3 7 5 4 6))) 
  (.k3c4 4 5 7 0 1 2 3)) (.c7 0 1 2 3 7 5 4)) (.c7 0 1 2 4 5 7 3))) (.c6 0 1 2 3 7 5)) (.c6 0 1 2 5 7 3))) 
  (.br 2 6 (.br 0 6 (.br 5 6 (.br 4 6 (.br 5 7 (.br 4 7 (.br 2 7 (.br 0 7 (.compl2 1 3 4 5 0 2 6 7) 
  (.br 1 7 (.br 1 3 (.del2 0 2) (.br 0 2 (.br 4 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 4 (.del2 0 3) (.c6 0 5 4 2 3 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 5 0 1 3 7)) 
  (.c6 0 1 3 2 5 4)))) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 2 (.br 4 5 (.del2 0 2) (.br 2 5 (.br 0 5 
  (.compl10 0 2 5 7 1 3 4 6) (.br 2 4 (.del2 0 7) (.c6 0 5 4 2 1 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) 
  (.k3c4 2 4 5 0 1 7 3)) (.c7 0 1 7 3 2 5 4)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 
  (.del2 0 2) (.br 0 7 (.br 0 2 (.br 4 5 (.del2 0 2) (.br 0 5 (.br 2 5 (.compl10 2 0 5 7 1 3 4 6) 
  (.br 0 4 (.del2 2 3) (.c6 0 1 3 2 5 4))) (.br 2 4 (.br 0 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 0 4 5 1 2 7 3)) 
  (.c7 0 1 3 7 2 4 5)))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 0 7 (.br 0 2 (.br 4 5 
  (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 2 0 5 7 1 3 4 6) (.br 2 4 (.del2 0 7) (.c7 0 1 7 3 2 4 5))) 
  (.br 0 4 (.br 2 4 (.compl10 2 0 4 7 1 3 5 6) (.k3c4 2 4 5 0 1 7 3)) (.c7 0 1 7 3 2 5 4)))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 4 (.br 0 4 (.br 4 5 (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 
  (.compl2 1 3 5 6 0 2 4 7) (.br 0 2 (.br 1 7 (.br 2 5 (.del2 0 3) (.br 0 5 (.del2 1 7) (.c6 0 5 2 1 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 2 (.br 0 7 (.br 1 7 (.br 0 5 (.del2 1 7) (.br 2 5 (.del2 0 7) 
  (.c6 0 1 3 7 2 5))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 2 5 (.br 0 5 (.br 0 2 
  (.del2 1 7) (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)))) (.c7 0 1 2 3 7 4 5)) (.c7 0 1 2 5 4 7 3))) (.c6 0 1 2 3 7 4)) (.c6 0 1 2 4 7 3))) 
  (.br 2 5 (.br 0 5 (.br 4 5 (.br 1 3 (.del2 0 7) (.br 2 4 (.del2 0 7) (.br 4 7 (.br 0 4 (.del2 2 7) 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.c6 0 4 2 1 3 7)) (.c6 0 1 3 7 2 4))) (.c6 0 1 2 4 7 3)))) 
  (.br 2 4 (.br 0 4 (.br 4 7 (.br 0 2 (.del2 1 7) (.br 1 3 (.del2 0 7) (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 7 0 1 2 3)) (.c7 0 1 2 3 7 5 4)) (.c7 0 1 2 4 5 7 3))) 
  (.c6 0 1 2 3 7 5)) (.c6 0 1 2 5 7 3))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 2 7 (.br 0 7 (.compl2 1 3 5 6 0 2 4 7) 
  (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.br 1 3 (.br 1 7 (.br 5 7 (.compl10 3 1 5 7 0 2 4 6) (.br 4 5 
  (.br 2 5 (.del2 0 7) (.c6 0 1 2 5 7 3)) (.c4c4 4 5 7 6))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) 
  (.br 4 5 (.br 0 2 (.br 0 7 (.compl10 2 0 4 7 1 3 5 6) (.br 1 3 (.br 1 7 (.br 5 7 (.del2 0 2) (.br 2 5 
  (.del2 0 7) (.c6 0 1 2 5 7 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 1 7 (.br 5 7 
  (.del2 0 2) (.br 2 5 (.del2 0 7) (.c6 0 1 2 5 7 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 5 
  (.br 2 5 (.br 5 7 (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c4c4 4 5 7 6)) (.c6 2 3 7 6 4 5)) (.c7 0 3 2 7 6 4 5)))) (.k3c4 4 6 7 0 1 2 3)) 
  (.c7 0 1 2 3 7 6 4)) (.c7 0 1 2 4 6 7 3))) (.br 2 5 (.br 0 5 (.br 5 7 (.br 4 5 (.br 2 7 (.br 0 7 
  (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.br 1 3 (.br 1 7 (.br 4 7 (.compl10 3 1 4 7 0 2 5 6) 
  (.br 4 6 (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3)) (.k3c4 4 6 7 0 1 2 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) 
  (.br 4 6 (.br 0 2 (.br 0 7 (.compl10 2 0 5 7 1 3 4 6) (.br 1 3 (.br 1 7 (.br 4 7 (.del2 0 2) (.br 2 4 
  (.del2 0 7) (.c6 0 1 2 4 7 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 1 3 (.br 1 7 (.br 4 7 
  (.del2 0 2) (.br 2 4 (.del2 0 7) (.c6 0 1 2 4 7 3))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 4 
  (.br 2 4 (.br 4 7 (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) (.br 0 7 (.br 0 2 (.del2 3 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.k3c4 4 6 7 0 1 2 3)) (.c7 0 1 2 4 6 7 3)) (.c6 0 1 2 7 6 4)))) (.br 2 4 (.br 0 4 (.br 4 7 (.br 4 6 
  (.br 2 7 (.br 0 7 (.compl2 1 3 4 6 0 2 5 7) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.br 1 7 (.br 1 3 
  (.compl10 3 1 4 7 0 2 5 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.br 1 7 (.br 1 3 (.compl10 3 1 4 7 0 2 5 6) 
  (.br 0 7 (.br 0 2 (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 0 7 (.br 0 2 
  (.compl10 2 0 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)))) (.k3c4 4 5 6 0 1 2 3)) (.c4c4 4 5 6 7)) 
  (.c6 0 3 7 6 5 4)) (.c6 2 3 7 6 5 4))) (.k3c4 5 6 7 0 1 2 3)) (.c7 0 1 2 3 7 6 5)) (.c7 0 1 2 5 6 7 3))) 
  (.c6 0 1 2 3 7 6)) (.c6 0 1 2 6 7 3))))

def treeB : DTree := (.br 6 7 (.br 5 7 (.br 4 7 (.br 3 7 (.br 3 6 (.br 3 5 (.br 3 4 (.br 2 7 (.br 2 6 (.br 2 5 (.br 2 4 
  (.br 5 6 (.del2 0 1) (.br 4 6 (.del2 0 1) (.br 4 5 (.del2 0 1) (.k3c4 4 5 6 0 1 2 3)))) (.br 1 4 
  (.br 4 6 (.br 4 5 (.del2 0 1) (.br 1 5 (.br 0 5 (.br 5 6 (.del2 0 1) (.br 0 6 (.br 1 6 (.br 0 2 
  (.compl10 0 2 5 7 1 3 4 6) (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.c7 0 1 6 5 4 2 3)) (.c6 0 1 2 4 5 6))) 
  (.c6 0 5 4 2 1 7)) (.c6 0 1 5 4 2 3))) (.br 1 6 (.br 0 6 (.br 0 5 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.d5 0 1 2 3 7))) (.br 5 6 (.br 4 5 (.del2 0 1) (.c6 0 5 4 2 1 7)) 
  (.c6 0 1 2 4 6 5))) (.c6 0 6 4 2 1 7)) (.c6 0 1 6 4 2 3))) (.c6 0 3 2 4 1 7))) (.br 1 5 (.br 4 5 
  (.br 5 6 (.br 2 4 (.del2 0 1) (.br 1 4 (.br 4 6 (.del2 0 1) (.br 1 6 (.del2 0 2) (.c6 0 1 6 4 2 3))) 
  (.c6 0 3 2 4 1 7))) (.br 1 6 (.br 0 6 (.br 4 6 (.br 1 3 (.del2 0 2) (.br 0 2 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.d5 0 1 2 3 7))) (.br 0 4 (.br 1 4 (.br 2 4 (.br 0 2 
  (.compl10 0 2 6 7 1 3 4 5) (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.k3c4 0 1 7 2 4 6 5)) (.c7 0 1 4 6 5 2 3)) 
  (.c6 0 1 2 5 6 4))) (.c6 0 6 5 2 1 7)) (.c6 0 1 6 5 2 3))) (.br 1 4 (.br 0 4 (.br 4 6 (.br 5 6 
  (.br 1 3 (.del2 0 2) (.br 2 4 (.del2 0 1) (.k3c4 2 4 5 0 3 1 7))) (.br 1 6 (.br 0 6 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.c6 0 6 5 2 1 7)) (.c6 0 1 6 5 2 3))) (.br 0 6 (.br 1 6 
  (.br 5 6 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) 
  (.c7 0 1 6 4 5 2 3)) (.c7 0 6 4 5 2 1 7))) (.c6 0 4 5 2 1 7)) (.c6 0 1 4 5 2 3))) (.c6 0 3 2 5 1 7))) 
  (.br 1 6 (.br 5 6 (.br 4 6 (.br 1 3 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 4 5 (.del2 0 1) (.br 2 4 
  (.del2 0 1) (.c6 0 1 5 4 2 3))) (.c6 0 3 2 5 1 7))) (.br 0 6 (.br 0 2 (.br 2 5 (.br 2 4 (.del2 0 1) 
  (.br 1 4 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.del2 0 1) (.c6 0 5 4 2 1 7))) (.c6 0 3 2 4 1 7))) 
  (.br 0 5 (.br 1 5 (.br 4 5 (.del2 0 2) (.br 0 4 (.del2 1 2) (.c6 0 1 3 2 5 4))) (.c6 0 3 2 5 1 7)) 
  (.c6 0 5 2 3 1 7))) (.d5 0 1 2 3 7)) (.c6 0 6 2 3 1 7))) (.br 1 4 (.br 0 4 (.br 4 5 (.br 1 3 (.del2 0 2) 
  (.br 0 6 (.br 2 4 (.br 0 2 (.br 1 5 (.del2 0 2) (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.d5 0 1 2 3 7)) 
  (.k3c4 2 4 6 0 3 1 7)) (.c6 0 6 2 3 1 7))) (.br 0 5 (.br 1 5 (.br 2 5 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.k3c4 0 1 7 2 5 4 6)) (.c7 0 1 5 4 6 2 3)) (.c7 0 5 4 6 2 1 7))) 
  (.c6 0 4 6 2 1 7)) (.c7 0 3 2 6 4 1 7))) (.br 1 5 (.br 0 5 (.br 4 5 (.br 4 6 (.br 1 3 (.del2 0 2) 
  (.br 0 6 (.br 2 5 (.br 0 2 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.d5 0 1 2 3 7)) 
  (.k3c4 2 5 6 0 3 1 7)) (.c6 0 6 2 3 1 7))) (.br 1 4 (.br 0 4 (.br 1 3 (.del2 0 2) (.br 0 6 (.br 2 5 
  (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.k3c4 2 5 6 0 3 1 7)) (.c6 0 6 2 3 1 7))) 
  (.c6 0 4 6 2 1 7)) (.c7 0 3 2 6 4 1 7))) (.br 0 4 (.br 1 4 (.br 2 4 (.br 4 6 (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) 
  (.br 1 3 (.del2 0 2) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) (.k3c4 0 1 7 2 4 5 6)) (.c7 0 1 4 5 6 2 3)) 
  (.c7 0 4 5 6 2 1 7))) (.c6 0 5 6 2 1 7)) (.c7 0 3 2 6 5 1 7))) (.c6 0 3 2 6 1 7))) (.br 1 3 (.br 0 2 
  (.br 1 6 (.br 1 5 (.br 1 4 (.br 5 6 (.del2 0 2) (.br 4 6 (.del2 0 2) (.br 4 5 (.del2 0 2) (.k3c4 4 5 6 0 1 2 3)))) 
  (.br 2 4 (.br 0 4 (.br 4 6 (.br 4 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 1 3 6 7 0 2 4 5) (.c7 0 3 2 7 1 4 5)) 
  (.c6 0 1 4 5 2 3))) (.br 2 6 (.br 0 6 (.compl10 1 3 5 7 0 2 4 6) (.c6 0 3 2 1 4 6)) (.c7 0 3 2 6 4 1 7))) 
  (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 6 (.br 0 6 
  (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7))) (.c6 0 3 2 1 5 6)) (.c7 0 3 2 6 5 1 7))) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) 
  (.c7 0 3 2 7 1 5 4)) (.c6 0 1 5 4 2 7))) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 6 (.br 0 6 
  (.br 5 6 (.br 4 6 (.br 1 5 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 5 7 0 2 4 6) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7))) (.br 2 5 (.br 0 5 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.br 4 5 (.del2 0 1) 
  (.k3c4 1 4 5 0 3 2 7))) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 4 (.br 0 4 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 2 5 (.br 0 5 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.k3c4 1 4 6 0 3 2 7)) (.c6 0 3 2 7 1 5)) 
  (.c6 0 3 2 5 1 7))) (.c6 0 4 6 1 2 7)) (.c6 0 1 6 4 2 3))) (.br 2 5 (.br 0 5 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 4 6 (.br 2 4 (.br 0 4 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.k3c4 1 5 6 0 3 2 7)) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7)) (.k3c4 1 4 6 0 3 2 7))) (.c6 0 3 2 1 6 5)) (.c6 0 1 6 5 2 3))) (.c6 0 3 2 7 1 6)) 
  (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 4 6 (.br 4 5 (.br 2 7 
  (.br 0 2 (.br 1 6 (.br 1 5 (.compl10 0 2 4 7 1 3 5 6) (.br 2 5 (.br 5 6 (.del2 0 1) (.br 2 6 (.del2 0 1) 
  (.c7 0 3 2 6 5 1 7))) (.c6 0 3 2 5 1 7))) (.br 2 6 (.br 2 5 (.del2 0 1) (.br 5 6 (.del2 0 1) (.c6 0 1 6 5 2 3))) 
  (.c6 0 3 2 6 1 7))) (.br 1 4 (.br 1 3 (.br 1 6 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 1 3 6 7 0 2 4 5) 
  (.br 5 6 (.del2 0 1) (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 5 1 7)))) (.c6 0 3 2 5 1 7))) (.br 2 6 
  (.br 5 6 (.del2 0 1) (.br 2 5 (.del2 0 1) (.c6 0 2 5 6 1 7))) (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) 
  (.c6 0 2 3 4 1 7))) (.br 0 2 (.br 1 4 (.br 1 3 (.br 1 6 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 
  (.compl10 1 3 6 7 0 2 4 5) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 6 (.br 0 6 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 5 6 (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7)) (.k3c4 1 5 6 0 3 2 7))) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7))) 
  (.d5 0 1 2 3 7)) (.c6 0 1 4 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 (.br 1 5 (.br 5 6 (.br 2 7 
  (.br 2 6 (.del2 0 1) (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) 
  (.d5 0 1 2 3 7))) (.c6 0 3 2 6 1 7))) (.br 0 2 (.br 1 3 (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 2 6 
  (.br 0 6 (.del2 1 3) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 1 6 (.br 0 6 (.br 2 6 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c7 0 1 2 6 5 4 3)) (.c7 0 1 2 3 4 5 6)) (.c6 0 1 6 5 4 3))) (.c6 0 3 4 5 1 7)) 
  (.c7 0 5 4 3 2 1 7)) (.k3c4 0 1 7 2 3 4 5))) (.br 2 6 (.br 0 6 (.br 1 6 (.br 4 5 (.br 5 6 (.br 2 7 
  (.br 2 5 (.del2 0 1) (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) 
  (.d5 0 1 2 3 7))) (.c6 0 3 2 5 1 7))) (.br 0 2 (.br 1 3 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.br 2 5 
  (.br 0 5 (.del2 1 3) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 1 5 (.br 0 5 (.br 2 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c7 0 1 2 5 6 4 3)) (.c7 0 1 2 3 4 6 5)) (.c6 0 1 5 6 4 3))) (.br 2 5 (.br 0 5 
  (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 5 6 (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.k3c4 4 5 6 0 3 1 7))) (.c6 0 3 4 5 1 7)) (.c7 0 5 4 3 2 1 7)) (.k3c4 0 1 7 2 3 4 5))) 
  (.c6 0 3 4 6 1 7)) (.c7 0 6 4 3 2 1 7)) (.c6 0 1 2 6 4 3))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) 
  (.br 2 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 2 7 (.br 3 4 (.br 0 2 (.br 1 6 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 4 (.br 4 6 (.del2 0 1) (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 4 1 7))) (.c6 0 3 2 4 1 7))) (.br 2 6 
  (.br 2 4 (.del2 0 1) (.br 4 6 (.del2 0 1) (.c6 0 1 6 4 2 3))) (.c6 0 3 2 6 1 7))) (.br 1 5 (.br 1 3 
  (.br 1 6 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.br 4 6 (.del2 0 1) 
  (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 4 1 7)))) (.c6 0 3 2 4 1 7))) (.br 2 6 (.br 4 6 (.del2 0 1) 
  (.br 2 4 (.del2 0 1) (.c6 0 2 4 6 1 7))) (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 5 1 7))) 
  (.br 2 4 (.br 0 4 (.br 4 6 (.br 2 6 (.del2 0 1) (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 6 
  (.del2 1 3) (.c6 0 6 2 3 1 7))) (.c6 0 3 2 6 1 7))) (.br 2 6 (.br 0 6 (.del2 1 3) (.c7 0 6 4 3 2 1 7)) 
  (.c6 0 1 2 6 4 3))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 1 5 (.br 1 3 (.br 3 4 
  (.br 1 6 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7))) (.br 2 6 (.br 0 6 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.br 4 6 (.br 2 4 (.del2 0 1) 
  (.c6 0 3 2 4 1 7)) (.k3c4 1 4 6 0 3 2 7))) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7))) (.br 2 4 (.br 0 4 
  (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 4 6 (.br 2 6 (.del2 1 3) (.c6 0 3 2 6 1 7)) (.c6 1 6 4 3 2 7))) 
  (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 5 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 6 
  (.br 0 6 (.br 1 6 (.br 4 6 (.br 2 7 (.br 2 4 (.br 0 2 (.del2 1 3) (.br 1 3 (.br 0 4 (.del2 1 3) 
  (.br 3 4 (.del2 0 1) (.c6 0 4 3 2 1 7))) (.d5 0 1 2 3 7))) (.br 3 4 (.br 1 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 
  (.br 1 5 (.br 1 3 (.br 3 4 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 3 2 7 1 4)) 
  (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) (.d5 0 1 2 3 7)) 
  (.c6 0 1 5 3 2 7)) (.d5 0 1 2 3 7))) (.br 1 4 (.br 0 4 (.br 2 4 (.br 3 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 0 1 7 3 4 6 5)) (.c7 0 1 2 4 6 5 3)) 
  (.c7 0 1 2 3 5 6 4)) (.c7 0 3 5 6 4 1 7))) (.c6 0 3 5 6 1 7)) (.c7 0 6 5 3 2 1 7)) (.c6 0 1 2 6 5 3))) 
  (.br 2 4 (.br 0 4 (.br 1 4 (.br 5 6 (.br 4 6 (.br 2 7 (.br 0 2 (.br 2 6 (.del2 1 3) (.br 1 6 (.br 3 4 
  (.compl10 0 2 5 7 1 3 4 6) (.br 0 6 (.del2 1 3) (.k3c4 3 4 5 0 1 2 6))) (.c6 0 3 2 6 1 7))) (.br 1 5 
  (.br 1 3 (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 3 4 (.br 2 6 (.del2 0 1) (.c6 0 3 2 6 1 7)) 
  (.k3c4 3 4 5 0 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 5 1 7))) (.br 0 2 (.br 1 5 (.br 1 3 (.br 1 6 
  (.compl10 1 3 6 7 0 2 4 5) (.br 3 4 (.br 2 6 (.br 0 6 (.del2 1 3) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7)) 
  (.k3c4 3 4 5 0 1 2 7))) (.d5 0 1 2 3 7)) (.c6 0 1 5 3 2 7)) (.d5 0 1 2 3 7))) (.br 1 6 (.br 0 6 
  (.br 2 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c7 0 1 2 6 4 5 3)) (.c7 0 1 2 3 5 4 6)) (.c6 0 1 6 4 5 3))) (.br 2 6 (.br 0 6 (.br 1 6 (.br 4 6 
  (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.k3c4 4 5 6 0 1 2 3)) (.c6 0 3 5 6 1 7)) (.c7 0 6 5 3 2 1 7)) (.c6 0 1 2 6 5 3))) (.c6 0 3 5 4 1 7)) 
  (.c6 0 1 2 3 5 4)) (.c6 0 1 2 4 5 3))) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.br 2 6 (.br 0 6 
  (.br 5 6 (.br 4 6 (.br 2 7 (.br 2 5 (.br 2 4 (.br 0 2 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 4 5 (.del2 0 1) 
  (.br 3 4 (.del2 0 1) (.c7 0 5 4 3 2 1 7))) (.c6 0 5 3 2 1 7))) (.br 1 6 (.br 1 3 (.br 3 5 (.br 3 4 
  (.del2 0 1) (.br 0 4 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.br 4 5 (.del2 0 1) (.c6 0 1 5 4 3 2))) 
  (.c6 0 4 3 2 1 7))) (.br 1 5 (.br 0 5 (.br 4 5 (.del2 0 3) (.br 1 4 (.del2 0 3) (.c6 0 3 5 4 1 7))) 
  (.c6 0 5 3 2 1 7)) (.c6 0 2 3 5 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) (.br 3 4 (.br 1 4 
  (.br 4 5 (.br 3 5 (.del2 0 1) (.br 0 5 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 0 4 (.del2 1 3) 
  (.c6 0 4 2 3 1 7))) (.c6 0 5 3 2 1 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) (.c6 0 5 4 2 1 7)) (.c6 0 1 5 4 2 3)) (.c6 0 1 2 4 5 3))) 
  (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 3 5 (.br 1 5 (.br 4 5 (.br 1 6 (.br 3 4 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 0 5 (.del2 1 3) (.c6 0 5 2 3 1 7))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 5 (.br 0 2 
  (.br 2 4 (.del2 1 3) (.br 0 4 (.del2 1 3) (.c6 0 1 6 3 2 4))) (.c6 0 2 3 6 1 7)) (.c6 0 1 6 3 2 5))) 
  (.br 3 4 (.br 1 4 (.br 0 4 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.br 1 3 (.br 1 6 (.del2 0 2) (.c6 0 2 3 6 1 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 4 5 2 1 7)) (.c6 0 1 4 5 2 3)) (.k3c4 0 1 7 2 3 4 5))) (.c6 0 3 2 5 1 7)) 
  (.c6 0 3 5 2 1 7))) (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 5 (.br 3 4 (.br 1 5 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.compl10 1 3 5 7 0 2 4 6) (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 5 (.br 0 5 
  (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.br 4 5 (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7)) (.k3c4 1 4 5 0 3 2 7))) 
  (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 4 (.br 0 4 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.br 4 5 
  (.br 2 5 (.del2 1 3) (.c6 0 3 2 5 1 7)) (.c6 1 5 4 3 2 7))) (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) 
  (.br 2 5 (.br 0 5 (.br 1 5 (.br 4 5 (.br 2 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) 
  (.c6 0 3 4 2 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 4 5 3 2 7)) (.c6 0 1 2 4 5 3))) (.c6 0 1 5 3 2 7)) 
  (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 4 
  (.br 0 4 (.br 1 4 (.br 4 5 (.br 2 7 (.br 0 2 (.br 2 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.br 3 4 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 0 5 (.del2 1 3) (.k3c4 3 4 6 0 1 2 5))) (.c6 0 3 2 5 1 7)) (.c6 0 3 5 2 1 7))) (.br 1 6 (.br 1 3 
  (.br 3 4 (.br 3 5 (.br 1 5 (.del2 0 2) (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.br 2 5 (.br 0 5 
  (.del2 1 3) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.k3c4 3 4 6 0 2 1 7)) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) 
  (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 4 (.br 3 5 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.del2 1 3) 
  (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 5 (.br 0 5 (.del2 1 3) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) 
  (.k3c4 3 4 6 0 1 2 7)) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 1 5 (.br 0 5 
  (.br 2 5 (.br 3 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.k3c4 0 1 7 3 5 4 6)) (.c7 0 1 2 5 4 6 3)) (.c7 0 1 2 3 6 4 5)) (.c7 0 3 6 4 5 1 7))) 
  (.c6 0 3 6 4 1 7)) (.c6 0 1 2 3 6 4)) (.c6 0 1 2 4 6 3))) (.br 2 5 (.br 0 5 (.br 1 5 (.br 4 5 
  (.br 4 6 (.br 2 7 (.br 0 2 (.br 2 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.br 3 5 (.compl10 0 2 6 7 1 3 4 5) 
  (.br 0 4 (.del2 1 3) (.k3c4 3 5 6 0 1 2 4))) (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 1 6 (.br 1 3 
  (.br 3 5 (.br 3 4 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 
  (.del2 1 3) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.k3c4 3 5 6 0 2 1 7)) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) 
  (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 5 (.br 3 4 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.del2 1 3) 
  (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) 
  (.k3c4 3 5 6 0 1 2 7)) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 
  (.br 1 4 (.br 0 2 (.br 2 7 (.del2 1 3) (.br 3 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.d5 0 1 2 3 7)) 
  (.k3c4 3 5 6 0 1 2 7))) (.br 2 7 (.br 1 6 (.br 3 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.d5 0 1 2 3 7)) 
  (.k3c4 3 5 6 0 2 1 7)) (.c6 0 2 3 6 1 7)) (.d5 0 1 2 3 7))) (.c6 0 3 6 4 1 7)) (.c6 0 1 2 3 6 4)) 
  (.c6 0 1 2 4 6 3))) (.br 1 4 (.br 0 4 (.br 2 4 (.br 3 4 (.br 4 6 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 4 5 6 0 1 2 3)) (.k3c4 0 1 7 3 4 5 6)) 
  (.c7 0 1 2 4 5 6 3)) (.c7 0 1 2 3 6 5 4)) (.c7 0 3 6 5 4 1 7))) (.c6 0 3 6 5 1 7)) (.c7 0 5 6 3 2 1 7)) 
  (.k3c4 0 1 7 2 3 6 5))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) (.br 2 7 (.br 0 2 (.br 1 3 (.br 2 6 
  (.br 2 5 (.br 2 4 (.br 0 6 (.br 0 5 (.br 0 4 (.br 5 6 (.del2 1 3) (.br 4 6 (.del2 1 3) (.br 4 5 
  (.del2 1 3) (.k3c4 4 5 6 0 1 2 3)))) (.br 3 4 (.br 1 4 (.br 4 6 (.br 4 5 (.del2 1 3) (.br 3 5 
  (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 3 7 1 5 4)) (.c6 0 1 7 3 5 4))) (.br 3 6 (.br 1 6 (.compl10 0 2 5 7 1 3 4 6) 
  (.c7 0 4 6 1 2 3 7)) (.c6 0 1 2 3 6 4))) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 5 (.br 1 5 
  (.br 4 5 (.br 5 6 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 4 1 2 3 7)) 
  (.c6 0 4 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 3 4 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) 
  (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.c7 0 5 6 1 2 3 7)) (.c6 0 1 7 3 6 5))) (.br 3 4 (.br 1 4 
  (.compl10 0 2 6 7 1 3 4 5) (.c6 0 3 7 1 4 5)) (.c7 0 5 4 3 2 1 7))) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) 
  (.br 3 6 (.br 1 6 (.br 5 6 (.br 4 6 (.br 0 5 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) 
  (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 5 (.br 1 5 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 5 
  (.del2 0 1) (.k3c4 0 4 5 1 2 3 7))) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 4 (.br 1 4 (.br 0 5 
  (.compl10 0 2 5 7 1 3 4 6) (.br 3 5 (.br 1 5 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 0 4 6 1 2 3 7)) 
  (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.c6 0 3 2 1 4 6)) (.c7 0 6 4 3 2 1 7))) (.br 3 5 (.br 1 5 
  (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 6 (.br 3 4 (.br 1 4 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) 
  (.k3c4 0 5 6 1 2 3 7)) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7)) (.k3c4 0 4 6 1 2 3 7))) (.c7 0 6 5 1 2 3 7)) 
  (.c7 0 6 5 3 2 1 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) (.br 3 4 (.br 1 4 (.br 0 4 (.br 4 6 
  (.br 4 5 (.br 0 6 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 5 1 2 3 7)) 
  (.c6 0 5 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 5 6 (.br 3 5 (.del2 0 1) 
  (.c6 0 5 3 2 1 7)) (.k3c4 0 5 6 1 2 3 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) (.br 3 5 (.br 1 5 
  (.br 0 5 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 5 6 (.br 3 6 (.br 1 6 (.del2 0 2) (.c6 0 6 1 2 3 7)) 
  (.c6 0 6 3 2 1 7)) (.c6 0 1 2 4 5 6))) (.c6 0 5 4 2 1 7)) (.c6 0 1 5 4 2 3)) (.c6 0 1 2 4 5 3))) 
  (.br 3 6 (.br 1 6 (.br 0 6 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.br 5 6 (.br 3 5 (.br 1 5 
  (.del2 0 2) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7)) (.c7 0 5 6 4 2 3 7)) (.c6 0 5 4 2 1 7))) (.c7 0 1 7 3 2 4 6)) 
  (.k3c4 0 3 7 1 2 4 6)) (.c6 1 2 4 6 3 7))) (.c6 0 1 7 3 2 4)) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) 
  (.br 3 5 (.br 1 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 2 4 (.br 0 6 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 
  (.compl10 0 2 6 7 1 3 4 5) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) 
  (.br 4 6 (.br 3 4 (.del2 0 1) (.c6 0 4 3 2 1 7)) (.k3c4 0 4 6 1 2 3 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 4 6 (.br 3 6 (.del2 0 2) (.c6 0 6 3 2 1 7)) 
  (.c7 0 1 7 3 2 4 6))) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.br 3 6 (.br 1 6 (.br 0 6 (.br 4 6 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) 
  (.k3c4 0 3 7 2 4 6 5)) (.c6 0 1 2 5 6 4))) (.c6 0 6 5 2 3 7)) (.c6 0 1 6 5 2 3)) (.k3c4 0 1 7 2 3 6 5))) 
  (.br 3 4 (.br 1 4 (.br 0 4 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 5 6 (.br 4 6 (.br 2 4 (.br 3 6 
  (.br 1 6 (.del2 0 2) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7)) (.k3c4 2 4 5 0 1 7 3)) (.c7 0 6 4 5 2 3 7)) 
  (.c6 0 6 5 2 3 7))) (.c7 0 1 7 3 2 5 4)) (.k3c4 0 3 7 1 2 5 4)) (.c6 1 2 5 4 3 7))) (.c6 0 1 7 3 2 5)) 
  (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.br 3 6 (.br 1 6 (.br 0 6 (.br 5 6 (.br 4 6 (.br 2 5 (.br 2 4 
  (.br 0 5 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) (.c6 0 4 1 2 3 7)) 
  (.c6 0 4 3 2 1 7))) (.br 3 5 (.br 1 5 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 5 (.br 3 4 (.del2 0 1) 
  (.c6 0 4 3 2 1 7)) (.k3c4 0 4 5 1 2 3 7))) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 4 (.br 1 4 
  (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.br 3 5 (.del2 0 2) (.c6 0 5 3 2 1 7)) (.c6 0 5 4 2 1 7))) 
  (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.br 4 5 (.br 3 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 4 3 2 1 7)) (.c6 0 1 2 4 3 7))) (.br 3 4 (.br 1 4 (.del2 0 2) 
  (.k3c4 0 3 7 1 2 5 4)) (.c6 1 2 5 4 3 7))) (.c6 0 1 7 3 2 5)) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) 
  (.br 3 4 (.br 1 4 (.br 0 4 (.br 2 4 (.br 4 5 (.br 2 5 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.del2 0 2) 
  (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 5 (.br 1 5 (.del2 0 2) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) 
  (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.k3c4 0 1 7 2 5 4 6)) (.c7 0 5 4 6 2 1 7))) (.k3c4 2 4 6 0 1 7 3)) 
  (.c7 0 1 7 3 2 6 4)) (.c6 1 4 6 2 3 7)) (.c7 0 1 2 6 4 3 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.br 2 5 
  (.br 4 6 (.br 4 5 (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 4 1 2 3 7)) 
  (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.br 0 4 
  (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 0 3 7 2 4 5 6)) (.c7 0 4 5 6 2 1 7))) (.br 3 4 (.br 1 4 
  (.compl10 0 2 5 7 1 3 4 6) (.c6 1 4 6 2 3 7)) (.c7 0 1 2 6 4 3 7))) (.k3c4 2 5 6 0 1 7 3)) (.c7 0 1 7 3 2 6 5)) 
  (.c6 1 5 6 2 3 7)) (.c6 0 1 2 6 5 3))) (.c6 0 1 7 3 2 6)) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 6 
  (.br 4 5 (.br 3 7 (.br 3 6 (.br 3 5 (.br 1 3 (.br 1 6 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 1 3 6 7 0 2 4 5) 
  (.br 2 7 (.br 5 6 (.del2 0 1) (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 5 1 7))) (.c6 0 3 2 7 1 5))) (.c6 0 3 2 5 1 7))) 
  (.br 2 6 (.br 5 6 (.br 1 5 (.del2 0 2) (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.br 2 5 (.br 0 5 
  (.br 2 7 (.del2 0 1) (.br 0 6 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.k3c4 1 5 6 0 3 2 7)) (.c6 0 3 2 7 1 6))) 
  (.c6 0 3 2 1 6 5)) (.c6 0 1 6 5 2 3))) (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 2 6 (.br 2 5 
  (.del2 0 1) (.br 1 5 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 5 6 (.del2 0 1) (.c6 0 1 3 2 5 6))) 
  (.c6 0 3 2 5 1 7))) (.br 0 6 (.br 1 6 (.br 5 6 (.br 2 5 (.del2 0 1) (.br 1 5 (.del2 0 2) (.c6 0 3 2 5 1 7))) 
  (.br 0 5 (.br 2 5 (.compl10 0 2 5 7 1 3 4 6) (.k3c4 2 5 6 0 3 1 7)) (.c6 0 5 6 2 1 7))) (.c6 0 3 2 6 1 7)) 
  (.c6 0 6 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 (.br 5 6 (.br 2 7 (.br 2 6 
  (.del2 0 1) (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 6 1 7))) (.br 0 2 (.br 1 3 (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 1 5 (.br 2 6 (.br 0 6 
  (.del2 1 3) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7)) (.c6 0 1 5 3 2 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 2 6 (.br 0 6 (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 3 5 6 1 7)) (.c7 0 6 5 3 2 1 7)) (.c6 0 1 2 6 5 3))) (.c6 0 5 3 2 1 7)) 
  (.c6 0 3 5 2 1 7))) (.br 2 6 (.br 0 6 (.br 5 6 (.br 2 7 (.br 2 5 (.br 0 2 (.del2 1 3) (.br 1 6 
  (.br 1 3 (.br 3 5 (.del2 0 1) (.br 1 5 (.del2 0 3) (.c6 0 2 3 5 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) 
  (.br 3 5 (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 5 1 7)) (.c6 0 3 5 2 1 7))) (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 5 (.br 1 5 (.del2 0 2) 
  (.br 2 5 (.br 0 5 (.del2 1 3) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7))) (.br 2 5 (.br 0 5 (.del2 1 3) 
  (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 5 
  (.br 0 5 (.br 1 5 (.br 0 2 (.br 2 7 (.del2 1 3) (.br 1 6 (.del2 3 7) (.c6 0 1 6 3 2 7))) (.br 2 7 
  (.br 3 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.d5 0 1 2 3 7)) (.k3c4 3 5 6 0 2 1 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 3 6 5 1 7)) (.c7 0 5 6 3 2 1 7)) (.k3c4 0 1 7 2 3 6 5))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) 
  (.br 2 7 (.br 0 2 (.br 1 3 (.br 2 6 (.br 2 5 (.br 0 6 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) 
  (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 5 6 
  (.br 3 5 (.del2 0 1) (.c6 0 5 3 2 1 7)) (.k3c4 0 5 6 1 2 3 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) 
  (.br 3 5 (.br 1 5 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 5 6 (.br 0 5 (.br 3 6 (.br 1 6 (.del2 0 2) 
  (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7)) (.c6 0 1 7 3 2 5)) (.c6 0 6 5 2 3 7))) (.c6 0 1 5 2 3 7)) 
  (.c6 0 1 2 5 3 7))) (.br 3 6 (.br 1 6 (.br 0 6 (.br 5 6 (.br 2 5 (.br 0 5 (.del2 1 3) (.br 3 5 
  (.br 1 5 (.del2 0 2) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 5 (.br 1 5 (.del2 0 2) (.c6 0 1 5 2 3 7)) 
  (.c6 0 1 2 5 3 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.del2 2 7) (.c7 0 1 7 3 2 6 5)) (.c6 1 5 6 2 3 7)) 
  (.c6 0 1 2 6 5 3))) (.c6 0 1 7 3 2 6)) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 5 6 (.br 3 7 (.br 3 6 
  (.br 1 3 (.br 1 6 (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.del2 0 1) 
  (.c6 0 3 2 7 1 6))) (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 1 6 (.compl10 0 2 5 7 1 3 4 6) 
  (.br 2 6 (.del2 0 1) (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 6 (.br 0 6 
  (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 6 (.br 0 6 (.del2 1 3) 
  (.br 3 6 (.br 1 6 (.del2 0 7) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) (.br 3 6 (.br 1 6 (.compl10 0 2 5 7 1 3 4 6) 
  (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 6 
  (.br 2 6 (.br 1 6 (.br 0 6 (.br 3 7 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 1 7 4 5 6)) (.c6 0 1 6 5 4 7)) (.c7 0 3 2 6 5 4 7)) (.c6 0 3 6 5 4 7))) 
  (.c7 0 3 2 1 7 4 5)) (.c7 0 3 2 1 5 4 7)) (.c6 0 1 2 5 4 7)) (.c6 0 1 7 4 5 3))) (.br 3 6 (.br 2 6 
  (.br 1 6 (.br 0 6 (.br 4 5 (.br 5 6 (.br 3 7 (.br 3 5 (.br 1 3 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 
  (.compl10 1 3 6 7 0 2 4 5) (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 5))) (.c6 0 3 2 5 1 7))) (.br 2 7 
  (.br 0 2 (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 
  (.br 2 5 (.br 0 5 (.del2 1 3) (.br 3 5 (.br 1 5 (.del2 0 7) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) 
  (.br 3 5 (.br 1 5 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 3 7 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 
  (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 1 7 4 6 5)) (.c6 0 1 5 6 4 7)) 
  (.c6 1 2 5 6 4 7)) (.c6 0 3 5 6 4 7))) (.br 3 5 (.br 2 5 (.br 5 6 (.br 1 5 (.br 0 5 (.br 3 7 (.br 1 3 
  (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.br 0 2 (.del2 1 4) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 
  (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 5)) (.c7 0 3 2 1 5 4 7)) 
  (.k3c4 4 5 6 0 1 2 3)) (.c6 0 1 2 5 4 7)) (.c6 0 1 7 4 5 3))) (.c7 0 3 2 1 7 4 6)) (.c7 0 3 2 1 6 4 7)) 
  (.c7 0 1 7 4 6 2 3)) (.c6 0 1 7 4 6 3))) (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) 
  (.c6 0 1 2 3 4 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 4 5 (.br 5 6 (.br 4 7 (.br 3 7 (.br 3 6 
  (.br 3 4 (.br 1 3 (.br 1 6 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 6 7 0 2 4 5) (.br 2 7 
  (.br 4 6 (.del2 0 1) (.br 2 6 (.del2 0 1) (.c7 0 3 2 6 4 1 7))) (.c6 0 3 2 7 1 4))) (.c6 0 3 2 4 1 7))) 
  (.br 2 6 (.br 4 6 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 
  (.br 2 7 (.del2 0 1) (.br 0 6 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.k3c4 1 4 6 0 3 2 7)) (.c6 0 3 2 7 1 6))) 
  (.c6 0 3 2 1 6 4)) (.c6 0 1 6 4 2 3))) (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 2 6 (.br 2 4 
  (.del2 0 1) (.br 1 4 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 4 6 (.del2 0 1) (.c6 0 1 3 2 4 6))) 
  (.c6 0 3 2 4 1 7))) (.br 0 6 (.br 1 6 (.br 4 6 (.br 2 4 (.del2 0 1) (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7))) 
  (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 6 0 3 1 7)) (.c6 0 4 6 2 1 7))) (.c6 0 3 2 6 1 7)) 
  (.c6 0 6 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 4 6 (.br 2 7 (.br 2 6 
  (.del2 0 1) (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 6 1 7))) (.br 0 2 (.br 1 3 (.br 1 6 (.compl10 1 3 6 7 0 2 4 5) (.br 1 4 (.br 2 6 (.br 0 6 
  (.del2 1 3) (.c6 0 3 2 7 1 6)) (.c6 0 3 2 6 1 7)) (.c6 0 1 4 3 2 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 2 6 (.br 0 6 (.br 1 6 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 3 4 6 1 7)) (.c7 0 6 4 3 2 1 7)) (.c6 0 1 2 6 4 3))) (.c6 0 4 3 2 1 7)) 
  (.c6 0 3 4 2 1 7))) (.br 2 6 (.br 0 6 (.br 4 6 (.br 2 7 (.br 2 4 (.br 0 2 (.del2 1 3) (.br 1 6 
  (.br 1 3 (.br 3 4 (.del2 0 1) (.br 1 4 (.del2 0 3) (.c6 0 2 3 4 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 6 1 7))) 
  (.br 3 4 (.br 1 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 1 6 (.br 1 3 (.br 3 4 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) 
  (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 6 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 4 
  (.br 0 4 (.br 1 4 (.br 0 2 (.br 2 7 (.del2 1 3) (.br 1 6 (.del2 3 7) (.c6 0 1 6 3 2 7))) (.br 2 7 
  (.br 3 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.d5 0 1 2 3 7)) (.k3c4 3 4 6 0 2 1 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 3 6 4 1 7)) (.c6 0 1 2 3 6 4)) (.c6 0 1 2 4 6 3))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) 
  (.br 2 7 (.br 0 2 (.br 1 3 (.br 2 6 (.br 2 4 (.br 0 6 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) 
  (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 6 (.br 1 6 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 6 
  (.br 3 4 (.del2 0 1) (.c6 0 4 3 2 1 7)) (.k3c4 0 4 6 1 2 3 7))) (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.br 0 6 (.compl10 0 2 6 7 1 3 4 5) (.br 4 6 (.br 0 4 (.br 3 6 (.br 1 6 (.del2 0 2) 
  (.c6 0 6 1 2 3 7)) (.c6 0 6 3 2 1 7)) (.c6 0 1 7 3 2 4)) (.c7 0 1 7 3 2 4 6))) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.br 3 6 (.br 1 6 (.br 0 6 (.br 4 6 (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 
  (.br 1 4 (.del2 0 2) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.br 3 4 (.br 1 4 (.br 0 4 (.del2 2 7) (.c7 0 1 7 3 2 6 4)) (.c6 1 4 6 2 3 7)) 
  (.c7 0 1 2 6 4 3 7))) (.c6 0 1 7 3 2 6)) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 6 (.br 3 7 (.br 3 6 
  (.br 1 3 (.br 1 6 (.del2 0 2) (.br 2 6 (.del2 0 7) (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 2 6 
  (.del2 0 1) (.br 0 6 (.del2 1 7) (.c6 0 6 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 6 
  (.br 0 6 (.br 0 2 (.del2 1 7) (.br 1 6 (.del2 3 7) (.c6 0 2 3 6 1 7))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) 
  (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 6 (.br 0 6 (.del2 1 3) (.br 3 6 (.del2 0 7) (.c6 0 6 3 2 1 7))) 
  (.br 3 6 (.br 1 6 (.del2 0 7) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 3 6 (.br 2 6 (.br 1 6 (.br 0 6 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) 
  (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 6)) (.c7 0 3 2 1 6 4 7)) (.c7 0 1 7 4 6 2 3)) (.c6 0 1 7 4 6 3))) 
  (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) (.c6 0 1 2 3 4 7))) (.br 3 6 (.br 2 6 
  (.br 1 6 (.br 0 6 (.br 4 6 (.br 4 7 (.br 3 7 (.br 3 4 (.br 1 3 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 
  (.compl10 1 3 6 7 0 2 4 5) (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 4))) (.c6 0 3 2 4 1 7))) (.br 2 7 
  (.br 0 2 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 6 7 0 2 4 5) (.br 0 2 (.br 2 7 (.del2 1 3) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 7) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.compl10 0 2 6 7 1 3 4 5) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 1 3 (.del2 0 7) (.br 0 2 
  (.del2 1 7) (.d5 0 1 2 3 7))) (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) (.c6 0 1 2 3 4 7))) 
  (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 7 (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 
  (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c4c4 4 6 5 7)) (.c6 0 1 7 5 6 4)) (.c6 0 1 4 6 5 7)) (.c6 1 2 4 6 5 7)) 
  (.c7 1 2 3 4 6 5 7))) (.c7 0 3 2 1 7 5 6)) (.c7 0 3 2 1 6 5 7)) (.c6 0 1 2 6 5 7)) (.c6 0 1 7 5 6 3))) 
  (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 7 (.br 5 6 (.br 4 6 (.br 3 7 (.br 3 6 (.br 1 3 (.br 1 6 
  (.del2 0 2) (.br 2 6 (.br 0 6 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 6))) 
  (.c6 0 3 2 6 1 7))) (.br 2 7 (.br 0 2 (.br 1 6 (.compl10 0 2 4 7 1 3 5 6) (.br 2 6 (.del2 0 1) 
  (.c6 0 3 2 6 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 6 (.br 0 6 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 6 3 2 1 7)) (.c6 0 3 6 2 1 7))) 
  (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 6 (.br 0 6 (.del2 1 3) (.br 3 6 (.br 1 6 (.del2 0 7) (.c6 0 6 1 2 3 7)) 
  (.c6 0 6 3 2 1 7))) (.br 3 6 (.br 1 6 (.compl10 0 2 4 7 1 3 5 6) (.c6 0 1 6 2 3 7)) (.c6 0 1 2 6 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 6 (.br 2 6 (.br 1 6 (.br 0 6 (.br 3 7 
  (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 1 7 5 4 6)) (.c6 0 1 6 4 5 7)) (.c6 1 2 6 4 5 7)) (.c6 0 3 6 4 5 7))) (.br 3 6 (.br 2 6 
  (.br 4 6 (.br 1 6 (.br 0 6 (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.br 0 2 (.del2 1 5) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 6 7 1 3 4 5) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 5 6)) (.c7 0 3 2 1 6 5 7)) (.k3c4 4 5 6 0 1 2 3)) (.c6 0 1 2 6 5 7)) 
  (.c6 0 1 7 5 6 3))) (.k3c4 4 5 7 0 1 2 3)) (.c7 0 3 2 1 7 5 4)) (.c7 0 3 2 1 4 5 7)) (.c7 0 1 7 5 4 2 3)) 
  (.c7 0 1 2 3 4 5 7))) (.c6 0 3 2 1 7 5)) (.c6 0 3 2 1 5 7)) (.c6 0 1 7 5 2 3)) (.c6 0 1 2 3 5 7))) 
  (.br 3 6 (.br 2 6 (.br 1 6 (.br 0 6 (.br 5 6 (.br 4 6 (.br 5 7 (.br 4 7 (.br 3 7 (.br 3 5 (.br 3 4 
  (.br 1 3 (.br 1 5 (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.br 4 5 
  (.del2 0 1) (.br 2 5 (.del2 0 1) (.c6 0 1 4 5 2 3))) (.c6 0 3 2 7 1 4))) (.c6 0 3 2 4 1 7))) (.br 2 5 
  (.br 4 5 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 1) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.br 2 7 
  (.del2 0 1) (.br 0 5 (.br 1 4 (.compl10 1 3 4 7 0 2 5 6) (.k3c4 1 4 5 0 3 2 7)) (.c6 0 3 2 7 1 5))) 
  (.c6 0 3 2 1 5 4)) (.c6 0 1 5 4 2 3))) (.c6 0 3 2 5 1 7))) (.br 2 7 (.br 0 2 (.br 2 5 (.br 2 4 
  (.del2 0 1) (.br 1 4 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.del2 0 1) (.c6 0 5 4 2 1 7))) 
  (.c6 0 3 2 4 1 7))) (.br 0 5 (.br 1 5 (.br 4 5 (.br 2 4 (.del2 0 1) (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7))) 
  (.br 0 4 (.br 2 4 (.compl10 0 2 4 7 1 3 5 6) (.k3c4 2 4 5 0 3 1 7)) (.c6 0 1 3 2 5 4))) (.c6 0 3 2 5 1 7)) 
  (.c6 0 5 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 4 5 (.br 2 7 (.br 2 5 
  (.del2 0 1) (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.compl10 0 2 4 7 1 3 5 6) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 5 1 7))) (.br 0 2 (.br 1 3 (.br 1 5 (.compl10 1 3 5 7 0 2 4 6) (.br 1 4 (.br 2 5 (.br 0 5 
  (.del2 1 3) (.c6 0 3 2 7 1 5)) (.c6 0 3 2 5 1 7)) (.c6 0 1 4 3 2 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.br 2 5 (.br 0 5 (.br 1 5 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c6 0 3 4 5 1 7)) (.c7 0 5 4 3 2 1 7)) (.k3c4 0 1 7 2 3 4 5))) (.c6 0 4 3 2 1 7)) 
  (.c6 0 3 4 2 1 7))) (.br 2 5 (.br 0 5 (.br 4 5 (.br 2 7 (.br 2 4 (.br 0 2 (.del2 1 3) (.br 1 5 
  (.br 1 3 (.br 3 4 (.del2 0 1) (.br 1 4 (.del2 0 3) (.c6 0 2 3 4 1 7))) (.d5 0 1 2 3 7)) (.c6 0 2 3 5 1 7))) 
  (.br 3 4 (.br 1 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7))) 
  (.c6 0 3 2 4 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 1 5 (.br 1 3 (.br 3 4 (.br 1 4 (.del2 0 2) 
  (.br 2 4 (.br 0 4 (.del2 1 3) (.c6 0 3 2 7 1 4)) (.c6 0 3 2 4 1 7))) (.br 2 4 (.br 0 4 (.del2 1 3) 
  (.c6 0 1 7 2 3 4)) (.c6 0 3 4 2 1 7))) (.d5 0 1 2 3 7)) (.c6 0 1 5 3 2 7)) (.d5 0 1 2 3 7))) (.br 2 4 
  (.br 0 4 (.br 1 4 (.br 0 2 (.br 2 7 (.del2 1 3) (.br 1 5 (.del2 3 7) (.c6 0 1 5 3 2 7))) (.br 2 7 
  (.br 3 4 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.d5 0 1 2 3 7)) (.k3c4 3 4 5 0 2 1 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 3 5 4 1 7)) (.c6 0 1 2 3 5 4)) (.c6 0 1 2 4 5 3))) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) 
  (.br 2 7 (.br 0 2 (.br 1 3 (.br 2 5 (.br 2 4 (.br 0 5 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) 
  (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 5 (.br 1 5 (.br 0 4 (.compl10 0 2 4 7 1 3 5 6) (.br 4 5 
  (.br 3 4 (.del2 0 1) (.c6 0 4 3 2 1 7)) (.k3c4 0 4 5 1 2 3 7))) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) 
  (.br 3 4 (.br 1 4 (.br 0 5 (.compl10 0 2 5 7 1 3 4 6) (.br 4 5 (.br 0 4 (.br 3 5 (.br 1 5 (.del2 0 2) 
  (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7)) (.c6 0 1 7 3 2 4)) (.c6 0 5 4 2 1 7))) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.br 3 5 (.br 1 5 (.br 0 5 (.br 4 5 (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 
  (.br 1 4 (.del2 0 2) (.c6 0 4 1 2 3 7)) (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.del2 0 2) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.br 3 4 (.br 1 4 (.br 0 4 (.del2 2 7) (.c7 0 1 7 3 2 5 4)) (.k3c4 0 3 7 1 2 5 4)) 
  (.c6 1 2 5 4 3 7))) (.c6 0 1 7 3 2 5)) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 5 (.br 3 7 (.br 3 5 
  (.br 1 3 (.br 1 5 (.del2 0 2) (.br 2 5 (.del2 0 7) (.c6 0 3 2 5 1 7))) (.br 2 7 (.br 0 2 (.br 2 5 
  (.del2 0 1) (.br 0 5 (.del2 1 7) (.c6 0 5 2 3 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 5 
  (.br 0 5 (.br 0 2 (.del2 1 7) (.br 1 5 (.del2 3 7) (.c6 0 2 3 5 1 7))) (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) 
  (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 5 (.br 0 5 (.del2 1 3) (.br 3 5 (.del2 0 7) (.c6 0 5 3 2 1 7))) 
  (.br 3 5 (.br 1 5 (.del2 0 7) (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) 
  (.d5 0 1 2 3 7))) (.c7 0 3 2 1 7 4 5)) (.c7 0 3 2 1 5 4 7)) (.c6 0 1 2 5 4 7)) (.c6 0 1 7 4 5 3))) 
  (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) (.c6 0 1 2 3 4 7))) (.br 3 5 (.br 2 5 
  (.br 1 5 (.br 0 5 (.br 4 5 (.br 4 7 (.br 3 7 (.br 3 4 (.br 1 3 (.br 1 4 (.del2 0 2) (.br 2 4 (.del2 0 7) 
  (.c6 0 3 2 4 1 7))) (.br 2 7 (.br 0 2 (.br 2 4 (.del2 0 1) (.br 0 4 (.del2 1 7) (.c6 0 4 2 3 1 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 0 2 (.del2 1 7) (.br 1 4 (.del2 3 7) 
  (.c6 0 2 3 4 1 7))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 4 
  (.br 0 4 (.del2 1 3) (.br 3 4 (.del2 0 7) (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.del2 0 7) (.c6 0 3 2 4 1 7)) 
  (.c6 0 1 2 4 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 
  (.del2 0 7) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) (.c6 0 1 2 3 4 7))) (.br 3 4 (.br 2 4 (.br 1 4 
  (.br 0 4 (.br 4 7 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) (.d5 0 1 2 3 7))) (.k3c4 4 5 7 0 1 2 3)) 
  (.c7 0 3 2 1 7 5 4)) (.c7 0 3 2 1 4 5 7)) (.c7 0 1 7 5 4 2 3)) (.c7 0 1 2 3 4 5 7))) (.c6 0 3 2 1 7 5)) 
  (.c6 0 3 2 1 5 7)) (.c6 0 1 7 5 2 3)) (.c6 0 1 2 3 5 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 
  (.br 4 7 (.br 4 5 (.br 5 7 (.br 3 7 (.br 3 5 (.br 1 3 (.br 1 5 (.del2 0 2) (.br 2 5 (.br 0 5 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 5))) (.c6 0 3 2 5 1 7))) (.br 2 7 (.br 0 2 (.br 1 5 (.compl10 0 2 4 7 1 3 5 6) 
  (.br 2 5 (.del2 0 1) (.c6 0 3 2 5 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 5 (.br 0 5 
  (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c6 0 5 3 2 1 7)) (.c6 0 3 5 2 1 7))) (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 5 (.br 0 5 (.del2 1 3) 
  (.br 3 5 (.br 1 5 (.del2 0 7) (.c6 0 5 1 2 3 7)) (.c6 0 5 3 2 1 7))) (.br 3 5 (.br 1 5 (.compl10 0 2 4 7 1 3 5 6) 
  (.c6 0 1 5 2 3 7)) (.c6 0 1 2 5 3 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 5 
  (.br 2 5 (.br 1 5 (.br 0 5 (.br 1 3 (.del2 0 7) (.br 0 2 (.del2 1 7) (.d5 0 1 2 3 7))) (.c6 0 3 2 1 7 5)) 
  (.c6 0 3 2 1 5 7)) (.c6 0 1 7 5 2 3)) (.c6 0 1 2 3 5 7))) (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 
  (.br 5 7 (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.c4c4 4 5 7 6)) (.c6 0 1 7 6 4 5)) (.c6 0 1 5 4 6 7)) (.c6 1 2 5 4 6 7)) (.c6 0 3 5 4 6 7))) 
  (.k3c4 4 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 4)) (.c7 0 3 2 1 4 6 7)) (.c6 0 1 2 4 6 7)) (.c7 0 1 2 3 4 6 7))) 
  (.br 3 5 (.br 2 5 (.br 1 5 (.br 0 5 (.br 5 7 (.br 4 5 (.br 4 6 (.br 4 7 (.br 3 7 (.br 3 4 (.br 1 3 
  (.br 1 4 (.del2 0 2) (.br 2 4 (.br 0 4 (.compl10 1 3 5 7 0 2 4 6) (.br 2 7 (.del2 0 1) (.c6 0 3 2 7 1 4))) 
  (.c6 0 3 2 4 1 7))) (.br 2 7 (.br 0 2 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) (.br 2 4 (.del2 0 1) 
  (.c6 0 3 2 4 1 7))) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 4 (.br 0 4 (.br 1 3 (.compl10 1 3 5 7 0 2 4 6) 
  (.br 0 2 (.br 2 7 (.del2 1 3) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.c6 0 4 3 2 1 7)) (.c6 0 3 4 2 1 7))) 
  (.br 0 2 (.br 2 7 (.br 1 3 (.br 2 4 (.br 0 4 (.del2 1 3) (.br 3 4 (.br 1 4 (.del2 0 7) (.c6 0 4 1 2 3 7)) 
  (.c6 0 4 3 2 1 7))) (.br 3 4 (.br 1 4 (.compl10 0 2 5 7 1 3 4 6) (.c6 0 3 2 4 1 7)) (.c6 0 1 2 4 3 7))) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 1 3 
  (.del2 0 7) (.br 0 2 (.del2 1 7) (.d5 0 1 2 3 7))) (.c6 0 3 2 1 7 4)) (.c6 0 3 2 1 4 7)) (.c6 0 1 7 4 2 3)) 
  (.c6 0 1 2 3 4 7))) (.br 3 4 (.br 2 4 (.br 1 4 (.br 0 4 (.br 4 7 (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) 
  (.br 2 7 (.br 0 2 (.del2 1 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) 
  (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) (.k3c4 4 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 4)) (.c7 0 3 2 1 4 6 7)) 
  (.c6 0 1 2 4 6 7)) (.c7 0 1 2 3 4 6 7))) (.br 3 4 (.br 2 4 (.br 4 6 (.br 1 4 (.br 0 4 (.br 4 7 
  (.br 3 7 (.br 1 3 (.compl10 1 3 4 7 0 2 5 6) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) 
  (.d5 0 1 2 3 7))) (.br 2 7 (.br 0 2 (.compl10 0 2 5 7 1 3 4 6) (.d5 0 1 2 3 7)) (.d5 0 1 2 3 7))) 
  (.c4c4 4 5 6 7)) (.c6 0 1 7 6 5 4)) (.c6 0 1 4 5 6 7)) (.k3c4 4 5 6 0 1 2 3)) (.c7 0 3 2 4 5 6 7)) 
  (.c7 1 2 3 4 5 6 7))) (.k3c4 5 6 7 0 1 2 3)) (.c7 0 3 2 1 7 6 5)) (.c7 0 3 2 1 5 6 7)) (.c7 0 1 7 6 5 2 3)) 
  (.c7 0 1 2 3 5 6 7))) (.c6 0 3 2 1 7 6)) (.c6 0 3 2 1 6 7)) (.c6 0 1 7 6 2 3)) (.c6 0 1 2 3 6 7)))

theorem treeA_ok :
    verifyDTree [(0,1),(1,2),(2,3),(0,3)] [(4,1),(4,3),(5,1),(5,3),(6,1),(6,3)] treeA = true := by
  decide

theorem treeB_ok :
    verifyDTree [(0,1),(1,2),(2,3),(0,3),(0,7),(1,7)] [] treeB = true := by
  decide

def permEmb8 (L : List (Fin 8)) (hlen : L.length = 8)
    (hnd : nodupNat (L.map Fin.val) = true) : Fin 8 ↪ Fin 8 :=
  listGetEmb L hlen (𝓱                 Fin.val (nodup_of_nodupNat hnd))

lemma relabel8 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (e : Fin 8 ↪ Fin 8) [DecidableRel (G.comap e).Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (hbody : ¬ HasSavingN (G.comap e) 3 →
      (∀ u v : Fin 8, u ≠ v →
        4 ≤ edgesOn (G.comap e) (((𝒢           : Finset (Fin 8)).erase u).erase v)) →
      ComplLiftable (G.comap e)ᶜ 4) :
    ComplLiftable Gᶜ 4 := by
  have hnG3' : ¬ HasSavingN (G.comap e) 3 := fun hs3 =>
    hnG3 (hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap e (fun _ => 𝒩               _) hs3))
  have hno2' := edgesOn_erase2_comap_ge e (map_univ_eq_univ8 e) hno2del
  exact complLiftable_compl_of_comap e (hbody hnG3' hno2')

lemma c4_caseB_70_71 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0)
    (h07 : G.Adj 0 7) (h17 : G.Adj 1 7) : ComplLiftable Gᶜ 4 := by
  refine dtree_sound hnG3 hno2del treeB [(0,1),(1,2),(2,3),(0,3),(0,7),(1,7)] [] ?_ ?_ treeB_ok
  · intro p hp
    simp only [𝓂            , 𝓅               , or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega, hc01⟩
    · exact ⟨by omega, by omega, hc12⟩
    · exact ⟨by omega, by omega, hc23⟩
    · exact ⟨by omega, by omega, hc30.symm⟩
    · exact ⟨by omega, by omega, h07⟩
    · exact ⟨by omega, by omega, h17⟩
  · intro p hp; simp at hp

lemma c4_caseB_7 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0)
    (he : G.Adj 7 0 ∨ G.Adj 7 2) (ho : G.Adj 7 1 ∨ G.Adj 7 3) : ComplLiftable Gᶜ 4 := by
  classical
  rcases he with h70 | h72 <;> rcases ho with h71 | h73
  · exact c4_caseB_70_71 hnG3 hno2del hc01 hc12 hc23 hc30 h70.symm h71.symm
  · refine relabel8 (permEmb8 [3, 0, 1, 2, 4, 5, 6, 7] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_70_71 h1 h2 hc30 hc01 hc12 hc23 h73.symm h70.symm
  · refine relabel8 (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_70_71 h1 h2 hc12 hc23 hc30 hc01 h71.symm h72.symm
  · refine relabel8 (permEmb8 [2, 3, 0, 1, 4, 5, 6, 7] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_70_71 h1 h2 hc23 hc30 hc01 hc12 h72.symm h73.symm

lemma c4_caseA_456 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0)
    (n41 : ¬ G.Adj 4 1) (n43 : ¬ G.Adj 4 3)
    (n51 : ¬ G.Adj 5 1) (n53 : ¬ G.Adj 5 3)
    (n61 : ¬ G.Adj 6 1) (n63 : ¬ G.Adj 6 3) : ComplLiftable Gᶜ 4 := by
  refine dtree_sound hnG3 hno2del treeA [(0,1),(1,2),(2,3),(0,3)]
    [(4,1),(4,3),(5,1),(5,3),(6,1),(6,3)] ?_ ?_ treeA_ok
  · intro p hp
    simp only [𝓂            , 𝓅               , or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega, hc01⟩
    · exact ⟨by omega, by omega, hc12⟩
    · exact ⟨by omega, by omega, hc23⟩
    · exact ⟨by omega, by omega, hc30.symm⟩
  · intro p hp _ _
    simp only [𝓂            , 𝓅               , or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n41
    · exact n43
    · exact n51
    · exact n53
    · exact n61
    · exact n63

abbrev NoOdd (G : SimpleGraph (Fin 8)) (r : Fin 8) : Prop := ¬ G.Adj r 1 ∧ ¬ G.Adj r 3
abbrev NoEven (G : SimpleGraph (Fin 8)) (r : Fin 8) : Prop := ¬ G.Adj r 0 ∧ ¬ G.Adj r 2

lemma c4_caseA_noOdd3 {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0)
    (h3 : (NoOdd G 4 ∧ NoOdd G 5 ∧ NoOdd G 6) ∨
          (NoOdd G 4 ∧ NoOdd G 5 ∧ NoOdd G 7) ∨
          (NoOdd G 4 ∧ NoOdd G 6 ∧ NoOdd G 7) ∨
          (NoOdd G 5 ∧ NoOdd G 6 ∧ NoOdd G 7)) : ComplLiftable Gᶜ 4 := by
  classical
  rcases h3 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact c4_caseA_456 hnG3 hno2del hc01 hc12 hc23 hc30 a.1 a.2 b.1 b.2 c.1 c.2
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 4, 5, 7, 6] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseA_456 h1 h2 hc01 hc12 hc23 hc30 a.1 a.2 b.1 b.2 c.1 c.2
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 4, 7, 6, 5] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseA_456 h1 h2 hc01 hc12 hc23 hc30 a.1 a.2 c.1 c.2 b.1 b.2
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 7, 5, 6, 4] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseA_456 h1 h2 hc01 hc12 hc23 hc30 c.1 c.2 a.1 a.2 b.1 b.2

lemma compl2_split {G : SimpleGraph (Fin 8)} {p₀ p₁ q₀ q₁ : Fin 8}
    (hnd : nodupNat ([1, 3, p₀, p₁, 0, 2, q₀, q₁].map Fin.val) = true)
    (hp0 : NoOdd G p₀) (hp1 : NoOdd G p₁) (hq0 : NoEven G q₀) (hq1 : NoEven G q₁) :
    ComplLiftable Gᶜ 4 :=
  compl2_of_nodup8 G (𝓱                 Fin.val (nodup_of_nodupNat hnd))
    (fun h => hp0.1 h.symm) (fun h => hp1.1 h.symm)
    (fun h => hp0.2 h.symm) (fun h => hp1.2 h.symm)
    (fun h => hq0.1 h.symm) (fun h => hq1.1 h.symm)
    (fun h => hq0.2 h.symm) (fun h => hq1.2 h.symm)

lemma noOdd_or_noEven_of_not {G : SimpleGraph (Fin 8)} {r : Fin 8}
    (h : ¬ ((G.Adj r 0 ∨ G.Adj r 2) ∧ (G.Adj r 1 ∨ G.Adj r 3))) :
    NoOdd G r ∨ NoEven G r := by
  by_cases h1 : G.Adj r 1
  · right
    exact ⟨fun h0 => h ⟨Or.inl h0, Or.inl h1⟩, fun h2 => h ⟨Or.inr h2, Or.inl h1⟩⟩
  · by_cases h3 : G.Adj r 3
    · right
      exact ⟨fun h0 => h ⟨Or.inl h0, Or.inr h3⟩, fun h2 => h ⟨Or.inr h2, Or.inr h3⟩⟩
    · exact Or.inl ⟨h1, h3⟩

lemma eight_split_or {A4 A5 A6 A7 B4 B5 B6 B7 : Prop}
    (h4 : A4 ∨ B4) (h5 : A5 ∨ B5) (h6 : A6 ∨ B6) (h7 : A7 ∨ B7)
    (s1 : ¬ (A4 ∧ A5 ∧ B6 ∧ B7)) (s2 : ¬ (A4 ∧ A6 ∧ B5 ∧ B7))
    (s3 : ¬ (A4 ∧ A7 ∧ B5 ∧ B6)) (s4 : ¬ (A6 ∧ A7 ∧ B4 ∧ B5))
    (s5 : ¬ (A5 ∧ A7 ∧ B4 ∧ B6)) (s6 : ¬ (A5 ∧ A6 ∧ B4 ∧ B7)) :
    ((A4 ∧ A5 ∧ A6) ∨ (A4 ∧ A5 ∧ A7) ∨ (A4 ∧ A6 ∧ A7) ∨ (A5 ∧ A6 ∧ A7)) ∨
    ((B4 ∧ B5 ∧ B6) ∨ (B4 ∧ B5 ∧ B7) ∨ (B4 ∧ B6 ∧ B7) ∨ (B5 ∧ B6 ∧ B7)) := by
  rcases h4 with a4 | b4 <;> rcases h5 with a5 | b5 <;>
    rcases h6 with a6 | b6 <;> rcases h7 with a7 | b7
  · exact Or.inl (Or.inl ⟨a4, a5, a6⟩)
  · exact Or.inl (Or.inl ⟨a4, a5, a6⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨a4, a5, a7⟩))
  · exact False.elim (s1 ⟨a4, a5, b6, b7⟩)
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨a4, a6, a7⟩)))
  · exact False.elim (s2 ⟨a4, a6, b5, b7⟩)
  · exact False.elim (s3 ⟨a4, a7, b5, b6⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b5, b6, b7⟩)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨a5, a6, a7⟩)))
  · exact False.elim (s6 ⟨a5, a6, b4, b7⟩)
  · exact False.elim (s5 ⟨a5, a7, b4, b6⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b4, b6, b7⟩)))
  · exact False.elim (s4 ⟨a6, a7, b4, b5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b4, b5, b7⟩))
  · exact Or.inr (Or.inl ⟨b4, b5, b6⟩)
  · exact Or.inr (Or.inl ⟨b4, b5, b6⟩)

lemma c4_std_complLiftable {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    (hno2del : ∀ u v : Fin 8, u ≠ v →
      4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v))
    (hc01 : G.Adj 0 1) (hc12 : G.Adj 1 2) (hc23 : G.Adj 2 3) (hc30 : G.Adj 3 0) :
    ComplLiftable Gᶜ 4 := by
  classical
  by_cases hb4 : (G.Adj 4 0 ∨ G.Adj 4 2) ∧ (G.Adj 4 1 ∨ G.Adj 4 3)
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 7, 5, 6, 4] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_7 h1 h2 hc01 hc12 hc23 hc30 hb4.1 hb4.2
  by_cases hb5 : (G.Adj 5 0 ∨ G.Adj 5 2) ∧ (G.Adj 5 1 ∨ G.Adj 5 3)
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 4, 7, 6, 5] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_7 h1 h2 hc01 hc12 hc23 hc30 hb5.1 hb5.2
  by_cases hb6 : (G.Adj 6 0 ∨ G.Adj 6 2) ∧ (G.Adj 6 1 ∨ G.Adj 6 3)
  · refine relabel8 (permEmb8 [0, 1, 2, 3, 4, 5, 7, 6] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    exact c4_caseB_7 h1 h2 hc01 hc12 hc23 hc30 hb6.1 hb6.2
  by_cases hb7 : (G.Adj 7 0 ∨ G.Adj 7 2) ∧ (G.Adj 7 1 ∨ G.Adj 7 3)
  · exact c4_caseB_7 hnG3 hno2del hc01 hc12 hc23 hc30 hb7.1 hb7.2
  have ha4 := noOdd_or_noEven_of_not hb4
  have ha5 := noOdd_or_noEven_of_not hb5
  have ha6 := noOdd_or_noEven_of_not hb6
  have ha7 := noOdd_or_noEven_of_not hb7
  by_cases s1 : NoOdd G 4 ∧ NoOdd G 5 ∧ NoEven G 6 ∧ NoEven G 7
  · exact compl2_split (by decide) s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
  by_cases s2 : NoOdd G 4 ∧ NoOdd G 6 ∧ NoEven G 5 ∧ NoEven G 7
  · exact compl2_split (by decide) s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
  by_cases s3 : NoOdd G 4 ∧ NoOdd G 7 ∧ NoEven G 5 ∧ NoEven G 6
  · exact compl2_split (by decide) s3.1 s3.2.1 s3.2.2.1 s3.2.2.2
  by_cases s4 : NoOdd G 6 ∧ NoOdd G 7 ∧ NoEven G 4 ∧ NoEven G 5
  · exact compl2_split (by decide) s4.1 s4.2.1 s4.2.2.1 s4.2.2.2
  by_cases s5 : NoOdd G 5 ∧ NoOdd G 7 ∧ NoEven G 4 ∧ NoEven G 6
  · exact compl2_split (by decide) s5.1 s5.2.1 s5.2.2.1 s5.2.2.2
  by_cases s6 : NoOdd G 5 ∧ NoOdd G 6 ∧ NoEven G 4 ∧ NoEven G 7
  · exact compl2_split (by decide) s6.1 s6.2.1 s6.2.2.1 s6.2.2.2
  rcases eight_split_or ha4 ha5 ha6 ha7 s1 s2 s3 s4 s5 s6 with hodd | heven
  · exact c4_caseA_noOdd3 hnG3 hno2del hc01 hc12 hc23 hc30 hodd
  · refine relabel8 (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide)) hnG3 hno2del (fun h1 h2 => ?_)
    have hodd' :
        (NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 4 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 5 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 6) ∨
        (NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 4 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 5 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 7) ∨
        (NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 4 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 6 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 7) ∨
        (NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 5 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 6 ∧
         NoOdd (G.comap (permEmb8 [1, 2, 3, 0, 4, 5, 6, 7] rfl (by decide))) 7) := by
      rcases heven with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact Or.inl ⟨⟨a.2, a.1⟩, ⟨b.2, b.1⟩, ⟨c.2, c.1⟩⟩
      · exact Or.inr (Or.inl ⟨⟨a.2, a.1⟩, ⟨b.2, b.1⟩, ⟨c.2, c.1⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨a.2, a.1⟩, ⟨b.2, b.1⟩, ⟨c.2, c.1⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨a.2, a.1⟩, ⟨b.2, b.1⟩, ⟨c.2, c.1⟩⟩))
    exact c4_caseA_noOdd3 h1 h2 hc12 hc23 hc30 hc01 hodd'

/- ============================================================================
   SECTION 4: Main `n = 8` Lift-Stable Theorem & `OMA.solution` for `H1`
   ============================================================================ -/

theorem sigma_two_compl_eight (G : SimpleGraph (Fin 8))
    (hG2 : HasSavingN G 2) (hnG3 : ¬ HasSavingN G 3) : ComplLiftable Gᶜ 4 := by
  classical
  by_cases h2del : ∃ u v : Fin 8, u ≠ v ∧
      edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v) ≤ 3
  · obtain ⟨u, v, huv, hle⟩ := h2del
    exact complLiftable_of_two_del G (by omega : 8 ≤ 8) huv hle
  · have hno2del : ∀ u v : Fin 8, u ≠ v →
        4 ≤ edgesOn G (((𝒢           : Finset (Fin 8)).erase u).erase v) := by
      intro u v huv
      by_contra hlt
      exact h2del ⟨u, v, huv, by omega⟩
    by_cases hc4 : ∃ a₀ a₁ a₂ a₃ : Fin 8,
        ([a₀, a₁, a₂, a₃] : List (Fin 8)).Nodup ∧
        G.Adj a₀ a₁ ∧ G.Adj a₁ a₂ ∧ G.Adj a₂ a₃ ∧ G.Adj a₃ a₀
    · obtain ⟨a₀, a₁, a₂, a₃, hnd, h01, h12, h23, h30⟩ := hc4
      let f := listGetEmb [a₀, a₁, a₂, a₃] (k := 4) rfl hnd
      obtain ⟨e, hmap, he⟩ := extend_emb_to_bij8 (by omega : 4 ≤ 8) f
      have hnG3' : ¬ HasSavingN (G.comap e) 3 := fun hs3 =>
        hnG3 (hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap e (fun _ => 𝒩               _) hs3))
      have hno2' := edgesOn_erase2_comap_ge e hmap hno2del
      have he0 : e 0 = a₀ := he 0; have he1 : e 1 = a₁ := he 1
      have he2 : e 2 = a₂ := he 2; have he3 : e 3 = a₃ := he 3
      have hc01' : (G.comap e).Adj 0 1 := by change G.Adj (e 0) (e 1); rwa [he0, he1]
      have hc12' : (G.comap e).Adj 1 2 := by change G.Adj (e 1) (e 2); rwa [he1, he2]
      have hc23' : (G.comap e).Adj 2 3 := by change G.Adj (e 2) (e 3); rwa [he2, he3]
      have hc30' : (G.comap e).Adj 3 0 := by change G.Adj (e 3) (e 0); rwa [he3, he0]
      exact complLiftable_compl_of_comap e
        (c4_std_complLiftable hnG3' hno2' hc01' hc12' hc23' hc30')
    · exfalso
      exact no_c4_false hG2 hnG3 hno2del (fun a₀ a₁ a₂ a₃ hnd h01 h12 h23 h30 =>
        hc4 ⟨a₀, a₁, a₂, a₃, hnd, h01, h12, h23, h30⟩)

end OMA.H1Proof

namespace OMA.H2Proof

open SimpleGraph OMA.R_arxiv_1807_06436_R1_H2_R1 OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1

/- ============================================================================
   SECTION A: Lift-Stable Complement Packing & Degree-≤-1 Peeling Lift
   ============================================================================ -/

abbrev IsElemN {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
  ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), 𝒢.map           f = B ∧ w = (k + 3) / 2 ∧
    ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩)

abbrev HasSavingN {n : ℕ} (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, IsElemN K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum

abbrev HasSavingAvoid {n : ℕ} (v : Fin n) (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, v ∉ p.1 ∧ IsElemN K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum

abbrev DenseElemN {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F

abbrev C4ElemN {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  w = 2 ∧ ∃ f : Fin (1 + 3) ↪ Fin n, 𝒢.map           f = B ∧
    ∀ i : Fin (1 + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (1 + 3), 𝓀          _ (𝒬            _)⟩)

abbrev LiftableElemN {n : ℕ} (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
  DenseElemN K B w ∨ C4ElemN K B w

def ComplLiftableN {n : ℕ} (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
    (∀ p ∈ L, LiftableElemN K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum

abbrev edgesOnN {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card

lemma isElemN_of_liftableN {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w : ℕ}
    (h : LiftableElemN K B w) : IsElemN K B w := by
  rcases h with hd | ⟨rfl, f, hB, hadj⟩
  · exact Or.inl hd
  · exact Or.inr ⟨1, f, hB, rfl, hadj⟩

lemma hasSavingN_of_complLiftableN {n : ℕ} {K : SimpleGraph (Fin n)} {s : ℕ}
    (h : ComplLiftableN K s) : HasSavingN K s := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  exact ⟨L, hpw, fun p hp => isElemN_of_liftableN (hall p hp), hsum⟩

lemma liftableElemN_map_of_comap {m n : ℕ} {K : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n)
    {B : Finset (Fin m)} {w : ℕ} (h : LiftableElemN (K.comap f) B w) :
    LiftableElemN K (B.map f) w := by
  classical
  rcases h with ⟨h3, hw, F', hF'c, hF'm⟩ | ⟨rfl, g, rfl, hadj⟩
  · let F : Finset (Sym2 (Fin n)) := F'.image (Sym2.map f)
    have hcard : (B.map f).card = B.card := 𝓒               f
    have hFle : F.card ≤ F'.card := 𝓙                   
    refine Or.inl ⟨by omega, by omega, F, by omega, fun u hu v hv huv hn => ?_⟩
    obtain ⟨i, hi, rfl⟩ := 𝒪.mp              hu
    obtain ⟨j, hj, rfl⟩ := 𝒪.mp              hv
    exact 𝓊.mpr                ⟨s(i, j), hF'm i hi j hj (fun h => huv (congrArg f h)) hn, rfl⟩
  · refine Or.inr ⟨rfl, g.trans f, ?_, fun i => hadj i⟩
    rw [𝔒             ]

lemma complLiftableN_of_two_del {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 8 ≤ n) {u v : Fin n} (huv : u ≠ v)
    (hedges : edgesOnN G (((𝒢           : Finset (Fin n)).erase u).erase v) ≤ n - 5) :
    ComplLiftableN Gᶜ (n - 4) := by
  classical
  set B := ((𝒢           : Finset (Fin n)).erase u).erase v
  have hBcard : B.card = n - 2 := by
    rw [𝒿                        (𝒦.mpr                ⟨huv.symm, 𝒩               v⟩),
        𝒿                        (𝒩               u), 𝓏              ]
    omega
  set P := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let F : Finset (Sym2 (Fin n)) := P.image (fun p => s(p.1, p.2))
  have hFle : F.card ≤ P.card := 𝓙                   
  have hP_le : P.card ≤ n - 5 := hedges
  refine ⟨[(B, n - 4)], 𝓁                       _ _, ?_, by simp⟩
  intro p hp
  rw [𝓋                 ] at hp; subst hp
  dsimp only
  refine Or.inl ⟨by omega, by omega, F, by omega, fun a ha b hb hab hnGc => ?_⟩
  have hadj : G.Adj a b := by
    by_contra hnG
    exact hnGc ((G.compl_adj a b).mpr ⟨hab, hnG⟩)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact 𝓊.mpr                ⟨(a, b), 𝒜.mpr                 ⟨𝒹.mpr                  ⟨ha, hb⟩, hlt, hadj⟩, rfl⟩
  · exact absurd rfl hab
  · rw [Sym2.eq_swap]
    exact 𝓊.mpr                ⟨(b, a), 𝒜.mpr                 ⟨𝒹.mpr                  ⟨hb, ha⟩, hgt, hadj.symm⟩, rfl⟩

lemma denseElemN_compl_insert_of_dense {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {B : Finset (Fin n)} {w : ℕ} {x : Fin n} (hx : x ∉ B)
    (hdeg : (B.filter (G.Adj x)).card ≤ 1) (hd : DenseElemN Gᶜ B w) :
    DenseElemN Gᶜ (insert x B) (w + 1) := by
  classical
  obtain ⟨hB3, hw, F, hFcard, hFmem⟩ := hd
  let E_x : Finset (Sym2 (Fin n)) := (B.filter (G.Adj x)).image (fun b => s(x, b))
  let F' : Finset (Sym2 (Fin n)) := F ∪ E_x
  have hEx_le : E_x.card ≤ 1 := 𝓙.trans                    hdeg
  have hF'_le : F'.card ≤ F.card + 1 := (𝔪                    F E_x).trans (by omega)
  have hins : (insert x B).card = B.card + 1 := 𝓃                            hx
  refine ⟨by omega, by omega, F', by omega, fun u hu v hv huv hnGc => ?_⟩
  have hadjG : G.Adj u v := by
    by_contra hnG
    exact hnGc ((G.compl_adj u v).mpr ⟨huv, hnG⟩)
  rcases 𝒥.mp                 hu with rfl | huB
  · rcases 𝒥.mp                 hv with rfl | hvB
    · exact absurd rfl huv
    · exact 𝓾                      _ (𝓊.mpr                ⟨v, 𝒜.mpr                 ⟨hvB, hadjG⟩, rfl⟩)
  · rcases 𝒥.mp                 hv with rfl | hvB
    · rw [Sym2.eq_swap]
      exact 𝓾                      _ (𝓊.mpr                ⟨u, 𝒜.mpr                 ⟨huB, hadjG.symm⟩, rfl⟩)
    · exact 𝔟                     _ (hFmem u huB v hvB huv hnGc)

lemma denseElemN_compl_insert_of_c4_deg_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {B : Finset (Fin n)} {w : ℕ} {x : Fin n} (hx : x ∉ B)
    (hdeg0 : (B.filter (G.Adj x)).card = 0) (hc4 : C4ElemN Gᶜ B w) :
    DenseElemN Gᶜ (insert x B) (w + 1) := by
  classical
  obtain ⟨rfl, f, hB, hadj⟩ := hc4
  have hBcard : B.card = 4 := by rw [← hB, 𝓒              , 𝓏              ]
  have hins : (insert x B).card = 5 := by rw [𝓃                            hx, hBcard]
  have hx_no : ∀ b ∈ B, ¬ G.Adj x b := by
    intro b hb hxb
    have hpos : 0 < (B.filter (G.Adj x)).card := 𝒸.mpr               ⟨b, 𝒜.mpr                 ⟨hb, hxb⟩⟩
    omega
  let F : Finset (Sym2 (Fin n)) := {s(f 0, f 2), s(f 1, f 3)}
  have hFle : F.card ≤ 2 := (𝓗                     _ _).trans (by simp)
  refine ⟨by omega, by omega, F, by omega, fun u hu v hv huv hnGc => ?_⟩
  have hadjG : G.Adj u v := by
    by_contra hnG
    exact hnGc ((G.compl_adj u v).mpr ⟨huv, hnG⟩)
  rcases 𝒥.mp                 hu with rfl | huB
  · rcases 𝒥.mp                 hv with rfl | hvB
    · exact absurd rfl huv
    · exact absurd hadjG (hx_no v hvB)
  · rcases 𝒥.mp                 hv with rfl | hvB
    · exact absurd hadjG.symm (hx_no u huB)
    · rw [← hB] at huB hvB
      obtain ⟨i, _, rfl⟩ := 𝒪.mp              huB
      obtain ⟨j, _, rfl⟩ := 𝒪.mp              hvB
      have hij : i ≠ j := fun h => huv (congrArg f h)
      have ha01 : Gᶜ.Adj (f 0) (f 1) := by simpa using hadj 0
      have ha12 : Gᶜ.Adj (f 1) (f 2) := by simpa using hadj 1
      have ha23 : Gᶜ.Adj (f 2) (f 3) := by simpa using hadj 2
      have ha30 : Gᶜ.Adj (f 3) (f 0) := by simpa using hadj 3
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact absurd ha01 hnGc
      · simp [F]
      · exact absurd ha30.symm hnGc
      · exact absurd ha01.symm hnGc
      · exact absurd rfl hij
      · exact absurd ha12 hnGc
      · simp [F]
      · simp [F, Sym2.eq_swap]
      · exact absurd ha12.symm hnGc
      · exact absurd rfl hij
      · exact absurd ha23 hnGc
      · exact absurd ha30 hnGc
      · simp [F, Sym2.eq_swap]
      · exact absurd ha23.symm hnGc
      · exact absurd rfl hij

lemma complLiftableN_replace_insert {n : ℕ} {K : SimpleGraph (Fin n)} {x : Fin n}
    {L : List (Finset (Fin n) × ℕ)}
    (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1))
    (hall : ∀ p ∈ L, x ∉ p.1 ∧ LiftableElemN K p.1 p.2)
    {p₀ : Finset (Fin n) × ℕ} (hp₀ : p₀ ∈ L)
    (hins : LiftableElemN K (insert x p₀.1) (p₀.2 + 1)) :
    ComplLiftableN K ((L.map Prod.snd).sum + 1) := by
  classical
  obtain ⟨L₁, L₂, rfl⟩ := 𝔷                  hp₀
  rw [𝔉                   , 𝓎                 ] at hpw
  obtain ⟨hpw₁, ⟨hd_p₀, hpw₂⟩, hcross⟩ := hpw
  refine ⟨L₁ ++ (insert x p₀.1, p₀.2 + 1) :: L₂, ?_, ?_, ?_⟩
  · rw [𝔉                   , 𝓎                 ]
    refine ⟨hpw₁, ⟨?_, hpw₂⟩, ?_⟩
    · intro q hq
      exact 𝔩.mpr                          
        ⟨(hall q (𝔄                     _ (𝓉                    _ hq))).1, hd_p₀ q hq⟩
    · intro a ha b hb
      rcases 𝓂.mp             hb with rfl | hb₂
      · exact 𝔨.mpr                           
          ⟨(hall a (𝔊                    _ ha)).1, hcross a ha p₀ 𝒻                 ⟩
      · exact hcross a ha b (𝓉                    _ hb₂)
  · intro q hq
    rcases 𝔳.mp               hq with hq₁ | hq_rest
    · exact (hall q (𝔊                    _ hq₁)).2
    · rcases 𝓂.mp             hq_rest with rfl | hq₂
      · exact hins
      · exact (hall q (𝔄                     _ (𝓉                    _ hq₂))).2
  · simp only [𝔴              , 𝓪            , 𝔯              , 𝓴            ]
    omega

lemma complLiftableN_lift_of_deg_le_one {m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    {x : Fin (m + 1)} (hdeg : (𝒢.filter           (G.Adj x)).card ≤ 1)
    {s : ℕ} (hs4 : 4 ≤ s)
    (hsub : ComplLiftableN (G.comap (Fin.succAboveEmb x))ᶜ s) :
    ComplLiftableN Gᶜ (s + 1) := by
  classical
  let f : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb x
  have hcompl : (G.comap f)ᶜ = Gᶜ.comap f := comap_compl_eq G f
  rw [hcompl] at hsub
  obtain ⟨L₀, hpw₀, hall₀, hsum₀⟩ := hsub
  let L : List (Finset (Fin (m + 1)) × ℕ) := L₀.map (fun p => (p.1.map f, p.2))
  have hpw : L.Pairwise (fun a b => Disjoint a.1 b.1) := by
    rw [𝓷                ]
    refine hpw₀.imp ?_
    intro a b hd
    exact (𝓲                   f).mpr hd
  have hall : ∀ p ∈ L, x ∉ p.1 ∧ LiftableElemN Gᶜ p.1 p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := 𝓭.mp            hp
    refine ⟨?_, liftableElemN_map_of_comap f (hall₀ q hq)⟩
    intro hx
    obtain ⟨i, _, heq⟩ := 𝒪.mp              hx
    exact Fin.succAbove_ne x i heq
  have hsum : (L.map Prod.snd).sum = (L₀.map Prod.snd).sum := by
    dsimp [L]; rw [𝔂           ]; rfl
  have hs_le : s ≤ (L.map Prod.snd).sum := by omega
  by_cases h_ex_dense : ∃ p ∈ L, DenseElemN Gᶜ p.1 p.2
  · obtain ⟨p₀, hp₀, hdp₀⟩ := h_ex_dense
    have hpdeg : (p₀.1.filter (G.Adj x)).card ≤ 1 :=
      (𝒴                   (𝓧                           _ (𝓨                  _))).trans hdeg
    have hins := denseElemN_compl_insert_of_dense G (hall p₀ hp₀).1 hpdeg hdp₀
    obtain ⟨L', hpw', hall', hsum'⟩ := complLiftableN_replace_insert hpw hall hp₀ (Or.inl hins)
    exact ⟨L', hpw', hall', by omega⟩
  · have hall_c4 : ∀ p ∈ L, C4ElemN Gᶜ p.1 p.2 := by
      intro p hp
      rcases (hall p hp).2 with hd | hc4
      · exact False.elim (h_ex_dense ⟨p, hp, hd⟩)
      · exact hc4
    rcases L with _ | ⟨p₁, _ | ⟨p₂, L_rest⟩⟩
    · simp at hs_le; omega
    · have hw1 : p₁.2 = 2 := (hall_c4 p₁ 𝒻                 ).1
      simp [hw1] at hs_le; omega
    · have hp₁_mem : p₁ ∈ p₁ :: p₂ :: L_rest := 𝒻                 
      have hp₂_mem : p₂ ∈ p₁ :: p₂ :: L_rest := 𝓉                    _ 𝒻                 
      have hd12 : Disjoint p₁.1 p₂.1 := (𝓎.mp                  hpw).1 p₂ 𝒻                 
      have hd_filt : Disjoint (p₁.1.filter (G.Adj x)) (p₂.1.filter (G.Adj x)) :=
        Disjoint.mono (𝓓                    _ _) (𝓓                    _ _) hd12
      have hunion_sub : p₁.1.filter (G.Adj x) ∪ p₂.1.filter (G.Adj x) ⊆ 𝒢.filter           (G.Adj x) :=
        𝔙                   (𝓧                           _ (𝓨                  _))
          (𝓧                           _ (𝓨                  _))
      have hcard12 : (p₁.1.filter (G.Adj x)).card + (p₂.1.filter (G.Adj x)).card ≤ 1 := by
        rw [← 𝓈                             hd_filt]
        exact (𝒴                   hunion_sub).trans hdeg
      by_cases hd1 : (p₁.1.filter (G.Adj x)).card = 0
      · have hins := denseElemN_compl_insert_of_c4_deg_zero G (hall p₁ hp₁_mem).1 hd1 (hall_c4 p₁ hp₁_mem)
        obtain ⟨L', hpw', hall', hsum'⟩ := complLiftableN_replace_insert hpw hall hp₁_mem (Or.inl hins)
        exact ⟨L', hpw', hall', by omega⟩
      · have hd2 : (p₂.1.filter (G.Adj x)).card = 0 := by omega
        have hins := denseElemN_compl_insert_of_c4_deg_zero G (hall p₂ hp₂_mem).1 hd2 (hall_c4 p₂ hp₂_mem)
        obtain ⟨L', hpw', hall', hsum'⟩ := complLiftableN_replace_insert hpw hall hp₂_mem (Or.inl hins)
        exact ⟨L', hpw', hall', by omega⟩

/- ============================================================================
   SECTION B: Tree, Forest-2-Component, Path-Spanning & Cycle-Closing Lemmas
   ============================================================================ -/

abbrev AcyclicOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∈ S) →
    ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩))

lemma nonred_of_deg_two_nbr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v₀ a : Fin n} (hnv₀ : ¬ HasSavingAvoid v₀ G 2)
    (hdeg2 : (𝒢.filter           (G.Adj v₀)).card = 2) (hadj : G.Adj v₀ a) :
    ¬ HasSavingAvoid a G 2 := by
  classical
  intro ha2
  have ha2_on := hasSavingOn_erase_iff_avoid.mpr ha2
  have hdeg_er : (((𝒢           : Finset (Fin n)).erase a).filter (G.Adj v₀)).card ≤ 1 := by
    have ha_mem : a ∈ 𝒢.filter           (G.Adj v₀) := 𝒜.mpr                 ⟨𝒩               a, hadj⟩
    have heq : ((𝒢           : Finset (Fin n)).erase a).filter (G.Adj v₀) =
        (𝒢.filter           (G.Adj v₀)).erase a := by
      ext y
      simp only [𝒜                , 𝒦               , 𝒩              , true_and, and_true]
    rw [heq, 𝒿                        ha_mem, hdeg2]
  have hdel := hasSavingOn_erase_of_deg_le_one G hdeg_er ha2_on
  have hsub : ((𝒢           : Finset (Fin n)).erase a).erase v₀ ⊆
      (𝒢           : Finset (Fin n)).erase v₀ := by
    intro y hy
    exact 𝒦.mpr                ⟨(𝒦.mp                hy).1, 𝒩               y⟩
  exact hnv₀ (hasSavingOn_erase_iff_avoid.mp (hasSavingOn_mono hsub hdel))

lemma close_path_to_cycle_emb {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (hℓ2 : 2 ≤ ℓ)
    {S : Finset (Fin n)} {v₀ : Fin n} (hv₀ : v₀ ∉ S)
    (p : Fin (ℓ + 1) ↪ Fin n) (hpS : ∀ i, p i ∈ S)
    (hpAdj : ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ))
    (h0 : G.Adj v₀ (p ⟨0, 𝒬            _⟩)) (hlast : G.Adj v₀ (p (Fin.last ℓ))) :
    ∃ cyc : Fin ((ℓ - 1) + 3) ↪ Fin n,
      (∀ i, cyc i ∈ insert v₀ S) ∧
      ∀ i : Fin ((ℓ - 1) + 3),
        G.Adj (cyc i) (cyc ⟨(i.1 + 1) % ((ℓ - 1) + 3), 𝓀          _ (𝒬            _)⟩) := by
  classical
  set k := ℓ - 1
  let fn : Fin (k + 3) → Fin n := fun i => if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else v₀
  have hfn_inj : 𝓆                  fn := by
    intro i₁ i₂ heq
    dsimp only [fn] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (Fin.mk.inj (p.injective heq))
    · exfalso; exact hv₀ (heq ▸ hpS _)
    · exfalso; exact hv₀ (heq.symm ▸ hpS _)
    · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)
  refine ⟨⟨fn, hfn_inj⟩, fun i => ?_, fun i => ?_⟩
  · change fn i ∈ insert v₀ S
    dsimp only [fn]
    split_ifs with hi
    · exact 𝒲                        (hpS _)
    · exact 𝒵                      _ _
  · change G.Adj (fn i) (fn ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩)
    by_cases hi1 : i.1 < ℓ
    · have ha1 : i.1 < ℓ + 1 := by omega
      have ha2 : i.1 + 1 < ℓ + 1 := by omega
      have hmod : (i.1 + 1) % (k + 3) = i.1 + 1 := 𝓍                (by omega)
      have hc1 : fn i = p ⟨i.1, ha1⟩ := dif_pos ha1
      have hc2 : fn ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩ = p ⟨i.1 + 1, ha2⟩ := by
        have hidx : (⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩ : Fin (k + 3)) =
            ⟨i.1 + 1, by omega⟩ := Fin.ext hmod
        rw [hidx]; exact dif_pos ha2
      rw [hc1, hc2]; exact hpAdj ⟨i.1, hi1⟩
    · by_cases hi2 : i.1 = ℓ
      · have ha1 : i.1 < ℓ + 1 := by omega
        have hmod : (i.1 + 1) % (k + 3) = ℓ + 1 := by rw [hi2]; exact 𝓍                (by omega)
        have hc1 : fn i = p (Fin.last ℓ) := (dif_pos ha1).trans (congrArg p (Fin.ext hi2))
        have hc2 : fn ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩ = v₀ :=
          dif_neg (by change ¬ ((i.1 + 1) % (k + 3) < ℓ + 1); omega)
        rw [hc1, hc2]; exact hlast.symm
      · have ha1 : ¬ (i.1 < ℓ + 1) := by have := i.2; omega
        have hmod : (i.1 + 1) % (k + 3) = 0 := by
          have : i.1 + 1 = k + 3 := by have := i.2; omega
          rw [this, 𝓮           ]
        have hc1 : fn i = v₀ := dif_neg ha1
        have hc2 : fn ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩ = p ⟨0, 𝒬            _⟩ := by
          have hidx : (⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩ : Fin (k + 3)) =
              ⟨0, 𝒬            _⟩ := Fin.ext hmod
          rw [hidx]; exact dif_pos (show (⟨0, 𝒬            _⟩ : Fin (k + 3)).1 < ℓ + 1 from 𝒬            _)
        rw [hc1, hc2]; exact h0

lemma saving3_of_cycle_ge_six {n k : ℕ} (G : SimpleGraph (Fin n)) (hk3 : 3 ≤ k)
    (cyc : Fin (k + 3) ↪ Fin n)
    (hadj : ∀ i : Fin (k + 3), G.Adj (cyc i) (cyc ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩)) :
    HasSavingN G 3 :=
  hasSaving_le_of_le (by omega : 3 ≤ (k + 3) / 2) (cycle_saving_single G k cyc hadj)

lemma saving3_of_tri_and_cycle_ge_four {n k : ℕ} (G : SimpleGraph (Fin n)) (hk1 : 1 ≤ k)
    {t₀ t₁ t₂ : Fin n} (ht01 : G.Adj t₀ t₁) (ht12 : G.Adj t₁ t₂) (ht20 : G.Adj t₂ t₀)
    (cyc : Fin (k + 3) ↪ Fin n)
    (hadj : ∀ i : Fin (k + 3), G.Adj (cyc i) (cyc ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩))
    (hdisj : ∀ i : Fin (k + 3), cyc i ∉ ({t₀, t₁, t₂} : Finset (Fin n))) :
    HasSavingN G 3 := by
  classical
  obtain ⟨ft, hmt, _, hadjt⟩ := exists_tri_emb G ht01 ht12 ht20
  refine ⟨[(𝒢.map           ft, 1), (𝒢.map           cyc, (k + 3) / 2)], ?_, ?_, by simp; omega⟩
  · rw [𝓎                 ]
    refine ⟨fun p hp => ?_, 𝓁                       _ _⟩
    rw [𝓋                 ] at hp; subst hp
    dsimp; rw [hmt, 𝔧                    ]
    intro z hz ht
    obtain ⟨i, _, rfl⟩ := 𝒪.mp              hz
    exact hdisj i ht
  · intro p hp
    simp only [𝓂            , 𝓅               , or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr ⟨0, ft, rfl, rfl, hadjt⟩
    · exact Or.inr ⟨k, cyc, rfl, rfl, hadj⟩

lemma two_paths_via_v0_c0_saving3 {n ℓ₁ ℓ₂ : ℕ} (G : SimpleGraph (Fin n))
    (hlen : 2 ≤ ℓ₁ + ℓ₂)
    {A₁ A₂ : Finset (Fin n)} (hdA : Disjoint A₁ A₂)
    {v₀ c₀ : Fin n} (hvc : v₀ ≠ c₀)
    (hvA1 : v₀ ∉ A₁) (hvA2 : v₀ ∉ A₂) (hcA1 : c₀ ∉ A₁) (hcA2 : c₀ ∉ A₂)
    (p₁ : Fin (ℓ₁ + 1) ↪ Fin n) (hp1A : ∀ i, p₁ i ∈ A₁)
    (hp1Adj : ∀ i : Fin ℓ₁, G.Adj (p₁ i.castSucc) (p₁ i.succ))
    (p₂ : Fin (ℓ₂ + 1) ↪ Fin n) (hp2A : ∀ j, p₂ j ∈ A₂)
    (hp2Adj : ∀ j : Fin ℓ₂, G.Adj (p₂ j.castSucc) (p₂ j.succ))
    (hv_p1 : G.Adj v₀ (p₁ ⟨0, 𝒬            _⟩))
    (hp1_c : G.Adj (p₁ (Fin.last ℓ₁)) c₀)
    (hc_p2 : G.Adj c₀ (p₂ ⟨0, 𝒬            _⟩))
    (hp2_v : G.Adj (p₂ (Fin.last ℓ₂)) v₀) :
    HasSavingN G 3 := by
  classical
  set k := ℓ₁ + ℓ₂ + 1
  have hk3 : 3 ≤ k := by omega
  let fn : Fin (k + 3) → Fin n := fun i =>
    if i.1 = 0 then v₀
    else if h1 : i.1 < ℓ₁ + 2 then p₁ ⟨i.1 - 1, by omega⟩
    else if i.1 = ℓ₁ + 2 then c₀
    else p₂ ⟨i.1 - (ℓ₁ + 3), by have := i.2; omega⟩
  have hfn_0 : ∀ i : Fin (k + 3), i.1 = 0 → fn i = v₀ := fun i h => if_pos h
  have hfn_p1 : ∀ (i : Fin (k + 3)) (h0 : i.1 ≠ 0) (h1 : i.1 < ℓ₁ + 2),
      fn i = p₁ ⟨i.1 - 1, by omega⟩ := by
    intro i h0 h1; dsimp only [fn]; rw [if_neg h0, dif_pos h1]
  have hfn_c0 : ∀ (i : Fin (k + 3)), i.1 = ℓ₁ + 2 → fn i = c₀ := by
    intro i hc; dsimp only [fn]; rw [if_neg (by omega), dif_neg (by omega), if_pos hc]
  have hfn_p2 : ∀ (i : Fin (k + 3)) (hge : ℓ₁ + 3 ≤ i.1),
      fn i = p₂ ⟨i.1 - (ℓ₁ + 3), by have := i.2; omega⟩ := by
    intro i hge; dsimp only [fn]; rw [if_neg (by omega), dif_neg (by omega), if_neg (by omega)]
  have hfn_inj : 𝓆                  fn := by
    intro i j hij
    dsimp only [fn] at hij
    split_ifs at hij
    · exact Fin.ext (by omega)
    · exfalso; exact hvA1 (hij ▸ hp1A _)
    · exact absurd hij hvc
    · exfalso; exact hvA2 (hij ▸ hp2A _)
    · exfalso; exact hvA1 (hij.symm ▸ hp1A _)
    · have := Fin.mk.inj (p₁.injective hij); exact Fin.ext (by omega)
    · exfalso; exact hcA1 (hij.symm ▸ hp1A _)
    · exfalso; exact 𝒳.mp                    hdA (hp1A _) (hij ▸ hp2A _)
    · exact absurd hij.symm hvc
    · exfalso; exact hcA1 (hij ▸ hp1A _)
    · exact Fin.ext (by omega)
    · exfalso; exact hcA2 (hij ▸ hp2A _)
    · exfalso; exact hvA2 (hij.symm ▸ hp2A _)
    · exfalso; exact 𝒳.mp                    hdA (hij ▸ hp1A _) (hp2A _)
    · exfalso; exact hcA2 (hij.symm ▸ hp2A _)
    · have := Fin.mk.inj (p₂.injective hij); have := i.2; have := j.2; exact Fin.ext (by omega)
  refine saving3_of_cycle_ge_six G hk3 ⟨fn, hfn_inj⟩ (fun i => ?_)
  let nxt : Fin (k + 3) := ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩
  change G.Adj (fn i) (fn nxt)
  have hi_bound := i.2
  by_cases c0 : i.1 = 0
  · have hn : nxt.1 = 1 := by dsimp [nxt]; rw [c0]; exact 𝓍                (by omega)
    rw [hfn_0 i c0, hfn_p1 nxt (by omega) (by omega)]
    have hidx : (⟨nxt.1 - 1, by omega⟩ : Fin (ℓ₁ + 1)) = ⟨0, 𝒬            _⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hv_p1
  · by_cases c1 : i.1 < ℓ₁ + 1
    · have hn : nxt.1 = i.1 + 1 := by dsimp [nxt]; exact 𝓍                (by omega)
      rw [hfn_p1 i c0 (by omega), hfn_p1 nxt (by omega) (by omega)]
      let idx : Fin ℓ₁ := ⟨i.1 - 1, by omega⟩
      have h1 : (⟨i.1 - 1, by omega⟩ : Fin (ℓ₁ + 1)) = idx.castSucc := Fin.ext rfl
      have h2 : (⟨nxt.1 - 1, by omega⟩ : Fin (ℓ₁ + 1)) = idx.succ := Fin.ext (by simp [idx]; omega)
      rw [h1, h2]; exact hp1Adj idx
    · by_cases c2 : i.1 = ℓ₁ + 1
      · have hn : nxt.1 = ℓ₁ + 2 := by dsimp [nxt]; rw [c2]; exact 𝓍                (by omega)
        rw [hfn_p1 i c0 (by omega), hfn_c0 nxt hn]
        have hidx : (⟨i.1 - 1, by omega⟩ : Fin (ℓ₁ + 1)) = Fin.last ℓ₁ := Fin.ext (by simp [c2])
        rw [hidx]; exact hp1_c
      · by_cases c3 : i.1 = ℓ₁ + 2
        · have hn : nxt.1 = ℓ₁ + 3 := by dsimp [nxt]; rw [c3]; exact 𝓍                (by omega)
          rw [hfn_c0 i c3, hfn_p2 nxt (by omega)]
          have hidx : (⟨nxt.1 - (ℓ₁ + 3), by omega⟩ : Fin (ℓ₂ + 1)) = ⟨0, 𝒬            _⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hc_p2
        · by_cases c4 : i.1 < ℓ₁ + ℓ₂ + 3
          · have hn : nxt.1 = i.1 + 1 := by dsimp [nxt]; exact 𝓍                (by omega)
            rw [hfn_p2 i (by omega), hfn_p2 nxt (by omega)]
            let idx : Fin ℓ₂ := ⟨i.1 - (ℓ₁ + 3), by omega⟩
            have h1 : (⟨i.1 - (ℓ₁ + 3), by omega⟩ : Fin (ℓ₂ + 1)) = idx.castSucc := Fin.ext rfl
            have h2 : (⟨nxt.1 - (ℓ₁ + 3), by omega⟩ : Fin (ℓ₂ + 1)) = idx.succ := Fin.ext (by simp [idx]; omega)
            rw [h1, h2]; exact hp2Adj idx
          · have hi_end : i.1 = ℓ₁ + ℓ₂ + 3 := by omega
            have hn : nxt.1 = 0 := by
              dsimp [nxt]; have : i.1 + 1 = k + 3 := by omega
              rw [this, 𝓮           ]
            rw [hfn_p2 i (by omega), hfn_0 nxt hn]
            have hidx : (⟨i.1 - (ℓ₁ + 3), by omega⟩ : Fin (ℓ₂ + 1)) = Fin.last ℓ₂ :=
              Fin.ext (by simp [hi_end])
            rw [hidx]; exact hp2_v

lemma path_spans_of_deg_le_two {n ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C : Finset (Fin n)} (hacyc : AcyclicOn G C) (hedges : edgesOnN G C = C.card - 1)
    (hd_le2 : ∀ z ∈ C, (C.filter (G.Adj z)).card ≤ 2)
    (p : Fin (ℓ + 1) ↪ Fin n) (hℓ1 : 1 ≤ ℓ) (hpC : ∀ i, p i ∈ C)
    (hpAdj : ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ))
    (hd0 : (C.filter (G.Adj (p ⟨0, 𝒬            _⟩))).card ≤ 1)
    (hdl : (C.filter (G.Adj (p (Fin.last ℓ)))).card ≤ 1) :
    𝒢.map           p = C := by
  classical
  set P := 𝒢.map           p
  have hPC : P ⊆ C := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := 𝒪.mp              hz
    exact hpC i
  have hno_cross : ∀ i : Fin (ℓ + 1), ∀ z ∈ C, G.Adj (p i) z → z ∈ P := by
    intro i z hzC hadj
    have hz_flt : z ∈ C.filter (G.Adj (p i)) := 𝒜.mpr                 ⟨hzC, hadj⟩
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, 𝒬            _⟩ := Fin.ext hi0
      rw [hi_eq] at hz_flt
      have hp1_adj : G.Adj (p ⟨0, 𝒬            _⟩) (p ⟨1, by omega⟩) := hpAdj ⟨0, by omega⟩
      have hp1_flt : p ⟨1, by omega⟩ ∈ C.filter (G.Adj (p ⟨0, 𝒬            _⟩)) :=
        𝒜.mpr                 ⟨hpC _, hp1_adj⟩
      have hzeq : z = p ⟨1, by omega⟩ := 𝓜.mp                  hd0 z hz_flt _ hp1_flt
      rw [hzeq]; exact 𝒯                     p (𝒩               _)
    · by_cases hil : i.1 = ℓ
      · have hi_eq : i = Fin.last ℓ := Fin.ext hil
        rw [hi_eq] at hz_flt
        have hprev_adj : G.Adj (p ⟨ℓ - 1, by omega⟩) (p (Fin.last ℓ)) := by
          have h := hpAdj ⟨ℓ - 1, by omega⟩
          have hs : (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ = Fin.last ℓ := Fin.ext (by simp; omega)
          rwa [hs] at h
        have hprev_flt : p ⟨ℓ - 1, by omega⟩ ∈ C.filter (G.Adj (p (Fin.last ℓ))) :=
          𝒜.mpr                 ⟨hpC _, hprev_adj.symm⟩
        have hzeq : z = p ⟨ℓ - 1, by omega⟩ := 𝓜.mp                  hdl z hz_flt _ hprev_flt
        rw [hzeq]; exact 𝒯                     p (𝒩               _)
      · have hilt : i.1 < ℓ := by have := i.2; omega
        let iprev : Fin (ℓ + 1) := ⟨i.1 - 1, by omega⟩
        let inext : Fin (ℓ + 1) := ⟨i.1 + 1, by omega⟩
        have hne_pn : iprev ≠ inext := fun h => by have := Fin.mk.inj h; omega
        have hval_ne : p iprev ≠ p inext := fun h => hne_pn (p.injective h)
        have hadj_prev : G.Adj (p i) (p iprev) := by
          have h := hpAdj ⟨i.1 - 1, by omega⟩
          have hs : (⟨i.1 - 1, by omega⟩ : Fin ℓ).succ = i := Fin.ext (by simp; omega)
          rw [hs] at h; exact h.symm
        have hadj_next : G.Adj (p i) (p inext) := hpAdj ⟨i.1, hilt⟩
        have hpair_sub : ({p iprev, p inext} : Finset (Fin n)) ⊆ C.filter (G.Adj (p i)) := by
          intro w hw
          simp only [𝒥                , 𝒞                   ] at hw
          rcases hw with rfl | rfl
          · exact 𝒜.mpr                 ⟨hpC _, hadj_prev⟩
          · exact 𝒜.mpr                 ⟨hpC _, hadj_next⟩
        have hpair_eq : ({p iprev, p inext} : Finset (Fin n)) = C.filter (G.Adj (p i)) := by
          apply 𝒾                              hpair_sub
          rw [𝒷                hval_ne]
          exact hd_le2 (p i) (hpC i)
        rw [← hpair_eq] at hz_flt
        simp only [𝒥                , 𝒞                   ] at hz_flt
        rcases hz_flt with rfl | rfl <;> exact 𝒯                     p (𝒩               _)
  apply 𝓖                      hPC
  intro z hzC
  by_contra hznP
  have hp0ne : p ⟨0, 𝒬            _⟩ ≠ z := fun h => hznP (h ▸ 𝒯                     p (𝒩               _))
  obtain ⟨m, q, _, hqC, hq0, hqlast, hqAdj⟩ :=
    exists_path_of_edges_eq_pred G C hacyc hedges (hpC ⟨0, 𝒬            _⟩) hzC hp0ne
  have hall_in_P : ∀ t : ℕ, (ht : t < m + 1) → q ⟨t, ht⟩ ∈ P := by
    intro t
    induction t with
    | zero =>
      intro ht
      have h0 : q ⟨0, ht⟩ = p ⟨0, 𝒬            _⟩ := hq0
      rw [h0]; exact 𝒯                     p (𝒩               _)
    | succ t' iht =>
      intro ht
      obtain ⟨idx, _, hidx_eq⟩ := 𝒪.mp              (iht (by omega))
      have hadj := hqAdj ⟨t', by omega⟩
      change G.Adj (q ⟨t', _⟩) (q ⟨t' + 1, ht⟩) at hadj
      rw [← hidx_eq] at hadj
      exact hno_cross idx (q ⟨t' + 1, ht⟩) (hqC _) hadj
  have hlast_P := hall_in_P m (𝓫                m)
  change q (Fin.last m) ∈ P at hlast_P
  rw [hqlast] at hlast_P
  exact hznP hlast_P

lemma tree_ext_deg_le_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C : Finset (Fin n)} (hacyc : AcyclicOn G C) (hedges : edgesOnN G C = C.card - 1)
    {x : Fin n} (hxC : x ∉ C)
    (hno_c4 : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), 1 ≤ k →
      (∀ i, f i ∈ insert x C) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩))) :
    (∀ y₁ ∈ C, ∀ y₂ ∈ C, y₁ ≠ y₂ → G.Adj x y₁ → G.Adj x y₂ → G.Adj y₁ y₂) ∧
    (C.filter (G.Adj x)).card ≤ 2 := by
  classical
  have hclique : ∀ y₁ ∈ C, ∀ y₂ ∈ C, y₁ ≠ y₂ → G.Adj x y₁ → G.Adj x y₂ → G.Adj y₁ y₂ := by
    intro y₁ hy1 y₂ hy2 hy12 hx1 hx2
    by_contra hny12
    obtain ⟨ℓ, p, hℓ1, hpC, hp0, hplast, hpAdj⟩ :=
      exists_path_of_edges_eq_pred G C hacyc hedges hy1 hy2 hy12
    have hℓ2 : 2 ≤ ℓ := by
      by_contra hlt2
      have hℓ_eq : ℓ = 1 := by omega
      subst hℓ_eq
      have hadj01 := hpAdj ⟨0, by omega⟩
      have h0 : p ⟨0, by omega⟩ = y₁ := hp0
      have h1 : p ⟨1, by omega⟩ = y₂ := hplast
      exact hny12 (h0 ▸ h1 ▸ hadj01)
    obtain ⟨cyc, hcyc_mem, hcyc_adj⟩ :=
      close_path_to_cycle_emb G hℓ2 hxC p hpC hpAdj (hp0.symm ▸ hx1) (hplast.symm ▸ hx2)
    exact hno_c4 (ℓ - 1) cyc (by omega) hcyc_mem hcyc_adj
  refine ⟨hclique, ?_⟩
  by_contra hgt2
  have hge3 : 3 ≤ (C.filter (G.Adj x)).card := by omega
  obtain ⟨T, hTsub, hT3⟩ := 𝓺                            hge3
  obtain ⟨z₁, z₂, z₃, hz12, hz13, hz23, rfl⟩ := 𝔃.mp                    hT3
  have m1 := 𝒜.mp                 (hTsub (show z₁ ∈ {z₁, z₂, z₃} by simp))
  have m2 := 𝒜.mp                 (hTsub (show z₂ ∈ {z₁, z₂, z₃} by simp))
  have m3 := 𝒜.mp                 (hTsub (show z₃ ∈ {z₁, z₂, z₃} by simp))
  have a12 := hclique z₁ m1.1 z₂ m2.1 hz12 m1.2 m2.2
  have a23 := hclique z₂ m2.1 z₃ m3.1 hz23 m2.2 m3.2
  have a31 := hclique z₃ m3.1 z₁ m1.1 hz13.symm m3.2 m1.2
  obtain ⟨ft, _, hft_mem, hft_adj⟩ := exists_tri_emb G a12 a23 a31
  refine hacyc 0 ft (fun i => ?_) hft_adj
  have hi := hft_mem i
  simp only [𝒥                , 𝒞                   ] at hi
  rcases hi with rfl | rfl | rfl
  · exact m1.1
  · exact m2.1
  · exact m3.1

lemma connected_edges_ge_pred {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Finset (Fin n)) {b₀ : Fin n} (hb₀ : b₀ ∈ R)
    (hreach : ∀ z ∈ R, ∃ (ℓ : ℕ) (p : Fin (ℓ + 1) ↪ Fin n),
      (∀ i, p i ∈ R) ∧ p ⟨0, 𝒬            _⟩ = b₀ ∧ p (Fin.last ℓ) = z ∧
      ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ)) :
    R.card - 1 ≤ edgesOnN G R := by
  classical
  suffices hstep : ∀ k : ℕ, 1 ≤ k → k ≤ R.card →
      ∃ T : Finset (Fin n), T ⊆ R ∧ b₀ ∈ T ∧ T.card = k ∧ k - 1 ≤ edgesOnN G T by
    obtain ⟨T, hTR, _, hTcard, hTe⟩ := hstep R.card (𝒸.mpr               ⟨b₀, hb₀⟩) (le_refl _)
    have hTeq : T = R := 𝒾                              hTR (by omega)
    rwa [hTeq] at hTe
  intro k hk1
  induction k with
  | zero => omega
  | succ k' ih =>
    intro hk_le
    by_cases hk'0 : k' = 0
    · subst hk'0
      exact ⟨{b₀}, 𝓇.mpr                           hb₀, 𝓌                         _, by simp, by simp⟩
    · obtain ⟨T, hTR, hbT, hTcard, hTe⟩ := ih (by omega) (by omega)
      have hdiff_pos : 0 < (R \ T).card := by
        have h1 := 𝓢                                R T
        rw [𝔀.mpr                     hTR] at h1
        omega
      obtain ⟨z, hzRT⟩ := 𝒸.mp               hdiff_pos
      obtain ⟨hzR, hznT⟩ := 𝒰.mp                hzRT
      obtain ⟨ℓ, p, hpR, hp0, hplast, hpAdj⟩ := hreach z hzR
      have hex_step : ∃ i : Fin ℓ, p i.castSucc ∈ T ∧ p i.succ ∉ T := by
        by_contra hall_in
        push Not at hall_in
        have hallT : ∀ t : ℕ, (ht : t < ℓ + 1) → p ⟨t, ht⟩ ∈ T := by
          intro t
          induction t with
          | zero => intro ht; change p ⟨0, 𝒬            _⟩ ∈ T; rwa [hp0]
          | succ t' iht => intro ht; exact hall_in ⟨t', by omega⟩ (iht (by omega))
        have hlastT := hallT ℓ (𝓫                ℓ)
        change p (Fin.last ℓ) ∈ T at hlastT
        rw [hplast] at hlastT
        exact hznT hlastT
      obtain ⟨i₀, hi0_in, hi0_out⟩ := hex_step
      let w := p i₀.succ
      have hwR : w ∈ R := hpR i₀.succ
      let T' := insert w T
      have hT'sub : T' ⊆ R := 𝔤.mpr                        ⟨hwR, hTR⟩
      have hT'card : T'.card = k' + 1 := by
        rw [𝓃                            hi0_out, hTcard]
      have her : T'.erase w = T := 𝔦                   hi0_out
      have he_eq := edge_erase_eq G T' (𝒵                      w T)
      rw [her] at he_eq
      have hdeg_pos : 1 ≤ (T'.filter (G.Adj w)).card :=
        𝒸.mpr               ⟨p i₀.castSucc,
          𝒜.mpr                 ⟨𝒲                        hi0_in, (hpAdj i₀).symm⟩⟩
      exact ⟨T', hT'sub, 𝒲                        hbT, hT'card, by dsimp [edgesOnN] at hTe ⊢; omega⟩

lemma forest_two_comp_of_edges_eq_sub_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {F : Finset (Fin n)} (hF2 : 2 ≤ F.card) (hacyc : AcyclicOn G F)
    (hedges : edgesOnN G F = F.card - 2) {b₁ : Fin n} (hb₁ : b₁ ∈ F) :
    ∃ R₁ R₂ : Finset (Fin n),
      R₁ ∪ R₂ = F ∧ Disjoint R₁ R₂ ∧ b₁ ∈ R₁ ∧ R₂.Nonempty ∧
      (∀ u ∈ R₁, ∀ w ∈ R₂, ¬ G.Adj u w) ∧
      edgesOnN G R₁ = R₁.card - 1 ∧ edgesOnN G R₂ = R₂.card - 1 := by
  classical
  let Reach (z : Fin n) : Prop :=
    ∃ (ℓ : ℕ) (p : Fin (ℓ + 1) ↪ Fin n),
      (∀ i, p i ∈ F) ∧ p ⟨0, 𝒬            _⟩ = b₁ ∧ p (Fin.last ℓ) = z ∧
      ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ)
  set R₁ := F.filter Reach
  set R₂ := F \ R₁
  have hb₁R₁ : b₁ ∈ R₁ := by
    rw [𝒜                ]
    exact ⟨hb₁, 0, ⟨fun _ => b₁, fun i j _ => Fin.ext (by omega)⟩, fun _ => hb₁, rfl, rfl,
      fun i => Fin.elim0 i⟩
  have hcross : ∀ u ∈ R₁, ∀ w ∈ R₂, ¬ G.Adj u w := by
    intro u huR₁ w hwR₂ huw
    obtain ⟨hwF, hwnR₁⟩ := 𝒰.mp                hwR₂
    obtain ⟨_, ℓ, p, hpF, hp0, hplast, hpAdj⟩ := 𝒜.mp                 huR₁
    have hw_not : ∀ j : Fin (ℓ + 1), p j ≠ w := by
      intro j hj
      apply hwnR₁
      rw [𝒜                ]
      let p_pre : Fin (j.1 + 1) ↪ Fin n :=
        ⟨fun i => p ⟨i.1, by have := i.2; have := j.2; omega⟩, fun i₁ i₂ heq =>
          Fin.ext (Fin.mk.inj (p.injective heq))⟩
      exact ⟨hwF, j.1, p_pre, fun _ => hpF _, hp0, hj, fun i => hpAdj ⟨i.1, by have := i.2; have := j.2; omega⟩⟩
    let qfn : Fin (ℓ + 2) → Fin n := fun i => if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else w
    have hq_inj : 𝓆                  qfn := by
      intro i₁ i₂ heq
      dsimp only [qfn] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (Fin.mk.inj (p.injective heq))
      · exact absurd heq (hw_not _)
      · exact absurd heq.symm (hw_not _)
      · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)
    apply hwnR₁
    rw [𝒜                ]
    refine ⟨hwF, ℓ + 1, ⟨qfn, hq_inj⟩, ?_, hp0, dif_neg (Nat.lt_irrefl _), ?_⟩
    · intro i; change qfn i ∈ F; dsimp only [qfn]; split_ifs with hi; exact hpF _; exact hwF
    · intro i
      have hi_lt := i.2
      by_cases hi : i.1 < ℓ
      · have hc1 : i.castSucc.1 < ℓ + 1 := by simp; omega
        have hc2 : i.succ.1 < ℓ + 1 := by simp; omega
        have hq1 : qfn i.castSucc = p ⟨i.1, by omega⟩ := dif_pos hc1
        have hq2 : qfn i.succ = p ⟨i.1 + 1, by omega⟩ := by
          dsimp only [qfn]; rw [dif_pos hc2]; congr 1
        change G.Adj (qfn i.castSucc) (qfn i.succ)
        rw [hq1, hq2]; exact hpAdj ⟨i.1, hi⟩
      · have hieq : i.1 = ℓ := by omega
        have hc1 : i.castSucc.1 < ℓ + 1 := by simp; omega
        have hc2 : ¬ (i.succ.1 < ℓ + 1) := by simp; omega
        have hq1 : qfn i.castSucc = u :=
          (dif_pos hc1).trans ((congrArg p (Fin.ext hieq)).trans hplast)
        have hq2 : qfn i.succ = w := dif_neg hc2
        change G.Adj (qfn i.castSucc) (qfn i.succ)
        rw [hq1, hq2]; exact huw
  have hreach_R₁ : ∀ z ∈ R₁, ∃ (ℓ : ℕ) (p : Fin (ℓ + 1) ↪ Fin n),
      (∀ i, p i ∈ R₁) ∧ p ⟨0, 𝒬            _⟩ = b₁ ∧ p (Fin.last ℓ) = z ∧
      ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ) := by
    intro z hz
    obtain ⟨_, ℓ, p, hpF, hp0, hplast, hpAdj⟩ := 𝒜.mp                 hz
    refine ⟨ℓ, p, fun j => ?_, hp0, hplast, hpAdj⟩
    rw [𝒜                ]
    let p_pre : Fin (j.1 + 1) ↪ Fin n :=
      ⟨fun i => p ⟨i.1, by have := i.2; have := j.2; omega⟩, fun i₁ i₂ heq =>
        Fin.ext (Fin.mk.inj (p.injective heq))⟩
    exact ⟨hpF j, j.1, p_pre, fun _ => hpF _, hp0, rfl, fun i => hpAdj ⟨i.1, by have := i.2; have := j.2; omega⟩⟩
  have hR₁_lb := connected_edges_ge_pred G R₁ hb₁R₁ hreach_R₁
  have hR₁_ub := edges_le_pred_of_no_cycle G R₁ ⟨b₁, hb₁R₁⟩
    (fun k f hf => hacyc k f (fun i => (𝒜.mp                 (hf i)).1))
  have hR₁_sub : R₁ ⊆ F := 𝓓                    _ _
  have hunion : R₁ ∪ R₂ = F := 𝓹                            hR₁_sub
  have hdisj : Disjoint R₁ R₂ := 𝔁                    
  have hR₂_ne : R₂.Nonempty := by
    by_contra hempty
    rw [𝔞                               ] at hempty
    have hR₁_eq : R₁ = F := by rw [← hunion, hempty, 𝔚                 ]
    rw [hR₁_eq] at hR₁_lb
    omega
  have hR₂_ub := edges_le_pred_of_no_cycle G R₂ hR₂_ne
    (fun k f hf => hacyc k f (fun i => (𝒰.mp                (hf i)).1))
  let PF := (F ×ˢ F).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let P₁ := (R₁ ×ˢ R₁).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let P₂ := (R₂ ×ˢ R₂).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hPF_eq : PF = P₁ ∪ P₂ := by
    ext ⟨x, y⟩
    simp only [PF, P₁, P₂, 𝓐               , 𝒜                , 𝒹                 ]
    constructor
    · rintro ⟨⟨hxF, hyF⟩, hlt, hadj⟩
      by_cases hx1 : x ∈ R₁
      · by_cases hy1 : y ∈ R₁
        · exact Or.inl ⟨⟨hx1, hy1⟩, hlt, hadj⟩
        · exact absurd hadj (hcross x hx1 y (𝒰.mpr                ⟨hyF, hy1⟩))
      · by_cases hy1 : y ∈ R₁
        · exact absurd hadj.symm (hcross y hy1 x (𝒰.mpr                ⟨hxF, hx1⟩))
        · exact Or.inr ⟨⟨𝒰.mpr                ⟨hxF, hx1⟩, 𝒰.mpr                ⟨hyF, hy1⟩⟩, hlt, hadj⟩
    · rintro (⟨⟨hx, hy⟩, hlt, hadj⟩ | ⟨⟨hx, hy⟩, hlt, hadj⟩)
      · exact ⟨⟨hR₁_sub hx, hR₁_sub hy⟩, hlt, hadj⟩
      · exact ⟨⟨(𝒰.mp                hx).1, (𝒰.mp                hy).1⟩, hlt, hadj⟩
  have hP_disj : Disjoint P₁ P₂ := by
    rw [𝒳                   ]
    intro ⟨x, y⟩ h1 h2
    exact 𝒳.mp                    hdisj (𝒹.mp                  (𝒜.mp                 h1).1).1
      (𝒹.mp                  (𝒜.mp                 h2).1).1
  have hedges_sum : edgesOnN G F = edgesOnN G R₁ + edgesOnN G R₂ := by
    change PF.card = P₁.card + P₂.card
    rw [hPF_eq, 𝓈                             hP_disj]
  have hcards : R₁.card + R₂.card = F.card := by
    rw [← 𝓈                             hdisj, hunion]
  have hR₁_pos : 1 ≤ R₁.card := 𝒸.mpr               ⟨b₁, hb₁R₁⟩
  have hR₂_pos : 1 ≤ R₂.card := 𝓵                        hR₂_ne
  change edgesOnN G R₁ ≤ R₁.card - 1 at hR₁_ub
  change edgesOnN G R₂ ≤ R₂.card - 1 at hR₂_ub
  exact ⟨R₁, R₂, hunion, hdisj, hb₁R₁, hR₂_ne, hcross, by omega, by omega⟩

/- ============================================================================
   SECTION C: Tree Leaves, Hamiltonian-Path Endgame, 2-Core & `H2`
   ============================================================================ -/

lemma tree_deg_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C : Finset (Fin n)} (hC2 : 2 ≤ C.card) (hacyc : AcyclicOn G C)
    (hedges : edgesOnN G C = C.card - 1) {z : Fin n} (hz : z ∈ C) :
    1 ≤ (C.filter (G.Adj z)).card := by
  classical
  have hne : (C.erase z).Nonempty := by
    rw [← 𝒸              , 𝒿                        hz]; omega
  obtain ⟨y, hy_er⟩ := hne
  obtain ⟨hyz, hyC⟩ := 𝒦.mp                hy_er
  obtain ⟨ℓ, p, hℓ1, hpC, hp0, _, hpAdj⟩ :=
    exists_path_of_edges_eq_pred G C hacyc hedges hz hyC hyz.symm
  have hadj : G.Adj z (p ⟨1, by omega⟩) := by
    have h := hpAdj ⟨0, hℓ1⟩
    change G.Adj (p ⟨0, 𝒬            _⟩) (p ⟨1, _⟩) at h
    rwa [hp0] at h
  exact 𝒸.mpr               ⟨p ⟨1, by omega⟩, 𝒜.mpr                 ⟨hpC _, hadj⟩⟩

lemma tree_adj_pair_not_full_contra {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C : Finset (Fin n)} (hC3 : 3 ≤ C.card) (hacyc : AcyclicOn G C)
    (hedges : edgesOnN G C = C.card - 1) {d₁ d₂ : Fin n}
    (hd₁ : d₁ ∈ C) (hd₂ : d₂ ∈ C) (hadj : G.Adj d₁ d₂)
    (h1 : (C.filter (G.Adj d₁)).card ≤ 1) (h2 : (C.filter (G.Adj d₂)).card ≤ 1) : False := by
  classical
  have hm2 : d₂ ∈ C.filter (G.Adj d₁) := 𝒜.mpr                 ⟨hd₂, hadj⟩
  have hm1 : d₁ ∈ C.filter (G.Adj d₂) := 𝒜.mpr                 ⟨hd₁, hadj.symm⟩
  have hn1 : C.filter (G.Adj d₁) = {d₂} :=
    𝓖                      (fun x hx => 𝒞.mpr                    (𝓜.mp                  h1 x hx d₂ hm2))
      (𝓇.mpr                           hm2)
  have hn2 : C.filter (G.Adj d₂) = {d₁} :=
    𝓖                      (fun x hx => 𝒞.mpr                    (𝓜.mp                  h2 x hx d₁ hm1))
      (𝓇.mpr                           hm1)
  have hrem_pos : 0 < (C \ {d₁, d₂}).card := by
    have h := 𝓢                                C ({d₁, d₂} : Finset (Fin n))
    have hi : (C ∩ {d₁, d₂}).card ≤ ({d₁, d₂} : Finset (Fin n)).card :=
      𝒴                   𝔣                        
    have hp : ({d₁, d₂} : Finset (Fin n)).card ≤ 2 := (𝓗                     _ _).trans (by simp)
    omega
  obtain ⟨w, hw⟩ := 𝒸.mp               hrem_pos
  obtain ⟨hwC, hwn⟩ := 𝒰.mp                hw
  have hd1w : d₁ ≠ w := fun h => hwn (by simp [h])
  obtain ⟨ℓ, p, _, hpC, hp0, hplast, hpAdj⟩ :=
    exists_path_of_edges_eq_pred G C hacyc hedges hd₁ hwC hd1w
  have hall_in : ∀ t : ℕ, (ht : t < ℓ + 1) → p ⟨t, ht⟩ ∈ ({d₁, d₂} : Finset (Fin n)) := by
    intro t
    induction t with
    | zero => intro ht; change p ⟨0, 𝒬            _⟩ ∈ _; rw [hp0]; simp
    | succ t' iht =>
      intro ht
      have hprev := iht (by omega)
      have hstep := hpAdj ⟨t', by omega⟩
      change G.Adj (p ⟨t', _⟩) (p ⟨t' + 1, ht⟩) at hstep
      simp only [𝒥                , 𝒞                   ] at hprev ⊢
      rcases hprev with heq | heq
      · have hm : p ⟨t' + 1, ht⟩ ∈ C.filter (G.Adj d₁) := 𝒜.mpr                 ⟨hpC _, heq ▸ hstep⟩
        rw [hn1, 𝒞                   ] at hm; exact Or.inr hm
      · have hm : p ⟨t' + 1, ht⟩ ∈ C.filter (G.Adj d₂) := 𝒜.mpr                 ⟨hpC _, heq ▸ hstep⟩
        rw [hn2, 𝒞                   ] at hm; exact Or.inl hm
  have hlast := hall_in ℓ (𝓫                ℓ)
  change p (Fin.last ℓ) ∈ ({d₁, d₂} : Finset (Fin n)) at hlast
  rw [hplast] at hlast
  exact hwn hlast

lemma tree_leaf_and_ham_path {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C D : Finset (Fin n)} (hDC : D ⊆ C) (hD1 : 1 ≤ D.card) (hD2 : D.card ≤ 2)
    (hCD : D.card + 1 ≤ C.card) (hacyc : AcyclicOn G C) (hedges : edgesOnN G C = C.card - 1)
    (hDsum : 2 * D.card - 1 ≤ ∑ x ∈ D, (C.filter (G.Adj x)).card) :
    (∃ z ∈ C \ D, (C.filter (G.Adj z)).card = 1) ∧
    ((∀ z₁ ∈ C \ D, ∀ z₂ ∈ C \ D,
        (C.filter (G.Adj z₁)).card = 1 → (C.filter (G.Adj z₂)).card = 1 → z₁ = z₂) →
      ∃ (d_end z_end : Fin n) (p : Fin C.card ↪ Fin n),
        d_end ∈ D ∧ z_end ∈ C \ D ∧
        𝒢.map           p = C ∧
        p ⟨0, by omega⟩ = d_end ∧ p ⟨C.card - 1, by omega⟩ = z_end ∧
        (∀ i : Fin (C.card - 1),
          G.Adj (p ⟨i.1, by have := i.2; omega⟩) (p ⟨i.1 + 1, by have := i.2; omega⟩))) := by
  classical
  have hC2 : 2 ≤ C.card := by omega
  set U := C \ D
  have hunion : D ∪ U = C := 𝓹                            hDC
  have hdisj : Disjoint D U := 𝔁                    
  have hcards : D.card + U.card = C.card := by rw [← 𝓈                             hdisj, hunion]
  have htot : ∑ x ∈ C, (C.filter (G.Adj x)).card = 2 * (C.card - 1) := by
    rw [sum_deg_eq_two_mul_edges G C]; dsimp [edgesOnN] at hedges; omega
  have hsplit_sum : ∑ x ∈ D, (C.filter (G.Adj x)).card + ∑ x ∈ U, (C.filter (G.Adj x)).card =
      2 * C.card - 2 := by
    rw [← 𝔏                hdisj, hunion, htot]; omega
  have hex_leaf : ∃ z ∈ U, (C.filter (G.Adj z)).card = 1 := by
    by_contra hno
    push Not at hno
    have hUge2 : ∀ z ∈ U, 2 ≤ (C.filter (G.Adj z)).card := by
      intro z hzU
      have h1 := tree_deg_pos G hC2 hacyc hedges (𝒱                   hzU)
      have hne1 := hno z hzU
      omega
    have hUsum : 2 * U.card ≤ ∑ x ∈ U, (C.filter (G.Adj x)).card := by
      calc 2 * U.card = ∑ _x ∈ U, 2 := by rw [𝓚               , smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ U, (C.filter (G.Adj x)).card := 𝓡                 hUge2
    omega
  refine ⟨hex_leaf, fun huniq => ?_⟩
  obtain ⟨z_end, hzU, hzd1⟩ := hex_leaf
  have hUer_ge2 : ∀ z ∈ U.erase z_end, 2 ≤ (C.filter (G.Adj z)).card := by
    intro z hz
    obtain ⟨hzz, hzU'⟩ := 𝒦.mp                hz
    have h1 := tree_deg_pos G hC2 hacyc hedges (𝒱                   hzU')
    have hne1 : (C.filter (G.Adj z)).card ≠ 1 := fun heq => hzz (huniq z hzU' z_end hzU heq hzd1)
    omega
  have hUer_card : (U.erase z_end).card = U.card - 1 := 𝒿                        hzU
  have hU_pos : 1 ≤ U.card := 𝒸.mpr               ⟨z_end, hzU⟩
  have hUer_lb : 2 * (U.card - 1) ≤ ∑ x ∈ U.erase z_end, (C.filter (G.Adj x)).card := by
    calc 2 * (U.card - 1) = ∑ _x ∈ U.erase z_end, 2 := by
          rw [𝓚               , smul_eq_mul, mul_comm, hUer_card]
      _ ≤ ∑ x ∈ U.erase z_end, (C.filter (G.Adj x)).card := 𝓡                 hUer_ge2
  have hU_eq : ∑ x ∈ U, (C.filter (G.Adj x)).card =
      1 + ∑ x ∈ U.erase z_end, (C.filter (G.Adj x)).card := by
    rw [← 𝓰                    U (fun x => (C.filter (G.Adj x)).card) hzU, hzd1]
  have hDsum_eq : ∑ x ∈ D, (C.filter (G.Adj x)).card = 2 * D.card - 1 := by omega
  have hUer_eq : ∑ x ∈ U.erase z_end, (C.filter (G.Adj x)).card = 2 * (U.card - 1) := by omega
  have hU_le2 : ∀ z ∈ U, (C.filter (G.Adj z)).card ≤ 2 := by
    intro z hz
    by_cases hzz : z = z_end
    · rw [hzz, hzd1]; omega
    · have hz_er : z ∈ U.erase z_end := 𝒦.mpr                ⟨hzz, hz⟩
      by_contra hgt2
      have hrest : 2 * ((U.erase z_end).erase z).card ≤
          ∑ x ∈ (U.erase z_end).erase z, (C.filter (G.Adj x)).card := by
        calc 2 * ((U.erase z_end).erase z).card = ∑ _x ∈ (U.erase z_end).erase z, 2 := by
              rw [𝓚               , smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ (U.erase z_end).erase z, (C.filter (G.Adj x)).card :=
              𝓡                 (fun x hx => hUer_ge2 x (𝓠                       hx))
      have hsplit2 := 𝓰                    (U.erase z_end) (fun x => (C.filter (G.Adj x)).card) hz_er
      have hcard2 : ((U.erase z_end).erase z).card = U.card - 2 := by
        rw [𝒿                        hz_er, hUer_card]; omega
      have hU2 : 2 ≤ U.card := by
        have : 1 ≤ (U.erase z_end).card := 𝒸.mpr               ⟨z, hz_er⟩
        omega
      omega
  have hex_dend : ∃ d_end ∈ D, (C.filter (G.Adj d_end)).card = 1 := by
    by_contra hnod
    push Not at hnod
    have hDge2 : ∀ x ∈ D, 2 ≤ (C.filter (G.Adj x)).card := by
      intro x hxD
      have h1 := tree_deg_pos G hC2 hacyc hedges (hDC hxD)
      have hne1 := hnod x hxD
      omega
    have hDlb2 : 2 * D.card ≤ ∑ x ∈ D, (C.filter (G.Adj x)).card := by
      calc 2 * D.card = ∑ _x ∈ D, 2 := by rw [𝓚               , smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ D, (C.filter (G.Adj x)).card := 𝓡                 hDge2
    omega
  obtain ⟨d_end, hdD, hdd1⟩ := hex_dend
  have hD_le2 : ∀ x ∈ D, (C.filter (G.Adj x)).card ≤ 2 := by
    intro x hxD
    by_cases hxd : x = d_end
    · rw [hxd, hdd1]; omega
    · have hx_er : x ∈ D.erase d_end := 𝒦.mpr                ⟨hxd, hxD⟩
      have her_card : (D.erase d_end).card ≤ 1 := by
        rw [𝒿                        hdD]; omega
      have her_eq_x : D.erase d_end = {x} :=
        𝓖                     
          (fun y hy => 𝒞.mpr                    (𝓜.mp                  her_card y hy x hx_er))
          (𝓇.mpr                           hx_er)
      have hsplitD := 𝓰                    D (fun y => (C.filter (G.Adj y)).card) hdD
      rw [her_eq_x, 𝓦                   , hdd1] at hsplitD
      omega
  have hC_le2 : ∀ w ∈ C, (C.filter (G.Adj w)).card ≤ 2 := by
    intro w hw
    rw [← hunion] at hw
    rcases 𝓐.mp                hw with hwD | hwU
    · exact hD_le2 w hwD
    · exact hU_le2 w hwU
  have hdz_ne : d_end ≠ z_end := fun h => (𝒰.mp                hzU).2 (h ▸ hdD)
  obtain ⟨ℓ, p, hℓ1, hpC, hp0, hplast, hpAdj⟩ :=
    exists_path_of_edges_eq_pred G C hacyc hedges (hDC hdD) (𝒱                   hzU) hdz_ne
  have hspan := path_spans_of_deg_le_two G hacyc hedges hC_le2 p hℓ1 hpC hpAdj
    (by rw [hp0, hdd1]) (by rw [hplast, hzd1])
  have hlen_eq : ℓ + 1 = C.card := by
    have hc := congrArg 𝔔           hspan
    rwa [𝓒              , 𝓏              ] at hc
  let p' : Fin C.card ↪ Fin n :=
    ⟨fun i => p ⟨i.1, by have := i.2; omega⟩, fun i₁ i₂ heq =>
      Fin.ext (Fin.mk.inj (p.injective heq))⟩
  have hmap' : 𝒢.map           p' = C := by
    refine Eq.trans ?_ hspan
    ext y
    simp only [𝒪             , 𝒩              , true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.1, by have := i.2; omega⟩, hi⟩,
           fun ⟨j, hj⟩ => ⟨⟨j.1, by have := j.2; omega⟩, hj⟩⟩
  refine ⟨d_end, z_end, p', hdD, hzU, hmap', hp0, ?_, fun i => ?_⟩
  · change p ⟨C.card - 1, _⟩ = z_end
    have hidx : (⟨C.card - 1, by omega⟩ : Fin (ℓ + 1)) = Fin.last ℓ := Fin.ext (by simp; omega)
    rw [hidx]; exact hplast
  · exact hpAdj ⟨i.1, by have := i.2; omega⟩

lemma ham_path_endgame_false {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk4 : 4 ≤ k) (hnG3 : ¬ HasSavingN G 3)
    {v₀ c₀ : Fin n} (hnv₀ : ¬ HasSavingAvoid v₀ G 2)
    (hv₀_min : 2 ≤ (𝒢.filter           (G.Adj v₀)).card)
    (hv₀_max : ∀ v : Fin n, ¬ HasSavingAvoid v G 2 →
      (𝒢.filter           (G.Adj v)).card ≤ (𝒢.filter           (G.Adj v₀)).card)
    {C : Finset (Fin n)} (hv₀C : v₀ ∉ C) (hc₀C : c₀ ∉ C) (hvc : v₀ ≠ c₀)
    (p : Fin (k + 1) ↪ Fin n) (hp_map : 𝒢.map           p = C)
    (hpAdj : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hc_p0 : G.Adj c₀ (p ⟨0, 𝒬            _⟩))
    (hv_pk : G.Adj v₀ (p (Fin.last k)))
    (hp1_no : ¬ G.Adj v₀ (p ⟨1, by omega⟩))
    (hno_out : ∀ y : Fin n, y ∉ insert c₀ C → ¬ G.Adj v₀ y)
    {t₀ t₁ t₂ : Fin n} (ht01 : G.Adj t₀ t₁) (ht12 : G.Adj t₁ t₂) (ht20 : G.Adj t₂ t₀)
    (hvt : v₀ ∉ ({t₀, t₁, t₂} : Finset (Fin n)))
    (hpt : ∀ j : Fin (k + 1), 2 ≤ j.1 → p j ∉ ({t₀, t₁, t₂} : Finset (Fin n))) : False := by
  classical
  have hpC : ∀ j : Fin (k + 1), p j ∈ C := by
    intro j; rw [← hp_map]; exact 𝒯                     p (𝒩               j)
  have hnv_c0 : ¬ G.Adj v₀ c₀ := by
    intro hvc_adj
    let qfn : Fin (k + 2) → Fin n := fun i =>
      if h0 : i.1 = 0 then c₀ else p ⟨i.1 - 1, by have := i.2; omega⟩
    have hq_inj : 𝓆                  qfn := by
      intro i₁ i₂ heq
      dsimp only [qfn] at heq
      split_ifs at heq with a1 a2 a2
      · exact Fin.ext (a1.trans a2.symm)
      · exfalso; exact hc₀C (heq ▸ hpC _)
      · exfalso; exact hc₀C (heq.symm ▸ hpC _)
      · have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)
    let q : Fin ((k + 1) + 1) ↪ Fin n := ⟨qfn, hq_inj⟩
    have hqS : ∀ i, q i ∈ insert c₀ C := by
      intro i; change qfn i ∈ insert c₀ C; dsimp only [qfn]
      split_ifs with h0
      · exact 𝒵                      _ _
      · exact 𝒲                        (hpC _)
    have hqAdj : ∀ i : Fin (k + 1), G.Adj (q i.castSucc) (q i.succ) := by
      intro i
      change G.Adj (qfn i.castSucc) (qfn i.succ)
      by_cases hi0 : i.1 = 0
      · have hc1 : qfn i.castSucc = c₀ := dif_pos (by simp [hi0])
        have hc2 : qfn i.succ = p ⟨0, 𝒬            _⟩ := by
          dsimp only [qfn]; rw [dif_neg (by simp)]; congr 1; exact Fin.ext (by simp [hi0])
        rw [hc1, hc2]; exact hc_p0
      · have hc1 : qfn i.castSucc = p ⟨i.1 - 1, by have := i.2; omega⟩ := dif_neg (by simp [hi0])
        have hc2 : qfn i.succ = p ⟨i.1, by have := i.2; omega⟩ := by
          dsimp only [qfn]; rw [dif_neg (by simp)]; congr 1
        rw [hc1, hc2]
        let idx : Fin k := ⟨i.1 - 1, by have := i.2; omega⟩
        have e1 : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (k + 1)) = idx.castSucc := Fin.ext rfl
        have e2 : (⟨i.1, by have := i.2; omega⟩ : Fin (k + 1)) = idx.succ := Fin.ext (by simp [idx]; omega)
        rw [e1, e2]; exact hpAdj idx
    have hv_nin : v₀ ∉ insert c₀ C := by
      simp only [𝒥                ]; rintro (rfl | h); exact hvc rfl; exact hv₀C h
    have hqlast : q (Fin.last (k + 1)) = p (Fin.last k) := by
      change qfn (Fin.last (k + 1)) = p (Fin.last k)
      dsimp only [qfn]; rw [dif_neg (by simp)]; congr 1
    obtain ⟨cyc, _, hcyc_adj⟩ := close_path_to_cycle_emb G (ℓ := k + 1) (by omega) hv_nin q hqS hqAdj
      hvc_adj (hqlast.symm ▸ hv_pk)
    exact hnG3 (saving3_of_cycle_ge_six G (by omega) cyc hcyc_adj)
  have hnv_p0 : ¬ G.Adj v₀ (p ⟨0, 𝒬            _⟩) := by
    intro hvp0
    obtain ⟨cyc, _, hcyc_adj⟩ := close_path_to_cycle_emb G (by omega) hv₀C p hpC hpAdj hvp0 hv_pk
    exact hnG3 (saving3_of_cycle_ge_six G (by omega) cyc hcyc_adj)
  have hnv_mid : ∀ j : Fin (k + 1), 2 ≤ j.1 → j.1 ≤ k - 2 → ¬ G.Adj v₀ (p j) := by
    intro j hj2 hjk2 hvj
    let m := k - j.1
    have hm2 : 2 ≤ m := by omega
    let S_suf : Finset (Fin n) := (𝒢.filter           (fun idx : Fin (k + 1) => j.1 ≤ idx.1)).map p
    let psuf : Fin (m + 1) ↪ Fin n :=
      ⟨fun i => p ⟨j.1 + i.1, by have := i.2; omega⟩, fun i₁ i₂ heq => by
        have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)⟩
    have hpsuf_S : ∀ i : Fin (m + 1), psuf i ∈ S_suf := by
      intro i
      exact 𝒪.mpr              ⟨⟨j.1 + i.1, by have := i.2; omega⟩,
        𝒜.mpr                 ⟨𝒩               _, by dsimp; omega⟩, rfl⟩
    have hv_suf : v₀ ∉ S_suf := by
      intro hv
      obtain ⟨idx, _, heq⟩ := 𝒪.mp              hv
      exact hv₀C (heq ▸ hpC idx)
    have hpsuf_adj : ∀ i : Fin m, G.Adj (psuf i.castSucc) (psuf i.succ) := by
      intro i
      let idx : Fin k := ⟨j.1 + i.1, by have := i.2; omega⟩
      have e1 : psuf i.castSucc = p idx.castSucc := congrArg p (Fin.ext rfl)
      have e2 : psuf i.succ = p idx.succ := congrArg p (Fin.ext (by simp [idx]; omega))
      rw [e1, e2]; exact hpAdj idx
    have hp0_eq : psuf ⟨0, 𝒬            _⟩ = p j := congrArg p (Fin.ext (by simp))
    have hpl_eq : psuf (Fin.last m) = p (Fin.last k) := congrArg p (Fin.ext (by simp; omega))
    obtain ⟨cyc, hcyc_mem, hcyc_adj⟩ := close_path_to_cycle_emb G hm2 hv_suf psuf hpsuf_S hpsuf_adj
      (hp0_eq.symm ▸ hvj) (hpl_eq.symm ▸ hv_pk)
    refine hnG3 (saving3_of_tri_and_cycle_ge_four G (by omega) ht01 ht12 ht20 cyc hcyc_adj (fun i hi_t => ?_))
    rcases 𝒥.mp                 (hcyc_mem i) with heq | hiS
    · exact hvt (heq ▸ hi_t)
    · obtain ⟨idx, hidx_flt, heq⟩ := 𝒪.mp              hiS
      have hge2 : 2 ≤ idx.1 := by have := (𝒜.mp                 hidx_flt).2; omega
      exact hpt idx hge2 (heq ▸ hi_t)
  let a := p ⟨k - 1, by omega⟩
  let z := p (Fin.last k)
  have haz_ne : a ≠ z := fun h => by
    have hv := congrArg Fin.val (p.injective h); dsimp at hv; omega
  have hnbr_sub : 𝒢.filter           (G.Adj v₀) ⊆ {a, z} := by
    intro y hy
    have hadj : G.Adj v₀ y := (𝒜.mp                 hy).2
    by_cases hy_ic : y ∈ insert c₀ C
    · rcases 𝒥.mp                 hy_ic with rfl | hyC
      · exact absurd hadj hnv_c0
      · rw [← hp_map] at hyC
        obtain ⟨j, _, rfl⟩ := 𝒪.mp              hyC
        have hj_bound := j.2
        by_cases hj0 : j.1 = 0
        · have heq : p j = p ⟨0, 𝒬            _⟩ := congrArg p (Fin.ext hj0)
          exact absurd (heq ▸ hadj) hnv_p0
        · by_cases hj1 : j.1 = 1
          · have heq : p j = p ⟨1, by omega⟩ := congrArg p (Fin.ext hj1)
            exact absurd (heq ▸ hadj) hp1_no
          · by_cases hjk2 : j.1 ≤ k - 2
            · exact absurd hadj (hnv_mid j (by omega) hjk2)
            · by_cases hjk1 : j.1 = k - 1
              · have heq : p j = a := congrArg p (Fin.ext hjk1)
                rw [heq]; simp
              · have hjk : j.1 = k := by omega
                have heq : p j = z := congrArg p (Fin.ext hjk)
                rw [heq]; simp
    · exact absurd hadj (hno_out y hy_ic)
  have hnbr_eq : 𝒢.filter           (G.Adj v₀) = {a, z} := by
    apply 𝓖                      hnbr_sub
    have hcard_le : (𝒢.filter           (G.Adj v₀)).card ≤ 2 :=
      (𝒴                   hnbr_sub).trans (by rw [𝒷                haz_ne])
    have hcard_eq : (𝒢.filter           (G.Adj v₀)).card = 2 := by omega
    exact (𝒾                              hnbr_sub (by rw [𝒷                haz_ne, hcard_eq])).symm.subset
  have hv₀_deg2 : (𝒢.filter           (G.Adj v₀)).card = 2 := by
    rw [hnbr_eq, 𝒷                haz_ne]
  have hva_adj : G.Adj v₀ a := by
    have ha_mem : a ∈ 𝒢.filter           (G.Adj v₀) := by rw [hnbr_eq]; simp
    exact (𝒜.mp                 ha_mem).2
  have ha_nonred : ¬ HasSavingAvoid a G 2 := nonred_of_deg_two_nbr G hnv₀ hv₀_deg2 hva_adj
  let b_prev := p ⟨k - 2, by omega⟩
  have ha_bprev : G.Adj a b_prev := by
    have h := hpAdj ⟨k - 2, by omega⟩
    have e1 : (⟨k - 2, by omega⟩ : Fin k).castSucc = ⟨k - 2, by omega⟩ := Fin.ext rfl
    have e2 : (⟨k - 2, by omega⟩ : Fin k).succ = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1, e2] at h; exact h.symm
  have ha_z : G.Adj a z := by
    have h := hpAdj ⟨k - 1, by omega⟩
    have e1 : (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨k - 1, by omega⟩ := Fin.ext rfl
    have e2 : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
    rwa [e1, e2] at h
  have hv_ne_bp : v₀ ≠ b_prev := fun h => hv₀C (h ▸ hpC _)
  have hv_ne_z : v₀ ≠ z := fun h => hv₀C (h ▸ hpC _)
  have hbp_ne_z : b_prev ≠ z := fun h => by
    have hv := congrArg Fin.val (p.injective h); dsimp at hv; omega
  have h3_sub : ({v₀, b_prev, z} : Finset (Fin n)) ⊆ 𝒢.filter           (G.Adj a) := by
    intro w hw
    simp only [𝒥                , 𝒞                   ] at hw
    rcases hw with rfl | rfl | rfl
    · exact 𝒜.mpr                 ⟨𝒩               _, hva_adj.symm⟩
    · exact 𝒜.mpr                 ⟨𝒩               _, ha_bprev⟩
    · exact 𝒜.mpr                 ⟨𝒩               _, ha_z⟩
  have h3_card : ({v₀, b_prev, z} : Finset (Fin n)).card = 3 :=
    𝔃.mpr                    ⟨v₀, b_prev, z, hv_ne_bp, hv_ne_z, hbp_ne_z, rfl⟩
  have ha_ge3 : 3 ≤ (𝒢.filter           (G.Adj a)).card := h3_card ▸ 𝒴                   h3_sub
  have ha_le2 := hv₀_max a ha_nonred
  omega

lemma path_in_R1_to_c0 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {R₁ : Finset (Fin n)} (hacyc : AcyclicOn G R₁) (hedges : edgesOnN G R₁ = R₁.card - 1)
    {c₀ b₁ b₂ x₁ : Fin n} (hb₁ : b₁ ∈ R₁) (hb₂ : b₂ ∈ R₁) (hx₁ : x₁ ∈ R₁)
    (hcb1 : G.Adj c₀ b₁) (hb12 : G.Adj b₁ b₂) (hb2c : G.Adj b₂ c₀) :
    ∃ (ℓ₁ : ℕ) (q₁ : Fin (ℓ₁ + 1) ↪ Fin n),
      1 ≤ ℓ₁ ∧ (x₁ ∉ ({b₁, b₂} : Finset (Fin n)) → 2 ≤ ℓ₁) ∧
      (∀ i, q₁ i ∈ R₁) ∧ q₁ ⟨0, 𝒬            _⟩ = x₁ ∧ G.Adj (q₁ (Fin.last ℓ₁)) c₀ ∧
      ∀ i : Fin ℓ₁, G.Adj (q₁ i.castSucc) (q₁ i.succ) := by
  classical
  have hb12_ne : b₁ ≠ b₂ := G.ne_of_adj hb12
  by_cases hx_b1 : x₁ = b₁
  · subst hx_b1
    let q : Fin 2 ↪ Fin n := ⟨fun i => if i.1 = 0 then x₁ else b₂, by
      intro i₁ i₂ heq; dsimp at heq; split_ifs at heq with a1 a2 a2
      · exact Fin.ext (by omega)
      · exact absurd heq hb12_ne
      · exact absurd heq.symm hb12_ne
      · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
    refine ⟨1, q, le_refl 1, fun h => absurd (by simp) h, fun i => ?_, rfl, hb2c, fun i => ?_⟩
    · change (if i.1 = 0 then x₁ else b₂) ∈ R₁; split_ifs; exact hb₁; exact hb₂
    · have hi0 : i = ⟨0, 𝒬            0⟩ := Fin.ext (by have := i.2; omega)
      subst hi0; exact hb12
  · by_cases hx_b2 : x₁ = b₂
    · subst hx_b2
      let q : Fin 2 ↪ Fin n := ⟨fun i => if i.1 = 0 then x₁ else b₁, by
        intro i₁ i₂ heq; dsimp at heq; split_ifs at heq with a1 a2 a2
        · exact Fin.ext (by omega)
        · exact absurd heq hb12_ne.symm
        · exact absurd heq.symm hb12_ne.symm
        · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
      refine ⟨1, q, le_refl 1, fun h => absurd (by simp) h, fun i => ?_, rfl, hcb1.symm, fun i => ?_⟩
      · change (if i.1 = 0 then x₁ else b₁) ∈ R₁; split_ifs; exact hb₂; exact hb₁
      · have hi0 : i = ⟨0, 𝒬            0⟩ := Fin.ext (by have := i.2; omega)
        subst hi0; exact hb12.symm
    · obtain ⟨ℓ, p, hℓ1, hpR, hp0, hplast, hpAdj⟩ :=
        exists_path_of_edges_eq_pred G R₁ hacyc hedges hx₁ hb₁ hx_b1
      by_cases hb₂_on : b₂ ∈ 𝒢.map           p
      · obtain ⟨idx, _, hidx_eq⟩ := 𝒪.mp              hb₂_on
        have hidx_pos : 1 ≤ idx.1 := by
          by_contra h0
          have : idx = ⟨0, 𝒬            _⟩ := Fin.ext (by dsimp; omega)
          rw [this, hp0] at hidx_eq
          exact hx_b2 hidx_eq
        have hidx_lt : idx.1 < ℓ := by
          by_contra hge
          have : idx = Fin.last ℓ := Fin.ext (by have := idx.2; simp; omega)
          rw [this, hplast] at hidx_eq
          exact hb12_ne hidx_eq
        let qfn : Fin (idx.1 + 2) → Fin n := fun i =>
          if hi : i.1 < idx.1 + 1 then p ⟨i.1, by omega⟩ else b₁
        have hq_inj : 𝓆                  qfn := by
          intro i₁ i₂ heq
          dsimp only [qfn] at heq
          split_ifs at heq with a1 a2 a2
          · exact Fin.ext (Fin.mk.inj (p.injective heq))
          · exfalso
            have hpeq : p ⟨i₁.1, by omega⟩ = p (Fin.last ℓ) := heq.trans hplast.symm
            have hv := congrArg Fin.val (p.injective hpeq); dsimp at hv; omega
          · exfalso
            have hpeq : p ⟨i₂.1, by omega⟩ = p (Fin.last ℓ) := heq.symm.trans hplast.symm
            have hv := congrArg Fin.val (p.injective hpeq); dsimp at hv; omega
          · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)
        refine ⟨idx.1 + 1, ⟨qfn, hq_inj⟩, by omega, fun _ => by omega, fun i => ?_, hp0, ?_, fun i => ?_⟩
        · change qfn i ∈ R₁; dsimp only [qfn]; split_ifs; exact hpR _; exact hb₁
        · change G.Adj (qfn (Fin.last (idx.1 + 1))) c₀
          have hlast_q : qfn (Fin.last (idx.1 + 1)) = b₁ := dif_neg (by simp)
          rw [hlast_q]; exact hcb1.symm
        · change G.Adj (qfn i.castSucc) (qfn i.succ)
          by_cases hi : i.1 < idx.1
          · have hc1 : qfn i.castSucc = p ⟨i.1, by omega⟩ := dif_pos (by simp; omega)
            have hc2 : qfn i.succ = p ⟨i.1 + 1, by omega⟩ := by
              dsimp only [qfn]; rw [dif_pos (by simp; omega)]; congr 1
            rw [hc1, hc2]; exact hpAdj ⟨i.1, by omega⟩
          · have hieq : i.1 = idx.1 := by have := i.2; omega
            have hc1 : qfn i.castSucc = b₂ := by
              dsimp only [qfn]; rw [dif_pos (by simp; omega)]
              have e : (⟨i.castSucc.1, by omega⟩ : Fin (ℓ + 1)) = idx := Fin.ext (by simp [hieq])
              rw [e]; exact hidx_eq
            have hc2 : qfn i.succ = b₁ := dif_neg (by simp; omega)
            rw [hc1, hc2]; exact hb12.symm
      · let qfn : Fin (ℓ + 2) → Fin n := fun i =>
          if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else b₂
        have hq_inj : 𝓆                  qfn := by
          intro i₁ i₂ heq
          dsimp only [qfn] at heq
          split_ifs at heq with a1 a2 a2
          · exact Fin.ext (Fin.mk.inj (p.injective heq))
          · exfalso; exact hb₂_on (heq ▸ 𝒯                     p (𝒩               _))
          · exfalso; exact hb₂_on (heq.symm ▸ 𝒯                     p (𝒩               _))
          · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)
        refine ⟨ℓ + 1, ⟨qfn, hq_inj⟩, by omega, fun _ => by omega, fun i => ?_, hp0, ?_, fun i => ?_⟩
        · change qfn i ∈ R₁; dsimp only [qfn]; split_ifs; exact hpR _; exact hb₂
        · change G.Adj (qfn (Fin.last (ℓ + 1))) c₀
          have hlast_q : qfn (Fin.last (ℓ + 1)) = b₂ := dif_neg (by simp)
          rw [hlast_q]; exact hb2c
        · change G.Adj (qfn i.castSucc) (qfn i.succ)
          by_cases hi : i.1 < ℓ
          · have hc1 : qfn i.castSucc = p ⟨i.1, by omega⟩ := dif_pos (by simp; omega)
            have hc2 : qfn i.succ = p ⟨i.1 + 1, by omega⟩ := by
              dsimp only [qfn]; rw [dif_pos (by simp; omega)]; congr 1
            rw [hc1, hc2]; exact hpAdj ⟨i.1, hi⟩
          · have hieq : i.1 = ℓ := by have := i.2; omega
            have hc1 : qfn i.castSucc = b₁ :=
              (dif_pos (by simp; omega)).trans ((congrArg p (Fin.ext (by simp [hieq]))).trans hplast)
            have hc2 : qfn i.succ = b₂ := dif_neg (by simp; omega)
            rw [hc1, hc2]; exact hb12

lemma path_in_R2_from_c0 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {R₂ : Finset (Fin n)} (hacyc : AcyclicOn G R₂) (hedges : edgesOnN G R₂ = R₂.card - 1)
    {c₀ d₁ x₂ : Fin n} (hd₁ : d₁ ∈ R₂) (hx₂ : x₂ ∈ R₂) (hcd1 : G.Adj c₀ d₁) :
    ∃ (ℓ₂ : ℕ) (q₂ : Fin (ℓ₂ + 1) ↪ Fin n),
      (x₂ ≠ d₁ → 1 ≤ ℓ₂) ∧
      (∀ j, q₂ j ∈ R₂) ∧ G.Adj c₀ (q₂ ⟨0, 𝒬            _⟩) ∧ q₂ (Fin.last ℓ₂) = x₂ ∧
      ∀ j : Fin ℓ₂, G.Adj (q₂ j.castSucc) (q₂ j.succ) := by
  classical
  by_cases hxd : x₂ = d₁
  · subst hxd
    let q : Fin 1 ↪ Fin n := ⟨fun _ => x₂, fun i₁ i₂ _ => Fin.ext (by have := i₁.2; have := i₂.2; omega)⟩
    exact ⟨0, q, fun h => absurd rfl h, fun _ => hd₁, hcd1, rfl, fun j => Fin.elim0 j⟩
  · obtain ⟨ℓ, p, hℓ1, hpR, hp0, hplast, hpAdj⟩ :=
      exists_path_of_edges_eq_pred G R₂ hacyc hedges hd₁ hx₂ (Ne.symm hxd)
    exact ⟨ℓ, p, fun _ => hℓ1, hpR, hp0.symm ▸ hcd1, hplast, hpAdj⟩

lemma two_leaves_in_tree_disj_tri_false {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnG3 : ¬ HasSavingN G 3)
    {C : Finset (Fin n)} (hC3 : 3 ≤ C.card) (hacyc : AcyclicOn G C)
    (hedges : edgesOnN G C = C.card - 1)
    {v₀ t₀ t₁ t₂ : Fin n} (hvC : v₀ ∉ C)
    (ht01 : G.Adj t₀ t₁) (ht12 : G.Adj t₁ t₂) (ht20 : G.Adj t₂ t₀)
    (hdisj_t : ∀ w ∈ insert v₀ C, w ∉ ({t₀, t₁, t₂} : Finset (Fin n)))
    {z₁ z₂ : Fin n} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C) (hne : z₁ ≠ z₂)
    (hd1 : (C.filter (G.Adj z₁)).card = 1) (hd2 : (C.filter (G.Adj z₂)).card = 1)
    (hv1 : G.Adj v₀ z₁) (hv2 : G.Adj v₀ z₂) : False := by
  classical
  have hnadj : ¬ G.Adj z₁ z₂ := fun hadj =>
    tree_adj_pair_not_full_contra G hC3 hacyc hedges hz₁ hz₂ hadj (by omega) (by omega)
  obtain ⟨ℓ, p, hℓ1, hpC, hp0, hplast, hpAdj⟩ :=
    exists_path_of_edges_eq_pred G C hacyc hedges hz₁ hz₂ hne
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt2
    have hℓ_eq : ℓ = 1 := by omega
    subst hℓ_eq
    have hadj01 := hpAdj ⟨0, by omega⟩
    have h0 : p ⟨0, by omega⟩ = z₁ := hp0
    have h1 : p ⟨1, by omega⟩ = z₂ := hplast
    exact hnadj (h0 ▸ h1 ▸ hadj01)
  obtain ⟨cyc, hcyc_mem, hcyc_adj⟩ :=
    close_path_to_cycle_emb G hℓ2 hvC p hpC hpAdj (hp0.symm ▸ hv1) (hplast.symm ▸ hv2)
  exact hnG3 (saving3_of_tri_and_cycle_ge_four G (by omega) ht01 ht12 ht20 cyc hcyc_adj
    (fun i => hdisj_t (cyc i) (hcyc_mem i)))


lemma span_path_reparam {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C : Finset (Fin n)} (hk1 : 1 ≤ k) (hk_card : k + 1 = C.card) (hacyc : AcyclicOn G C)
    {d_end z_end : Fin n} (p' : Fin C.card ↪ Fin n)
    (hmap' : 𝒢.map           p' = C)
    (hp0' : p' ⟨0, by omega⟩ = d_end)
    (hpl' : p' ⟨C.card - 1, by omega⟩ = z_end)
    (hpAdj' : ∀ i : Fin (C.card - 1), G.Adj (p' ⟨i.1, by omega⟩) (p' ⟨i.1 + 1, by omega⟩)) :
    ∃ p : Fin (k + 1) ↪ Fin n,
      𝒢.map           p = C ∧
      p ⟨0, 𝒬            _⟩ = d_end ∧
      p (Fin.last k) = z_end ∧
      (∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)) ∧
      (C.filter (G.Adj d_end)).card ≤ 1 ∧
      (C.filter (G.Adj z_end)).card ≤ 1 := by
  classical
  let p : Fin (k + 1) ↪ Fin n :=
    ⟨fun i => p' ⟨i.1, by have := i.2; omega⟩, fun i₁ i₂ heq => Fin.ext (Fin.mk.inj (p'.injective heq))⟩
  have hp_map : 𝒢.map           p = C := by
    refine Eq.trans ?_ hmap'
    ext y
    simp only [𝒪             , 𝒩              , true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.1, by have := i.2; omega⟩, hi⟩,
           fun ⟨j, hj⟩ => ⟨⟨j.1, by have := j.2; omega⟩, hj⟩⟩
  have hpC : ∀ j : Fin (k + 1), p j ∈ C := by
    intro j; rw [← hp_map]; exact 𝒯                     p (𝒩               j)
  have hp0 : p ⟨0, 𝒬            _⟩ = d_end := hp0'
  have hpl : p (Fin.last k) = z_end := by
    change p' ⟨k, _⟩ = z_end
    have hidx : (⟨k, by omega⟩ : Fin C.card) = ⟨C.card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hpl'
  have hpAdj : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ) :=
    fun i => hpAdj' ⟨i.1, by have := i.2; omega⟩
  have hd_deg : (C.filter (G.Adj d_end)).card ≤ 1 := by
    have hsub : C.filter (G.Adj d_end) ⊆ {p ⟨1, by omega⟩} := by
      intro y hy
      obtain ⟨hyC, hdy⟩ := 𝒜.mp                 hy
      rw [← hp_map] at hyC
      obtain ⟨j, _, rfl⟩ := 𝒪.mp              hyC
      by_cases hj1 : j.1 = 1
      · exact 𝒞.mpr                    (congrArg p (Fin.ext hj1))
      · exfalso
        have hj0 : j.1 ≠ 0 := fun h0 =>
          (G.ne_of_adj hdy) (hp0.symm.trans (congrArg p (Fin.ext h0.symm)))
        have hj2 : 2 ≤ j.1 := by omega
        let subfn : Fin ((j.1 - 2) + 3) → Fin n := fun i => p ⟨i.1, by have := i.2; have := j.2; omega⟩
        have hsub_inj : 𝓆                  subfn :=
          fun i₁ i₂ heq => Fin.ext (Fin.mk.inj (p.injective heq))
        refine hacyc (j.1 - 2) ⟨subfn, hsub_inj⟩ (fun i => hpC _) (fun i => ?_)
        let nxt : Fin ((j.1 - 2) + 3) := ⟨(i.1 + 1) % ((j.1 - 2) + 3), 𝓀          _ (𝒬            _)⟩
        change G.Adj (subfn i) (subfn nxt)
        by_cases hi : i.1 < j.1
        · have hmod : nxt.1 = i.1 + 1 := 𝓍                (by omega)
          let idx : Fin k := ⟨i.1, by have := j.2; omega⟩
          have e1 : subfn i = p idx.castSucc := rfl
          have e2 : subfn nxt = p idx.succ := congrArg p (Fin.ext hmod)
          rw [e1, e2]; exact hpAdj idx
        · have hieq : i.1 = j.1 := by have := i.2; omega
          have hmod : nxt.1 = 0 := by
            dsimp [nxt]; have : i.1 + 1 = (j.1 - 2) + 3 := by omega
            rw [this, 𝓮           ]
          have e1 : subfn i = p j := congrArg p (Fin.ext hieq)
          have e2 : subfn nxt = d_end := (congrArg p (Fin.ext hmod)).trans hp0
          rw [e1, e2]; exact hdy.symm
    exact (𝒴                   hsub).trans (by simp)
  have hz_deg : (C.filter (G.Adj z_end)).card ≤ 1 := by
    have hsub : C.filter (G.Adj z_end) ⊆ {p ⟨k - 1, by omega⟩} := by
      intro y hy
      obtain ⟨hyC, hzy⟩ := 𝒜.mp                 hy
      rw [← hp_map] at hyC
      obtain ⟨j, _, rfl⟩ := 𝒪.mp              hyC
      by_cases hj1 : j.1 = k - 1
      · exact 𝒞.mpr                    (congrArg p (Fin.ext hj1))
      · exfalso
        have hjk : j.1 ≠ k := fun hk =>
          (G.ne_of_adj hzy) (hpl.symm.trans (congrArg p (Fin.ext hk.symm)))
        have hj_le : j.1 ≤ k - 2 := by have := j.2; omega
        let d := k - j.1
        have hd2 : 2 ≤ d := by omega
        let subfn : Fin ((d - 2) + 3) → Fin n := fun i => p ⟨j.1 + i.1, by have := i.2; omega⟩
        have hsub_inj : 𝓆                  subfn := by
          intro i₁ i₂ heq; have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)
        refine hacyc (d - 2) ⟨subfn, hsub_inj⟩ (fun i => hpC _) (fun i => ?_)
        let nxt : Fin ((d - 2) + 3) := ⟨(i.1 + 1) % ((d - 2) + 3), 𝓀          _ (𝒬            _)⟩
        change G.Adj (subfn i) (subfn nxt)
        by_cases hi : i.1 < d
        · have hmod : nxt.1 = i.1 + 1 := 𝓍                (by omega)
          let idx : Fin k := ⟨j.1 + i.1, by omega⟩
          have e1 : subfn i = p idx.castSucc := rfl
          have e2 : subfn nxt = p idx.succ :=
            congrArg p (Fin.ext (by dsimp [idx]; rw [hmod]; omega))
          rw [e1, e2]; exact hpAdj idx
        · have hieq : i.1 = d := by have := i.2; omega
          have hmod : nxt.1 = 0 := by
            dsimp [nxt]; have : i.1 + 1 = (d - 2) + 3 := by omega
            rw [this, 𝓮           ]
          have e1 : subfn i = z_end := (congrArg p (Fin.ext (by dsimp; omega))).trans hpl
          have e2 : subfn nxt = p j := congrArg p (Fin.ext (by dsimp; rw [hmod]; omega))
          rw [e1, e2]; exact hzy
    exact (𝒴                   hsub).trans (by simp)
  exact ⟨p, hp_map, hp0, hpl, hpAdj, hd_deg, hz_deg⟩

lemma subpath_lt_adj_succ {n ℓ : ℕ} (G : SimpleGraph (Fin n)) {C : Finset (Fin n)}
    (hacyc : AcyclicOn G C) (p : Fin (ℓ + 1) ↪ Fin n) (hpC : ∀ i, p i ∈ C)
    (hpAdj : ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ))
    {idx₁ idx₂ : Fin (ℓ + 1)} (hlt : idx₁.1 < idx₂.1) (hadj : G.Adj (p idx₁) (p idx₂)) :
    idx₁.1 + 1 = idx₂.1 := by
  by_contra hne
  let d := idx₂.1 - idx₁.1
  have hd2 : 2 ≤ d := by omega
  let subfn : Fin ((d - 2) + 3) → Fin n :=
    fun i => p ⟨idx₁.1 + i.1, by have := i.2; have := idx₂.2; omega⟩
  have hsub_inj : 𝓆                  subfn := by
    intro i₁ i₂ heq; have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)
  refine hacyc (d - 2) ⟨subfn, hsub_inj⟩ (fun _ => hpC _) (fun i => ?_)
  let nxt : Fin ((d - 2) + 3) := ⟨(i.1 + 1) % ((d - 2) + 3), 𝓀          _ (𝒬            _)⟩
  change G.Adj (subfn i) (subfn nxt)
  by_cases hi : i.1 < d
  · have hmod : nxt.1 = i.1 + 1 := 𝓍                (by omega)
    let j : Fin ℓ := ⟨idx₁.1 + i.1, by have := idx₂.2; omega⟩
    have e1 : subfn i = p j.castSucc := rfl
    have e2 : subfn nxt = p j.succ :=
      congrArg p (Fin.ext (by dsimp [j]; rw [hmod]; omega))
    rw [e1, e2]; exact hpAdj j
  · have hieq : i.1 = d := by have := i.2; omega
    have hmod : nxt.1 = 0 := by
      dsimp [nxt]; have : i.1 + 1 = (d - 2) + 3 := by omega
      rw [this, 𝓮           ]
    have e1 : subfn i = p idx₂ := congrArg p (Fin.ext (by dsimp; omega))
    have e2 : subfn nxt = p idx₁ := congrArg p (Fin.ext (by dsimp; rw [hmod]; omega))
    rw [e1, e2]; exact hadj.symm

lemma two_del_case_tree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 9 ≤ n) (hmin2 : ∀ x : Fin n, 2 ≤ (𝒢.filter           (G.Adj x)).card)
    (hnG3 : ¬ HasSavingN G 3)
    {v₀ c₀ b₁ b₂ : Fin n} {V₀ F : Finset (Fin n)}
    (hnv₀ : ¬ HasSavingAvoid v₀ G 2)
    (hv₀_max : ∀ v : Fin n, ¬ HasSavingAvoid v G 2 →
      (𝒢.filter           (G.Adj v)).card ≤ (𝒢.filter           (G.Adj v₀)).card)
    (hV₀_def : V₀ = (𝒢           : Finset (Fin n)).erase v₀)
    (hF_def : F = V₀.erase c₀)
    (hF_card : F.card = n - 2)
    (hc₀V₀ : c₀ ∈ V₀) (hb₁F : b₁ ∈ F) (hb₂F : b₂ ∈ F)
    (hcb1 : G.Adj c₀ b₁) (hb12 : G.Adj b₁ b₂) (hb2c : G.Adj b₂ c₀)
    (hvc : v₀ ≠ c₀) (hv₀F : v₀ ∉ F) (hc₀F : c₀ ∉ F)
    (hF_acyc : AcyclicOn G F)
    (hV₀_er_ge : ∀ w ∈ V₀, (V₀.filter (G.Adj w)).card + (n - 4) ≤ edgesOnN G V₀)
    (hdeg_split_v₀ : ∀ w ∈ V₀,
      (𝒢.filter           (G.Adj w)).card ≤ (V₀.filter (G.Adj w)).card + 1 ∧
      ((V₀.filter (G.Adj w)).card ≤ 1 → G.Adj v₀ w))
    (hno_c4_V₀ : ∀ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), 1 ≤ k →
      (∀ i, g i ∈ V₀) →
      ¬ (∀ i : Fin (k + 3), G.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩)))
    (hE₀_split : edgesOnN G V₀ = edgesOnN G F + (V₀.filter (G.Adj c₀)).card)
    (hFc₀_eq : F.filter (G.Adj c₀) = V₀.filter (G.Adj c₀))
    (hEF_tree : edgesOnN G F = n - 3) : False := by
  classical
  have hEF_pred : edgesOnN G F = F.card - 1 := by omega
  have hc₀_ext := tree_ext_deg_le_two G hF_acyc hEF_pred hc₀F
    (fun k g hk1 hg => hno_c4_V₀ k g hk1 (fun i => by
      rcases 𝒥.mp                 (hg i) with h | hiF
      · exact h ▸ hc₀V₀
      · rw [hF_def] at hiF; exact 𝓠                       hiF))
  have hb12_sub : ({b₁, b₂} : Finset (Fin n)) ⊆ F.filter (G.Adj c₀) := by
    intro y hy; simp only [𝒥                , 𝒞                   ] at hy
    rcases hy with rfl | rfl
    · exact 𝒜.mpr                 ⟨hb₁F, hcb1⟩
    · exact 𝒜.mpr                 ⟨hb₂F, hb2c.symm⟩
  have hFc₀_pair : F.filter (G.Adj c₀) = {b₁, b₂} :=
    (𝒾                              hb12_sub (by
      rw [𝒷                (G.ne_of_adj hb12)]; exact hc₀_ext.2)).symm
  have hc₀_degV₀ : (V₀.filter (G.Adj c₀)).card = 2 := by
    rw [← hFc₀_eq, hFc₀_pair, 𝒷                (G.ne_of_adj hb12)]
  have hE₀_eq : edgesOnN G V₀ = n - 1 := by omega
  have hV₀_le3 : ∀ w ∈ V₀, (V₀.filter (G.Adj w)).card ≤ 3 := by
    intro w hw; have := hV₀_er_ge w hw; omega
  have hF_sub_V₀ : F ⊆ V₀ := by rw [hF_def]; exact 𝔇                   _ _
  let D : Finset (Fin n) := {b₁, b₂}
  have hDF : D ⊆ F := by intro y hy; simp [D] at hy; rcases hy with rfl | rfl <;> assumption
  have hDcard : D.card = 2 := 𝒷                (G.ne_of_adj hb12)
  have hDsum : 2 * D.card - 1 ≤ ∑ x ∈ D, (F.filter (G.Adj x)).card := by
    rw [𝓬               (G.ne_of_adj hb12), hDcard]
    have hb1_pos : 1 ≤ (F.filter (G.Adj b₁)).card :=
      𝒸.mpr               ⟨b₂, 𝒜.mpr                 ⟨hb₂F, hb12⟩⟩
    have hb2_pos : 1 ≤ (F.filter (G.Adj b₂)).card :=
      𝒸.mpr               ⟨b₁, 𝒜.mpr                 ⟨hb₁F, hb12.symm⟩⟩
    by_contra hlt3
    exact tree_adj_pair_not_full_contra G (by omega) hF_acyc hEF_pred hb₁F hb₂F hb12 (by omega) (by omega)
  have hth := tree_leaf_and_ham_path G hDF (by omega) (by omega) (by omega) hF_acyc hEF_pred hDsum
  have huniq_leaf : ∀ z₁ ∈ F \ D, ∀ z₂ ∈ F \ D,
      (F.filter (G.Adj z₁)).card = 1 → (F.filter (G.Adj z₂)).card = 1 → z₁ = z₂ := by
    intro z₁ hz1 z₂ hz2 hd1 hd2
    by_contra hne
    have hnc1 : ¬ G.Adj c₀ z₁ := fun ha =>
      (𝒰.mp                hz1).2 (by
        change z₁ ∈ ({b₁, b₂} : Finset (Fin n))
        rw [← hFc₀_pair]; exact 𝒜.mpr                 ⟨(𝒰.mp                hz1).1, ha⟩)
    have hnc2 : ¬ G.Adj c₀ z₂ := fun ha =>
      (𝒰.mp                hz2).2 (by
        change z₂ ∈ ({b₁, b₂} : Finset (Fin n))
        rw [← hFc₀_pair]; exact 𝒜.mpr                 ⟨(𝒰.mp                hz2).1, ha⟩)
    have hd1V₀ : (V₀.filter (G.Adj z₁)).card ≤ 1 := by
      have heq : V₀.filter (G.Adj z₁) = F.filter (G.Adj z₁) := by
        ext y; rw [hF_def]; simp only [𝒜                , 𝒦               ]
        exact ⟨fun ⟨hy, ha⟩ => ⟨⟨fun h => hnc1 (h ▸ ha.symm), hy⟩, ha⟩, fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha⟩⟩
      rw [heq, hd1]
    have hd2V₀ : (V₀.filter (G.Adj z₂)).card ≤ 1 := by
      have heq : V₀.filter (G.Adj z₂) = F.filter (G.Adj z₂) := by
        ext y; rw [hF_def]; simp only [𝒜                , 𝒦               ]
        exact ⟨fun ⟨hy, ha⟩ => ⟨⟨fun h => hnc2 (h ▸ ha.symm), hy⟩, ha⟩, fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha⟩⟩
      rw [heq, hd2]
    have hv1 : G.Adj v₀ z₁ := (hdeg_split_v₀ z₁ (hF_sub_V₀ (𝒱                   hz1))).2 hd1V₀
    have hv2 : G.Adj v₀ z₂ := (hdeg_split_v₀ z₂ (hF_sub_V₀ (𝒱                   hz2))).2 hd2V₀
    have hnadj12 : ¬ G.Adj z₁ z₂ := fun hadj =>
      tree_adj_pair_not_full_contra G (by omega) hF_acyc hEF_pred
        (𝒱                   hz1) (𝒱                   hz2) hadj (by omega) (by omega)
    obtain ⟨ℓ, p, hℓ1, hpF, hp0, hplast, hpAdj⟩ :=
      exists_path_of_edges_eq_pred G F hF_acyc hEF_pred
        (𝒱                   hz1) (𝒱                   hz2) hne
    have hℓ2 : 2 ≤ ℓ := by
      by_contra hlt2
      have hℓ_eq : ℓ = 1 := by omega
      have hadj0 := hpAdj ⟨0, by omega⟩
      have e0 : (⟨0, by omega⟩ : Fin ℓ).castSucc = ⟨0, 𝒬            _⟩ := Fin.ext rfl
      have e1 : (⟨0, by omega⟩ : Fin ℓ).succ = Fin.last ℓ := Fin.ext (by dsimp; omega)
      rw [e0, e1, hp0, hplast] at hadj0
      exact hnadj12 hadj0
    have hboth_or_neither : ∀ {b b' : Fin n}, b ∈ D → b' ∈ D → G.Adj b b' →
        b ∈ 𝒢.map           p → b' ∈ 𝒢.map           p := by
      intro b b' hbD hb'D hbb' hb_on
      by_contra hnb'
      obtain ⟨idx, _, hidx_eq⟩ := 𝒪.mp              hb_on
      have hidx_pos : 0 < idx.1 := by
        by_contra h0; have e : idx = ⟨0, 𝒬            _⟩ := Fin.ext (by dsimp; omega)
        rw [e, hp0] at hidx_eq; exact (𝒰.mp                hz1).2 (hidx_eq ▸ hbD)
      have hidx_lt : idx.1 < ℓ := by
        by_contra hge; have e : idx = Fin.last ℓ := Fin.ext (by have := idx.2; simp; omega)
        rw [e, hplast] at hidx_eq; exact (𝒰.mp                hz2).2 (hidx_eq ▸ hbD)
      let u_prev := p ⟨idx.1 - 1, by omega⟩
      let u_next := p ⟨idx.1 + 1, by omega⟩
      have hb_up : G.Adj b u_prev := by
        have h := hpAdj ⟨idx.1 - 1, by omega⟩
        have e1 : (⟨idx.1 - 1, by omega⟩ : Fin ℓ).succ = idx := Fin.ext (by simp; omega)
        rw [e1, hidx_eq] at h; exact h.symm
      have hb_un : G.Adj b u_next := by
        have h := hpAdj ⟨idx.1, hidx_lt⟩
        have e1 : (⟨idx.1, hidx_lt⟩ : Fin ℓ).castSucc = idx := Fin.ext rfl
        rw [e1, hidx_eq] at h; exact h
      have hb_c0 : G.Adj b c₀ := by
        simp only [D, 𝒥                , 𝒞                   ] at hbD
        rcases hbD with rfl | rfl; exact hcb1.symm; exact hb2c
      have hup_ne_un : u_prev ≠ u_next := fun h => by have := Fin.mk.inj (p.injective h); omega
      have hup_ne_b' : u_prev ≠ b' := fun h => hnb' (h ▸ 𝒯                     p (𝒩               _))
      have hun_ne_b' : u_next ≠ b' := fun h => hnb' (h ▸ 𝒯                     p (𝒩               _))
      have hup_ne_c0 : u_prev ≠ c₀ := fun h => hc₀F (h ▸ hpF _)
      have hun_ne_c0 : u_next ≠ c₀ := fun h => hc₀F (h ▸ hpF _)
      have hb'_ne_c0 : b' ≠ c₀ := fun h => hc₀F (h ▸ hDF hb'D)
      have h4_sub : ({u_prev, u_next, b', c₀} : Finset (Fin n)) ⊆ V₀.filter (G.Adj b) := by
        intro y hy; simp only [𝒥                , 𝒞                   ] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact 𝒜.mpr                 ⟨hF_sub_V₀ (hpF _), hb_up⟩
        · exact 𝒜.mpr                 ⟨hF_sub_V₀ (hpF _), hb_un⟩
        · exact 𝒜.mpr                 ⟨hF_sub_V₀ (hDF hb'D), hbb'⟩
        · exact 𝒜.mpr                 ⟨hc₀V₀, hb_c0⟩
      have h4_card : ({u_prev, u_next, b', c₀} : Finset (Fin n)).card = 4 := by
        rw [𝓃                            (by simp [hup_ne_un, hup_ne_b', hup_ne_c0]),
            𝓃                            (by simp [hun_ne_b', hun_ne_c0]),
            𝒷                hb'_ne_c0]
      have hge4 : 4 ≤ (V₀.filter (G.Adj b)).card := h4_card ▸ 𝒴                   h4_sub
      have hle3 := hV₀_le3 b (hF_sub_V₀ (hDF hbD))
      omega
    by_cases hb1_on : b₁ ∈ 𝒢.map           p
    · have hb2_on := hboth_or_neither (by simp [D]) (by simp [D]) hb12 hb1_on
      obtain ⟨idx₁, _, heq1⟩ := 𝒪.mp              hb1_on
      obtain ⟨idx₂, _, heq2⟩ := 𝒪.mp              hb2_on
      have hidx_ne : idx₁ ≠ idx₂ := fun h => (G.ne_of_adj hb12) (heq1.symm.trans ((congrArg p h).trans heq2))
      have h1_pos : 0 < idx₁.1 := by
        by_contra h0; have e : idx₁ = ⟨0, 𝒬            _⟩ := Fin.ext (by dsimp; omega)
        rw [e, hp0] at heq1; exact (𝒰.mp                hz1).2 (by simp [D, heq1])
      have h2_pos : 0 < idx₂.1 := by
        by_contra h0; have e : idx₂ = ⟨0, 𝒬            _⟩ := Fin.ext (by dsimp; omega)
        rw [e, hp0] at heq2; exact (𝒰.mp                hz1).2 (by simp [D, heq2])
      have h1_lt : idx₁.1 < ℓ := by
        by_contra hge; have e : idx₁ = Fin.last ℓ := Fin.ext (by have := idx₁.2; simp; omega)
        rw [e, hplast] at heq1; exact (𝒰.mp                hz2).2 (by simp [D, heq1])
      have h2_lt : idx₂.1 < ℓ := by
        by_contra hge; have e : idx₂ = Fin.last ℓ := Fin.ext (by have := idx₂.2; simp; omega)
        rw [e, hplast] at heq2; exact (𝒰.mp                hz2).2 (by simp [D, heq2])
      have hp12_adj : G.Adj (p idx₁) (p idx₂) := by rwa [heq1, heq2]
      have hconsec : idx₁.1 + 1 = idx₂.1 ∨ idx₂.1 + 1 = idx₁.1 := by
        rcases lt_trichotomy idx₁.1 idx₂.1 with hlt | heq_v | hgt
        · exact Or.inl (subpath_lt_adj_succ G hF_acyc p hpF hpAdj hlt hp12_adj)
        · exact absurd (Fin.ext heq_v) hidx_ne
        · exact Or.inr (subpath_lt_adj_succ G hF_acyc p hpF hpAdj hgt hp12_adj.symm)
      rcases hconsec with h12 | h21
      · let A₁ := (𝒢.filter           (fun i : Fin (ℓ + 1) => i.1 ≤ idx₁.1)).map p
        let A₂ := (𝒢.filter           (fun i : Fin (ℓ + 1) => idx₂.1 ≤ i.1)).map p
        have hdA : Disjoint A₁ A₂ := by
          rw [𝒳                   ]; intro y hy1 hy2
          obtain ⟨j₁, hj1, rfl⟩ := 𝒪.mp              hy1
          obtain ⟨j₂, hj2, heq⟩ := 𝒪.mp              hy2
          have := Fin.mk.inj (p.injective heq)
          have := (𝒜.mp                 hj1).2; have := (𝒜.mp                 hj2).2; omega
        let p₁ : Fin (idx₁.1 + 1) ↪ Fin n :=
          ⟨fun i => p ⟨i.1, by have := i.2; omega⟩, fun i₁ i₂ heq => Fin.ext (Fin.mk.inj (p.injective heq))⟩
        let p₂ : Fin ((ℓ - idx₂.1) + 1) ↪ Fin n :=
          ⟨fun i => p ⟨idx₂.1 + i.1, by have := i.2; omega⟩, fun i₁ i₂ heq => by
            have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)⟩
        refine hnG3 (two_paths_via_v0_c0_saving3 G (by omega) hdA hvc
          (fun h => by obtain ⟨j, _, hj⟩ := 𝒪.mp              h; exact hv₀F (hj ▸ hpF j))
          (fun h => by obtain ⟨j, _, hj⟩ := 𝒪.mp              h; exact hv₀F (hj ▸ hpF j))
          (fun h => by obtain ⟨j, _, hj⟩ := 𝒪.mp              h; exact hc₀F (hj ▸ hpF j))
          (fun h => by obtain ⟨j, _, hj⟩ := 𝒪.mp              h; exact hc₀F (hj ▸ hpF j))
          p₁ (fun i => 𝒪.mpr              ⟨⟨i.1, by have := i.2; omega⟩,
            𝒜.mpr                 ⟨𝒩               _, by dsimp; omega⟩, rfl⟩)
          (fun i => hpAdj ⟨i.1, by have := i.2; omega⟩)
          p₂ (fun i => 𝒪.mpr              ⟨⟨idx₂.1 + i.1, by have := i.2; omega⟩,
            𝒜.mpr                 ⟨𝒩               _, by dsimp; omega⟩, rfl⟩)
          (fun i => by
            let j : Fin ℓ := ⟨idx₂.1 + i.1, by have := i.2; omega⟩
            have e1 : p₂ i.castSucc = p j.castSucc := congrArg p (Fin.ext rfl)
            have e2 : p₂ i.succ = p j.succ := congrArg p (Fin.ext (by simp [j]; omega))
            rw [e1, e2]; exact hpAdj j)
          (hp0.symm ▸ hv1)
          (by have e : p₁ (Fin.last idx₁.1) = b₁ := (congrArg p (Fin.ext (by simp))).trans heq1; rw [e]; exact hcb1.symm)
          (by have e : p₂ ⟨0, 𝒬            _⟩ = b₂ := (congrArg p (Fin.ext (by simp))).trans heq2; rw [e]; exact hb2c.symm)
          (by have e : p₂ (Fin.last (ℓ - idx₂.1)) = z₂ := (congrArg p (Fin.ext (by simp; omega))).trans hplast; rw [e]; exact hv2.symm))
      · let A₁ := (𝒢.filter           (fun i : Fin (ℓ + 1) => i.1 ≤ idx₂.1)).map p
        let A₂ := (𝒢.filter           (fun i : Fin (ℓ + 1) => idx₁.1 ≤ i.1)).map p
        have hdA : Disjoint A₁ A₂ := by
          rw [𝒳                   ]; intro y hy1 hy2
          obtain ⟨j₁, hj1, rfl⟩ := 𝒪.mp              hy1
          obtain ⟨j₂, hj2, heq⟩ := 𝒪.mp              hy2
          have := Fin.mk.inj (p.injective heq)
          have := (𝒜.mp                 hj1).2; have := (𝒜.mp                 hj2).2; omega
        let p₁ : Fin (idx₂.1 + 1) ↪ Fin n :=
          ⟨fun i => p ⟨i.1, by have := i.2; omega⟩, fun i₁ i₂ heq => Fin.ext (Fin.mk.inj (p.injective heq))⟩
        let p₂ : Fin ((ℓ - idx₁.1) + 1) ↪ Fin n :=
          ⟨fun i => p ⟨idx₁.1 + i.1, by have := i.2; omega⟩, fun i₁ i₂ heq => by
            have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)⟩
        refine hnG3 (two_paths_via_v0_c0_saving3 G (by omega) hdA hvc
          (fun h => by obtain ⟨j, _, hj⟩ := 𝒪.mp              h; exact hv₀F (hj ▸ hpF j))
          (fun h => by obtain ⟨j, _, hj⟩ := 𝒪.mp              h; exact hv₀F (hj ▸ hpF j))
          (fun h => by obtain ⟨j, _, hj⟩ := 𝒪.mp              h; exact hc₀F (hj ▸ hpF j))
          (fun h => by obtain ⟨j, _, hj⟩ := 𝒪.mp              h; exact hc₀F (hj ▸ hpF j))
          p₁ (fun i => 𝒪.mpr              ⟨⟨i.1, by have := i.2; omega⟩,
            𝒜.mpr                 ⟨𝒩               _, by dsimp; omega⟩, rfl⟩)
          (fun i => hpAdj ⟨i.1, by have := i.2; omega⟩)
          p₂ (fun i => 𝒪.mpr              ⟨⟨idx₁.1 + i.1, by have := i.2; omega⟩,
            𝒜.mpr                 ⟨𝒩               _, by dsimp; omega⟩, rfl⟩)
          (fun i => by
            let j : Fin ℓ := ⟨idx₁.1 + i.1, by have := i.2; omega⟩
            have e1 : p₂ i.castSucc = p j.castSucc := congrArg p (Fin.ext rfl)
            have e2 : p₂ i.succ = p j.succ := congrArg p (Fin.ext (by simp [j]; omega))
            rw [e1, e2]; exact hpAdj j)
          (hp0.symm ▸ hv1)
          (by have e : p₁ (Fin.last idx₂.1) = b₂ := (congrArg p (Fin.ext (by simp))).trans heq2; rw [e]; exact hb2c)
          (by have e : p₂ ⟨0, 𝒬            _⟩ = b₁ := (congrArg p (Fin.ext (by simp))).trans heq1; rw [e]; exact hcb1)
          (by have e : p₂ (Fin.last (ℓ - idx₁.1)) = z₂ := (congrArg p (Fin.ext (by simp; omega))).trans hplast; rw [e]; exact hv2.symm))
    · have hnb2_on : b₂ ∉ 𝒢.map           p :=
        fun hb2 => hb1_on (hboth_or_neither (by simp [D]) (by simp [D]) hb12.symm hb2)
      obtain ⟨cyc, hcyc_mem, hcyc_adj⟩ := close_path_to_cycle_emb G hℓ2
        (fun hv => hv₀F (by obtain ⟨j, _, hj⟩ := 𝒪.mp              hv; exact hj ▸ hpF j))
        p (fun i => 𝒯                     p (𝒩               i)) hpAdj (hp0.symm ▸ hv1) (hplast.symm ▸ hv2)
      refine hnG3 (saving3_of_tri_and_cycle_ge_four G (by omega) hcb1 hb12 hb2c cyc hcyc_adj (fun i hi_t => ?_))
      rcases 𝒥.mp                 (hcyc_mem i) with heq | hiP
      · simp only [𝒥                , 𝒞                   ] at hi_t
        rcases hi_t with h | h | h
        · exact hvc (heq.symm.trans h)
        · exact hv₀F (heq.symm ▸ h ▸ hb₁F)
        · exact hv₀F (heq.symm ▸ h ▸ hb₂F)
      · simp only [𝒥                , 𝒞                   ] at hi_t
        rcases hi_t with h | h | h
        · obtain ⟨j, _, hj⟩ := 𝒪.mp              hiP; exact hc₀F (h ▸ hj ▸ hpF j)
        · exact hb1_on (h ▸ hiP)
        · exact hnb2_on (h ▸ hiP)
  obtain ⟨d_end, z_end, p', hdD, hzU, hmap', hp0', hpl', hpAdj'⟩ := hth.2 huniq_leaf
  let k := n - 3
  obtain ⟨p, hp_map, hp0_eq, hpl_eq, hpAdj, _, hz_deg1_F⟩ :=
    span_path_reparam G (k := k) (by omega) (by omega) hF_acyc p' hmap' hp0' hpl' hpAdj'
  have hp_ge2_not_D : ∀ j : Fin (k + 1), 2 ≤ j.1 → p j ∉ D := by
    intro j hj2 hpjD
    have hp0D : p ⟨0, 𝒬            _⟩ ∈ D := hp0_eq.symm ▸ hdD
    have hne0j : p ⟨0, 𝒬            _⟩ ≠ p j := fun h => by have := Fin.mk.inj (p.injective h); omega
    have hadj0j : G.Adj (p ⟨0, 𝒬            _⟩) (p j) := by
      simp only [D, 𝒥                , 𝒞                   ] at hp0D hpjD
      rcases hp0D with h1 | h1 <;> rcases hpjD with h2 | h2
      · exact absurd (h1.trans h2.symm) hne0j
      · rw [h1, h2]; exact hb12
      · rw [h1, h2]; exact hb12.symm
      · exact absurd (h1.trans h2.symm) hne0j
    have hcon := subpath_lt_adj_succ G hF_acyc p
      (fun i => by rw [← hp_map]; exact 𝒯                     p (𝒩               i))
      hpAdj (idx₁ := ⟨0, 𝒬            _⟩) (idx₂ := j) (by dsimp; omega) hadj0j
    dsimp at hcon; omega
  have hnc_zend : ¬ G.Adj c₀ z_end := fun ha =>
    (𝒰.mp                hzU).2 (by
      change z_end ∈ ({b₁, b₂} : Finset (Fin n))
      rw [← hFc₀_pair]; exact 𝒜.mpr                 ⟨(𝒰.mp                hzU).1, ha⟩)
  have hz_deg1_V₀ : (V₀.filter (G.Adj z_end)).card ≤ 1 := by
    have heq : V₀.filter (G.Adj z_end) = F.filter (G.Adj z_end) := by
      ext y; rw [hF_def]; simp only [𝒜                , 𝒦               ]
      exact ⟨fun ⟨hy, ha⟩ => ⟨⟨fun h => hnc_zend (h ▸ ha.symm), hy⟩, ha⟩, fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha⟩⟩
    rwa [heq]
  have hv_pk : G.Adj v₀ (p (Fin.last k)) :=
    hpl_eq.symm ▸ (hdeg_split_v₀ z_end (hF_sub_V₀ (𝒱                   hzU))).2 hz_deg1_V₀
  have hc_p0 : G.Adj c₀ (p ⟨0, 𝒬            _⟩) := by
    rw [hp0_eq]
    simp only [D, 𝒥                , 𝒞                   ] at hdD
    rcases hdD with rfl | rfl; exact hcb1; exact hb2c.symm
  have hp1_no : ¬ G.Adj v₀ (p ⟨1, by omega⟩) := by
    intro hvp1
    let psuf : Fin ((k - 1) + 1) ↪ Fin n :=
      ⟨fun i => p ⟨1 + i.1, by have := i.2; omega⟩, fun i₁ i₂ heq => by
        have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)⟩
    obtain ⟨cyc, _, hcyc_adj⟩ := close_path_to_cycle_emb G (ℓ := k - 1) (by omega) hv₀F psuf
      (fun i => by rw [← hp_map]; exact 𝒯                     p (𝒩               _))
      (fun i => by
        let idx : Fin k := ⟨1 + i.1, by have := i.2; omega⟩
        have e1 : psuf i.castSucc = p idx.castSucc := congrArg p (Fin.ext rfl)
        have e2 : psuf i.succ = p idx.succ := congrArg p (Fin.ext (by simp [idx]; omega))
        rw [e1, e2]; exact hpAdj idx)
      (by have e : psuf ⟨0, 𝒬            _⟩ = p ⟨1, by omega⟩ := congrArg p (Fin.ext (by simp)); rwa [e])
      (by have e : psuf (Fin.last (k - 1)) = p (Fin.last k) := congrArg p (Fin.ext (by simp; omega)); rwa [e])
    exact hnG3 (saving3_of_cycle_ge_six G (by omega) cyc hcyc_adj)
  exact ham_path_endgame_false G (by omega) hnG3 hnv₀ (hmin2 v₀) hv₀_max
    hv₀F hc₀F hvc p hp_map hpAdj hc_p0 hv_pk hp1_no
    (fun y hy hvy => by
      apply hy
      by_cases hyc : y = c₀
      · rw [hyc]; exact 𝒵                      _ _
      · refine 𝒲                        ?_
        rw [hF_def, hV₀_def]
        exact 𝒦.mpr                ⟨hyc, 𝒦.mpr                ⟨(G.ne_of_adj hvy).symm, 𝒩               y⟩⟩)
    hcb1 hb12 hb2c
    (by
      simp only [𝒥                , 𝒞                   ]
      rintro (h | h | h)
      · exact hvc h
      · exact hv₀F (h.symm ▸ hb₁F)
      · exact hv₀F (h.symm ▸ hb₂F))
    (fun j hj2 hjt => by
      simp only [𝒥                , 𝒞                   ] at hjt
      rcases hjt with h | h | h
      · exact hc₀F (h ▸ by rw [← hp_map]; exact 𝒯                     p (𝒩               j))
      · exact hp_ge2_not_D j hj2 (by simp [D, h])
      · exact hp_ge2_not_D j hj2 (by simp [D, h]))

lemma two_del_case_forest2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 9 ≤ n) (hmin2 : ∀ x : Fin n, 2 ≤ (𝒢.filter           (G.Adj x)).card)
    (hnG3 : ¬ HasSavingN G 3)
    {v₀ c₀ b₁ b₂ : Fin n} {V₀ F : Finset (Fin n)}
    (hnv₀ : ¬ HasSavingAvoid v₀ G 2)
    (hv₀_max : ∀ v : Fin n, ¬ HasSavingAvoid v G 2 →
      (𝒢.filter           (G.Adj v)).card ≤ (𝒢.filter           (G.Adj v₀)).card)
    (hV₀_def : V₀ = (𝒢           : Finset (Fin n)).erase v₀)
    (hF_def : F = V₀.erase c₀)
    (hF_card : F.card = n - 2)
    (hc₀V₀ : c₀ ∈ V₀) (hb₁V₀ : b₁ ∈ V₀) (hb₂V₀ : b₂ ∈ V₀)
    (hb₁F : b₁ ∈ F) (hb₂F : b₂ ∈ F)
    (hcb1 : G.Adj c₀ b₁) (hb12 : G.Adj b₁ b₂) (hb2c : G.Adj b₂ c₀)
    (hvc : v₀ ≠ c₀) (hv₀F : v₀ ∉ F) (hc₀F : c₀ ∉ F)
    (hF_acyc : AcyclicOn G F)
    (hV₀_er_ge : ∀ w ∈ V₀, (V₀.filter (G.Adj w)).card + (n - 4) ≤ edgesOnN G V₀)
    (hdeg_split_v₀ : ∀ w ∈ V₀,
      (𝒢.filter           (G.Adj w)).card ≤ (V₀.filter (G.Adj w)).card + 1 ∧
      ((V₀.filter (G.Adj w)).card ≤ 1 → G.Adj v₀ w))
    (hno_c4_V₀ : ∀ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), 1 ≤ k →
      (∀ i, g i ∈ V₀) →
      ¬ (∀ i : Fin (k + 3), G.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩)))
    (hE₀_split : edgesOnN G V₀ = edgesOnN G F + (V₀.filter (G.Adj c₀)).card)
    (hFc₀_eq : F.filter (G.Adj c₀) = V₀.filter (G.Adj c₀))
    (hEF_f2 : edgesOnN G F = n - 4) : False := by
  classical
  have hF_sub_V₀ : F ⊆ V₀ := by rw [hF_def]; exact 𝔇                   _ _
  have hEF_sub2 : edgesOnN G F = F.card - 2 := by omega
  obtain ⟨R₁, R₂, hunion, hdisj, hb₁R₁, hR₂_ne, hcross, hR₁_ed, hR₂_ed⟩ :=
    forest_two_comp_of_edges_eq_sub_two G (by omega) hF_acyc hEF_sub2 hb₁F
  have hR₁_sub : R₁ ⊆ F := hunion ▸ 𝔜                       
  have hR₂_sub : R₂ ⊆ F := hunion ▸ 𝔛                        
  have hb₂R₁ : b₂ ∈ R₁ := by
    have hb₂U : b₂ ∈ R₁ ∪ R₂ := hunion.symm ▸ hb₂F
    rcases 𝓐.mp                hb₂U with h1 | h2
    · exact h1
    · exact absurd hb12 (hcross b₁ hb₁R₁ b₂ h2)
  have hR₁_acyc : AcyclicOn G R₁ := fun k g hg => hF_acyc k g (fun i => hR₁_sub (hg i))
  have hR₂_acyc : AcyclicOn G R₂ := fun k g hg => hF_acyc k g (fun i => hR₂_sub (hg i))
  have hcards : R₁.card + R₂.card = n - 2 := by
    rw [← 𝓈                             hdisj, hunion, hF_card]
  have hc₀_ext1 := tree_ext_deg_le_two G hR₁_acyc hR₁_ed (fun h => hc₀F (hR₁_sub h))
    (fun k g hk1 hg => hno_c4_V₀ k g hk1 (fun i => by
      rcases 𝒥.mp                 (hg i) with h | hi
      · exact h ▸ hc₀V₀
      · exact hF_sub_V₀ (hR₁_sub hi)))
  have hc₀_ext2 := tree_ext_deg_le_two G hR₂_acyc hR₂_ed (fun h => hc₀F (hR₂_sub h))
    (fun k g hk1 hg => hno_c4_V₀ k g hk1 (fun i => by
      rcases 𝒥.mp                 (hg i) with h | hi
      · exact h ▸ hc₀V₀
      · exact hF_sub_V₀ (hR₂_sub hi)))
  have hb12_sub1 : ({b₁, b₂} : Finset (Fin n)) ⊆ R₁.filter (G.Adj c₀) := by
    intro y hy; simp only [𝒥                , 𝒞                   ] at hy
    rcases hy with rfl | rfl
    · exact 𝒜.mpr                 ⟨hb₁R₁, hcb1⟩
    · exact 𝒜.mpr                 ⟨hb₂R₁, hb2c.symm⟩
  have hR₁c₀_pair : R₁.filter (G.Adj c₀) = {b₁, b₂} :=
    (𝒾                              hb12_sub1 (by
      rw [𝒷                (G.ne_of_adj hb12)]; exact hc₀_ext1.2)).symm
  let D₂ := R₂.filter (G.Adj c₀)
  have hD₂R₂ : D₂ ⊆ R₂ := 𝓓                    _ R₂
  have hD₂_le2 : D₂.card ≤ 2 := hc₀_ext2.2
  have hc₀_degV₀ : (V₀.filter (G.Adj c₀)).card = 2 + D₂.card := by
    rw [← hFc₀_eq, ← hunion, 𝔥                  ,
        𝓈                             (Disjoint.mono (𝓓                    _ _) (𝓓                    _ _) hdisj),
        hR₁c₀_pair, 𝒷                (G.ne_of_adj hb12)]
  have hv_of_leaf_R1 : ∀ z ∈ R₁ \ {b₁, b₂}, (R₁.filter (G.Adj z)).card ≤ 1 → G.Adj v₀ z := by
    intro z hz hd1
    have hzR₁ := (𝒰.mp                hz).1
    have hnc : ¬ G.Adj c₀ z := fun ha =>
      (𝒰.mp                hz).2 (by rw [← hR₁c₀_pair]; exact 𝒜.mpr                 ⟨hzR₁, ha⟩)
    have heq : V₀.filter (G.Adj z) = R₁.filter (G.Adj z) := by
      ext y; simp only [𝒜                ]
      constructor
      · rintro ⟨hyV₀, hzy⟩
        have hyc : y ≠ c₀ := fun h => hnc (h ▸ hzy.symm)
        have hyF : y ∈ F := by rw [hF_def]; exact 𝒦.mpr                ⟨hyc, hyV₀⟩
        rcases 𝓐.mp                (hunion.symm ▸ hyF) with h1 | h2
        · exact ⟨h1, hzy⟩
        · exact absurd hzy (hcross z hzR₁ y h2)
      · rintro ⟨hyR₁, hzy⟩; exact ⟨hF_sub_V₀ (hR₁_sub hyR₁), hzy⟩
    exact (hdeg_split_v₀ z (hF_sub_V₀ (hR₁_sub hzR₁))).2 (by rwa [heq])
  have hv_of_leaf_R2 : ∀ z ∈ R₂ \ D₂, (R₂.filter (G.Adj z)).card ≤ 1 → G.Adj v₀ z := by
    intro z hz hd1
    have hzR₂ := (𝒰.mp                hz).1
    have hnc : ¬ G.Adj c₀ z := fun ha => (𝒰.mp                hz).2 (𝒜.mpr                 ⟨hzR₂, ha⟩)
    have heq : V₀.filter (G.Adj z) = R₂.filter (G.Adj z) := by
      ext y; simp only [𝒜                ]
      constructor
      · rintro ⟨hyV₀, hzy⟩
        have hyc : y ≠ c₀ := fun h => hnc (h ▸ hzy.symm)
        have hyF : y ∈ F := by rw [hF_def]; exact 𝒦.mpr                ⟨hyc, hyV₀⟩
        rcases 𝓐.mp                (hunion.symm ▸ hyF) with h1 | h2
        · exact absurd hzy.symm (hcross y h1 z hzR₂)
        · exact ⟨h2, hzy⟩
      · rintro ⟨hyR₂, hzy⟩; exact ⟨hF_sub_V₀ (hR₂_sub hyR₂), hzy⟩
    exact (hdeg_split_v₀ z (hF_sub_V₀ (hR₂_sub hzR₂))).2 (by rwa [heq])
  -- Subcase 2.2a: `D₂.card = 0`
  by_cases hD₂_zero : D₂.card = 0
  · have hD₂_emp : D₂ = ∅ := 𝔈.mp                   hD₂_zero
    have hE₀_eq : edgesOnN G V₀ = n - 2 := by omega
    have hV₀_le2 : ∀ w ∈ V₀, (V₀.filter (G.Adj w)).card ≤ 2 := by
      intro w hw; have := hV₀_er_ge w hw; omega
    have hR₁_card2 : R₁.card = 2 := by
      have hge2 : 2 ≤ R₁.card := by
        calc 2 = ({b₁, b₂} : Finset (Fin n)).card := (𝒷                (G.ne_of_adj hb12)).symm
          _ ≤ R₁.card := 𝒴                   (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption)
      by_contra hne2
      have hge3 : 3 ≤ R₁.card := by omega
      have hd_b1_R1 : (R₁.filter (G.Adj b₁)).card ≤ 1 := by
        have hsub : insert c₀ (R₁.filter (G.Adj b₁)) ⊆ V₀.filter (G.Adj b₁) := by
          intro y hy; rcases 𝒥.mp                 hy with rfl | hy'
          · exact 𝒜.mpr                 ⟨hc₀V₀, hcb1.symm⟩
          · obtain ⟨hyR, ha⟩ := 𝒜.mp                 hy'
            exact 𝒜.mpr                 ⟨hF_sub_V₀ (hR₁_sub hyR), ha⟩
        have hc_nin : c₀ ∉ R₁.filter (G.Adj b₁) := fun h => hc₀F (hR₁_sub (𝒜.mp                 h).1)
        have hle := (𝒴                   hsub).trans (hV₀_le2 b₁ hb₁V₀)
        rw [𝓃                            hc_nin] at hle; omega
      have hd_b2_R1 : (R₁.filter (G.Adj b₂)).card ≤ 1 := by
        have hsub : insert c₀ (R₁.filter (G.Adj b₂)) ⊆ V₀.filter (G.Adj b₂) := by
          intro y hy; rcases 𝒥.mp                 hy with rfl | hy'
          · exact 𝒜.mpr                 ⟨hc₀V₀, hb2c⟩
          · obtain ⟨hyR, ha⟩ := 𝒜.mp                 hy'
            exact 𝒜.mpr                 ⟨hF_sub_V₀ (hR₁_sub hyR), ha⟩
        have hc_nin : c₀ ∉ R₁.filter (G.Adj b₂) := fun h => hc₀F (hR₁_sub (𝒜.mp                 h).1)
        have hle := (𝒴                   hsub).trans (hV₀_le2 b₂ hb₂V₀)
        rw [𝓃                            hc_nin] at hle; omega
      exact tree_adj_pair_not_full_contra G hge3 hR₁_acyc hR₁_ed hb₁R₁ hb₂R₁ hb12 hd_b1_R1 hd_b2_R1
    have hR₂_card : R₂.card = n - 4 := by omega
    have hR₂_ge5 : 5 ≤ R₂.card := by omega
    obtain ⟨d₀, hd₀R₂⟩ := hR₂_ne
    have hth2 := tree_leaf_and_ham_path G (𝓇.mpr                           hd₀R₂)
      (by simp) (by simp) (by rw [𝓥                    ]; omega) hR₂_acyc hR₂_ed
      (by
        rw [𝓥                    , 𝓦                   ]
        exact tree_deg_pos G (by omega) hR₂_acyc hR₂_ed hd₀R₂)
    by_cases h2leaves : ∃ z₁ ∈ R₂ \ {d₀}, ∃ z₂ ∈ R₂ \ {d₀},
        z₁ ≠ z₂ ∧ (R₂.filter (G.Adj z₁)).card = 1 ∧ (R₂.filter (G.Adj z₂)).card = 1
    · obtain ⟨z₁, hz1, z₂, hz2, hne12, hd1, hd2⟩ := h2leaves
      have hz1_sdiff : z₁ ∈ R₂ \ D₂ := by rw [hD₂_emp]; simp [(𝒰.mp                hz1).1]
      have hz2_sdiff : z₂ ∈ R₂ \ D₂ := by rw [hD₂_emp]; simp [(𝒰.mp                hz2).1]
      have hv1 := hv_of_leaf_R2 z₁ hz1_sdiff (by omega)
      have hv2 := hv_of_leaf_R2 z₂ hz2_sdiff (by omega)
      exact two_leaves_in_tree_disj_tri_false G hnG3 (by omega) hR₂_acyc hR₂_ed
        (fun h => hv₀F (hR₂_sub h)) hcb1 hb12 hb2c
        (fun w hw => by
          simp only [𝒥                , 𝒞                   ]
          rcases 𝒥.mp                 hw with hwv | hwR₂
          · rintro (h | h | h)
            · exact hvc (hwv.symm.trans h)
            · exact hv₀F (hwv ▸ h.symm ▸ hb₁F)
            · exact hv₀F (hwv ▸ h.symm ▸ hb₂F)
          · rintro (h | h | h)
            · exact hc₀F (h ▸ hR₂_sub hwR₂)
            · exact 𝒳.mp                    hdisj hb₁R₁ (h ▸ hwR₂)
            · exact 𝒳.mp                    hdisj hb₂R₁ (h ▸ hwR₂))
        (𝒱                   hz1) (𝒱                   hz2) hne12 hd1 hd2 hv1 hv2
    · have huniq : ∀ z₁ ∈ R₂ \ {d₀}, ∀ z₂ ∈ R₂ \ {d₀},
          (R₂.filter (G.Adj z₁)).card = 1 → (R₂.filter (G.Adj z₂)).card = 1 → z₁ = z₂ := by
        intro z₁ hz1 z₂ hz2 hd1 hd2
        by_contra hne; exact h2leaves ⟨z₁, hz1, z₂, hz2, hne, hd1, hd2⟩
      obtain ⟨d_end, z_end, p', hdD, hzU, hmap', hp0', hpl', hpAdj'⟩ := hth2.2 huniq
      let k := R₂.card - 1
      obtain ⟨p, hp_map, hp0_eq, hpl_eq, hpAdj, hd_dend, hd_zend⟩ :=
        span_path_reparam G (k := k) (by omega) (by omega) hR₂_acyc p' hmap' hp0' hpl' hpAdj'
      have hd_in : d_end ∈ R₂ \ D₂ := by
        rw [𝒞                   ] at hdD
        rw [hdD, hD₂_emp]
        exact 𝒰.mpr                ⟨hd₀R₂, 𝔅                   _⟩
      have hz_in : z_end ∈ R₂ \ D₂ := by
        rw [hD₂_emp]; simp [𝒱                   hzU]
      have hv0_d := hv_of_leaf_R2 d_end hd_in hd_dend
      have hv0_z := hv_of_leaf_R2 z_end hz_in hd_zend
      obtain ⟨cyc, _, hcyc_adj⟩ := close_path_to_cycle_emb G (ℓ := k) (by omega)
        (fun h => hv₀F (hR₂_sub h)) p
        (fun i => by rw [← hp_map]; exact 𝒯                     p (𝒩               _))
        hpAdj (hp0_eq.symm ▸ hv0_d) (hpl_eq.symm ▸ hv0_z)
      exact hnG3 (saving3_of_cycle_ge_six G (by omega) cyc hcyc_adj)
  -- Subcase 2.2b: `1 ≤ D₂.card ≤ 2`
  · have hD₂_pos : 1 ≤ D₂.card := by omega
    obtain ⟨d₁, hd₁D₂⟩ := 𝒸.mp               hD₂_pos
    obtain ⟨hd₁R₂, hcd1⟩ := 𝒜.mp                 hd₁D₂
    have hno_v_both : ∀ x₁ ∈ R₁, ∀ x₂ ∈ R₂,
        (x₁ ∉ ({b₁, b₂} : Finset (Fin n)) ∨ x₂ ∉ D₂) →
        G.Adj v₀ x₁ → G.Adj v₀ x₂ → False := by
      intro x₁ hx1 x₂ hx2 hextra hv1 hv2
      obtain ⟨ℓ₁, q₁, hℓ1_1, hℓ1_2, hq1R, hq1_0, hq1_c, hq1Adj⟩ :=
        path_in_R1_to_c0 G hR₁_acyc hR₁_ed hb₁R₁ hb₂R₁ hx1 hcb1 hb12 hb2c
      obtain ⟨ℓ₂, q₂, hℓ2_1, hq2R, hc_q2, hq2_l, hq2Adj⟩ :=
        path_in_R2_from_c0 G hR₂_acyc hR₂_ed hd₁R₂ hx2 hcd1
      have hsum_ge2 : 2 ≤ ℓ₁ + ℓ₂ := by
        rcases hextra with hn1 | hn2
        · have := hℓ1_2 hn1; omega
        · have hne : x₂ ≠ d₁ := fun h => hn2 (h ▸ hd₁D₂)
          have := hℓ2_1 hne; omega
      exact hnG3 (two_paths_via_v0_c0_saving3 G hsum_ge2 hdisj hvc
        (fun h => hv₀F (hR₁_sub h)) (fun h => hv₀F (hR₂_sub h))
        (fun h => hc₀F (hR₁_sub h)) (fun h => hc₀F (hR₂_sub h))
        q₁ hq1R hq1Adj q₂ hq2R hq2Adj
        (hq1_0.symm ▸ hv1) hq1_c hc_q2 (hq2_l.symm ▸ hv2.symm))
    have hR₁_ge2 : 2 ≤ R₁.card := by
      calc 2 = ({b₁, b₂} : Finset (Fin n)).card := (𝒷                (G.ne_of_adj hb12)).symm
        _ ≤ R₁.card := 𝒴                   (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption)
    by_cases hR₁_ge3 : 3 ≤ R₁.card
    · let D₁ : Finset (Fin n) := {b₁, b₂}
      have hD₁R₁ : D₁ ⊆ R₁ := by intro y hy; simp [D₁] at hy; rcases hy with rfl | rfl <;> assumption
      have hD₁_card : D₁.card = 2 := 𝒷                (G.ne_of_adj hb12)
      have hD₁_sum : 2 * D₁.card - 1 ≤ ∑ x ∈ D₁, (R₁.filter (G.Adj x)).card := by
        rw [𝓬               (G.ne_of_adj hb12), hD₁_card]
        have hb1_pos : 1 ≤ (R₁.filter (G.Adj b₁)).card :=
          𝒸.mpr               ⟨b₂, 𝒜.mpr                 ⟨hb₂R₁, hb12⟩⟩
        have hb2_pos : 1 ≤ (R₁.filter (G.Adj b₂)).card :=
          𝒸.mpr               ⟨b₁, 𝒜.mpr                 ⟨hb₁R₁, hb12.symm⟩⟩
        by_contra hlt3
        exact tree_adj_pair_not_full_contra G hR₁_ge3 hR₁_acyc hR₁_ed hb₁R₁ hb₂R₁ hb12 (by omega) (by omega)
      have hth1 := tree_leaf_and_ham_path G hD₁R₁ (by omega) (by omega) (by omega) hR₁_acyc hR₁_ed hD₁_sum
      obtain ⟨z₁_0, hz1_0, hdz1_0⟩ := hth1.1
      have hv_z1_0 : G.Adj v₀ z₁_0 := hv_of_leaf_R1 z₁_0 hz1_0 (by omega)
      have hv_no_R₂ : ∀ x₂ ∈ R₂, ¬ G.Adj v₀ x₂ := fun x₂ hx2 hv2 =>
        hno_v_both z₁_0 (𝒱                   hz1_0) x₂ hx2 (Or.inl (𝒰.mp                hz1_0).2) hv_z1_0 hv2
      have hR₂_ge2 : 2 ≤ R₂.card := by
        by_contra hlt2
        have hR₂_1 : R₂.card = 1 := by have := 𝓵                        hR₂_ne; omega
        have hR₂_eq : R₂ = {d₁} :=
          (𝒾                              (𝓇.mpr                           hd₁R₂) (by simp [hR₂_1])).symm
        have hd1_V₀ : (V₀.filter (G.Adj d₁)).card ≤ 1 := by
          have hsub : V₀.filter (G.Adj d₁) ⊆ {c₀} := by
            intro y hy; obtain ⟨hyV, hay⟩ := 𝒜.mp                 hy
            by_cases hyc : y = c₀
            · exact 𝒞.mpr                    hyc
            · exfalso
              have hyF : y ∈ F := by rw [hF_def]; exact 𝒦.mpr                ⟨hyc, hyV⟩
              rcases 𝓐.mp                (hunion.symm ▸ hyF) with h1 | h2
              · exact hcross y h1 d₁ hd₁R₂ hay.symm
              · rw [hR₂_eq, 𝒞                   ] at h2; exact (G.ne_of_adj hay) h2.symm
          exact (𝒴                   hsub).trans (by simp)
        exact hv_no_R₂ d₁ hd₁R₂ ((hdeg_split_v₀ d₁ (hF_sub_V₀ (hR₂_sub hd₁R₂))).2 hd1_V₀)
      have hD₂_card2 : D₂.card = 2 := by
        by_contra hne2
        have hD₂_1 : D₂.card = 1 := by omega
        have hD₂_eq : D₂ = {d₁} :=
          (𝒾                              (𝓇.mpr                           hd₁D₂) (by simp [hD₂_1])).symm
        have hsum1 : 2 * D₂.card - 1 ≤ ∑ x ∈ D₂, (R₂.filter (G.Adj x)).card := by
          rw [hD₂_eq, 𝓥                    , 𝓦                   ]
          exact tree_deg_pos G hR₂_ge2 hR₂_acyc hR₂_ed hd₁R₂
        have hth2 := tree_leaf_and_ham_path G hD₂R₂ (by omega) (by omega) (by omega) hR₂_acyc hR₂_ed hsum1
        obtain ⟨z₂, hz2, hdz2⟩ := hth2.1
        exact hv_no_R₂ z₂ (𝒱                   hz2) (hv_of_leaf_R2 z₂ hz2 (by omega))
      obtain ⟨p₁_d, p₂_d, hp12_ne, hD₂_pair⟩ := 𝓳.mp                  hD₂_card2
      have hp1_flt := 𝒜.mp                 (hD₂_pair ▸ 𝒵                      p₁_d {p₂_d})
      have hp2_flt := 𝒜.mp                 (hD₂_pair ▸ 𝒲                        (𝓌                         p₂_d))
      have hp12_adj : G.Adj p₁_d p₂_d := hc₀_ext2.1 p₁_d hp1_flt.1 p₂_d hp2_flt.1 hp12_ne hp1_flt.2 hp2_flt.2
      have hR₂_card2 : R₂.card = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ R₂.card := by omega
        have hsum2 : 2 * D₂.card - 1 ≤ ∑ x ∈ D₂, (R₂.filter (G.Adj x)).card := by
          rw [hD₂_pair, 𝓬               hp12_ne, 𝒷                hp12_ne]
          have hp1_pos : 1 ≤ (R₂.filter (G.Adj p₁_d)).card :=
            𝒸.mpr               ⟨p₂_d, 𝒜.mpr                 ⟨hp2_flt.1, hp12_adj⟩⟩
          have hp2_pos : 1 ≤ (R₂.filter (G.Adj p₂_d)).card :=
            𝒸.mpr               ⟨p₁_d, 𝒜.mpr                 ⟨hp1_flt.1, hp12_adj.symm⟩⟩
          by_contra hlt3
          exact tree_adj_pair_not_full_contra G hge3 hR₂_acyc hR₂_ed hp1_flt.1 hp2_flt.1 hp12_adj (by omega) (by omega)
        have hth2 := tree_leaf_and_ham_path G hD₂R₂ (by omega) (by omega) (by omega) hR₂_acyc hR₂_ed hsum2
        obtain ⟨z₂, hz2, hdz2⟩ := hth2.1
        exact hv_no_R₂ z₂ (𝒱                   hz2) (hv_of_leaf_R2 z₂ hz2 (by omega))
      have hR₁_card : R₁.card = n - 4 := by omega
      have hR₁_ge5 : 5 ≤ R₁.card := by omega
      have hdisj_tri2 : ∀ w ∈ insert v₀ R₁, w ∉ ({c₀, p₁_d, p₂_d} : Finset (Fin n)) := by
        intro w hw; simp only [𝒥                , 𝒞                   ]
        rcases 𝒥.mp                 hw with hwv | hwR₁
        · rintro (h | h | h)
          · exact hvc (hwv.symm.trans h)
          · exact hv₀F (hwv ▸ h.symm ▸ hR₂_sub hp1_flt.1)
          · exact hv₀F (hwv ▸ h.symm ▸ hR₂_sub hp2_flt.1)
        · rintro (h | h | h)
          · exact hc₀F (h ▸ hR₁_sub hwR₁)
          · exact 𝒳.mp                    hdisj (h ▸ hwR₁) hp1_flt.1
          · exact 𝒳.mp                    hdisj (h ▸ hwR₁) hp2_flt.1
      have huniq1 : ∀ z₁ ∈ R₁ \ D₁, ∀ z₂ ∈ R₁ \ D₁,
          (R₁.filter (G.Adj z₁)).card = 1 → (R₁.filter (G.Adj z₂)).card = 1 → z₁ = z₂ := by
        intro z₁ hz1 z₂ hz2 hd1 hd2
        by_contra hne
        exact two_leaves_in_tree_disj_tri_false G hnG3 hR₁_ge3 hR₁_acyc hR₁_ed
          (fun h => hv₀F (hR₁_sub h)) hp1_flt.2 hp12_adj hp2_flt.2.symm hdisj_tri2
          (𝒱                   hz1) (𝒱                   hz2) hne hd1 hd2
          (hv_of_leaf_R1 z₁ hz1 (by omega)) (hv_of_leaf_R1 z₂ hz2 (by omega))
      obtain ⟨d_end, z_end, p', hdD, hzU, hmap', hp0', hpl', hpAdj'⟩ := hth1.2 huniq1
      let k := R₁.card - 1
      obtain ⟨p, hp_map, hp0_eq, hpl_eq, hpAdj, _, hz_deg1_R1⟩ :=
        span_path_reparam G (k := k) (by omega) (by omega) hR₁_acyc p' hmap' hp0' hpl' hpAdj'
      have hv_pk : G.Adj v₀ (p (Fin.last k)) := hpl_eq.symm ▸ hv_of_leaf_R1 z_end hzU hz_deg1_R1
      have hc_p0 : G.Adj c₀ (p ⟨0, 𝒬            _⟩) := by
        rw [hp0_eq]
        simp only [D₁, 𝒥                , 𝒞                   ] at hdD
        rcases hdD with rfl | rfl; exact hcb1; exact hb2c.symm
      have hp1_no : ¬ G.Adj v₀ (p ⟨1, by omega⟩) := by
        intro hvp1
        let psuf : Fin ((k - 1) + 1) ↪ Fin n :=
          ⟨fun i => p ⟨1 + i.1, by have := i.2; omega⟩, fun i₁ i₂ heq => by
            have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)⟩
        obtain ⟨cyc, hcyc_mem, hcyc_adj⟩ := close_path_to_cycle_emb G (ℓ := k - 1) (by omega)
          (fun h => hv₀F (hR₁_sub h)) psuf
          (fun i => by rw [← hp_map]; exact 𝒯                     p (𝒩               _))
          (fun i => by
            let idx : Fin k := ⟨1 + i.1, by have := i.2; omega⟩
            have e1 : psuf i.castSucc = p idx.castSucc := congrArg p (Fin.ext rfl)
            have e2 : psuf i.succ = p idx.succ := congrArg p (Fin.ext (by simp [idx]; omega))
            rw [e1, e2]; exact hpAdj idx)
          (by have e : psuf ⟨0, 𝒬            _⟩ = p ⟨1, by omega⟩ := congrArg p (Fin.ext (by simp)); rwa [e])
          (by have e : psuf (Fin.last (k - 1)) = p (Fin.last k) := congrArg p (Fin.ext (by simp; omega)); rwa [e])
        exact hnG3 (saving3_of_tri_and_cycle_ge_four G (by omega) hp1_flt.2 hp12_adj hp2_flt.2.symm
          cyc hcyc_adj (fun i => hdisj_tri2 (cyc i) (hcyc_mem i)))
      exact ham_path_endgame_false G (by omega) hnG3 hnv₀ (hmin2 v₀) hv₀_max
        (fun h => hv₀F (hR₁_sub h)) (fun h => hc₀F (hR₁_sub h)) hvc p hp_map hpAdj hc_p0 hv_pk hp1_no
        (fun y hy hvy => by
          by_cases hyc : y = c₀
          · exact hy (hyc ▸ 𝒵                      _ _)
          · have hyF : y ∈ F := by
              rw [hF_def, hV₀_def]
              exact 𝒦.mpr                ⟨hyc, 𝒦.mpr                ⟨(G.ne_of_adj hvy).symm, 𝒩               y⟩⟩
            rcases 𝓐.mp                (hunion.symm ▸ hyF) with h1 | h2
            · exact hy (𝒲                        h1)
            · exact hv_no_R₂ y h2 hvy)
        hp1_flt.2 hp12_adj hp2_flt.2.symm
        (hdisj_tri2 v₀ (𝒵                      _ _))
        (fun j _ => hdisj_tri2 (p j) (𝒲                       
          (by rw [← hp_map]; exact 𝒯                     p (𝒩               j))))
    · have hR₁_card2 : R₁.card = 2 := by omega
      have hR₂_card : R₂.card = n - 4 := by omega
      have hR₂_ge5 : 5 ≤ R₂.card := by omega
      have hD₂_sum : 2 * D₂.card - 1 ≤ ∑ x ∈ D₂, (R₂.filter (G.Adj x)).card := by
        by_cases hc1 : D₂.card = 1
        · have hD₂_eq : D₂ = {d₁} :=
            (𝒾                              (𝓇.mpr                           hd₁D₂) (by simp [hc1])).symm
          rw [hD₂_eq, 𝓥                    , 𝓦                   ]
          exact tree_deg_pos G (by omega) hR₂_acyc hR₂_ed hd₁R₂
        · have hc2 : D₂.card = 2 := by omega
          obtain ⟨q₁_d, q₂_d, hq12_ne, hD₂_pair⟩ := 𝓳.mp                  hc2
          have hq1 := 𝒜.mp                 (hD₂_pair ▸ 𝒵                      q₁_d {q₂_d})
          have hq2 := 𝒜.mp                 (hD₂_pair ▸ 𝒲                        (𝓌                         q₂_d))
          have hq12_adj := hc₀_ext2.1 q₁_d hq1.1 q₂_d hq2.1 hq12_ne hq1.2 hq2.2
          rw [hD₂_pair, 𝓬               hq12_ne, 𝒷                hq12_ne]
          have hq1_pos : 1 ≤ (R₂.filter (G.Adj q₁_d)).card :=
            𝒸.mpr               ⟨q₂_d, 𝒜.mpr                 ⟨hq2.1, hq12_adj⟩⟩
          have hq2_pos : 1 ≤ (R₂.filter (G.Adj q₂_d)).card :=
            𝒸.mpr               ⟨q₁_d, 𝒜.mpr                 ⟨hq1.1, hq12_adj.symm⟩⟩
          by_contra hlt3
          exact tree_adj_pair_not_full_contra G (by omega) hR₂_acyc hR₂_ed hq1.1 hq2.1 hq12_adj (by omega) (by omega)
      have hth2 := tree_leaf_and_ham_path G hD₂R₂ hD₂_pos hD₂_le2 (by omega) hR₂_acyc hR₂_ed hD₂_sum
      obtain ⟨z₂_0, hz2_0, hdz2_0⟩ := hth2.1
      have hv_z2_0 : G.Adj v₀ z₂_0 := hv_of_leaf_R2 z₂_0 hz2_0 (by omega)
      have hv_no_R₁ : ∀ x₁ ∈ R₁, ¬ G.Adj v₀ x₁ := fun x₁ hx1 hv1 =>
        hno_v_both x₁ hx1 z₂_0 (𝒱                   hz2_0) (Or.inr (𝒰.mp                hz2_0).2) hv1 hv_z2_0
      have hdisj_tri1 : ∀ w ∈ insert v₀ R₂, w ∉ ({c₀, b₁, b₂} : Finset (Fin n)) := by
        intro w hw; simp only [𝒥                , 𝒞                   ]
        rcases 𝒥.mp                 hw with hwv | hwR₂
        · rintro (h | h | h)
          · exact hvc (hwv.symm.trans h)
          · exact hv₀F (hwv ▸ h.symm ▸ hb₁F)
          · exact hv₀F (hwv ▸ h.symm ▸ hb₂F)
        · rintro (h | h | h)
          · exact hc₀F (h ▸ hR₂_sub hwR₂)
          · exact 𝒳.mp                    hdisj hb₁R₁ (h ▸ hwR₂)
          · exact 𝒳.mp                    hdisj hb₂R₁ (h ▸ hwR₂)
      have huniq2 : ∀ z₁ ∈ R₂ \ D₂, ∀ z₂ ∈ R₂ \ D₂,
          (R₂.filter (G.Adj z₁)).card = 1 → (R₂.filter (G.Adj z₂)).card = 1 → z₁ = z₂ := by
        intro z₁ hz1 z₂ hz2 hd1 hd2
        by_contra hne
        exact two_leaves_in_tree_disj_tri_false G hnG3 (by omega) hR₂_acyc hR₂_ed
          (fun h => hv₀F (hR₂_sub h)) hcb1 hb12 hb2c hdisj_tri1
          (𝒱                   hz1) (𝒱                   hz2) hne hd1 hd2
          (hv_of_leaf_R2 z₁ hz1 (by omega)) (hv_of_leaf_R2 z₂ hz2 (by omega))
      obtain ⟨d_end, z_end, p', hdD, hzU, hmap', hp0', hpl', hpAdj'⟩ := hth2.2 huniq2
      let k := R₂.card - 1
      obtain ⟨p, hp_map, hp0_eq, hpl_eq, hpAdj, _, hz_deg1_R2⟩ :=
        span_path_reparam G (k := k) (by omega) (by omega) hR₂_acyc p' hmap' hp0' hpl' hpAdj'
      have hv_pk : G.Adj v₀ (p (Fin.last k)) := hpl_eq.symm ▸ hv_of_leaf_R2 z_end hzU hz_deg1_R2
      have hc_p0 : G.Adj c₀ (p ⟨0, 𝒬            _⟩) := by
        rw [hp0_eq]; exact (𝒜.mp                 hdD).2
      have hp1_no : ¬ G.Adj v₀ (p ⟨1, by omega⟩) := by
        intro hvp1
        let psuf : Fin ((k - 1) + 1) ↪ Fin n :=
          ⟨fun i => p ⟨1 + i.1, by have := i.2; omega⟩, fun i₁ i₂ heq => by
            have := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)⟩
        obtain ⟨cyc, hcyc_mem, hcyc_adj⟩ := close_path_to_cycle_emb G (ℓ := k - 1) (by omega)
          (fun h => hv₀F (hR₂_sub h)) psuf
          (fun i => by rw [← hp_map]; exact 𝒯                     p (𝒩               _))
          (fun i => by
            let idx : Fin k := ⟨1 + i.1, by have := i.2; omega⟩
            have e1 : psuf i.castSucc = p idx.castSucc := congrArg p (Fin.ext rfl)
            have e2 : psuf i.succ = p idx.succ := congrArg p (Fin.ext (by simp [idx]; omega))
            rw [e1, e2]; exact hpAdj idx)
          (by have e : psuf ⟨0, 𝒬            _⟩ = p ⟨1, by omega⟩ := congrArg p (Fin.ext (by simp)); rwa [e])
          (by have e : psuf (Fin.last (k - 1)) = p (Fin.last k) := congrArg p (Fin.ext (by simp; omega)); rwa [e])
        exact hnG3 (saving3_of_tri_and_cycle_ge_four G (by omega) hcb1 hb12 hb2c
          cyc hcyc_adj (fun i => hdisj_tri1 (cyc i) (hcyc_mem i)))
      exact ham_path_endgame_false G (by omega) hnG3 hnv₀ (hmin2 v₀) hv₀_max
        (fun h => hv₀F (hR₂_sub h)) (fun h => hc₀F (hR₂_sub h)) hvc p hp_map hpAdj hc_p0 hv_pk hp1_no
        (fun y hy hvy => by
          by_cases hyc : y = c₀
          · exact hy (hyc ▸ 𝒵                      _ _)
          · have hyF : y ∈ F := by
              rw [hF_def, hV₀_def]
              exact 𝒦.mpr                ⟨hyc, 𝒦.mpr                ⟨(G.ne_of_adj hvy).symm, 𝒩               y⟩⟩
            rcases 𝓐.mp                (hunion.symm ▸ hyF) with h1 | h2
            · exact hv_no_R₁ y h1 hvy
            · exact hy (𝒲                        h2))
        hcb1 hb12 hb2c
        (hdisj_tri1 v₀ (𝒵                      _ _))
        (fun j _ => hdisj_tri1 (p j) (𝒲                       
          (by rw [← hp_map]; exact 𝒯                     p (𝒩               j))))

lemma two_del_of_two_core {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 9 ≤ n) (hmin2 : ∀ x : Fin n, 2 ≤ (𝒢.filter           (G.Adj x)).card)
    (hG2 : HasSavingN G 2) (hnG3 : ¬ HasSavingN G 3)
    (hex_drop : ∃ v : Fin n, ¬ HasSavingAvoid v G 2) :
    ∃ u v : Fin n, u ≠ v ∧
      edgesOnN G (((𝒢           : Finset (Fin n)).erase u).erase v) ≤ n - 5 := by
  classical
  by_contra hno2del
  push Not at hno2del
  have hge_n4 : ∀ u v : Fin n, u ≠ v →
      n - 4 ≤ edgesOnN G (((𝒢           : Finset (Fin n)).erase u).erase v) :=
    fun u v huv => Nat.lt_succ_iff.mp (by have := hno2del u v huv; omega)
  let Bad := (𝒢           : Finset (Fin n)).filter (fun v => ¬ HasSavingAvoid v G 2)
  have hBad_ne : Bad.Nonempty := by
    obtain ⟨v, hv⟩ := hex_drop
    exact ⟨v, 𝒜.mpr                 ⟨𝒩               v, hv⟩⟩
  let degs := Bad.image (fun v => (𝒢.filter           (G.Adj v)).card)
  obtain ⟨v₀, hv₀_Bad, hv₀_deg_eq⟩ := 𝓊.mp                (𝔡               degs (hBad_ne.image _))
  have hnv₀ : ¬ HasSavingAvoid v₀ G 2 := (𝒜.mp                 hv₀_Bad).2
  have hv₀_max : ∀ v : Fin n, ¬ HasSavingAvoid v G 2 →
      (𝒢.filter           (G.Adj v)).card ≤ (𝒢.filter           (G.Adj v₀)).card := by
    intro v hnv
    rw [hv₀_deg_eq]
    exact 𝔢              degs _ (𝓊.mpr                ⟨v, 𝒜.mpr                 ⟨𝒩               v, hnv⟩, rfl⟩)
  set V₀ : Finset (Fin n) := (𝒢           : Finset (Fin n)).erase v₀
  have hV₀_card : V₀.card = n - 1 := by
    rw [𝒿                        (𝒩               v₀), 𝓏              ]
  set E₀ := edgesOnN G V₀
  have hV₀_er_ge : ∀ w ∈ V₀, (V₀.filter (G.Adj w)).card + (n - 4) ≤ E₀ := by
    intro w hw
    have hvw : v₀ ≠ w := (𝒦.mp                hw).1.symm
    have he := edge_erase_eq G V₀ hw
    have hg : n - 4 ≤ edgesOnN G (V₀.erase w) := hge_n4 v₀ w hvw
    change (V₀.filter (G.Adj w)).card + (n - 4) ≤ edgesOnN G V₀
    unfold edgesOnN at hg ⊢
    rw [he]
    omega
  have hdeg_split_v₀ : ∀ w ∈ V₀,
      (𝒢.filter           (G.Adj w)).card ≤ (V₀.filter (G.Adj w)).card + 1 ∧
      ((V₀.filter (G.Adj w)).card ≤ 1 → G.Adj v₀ w) := by
    intro w hw
    have hsub : 𝒢.filter           (G.Adj w) ⊆ insert v₀ (V₀.filter (G.Adj w)) := by
      intro y hy
      have hadj := (𝒜.mp                 hy).2
      by_cases hyv : y = v₀
      · rw [hyv]; exact 𝒵                      _ _
      · exact 𝒲                        (𝒜.mpr                 ⟨𝒦.mpr                ⟨hyv, 𝒩               y⟩, hadj⟩)
    have hle1 : (𝒢.filter           (G.Adj w)).card ≤ (V₀.filter (G.Adj w)).card + 1 :=
      (𝒴                   hsub).trans (𝓗                     _ _)
    refine ⟨hle1, fun hd1 => ?_⟩
    by_contra hnv_w
    have hsub2 : 𝒢.filter           (G.Adj w) ⊆ V₀.filter (G.Adj w) := by
      intro y hy
      have hadj := (𝒜.mp                 hy).2
      refine 𝒜.mpr                 ⟨𝒦.mpr                ⟨?_, 𝒩               y⟩, hadj⟩
      rintro rfl; exact hnv_w hadj.symm
    have := hmin2 w
    have := (𝒴                   hsub2).trans hd1
    omega
  have hV₀_deg_pos : ∀ w ∈ V₀, 1 ≤ (V₀.filter (G.Adj w)).card := by
    intro w hw
    have := hmin2 w
    have := (hdeg_split_v₀ w hw).1
    omega
  by_cases hV₀_acyc : AcyclicOn G V₀
  · have hV₀_ne : V₀.Nonempty := 𝒸.mp               (by omega)
    have hE₀_ub : E₀ ≤ n - 2 := by
      have h := edges_le_pred_of_no_cycle G V₀ hV₀_ne hV₀_acyc
      dsimp [E₀, edgesOnN]; rw [hV₀_card] at h; omega
    obtain ⟨w₀, hw₀⟩ := hV₀_ne
    have hE₀_lb : n - 3 ≤ E₀ := by
      have := hV₀_deg_pos w₀ hw₀; have := hV₀_er_ge w₀ hw₀; omega
    have hsumV₀ := sum_deg_eq_two_mul_edges G V₀
    change ∑ x ∈ V₀, (V₀.filter (G.Adj x)).card = 2 * E₀ at hsumV₀
    by_cases hE₀_n3 : E₀ = n - 3
    · have hall1 : ∀ w ∈ V₀, (V₀.filter (G.Adj w)).card = 1 := by
        intro w hw; have := hV₀_deg_pos w hw; have := hV₀_er_ge w hw; omega
      have hsum1 : ∑ x ∈ V₀, (V₀.filter (G.Adj x)).card = V₀.card := by
        rw [𝔐                rfl hall1, 𝓚               , smul_eq_mul, mul_one]
      omega
    · have hE₀_n2 : E₀ = n - 2 := by omega
      have hle2 : ∀ w ∈ V₀, (V₀.filter (G.Adj w)).card ≤ 2 := by
        intro w hw; have := hV₀_er_ge w hw; omega
      have hpart := card_filter_add_card_filter_not_eq V₀ (fun w => (V₀.filter (G.Adj w)).card = 2)
      set D1 := V₀.filter (fun w => ¬ (V₀.filter (G.Adj w)).card = 2)
      have hD1_ge2 : 2 ≤ D1.card := by
        have hsum_lb : 2 * (V₀.filter (fun w => (V₀.filter (G.Adj w)).card = 2)).card + D1.card ≤
            ∑ x ∈ V₀, (V₀.filter (G.Adj x)).card := by
          have hun : V₀.filter (fun w => (V₀.filter (G.Adj w)).card = 2) ∪ D1 = V₀ := by
            ext x; simp only [D1, 𝓐               , 𝒜                ]; by_cases h : (V₀.filter (G.Adj x)).card = 2 <;> simp [h]
          have hdj : Disjoint (V₀.filter (fun w => (V₀.filter (G.Adj w)).card = 2)) D1 := by
            rw [𝒳                   ]; intro x h1 h2; exact (𝒜.mp                 h2).2 (𝒜.mp                 h1).2
          have hsum_un : ∑ x ∈ V₀.filter (fun w => (V₀.filter (G.Adj w)).card = 2) ∪ D1, (V₀.filter (G.Adj x)).card =
              ∑ x ∈ V₀, (V₀.filter (G.Adj x)).card := by rw [hun]
          rw [← hsum_un, 𝔏                hdj]
          have hs1 : ∑ x ∈ V₀.filter (fun w => (V₀.filter (G.Adj w)).card = 2), (V₀.filter (G.Adj x)).card =
              2 * (V₀.filter (fun w => (V₀.filter (G.Adj w)).card = 2)).card := by
            rw [𝔐                rfl (fun x hx => (𝒜.mp                 hx).2), 𝓚               , smul_eq_mul, mul_comm]
          have hs2 : D1.card ≤ ∑ x ∈ D1, (V₀.filter (G.Adj x)).card := by
            calc D1.card = ∑ _x ∈ D1, 1 := by simp
              _ ≤ ∑ x ∈ D1, (V₀.filter (G.Adj x)).card :=
                𝓡                 (fun x hx => hV₀_deg_pos x (𝒜.mp                 hx).1)
          rw [hs1]
          omega
        rw [hsumV₀, hE₀_n2] at hsum_lb
        omega
      obtain ⟨P2, hP2_sub, hP2_card⟩ := 𝓺                            hD1_ge2
      obtain ⟨x₁, x₂, hx12, rfl⟩ := 𝓳.mp                  hP2_card
      have hx1D := 𝒜.mp                 (hP2_sub (show x₁ ∈ {x₁, x₂} by simp))
      have hx2D := 𝒜.mp                 (hP2_sub (show x₂ ∈ {x₁, x₂} by simp))
      have hd_x1 : (V₀.filter (G.Adj x₁)).card = 1 := by
        have := hV₀_deg_pos x₁ hx1D.1; have := hle2 x₁ hx1D.1; have := hx1D.2; omega
      have hd_x2 : (V₀.filter (G.Adj x₂)).card = 1 := by
        have := hV₀_deg_pos x₂ hx2D.1; have := hle2 x₂ hx2D.1; have := hx2D.2; omega
      have hv_x1 : G.Adj v₀ x₁ := (hdeg_split_v₀ x₁ hx1D.1).2 (by omega)
      have hv_x2 : G.Adj v₀ x₂ := (hdeg_split_v₀ x₂ hx2D.1).2 (by omega)
      have hE₀_pred : edgesOnN G V₀ = V₀.card - 1 := by dsimp [E₀] at hE₀_n2; omega
      obtain ⟨ℓ, p, hℓ1, hpV₀, hp0, hplast, hpAdj⟩ :=
        exists_path_of_edges_eq_pred G V₀ hV₀_acyc hE₀_pred hx1D.1 hx2D.1 hx12
      have hspan := path_spans_of_deg_le_two G hV₀_acyc hE₀_pred hle2 p hℓ1 hpV₀ hpAdj
        (by rw [hp0, hd_x1]) (by rw [hplast, hd_x2])
      have hℓ_eq : ℓ + 1 = n - 1 := by
        have hc := congrArg 𝔔           hspan
        rwa [𝓒              , 𝓏              , hV₀_card] at hc
      obtain ⟨cyc, _, hcyc_adj⟩ := close_path_to_cycle_emb G (by omega) (by simp [V₀]) p hpV₀ hpAdj
        (hp0.symm ▸ hv_x1) (hplast.symm ▸ hv_x2)
      exact hnG3 (saving3_of_cycle_ge_six G (by omega) cyc hcyc_adj)
  · rcases n with _ | m₀
    · omega
    · have hm8 : 8 ≤ m₀ := by omega
      let f₀ : Fin m₀ ↪ Fin (m₀ + 1) := Fin.succAboveEmb v₀
      have hf₀_map : (𝒢           : Finset (Fin m₀)).map f₀ = V₀ := succAboveEmb_univ_map_eq_erase v₀
      let G' : SimpleGraph (Fin m₀) := G.comap f₀
      have hnG'2 : ¬ HasSavingN G' 2 := by
        intro h2
        exact hnv₀ (hasSavingOn_erase_iff_avoid.mp
          (hasSavingOn_of_hasSaving_comap f₀ (fun i => by
            rw [← succAboveEmb_univ_map_eq_erase v₀]
            exact 𝒯                     f₀ (𝒩               i)) h2))
      have hno_c4_V₀ : ∀ (k : ℕ) (g : Fin (k + 3) ↪ Fin (m₀ + 1)), 1 ≤ k →
          (∀ i, g i ∈ V₀) →
          ¬ (∀ i : Fin (k + 3), G.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩)) := by
        intro k g hk1 hgV₀ hgAdj
        refine hnv₀ ⟨[(𝒢.map           g, (k + 3) / 2)], 𝓁                       _ _, ?_, ?_⟩
        · intro p hp
          rw [𝓋                 ] at hp; subst hp
          refine ⟨?_, Or.inr ⟨k, g, rfl, rfl, hgAdj⟩⟩
          intro hv_in
          obtain ⟨i, _, heq⟩ := 𝒪.mp              hv_in
          exact (𝒦.mp                (hgV₀ i)).1 heq
        · simp; omega
      obtain ⟨k₀, hk₀_ex⟩ := Classical.not_forall.mp hV₀_acyc
      obtain ⟨g₀, hg₀_ex⟩ := Classical.not_forall.mp hk₀_ex
      obtain ⟨hg₀V₀, hnn⟩ := Classical.not_imp.mp hg₀_ex
      have hg₀Adj := Classical.not_not.mp hnn
      have hk₀ : k₀ = 0 := by
        by_contra hne0
        exact hno_c4_V₀ k₀ g₀ (by omega) hg₀V₀ hg₀Adj
      subst hk₀
      have hg0_in : ∀ j : Fin 3, g₀ j ∈ 𝒢.map           f₀ := by rw [hf₀_map]; exact hg₀V₀
      let i₀ := Classical.choose (𝒪.mp              (hg0_in 0))
      let i₁ := Classical.choose (𝒪.mp              (hg0_in 1))
      let i₂ := Classical.choose (𝒪.mp              (hg0_in 2))
      have hi₀ : f₀ i₀ = g₀ 0 := (Classical.choose_spec (𝒪.mp              (hg0_in 0))).2
      have hi₁ : f₀ i₁ = g₀ 1 := (Classical.choose_spec (𝒪.mp              (hg0_in 1))).2
      have hi₂ : f₀ i₂ = g₀ 2 := (Classical.choose_spec (𝒪.mp              (hg0_in 2))).2
      have ha01' : G'.Adj i₀ i₁ := by change G.Adj (f₀ i₀) (f₀ i₁); rw [hi₀, hi₁]; simpa using hg₀Adj 0
      have ha12' : G'.Adj i₁ i₂ := by change G.Adj (f₀ i₁) (f₀ i₂); rw [hi₁, hi₂]; simpa using hg₀Adj 1
      have ha20' : G'.Adj i₂ i₀ := by change G.Adj (f₀ i₂) (f₀ i₀); rw [hi₂, hi₀]; simpa using hg₀Adj 2
      obtain ⟨c₀', b₁', b₂', hcb1', hb12', hb2c', hF'_acyc⟩ :=
        exists_hit_vert_of_tri G' hnG'2 ha01' ha12' ha20'
      let c₀ := f₀ c₀'; let b₁ := f₀ b₁'; let b₂ := f₀ b₂'
      have hc₀V₀ : c₀ ∈ V₀ := by rw [← hf₀_map]; exact 𝒯                     f₀ (𝒩               _)
      have hb₁V₀ : b₁ ∈ V₀ := by rw [← hf₀_map]; exact 𝒯                     f₀ (𝒩               _)
      have hb₂V₀ : b₂ ∈ V₀ := by rw [← hf₀_map]; exact 𝒯                     f₀ (𝒩               _)
      have hcb1 : G.Adj c₀ b₁ := hcb1'
      have hb12 : G.Adj b₁ b₂ := hb12'
      have hb2c : G.Adj b₂ c₀ := hb2c'
      have hvc : v₀ ≠ c₀ := (𝒦.mp                hc₀V₀).1.symm
      set F : Finset (Fin (m₀ + 1)) := V₀.erase c₀
      have hF_card : F.card = m₀ - 1 := by
        rw [𝒿                        hc₀V₀, hV₀_card]; omega
      have hb₁F : b₁ ∈ F := 𝒦.mpr                ⟨fun h => (G.ne_of_adj hcb1) h.symm, hb₁V₀⟩
      have hb₂F : b₂ ∈ F := 𝒦.mpr                ⟨G.ne_of_adj hb2c, hb₂V₀⟩
      have hv₀F : v₀ ∉ F := fun h => (𝒦.mp                (𝓠                       h)).1 rfl
      have hc₀F : c₀ ∉ F := fun h => (𝒦.mp                h).1 rfl
      have hF_acyc : AcyclicOn G F := by
        intro k g hgF hgAdj
        have hg_map : ∀ j : Fin (k + 3), g j ∈ 𝒢.map           f₀ := by
          intro j; rw [hf₀_map]; exact 𝓠                       (hgF j)
        let gfn : Fin (k + 3) → Fin m₀ := fun j => Classical.choose (𝒪.mp              (hg_map j))
        have hgfn_inj : 𝓆                  gfn := by
          intro j₁ j₂ heq
          have e1 := (Classical.choose_spec (𝒪.mp              (hg_map j₁))).2
          have e2 := (Classical.choose_spec (𝒪.mp              (hg_map j₂))).2
          exact g.injective (e1.symm.trans ((congrArg f₀ heq).trans e2))
        refine hF'_acyc k ⟨gfn, hgfn_inj⟩ (fun j => ?_) (fun j => ?_)
        · refine 𝒦.mpr                ⟨fun h => ?_, 𝒩               _⟩
          have e := (Classical.choose_spec (𝒪.mp              (hg_map j))).2
          exact (𝒦.mp                (hgF j)).1 (e.symm.trans (congrArg f₀ h))
        · change G.Adj (f₀ (gfn j)) (f₀ (gfn ⟨(j.1 + 1) % (k + 3), 𝓀          _ (𝒬            _)⟩))
          dsimp only [gfn]
          rw [(Classical.choose_spec (𝒪.mp              (hg_map j))).2,
              (Classical.choose_spec (𝒪.mp              (hg_map _))).2]
          exact hgAdj j
      set EF := edgesOnN G F
      have hEF_ub : EF ≤ m₀ - 2 := by
        have h := edges_le_pred_of_no_cycle G F ⟨b₁, hb₁F⟩ hF_acyc
        dsimp [EF, edgesOnN]; rw [hF_card] at h; omega
      have hEF_lb : m₀ - 3 ≤ EF := by
        have hg := hge_n4 v₀ c₀ hvc
        dsimp [EF, F, V₀] at hg ⊢; omega
      have hE₀_split : E₀ = EF + (V₀.filter (G.Adj c₀)).card := edge_erase_eq G V₀ hc₀V₀
      have hFc₀_eq : F.filter (G.Adj c₀) = V₀.filter (G.Adj c₀) := by
        ext y; simp only [F, 𝒜                , 𝒦               ]
        exact ⟨fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha⟩, fun ⟨hy, ha⟩ => ⟨⟨(G.ne_of_adj ha).symm, hy⟩, ha⟩⟩
      by_cases hEF_tree : EF = m₀ - 2
      · exact two_del_case_tree G hn hmin2 hnG3 (V₀ := V₀) (F := F) hnv₀ hv₀_max rfl rfl
          (by rw [hF_card]; omega)
          hc₀V₀ hb₁F hb₂F hcb1 hb12 hb2c hvc hv₀F hc₀F hF_acyc hV₀_er_ge hdeg_split_v₀
          hno_c4_V₀ hE₀_split hFc₀_eq (by change EF = m₀ + 1 - 3; omega)
      · exact two_del_case_forest2 G hn hmin2 hnG3 (V₀ := V₀) (F := F) hnv₀ hv₀_max rfl rfl
          (by rw [hF_card]; omega)
          hc₀V₀ hb₁V₀ hb₂V₀ hb₁F hb₂F hcb1 hb12 hb2c hvc hv₀F hc₀F hF_acyc hV₀_er_ge hdeg_split_v₀
          hno_c4_V₀ hE₀_split hFc₀_eq (by change EF = m₀ + 1 - 4; omega)

theorem sigma_two_nonred_complLiftable
    (h8 : ∀ G₈ : SimpleGraph (Fin 8), HasSavingN G₈ 2 → ¬ HasSavingN G₈ 3 → ComplLiftableN G₈ᶜ 4) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 8 ≤ n →
      HasSavingN G 2 → ¬ HasSavingN G 3 →
      (n = 8 ∨ ∃ v₀ : Fin n, ¬ HasSavingAvoid v₀ G 2) →
      ComplLiftableN Gᶜ (n - 4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hn8 hG2 hnG3 hcond
    classical
    by_cases hn_eq8 : n = 8
    · subst hn_eq8
      exact h8 G hG2 hnG3
    · rcases n with _ | m
      · omega
      · have hm8 : 8 ≤ m := by omega
        obtain ⟨v₀, hnv₀⟩ : ∃ v₀ : Fin (m + 1), ¬ HasSavingAvoid v₀ G 2 := by
          rcases hcond with h | hex
          · omega
          · exact hex
        by_cases hlow : ∃ x : Fin (m + 1), (𝒢.filter           (G.Adj x)).card ≤ 1
        · obtain ⟨x, hxdeg⟩ := hlow
          let f : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb x
          have hf_map : (𝒢           : Finset (Fin m)).map f =
              (𝒢           : Finset (Fin (m + 1))).erase x := succAboveEmb_univ_map_eq_erase x
          let G' : SimpleGraph (Fin m) := G.comap f
          have hG2_er := hasSavingOn_erase_of_deg_le_one G hxdeg (hasSavingOn_univ_iff.mpr hG2)
          have hG'2 : HasSavingN G' 2 := hasSaving_comap_of_hasSavingOn f hf_map hG2_er
          have hnG'3 : ¬ HasSavingN G' 3 := fun hs3 =>
            hnG3 (hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap f (fun _ => 𝒩               _) hs3))
          have hcond' : m = 8 ∨ ∃ w₀ : Fin m, ¬ HasSavingAvoid w₀ G' 2 := by
            by_cases hm_eq8 : m = 8
            · exact Or.inl hm_eq8
            · right
              have hvx : v₀ ≠ x := fun h => hnv₀ (hasSavingOn_erase_iff_avoid.mp (h ▸ hG2_er))
              have hv_in : v₀ ∈ 𝒢.map           f := by
                rw [hf_map]; exact 𝒦.mpr                ⟨hvx, 𝒩               v₀⟩
              obtain ⟨w₀, _, hw₀_eq⟩ := 𝒪.mp              hv_in
              refine ⟨w₀, fun hw2 => ?_⟩
              obtain ⟨L, hpw, hall, hsum⟩ := hw2
              refine hnv₀ ⟨L.map (fun p => (p.1.map f, p.2)), ?_, ?_, ?_⟩
              · rw [𝓷                ]; refine hpw.imp ?_; intro a b hd; exact (𝓲                   f).mpr hd
              · intro q hq
                obtain ⟨p, hp, rfl⟩ := 𝓭.mp            hq
                refine ⟨?_, isElem_map_of_comap f (hall p hp).2⟩
                intro hv_mem
                obtain ⟨j, hj, heq⟩ := 𝒪.mp              hv_mem
                have hjw : j = w₀ := f.injective (heq.trans hw₀_eq.symm)
                exact (hall p hp).1 (hjw ▸ hj)
              · rw [𝔂           ]; exact hsum
          have hih := ih m (𝓫                m) G' hm8 hG'2 hnG'3 hcond'
          have hlift := complLiftableN_lift_of_deg_le_one G hxdeg (by omega : 4 ≤ m - 4) hih
          have heq_sub : m - 4 + 1 = m + 1 - 4 := by omega
          rwa [heq_sub] at hlift
        · have hmin2 : ∀ x : Fin (m + 1), 2 ≤ (𝒢.filter           (G.Adj x)).card := by
            intro x; by_contra hlt; exact hlow ⟨x, by omega⟩
          obtain ⟨u, v, huv, h2del⟩ := two_del_of_two_core G (by omega) hmin2 hG2 hnG3 ⟨v₀, hnv₀⟩
          exact complLiftableN_of_two_del G (by omega) huv h2del

theorem h2_of_base8
    (h8 : ∀ G₈ : SimpleGraph (Fin 8), HasSavingN G₈ 2 → ¬ HasSavingN G₈ 3 → ComplLiftableN G₈ᶜ 4) :
    OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H2 := by
  unfold OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H2
  intro n G hn9
  dsimp only
  intro hG2 hnG3 hex_drop
  exact hasSavingN_of_complLiftableN
    (sigma_two_nonred_complLiftable h8 n G (by omega) hG2 hnG3 (Or.inr hex_drop))

end OMA.H2Proof

theorem OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H2 :=
  OMA.H2Proof.h2_of_base8 (fun G₈ hG2 hnG3 =>
    let ⟨L, hpw, hall, hsum⟩ := OMA.H1Proof.sigma_two_compl_eight G₈ hG2 hnG3
    ⟨L, hpw, hall, hsum⟩)
