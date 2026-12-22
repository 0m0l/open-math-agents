import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1
-- Credit: @BeiningWu
-- H1 := ∀ (g : Graph) (t : Support) (l r : Graph), Interior g t →     MatchingOf g t l → MatchingOf g t r → Disjoint l r → MarkedChart g t l r

namespace OMA.MarkedChartProof

open Finset

abbrev Support := Finset (Fin 8)
abbrev Graph := Finset Support

def Interior (g : Graph) (t : Support) : Prop :=
  g.card = 16 ∧ t.card = 3 ∧
  (∀ e ∈ g, e.card = 2 ∧ (e ∩ t).card ≤ 1) ∧
  ∀ i : Fin 8, (g.filter fun e => i ∈ e).card = 4

def MatchingOf (g : Graph) (t : Support) (m : Graph) : Prop :=
  m ⊆ g ∧ m.card = 2 ∧ (∀ e ∈ m, Disjoint e t) ∧
  ∀ e ∈ m, ∀ f ∈ m, e ≠ f → Disjoint e f

theorem exterior_eq_union {g l r : Graph} {t : Support}
    (hg : Interior g t) (hl : MatchingOf g t l) (hr : MatchingOf g t r)
    (hd : Disjoint l r) : g.filter (fun e => Disjoint e t) = l ∪ r := by
  classical
  obtain ⟨hgcard, htcard, hedges, hdegree⟩ := hg
  let atVertex := fun x : Fin 8 => g.filter (fun e => x ∈ e)
  have hdis : (t : Set (Fin 8)).PairwiseDisjoint atVertex := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro e hex hey
    obtain ⟨heg, hxe⟩ := mem_filter.mp hex
    obtain ⟨_, hye⟩ := mem_filter.mp hey
    have hsub : ({x, y} : Support) ⊆ e ∩ t := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hxe, hx⟩
      · exact mem_inter.mpr ⟨hye, hy⟩
    have hle := card_le_card hsub
    rw [card_pair hxy] at hle
    exact (Nat.not_succ_le_self 1) (hle.trans (hedges e heg).2)
  have hcross : t.biUnion atVertex = g.filter (fun e => ¬ Disjoint e t) := by
    ext e
    constructor
    · intro he
      obtain ⟨x, hxt, he⟩ := mem_biUnion.mp he
      obtain ⟨heg, hxe⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨heg, not_disjoint_iff_nonempty_inter.mpr
        ⟨x, mem_inter.mpr ⟨hxe, hxt⟩⟩⟩
    · intro he
      obtain ⟨heg, hnd⟩ := mem_filter.mp he
      obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp hnd
      obtain ⟨hxe, hxt⟩ := mem_inter.mp hx
      exact mem_biUnion.mpr ⟨x, hxt, mem_filter.mpr ⟨heg, hxe⟩⟩
  have hcrossCard : (g.filter fun e => ¬ Disjoint e t).card = 12 := by
    rw [← hcross, card_biUnion hdis]
    simp [atVertex, hdegree, htcard]
  have hpartition := card_filter_add_card_filter_not (s := g) (fun e => Disjoint e t)
  have houtsideCard : (g.filter fun e => Disjoint e t).card = 4 := by omega
  have hunionCard : (l ∪ r).card = 4 := by
    rw [card_union_of_disjoint hd, hl.2.1, hr.2.1]
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [houtsideCard, hunionCard])
  intro e he
  rcases mem_union.mp he with he | he
  · exact mem_filter.mpr ⟨hl.1 he, hl.2.2.1 e he⟩
  · exact mem_filter.mpr ⟨hr.1 he, hr.2.2.1 e he⟩

theorem covered_outside {g l r : Graph} {t : Support} {x : Fin 8}
    (hg : Interior g t) (hout : g.filter (fun e => Disjoint e t) = l ∪ r)
    (hxt : x ∉ t) : ∃ e ∈ l ∪ r, x ∈ e := by
  classical
  by_contra! huncovered
  have hsub : (g.filter fun e => x ∈ e) ⊆ t.image (fun y => {y, x}) := by
    intro e he
    obtain ⟨heg, hxe⟩ := mem_filter.mp he
    have hnd : ¬ Disjoint e t := by
      intro hd
      apply huncovered e _ hxe
      rw [← hout]
      exact mem_filter.mpr ⟨heg, hd⟩
    obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.mp hnd
    obtain ⟨hye, hyt⟩ := mem_inter.mp hy
    have hyx : y ≠ x := fun heq => hxt (heq ▸ hyt)
    apply mem_image.mpr
    refine ⟨y, hyt, eq_of_subset_of_card_le ?_ ?_⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hye
      · exact hxe
    · rw [card_pair hyx, (hg.2.2.1 e heg).1]
  have hc := (card_le_card hsub).trans card_image_le
  rw [hg.2.2.2 x, hg.2.1] at hc
  omega

end OMA.MarkedChartProof

open Finset

private theorem pairAt {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hS : S.card = 2) (hx : x ∈ S) : ∃ y, x ≠ y ∧ S = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hS
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨v, huv, rfl⟩
  · exact ⟨u, huv.symm, by rw [pair_comm]⟩

theorem alternatingPath {α : Type*} [DecidableEq α] (X : Finset α)
    (l r : Finset (Finset α)) (hX : X.card = 5) (hl : l.card = 2) (hr : r.card = 2)
    (hlr : Disjoint l r) (edges : ∀ E ∈ l ∪ r, E.card = 2 ∧ E ⊆ X)
    (left : ∀ E ∈ l, ∀ F ∈ l, E ≠ F → Disjoint E F)
    (right : ∀ E ∈ r, ∀ F ∈ r, E ≠ F → Disjoint E F)
    (cover : ∀ x ∈ X, ∃ E ∈ l ∪ r, x ∈ E) :
    ∃ a b c d e : α, X = {a,b,c,d,e} ∧ l = {{a,b},{c,d}} ∧ r = {{b,c},{d,e}} ∧
      ([a,b,c,d,e] : List α).Nodup := by
  classical
  let L := l.biUnion id
  have edge_l {E} (hE : E ∈ l) := edges E (mem_union_left r hE)
  have edge_r {E} (hE : E ∈ r) := edges E (mem_union_right l hE)
  have l_mem {x} : x ∈ L ↔ ∃ E ∈ l, x ∈ E := mem_biUnion
  have l_subset : L ⊆ X := by
    intro x hx
    obtain ⟨E, hE, hxE⟩ := l_mem.mp hx
    exact (edge_l hE).2 hxE
  have l_size : L.card = 4 := by
    obtain ⟨U, V, hUV, hL⟩ := card_eq_two.mp hl
    have hU : U ∈ l := hL.symm ▸ mem_insert_self U {V}
    have hV : V ∈ l := hL.symm ▸ mem_insert_of_mem (mem_singleton_self V)
    change (l.biUnion id).card = 4
    rw [hL, biUnion_insert, singleton_biUnion]
    change (U ∪ V).card = 4
    rw [card_union_of_disjoint (left U hU V hV hUV), (edge_l hU).1, (edge_l hV).1]
  obtain ⟨e, he⟩ := card_eq_one.mp (show (X \ L).card = 1 by
    rw [card_sdiff_of_subset l_subset, hX, l_size])
  have heX : e ∈ X := (mem_sdiff.mp (he.symm ▸ mem_singleton_self e)).1
  have heL : e ∉ L := (mem_sdiff.mp (he.symm ▸ mem_singleton_self e)).2
  have in_l {x} (hx : x ∈ X) (hne : x ≠ e) : x ∈ L := by
    by_contra hn
    have : x ∈ X \ L := mem_sdiff.mpr ⟨hx, hn⟩
    rw [he, mem_singleton] at this
    exact hne this
  obtain ⟨E, hEunion, heE⟩ := cover e heX
  have hE : E ∈ r := by
    rcases mem_union.mp hEunion with hEl | hEr
    · exact (heL (l_mem.mpr ⟨E, hEl, heE⟩)).elim
    · exact hEr
  obtain ⟨F, hEF, hR⟩ := pairAt hr hE
  have hF : F ∈ r := hR.symm ▸ mem_insert_of_mem (mem_singleton_self F)
  obtain ⟨d, hed, hEd⟩ := pairAt (edge_r hE).1 heE
  have hdE : d ∈ E := hEd.symm ▸ mem_insert_of_mem (mem_singleton_self d)
  obtain ⟨V, hV, hdV⟩ := l_mem.mp (in_l ((edge_r hE).2 hdE) hed.symm)
  obtain ⟨U, hVU, hL⟩ := pairAt hl hV
  have hU : U ∈ l := hL.symm ▸ mem_insert_of_mem (mem_singleton_self U)
  obtain ⟨c, hdc, hVd⟩ := pairAt (edge_l hV).1 hdV
  have hDisjoint := disjoint_left.mp (right E hE F hF hEF)
  have f_case {x} (hx : x ∈ F) : x ∈ U ∨ x = c := by
    have hxe : x ≠ e := fun h => hDisjoint (h ▸ heE) hx
    have hxd : x ≠ d := fun h => hDisjoint (h ▸ hdE) hx
    obtain ⟨Q, hQ, hxQ⟩ := l_mem.mp (in_l ((edge_r hF).2 hx) hxe)
    rw [hL, mem_insert, mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · rw [hVd, mem_insert, mem_singleton] at hxQ
      exact Or.inr (hxQ.resolve_left hxd)
    · exact Or.inl hxQ
  have hcF : c ∈ F := by
    by_contra hc
    have hsub : F ⊆ U := by
      intro x hx
      exact (f_case hx).resolve_right (fun h => hc (h ▸ hx))
    have same : F = U := eq_of_subset_of_card_le hsub (by rw [(edge_r hF).1, (edge_l hU).1])
    exact disjoint_left.mp hlr hU (same ▸ hF)
  obtain ⟨b, hcb, hFc⟩ := pairAt (edge_r hF).1 hcF
  have hbU : b ∈ U :=
    (f_case (hFc.symm ▸ mem_insert_of_mem (mem_singleton_self b))).resolve_right hcb.symm
  obtain ⟨a, _, hUb⟩ := pairAt (edge_l hU).1 hbU
  have hElems : X = {a,b,c,d,e} := by
    ext x
    constructor
    · intro hx
      by_cases hxe : x = e
      · simp [hxe]
      · obtain ⟨Q, hQ, hxQ⟩ := l_mem.mp (in_l hx hxe)
        rw [hL, mem_insert, mem_singleton] at hQ
        rcases hQ with rfl | rfl
        · simp only [hVd, mem_insert, mem_singleton] at hxQ
          simp only [mem_insert, mem_singleton]
          tauto
        · simp only [hUb, mem_insert, mem_singleton] at hxQ
          simp only [mem_insert, mem_singleton]
          tauto
    · simp only [mem_insert, mem_singleton]
      have haX : a ∈ X := (edge_l hU).2 (hUb.symm ▸ mem_insert_of_mem (mem_singleton_self a))
      have hbX : b ∈ X := (edge_l hU).2 hbU
      have hcX : c ∈ X := (edge_r hF).2 hcF
      have hdX : d ∈ X := (edge_r hE).2 hdE
      rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  refine ⟨a, b, c, d, e, hElems, ?_, ?_, ?_⟩
  · rw [hL, hVd, hUb, pair_comm d c, pair_comm b a, pair_comm]
  · rw [hR, hEd, hFc, pair_comm e d, pair_comm c b, pair_comm]
  · change ((([a,b,c,d,e] : List α) : Multiset α)).Nodup
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change ([a,b,c,d,e] : List α).toFinset.card = 5
    simpa using hElems ▸ hX

namespace OMA.MarkedChartProof

open Finset

theorem exterior_order {g l r : Graph} {t : Support}
    (hg : Interior g t) (hl : MatchingOf g t l) (hr : MatchingOf g t r)
    (hd : Disjoint l r) :
    ∃ a b c d e : Fin 8, univ \ t = {a,b,c,d,e} ∧
      l = {{a,b},{c,d}} ∧ r = {{b,c},{d,e}} ∧
      ([a,b,c,d,e] : List (Fin 8)).Nodup ∧
      g.filter (fun q => Disjoint q t) = {{a,b},{b,c},{c,d},{d,e}} := by
  let X : Support := univ \ t
  have hX : X.card = 5 := by
    change (univ \ t).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hg.2.1]
  have hout := exterior_eq_union hg hl hr hd
  have hedges (q : Support) (hq : q ∈ l ∪ r) : q.card = 2 ∧ q ⊆ X := by
    rw [← hout] at hq
    obtain ⟨hqg, hqt⟩ := mem_filter.mp hq
    refine ⟨(hg.2.2.1 q hqg).1, ?_⟩
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun hxt => disjoint_left.mp hqt hx hxt⟩
  have hcover (x : Fin 8) (hx : x ∈ X) : ∃ q ∈ l ∪ r, x ∈ q :=
    covered_outside hg hout (mem_sdiff.mp hx).2
  obtain ⟨a,b,c,d,e,hs,hL,hR,hn⟩ :=
    alternatingPath X l r hX hl.2.1 hr.2.1 hd hedges hl.2.2.2 hr.2.2.2 hcover
  refine ⟨a,b,c,d,e,hs,hL,hR,hn,?_⟩
  rw [hout,hL,hR]
  ext q
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

end OMA.MarkedChartProof

namespace Erdos723Cross
open Finset

abbrev Vertex := Fin 8
abbrev Support := Finset Vertex
abbrev Graph := Finset Support

def nbr (g : Graph) (v : Vertex) (s : Support) : Support :=
  s.filter fun w => w ≠ v ∧ ({v,w} : Support) ∈ g

lemma mem_nbr {g : Graph} {v w : Vertex} {s : Support} :
    w ∈ nbr g v s ↔ w ∈ s ∧ w ≠ v ∧ ({v,w} : Support) ∈ g := by
  simp [nbr]

lemma pair_iff {v w x y : Vertex} (hvw : v ≠ w) :
    ({v,w} : Support) = {x,y} ↔ (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
  constructor
  · intro h
    have hv : v ∈ ({x,y} : Support) := h ▸ (by simp)
    have hw : w ∈ ({x,y} : Support) := h ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hv hw
    grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm ..

lemma nbr_degree {g : Graph} (hEdges : ∀ q ∈ g, (q : Support).card = 2)
    (hDeg : ∀ i : Vertex, (g.filter fun e => i ∈ e).card = 4) (v : Vertex) :
    (nbr g v univ).card = 4 := by
  have hi : Set.InjOn (fun w : Vertex => ({v,w} : Support)) (nbr g v univ) := by
    intro x hx y _ hxy
    have hn := (mem_nbr.mp hx).2.1
    rcases (pair_iff hn.symm).mp hxy with h | h
    · exact h.2
    · exact (hn h.2).elim
  have hs : (nbr g v univ).image (fun w => ({v,w} : Support)) =
      g.filter (fun e => v ∈ e) := by
    ext e
    constructor
    · intro he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨(mem_nbr.mp hx).2.2, by simp⟩
    · intro he
      obtain ⟨he, hv⟩ := mem_filter.mp he
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (hEdges e he)
      rcases (show v = x ∨ v = y from by simpa only [mem_insert, mem_singleton] using hv) with rfl | rfl
      · exact mem_image.mpr ⟨y, mem_nbr.mpr ⟨mem_univ _, hxy.symm, he⟩, rfl⟩
      · rw [pair_comm x v] at he ⊢
        exact mem_image.mpr ⟨x, mem_nbr.mpr ⟨mem_univ _, hxy, he⟩, rfl⟩
  rw [← card_image_of_injOn hi, hs, hDeg]

lemma nbr_split (g : Graph) (v : Vertex) (t : Support) :
    (nbr g v t).card + (nbr g v (univ \ t)).card = (nbr g v univ).card := by
  have h₁ : (nbr g v univ).filter (· ∈ t) = nbr g v t := by
    ext w
    simp [mem_nbr, and_left_comm, and_comm]
  have h₂ : (nbr g v univ).filter (· ∉ t) = nbr g v (univ \ t) := by
    ext w
    simp [mem_nbr, and_left_comm, and_comm]
  rw [← h₁, ← h₂]
  exact card_filter_add_card_filter_not _

lemma nbr_empty {g : Graph} {v : Vertex} {t : Support} (hv : v ∈ t)
    (hInside : ∀ q ∈ g, (q ∩ t).card ≤ 1) : nbr g v t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hw, hn, he⟩ := mem_nbr.mp hw
  have hsub : ({v,w} : Support) ⊆ t := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hv
    · exact hw
  have h := hInside _ he
  rw [inter_eq_left.mpr hsub, card_pair hn.symm] at h
  omega

lemma missing_singleton {g : Graph} {v : Vertex} {s : Support}
    (h : s.card - (nbr g v s).card = 1) :
    ∃ w ∈ s, ∀ u ∈ s, u ∉ nbr g v s ↔ u = w := by
  have hs : nbr g v s ⊆ s := filter_subset _ _
  obtain ⟨w, hw⟩ := card_eq_one.mp (by rwa [card_sdiff_of_subset hs])
  have hm : w ∈ s \ nbr g v s := by rw [hw]; simp
  refine ⟨w, (mem_sdiff.mp hm).1, fun u hu => ?_⟩
  have hmem : u ∈ s \ nbr g v s ↔ u ∉ nbr g v s := by simp [hu]
  rw [← hmem, hw, mem_singleton]

lemma outside_edge {g : Graph} {t : Support} {v w : Vertex}
    (hv : v ∉ t) (hw : w ∉ t) :
    ({v,w} : Support) ∈ g.filter (fun e => Disjoint e t) ↔ ({v,w} : Support) ∈ g := by
  have hd : Disjoint ({v,w} : Support) t := by simp [hv, hw]
  simp [hd]

lemma path_nbr {g : Graph} {t : Support} {a b c d e : Vertex}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hs : univ \ t = {a,b,c,d,e})
    (hout : g.filter (fun q => Disjoint q t) = {{a,b},{b,c},{c,d},{d,e}}) :
    nbr g a (univ \ t) = {b} ∧ nbr g b (univ \ t) = {a,c} ∧
    nbr g c (univ \ t) = {b,d} ∧ nbr g d (univ \ t) = {c,e} ∧
    nbr g e (univ \ t) = {d} := by
  have path_no_t (v : Vertex) (h : v ∈ ({a,b,c,d,e} : Support)) : v ∉ t := by
    rw [← hs] at h
    exact (mem_sdiff.mp h).2
  have ha := path_no_t a (by simp)
  have hb := path_no_t b (by simp)
  have hc := path_no_t c (by simp)
  have hd := path_no_t d (by simp)
  have he := path_no_t e (by simp)
  have hshape (v w : Vertex) (hv : v ∉ t) (hw : w ∉ t) (hvw : w ≠ v) :
      ({v,w} : Support) ∈ g ↔
        ((v = a ∧ w = b) ∨ (v = b ∧ w = a)) ∨
        ((v = b ∧ w = c) ∨ (v = c ∧ w = b)) ∨
        ((v = c ∧ w = d) ∨ (v = d ∧ w = c)) ∨
        ((v = d ∧ w = e) ∨ (v = e ∧ w = d)) := by
    rw [← outside_edge hv hw, hout]
    simp only [mem_insert, mem_singleton, pair_iff hvw.symm]
  have hmain (v w : Vertex) (hv : v ∉ t) :
      w ∈ nbr g v (univ \ t) ↔ w ∉ t ∧ w ≠ v ∧
        (((v = a ∧ w = b) ∨ (v = b ∧ w = a)) ∨
        ((v = b ∧ w = c) ∨ (v = c ∧ w = b)) ∨
        ((v = c ∧ w = d) ∨ (v = d ∧ w = c)) ∨
        ((v = d ∧ w = e) ∨ (v = e ∧ w = d))) := by
    simp only [mem_nbr, mem_sdiff, mem_univ, true_and]
    by_cases hw : w ∈ t
    · simp [hw]
    by_cases hn : w = v
    · simp [hn]
    rw [hshape v w hv hw hn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext w
  · rw [hmain _ _ ha, mem_singleton]
    grind
  · rw [hmain _ _ hb, mem_insert, mem_singleton]
    grind
  · rw [hmain _ _ hc, mem_insert, mem_singleton]
    grind
  · rw [hmain _ _ hd, mem_insert, mem_singleton]
    grind
  · rw [hmain _ _ he, mem_singleton]
    grind

lemma cross_chart {g : Graph} {t : Support} {a b c d e : Vertex}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (ht : t.card = 3)
    (hEdges : ∀ q ∈ g, q.card = 2 ∧ (q ∩ t).card ≤ 1)
    (hDeg : ∀ v : Vertex, (g.filter fun q => v ∈ q).card = 4)
    (hs : univ \ t = {a,b,c,d,e})
    (hout : g.filter (fun q => Disjoint q t) = {{a,b},{b,c},{c,d},{d,e}}) :
    ∃ x y z : Vertex, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      t = {x,y,z} ∧ ∀ w ∈ t,
        ({a,w} : Support) ∈ g ∧ ({e,w} : Support) ∈ g ∧
        (({b,w} : Support) ∈ g ↔ w ≠ x) ∧
        (({c,w} : Support) ∈ g ↔ w ≠ y) ∧
        (({d,w} : Support) ∈ g ↔ w ≠ z) := by
  have hnbr := path_nbr hab hac had hae hbc hbd hbe hcd hce hde hs hout
  obtain ⟨hnA, hnB, hnC, hnD, hnE⟩ := hnbr
  let s : Support := univ \ t
  change s = _ at hs
  have hdeg (v : Vertex) : (nbr g v t).card + (nbr g v s).card = 4 :=
    (nbr_split g v t).trans (nbr_degree (fun q hq => (hEdges q hq).1) hDeg v)
  have s_card : s.card = 5 := by
    change (univ \ t).card = 5
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ht]
  have hall (v : Vertex) (hcard : (nbr g v s).card = 1) : nbr g v t = t := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change t.card ≤ (nbr g v t).card
    have := hdeg v
    omega
  have hexact (v : Vertex) (hcard : (nbr g v s).card = 2) :
      ∃ w ∈ t, ∀ u ∈ t, u ∉ nbr g v t ↔ u = w := by
    apply missing_singleton
    have := hdeg v
    omega
  have huniq (w : Vertex) (hw : w ∈ t) :
      ∃ v ∈ s, ∀ u ∈ s, u ∉ nbr g w s ↔ u = v := by
    apply missing_singleton
    have h := hdeg w
    rw [nbr_empty hw (fun q hq => (hEdges q hq).2), card_empty] at h
    omega
  have haS : a ∈ s := by rw [hs]; simp
  have hbS : b ∈ s := by rw [hs]; simp
  have hcS : c ∈ s := by rw [hs]; simp
  have hdS : d ∈ s := by rw [hs]; simp
  have heS : e ∈ s := by rw [hs]; simp
  change nbr g a s = _ at hnA
  change nbr g b s = _ at hnB
  change nbr g c s = _ at hnC
  change nbr g d s = _ at hnD
  change nbr g e s = _ at hnE
  obtain ⟨x, hx, hxm⟩ := hexact b (by rw [hnB, card_pair hac])
  obtain ⟨y, hy, hym⟩ := hexact c (by rw [hnC, card_pair hbd])
  obtain ⟨z, hz, hzm⟩ := hexact d (by rw [hnD, card_pair hce])
  have miss_rev {w v : Vertex} (hw : w ∈ t) (hm : w ∉ nbr g v t) :
      v ∉ nbr g w s := by
    intro h
    obtain ⟨_, hne, hEdge⟩ := mem_nbr.mp h
    rw [pair_comm] at hEdge
    exact hm (mem_nbr.mpr ⟨hw, hne.symm, hEdge⟩)
  have inject (w v u : Vertex) (hw : w ∈ t) (hv : v ∈ s) (hu : u ∈ s)
      (hvm : w ∉ nbr g v t) (hum : w ∉ nbr g u t) : v = u := by
    obtain ⟨k, _, hk⟩ := huniq w hw
    exact ((hk v hv).mp (miss_rev hw hvm)).trans ((hk u hu).mp (miss_rev hw hum)).symm
  have hxy : x ≠ y := by
    intro h
    exact hbc (inject x b c hx hbS hcS ((hxm x hx).mpr rfl) ((hym x hx).mpr h))
  have hxz : x ≠ z := by
    intro h
    exact hbd (inject x b d hx hbS hdS ((hxm x hx).mpr rfl) ((hzm x hx).mpr h))
  have hyz : y ≠ z := by
    intro h
    exact hcd (inject y c d hy hcS hdS ((hym y hy).mpr rfl) ((hzm y hy).mpr h))
  have ht_xyz : t = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    · rw [ht, card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  have hs_adj (v w : Vertex) (hv : v ∈ s) (hw : w ∈ t) :
      ({v,w} : Support) ∈ g ↔ w ∈ nbr g v t := by
    have hn : w ≠ v := by
      intro h
      subst w
      exact (mem_sdiff.mp hv).2 hw
    simp [mem_nbr, hw, hn]
  refine ⟨x, y, z, hxy, hxz, hyz, ht_xyz, fun w hw => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hs_adj a w haS hw, hall a (by rw [hnA, card_singleton])]
    exact hw
  · rw [hs_adj e w heS hw, hall e (by rw [hnE, card_singleton])]
    exact hw
  · rw [hs_adj b w hbS hw]
    simpa only [not_not] using not_congr (hxm w hw)
  · rw [hs_adj c w hcS hw]
    simpa only [not_not] using not_congr (hym w hw)
  · rw [hs_adj d w hdS hw]
    simpa only [not_not] using not_congr (hzm w hw)

end Erdos723Cross

open Finset

theorem orderedChartPerm (t : Finset (Fin 8)) (x y z a b c d e : Fin 8)
    (ht : t = {x,y,z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (nodup : ([a,b,c,d,e] : List (Fin 8)).Nodup)
    (apart : ∀ i ∈ ({a,b,c,d,e} : Finset (Fin 8)), i ∉ t) :
    ∃ σ : Equiv.Perm (Fin 8), ∀ i, σ i = ![y,z,x,a,e,b,d,c] i := by
  have ha := apart a (by simp)
  have hb := apart b (by simp)
  have hc := apart c (by simp)
  have hd := apart d (by simp)
  have he := apart e (by simp)
  simp only [ht, mem_insert, mem_singleton, not_or] at ha hb hc hd he
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at nodup
  rcases ha with ⟨hax, hay, haz⟩
  rcases hb with ⟨hbx, hby, hbz⟩
  rcases hc with ⟨hcx, hcy, hcz⟩
  rcases hd with ⟨hdx, hdy, hdz⟩
  rcases he with ⟨hex, hey, hez⟩
  rcases nodup with ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩
  let f : Fin 8 → Fin 8 := ![y,z,x,a,e,b,d,c]
  have all : ([y,z,x,a,e,b,d,c] : List (Fin 8)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hyz, hxy.symm, Ne.symm hay, Ne.symm hey, Ne.symm hby, Ne.symm hdy, Ne.symm hcy⟩,
      ⟨hxz.symm, Ne.symm haz, Ne.symm hez, Ne.symm hbz, Ne.symm hdz, Ne.symm hcz⟩,
      ⟨Ne.symm hax, Ne.symm hex, Ne.symm hbx, Ne.symm hdx, Ne.symm hcx⟩,
      ⟨hae, hab, had, hac⟩, ⟨Ne.symm hbe, Ne.symm hde, Ne.symm hce⟩,
      ⟨hbd, hbc⟩, Ne.symm hcd⟩
  have hf (i : Fin 8) : f i = ([y,z,x,a,e,b,d,c] : List (Fin 8)).get i := by
    fin_cases i <;> rfl
  have hinj : Function.Injective f := by
    intro i j h
    exact all.injective_get ((hf i).symm.trans (h.trans (hf j)))
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩, fun _ => rfl⟩

set_option maxHeartbeats 600000 in
theorem chartWiring (g l r : Finset (Finset (Fin 8))) (t : Finset (Fin 8))
    (σ : Equiv.Perm (Fin 8)) (x y z a b c d e : Fin 8)
    (hσ : ∀ i, σ i = ![y,z,x,a,e,b,d,c] i)
    (hCard : g.card = 16)
    (hEdges : ({{y,a},{y,e},{y,b},{y,d},{z,a},{z,e},{z,b},{z,c},{x,a},{x,e},{x,d},{x,c},
      {a,b},{e,d},{b,c},{d,c}} : Finset (Finset (Fin 8))) ⊆ g)
    (ht : t = {x,y,z}) (hl : l = {{a,b},{c,d}}) (hr : r = {{b,c},{d,e}}) :
    let relabel (s : Finset (Fin 8)) := s.map σ.toEmbedding
    g = ({{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,7},
      {2,3},{2,4},{2,6},{2,7},{3,5},{4,6},{5,7},{6,7}} : Finset (Finset (Fin 8))).image relabel ∧
    t = relabel {0,1,2} ∧
    l = ({{3,5},{6,7}} : Finset (Finset (Fin 8))).image relabel ∧
    r = ({{4,6},{5,7}} : Finset (Finset (Fin 8))).image relabel := by
  let relabel (s : Finset (Fin 8)) := s.map σ.toEmbedding
  let template : Finset (Finset (Fin 8)) :=
    {{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,7},
      {2,3},{2,4},{2,6},{2,7},{3,5},{4,6},{5,7},{6,7}}
  let target : Finset (Finset (Fin 8)) :=
    {{y,a},{y,e},{y,b},{y,d},{z,a},{z,e},{z,b},{z,c},{x,a},{x,e},{x,d},{x,c},
      {a,b},{e,d},{b,c},{d,c}}
  change g = template.image relabel ∧ t = relabel {0,1,2} ∧
    l = ({{3,5},{6,7}} : Finset (Finset (Fin 8))).image relabel ∧
    r = ({{4,6},{5,7}} : Finset (Finset (Fin 8))).image relabel
  have himage : template.image relabel = target := by
    simp [template, target, relabel, hσ]
  have hSize : (template.image relabel).card = 16 := by
    rw [card_image_of_injective _ (map_injective σ.toEmbedding)]
    decide
  refine ⟨(eq_of_subset_of_card_le (himage.symm ▸ hEdges) (by rw [hCard, hSize])).symm, ?_, ?_, ?_⟩
  · have mapped : relabel {0,1,2} = {y,z,x} := by simp [relabel, hσ]
    rw [ht, mapped, insert_comm x y, pair_comm x z]
  · have mapped : ({{3,5},{6,7}} : Finset (Finset (Fin 8))).image relabel =
        {{a,b},{d,c}} := by simp [relabel, hσ]
    rw [hl, mapped, pair_comm d c]
  · have mapped : ({{4,6},{5,7}} : Finset (Finset (Fin 8))).image relabel =
        {{e,d},{b,c}} := by simp [relabel, hσ]
    rw [hr, mapped, pair_comm e d, pair_comm ({d,e} : Finset (Fin 8)) {b,c}]

open OMA.MarkedChartProof in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1
  intro g t l r hg hl hr hd
  change Interior g t at hg
  change MatchingOf g t l at hl
  change MatchingOf g t r at hr
  obtain ⟨a,b,c,d,e,hs,hL,hR,hn,hout⟩ := exterior_order hg hl hr hd
  have hne := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hne
  obtain ⟨⟨hab,hac,had,hae⟩,⟨hbc,hbd,hbe⟩,⟨hcd,hce⟩,hde⟩ := hne
  obtain ⟨x,y,z,hxy,hxz,hyz,ht,hcross⟩ := Erdos723Cross.cross_chart
    hab hac had hae hbc hbd hbe hcd hce hde hg.2.1 hg.2.2.1 hg.2.2.2 hs hout
  have apart (i : Fin 8) (hi : i ∈ ({a,b,c,d,e} : Finset (Fin 8))) : i ∉ t := by
    rw [← hs] at hi
    exact (mem_sdiff.mp hi).2
  obtain ⟨σ,hσ⟩ := orderedChartPerm t x y z a b c d e ht hxy hxz hyz hn apart
  obtain ⟨hax,hex,_,hcx,hdx⟩ := hcross x (by simp [ht])
  obtain ⟨hay,hey,hby,_,hdy⟩ := hcross y (by simp [ht])
  obtain ⟨haz,hez,hbz,hcz,_⟩ := hcross z (by simp [ht])
  have hcx' := hcx.mpr hxy
  have hdx' := hdx.mpr hxz
  have hby' := hby.mpr hxy.symm
  have hdy' := hdy.mpr hyz
  have hbz' := hbz.mpr hxz.symm
  have hcz' := hcz.mpr hyz.symm
  have pathEdge (q : Support) (hq : q ∈ ({{a,b},{b,c},{c,d},{d,e}} : Graph)) : q ∈ g :=
    (mem_filter.mp (hout.symm ▸ hq)).1
  have hab' := pathEdge {a,b} (by simp)
  have hbc' := pathEdge {b,c} (by simp)
  have hcd' := pathEdge {c,d} (by simp)
  have hde' := pathEdge {d,e} (by simp)
  have hEdges : ({{y,a},{y,e},{y,b},{y,d},{z,a},{z,e},{z,b},{z,c},{x,a},{x,e},{x,d},{x,c},
      {a,b},{e,d},{b,c},{d,c}} : Graph) ⊆ g := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | rw [pair_comm]; assumption
  exact ⟨σ, chartWiring g l r t σ x y z a b c d e hσ hg.1 hEdges ht hL hR⟩
