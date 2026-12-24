import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1

/-!
A direct coloring for the second interval in the split by @wqty123 (PR #284148).
PR #284060 proposes a further partition. We give one argument covering its entire range.

The support left after deleting the maximum block has exactly seven points.
Every remaining block is then a triple, and at most one point lies on fewer
than two triples. We greedily complete the internal coloring on seven colors.
Those colors also suffice for the maximum block, its pairs to the isolated
point, and a matching to the seven-point support. The remaining bipartite
graph has maximum degree six. We use the König edge coloring theorem from
the R2 reduction to color this graph with six additional colors.
-/

namespace SupportSeven

open Finset

abbrev Pt := Fin 13
abbrev Block := Finset Pt
abbrev Fam := Finset Block

def Linear (L : Fam) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1

lemma Linear.mono {L K : Fam} (h : Linear L) (hs : K ⊆ L) : Linear K :=
  fun a ha b hb => h a (hs ha) b (hs hb)

/-- Distinct blocks cannot use the same pair from the restricted support. -/
lemma pair_budget {L : Fam} {Y : Block} {r : ℕ} (h : Linear L)
    (hm : ∀ a ∈ L, r ≤ (a ∩ Y).card) :
    L.card * r.choose 2 ≤ Y.card.choose 2 := by
  let P := fun a : Block => (a ∩ Y).powersetCard 2
  have hd : (L : Set Block).PairwiseDisjoint P := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨hpa, hn⟩ := mem_powersetCard.mp hp
    obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp'
    have hs : p ⊆ a ∩ b := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp (hpa hx)).1, (mem_inter.mp (hpb hx)).1⟩
    have ht := card_le_card hs
    have hl := h a ha b hb hab
    omega
  have hs : L.biUnion P ⊆ Y.powersetCard 2 := by
    intro p hp
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
    obtain ⟨hp', hn⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨fun _ hx => (mem_inter.mp (hp' hx)).2, hn⟩
  calc
    _ = ∑ _a ∈ L, r.choose 2 := by simp
    _ ≤ ∑ a ∈ L, (P a).card := by
      refine sum_le_sum fun a ha => ?_
      simpa only [P, card_powersetCard] using Nat.choose_le_choose 2 (hm a ha)
    _ = (L.biUnion P).card := (card_biUnion hd).symm
    _ ≤ (Y.powersetCard 2).card := card_le_card hs
    _ = _ := card_powersetCard _ _

lemma inside {L : Fam} {a : Block} (ha : a ∈ L) : a ⊆ L.biUnion id := by
  intro v hv
  exact mem_biUnion.mpr ⟨a, ha, hv⟩

/-- A block on at least four points would leave only three possible pairs
for four other blocks outside it. -/
lemma all_triples {L : Fam} (hl : Linear L) (hc : 5 ≤ L.card)
    (hs : (L.biUnion id).card = 7) (hm : ∀ a ∈ L, 3 ≤ a.card) :
    ∀ a ∈ L, a.card = 3 := by
  intro a ha
  let Y := L.biUnion id
  have hmin := hm a ha
  by_contra! hn
  have hb : (Y \ a).card ≤ 3 := by
    rw [card_sdiff_of_subset (inside ha)]
    omega
  have hcut : ∀ b ∈ L.erase a, 2 ≤ (b ∩ (Y \ a)).card := by
    intro b hb'
    obtain ⟨hne, hbL⟩ := mem_erase.mp hb'
    have heq : b ∩ (Y \ a) = b \ a := by
      ext x
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun z => ⟨z.1,z.2.2⟩, fun z => ⟨z.1,inside hbL z.1,z.2⟩⟩
    rw [heq]
    have hh := hl b hbL a ha hne
    have h3 := hm b hbL
    have hd := card_sdiff_add_card_inter b a
    omega
  have hp := (pair_budget (hl.mono (erase_subset a L)) hcut).trans (Nat.choose_le_choose 2 hb)
  rw [card_erase_of_mem ha] at hp
  norm_num [Nat.choose] at hp
  omega

/-- Two low-degree points would leave three linear triples on at most five points. -/
lemma low_degree_unique {L : Fam} (hl : Linear L) (hc : 5 ≤ L.card)
    (hs : (L.biUnion id).card = 7) (hm : ∀ a ∈ L, 3 ≤ a.card)
    {u v : Pt} (hu : u ∈ L.biUnion id) (hv : v ∈ L.biUnion id)
    (hu' : (L.filter fun a => u ∈ a).card ≤ 1)
    (hv' : (L.filter fun a => v ∈ a).card ≤ 1) : u = v := by
  by_contra hne
  let R := (L.filter fun a => u ∈ a) ∪ (L.filter fun a => v ∈ a)
  have hR : R.card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add hu' hv')
  have hlarge : 2 < (L \ R).card := by
    have hin := card_le_card (inter_subset_right : L ∩ R ⊆ R)
    have hk := card_sdiff_add_card_inter L R
    omega
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp hlarge
  let W := L.biUnion id \ {u,v}
  have hsub : ∀ x ∈ L \ R, x ⊆ W := by
    intro x hx p hp
    obtain ⟨hxL,hxR⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨inside hxL hp, ?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact hxR (mem_union.mpr (.inl (mem_filter.mpr ⟨hxL,hp⟩)))
    · exact hxR (mem_union.mpr (.inr (mem_filter.mpr ⟨hxL,hp⟩)))
  have hW : W.card = 5 := by
    have hf : ({u,v} : Block) ⊆ L.biUnion id := insert_subset hu (singleton_subset_iff.mpr hv)
    simp [W,card_sdiff_of_subset hf, hs, hne]
  have ht := card_le_card (union_subset (union_subset (hsub a ha) (hsub b hb)) (hsub c hc'))
  have ha' := (mem_sdiff.mp ha).1
  have hb' := (mem_sdiff.mp hb).1
  have hc'' := (mem_sdiff.mp hc').1
  have h1 := hl a ha' b hb' hab
  have h2 := hl a ha' c hc'' hac
  have h3 := hl b hb' c hc'' hbc
  have h4 := card_union_add_card_inter a b
  have h5 := card_union_add_card_inter (a ∪ b) c
  rw [union_inter_distrib_right] at h5
  have h6 := card_union_le (a ∩ c) (b ∩ c)
  have h7 := hm a ha'
  have h8 := hm b hb'
  have h9 := hm c hc''
  omega

end SupportSeven

namespace SupportSeven

open Finset

def inc (K : Fam) (v : Pt) : Fam := K.filter fun a => v ∈ a

def spare (L : Fam) (Y : Block) : Fam :=
  (Y.powersetCard 2).filter fun p => ∀ a ∈ L, ¬p ⊆ a

lemma spare_info {L : Fam} {Y p : Block} (hp : p ∈ spare L Y) :
    p ⊆ Y ∧ p.card = 2 ∧ ∀ a ∈ L, ¬p ⊆ a := by
  have h := mem_filter.mp hp
  exact ⟨(mem_powersetCard.mp h.1).1,(mem_powersetCard.mp h.1).2,h.2⟩

lemma small_inter {a p : Block} (hp : p.card = 2) (hn : ¬ p ⊆ a) :
    (p ∩ a).card ≤ 1 := by
  by_contra! h
  have he : p ∩ a = p := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact hn (he ▸ (inter_subset_right : p ∩ a ⊆ a))

lemma completed_linear {L : Fam} (Y : Block) (h : Linear L) : Linear (L ∪ spare L Y) := by
  intro a ha b hb hab
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact h a ha b hb hab
  · rw [inter_comm]
    exact small_inter (spare_info hb).2.1 ((spare_info hb).2.2 a ha)
  · exact small_inter (spare_info ha).2.1 ((spare_info ha).2.2 b hb)
  · refine small_inter (spare_info ha).2.1 fun hs => hab (eq_of_subset_of_card_le hs ?_)
    rw [(spare_info hb).2.1,(spare_info ha).2.1]

lemma inc_subset {U V : Fam} (h : U ⊆ V) (v : Pt) : inc U v ⊆ inc V v :=
  filter_subset_filter _ h

lemma inc_correct {K : Fam} {v : Pt} {a : Block} (ha : a ∈ inc K v) : a ∈ K ∧ v ∈ a :=
  mem_filter.mp ha

/-- Every block through a point consumes a neighbor, and each triple consumes a second. -/
lemma degree_budget {K L : Fam} {Y : Block} (h7 : Y.card = 7)
    (hl : Linear K) (hsub : L ⊆ K)
    (hK : ∀ a ∈ K, a ⊆ Y ∧ 2 ≤ a.card) (hL : ∀ a ∈ L, 3 ≤ a.card)
    {v : Pt} (hv : v ∈ Y) : (inc K v).card + (inc L v).card ≤ 6 := by
  let A := inc K v
  let B := inc L v
  have hdis : (A : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨hne,hpa⟩ := mem_erase.mp hp
    have hpb := (mem_erase.mp hp').2
    obtain ⟨haK,hva⟩ := inc_correct ha
    obtain ⟨hbK,hvb⟩ := inc_correct hb
    have hs : ({p,v} : Block) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨hpa,hpb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hva,hvb⟩))
    have hle := (card_le_card hs).trans (hl a haK b hbK hab)
    simp [hne] at hle
  have hs : (A.biUnion fun a => a.erase v) ⊆ Y.erase v := by
    intro p hp
    obtain ⟨a,ha,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨hne,hpa⟩ := mem_erase.mp hp'
    exact mem_erase.mpr ⟨hne,(hK a (inc_correct ha).1).1 hpa⟩
  have hsum : B.card ≤ ∑ a ∈ A, (a.card-2) := by
    calc
      _ = ∑ _a ∈ B, (1 : ℕ) := by simp [B]
      _ ≤ ∑ a ∈ B, (a.card-2) :=
        sum_le_sum fun a ha => Nat.le_sub_of_add_le (hL a (inc_correct ha).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inc_subset hsub v) (by intros; omega)
  calc
    _ ≤ A.card + ∑ a ∈ A, (a.card-2) := Nat.add_le_add_left hsum _
    _ = ∑ a ∈ A, (1+(a.card-2)) := by simp [sum_add_distrib]
    _ = ∑ a ∈ A, (a.erase v).card := by
      refine sum_congr rfl fun a ha => ?_
      rw [card_erase_of_mem (inc_correct ha).2]
      have h2 := (hK a (inc_correct ha).1).2
      omega
    _ = (A.biUnion fun a => a.erase v).card := (card_biUnion hdis).symm
    _ ≤ (Y.erase v).card := card_le_card hs
    _ = 6 := by rw [card_erase_of_mem hv,h7]

def Good (K : Fam) (c : Block → Fin 7) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

def Seven (K : Fam) : Prop := ∃ c, Good K c

lemma add_one {K : Fam} {a : Block} (h : Seven K)
    (hnb : (K.filter (fun b => (a ∩ b).Nonempty)).card ≤ 6) : Seven (insert a K) := by
  by_cases ha : a ∈ K
  · rwa [insert_eq_of_mem ha]
  obtain ⟨c,hc⟩ := h
  let N := K.filter (fun b => (a ∩ b).Nonempty)
  have ht : (N.image c).card < (univ : Finset (Fin 7)).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (card_image_le.trans hnb)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card ht
  have avoid : ∀ b ∈ K, (a ∩ b).Nonempty → i ≠ c b := by
    intro b hb hn hEq
    exact hi (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hn⟩,hEq.symm⟩)
  refine ⟨fun b => if b=a then i else c b, ?_⟩
  intro b hb d hd hne hbd
  rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hd with he|hd
  · exact (hne he.symm).elim
  · simpa [hne.symm] using avoid d hd hbd
  · subst d
    rw [inter_comm] at hbd
    simpa [hne] using (avoid b hb hbd).symm
  · have hb' : b ≠ a := by rintro rfl; contradiction
    have hd' : d ≠ a := by rintro rfl; contradiction
    simpa only [if_neg hb',if_neg hd'] using hc b hb d hd hne hbd

/-- Add a batch in any order if each block sees at most six others in the whole batch. -/
lemma add_pairs {K P : Fam} (h : Seven K)
    (hnb : ∀ a ∈ P, ((K ∪ P.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ 6) :
    Seven (K ∪ P) := by
  induction P using Finset.induction_on with
  | empty => simpa using h
  | @insert a P ha ih =>
    have hk : Seven (K ∪ P) := by
      apply ih
      intro b hb
      apply le_trans _ (hnb b (mem_insert_of_mem hb))
      exact card_le_card (filter_subset_filter _ (union_subset_union_right
        (erase_subset_erase b (subset_insert a P))))
    have ha' := hnb a (mem_insert_self _ _)
    rw [erase_insert ha] at ha'
    rw [union_insert]
    exact add_one hk ha'

end SupportSeven

namespace SupportSeven

open Finset

lemma neighbor_pairs {K : Fam} {u v : Pt}
    (h : (inc K u).card + (inc K v).card ≤ 6) :
    (K.filter (fun a => (({u,v} : Block) ∩ a).Nonempty)).card ≤ 6 := by
  refine (card_le_card ?_).trans ((card_union_le (inc K u) (inc K v)).trans h)
  intro a ha
  obtain ⟨ha', p, hp⟩ := mem_filter.mp ha
  obtain ⟨hp', hpa⟩ := mem_inter.mp hp
  simp only [mem_insert,mem_singleton] at hp'
  rcases hp' with rfl|rfl
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨ha',hpa⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ha',hpa⟩))

lemma inc_drop {K S : Fam} {a : Block} {v : Pt}
    (h : S ⊆ K) (ha : a ∈ K) (hna : a ∉ S) (hv : v ∈ a) :
    (inc S v).card + 1 ≤ (inc K v).card := by
  have hh : insert a (inc S v) ⊆ inc K v :=
    insert_subset (mem_filter.mpr ⟨ha,hv⟩) (inc_subset h v)
  have hn : a ∉ inc S v := fun q => hna (inc_correct q).1
  simpa only [card_insert_of_notMem hn] using card_le_card hh

lemma seven_of_small {L : Fam} (h : L.card ≤ 7) : Seven L := by
  induction L using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Good]⟩
  | @insert a L ha ih =>
    rw [card_insert_of_notMem ha] at h
    exact add_one (ih (by omega)) ((card_filter_le _ _).trans (by omega))

lemma choose_exception {L : Fam} {Y : Block} (hY : L.biUnion id = Y)
    (h7 : Y.card = 7) (hl : Linear L) (hc : 5 ≤ L.card)
    (hm : ∀ a ∈ L, 3 ≤ a.card) :
    ∃ y0 ∈ Y, ∀ y ∈ Y, y ≠ y0 → 2 ≤ (inc L y).card := by
  subst Y
  by_cases he : ∃ y ∈ L.biUnion id, (inc L y).card ≤ 1
  · obtain ⟨y0,h0,h0'⟩ := he
    refine ⟨y0,h0,fun y hy hne => ?_⟩
    by_contra! hn
    exact hne (low_degree_unique hl hc h7 hm hy h0 (Nat.le_of_lt_succ hn) h0')
  · obtain ⟨y0,h0⟩ := card_pos.mp (show 0 < (L.biUnion id).card by omega)
    refine ⟨y0,h0,fun y hy _ => ?_⟩
    exact Nat.lt_of_not_ge (fun hh => he ⟨y,hy,hh⟩)

lemma pair_order {p : Block} {u : Pt} (hu : u ∈ p) (hc : p.card = 2) :
    ∃ v, v ≠ u ∧ p = {u,v} := by
  obtain ⟨v,w,hne,rfl⟩ := card_eq_two.mp hc
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact ⟨w,hne.symm,rfl⟩
  · exact ⟨v,hne,pair_comm _ _⟩

/-- First color the triples, then missed pairs through the exceptional point,
then the remaining pairs. At each step at most six colors are forbidden. -/
lemma seven_internal {L : Fam} {Y : Block} {y0 : Pt}
    (h7 : Y.card = 7) (hY : L.biUnion id = Y) (hl : Linear L)
    (hm : ∀ a ∈ L, 3 ≤ a.card)
    (h0 : y0 ∈ Y) (he : ∀ y ∈ Y, y ≠ y0 → 2 ≤ (inc L y).card) :
    let K := L ∪ spare L Y
    Seven K ∧ (inc K y0).card ≤ 5 ∧
      ∀ y ∈ Y, y ≠ y0 → (inc K y).card ≤ 4 := by
  intro K
  have hinside : ∀ a ∈ L, a ⊆ Y := by
    rw [← hY]
    exact fun _ ha => inside ha
  have hK : ∀ a ∈ K, a ⊆ Y ∧ 2 ≤ a.card := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact ⟨hinside a h, le_trans (by decide : 2 ≤ 3) (hm a h)⟩
    · exact ⟨(spare_info h).1,(spare_info h).2.1.ge⟩
  have hdeg : ∀ y ∈ Y, (inc K y).card + (inc L y).card ≤ 6 :=
    fun y hy => degree_budget h7 (completed_linear Y hl) subset_union_left hK hm hy
  have hb : (inc K y0).card ≤ 5 := by
    have hy := h0
    rw [← hY] at hy
    obtain ⟨a,ha,hya⟩ := mem_biUnion.mp hy
    have ht := card_pos.mpr (show (inc L y0).Nonempty from ⟨a,mem_filter.mpr ⟨ha,hya⟩⟩)
    have hu := hdeg y0 h0
    omega
  have hb' : ∀ y ∈ Y, y ≠ y0 → (inc K y).card ≤ 4 := by
    intro y hy hne
    have hu := hdeg y hy
    have ht := he y hy hne
    omega
  refine ⟨?_,hb,hb'⟩
  have hbudget := pair_budget (Y:=Y) (r:=3) hl (by
    intro a ha
    rw [inter_eq_left.mpr (hinside a ha)]
    exact hm a ha)
  rw [h7] at hbudget
  norm_num [Nat.choose] at hbudget
  have hbase := seven_of_small (L:=L) (by omega)
  let P := (spare L Y).filter fun p => y0 ∈ p
  let Q := (spare L Y).filter fun p => y0 ∉ p
  have hfirst : Seven (L ∪ P) := by
    apply add_pairs hbase
    intro p hp
    obtain ⟨hp',hy⟩ := mem_filter.mp hp
    obtain ⟨v,hv,rfl⟩ := pair_order hy (spare_info hp').2.1
    let a : Block := {y0,v}
    let S := L ∪ P.erase a
    have hv' : v ∈ a := by simp [a]
    have hsub : S ⊆ K := union_subset_union_right ((erase_subset _ _).trans (filter_subset _ _))
    have ha : a ∈ K := mem_union.mpr (.inr hp')
    have han : a ∉ S := by
      intro hh
      rcases mem_union.mp hh with h|h
      · exact (spare_info hp').2.2 a h Subset.rfl
      · exact (notMem_erase _ _) h
    have hvY := (hK a ha).1 hv'
    have hres : inc S v ⊆ inc L v := by
      intro b hbS
      obtain ⟨hbS',hvb⟩ := inc_correct hbS
      rcases mem_union.mp hbS' with h|h
      · exact mem_filter.mpr ⟨h,hvb⟩
      · obtain ⟨hne,hbP⟩ := mem_erase.mp h
        obtain ⟨hs,hy'⟩ := mem_filter.mp hbP
        have hs' : a ⊆ b := insert_subset hy' (singleton_subset_iff.mpr hvb)
        exact (hne (eq_of_subset_of_card_le hs' (by
          rw [(spare_info hs).2.1]
          exact (spare_info hp').2.1.ge)).symm).elim
    apply neighbor_pairs
    have hdrop1 := inc_drop hsub ha han (show y0 ∈ a by simp [a])
    have hdrop2 := inc_drop hsub ha han hv'
    have ht := card_le_card hres
    have hd := hdeg v hvY
    change (inc S y0).card + (inc S v).card ≤ 6
    omega
  have hcover : L ∪ P ∪ Q = K := by
    ext b
    simp only [K,P,Q,mem_union,mem_filter]
    tauto
  rw [← hcover]
  apply add_pairs hfirst
  intro p hp
  obtain ⟨hp',hy⟩ := mem_filter.mp hp
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp (spare_info hp').2.1
  let a : Block := {u,v}
  let S := (L ∪ P) ∪ Q.erase a
  have hsub : S ⊆ K := hcover ▸ (union_subset_union_right (erase_subset a Q) :
    S ⊆ L ∪ P ∪ Q)
  have ha : a ∈ K := mem_union.mpr (.inr hp')
  have han : a ∉ S := by
    intro hh
    rcases mem_union.mp hh with h|h
    · rcases mem_union.mp h with h'|h'
      · exact (spare_info hp').2.2 a h' Subset.rfl
      · exact hy (mem_filter.mp h').2
    · exact (notMem_erase _ _) h
  have h3 : ∀ y ∈ a, (inc S y).card ≤ 3 := by
    intro y hya
    have hne' : y ≠ y0 := fun e => hy (e ▸ hya)
    have hu := hb' y ((hK a ha).1 hya) hne'
    have hh := inc_drop hsub ha han hya
    omega
  exact neighbor_pairs (Nat.add_le_add (h3 u (by simp [a])) (h3 v (by simp [a])))

end SupportSeven

namespace SupportSeven

open Finset

def star (X : Block) (z : Pt) : Fam := X.image fun x => {x,z}
def bridge (X : Block) (β : Pt → Pt) : Fam := X.image fun x => {x,β x}
def red (K : Fam) (X : Block) (z : Pt) (β : Pt → Pt) : Fam :=
  (insert X (insert {z,β z} K) ∪ star X z) ∪ bridge X β

lemma choose_partner {X Y : Block} {y0 z : Pt} (hx : X.card = 5) (hy : Y.card = 7)
    (hz : z ∉ X) (h0 : y0 ∈ Y) :
    ∃ β : Pt → Pt, β z = y0 ∧ (∀ x ∈ insert z X, β x ∈ Y) ∧
      Set.InjOn β (↑(insert z X) : Set Pt) := by
  have hc : Fintype.card X ≤ Fintype.card (Y.erase y0) := by
    simp only [Fintype.card_coe,card_erase_of_mem h0,hx,hy]
    decide
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let β : Pt → Pt := fun p => if h : p ∈ X then f ⟨p,h⟩ else y0
  have hbz : β z = y0 := by simp [β,hz]
  have hb : ∀ p ∈ X, β p ≠ y0 ∧ β p ∈ Y := by
    intro p hp
    simpa only [β,dif_pos hp] using mem_erase.mp (f ⟨p,hp⟩).2
  refine ⟨β,hbz,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · rwa [hbz]
    · exact (hb p h).2
  · intro p hp q hq heq
    rcases mem_insert.mp hp with hp|hp <;> rcases mem_insert.mp hq with hq|hq
    · exact hp.trans hq.symm
    · rw [hp,hbz] at heq
      exact ((hb q hq).1 heq.symm).elim
    · rw [hq,hbz] at heq
      exact ((hb p hp).1 heq).elim
    · simp only [β,dif_pos hp,dif_pos hq] at heq
      exact congrArg Subtype.val (f.injective (Subtype.ext heq))

/-- Extend the internal coloring to the isolated point, the five-point block,
the star from the isolated point, and a matching across the partition. -/
lemma red_coloring {K : Fam} {X Y : Block} {z : Pt} {β : Pt → Pt}
    (hX : X.card = 5) (hxy : Disjoint X Y) (hzX : z ∉ X) (hzY : z ∉ Y)
    (hK : ∀ a ∈ K, a ⊆ Y) (hb : ∀ x ∈ insert z X, β x ∈ Y)
    (hi : Set.InjOn β (↑(insert z X) : Set Pt))
    (hc : Seven K) (h0 : (inc K (β z)).card ≤ 5)
    (h4 : ∀ y ∈ Y, y ≠ β z → (inc K y).card ≤ 4) :
    Seven (red K X z β) := by
  have hnot : ∀ x ∈ X, x ∉ Y := fun x hx hy => Finset.disjoint_left.mp hxy hx hy
  have hyz := hb z (mem_insert_self _ _)
  have hinc : inc K z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hzY (hK a (inc_correct ha).1 (inc_correct ha).2)
  have h1 : Seven (insert {z,β z} K) :=
    add_one hc (neighbor_pairs (by rw [hinc,card_empty,zero_add]; omega))
  have hd : ∀ a ∈ insert {z,β z} K, ∀ v ∈ a, v ∉ X := by
    intro a ha v hv hx
    rcases mem_insert.mp ha with rfl|ha
    · simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|hv
      · exact hzX hx
      · exact hnot v hx (hv.symm ▸ hyz)
    · exact hnot v hx (hK a ha hv)
  let B := insert X (insert {z,β z} K)
  have h2 : Seven B := by
    apply add_one h1
    have he : ((insert {z,β z} K).filter fun a => (X ∩ a).Nonempty) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha',p,hp⟩ := mem_filter.mp ha
      exact hd a ha' p (mem_inter.mp hp).2 (mem_inter.mp hp).1
    rw [he]
    simp
  have h3 : Seven (B ∪ star X z) := by
    apply add_pairs h2
    intro a ha
    have hs : (star X z).card ≤ 5 := card_image_le.trans hX.le
    have he := card_erase_of_mem ha
    have hsub : ((B ∪ (star X z).erase a).filter fun b => (a ∩ b).Nonempty) ⊆
        insert X (insert {z,β z} ((star X z).erase a)) := by
      intro b hb'
      obtain ⟨hb'',p,hp⟩ := mem_filter.mp hb'
      rcases mem_union.mp hb'' with h|h
      · rcases mem_insert.mp h with h|h
        · exact mem_insert.mpr (.inl h)
        rcases mem_insert.mp h with h|h
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl h)))
        have hpY := hK b h (mem_inter.mp hp).2
        have hpa := (mem_inter.mp hp).1
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        simp only [mem_insert,mem_singleton] at hpa
        rcases hpa with rfl|rfl
        · exact (hnot _ hx hpY).elim
        · exact (hzY hpY).elim
      · exact mem_insert_of_mem (mem_insert_of_mem h)
    have hh := card_insert_le X (insert ({z,β z} : Block) ((star X z).erase a))
    have hh' := card_insert_le ({z,β z} : Block) ((star X z).erase a)
    exact (card_le_card hsub).trans (by omega)
  unfold red
  apply add_pairs h3
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  let S := (B ∪ star X z) ∪ (bridge X β).erase {x,β x}
  have hx' : x ∈ insert z X := mem_insert_of_mem hx
  have hy := hb x hx'
  have hyX : β x ∉ X := fun h => hnot _ h hy
  have hyz' : β x ≠ z := by rintro he; exact hzY (he ▸ hy)
  have hneq : β x ≠ β z := fun e => hzX ((hi hx' (mem_insert_self _ _) e) ▸ hx)
  have hs1 : inc S x ⊆ ({X,{x,z}} : Fam) := by
    intro b h
    obtain ⟨hbS,hxb⟩ := inc_correct h
    rcases mem_union.mp hbS with hbS|hbS
    · rcases mem_union.mp hbS with hbS|hbS
      · rcases mem_insert.mp hbS with rfl|hbS
        · exact mem_insert_self _ _
        · exact (hd _ hbS _ hxb hx).elim
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hbS
        simp only [mem_insert,mem_singleton] at hxb
        rcases hxb with rfl|rfl
        · simp
        · exact (hzX hx).elim
    · obtain ⟨hne,hb'⟩ := mem_erase.mp hbS
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hb'
      simp only [mem_insert,mem_singleton] at hxb
      rcases hxb with rfl|hxb
      · exact (hne rfl).elim
      · exact (hnot x hx (hxb.symm ▸ hb u (mem_insert_of_mem hu))).elim
  have hs2 : inc S (β x) ⊆ inc K (β x) := by
    intro b h
    obtain ⟨hbS,hyb⟩ := inc_correct h
    rcases mem_union.mp hbS with hbS|hbS
    · rcases mem_union.mp hbS with hbS|hbS
      · rcases mem_insert.mp hbS with rfl|hbS
        · exact (hyX hyb).elim
        rcases mem_insert.mp hbS with rfl|hbS
        · simp only [mem_insert,mem_singleton] at hyb
          exact (hyb.elim hyz' hneq).elim
        · exact mem_filter.mpr ⟨hbS,hyb⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hbS
        simp only [mem_insert,mem_singleton] at hyb
        exact (hyb.elim (fun e => hyX (e.symm ▸ hu)) hyz').elim
    · obtain ⟨hne,hb'⟩ := mem_erase.mp hbS
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hb'
      simp only [mem_insert,mem_singleton] at hyb
      rcases hyb with he|he
      · exact (hyX (he.symm ▸ hu)).elim
      · have he' := hi hx' (mem_insert_of_mem hu) he
        subst u
        exact (hne rfl).elim
  exact neighbor_pairs (Nat.add_le_add ((card_le_card hs1).trans card_le_two)
    ((card_le_card hs2).trans (h4 (β x) hy hneq)))

end SupportSeven

namespace SupportSeven

open Finset

def edge (e : Pt × Pt) : Block := {e.1, e.2}
def remPairs (W Y : Block) (β : Pt → Pt) : Finset (Pt × Pt) :=
  (W ×ˢ Y).filter fun e => β e.1 ≠ e.2
def blue (W Y : Block) (β : Pt → Pt) : Fam := (remPairs W Y β).image edge

/-- Removing one matched edge per row leaves a bipartite graph of maximum degree six. -/
lemma blue_coloring {W Y : Block} {β : Pt → Pt}
    (hW : W.card = 6) (hY : Y.card = 7) (hdis : Disjoint W Y)
    (hβ : ∀ x ∈ W, β x ∈ Y) :
    ∃ c : Block → Fin 6, ∀ a ∈ blue W Y β, ∀ b ∈ blue W Y β,
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  let E := remPairs W Y β
  have info : ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ Y ∧ β e.1 ≠ e.2 := by
    intro e he
    obtain ⟨he',hne⟩ := mem_filter.mp he
    exact ⟨(mem_product.mp he').1,(mem_product.mp he').2,hne⟩
  have hl : ∀ x : Pt, (E.filter fun e => e.1 = x).card ≤ 6 := by
    intro x
    by_cases hx : x ∈ W
    · have hs : (E.filter fun e => e.1 = x) ⊆ (Y.erase (β x)).image (fun y => (x,y)) := by
        rintro ⟨u,v⟩ h
        obtain ⟨he,hux⟩ := mem_filter.mp h
        change u = x at hux
        subst u
        obtain ⟨_,hv,hn⟩ := info (x,v) he
        exact mem_image.mpr ⟨v,mem_erase.mpr ⟨hn.symm,hv⟩,rfl⟩
      exact (card_le_card hs).trans (card_image_le.trans (by
        rw [card_erase_of_mem (hβ x hx),hY]))
    · have hn : (E.filter fun e => e.1 = x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he',rfl⟩ := mem_filter.mp he
        exact hx (info e he').1
      simp [hn]
  have hr : ∀ y : Pt, (E.filter fun e => e.2 = y).card ≤ 6 := by
    intro y
    have hs : (E.filter fun e => e.2 = y) ⊆ W.image (fun x => (x,y)) := by
      rintro ⟨u,v⟩ h
      obtain ⟨he,hvy⟩ := mem_filter.mp h
      change v = y at hvy
      subst v
      exact mem_image.mpr ⟨u,(info (u,y) he).1,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans hW.le)
  obtain ⟨c,hleft,hright⟩ := E19NearBlock.bipartite_edge_coloring E 6 hl hr
  have pick : ∀ a ∈ blue W Y β, ∃ e : E, edge e.1 = a := by
    intro a ha
    obtain ⟨e,he,he'⟩ := mem_image.mp ha
    exact ⟨⟨e,he⟩,he'⟩
  let f : Block → Fin 6 := fun a =>
    if ha : a ∈ blue W Y β then c (pick a ha).choose else 0
  refine ⟨f, ?_⟩
  intro a ha b hb hab hin
  let e := (pick a ha).choose
  let d := (pick b hb).choose
  have he : edge e.1 = a := (pick a ha).choose_spec
  have hd : edge d.1 = b := (pick b hb).choose_spec
  have hne : e ≠ d := by
    intro hh
    exact hab (he.symm.trans (hh ▸ hd))
  have he' := info _ e.2
  have hd' := info _ d.2
  simp only [f,dif_pos ha,dif_pos hb]
  rw [← he, ← hd] at hin
  obtain ⟨p,hp⟩ := hin
  simp only [edge,mem_inter,mem_insert,mem_singleton] at hp
  rcases hp with ⟨hp|hp,hq|hq⟩
  · exact hleft e d hne (hp.symm.trans hq)
  · exact (Finset.disjoint_left.mp hdis he'.1 (hp.symm.trans hq ▸ hd'.2.1)).elim
  · exact (Finset.disjoint_left.mp hdis hd'.1 (hq.symm.trans hp ▸ he'.2.1)).elim
  · exact hright e d hne (hp.symm.trans hq)

lemma combine {G R B : Fam} (h : G ⊆ R ∪ B) (hr : Seven R)
    (hb : ∃ c : Block → Fin 6, ∀ a ∈ B, ∀ b ∈ B,
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    ∃ c : Block → Fin 13, ∀ a b : Block, a ∈ G → b ∈ G →
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  obtain ⟨r,hR⟩ := hr
  obtain ⟨s,hB⟩ := hb
  let g (a : Block) : Fin 13 := if a ∈ R then ⟨(r a).val,by omega⟩ else ⟨7+(s a).val,by omega⟩
  refine ⟨g,?_⟩
  intro a b ha hb' hne hint
  by_cases har : a ∈ R <;> by_cases hbr : b ∈ R
  · have hh := hR a har b hbr hne hint
    simp only [g,if_pos har,if_pos hbr]
    intro hEq
    have he := congrArg Fin.val hEq
    exact hh (Fin.ext he)
  · simp only [g,if_pos har,if_neg hbr]
    intro hEq
    have he : (r a).val = 7 + (s b).val := congrArg Fin.val hEq
    omega
  · simp only [g,if_neg har,if_pos hbr]
    intro hEq
    have he : 7 + (s a).val = (r b).val := congrArg Fin.val hEq
    omega
  · have hh := hB a ((mem_union.mp (h ha)).resolve_left har)
        b ((mem_union.mp (h hb')).resolve_left hbr) hne hint
    simp only [g,if_neg har,if_neg hbr]
    intro hEq
    have he : 7 + (s a).val = 7 + (s b).val := congrArg Fin.val hEq
    exact hh (Fin.ext (Nat.add_left_cancel he))

end SupportSeven

namespace SupportSeven

open Finset

/-- Every required block is internal, in the star or matching, or a remaining cross pair. -/
lemma covers {L : Fam} {X Y : Block} {z : Pt} (β : Pt → Pt) (hX : X.card = 5)
    (hY : Y.card = 7) (hzX : z ∉ X) (hd : Disjoint (insert z X) Y) :
    insert X L ∪ spare (insert X L) univ ⊆
      red (L ∪ spare L Y) X z β ∪ blue (insert z X) Y β := by
  let K := L ∪ spare L Y
  let R := red K X z β
  let W := insert z X
  let B := blue W Y β
  have hAll : W ∪ Y = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hd,card_insert_of_notMem hzX,hX,hY]
    rfl
  have part : ∀ i, i ∈ W ∨ i ∈ Y := by
    intro i
    exact mem_union.mp (by rw [hAll]; exact mem_univ i)
  have hin : insert X (insert {z,β z} K) ⊆ R := subset_union_left.trans subset_union_left
  have hK : K ⊆ R ∪ B := (subset_insert _ _).trans
    ((subset_insert _ _).trans (hin.trans subset_union_left))
  have hstar : star X z ⊆ R ∪ B :=
    (show star X z ⊆ R from subset_union_right.trans subset_union_left).trans subset_union_left
  have cross : ∀ u ∈ W, ∀ v ∈ Y, ({u,v} : Block) ∈ R ∪ B := by
    intro u hu v hv
    by_cases he : β u = v
    · subst v
      rcases mem_insert.mp hu with rfl|hu
      · exact mem_union.mpr (.inl (hin (mem_insert_of_mem (mem_insert_self _ _))))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨u,hu,rfl⟩))))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨(u,v),
        mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,he⟩,rfl⟩))
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · rcases mem_insert.mp ha with rfl|ha
    · exact mem_union.mpr (.inl (hin (mem_insert_self _ _)))
    · exact hK (mem_union.mpr (.inl ha))
  obtain ⟨_,h2,hfree⟩ := spare_info ha
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp h2
  rcases part u with hu|hu <;> rcases part v with hv|hv
  · rcases mem_insert.mp hu with hu|hu <;> rcases mem_insert.mp hv with hv|hv
    · exact (hne (hu.trans hv.symm)).elim
    · rw [hu,pair_comm]
      exact hstar (mem_image.mpr ⟨v,hv,rfl⟩)
    · rw [hv]
      exact hstar (mem_image.mpr ⟨u,hu,rfl⟩)
    · exact (hfree X (mem_insert_self _ _)
        (insert_subset hu (singleton_subset_iff.mpr hv))).elim
  · exact cross u hu v hv
  · rw [pair_comm]
    exact cross v hv u hu
  · exact hK (mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset hu (singleton_subset_iff.mpr hv),h2⟩,
        fun a ha' => hfree a (mem_insert_of_mem ha')⟩)))

lemma color_all {L : Fam} {X Y : Block} (hY : L.biUnion id = Y)
    (hx : X.card = 5) (hy : Y.card = 7) (hxy : Disjoint X Y) (hlin : Linear L)
    (hc : 5 ≤ L.card) (h3 : ∀ a ∈ L, 3 ≤ a.card) :
    ∃ c : Block → Fin 13, ∀ a b : Block, a ∈ insert X L ∪ spare (insert X L) univ →
      b ∈ insert X L ∪ spare (insert X L) univ →
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  have hlt : (X ∪ Y).card < (univ : Block).card := by
    rw [card_union_of_disjoint hxy,hx,hy,card_univ,Fintype.card_fin]
    decide
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hzX : z ∉ X := fun h => hz (mem_union.mpr (.inl h))
  have hzY : z ∉ Y := fun h => hz (mem_union.mpr (.inr h))
  have hd : Disjoint (insert z X) Y := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rcases mem_insert.mp hu with hu|hu
    · exact hzY (hu ▸ hv)
    · exact Finset.disjoint_left.mp hxy hu hv
  obtain ⟨y0,h0,he⟩ := choose_exception hY hy hlin hc h3
  obtain ⟨β,hbz,hb,hi⟩ := choose_partner hx hy hzX h0
  obtain ⟨hk,hk0,hk4⟩ := seven_internal hy hY hlin h3 h0 he
  have hin : ∀ a ∈ L ∪ spare L Y, a ⊆ Y := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact hY ▸ inside ha
    · exact (spare_info ha).1
  have hw : (insert z X).card = 6 := by rw [card_insert_of_notMem hzX,hx]
  apply combine (covers (L:=L) β hx hy hzX hd)
  · apply red_coloring hx hxy hzX hzY hin hb hi hk
    · rwa [hbz]
    · rwa [hbz]
  · exact blue_coloring hw hy hd hb

end SupportSeven

open SupportSeven in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1_H1_R1_H3_R1.H2
  intro key q M V D
  let eligible : Fam → Prop := fun G => V G ∧ D G ∧
    ∃ x ∈ G, key (G.erase x) < 2328903525519295347110
  let T : Finset Fam := Finset.univ.filter eligible
  refine ⟨T, ?_, ?_, ?_⟩
  · intro G hG
    have he : eligible G := (Finset.mem_filter.mp hG).2
    exact ⟨he.1,he.2.1⟩
  · intro G hG
    have he : eligible G := (Finset.mem_filter.mp hG).2
    obtain ⟨hV,hD,x,hx,hu⟩ := he
    let L := G.erase x
    let Y := L.biUnion id
    have hn : 5 ≤ L.card := by
      dsimp [L]
      rw [Finset.card_erase_of_mem hx]
      exact Nat.sub_le_sub_right hD.1 1
    have hmax : x.card ≤ 5 := (hV.1 x hx).2
    have hin : x ∪ Y = G.biUnion id := by
      simpa only [Y,L,Finset.biUnion_insert,id_eq] using
        congrArg (fun S : Fam => S.biUnion id) (Finset.insert_erase hx)
    have hc : (x ∪ Y).card = 12 := by rw [hin]; exact hD.2.2
    have hcount := Finset.card_union_add_card_inter x Y
    have hlo : (Y.card * 16 + L.card) * 2 ^ 64 ≤ key (G.erase x) :=
      Nat.le_add_right _ _
    have hlt : Y.card * 16 + L.card < 127 := by
      by_contra! h
      exact ((not_le_of_gt hu) (le_trans (by decide : 2328903525519295347110 ≤ 127 * 2 ^ 64)
        ((Nat.mul_le_mul_right _ h).trans hlo)))
    have hY : Y.card = 7 := by omega
    have hX : x.card = 5 := by omega
    have hdis : Disjoint x Y :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hlin : Linear G := hV.2.1
    have hle : L ⊆ G := Finset.erase_subset x G
    have ht : ∀ a ∈ L, 3 ≤ a.card := fun a ha => (hV.1 a (hle ha)).1
    have ht' := all_triples (hlin.mono hle) hn hY ht
    have hc' := color_all (L:=L) rfl hX hY hdis (hlin.mono hle) hn (fun a ha => (ht' a ha).ge)
    have heq : insert x L = G := Finset.insert_erase hx
    rw [heq] at hc'
    exact hc'
  · rintro G hV hD ⟨x,hx,_,_,hu⟩
    have he : eligible G := ⟨hV,hD,x,hx.1,hu⟩
    refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G,he⟩, Equiv.refl _, ?_⟩
    have hid : Finset.map (Equiv.refl (Fin 13)).toEmbedding = id := by
      funext A
      exact Finset.map_refl (s := A)
    rw [hid,Finset.image_id]
