import OMAReductions.R_Erdos734_erdos_734_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @ilpoli
-- Diagonal development follows the construction of Malek Zribi.
-- The proof counts missing differences on pairs of columns a < b.

open Finset

namespace Erdos734Counting

private def forward {q : ℕ} (s : Finset (Fin q)) : Finset (Fin q × Fin q) :=
  s.offDiag.filter fun ab ↦ ab.1 < ab.2

private theorem mem_forward {q : ℕ} {s : Finset (Fin q)} {a b : Fin q} :
    (a,b) ∈ forward s ↔ a ∈ s ∧ b ∈ s ∧ a < b := by
  simp only [forward, mem_filter, mem_offDiag]
  exact ⟨fun ⟨⟨ha,hb,_⟩,hab⟩ ↦ ⟨ha,hb,hab⟩,
    fun ⟨ha,hb,hab⟩ ↦ ⟨⟨ha,hb,ne_of_lt hab⟩,hab⟩⟩

private theorem double_card_forward {q : ℕ} (s : Finset (Fin q)) :
    2*(forward s).card = s.card*(s.card-1) := by
  let swap : (Fin q × Fin q) ↪ (Fin q × Fin q) := (Equiv.prodComm _ _).toEmbedding
  have hpart : s.offDiag.filter (fun ab ↦ ¬ ab.1 < ab.2) = (forward s).map swap := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_offDiag, mem_map]
    constructor
    · rintro ⟨⟨ha,hb,hab⟩,hlt⟩
      exact ⟨(b,a),mem_forward.mpr ⟨hb,ha,lt_of_le_of_ne (le_of_not_gt hlt) hab.symm⟩,rfl⟩
    · rintro ⟨⟨b',a'⟩,hmem,hab⟩
      have he : a'=a ∧ b'=b := Prod.mk.inj hab
      obtain ⟨rfl,rfl⟩ := he
      obtain ⟨hb,ha,hba⟩ := mem_forward.mp hmem
      exact ⟨⟨ha,hb,ne_of_gt hba⟩,not_lt_of_gt hba⟩
  have hs := card_filter_add_card_filter_not (s := s.offDiag) (p := fun ab ↦ ab.1 < ab.2)
  change (forward s).card + _ = _ at hs
  rw [hpart,card_map,offDiag_card] at hs
  simpa [Nat.mul_sub_left_distrib, two_mul] using hs

private def wordDifference {q p : ℕ} (w : Fin q → ZMod p) :
    (Fin q × Fin q) ↪ ((Fin q × Fin q) × ZMod p) where
  toFun ab := (ab,w ab.1-w ab.2)
  inj' := fun _ _ h ↦ congrArg Prod.fst h

private def accounted {q p m : ℕ} (S : Fin m → Finset (Fin q))
    (w : Fin m → Fin q → ZMod p) (i : Fin m) : Finset ((Fin q × Fin q) × ZMod p) :=
  (forward (S i)).map (wordDifference (w i))

private theorem mem_accounted {q p m : ℕ} {S : Fin m → Finset (Fin q)}
    {w : Fin m → Fin q → ZMod p} {i : Fin m} {a b : Fin q} {d : ZMod p} :
    ((a,b),d) ∈ accounted S w i ↔ a ∈ S i ∧ b ∈ S i ∧ a < b ∧ w i a-w i b=d := by
  simp only [accounted, mem_map]
  constructor
  · rintro ⟨⟨a',b'⟩,hm,he⟩
    have hab := Prod.mk.inj (congrArg Prod.fst he)
    obtain ⟨rfl,rfl⟩ := hab
    obtain ⟨ha,hb,hab⟩ := mem_forward.mp hm
    exact ⟨ha,hb,hab,congrArg Prod.snd he⟩
  · rintro ⟨ha,hb,hab,hd⟩
    exact ⟨(a,b),mem_forward.mpr ⟨ha,hb,hab⟩,Prod.ext rfl hd⟩

private theorem unique_word {q p m : ℕ} {S : Fin m → Finset (Fin q)}
    {w : Fin m → Fin q → ZMod p}
    (pack : ∀ i j : Fin m, i ≠ j →
      Set.InjOn (fun a ↦ w i a-w j a) (↑(S i ∩ S j) : Set (Fin q)))
    {a b : Fin q} {d : ZMod p} {i j : Fin m}
    (hi : ((a,b),d) ∈ accounted S w i) (hj : ((a,b),d) ∈ accounted S w j) : i=j := by
  obtain ⟨hia,hib,hab,hid⟩ := mem_accounted.mp hi
  obtain ⟨hja,hjb,_,hjd⟩ := mem_accounted.mp hj
  by_contra hij
  refine (ne_of_lt hab) (pack i j hij (mem_inter.mpr ⟨hia,hja⟩) (mem_inter.mpr ⟨hib,hjb⟩) ?_)
  rw [sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using sub_eq_sub_iff_add_eq_add.mp (hid.trans hjd.symm)

private def missing {q p m : ℕ} [Fintype (ZMod p)] (S : Fin m → Finset (Fin q))
    (w : Fin m → Fin q → ZMod p) : Finset ((Fin q × Fin q) × ZMod p) :=
  (forward univ).product univ \ univ.biUnion (accounted S w)

private theorem missing_card {q p m B : ℕ} [NeZero p] {S : Fin m → Finset (Fin q)}
    {w : Fin m → Fin q → ZMod p}
    (pack : ∀ i j : Fin m, i ≠ j →
      Set.InjOn (fun a ↦ w i a-w j a) (↑(S i ∩ S j) : Set (Fin q)))
    (budget : q*(q-1)*p ≤ (∑ i, (S i).card*((S i).card-1))+2*B) :
    (missing S w).card ≤ B := by
  let all := (forward (univ : Finset (Fin q))).product (univ : Finset (ZMod p))
  let used := (univ : Finset (Fin m)).biUnion (accounted S w)
  have hsub : used ⊆ all := by
    intro ⟨⟨a,b⟩,d⟩ hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
    have hab := (mem_accounted.mp hi).2.2.1
    exact mem_product.mpr ⟨mem_forward.mpr ⟨mem_univ _,mem_univ _,hab⟩,mem_univ _⟩
  have hused : used.card = ∑ i, (forward (S i)).card := by
    rw [show used = univ.biUnion (accounted S w) from rfl,card_biUnion]
    · simp [accounted]
    · intro i _ j _ hij
      refine disjoint_left.mpr ?_
      intro ⟨⟨a,b⟩,d⟩ hi hj
      exact hij (unique_word pack hi hj)
  have hall : 2*all.card = q*(q-1)*p := by
    have h := double_card_forward (univ : Finset (Fin q))
    dsimp [all]
    rw [card_product,card_univ,ZMod.card,← mul_assoc,h,card_univ,Fintype.card_fin]
  have hcount : 2*used.card = ∑ i, (S i).card*((S i).card-1) := by
    rw [hused,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ double_card_forward (S i)
  have hparts : (missing S w).card + used.card = all.card :=
    card_sdiff_add_card_eq_card hsub
  omega

private abbrev CompletedIndex {q p m : ℕ} [Fintype (ZMod p)]
    (S : Fin m → Finset (Fin q)) (w : Fin m → Fin q → ZMod p) :=
  Fin m ⊕ ↥(missing S w)

private def completedSupport {q p m : ℕ} [Fintype (ZMod p)]
    (S : Fin m → Finset (Fin q)) (w : Fin m → Fin q → ZMod p) :
    CompletedIndex S w → Finset (Fin q)
  | .inl i => S i
  | .inr h => {h.val.1.1,h.val.1.2}

private def completedLabel {q p m : ℕ} [Fintype (ZMod p)]
    (S : Fin m → Finset (Fin q)) (w : Fin m → Fin q → ZMod p) :
    CompletedIndex S w → Fin q → ZMod p
  | .inl i => w i
  | .inr h => fun a ↦ if a=h.val.1.1 then h.val.2 else 0

private theorem mem_missing {q p m : ℕ} [Fintype (ZMod p)]
    {S : Fin m → Finset (Fin q)} {w : Fin m → Fin q → ZMod p}
    {a b : Fin q} {d : ZMod p} :
    ((a,b),d) ∈ missing S w ↔ a < b ∧ ¬ ∃ i : Fin m, ((a,b),d) ∈ accounted S w i := by
  simp [missing,mem_sdiff,mem_product,mem_forward,mem_biUnion]

private theorem added_word_iff {q p m : ℕ} [Fintype (ZMod p)]
    {S : Fin m → Finset (Fin q)} {w : Fin m → Fin q → ZMod p}
    (h : ↥(missing S w)) {a b : Fin q} {d : ZMod p} (hab : a < b) :
    (a ∈ completedSupport S w (.inr h) ∧ b ∈ completedSupport S w (.inr h) ∧
      completedLabel S w (.inr h) a-completedLabel S w (.inr h) b=d) ↔
      ((a,b),d)=h.val := by
  have huv : h.val.1.1 < h.val.1.2 := (mem_missing.mp h.property).1
  constructor
  · intro hm
    change (a ∈ {h.val.1.1,h.val.1.2} ∧ b ∈ {h.val.1.1,h.val.1.2} ∧ _) at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with ⟨ha | ha,hb | hb,hd⟩
    · rw [ha,hb] at hab
      exact (lt_irrefl _ hab).elim
    · have hne := ne_of_gt huv
      rw [ha,hb] at hd
      simp [completedLabel,hne] at hd
      exact Prod.ext (Prod.ext ha hb) hd.symm
    · rw [ha,hb] at hab
      exact (not_lt_of_gt huv hab).elim
    · rw [ha,hb] at hab
      exact (lt_irrefl _ hab).elim
  · intro he
    have hp := congrArg Prod.fst he
    have ha : a = h.val.1.1 := congrArg Prod.fst hp
    have hb : b = h.val.1.2 := congrArg Prod.snd hp
    have hd : d = h.val.2 := congrArg Prod.snd he
    simp [completedSupport,completedLabel,ha,hb,hd,ne_of_gt huv]

private theorem completed_difference {q p m : ℕ} [Fintype (ZMod p)]
    {S : Fin m → Finset (Fin q)} {w : Fin m → Fin q → ZMod p}
    (pack : ∀ i j : Fin m, i ≠ j →
      Set.InjOn (fun a ↦ w i a-w j a) (↑(S i ∩ S j) : Set (Fin q)))
    {a b : Fin q} (hab : a < b) (d : ZMod p) :
    ∃! i : CompletedIndex S w,
      a ∈ completedSupport S w i ∧ b ∈ completedSupport S w i ∧
      completedLabel S w i a-completedLabel S w i b=d := by
  have old (i : Fin m) :
      (a ∈ completedSupport S w (.inl i) ∧ b ∈ completedSupport S w (.inl i) ∧
        completedLabel S w (.inl i) a-completedLabel S w (.inl i) b=d) ↔
        ((a,b),d) ∈ accounted S w i := by
    simp [completedSupport,completedLabel,mem_accounted,hab]
  by_cases hf : ∃ i : Fin m, ((a,b),d) ∈ accounted S w i
  · obtain ⟨i,hi⟩ := hf
    refine ⟨.inl i,(old i).mpr hi,?_⟩
    rintro (j | h) hj
    · exact congrArg Sum.inl (unique_word pack ((old j).mp hj) hi)
    · have he := (added_word_iff h hab).mp hj
      exact ((mem_missing.mp (he ▸ h.property)).2 ⟨i,hi⟩).elim
  · let h : ↥(missing S w) := ⟨((a,b),d),mem_missing.mpr ⟨hab,hf⟩⟩
    refine ⟨.inr h,(added_word_iff h hab).mpr rfl,?_⟩
    rintro (j | h') hj
    · exact (hf ⟨j,(old j).mp hj⟩).elim
    · exact congrArg Sum.inr (Subtype.ext ((added_word_iff h' hab).mp hj).symm)

private theorem completedSupport_bounds {q p m : ℕ} [Fintype (ZMod p)]
    {S : Fin m → Finset (Fin q)} {w : Fin m → Fin q → ZMod p}
    (hs : ∀ i, 2 ≤ (S i).card) (i : CompletedIndex S w) :
    2 ≤ (completedSupport S w i).card ∧ (completedSupport S w i).card ≤ q := by
  have hlt : (completedSupport S w i).card ≤ q := by
    simpa using card_le_univ (completedSupport S w i)
  refine ⟨?_,hlt⟩
  cases i with
  | inl i => exact hs i
  | inr h =>
    have he := ne_of_lt (mem_missing.mp h.property).1
    simp [completedSupport,he]

private def inWindow (j size : ℕ) : Prop := j^2 ≤ size ∧ size < (j+1)^2

private instance (j size : ℕ) : Decidable (inWindow j size) :=
  inferInstanceAs (Decidable (j^2 ≤ size ∧ size < (j+1)^2))

private theorem completed_histogram {q p m B K : ℕ} [NeZero p]
    {S : Fin m → Finset (Fin q)} {w : Fin m → Fin q → ZMod p}
    (hmissing : (missing S w).card ≤ B)
    (hprior : ∀ j, (univ.filter (fun i ↦ inWindow j (S i).card)).card ≤ K*(2*j+1))
    (j : ℕ) :
    (univ.filter (fun i ↦ inWindow j (completedSupport S w i).card)).card ≤ K*(2*j+1)+B := by
  have hsub :
      (univ : Finset (CompletedIndex S w)).filter (fun i ↦ inWindow j (completedSupport S w i).card)
      ⊆ (univ.filter (fun i ↦ inWindow j (S i).card)).disjSum univ := by
    rintro (i | h) hm
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩)
    · simp
  have hle := card_le_card hsub
  rw [card_disjSum,card_univ,Fintype.card_coe] at hle
  exact hle.trans (Nat.add_le_add (hprior j) hmissing)

private def column {q p : ℕ} [Fintype (ZMod p)] (a : Fin q) : Finset (Fin q × ZMod p) :=
  univ.map ⟨fun d ↦ (a,d), fun _ _ he ↦ congrArg Prod.snd he⟩

private def translateBlock {q p : ℕ} (s : Finset (Fin q)) (w : Fin q → ZMod p)
    (t : ZMod p) : Finset (Fin q × ZMod p) :=
  s.map ⟨fun a ↦ (a,w a+t), fun _ _ he ↦ congrArg Prod.fst he⟩

private theorem mem_column {q p : ℕ} [Fintype (ZMod p)] {a : Fin q} {x : Fin q × ZMod p} :
    x ∈ column a ↔ x.1=a := by
  rw [column,mem_map]
  exact ⟨fun ⟨d,_,he⟩ ↦ (congrArg Prod.fst he).symm,
    fun he ↦ ⟨x.2,mem_univ _,Prod.ext he.symm rfl⟩⟩

private theorem mem_translateBlock {q p : ℕ} {s : Finset (Fin q)} {w : Fin q → ZMod p}
    {t : ZMod p} {x : Fin q × ZMod p} :
    x ∈ translateBlock s w t ↔ x.1 ∈ s ∧ w x.1+t=x.2 := by
  rw [translateBlock,mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    have he' : a=x.1 := congrArg Prod.fst he
    subst a
    exact ⟨ha,congrArg Prod.snd he⟩
  · rintro ⟨ha,he⟩
    exact ⟨x.1,ha,Prod.ext rfl he⟩

private def developed {q p : ℕ} [Fintype (ZMod p)] {I : Type} [Fintype I]
    (s : I → Finset (Fin q)) (w : I → Fin q → ZMod p) :
    Finset (Finset (Fin q × ZMod p)) :=
  (univ.image column) ∪
    ((univ : Finset (I × ZMod p)).image fun it ↦ translateBlock (s it.1) (w it.1) it.2)

private theorem developed_cover {q p : ℕ} [Fintype (ZMod p)] {I : Type} [Fintype I]
    {s : I → Finset (Fin q)} {w : I → Fin q → ZMod p}
    (cover : ∀ {a b : Fin q}, a < b → ∀ d : ZMod p,
      ∃! i : I, a ∈ s i ∧ b ∈ s i ∧ w i a-w i b=d)
    {x y : Fin q × ZMod p} (hxy : x ≠ y) :
    ∃! G, G ∈ developed s w ∧ x ∈ G ∧ y ∈ G := by
  have vertical (he : x.1=y.1) : ∃! G, G ∈ developed s w ∧ x ∈ G ∧ y ∈ G := by
    refine ⟨column x.1,⟨mem_union_left _ (mem_image.mpr ⟨x.1,mem_univ _,rfl⟩),
      mem_column.mpr rfl,mem_column.mpr he.symm⟩,?_⟩
    rintro G ⟨hG,hx,hy⟩
    rcases mem_union.mp hG with hG | hG
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hG
      rw [mem_column] at hx
      rw [hx]
    · obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp hG
      obtain ⟨_,hx⟩ := mem_translateBlock.mp hx
      obtain ⟨_,hy⟩ := mem_translateBlock.mp hy
      rw [he] at hx
      exact (hxy (Prod.ext he (hx.symm.trans hy))).elim
  have ascending {u v : Fin q × ZMod p} (huv : u.1 < v.1) :
      ∃! G, G ∈ developed s w ∧ u ∈ G ∧ v ∈ G := by
    obtain ⟨i,⟨hu,hv,hd⟩,hi⟩ := cover huv (u.2-v.2)
    let t := v.2-w i v.1
    have hut : w i u.1+t=u.2 := by
      dsimp [t]
      linear_combination hd
    have hvt : w i v.1+t=v.2 := by
      dsimp [t]
      ring
    refine ⟨translateBlock (s i) (w i) t,⟨?_,mem_translateBlock.mpr ⟨hu,hut⟩,
      mem_translateBlock.mpr ⟨hv,hvt⟩⟩,?_⟩
    · exact mem_union_right _ (mem_image.mpr ⟨(i,t),mem_univ _,rfl⟩)
    · rintro G ⟨hG,hum,hvm⟩
      rcases mem_union.mp hG with hcol | htr
      · obtain ⟨a,_,rfl⟩ := mem_image.mp hcol
        exact (ne_of_lt huv ((mem_column.mp hum).trans (mem_column.mp hvm).symm)).elim
      · obtain ⟨⟨j,t'⟩,_,rfl⟩ := mem_image.mp htr
        obtain ⟨hu',hut'⟩ := mem_translateBlock.mp hum
        obtain ⟨hv',hvt'⟩ := mem_translateBlock.mp hvm
        have hd' : w j u.1-w j v.1=u.2-v.2 := by linear_combination hut'-hvt'
        have hj : j=i := hi j ⟨hu',hv',hd'⟩
        subst j
        have hshift : t'=t := add_left_cancel (hvt'.trans hvt.symm)
        rw [hshift]
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact ascending h
  · exact vertical h
  · simpa only [and_comm (a := y ∈ _) (b := x ∈ _)] using ascending h

private theorem developed_histogram {q p : ℕ} [NeZero p] {I : Type} [Fintype I]
    {s : I → Finset (Fin q)} {w : I → Fin q → ZMod p} (j : ℕ) :
    ((developed s w).filter (fun T ↦ inWindow j T.card)).card ≤
      q+(univ.filter (fun i ↦ inWindow j (s i).card)).card*p := by
  let col := univ.image (column : Fin q → Finset (Fin q × ZMod p))
  let tr := (univ : Finset (I × ZMod p)).image fun it ↦ translateBlock (s it.1) (w it.1) it.2
  have hc : (col.filter (fun T ↦ inWindow j T.card)).card ≤ q := by
    exact (card_filter_le _ _).trans (by simpa [col] using (card_image_le :
      (univ.image (column : Fin q → Finset (Fin q × ZMod p))).card ≤ univ.card))
  have ht : (tr.filter (fun T ↦ inWindow j T.card)).card ≤
      (univ.filter (fun i ↦ inWindow j (s i).card)).card*p := by
    dsimp [tr]
    rw [filter_image]
    refine card_image_le.trans_eq ?_
    simp only [translateBlock, card_map]
    rw [← univ_product_univ]
    have hsplit := filter_product_left (s := (univ : Finset I))
      (t := (univ : Finset (ZMod p))) (fun i ↦ inWindow j (s i).card)
    rw [hsplit,card_product,card_univ,ZMod.card]
  change ((col ∪ tr).filter _).card ≤ _
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add hc ht)

private theorem developed_bounds {q p : ℕ} [NeZero p] {I : Type} [Fintype I]
    {s : I → Finset (Fin q)} {w : I → Fin q → ZMod p}
    (hq : 2 ≤ q) (hqp : q ≤ p)
    (hs : ∀ i, 2 ≤ (s i).card ∧ (s i).card ≤ q) {G : Finset (Fin q × ZMod p)}
    (hG : G ∈ developed s w) : 2 ≤ G.card ∧ G.card < q*p := by
  have hp : 2 ≤ p := hq.trans hqp
  have hpq : p < q*p := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) (show 0 < p by omega)
  rcases mem_union.mp hG with hG | hG
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hG
    simpa [column,ZMod.card] using And.intro hp hpq
  · obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp hG
    have hg := hs i
    simpa [translateBlock] using And.intro hg.1 ((hg.2.trans hqp).trans_lt hpq)

private theorem map_design {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {H : Finset (Finset α)} (h : H.IsPairwiseBalancedDesign) :
    (H.map e.finsetCongr.toEmbedding).IsPairwiseBalancedDesign := by
  constructor
  · intro G hG
    obtain ⟨G',hG',rfl⟩ := mem_map.mp hG
    simpa [Equiv.finsetCongr_apply] using h.1 G' hG'
  · intro T hT
    let T' := T.map e.symm.toEmbedding
    obtain ⟨G,⟨hG,hsub⟩,hU⟩ := h.2 T' (by simpa [T'] using hT)
    refine ⟨G.map e.toEmbedding,⟨?_,map_symm_subset.mp hsub⟩,?_⟩
    · exact mem_map.mpr ⟨G,hG,rfl⟩
    · rintro G' ⟨hG',hsub'⟩
      obtain ⟨F,hF,rfl⟩ := mem_map.mp hG'
      have hFG := hU F ⟨hF,map_symm_subset.mpr hsub'⟩
      rw [hFG]
      rfl

private theorem solution_core
    (q p m J K B : ℕ) (hq : 2 ≤ q) (hqp : q ≤ p) (hJ : p ≤ J*q)
    (S : Fin m → Finset (Fin q)) (w : Fin m → Fin q → ZMod p)
    (hs : ∀ i, 2 ≤ (S i).card)
    (pack : ∀ i j : Fin m, i ≠ j →
      Set.InjOn (fun a ↦ w i a-w j a) (↑(S i ∩ S j) : Set (Fin q)))
    (budget : q*(q-1)*p ≤ (∑ i, (S i).card*((S i).card-1))+2*B)
    (hist : ∀ j : ℕ, (univ.filter (fun i ↦ j^2 ≤ (S i).card ∧ (S i).card < (j+1)^2)).card
      ≤ K*(2*j+1)) :
    ∃ H : Finset (Finset (Fin (q*p))), H.IsPairwiseBalancedDesign ∧ (∀ T∈H, T.card < q*p) ∧
      ∀ j : ℕ, (H.filter (fun T ↦ j^2 ≤ T.card ∧ T.card < (j+1)^2)).card^2 ≤
        (J*(K+B+1)^2)*(q*p)*(2*j+1)^2 := by
  let _ : NeZero p := ⟨by omega⟩
  let s := completedSupport S w
  let v := completedLabel S w
  let G := developed s v
  have bounds {T} (hT : T ∈ G) : 2 ≤ T.card ∧ T.card < q*p :=
    developed_bounds hq hqp (completedSupport_bounds hs) hT
  have hd : G.IsPairwiseBalancedDesign := by
    refine ⟨fun T hT ↦ (bounds hT).1,?_⟩
    intro T hT
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hT
    simpa [insert_subset_iff, singleton_subset_iff] using
      (developed_cover (s := s) (w := v) (completed_difference pack) hxy)
  let e : (Fin q × ZMod p) ≃ Fin (q*p) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,Fintype.card_fin])
  refine ⟨G.map e.finsetCongr.toEmbedding,map_design e hd,?_,?_⟩
  · intro T hT
    obtain ⟨T',hT',rfl⟩ := mem_map.mp hT
    simpa [Equiv.finsetCongr_apply] using (bounds hT').2
  · intro j
    rw [filter_map,card_map]
    change (G.filter (fun T ↦ inWindow j (e.finsetCongr T).card)).card^2 ≤ _
    simp only [Equiv.finsetCongr_apply,card_map]
    let R := 2*j+1
    have hhist : (univ.filter (fun i ↦ inWindow j (s i).card)).card ≤ K*R+B :=
      completed_histogram (missing_card pack budget) hist j
    have hcount : (G.filter (fun T ↦ inWindow j T.card)).card ≤ p*(K+B+1)*R := by
      calc
        _ ≤ q+(univ.filter (fun i ↦ inWindow j (s i).card)).card*p :=
          developed_histogram j
        _ ≤ p+(K*R+B)*p := Nat.add_le_add hqp (Nat.mul_le_mul_right p hhist)
        _ = p*(K*R+B+1) := by ring
        _ ≤ p*(K+B+1)*R := by
          rw [mul_assoc]
          apply Nat.mul_le_mul_left
          have hB := Nat.mul_le_mul_left (B+1) (show 1 ≤ R by dsimp [R]; omega)
          calc
            K*R+B+1 = K*R+(B+1)*1 := by ring
            _ ≤ K*R+(B+1)*R := Nat.add_le_add_left hB _
            _ = _ := by ring
    calc
      _ ≤ (p*(K+B+1)*R)^2 := Nat.pow_le_pow_left hcount 2
      _ = p*p*(K+B+1)^2*R^2 := by ring
      _ ≤ (J*q)*p*(K+B+1)^2*R^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hJ))
      _ = _ := by dsimp [R]; ring

end Erdos734Counting

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R1_H2_R1_H1_R1.H2 := by
  exact Erdos734Counting.solution_core
