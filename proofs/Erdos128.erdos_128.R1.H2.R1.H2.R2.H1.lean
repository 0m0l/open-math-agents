import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R2
import Mathlib

-- Sparse halves for the small orders in this reduction.
-- The two-neighbourhood argument below handles the tight 4-regular case.
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R1

namespace SmallHalf
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def Found : Prop :=
  ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
    50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

private def Free (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w

private abbrev N (v : V) := (univ : Finset V).filter (G.Adj v)
private abbrev hits (I : Finset V) (v : V) := (I.filter (G.Adj v)).card

private theorem joinFree (I Y : Finset V) (hI : Free G I) (hY : Free G Y)
    (hdis : Disjoint I Y) (hs : Fintype.card V ≤ 2 * (I.card + Y.card) + 1)
    (h : 50 * (∑ y ∈ Y, hits G I y) ≤ Fintype.card V ^ 2) : Found G := by
  refine ⟨↑(I ∪ Y), ?_, ?_⟩
  · rw [Set.ncard_coe_finset,card_union_of_disjoint hdis]
    exact hs
  · have e := two_mul_induce G (I ∪ Y)
    rw [D_union G I Y hdis hI] at e
    have t : (∑ y ∈ Y, (Y.filter (G.Adj y)).card) = 0 := by
      refine sum_eq_zero fun y hy => ?_
      rw [filter_eq_empty_iff.mpr (hY y hy),card_empty]
    rw [t,zero_add] at e
    change 50 * (∑ y ∈ Y, (I.filter (G.Adj y)).card) ≤ _ at h
    omega

private theorem doneFree (I : Finset V) (hI : Free G I)
    (hs : Fintype.card V ≤ 2 * I.card + 1) : Found G :=
  joinFree G I ∅ hI (by simp [Free]) (by simp) (by simpa) (by simp)

private theorem pairIn (hcf : G.CliqueFree 3) (S : Finset V) (hc : 3 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq hc
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp htc
  have ha : a ∈ S := ht (by simp)
  have hb : b ∈ S := ht (by simp)
  have hc' : c ∈ S := ht (by simp)
  by_cases h : G.Adj a b
  · by_cases k : G.Adj a c
    · exact ⟨b,hb,c,hc',bc,fun e =>
        hcf {a,b,c} (is3Clique_triple_iff.mpr ⟨h,k,e⟩)⟩
    exact ⟨a,ha,c,hc',ac,k⟩
  exact ⟨a,ha,b,hb,ab,h⟩

private theorem pairFree (x y : V) (h : ¬ G.Adj x y) :
    Free G ({x,y} : Finset V) := by
  have h' : ¬ G.Adj y x := fun e => h e.symm
  simp [Free,h,h']

private theorem cross (I : Finset V) :
    (∑ v ∈ Iᶜ, hits G I v) = ∑ u ∈ I, hits G Iᶜ u := by
  simp only [hits,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm]

private theorem addOne (I : Finset V) (hI : Free G I)
    (d t : ℕ) (hd : ∀ v, (N G v).card ≤ d)
    (hs : Fintype.card V ≤ 2 * (I.card + 1) + 1)
    (hb : 50 * t ≤ Fintype.card V ^ 2)
    (hc : I.card * d < Iᶜ.card * (t + 1)) : Found G := by
  have ex : ∃ v ∈ Iᶜ, hits G I v ≤ t := by
    by_contra! h
    have bad : Iᶜ.card * (t + 1) ≤ I.card * d := calc
      _ = ∑ _v ∈ Iᶜ, (t + 1) := by simp
      _ ≤ ∑ v ∈ Iᶜ, hits G I v := sum_le_sum fun v hv => h v hv
      _ = ∑ u ∈ I, hits G Iᶜ u := cross G I
      _ ≤ ∑ _u ∈ I, d := sum_le_sum fun u _ =>
        (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hd u)
      _ = _ := by simp
    omega
  obtain ⟨v,hv,h⟩ := ex
  apply joinFree G I {v} hI (by simp [Free])
  · simpa using mem_compl.mp hv
  · simpa using hs
  · rw [sum_singleton]
    omega

-- If every outside vertex sees a strict majority of I, no two of
-- them are adjacent. Otherwise extend I by one vertex at cost at most two.
private theorem five (hcf : G.CliqueFree 3) (I : Finset V) (hI : Free G I)
    (hi : I.card = 5) (hn : 12 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 13) :
    Found G := by
  by_cases e : ∃ v ∈ Iᶜ, hits G I v ≤ 2
  · obtain ⟨v,hv,h⟩ := e
    apply joinFree G I {v} hI (by simp [Free])
    · simpa using mem_compl.mp hv
    · rw [hi,card_singleton]; omega
    · rw [sum_singleton]
      exact (show 50 * hits G I v ≤ 12^2 by omega).trans (Nat.pow_le_pow_left hn _)
  push Not at e
  apply doneFree G Iᶜ _ (by rw [card_compl]; omega)
  intro u hu w hw huw
  have dis : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj w)) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact hcf {u,w,z} (is3Clique_triple_iff.mpr
      ⟨huw,(mem_filter.mp hz).2,(mem_filter.mp hz').2⟩)
  have hh := card_le_card (union_subset (filter_subset (G.Adj u) I) (filter_subset (G.Adj w) I))
  rw [card_union_of_disjoint dis] at hh
  have hu' := e u hu
  have hw' := e w hw
  unfold hits at hu' hw'
  omega

-- The delicate case has maximum degree four. At least two vertices
-- outside the neighbourhood I and its centre hit I at most once.
private theorem four (hcf : G.CliqueFree 3) (v : V) (hd : ∀ w, (N G w).card ≤ 4)
    (hv : (N G v).card = 4) (hn : 12 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 13) :
    Found G := by
  let I := N G v
  have hi : I.card = 4 := hv
  have hI : Free G I := nbhd_indep G hcf v
  have hvc : v ∈ Iᶜ := by simp [I,N]
  let J := Iᶜ.erase v
  have hj : 7 ≤ J.card := by
    dsimp only [J]
    rw [card_erase_of_mem hvc,card_compl,hi]
    omega
  have out (y : V) (hy : y ∈ J) : y ∉ I := mem_compl.mp (mem_erase.mp hy).2
  by_cases empty : ∃ x ∈ J, hits G I x = 0
  · obtain ⟨x,hx,he⟩ := empty
    have e : ∀ u ∈ I, ¬ G.Adj x u := filter_eq_empty_iff.mp (card_eq_zero.mp he)
    apply five G hcf (insert x I) _ (by rw [card_insert_of_notMem (out x hx),hi]) hn hn'
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | hau <;> rcases mem_insert.mp hb with rfl | hbu
    · simp
    · exact e _ hbu
    · exact fun h => e _ hau h.symm
    exact hI _ hau _ hbu
  push Not at empty
  let L := J.filter (fun x => hits G I x ≤ 1)
  by_cases hl : 3 ≤ L.card
  · obtain ⟨x,hx,y,hy,ne,non⟩ := pairIn G hcf L hl
    obtain ⟨hxj,hxi⟩ := mem_filter.mp hx
    obtain ⟨hyj,hyi⟩ := mem_filter.mp hy
    apply joinFree G I {x,y} hI (pairFree G x y non)
    · simp [out x hxj,out y hyj]
    · rw [hi,card_pair ne]; omega
    · rw [sum_pair ne]
      exact (show 50 * (hits G I x + hits G I y) ≤ 12 ^ 2 by omega).trans
        (Nat.pow_le_pow_left hn _)
  have vc : hits G I v = 4 := by
    have hh : I.filter (G.Adj v) = I := filter_eq_self.mpr fun a ha => (mem_filter.mp ha).2
    unfold hits
    rw [hh,hi]
  have balance : (∑ u ∈ J, hits G I u) + 4 = ∑ a ∈ I, hits G Iᶜ a := by
    rw [← cross G I, ← sum_erase_add _ _ hvc,vc]
  have upper (a : V) (_ha : a ∈ I) : hits G Iᶜ a ≤ 4 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hd a)
  have cap : (∑ a ∈ I, hits G Iᶜ a) ≤ 16 := by
    simpa [hi] using sum_le_sum upper
  let f := fun y => hits G I y + if hits G I y ≤ 1 then 1 else 0
  have lower (y : V) (hy : y ∈ J) : 2 ≤ f y := by
    have := empty y hy
    dsimp [f]
    split <;> omega
  have total : (∑ y ∈ J, f y) = (∑ y ∈ J, hits G I y) + L.card := by
    dsimp only [f,L]
    rw [sum_add_distrib,card_filter]
  have low : J.card * 2 ≤ ∑ y ∈ J, f y := by simpa using sum_le_sum lower
  have totals : (∑ a ∈ I, hits G Iᶜ a) = 16 ∧ (∑ y ∈ J, f y) = J.card * 2 ∧ L.card = 2 := by
    omega
  have maxTwo (y : V) (hy : y ∈ J) : hits G I y ≤ 2 := by
    by_contra! h
    have e : (∑ _i ∈ J, (2 : ℕ)) < ∑ i ∈ J, f i := by
      apply sum_lt_sum lower
      exact ⟨y,hy,by dsimp [f]; omega⟩
    simp only [sum_const,smul_eq_mul] at e
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨hxj,hxi⟩ := mem_filter.mp hx
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < hits G I x by have := empty x hxj; omega)
  obtain ⟨hai,hxa⟩ := mem_filter.mp ha
  have ha4 : (N G a).card = 4 := by
    by_contra h
    have strict : (∑ a ∈ I, hits G Iᶜ a) < ∑ _a ∈ I, (4 : ℕ) := by
      apply sum_lt_sum upper
      refine ⟨a,hai,?_⟩
      have e : hits G Iᶜ a ≤ (N G a).card :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      have := hd a
      omega
    simp only [sum_const,smul_eq_mul,hi] at strict
    omega
  -- We have equality in both counts. Drop a from N(v) and v from N(a).
  -- The vertex x costs zero edges, the other two cost at most one each.
  let T := (N G a).erase v
  have av : v ∈ N G a := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hai).2.symm⟩
  have ht : T.card = 3 := by dsimp [T]; rw [card_erase_of_mem av,ha4]
  have xt : x ∈ T := mem_erase.mpr ⟨(mem_erase.mp hxj).1,mem_filter.mpr ⟨mem_univ _,hxa.symm⟩⟩
  have rel (y : V) (hy : y ∈ T) : y ∈ J ∧ hits G (I.erase a) y + 1 = hits G I y := by
    obtain ⟨ne,hy'⟩ := mem_erase.mp hy
    have hay : G.Adj a y := (mem_filter.mp hy').2
    refine ⟨mem_erase.mpr ⟨ne,mem_compl.mpr fun e => hI a hai y e hay⟩,?_⟩
    have hay' : a ∈ I.filter (G.Adj y) := mem_filter.mpr ⟨hai,hay.symm⟩
    unfold hits
    rw [filter_erase,card_erase_add_one hay']
  apply joinFree G (I.erase a) T
  · exact fun u hu w hw => hI u (mem_erase.mp hu).2 w (mem_erase.mp hw).2
  · exact fun u hu w hw => nbhd_indep G hcf a u (mem_erase.mp hu).2 w (mem_erase.mp hw).2
  · exact disjoint_right.mpr fun y hy h => out y (rel y hy).1 (mem_erase.mp h).2
  · rw [card_erase_of_mem hai,hi,ht]; omega
  · have u : (∑ y ∈ T.erase x, hits G (I.erase a) y) ≤ ∑ _y ∈ T.erase x, (1 : ℕ) := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨hyj,heq⟩ := rel y (mem_erase.mp hy).2
      have := maxTwo y hyj
      omega
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem xt,ht] at u
    have := (rel x xt).2
    rw [← sum_erase_add _ _ xt]
    apply le_trans _ (Nat.pow_le_pow_left hn 2)
    omega

private theorem small (hcf : G.CliqueFree 3)
    (hlo : 3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard)
    (hhi : 5 * G.edgeSet.ncard < Fintype.card V ^ 2)
    (hn : Fintype.card V < 14) : Found G := by
  have hp : 0 < Fintype.card V := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hhi
    omega
  obtain ⟨v,_,hv⟩ := exists_max_image (univ : Finset V) (fun x => (N G x).card)
    (card_pos.mp (by rwa [card_univ]))
  let I := N G v
  have hd (x : V) : (N G x).card ≤ I.card := hv x (mem_univ _)
  have hI : Free G I := nbhd_indep G hcf v
  have hsum : 2 * G.edgeSet.ncard ≤ Fintype.card V * I.card := calc
    _ = ∑ x : V, (N G x).card := (deg_sum_univ G).symm
    _ ≤ ∑ _x : V, I.card := sum_le_sum fun x _ => hd x
    _ = _ := by simp
  have avg : 3 * Fintype.card V < 10 * I.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card V)
    nlinarith
  by_cases enough : Fintype.card V ≤ 2 * I.card + 1
  · exact doneFree G I hI enough
  by_cases h6 : Fintype.card V = 6
  · let B := Iᶜ.erase v
    have hv' : v ∈ Iᶜ := by simp [I,N]
    have hb : 3 ≤ B.card := by dsimp [B]; rw [card_erase_of_mem hv',card_compl]; omega
    obtain ⟨x,hx,y,hy,ne,nadj⟩ := pairIn G hcf B hb
    have sub (w : V) (hw : w ∈ B) : w ≠ v ∧ ¬ G.Adj v w := by
      obtain ⟨h1,h2⟩ := mem_erase.mp hw
      exact ⟨h1,fun h => mem_compl.mp h2 (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
    obtain ⟨xv,vx⟩ := sub _ hx
    obtain ⟨yv,vy⟩ := sub _ hy
    apply joinFree G {x,y} {v} (pairFree G x y nadj) (by simp [Free])
    · simp [xv.symm,yv.symm]
    · rw [card_pair ne,card_singleton,h6]; decide
    · have em : ({x,y} : Finset V).filter (G.Adj v) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro w hw
        rcases mem_insert.mp hw with rfl | h
        · assumption
        rw [mem_singleton.mp h]
        exact vy
      rw [sum_singleton]
      unfold hits
      rw [em,card_empty,mul_zero]
      exact Nat.zero_le _
  by_cases h9 : Fintype.card V ≤ 9
  · have hi : I.card = 3 := by omega
    apply addOne G I hI I.card 1 hd (by omega)
    · exact (show 50 * 1 ≤ 8 ^ 2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
    · rw [card_compl,hi]; omega
  by_cases h11 : Fintype.card V ≤ 11
  · have hi : I.card = 4 := by omega
    apply addOne G I hI I.card 2 hd (by omega)
    · exact (show 50 * 2 ≤ 10 ^ 2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
    · rw [card_compl,hi]; omega
  by_cases h4 : I.card = 4
  · exact four G hcf v (fun w => (hd w).trans_eq h4) h4 (by omega) (by omega)
  exact five G hcf I hI (by omega) (by omega) (by omega)

end SmallHalf

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R2.H1 := by
  intro V _ G hcf lo hi hn
  classical
  exact SmallHalf.small G hcf lo hi hn
