import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
import Mathlib
section
namespace E19N13H3H2Proof
open Finset
open scoped Classical
private abbrev L3(L:Finset (Finset (Fin 13))):Finset (Finset (Fin 13)):=
 L.filter fun b=> 3≤ b.card
private abbrev L2(L:Finset (Finset (Fin 13))):Finset (Finset (Fin 13)):=
 L.filter fun e=> e.card=2
private abbrev Wset(L:Finset (Finset (Fin 13))):Finset (Fin 13):=
 (L3 L).biUnion id
private abbrev deg2(L:Finset (Finset (Fin 13))) (v:Fin 13):ℕ:=
 (L.filter fun e=> e.card=2∧v∈e).card
private abbrev blockCost(b:Finset (Fin 13)):ℕ:=
 b.card*(b.card -1)/2 -1
private def InterGraph(H:Finset (Finset (Fin 13))) (B:Finset (Fin 13)):Finset (Finset (Fin 13)):=
 (H.erase B).filter fun A=> (A∩B).Nonempty
private def DisjNbrs(H:Finset (Finset (Fin 13))) (B:Finset (Fin 13)):Finset (Finset (Fin 13)):=
 (H.erase B).filter fun A=> Disjoint A B
private lemma blockCost_ge_2{b:Finset (Fin 13)} (h3:3≤ b.card):2≤ blockCost b:=by
 dsimp[blockCost]
 have h6:6≤ b.card*(b.card -1):=
  le_trans (by decide:6≤ 3*2) (Nat.mul_le_mul h3 (by omega))
 omega
private lemma blockCost_ge_5{b:Finset (Fin 13)} (h4:4≤ b.card):5≤ blockCost b:=by
 dsimp[blockCost]
 have h12:12≤ b.card*(b.card -1):=
  le_trans (by decide:12≤ 4*3) (Nat.mul_le_mul h4 (by omega))
 omega
private lemma blockCost_ge_9{b:Finset (Fin 13)} (h5:5≤ b.card):9≤ blockCost b:=by
 dsimp[blockCost]
 have h20:20≤ b.card*(b.card -1):=
  le_trans (by decide:20≤ 5*4) (Nat.mul_le_mul h5 (by omega))
 omega
private lemma blockCost_ge_linear{b:Finset (Fin 13)} (h3:3≤ b.card) (hle5:b.card≤ 5):
  3*b.card -7≤ blockCost b:=by
 dsimp[blockCost]
 have hc:b.card=3∨b.card=4∨b.card=5:=by omega
 rcases hc with h|h|h<;> simp[h]
private lemma inter_add_disj_eq(H:Finset (Finset (Fin 13))) {B:Finset (Fin 13)} (hB:B∈H):
  (InterGraph H B).card+(DisjNbrs H B).card+1=H.card:=by
 have hd:Disjoint (InterGraph H B) (DisjNbrs H B):=by
  rw[Finset.disjoint_left];intro A h1 h2
  obtain⟨_,hne⟩:=Finset.mem_filter.mp h1
  obtain⟨_,hdj⟩:=Finset.mem_filter.mp h2
  exact(Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdj)) hne
 have hu:InterGraph H B∪DisjNbrs H B=H.erase B:=by
  ext A;simp only[InterGraph,DisjNbrs,Finset.mem_union,Finset.mem_filter]
  constructor
  ·rintro (⟨h,_⟩ | ⟨h,_⟩)<;> exact h
  ·intro h
   by_cases hne:(A∩B).Nonempty
   ·exact Or.inl ⟨h,hne⟩
   ·exact Or.inr ⟨h,Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)⟩
 have hc:=Finset.card_union_of_disjoint hd
 rw[hu,Finset.card_erase_of_mem hB]at hc
 have hpos:1≤ H.card:=Finset.card_pos.mpr ⟨B,hB⟩
 omega
private lemma deg_L3_le_five_of_W12(L:Finset (Finset (Fin 13)))
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hW12:(Wset L).card=12) (v:Fin 13):
  ((L3 L).filter fun b=> v∈b).card≤ 5:=by
 set Star:=(L3 L).filter fun b=> v∈b
 have hdj:(Star:Set (Finset (Fin 13))).PairwiseDisjoint (fun b=> b.erase v):=by
  intro b₁ h1 b₂ h2 hne
  rw[Function.onFun,Finset.disjoint_left]
  intro x hx1 hx2
  have hxv:x≠v:=Finset.ne_of_mem_erase hx1
  have hsub:({v,x}:Finset (Fin 13))⊆b₁∩b₂:=by
   intro y hy;simp only[Finset.mem_insert,Finset.mem_singleton]at hy
   rcases hy with rfl|rfl
   ·exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩
   ·exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx1,Finset.mem_of_mem_erase hx2⟩
  have h1L:=(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
  have h2L:=(Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
  have hc:=(Finset.card_le_card hsub).trans (hlin b₁ h1L b₂ h2L hne)
  rw[Finset.card_pair hxv.symm]at hc;omega
 have hsubW:Star.biUnion (fun b=> b.erase v)⊆(Wset L).erase v:=by
  intro x hx
  obtain⟨b,hb,hxb⟩:=Finset.mem_biUnion.mp hx
  exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hxb,
   Finset.mem_biUnion.mpr ⟨b,(Finset.mem_filter.mp hb).1,Finset.mem_of_mem_erase hxb⟩⟩
 have hge2:∀b∈Star,2≤ (b.erase v).card:=fun b hb=> by
  have h3:3≤ b.card:=(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  rw[Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2];omega
 have hsum:2*Star.card≤ (Star.biUnion fun b=> b.erase v).card:=by
  rw[Finset.card_biUnion hdj]
  calc 2*Star.card=∑_b∈Star,2:=by simp[mul_comm]
    _≤∑b∈Star,(b.erase v).card:=Finset.sum_le_sum hge2
 by_cases hne:Star.Nonempty
 ·obtain⟨b0,hb0⟩:=hne
  have hv:v∈Wset L:=Finset.mem_biUnion.mpr ⟨b0,(Finset.mem_filter.mp hb0).1,(Finset.mem_filter.mp hb0).2⟩
  have hle11:((Wset L).erase v).card≤ 11:=by rw[Finset.card_erase_of_mem hv,hW12]
  have:=hsum.trans (Finset.card_le_card hsubW)
  omega
 ·have h0:Star.card=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  omega
private lemma block_card_ge_of_hits_star{K:Finset (Finset (Fin 13))}
  (hlin:∀a∈K,∀b∈K,a≠b → (a∩b).card≤ 1)
  {v0:Fin 13} {B:Finset (Fin 13)} (_hBK:B∈K) (hv0:v0∉B)
  (hmeet:∀A∈K,v0∈A → (A∩B).Nonempty):
  (K.filter fun A=> v0∈A).card≤ B.card:=by
 set Star:=K.filter fun A=> v0∈A
 have hpick:∀A∈Star,∃z∈B,z∈A:=fun A hA=> by
  obtain⟨z,hz⟩:=hmeet A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
  exact⟨z,(Finset.mem_inter.mp hz).2,(Finset.mem_inter.mp hz).1⟩
 let f:Finset (Fin 13) → Fin 13:=fun A=> if h:A∈Star then Classical.choose (hpick A h) else v0
 refine Finset.card_le_card_of_injOn f (fun A hA=> ?_) (fun A₁ h₁ A₂ h₂ heq=> ?_)
 ·have hA':A∈Star:=hA
  dsimp only[f];rw[dif_pos hA'];exact(Classical.choose_spec (hpick A hA')).1
 ·have h₁':A₁∈Star:=h₁;have h₂':A₂∈Star:=h₂
  dsimp only[f]at heq;rw[dif_pos h₁',dif_pos h₂']at heq
  set z:=Classical.choose (hpick A₁ h₁')
  have hzB:z∈B:=(Classical.choose_spec (hpick A₁ h₁')).1
  have hz1:z∈A₁:=(Classical.choose_spec (hpick A₁ h₁')).2
  have hz2:z∈A₂:=heq▸(Classical.choose_spec (hpick A₂ h₂')).2
  have hzv0:z≠v0:=fun h=> hv0 (h▸hzB)
  by_contra hne
  have h2:({v0,z}:Finset (Fin 13))⊆A₁∩A₂:=by
   intro x hx;simp only[Finset.mem_insert,Finset.mem_singleton]at hx
   rcases hx with rfl|rfl
   ·exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁').2,(Finset.mem_filter.mp h₂').2⟩
   ·exact Finset.mem_inter.mpr ⟨hz1,hz2⟩
  have hc:=(Finset.card_le_card h2).trans
   (hlin A₁ (Finset.mem_filter.mp h₁').1 A₂ (Finset.mem_filter.mp h₂').1 hne)
  rw[Finset.card_pair hzv0.symm]at hc;omega
theorem fano_core_of_K7(L:Finset (Finset (Fin 13)))
  (hsize:∀a∈L,2≤ a.card)
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hcov:∀i j:Fin 13,i≠j →∃e∈L,i∈e∧j∈e)
  (h55:55≤ L.card)
  (hle5:∀b∈L,b.card≤ 5)
  (hW12:(Wset L).card=12)
  (K:Finset (Finset (Fin 13))) (hKsub:K⊆L3 L) (hK7:K.card=7)
  (hKclq:∀A∈K,∀B∈K,A≠B → (A∩B).Nonempty):
  ∃(u:Fin 13) (P Q:Finset (Fin 13)) (eP:Fin 7 ≃ P) (B:Fin 7 → Finset (Fin 13)),
   u∉Wset L∧Wset L=P∪Q∧Disjoint P Q∧P.card=7∧Q.card=5∧
   (∀c:Fin 7,B c∈L3 L)∧Function.Injective B∧
   (∀c:Fin 7,B c∩P={(eP c:Fin 13),(eP (c+1):Fin 13),(eP (c+3):Fin 13)})∧
   (∀c₁ c₂:Fin 7,c₁≠c₂ → Disjoint (B c₁∩Q) (B c₂∩Q))∧
   3*(∑c:Fin 7,(B c∩Q).card)+
    ∑b∈L3 L \ Finset.univ.image B,blockCost b≤ 9:=by
 have hcostL3:∑b∈L3 L,blockCost b≤ 23:=
  E19N13H3Shared.sum_blockCost_le_23 L hsize hlin hcov h55
 have hcostK:∑b∈K,blockCost b≤ 23:=
  (Finset.sum_le_sum_of_subset hKsub).trans hcostL3
 have hlinK:∀a∈K,∀b∈K,a≠b → (a∩b).card≤ 1:=fun a ha b hb=>
  hlin a (Finset.mem_filter.mp (hKsub ha)).1 b (Finset.mem_filter.mp (hKsub hb)).1
 let dK (v:Fin 13):ℕ:=(K.filter fun b=> v∈b).card
 have hdK_le5:∀v:Fin 13,dK v≤ 5:=fun v=>
  (Finset.card_le_card (Finset.filter_subset_filter _ hKsub)).trans (deg_L3_le_five_of_W12 L hlin hW12 v)
 have hdK_le3:∀v:Fin 13,dK v≤ 3:=fun v=> by
  have h5:=hdK_le5 v
  by_contra hgt
  have h45:dK v=4∨dK v=5:=by omega
  set Star:=K.filter fun b=> v∈b
  set Rest:=K \ Star
  have hStar_sub:Star⊆K:=Finset.filter_subset _ _
  have hsum_split:∑b∈Star,blockCost b+∑b∈Rest,blockCost b=∑b∈K,blockCost b:=by
   rw[← Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hStar_sub]
  rcases h45 with h4|h5eq
  ·
   have hRest3:Rest.card=3:=by
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hStar_sub,hK7];change 7 -dK v=3;omega
   have hRest_ge4:∀B∈Rest,4≤ B.card:=fun B hB=> by
    have hBK:=(Finset.mem_sdiff.mp hB).1
    have hvB:v∉B:=fun hm=> (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hBK,hm⟩)
    have:=block_card_ge_of_hits_star hlinK hBK hvB
     (fun A hAK hvA=> hKclq A hAK B hBK (fun h=> hvB (h▸hvA)))
    change dK v≤ B.card at this;omega
   have hStar_eq3:∀S∈Star,S.card=3:=fun S hS=> by
    have hS3:3≤ S.card:=(Finset.mem_filter.mp (hKsub (hStar_sub hS))).2
    by_contra hne3
    have hS5:5≤ blockCost S:=blockCost_ge_5 (by omega)
    have hStar_rest:6≤∑b∈Star.erase S,blockCost b:=by
     calc 6=∑_b∈Star.erase S,2:=by
           rw[Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hS];change 6=(dK v -1)*2;omega
       _≤∑b∈Star.erase S,blockCost b:=Finset.sum_le_sum fun b hb=>
           blockCost_ge_2 (Finset.mem_filter.mp (hKsub (hStar_sub (Finset.mem_of_mem_erase hb)))).2
    have hR15:15≤∑b∈Rest,blockCost b:=by
     calc 15=∑_b∈Rest,5:=by rw[Finset.sum_const,smul_eq_mul,hRest3]
       _≤∑b∈Rest,blockCost b:=Finset.sum_le_sum fun B hB=> blockCost_ge_5 (hRest_ge4 B hB)
    rw[← Finset.add_sum_erase _ _ hS]at hsum_split;omega
   obtain⟨B1,B2,B3,h12,h13,h23,hReq⟩:=Finset.card_eq_three.mp hRest3
   have hB1R:B1∈Rest:=hReq▸by simp
   have hB2R:B2∈Rest:=hReq▸by simp
   have hB3R:B3∈Rest:=hReq▸by simp
   have hpick_pair:∀S∈Star,∃p:Fin 3,
     (p=0∧((B1∩B2)∩S.erase v).Nonempty)∨
     (p=1∧((B1∩B3)∩S.erase v).Nonempty)∨
     (p=2∧((B2∩B3)∩S.erase v).Nonempty):=fun S hS=> by
    have hS2:(S.erase v).card=2:=by
     rw[Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2,hStar_eq3 S hS]
    have hSK:=hStar_sub hS
    have hv_not:∀B∈Rest,v∉B:=fun B hB hm=> (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hB).1,hm⟩)
    have hm1:(B1∩S.erase v).Nonempty:=by
     obtain⟨z,hz⟩:=hKclq B1 (Finset.mem_sdiff.mp hB1R).1 S hSK (fun h=> hv_not B1 hB1R (h▸(Finset.mem_filter.mp hS).2))
     exact⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
      Finset.mem_erase.mpr ⟨fun h=> hv_not B1 hB1R (h▸(Finset.mem_inter.mp hz).1),(Finset.mem_inter.mp hz).2⟩⟩⟩
    have hm2:(B2∩S.erase v).Nonempty:=by
     obtain⟨z,hz⟩:=hKclq B2 (Finset.mem_sdiff.mp hB2R).1 S hSK (fun h=> hv_not B2 hB2R (h▸(Finset.mem_filter.mp hS).2))
     exact⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
      Finset.mem_erase.mpr ⟨fun h=> hv_not B2 hB2R (h▸(Finset.mem_inter.mp hz).1),(Finset.mem_inter.mp hz).2⟩⟩⟩
    have hm3:(B3∩S.erase v).Nonempty:=by
     obtain⟨z,hz⟩:=hKclq B3 (Finset.mem_sdiff.mp hB3R).1 S hSK (fun h=> hv_not B3 hB3R (h▸(Finset.mem_filter.mp hS).2))
     exact⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
      Finset.mem_erase.mpr ⟨fun h=> hv_not B3 hB3R (h▸(Finset.mem_inter.mp hz).1),(Finset.mem_inter.mp hz).2⟩⟩⟩
    obtain⟨z1,hz1⟩:=hm1;obtain⟨z2,hz2⟩:=hm2;obtain⟨z3,hz3⟩:=hm3
    obtain⟨x,y,hxy,hSxy⟩:=Finset.card_eq_two.mp hS2
    have h1xy:z1=x∨z1=y:=by have:=(Finset.mem_inter.mp hz1).2;rw[hSxy]at this;simpa using this
    have h2xy:z2=x∨z2=y:=by have:=(Finset.mem_inter.mp hz2).2;rw[hSxy]at this;simpa using this
    have h3xy:z3=x∨z3=y:=by have:=(Finset.mem_inter.mp hz3).2;rw[hSxy]at this;simpa using this
    rcases h1xy with h1 | h1<;> rcases h2xy with h2 | h2<;> rcases h3xy with h3|h3
    ·exact⟨0,Or.inl ⟨rfl,z1,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1,(h2.trans h1.symm)▸(Finset.mem_inter.mp hz2).1⟩,(Finset.mem_inter.mp hz1).2⟩⟩⟩
    ·exact⟨0,Or.inl ⟨rfl,z1,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1,(h2.trans h1.symm)▸(Finset.mem_inter.mp hz2).1⟩,(Finset.mem_inter.mp hz1).2⟩⟩⟩
    ·exact⟨1,Or.inr (Or.inl ⟨rfl,z1,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1,(h3.trans h1.symm)▸(Finset.mem_inter.mp hz3).1⟩,(Finset.mem_inter.mp hz1).2⟩⟩)⟩
    ·exact⟨2,Or.inr (Or.inr ⟨rfl,z2,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz2).1,(h3.trans h2.symm)▸(Finset.mem_inter.mp hz3).1⟩,(Finset.mem_inter.mp hz2).2⟩⟩)⟩
    ·exact⟨2,Or.inr (Or.inr ⟨rfl,z2,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz2).1,(h3.trans h2.symm)▸(Finset.mem_inter.mp hz3).1⟩,(Finset.mem_inter.mp hz2).2⟩⟩)⟩
    ·exact⟨1,Or.inr (Or.inl ⟨rfl,z1,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1,(h3.trans h1.symm)▸(Finset.mem_inter.mp hz3).1⟩,(Finset.mem_inter.mp hz1).2⟩⟩)⟩
    ·exact⟨0,Or.inl ⟨rfl,z1,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1,(h2.trans h1.symm)▸(Finset.mem_inter.mp hz2).1⟩,(Finset.mem_inter.mp hz1).2⟩⟩⟩
    ·exact⟨0,Or.inl ⟨rfl,z1,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1,(h2.trans h1.symm)▸(Finset.mem_inter.mp hz2).1⟩,(Finset.mem_inter.mp hz1).2⟩⟩⟩
   let f:Finset (Fin 13) → Fin 3:=fun S=> if h:S∈Star then Classical.choose (hpick_pair S h) else 0
   have hcard_lt:(Finset.univ:Finset (Fin 3)).card< Star.card:=by simp;change 3< dK v;omega
   obtain⟨S1,hS1,S2,hS2,hS12,hfeq⟩:=Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f:=f) hcard_lt (fun _ _=> Finset.mem_univ _)
   have hdisjS:Disjoint (S1.erase v) (S2.erase v):=by
    rw[Finset.disjoint_left];intro z hz1 hz2
    have hzv:z≠v:=Finset.ne_of_mem_erase hz1
    have h2:({v,z}:Finset (Fin 13))⊆S1∩S2:=by
     intro w hw;simp only[Finset.mem_insert,Finset.mem_singleton]at hw
     rcases hw with rfl|rfl
     ·exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hS1).2,(Finset.mem_filter.mp hS2).2⟩
     ·exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz1,Finset.mem_of_mem_erase hz2⟩
    have hc:=(Finset.card_le_card h2).trans (hlinK S1 (hStar_sub hS1) S2 (hStar_sub hS2) hS12)
    rw[Finset.card_pair hzv.symm]at hc;omega
   have hkill:∀(X Y:Finset (Fin 13)),X∈Rest → Y∈Rest → X≠Y →
     ((X∩Y)∩S1.erase v).Nonempty → ((X∩Y)∩S2.erase v).Nonempty → False:=fun X Y hX hY hXY h1 h2=> by
    obtain⟨z1,hz1⟩:=h1;obtain⟨z2,hz2⟩:=h2
    have hz12:z1≠z2:=fun h=> Finset.disjoint_left.mp hdisjS (Finset.mem_inter.mp hz1).2 (h▸(Finset.mem_inter.mp hz2).2)
    have hsub:({z1,z2}:Finset (Fin 13))⊆X∩Y:=by
     intro w hw;simp only[Finset.mem_insert,Finset.mem_singleton]at hw
     rcases hw with rfl|rfl
     ·exact(Finset.mem_inter.mp hz1).1
     ·exact(Finset.mem_inter.mp hz2).1
    have hc:=(Finset.card_le_card hsub).trans (hlinK X (Finset.mem_sdiff.mp hX).1 Y (Finset.mem_sdiff.mp hY).1 hXY)
    rw[Finset.card_pair hz12]at hc;omega
   have hspec1:=Classical.choose_spec (hpick_pair S1 hS1)
   have hspec2:=Classical.choose_spec (hpick_pair S2 hS2)
   dsimp only[f]at hfeq;rw[dif_pos hS1,dif_pos hS2]at hfeq
   rw[← hfeq]at hspec2
   rcases hspec1 with⟨hp,h1⟩ | ⟨hp,h1⟩ | ⟨hp,h1⟩<;> rcases hspec2 with⟨hq,h2⟩|⟨hq,h2⟩|⟨hq,h2⟩
   ·exact hkill B1 B2 hB1R hB2R h12 h1 h2
   ·rw[hp]at hq;exact absurd hq (by decide)
   ·rw[hp]at hq;exact absurd hq (by decide)
   ·rw[hp]at hq;exact absurd hq (by decide)
   ·exact hkill B1 B3 hB1R hB3R h13 h1 h2
   ·rw[hp]at hq;exact absurd hq (by decide)
   ·rw[hp]at hq;exact absurd hq (by decide)
   ·rw[hp]at hq;exact absurd hq (by decide)
   ·exact hkill B2 B3 hB2R hB3R h23 h1 h2
  ·
   have hRest2:Rest.card=2:=by
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hStar_sub,hK7];change 7 -dK v=2;omega
   have hR18:18≤∑b∈Rest,blockCost b:=by
    calc 18=∑_b∈Rest,9:=by rw[Finset.sum_const,smul_eq_mul,hRest2]
      _≤∑b∈Rest,blockCost b:=Finset.sum_le_sum fun B hB=> by
          have hBK:=(Finset.mem_sdiff.mp hB).1
          have hvB:v∉B:=fun hm=> (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hBK,hm⟩)
          have:=block_card_ge_of_hits_star hlinK hBK hvB
            (fun A hAK hvA=> hKclq A hAK B hBK (fun h=> hvB (h▸hvA)))
          change dK v≤ B.card at this
          exact blockCost_ge_9 (by omega)
   have hS10:10≤∑b∈Star,blockCost b:=by
    calc 10=∑_b∈Star,2:=by rw[Finset.sum_const,smul_eq_mul];change 10=dK v*2;omega
      _≤∑b∈Star,blockCost b:=Finset.sum_le_sum fun b hb=>
          blockCost_ge_2 (Finset.mem_filter.mp (hKsub (hStar_sub hb))).2
   omega
 have hsum_dd:∑v∈Wset L,dK v*(dK v -1)=42:=by
  have hpair_eq:∀B∈K,∑v∈B,(dK v -1)=6:=fun B hBK=> by
   have hdj:(B:Set (Fin 13)).PairwiseDisjoint (fun v=> (K.erase B).filter fun A=> v∈A):=by
    intro v₁ h1 v₂ h2 hne
    rw[Finset.mem_coe]at h1 h2
    rw[Function.onFun,Finset.disjoint_left];intro A hA1 hA2
    have hAK:=Finset.mem_of_mem_erase (Finset.mem_filter.mp hA1).1
    have hAB:=Finset.ne_of_mem_erase (Finset.mem_filter.mp hA1).1
    have h2s:({v₁,v₂}:Finset (Fin 13))⊆A∩B:=by
     intro x hx;simp only[Finset.mem_insert,Finset.mem_singleton]at hx
     rcases hx with rfl|rfl
     ·exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA1).2,h1⟩
     ·exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA2).2,h2⟩
    have hc:=(Finset.card_le_card h2s).trans (hlinK A hAK B hBK hAB)
    rw[Finset.card_pair hne]at hc;omega
   have hu:B.biUnion (fun v=> (K.erase B).filter fun A=> v∈A)=K.erase B:=by
    ext A;simp only[Finset.mem_biUnion,Finset.mem_filter]
    constructor
    ·rintro⟨_,_,hA,_⟩;exact hA
    ·intro hA
     obtain⟨z,hz⟩:=hKclq A (Finset.mem_of_mem_erase hA) B hBK (Finset.ne_of_mem_erase hA)
     exact⟨z,(Finset.mem_inter.mp hz).2,hA,(Finset.mem_inter.mp hz).1⟩
   have hc:=Finset.card_biUnion hdj
   rw[hu,Finset.card_erase_of_mem hBK,hK7]at hc
   rw[show(6:ℕ)=7 -1 from rfl,hc]
   refine Finset.sum_congr rfl fun v hv=> ?_
   have hfeq:(K.erase B).filter (fun A=> v∈A)=(K.filter fun A=> v∈A).erase B:=by
    ext A;simp only[Finset.mem_filter,Finset.mem_erase];tauto
   rw[hfeq,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBK,hv⟩)]
  calc∑v∈Wset L,dK v*(dK v -1)
      =∑v∈Wset L,∑B∈K,(if v∈B then dK v -1 else 0):=
          Finset.sum_congr rfl fun v _=> by rw[← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    _=∑B∈K,∑v∈Wset L,(if v∈B then dK v -1 else 0):=Finset.sum_comm
    _=∑B∈K,∑v∈B,(dK v -1):=Finset.sum_congr rfl fun B hB=> by
          rw[← Finset.sum_filter];congr 1;ext v;simp only[Finset.mem_filter]
          exact⟨fun h=> h.2,fun hvB=> ⟨Finset.mem_biUnion.mpr ⟨B,hKsub hB,hvB⟩,hvB⟩⟩
    _=∑_B∈K,6:=Finset.sum_congr rfl hpair_eq
    _=42:=by rw[Finset.sum_const,smul_eq_mul,hK7]
 have hsum_dK:∑v∈Wset L,dK v=∑B∈K,B.card:=by
  calc∑v∈Wset L,dK v
      =∑v∈Wset L,∑B∈K,(if v∈B then 1 else 0):=
          Finset.sum_congr rfl fun v _=> by rw[← Finset.card_filter]
    _=∑B∈K,∑v∈Wset L,(if v∈B then 1 else 0):=Finset.sum_comm
    _=∑B∈K,B.card:=Finset.sum_congr rfl fun B hB=> by
          rw[← Finset.card_filter];congr 1;ext v;simp only[Finset.mem_filter]
          exact⟨fun h=> h.2,fun hvB=> ⟨Finset.mem_biUnion.mpr ⟨B,hKsub hB,hvB⟩,hvB⟩⟩
 have hsum_B_le24:∑B∈K,B.card≤ 24:=by
  have hlin_sum:∑B∈K,(3*B.card -7)≤ 23:=
   (Finset.sum_le_sum fun B hB=> blockCost_ge_linear (Finset.mem_filter.mp (hKsub hB)).2
    (hle5 B (Finset.mem_filter.mp (hKsub hB)).1)).trans hcostK
  have h7:∀B∈K,7≤ 3*B.card:=fun B hB=> by
   have:=(Finset.mem_filter.mp (hKsub hB)).2;omega
  have heq:∑B∈K,(3*B.card -7)+49=3*∑B∈K,B.card:=by
   calc∑B∈K,(3*B.card -7)+49
       =∑B∈K,(3*B.card -7)+∑_B∈K,7:=by rw[Finset.sum_const,smul_eq_mul,hK7]
     _=∑B∈K,((3*B.card -7)+7):=(Finset.sum_add_distrib).symm
     _=∑B∈K,(3*B.card):=Finset.sum_congr rfl fun B hB=> Nat.sub_add_cancel (h7 B hB)
     _=3*∑B∈K,B.card:=(Finset.mul_sum ..).symm
  omega
 set P:=(Wset L).filter fun v=> dK v=3
 set P2:=(Wset L).filter fun v=> dK v=2
 set P1:=(Wset L).filter fun v=> dK v=1
 have hdd_eq:6*P.card+2*P2.card=42:=by
  have h1:∀v∈Wset L,dK v*(dK v -1)=(if dK v=3 then 6 else 0)+(if dK v=2 then 2 else 0):=fun v _=> by
   have:=hdK_le3 v;interval_cases (dK v)<;> rfl
  rw[Finset.sum_congr rfl h1,Finset.sum_add_distrib]at hsum_dd
  simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul]at hsum_dd
  change P.card*6+P2.card*2=42 at hsum_dd;omega
 have hd_eq:3*P.card+2*P2.card+P1.card=∑B∈K,B.card:=by
  rw[← hsum_dK]
  have h1:∀v∈Wset L,dK v=(if dK v=3 then 3 else 0)+(if dK v=2 then 2 else 0)+(if dK v=1 then 1 else 0):=fun v _=> by
   have:=hdK_le3 v;interval_cases (dK v)<;> rfl
  rw[Finset.sum_congr rfl h1,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul]
  change 3*P.card+2*P2.card+P1.card=P.card*3+P2.card*2+P1.card*1;omega
 have hP2_zero:P2.card=0:=by
  by_contra hne
  have hP2_3:P2.card=3∧P.card=6∧P1.card=0∧∑B∈K,B.card=24:=by omega
  have hcostK23:23≤∑B∈K,blockCost B:=by
   have h7:∀B∈K,7≤ 3*B.card:=fun B hB=> by have:=(Finset.mem_filter.mp (hKsub hB)).2;omega
   have h1:3*∑B∈K,B.card=∑B∈K,(3*B.card -7)+49:=by
    calc 3*∑B∈K,B.card=∑B∈K,(3*B.card):=Finset.mul_sum ..
      _=∑B∈K,((3*B.card -7)+7):=Finset.sum_congr rfl fun B hB=> (Nat.sub_add_cancel (h7 B hB)).symm
      _=∑B∈K,(3*B.card -7)+∑_B∈K,7:=Finset.sum_add_distrib
      _=∑B∈K,(3*B.card -7)+49:=by rw[Finset.sum_const,smul_eq_mul,hK7]
   have h2:∑B∈K,(3*B.card -7)≤∑B∈K,blockCost B:=
    Finset.sum_le_sum fun B hB=> blockCost_ge_linear (Finset.mem_filter.mp (hKsub hB)).2 (hle5 B (Finset.mem_filter.mp (hKsub hB)).1)
   omega
  have hKeqL3:K=L3 L:=by
   by_contra hneK
   have hss:(L3 L \ K).Nonempty:=Finset.sdiff_nonempty.mpr (fun h=> hneK (Finset.Subset.antisymm hKsub h))
   obtain⟨B0,hB0⟩:=hss
   have hB0c:2≤ blockCost B0:=blockCost_ge_2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB0).1).2
   have hsp:∑B∈K,blockCost B+∑B∈L3 L \ K,blockCost B=∑B∈L3 L,blockCost B:=by
    rw[← Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hKsub]
   have hle:blockCost B0≤∑B∈L3 L \ K,blockCost B:=
    Finset.single_le_sum (fun _ _=> Nat.zero_le _) hB0
   omega
  have hWsub:Wset L⊆P∪P2∪P1:=fun v hv=> by
   obtain⟨B,hBL,hvB⟩:=Finset.mem_biUnion.mp hv
   have hBK:B∈K:=hKeqL3▸hBL
   have hpos:1≤ dK v:=Finset.card_pos.mpr ⟨B,Finset.mem_filter.mpr ⟨hBK,hvB⟩⟩
   have hle:=hdK_le3 v
   have:dK v=3∨dK v=2∨dK v=1:=by omega
   rcases this with h|h|h
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,h⟩))
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,h⟩))
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,h⟩)
  have h12le:=(Finset.card_le_card hWsub).trans
   ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega
 have hP7:P.card=7:=by omega
 set Q:=Wset L \ P
 have hQ5:Q.card=5:=by
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.filter_subset _ _),hW12,hP7]
 have hex_u:∃u:Fin 13,u∉Wset L:=by
  have hne:(Finset.univ \ Wset L).Nonempty:=by
   rw[← Finset.card_pos,Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hW12];omega
  obtain⟨u,hu⟩:=hne;exact⟨u,(Finset.mem_sdiff.mp hu).2⟩
 obtain⟨u,hu_notW⟩:=hex_u
 have hdQ_le1:∀q∈Q,dK q≤ 1:=fun q hq=> by
  have hqW:=(Finset.mem_sdiff.mp hq).1
  have hqP:dK q≠3:=fun h=> (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hqW,h⟩)
  have hq2:dK q≠2:=fun h=> by
   have:0< P2.card:=Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨hqW,h⟩⟩
   omega
  have:=hdK_le3 q;omega
 have hinter_in_P:∀A∈K,∀B∈K,A≠B →∃p∈P,p∈A∧p∈B:=fun A hA B hB hne=> by
  obtain⟨z,hz⟩:=hKclq A hA B hB hne
  have hzA:=(Finset.mem_inter.mp hz).1;have hzB:=(Finset.mem_inter.mp hz).2
  have hzW:z∈Wset L:=Finset.mem_biUnion.mpr ⟨A,hKsub hA,hzA⟩
  have hge2:2≤ dK z:=by
   have hsub:({A,B}:Finset _)⊆K.filter fun X=> z∈X:=by
    intro X hX;simp only[Finset.mem_insert,Finset.mem_singleton]at hX
    rcases hX with rfl|rfl<;> exact Finset.mem_filter.mpr ⟨by assumption,by assumption⟩
   have:=Finset.card_le_card hsub;rw[Finset.card_pair hne]at this;exact this
  have hzP:z∈P:=by
   by_contra hnotP
   have:=hdQ_le1 z (Finset.mem_sdiff.mpr ⟨hzW,hnotP⟩);omega
  exact⟨z,hzP,hzA,hzB⟩
 have hBP3:∀A∈K,(A∩P).card=3:=fun A hA=> by
  have hdj:((A∩P:Finset (Fin 13)):Set (Fin 13)).PairwiseDisjoint (fun p=> (K.erase A).filter fun B=> p∈B):=by
   intro p₁ h1 p₂ h2 hne
   rw[Finset.mem_coe]at h1 h2
   rw[Function.onFun,Finset.disjoint_left];intro B hB1 hB2
   have hBK:=Finset.mem_of_mem_erase (Finset.mem_filter.mp hB1).1
   have hBA:=Finset.ne_of_mem_erase (Finset.mem_filter.mp hB1).1
   have h2s:({p₁,p₂}:Finset (Fin 13))⊆B∩A:=by
    intro x hx;simp only[Finset.mem_insert,Finset.mem_singleton]at hx
    rcases hx with rfl|rfl
    ·exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hB1).2,(Finset.mem_inter.mp h1).1⟩
    ·exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hB2).2,(Finset.mem_inter.mp h2).1⟩
   have hc:=(Finset.card_le_card h2s).trans (hlinK B hBK A hA hBA)
   rw[Finset.card_pair hne]at hc;omega
  have hu:(A∩P).biUnion (fun p=> (K.erase A).filter fun B=> p∈B)=K.erase A:=by
   ext B;simp only[Finset.mem_biUnion,Finset.mem_filter]
   constructor
   ·rintro⟨_,_,hB,_⟩;exact hB
   ·intro hB
    obtain⟨p,hpP,hpB,hpA⟩:=hinter_in_P B (Finset.mem_of_mem_erase hB) A hA (Finset.ne_of_mem_erase hB)
    exact⟨p,Finset.mem_inter.mpr ⟨hpA,hpP⟩,hB,hpB⟩
  have hc:=Finset.card_biUnion hdj
  rw[hu,Finset.card_erase_of_mem hA,hK7]at hc
  have h2:∀p∈A∩P,((K.erase A).filter fun B=> p∈B).card=2:=fun p hp=> by
   have hfeq:(K.erase A).filter (fun B=> p∈B)=(K.filter fun B=> p∈B).erase A:=by
    ext B;simp only[Finset.mem_filter,Finset.mem_erase];tauto
   rw[hfeq,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA,(Finset.mem_inter.mp hp).1⟩)]
   have:dK p=3:=(Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2;change dK p -1=2;omega
  rw[Finset.sum_congr rfl h2,Finset.sum_const,smul_eq_mul]at hc;omega
 have hpair_uniq_K:∀x∈P,∀y∈P,x≠y →∃! A∈K,x∈A∧y∈A:=fun x hx y hy hxy=> by
  set Sx:=K.filter fun A=> x∈A
  have hSx3:Sx.card=3:=(Finset.mem_filter.mp hx).2
  have hdj:(Sx:Set (Finset (Fin 13))).PairwiseDisjoint (fun A=> (A∩P).erase x):=by
   intro A₁ h1 A₂ h2 hne
   rw[Function.onFun,Finset.disjoint_left];intro z hz1 hz2
   have hzx:z≠x:=Finset.ne_of_mem_erase hz1
   have hsub:({x,z}:Finset (Fin 13))⊆A₁∩A₂:=by
    intro w hw;simp only[Finset.mem_insert,Finset.mem_singleton]at hw
    rcases hw with rfl|rfl
    ·exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩
    ·exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_of_mem_erase hz1)).1,
      (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz2)).1⟩
   have hc:=(Finset.card_le_card hsub).trans (hlinK A₁ (Finset.mem_filter.mp h1).1 A₂ (Finset.mem_filter.mp h2).1 hne)
   rw[Finset.card_pair hzx.symm]at hc;omega
  have hsubP:Sx.biUnion (fun A=> (A∩P).erase x)⊆P.erase x:=by
   intro z hz;obtain⟨A,_,hzA⟩:=Finset.mem_biUnion.mp hz
   exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hzA,(Finset.mem_inter.mp (Finset.mem_of_mem_erase hzA)).2⟩
  have hcard6:(Sx.biUnion (fun A=> (A∩P).erase x)).card=6:=by
   rw[Finset.card_biUnion hdj]
   have h2:∀A∈Sx,((A∩P).erase x).card=2:=fun A hA=> by
    rw[Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA).2,hx⟩),
     hBP3 A (Finset.mem_filter.mp hA).1]
   rw[Finset.sum_congr rfl h2,Finset.sum_const,smul_eq_mul,hSx3]
  have heqP:Sx.biUnion (fun A=> (A∩P).erase x)=P.erase x:=
   Finset.eq_of_subset_of_card_le hsubP (by rw[Finset.card_erase_of_mem hx,hP7,hcard6])
  have hy_mem:y∈Sx.biUnion (fun A=> (A∩P).erase x):=heqP▸Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
  obtain⟨A,hASx,hyA⟩:=Finset.mem_biUnion.mp hy_mem
  refine⟨A,⟨(Finset.mem_filter.mp hASx).1,(Finset.mem_filter.mp hASx).2,
   (Finset.mem_inter.mp (Finset.mem_of_mem_erase hyA)).1⟩,?_⟩
  rintro B ⟨hBK,hxB,hyB⟩
  by_contra hBA
  have hsub:({x,y}:Finset (Fin 13))⊆B∩A:=by
   intro w hw;simp only[Finset.mem_insert,Finset.mem_singleton]at hw
   rcases hw with rfl|rfl
   ·exact Finset.mem_inter.mpr ⟨hxB,(Finset.mem_filter.mp hASx).2⟩
   ·exact Finset.mem_inter.mpr ⟨hyB,(Finset.mem_inter.mp (Finset.mem_of_mem_erase hyA)).1⟩
  have hc:=(Finset.card_le_card hsub).trans (hlinK B hBK A (Finset.mem_filter.mp hASx).1 hBA)
  rw[Finset.card_pair hxy]at hc;omega
 obtain⟨B0,hB0K⟩:=Finset.card_pos.mp (by omega:0< K.card)
 obtain⟨p0,p1,p3,h01,h03,h13,hB0P⟩:=Finset.card_eq_three.mp (hBP3 B0 hB0K)
 have hp0P:p0∈P:=(Finset.mem_inter.mp (hB0P▸by simp:p0∈B0∩P)).2
 have hp1P:p1∈P:=(Finset.mem_inter.mp (hB0P▸by simp:p1∈B0∩P)).2
 have hp3P:p3∈P:=(Finset.mem_inter.mp (hB0P▸by simp:p3∈B0∩P)).2
 have hp0B0:p0∈B0:=(Finset.mem_inter.mp (hB0P▸by simp:p0∈B0∩P)).1
 have hp1B0:p1∈B0:=(Finset.mem_inter.mp (hB0P▸by simp:p1∈B0∩P)).1
 have hp3B0:p3∈B0:=(Finset.mem_inter.mp (hB0P▸by simp:p3∈B0∩P)).1
 have hexB1:∃B1∈K,B1≠B0∧p1∈B1:=by
  have h2:((K.filter fun A=> p1∈A).erase B0).card=2:=by
   have h3:(K.filter fun A=> p1∈A).card=3:=(Finset.mem_filter.mp hp1P).2
   rw[Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hB0K,hp1B0⟩),h3]
  obtain⟨B1,hB1⟩:=Finset.card_pos.mp (by omega:0< ((K.filter fun A=> p1∈A).erase B0).card)
  exact⟨B1,(Finset.mem_filter.mp (Finset.mem_of_mem_erase hB1)).1,Finset.ne_of_mem_erase hB1,
   (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB1)).2⟩
 obtain⟨B1,hB1K,hB10,hp1B1⟩:=hexB1
 have hexB4:∃B4∈K,B4≠B0∧p0∈B4:=by
  have h2:((K.filter fun A=> p0∈A).erase B0).card=2:=by
   have h3:(K.filter fun A=> p0∈A).card=3:=(Finset.mem_filter.mp hp0P).2
   rw[Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hB0K,hp0B0⟩),h3]
  obtain⟨B4,hB4⟩:=Finset.card_pos.mp (by omega:0< ((K.filter fun A=> p0∈A).erase B0).card)
  exact⟨B4,(Finset.mem_filter.mp (Finset.mem_of_mem_erase hB4)).1,Finset.ne_of_mem_erase hB4,
   (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB4)).2⟩
 obtain⟨B4,hB4K,hB40,hp0B4⟩:=hexB4
 have hB14:B1≠B4:=fun h=> by
  subst h
  have h2:({p0,p1}:Finset _)⊆B1∩B0:=by
   intro w hw;rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp0B4,hp0B0⟩;exact⟨hp1B1,hp1B0⟩
  have hc:=(Finset.card_le_card h2).trans (hlinK B1 hB1K B0 hB0K hB10)
  rw[Finset.card_pair h01]at hc;omega
 obtain⟨p4,hp4P,hp4B1,hp4B4⟩:=hinter_in_P B1 hB1K B4 hB4K hB14
 have hp4_notB0:p4∉B0:=fun hm=> by
  have h1:p4∈B0∩P:=Finset.mem_inter.mpr ⟨hm,hp4P⟩
  rw[hB0P]at h1;simp only[Finset.mem_insert,Finset.mem_singleton]at h1
  rcases h1 with h|h|h
  ·rw[h]at hp4B1;have h2:({p0,p1}:Finset _)⊆B1∩B0:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp4B1,hp0B0⟩;exact⟨hp1B1,hp1B0⟩
   have hc:=(Finset.card_le_card h2).trans (hlinK B1 hB1K B0 hB0K hB10);rw[Finset.card_pair h01]at hc;omega
  ·rw[h]at hp4B4;have h2:({p0,p1}:Finset _)⊆B4∩B0:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp0B4,hp0B0⟩;exact⟨hp4B4,hp1B0⟩
   have hc:=(Finset.card_le_card h2).trans (hlinK B4 hB4K B0 hB0K hB40);rw[Finset.card_pair h01]at hc;omega
  ·rw[h]at hp4B1;have h2:({p1,p3}:Finset _)⊆B1∩B0:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp1B1,hp1B0⟩;exact⟨hp4B1,hp3B0⟩
   have hc:=(Finset.card_le_card h2).trans (hlinK B1 hB1K B0 hB0K hB10);rw[Finset.card_pair h13]at hc;omega
 have h40:p4≠p0:=fun h=> hp4_notB0 (h▸hp0B0)
 have h41:p4≠p1:=fun h=> hp4_notB0 (h▸hp1B0)
 have h43:p4≠p3:=fun h=> hp4_notB0 (h▸hp3B0)
 have hB1_rem:((B1∩P) \ {p1,p4}).card=1:=by
  have hsub:({p1,p4}:Finset _)⊆B1∩P:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp1B1,hp1P⟩;exact⟨hp4B1,hp4P⟩
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,hBP3 B1 hB1K,Finset.card_pair h41.symm]
 obtain⟨p2,hp2_eq⟩:=Finset.card_eq_one.mp hB1_rem
 have hp2_mem:p2∈(B1∩P) \ {p1,p4}:=hp2_eq▸Finset.mem_singleton_self p2
 have hp2B1:p2∈B1:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp hp2_mem).1).1
 have hp2P:p2∈P:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp hp2_mem).1).2
 have h21:p2≠p1:=fun h=> (Finset.mem_sdiff.mp hp2_mem).2 (by simp[h])
 have h24:p2≠p4:=fun h=> (Finset.mem_sdiff.mp hp2_mem).2 (by simp[h])
 have hp2_notB0:p2∉B0:=fun hm=> by
  have h2:({p1,p2}:Finset _)⊆B1∩B0:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp1B1,hp1B0⟩;exact⟨hp2B1,hm⟩
  have hc:=(Finset.card_le_card h2).trans (hlinK B1 hB1K B0 hB0K hB10);rw[Finset.card_pair h21.symm]at hc;omega
 have h20:p2≠p0:=fun h=> hp2_notB0 (h▸hp0B0)
 have h23:p2≠p3:=fun h=> hp2_notB0 (h▸hp3B0)
 have hB1P:B1∩P={p1,p2,p4}:=by
  refine Finset.eq_of_subset_of_card_le (fun w hw=> ?_) (by rw[hBP3 B1 hB1K,Finset.card_insert_of_notMem (by simp[h21.symm,h41.symm]),Finset.card_pair h24])
  by_cases h14:w∈({p1,p4}:Finset _)
  ·simp only[Finset.mem_insert,Finset.mem_singleton]at h14 ⊢;rcases h14 with rfl|rfl<;> simp
  ·have:w∈(B1∩P) \ {p1,p4}:=Finset.mem_sdiff.mpr ⟨hw,h14⟩
   rw[hp2_eq,Finset.mem_singleton]at this;subst this;simp
 have hB4_rem:((B4∩P) \ {p0,p4}).card=1:=by
  have hsub:({p0,p4}:Finset _)⊆B4∩P:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp0B4,hp0P⟩;exact⟨hp4B4,hp4P⟩
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,hBP3 B4 hB4K,Finset.card_pair h40.symm]
 obtain⟨p5,hp5_eq⟩:=Finset.card_eq_one.mp hB4_rem
 have hp5_mem:p5∈(B4∩P) \ {p0,p4}:=hp5_eq▸Finset.mem_singleton_self p5
 have hp5B4:p5∈B4:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp hp5_mem).1).1
 have hp5P:p5∈P:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp hp5_mem).1).2
 have h50:p5≠p0:=fun h=> (Finset.mem_sdiff.mp hp5_mem).2 (by simp[h])
 have h54:p5≠p4:=fun h=> (Finset.mem_sdiff.mp hp5_mem).2 (by simp[h])
 have hp5_notB0:p5∉B0:=fun hm=> by
  have h2:({p0,p5}:Finset _)⊆B4∩B0:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp0B4,hp0B0⟩;exact⟨hp5B4,hm⟩
  have hc:=(Finset.card_le_card h2).trans (hlinK B4 hB4K B0 hB0K hB40);rw[Finset.card_pair h50.symm]at hc;omega
 have hp5_notB1:p5∉B1:=fun hm=> by
  have h2:({p4,p5}:Finset _)⊆B4∩B1:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp4B4,hp4B1⟩;exact⟨hp5B4,hm⟩
  have hc:=(Finset.card_le_card h2).trans (hlinK B4 hB4K B1 hB1K hB14.symm);rw[Finset.card_pair h54.symm]at hc;omega
 have h51:p5≠p1:=fun h=> hp5_notB0 (h▸hp1B0)
 have h53:p5≠p3:=fun h=> hp5_notB0 (h▸hp3B0)
 have h52:p5≠p2:=fun h=> hp5_notB1 (h▸hp2B1)
 have hB4P:B4∩P={p4,p5,p0}:=by
  refine Finset.eq_of_subset_of_card_le (fun w hw=> ?_) (by rw[hBP3 B4 hB4K,Finset.card_insert_of_notMem (by simp[h54.symm,h40]),Finset.card_pair h50])
  by_cases h04:w∈({p0,p4}:Finset _)
  ·simp only[Finset.mem_insert,Finset.mem_singleton]at h04 ⊢;rcases h04 with rfl|rfl<;> simp
  ·have:w∈(B4∩P) \ {p0,p4}:=Finset.mem_sdiff.mpr ⟨hw,h04⟩
   rw[hp5_eq,Finset.mem_singleton]at this;subst this;simp
 set S6:Finset (Fin 13):={p0,p1,p2,p3,p4,p5}
 have hS6sub:S6⊆P:=fun w hw=> by
  simp only[S6,Finset.mem_insert,Finset.mem_singleton]at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl<;> assumption
 have hS6card:S6.card=6:=by
  dsimp only[S6]
  rw[Finset.card_insert_of_notMem (by simp[h01,h20.symm,h03,h40.symm,h50.symm]),
    Finset.card_insert_of_notMem (by simp[h21.symm,h13,h41.symm,h51.symm]),
    Finset.card_insert_of_notMem (by simp[h23,h24,h52.symm]),
    Finset.card_insert_of_notMem (by simp[h43.symm,h53.symm]),
    Finset.card_pair h54.symm]
 have hPrem:(P \ S6).card=1:=by
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hS6sub,hP7,hS6card]
 obtain⟨p6,hp6_eq⟩:=Finset.card_eq_one.mp hPrem
 have hp6_mem:p6∈P \ S6:=hp6_eq▸Finset.mem_singleton_self p6
 have hp6P:p6∈P:=(Finset.mem_sdiff.mp hp6_mem).1
 have hp6_notS6:p6∉S6:=(Finset.mem_sdiff.mp hp6_mem).2
 have h60:p6≠p0:=fun h=> hp6_notS6 (by simp[S6,h])
 have h61:p6≠p1:=fun h=> hp6_notS6 (by simp[S6,h])
 have h62:p6≠p2:=fun h=> hp6_notS6 (by simp[S6,h])
 have h63:p6≠p3:=fun h=> hp6_notS6 (by simp[S6,h])
 have h64:p6≠p4:=fun h=> hp6_notS6 (by simp[S6,h])
 have h65:p6≠p5:=fun h=> hp6_notS6 (by simp[S6,h])
 have hPeq:P={p0,p1,p2,p3,p4,p5,p6}:=by
  ext w;constructor
  ·intro hw
   by_cases h6:w∈S6
   ·simp only[S6,Finset.mem_insert,Finset.mem_singleton]at h6 ⊢;rcases h6 with rfl|rfl|rfl|rfl|rfl|rfl<;> simp
   ·have:w∈P \ S6:=Finset.mem_sdiff.mpr ⟨hw,h6⟩
    rw[hp6_eq,Finset.mem_singleton]at this;subst this;simp
  ·intro hw;simp only[Finset.mem_insert,Finset.mem_singleton]at hw
   rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;> assumption
 obtain⟨B2,⟨hB2K,hp2B2,hp3B2⟩,hB2u⟩:=hpair_uniq_K p2 hp2P p3 hp3P h23
 obtain⟨B3,⟨hB3K,hp3B3,hp4B3⟩,hB3u⟩:=hpair_uniq_K p3 hp3P p4 hp4P h43.symm
 obtain⟨B5,⟨hB5K,hp5B5,hp6B5⟩,hB5u⟩:=hpair_uniq_K p5 hp5P p6 hp6P h65.symm
 obtain⟨B6,⟨hB6K,hp6B6,hp0B6⟩,hB6u⟩:=hpair_uniq_K p6 hp6P p0 hp0P h60
 have hnot_mem_of_pair:∀(A C:Finset (Fin 13)) (x y z:Fin 13),
   A∈K → C∈K → x∈A → y∈A → x∈C → z∈C → x≠z → y∉C → z∉A:=fun A C x y z hA hC hxA hyA hxC hzC hxz hyC hzA=> by
  have hAC:A≠C:=fun h=> hyC (h▸hyA)
  have h2:({x,z}:Finset _)⊆A∩C:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hxA,hxC⟩;exact⟨hzA,hzC⟩
  have hc:=(Finset.card_le_card h2).trans (hlinK A hA C hC hAC);rw[Finset.card_pair hxz]at hc;omega
 have hthird:∀(A:Finset (Fin 13)) (a b c:Fin 13),A∈K → a∈A → b∈A → a∈P → b∈P → c∈P →
   a≠b → a≠c → b≠c → (∀w∈P,w≠a → w≠b → w≠c → w∉A) → A∩P={a,b,c}:=
  fun A a b c hAK haA hbA haP hbP hcP hab hac hbc hout=> by
   have hcA:c∈A:=by
    by_contra hnc
    have hsub:A∩P⊆{a,b}:=fun w hw=> by
     obtain⟨hwA,hwP⟩:=Finset.mem_inter.mp hw
     by_contra hnab;simp only[Finset.mem_insert,Finset.mem_singleton,not_or]at hnab
     by_cases hwc:w=c
     ·exact hnc (hwc▸hwA)
     ·exact hout w hwP hnab.1 hnab.2 hwc hwA
    have hc:=Finset.card_le_card hsub;rw[hBP3 A hAK,Finset.card_pair hab]at hc;omega
   refine Finset.eq_of_subset_of_card_le (fun w hw=> ?_)
    (by rw[hBP3 A hAK,Finset.card_insert_of_notMem (by simp[hab,hac]),Finset.card_pair hbc])
   obtain⟨hwA,hwP⟩:=Finset.mem_inter.mp hw
   by_contra hnot;simp only[Finset.mem_insert,Finset.mem_singleton,not_or]at hnot
   exact hout w hwP hnot.1 hnot.2.1 hnot.2.2 hwA
 have hB2P:B2∩P={p2,p3,p5}:=by
  refine hthird B2 p2 p3 p5 hB2K hp2B2 hp3B2 hp2P hp3P hp5P h23 h52.symm h53.symm fun w hw h2 h3 h5=> ?_
  rw[hPeq]at hw;simp only[Finset.mem_insert,Finset.mem_singleton]at hw
  rcases hw with hw|hw|hw|hw|hw|hw|hw<;> subst w
  ·exact hnot_mem_of_pair B2 B0 p3 p2 p0 hB2K hB0K hp3B2 hp2B2 hp3B0 hp0B0 h03.symm hp2_notB0
  ·exact hnot_mem_of_pair B2 B0 p3 p2 p1 hB2K hB0K hp3B2 hp2B2 hp3B0 hp1B0 h13.symm hp2_notB0
  ·exact(h2 rfl).elim
  ·exact(h3 rfl).elim
  ·exact hnot_mem_of_pair B2 B1 p2 p3 p4 hB2K hB1K hp2B2 hp3B2 hp2B1 hp4B1 h24 (fun h=> by
    have h2':({p1,p3}:Finset _)⊆B1∩B0:=fun z hz=> by rw[Finset.mem_inter];simp at hz;rcases hz with rfl|rfl;exact⟨hp1B1,hp1B0⟩;exact⟨h,hp3B0⟩
    have hc:=(Finset.card_le_card h2').trans (hlinK B1 hB1K B0 hB0K hB10);rw[Finset.card_pair h13]at hc;omega)
  ·exact(h5 rfl).elim
  ·
   intro hp6B2
   have hB24:B2≠B4:=fun h=> by
    have:p3∈B4∩P:=Finset.mem_inter.mpr ⟨h▸hp3B2,hp3P⟩
    rw[hB4P]at this;simp[h43.symm,h53.symm,h03.symm]at this
   obtain⟨z,hzP,hzB2,hzB4⟩:=hinter_in_P B2 hB2K B4 hB4K hB24
   have hB2_eq:B2∩P={p2,p3,p6}:=Finset.eq_of_subset_of_card_le (by
    intro x hx;simp at hx;rcases hx with rfl|rfl|rfl<;> exact Finset.mem_inter.mpr ⟨by assumption,by assumption⟩)
    (by rw[hBP3 B2 hB2K,Finset.card_insert_of_notMem (by simp[h23,h62.symm]),Finset.card_pair h63.symm]) |>.symm
   have hz2:z∈B2∩P:=Finset.mem_inter.mpr ⟨hzB2,hzP⟩
   have hz4:z∈B4∩P:=Finset.mem_inter.mpr ⟨hzB4,hzP⟩
   rw[hB2_eq]at hz2;rw[hB4P]at hz4
   simp only[Finset.mem_insert,Finset.mem_singleton]at hz2 hz4
   rcases hz2 with rfl | rfl | rfl<;> rcases hz4 with h|h|h
   ·exact h24 h
   ·exact h52.symm h
   ·exact h20 h
   ·exact h43.symm h
   ·exact h53.symm h
   ·exact h03.symm h
   ·exact h64 h
   ·exact h65 h
   ·exact h60 h
 have hB3P:B3∩P={p3,p4,p6}:=by
  refine hthird B3 p3 p4 p6 hB3K hp3B3 hp4B3 hp3P hp4P hp6P h43.symm h63.symm h64.symm fun w hw h3 h4 h6=> ?_
  rw[hPeq]at hw;simp only[Finset.mem_insert,Finset.mem_singleton]at hw
  rcases hw with hw|hw|hw|hw|hw|hw|hw<;> subst w
  ·exact hnot_mem_of_pair B3 B0 p3 p4 p0 hB3K hB0K hp3B3 hp4B3 hp3B0 hp0B0 h03.symm hp4_notB0
  ·exact hnot_mem_of_pair B3 B0 p3 p4 p1 hB3K hB0K hp3B3 hp4B3 hp3B0 hp1B0 h13.symm hp4_notB0
  ·exact hnot_mem_of_pair B3 B1 p4 p3 p2 hB3K hB1K hp4B3 hp3B3 hp4B1 hp2B1 h24.symm (fun h=> by
    have:p3∈B1∩P:=Finset.mem_inter.mpr ⟨h,hp3P⟩;rw[hB1P]at this;simp[h13.symm,h23.symm,h43.symm]at this)
  ·exact(h3 rfl).elim
  ·exact(h4 rfl).elim
  ·exact hnot_mem_of_pair B3 B4 p4 p3 p5 hB3K hB4K hp4B3 hp3B3 hp4B4 hp5B4 h54.symm (fun h=> by
    have:p3∈B4∩P:=Finset.mem_inter.mpr ⟨h,hp3P⟩;rw[hB4P]at this;simp[h43.symm,h53.symm,h03.symm]at this)
  ·exact(h6 rfl).elim
 have hB5P:B5∩P={p5,p6,p1}:=by
  refine hthird B5 p5 p6 p1 hB5K hp5B5 hp6B5 hp5P hp6P hp1P h65.symm h51 h61 fun w hw h5 h6 h1=> ?_
  rw[hPeq]at hw;simp only[Finset.mem_insert,Finset.mem_singleton]at hw
  rcases hw with hw|hw|hw|hw|hw|hw|hw<;> subst w
  ·exact hnot_mem_of_pair B5 B4 p5 p6 p0 hB5K hB4K hp5B5 hp6B5 hp5B4 hp0B4 h50 (fun h=> by
    have:p6∈B4∩P:=Finset.mem_inter.mpr ⟨h,hp6P⟩;rw[hB4P]at this;simp[h64,h65,h60]at this)
  ·exact(h1 rfl).elim
  ·exact hnot_mem_of_pair B5 B2 p5 p6 p2 hB5K hB2K hp5B5 hp6B5 (Finset.mem_inter.mp (hB2P▸by simp:p5∈B2∩P)).1 hp2B2 h52 (fun h=> by
    have:p6∈B2∩P:=Finset.mem_inter.mpr ⟨h,hp6P⟩;rw[hB2P]at this;simp[h62,h63,h65]at this)
  ·exact hnot_mem_of_pair B5 B2 p5 p6 p3 hB5K hB2K hp5B5 hp6B5 (Finset.mem_inter.mp (hB2P▸by simp:p5∈B2∩P)).1 hp3B2 h53 (fun h=> by
    have:p6∈B2∩P:=Finset.mem_inter.mpr ⟨h,hp6P⟩;rw[hB2P]at this;simp[h62,h63,h65]at this)
  ·exact hnot_mem_of_pair B5 B4 p5 p6 p4 hB5K hB4K hp5B5 hp6B5 hp5B4 hp4B4 h54 (fun h=> by
    have:p6∈B4∩P:=Finset.mem_inter.mpr ⟨h,hp6P⟩;rw[hB4P]at this;simp[h64,h65,h60]at this)
  ·exact(h5 rfl).elim
  ·exact(h6 rfl).elim
 have hB6P:B6∩P={p6,p0,p2}:=by
  refine hthird B6 p6 p0 p2 hB6K hp6B6 hp0B6 hp6P hp0P hp2P h60 h62 h20.symm fun w hw h6 h0 h2=> ?_
  rw[hPeq]at hw;simp only[Finset.mem_insert,Finset.mem_singleton]at hw
  rcases hw with hw|hw|hw|hw|hw|hw|hw<;> subst w
  ·exact(h0 rfl).elim
  ·exact hnot_mem_of_pair B6 B0 p0 p6 p1 hB6K hB0K hp0B6 hp6B6 hp0B0 hp1B0 h01 (fun h=> by
    have:p6∈B0∩P:=Finset.mem_inter.mpr ⟨h,hp6P⟩;rw[hB0P]at this;simp[h60,h61,h63]at this)
  ·exact(h2 rfl).elim
  ·exact hnot_mem_of_pair B6 B0 p0 p6 p3 hB6K hB0K hp0B6 hp6B6 hp0B0 hp3B0 h03 (fun h=> by
    have:p6∈B0∩P:=Finset.mem_inter.mpr ⟨h,hp6P⟩;rw[hB0P]at this;simp[h60,h61,h63]at this)
  ·exact hnot_mem_of_pair B6 B4 p0 p6 p4 hB6K hB4K hp0B6 hp6B6 hp0B4 hp4B4 h40.symm (fun h=> by
    have:p6∈B4∩P:=Finset.mem_inter.mpr ⟨h,hp6P⟩;rw[hB4P]at this;simp[h64,h65,h60]at this)
  ·exact hnot_mem_of_pair B6 B4 p0 p6 p5 hB6K hB4K hp0B6 hp6B6 hp0B4 hp5B4 h50.symm (fun h=> by
    have:p6∈B4∩P:=Finset.mem_inter.mpr ⟨h,hp6P⟩;rw[hB4P]at this;simp[h64,h65,h60]at this)
  ·exact(h6 rfl).elim
 let pFn:Fin 7 → Fin 13:=![p0,p1,p2,p3,p4,p5,p6]
 have hpFn_mem:∀i:Fin 7,pFn i∈P:=fun i=> by fin_cases i<;> assumption
 have hpFn_inj:Function.Injective pFn:=fun i j hij=> by
  fin_cases i<;> fin_cases j<;> simp only[pFn,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]at hij
  all_goals first | rfl | exact(h01 hij).elim | exact(h01 hij.symm).elim | exact(h20 hij).elim | exact(h20 hij.symm).elim | exact(h03 hij).elim | exact(h03 hij.symm).elim | exact(h40 hij).elim | exact(h40 hij.symm).elim | exact(h50 hij).elim | exact(h50 hij.symm).elim | exact(h60 hij).elim | exact(h60 hij.symm).elim | exact(h21 hij).elim | exact(h21 hij.symm).elim | exact(h13 hij).elim | exact(h13 hij.symm).elim | exact(h41 hij).elim | exact(h41 hij.symm).elim | exact(h51 hij).elim | exact(h51 hij.symm).elim | exact(h61 hij).elim | exact(h61 hij.symm).elim | exact(h23 hij).elim | exact(h23 hij.symm).elim | exact(h24 hij).elim | exact(h24 hij.symm).elim | exact(h52 hij).elim | exact(h52 hij.symm).elim | exact(h62 hij).elim | exact(h62 hij.symm).elim | exact(h43 hij).elim | exact(h43 hij.symm).elim | exact(h53 hij).elim | exact(h53 hij.symm).elim | exact(h63 hij).elim | exact(h63 hij.symm).elim | exact(h54 hij).elim | exact(h54 hij.symm).elim | exact(h64 hij).elim | exact(h64 hij.symm).elim | exact(h65 hij).elim | exact(h65 hij.symm).elim
 let eP:Fin 7 ≃ P:=Equiv.ofBijective (fun i=> ⟨pFn i,hpFn_mem i⟩)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h=> hpFn_inj (congrArg Subtype.val h),by simp[hP7]⟩)
 let Bfn:Fin 7 → Finset (Fin 13):=![B0,B1,B2,B3,B4,B5,B6]
 have hBfn_K:∀c:Fin 7,Bfn c∈K:=fun c=> by fin_cases c<;> assumption
 have hBfn_P:∀c:Fin 7,Bfn c∩P={(eP c:Fin 13),(eP (c+1):Fin 13),(eP (c+3):Fin 13)}:=fun c=> by
  fin_cases c<;> dsimp only[Bfn,eP,pFn,Equiv.ofBijective_apply]<;> first | exact hB0P | exact hB1P | exact hB2P | exact hB3P | exact hB4P | exact hB5P | exact hB6P
 have hBfn_inj:Function.Injective Bfn:=fun c₁ c₂ h=> by
  have hP_eq:Bfn c₁∩P=Bfn c₂∩P:=congrArg (·∩P) h
  rw[hBfn_P c₁,hBfn_P c₂]at hP_eq
  have hset:({c₁,c₁+1,c₁+3}:Finset (Fin 7))={c₂,c₂+1,c₂+3}:=by
   ext x;constructor<;> intro hx
   ·have h1:(eP x:Fin 13)∈({(eP c₁:Fin 13),(eP (c₁+1):Fin 13),(eP (c₁+3):Fin 13)}:Finset _):=by
     simp only[Finset.mem_insert,Finset.mem_singleton]at hx ⊢;rcases hx with rfl|rfl|rfl<;> simp
    rw[hP_eq]at h1;simp only[Finset.mem_insert,Finset.mem_singleton]at h1 ⊢
    rcases h1 with h1|h1|h1
    ·exact Or.inl (eP.injective (Subtype.ext h1))
    ·exact Or.inr (Or.inl (eP.injective (Subtype.ext h1)))
    ·exact Or.inr (Or.inr (eP.injective (Subtype.ext h1)))
   ·have h1:(eP x:Fin 13)∈({(eP c₂:Fin 13),(eP (c₂+1):Fin 13),(eP (c₂+3):Fin 13)}:Finset _):=by
     simp only[Finset.mem_insert,Finset.mem_singleton]at hx ⊢;rcases hx with rfl|rfl|rfl<;> simp
    rw[← hP_eq]at h1;simp only[Finset.mem_insert,Finset.mem_singleton]at h1 ⊢
    rcases h1 with h1|h1|h1
    ·exact Or.inl (eP.injective (Subtype.ext h1))
    ·exact Or.inr (Or.inl (eP.injective (Subtype.ext h1)))
    ·exact Or.inr (Or.inr (eP.injective (Subtype.ext h1)))
  fin_cases c₁<;> fin_cases c₂<;> first | rfl | (exfalso;revert hset;decide)
 have hK_eq_img:Finset.univ.image Bfn=K:=by
  refine Finset.eq_of_subset_of_card_le (fun X hX=> by obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hX;exact hBfn_K c)
   (by rw[Finset.card_image_of_injective _ hBfn_inj,Finset.card_univ,Fintype.card_fin,hK7])
 refine⟨u,P,Q,eP,Bfn,hu_notW,(Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm,
  Finset.disjoint_sdiff,hP7,hQ5,fun c=> hKsub (hBfn_K c),hBfn_inj,hBfn_P,?_,?_⟩
 ·
  intro c₁ c₂ hne
  rw[Finset.disjoint_left];intro q h1 h2
  have hqQ:=(Finset.mem_inter.mp h1).2
  have hsub:({Bfn c₁,Bfn c₂}:Finset _)⊆K.filter fun A=> q∈A:=fun A hA=> by
   simp at hA;rcases hA with rfl|rfl
   ·exact Finset.mem_filter.mpr ⟨hBfn_K c₁,(Finset.mem_inter.mp h1).1⟩
   ·exact Finset.mem_filter.mpr ⟨hBfn_K c₂,(Finset.mem_inter.mp h2).1⟩
  have hc:=Finset.card_le_card hsub
  rw[Finset.card_pair (fun h=> hne (hBfn_inj h))]at hc
  change 2≤ dK q at hc
  have:=hdQ_le1 q hqQ;omega
 ·
  rw[hK_eq_img]
  have hsp:∑b∈K,blockCost b+∑b∈L3 L \ K,blockCost b=∑b∈L3 L,blockCost b:=by
   rw[← Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hKsub]
  have hK_ge:14+3*∑c:Fin 7,(Bfn c∩Q).card≤∑b∈K,blockCost b:=by
   rw[← hK_eq_img,Finset.sum_image (fun c₁ _ c₂ _ h=> hBfn_inj h)]
   have hcard_c:∀c:Fin 7,(Bfn c).card=3+(Bfn c∩Q).card:=fun c=> by
    have hsubW:Bfn c⊆P∪Q:=by
     have hPQ_eq:P∪Q=Wset L:=Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
     rw[hPQ_eq]
     intro v hv;exact Finset.mem_biUnion.mpr ⟨Bfn c,hKsub (hBfn_K c),hv⟩
    have hpart:Bfn c=(Bfn c∩P)∪(Bfn c∩Q):=by
     ext v;simp only[Finset.mem_union,Finset.mem_inter]
     constructor
     ·intro hv;rcases Finset.mem_union.mp (hsubW hv) with h|h;exact Or.inl ⟨hv,h⟩;exact Or.inr ⟨hv,h⟩
     ·rintro (⟨h,_⟩ | ⟨h,_⟩)<;> exact h
    have hdj:Disjoint (Bfn c∩P) (Bfn c∩Q):=Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
    have h:=congrArg Finset.card hpart
    rw[Finset.card_union_of_disjoint hdj,hBP3 (Bfn c) (hBfn_K c)]at h
    exact h
   have hterm:∀c:Fin 7,2+3*(Bfn c∩Q).card≤ blockCost (Bfn c):=fun c=> by
    have h1:=blockCost_ge_linear (Finset.mem_filter.mp (hKsub (hBfn_K c))).2 (hle5 (Bfn c) (Finset.mem_filter.mp (hKsub (hBfn_K c))).1)
    have h2:=hcard_c c;omega
   calc 14+3*∑c:Fin 7,(Bfn c∩Q).card
       =∑_c:Fin 7,2+∑c:Fin 7,(3*(Bfn c∩Q).card):=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,Finset.mul_sum];rfl
     _=∑c:Fin 7,(2+3*(Bfn c∩Q).card):=Finset.sum_add_distrib.symm
     _≤∑c:Fin 7,blockCost (Bfn c):=Finset.sum_le_sum fun c _=> hterm c
  omega
private lemma card_blocks_hitting_two_disj{R:Finset (Finset (Fin 13))}
  (hlin:∀a∈R,∀b∈R,a≠b → (a∩b).card≤ 1)
  {X Y:Finset (Fin 13)} (hdj:Disjoint X Y)
  (hX:∀B∈R,(B∩X).Nonempty) (hY:∀B∈R,(B∩Y).Nonempty):
  R.card≤ X.card*Y.card:=by
 have hpick:∀B∈R,∃p:Fin 13×Fin 13,p.1∈X∧p.2∈Y∧p.1∈B∧p.2∈B:=fun B hB=> by
  obtain⟨x,hx⟩:=hX B hB;obtain⟨y,hy⟩:=hY B hB
  exact⟨(x,y),(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hy).2,
   (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hy).1⟩
 let f:Finset (Fin 13) → Fin 13×Fin 13:=fun B=> if h:B∈R then Classical.choose (hpick B h) else (0,0)
 have hinj:Set.InjOn f R:=fun B₁ h1 B₂ h2 heq=> by
  rw[Finset.mem_coe]at h1 h2
  dsimp only[f]at heq;rw[dif_pos h1,dif_pos h2]at heq
  set p:=Classical.choose (hpick B₁ h1)
  have hp1:=Classical.choose_spec (hpick B₁ h1)
  have hp2:=heq▸Classical.choose_spec (hpick B₂ h2)
  have hne:p.1≠p.2:=fun h=> Finset.disjoint_left.mp hdj hp1.1 (h▸hp1.2.1)
  by_contra hBne
  have h2s:({p.1,p.2}:Finset (Fin 13))⊆B₁∩B₂:=fun w hw=> by
   rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hp1.2.2.1,hp2.2.2.1⟩;exact⟨hp1.2.2.2,hp2.2.2.2⟩
  have hc:=(Finset.card_le_card h2s).trans (hlin B₁ h1 B₂ h2 hBne)
  rw[Finset.card_pair hne]at hc;omega
 have hmap:Set.MapsTo f R (X×ˢ Y:Finset (Fin 13×Fin 13)):=fun B hB=> by
  rw[Finset.mem_coe]at hB ⊢
  dsimp only[f];rw[dif_pos hB]
  have hp:=Classical.choose_spec (hpick B hB)
  exact Finset.mem_product.mpr ⟨hp.1,hp.2.1⟩
 simpa[Finset.card_product] using Finset.card_le_card_of_injOn f hmap hinj
private lemma card_blocks_thru_hitting{R:Finset (Finset (Fin 13))}
  (hlin:∀a∈R,∀b∈R,a≠b → (a∩b).card≤ 1)
  {x:Fin 13} {Y:Finset (Fin 13)} (hxY:x∉Y)
  (hx:∀B∈R,x∈B) (hY:∀B∈R,(B∩Y).Nonempty):
  R.card≤ Y.card:=by
 have hdj:Disjoint ({x}:Finset (Fin 13)) Y:=Finset.disjoint_singleton_left.mpr hxY
 have h:=card_blocks_hitting_two_disj hlin hdj (fun B hB=> ⟨x,Finset.mem_inter.mpr ⟨hx B hB,Finset.mem_singleton_self x⟩⟩) hY
 simpa using h
private lemma card_bounds_of_ge9(L:Finset (Finset (Fin 13)))
  (hsize:∀a∈L,2≤ a.card)
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hcov:∀i j:Fin 13,i≠j →∃e∈L,i∈e∧j∈e)
  (h55:55≤ L.card)
  (H:Finset (Finset (Fin 13))) (hHsub:H⊆L3 L) (hH9:9≤ H.card):
  (∀B∈H,B.card=3∨B.card=4)∧(H.filter fun B=> B.card=4).card≤ 1∧
  (H.card=11 →∀B∈H,B.card=3):=by
 have hcostH:∑b∈H,blockCost b≤ 23:=
  (Finset.sum_le_sum_of_subset hHsub).trans (E19N13H3Shared.sum_blockCost_le_23 L hsize hlin hcov h55)
 have hle4:∀B∈H,B.card=3∨B.card=4:=fun B hB=> by
  have h3:3≤ B.card:=(Finset.mem_filter.mp (hHsub hB)).2
  by_contra hnot
  have h5:5≤ B.card:=by omega
  have hB9:9≤ blockCost B:=blockCost_ge_9 h5
  have hrest:2*(H.card -1)≤∑A∈H.erase B,blockCost A:=by
   calc 2*(H.card -1)=∑_A∈H.erase B,2:=by rw[Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hB];ring
     _≤∑A∈H.erase B,blockCost A:=Finset.sum_le_sum fun A hA=>
         blockCost_ge_2 (Finset.mem_filter.mp (hHsub (Finset.mem_of_mem_erase hA))).2
  rw[← Finset.add_sum_erase _ _ hB]at hcostH;omega
 have h4_le1:(H.filter fun B=> B.card=4).card≤ 1:=by
  by_contra hgt
  set F4:=H.filter fun B=> B.card=4
  set F3:=H \ F4
  have hsub4:F4⊆H:=Finset.filter_subset _ _
  have hsp:∑b∈F4,blockCost b+∑b∈F3,blockCost b=∑b∈H,blockCost b:=by
   rw[← Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hsub4]
  have hF3c:F3.card+F4.card=H.card:=by
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub4];have:=Finset.card_le_card hsub4;omega
  have h4s:5*F4.card≤∑b∈F4,blockCost b:=by
   calc 5*F4.card=∑_b∈F4,5:=by simp[mul_comm]
     _≤∑b∈F4,blockCost b:=Finset.sum_le_sum fun b hb=> blockCost_ge_5 (by rw[(Finset.mem_filter.mp hb).2])
  have h3s:2*F3.card≤∑b∈F3,blockCost b:=by
   calc 2*F3.card=∑_b∈F3,2:=by simp[mul_comm]
     _≤∑b∈F3,blockCost b:=Finset.sum_le_sum fun b hb=> blockCost_ge_2 (Finset.mem_filter.mp (hHsub (Finset.mem_sdiff.mp hb).1)).2
  omega
 refine⟨hle4,h4_le1,fun h11 B hB=> ?_⟩
 rcases hle4 B hB with h3|h4
 ·exact h3
 ·exfalso
  have hB5:5≤ blockCost B:=blockCost_ge_5 (by omega)
  have hrest:20≤∑A∈H.erase B,blockCost A:=by
   calc 20=∑_A∈H.erase B,2:=by rw[Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hB,h11]
     _≤∑A∈H.erase B,blockCost A:=Finset.sum_le_sum fun A hA=>
         blockCost_ge_2 (Finset.mem_filter.mp (hHsub (Finset.mem_of_mem_erase hA))).2
  rw[← Finset.add_sum_erase _ _ hB]at hcostH;omega
private lemma K2_tri_join_bound(L:Finset (Finset (Fin 13)))
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hW12:(Wset L).card=12)
  {A B:Finset (Fin 13)} (hAL:A∈L3 L) (hBL:B∈L3 L) (hAB:A≠B)
  (hA3:A.card=3) (hB3:B.card=3) (hmeet:(A∩B).Nonempty)
  (R:Finset (Finset (Fin 13))) (hRsub:R⊆L3 L)
  (hAR:A∉R) (hBR:B∉R)
  (hRmeet:∀C∈R,(C∩A).Nonempty∧(C∩B).Nonempty):
  R.card≤ 7:=by
 obtain⟨x,hx⟩:=hmeet
 have hxA:=(Finset.mem_inter.mp hx).1;have hxB:=(Finset.mem_inter.mp hx).2
 have hlinR:∀a∈R,∀b∈R,a≠b → (a∩b).card≤ 1:=fun a ha b hb=>
  hlin a (Finset.mem_filter.mp (hRsub ha)).1 b (Finset.mem_filter.mp (hRsub hb)).1
 set Rx:=R.filter fun C=> x∈C
 set Rnx:=R.filter fun C=> x∉C
 have hRx_le3:Rx.card≤ 3:=by
  have hsub:insert A (insert B Rx)⊆(L3 L).filter fun C=> x∈C:=fun C hC=> by
   simp only[Finset.mem_insert]at hC
   rcases hC with rfl|rfl|hC
   ·exact Finset.mem_filter.mpr ⟨hAL,hxA⟩
   ·exact Finset.mem_filter.mpr ⟨hBL,hxB⟩
   ·exact Finset.mem_filter.mpr ⟨hRsub (Finset.mem_filter.mp hC).1,(Finset.mem_filter.mp hC).2⟩
  have hAnot:A∉insert B Rx:=by
   intro h;rcases Finset.mem_insert.mp h with h1|h2
   ·exact hAB h1
   ·exact hAR (Finset.mem_filter.mp h2).1
  have hBnot:B∉Rx:=fun h=> hBR (Finset.mem_filter.mp h).1
  have hc:=(Finset.card_le_card hsub).trans (deg_L3_le_five_of_W12 L hlin hW12 x)
  rw[Finset.card_insert_of_notMem hAnot,Finset.card_insert_of_notMem hBnot]at hc;omega
 have hdj:Disjoint (A.erase x) (B.erase x):=by
  rw[Finset.disjoint_left];intro z hz1 hz2
  have hzx:z≠x:=Finset.ne_of_mem_erase hz1
  have h2:({x,z}:Finset _)⊆A∩B:=fun w hw=> by
   rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hxA,hxB⟩;exact⟨Finset.mem_of_mem_erase hz1,Finset.mem_of_mem_erase hz2⟩
  have hc:=(Finset.card_le_card h2).trans (hlin A (Finset.mem_filter.mp hAL).1 B (Finset.mem_filter.mp hBL).1 hAB)
  rw[Finset.card_pair hzx.symm]at hc;omega
 have hRnx_le4:Rnx.card≤ 4:=by
  have h:=card_blocks_hitting_two_disj (R:=Rnx) (fun a ha b hb=> hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj
   (fun C hC=> by
    obtain⟨z,hz⟩:=(hRmeet C (Finset.mem_filter.mp hC).1).1
    exact⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
     Finset.mem_erase.mpr ⟨fun h=> (Finset.mem_filter.mp hC).2 (h▸(Finset.mem_inter.mp hz).1),(Finset.mem_inter.mp hz).2⟩⟩⟩)
   (fun C hC=> by
    obtain⟨z,hz⟩:=(hRmeet C (Finset.mem_filter.mp hC).1).2
    exact⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
     Finset.mem_erase.mpr ⟨fun h=> (Finset.mem_filter.mp hC).2 (h▸(Finset.mem_inter.mp hz).1),(Finset.mem_inter.mp hz).2⟩⟩⟩)
  rw[Finset.card_erase_of_mem hxA,Finset.card_erase_of_mem hxB,hA3,hB3]at h;exact h
 have hsum:Rx.card+Rnx.card=R.card:=Finset.card_filter_add_card_filter_not _
 omega
private lemma K3_join_bound(L:Finset (Finset (Fin 13)))
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hW12:(Wset L).card=12)
  (K R:Finset (Finset (Fin 13))) (hKsub:K⊆L3 L) (hRsub:R⊆L3 L) (hKR:Disjoint K R)
  (hK3:K.card=3) (hKclq:∀A∈K,∀B∈K,A≠B → (A∩B).Nonempty)
  (hRmeet:∀C∈R,∀A∈K,(C∩A).Nonempty)
  (hsz34:∀B∈K∪R,B.card=3∨B.card=4)
  (h4le1:((K∪R).filter fun B=> B.card=4).card≤ 1):
  R.card≤ 6∧(R.card=6 →∃C∈R,(InterGraph R C).card≤ 2)∧
  ((¬∃v0:Fin 13,(K.filter fun A=> v0∈A).card=3) → R.card≤ 5):=by
 obtain⟨A,B,C,hAB,hAC,hBC,hKeq⟩:=Finset.card_eq_three.mp hK3
 have hAK:A∈K:=(hKeq▸by simp);have hBK:B∈K:=(hKeq▸by simp);have hCK:C∈K:=hKeq▸by simp
 have hlinKR:∀a∈K∪R,∀b∈K∪R,a≠b → (a∩b).card≤ 1:=fun a ha b hb=> by
  have haL:a∈L:=(Finset.mem_filter.mp (Finset.union_subset hKsub hRsub ha)).1
  have hbL:b∈L:=(Finset.mem_filter.mp (Finset.union_subset hKsub hRsub hb)).1
  exact hlin a haL b hbL
 have hlinR:∀a∈R,∀b∈R,a≠b → (a∩b).card≤ 1:=fun a ha b hb=>
  hlinKR a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb)
 obtain⟨x,hx⟩:=hKclq A hAK B hBK hAB
 have hxA:=(Finset.mem_inter.mp hx).1;have hxB:=(Finset.mem_inter.mp hx).2
 by_cases hxC:x∈C
 ·
  have hex2_card3:∃S₁ S₂:Finset (Fin 13),S₁∈K∧S₂∈K∧S₁≠S₂∧S₁.card=3∧S₂.card=3:=by
   rcases hsz34 A (Finset.mem_union_left _ hAK) with hA3|hA4
   ·rcases hsz34 B (Finset.mem_union_left _ hBK) with hB3|hB4
    ·exact⟨A,B,hAK,hBK,hAB,hA3,hB3⟩
    ·rcases hsz34 C (Finset.mem_union_left _ hCK) with hC3|hC4
     ·exact⟨A,C,hAK,hCK,hAC,hA3,hC3⟩
     ·exfalso
      have h2:=Finset.card_le_card (show({B,C}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by
       simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK,hB4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK,hC4⟩)
      rw[Finset.card_pair hBC]at h2;omega
   ·rcases hsz34 B (Finset.mem_union_left _ hBK) with hB3|hB4
    ·rcases hsz34 C (Finset.mem_union_left _ hCK) with hC3|hC4
     ·exact⟨B,C,hBK,hCK,hBC,hB3,hC3⟩
     ·exfalso
      have h2:=Finset.card_le_card (show({A,C}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by
       simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK,hA4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK,hC4⟩)
      rw[Finset.card_pair hAC]at h2;omega
    ·exfalso
     have h2:=Finset.card_le_card (show({A,B}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by
      simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK,hA4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK,hB4⟩)
     rw[Finset.card_pair hAB]at h2;omega
  obtain⟨S₁,S₂,hS1K,hS2K,hS12,hS1c,hS2c⟩:=hex2_card3
  have hxS:∀S∈K,x∈S:=fun S hS=> by rw[hKeq]at hS;simp at hS;rcases hS with rfl|rfl|rfl<;> assumption
  set Rx:=R.filter fun D=> x∈D
  set Rnx:=R.filter fun D=> x∉D
  have hRx_le2:Rx.card≤ 2:=by
   have hsub:K∪Rx⊆(L3 L).filter fun D=> x∈D:=fun D hD=> by
    rcases Finset.mem_union.mp hD with h|h
    ·exact Finset.mem_filter.mpr ⟨hKsub h,hxS D h⟩
    ·exact Finset.mem_filter.mpr ⟨hRsub (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
   have hdjKRx:Disjoint K Rx:=hKR.mono_right (Finset.filter_subset _ _)
   have hc:=(Finset.card_le_card hsub).trans (deg_L3_le_five_of_W12 L hlin hW12 x)
   rw[Finset.card_union_of_disjoint hdjKRx,hK3]at hc;omega
  have hdj12:Disjoint (S₁.erase x) (S₂.erase x):=by
   rw[Finset.disjoint_left];intro z hz1 hz2
   have hzx:z≠x:=Finset.ne_of_mem_erase hz1
   have h2:({x,z}:Finset _)⊆S₁∩S₂:=fun w hw=> by
    rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hxS S₁ hS1K,hxS S₂ hS2K⟩;exact⟨Finset.mem_of_mem_erase hz1,Finset.mem_of_mem_erase hz2⟩
   have hc:=(Finset.card_le_card h2).trans (hlinKR S₁ (Finset.mem_union_left _ hS1K) S₂ (Finset.mem_union_left _ hS2K) hS12)
   rw[Finset.card_pair hzx.symm]at hc;omega
  have hRnx_le4:Rnx.card≤ 4:=by
   have h:=card_blocks_hitting_two_disj (R:=Rnx) (fun a ha b hb=> hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj12
    (fun D hD=> by
     obtain⟨z,hz⟩:=hRmeet D (Finset.mem_filter.mp hD).1 S₁ hS1K
     exact⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
      Finset.mem_erase.mpr ⟨fun h=> (Finset.mem_filter.mp hD).2 (h▸(Finset.mem_inter.mp hz).1),(Finset.mem_inter.mp hz).2⟩⟩⟩)
    (fun D hD=> by
     obtain⟨z,hz⟩:=hRmeet D (Finset.mem_filter.mp hD).1 S₂ hS2K
     exact⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
      Finset.mem_erase.mpr ⟨fun h=> (Finset.mem_filter.mp hD).2 (h▸(Finset.mem_inter.mp hz).1),(Finset.mem_inter.mp hz).2⟩⟩⟩)
   rw[Finset.card_erase_of_mem (hxS S₁ hS1K),Finset.card_erase_of_mem (hxS S₂ hS2K),hS1c,hS2c]at h;exact h
  have hsum:Rx.card+Rnx.card=R.card:=Finset.card_filter_add_card_filter_not _
  refine⟨by omega,fun hR6=> ?_,fun hns=> ?_⟩
  have hRx2:Rx.card=2:=by omega
  obtain⟨D0,hD0x⟩:=Finset.card_pos.mp (by omega:0< Rx.card)
  have hD0R:D0∈R:=(Finset.mem_filter.mp hD0x).1
  have hxD0:x∈D0:=(Finset.mem_filter.mp hD0x).2
  refine⟨D0,hD0R,?_⟩
  have hD0_disj_K:∀S∈K,∀z∈S.erase x,z∉D0:=fun S hSK z hz hzD0=> by
   have hzx:z≠x:=Finset.ne_of_mem_erase hz
   have hne:S≠D0:=fun h=> Finset.disjoint_left.mp hKR hSK (h▸hD0R)
   have h2:({x,z}:Finset _)⊆S∩D0:=fun w hw=> by
    rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hxS S hSK,hxD0⟩;exact⟨Finset.mem_of_mem_erase hz,hzD0⟩
   have hc:=(Finset.card_le_card h2).trans (hlinKR S (Finset.mem_union_left _ hSK) D0 (Finset.mem_union_right _ hD0R) hne)
   rw[Finset.card_pair hzx.symm]at hc;omega
  have hsub_inter:InterGraph R D0⊆Rx.erase D0∪((K∪R).filter fun X=> X.card=4):=fun T hT=> by
   obtain⟨hTer,hTmeet⟩:=Finset.mem_filter.mp hT
   have hTR:=Finset.mem_of_mem_erase hTer;have hTD0:=Finset.ne_of_mem_erase hTer
   by_cases hxT:x∈T
   ·exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hTD0,Finset.mem_filter.mpr ⟨hTR,hxT⟩⟩)
   ·refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hTR,?_⟩)
    rcases hsz34 T (Finset.mem_union_right _ hTR) with hT3|hT4
    ·exfalso
     obtain⟨za,hza⟩:=hRmeet T hTR A hAK;obtain⟨zb,hzb⟩:=hRmeet T hTR B hBK;obtain⟨zc,hzc⟩:=hRmeet T hTR C hCK
     have hza':za∈A.erase x:=Finset.mem_erase.mpr ⟨fun h=> hxT (h▸(Finset.mem_inter.mp hza).1),(Finset.mem_inter.mp hza).2⟩
     have hzb':zb∈B.erase x:=Finset.mem_erase.mpr ⟨fun h=> hxT (h▸(Finset.mem_inter.mp hzb).1),(Finset.mem_inter.mp hzb).2⟩
     have hzc':zc∈C.erase x:=Finset.mem_erase.mpr ⟨fun h=> hxT (h▸(Finset.mem_inter.mp hzc).1),(Finset.mem_inter.mp hzc).2⟩
     have hdisj_er:∀S1∈K,∀S2∈K,S1≠S2 → Disjoint (S1.erase x) (S2.erase x):=fun S1 h1 S2 h2 hne=> by
      rw[Finset.disjoint_left];intro z hz1 hz2
      have hzx:=Finset.ne_of_mem_erase hz1
      have h2':({x,z}:Finset _)⊆S1∩S2:=fun w hw=> by
       rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hxS S1 h1,hxS S2 h2⟩;exact⟨Finset.mem_of_mem_erase hz1,Finset.mem_of_mem_erase hz2⟩
      have hc:=(Finset.card_le_card h2').trans (hlinKR S1 (Finset.mem_union_left _ h1) S2 (Finset.mem_union_left _ h2) hne)
      rw[Finset.card_pair hzx.symm]at hc;omega
     have hab:za≠zb:=fun h=> Finset.disjoint_left.mp (hdisj_er A hAK B hBK hAB) hza' (h▸hzb')
     have hac:za≠zc:=fun h=> Finset.disjoint_left.mp (hdisj_er A hAK C hCK hAC) hza' (h▸hzc')
     have hbc:zb≠zc:=fun h=> Finset.disjoint_left.mp (hdisj_er B hBK C hCK hBC) hzb' (h▸hzc')
     have hTeq:T={za,zb,zc}:=(Finset.eq_of_subset_of_card_le (fun w hw=> by
      simp at hw;rcases hw with rfl|rfl|rfl;exact(Finset.mem_inter.mp hza).1;exact(Finset.mem_inter.mp hzb).1;exact(Finset.mem_inter.mp hzc).1)
      (by rw[hT3,Finset.card_insert_of_notMem (by simp[hab,hac]),Finset.card_pair hbc])).symm
     obtain⟨w,hw⟩:=hTmeet
     have hwT:=(Finset.mem_inter.mp hw).1;have hwD0:=(Finset.mem_inter.mp hw).2
     rw[hTeq]at hwT;simp at hwT
     rcases hwT with rfl|rfl|rfl
     ·exact hD0_disj_K A hAK w hza' hwD0
     ·exact hD0_disj_K B hBK w hzb' hwD0
     ·exact hD0_disj_K C hCK w hzc' hwD0
    ·exact hT4
  have hc:=(Finset.card_le_card hsub_inter).trans (Finset.card_union_le _ _)
  rw[Finset.card_erase_of_mem hD0x,hRx2]at hc;omega
  ·exfalso;refine hns ⟨x,?_⟩
   have heq:K.filter (fun A=> x∈A)=K:=Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (Finset.card_le_card fun S hS=> Finset.mem_filter.mpr ⟨hS,hxS S hS⟩)
   rw[heq,hK3]
 ·
  obtain⟨y,hy⟩:=hKclq A hAK C hCK hAC
  obtain⟨z,hz⟩:=hKclq B hBK C hCK hBC
  have hyA:=(Finset.mem_inter.mp hy).1;have hyC:=(Finset.mem_inter.mp hy).2
  have hzB:=(Finset.mem_inter.mp hz).1;have hzC:=(Finset.mem_inter.mp hz).2
  have hxy:x≠y:=fun h=> hxC (h▸hyC)
  have hxz:x≠z:=fun h=> hxC (h▸hzC)
  have hyz:y≠z:=fun h=> by
   subst h
   have h2:({x,y}:Finset _)⊆A∩B:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hxA,hxB⟩;exact⟨hyA,hzB⟩
   have hc:=(Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) B (Finset.mem_union_left _ hBK) hAB)
   rw[Finset.card_pair hxy]at hc;omega
  have hyB:y∉B:=fun h=> by
   have h2:({x,y}:Finset _)⊆A∩B:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hxA,hxB⟩;exact⟨hyA,h⟩
   have hc:=(Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) B (Finset.mem_union_left _ hBK) hAB)
   rw[Finset.card_pair hxy]at hc;omega
  have hzA:z∉A:=fun h=> by
   have h2:({x,z}:Finset _)⊆A∩B:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hxA,hxB⟩;exact⟨h,hzB⟩
   have hc:=(Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) B (Finset.mem_union_left _ hBK) hAB)
   rw[Finset.card_pair hxz]at hc;omega
  set Rx:=R.filter fun D=> x∈D
  set Ry:=R.filter fun D=> y∈D
  set Rz:=R.filter fun D=> z∈D
  set R0:=R.filter fun D=> x∉D∧y∉D∧z∉D
  have hRsub_u:R⊆Rx∪Ry∪Rz∪R0:=fun D hD=> by
   by_cases h1:x∈D;· exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD,h1⟩)))
   by_cases h2:y∈D;· exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD,h2⟩)))
   by_cases h3:z∈D;· exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD,h3⟩))
   exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD,h1,h2,h3⟩)
  have hRx_le:Rx.card≤ C.card -2:=by
   have h:=card_blocks_thru_hitting (fun a ha b hb=> hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
    (x:=x) (Y:=C \ {y,z}) (by simp[hxC]) (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> by
     have hDR:=(Finset.mem_filter.mp hD).1;have hxD:=(Finset.mem_filter.mp hD).2
     obtain⟨w,hw⟩:=hRmeet D hDR C hCK
     have hwD:=(Finset.mem_inter.mp hw).1;have hwC:=(Finset.mem_inter.mp hw).2
     have hwy:w≠y:=fun heq=> by
      subst heq
      have hne:D≠A:=fun h=> Finset.disjoint_left.mp hKR hAK (h▸hDR)
      have h2:({x,w}:Finset _)⊆D∩A:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hxD,hxA⟩;exact⟨hwD,hyA⟩
      have hc:=(Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) A (Finset.mem_union_left _ hAK) hne)
      rw[Finset.card_pair hxy]at hc;omega
     have hwz:w≠z:=fun heq=> by
      subst heq
      have hne:D≠B:=fun h=> Finset.disjoint_left.mp hKR hBK (h▸hDR)
      have h2:({x,w}:Finset _)⊆D∩B:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hxD,hxB⟩;exact⟨hwD,hzB⟩
      have hc:=(Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) B (Finset.mem_union_left _ hBK) hne)
      rw[Finset.card_pair hxz]at hc;omega
     exact⟨w,Finset.mem_inter.mpr ⟨hwD,Finset.mem_sdiff.mpr ⟨hwC,by simp[hwy,hwz]⟩⟩⟩)
   have hsub:({y,z}:Finset _)⊆C:=fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hyC;exact hzC
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hyz]at h;exact h
  have hRy_le:Ry.card≤ B.card -2:=by
   have h:=card_blocks_thru_hitting (fun a ha b hb=> hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
    (x:=y) (Y:=B \ {x,z}) (by simp[hyB]) (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> by
     have hDR:=(Finset.mem_filter.mp hD).1;have hyD:=(Finset.mem_filter.mp hD).2
     obtain⟨w,hw⟩:=hRmeet D hDR B hBK
     have hwD:=(Finset.mem_inter.mp hw).1;have hwB:=(Finset.mem_inter.mp hw).2
     have hwx:w≠x:=fun heq=> by
      subst heq
      have hne:D≠A:=fun h=> Finset.disjoint_left.mp hKR hAK (h▸hDR)
      have h2:({w,y}:Finset _)⊆D∩A:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hwD,hxA⟩;exact⟨hyD,hyA⟩
      have hc:=(Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) A (Finset.mem_union_left _ hAK) hne)
      rw[Finset.card_pair hxy]at hc;omega
     have hwz:w≠z:=fun heq=> by
      subst heq
      have hne:D≠C:=fun h=> Finset.disjoint_left.mp hKR hCK (h▸hDR)
      have h2:({y,w}:Finset _)⊆D∩C:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hyD,hyC⟩;exact⟨hwD,hzC⟩
      have hc:=(Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) C (Finset.mem_union_left _ hCK) hne)
      rw[Finset.card_pair hyz]at hc;omega
     exact⟨w,Finset.mem_inter.mpr ⟨hwD,Finset.mem_sdiff.mpr ⟨hwB,by simp[hwx,hwz]⟩⟩⟩)
   have hsub:({x,z}:Finset _)⊆B:=fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hxB;exact hzB
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hxz]at h;exact h
  have hRz_le:Rz.card≤ A.card -2:=by
   have h:=card_blocks_thru_hitting (fun a ha b hb=> hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
    (x:=z) (Y:=A \ {x,y}) (by simp[hzA]) (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> by
     have hDR:=(Finset.mem_filter.mp hD).1;have hzD:=(Finset.mem_filter.mp hD).2
     obtain⟨w,hw⟩:=hRmeet D hDR A hAK
     have hwD:=(Finset.mem_inter.mp hw).1;have hwA:=(Finset.mem_inter.mp hw).2
     have hwx:w≠x:=fun heq=> by
      subst heq
      have hne:D≠B:=fun h=> Finset.disjoint_left.mp hKR hBK (h▸hDR)
      have h2:({w,z}:Finset _)⊆D∩B:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hwD,hxB⟩;exact⟨hzD,hzB⟩
      have hc:=(Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) B (Finset.mem_union_left _ hBK) hne)
      rw[Finset.card_pair hxz]at hc;omega
     have hwy:w≠y:=fun heq=> by
      subst heq
      have hne:D≠C:=fun h=> Finset.disjoint_left.mp hKR hCK (h▸hDR)
      have h2:({w,z}:Finset _)⊆D∩C:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hwD,hyC⟩;exact⟨hzD,hzC⟩
      have hc:=(Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) C (Finset.mem_union_left _ hCK) hne)
      rw[Finset.card_pair hyz]at hc;omega
     exact⟨w,Finset.mem_inter.mpr ⟨hwD,Finset.mem_sdiff.mpr ⟨hwA,by simp[hwx,hwy]⟩⟩⟩)
   have hsub:({x,y}:Finset _)⊆A:=fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hxA;exact hyA
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hxy]at h;exact h
  have hdj_AB:Disjoint (A \ {x,y}) (B \ {x,z}):=by
   rw[Finset.disjoint_left];intro w hw1 hw2
   have hwA:=(Finset.mem_sdiff.mp hw1).1;have hwB:=(Finset.mem_sdiff.mp hw2).1
   have hwx:w≠x:=fun h=> (Finset.mem_sdiff.mp hw1).2 (by simp[h])
   have h2:({x,w}:Finset _)⊆A∩B:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hxA,hxB⟩;exact⟨hwA,hwB⟩
   have hc:=(Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) B (Finset.mem_union_left _ hBK) hAB)
   rw[Finset.card_pair hwx.symm]at hc;omega
  have hdj_AC:Disjoint (A \ {x,y}) (C \ {y,z}):=by
   rw[Finset.disjoint_left];intro w hw1 hw2
   have hwA:=(Finset.mem_sdiff.mp hw1).1;have hwC:=(Finset.mem_sdiff.mp hw2).1
   have hwy:w≠y:=fun h=> (Finset.mem_sdiff.mp hw1).2 (by simp[h])
   have h2:({y,w}:Finset _)⊆A∩C:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hyA,hyC⟩;exact⟨hwA,hwC⟩
   have hc:=(Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) C (Finset.mem_union_left _ hCK) hAC)
   rw[Finset.card_pair hwy.symm]at hc;omega
  have hdj_BC:Disjoint (B \ {x,z}) (C \ {y,z}):=by
   rw[Finset.disjoint_left];intro w hw1 hw2
   have hwB:=(Finset.mem_sdiff.mp hw1).1;have hwC:=(Finset.mem_sdiff.mp hw2).1
   have hwz:w≠z:=fun h=> (Finset.mem_sdiff.mp hw1).2 (by simp[h])
   have h2:({z,w}:Finset _)⊆B∩C:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hzB,hzC⟩;exact⟨hwB,hwC⟩
   have hc:=(Finset.card_le_card h2).trans (hlinKR B (Finset.mem_union_left _ hBK) C (Finset.mem_union_left _ hCK) hBC)
   rw[Finset.card_pair hwz.symm]at hc;omega
  have hR0_hits:∀D∈R0,(D∩(A \ {x,y})).Nonempty∧(D∩(B \ {x,z})).Nonempty∧(D∩(C \ {y,z})).Nonempty:=fun D hD=> by
   obtain⟨hDR,hnx,hny,hnz⟩:=Finset.mem_filter.mp hD
   obtain⟨wa,hwa⟩:=hRmeet D hDR A hAK;obtain⟨wb,hwb⟩:=hRmeet D hDR B hBK;obtain⟨wc,hwc⟩:=hRmeet D hDR C hCK
   refine⟨⟨wa,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwa).1,Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwa).2,by simp only[Finset.mem_insert,Finset.mem_singleton,not_or];exact⟨fun h=> hnx (h▸(Finset.mem_inter.mp hwa).1),fun h=> hny (h▸(Finset.mem_inter.mp hwa).1)⟩⟩⟩⟩,
    ⟨wb,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwb).1,Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwb).2,by simp only[Finset.mem_insert,Finset.mem_singleton,not_or];exact⟨fun h=> hnx (h▸(Finset.mem_inter.mp hwb).1),fun h=> hnz (h▸(Finset.mem_inter.mp hwb).1)⟩⟩⟩⟩,
    ⟨wc,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwc).1,Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwc).2,by simp only[Finset.mem_insert,Finset.mem_singleton,not_or];exact⟨fun h=> hny (h▸(Finset.mem_inter.mp hwc).1),fun h=> hnz (h▸(Finset.mem_inter.mp hwc).1)⟩⟩⟩⟩⟩
  have hA_rem:(A \ {x,y}).card=A.card -2:=by
   have hsub:({x,y}:Finset _)⊆A:=fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hxA;exact hyA
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hxy]
  have hB_rem:(B \ {x,z}).card=B.card -2:=by
   have hsub:({x,z}:Finset _)⊆B:=fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hxB;exact hzB
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hxz]
  have hC_rem:(C \ {y,z}).card=C.card -2:=by
   have hsub:({y,z}:Finset _)⊆C:=fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hyC;exact hzC
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hyz]
  have hR0_le1:R0.card≤ 1:=by
   have h12:=card_blocks_hitting_two_disj (fun a ha b hb=> hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj_AB (fun D hD=> (hR0_hits D hD).1) (fun D hD=> (hR0_hits D hD).2.1)
   have h13:=card_blocks_hitting_two_disj (fun a ha b hb=> hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj_AC (fun D hD=> (hR0_hits D hD).1) (fun D hD=> (hR0_hits D hD).2.2)
   have h23:=card_blocks_hitting_two_disj (fun a ha b hb=> hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj_BC (fun D hD=> (hR0_hits D hD).2.1) (fun D hD=> (hR0_hits D hD).2.2)
   rw[hA_rem,hB_rem]at h12;rw[hA_rem,hC_rem]at h13;rw[hB_rem,hC_rem]at h23;dsimp only[R0]at*
   rcases hsz34 A (Finset.mem_union_left _ hAK) with hA3 | hA4<;> rcases hsz34 B (Finset.mem_union_left _ hBK) with hB3 | hB4<;> rcases hsz34 C (Finset.mem_union_left _ hCK) with hC3|hC4
   ·simpa[hA3,hB3] using h12
   ·simpa[hA3,hB3] using h12
   ·simpa[hA3,hC3] using h13
   ·exfalso;have h2:=Finset.card_le_card (show({B,C}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK,hB4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK,hC4⟩);rw[Finset.card_pair hBC]at h2;omega
   ·simpa[hB3,hC3] using h23
   ·exfalso;have h2:=Finset.card_le_card (show({A,C}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK,hA4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK,hC4⟩);rw[Finset.card_pair hAC]at h2;omega
   ·exfalso;have h2:=Finset.card_le_card (show({A,B}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK,hA4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK,hB4⟩);rw[Finset.card_pair hAB]at h2;omega
   ·exfalso;have h2:=Finset.card_le_card (show({A,B}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK,hA4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK,hB4⟩);rw[Finset.card_pair hAB]at h2;omega
  have hsumABC:A.card+B.card+C.card≤ 10:=by
   rcases hsz34 A (Finset.mem_union_left _ hAK) with hA3 | hA4<;> rcases hsz34 B (Finset.mem_union_left _ hBK) with hB3 | hB4<;> rcases hsz34 C (Finset.mem_union_left _ hCK) with hC3|hC4
   ·omega
   ·omega
   ·omega
   ·exfalso;have h2:=Finset.card_le_card (show({B,C}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK,hB4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK,hC4⟩);rw[Finset.card_pair hBC]at h2;omega
   ·omega
   ·exfalso;have h2:=Finset.card_le_card (show({A,C}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK,hA4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK,hC4⟩);rw[Finset.card_pair hAC]at h2;omega
   ·exfalso;have h2:=Finset.card_le_card (show({A,B}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK,hA4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK,hB4⟩);rw[Finset.card_pair hAB]at h2;omega
   ·exfalso;have h2:=Finset.card_le_card (show({A,B}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK,hA4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK,hB4⟩);rw[Finset.card_pair hAB]at h2;omega
  have hRle5:R.card≤ 5:=by
   have hc:=(Finset.card_le_card hRsub_u).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
   have hA3:3≤ A.card:=(Finset.mem_filter.mp (hKsub hAK)).2
   have hB3:3≤ B.card:=(Finset.mem_filter.mp (hKsub hBK)).2
   have hC3:3≤ C.card:=(Finset.mem_filter.mp (hKsub hCK)).2
   omega
  exact⟨by omega,fun h6=> by omega,fun _=> hRle5⟩
private lemma K4_join_bound(L:Finset (Finset (Fin 13)))
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hW12:(Wset L).card=12)
  (K R:Finset (Finset (Fin 13))) (hKsub:K⊆L3 L) (hRsub:R⊆L3 L) (hKR:Disjoint K R)
  (hK4:K.card=4) (hKclq:∀A∈K,∀B∈K,A≠B → (A∩B).Nonempty)
  (hRmeet:∀C∈R,∀A∈K,(C∩A).Nonempty)
  (hsz34:∀B∈K∪R,B.card=3∨B.card=4)
  (h4le1:((K∪R).filter fun B=> B.card=4).card≤ 1):
  R.card≤ 4:=by
 have hlinKR:∀a∈K∪R,∀b∈K∪R,a≠b → (a∩b).card≤ 1:=fun a ha b hb=>
  hlin a (Finset.mem_filter.mp (Finset.union_subset hKsub hRsub ha)).1 b (Finset.mem_filter.mp (Finset.union_subset hKsub hRsub hb)).1
 have hlinR:∀a∈R,∀b∈R,a≠b → (a∩b).card≤ 1:=fun a ha b hb=>
  hlinKR a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb)
 by_cases h4star:∃v0:Fin 13,(K.filter fun A=> v0∈A).card=4
 ·obtain⟨v0,hv0⟩:=h4star
  have hv0_all:∀A∈K,v0∈A:=fun A hA=> by
   have heq:K.filter (fun A=> v0∈A)=K:=Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
   rw[← heq]at hA;exact(Finset.mem_filter.mp hA).2
  set Rx:=R.filter fun D=> v0∈D
  set Rnx:=R.filter fun D=> v0∉D
  have hRx1:Rx.card≤ 1:=by
   have hsub:K∪Rx⊆(L3 L).filter fun D=> v0∈D:=fun D hD=> by
    rcases Finset.mem_union.mp hD with h|h
    ·exact Finset.mem_filter.mpr ⟨hKsub h,hv0_all D h⟩
    ·exact Finset.mem_filter.mpr ⟨hRsub (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
   have hc:=(Finset.card_le_card hsub).trans (deg_L3_le_five_of_W12 L hlin hW12 v0)
   rw[Finset.card_union_of_disjoint (hKR.mono_right (Finset.filter_subset _ _)),hK4]at hc;dsimp only[Rx]at*;omega
  have hRnx1:Rnx.card≤ 1:=by
   have hsub:Rnx⊆(K∪R).filter fun D=> D.card=4:=fun D hD=> by
    have hDR:=(Finset.mem_filter.mp hD).1;have hnv0:=(Finset.mem_filter.mp hD).2
    have hge4:4≤ D.card:=by
     have h:=block_card_ge_of_hits_star (K:=insert D K)
      (fun a ha b hb=> hlinKR a (by simp at ha;rcases ha with rfl|h;exact Finset.mem_union_right _ hDR;exact Finset.mem_union_left _ h)
       b (by simp at hb;rcases hb with rfl|h;exact Finset.mem_union_right _ hDR;exact Finset.mem_union_left _ h))
      (Finset.mem_insert_self D K) hnv0
      (fun A hA hvA=> by
       simp at hA;rcases hA with rfl|hA
       ·exact(hnv0 hvA).elim
       ·exact(hRmeet D hDR A hA).imp fun z hz=> Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2,(Finset.mem_inter.mp hz).1⟩)
     have hfeq:(insert D K).filter (fun A=> v0∈A)=K.filter (fun A=> v0∈A):=by
      ext A;simp only[Finset.mem_filter,Finset.mem_insert];constructor
      ·rintro⟨rfl | hA,hvA⟩;exact(hnv0 hvA).elim;exact⟨hA,hvA⟩
      ·rintro⟨hA,hvA⟩;exact⟨Or.inr hA,hvA⟩
     rw[hfeq,hv0]at h;exact h
    rcases hsz34 D (Finset.mem_union_right _ hDR) with h3|h4
    ·omega
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hDR,h4⟩
   exact(Finset.card_le_card hsub).trans h4le1
  have hsum:=Finset.card_filter_add_card_filter_not (s:=R) (p:=fun D=> v0∈D)
  dsimp only[Rx,Rnx]at*;omega
 ·
  by_cases h3star:∃v0:Fin 13,(K.filter fun A=> v0∈A).card=3
  ·obtain⟨v0,hv0⟩:=h3star
   set Star:=K.filter fun A=> v0∈A
   have hStar_sub:Star⊆K:=Finset.filter_subset _ _
   have hrem1:(K \ Star).card=1:=by
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hStar_sub,hK4,hv0]
   obtain⟨A0,hA0eq⟩:=Finset.card_eq_one.mp hrem1
   have hA0_mem:A0∈K \ Star:=hA0eq▸Finset.mem_singleton_self A0
   have hA0K:A0∈K:=(Finset.mem_sdiff.mp hA0_mem).1
   have hv0_A0:v0∉A0:=fun hm=> (Finset.mem_sdiff.mp hA0_mem).2 (Finset.mem_filter.mpr ⟨hA0K,hm⟩)
   obtain⟨S1,S2,S3,h12,h13,h23,hSeq⟩:=Finset.card_eq_three.mp hv0
   have hS1:S1∈Star:=(hSeq▸by simp);have hS2:S2∈Star:=(hSeq▸by simp);have hS3:S3∈Star:=hSeq▸by simp
   have hS1K:=hStar_sub hS1;have hS2K:=hStar_sub hS2;have hS3K:=hStar_sub hS3
   have hv01:=(Finset.mem_filter.mp hS1).2;have hv02:=(Finset.mem_filter.mp hS2).2;have hv03:=(Finset.mem_filter.mp hS3).2
   have hA0ne:A0≠S1∧A0≠S2∧A0≠S3:=⟨fun h=> hv0_A0 (h▸hv01),fun h=> hv0_A0 (h▸hv02),fun h=> hv0_A0 (h▸hv03)⟩
   obtain⟨x1,hx1⟩:=hKclq A0 hA0K S1 hS1K hA0ne.1
   obtain⟨x2,hx2⟩:=hKclq A0 hA0K S2 hS2K hA0ne.2.1
   obtain⟨x3,hx3⟩:=hKclq A0 hA0K S3 hS3K hA0ne.2.2
   have hx1A:=(Finset.mem_inter.mp hx1).1;have hx1S:=(Finset.mem_inter.mp hx1).2
   have hx2A:=(Finset.mem_inter.mp hx2).1;have hx2S:=(Finset.mem_inter.mp hx2).2
   have hx3A:=(Finset.mem_inter.mp hx3).1;have hx3S:=(Finset.mem_inter.mp hx3).2
   have hxv:x1≠v0∧x2≠v0∧x3≠v0:=⟨fun h=> hv0_A0 (h▸hx1A),fun h=> hv0_A0 (h▸hx2A),fun h=> hv0_A0 (h▸hx3A)⟩
   have hdisjS:∀U∈Star,∀V∈Star,U≠V → Disjoint (U.erase v0) (V.erase v0):=fun U hU V hV hne=> by
    rw[Finset.disjoint_left];intro z hz1 hz2
    have hzv:=Finset.ne_of_mem_erase hz1
    have h2:({v0,z}:Finset _)⊆U∩V:=fun w hw=> by
     rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨(Finset.mem_filter.mp hU).2,(Finset.mem_filter.mp hV).2⟩
     exact⟨Finset.mem_of_mem_erase hz1,Finset.mem_of_mem_erase hz2⟩
    have hc:=(Finset.card_le_card h2).trans (hlinKR U (Finset.mem_union_left _ (hStar_sub hU)) V (Finset.mem_union_left _ (hStar_sub hV)) hne)
    rw[Finset.card_pair hzv.symm]at hc;omega
   have hx12:x1≠x2:=fun h=> Finset.disjoint_left.mp (hdisjS S1 hS1 S2 hS2 h12) (Finset.mem_erase.mpr ⟨hxv.1,hx1S⟩) (h▸Finset.mem_erase.mpr ⟨hxv.2.1,hx2S⟩)
   have hx13:x1≠x3:=fun h=> Finset.disjoint_left.mp (hdisjS S1 hS1 S3 hS3 h13) (Finset.mem_erase.mpr ⟨hxv.1,hx1S⟩) (h▸Finset.mem_erase.mpr ⟨hxv.2.2,hx3S⟩)
   have hx23:x2≠x3:=fun h=> Finset.disjoint_left.mp (hdisjS S2 hS2 S3 hS3 h23) (Finset.mem_erase.mpr ⟨hxv.2.1,hx2S⟩) (h▸Finset.mem_erase.mpr ⟨hxv.2.2,hx3S⟩)
   set Rx:=R.filter fun D=> v0∈D
   set Rnx:=R.filter fun D=> v0∉D
   have hRx_le:Rx.card≤ A0.card -3:=by
    have h:=card_blocks_thru_hitting (fun a ha b hb=> hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
     (x:=v0) (Y:=A0 \ {x1,x2,x3}) (by simp[hv0_A0]) (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> by
      have hDR:=(Finset.mem_filter.mp hD).1;have hv0D:=(Finset.mem_filter.mp hD).2
      obtain⟨w,hw⟩:=hRmeet D hDR A0 hA0K
      have hwD:=(Finset.mem_inter.mp hw).1;have hwA:=(Finset.mem_inter.mp hw).2
      have hnotx:∀(S:Finset (Fin 13)) (hS:S∈Star) (xi:Fin 13),xi∈S → xi≠v0 → w≠xi:=fun S hS xi hxiS hne hweq=> by
       subst hweq
       have hDS:D≠S:=fun h=> Finset.disjoint_left.mp hKR (hStar_sub hS) (h▸hDR)
       have h2:({v0,w}:Finset _)⊆D∩S:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hv0D,(Finset.mem_filter.mp hS).2⟩;exact⟨hwD,hxiS⟩
       have hc:=(Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) S (Finset.mem_union_left _ (hStar_sub hS)) hDS)
       rw[Finset.card_pair hne.symm]at hc;omega
      exact⟨w,Finset.mem_inter.mpr ⟨hwD,Finset.mem_sdiff.mpr ⟨hwA,by simp[hnotx S1 hS1 x1 hx1S hxv.1,hnotx S2 hS2 x2 hx2S hxv.2.1,hnotx S3 hS3 x3 hx3S hxv.2.2]⟩⟩⟩)
    have hsub:({x1,x2,x3}:Finset _)⊆A0:=fun w hw=> by simp at hw;rcases hw with rfl|rfl|rfl<;> assumption
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_insert_of_notMem (by simp[hx12,hx13]),Finset.card_pair hx23]at h;exact h
   set U1:=(S1.erase v0).erase x1
   set U2:=(S2.erase v0).erase x2
   set U3:=(S3.erase v0).erase x3
   have hU_card:U1.card=S1.card -2∧U2.card=S2.card -2∧U3.card=S3.card -2:=by
    refine⟨?_,?_,?_⟩
    ·rw[Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv.1,hx1S⟩),Finset.card_erase_of_mem hv01];omega
    ·rw[Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv.2.1,hx2S⟩),Finset.card_erase_of_mem hv02];omega
    ·rw[Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv.2.2,hx3S⟩),Finset.card_erase_of_mem hv03];omega
   have hRnx_pair:∀D∈Rnx,((D∩U1).Nonempty∧(D∩U2).Nonempty)∨((D∩U1).Nonempty∧(D∩U3).Nonempty)∨((D∩U2).Nonempty∧(D∩U3).Nonempty):=fun D hD=> by
    have hDR:=(Finset.mem_filter.mp hD).1;have hnv0:=(Finset.mem_filter.mp hD).2
    have hDA0:D≠A0:=fun h=> Finset.disjoint_left.mp hKR hA0K (h▸hDR)
    have hnot2:∀(xi xj:Fin 13),xi∈A0 → xj∈A0 → xi≠xj →¬(xi∈D∧xj∈D):=fun xi xj hia hja hij ⟨hid,hjd⟩=> by
     have h2:({xi,xj}:Finset _)⊆D∩A0:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hid,hia⟩;exact⟨hjd,hja⟩
     have hc:=(Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) A0 (Finset.mem_union_left _ hA0K) hDA0)
     rw[Finset.card_pair hij]at hc;omega
    have hhit_U:∀(S:Finset (Fin 13)) (hSK:S∈K) (xi:Fin 13),xi∉D → (D∩((S.erase v0).erase xi)).Nonempty:=fun S hSK xi hxiD=> by
     obtain⟨w,hw⟩:=hRmeet D hDR S hSK
     exact⟨w,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
      Finset.mem_erase.mpr ⟨fun h=> hxiD (h▸(Finset.mem_inter.mp hw).1),
       Finset.mem_erase.mpr ⟨fun h=> hnv0 (h▸(Finset.mem_inter.mp hw).1),(Finset.mem_inter.mp hw).2⟩⟩⟩⟩
    by_cases h1:x1∈D
    ·have h2:x2∉D:=fun hm=> hnot2 x1 x2 hx1A hx2A hx12 ⟨h1,hm⟩
     have h3:x3∉D:=fun hm=> hnot2 x1 x3 hx1A hx3A hx13 ⟨h1,hm⟩
     exact Or.inr (Or.inr ⟨hhit_U S2 hS2K x2 h2,hhit_U S3 hS3K x3 h3⟩)
    ·by_cases h2:x2∈D
     ·have h3:x3∉D:=fun hm=> hnot2 x2 x3 hx2A hx3A hx23 ⟨h2,hm⟩
      exact Or.inr (Or.inl ⟨hhit_U S1 hS1K x1 h1,hhit_U S3 hS3K x3 h3⟩)
     ·exact Or.inl ⟨hhit_U S1 hS1K x1 h1,hhit_U S2 hS2K x2 h2⟩
   set R12:=Rnx.filter fun D=> (D∩U1).Nonempty∧(D∩U2).Nonempty
   set R13:=Rnx.filter fun D=> (D∩U1).Nonempty∧(D∩U3).Nonempty
   set R23:=Rnx.filter fun D=> (D∩U2).Nonempty∧(D∩U3).Nonempty
   have hRnx_sub:Rnx⊆R12∪R13∪R23:=fun D hD=> by
    rcases hRnx_pair D hD with h|h|h
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD,h⟩))
    ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD,h⟩))
    ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD,h⟩)
   have h12_le:R12.card≤ U1.card*U2.card:=card_blocks_hitting_two_disj
    (fun a ha b hb=> hlinR a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
    ((hdisjS S1 hS1 S2 hS2 h12).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    (fun D hD=> (Finset.mem_filter.mp hD).2.1) (fun D hD=> (Finset.mem_filter.mp hD).2.2)
   have h13_le:R13.card≤ U1.card*U3.card:=card_blocks_hitting_two_disj
    (fun a ha b hb=> hlinR a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
    ((hdisjS S1 hS1 S3 hS3 h13).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    (fun D hD=> (Finset.mem_filter.mp hD).2.1) (fun D hD=> (Finset.mem_filter.mp hD).2.2)
   have h23_le:R23.card≤ U2.card*U3.card:=card_blocks_hitting_two_disj
    (fun a ha b hb=> hlinR a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
    ((hdisjS S2 hS2 S3 hS3 h23).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    (fun D hD=> (Finset.mem_filter.mp hD).2.1) (fun D hD=> (Finset.mem_filter.mp hD).2.2)
   have hRnx_le:Rnx.card≤ U1.card*U2.card+U1.card*U3.card+U2.card*U3.card:=
    (Finset.card_le_card hRnx_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _ |>.trans (Nat.add_le_add h12_le h13_le)) h23_le))
   have hsumR:=Finset.card_filter_add_card_filter_not (s:=R) (p:=fun D=> v0∈D)
   change Rx.card+Rnx.card=R.card at hsumR
   rcases hsz34 A0 (Finset.mem_union_left _ hA0K) with hA03|hA04
   ·
    have hRx0:Rx.card=0:=by omega
    have hA0eq3:A0={x1,x2,x3}:=(Finset.eq_of_subset_of_card_le (fun w hw=> by
     simp at hw;rcases hw with rfl|rfl|rfl<;> assumption)
     (by rw[hA03,Finset.card_insert_of_notMem (by simp[hx12,hx13]),Finset.card_pair hx23])).symm
    set Dx1:=Rnx.filter fun D=> x1∈D
    set Dx2:=Rnx.filter fun D=> x2∈D
    set Dx3:=Rnx.filter fun D=> x3∈D
    have hRnx_u3:Rnx⊆Dx1∪Dx2∪Dx3:=fun D hD=> by
     obtain⟨w,hw⟩:=hRmeet D (Finset.mem_filter.mp hD).1 A0 hA0K
     have hwA:=(Finset.mem_inter.mp hw).2;rw[hA0eq3]at hwA;simp at hwA
     rcases hwA with rfl|rfl|rfl
     ·exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD,(Finset.mem_inter.mp hw).1⟩))
     ·exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD,(Finset.mem_inter.mp hw).1⟩))
     ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD,(Finset.mem_inter.mp hw).1⟩)
    have hnot_x:∀(i j:Fin 13) (S:Finset (Fin 13)),i∈A0 → j∈A0 → i≠j → j∈S → S∈K →
      ∀D∈Rnx,i∈D → (D∩((S.erase v0).erase j)).Nonempty:=fun i j S hia hja hij hjS hSK D hD hiD=> by
     have hDR:=(Finset.mem_filter.mp hD).1;have hnv0:=(Finset.mem_filter.mp hD).2
     have hDA0:D≠A0:=fun h=> Finset.disjoint_left.mp hKR hA0K (h▸hDR)
     have hnj:j∉D:=fun hjD=> by
      have h2:({i,j}:Finset _)⊆D∩A0:=fun w hw=> by rw[Finset.mem_inter];simp at hw;rcases hw with rfl|rfl;exact⟨hiD,hia⟩;exact⟨hjD,hja⟩
      have hc:=(Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) A0 (Finset.mem_union_left _ hA0K) hDA0)
      rw[Finset.card_pair hij]at hc;omega
     obtain⟨w,hw⟩:=hRmeet D hDR S hSK
     exact⟨w,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
      Finset.mem_erase.mpr ⟨fun h=> hnj (h▸(Finset.mem_inter.mp hw).1),
       Finset.mem_erase.mpr ⟨fun h=> hnv0 (h▸(Finset.mem_inter.mp hw).1),(Finset.mem_inter.mp hw).2⟩⟩⟩⟩
    have hlinDx:∀(S:Finset (Finset (Fin 13))),S⊆Rnx →∀a∈S,∀b∈S,a≠b → (a∩b).card≤ 1:=
     fun S hS a ha b hb=> hlinR a (Finset.mem_filter.mp (hS ha)).1 b (Finset.mem_filter.mp (hS hb)).1
    have hDx1_le:Dx1.card≤ min U2.card U3.card:=Nat.le_min.mpr
     ⟨card_blocks_thru_hitting (hlinDx Dx1 (Finset.filter_subset _ _))
       (fun h=> Finset.disjoint_left.mp (hdisjS S1 hS1 S2 hS2 h12) (Finset.mem_erase.mpr ⟨hxv.1,hx1S⟩) (Finset.mem_of_mem_erase h))
       (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> hnot_x x1 x2 S2 hx1A hx2A hx12 hx2S hS2K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2),
      card_blocks_thru_hitting (hlinDx Dx1 (Finset.filter_subset _ _))
       (fun h=> Finset.disjoint_left.mp (hdisjS S1 hS1 S3 hS3 h13) (Finset.mem_erase.mpr ⟨hxv.1,hx1S⟩) (Finset.mem_of_mem_erase h))
       (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> hnot_x x1 x3 S3 hx1A hx3A hx13 hx3S hS3K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2)⟩
    have hDx2_le:Dx2.card≤ min U1.card U3.card:=Nat.le_min.mpr
     ⟨card_blocks_thru_hitting (hlinDx Dx2 (Finset.filter_subset _ _))
       (fun h=> Finset.disjoint_left.mp (hdisjS S2 hS2 S1 hS1 h12.symm) (Finset.mem_erase.mpr ⟨hxv.2.1,hx2S⟩) (Finset.mem_of_mem_erase h))
       (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> hnot_x x2 x1 S1 hx2A hx1A hx12.symm hx1S hS1K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2),
      card_blocks_thru_hitting (hlinDx Dx2 (Finset.filter_subset _ _))
       (fun h=> Finset.disjoint_left.mp (hdisjS S2 hS2 S3 hS3 h23) (Finset.mem_erase.mpr ⟨hxv.2.1,hx2S⟩) (Finset.mem_of_mem_erase h))
       (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> hnot_x x2 x3 S3 hx2A hx3A hx23 hx3S hS3K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2)⟩
    have hDx3_le:Dx3.card≤ min U1.card U2.card:=Nat.le_min.mpr
     ⟨card_blocks_thru_hitting (hlinDx Dx3 (Finset.filter_subset _ _))
       (fun h=> Finset.disjoint_left.mp (hdisjS S3 hS3 S1 hS1 h13.symm) (Finset.mem_erase.mpr ⟨hxv.2.2,hx3S⟩) (Finset.mem_of_mem_erase h))
       (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> hnot_x x3 x1 S1 hx3A hx1A hx13.symm hx1S hS1K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2),
      card_blocks_thru_hitting (hlinDx Dx3 (Finset.filter_subset _ _))
       (fun h=> Finset.disjoint_left.mp (hdisjS S3 hS3 S2 hS2 h23.symm) (Finset.mem_erase.mpr ⟨hxv.2.2,hx3S⟩) (Finset.mem_of_mem_erase h))
       (fun D hD=> (Finset.mem_filter.mp hD).2) (fun D hD=> hnot_x x3 x2 S2 hx3A hx2A hx23.symm hx2S hS2K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2)⟩
    have hS_sum:S1.card+S2.card+S3.card≤ 10:=by
     rcases hsz34 S1 (Finset.mem_union_left _ hS1K) with a1 | a1<;> rcases hsz34 S2 (Finset.mem_union_left _ hS2K) with a2 | a2<;> rcases hsz34 S3 (Finset.mem_union_left _ hS3K) with a3|a3
     ·omega
     ·omega
     ·omega
     ·exfalso;have h2:=Finset.card_le_card (show({S2,S3}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS2K,a2⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS3K,a3⟩);rw[Finset.card_pair h23]at h2;omega
     ·omega
     ·exfalso;have h2:=Finset.card_le_card (show({S1,S3}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS1K,a1⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS3K,a3⟩);rw[Finset.card_pair h13]at h2;omega
     ·exfalso;have h2:=Finset.card_le_card (show({S1,S2}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS1K,a1⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS2K,a2⟩);rw[Finset.card_pair h12]at h2;omega
     ·exfalso;have h2:=Finset.card_le_card (show({S1,S2}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS1K,a1⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS2K,a2⟩);rw[Finset.card_pair h12]at h2;omega
    have hRnx3:Rnx.card≤ 3:=by
     have hc:=(Finset.card_le_card hRnx_u3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
     omega
    omega
   ·
    have hS3all:S1.card=3∧S2.card=3∧S3.card=3:=by
     have hnot4:∀S∈Star,S.card=3:=fun S hS=> by
      rcases hsz34 S (Finset.mem_union_left _ (hStar_sub hS)) with h3|h4
      ·exact h3
      ·exfalso
       have hSA:S≠A0:=fun h=> hv0_A0 (h▸(Finset.mem_filter.mp hS).2)
       have h2:=Finset.card_le_card (show({S,A0}:Finset _)⊆(K∪R).filter fun X=> X.card=4 from fun X hX=> by
        simp at hX;rcases hX with rfl|rfl;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (hStar_sub hS),h4⟩;exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hA0K,hA04⟩)
       rw[Finset.card_pair hSA]at h2;omega
     exact⟨hnot4 S1 hS1,hnot4 S2 hS2,hnot4 S3 hS3⟩
    rw[hU_card.1,hU_card.2.1,hU_card.2.2,hS3all.1,hS3all.2.1,hS3all.2.2]at hRnx_le
    omega
  ·
   obtain⟨D0,hD0K⟩:=Finset.card_pos.mp (by omega:0< K.card)
   set K':=K.erase D0
   set R':=insert D0 R
   have hK'3:K'.card=3:=by rw[Finset.card_erase_of_mem hD0K,hK4]
   have hKR':Disjoint K' R':=by
    rw[Finset.disjoint_left];intro X hX hX'
    rcases Finset.mem_insert.mp hX' with rfl|hXR
    ·exact Finset.ne_of_mem_erase hX rfl
    ·exact Finset.disjoint_left.mp hKR (Finset.mem_of_mem_erase hX) hXR
   have hu_eq:K'∪R'=K∪R:=by
    ext X;simp only[K',R',Finset.mem_union,Finset.mem_erase,Finset.mem_insert]
    constructor
    ·rintro (⟨_,h⟩ | rfl | h);exact Or.inl h;exact Or.inl hD0K;exact Or.inr h
    ·rintro (h | h)
     ·by_cases hX:X=D0;exact Or.inr (Or.inl hX);exact Or.inl ⟨hX,h⟩
     ·exact Or.inr (Or.inr h)
   have hK'nonstar:¬∃v0:Fin 13,(K'.filter fun A=> v0∈A).card=3:=fun⟨v0,hv0⟩=> by
    have hle:(K'.filter fun A=> v0∈A).card≤ (K.filter fun A=> v0∈A).card:=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have hle4:(K.filter fun A=> v0∈A).card≤ 4:=(Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
    have hne3:(K.filter fun A=> v0∈A).card≠3:=fun h=> h3star ⟨v0,h⟩
    have hne4:(K.filter fun A=> v0∈A).card≠4:=fun h=> h4star ⟨v0,h⟩
    omega
   have hD0notR:D0∉R:=fun h=> Finset.disjoint_left.mp hKR hD0K h
   have h5:=(K3_join_bound L hlin hW12 K' R' ((Finset.erase_subset _ _).trans hKsub)
    (Finset.insert_subset (hKsub hD0K) hRsub) hKR' hK'3
    (fun A hA B hB=> hKclq A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB))
    (fun C hC A hA=> by
     rcases Finset.mem_insert.mp hC with hCD|hCR
     ·rw[hCD];exact hKclq D0 hD0K A (Finset.mem_of_mem_erase hA) (Finset.ne_of_mem_erase hA).symm
     ·exact hRmeet C hCR A (Finset.mem_of_mem_erase hA))
    (hu_eq.symm▸hsz34) (hu_eq.symm▸h4le1)).2.2 hK'nonstar
   rw[Finset.card_insert_of_notMem hD0notR]at h5;omega
private lemma subset_Wset_of_mem_L3(L:Finset (Finset (Fin 13))) {B:Finset (Fin 13)} (hB:B∈L3 L):
  B⊆Wset L:=fun _ hv=> Finset.mem_biUnion.mpr ⟨B,hB,hv⟩
private lemma no_K5_join_3K1(L:Finset (Finset (Fin 13)))
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hW12:(Wset L).card=12)
  (K T:Finset (Finset (Fin 13))) (hKsub:K⊆L3 L) (hTsub:T⊆L3 L) (hKT:Disjoint K T)
  (hK5:K.card=5) (hT3:T.card=3)
  (hKclq:∀A∈K,∀B∈K,A≠B → (A∩B).Nonempty)
  (hTdisj:∀X∈T,∀Y∈T,X≠Y → Disjoint X Y)
  (hmeet:∀A∈K,∀X∈T,(A∩X).Nonempty)
  (hsz34:∀B∈K∪T,B.card=3∨B.card=4)
  (h4le1:((K∪T).filter fun B=> B.card=4).card≤ 1):False:=by
 have hlinKT:∀a∈K∪T,∀b∈K∪T,a≠b → (a∩b).card≤ 1:=fun a ha b hb=>
  hlin a (Finset.mem_filter.mp (Finset.union_subset hKsub hTsub ha)).1 b (Finset.mem_filter.mp (Finset.union_subset hKsub hTsub hb)).1
 obtain⟨T1,T2,T3,h12,h13,h23,hTeq⟩:=Finset.card_eq_three.mp hT3
 have hT1:T1∈T:=hTeq▸by simp
 have hT2:T2∈T:=hTeq▸by simp
 have hT3':T3∈T:=hTeq▸by simp
 set U:=T.biUnion id
 have hAU_ge3:∀A∈K,3≤ (A∩U).card:=fun A hAK=> by
  obtain⟨x1,hx1⟩:=hmeet A hAK T1 hT1;obtain⟨x2,hx2⟩:=hmeet A hAK T2 hT2;obtain⟨x3,hx3⟩:=hmeet A hAK T3 hT3'
  have h12':x1≠x2:=fun h=> Finset.disjoint_left.mp (hTdisj T1 hT1 T2 hT2 h12) (Finset.mem_inter.mp hx1).2 (h▸(Finset.mem_inter.mp hx2).2)
  have h13':x1≠x3:=fun h=> Finset.disjoint_left.mp (hTdisj T1 hT1 T3 hT3' h13) (Finset.mem_inter.mp hx1).2 (h▸(Finset.mem_inter.mp hx3).2)
  have h23':x2≠x3:=fun h=> Finset.disjoint_left.mp (hTdisj T2 hT2 T3 hT3' h23) (Finset.mem_inter.mp hx2).2 (h▸(Finset.mem_inter.mp hx3).2)
  have hsub:({x1,x2,x3}:Finset _)⊆A∩U:=fun w hw=> by
   simp at hw;rcases hw with rfl|rfl|rfl
   ·exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1,Finset.mem_biUnion.mpr ⟨T1,hT1,(Finset.mem_inter.mp hx1).2⟩⟩
   ·exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx2).1,Finset.mem_biUnion.mpr ⟨T2,hT2,(Finset.mem_inter.mp hx2).2⟩⟩
   ·exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx3).1,Finset.mem_biUnion.mpr ⟨T3,hT3',(Finset.mem_inter.mp hx3).2⟩⟩
  have hc:=Finset.card_le_card hsub
  rw[Finset.card_insert_of_notMem (by simp[h12',h13']),Finset.card_pair h23']at hc;exact hc
 have hmeetU:∀A∈K,∀B∈K,A≠B → (A∩B∩U).Nonempty:=fun A hA B hB hne=> by
  obtain⟨z,hz⟩:=hKclq A hA B hB hne
  have hzA:=(Finset.mem_inter.mp hz).1;have hzB:=(Finset.mem_inter.mp hz).2
  by_cases hzU:z∈U
  ·exact⟨z,Finset.mem_inter.mpr ⟨hz,hzU⟩⟩
  ·exfalso
   have hA4:A.card=4:=by
    have hsub:insert z (A∩U)⊆A:=Finset.insert_subset hzA Finset.inter_subset_left
    have hnot:z∉A∩U:=fun h=> hzU (Finset.mem_inter.mp h).2
    have hc:=Finset.card_le_card hsub;rw[Finset.card_insert_of_notMem hnot]at hc
    have:=hAU_ge3 A hA;rcases hsz34 A (Finset.mem_union_left _ hA) with h3|h4<;> omega
   have hB4:B.card=4:=by
    have hsub:insert z (B∩U)⊆B:=Finset.insert_subset hzB Finset.inter_subset_left
    have hnot:z∉B∩U:=fun h=> hzU (Finset.mem_inter.mp h).2
    have hc:=Finset.card_le_card hsub;rw[Finset.card_insert_of_notMem hnot]at hc
    have:=hAU_ge3 B hB;rcases hsz34 B (Finset.mem_union_left _ hB) with h3|h4<;> omega
   have h2:=Finset.card_le_card (show({A,B}:Finset _)⊆(K∪T).filter fun X=> X.card=4 from fun X hX=> by
    simp at hX;rcases hX with rfl|rfl
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hA,hA4⟩
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hB,hB4⟩)
   rw[Finset.card_pair hne]at h2;omega
 let dK (v:Fin 13):ℕ:=(K.filter fun A=> v∈A).card
 have hdK_le2:∀v∈U,dK v≤ 2:=fun v hvU=> by
  by_contra hgt
  have hge3:3≤ dK v:=by omega
  obtain⟨X0,hX0T,hvX0⟩:=Finset.mem_biUnion.mp hvU
  have hremT:(T.erase X0).card=2:=by rw[Finset.card_erase_of_mem hX0T,hT3]
  obtain⟨X1,X2,hX12,hTeq'⟩:=Finset.card_eq_two.mp hremT
  have hX1e:X1∈T.erase X0:=by rw[hTeq'];simp
  have hX2e:X2∈T.erase X0:=by rw[hTeq'];simp
  have hX1T:X1∈T:=Finset.mem_of_mem_erase hX1e
  have hX2T:X2∈T:=Finset.mem_of_mem_erase hX2e
  have hX10:X1≠X0:=Finset.ne_of_mem_erase hX1e
  have hX20:X2≠X0:=Finset.ne_of_mem_erase hX2e
  have hv_notX1:v∉X1:=fun h=> Finset.disjoint_left.mp (hTdisj X0 hX0T X1 hX1T hX10.symm) hvX0 h
  have hv_notX2:v∉X2:=fun h=> Finset.disjoint_left.mp (hTdisj X0 hX0T X2 hX2T hX20.symm) hvX0 h
  have hdK3:dK v=3:=by
   by_contra hne3
   have hge4:4≤ dK v:=by omega
   have hX_ge4:∀X∈T,v∉X → X.card=4:=fun X hXT hvX=> by
    have h:=block_card_ge_of_hits_star (K:=insert X K)
     (fun a ha b hb=> hlinKT a (by simp at ha;rcases ha with rfl|h;exact Finset.mem_union_right _ hXT;exact Finset.mem_union_left _ h)
      b (by simp at hb;rcases hb with rfl|h;exact Finset.mem_union_right _ hXT;exact Finset.mem_union_left _ h))
     (Finset.mem_insert_self X K) hvX
     (fun A hA hvA=> by simp at hA;rcases hA with rfl|hA;exact(hvX hvA).elim;exact hmeet A hA X hXT)
    have hfeq:(insert X K).filter (fun A=> v∈A)=K.filter (fun A=> v∈A):=by
     ext A;simp only[Finset.mem_filter,Finset.mem_insert];constructor
     ·rintro⟨rfl | hA,hvA⟩;exact(hvX hvA).elim;exact⟨hA,hvA⟩
     ·rintro⟨hA,hvA⟩;exact⟨Or.inr hA,hvA⟩
    rw[hfeq]at h;change dK v≤ X.card at h;rcases hsz34 X (Finset.mem_union_right _ hXT) with h3|h4<;> omega
   have h2:=Finset.card_le_card (show({X1,X2}:Finset _)⊆(K∪T).filter fun X=> X.card=4 from fun X hX=> by
    simp at hX;rcases hX with hX|hX
    ·rw[hX];exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hX1T,hX_ge4 X1 hX1T hv_notX1⟩
    ·rw[hX];exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hX2T,hX_ge4 X2 hX2T hv_notX2⟩)
   rw[Finset.card_pair hX12]at h2;omega
  set Star:=K.filter fun A=> v∈A
  set Rest:=K \ Star
  have hStar_sub:Star⊆K:=Finset.filter_subset _ _
  have hRest2:Rest.card=2:=by rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hStar_sub,hK5];exact by change 5 -dK v=2;omega
  have hRest4:∀B∈Rest,B.card=4:=fun B hBR=> by
   have hBK:=(Finset.mem_sdiff.mp hBR).1
   have hvB:v∉B:=fun h=> (Finset.mem_sdiff.mp hBR).2 (Finset.mem_filter.mpr ⟨hBK,h⟩)
   obtain⟨w0,hw0⟩:=hmeet B hBK X0 hX0T
   have hw0B:=(Finset.mem_inter.mp hw0).1;have hw0X0:=(Finset.mem_inter.mp hw0).2
   have hw0v:w0≠v:=fun h=> hvB (h▸hw0B)
   have hw0_notS:∀S∈Star,w0∉S:=fun S hS hw0S=> by
    have hSX0:S≠X0:=fun h=> Finset.disjoint_left.mp hKT (hStar_sub hS) (h▸hX0T)
    have h2:({v,w0}:Finset _)⊆S∩X0:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨(Finset.mem_filter.mp hS).2,hvX0⟩;exact⟨hw0S,hw0X0⟩
    have hc:=(Finset.card_le_card h2).trans (hlinKT S (Finset.mem_union_left _ (hStar_sub hS)) X0 (Finset.mem_union_right _ hX0T) hSX0)
    rw[Finset.card_pair hw0v.symm]at hc;omega
   have h3:3≤ (B.erase w0).card:=by
    have hpick:∀S∈Star,∃z∈B.erase w0,z∈S:=fun S hS=> by
     obtain⟨z,hz⟩:=hKclq B hBK S (hStar_sub hS) (fun h=> hvB (h▸(Finset.mem_filter.mp hS).2))
     exact⟨z,Finset.mem_erase.mpr ⟨fun h=> hw0_notS S hS (h▸(Finset.mem_inter.mp hz).2),(Finset.mem_inter.mp hz).1⟩,(Finset.mem_inter.mp hz).2⟩
    let g:Finset (Fin 13) → Fin 13:=fun S=> if h:S∈Star then Classical.choose (hpick S h) else v
    have hc:Star.card≤ (B.erase w0).card:=Finset.card_le_card_of_injOn g (fun S hS=> by rw[Finset.mem_coe]at hS ⊢;dsimp only[g];rw[dif_pos hS];exact(Classical.choose_spec (hpick S hS)).1)
     (fun S1 h1 S2 h2 heq=> by
      rw[Finset.mem_coe]at h1 h2
      dsimp only[g]at heq;rw[dif_pos h1,dif_pos h2]at heq
      set z:=Classical.choose (hpick S1 h1)
      have hz1:=(Classical.choose_spec (hpick S1 h1)).2
      have hz2:=heq▸(Classical.choose_spec (hpick S2 h2)).2
      have hzB:=Finset.mem_of_mem_erase (Classical.choose_spec (hpick S1 h1)).1
      have hzv:z≠v:=fun h=> hvB (h▸hzB)
      by_contra hne
      have h2s:({v,z}:Finset _)⊆S1∩S2:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩;exact⟨hz1,hz2⟩
      have hc':=(Finset.card_le_card h2s).trans (hlinKT S1 (Finset.mem_union_left _ (hStar_sub h1)) S2 (Finset.mem_union_left _ (hStar_sub h2)) hne)
      rw[Finset.card_pair hzv.symm]at hc';omega)
    change dK v≤ (B.erase w0).card at hc;omega
   rw[Finset.card_erase_of_mem hw0B]at h3
   rcases hsz34 B (Finset.mem_union_left _ hBK) with h3'|h4<;> omega
  have hsub4:Rest⊆(K∪T).filter fun X=> X.card=4:=fun B hB=>
   Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hB).1,hRest4 B hB⟩
  have hc:=(Finset.card_le_card hsub4).trans h4le1;omega
 have hsum_dd:∑v∈U,dK v*(dK v -1)=20:=by
  have h4:∀A∈K,∑v∈A∩U,(dK v -1)=4:=fun A hAK=> by
   have hdj:((A∩U:Finset (Fin 13)):Set (Fin 13)).PairwiseDisjoint (fun v=> (K.erase A).filter fun B=> v∈B):=by
    intro v1 h1 v2 h2 hne
    rw[Finset.mem_coe]at h1 h2
    rw[Function.onFun,Finset.disjoint_left];intro B hB1 hB2
    have hBK:=Finset.mem_of_mem_erase (Finset.mem_filter.mp hB1).1
    have hBA:=Finset.ne_of_mem_erase (Finset.mem_filter.mp hB1).1
    have h2s:({v1,v2}:Finset _)⊆B∩A:=fun u hu=> by
     rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl
     ·exact⟨(Finset.mem_filter.mp hB1).2,(Finset.mem_inter.mp h1).1⟩
     ·exact⟨(Finset.mem_filter.mp hB2).2,(Finset.mem_inter.mp h2).1⟩
    have hc:=(Finset.card_le_card h2s).trans (hlinKT B (Finset.mem_union_left _ hBK) A (Finset.mem_union_left _ hAK) hBA)
    rw[Finset.card_pair hne]at hc;omega
   have hu:(A∩U).biUnion (fun v=> (K.erase A).filter fun B=> v∈B)=K.erase A:=by
    ext B;simp only[Finset.mem_biUnion,Finset.mem_filter]
    constructor
    ·rintro⟨_,_,hB,_⟩;exact hB
    ·intro hB
     obtain⟨z,hz⟩:=hmeetU B (Finset.mem_of_mem_erase hB) A hAK (Finset.ne_of_mem_erase hB)
     exact⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).2,(Finset.mem_inter.mp hz).2⟩,
      hB,(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1⟩
   have hc:=Finset.card_biUnion hdj
   rw[hu,Finset.card_erase_of_mem hAK,hK5]at hc
   rw[show(4:ℕ)=5 -1 from rfl,hc]
   refine Finset.sum_congr rfl fun v hv=> ?_
   have hfeq:(K.erase A).filter (fun B=> v∈B)=(K.filter fun B=> v∈B).erase A:=by
    ext B;simp only[Finset.mem_filter,Finset.mem_erase];tauto
   rw[hfeq,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hAK,(Finset.mem_inter.mp hv).1⟩)]
  calc∑v∈U,dK v*(dK v -1)
      =∑v∈U,∑A∈K,(if v∈A then dK v -1 else 0):=
          Finset.sum_congr rfl fun v _=> by rw[← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    _=∑A∈K,∑v∈U,(if v∈A then dK v -1 else 0):=Finset.sum_comm
    _=∑A∈K,∑v∈A∩U,(dK v -1):=Finset.sum_congr rfl fun A _=> by
          rw[← Finset.sum_filter];congr 1;ext v;simp only[Finset.mem_filter,Finset.mem_inter];tauto
    _=∑_A∈K,4:=Finset.sum_congr rfl h4
    _=20:=by rw[Finset.sum_const,smul_eq_mul,hK5]
 have hle_sum:∑v∈U,dK v*(dK v -1)≤∑v∈U,dK v:=
  Finset.sum_le_sum fun v hv=> by have:=hdK_le2 v hv;interval_cases (dK v)<;> decide
 have hsum_le16:∑v∈U,dK v≤ 16:=by
  have h1:∑v∈U,dK v=∑A∈K,(A∩U).card:=by
   calc∑v∈U,dK v=∑v∈U,∑A∈K,(if v∈A then 1 else 0):=Finset.sum_congr rfl fun v _=> by rw[← Finset.card_filter]
     _=∑A∈K,∑v∈U,(if v∈A then 1 else 0):=Finset.sum_comm
     _=∑A∈K,(A∩U).card:=Finset.sum_congr rfl fun A _=> by rw[← Finset.card_filter];congr 1;ext v;simp[and_comm]
  have h2:∑A∈K,(A∩U).card≤∑A∈K,A.card:=Finset.sum_le_sum fun A _=> Finset.card_le_card Finset.inter_subset_left
  have h3:∑A∈K,A.card≤ 16:=by
   have hK_le:∑A∈K,A.card=∑A∈K,(3+if A.card=4 then 1 else 0):=
    Finset.sum_congr rfl fun A hA=> by rcases hsz34 A (Finset.mem_union_left _ hA) with h|h<;> simp[h]
   rw[hK_le,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,hK5,← Finset.card_filter]
   have hsub:(K.filter fun A=> A.card=4)⊆(K∪T).filter fun A=> A.card=4:=Finset.filter_subset_filter _ Finset.subset_union_left
   have:=(Finset.card_le_card hsub).trans h4le1;omega
  omega
 omega
private lemma fin5_c5_color_obstruction:∀(f:Fin 5 → Fin 3),
  (∀i:Fin 5,f i≠f (i+1)) →
  ∃(c_sing c_dup:Fin 3) (i0:Fin 5),
   c_sing≠c_dup∧f i0=c_dup∧f (i0+2)=c_dup∧f (i0+1)≠c_sing:=by
 intro f hf
 have hfin:∀a b c d e:Fin 3,a≠b → b≠c → c≠d → d≠e → e≠a →
   (a≠b∧b=d∧c≠a)∨
   (b≠c∧c=e∧d≠b)∨
   (c≠d∧d=a∧e≠c)∨
   (d≠e∧e=b∧a≠d)∨
   (e≠a∧a=c∧b≠e):=by decide
 have h:=hfin (f 0) (f 1) (f 2) (f 3) (f 4) (hf 0) (hf 1) (hf 2) (hf 3) (hf 4)
 cases h with
 | inl h=> exact⟨f 0,f 1,1,h.1,rfl,h.2.1.symm,h.2.2⟩
 | inr h=> cases h with
  | inl h=> exact⟨f 1,f 2,2,h.1,rfl,h.2.1.symm,h.2.2⟩
  | inr h=> cases h with
   | inl h=> exact⟨f 2,f 3,3,h.1,rfl,h.2.1.symm,h.2.2⟩
   | inr h=> cases h with
    | inl h=> exact⟨f 3,f 4,4,h.1,rfl,h.2.1.symm,h.2.2⟩
    | inr h=> exact⟨f 4,f 0,0,h.1,rfl,h.2.1.symm,h.2.2⟩
private lemma fin5_c5_hits_all3:∀(f:Fin 5 → Fin 3),
  (∀i:Fin 5,f i≠f (i+1)) →
  ∀c:Fin 3,∃i:Fin 5,f i=c:=by
 intro f hf c
 have hfin:∀a b c' d e x:Fin 3,a≠b → b≠c' → c'≠d → d≠e → e≠a →
   a=x∨b=x∨c'=x∨d=x∨e=x:=by decide
 have h:=hfin (f 0) (f 1) (f 2) (f 3) (f 4) c (hf 0) (hf 1) (hf 2) (hf 3) (hf 4)
 cases h with
 | inl h=> exact⟨0,h⟩
 | inr h=> cases h with
  | inl h=> exact⟨1,h⟩
  | inr h=> cases h with
   | inl h=> exact⟨2,h⟩
   | inr h=> cases h with
    | inl h=> exact⟨3,h⟩
    | inr h=> exact⟨4,h⟩
private lemma no_C5_join_C5_join_K1(L:Finset (Finset (Fin 13)))
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (A:Finset (Fin 13)) (hAL:A∈L3 L) (hA3:A.card=3)
  (C1 C2:Fin 5 → Finset (Fin 13))
  (hC1L:∀i,C1 i∈L3 L) (hC2L:∀i,C2 i∈L3 L)
  (hC1_3:∀i,(C1 i).card=3) (hC2_3:∀i,(C2 i).card=3)
  (hC1_disj:∀i:Fin 5,Disjoint (C1 i) (C1 (i+1)))
  (hC2_disj:∀i:Fin 5,Disjoint (C2 i) (C2 (i+1)))
  (hC1_inj:Function.Injective C1)
  (hC1_neA:∀i,C1 i≠A) (hC2_neA:∀i,C2 i≠A)
  (hC1_meetA:∀i,(C1 i∩A).Nonempty) (hC2_meetA:∀i,(C2 i∩A).Nonempty)
  (hC12_meet:∀i j,(C1 i∩C2 j).Nonempty):False:=by
 obtain⟨a0,a1,a2,h01,h02,h12,hAeq⟩:=Finset.card_eq_three.mp hA3
 let pt:Fin 3 → Fin 13:=![a0,a1,a2]
 have hpt_inj:Function.Injective pt:=by
  intro x y hxy;fin_cases x<;> fin_cases y<;> simp[pt]at hxy ⊢
  all_goals first | exact(h01 hxy).elim | exact(h02 hxy).elim | exact(h12 hxy).elim | exact(h01 hxy.symm).elim | exact(h02 hxy.symm).elim | exact(h12 hxy.symm).elim
 have hpt_mem:∀c:Fin 3,pt c∈A:=fun c=> by fin_cases c<;> simp[pt,hAeq]
 have hA_pt:∀v∈A,∃c:Fin 3,pt c=v:=fun v hv=> by
  rw[hAeq]at hv;simp at hv;rcases hv with rfl|rfl|rfl
  ·exact⟨0,rfl⟩
  ·exact⟨1,rfl⟩
  ·exact⟨2,rfl⟩
 have hpick1:∀i:Fin 5,∃c:Fin 3,pt c∈C1 i:=fun i=> by
  obtain⟨v,hv⟩:=hC1_meetA i;obtain⟨c,rfl⟩:=hA_pt v (Finset.mem_inter.mp hv).2
  exact⟨c,(Finset.mem_inter.mp hv).1⟩
 have hpick2:∀j:Fin 5,∃c:Fin 3,pt c∈C2 j:=fun j=> by
  obtain⟨v,hv⟩:=hC2_meetA j;obtain⟨c,rfl⟩:=hA_pt v (Finset.mem_inter.mp hv).2
  exact⟨c,(Finset.mem_inter.mp hv).1⟩
 let f1:Fin 5 → Fin 3:=fun i=> Classical.choose (hpick1 i)
 let f2:Fin 5 → Fin 3:=fun j=> Classical.choose (hpick2 j)
 have hf1_mem:∀i,pt (f1 i)∈C1 i:=fun i=> Classical.choose_spec (hpick1 i)
 have hf2_mem:∀j,pt (f2 j)∈C2 j:=fun j=> Classical.choose_spec (hpick2 j)
 have hf1_adj:∀i:Fin 5,f1 i≠f1 (i+1):=fun i h=>
  Finset.disjoint_left.mp (hC1_disj i) (hf1_mem i) (h▸hf1_mem (i+1))
 have hf2_adj:∀j:Fin 5,f2 j≠f2 (j+1):=fun j h=>
  Finset.disjoint_left.mp (hC2_disj j) (hf2_mem j) (h▸hf2_mem (j+1))
 have hf1_uniq:∀i c,pt c∈C1 i → c=f1 i:=fun i c hc=> by
  by_contra hne
  have h2:({pt c,pt (f1 i)}:Finset _)⊆C1 i∩A:=fun u hu=> by
   rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl
   ·exact⟨hc,hpt_mem c⟩
   ·exact⟨hf1_mem i,hpt_mem (f1 i)⟩
  have hc':=(Finset.card_le_card h2).trans (hlin (C1 i) (Finset.mem_filter.mp (hC1L i)).1 A (Finset.mem_filter.mp hAL).1 (hC1_neA i))
  rw[Finset.card_pair (fun heq=> hne (hpt_inj heq))]at hc';omega
 have hf2_uniq:∀j c,pt c∈C2 j → c=f2 j:=fun j c hc=> by
  by_contra hne
  have h2:({pt c,pt (f2 j)}:Finset _)⊆C2 j∩A:=fun u hu=> by
   rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl
   ·exact⟨hc,hpt_mem c⟩
   ·exact⟨hf2_mem j,hpt_mem (f2 j)⟩
  have hc':=(Finset.card_le_card h2).trans (hlin (C2 j) (Finset.mem_filter.mp (hC2L j)).1 A (Finset.mem_filter.mp hAL).1 (hC2_neA j))
  rw[Finset.card_pair (fun heq=> hne (hpt_inj heq))]at hc';omega
 obtain⟨c_sing,c_dup,i0,hsd,hi0,hi2,hi1_ne⟩:=fin5_c5_color_obstruction f1 hf1_adj
 obtain⟨j0,hj0⟩:=fin5_c5_hits_all3 f2 hf2_adj c_sing
 set B:=C2 j0
 set z:=pt c_sing
 have hzB:z∈B:=by dsimp only[z,B];rw[← hj0];exact hf2_mem j0
 obtain⟨p,hp⟩:=hC12_meet i0 j0
 obtain⟨q,hq⟩:=hC12_meet (i0+2) j0
 have hp1:p∈C1 i0:=(Finset.mem_inter.mp hp).1;have hpB:p∈B:=(Finset.mem_inter.mp hp).2
 have hq1:q∈C1 (i0+2):=(Finset.mem_inter.mp hq).1;have hqB:q∈B:=(Finset.mem_inter.mp hq).2
 have hpz:p≠z:=fun h=> hsd ((hf1_uniq i0 c_sing (by dsimp only[z]at h;rw[← h];exact hp1)).trans hi0)
 have hqz:q≠z:=fun h=> hsd ((hf1_uniq (i0+2) c_sing (by dsimp only[z]at h;rw[← h];exact hq1)).trans hi2)
 have hpq:p≠q:=fun h=> by
  have hne:C1 i0≠C1 (i0+2):=fun heq=> by
   have h02':i0=i0+2:=hC1_inj heq
   fin_cases i0<;> simp at h02'
  have hp_ne_dup:p≠pt c_dup:=fun heq=> hsd.symm (hf2_uniq j0 c_dup (heq▸hpB) |>.trans hj0)
  have h2:({p,pt c_dup}:Finset _)⊆C1 i0∩C1 (i0+2):=fun u hu=> by
   rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl
   ·exact⟨hp1,h▸hq1⟩
   ·exact⟨hi0▸hf1_mem i0,hi2▸hf1_mem (i0+2)⟩
  have hc:=(Finset.card_le_card h2).trans (hlin (C1 i0) (Finset.mem_filter.mp (hC1L i0)).1 (C1 (i0+2)) (Finset.mem_filter.mp (hC1L (i0+2))).1 hne)
  rw[Finset.card_pair hp_ne_dup]at hc;omega
 have hBeq:B={z,p,q}:=by
  refine(Finset.eq_of_subset_of_card_le (fun u hu=> by
   simp at hu;rcases hu with rfl|rfl|rfl;exact hzB;exact hpB;exact hqB) ?_).symm
  rw[Finset.card_insert_of_notMem (by simp[hpz.symm,hqz.symm]),Finset.card_pair hpq,hC2_3 j0]
 obtain⟨w,hw⟩:=hC12_meet (i0+1) j0
 have hw1:w∈C1 (i0+1):=(Finset.mem_inter.mp hw).1
 have hwB:w∈B:=(Finset.mem_inter.mp hw).2
 rw[hBeq]at hwB;simp at hwB
 rcases hwB with rfl|rfl|rfl
 ·exact hi1_ne (hf1_uniq (i0+1) c_sing hw1).symm
 ·exact Finset.disjoint_left.mp (hC1_disj i0) hp1 hw1
 ·have h21:i0+1+1=i0+2:=by rw[add_assoc];rfl
  exact Finset.disjoint_left.mp (hC1_disj (i0+1)) hw1 (h21▸hq1)
private lemma K2_join_bound_all3(L:Finset (Finset (Fin 13)))
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hW12:(Wset L).card=12)
  (A B:Finset (Fin 13)) (hAL:A∈L3 L) (hBL:B∈L3 L) (hAB:A≠B)
  (hmeetAB:(A∩B).Nonempty) (hA3:A.card=3) (hB3:B.card=3)
  (R:Finset (Finset (Fin 13))) (hRsub:R⊆L3 L) (hAnotR:A∉R) (hBnotR:B∉R)
  (hR3:∀X∈R,X.card=3)
  (hRA:∀X∈R,(X∩A).Nonempty) (hRB:∀X∈R,(X∩B).Nonempty):
  R.card≤ 7:=by
 obtain⟨v,hv⟩:=hmeetAB
 have hvA:v∈A:=(Finset.mem_inter.mp hv).1
 have hvB:v∈B:=(Finset.mem_inter.mp hv).2
 have hAB1:(A∩B).card=1:=by
  have h1:=hlin A (Finset.mem_filter.mp hAL).1 B (Finset.mem_filter.mp hBL).1 hAB
  have h2:=Finset.card_pos.mpr ⟨v,hv⟩;omega
 have hAB_eq:A∩B={v}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨hv,fun w hw=> by
  by_contra hne
  have h2:({v,w}:Finset _)⊆A∩B:=fun u hu=> by simp at hu;rcases hu with rfl|rfl;exact hv;exact hw
  have hc:=Finset.card_le_card h2;rw[Finset.card_pair (Ne.symm hne)]at hc;omega⟩
 set Rv:=R.filter fun X=> v∈X
 set Rnv:=R.filter fun X=> v∉X
 have hsplit:R.card=Rv.card+Rnv.card:=(Finset.card_filter_add_card_filter_not _).symm
 have hRv_le3:Rv.card≤ 3:=by
  have hU5:(A∪B).card=5:=by
   have:=Finset.card_union_add_card_inter A B;omega
  have hUsub:A∪B⊆Wset L:=Finset.union_subset (subset_Wset_of_mem_L3 L hAL) (subset_Wset_of_mem_L3 L hBL)
  have hrem7:(Wset L \ (A∪B)).card=7:=by
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hUsub,hW12,hU5]
  have hdj:(Rv:Set (Finset (Fin 13))).PairwiseDisjoint (fun X=> X.erase v):=by
   intro X hX Y hY hne
   rw[Function.onFun,Finset.disjoint_left];intro z hzX hzY
   have hzv:z≠v:=(Finset.mem_erase.mp hzX).1
   have h2:({v,z}:Finset _)⊆X∩Y:=fun u hu=> by
    rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl
    ·exact⟨(Finset.mem_filter.mp hX).2,(Finset.mem_filter.mp hY).2⟩
    ·exact⟨Finset.mem_of_mem_erase hzX,Finset.mem_of_mem_erase hzY⟩
   have hc:=(Finset.card_le_card h2).trans (hlin X (Finset.mem_filter.mp (hRsub (Finset.mem_filter.mp hX).1)).1
    Y (Finset.mem_filter.mp (hRsub (Finset.mem_filter.mp hY).1)).1 hne)
   rw[Finset.card_pair hzv.symm]at hc;omega
  have hbi_sub:Rv.biUnion (fun X=> X.erase v)⊆Wset L \ (A∪B):=by
   intro z hz;obtain⟨X,hX,hzX⟩:=Finset.mem_biUnion.mp hz
   have hXR:=(Finset.mem_filter.mp hX).1;have hvX:=(Finset.mem_filter.mp hX).2
   have hzv:z≠v:=(Finset.mem_erase.mp hzX).1;have hzX':=Finset.mem_of_mem_erase hzX
   refine Finset.mem_sdiff.mpr ⟨subset_Wset_of_mem_L3 L (hRsub hXR) hzX',fun hzU=> ?_⟩
   rcases Finset.mem_union.mp hzU with hzA|hzB
   ·have hXA:X≠A:=fun h=> hAnotR (h▸hXR)
    have h2:({v,z}:Finset _)⊆X∩A:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hvX,hvA⟩;exact⟨hzX',hzA⟩
    have hc:=(Finset.card_le_card h2).trans (hlin X (Finset.mem_filter.mp (hRsub hXR)).1 A (Finset.mem_filter.mp hAL).1 hXA)
    rw[Finset.card_pair hzv.symm]at hc;omega
   ·have hXB:X≠B:=fun h=> hBnotR (h▸hXR)
    have h2:({v,z}:Finset _)⊆X∩B:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hvX,hvB⟩;exact⟨hzX',hzB⟩
    have hc:=(Finset.card_le_card h2).trans (hlin X (Finset.mem_filter.mp (hRsub hXR)).1 B (Finset.mem_filter.mp hBL).1 hXB)
    rw[Finset.card_pair hzv.symm]at hc;omega
  have hsum:=Finset.card_biUnion hdj
  have hle:=Finset.card_le_card hbi_sub;rw[hsum,hrem7]at hle
  have h2s:∑X∈Rv,(X.erase v).card=2*Rv.card:=by
   have:∀X∈Rv,(X.erase v).card=2:=fun X hX=> by
    rw[Finset.card_erase_of_mem (Finset.mem_filter.mp hX).2,hR3 X (Finset.mem_filter.mp hX).1]
   rw[Finset.sum_congr rfl this,Finset.sum_const,smul_eq_mul,mul_comm]
  omega
 have hRnv_le4:Rnv.card≤ 4:=by
  have hpick:∀X∈Rnv,∃p∈(A.erase v)×ˢ (B.erase v),p.1∈X∧p.2∈X:=fun X hX=> by
   have hXR:=(Finset.mem_filter.mp hX).1;have hvX:=(Finset.mem_filter.mp hX).2
   obtain⟨x,hx⟩:=hRA X hXR;obtain⟨y,hy⟩:=hRB X hXR
   have hxv:x≠v:=fun h=> hvX (h▸(Finset.mem_inter.mp hx).1)
   have hyv:y≠v:=fun h=> hvX (h▸(Finset.mem_inter.mp hy).1)
   exact⟨(x,y),Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hxv,(Finset.mem_inter.mp hx).2⟩,
    Finset.mem_erase.mpr ⟨hyv,(Finset.mem_inter.mp hy).2⟩⟩,(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hy).1⟩
  let g:Finset (Fin 13) → Fin 13×Fin 13:=fun X=> if h:X∈Rnv then Classical.choose (hpick X h) else (v,v)
  have hc:Rnv.card≤ ((A.erase v)×ˢ (B.erase v)).card:=Finset.card_le_card_of_injOn g (fun X hX=> by rw[Finset.mem_coe]at hX ⊢;dsimp only[g];rw[dif_pos hX];exact(Classical.choose_spec (hpick X hX)).1)
   (fun X1 h1 X2 h2 heq=> by
    rw[Finset.mem_coe]at h1 h2
    dsimp only[g]at heq;rw[dif_pos h1,dif_pos h2]at heq
    set p:=Classical.choose (hpick X1 h1)
    have hp_mem:=(Classical.choose_spec (hpick X1 h1)).1
    have hp1:=(Classical.choose_spec (hpick X1 h1)).2
    have hp2:=heq▸(Classical.choose_spec (hpick X2 h2)).2
    have hne12:p.1≠p.2:=fun h=> by
     have hm1:=Finset.mem_erase.mp (Finset.mem_product.mp hp_mem).1
     have hm2:=Finset.mem_erase.mp (Finset.mem_product.mp hp_mem).2
     have:p.1∈A∩B:=Finset.mem_inter.mpr ⟨hm1.2,h▸hm2.2⟩
     rw[hAB_eq,Finset.mem_singleton]at this;exact hm1.1 this
    by_contra hne
    have h2s:({p.1,p.2}:Finset _)⊆X1∩X2:=fun u hu=> by
     rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hp1.1,hp2.1⟩;exact⟨hp1.2,hp2.2⟩
    have hc':=(Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (hRsub (Finset.mem_filter.mp h1).1)).1
     X2 (Finset.mem_filter.mp (hRsub (Finset.mem_filter.mp h2).1)).1 hne)
    rw[Finset.card_pair hne12]at hc';omega)
  rw[Finset.card_product,Finset.card_erase_of_mem hvA,Finset.card_erase_of_mem hvB,hA3,hB3]at hc;exact hc
 omega
private lemma no_7_3_1(L:Finset (Finset (Fin 13)))
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (E:Finset (Fin 13)) (hEL:E∈L3 L) (hE3:E.card=3)
  (T:Finset (Finset (Fin 13))) (hTsub:T⊆L3 L) (hT3:T.card=3)
  (hT_card3:∀X∈T,X.card=3)
  (hTdisj:∀X∈T,∀Y∈T,X≠Y → Disjoint X Y)
  (hE_meetT:∀X∈T,(E∩X).Nonempty)
  (D1:Finset (Finset (Fin 13))) (hD1sub:D1⊆L3 L) (hD1_card3:∀B∈D1,B.card=3)
  (hD1_neE:∀B∈D1,B≠E) (hD1_disjT:Disjoint D1 T)
  (hD1_meetE:∀B∈D1,(B∩E).Nonempty)
  (hD1_meetT:∀B∈D1,∀X∈T,(B∩X).Nonempty):D1.card≤ 6:=by
 obtain⟨T1,T2,T3,h12,h13,h23,hTeq⟩:=Finset.card_eq_three.mp hT3
 have hT1:T1∈T:=(hTeq▸by simp);have hT2:T2∈T:=(hTeq▸by simp);have hT3':T3∈T:=hTeq▸by simp
 obtain⟨x1,hx1⟩:=hE_meetT T1 hT1;obtain⟨x2,hx2⟩:=hE_meetT T2 hT2;obtain⟨x3,hx3⟩:=hE_meetT T3 hT3'
 have hx1E:=(Finset.mem_inter.mp hx1).1;have hx1T:=(Finset.mem_inter.mp hx1).2
 have hx2E:=(Finset.mem_inter.mp hx2).1;have hx2T:=(Finset.mem_inter.mp hx2).2
 have hx3E:=(Finset.mem_inter.mp hx3).1;have hx3T:=(Finset.mem_inter.mp hx3).2
 have hx12:x1≠x2:=fun h=> Finset.disjoint_left.mp (hTdisj T1 hT1 T2 hT2 h12) hx1T (h▸hx2T)
 have hx13:x1≠x3:=fun h=> Finset.disjoint_left.mp (hTdisj T1 hT1 T3 hT3' h13) hx1T (h▸hx3T)
 have hx23:x2≠x3:=fun h=> Finset.disjoint_left.mp (hTdisj T2 hT2 T3 hT3' h23) hx2T (h▸hx3T)
 have hEeq:E={x1,x2,x3}:=by
  refine(Finset.eq_of_subset_of_card_le (fun u hu=> by simp at hu;rcases hu with rfl|rfl|rfl;exact hx1E;exact hx2E;exact hx3E) ?_).symm
  rw[Finset.card_insert_of_notMem (by simp[hx12,hx13]),Finset.card_pair hx23,hE3]
 have hbound:∀(xi xj:Fin 13) (Tj:Finset (Fin 13)),
   xi∈E → xj∈E → xi≠xj → Tj∈T → xj∈Tj → xi∉Tj →
   (D1.filter fun B=> xi∈B).card≤ 2:=fun xi xj Tj hxiE hxjE hxij hTj hxjT hxiT=> by
  set F:=D1.filter fun B=> xi∈B
  have hpick:∀B∈F,∃y∈Tj.erase xj,y∈B:=fun B hB=> by
   have hBD:=(Finset.mem_filter.mp hB).1;have hxiB:=(Finset.mem_filter.mp hB).2
   obtain⟨y,hy⟩:=hD1_meetT B hBD Tj hTj
   have hyB:=(Finset.mem_inter.mp hy).1;have hyT:=(Finset.mem_inter.mp hy).2
   have hyxj:y≠xj:=fun h=> by
    have h2:({xi,xj}:Finset _)⊆B∩E:=fun u hu=> by rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl;exact⟨hxiB,hxiE⟩;exact⟨h▸hyB,hxjE⟩
    have hc:=(Finset.card_le_card h2).trans (hlin B (Finset.mem_filter.mp (hD1sub hBD)).1 E (Finset.mem_filter.mp hEL).1 (hD1_neE B hBD))
    rw[Finset.card_pair hxij]at hc;omega
   exact⟨y,Finset.mem_erase.mpr ⟨hyxj,hyT⟩,hyB⟩
  let g:Finset (Fin 13) → Fin 13:=fun B=> if h:B∈F then Classical.choose (hpick B h) else xi
  have hc:F.card≤ (Tj.erase xj).card:=Finset.card_le_card_of_injOn g (fun B hB=> by rw[Finset.mem_coe]at hB ⊢;dsimp only[g];rw[dif_pos hB];exact(Classical.choose_spec (hpick B hB)).1)
   (fun B1 h1 B2 h2 heq=> by
    rw[Finset.mem_coe]at h1 h2
    dsimp only[g]at heq;rw[dif_pos h1,dif_pos h2]at heq
    set y:=Classical.choose (hpick B1 h1)
    have hyT:=Finset.mem_of_mem_erase (Classical.choose_spec (hpick B1 h1)).1
    have hy1:=(Classical.choose_spec (hpick B1 h1)).2
    have hy2:=heq▸(Classical.choose_spec (hpick B2 h2)).2
    have hyxi:y≠xi:=fun h=> hxiT (h▸hyT)
    by_contra hne
    have h2s:({xi,y}:Finset _)⊆B1∩B2:=fun u hu=> by
     rw[Finset.mem_inter];simp at hu;rcases hu with rfl|rfl
     ·exact⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩
     ·exact⟨hy1,hy2⟩
    have hc':=(Finset.card_le_card h2s).trans (hlin B1 (Finset.mem_filter.mp (hD1sub (Finset.mem_filter.mp h1).1)).1
     B2 (Finset.mem_filter.mp (hD1sub (Finset.mem_filter.mp h2).1)).1 hne)
    rw[Finset.card_pair hyxi.symm]at hc';omega)
  rw[Finset.card_erase_of_mem hxjT,hT_card3 Tj hTj]at hc;exact hc
 have h1:=hbound x1 x2 T2 hx1E hx2E hx12 hT2 hx2T (fun h=> Finset.disjoint_left.mp (hTdisj T1 hT1 T2 hT2 h12) hx1T h)
 have h2:=hbound x2 x3 T3 hx2E hx3E hx23 hT3' hx3T (fun h=> Finset.disjoint_left.mp (hTdisj T2 hT2 T3 hT3' h23) hx2T h)
 have h3:=hbound x3 x1 T1 hx3E hx1E hx13.symm hT1 hx1T (fun h=> Finset.disjoint_left.mp (hTdisj T3 hT3' T1 hT1 h13.symm) hx3T h)
 have hcov:D1⊆(D1.filter fun B=> x1∈B)∪((D1.filter fun B=> x2∈B)∪(D1.filter fun B=> x3∈B)):=by
  intro B hB;obtain⟨z,hz⟩:=hD1_meetE B hB
  have hzB:=(Finset.mem_inter.mp hz).1;have hzE:=(Finset.mem_inter.mp hz).2
  rw[hEeq]at hzE;simp at hzE
  rcases hzE with rfl|rfl|rfl
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB,hzB⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB,hzB⟩))
  ·exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB,hzB⟩))
 have hc:=(Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
 omega
private def HasCol(S:Finset (Finset (Fin 13))) (k:ℕ):Prop:=
 ∃f:↑S → Fin k,∀A B:↑S,A≠B → (A.1∩B.1).Nonempty → f A≠f B
private def HasClq(S:Finset (Finset (Fin 13))) (k:ℕ):Prop:=
 ∃K⊆S,K.card=k∧∀A∈K,∀B∈K,A≠B → (A∩B).Nonempty
private def IsDisjSet(S:Finset (Finset (Fin 13))):Prop:=
 ∀A∈S,∀B∈S,A≠B → Disjoint A B
private def HasC5Disj(S:Finset (Finset (Fin 13))):Prop:=
 ∃C:Fin 5 → Finset (Fin 13),Function.Injective C∧(∀i,C i∈S)∧(∀i:Fin 5,Disjoint (C i) (C (i+1)))
private lemma hasCol_of_card_le(S:Finset (Finset (Fin 13))) {k:ℕ} (hk:S.card≤ k):HasCol S k:=by
 let e:=(Fintype.equivFinOfCardEq (Fintype.card_coe S))
 refine⟨fun x=> ⟨(e x).1,lt_of_lt_of_le (e x).2 hk⟩,fun A B hne _ heq=> hne (e.injective (Fin.ext (by simpa using congrArg Fin.val heq)))⟩
private lemma hasCol_mono{S:Finset (Finset (Fin 13))} {k₁ k₂:ℕ} (h:HasCol S k₁) (hle:k₁≤ k₂):HasCol S k₂:=by
 obtain⟨f,hf⟩:=h
 exact⟨fun x=> ⟨(f x).1,lt_of_lt_of_le (f x).2 hle⟩,fun A B hne hm heq=> hf A B hne hm (Fin.ext (by simpa using congrArg Fin.val heq))⟩
private lemma hasCol_one_of_disj{S:Finset (Finset (Fin 13))} (hd:IsDisjSet S):HasCol S 1:=
 ⟨fun _=> 0,fun A B hne ⟨z,hz⟩ _=> Finset.disjoint_left.mp (hd A.1 A.2 B.1 B.2 (fun h=> hne (Subtype.ext h)))
  (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2⟩
private lemma hasCol_union{S₁ S₂:Finset (Finset (Fin 13))} {k₁ k₂:ℕ}
  (h1:HasCol S₁ k₁) (h2:HasCol S₂ k₂):HasCol (S₁∪S₂) (k₁+k₂):=by
 obtain⟨f1,hf1⟩:=h1;obtain⟨f2,hf2⟩:=h2
 refine⟨fun x=> if hx:x.1∈S₁ then ⟨(f1 ⟨x.1,hx⟩).1,by omega⟩
  else ⟨k₁+(f2 ⟨x.1,(Finset.mem_union.mp x.2).resolve_left hx⟩).1,by omega⟩,?_⟩
 intro A B hne hm heq
 by_cases hA:A.1∈S₁<;> by_cases hB:B.1∈S₁
 ·simp only[dif_pos hA,dif_pos hB,Fin.mk.injEq]at heq
  exact hf1 ⟨A.1,hA⟩ ⟨B.1,hB⟩ (fun h=> hne (Subtype.ext (Subtype.mk.inj h))) hm (Fin.ext heq)
 ·simp only[dif_pos hA,dif_neg hB,Fin.mk.injEq]at heq
  have:=(f1 ⟨A.1,hA⟩).2;omega
 ·simp only[dif_neg hA,dif_pos hB,Fin.mk.injEq]at heq
  have:=(f1 ⟨B.1,hB⟩).2;omega
 ·simp only[dif_neg hA,dif_neg hB,Fin.mk.injEq]at heq
  exact hf2 ⟨A.1,(Finset.mem_union.mp A.2).resolve_left hA⟩ ⟨B.1,(Finset.mem_union.mp B.2).resolve_left hB⟩
   (fun h=> hne (Subtype.ext (Subtype.mk.inj h))) hm (Fin.ext (by omega))
private lemma hasCol_biUnion{ι:Type*} [DecidableEq ι] (I:Finset ι)
  (F:ι → Finset (Finset (Fin 13))) (k:ι → ℕ)
  (hk:∀i∈I,HasCol (F i) (k i)):HasCol (I.biUnion F) (∑i∈I,k i):=by
 induction I using Finset.induction_on with
 | empty=> simp[HasCol]
 | insert a s ha ih=>
  rw[Finset.biUnion_insert,Finset.sum_insert ha]
  exact hasCol_union (hk a (Finset.mem_insert_self _ _)) (ih fun i hi=> hk i (Finset.mem_insert_of_mem hi))
private lemma hasCol_of_exists_disj_pair{S:Finset (Finset (Fin 13))}
  (A B:Finset (Fin 13)) (hA:A∈S) (hB:B∈S) (hAB:A≠B) (hd:Disjoint A B):
  HasCol S (S.card -1):=by
 have h1:HasCol ({A,B}:Finset _) 1:=hasCol_one_of_disj fun X hX Y hY hne=> by
  simp at hX hY;rcases hX with rfl | rfl<;> rcases hY with rfl|rfl
  ·exact(hne rfl).elim
  ·exact hd
  ·exact hd.symm
  ·exact(hne rfl).elim
 have hsub:({A,B}:Finset _)⊆S:=fun X hX=> by simp at hX;rcases hX with rfl|rfl;exact hA;exact hB
 have h2:HasCol (S \ {A,B}) (S.card -2):=hasCol_of_card_le _ (by
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hAB])
 have hu:=hasCol_union h1 h2
 have heq:({A,B}:Finset _)∪(S \ {A,B})=S:=Finset.union_sdiff_of_subset hsub
 have hc2:2≤ S.card:=by have:=Finset.card_le_card hsub;rw[Finset.card_pair hAB]at this;exact this
 rw[heq]at hu;exact hasCol_mono hu (by omega)
private lemma classify_card4(S:Finset (Finset (Fin 13))) (h4:S.card=4):
  (IsDisjSet S∧HasCol S 1)∨
  (HasClq S 2∧HasCol S 3)∨
  (HasClq S 4∧HasCol S 4):=by
 by_cases hd:IsDisjSet S
 ·exact Or.inl ⟨hd,hasCol_one_of_disj hd⟩
 ·dsimp only[IsDisjSet]at hd;push Not at hd
  obtain⟨A,hA,B,hB,hAB,hnotd⟩:=hd
  have hm:(A∩B).Nonempty:=Finset.not_disjoint_iff_nonempty_inter.mp hnotd
  have hK2:HasClq S 2:=⟨{A,B},fun X hX=> by simp at hX;rcases hX with rfl|rfl<;> assumption,
   Finset.card_pair hAB,fun X hX Y hY hne=> by
    simp at hX hY;rcases hX with rfl | rfl<;> rcases hY with rfl|rfl
    ·exact(hne rfl).elim
    ·exact hm
    ·rw[Finset.inter_comm];exact hm
    ·exact(hne rfl).elim⟩
  by_cases hall:∀X∈S,∀Y∈S,X≠Y → (X∩Y).Nonempty
  ·exact Or.inr (Or.inr ⟨⟨S,Subset.rfl,h4,hall⟩,hasCol_of_card_le S (by omega)⟩)
  ·push Not at hall
   obtain⟨X,hX,Y,hY,hXY,hem⟩:=hall
   have h3:=hasCol_of_exists_disj_pair X Y hX hY hXY (Finset.disjoint_iff_inter_eq_empty.mpr hem)
   rw[h4]at h3;exact Or.inr (Or.inl ⟨hK2,h3⟩)
private lemma fin5_no3col_hasK4(S:Finset (Finset (Fin 13))) (h5:S.card=5) (hno3:¬HasCol S 3):
  HasClq S 4:=by
 have hno_tri:¬∃A∈S,∃B∈S,∃C∈S,A≠B∧A≠C∧B≠C∧Disjoint A B∧Disjoint A C∧Disjoint B C:=by
  rintro⟨A,hA,B,hB,C,hC,hAB,hAC,hBC,hd1,hd2,hd3⟩
  have hT:HasCol ({A,B,C}:Finset _) 1:=hasCol_one_of_disj fun X hX Y hY hne=> by
   simp at hX hY;rcases hX with rfl | rfl | rfl<;> rcases hY with rfl|rfl|rfl
   all_goals first | exact(hne rfl).elim | exact hd1 | exact hd1.symm | exact hd2 | exact hd2.symm | exact hd3 | exact hd3.symm
  have hsub:({A,B,C}:Finset _)⊆S:=fun X hX=> by simp at hX;rcases hX with rfl|rfl|rfl<;> assumption
  have hR:HasCol (S \ {A,B,C}) 2:=hasCol_of_card_le _ (by
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_insert_of_notMem (by simp[hAB,hAC]),Finset.card_pair hBC,h5])
  have hu:=hasCol_union hT hR;rw[Finset.union_sdiff_of_subset hsub]at hu;exact hno3 hu
 have hno_2e:¬∃A∈S,∃B∈S,∃C∈S,∃D∈S,
   A≠B∧A≠C∧A≠D∧B≠C∧B≠D∧C≠D∧Disjoint A B∧Disjoint C D:=by
  rintro⟨A,hA,B,hB,C,hC,D,hD,hAB,hAC,hAD,hBC,hBD,hCD,hd1,hd2⟩
  have h1:HasCol ({A,B}:Finset _) 1:=hasCol_one_of_disj fun X hX Y hY hne=> by
   simp at hX hY;rcases hX with rfl | rfl<;> rcases hY with rfl|rfl
   ·exact(hne rfl).elim
   ·exact hd1
   ·exact hd1.symm
   ·exact(hne rfl).elim
  have h2:HasCol ({C,D}:Finset _) 1:=hasCol_one_of_disj fun X hX Y hY hne=> by
   simp at hX hY;rcases hX with rfl | rfl<;> rcases hY with rfl|rfl
   ·exact(hne rfl).elim
   ·exact hd2
   ·exact hd2.symm
   ·exact(hne rfl).elim
  have hsub:({A,B}∪{C,D}:Finset _)⊆S:=fun X hX=> by simp at hX;rcases hX with rfl|rfl|rfl|rfl<;> assumption
  have hc4:({A,B}∪{C,D}:Finset _).card=4:=by
   rw[Finset.card_union_of_disjoint (by simp[Finset.disjoint_left,hAC,hAD,hBC,hBD]),Finset.card_pair hAB,Finset.card_pair hCD]
  have hR:HasCol (S \ ({A,B}∪{C,D})) 1:=hasCol_of_card_le _ (by
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,hc4,h5])
  have hu:=hasCol_union (hasCol_union h1 h2) hR;rw[Finset.union_sdiff_of_subset hsub]at hu;exact hno3 hu
 by_cases hedg:∃A∈S,∃B∈S,A≠B∧Disjoint A B
 ·obtain⟨A,hA,B,hB,hAB,hdAB⟩:=hedg
  by_cases hA_ex:∃C∈S,C≠A∧C≠B∧Disjoint A C
  ·
   obtain⟨C,hC,hCA,hCB,hdAC⟩:=hA_ex
   refine⟨S.erase A,Finset.erase_subset _ _,by rw[Finset.card_erase_of_mem hA,h5],fun X hX Y hY hXY=> ?_⟩
   by_contra hem;have hdXY:Disjoint X Y:=Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
   have hXS:=Finset.mem_of_mem_erase hX;have hXA:=Finset.ne_of_mem_erase hX
   have hYS:=Finset.mem_of_mem_erase hY;have hYA:=Finset.ne_of_mem_erase hY
   by_cases hXB:X=B
   ·subst hXB
    by_cases hYC:Y=C
    ·subst hYC;exact hno_tri ⟨A,hA,X,hXS,Y,hYS,hAB,hCA.symm,hCB.symm,hdAB,hdAC,hdXY⟩
    ·exact hno_2e ⟨A,hA,C,hC,X,hXS,Y,hYS,hCA.symm,hAB,hYA.symm,hCB,Ne.symm hYC,hXY,hdAC,hdXY⟩
   ·by_cases hYB:Y=B
    ·subst hYB
     by_cases hXC:X=C
     ·subst hXC;exact hno_tri ⟨A,hA,Y,hYS,X,hXS,hAB,hCA.symm,hCB.symm,hdAB,hdAC,hdXY.symm⟩
     ·exact hno_2e ⟨A,hA,C,hC,X,hXS,Y,hYS,hCA.symm,hXA.symm,hAB,Ne.symm hXC,hCB,hXY,hdAC,hdXY⟩
    ·exact hno_2e ⟨A,hA,B,hB,X,hXS,Y,hYS,hAB,hXA.symm,hYA.symm,Ne.symm hXB,Ne.symm hYB,hXY,hdAB,hdXY⟩
  ·
   refine⟨S.erase B,Finset.erase_subset _ _,by rw[Finset.card_erase_of_mem hB,h5],fun X hX Y hY hXY=> ?_⟩
   by_contra hem;have hdXY:Disjoint X Y:=Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
   have hXS:=Finset.mem_of_mem_erase hX;have hXB:=Finset.ne_of_mem_erase hX
   have hYS:=Finset.mem_of_mem_erase hY;have hYB:=Finset.ne_of_mem_erase hY
   by_cases hXA:X=A
   ·subst hXA;exact hA_ex ⟨Y,hYS,hXY.symm,hYB,hdXY⟩
   ·by_cases hYA:Y=A
    ·subst hYA;exact hA_ex ⟨X,hXS,hXY,hXB,hdXY.symm⟩
    ·exact hno_2e ⟨A,hA,B,hB,X,hXS,Y,hYS,hAB,Ne.symm hXA,Ne.symm hYA,hXB.symm,hYB.symm,hXY,hdAB,hdXY⟩
 ·
  obtain⟨v,hv⟩:=Finset.card_pos.mp (by omega:0< S.card)
  refine⟨S.erase v,Finset.erase_subset _ _,by rw[Finset.card_erase_of_mem hv,h5],fun X hX Y hY hXY=> ?_⟩
  by_contra hem
  exact hedg ⟨X,Finset.mem_of_mem_erase hX,Y,Finset.mem_of_mem_erase hY,hXY,
   Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)⟩
private lemma fin5_adj_tri_or_c5:∀(adj:Fin 5 → Fin 5 → Bool),
  (∀i,adj i i=false) → (∀i j,adj i j=adj j i) →
  (∃col:Fin 5 → Fin 2,∀i j,adj i j=true → col i≠col j)∨
  (∃a b c:Fin 5,adj a b=true∧adj a c=true∧adj b c=true)∨
  (∃e:Fin 5 → Fin 5,(∀i j,e i=e j → i=j)∧∀i:Fin 5,adj (e i) (e (i+1))=false):=by
 intro adj hirr hsym
 by_cases hcol:∃col:Fin 5 → Fin 2,∀i j,adj i j=true → col i≠col j
 ·exact Or.inl hcol
 by_cases htri:∃a b c:Fin 5,adj a b=true∧adj a c=true∧adj b c=true
 ·exact Or.inr (Or.inl htri)
 right;right
 have hdeg_le2:∀v:Fin 5,(Finset.univ.filter fun u=> adj v u=true).card≤ 2:=fun v=> by
  by_contra hgt
  set N:=Finset.univ.filter fun u=> adj v u=true
  have hN3:3≤ N.card:=by omega
  have hNind:∀x∈N,∀y∈N,adj x y=false:=fun x hx y hy=> by
   cases h:adj x y;rfl
   exact(htri ⟨v,x,y,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2,h⟩).elim
  have hnot:∀x∉N,∀y∉N,adj x y=false:=fun x hx y hy=> by
   cases h:adj x y;rfl
   exfalso
   have hxv:x≠v:=fun h1=> by subst h1;exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   have hyv:y≠v:=fun h1=> by subst h1;rw[hsym]at h;exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   have hxy:x≠y:=fun h1=> by subst h1;rw[hirr]at h;cases h
   have hvN:v∉N:=fun h1=> by have:=(Finset.mem_filter.mp h1).2;rw[hirr]at this;cases this
   have hsub:({v,x,y}:Finset (Fin 5))⊆Finset.univ \ N:=fun u hu=> by
    simp at hu;rcases hu with rfl|rfl|rfl<;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by assumption⟩
   have hc:=Finset.card_le_card hsub
   rw[Finset.card_insert_of_notMem (by simp[hxv.symm,hyv.symm]),Finset.card_pair hxy,
    Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]at hc;omega
  exact hcol ⟨fun u=> if u∈N then 0 else 1,fun i j hij=> by
   dsimp only;split_ifs with hi hj hj'
   ·rw[hNind i hi j hj]at hij;cases hij
   ·decide
   ·decide
   ·rw[hnot i hi j hj']at hij;cases hij⟩
 have hdeg2:∀v:Fin 5,(Finset.univ.filter fun u=> adj v u=true).card=2:=fun v=> by
  have hle:=hdeg_le2 v
  by_contra hne
  have hle1:(Finset.univ.filter fun u=> adj v u=true).card≤ 1:=by omega
  set R:=Finset.univ.erase v
  have hRcol:∃c:Fin 5 → Fin 2,∀i∈R,∀j∈R,adj i j=true → c i≠c j:=by
   have hR4:R.card=4:=by rw[Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
   obtain⟨x,hxR⟩:=Finset.card_pos.mp (by omega:0< R.card)
   set N1:=R.filter fun u=> adj x u=true
   have hN1ind:∀a∈N1,∀b∈N1,adj a b=false:=fun a ha b hb=> by
    cases h:adj a b;rfl
    exact(htri ⟨x,a,b,(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,h⟩).elim
   by_cases hRest:∀a∈R \ N1,∀b∈R \ N1,adj a b=false
   ·refine⟨fun u=> if u∈N1 then 0 else 1,fun i hi j hj hij=> ?_⟩
    dsimp only
    by_cases h1:i∈N1<;> by_cases h2:j∈N1
    ·rw[hN1ind i h1 j h2]at hij;cases hij
    ·simp[h1,h2]
    ·simp[h1,h2]
    ·rw[hRest i (Finset.mem_sdiff.mpr ⟨hi,h1⟩) j (Finset.mem_sdiff.mpr ⟨hj,h2⟩)]at hij;cases hij
   ·push Not at hRest
    obtain⟨y,hy,z,hz,hyz⟩:=hRest
    have hyz':adj y z=true:=by cases h:adj y z;exact(hyz h).elim;rfl
    have hyR:=(Finset.mem_sdiff.mp hy).1;have hyN:=(Finset.mem_sdiff.mp hy).2
    have hzR:=(Finset.mem_sdiff.mp hz).1;have hzN:=(Finset.mem_sdiff.mp hz).2
    have hxy:x≠y:=fun h=> by subst h;exact hzN (Finset.mem_filter.mpr ⟨hzR,hyz'⟩)
    have hxz:x≠z:=fun h=> by subst h;rw[hsym]at hyz';exact hyN (Finset.mem_filter.mpr ⟨hyR,hyz'⟩)
    have hyz_ne:y≠z:=fun h=> by subst h;rw[hirr]at hyz';cases hyz'
    have hxRN:x∈R \ N1:=Finset.mem_sdiff.mpr ⟨hxR,fun h=> by have:=(Finset.mem_filter.mp h).2;rw[hirr]at this;cases this⟩
    have h3:({x,y,z}:Finset _)⊆R \ N1:=fun u hu=> by simp at hu;rcases hu with rfl|rfl|rfl<;> assumption
    have hc3:=Finset.card_le_card h3
    rw[Finset.card_insert_of_notMem (by simp[hxy,hxz]),Finset.card_pair hyz_ne,
     Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.filter_subset _ _),hR4]at hc3
    have hxyz_sub:({x,y,z}:Finset _)⊆R:=fun u hu=> by simp at hu;rcases hu with rfl|rfl|rfl<;> assumption
    have hrem1:(R \ {x,y,z}).card=1:=by
     rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hxyz_sub,hR4,
      Finset.card_insert_of_notMem (by simp[hxy,hxz]),Finset.card_pair hyz_ne]
    obtain⟨w,hw_mem⟩:=Finset.card_pos.mp (by omega:0< (R \ {x,y,z}).card)
    have hwR:w∈R:=(Finset.mem_sdiff.mp hw_mem).1
    have hw_not:w∉({x,y,z}:Finset _):=(Finset.mem_sdiff.mp hw_mem).2
    have hwx_ne:w≠x:=fun h=> hw_not (by simp[h])
    have hwy_ne:w≠y:=fun h=> hw_not (by simp[h])
    have hwz_ne:w≠z:=fun h=> hw_not (by simp[h])
    have hR_eq:R={x,y,z,w}:=by
     refine(Finset.eq_of_subset_of_card_le (fun u hu=> by simp at hu;rcases hu with rfl|rfl|rfl|rfl<;> assumption) ?_).symm
     rw[Finset.card_insert_of_notMem (by simp[hxy,hxz,hwx_ne.symm]),
      Finset.card_insert_of_notMem (by simp[hyz_ne,hwy_ne.symm]),
      Finset.card_pair hwz_ne.symm,hR4]
    have hxy_f:adj x y=false:=by cases h:adj x y;rfl;exact(hyN (Finset.mem_filter.mpr ⟨hyR,h⟩)).elim
    have hxz_f:adj x z=false:=by cases h:adj x z;rfl;exact(hzN (Finset.mem_filter.mpr ⟨hzR,h⟩)).elim
    by_cases hwy:adj w y=false
    ·refine⟨fun u=> if u=w∨u=y then 0 else 1,fun i hi j hj hij=> ?_⟩
     rw[hR_eq]at hi hj;simp only[Finset.mem_insert,Finset.mem_singleton]at hi hj
     rcases hi with rfl | rfl | rfl | rfl<;> rcases hj with rfl|rfl|rfl|rfl
     all_goals first | (rw[hirr]at hij;cases hij) | (rw[hxy_f]at hij;cases hij) | (rw[hxz_f]at hij;cases hij) | (rw[hwy]at hij;cases hij) | (rw[hsym,hxy_f]at hij;cases hij) | (rw[hsym,hxz_f]at hij;cases hij) | (rw[hsym,hwy]at hij;cases hij) | (simp[hwx_ne.symm,hwy_ne,hwy_ne.symm,hwz_ne.symm,hxy,hyz_ne.symm])
    ·have hwy':adj w y=true:=by cases h:adj w y;exact(hwy h).elim;rfl
     have hwz_f:adj w z=false:=by cases h:adj w z;rfl;exact(htri ⟨w,y,z,hwy',h,hyz'⟩).elim
     refine⟨fun u=> if u=w∨u=z then 0 else 1,fun i hi j hj hij=> ?_⟩
     rw[hR_eq]at hi hj;simp only[Finset.mem_insert,Finset.mem_singleton]at hi hj
     rcases hi with rfl | rfl | rfl | rfl<;> rcases hj with rfl|rfl|rfl|rfl
     all_goals first | (rw[hirr]at hij;cases hij) | (rw[hxy_f]at hij;cases hij) | (rw[hxz_f]at hij;cases hij) | (rw[hwz_f]at hij;cases hij) | (rw[hsym,hxy_f]at hij;cases hij) | (rw[hsym,hxz_f]at hij;cases hij) | (rw[hsym,hwz_f]at hij;cases hij) | (simp[hwx_ne.symm,hwy_ne.symm,hwz_ne,hwz_ne.symm,hxz,hyz_ne])
  obtain⟨c,hc⟩:=hRcol
  set Nv:=Finset.univ.filter fun u=> adj v u=true
  by_cases hNv:Nv=∅
  ·exact hcol ⟨c,fun i j hij=> by
    by_cases hiv:i=v
    ·subst hiv;have:j∈Nv:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩;rw[hNv]at this;simp at this
    ·by_cases hjv:j=v
     ·subst hjv;rw[hsym]at hij;have:i∈Nv:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩;rw[hNv]at this;simp at this
     ·exact hc i (Finset.mem_erase.mpr ⟨hiv,Finset.mem_univ _⟩) j (Finset.mem_erase.mpr ⟨hjv,Finset.mem_univ _⟩) hij⟩
  ·obtain⟨w,hw⟩:=Finset.nonempty_iff_ne_empty.mpr hNv
   have hNv_eq:Nv={w}:=(Finset.eq_singleton_iff_unique_mem.mpr ⟨hw,fun u hu=> by
    by_contra hne;have h2:=Finset.card_le_card (show({w,u}:Finset _)⊆Nv from fun x hx=> by simp at hx;rcases hx with rfl|rfl;exact hw;exact hu)
    rw[Finset.card_pair (Ne.symm hne)]at h2;omega⟩)
   refine hcol ⟨fun u=> if u=v then 1 -c w else c u,fun i j hij=> ?_⟩
   by_cases hiv:i=v
   ·subst hiv
    have hjw:j=w:=by have:j∈Nv:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩;rw[hNv_eq,Finset.mem_singleton]at this;exact this
    have hjv:j≠i:=fun h=> by subst h;rw[hirr]at hij;cases hij
    subst hjw;simp only[ite_true,if_neg hjv];generalize c j=k;fin_cases k<;> decide
   ·by_cases hjv:j=v
    ·subst hjv;rw[hsym]at hij
     have hiw:i=w:=by have:i∈Nv:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩;rw[hNv_eq,Finset.mem_singleton]at this;exact this
     subst hiw;simp only[if_neg hiv,ite_true];generalize c i=k;fin_cases k<;> decide
    ·simp only[if_neg hiv,if_neg hjv]
     exact hc i (Finset.mem_erase.mpr ⟨hiv,Finset.mem_univ _⟩) j (Finset.mem_erase.mpr ⟨hjv,Finset.mem_univ _⟩) hij
 set N0:=Finset.univ.filter fun u=> adj 0 u=true
 set M0:=(Finset.univ.erase 0) \ N0
 have hM0_2:M0.card=2:=by
  have hsub:N0⊆Finset.univ.erase 0:=fun u hu=> Finset.mem_erase.mpr ⟨(fun h=> by subst h;have:=(Finset.mem_filter.mp hu).2;rw[hirr]at this;cases this),Finset.mem_univ _⟩
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,hdeg2 0]
 obtain⟨v1,v4,hv14,hM0eq⟩:=Finset.card_eq_two.mp hM0_2
 obtain⟨v2,v3,hv23,hN0eq⟩:=Finset.card_eq_two.mp (hdeg2 0)
 have hv1M:v1∈M0:=(hM0eq▸by simp);have hv4M:v4∈M0:=hM0eq▸by simp
 have hv2N:v2∈N0:=by dsimp only[N0];rw[hN0eq];simp
 have hv3N:v3∈N0:=by dsimp only[N0];rw[hN0eq];simp
 have h01:adj 0 v1=false:=by cases h:adj 0 v1;rfl;exact((Finset.mem_sdiff.mp hv1M).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).elim
 have h04:adj 0 v4=false:=by cases h:adj 0 v4;rfl;exact((Finset.mem_sdiff.mp hv4M).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).elim
 have h02:adj 0 v2=true:=(Finset.mem_filter.mp hv2N).2
 have h03:adj 0 v3=true:=(Finset.mem_filter.mp hv3N).2
 have h23:adj v2 v3=false:=by cases h:adj v2 v3;rfl;exact(htri ⟨0,v2,v3,h02,h03,h⟩).elim
 have h0_ne1:(0:Fin 5)≠v1:=(Finset.mem_erase.mp (Finset.mem_sdiff.mp hv1M).1).1.symm
 have h0_ne4:(0:Fin 5)≠v4:=(Finset.mem_erase.mp (Finset.mem_sdiff.mp hv4M).1).1.symm
 have h0_ne2:(0:Fin 5)≠v2:=fun h=> by rw[← h,hirr]at h02;cases h02
 have h0_ne3:(0:Fin 5)≠v3:=fun h=> by rw[← h,hirr]at h03;cases h03
 have h12:v1≠v2:=fun h=> by rw[h,h02]at h01;cases h01
 have h13:v1≠v3:=fun h=> by rw[h,h03]at h01;cases h01
 have h42:v4≠v2:=fun h=> by rw[h,h02]at h04;cases h04
 have h43:v4≠v3:=fun h=> by rw[h,h03]at h04;cases h04
 have hv4_deg:adj v4 v2=true∨adj v4 v3=true:=by
  by_contra h;push Not at h
  have hf2:adj v4 v2=false:=by cases h':adj v4 v2;rfl;exact(h.1 h').elim
  have hf3:adj v4 v3=false:=by cases h':adj v4 v3;rfl;exact(h.2 h').elim
  have hsub:(Finset.univ.filter fun u=> adj v4 u=true)⊆({v1}:Finset (Fin 5)):=fun u hu=> by
   have hu':=(Finset.mem_filter.mp hu).2
   have huniv:Finset.univ=({0,v1,v2,v3,v4}:Finset (Fin 5)):=by
    refine(Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw[Finset.card_univ,Fintype.card_fin,
     Finset.card_insert_of_notMem (by simp[h0_ne1,h0_ne2,h0_ne3,h0_ne4]),
     Finset.card_insert_of_notMem (by simp[h12,h13,hv14]),
     Finset.card_insert_of_notMem (by simp[hv23,h42.symm]),Finset.card_pair h43.symm]
   have:u∈({0,v1,v2,v3,v4}:Finset (Fin 5)):=huniv▸Finset.mem_univ u
   simp at this;rcases this with rfl|rfl|rfl|rfl|rfl
   ·rw[hsym,h04]at hu';cases hu'
   ·simp
   ·rw[hf2]at hu';cases hu'
   ·rw[hf3]at hu';cases hu'
   ·rw[hirr]at hu';cases hu'
  have hc:=Finset.card_le_card hsub;rw[hdeg2 v4,Finset.card_singleton]at hc;omega
 have h14:adj v1 v4=true:=by
  cases h:adj v1 v4
  ·exfalso
   have hsub1:(Finset.univ.filter fun u=> adj v1 u=true)⊆({v2,v3}:Finset (Fin 5)):=fun u hu=> by
    have hu':=(Finset.mem_filter.mp hu).2
    have huniv:Finset.univ=({0,v1,v2,v3,v4}:Finset (Fin 5)):=by
     refine(Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
     rw[Finset.card_univ,Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp[h0_ne1,h0_ne2,h0_ne3,h0_ne4]),
      Finset.card_insert_of_notMem (by simp[h12,h13,hv14]),
      Finset.card_insert_of_notMem (by simp[hv23,h42.symm]),Finset.card_pair h43.symm]
    have:u∈({0,v1,v2,v3,v4}:Finset (Fin 5)):=huniv▸Finset.mem_univ u
    simp at this;rcases this with rfl|rfl|rfl|rfl|rfl
    ·rw[hsym,h01]at hu';cases hu'
    ·rw[hirr]at hu';cases hu'
    ·simp
    ·simp
    ·rw[h]at hu';cases hu'
   have heq1:(Finset.univ.filter fun u=> adj v1 u=true)={v2,v3}:=
    Finset.eq_of_subset_of_card_le hsub1 (by rw[hdeg2 v1,Finset.card_pair hv23])
   have hsub4:(Finset.univ.filter fun u=> adj v4 u=true)⊆({v2,v3}:Finset (Fin 5)):=fun u hu=> by
    have hu':=(Finset.mem_filter.mp hu).2
    have huniv:Finset.univ=({0,v1,v2,v3,v4}:Finset (Fin 5)):=by
     refine(Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
     rw[Finset.card_univ,Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp[h0_ne1,h0_ne2,h0_ne3,h0_ne4]),
      Finset.card_insert_of_notMem (by simp[h12,h13,hv14]),
      Finset.card_insert_of_notMem (by simp[hv23,h42.symm]),Finset.card_pair h43.symm]
    have:u∈({0,v1,v2,v3,v4}:Finset (Fin 5)):=huniv▸Finset.mem_univ u
    simp at this;rcases this with rfl|rfl|rfl|rfl|rfl
    ·rw[hsym,h04]at hu';cases hu'
    ·rw[hsym,h]at hu';cases hu'
    ·simp
    ·simp
    ·rw[hirr]at hu';cases hu'
   have heq4:(Finset.univ.filter fun u=> adj v4 u=true)={v2,v3}:=
    Finset.eq_of_subset_of_card_le hsub4 (by rw[hdeg2 v4,Finset.card_pair hv23])
   have h12t:adj v2 v1=true:=by rw[hsym];exact(Finset.mem_filter.mp (show v2∈Finset.univ.filter fun u=> adj v1 u=true by rw[heq1];simp)).2
   have h42t:adj v2 v4=true:=by rw[hsym];exact(Finset.mem_filter.mp (show v2∈Finset.univ.filter fun u=> adj v4 u=true by rw[heq4];simp)).2
   have h3sub:({0,v1,v4}:Finset _)⊆Finset.univ.filter fun u=> adj v2 u=true:=fun u hu=> by
    simp at hu;rcases hu with rfl|rfl|rfl
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[hsym];exact h02⟩
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h12t⟩
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h42t⟩
   have hc:=Finset.card_le_card h3sub
   rw[hdeg2 v2,Finset.card_insert_of_notMem (by simp[h0_ne1,h0_ne4]),Finset.card_pair hv14]at hc;omega
  ·rfl
 rcases hv4_deg with h42t|h43t
 ·
  have h12f:adj v1 v2=false:=by cases h:adj v1 v2;rfl;exact(htri ⟨v1,v4,v2,h14,h,h42t⟩).elim
  have h43f:adj v4 v3=false:=by
   cases h:adj v4 v3;rfl
   exfalso
   have h3sub:({v1,v2,v3}:Finset _)⊆Finset.univ.filter fun u=> adj v4 u=true:=fun u hu=> by
    simp at hu;rcases hu with rfl|rfl|rfl
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[hsym];exact h14⟩
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h42t⟩
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
   have hc:=Finset.card_le_card h3sub
   rw[hdeg2 v4,Finset.card_insert_of_notMem (by simp[h12,h13]),Finset.card_pair hv23]at hc;omega
  refine⟨![0,v1,v2,v3,v4],?_,?_⟩
  ·intro i j hij;fin_cases i<;> fin_cases j<;> simp at hij ⊢
   all_goals first | exact(h0_ne1 hij).elim | exact(h0_ne2 hij).elim | exact(h0_ne3 hij).elim | exact(h0_ne4 hij).elim | exact(h0_ne1 hij.symm).elim | exact(h0_ne2 hij.symm).elim | exact(h0_ne3 hij.symm).elim | exact(h0_ne4 hij.symm).elim | exact(h12 hij).elim | exact(h13 hij).elim | exact(hv14 hij).elim | exact(hv23 hij).elim | exact(h42 hij).elim | exact(h43 hij).elim | exact(h12 hij.symm).elim | exact(h13 hij.symm).elim | exact(hv14 hij.symm).elim | exact(hv23 hij.symm).elim | exact(h42 hij.symm).elim | exact(h43 hij.symm).elim
  ·intro i;fin_cases i
   ·exact h01
   ·exact h12f
   ·exact h23
   ·dsimp;rw[hsym];exact h43f
   ·dsimp;rw[hsym];exact h04
 ·
  have h13f:adj v1 v3=false:=by cases h:adj v1 v3;rfl;exact(htri ⟨v1,v4,v3,h14,h,h43t⟩).elim
  have h42f:adj v4 v2=false:=by
   cases h:adj v4 v2;rfl
   exfalso
   have h3sub:({v1,v2,v3}:Finset _)⊆Finset.univ.filter fun u=> adj v4 u=true:=fun u hu=> by
    simp at hu;rcases hu with rfl|rfl|rfl
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[hsym];exact h14⟩
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h43t⟩
   have hc:=Finset.card_le_card h3sub
   rw[hdeg2 v4,Finset.card_insert_of_notMem (by simp[h12,h13]),Finset.card_pair hv23]at hc;omega
  refine⟨![0,v1,v3,v2,v4],?_,?_⟩
  ·intro i j hij;fin_cases i<;> fin_cases j<;> simp at hij ⊢
   all_goals first | exact(h0_ne1 hij).elim | exact(h0_ne2 hij).elim | exact(h0_ne3 hij).elim | exact(h0_ne4 hij).elim | exact(h0_ne1 hij.symm).elim | exact(h0_ne2 hij.symm).elim | exact(h0_ne3 hij.symm).elim | exact(h0_ne4 hij.symm).elim | exact(h12 hij).elim | exact(h13 hij).elim | exact(hv14 hij).elim | exact(hv23 hij).elim | exact(h42 hij).elim | exact(h43 hij).elim | exact(h12 hij.symm).elim | exact(h13 hij.symm).elim | exact(hv14 hij.symm).elim | exact(hv23 hij.symm).elim | exact(h42 hij.symm).elim | exact(h43 hij.symm).elim
  ·intro i;fin_cases i
   ·exact h01
   ·exact h13f
   ·dsimp;rw[hsym];exact h23
   ·dsimp;rw[hsym];exact h42f
   ·dsimp;rw[hsym];exact h04
private lemma classify_card5(S:Finset (Finset (Fin 13))) (h5:S.card=5):
  (HasCol S 2)∨
  (HasClq S 3∧HasCol S 3)∨
  (HasC5Disj S∧HasClq S 2∧HasCol S 3)∨
  (HasClq S 4):=by
 by_cases h2:HasCol S 2
 ·exact Or.inl h2
 by_cases h3:HasCol S 3
 ·let e:Fin 5 ≃ ↑S:=(Fintype.equivFinOfCardEq (by rw[Fintype.card_coe,h5])).symm
  let adj:Fin 5 → Fin 5 → Bool:=fun i j=> decide (i≠j∧((e i).1∩(e j).1).Nonempty)
  have hirr:∀i,adj i i=false:=fun i=> by simp[adj]
  have hsym:∀i j,adj i j=adj j i:=fun i j=> by
   by_cases h:i=j
   ·subst h;simp[adj]
   ·have hji:j≠i:=Ne.symm h
    simp[adj,h,hji,Finset.inter_comm]
  rcases fin5_adj_tri_or_c5 adj hirr hsym with⟨col,hcol⟩|⟨a,b,c,hab,hac,hbc⟩|⟨perm,hpinj,hpadj⟩
  ·exfalso;refine h2 ⟨fun x=> col (e.symm x),fun A B hne hm=> ?_⟩
   apply hcol;simp only[adj,decide_eq_true_eq]
   exact⟨fun h=> hne (e.symm.injective h),by simpa using hm⟩
  ·simp only[adj,decide_eq_true_eq]at hab hac hbc
   have hne_ab:(e a).1≠(e b).1:=fun h=> hab.1 (e.injective (Subtype.ext h))
   have hne_ac:(e a).1≠(e c).1:=fun h=> hac.1 (e.injective (Subtype.ext h))
   have hne_bc:(e b).1≠(e c).1:=fun h=> hbc.1 (e.injective (Subtype.ext h))
   refine Or.inr (Or.inl ⟨⟨{(e a).1,(e b).1,(e c).1},fun X hX=> by simp at hX;rcases hX with rfl|rfl|rfl<;> exact(e _).2,
    by rw[Finset.card_insert_of_notMem (by simp[hne_ab,hne_ac]),Finset.card_pair hne_bc],
    fun X hX Y hY hne=> by
     simp at hX hY;rcases hX with rfl | rfl | rfl<;> rcases hY with rfl|rfl|rfl
     all_goals first | exact(hne rfl).elim | exact hab.2 | (rw[Finset.inter_comm];exact hab.2) | exact hac.2 | (rw[Finset.inter_comm];exact hac.2) | exact hbc.2 | (rw[Finset.inter_comm];exact hbc.2)⟩,h3⟩)
  ·
   have hK2:HasClq S 2:=by
    by_contra hno
    have hd:IsDisjSet S:=fun A hA B hB hne=> by
     by_contra hnd;exact hno ⟨{A,B},fun X hX=> by simp at hX;rcases hX with rfl|rfl<;> assumption,
      Finset.card_pair hne,fun X hX Y hY hne'=> by
       simp at hX hY;rcases hX with rfl | rfl<;> rcases hY with rfl|rfl
       ·exact(hne' rfl).elim
       ·obtain⟨z,hz1,hz2⟩:=Finset.not_disjoint_iff.mp hnd;exact⟨z,Finset.mem_inter.mpr ⟨hz1,hz2⟩⟩
       ·obtain⟨z,hz1,hz2⟩:=Finset.not_disjoint_iff.mp hnd;exact⟨z,Finset.mem_inter.mpr ⟨hz2,hz1⟩⟩
       ·exact(hne' rfl).elim⟩
    exact h2 (hasCol_mono (hasCol_one_of_disj hd) (by omega))
   refine Or.inr (Or.inr (Or.inl ⟨⟨fun i=> (e (perm i)).1,fun i j h=> hpinj i j (e.injective (Subtype.ext h)),
    fun i=> (e (perm i)).2,fun i=> ?_⟩,hK2,h3⟩))
   have hne:perm i≠perm (i+1):=fun h=> by have:=hpinj i (i+1) h;fin_cases i<;> simp at this
   have hf:=hpadj i;simp only[adj,decide_eq_false_iff_not,not_and]at hf
   exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp (hf hne))
 ·exact Or.inr (Or.inr (Or.inr (fin5_no3col_hasK4 S h5 h3)))
private lemma six_color_of_matchFn(L:Finset (Finset (Fin 13)))
  (G:SimpleGraph ↑(L3 L))
  (hG:∀A B:↑(L3 L),G.Adj A B ↔ Disjoint A.1 B.1)
  (f:↑(L3 L) → Option ↑(L3 L)) (hf:∀u v:↑(L3 L),f u=some v → G.Adj u v∧f v=some u)
  (huncov:(Finset.univ.filter fun v:↑(L3 L)=> (f v).isNone).card≤ 12 -(L3 L).card)
  (hm12:(L3 L).card≤ 12):
  HasCol (L3 L) 6:=by
 let cls:↑(L3 L) → Finset ↑(L3 L):=fun v=>
  match f v with
  | none=> {v}
  | some w=> {v,w}
 have hcls_eq:∀v w:↑(L3 L),f v=some w → cls v=cls w:=fun v w hvw=> by
  have hwv:f w=some v:=(hf v w hvw).2
  dsimp only[cls];rw[hvw,hwv];dsimp only;exact Finset.pair_comm v w
 have hcls_disj:∀A B:↑(L3 L),A≠B → cls A=cls B → Disjoint A.1 B.1:=fun A B hne heq=> by
  cases hA:f A with
  | none=>
   have hB:B∈cls A:=by rw[heq];dsimp only[cls];cases hB':f B<;> simp
   dsimp only[cls]at hB;rw[hA]at hB;simp at hB;exact(hne hB.symm).elim
  | some w=>
   have hB:B∈cls A:=by rw[heq];dsimp only[cls];cases hB':f B<;> simp
   dsimp only[cls]at hB;rw[hA]at hB;simp at hB
   rcases hB with rfl|rfl
   ·exact(hne rfl).elim
   ·exact(hG A B).mp (hf A B hA).1
 set U:=Finset.univ.filter fun v:↑(L3 L)=> (f v).isNone
 set M:=Finset.univ.filter fun v:↑(L3 L)=> (f v).isSome
 have hUM:U.card+M.card=(L3 L).card:=by
  have:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset ↑(L3 L))) (p:=fun v=> (f v).isNone)
  have hMeq:M=Finset.univ.filter fun v:↑(L3 L)=>¬(f v).isNone:=by
   ext v;simp[M,Option.isSome_iff_ne_none,Option.isNone_iff_eq_none]
  rw[← hMeq,Finset.card_univ,Fintype.card_coe]at this;exact this
 have hU_img:(U.image cls).card≤ U.card:=Finset.card_image_le
 have hM_img:2*(M.image cls).card≤ M.card:=by
  have hfib:∀c∈M.image cls,2≤ (M.filter fun v=> cls v=c).card:=fun c hc=> by
   obtain⟨v,hvM,rfl⟩:=Finset.mem_image.mp hc
   obtain⟨w,hvw⟩:=Option.isSome_iff_exists.mp (Finset.mem_filter.mp hvM).2
   have hwv:f w=some v:=(hf v w hvw).2
   have hne:v≠w:=(hf v w hvw).1.ne
   have hwM:w∈M:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp[hwv]⟩
   have hsub:({v,w}:Finset _)⊆M.filter fun x=> cls x=cls v:=fun x hx=> by
    simp at hx;rcases hx with hx|hx
    ·rw[hx];exact Finset.mem_filter.mpr ⟨hvM,rfl⟩
    ·rw[hx];exact Finset.mem_filter.mpr ⟨hwM,(hcls_eq v w hvw).symm⟩
   have hc2:=Finset.card_le_card hsub;rw[Finset.card_pair hne]at hc2;exact hc2
  have hpart:=Finset.card_eq_sum_card_fiberwise (f:=cls) (s:=M) (t:=M.image cls) (fun v hv=> Finset.mem_image_of_mem _ hv)
  have h2:∑c∈M.image cls,2≤∑c∈M.image cls,(M.filter fun v=> cls v=c).card:=Finset.sum_le_sum hfib
  rw[Finset.sum_const,smul_eq_mul,mul_comm]at h2;omega
 have hall_img:(Finset.univ.image cls).card≤ 6:=by
  have hsub:Finset.univ.image cls⊆U.image cls∪M.image cls:=fun c hc=> by
   obtain⟨v,_,rfl⟩:=Finset.mem_image.mp hc
   cases h:f v
   ·exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp[h]⟩))
   ·exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp[h]⟩))
  have hc:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega
 let e:=Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ.image cls))
 refine⟨fun v=> ⟨(e ⟨cls v,Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩).1,
  lt_of_lt_of_le (e ⟨cls v,Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩).2 hall_img⟩,?_⟩
 intro A B hne hm heq
 have hceq:cls A=cls B:=congrArg Subtype.val (e.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
 obtain⟨z,hz⟩:=hm
 exact Finset.disjoint_left.mp (hcls_disj A B hne hceq) (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
private lemma exists_clq_of_components(Comps:Finset (Finset (Finset (Fin 13))))
  (hjoin:∀C₁∈Comps,∀C₂∈Comps,C₁≠C₂ →∀A∈C₁,∀B∈C₂,(A∩B).Nonempty)
  (hdisjC:∀C₁∈Comps,∀C₂∈Comps,C₁≠C₂ → Disjoint C₁ C₂)
  (I:Finset (Finset (Finset (Fin 13)))) (hIsub:I⊆Comps)
  (om:Finset (Finset (Fin 13)) → ℕ)
  (hom:∀C∈I,HasClq C (om C)):
  HasClq (I.biUnion id) (∑C∈I,om C):=by
 let pickK:Finset (Finset (Fin 13)) → Finset (Finset (Fin 13)):=
  fun C=> if h:C∈I then Classical.choose (hom C h) else ∅
 have hKsub:∀C∈I,pickK C⊆C:=fun C hC=> by dsimp only[pickK];rw[dif_pos hC];exact(Classical.choose_spec (hom C hC)).1
 have hKcard:∀C∈I,(pickK C).card=om C:=fun C hC=> by dsimp only[pickK];rw[dif_pos hC];exact(Classical.choose_spec (hom C hC)).2.1
 have hKclq:∀C∈I,∀A∈pickK C,∀B∈pickK C,A≠B → (A∩B).Nonempty:=fun C hC=> by
  dsimp only[pickK];rw[dif_pos hC];exact(Classical.choose_spec (hom C hC)).2.2
 refine⟨I.biUnion pickK,Finset.biUnion_subset.mpr fun C hC=> (hKsub C hC).trans (Finset.subset_biUnion_of_mem id hC),?_,?_⟩
 ·rw[Finset.card_biUnion]
  ·exact Finset.sum_congr rfl hKcard
  ·intro C₁ h1 C₂ h2 hne
   exact Disjoint.mono (hKsub C₁ h1) (hKsub C₂ h2) (hdisjC C₁ (hIsub h1) C₂ (hIsub h2) hne)
 ·intro A hA B hB hAB
  obtain⟨C₁,hC1,hAC1⟩:=Finset.mem_biUnion.mp hA
  obtain⟨C₂,hC2,hBC2⟩:=Finset.mem_biUnion.mp hB
  by_cases hCeq:C₁=C₂
  ·subst hCeq;exact hKclq C₁ hC1 A hAC1 B hBC2 hAB
  ·exact hjoin C₁ (hIsub hC1) C₂ (hIsub hC2) hCeq A (hKsub C₁ hC1 hAC1) B (hKsub C₂ hC2 hBC2)
private lemma hasClq_le{S:Finset (Finset (Fin 13))} {k₁ k₂:ℕ} (h:HasClq S k₂) (hle:k₁≤ k₂):HasClq S k₁:=by
 obtain⟨K,hKsub,hKc,hKclq⟩:=h
 obtain⟨K',hK'sub,hK'c⟩:=Finset.exists_subset_card_eq (by omega:k₁≤ K.card)
 exact⟨K',hK'sub.trans hKsub,hK'c,fun A hA B hB=> hKclq A (hK'sub hA) B (hK'sub hB)⟩
set_option maxHeartbeats 2500000 in
theorem exists_K7_of_H3_H2(L:Finset (Finset (Fin 13)))
  (hsize:∀a∈L,2≤ a.card)
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hcov:∀i j:Fin 13,i≠j →∃e∈L,i∈e∧j∈e)
  (h55:55≤ L.card) (hW12:(Wset L).card=12)
  (hno6:¬HasCol (L3 L) 6):
  HasClq (L3 L) 7:=by
 set m:=(L3 L).card
 have hm_le11:m≤ 11:=by
  have h23:=E19N13H3Shared.sum_blockCost_le_23 L hsize hlin hcov h55
  have h2m:2*m≤∑b∈L3 L,blockCost b:=by
   calc 2*m=∑_b∈L3 L,2:=by simp[m,mul_comm]
     _≤∑b∈L3 L,blockCost b:=Finset.sum_le_sum fun b hb=> blockCost_ge_2 (Finset.mem_filter.mp hb).2
  dsimp only[L3,blockCost]at h2m
  omega
 have hm_ge7:7≤ m:=by
  by_contra hlt;exact hno6 (hasCol_of_card_le (L3 L) (by omega))
 by_cases hm7:m=7
 ·refine⟨L3 L,Subset.rfl,hm7,fun A hA B hB hAB=> ?_⟩
  by_contra hem
  have h6:=hasCol_of_exists_disj_pair A B hA hB hAB (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem))
  exact hno6 (hasCol_mono h6 (by omega))
 by_cases hm8:m=8
 ·
  have hno_tri:¬∃A∈L3 L,∃B∈L3 L,∃C∈L3 L,A≠B∧A≠C∧B≠C∧Disjoint A B∧Disjoint A C∧Disjoint B C:=by
   rintro⟨A,hA,B,hB,C,hC,hAB,hAC,hBC,hd1,hd2,hd3⟩
   have hT:HasCol ({A,B,C}:Finset _) 1:=hasCol_one_of_disj fun X hX Y hY hne=> by
    simp at hX hY;rcases hX with rfl | rfl | rfl<;> rcases hY with rfl|rfl|rfl
    all_goals first | exact(hne rfl).elim | exact hd1 | exact hd1.symm | exact hd2 | exact hd2.symm | exact hd3 | exact hd3.symm
   have hsub:({A,B,C}:Finset _)⊆L3 L:=fun X hX=> by simp at hX;rcases hX with rfl|rfl|rfl<;> assumption
   have hR:HasCol (L3 L \ {A,B,C}) 5:=hasCol_of_card_le _ (by
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_insert_of_notMem (by simp[hAB,hAC]),Finset.card_pair hBC];omega)
   have hu:=hasCol_union hT hR;rw[Finset.union_sdiff_of_subset hsub]at hu;exact hno6 hu
  have hno_2e:¬∃A∈L3 L,∃B∈L3 L,∃C∈L3 L,∃D∈L3 L,
    A≠B∧A≠C∧A≠D∧B≠C∧B≠D∧C≠D∧Disjoint A B∧Disjoint C D:=by
   rintro⟨A,hA,B,hB,C,hC,D,hD,hAB,hAC,hAD,hBC,hBD,hCD,hd1,hd2⟩
   have h1:HasCol ({A,B}:Finset _) 1:=hasCol_one_of_disj fun X hX Y hY hne=> by
    simp at hX hY;rcases hX with rfl | rfl<;> rcases hY with rfl|rfl
    ·exact(hne rfl).elim
    ·exact hd1
    ·exact hd1.symm
    ·exact(hne rfl).elim
   have h2:HasCol ({C,D}:Finset _) 1:=hasCol_one_of_disj fun X hX Y hY hne=> by
    simp at hX hY;rcases hX with rfl | rfl<;> rcases hY with rfl|rfl
    ·exact(hne rfl).elim
    ·exact hd2
    ·exact hd2.symm
    ·exact(hne rfl).elim
   have hsub:({A,B}∪{C,D}:Finset _)⊆L3 L:=fun X hX=> by simp at hX;rcases hX with rfl|rfl|rfl|rfl<;> assumption
   have hc4:({A,B}∪{C,D}:Finset _).card=4:=by
    rw[Finset.card_union_of_disjoint (by simp[Finset.disjoint_left,hAC,hAD,hBC,hBD]),Finset.card_pair hAB,Finset.card_pair hCD]
   have hR:HasCol (L3 L \ ({A,B}∪{C,D})) 4:=hasCol_of_card_le _ (by
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,hc4];omega)
   have hu:=hasCol_union (hasCol_union h1 h2) hR;rw[Finset.union_sdiff_of_subset hsub]at hu;exact hno6 hu
  by_cases hedg:∃A∈L3 L,∃B∈L3 L,A≠B∧Disjoint A B
  ·obtain⟨A,hA,B,hB,hAB,hdAB⟩:=hedg
   by_cases hA_ex:∃C∈L3 L,C≠A∧C≠B∧Disjoint A C
   ·obtain⟨C,hC,hCA,hCB,hdAC⟩:=hA_ex
    refine⟨(L3 L).erase A,Finset.erase_subset _ _,by rw[Finset.card_erase_of_mem hA];omega,fun X hX Y hY hXY=> ?_⟩
    by_contra hem;have hdXY:Disjoint X Y:=Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
    have hXS:=Finset.mem_of_mem_erase hX;have hXA:=Finset.ne_of_mem_erase hX
    have hYS:=Finset.mem_of_mem_erase hY;have hYA:=Finset.ne_of_mem_erase hY
    by_cases hXB:X=B
    ·subst hXB;by_cases hYC:Y=C
     ·subst hYC;exact hno_tri ⟨A,hA,X,hXS,Y,hYS,hAB,hCA.symm,hCB.symm,hdAB,hdAC,hdXY⟩
     ·exact hno_2e ⟨A,hA,C,hC,X,hXS,Y,hYS,hCA.symm,hAB,hYA.symm,hCB,Ne.symm hYC,hXY,hdAC,hdXY⟩
    ·by_cases hYB:Y=B
     ·subst hYB;by_cases hXC:X=C
      ·subst hXC;exact hno_tri ⟨A,hA,Y,hYS,X,hXS,hAB,hCA.symm,hCB.symm,hdAB,hdAC,hdXY.symm⟩
      ·exact hno_2e ⟨A,hA,C,hC,X,hXS,Y,hYS,hCA.symm,hXA.symm,hAB,Ne.symm hXC,hCB,hXY,hdAC,hdXY⟩
     ·exact hno_2e ⟨A,hA,B,hB,X,hXS,Y,hYS,hAB,hXA.symm,hYA.symm,Ne.symm hXB,Ne.symm hYB,hXY,hdAB,hdXY⟩
   ·refine⟨(L3 L).erase B,Finset.erase_subset _ _,by rw[Finset.card_erase_of_mem hB];omega,fun X hX Y hY hXY=> ?_⟩
    by_contra hem;have hdXY:Disjoint X Y:=Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
    have hXS:=Finset.mem_of_mem_erase hX;have hXB:=Finset.ne_of_mem_erase hX
    have hYS:=Finset.mem_of_mem_erase hY;have hYB:=Finset.ne_of_mem_erase hY
    by_cases hXA:X=A
    ·subst hXA;exact hA_ex ⟨Y,hYS,hXY.symm,hYB,hdXY⟩
    ·by_cases hYA:Y=A
     ·subst hYA;exact hA_ex ⟨X,hXS,hXY,hXB,hdXY.symm⟩
     ·exact hno_2e ⟨A,hA,B,hB,X,hXS,Y,hYS,hAB,Ne.symm hXA,Ne.symm hYA,hXB.symm,hYB.symm,hXY,hdAB,hdXY⟩
  ·obtain⟨v,hv⟩:=Finset.card_pos.mp (by omega:0< (L3 L).card)
   refine⟨(L3 L).erase v,Finset.erase_subset _ _,by rw[Finset.card_erase_of_mem hv];omega,fun X hX Y hY hXY=> ?_⟩
   by_contra hem;exact hedg ⟨X,Finset.mem_of_mem_erase hX,Y,Finset.mem_of_mem_erase hY,hXY,
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)⟩
 have hm_ge9:9≤ m:=by omega
 have hcb:=card_bounds_of_ge9 L hsize hlin hcov h55 (L3 L) Subset.rfl hm_ge9
 have hsz34:∀B∈L3 L,B.card=3∨B.card=4:=hcb.1
 have h4le1:((L3 L).filter fun B=> B.card=4).card≤ 1:=hcb.2.1
 have hm11_all3:m=11 →∀B∈L3 L,B.card=3:=hcb.2.2
 let G:SimpleGraph ↑(L3 L):={
  Adj:=fun A B=> A≠B∧Disjoint A.1 B.1
  symm:=⟨fun _ _ ⟨hne,hd⟩=> ⟨hne.symm,hd.symm⟩⟩
  loopless:=⟨fun _ ⟨h,_⟩=> h rfl⟩
 }
 have hG_adj:∀A B:↑(L3 L),G.Adj A B ↔ Disjoint A.1 B.1:=fun A B=>
  ⟨fun h=> h.2,fun hd=> ⟨fun h=> by
   subst h;have h3:3≤ A.1.card:=(Finset.mem_filter.mp A.2).2
   obtain⟨v,hv⟩:=Finset.card_pos.mp (by omega:0< A.1.card)
   exact Finset.disjoint_left.mp hd hv hv,hd⟩⟩
 have hex_viol:∃S:Finset ↑(L3 L),
   S.card+(12 -m)< (((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).coe.oddComponents).ncard:=by
  by_contra hno
  push Not at hno
  obtain⟨f,hf,hunc⟩:=OptMCVC.tutte_involution_cover G Finset.univ (12 -m) (fun S=> by
   dsimp only
   have hsub:{c∈(((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).coe).oddComponents | ∀x∈c.supp,x.1∈(Finset.univ:Finset ↑(L3 L))}=
     (((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).coe).oddComponents:=by ext c;simp
   rw[hsub];exact hno S)
  exact hno6 (six_color_of_matchFn L G hG_adj f hf hunc (by omega))
 obtain⟨S,hSviol⟩:=hex_viol
 set GS:=((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).coe
 let compSet (c:GS.ConnectedComponent):Finset (Finset (Fin 13)):=
  (Finset.univ.filter fun x:↑(L3 L)=>∃hx:x∈((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).verts,GS.connectedComponentMk ⟨x,hx⟩=c).image Subtype.val
 let Comps:Finset (Finset (Finset (Fin 13))):=(Finset.univ:Finset GS.ConnectedComponent).image compSet
 have hcomp_ne:∀c:GS.ConnectedComponent,(compSet c).Nonempty:=fun c=> by
  obtain⟨⟨x,hx⟩,rfl⟩:=c.exists_rep
  exact⟨x.1,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,rfl⟩,rfl⟩⟩
 have hcomp_sub:∀C∈Comps,C⊆L3 L:=fun C hC=> by
  obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hC
  intro B hB;obtain⟨x,_,rfl⟩:=Finset.mem_image.mp hB;exact x.2
 have hcomp_disjS:∀C∈Comps,Disjoint C (S.image Subtype.val):=fun C hC=> by
  obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hC
  rw[Finset.disjoint_left];intro B hB hBS
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hB
  obtain⟨y,hyS,hyx⟩:=Finset.mem_image.mp hBS
  have hxy:y=x:=Subtype.ext hyx
  subst hxy
  obtain⟨hxv,_⟩:=(Finset.mem_filter.mp hx).2
  exact hxv.2 hyS
 have hcomp_inj:Function.Injective compSet:=fun c₁ c₂ heq=> by
  obtain⟨⟨x,hx⟩,rfl⟩:=c₁.exists_rep
  have hx1:x.1∈compSet (Quot.mk GS.Reachable ⟨x,hx⟩):=
   Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,rfl⟩,rfl⟩
  rw[heq]at hx1
  obtain⟨y,hy,hyx⟩:=Finset.mem_image.mp hx1
  have hxy:y=x:=Subtype.ext hyx
  subst hxy
  exact(Finset.mem_filter.mp hy).2.choose_spec
 have hcomp_pwdisj:∀C₁∈Comps,∀C₂∈Comps,C₁≠C₂ → Disjoint C₁ C₂:=fun C₁ h1 C₂ h2 hne=> by
  obtain⟨c₁,_,rfl⟩:=Finset.mem_image.mp h1
  obtain⟨c₂,_,rfl⟩:=Finset.mem_image.mp h2
  rw[Finset.disjoint_left];intro B hB1 hB2
  obtain⟨x,hx1,rfl⟩:=Finset.mem_image.mp hB1
  obtain⟨y,hy2,hyx⟩:=Finset.mem_image.mp hB2
  have hxy:y=x:=Subtype.ext hyx;subst hxy
  have heq1:=(Finset.mem_filter.mp hx1).2.choose_spec
  have heq2:=(Finset.mem_filter.mp hy2).2.choose_spec
  exact hne (congrArg compSet (heq1.symm.trans heq2))
 have hcomp_join:∀C₁∈Comps,∀C₂∈Comps,C₁≠C₂ →∀A∈C₁,∀B∈C₂,(A∩B).Nonempty:=fun C₁ h1 C₂ h2 hne A hA B hB=> by
  obtain⟨c₁,_,rfl⟩:=Finset.mem_image.mp h1
  obtain⟨c₂,_,rfl⟩:=Finset.mem_image.mp h2
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hA
  obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hB
  obtain⟨hxv,hxc⟩:=(Finset.mem_filter.mp hx).2
  obtain⟨hyv,hyc⟩:=(Finset.mem_filter.mp hy).2
  by_contra hem
  have hd:Disjoint x.1 y.1:=Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
  have hadj:GS.Adj ⟨x,hxv⟩ ⟨y,hyv⟩:=
   SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp,hxv.2,by simp,hyv.2,(hG_adj x y).mpr hd⟩)
  have hce:c₁=c₂:=hxc.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hyc)
  exact hne (congrArg compSet hce)
 have hbiU_eq:Comps.biUnion id=L3 L \ S.image Subtype.val:=by
  ext B;simp only[Finset.mem_biUnion,id_eq,Finset.mem_sdiff,Finset.mem_image]
  constructor
  ·rintro⟨C,hC,hBC⟩
   exact⟨hcomp_sub C hC hBC,fun⟨y,hyS,hyB⟩=> Finset.disjoint_left.mp (hcomp_disjS C hC) hBC (Finset.mem_image.mpr ⟨y,hyS,hyB⟩)⟩
  ·rintro⟨hBL,hBnotS⟩
   have hxv:(⟨B,hBL⟩:↑(L3 L))∈((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).verts:=
    ⟨trivial,fun h=> hBnotS ⟨⟨B,hBL⟩,h,rfl⟩⟩
   exact⟨compSet (GS.connectedComponentMk ⟨⟨B,hBL⟩,hxv⟩),Finset.mem_image_of_mem _ (Finset.mem_univ _),
    Finset.mem_image.mpr ⟨⟨B,hBL⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxv,rfl⟩,rfl⟩⟩
 set s:=S.card
 have hsum_card:∑C∈Comps,C.card=m -s:=by
  have h1:=Finset.card_biUnion (s:=Comps) (t:=id) (fun C₁ h1 C₂ h2 hne=> hcomp_pwdisj C₁ h1 C₂ h2 hne)
  rw[hbiU_eq,Finset.card_sdiff,Finset.inter_eq_left.mpr (fun B hB=> by obtain⟨x,_,rfl⟩:=Finset.mem_image.mp hB;exact x.2),
   Finset.card_image_of_injective _ Subtype.val_injective]at h1
  exact h1.symm
 set OddC:=Comps.filter fun C=> Odd C.card
 set o:=OddC.card
 have ho_ge_viol:s+(12 -m)< o:=by
  have hcard_eq:∀c:GS.ConnectedComponent,(compSet c).card=c.supp.ncard:=fun c=> by
   have h1:(compSet c).card=(Finset.univ.filter fun x:↑(L3 L)=>∃hx:x∈((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).verts,GS.connectedComponentMk ⟨x,hx⟩=c).card:=
    Finset.card_image_of_injective _ Subtype.val_injective
   rw[h1]
   have h2:c.supp.ncard=(Finset.univ.filter fun v:↑((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).verts=> GS.connectedComponentMk v=c).card:=by
    rw[← Set.ncard_coe_finset];congr 1;ext v;simp[SimpleGraph.ConnectedComponent.mem_supp_iff]
   rw[h2]
   refine Finset.card_bij (fun x hx=> ⟨x,(Finset.mem_filter.mp hx).2.choose⟩) ?_ ?_ ?_
   ·intro x hx;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.choose_spec⟩
   ·intro x₁ _ x₂ _ heq;exact congrArg Subtype.val heq
   ·intro ⟨x,hx⟩ hmem;exact⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,(Finset.mem_filter.mp hmem).2⟩,rfl⟩
  have hodd_ncard:GS.oddComponents.ncard=o:=by
   have hfin:(Finset.univ.filter fun c:GS.ConnectedComponent=> Odd c.supp.ncard).card=GS.oddComponents.ncard:=by
    rw[← Set.ncard_coe_finset];congr 1;ext c
    simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    exact(by rw[← Nat.card_coe_set_eq];rfl:Odd c.supp.ncard ↔ c∈GS.oddComponents)
   rw[← hfin]
   refine Finset.card_bij (fun c _=> compSet c) ?_ ?_ ?_
   ·intro c hc;refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    rw[hcard_eq c];exact(Finset.mem_filter.mp hc).2
   ·intro c₁ _ c₂ _ heq;exact hcomp_inj heq
   ·intro C hC;obtain⟨hC1,hCodd⟩:=Finset.mem_filter.mp hC
    obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hC1
    exact⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcard_eq c▸hCodd⟩,rfl⟩
  rw[← hodd_ncard];exact hSviol
 have ho_ge:s+(14 -m)≤ o:=by
  have hpar:(∑C∈Comps,C.card) %2=o %2:=by
   have hsum_mod:(∑C∈Comps,C.card) %2=(∑C∈Comps,C.card %2) %2:=by
    induction Comps using Finset.induction_on with
    | empty=> simp
    | insert a t ha ih=> rw[Finset.sum_insert ha,Finset.sum_insert ha];omega
   rw[hsum_mod]
   have h1:∑C∈Comps,C.card %2=o:=by
    calc∑C∈Comps,C.card %2=∑C∈Comps,(if Odd C.card then 1 else 0):=
          Finset.sum_congr rfl fun C _=> by
            rcases Nat.even_or_odd C.card with⟨k,hk⟩|⟨k,hk⟩
            · rw[hk];split_ifs with ho
              · rw[Nat.odd_iff]at ho;omega
              · omega
            · rw[hk];split_ifs with ho
              · omega
              · exfalso;exact ho ⟨k,rfl⟩
      _=o:=by rw[← Finset.card_filter]
   rw[h1]
  rw[hsum_card]at hpar
  have hs_le:s≤ m:=by have:=Finset.card_le_univ S;rw[Fintype.card_coe]at this;exact this
  omega
 have hcomp_card2_disj:∀C∈Comps,C.card=2 → IsDisjSet C:=fun C hC h2=> by
  obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hC
  obtain⟨A,B,hAB,hCeq⟩:=Finset.card_eq_two.mp h2
  have hAC:A∈compSet c:=(hCeq▸by simp);have hBC:B∈compSet c:=hCeq▸by simp
  obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hAC;obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hBC
  obtain⟨hxv,hxc⟩:=(Finset.mem_filter.mp hx).2;obtain⟨hyv,hyc⟩:=(Finset.mem_filter.mp hy).2
  have hreach:GS.Reachable ⟨x,hxv⟩ ⟨y,hyv⟩:=SimpleGraph.ConnectedComponent.eq.mp (hxc.trans hyc.symm)
  obtain⟨p⟩:=hreach
  have hxy_ne:(⟨x,hxv⟩:↑((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).verts)≠⟨y,hyv⟩:=
   fun h=> hAB (congrArg (fun z=> z.1.1) h)
  cases p with
  | nil=> exact(hxy_ne rfl).elim
  | @cons _ z _ hadj _=>
   have hzC:z.1.1∈compSet c:=Finset.mem_image.mpr ⟨z.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.2,
    (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans hxc⟩,rfl⟩
   rw[hCeq]at hzC;simp at hzC
   rcases hzC with hzA|hzB
   ·exact(hadj.ne (Subtype.ext hzA.symm)).elim
   ·have hzy:z=⟨y,hyv⟩:=Subtype.ext hzB
    subst hzy
    have hd:Disjoint x.1 y.1:=(hG_adj x y).mp (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
    intro X hX Y hY hne;rw[hCeq]at hX hY;simp at hX hY
    rcases hX with rfl | rfl<;> rcases hY with rfl|rfl
    ·exact(hne rfl).elim
    ·exact hd
    ·exact hd.symm
    ·exact(hne rfl).elim
 have hcomp_card3:∀C∈Comps,C.card=3 → (IsDisjSet C∧HasCol C 1)∨(HasClq C 2∧HasCol C 2):=fun C hC h3=> by
  by_cases hd:IsDisjSet C
  ·exact Or.inl ⟨hd,hasCol_one_of_disj hd⟩
  ·right
   dsimp only[IsDisjSet]at hd;push Not at hd;obtain⟨A,hA,B,hB,hAB,hnd⟩:=hd
   have hK2:HasClq C 2:=⟨{A,B},fun X hX=> by simp at hX;rcases hX with rfl|rfl<;> assumption,Finset.card_pair hAB,
    fun X hX Y hY hne=> by simp at hX hY;rcases hX with rfl | rfl<;> rcases hY with rfl|rfl
                           · exact(hne rfl).elim
                           · obtain⟨z,hz1,hz2⟩:=Finset.not_disjoint_iff.mp hnd;exact⟨z,Finset.mem_inter.mpr ⟨hz1,hz2⟩⟩
                           · obtain⟨z,hz1,hz2⟩:=Finset.not_disjoint_iff.mp hnd;exact⟨z,Finset.mem_inter.mpr ⟨hz2,hz1⟩⟩
                           · exact(hne rfl).elim⟩
   obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hC
   obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hA;obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp hB
   obtain⟨hxv,hxc⟩:=(Finset.mem_filter.mp hx).2;obtain⟨hyv,hyc⟩:=(Finset.mem_filter.mp hy).2
   obtain⟨p⟩:=SimpleGraph.ConnectedComponent.eq.mp (hxc.trans hyc.symm)
   have hxy_ne:(⟨x,hxv⟩:↑((⊤:G.Subgraph).deleteVerts (S:Set ↑(L3 L))).verts)≠⟨y,hyv⟩:=
    fun h=> hAB (congrArg (fun z=> z.1.1) h)
   cases p with
   | nil=> exact(hxy_ne rfl).elim
   | @cons _ z _ hadj _=>
    have hzC:z.1.1∈compSet c:=Finset.mem_image.mpr ⟨z.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.2,
     (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans hxc⟩,rfl⟩
    have hxz:x.1≠z.1.1:=fun h=> hadj.ne (Subtype.ext (Subtype.ext h))
    have h2col:=hasCol_of_exists_disj_pair x.1 z.1.1 hA hzC hxz ((hG_adj x z.1).mp (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2)
    rw[h3]at h2col;exact⟨hK2,h2col⟩
 classical
 let om:Finset (Finset (Fin 13)) → ℕ:=fun C=>
  if HasClq C 4 then 4 else if HasClq C 3 then 3 else if HasClq C 2 then 2 else 1
 have hom_clq:∀C∈Comps,HasClq C (om C):=fun C hC=> by
  dsimp only[om];split_ifs with h4 h3 h2
  ·exact h4
  ·exact h3
  ·exact h2
  ·obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hC
   obtain⟨A,hA⟩:=hcomp_ne c
   exact⟨{A},Finset.singleton_subset_iff.mpr hA,Finset.card_singleton A,fun X hX Y hY hne=> by simp at hX hY;subst hX;subst hY;exact(hne rfl).elim⟩
 have hom_ge1:∀C∈Comps,1≤ om C:=fun C _=> by dsimp only[om];split_ifs<;> omega
 by_cases hsum7:7≤∑C∈Comps,om C
 ·obtain⟨K,hKsub,hKc,hKclq⟩:=exists_clq_of_components Comps hcomp_join hcomp_pwdisj Comps Subset.rfl om hom_clq
  exact hasClq_le ⟨K,hKsub.trans (by rw[hbiU_eq];exact Finset.sdiff_subset),hKc,hKclq⟩ hsum7
 exfalso
 have hsum_om_le6:∑C∈Comps,om C≤ 6:=by omega
 have hktot_le6:Comps.card≤ 6:=by
  have h1:Comps.card≤∑C∈Comps,om C:=by
   calc Comps.card=∑_C∈Comps,1:=by simp
     _≤∑C∈Comps,om C:=Finset.sum_le_sum hom_ge1
  omega
 let chi:Finset (Finset (Fin 13)) → ℕ:=fun C=>
  if HasCol C 1 then 1 else if HasCol C 2 then 2 else if HasCol C 3 then 3 else C.card
 have hchi_col:∀C∈Comps,HasCol C (chi C):=fun C _=> by
  dsimp only[chi];split_ifs with h1 h2 h3
  ·exact h1
  ·exact h2
  ·exact h3
  ·exact hasCol_of_card_le C le_rfl
 have hsum_chi_ge7:7≤ s+∑C∈Comps,chi C:=by
  by_contra hlt
  have hScol:HasCol (S.image Subtype.val) s:=hasCol_of_card_le _ (by rw[Finset.card_image_of_injective _ Subtype.val_injective])
  have hRcol:HasCol (Comps.biUnion id) (∑C∈Comps,chi C):=hasCol_biUnion Comps id chi hchi_col
  have hu:=hasCol_union hScol hRcol
  rw[hbiU_eq,Finset.union_sdiff_of_subset (fun B hB=> by obtain⟨x,_,rfl⟩:=Finset.mem_image.mp hB;exact x.2)]at hu
  exact hno6 (hasCol_mono hu (by omega))
 have hR_card:∀I⊆Comps,((Comps \ I).biUnion id).card=∑C∈Comps \ I,C.card:=fun I _=>
  Finset.card_biUnion (fun C₁ h1 C₂ h2 hne=> hcomp_pwdisj C₁ (Finset.mem_sdiff.mp h1).1 C₂ (Finset.mem_sdiff.mp h2).1 hne)
 have hR_disj:∀I⊆Comps,Disjoint (I.biUnion id) ((Comps \ I).biUnion id):=fun I hI=> by
  rw[Finset.disjoint_left];intro B h1 h2
  obtain⟨C₁,hC1,hBC1⟩:=Finset.mem_biUnion.mp h1
  obtain⟨C₂,hC2,hBC2⟩:=Finset.mem_biUnion.mp h2
  have hne:C₁≠C₂:=fun h=> (Finset.mem_sdiff.mp hC2).2 (h▸hC1)
  exact Finset.disjoint_left.mp (hcomp_pwdisj C₁ (hI hC1) C₂ (Finset.mem_sdiff.mp hC2).1 hne) hBC1 hBC2
 have hR_meet:∀I⊆Comps,∀A∈I.biUnion id,∀B∈(Comps \ I).biUnion id,(A∩B).Nonempty:=fun I hI A hA B hB=> by
  obtain⟨C₁,hC1,hAC1⟩:=Finset.mem_biUnion.mp hA
  obtain⟨C₂,hC2,hBC2⟩:=Finset.mem_biUnion.mp hB
  have hne:C₁≠C₂:=fun h=> (Finset.mem_sdiff.mp hC2).2 (h▸hC1)
  exact hcomp_join C₁ (hI hC1) C₂ (Finset.mem_sdiff.mp hC2).1 hne A hAC1 B hBC2
 have hK4_join:∀I⊆Comps,4≤∑C∈I,om C →∑C∈Comps \ I,C.card≤ 4:=fun I hI h4=> by
  obtain⟨K,hKsub,hK4,hKclq⟩:=hasClq_le (exists_clq_of_components Comps hcomp_join hcomp_pwdisj I hI om (fun C hC=> hom_clq C (hI hC))) h4
  set R:=(Comps \ I).biUnion id
  have hKsubL:K⊆L3 L:=hKsub.trans (Finset.biUnion_subset.mpr fun C hC=> hcomp_sub C (hI hC))
  have hRsubL:R⊆L3 L:=Finset.biUnion_subset.mpr fun C hC=> hcomp_sub C (Finset.mem_sdiff.mp hC).1
  have hKR:Disjoint K R:=Disjoint.mono_left hKsub (hR_disj I hI)
  have hKR_sub:K∪R⊆L3 L:=Finset.union_subset hKsubL hRsubL
  have hres:=K4_join_bound L hlin hW12 K R hKsubL hRsubL hKR hK4 hKclq
   (fun C hC A hA=> by rw[Finset.inter_comm];exact hR_meet I hI A (hKsub hA) C hC)
   (fun B hB=> hsz34 B (hKR_sub hB)) ((Finset.card_le_card (Finset.filter_subset_filter _ hKR_sub)).trans h4le1)
  rw[hR_card I hI]at hres;exact hres
 have hK3_join:∀I⊆Comps,3≤∑C∈I,om C →
   ∑C∈Comps \ I,C.card≤ 6∧
   (∑C∈Comps \ I,C.card=6 →∃C∈Comps \ I,∑C'∈(Comps \ I).erase C,C'.card≤ 2):=fun I hI h3=> by
  obtain⟨K,hKsub,hK3,hKclq⟩:=hasClq_le (exists_clq_of_components Comps hcomp_join hcomp_pwdisj I hI om (fun C hC=> hom_clq C (hI hC))) h3
  set R:=(Comps \ I).biUnion id
  have hKsubL:K⊆L3 L:=hKsub.trans (Finset.biUnion_subset.mpr fun C hC=> hcomp_sub C (hI hC))
  have hRsubL:R⊆L3 L:=Finset.biUnion_subset.mpr fun C hC=> hcomp_sub C (Finset.mem_sdiff.mp hC).1
  have hKR:Disjoint K R:=Disjoint.mono_left hKsub (hR_disj I hI)
  have hKR_sub:K∪R⊆L3 L:=Finset.union_subset hKsubL hRsubL
  have hres:=K3_join_bound L hlin hW12 K R hKsubL hRsubL hKR hK3 hKclq
   (fun C hC A hA=> by rw[Finset.inter_comm];exact hR_meet I hI A (hKsub hA) C hC)
   (fun B hB=> hsz34 B (hKR_sub hB)) ((Finset.card_le_card (Finset.filter_subset_filter _ hKR_sub)).trans h4le1)
  rw[hR_card I hI]at hres
  refine⟨hres.1,fun h6=> ?_⟩
  obtain⟨B0,hB0R,hdeg2⟩:=hres.2.1 h6
  obtain⟨C0,hC0,hB0C0⟩:=Finset.mem_biUnion.mp hB0R
  refine⟨C0,hC0,?_⟩
  have hsub:((Comps \ I).erase C0).biUnion id⊆InterGraph R B0:=by
   intro B' hB';obtain⟨C',hC',hB'C'⟩:=Finset.mem_biUnion.mp hB'
   have hC's:=Finset.mem_of_mem_erase hC';have hC'ne:=Finset.ne_of_mem_erase hC'
   refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq=> Finset.disjoint_left.mp
    (hcomp_pwdisj C' (Finset.mem_sdiff.mp hC's).1 C0 (Finset.mem_sdiff.mp hC0).1 hC'ne) hB'C' (heq▸hB0C0),
    Finset.mem_biUnion.mpr ⟨C',hC's,hB'C'⟩⟩,
    hcomp_join C' (Finset.mem_sdiff.mp hC's).1 C0 (Finset.mem_sdiff.mp hC0).1 hC'ne B' hB'C' B0 hB0C0⟩
  have hc:=(Finset.card_le_card hsub).trans hdeg2
  have hcard_er:=Finset.card_biUnion (s:=(Comps \ I).erase C0) (t:=id)
   (fun C₁ h1 C₂ h2 hne=> hcomp_pwdisj C₁ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h1)).1
    C₂ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h2)).1 hne)
  rw[hcard_er]at hc
  exact hc
 have hK5_3ind:∀I⊆Comps,5≤∑C∈I,om C →∀C∈Comps \ I,¬(C.card=3∧IsDisjSet C):=fun I hI h5 C hC ⟨hC3,hCd⟩=> by
  obtain⟨K,hKsub,hK5,hKclq⟩:=hasClq_le (exists_clq_of_components Comps hcomp_join hcomp_pwdisj I hI om (fun X hX=> hom_clq X (hI hX))) h5
  have hKsubL:K⊆L3 L:=hKsub.trans (Finset.biUnion_subset.mpr fun X hX=> hcomp_sub X (hI hX))
  have hCsubL:C⊆L3 L:=hcomp_sub C (Finset.mem_sdiff.mp hC).1
  have hKC:Disjoint K C:=Disjoint.mono hKsub (Finset.subset_biUnion_of_mem id hC) (hR_disj I hI)
  have hKC_sub:K∪C⊆L3 L:=Finset.union_subset hKsubL hCsubL
  exact no_K5_join_3K1 L hlin hW12 K C hKsubL hCsubL hKC hK5 hC3 hKclq hCd
   (fun A hA X hX=> hR_meet I hI A (hKsub hA) X (Finset.mem_biUnion.mpr ⟨C,hC,hX⟩))
   (fun B hB=> hsz34 B (hKC_sub hB)) ((Finset.card_le_card (Finset.filter_subset_filter _ hKC_sub)).trans h4le1)
 have hK2_11:m=11 →∀I⊆Comps,2≤∑C∈I,om C →∑C∈Comps \ I,C.card≤ 7:=fun hm11 I hI h2=> by
  obtain⟨K,hKsub,hK2,hKclq⟩:=hasClq_le (exists_clq_of_components Comps hcomp_join hcomp_pwdisj I hI om (fun X hX=> hom_clq X (hI hX))) h2
  obtain⟨A,B,hAB,hKeq⟩:=Finset.card_eq_two.mp hK2
  have hAK:A∈K:=(hKeq▸by simp);have hBK:B∈K:=hKeq▸by simp
  set R:=(Comps \ I).biUnion id
  have hKsubL:K⊆L3 L:=hKsub.trans (Finset.biUnion_subset.mpr fun X hX=> hcomp_sub X (hI hX))
  have hRsubL:R⊆L3 L:=Finset.biUnion_subset.mpr fun X hX=> hcomp_sub X (Finset.mem_sdiff.mp hX).1
  have hKR:Disjoint K R:=Disjoint.mono_left hKsub (hR_disj I hI)
  have hres:=K2_join_bound_all3 L hlin hW12 A B (hKsubL hAK) (hKsubL hBK) hAB (hKclq A hAK B hBK hAB)
   (hm11_all3 hm11 A (hKsubL hAK)) (hm11_all3 hm11 B (hKsubL hBK)) R hRsubL
   (fun h=> Finset.disjoint_left.mp hKR hAK h) (fun h=> Finset.disjoint_left.mp hKR hBK h)
   (fun X hX=> hm11_all3 hm11 X (hRsubL hX))
   (fun X hX=> by rw[Finset.inter_comm];exact hR_meet I hI A (hKsub hAK) X hX)
   (fun X hX=> by rw[Finset.inter_comm];exact hR_meet I hI B (hKsub hBK) X hX)
  rw[hR_card I hI]at hres;exact hres
 have hcard_pos:∀C∈Comps,1≤ C.card:=fun C hC=> by
  obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hC;exact Finset.card_pos.mpr (hcomp_ne c)
 have hchi_le1_of_12:∀C∈Comps,C.card≤ 2 → chi C=1:=fun C hC hle=> by
  have hpos:=hcard_pos C hC
  have h1:HasCol C 1:=by
   have:C.card=1∨C.card=2:=by omega
   rcases this with h1|h2
   ·exact hasCol_of_card_le C (by omega)
   ·exact hasCol_one_of_disj (hcomp_card2_disj C hC h2)
  dsimp only[chi];rw[if_pos h1]
 have hcard3_prop:∀C∈Comps,C.card=3 → (om C=1∧chi C=1∧IsDisjSet C)∨(2≤ om C∧chi C≤ 2):=fun C hC h3=> by
  rcases hcomp_card3 C hC h3 with⟨hd,h1⟩|⟨hK2,h2⟩
  ·left;refine⟨?_,by dsimp only[chi];rw[if_pos h1],hd⟩
   have hno2:¬HasClq C 2:=fun⟨K,hKs,hKc,hKclq⟩=> by
    obtain⟨A,B,hAB,hKeq⟩:=Finset.card_eq_two.mp hKc
    obtain⟨z,hz⟩:=hKclq A (hKeq▸by simp) B (hKeq▸by simp) hAB
    exact Finset.disjoint_left.mp (hd A (hKs (hKeq▸by simp)) B (hKs (hKeq▸by simp)) hAB) (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
   have hno3:¬HasClq C 3:=fun h=> hno2 (hasClq_le h (by omega))
   have hno4:¬HasClq C 4:=fun h=> hno2 (hasClq_le h (by omega))
   dsimp only[om];simp[hno4,hno3,hno2]
  ·right;refine⟨?_,?_⟩
   ·dsimp only[om];split_ifs<;> omega
   ·dsimp only[chi];split_ifs<;> omega
 have hcard4_prop:∀C∈Comps,C.card=4 → (om C=1∧chi C=1)∨(2≤ om C∧chi C≤ 3)∨(om C=4):=fun C _ h4=> by
  rcases classify_card4 C h4 with⟨_,h1⟩|⟨hK2,h3⟩|⟨hK4,_⟩
  ·left;refine⟨?_,by dsimp only[chi];rw[if_pos h1]⟩
   have hno2:¬HasClq C 2:=fun⟨K,hKs,hKc,hKclq⟩=> by
    obtain⟨A,B,hAB,hKeq⟩:=Finset.card_eq_two.mp hKc
    obtain⟨f,hf⟩:=h1
    have:=hf ⟨A,hKs (hKeq▸by simp)⟩ ⟨B,hKs (hKeq▸by simp)⟩ (fun h=> hAB (congrArg Subtype.val h)) (hKclq A (hKeq▸by simp) B (hKeq▸by simp) hAB)
    exact this (Subsingleton.elim _ _)
   have hno3:¬HasClq C 3:=fun h=> hno2 (hasClq_le h (by omega))
   have hno4:¬HasClq C 4:=fun h=> hno2 (hasClq_le h (by omega))
   dsimp only[om];simp[hno4,hno3,hno2]
  ·right;left;exact⟨by dsimp only[om];split_ifs<;> omega,by dsimp only[chi];split_ifs<;> omega⟩
  ·right;right;dsimp only[om];rw[if_pos hK4]
 have hcard5_prop:∀C∈Comps,C.card=5 → (chi C≤ 2)∨(3≤ om C∧chi C≤ 3)∨(HasC5Disj C∧2≤ om C∧chi C≤ 3)∨(om C=4):=fun C _ h5=> by
  rcases classify_card5 C h5 with h2|⟨hK3,h3⟩|⟨hc5,hK2,h3⟩|hK4
  ·left;dsimp only[chi];split_ifs<;> omega
  ·right;left;exact⟨by dsimp only[om];split_ifs<;> omega,by dsimp only[chi];split_ifs<;> omega⟩
  ·right;right;left;exact⟨hc5,by dsimp only[om];split_ifs<;> omega,by dsimp only[chi];split_ifs<;> omega⟩
  ·right;right;right;dsimp only[om];rw[if_pos hK4]
 have ho_le_k:o≤ Comps.card:=Finset.card_le_card (Finset.filter_subset _ _)
 have hktot_ge3:3≤ Comps.card:=by omega
 have hktot_cases:Comps.card=3∨Comps.card=4∨Comps.card=5∨Comps.card=6:=by omega
 rcases hktot_cases with hk3|hk4|hk5|hk6
 ·
  have hm11:m=11:=by omega
  have hs0:s=0:=by omega
  have ho3:o=3:=by omega
  have hall_odd:∀C∈Comps,Odd C.card:=fun C hC=> by
   have heq:OddC=Comps:=Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
   rw[← heq]at hC;exact(Finset.mem_filter.mp hC).2
  obtain⟨C1,C2,C3,h12,h13,h23,hCeq⟩:=Finset.card_eq_three.mp hk3
  have hC1:C1∈Comps:=(hCeq▸by simp);have hC2:C2∈Comps:=(hCeq▸by simp);have hC3:C3∈Comps:=hCeq▸by simp
  have hsum11:C1.card+C2.card+C3.card=11:=by
   rw[hCeq,Finset.sum_insert (by simp[h12,h13]),Finset.sum_pair h23]at hsum_card;omega
  have hchi7:7≤ chi C1+chi C2+chi C3:=by
   rw[hCeq,Finset.sum_insert (by simp[h12,h13]),Finset.sum_pair h23]at hsum_chi_ge7;omega
  have hom6:om C1+om C2+om C3≤ 6:=by
   rw[hCeq,Finset.sum_insert (by simp[h12,h13]),Finset.sum_pair h23]at hsum_om_le6;omega
  have hkill3:∀A B D:Finset (Finset (Fin 13)),Comps={A,B,D} → A≠B → A≠D → B≠D →
    A.card≥ B.card → B.card≥ D.card → False:=fun A B D hEq hAB hAD hBD hge1 hge2=> by
   have hA:A∈Comps:=(hEq▸by simp);have hB:B∈Comps:=(hEq▸by simp);have hD:D∈Comps:=hEq▸by simp
   have hsum:A.card+B.card+D.card=11:=by
    rw[hEq,Finset.sum_insert (by simp[hAB,hAD]),Finset.sum_pair hBD]at hsum_card;omega
   have hchi:7≤ chi A+chi B+chi D:=by
    rw[hEq,Finset.sum_insert (by simp[hAB,hAD]),Finset.sum_pair hBD]at hsum_chi_ge7;omega
   have hAodd:=hall_odd A hA;have hBodd:=hall_odd B hB;have hDodd:=hall_odd D hD
   have hAp:=hcard_pos A hA;have hBp:=hcard_pos B hB;have hDp:=hcard_pos D hD
   have hcases:(A.card=9∧B.card=1∧D.card=1)∨(A.card=7∧B.card=3∧D.card=1)∨
     (A.card=5∧B.card=5∧D.card=1)∨(A.card=5∧B.card=3∧D.card=3):=by
    rcases hAodd with⟨ka,hka⟩;rcases hBodd with⟨kb,hkb⟩;rcases hDodd with⟨kd,hkd⟩;omega
   rcases hcases with⟨h9,h1,h1'⟩|⟨h7,h3,h1⟩|⟨h5,h5',h1⟩|⟨h5,h3,h3'⟩
   ·
    have hI:({B,D}:Finset _)⊆Comps:=fun X hX=> by simp at hX;rcases hX with rfl|rfl<;> assumption
    have h2:2≤∑X∈({B,D}:Finset _),om X:=by rw[Finset.sum_pair hBD];have:=hom_ge1 B hB;have:=hom_ge1 D hD;omega
    have hle7:=hK2_11 hm11 {B,D} hI h2
    have hsd:Comps \ {B,D}={A}:=by
     ext X;rw[hEq];simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
     constructor
     ·rintro⟨rfl | rfl | rfl,hnot⟩;rfl;exact(hnot (Or.inl rfl)).elim;exact(hnot (Or.inr rfl)).elim
     ·rintro rfl;exact⟨Or.inl rfl,by simp[hAB,hAD]⟩
    rw[hsd,Finset.sum_singleton]at hle7;omega
   ·
    rcases hcard3_prop B hB h3 with⟨_,_,hBd⟩|⟨hBom2,_⟩
    ·obtain⟨E,hDeq⟩:=Finset.card_eq_one.mp h1
     have hED:E∈D:=hDeq▸Finset.mem_singleton_self E
     have h6:=no_7_3_1 L hlin E (hcomp_sub D hD hED) (hm11_all3 hm11 E (hcomp_sub D hD hED))
      B (hcomp_sub B hB) h3 (fun X hX=> hm11_all3 hm11 X (hcomp_sub B hB hX)) hBd
      (fun X hX=> hcomp_join D hD B hB hBD.symm E hED X hX)
      A (hcomp_sub A hA) (fun X hX=> hm11_all3 hm11 X (hcomp_sub A hA hX))
      (fun X hX heq=> Finset.disjoint_left.mp (hcomp_pwdisj A hA D hD hAD) hX (heq▸hED))
      (hcomp_pwdisj A hA B hB hAB)
      (fun X hX=> hcomp_join A hA D hD hAD X hX E hED)
      (fun X hX Y hY=> hcomp_join A hA B hB hAB X hX Y hY)
     omega
    ·have hI:({B,D}:Finset _)⊆Comps:=fun X hX=> by simp at hX;rcases hX with rfl|rfl<;> assumption
     have h3o:3≤∑X∈({B,D}:Finset _),om X:=by rw[Finset.sum_pair hBD];have:=hom_ge1 D hD;omega
     have hle6:=(hK3_join {B,D} hI h3o).1
     have hsd:Comps \ {B,D}={A}:=by
      ext X;rw[hEq];simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      constructor
      ·rintro⟨rfl | rfl | rfl,hnot⟩;rfl;exact(hnot (Or.inl rfl)).elim;exact(hnot (Or.inr rfl)).elim
      ·rintro rfl;exact⟨Or.inl rfl,by simp[hAB,hAD]⟩
     rw[hsd,Finset.sum_singleton]at hle6;omega
   ·
    have hDchi:chi D=1:=hchi_le1_of_12 D hD (by omega)
    have hno_om3:∀X Y:Finset (Finset (Fin 13)),X∈Comps → Y∈Comps → Comps={X,Y,D} →
      X≠Y → X≠D → Y≠D → Y.card=5 → 3≤ om X → False:=fun X Y hX hY hEq' hXY hXD hYD hY5 hX3=> by
     have hI:({X,D}:Finset _)⊆Comps:=fun Z hZ=> by simp at hZ;rcases hZ with rfl|rfl<;> assumption
     have h4o:4≤∑Z∈({X,D}:Finset _),om Z:=by rw[Finset.sum_pair hXD];have:=hom_ge1 D hD;omega
     have hle4:=hK4_join {X,D} hI h4o
     have hsd:Comps \ {X,D}={Y}:=by
      ext Z;rw[hEq'];simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      constructor
      ·rintro⟨rfl | rfl | rfl,hnot⟩;exact(hnot (Or.inl rfl)).elim;rfl;exact(hnot (Or.inr rfl)).elim
      ·rintro rfl;exact⟨Or.inr (Or.inl rfl),by simp[hXY.symm,hYD]⟩
     rw[hsd,Finset.sum_singleton]at hle4;omega
    have hEq_sym:Comps={B,A,D}:=by rw[hEq];ext X;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩
    rcases hcard5_prop A hA h5 with hA2|⟨hA3,_⟩|⟨hAC5,_,hA3⟩|hA4
    ·rcases hcard5_prop B hB h5' with hB2|⟨hB3,_⟩|⟨_,_,hB3⟩|hB4
     ·omega
     ·exact hno_om3 B A hB hA hEq_sym hAB.symm hBD hAD h5 hB3
     ·omega
     ·exact hno_om3 B A hB hA hEq_sym hAB.symm hBD hAD h5 (by omega)
    ·exact hno_om3 A B hA hB hEq hAB hAD hBD h5' hA3
    ·rcases hcard5_prop B hB h5' with hB2|⟨hB3,_⟩|⟨hBC5,_,_⟩|hB4
     ·omega
     ·exact hno_om3 B A hB hA hEq_sym hAB.symm hBD hAD h5 hB3
     ·
      obtain⟨E,hDeq⟩:=Finset.card_eq_one.mp h1
      have hED:E∈D:=hDeq▸Finset.mem_singleton_self E
      obtain⟨C1',hC1inj,hC1m,hC1d⟩:=hAC5
      obtain⟨C2',_,hC2m,hC2d⟩:=hBC5
      exact no_C5_join_C5_join_K1 L hlin E (hcomp_sub D hD hED) (hm11_all3 hm11 E (hcomp_sub D hD hED))
       C1' C2' (fun i=> hcomp_sub A hA (hC1m i)) (fun i=> hcomp_sub B hB (hC2m i))
       (fun i=> hm11_all3 hm11 _ (hcomp_sub A hA (hC1m i))) (fun i=> hm11_all3 hm11 _ (hcomp_sub B hB (hC2m i)))
       hC1d hC2d hC1inj
       (fun i heq=> Finset.disjoint_left.mp (hcomp_pwdisj A hA D hD hAD) (hC1m i) (heq▸hED))
       (fun i heq=> Finset.disjoint_left.mp (hcomp_pwdisj B hB D hD hBD) (hC2m i) (heq▸hED))
       (fun i=> hcomp_join A hA D hD hAD _ (hC1m i) E hED)
       (fun i=> hcomp_join B hB D hD hBD _ (hC2m i) E hED)
       (fun i j=> hcomp_join A hA B hB hAB _ (hC1m i) _ (hC2m j))
     ·exact hno_om3 B A hB hA hEq_sym hAB.symm hBD hAD h5 (by omega)
    ·exact hno_om3 A B hA hB hEq hAB hAD hBD h5' (by omega)
   ·
    have hA_no4:om A≠4:=fun h4=> by
     have hle4:=hK4_join {A} (Finset.singleton_subset_iff.mpr hA) (by simp[h4])
     have hsd:Comps \ {A}={B,D}:=by
      ext X;rw[hEq];simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      constructor
      ·rintro⟨rfl | rfl | rfl,hnot⟩;exact(hnot rfl).elim;exact Or.inl rfl;exact Or.inr rfl
      ·rintro (rfl | rfl);exact⟨Or.inr (Or.inl rfl),hAB.symm⟩;exact⟨Or.inr (Or.inr rfl),hAD.symm⟩
     rw[hsd,Finset.sum_pair hBD]at hle4;omega
    have hAchi:chi A≤ 3:=by rcases hcard5_prop A hA h5 with h|⟨_,h⟩|⟨_,_,h⟩|h<;> omega
    rcases hcard3_prop B hB h3 with⟨_,hB1,_⟩|⟨hBom2,hB2⟩
    ·rcases hcard3_prop D hD h3' with⟨_,hD1,_⟩|⟨_,hD2⟩<;> omega
    ·rcases hcard3_prop D hD h3' with⟨_,hD1,_⟩|⟨hDom2,_⟩
     ·omega
     ·have hI:({B,D}:Finset _)⊆Comps:=fun X hX=> by simp at hX;rcases hX with rfl|rfl<;> assumption
      have hle4:=hK4_join {B,D} hI (by rw[Finset.sum_pair hBD];omega)
      have hsd:Comps \ {B,D}={A}:=by
       ext X;rw[hEq];simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
       constructor
       ·rintro⟨rfl | rfl | rfl,hnot⟩;rfl;exact(hnot (Or.inl rfl)).elim;exact(hnot (Or.inr rfl)).elim
       ·rintro rfl;exact⟨Or.inl rfl,by simp[hAB,hAD]⟩
      rw[hsd,Finset.sum_singleton]at hle4;omega
  by_cases h12c:C1.card≥ C2.card
  ·by_cases h23c:C2.card≥ C3.card
   ·exact hkill3 C1 C2 C3 hCeq h12 h13 h23 h12c h23c
   ·by_cases h13c:C1.card≥ C3.card
    ·exact hkill3 C1 C3 C2 (by rw[hCeq];ext X;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) h13 h12 h23.symm h13c (by omega)
    ·exact hkill3 C3 C1 C2 (by rw[hCeq];ext X;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) h13.symm h23.symm h12 (by omega) h12c
  ·by_cases h13c:C1.card≥ C3.card
   ·exact hkill3 C2 C1 C3 (by rw[hCeq];ext X;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) h12.symm h23 h13 (by omega) h13c
   ·by_cases h23c:C2.card≥ C3.card
    ·exact hkill3 C2 C3 C1 (by rw[hCeq];ext X;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) h23 h12.symm h13.symm h23c (by omega)
    ·exact hkill3 C3 C2 C1 (by rw[hCeq];ext X;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) h23.symm h13.symm h12.symm (by omega) (by omega)
 ·
  have hms10:10≤ m -s:=by omega
  have hs1:s≤ 1:=by omega
  have hom_le2:∀C∈Comps,om C≤ 2:=fun C hC=> by
   by_contra hgt
   have h3:3≤ om C:=by omega
   by_cases h4:om C=4
   ·
    have hsd:Comps \ {C}=Comps.erase C:=by ext X;simp[and_comm]
    have hle4:=hK4_join {C} (Finset.singleton_subset_iff.mpr hC) (by simp[h4])
    rw[hsd]at hle4
    have hsum_er:∑X∈Comps.erase C,X.card+C.card=m -s:=by rw[add_comm,Finset.add_sum_erase _ _ hC,hsum_card]
    have hC6:6≤ C.card:=by omega
    have hI:Comps.erase C⊆Comps:=Finset.erase_subset _ _
    have h3':3≤∑X∈Comps.erase C,om X:=by
     have:(Comps.erase C).card≤∑X∈Comps.erase C,om X:=by
      calc(Comps.erase C).card=∑_X∈Comps.erase C,1:=by simp
        _≤∑X∈Comps.erase C,om X:=Finset.sum_le_sum fun X hX=> hom_ge1 X (Finset.mem_of_mem_erase hX)
     rw[Finset.card_erase_of_mem hC,hk4]at this;exact this
    have hle6:=(hK3_join (Comps.erase C) hI h3').1
    have hsd2:Comps \ Comps.erase C={C}:=by ext X;simp only[Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton,not_and];exact⟨fun⟨h1,h2⟩=> by_contra fun hne=> h2 hne h1,fun h=> ⟨h▸hC,fun hne _=> hne h⟩⟩
    rw[hsd2,Finset.sum_singleton]at hle6
    have hCeq6:C.card=6:=by omega
    have hCeven:¬Odd C.card:=by rw[hCeq6];rintro⟨k,hk⟩;omega
    have ho3:o≤ 3:=by
     have hsub:OddC⊆Comps.erase C:=fun X hX=> Finset.mem_erase.mpr ⟨fun h=> hCeven (h▸(Finset.mem_filter.mp hX).2),(Finset.mem_filter.mp hX).1⟩
     have:=Finset.card_le_card hsub;rw[Finset.card_erase_of_mem hC,hk4]at this;exact this
    have hm11:m=11:=by omega
    obtain⟨A,B,D,hAB,hAD,hBD,hEeq⟩:=Finset.card_eq_three.mp (by rw[Finset.card_erase_of_mem hC,hk4]:(Comps.erase C).card=3)
    have hAe:A∈Comps.erase C:=(hEeq▸by simp);have hBe:B∈Comps.erase C:=(hEeq▸by simp);have hDe:D∈Comps.erase C:=hEeq▸by simp
    have hAp:=hcard_pos A (Finset.mem_of_mem_erase hAe);have hBp:=hcard_pos B (Finset.mem_of_mem_erase hBe);have hDp:=hcard_pos D (Finset.mem_of_mem_erase hDe)
    have h5:A.card+B.card+D.card=5:=by rw[hEeq,Finset.sum_insert (by simp[hAB,hAD]),Finset.sum_pair hBD]at hsum_er;omega
    have hkill2:∀X Y Z:Finset (Finset (Fin 13)),Comps.erase C={X,Y,Z} → X≠Y → X≠Z → Y≠Z → 2≤ X.card → False:=
     fun X Y Z hE' hXY hXZ hYZ hX2=> by
      have hXe:X∈Comps.erase C:=by rw[hE'];simp
      have hYe:Y∈Comps.erase C:=by rw[hE'];simp
      have hZe:Z∈Comps.erase C:=by rw[hE'];simp
      have hY:Y∈Comps:=Finset.mem_of_mem_erase hYe
      have hZ:Z∈Comps:=Finset.mem_of_mem_erase hZe
      have hX:X∈Comps:=Finset.mem_of_mem_erase hXe
      have hXC:X≠C:=Finset.ne_of_mem_erase hXe
      have hYC:Y≠C:=Finset.ne_of_mem_erase hYe
      have hZC:Z≠C:=Finset.ne_of_mem_erase hZe
      have hI:({Y,Z}:Finset _)⊆Comps:=fun W hW=> by simp at hW;rcases hW with rfl|rfl<;> assumption
      have hle7:=hK2_11 hm11 {Y,Z} hI (by rw[Finset.sum_pair hYZ];have:=hom_ge1 Y hY;have:=hom_ge1 Z hZ;omega)
      have hsd3:Comps \ {Y,Z}={C,X}:=by
       ext W;simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
       constructor
       ·rintro⟨hWC,hnot⟩
        by_cases hWC':W=C;exact Or.inl hWC'
        have hWe:W∈Comps.erase C:=Finset.mem_erase.mpr ⟨hWC',hWC⟩
        rw[hE']at hWe;simp at hWe;rcases hWe with rfl|rfl|rfl
        ·exact Or.inr rfl
        ·exact(hnot (Or.inl rfl)).elim
        ·exact(hnot (Or.inr rfl)).elim
       ·rintro (rfl | rfl)
        ·exact⟨hC,by simp[hYC.symm,hZC.symm]⟩
        ·exact⟨hX,by simp[hXY,hXZ]⟩
      rw[hsd3,Finset.sum_pair hXC.symm]at hle7;omega
    by_cases hA2:2≤ A.card;exact hkill2 A B D hEeq hAB hAD hBD hA2
    by_cases hB2:2≤ B.card;exact hkill2 B A D (by rw[hEeq];ext W;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) hAB.symm hBD hAD hB2
    exact hkill2 D A B (by rw[hEeq];ext W;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) hAD.symm hBD.symm hAB (by omega)
   ·
    have hom_le4:om C≤ 4:=by dsimp only[om];split_ifs<;> omega
    have hom3:om C=3:=by omega
    obtain⟨A,B,D,hAB,hAD,hBD,hEeq⟩:=Finset.card_eq_three.mp (by rw[Finset.card_erase_of_mem hC,hk4]:(Comps.erase C).card=3)
    have hAe:A∈Comps.erase C:=(hEeq▸by simp);have hBe:B∈Comps.erase C:=(hEeq▸by simp);have hDe:D∈Comps.erase C:=hEeq▸by simp
    have hAC:A≠C:=Finset.ne_of_mem_erase hAe;have hBC:B≠C:=Finset.ne_of_mem_erase hBe;have hDC:D≠C:=Finset.ne_of_mem_erase hDe
    have hA:A∈Comps:=Finset.mem_of_mem_erase hAe;have hB:B∈Comps:=Finset.mem_of_mem_erase hBe;have hD:D∈Comps:=Finset.mem_of_mem_erase hDe
    have hpair_le4:∀X Y Z:Finset (Finset (Fin 13)),Comps.erase C={X,Y,Z} → X≠Y → X≠Z → Y≠Z → Y.card+Z.card≤ 4:=
     fun X Y Z hE' hXY hXZ hYZ=> by
      have hXe:X∈Comps.erase C:=by rw[hE'];simp
      have hYe:Y∈Comps.erase C:=by rw[hE'];simp
      have hZe:Z∈Comps.erase C:=by rw[hE'];simp
      have hX:X∈Comps:=Finset.mem_of_mem_erase hXe
      have hY:Y∈Comps:=Finset.mem_of_mem_erase hYe
      have hZ:Z∈Comps:=Finset.mem_of_mem_erase hZe
      have hXC:X≠C:=Finset.ne_of_mem_erase hXe
      have hYC:Y≠C:=Finset.ne_of_mem_erase hYe
      have hZC:Z≠C:=Finset.ne_of_mem_erase hZe
      have hle4:=hK4_join {C,X} (fun W hW=> by simp at hW;rcases hW with rfl|rfl<;> assumption)
       (by rw[Finset.sum_pair hXC.symm];have:=hom_ge1 X hX;omega)
      have hsd:Comps \ {C,X}={Y,Z}:=by
       ext W;simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
       constructor
       ·rintro⟨hWC,hnot⟩
        have hWe:W∈Comps.erase C:=Finset.mem_erase.mpr ⟨fun h=> hnot (Or.inl h),hWC⟩
        rw[hE']at hWe;simp at hWe;rcases hWe with rfl|rfl|rfl
        ·exact(hnot (Or.inr rfl)).elim
        ·exact Or.inl rfl
        ·exact Or.inr rfl
       ·rintro (rfl | rfl)
        ·exact⟨hY,by simp[hYC,hXY.symm]⟩
        ·exact⟨hZ,by simp[hZC,hXZ.symm]⟩
      rw[hsd,Finset.sum_pair hYZ]at hle4;exact hle4
    have hBD4:=hpair_le4 A B D hEeq hAB hAD hBD
    have hAD4:=hpair_le4 B A D (by rw[hEeq];ext W;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) hAB.symm hBD hAD
    have hAB4:=hpair_le4 D A B (by rw[hEeq];ext W;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) hAD.symm hBD.symm hAB
    have hC6:C.card≤ 6:=by
     have hI:Comps.erase C⊆Comps:=Finset.erase_subset _ _
     have h3':3≤∑X∈Comps.erase C,om X:=by
      rw[hEeq,Finset.sum_insert (by simp[hAB,hAD]),Finset.sum_pair hBD]
      have:=hom_ge1 A hA;have:=hom_ge1 B hB;have:=hom_ge1 D hD;omega
     have hle6:=(hK3_join (Comps.erase C) hI h3').1
     have hsd:Comps \ Comps.erase C={C}:=by ext X;simp only[Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton,not_and];exact⟨fun⟨h1,h2⟩=> by_contra fun hne=> h2 hne h1,fun h=> ⟨h▸hC,fun hne _=> hne h⟩⟩
     rw[hsd,Finset.sum_singleton]at hle6;exact hle6
    have hsum_er:C.card+A.card+B.card+D.card=m -s:=by
     have h1:=Finset.add_sum_erase Comps Finset.card hC
     rw[hsum_card,hEeq,Finset.sum_insert (by simp[hAB,hAD]),Finset.sum_pair hBD]at h1;omega
    have hAp:=hcard_pos A hA;have hBp:=hcard_pos B hB;have hDp:=hcard_pos D hD
    have hno3_in:∀X∈Comps.erase C,X.card≠3:=fun X hXe hX3=> by
     have hX:X∈Comps:=Finset.mem_of_mem_erase hXe
     have hXC:X≠C:=Finset.ne_of_mem_erase hXe
     have hI:Comps.erase X⊆Comps:=Finset.erase_subset _ _
     have h5o:5≤∑Y∈Comps.erase X,om Y:=by
      have hC_in:C∈Comps.erase X:=Finset.mem_erase.mpr ⟨hXC.symm,hC⟩
      have h1:=Finset.add_sum_erase (Comps.erase X) om hC_in
      have h2:((Comps.erase X).erase C).card≤∑Y∈(Comps.erase X).erase C,om Y:=by
       calc((Comps.erase X).erase C).card=∑_Y∈(Comps.erase X).erase C,1:=by simp
         _≤∑Y∈(Comps.erase X).erase C,om Y:=Finset.sum_le_sum fun Y hY=> hom_ge1 Y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY))
      rw[Finset.card_erase_of_mem hC_in,Finset.card_erase_of_mem hX,hk4]at h2;omega
     have hX_in_sd:X∈Comps \ Comps.erase X:=Finset.mem_sdiff.mpr ⟨hX,Finset.notMem_erase _ _⟩
     rcases hcard3_prop X hX hX3 with⟨_,_,hXd⟩|⟨hXom2,_⟩
     ·exact hK5_3ind (Comps.erase X) hI h5o X hX_in_sd ⟨hX3,hXd⟩
     ·have h1:=Finset.add_sum_erase Comps om hX;omega
    have hA_ne3:=hno3_in A hAe;have hB_ne3:=hno3_in B hBe;have hD_ne3:=hno3_in D hDe
    have hpar_le:∀X∈Comps.erase C,X.card+(if Odd X.card then 1 else 0)=2:=fun X hXe=> by
     have hXp:=hcard_pos X (Finset.mem_of_mem_erase hXe)
     have hXne3:=hno3_in X hXe
     have hXle2:X.card≤ 2:=by
      rw[hEeq]at hXe;simp at hXe;rcases hXe with rfl|rfl|rfl<;> omega
     have:X.card=1∨X.card=2:=by omega
     rcases this with h|h<;> simp[h,Nat.odd_iff]
    have hodd_sum:o=(if Odd C.card then 1 else 0)+(if Odd A.card then 1 else 0)+
      (if Odd B.card then 1 else 0)+(if Odd D.card then 1 else 0):=by
     have h1:o=∑X∈Comps,if Odd X.card then 1 else 0:=by rw[← Finset.card_filter]
     rw[h1,← Finset.add_sum_erase _ _ hC,hEeq,Finset.sum_insert (by simp[hAB,hAD]),Finset.sum_pair hBD];omega
    have hA2:=hpar_le A hAe;have hB2:=hpar_le B hBe;have hD2:=hpar_le D hDe
    have hCpar:C.card+(if Odd C.card then 1 else 0)≤ 6:=by
     rcases Nat.even_or_odd C.card with⟨k,hk⟩|⟨k,hk⟩
     ·split_ifs with ho
      ·rw[Nat.odd_iff]at ho;omega
      ·omega
     ·split_ifs with ho
      ·omega
      ·exfalso;exact ho ⟨k,hk⟩
    omega
  have hcard_le5:∀C∈Comps,C.card≤ 5:=fun C hC=> by
   by_contra hgt
   have hC6:6≤ C.card:=by omega
   have hI:Comps.erase C⊆Comps:=Finset.erase_subset _ _
   have h3':3≤∑X∈Comps.erase C,om X:=by
    have:(Comps.erase C).card≤∑X∈Comps.erase C,om X:=by
     calc(Comps.erase C).card=∑_X∈Comps.erase C,1:=by simp
       _≤∑X∈Comps.erase C,om X:=Finset.sum_le_sum fun X hX=> hom_ge1 X (Finset.mem_of_mem_erase hX)
    rw[Finset.card_erase_of_mem hC,hk4]at this;exact this
   have hle6:=(hK3_join (Comps.erase C) hI h3').1
   have hsd:Comps \ Comps.erase C={C}:=by ext X;simp only[Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton,not_and];exact⟨fun⟨h1,h2⟩=> by_contra fun hne=> h2 hne h1,fun h=> ⟨h▸hC,fun hne _=> hne h⟩⟩
   rw[hsd,Finset.sum_singleton]at hle6
   have hCeq6:C.card=6:=by omega
   have hCeven:¬Odd C.card:=by rw[hCeq6];rintro⟨k,hk⟩;omega
   have ho3:o≤ 3:=by
    have hsub:OddC⊆Comps.erase C:=fun X hX=> Finset.mem_erase.mpr ⟨fun h=> hCeven (h▸(Finset.mem_filter.mp hX).2),(Finset.mem_filter.mp hX).1⟩
    have:=Finset.card_le_card hsub;rw[Finset.card_erase_of_mem hC,hk4]at this;exact this
   have hm11:m=11:=by omega
   have hsum_er:∑X∈Comps.erase C,X.card=5:=by
    have h1:=Finset.add_sum_erase Comps Finset.card hC;rw[hsum_card]at h1;omega
   obtain⟨A,B,D,hAB,hAD,hBD,hEeq⟩:=Finset.card_eq_three.mp (by rw[Finset.card_erase_of_mem hC,hk4]:(Comps.erase C).card=3)
   have hAe:A∈Comps.erase C:=(hEeq▸by simp);have hBe:B∈Comps.erase C:=(hEeq▸by simp);have hDe:D∈Comps.erase C:=hEeq▸by simp
   have hAp:=hcard_pos A (Finset.mem_of_mem_erase hAe);have hBp:=hcard_pos B (Finset.mem_of_mem_erase hBe);have hDp:=hcard_pos D (Finset.mem_of_mem_erase hDe)
   have h5:A.card+B.card+D.card=5:=by rw[hEeq,Finset.sum_insert (by simp[hAB,hAD]),Finset.sum_pair hBD]at hsum_er;omega
   have hkill2:∀X Y Z:Finset (Finset (Fin 13)),Comps.erase C={X,Y,Z} → X≠Y → X≠Z → Y≠Z → 2≤ X.card → False:=
    fun X Y Z hE' hXY hXZ hYZ hX2=> by
     have hXe:X∈Comps.erase C:=by rw[hE'];simp
     have hYe:Y∈Comps.erase C:=by rw[hE'];simp
     have hZe:Z∈Comps.erase C:=by rw[hE'];simp
     have hY:Y∈Comps:=Finset.mem_of_mem_erase hYe
     have hZ:Z∈Comps:=Finset.mem_of_mem_erase hZe
     have hX:X∈Comps:=Finset.mem_of_mem_erase hXe
     have hXC:X≠C:=Finset.ne_of_mem_erase hXe
     have hYC:Y≠C:=Finset.ne_of_mem_erase hYe
     have hZC:Z≠C:=Finset.ne_of_mem_erase hZe
     have hI2:({Y,Z}:Finset _)⊆Comps:=fun W hW=> by simp at hW;rcases hW with rfl|rfl<;> assumption
     have hle7:=hK2_11 hm11 {Y,Z} hI2 (by rw[Finset.sum_pair hYZ];have:=hom_ge1 Y hY;have:=hom_ge1 Z hZ;omega)
     have hsd3:Comps \ {Y,Z}={C,X}:=by
      ext W;simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      constructor
      ·rintro⟨hWC,hnot⟩
       by_cases hWC':W=C;exact Or.inl hWC'
       have hWe:W∈Comps.erase C:=Finset.mem_erase.mpr ⟨hWC',hWC⟩
       rw[hE']at hWe;simp at hWe;rcases hWe with rfl|rfl|rfl
       ·exact Or.inr rfl
       ·exact(hnot (Or.inl rfl)).elim
       ·exact(hnot (Or.inr rfl)).elim
      ·rintro (rfl | rfl)
       ·exact⟨hC,by simp[hYC.symm,hZC.symm]⟩
       ·exact⟨hX,by simp[hXY,hXZ]⟩
     rw[hsd3,Finset.sum_pair hXC.symm]at hle7;omega
   by_cases hA2:2≤ A.card;exact hkill2 A B D hEeq hAB hAD hBD hA2
   by_cases hB2:2≤ B.card;exact hkill2 B A D (by rw[hEeq];ext W;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) hAB.symm hBD hAD hB2
   exact hkill2 D A B (by rw[hEeq];ext W;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) hAD.symm hBD.symm hAB (by omega)
  set N2:=Comps.filter fun C=> om C=2
  have hN2_le2:N2.card≤ 2:=by
   have h1:∑C∈Comps,om C=Comps.card+N2.card:=by
    have:∑C∈Comps,om C=∑C∈Comps,(1+if om C=2 then 1 else 0):=
     Finset.sum_congr rfl fun C hC=> by have:=hom_ge1 C hC;have:=hom_le2 C hC;split_ifs<;> omega
    rw[this,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter]
   omega
  have hchi_om1:∀C∈Comps,om C=1 → (C.card≤ 4 → chi C=1)∧(C.card=5 → chi C≤ 2):=fun C hC h1=> by
   refine⟨fun hle4=> ?_,fun h5=> ?_⟩
   ·have hpos:=hcard_pos C hC
    have:C.card≤ 2∨C.card=3∨C.card=4:=by omega
    rcases this with h|h|h
    ·exact hchi_le1_of_12 C hC h
    ·rcases hcard3_prop C hC h with⟨_,hc,_⟩|⟨h2,_⟩;exact hc;omega
    ·rcases hcard4_prop C hC h with⟨_,hc⟩|⟨h2,_⟩|h4;exact hc;omega;omega
   ·rcases hcard5_prop C hC h5 with h2|⟨h3,_⟩|⟨_,h2,_⟩|h4<;> omega
  have hchi_om2:∀C∈Comps,om C=2 → 3≤ C.card∧chi C≤ 3:=fun C hC h2=> by
   have hle5:=hcard_le5 C hC;have hpos:=hcard_pos C hC
   have hne12:¬C.card≤ 2:=fun hle=> by
    have hcol1:HasCol C 1:=by
     have:C.card=1∨C.card=2:=by omega
     rcases this with hc1|hc2
     ·exact hasCol_of_card_le C (by omega)
     ·exact hasCol_one_of_disj (hcomp_card2_disj C hC hc2)
    obtain⟨K,hKs,hK2,hKclq⟩:=h2▸hom_clq C hC
    obtain⟨A,B,hAB,hKeq⟩:=Finset.card_eq_two.mp hK2
    obtain⟨f,hf⟩:=hcol1
    exact hf ⟨A,hKs (hKeq▸by simp)⟩ ⟨B,hKs (hKeq▸by simp)⟩ (fun h=> hAB (congrArg Subtype.val h))
     (hKclq A (hKeq▸by simp) B (hKeq▸by simp) hAB) (Subsingleton.elim _ _)
   have:C.card=3∨C.card=4∨C.card=5:=by omega
   rcases this with h|h|h
   ·rcases hcard3_prop C hC h with⟨h1,_,_⟩|⟨_,hc⟩;omega;omega
   ·rcases hcard4_prop C hC h with⟨h1,_⟩|⟨_,hc⟩|h4;omega;omega;omega
   ·rcases hcard5_prop C hC h with hc|⟨h3,_⟩|⟨_,_,hc⟩|h4<;> omega
  have hN2_cases:N2.card=0∨N2.card=1∨N2.card=2:=by omega
  rcases hN2_cases with hN0|hN1|hN2
  ·
   set C5:=Comps.filter fun C=> C.card=5
   have hchi_le:∑C∈Comps,chi C≤ Comps.card+C5.card:=by
    have:∑C∈Comps,chi C≤∑C∈Comps,(1+if C.card=5 then 1 else 0):=
     Finset.sum_le_sum fun C hC=> by
      have hom1:om C=1:=by
       by_contra hne;have:=hom_ge1 C hC;have:=hom_le2 C hC
       have:C∈N2:=Finset.mem_filter.mpr ⟨hC,by omega⟩;rw[Finset.card_eq_zero.mp hN0]at this;simp at this
      have hle5:=hcard_le5 C hC;split_ifs with h5
      ·have:=(hchi_om1 C hC hom1).2 h5;omega
      ·have:=(hchi_om1 C hC hom1).1 (by omega);omega
    rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter]at this;exact this
   have hC5_ge2:2≤ C5.card:=by omega
   have hcard_ge12:Comps.card+4*C5.card≤∑C∈Comps,C.card:=by
    calc Comps.card+4*C5.card=∑C∈Comps,(1+if C.card=5 then 4 else 0):=by
          rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← Finset.sum_filter,Finset.sum_const,smul_eq_mul];dsimp only[C5];ring
      _≤∑C∈Comps,C.card:=Finset.sum_le_sum fun C hC=> by have:=hcard_pos C hC;split_ifs with h5<;> omega
   omega
  ·
   obtain⟨C0,hN2eq⟩:=Finset.card_eq_one.mp hN1
   have hC0N2:C0∈N2:=hN2eq▸Finset.mem_singleton_self C0
   have hC0:C0∈Comps:=(Finset.mem_filter.mp hC0N2).1
   have hC0om:om C0=2:=(Finset.mem_filter.mp hC0N2).2
   have hC0prop:=hchi_om2 C0 hC0 hC0om
   by_cases hex5:∃C1∈Comps.erase C0,C1.card=5
   ·
    obtain⟨C1,hC1e,hC15⟩:=hex5
    have hC1:C1∈Comps:=Finset.mem_of_mem_erase hC1e
    have hC0in:C0∈Comps.erase C1:=Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hC1e).symm,hC0⟩
    have h4o:4≤∑X∈Comps.erase C1,om X:=by
     have h1:=Finset.add_sum_erase (Comps.erase C1) om hC0in
     have h2:((Comps.erase C1).erase C0).card≤∑X∈(Comps.erase C1).erase C0,om X:=by
      calc((Comps.erase C1).erase C0).card=∑_X∈(Comps.erase C1).erase C0,1:=by simp
        _≤∑X∈(Comps.erase C1).erase C0,om X:=Finset.sum_le_sum fun X hX=> hom_ge1 X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX))
     rw[Finset.card_erase_of_mem hC0in,Finset.card_erase_of_mem hC1,hk4]at h2;omega
    have hle4:=hK4_join (Comps.erase C1) (Finset.erase_subset _ _) h4o
    have hsd:Comps \ Comps.erase C1={C1}:=by ext X;simp only[Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton,not_and];exact⟨fun⟨h1,h2⟩=> by_contra fun hne=> h2 hne h1,fun h=> ⟨h▸hC1,fun hne _=> hne h⟩⟩
    rw[hsd,Finset.sum_singleton]at hle4;omega
   ·
    push Not at hex5
    have hsum_er_chi:∑X∈Comps.erase C0,chi X=3:=by
     have h1:∀X∈Comps.erase C0,chi X=1:=fun X hXe=> by
      have hX:=Finset.mem_of_mem_erase hXe
      have hom1:om X=1:=by
       by_contra hne;have:=hom_ge1 X hX;have:=hom_le2 X hX
       have hXN2:X∈N2:=Finset.mem_filter.mpr ⟨hX,by omega⟩
       rw[hN2eq,Finset.mem_singleton]at hXN2;exact Finset.ne_of_mem_erase hXe hXN2
      exact(hchi_om1 X hX hom1).1 (by have:=hcard_le5 X hX;have:=hex5 X hXe;omega)
     rw[Finset.sum_congr rfl h1,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem hC0,hk4]
    have hsum_chi_eq:=Finset.add_sum_erase Comps chi hC0
    have hs_eq1:s=1:=by omega
    have hm11:m=11:=by omega
    have ho4:o=4:=by omega
    have hall_odd:∀X∈Comps,Odd X.card:=fun X hX=> by
     have heq:OddC=Comps:=Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
     rw[← heq]at hX;exact(Finset.mem_filter.mp hX).2
    have hC0_5:C0.card=5:=by
     have h1:=hall_odd C0 hC0;have h2:=hcard_le5 C0 hC0
     have hne3:C0.card≠3:=fun h3=> by rcases hcard3_prop C0 hC0 h3 with⟨_,hc,_⟩|⟨_,hc⟩<;> omega
     rcases h1 with⟨k,hk⟩;omega
    obtain⟨A,B,D,hAB,hAD,hBD,hEeq⟩:=Finset.card_eq_three.mp (by rw[Finset.card_erase_of_mem hC0,hk4]:(Comps.erase C0).card=3)
    have hsum5:A.card+B.card+D.card=5:=by
     have h1:=Finset.add_sum_erase Comps Finset.card hC0
     rw[hsum_card,hEeq,Finset.sum_insert (by simp[hAB,hAD]),Finset.sum_pair hBD]at h1;omega
    have hkill3:∀X Y Z:Finset (Finset (Fin 13)),Comps.erase C0={X,Y,Z} → X≠Y → X≠Z → Y≠Z → X.card=3 → False:=
     fun X Y Z hE' hXY hXZ hYZ hX3=> by
      have hXe:X∈Comps.erase C0:=by rw[hE'];simp
      have hYe:Y∈Comps.erase C0:=by rw[hE'];simp
      have hZe:Z∈Comps.erase C0:=by rw[hE'];simp
      have hY:Y∈Comps:=Finset.mem_of_mem_erase hYe
      have hZ:Z∈Comps:=Finset.mem_of_mem_erase hZe
      have hX:X∈Comps:=Finset.mem_of_mem_erase hXe
      have hXC:X≠C0:=Finset.ne_of_mem_erase hXe
      have hYC:Y≠C0:=Finset.ne_of_mem_erase hYe
      have hZC:Z≠C0:=Finset.ne_of_mem_erase hZe
      have hI:({Y,Z}:Finset _)⊆Comps:=fun W hW=> by simp at hW;rcases hW with rfl|rfl<;> assumption
      have hle7:=hK2_11 hm11 {Y,Z} hI (by rw[Finset.sum_pair hYZ];have:=hom_ge1 Y hY;have:=hom_ge1 Z hZ;omega)
      have hsd:Comps \ {Y,Z}={C0,X}:=by
       ext W;simp only[Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
       constructor
       ·rintro⟨hWC,hnot⟩
        by_cases hWC':W=C0;exact Or.inl hWC'
        have hWe:W∈Comps.erase C0:=Finset.mem_erase.mpr ⟨hWC',hWC⟩
        rw[hE']at hWe;simp at hWe;rcases hWe with rfl|rfl|rfl
        ·exact Or.inr rfl
        ·exact(hnot (Or.inl rfl)).elim
        ·exact(hnot (Or.inr rfl)).elim
       ·rintro (rfl | rfl)
        ·exact⟨hC0,by simp[hYC.symm,hZC.symm]⟩
        ·exact⟨hX,by simp[hXY,hXZ]⟩
      rw[hsd,Finset.sum_pair hXC.symm]at hle7;omega
    have hAe:A∈Comps.erase C0:=by rw[hEeq];simp
    have hBe:B∈Comps.erase C0:=by rw[hEeq];simp
    have hDe:D∈Comps.erase C0:=by rw[hEeq];simp
    have hAo:=hall_odd A (Finset.mem_of_mem_erase hAe)
    have hBo:=hall_odd B (Finset.mem_of_mem_erase hBe)
    have hDo:=hall_odd D (Finset.mem_of_mem_erase hDe)
    have h3or:A.card=3∨B.card=3∨D.card=3:=by
     rcases hAo with⟨ka,hka⟩;rcases hBo with⟨kb,hkb⟩;rcases hDo with⟨kd,hkd⟩;omega
    rcases h3or with h3|h3|h3
    ·exact hkill3 A B D hEeq hAB hAD hBD h3
    ·exact hkill3 B A D (by rw[hEeq];ext W;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) hAB.symm hBD hAD h3
    ·exact hkill3 D A B (by rw[hEeq];ext W;simp only[Finset.mem_insert,Finset.mem_singleton];exact⟨by rintro (rfl | rfl | rfl)<;> simp,by rintro (rfl | rfl | rfl)<;> simp⟩) hAD.symm hBD.symm hAB h3
  ·
   obtain⟨C0,C1,h01,hN2eq⟩:=Finset.card_eq_two.mp hN2
   have hC0N2:C0∈N2:=(hN2eq▸by simp);have hC1N2:C1∈N2:=hN2eq▸by simp
   have hC0:C0∈Comps:=(Finset.mem_filter.mp hC0N2).1;have hC0om:om C0=2:=(Finset.mem_filter.mp hC0N2).2
   have hC1:C1∈Comps:=(Finset.mem_filter.mp hC1N2).1;have hC1om:om C1=2:=(Finset.mem_filter.mp hC1N2).2
   set Rest:=Comps \ N2
   have hRest2:Rest.card=2:=by rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.filter_subset _ _),hk4,hN2]
   obtain⟨C2,C3,h23,hReq⟩:=Finset.card_eq_two.mp hRest2
   have hC2R:C2∈Rest:=(hReq▸by simp);have hC3R:C3∈Rest:=hReq▸by simp
   have hC2:C2∈Comps:=(Finset.mem_sdiff.mp hC2R).1;have hC3:C3∈Comps:=(Finset.mem_sdiff.mp hC3R).1
   have hN2_le4:∀X∈N2,X.card≤ 4:=fun X hXN=> by
    have hX:=(Finset.mem_filter.mp hXN).1;have hXom:=(Finset.mem_filter.mp hXN).2
    have h4o:4≤∑Y∈Comps.erase X,om Y:=by
     have h1:=Finset.add_sum_erase Comps om hX
     have hsum6:∑Y∈Comps,om Y=6:=by
      have:∑Y∈Comps,om Y=Comps.card+N2.card:=by
       have:∑Y∈Comps,om Y=∑Y∈Comps,(1+if om Y=2 then 1 else 0):=
        Finset.sum_congr rfl fun Y hY=> by have:=hom_ge1 Y hY;have:=hom_le2 Y hY;split_ifs<;> omega
       rw[this,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter]
      omega
     omega
    have hle4:=hK4_join (Comps.erase X) (Finset.erase_subset _ _) h4o
    have hsd:Comps \ Comps.erase X={X}:=by ext Y;simp only[Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton,not_and];exact⟨fun⟨h1,h2⟩=> by_contra fun hne=> h2 hne h1,fun h=> ⟨h▸hX,fun hne _=> hne h⟩⟩
    rw[hsd,Finset.sum_singleton]at hle4;exact hle4
   have hRest_le4:C2.card+C3.card≤ 4:=by
    have h4o:4≤∑X∈N2,om X:=by rw[hN2eq,Finset.sum_pair h01];omega
    have hle4:=hK4_join N2 (Finset.filter_subset _ _) h4o
    change∑C∈Rest,C.card≤ 4 at hle4
    rw[hReq,Finset.sum_pair h23]at hle4;exact hle4
   have hRest_ne3:∀X∈Rest,X.card≠3:=fun X hXR hX3=> by
    have hX:=(Finset.mem_sdiff.mp hXR).1
    have hXom1:om X=1:=by
     have:=hom_ge1 X hX;have:=hom_le2 X hX
     have hnot2:om X≠2:=fun h=> (Finset.mem_sdiff.mp hXR).2 (Finset.mem_filter.mpr ⟨hX,h⟩)
     omega
    have h5o:5≤∑Y∈Comps.erase X,om Y:=by
     have h1:=Finset.add_sum_erase Comps om hX
     have hsum6:∑Y∈Comps,om Y=6:=by
      have:∑Y∈Comps,om Y=Comps.card+N2.card:=by
       have:∑Y∈Comps,om Y=∑Y∈Comps,(1+if om Y=2 then 1 else 0):=
        Finset.sum_congr rfl fun Y hY=> by have:=hom_ge1 Y hY;have:=hom_le2 Y hY;split_ifs<;> omega
       rw[this,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter]
      omega
     omega
    rcases hcard3_prop X hX hX3 with⟨_,_,hXd⟩|⟨h2,_⟩
    ·exact hK5_3ind (Comps.erase X) (Finset.erase_subset _ _) h5o X (Finset.mem_sdiff.mpr ⟨hX,Finset.notMem_erase _ _⟩) ⟨hX3,hXd⟩
    ·omega
   have hC0_34:C0.card+(if Odd C0.card then 1 else 0)=4:=by
    have h1:=(hchi_om2 C0 hC0 hC0om).1;have h2:=hN2_le4 C0 hC0N2
    rcases Nat.even_or_odd C0.card with⟨k,hk⟩|⟨k,hk⟩
    ·split_ifs with ho
     ·rw[Nat.odd_iff]at ho;omega
     ·omega
    ·split_ifs with ho
     ·omega
     ·exfalso;exact ho ⟨k,hk⟩
   have hC1_34:C1.card+(if Odd C1.card then 1 else 0)=4:=by
    have h1:=(hchi_om2 C1 hC1 hC1om).1;have h2:=hN2_le4 C1 hC1N2
    rcases Nat.even_or_odd C1.card with⟨k,hk⟩|⟨k,hk⟩
    ·split_ifs with ho
     ·rw[Nat.odd_iff]at ho;omega
     ·omega
    ·split_ifs with ho
     ·omega
     ·exfalso;exact ho ⟨k,hk⟩
   have hC2_12:C2.card+(if Odd C2.card then 1 else 0)=2:=by
    have h1:=hcard_pos C2 hC2;have h2:=hcard_pos C3 hC3;have h3:=hRest_ne3 C2 hC2R
    have:C2.card=1∨C2.card=2:=by omega
    rcases this with h|h<;> simp[h,Nat.odd_iff]
   have hC3_12:C3.card+(if Odd C3.card then 1 else 0)=2:=by
    have h1:=hcard_pos C2 hC2;have h2:=hcard_pos C3 hC3;have h3:=hRest_ne3 C3 hC3R
    have:C3.card=1∨C3.card=2:=by omega
    rcases this with h|h<;> simp[h,Nat.odd_iff]
   have hsplit_sum:∀f:Finset (Finset (Fin 13)) → ℕ,∑X∈Comps,f X=f C0+f C1+f C2+f C3:=fun f=> by
    have hsubN2:N2⊆Comps:=Finset.filter_subset _ _
    rw[← Finset.sum_sdiff hsubN2]
    change∑x∈Rest,f x+∑x∈N2,f x=f C0+f C1+f C2+f C3
    rw[hN2eq,hReq,Finset.sum_pair h01,Finset.sum_pair h23];omega
   have h1:=hsplit_sum Finset.card;rw[hsum_card]at h1
   have h2:=hsplit_sum (fun X=> if Odd X.card then 1 else 0)
   have ho_eq:o=∑X∈Comps,if Odd X.card then 1 else 0:=by rw[← Finset.card_filter]
   omega
 ·
  have hcard_le4:∀C∈Comps,C.card≤ 4:=fun C hC=> by
   have h4o:4≤∑X∈Comps.erase C,om X:=by
    have:(Comps.erase C).card≤∑X∈Comps.erase C,om X:=by
     calc(Comps.erase C).card=∑_X∈Comps.erase C,1:=by simp
       _≤∑X∈Comps.erase C,om X:=Finset.sum_le_sum fun X hX=> hom_ge1 X (Finset.mem_of_mem_erase hX)
    rw[Finset.card_erase_of_mem hC,hk5]at this;exact this
   have hle4:=hK4_join (Comps.erase C) (Finset.erase_subset _ _) h4o
   have hsd:Comps \ Comps.erase C={C}:=by ext X;simp only[Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton,not_and];exact⟨fun⟨h1,h2⟩=> by_contra fun hne=> h2 hne h1,fun h=> ⟨h▸hC,fun hne _=> hne h⟩⟩
   rw[hsd,Finset.sum_singleton]at hle4;exact hle4
  set N2:=Comps.filter fun C=> 2≤ om C
  have hN2_le1:N2.card≤ 1:=by
   have h1:Comps.card+N2.card≤∑C∈Comps,om C:=by
    calc Comps.card+N2.card=∑C∈Comps,(1+if 2≤ om C then 1 else 0):=by
          rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter]
      _≤∑C∈Comps,om C:=Finset.sum_le_sum fun C hC=> by have:=hom_ge1 C hC;split_ifs<;> omega
   omega
  by_cases hN0:N2.card=0
  ·
   have hchi_all1:∀C∈Comps,chi C=1:=fun C hC=> by
    have hom1:om C=1:=by
     have:=hom_ge1 C hC
     have hnot2:¬2≤ om C:=fun h=> by
      have:C∈N2:=Finset.mem_filter.mpr ⟨hC,h⟩;rw[Finset.card_eq_zero.mp hN0]at this;simp at this
     omega
    have hle4:=hcard_le4 C hC
    have:C.card≤ 2∨C.card=3∨C.card=4:=by omega
    rcases this with h|h|h
    ·exact hchi_le1_of_12 C hC h
    ·rcases hcard3_prop C hC h with⟨_,hc,_⟩|⟨h2,_⟩;exact hc;omega
    ·rcases hcard4_prop C hC h with⟨_,hc⟩|⟨h2,_⟩|h4;exact hc;omega;omega
   have hsum_chi5:∑C∈Comps,chi C=5:=by rw[Finset.sum_congr rfl hchi_all1,Finset.sum_const,smul_eq_mul,hk5]
   have hs2:s=2:=by omega
   have hm11:m=11:=by omega
   have ho5:o=5:=by omega
   have hall_odd:∀C∈Comps,Odd C.card:=fun C hC=> by
    have heq:OddC=Comps:=Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    rw[← heq]at hC;exact(Finset.mem_filter.mp hC).2
   set C3s:=Comps.filter fun C=> C.card=3
   have hC3s_2:C3s.card=2:=by
    have h1:∑C∈Comps,C.card=Comps.card+2*C3s.card:=by
     have:∑C∈Comps,C.card=∑C∈Comps,(1+if C.card=3 then 2 else 0):=
      Finset.sum_congr rfl fun C hC=> by
       have:=hcard_pos C hC;have:=hcard_le4 C hC;rcases hall_odd C hC with⟨k,hk⟩
       split_ifs<;> omega
     rw[this,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← Finset.sum_filter,Finset.sum_const,smul_eq_mul];dsimp only[C3s];ring
    omega
   set I:=Comps \ C3s
   have hI3:I.card=3:=by rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.filter_subset _ _),hk5,hC3s_2]
   have h3o:3≤∑C∈I,om C:=by
    calc 3=∑_C∈I,1:=by rw[Finset.sum_const,smul_eq_mul,hI3]
      _≤∑C∈I,om C:=Finset.sum_le_sum fun C hC=> hom_ge1 C (Finset.mem_sdiff.mp hC).1
   have hsd:Comps \ I=C3s:=Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)
   have h6:∑C∈Comps \ I,C.card=6:=by
    rw[hsd,Finset.sum_congr rfl fun C hC=> (Finset.mem_filter.mp hC).2,Finset.sum_const,smul_eq_mul,hC3s_2]
   obtain⟨C0,hC0,hle2⟩:=(hK3_join I Finset.sdiff_subset h3o).2 h6
   rw[hsd]at hC0 hle2
   have hsum_er3:∑C'∈C3s.erase C0,C'.card=3:=by
    have h1:=Finset.add_sum_erase C3s Finset.card hC0
    have hC03:C0.card=3:=(Finset.mem_filter.mp hC0).2
    rw[hsd]at h6;omega
   omega
  ·
   have hN1:N2.card=1:=by omega
   obtain⟨C0,hN2eq⟩:=Finset.card_eq_one.mp hN1
   have hC0N2:C0∈N2:=hN2eq▸Finset.mem_singleton_self C0
   have hC0:C0∈Comps:=(Finset.mem_filter.mp hC0N2).1
   have hC0om:om C0=2:=by
    have h1:=(Finset.mem_filter.mp hC0N2).2
    have h2:=Finset.add_sum_erase Comps om hC0
    have h3:(Comps.erase C0).card≤∑X∈Comps.erase C0,om X:=by
     calc(Comps.erase C0).card=∑_X∈Comps.erase C0,1:=by simp
       _≤∑X∈Comps.erase C0,om X:=Finset.sum_le_sum fun X hX=> hom_ge1 X (Finset.mem_of_mem_erase hX)
    rw[Finset.card_erase_of_mem hC0,hk5]at h3;omega
   have hother_le2:∀X∈Comps.erase C0,X.card≤ 2:=fun X hXe=> by
    have hX:=Finset.mem_of_mem_erase hXe
    have hXom1:om X=1:=by
     have:=hom_ge1 X hX
     have hnot2:¬2≤ om X:=fun h=> by
      have hXN:X∈N2:=Finset.mem_filter.mpr ⟨hX,h⟩
      rw[hN2eq,Finset.mem_singleton]at hXN;exact Finset.ne_of_mem_erase hXe hXN
     omega
    have hle4:=hcard_le4 X hX
    by_contra hgt
    have h34:X.card=3∨X.card=4:=by omega
    rcases h34 with h3|h4
    ·
     have h5o:5≤∑Y∈Comps.erase X,om Y:=by
      have h1:=Finset.add_sum_erase Comps om hX
      have hsum6:∑Y∈Comps,om Y=6:=by
       have h2:=Finset.add_sum_erase Comps om hC0
       have h3':∀Y∈Comps.erase C0,om Y=1:=fun Y hYe=> by
        have hY:=Finset.mem_of_mem_erase hYe;have:=hom_ge1 Y hY
        have hnot2:¬2≤ om Y:=fun h=> by have hYN:Y∈N2:=Finset.mem_filter.mpr ⟨hY,h⟩;rw[hN2eq,Finset.mem_singleton]at hYN;exact Finset.ne_of_mem_erase hYe hYN
        omega
       rw[Finset.sum_congr rfl h3',Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem hC0,hk5]at h2;omega
      omega
     rcases hcard3_prop X hX h3 with⟨_,_,hXd⟩|⟨h2,_⟩
     ·exact hK5_3ind (Comps.erase X) (Finset.erase_subset _ _) h5o X (Finset.mem_sdiff.mpr ⟨hX,Finset.notMem_erase _ _⟩) ⟨h3,hXd⟩
     ·omega
    ·
     obtain⟨Y,hYe⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem hXe,Finset.card_erase_of_mem hC0,hk5];omega:0< ((Comps.erase C0).erase X).card)
     have hYX:Y≠X:=Finset.ne_of_mem_erase hYe
     have hY:Y∈Comps:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hYe)
     have hYC0:Y≠C0:=Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hYe)
     set I:=Comps \ {X,Y}
     have hC0I:C0∈I:=Finset.mem_sdiff.mpr ⟨hC0,by simp[(Finset.ne_of_mem_erase hXe).symm,hYC0.symm]⟩
     have hI3:I.card=3:=by
      have hsub:({X,Y}:Finset _)⊆Comps:=fun Z hZ=> by simp at hZ;rcases hZ with rfl|rfl<;> assumption
      rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hYX.symm,hk5]
     have h4o:4≤∑Z∈I,om Z:=by
      have h1:=Finset.add_sum_erase I om hC0I
      have h2:(I.erase C0).card≤∑Z∈I.erase C0,om Z:=by
       calc(I.erase C0).card=∑_Z∈I.erase C0,1:=by simp
         _≤∑Z∈I.erase C0,om Z:=Finset.sum_le_sum fun Z hZ=> hom_ge1 Z (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hZ)).1
      rw[Finset.card_erase_of_mem hC0I,hI3]at h2;omega
     have hle4':=hK4_join I Finset.sdiff_subset h4o
     have hsd:Comps \ I={X,Y}:=Finset.sdiff_sdiff_eq_self (fun Z hZ=> by simp at hZ;rcases hZ with rfl|rfl<;> assumption)
     rw[hsd,Finset.sum_pair hYX.symm]at hle4'
     have:=hcard_pos Y hY;omega
   have hpar_all:∑X∈Comps,(X.card+if Odd X.card then 1 else 0)≤ 12:=by
    rw[← Finset.add_sum_erase _ _ hC0]
    have hC0p:C0.card+(if Odd C0.card then 1 else 0)≤ 4:=by
     have:=hcard_le4 C0 hC0
     rcases Nat.even_or_odd C0.card with⟨k,hk⟩|⟨k,hk⟩
     ·split_ifs with ho
      ·rw[Nat.odd_iff]at ho;omega
      ·omega
     ·split_ifs with ho
      ·omega
      ·exfalso;exact ho ⟨k,hk⟩
    have hrestp:∑X∈Comps.erase C0,(X.card+if Odd X.card then 1 else 0)=8:=by
     have h1:∀X∈Comps.erase C0,X.card+(if Odd X.card then 1 else 0)=2:=fun X hXe=> by
      have:=hcard_pos X (Finset.mem_of_mem_erase hXe);have:=hother_le2 X hXe
      have:X.card=1∨X.card=2:=by omega
      rcases this with h|h<;> simp[h,Nat.odd_iff]
     rw[Finset.sum_congr rfl h1,Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hC0,hk5]
    omega
   rw[Finset.sum_add_distrib,hsum_card,← Finset.card_filter]at hpar_all
   change m -s+o≤ 12 at hpar_all
   omega
 ·
  have hom_all1:∀C∈Comps,om C=1:=fun C hC=> by
   have h1:=Finset.add_sum_erase Comps om hC
   have h2:(Comps.erase C).card≤∑X∈Comps.erase C,om X:=by
    calc(Comps.erase C).card=∑_X∈Comps.erase C,1:=by simp
      _≤∑X∈Comps.erase C,om X:=Finset.sum_le_sum fun X hX=> hom_ge1 X (Finset.mem_of_mem_erase hX)
   rw[Finset.card_erase_of_mem hC,hk6]at h2;have:=hom_ge1 C hC;omega
  have hcard_le3:∀C∈Comps,C.card≤ 3:=fun C hC=> by
   obtain⟨D,hDe⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem hC,hk6];omega:0< (Comps.erase C).card)
   have hD:=Finset.mem_of_mem_erase hDe;have hDC:=Finset.ne_of_mem_erase hDe
   set I:=Comps \ {C,D}
   have hI4:I.card=4:=by
    have hsub:({C,D}:Finset _)⊆Comps:=fun X hX=> by simp at hX;rcases hX with rfl|rfl<;> assumption
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_pair hDC.symm,hk6]
   have h4o:4≤∑X∈I,om X:=by
    calc 4=∑_X∈I,1:=by rw[Finset.sum_const,smul_eq_mul,hI4]
      _≤∑X∈I,om X:=Finset.sum_le_sum fun X hX=> hom_ge1 X (Finset.mem_sdiff.mp hX).1
   have hle4:=hK4_join I Finset.sdiff_subset h4o
   have hsd:Comps \ I={C,D}:=Finset.sdiff_sdiff_eq_self (fun X hX=> by simp at hX;rcases hX with rfl|rfl<;> assumption)
   rw[hsd,Finset.sum_pair hDC.symm]at hle4
   have:=hcard_pos D hD;omega
  have hcard_le2:∀C∈Comps,C.card≤ 2:=fun C hC=> by
   have hle3:=hcard_le3 C hC
   by_contra hgt
   have h3:C.card=3:=by omega
   have h5o:5≤∑X∈Comps.erase C,om X:=by
    calc 5=∑_X∈Comps.erase C,1:=by rw[Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hC,hk6]
      _≤∑X∈Comps.erase C,om X:=Finset.sum_le_sum fun X hX=> hom_ge1 X (Finset.mem_of_mem_erase hX)
   rcases hcard3_prop C hC h3 with⟨_,_,hCd⟩|⟨h2,_⟩
   ·exact hK5_3ind (Comps.erase C) (Finset.erase_subset _ _) h5o C (Finset.mem_sdiff.mpr ⟨hC,Finset.notMem_erase _ _⟩) ⟨h3,hCd⟩
   ·have:=hom_all1 C hC;omega
  have hpar12:∑X∈Comps,(X.card+if Odd X.card then 1 else 0)=12:=by
   have h1:∀X∈Comps,X.card+(if Odd X.card then 1 else 0)=2:=fun X hX=> by
    have:=hcard_pos X hX;have:=hcard_le2 X hX
    have:X.card=1∨X.card=2:=by omega
    rcases this with h|h<;> simp[h,Nat.odd_iff]
   rw[Finset.sum_congr rfl h1,Finset.sum_const,smul_eq_mul,hk6]
  rw[Finset.sum_add_distrib,hsum_card,← Finset.card_filter]at hpar12
  change m -s+o=12 at hpar12
  omega
end E19N13H3H2Proof
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
def H1:Prop:=∀(L:Finset (Finset (Fin 13))),
  (∀a∈L,2≤ a.card) →
  (∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1) →
  (∀i j:Fin 13,i≠j →∃e∈L,i∈e∧j∈e) →
  55≤ L.card →
  (∀b∈L,b.card≤ 5) →
  ((L.filter fun b=> 3≤ b.card).biUnion id).card=12 →
  ∀(u:Fin 13) (P Q:Finset (Fin 13)) (eP:Fin 7 ≃ P) (B:Fin 7 → Finset (Fin 13)),
   u∉(L.filter fun b=> 3≤ b.card).biUnion id →
   (L.filter fun b=> 3≤ b.card).biUnion id=P∪Q →
   Disjoint P Q → P.card=7 → Q.card=5 →
   (∀c:Fin 7,B c∈L.filter fun b=> 3≤ b.card) →
   Function.Injective B →
   (∀c:Fin 7,B c∩P={(eP c:Fin 13),(eP (c+1):Fin 13),(eP (c+3):Fin 13)}) →
   (∀c₁ c₂:Fin 7,c₁≠c₂ → Disjoint (B c₁∩Q) (B c₂∩Q)) →
   3*(∑c:Fin 7,(B c∩Q).card)+
    ∑b∈(L.filter fun b=> 3≤ b.card) \ Finset.univ.image B,(b.card*(b.card -1)/2 -1)≤ 9 →
   (∃c3:↑(L.filter fun b=> 3≤ b.card) → Fin 7,
    ∀A B',A≠B' → (A.1∩B'.1).Nonempty → c3 A≠c3 B') →
   (∃cex:↑((L.filter fun b=> 3≤ b.card) \ Finset.univ.image B) → Fin 2,
    ∀A B',A≠B' → (A.1∩B'.1).Nonempty → cex A≠cex B') →
   ∃c:L → Fin 13,∀A B':L,A≠B' → (A.val∩B'.val).Nonempty → c A≠c B'
def H2:Prop:=∀(L:Finset (Finset (Fin 13))),
  (∀a∈L,2≤ a.card) →
  (∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1) →
  (∀i j:Fin 13,i≠j →∃e∈L,i∈e∧j∈e) →
  55≤ L.card →
  (∀b∈L,b.card≤ 5) →
  ((L.filter fun b=> 3≤ b.card).biUnion id).card=12 →
  ∀(u:Fin 13) (P Q:Finset (Fin 13)) (eP:Fin 7 ≃ P) (B:Fin 7 → Finset (Fin 13)),
   u∉(L.filter fun b=> 3≤ b.card).biUnion id →
   (L.filter fun b=> 3≤ b.card).biUnion id=P∪Q →
   Disjoint P Q → P.card=7 → Q.card=5 →
   (∀c:Fin 7,B c∈L.filter fun b=> 3≤ b.card) →
   Function.Injective B →
   (∀c:Fin 7,B c∩P={(eP c:Fin 13),(eP (c+1):Fin 13),(eP (c+3):Fin 13)}) →
   (∀c₁ c₂:Fin 7,c₁≠c₂ → Disjoint (B c₁∩Q) (B c₂∩Q)) →
   3*(∑c:Fin 7,(B c∩Q).card)+
    ∑b∈(L.filter fun b=> 3≤ b.card) \ Finset.univ.image B,(b.card*(b.card -1)/2 -1)≤ 9 →
   (∃c3:↑(L.filter fun b=> 3≤ b.card) → Fin 7,
    ∀A B',A≠B' → (A.1∩B'.1).Nonempty → c3 A≠c3 B') →
   (¬∃cex:↑((L.filter fun b=> 3≤ b.card) \ Finset.univ.image B) → Fin 2,
    ∀A B',A≠B' → (A.1∩B'.1).Nonempty → cex A≠cex B') →
   ∃c:L → Fin 13,∀A B':L,A≠B' → (A.val∩B'.val).Nonempty → c A≠c B'
theorem main:H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2:=by
 intro h1 h2 L hsize hlin hcov h55 _ _ hle5 hW12 hno6 h7col
 obtain⟨K,hKsub,hK7,hKclq⟩:=
  E19N13H3H2Proof.exists_K7_of_H3_H2 L hsize hlin hcov h55 hW12 hno6
 obtain⟨u,P,Q,eP,B,hu,hW,hPQ,hP7,hQ5,hBL3,hBinj,hBP,hBQ,hcost⟩:=
  E19N13H3H2Proof.fano_core_of_K7 L hsize hlin hcov h55 hle5 hW12 K hKsub hK7 hKclq
 by_cases h2col:∃cex:↑((L.filter fun b=> 3≤ b.card) \ Finset.univ.image B) → Fin 2,
   ∀A B',A≠B' → (A.1∩B'.1).Nonempty → cex A≠cex B'
 ·exact h1 L hsize hlin hcov h55 hle5 hW12 u P Q eP B hu hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost h7col h2col
 ·exact h2 L hsize hlin hcov h55 hle5 hW12 u P Q eP B hu hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost h7col h2col
end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
end
section
namespace E19N13H3H2H1Proof
open Finset
open scoped Classical
private def isFanoPt(c p:Fin 7):Bool:=
 p==c || p==c+1 || p==c+3
private def fanoTable(a b:Fin 7):Fin 7×Fin 7×(Fin 5 → Fin 7)×(Fin 4 → Fin 7):=
 match a,b with
 | 0,0=> (1,2,![4,5,6,3,0],![2,4,5,6])
 | 0,1=> (2,3,![1,5,4,6,0],![2,4,5,6])
 | 0,2=> (1,3,![0,5,6,4,2],![2,4,5,6])
 | 0,3=> (1,2,![0,5,4,6,3],![2,4,5,6])
 | 0,4=> (1,2,![0,5,4,6,3],![2,4,5,6])
 | 0,5=> (1,2,![4,5,6,0,3],![2,4,5,6])
 | 0,6=> (1,2,![0,6,3,4,5],![2,4,5,6])
 | 1,0=> (2,3,![4,6,0,5,1],![2,4,5,6])
 | 1,1=> (2,3,![1,5,0,4,6],![2,4,5,6])
 | 1,2=> (3,4,![2,6,0,5,1],![2,4,5,6])
 | 1,3=> (2,4,![1,6,0,5,3],![2,4,5,6])
 | 1,4=> (2,3,![1,5,4,6,0],![2,4,5,6])
 | 1,5=> (2,3,![0,5,4,1,6],![2,4,5,6])
 | 1,6=> (2,3,![0,5,4,1,6],![2,4,5,6])
 | 2,0=> (1,3,![0,6,5,2,4],![2,4,5,6])
 | 2,1=> (3,4,![0,1,5,6,2],![2,4,5,6])
 | 2,2=> (1,3,![0,5,6,4,2],![2,4,5,6])
 | 2,3=> (1,4,![2,5,6,0,3],![2,4,6,5])
 | 2,4=> (1,3,![0,6,5,2,4],![2,4,5,6])
 | 2,5=> (1,3,![2,6,5,0,4],![2,4,5,6])
 | 2,6=> (1,3,![0,5,6,4,2],![2,4,5,6])
 | 3,0=> (1,2,![4,5,0,3,6],![2,4,5,6])
 | 3,1=> (2,4,![1,5,0,3,6],![2,4,5,6])
 | 3,2=> (1,4,![0,6,2,5,3],![2,4,5,6])
 | 3,3=> (1,2,![4,6,0,5,3],![2,4,5,6])
 | 3,4=> (1,2,![4,5,6,0,3],![2,4,5,6])
 | 3,5=> (1,2,![4,5,0,3,6],![2,4,5,6])
 | 3,6=> (1,2,![3,5,0,4,6],![2,4,5,6])
 | 4,0=> (1,2,![4,5,0,3,6],![2,4,5,6])
 | 4,1=> (2,3,![0,5,1,6,4],![2,4,5,6])
 | 4,2=> (1,3,![2,5,0,4,6],![2,4,5,6])
 | 4,3=> (1,2,![4,6,0,5,3],![2,4,5,6])
 | 4,4=> (1,2,![4,6,3,0,5],![2,4,5,6])
 | 4,5=> (1,2,![4,5,0,3,6],![2,4,5,6])
 | 4,6=> (1,2,![0,6,3,4,5],![2,4,5,6])
 | 5,0=> (1,2,![4,5,0,6,3],![2,5,4,6])
 | 5,1=> (2,3,![0,5,1,6,4],![2,4,5,6])
 | 5,2=> (1,3,![0,5,2,4,6],![2,4,5,6])
 | 5,3=> (1,2,![0,5,4,6,3],![2,4,5,6])
 | 5,4=> (1,2,![0,5,4,6,3],![2,4,5,6])
 | 5,5=> (1,2,![6,5,4,0,3],![2,4,5,6])
 | 5,6=> (1,2,![0,5,4,3,6],![2,4,6,5])
 | 6,0=> (1,2,![4,6,3,5,0],![2,4,5,6])
 | 6,1=> (2,3,![4,1,5,6,0],![2,4,5,6])
 | 6,2=> (1,3,![0,5,2,4,6],![2,4,5,6])
 | 6,3=> (1,2,![4,6,3,5,0],![2,4,5,6])
 | 6,4=> (1,2,![3,6,5,0,4],![2,4,5,6])
 | 6,5=> (1,2,![3,6,5,0,4],![2,4,5,6])
 | 6,6=> (1,2,![0,6,3,4,5],![2,4,5,6])
private lemma fanoTable_valid:∀a b:Fin 7,
  let t:=fanoTable a b
  let c1:=t.1
  let c2:=t.2.1
  let pi:=t.2.2.1
  let s:=t.2.2.2
  c1≠c2∧c1≠0∧c1≠a∧c1≠b∧c2≠0∧c2≠a∧c2≠b∧
  (∀i j:Fin 5,pi i=pi j → i=j)∧
  (∀i:Fin 5,pi i≠c1∧pi i≠c2)∧
  (∀i j:Fin 4,s i=s j → i=j)∧
  (∀i:Fin 4,isFanoPt 0 (s i)=false)∧
  (∀i j:Fin 4,pi i.succ+s i=pi j.succ+s j → i=j)∧
  isFanoPt 0 (pi 1+s 0)=true∧
  isFanoPt a (pi 2+s 1)=true∧
  isFanoPt b (pi 3+s 2)=true:=by
 decide
private lemma isFanoPt_add(c p base:Fin 7):
  isFanoPt (c+base) (p+base)=isFanoPt c p:=by
 revert c p base;decide
private lemma not_isFanoPt_add_shift(c sh:Fin 7) (h:isFanoPt 0 sh=false):
  isFanoPt c (c+sh)=false:=by
 revert c sh h;decide
private lemma fano_pair_covered(i j:Fin 7) (hij:i≠j):
  ∃c:Fin 7,isFanoPt c i=true∧isFanoPt c j=true:=by
 revert i j hij;decide
private lemma isFanoPt_true_cases(c k:Fin 7) (hk:isFanoPt c k=true):
  k=c∨k=c+1∨k=c+3:=by
 revert c k hk;decide
private lemma isFanoPt_self(c:Fin 7):isFanoPt c c=true:=by revert c;decide
private lemma isFanoPt_add1(c:Fin 7):isFanoPt c (c+1)=true:=by revert c;decide
private lemma isFanoPt_add3(c:Fin 7):isFanoPt c (c+3)=true:=by revert c;decide
private lemma exists_avoid_pair_fin4(A B:Finset (Fin 4)) (hdj:Disjoint A B)
  (hA:1≤ A.card) (hB:1≤ B.card):
  ∃a b:Fin 4,a≠b∧¬(A⊆{a,b})∧¬(B⊆{a,b}):=by
 obtain⟨x,hxA⟩:=Finset.card_pos.mp (by omega:0< A.card)
 obtain⟨y,hyB⟩:=Finset.card_pos.mp (by omega:0< B.card)
 have hAB:(A∪B).card=A.card+B.card:=Finset.card_union_of_disjoint hdj
 have hle4:(A∪B).card≤ 4:=(Finset.card_le_univ _).trans (by simp)
 by_cases hA2:2≤ A.card
 ·by_cases hB2:2≤ B.card
  ·refine⟨x,y,fun h=> Finset.disjoint_left.mp hdj hxA (h▸hyB),?_,?_⟩
   ·intro hsub
    obtain⟨x2,hx2⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem hxA];omega:0< (A.erase x).card)
    have hm:=hsub (Finset.mem_of_mem_erase hx2)
    simp only[Finset.mem_insert,Finset.mem_singleton]at hm
    rcases hm with h|h
    ·exact(Finset.mem_erase.mp hx2).1 h
    ·exact Finset.disjoint_left.mp hdj (Finset.mem_of_mem_erase hx2) (h▸hyB)
   ·intro hsub
    obtain⟨y2,hy2⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem hyB];omega:0< (B.erase y).card)
    have hm:=hsub (Finset.mem_of_mem_erase hy2)
    simp only[Finset.mem_insert,Finset.mem_singleton]at hm
    rcases hm with h|h
    ·exact Finset.disjoint_left.mp hdj hxA (h▸Finset.mem_of_mem_erase hy2)
    ·exact(Finset.mem_erase.mp hy2).1 h
  ·by_cases hA3:3≤ A.card
   ·obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1< A.card)
    refine⟨a,b,hab,?_,?_⟩
    ·intro hsub
     have hc:=(Finset.card_le_card hsub).trans (by rw[Finset.card_pair hab])
     omega
    ·intro hsub
     have hm:=hsub hyB
     simp only[Finset.mem_insert,Finset.mem_singleton]at hm
     rcases hm with h|h
     ·exact Finset.disjoint_left.mp hdj ha (h▸hyB)
     ·exact Finset.disjoint_left.mp hdj hb (h▸hyB)
   ·have hcomp:1≤ (Finset.univ \ (A∪B)).card:=by
     rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin];omega
    obtain⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< (Finset.univ \ (A∪B)).card)
    have hznot:=(Finset.mem_sdiff.mp hz).2
    refine⟨x,z,fun h=> hznot (Finset.mem_union_left _ (h▸hxA)),?_,?_⟩
    ·intro hsub
     obtain⟨x2,hx2⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem hxA];omega:0< (A.erase x).card)
     have hm:=hsub (Finset.mem_of_mem_erase hx2)
     simp only[Finset.mem_insert,Finset.mem_singleton]at hm
     rcases hm with h|h
     ·exact(Finset.mem_erase.mp hx2).1 h
     ·exact hznot (Finset.mem_union_left _ (h▸Finset.mem_of_mem_erase hx2))
    ·intro hsub
     have hm:=hsub hyB
     simp only[Finset.mem_insert,Finset.mem_singleton]at hm
     rcases hm with h|h
     ·exact Finset.disjoint_left.mp hdj hxA (h▸hyB)
     ·exact hznot (Finset.mem_union_right _ (h▸hyB))
 ·by_cases hB3:3≤ B.card
  ·obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1< B.card)
   refine⟨a,b,hab,?_,?_⟩
   ·intro hsub
    have hm:=hsub hxA
    simp only[Finset.mem_insert,Finset.mem_singleton]at hm
    rcases hm with h|h
    ·exact Finset.disjoint_left.mp hdj hxA (h▸ha)
    ·exact Finset.disjoint_left.mp hdj hxA (h▸hb)
   ·intro hsub
    have hc:=(Finset.card_le_card hsub).trans (by rw[Finset.card_pair hab])
    omega
  ·by_cases hB2:2≤ B.card
   ·have hcomp:1≤ (Finset.univ \ (A∪B)).card:=by
     rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin];omega
    obtain⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< (Finset.univ \ (A∪B)).card)
    have hznot:=(Finset.mem_sdiff.mp hz).2
    refine⟨y,z,fun h=> hznot (Finset.mem_union_right _ (h▸hyB)),?_,?_⟩
    ·intro hsub
     have hm:=hsub hxA
     simp only[Finset.mem_insert,Finset.mem_singleton]at hm
     rcases hm with h|h
     ·exact Finset.disjoint_left.mp hdj hxA (h▸hyB)
     ·exact hznot (Finset.mem_union_left _ (h▸hxA))
    ·intro hsub
     obtain⟨y2,hy2⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem hyB];omega:0< (B.erase y).card)
     have hm:=hsub (Finset.mem_of_mem_erase hy2)
     simp only[Finset.mem_insert,Finset.mem_singleton]at hm
     rcases hm with h|h
     ·exact(Finset.mem_erase.mp hy2).1 h
     ·exact hznot (Finset.mem_union_right _ (h▸Finset.mem_of_mem_erase hy2))
   ·have hcomp:2≤ (Finset.univ \ (A∪B)).card:=by
     rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin];omega
    obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1< (Finset.univ \ (A∪B)).card)
    refine⟨a,b,hab,?_,?_⟩
    ·intro hsub
     have hm:=hsub hxA
     simp only[Finset.mem_insert,Finset.mem_singleton]at hm
     rcases hm with h|h
     ·exact(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ (h▸hxA))
     ·exact(Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ (h▸hxA))
    ·intro hsub
     have hm:=hsub hyB
     simp only[Finset.mem_insert,Finset.mem_singleton]at hm
     rcases hm with h|h
     ·exact(Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ (h▸hyB))
     ·exact(Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ (h▸hyB))
private lemma exists_good_order_fin7(c1 c2:Fin 7) (hne:c1≠c2) (s:Fin 4 → Fin 7)
  (i j:Fin 4):
  c1+s i≠c2+s j∨c1+s j≠c2+s i:=by
 by_contra h;push Not at h
 have h1:c1+s i+(c1+s j)=c2+s j+(c2+s i):=by rw[h.1,h.2]
 have h2:c1+c1=c2+c2:=by
  have:c1+c1+(s i+s j)=c2+c2+(s i+s j):=by
   calc c1+c1+(s i+s j)=c1+s i+(c1+s j):=add_add_add_comm c1 c1 (s i) (s j)
     _=c2+s j+(c2+s i):=h1
     _=c2+c2+(s j+s i):=(add_add_add_comm c2 c2 (s j) (s i)).symm
     _=c2+c2+(s i+s j):=by rw[add_comm (s j) (s i)]
  exact add_right_cancel this
 have h2_eq:∀a b:Fin 7,a+a=b+b → a=b:=by decide
 exact hne (h2_eq c1 c2 h2)
private lemma mem_L2_iff(L:Finset (Finset (Fin 13)))
  (hsize:∀a∈L,2≤ a.card)
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hcov:∀i j:Fin 13,i≠j →∃e∈L,i∈e∧j∈e)
  {x y:Fin 13} (hxy:x≠y):
  ({x,y}:Finset (Fin 13))∈L.filter (fun e=> e.card=2) ↔
  ∀B∈L.filter (fun b=> 3≤ b.card),¬(x∈B∧y∈B):=by
 constructor
 ·intro hL2 B hBL3 ⟨hxB,hyB⟩
  have hL2m:=(Finset.mem_filter.mp hL2).1
  have hBm:=(Finset.mem_filter.mp hBL3).1
  have hB3:=(Finset.mem_filter.mp hBL3).2
  have hne:({x,y}:Finset (Fin 13))≠B:=fun h=> by
   have:({x,y}:Finset (Fin 13)).card=2:=Finset.card_pair hxy
   rw[h]at this;omega
  have hsub:({x,y}:Finset (Fin 13))⊆({x,y}:Finset (Fin 13))∩B:=fun w hw=> by
   simp at hw;rcases hw with rfl|rfl
   ·exact Finset.mem_inter.mpr ⟨by simp,hxB⟩
   ·exact Finset.mem_inter.mpr ⟨by simp,hyB⟩
  have hc:=(Finset.card_le_card hsub).trans (hlin _ hL2m B hBm hne)
  rw[Finset.card_pair hxy]at hc;omega
 ·intro hno
  obtain⟨e,heL,hxe,hye⟩:=hcov x y hxy
  have h2:2≤ e.card:=hsize e heL
  have he2:e.card=2:=by
   by_contra hne
   exact hno e (Finset.mem_filter.mpr ⟨heL,by omega⟩) ⟨hxe,hye⟩
  have heeq:e={x,y}:=by
   refine(Finset.eq_of_subset_of_card_le (fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hxe;exact hye) ?_).symm
   rw[Finset.card_pair hxy,he2]
  exact Finset.mem_filter.mpr ⟨heeq▸heL,heeq▸he2⟩
private lemma extra_inter_P_le1(L:Finset (Finset (Fin 13)))
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  {P Q:Finset (Fin 13)} {eP:Fin 7 ≃ P} {B:Fin 7 → Finset (Fin 13)}
  (hW:(L.filter fun b=> 3≤ b.card).biUnion id=P∪Q)
  (hPQ:Disjoint P Q)
  (hBL3:∀c:Fin 7,B c∈L.filter fun b=> 3≤ b.card)
  (hBP:∀c:Fin 7,B c∩P={(eP c:Fin 13),(eP (c+1):Fin 13),(eP (c+3):Fin 13)})
  {X:Finset (Fin 13)} (hX:X∈(L.filter fun b=> 3≤ b.card) \ Finset.univ.image B):
  (X∩P).card≤ 1∧2≤ (X∩Q).card:=by
 have hXL3:=(Finset.mem_sdiff.mp hX).1
 have hXnotK:=(Finset.mem_sdiff.mp hX).2
 have hXP1:(X∩P).card≤ 1:=by
  by_contra hgt
  obtain⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp (by omega:1< (X∩P).card)
  have hxX:=(Finset.mem_inter.mp hx).1;have hxP:=(Finset.mem_inter.mp hx).2
  have hyX:=(Finset.mem_inter.mp hy).1;have hyP:=(Finset.mem_inter.mp hy).2
  let i:Fin 7:=eP.symm ⟨x,hxP⟩
  let j:Fin 7:=eP.symm ⟨y,hyP⟩
  have hij:i≠j:=fun h=> hxy (congrArg Subtype.val (eP.symm.injective h))
  have hex_c:∃c:Fin 7,isFanoPt c i=true∧isFanoPt c j=true:=fano_pair_covered i j hij
  obtain⟨c,hci,hcj⟩:=hex_c
  have hmem_Bc:∀k:Fin 7,isFanoPt c k=true → (eP k:Fin 13)∈B c:=fun k hk=> by
   have hk':k=c∨k=c+1∨k=c+3:=isFanoPt_true_cases c k hk
   have:(eP k:Fin 13)∈B c∩P:=by
    rw[hBP c];simp only[Finset.mem_insert,Finset.mem_singleton]
    rcases hk' with rfl|rfl|rfl<;> simp
   exact(Finset.mem_inter.mp this).1
  have hxBc:x∈B c:=by simpa[i] using hmem_Bc i hci
  have hyBc:y∈B c:=by simpa[j] using hmem_Bc j hcj
  have hXne:X≠B c:=fun h=> hXnotK (h▸Finset.mem_image_of_mem _ (Finset.mem_univ c))
  have h2:({x,y}:Finset _)⊆X∩B c:=fun w hw=> by simp at hw;rw[Finset.mem_inter];rcases hw with rfl|rfl;exact⟨hxX,hxBc⟩;exact⟨hyX,hyBc⟩
  have hc:=(Finset.card_le_card h2).trans (hlin X (Finset.mem_filter.mp hXL3).1 (B c) (Finset.mem_filter.mp (hBL3 c)).1 hXne)
  rw[Finset.card_pair hxy]at hc;omega
 have hXsub:X⊆P∪Q:=by
  rw[← hW];intro v hv;exact Finset.mem_biUnion.mpr ⟨X,hXL3,hv⟩
 have hpart:X=(X∩P)∪(X∩Q):=by
  ext v;simp only[Finset.mem_union,Finset.mem_inter]
  constructor
  ·intro hv;rcases Finset.mem_union.mp (hXsub hv) with h|h;exact Or.inl ⟨hv,h⟩;exact Or.inr ⟨hv,h⟩
  ·rintro (⟨h,_⟩ | ⟨h,_⟩)<;> exact h
 have hdj:Disjoint (X∩P) (X∩Q):=hPQ.mono Finset.inter_subset_right Finset.inter_subset_right
 have hcX:=Finset.card_union_of_disjoint hdj
 rw[← hpart]at hcX
 have h3:=(Finset.mem_filter.mp hXL3).2
 exact⟨hXP1,by omega⟩
private lemma not_mem_L2_of_mem_P(L:Finset (Finset (Fin 13)))
  (hsize:∀a∈L,2≤ a.card)
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hcov:∀i j:Fin 13,i≠j →∃e∈L,i∈e∧j∈e)
  {P:Finset (Fin 13)} {eP:Fin 7 ≃ P} {B:Fin 7 → Finset (Fin 13)}
  (hBL3:∀c:Fin 7,B c∈L.filter fun b=> 3≤ b.card)
  (hBP:∀c:Fin 7,B c∩P={(eP c:Fin 13),(eP (c+1):Fin 13),(eP (c+3):Fin 13)})
  {x y:Fin 13} (hxP:x∈P) (hyP:y∈P):
  ({x,y}:Finset (Fin 13))∉L.filter (fun e=> e.card=2):=fun hL2=> by
 have hxy:x≠y:=fun h=> by
  have:=(Finset.mem_filter.mp hL2).2;rw[h,Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
 let i:Fin 7:=eP.symm ⟨x,hxP⟩
 let j:Fin 7:=eP.symm ⟨y,hyP⟩
 have hij:i≠j:=fun h=> hxy (congrArg Subtype.val (eP.symm.injective h))
 have hex_c:∃c:Fin 7,isFanoPt c i=true∧isFanoPt c j=true:=fano_pair_covered i j hij
 obtain⟨c,hci,hcj⟩:=hex_c
 have hmem_Bc:∀k:Fin 7,isFanoPt c k=true → (eP k:Fin 13)∈B c:=fun k hk=> by
  have hk':k=c∨k=c+1∨k=c+3:=isFanoPt_true_cases c k hk
  have:(eP k:Fin 13)∈B c∩P:=by
   rw[hBP c];simp only[Finset.mem_insert,Finset.mem_singleton]
   rcases hk' with rfl|rfl|rfl<;> simp
  exact(Finset.mem_inter.mp this).1
 exact(mem_L2_iff L hsize hlin hcov hxy).mp hL2 (B c) (hBL3 c)
  ⟨by simpa[i] using hmem_Bc i hci,by simpa[j] using hmem_Bc j hcj⟩
set_option maxHeartbeats 8000000 in
private theorem exists_fano_N06(L:Finset (Finset (Fin 13)))
  (hsize:∀a∈L,2≤ a.card)
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hcov:∀i j:Fin 13,i≠j →∃e∈L,i∈e∧j∈e)
  (u:Fin 13) (P Q:Finset (Fin 13)) (eP:Fin 7 ≃ P) (B:Fin 7 → Finset (Fin 13))
  (hu_notW:u∉(L.filter fun b=> 3≤ b.card).biUnion id)
  (hW:(L.filter fun b=> 3≤ b.card).biUnion id=P∪Q)
  (hPQ:Disjoint P Q) (hP7:P.card=7) (hQ5:Q.card=5)
  (hBL3:∀c:Fin 7,B c∈L.filter fun b=> 3≤ b.card)
  (hBinj:Function.Injective B)
  (hBP:∀c:Fin 7,B c∩P={(eP c:Fin 13),(eP (c+1):Fin 13),(eP (c+3):Fin 13)})
  (hBQ:∀c₁ c₂:Fin 7,c₁≠c₂ → Disjoint (B c₁∩Q) (B c₂∩Q))
  (hcost:3*(∑c:Fin 7,(B c∩Q).card)+
   ∑b∈(L.filter fun b=> 3≤ b.card) \ Finset.univ.image B,(b.card*(b.card -1)/2 -1)≤ 9):
  let L3s:=L.filter fun b=> 3≤ b.card
  let L2s:=L.filter fun e=> e.card=2
  let extra:=L3s \ Finset.univ.image B
  let Etot:=∑c:Fin 7,(B c∩Q).card
  ∃(qOrd:Fin 5 ≃ Q) (i1 i2:Fin 4) (p1 p2:Fin 7) (N06:Fin 7 → Finset (Finset (Fin 13))),
   i1≠i2∧p1≠p2∧
   (∀c:Fin 7,N06 c⊆L2s)∧
   (∀c:Fin 7,∀e∈N06 c,Disjoint e (B c))∧
   (∀c:Fin 7,∀e₁∈N06 c,∀e₂∈N06 c,e₁≠e₂ → Disjoint e₁ e₂)∧
   (∀c₁ c₂:Fin 7,c₁≠c₂ → Disjoint (N06 c₁) (N06 c₂))∧
   (let used06:=Finset.univ.biUnion N06
    let rem06:=L2s \ used06
    (∀q∈Q,({u,q}:Finset (Fin 13))∈used06)∧
    ({u,(eP p1:Fin 13)}:Finset (Fin 13))∈used06∧
    ({u,(eP p2:Fin 13)}:Finset (Fin 13))∈used06∧
    (∀p:Fin 7,p≠p1 → p≠p2 → ({u,(eP p:Fin 13)}:Finset (Fin 13))∈rem06)∧
    ({(qOrd 0:Fin 13),(qOrd i1.succ:Fin 13)}:Finset (Fin 13))∉rem06∧
    ({(qOrd 0:Fin 13),(qOrd i2.succ:Fin 13)}:Finset (Fin 13))∉rem06∧
    (∀X∈extra,(qOrd 0:Fin 13)∈X →
     ¬(X∩Q⊆{(qOrd 0:Fin 13),(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}))∧
    (∀q∈Q,(rem06.filter fun e=> q∈e).card≤ 5 -(extra.filter fun X=> q∈X).card)∧
    (∀p∈P,(rem06.filter fun e=> p∈e).card≤ 2+Etot)∧
    (∃exc:Fin 13 → ℕ,(∑p∈P,exc p)≤ Etot∧
     ∀p:Fin 7,(rem06.filter fun e=> (eP p:Fin 13)∈e∧u∉e).card≤
      (if p=p1∨p=p2 then 2 else 1)+exc (eP p))∧
    (∀q∈Q,(P.filter fun p=> ({q,p}:Finset (Fin 13))∈rem06).card≤
     if q=(qOrd 0:Fin 13) then 3 else 2)∧
    (∀q∈Q,(Q.filter fun q'=> ({q,q'}:Finset (Fin 13))∈rem06).card≤
     if q=(qOrd 0:Fin 13) then 2 else if q=(qOrd i1.succ:Fin 13)∨q=(qOrd i2.succ:Fin 13) then 3 else 4)):=by
 classical
 set L3s:=L.filter fun b=> 3≤ b.card
 set L2s:=L.filter fun e=> e.card=2
 set extra:=L3s \ Finset.univ.image B
 set Etot:=∑c:Fin 7,(B c∩Q).card
 have hEtot_le3:Etot≤ 3:=by omega
 have hu_ne:∀w∈P∪Q,u≠w:=fun w hw h=> hu_notW (h▸hW.symm▸hw)
 have hu_L2:∀w∈P∪Q,({u,w}:Finset (Fin 13))∈L2s:=fun w hw=>
  (mem_L2_iff L hsize hlin hcov (hu_ne w hw)).mpr fun X hXL3 ⟨huX,_⟩=>
   hu_notW (Finset.mem_biUnion.mpr ⟨X,hXL3,huX⟩)
 set tailQ:Finset (Fin 13):=Finset.univ.biUnion fun c:Fin 7=> B c∩Q
 have htail_sub:tailQ⊆Q:=Finset.biUnion_subset.mpr fun _ _=> Finset.inter_subset_right
 have htail_card:tailQ.card=Etot:=Finset.card_biUnion fun c1 _ c2 _ hne=> hBQ c1 c2 hne
 set outQ:=Q \ tailQ
 have houtQ_card:outQ.card=5 -Etot:=by
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr htail_sub,hQ5,htail_card]
 have houtQ_ne:outQ.Nonempty:=Finset.card_pos.mp (by omega)
 let dex (q:Fin 13):ℕ:=(extra.filter fun X=> q∈X).card
 obtain⟨q0,hq0_out,hq0_min⟩:=Finset.exists_min_image outQ dex houtQ_ne
 have hq0Q:q0∈Q:=(Finset.mem_sdiff.mp hq0_out).1
 have hq0_notT:q0∉tailQ:=(Finset.mem_sdiff.mp hq0_out).2
 have hcost_ex_ge2:∀X∈extra,2≤ X.card*(X.card -1)/2 -1:=fun X hX=> by
  have h3:3≤ X.card:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
  have h6:6≤ X.card*(X.card -1):=le_trans (by decide:6≤ 3*2) (Nat.mul_le_mul h3 (by omega))
  omega
 have hdex0_le2:dex q0≤ 2:=by
  by_contra hgt
  have hge3:3≤ dex q0:=by omega
  have hex_ge3:3≤ extra.card:=hge3.trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hsum_ex_ge:2*extra.card≤∑b∈extra,(b.card*(b.card -1)/2 -1):=by
   calc 2*extra.card=∑_b∈extra,2:=by simp[mul_comm]
     _≤∑b∈extra,(b.card*(b.card -1)/2 -1):=Finset.sum_le_sum hcost_ex_ge2
  have hsum_out:3*outQ.card≤∑q∈outQ,dex q:=by
   calc 3*outQ.card=∑_q∈outQ,3:=by simp[mul_comm]
     _≤∑q∈outQ,dex q:=Finset.sum_le_sum fun q hq=> hge3.trans (hq0_min q hq)
  have hsum_ub:∑q∈outQ,dex q≤∑X∈extra,X.card:=by
   have h1:∑q∈outQ,dex q=∑X∈extra,(X∩outQ).card:=by
    calc∑q∈outQ,dex q=∑q∈outQ,∑X∈extra,(if q∈X then 1 else 0):=
          Finset.sum_congr rfl fun q _=> by rw[← Finset.card_filter]
      _=∑X∈extra,∑q∈outQ,(if q∈X then 1 else 0):=Finset.sum_comm
      _=∑X∈extra,(X∩outQ).card:=Finset.sum_congr rfl fun X _=> by
            rw[← Finset.card_filter];congr 1;ext q;simp[and_comm]
   rw[h1];exact Finset.sum_le_sum fun X _=> Finset.card_le_card Finset.inter_subset_left
  have h3X:∀X∈extra,3*X.card≤ 7+(X.card*(X.card -1)/2 -1):=fun X hX=> by
   have h3:3≤ X.card:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
   have hle13:X.card≤ 13:=(Finset.card_le_univ X).trans (by simp)
   interval_cases X.card<;> decide
  have hsum3X:3*∑X∈extra,X.card≤ 7*extra.card+∑X∈extra,(X.card*(X.card -1)/2 -1):=by
   rw[Finset.mul_sum]
   calc∑X∈extra,3*X.card≤∑X∈extra,(7+(X.card*(X.card -1)/2 -1)):=Finset.sum_le_sum h3X
     _=7*extra.card+∑X∈extra,(X.card*(X.card -1)/2 -1):=by rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_comm]
  omega
 have hQrem4:(Q.erase q0).card=4:=by rw[Finset.card_erase_of_mem hq0Q,hQ5]
 set restO:=outQ.erase q0
 have hpart_Qr:tailQ∪restO=Q.erase q0:=by
  ext q;simp only[restO,outQ,Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff]
  constructor
  ·rintro (hT | ⟨hne,hqQ,_⟩)
   ·exact⟨fun h=> hq0_notT (h▸hT),htail_sub hT⟩
   ·exact⟨hne,hqQ⟩
  ·rintro⟨hne,hqQ⟩
   by_cases hT:q∈tailQ;exact Or.inl hT;exact Or.inr ⟨hne,hqQ,hT⟩
 have hdj_tr:Disjoint tailQ restO:=Finset.disjoint_left.mpr fun q hT hR=> (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hR)).2 hT
 let lT:=tailQ.toList
 let lR:=restO.toList
 let l4:=lT++lR
 have hl4_nod:l4.Nodup:=List.nodup_append.mpr ⟨Finset.nodup_toList _,Finset.nodup_toList _,fun a ha b hb h=>
  Finset.disjoint_left.mp hdj_tr (Finset.mem_toList.mp ha) (h▸Finset.mem_toList.mp hb)⟩
 have hl4_len:l4.length=4:=by
  dsimp only[l4,lT,lR]
  rw[List.length_append,Finset.length_toList,Finset.length_toList,← Finset.card_union_of_disjoint hdj_tr,hpart_Qr,hQrem4]
 have hl4_mem:∀q,q∈l4 ↔ q∈Q.erase q0:=fun q=> by
  dsimp only[l4,lT,lR]
  rw[List.mem_append,Finset.mem_toList,Finset.mem_toList,← Finset.mem_union,hpart_Qr]
 let qFun:Fin 5 → Q:=fun i=>
  if h0:i=0 then ⟨q0,hq0Q⟩
  else ⟨l4[i.1 -1]'(by omega),Finset.mem_of_mem_erase ((hl4_mem _).mp (List.getElem_mem _))⟩
 have hqFun_inj:Function.Injective qFun:=fun i j hij=> by
  dsimp only[qFun]at hij
  split_ifs at hij with hi hj hj'
  ·exact hi.trans hj.symm
  ·exfalso;have hm:l4[j.1 -1]'(by omega)∈Q.erase q0:=(hl4_mem _).mp (List.getElem_mem _)
   exact Finset.ne_of_mem_erase hm (congrArg Subtype.val hij).symm
  ·exfalso;have hm:l4[i.1 -1]'(by omega)∈Q.erase q0:=(hl4_mem _).mp (List.getElem_mem _)
   exact Finset.ne_of_mem_erase hm (congrArg Subtype.val hij)
  ·have hval:l4[i.1 -1]'(by omega)=l4[j.1 -1]'(by omega):=congrArg Subtype.val hij
   have hidx:=(List.Nodup.getElem_inj_iff hl4_nod).mp hval
   have hi0:i.1≠0:=fun h=> hi (Fin.ext h)
   have hj0:j.1≠0:=fun h=> hj' (Fin.ext h)
   exact Fin.ext (by omega)
 let qOrd:Fin 5 ≃ Q:=Equiv.ofBijective qFun
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hqFun_inj,by simp[hQ5]⟩)
 have hqOrd0:(qOrd 0:Fin 13)=q0:=by simp[qOrd,qFun]
 have hqOrd_succ:∀i:Fin 4,(qOrd i.succ:Fin 13)=l4[i.1]'(by omega):=fun i=> by
  have hne:i.succ≠0:=Fin.succ_ne_zero i
  simp[qOrd,qFun,hne]
 have htail_in_123:∀q∈tailQ,∃j:Fin 3,(qOrd ⟨j.1+1,by omega⟩:Fin 13)=q:=fun q hqT=> by
  have hm:q∈lT:=Finset.mem_toList.mpr hqT
  obtain⟨idx,hidx_lt,hidx_eq⟩:=List.getElem_of_mem hm
  have hlt3:idx< 3:=by dsimp only[lT]at hidx_lt;rw[Finset.length_toList,htail_card]at hidx_lt;omega
  refine⟨⟨idx,hlt3⟩,?_⟩
  have hne:(⟨idx+1,by omega⟩:Fin 5)≠0:=by intro h;have:=congrArg Fin.val h;dsimp only at this;omega
  simp only[qOrd,Equiv.ofBijective_apply,qFun,dif_neg hne,Nat.add_sub_cancel]
  dsimp only[l4];rw[List.getElem_append_left hidx_lt,hidx_eq]
 let colOf (q:Fin 13):Option (Fin 7):=
  if h:∃c:Fin 7,q∈B c∩Q then some (Classical.choose h) else none
 have hcolOf_eq:∀q c,q∈B c∩Q → colOf q=some c:=fun q c hqc=> by
  have hex:∃c',q∈B c'∩Q:=⟨c,hqc⟩
  dsimp only[colOf];rw[dif_pos hex];congr 1
  by_contra hne
  exact Finset.disjoint_left.mp (hBQ _ _ hne) (Classical.choose_spec hex) hqc
 let base:Fin 7:=match colOf (qOrd 1:Fin 13) with |some c=> c|none=> 0
 let cols:Fin 3 → Fin 7:=fun j=>
  match colOf (qOrd ⟨j.1+1,by omega⟩:Fin 13) with |some c=> c|none=> base
 have hcols0:cols 0=base:=by
  dsimp only[cols,base]
  have h01:(⟨(0:Fin 3).1+1,by omega⟩:Fin 5)=1:=rfl
  rw[h01];cases colOf (qOrd 1:Fin 13)<;> rfl
 let tbl:=fanoTable (cols 1 -base) (cols 2 -base)
 have htv:=fanoTable_valid (cols 1 -base) (cols 2 -base)
 let c1:Fin 7:=tbl.1+base
 let c2:Fin 7:=tbl.2.1+base
 let pi:Fin 5 → Fin 7:=fun k=> tbl.2.2.1 k+base
 let s:Fin 4 → Fin 7:=tbl.2.2.2
 have hc12:c1≠c2:=fun h=> htv.1 (add_right_cancel h)
 have hc1_ne_cols:∀j:Fin 3,c1≠cols j:=fun j h=> by
  fin_cases j
  ·change c1=cols 0 at h;rw[hcols0]at h;dsimp only[c1]at h;exact htv.2.1 (add_right_cancel (h.trans (zero_add base).symm))
  ·have:tbl.1=cols 1 -base:=by change tbl.1+base=cols 1 at h;rw[← h,add_sub_cancel_right]
   exact htv.2.2.1 this
  ·have:tbl.1=cols 2 -base:=by change tbl.1+base=cols 2 at h;rw[← h,add_sub_cancel_right]
   exact htv.2.2.2.1 this
 have hc2_ne_cols:∀j:Fin 3,c2≠cols j:=fun j h=> by
  fin_cases j
  ·change c2=cols 0 at h;rw[hcols0]at h;dsimp only[c2]at h;exact htv.2.2.2.2.1 (add_right_cancel (h.trans (zero_add base).symm))
  ·have:tbl.2.1=cols 1 -base:=by change tbl.2.1+base=cols 1 at h;rw[← h,add_sub_cancel_right]
   exact htv.2.2.2.2.2.1 this
  ·have:tbl.2.1=cols 2 -base:=by change tbl.2.1+base=cols 2 at h;rw[← h,add_sub_cancel_right]
   exact htv.2.2.2.2.2.2.1 this
 have hpi_inj:Function.Injective pi:=fun i j h=> htv.2.2.2.2.2.2.2.1 i j (add_right_cancel h)
 have hpi_ne:∀i:Fin 5,pi i≠c1∧pi i≠c2:=fun i=>
  ⟨fun h=> (htv.2.2.2.2.2.2.2.2.1 i).1 (add_right_cancel h),fun h=> (htv.2.2.2.2.2.2.2.2.1 i).2 (add_right_cancel h)⟩
 have hs_inj:Function.Injective s:=htv.2.2.2.2.2.2.2.2.2.1
 have hs_notF:∀c:Fin 7,∀i:Fin 4,isFanoPt c (c+s i)=false:=fun c i=>
  not_isFanoPt_add_shift c (s i) (htv.2.2.2.2.2.2.2.2.2.2.1 i)
 have hhmd_inj:Function.Injective (fun i:Fin 4=> pi i.succ+s i):=fun i j h=> by
  have h':tbl.2.2.1 i.succ+s i=tbl.2.2.1 j.succ+s j:=by
   dsimp only[pi]at h;rw[add_right_comm _ base,add_right_comm _ base]at h;exact add_right_cancel h
  exact htv.2.2.2.2.2.2.2.2.2.2.2.1 i j h'
 have hhmd_inF:∀j:Fin 3,isFanoPt (cols j) (pi ⟨j.1+1,by omega⟩+s ⟨j.1,by omega⟩)=true:=fun j=> by
  have hshift:∀a p:Fin 7,isFanoPt a p=true → isFanoPt (a+base) (p+base)=true:=fun a p hp=> by
   rw[isFanoPt_add];exact hp
  fin_cases j
  ·change isFanoPt (cols 0) (pi 1+s 0)=true
   rw[hcols0]
   have h1:=hshift 0 (tbl.2.2.1 1+s 0) htv.2.2.2.2.2.2.2.2.2.2.2.2.1
   rw[zero_add]at h1
   have hp:tbl.2.2.1 1+s 0+base=pi 1+s 0:=add_right_comm _ _ _
   rwa[hp]at h1
  ·change isFanoPt (cols 1) (pi 2+s 1)=true
   have h1:=hshift (cols 1 -base) (tbl.2.2.1 2+s 1) htv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
   have hp:tbl.2.2.1 2+s 1+base=pi 2+s 1:=add_right_comm _ _ _
   rw[sub_add_cancel,hp]at h1;exact h1
  ·change isFanoPt (cols 2) (pi 3+s 2)=true
   have h1:=hshift (cols 2 -base) (tbl.2.2.1 3+s 2) htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2
   have hp:tbl.2.2.1 3+s 2+base=pi 3+s 2:=add_right_comm _ _ _
   rw[sub_add_cancel,hp]at h1;exact h1
 have hBc1_empty:B c1∩Q=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun q hq=> by
  have hqT:q∈tailQ:=Finset.mem_biUnion.mpr ⟨c1,Finset.mem_univ _,hq⟩
  obtain⟨j,hj⟩:=htail_in_123 q hqT
  have hcj:cols j=c1:=by dsimp only[cols];rw[hj,hcolOf_eq q c1 hq]
  exact hc1_ne_cols j hcj.symm
 have hBc2_empty:B c2∩Q=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun q hq=> by
  have hqT:q∈tailQ:=Finset.mem_biUnion.mpr ⟨c2,Finset.mem_univ _,hq⟩
  obtain⟨j,hj⟩:=htail_in_123 q hqT
  have hcj:cols j=c2:=by dsimp only[cols];rw[hj,hcolOf_eq q c2 hq]
  exact hc2_ne_cols j hcj.symm
 have hex_pair:∃a b:Fin 4,a≠b∧
   ∀X∈extra,q0∈X →¬(X∩Q⊆{q0,(qOrd a.succ:Fin 13),(qOrd b.succ:Fin 13)}):=by
  set E0:=extra.filter fun X=> q0∈X
  have hE0_le2:E0.card≤ 2:=hdex0_le2
  have hE0_cases:E0.card=0∨E0.card=1∨E0.card=2:=by omega
  rcases hE0_cases with h0|h1|h2
  ·refine⟨0,1,by decide,fun X hX hq0X=> ?_⟩
   have:X∈E0:=Finset.mem_filter.mpr ⟨hX,hq0X⟩
   rw[Finset.card_eq_zero.mp h0]at this;simp at this
  ·obtain⟨X1,hX1eq⟩:=Finset.card_eq_one.mp h1
   have hX1E0:X1∈E0:=hX1eq▸Finset.mem_singleton_self X1
   have hX1ex:=(Finset.mem_filter.mp hX1E0).1
   have hX1Q2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX1ex).2
   set I1:=Finset.univ.filter fun i:Fin 4=> (qOrd i.succ:Fin 13)∈X1
   by_cases hI1_ge3:3≤ I1.card
   ·
    refine⟨0,1,by decide,fun X hX hq0X hsub=> ?_⟩
    have hXX1:X=X1:=by have:X∈E0:=Finset.mem_filter.mpr ⟨hX,hq0X⟩;rw[hX1eq,Finset.mem_singleton]at this;exact this
    rw[hXX1]at hq0X hsub
    have h4:4≤ (X1∩Q).card:=by
     have hsub1:insert q0 (I1.image fun i=> (qOrd i.succ:Fin 13))⊆X1∩Q:=fun w hw=> by
      rcases Finset.mem_insert.mp hw with rfl|hw'
      ·exact Finset.mem_inter.mpr ⟨hq0X,hq0Q⟩
      ·obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hw'
       exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,(qOrd i.succ).2⟩
     have hnot0:q0∉I1.image fun i=> (qOrd i.succ:Fin 13):=fun hm=> by
      obtain⟨i,_,hi⟩:=Finset.mem_image.mp hm
      exact Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (hi.trans hqOrd0.symm)))
     have hc:=Finset.card_le_card hsub1
     rw[Finset.card_insert_of_notMem hnot0,Finset.card_image_of_injective _ (fun a b h=> Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))]at hc
     omega
    have hc3:=(Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _))
    simp at hc3;omega
   ·
    have hcomp2:2≤ (Finset.univ \ I1).card:=by
     rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin];omega
    obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1< (Finset.univ \ I1).card)
    refine⟨a,b,hab,fun X hX hq0X hsub=> ?_⟩
    have hXX1:X=X1:=by have:X∈E0:=Finset.mem_filter.mpr ⟨hX,hq0X⟩;rw[hX1eq,Finset.mem_singleton]at this;exact this
    rw[hXX1]at hq0X hsub
    obtain⟨y,hy⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hq0X,hq0Q⟩)];omega:0< ((X1∩Q).erase q0).card)
    have hyne:y≠q0:=(Finset.mem_erase.mp hy).1
    have hyXQ:=Finset.mem_of_mem_erase hy
    have hys:=hsub hyXQ;simp only[Finset.mem_insert,Finset.mem_singleton]at hys
    rcases hys with rfl|rfl|rfl
    ·exact hyne rfl
    ·exact(Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_inter.mp hyXQ).1⟩)
    ·exact(Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_inter.mp hyXQ).1⟩)
  ·
   obtain⟨X1,X2,h12,hE0eq⟩:=Finset.card_eq_two.mp h2
   have hX1E0:X1∈E0:=hE0eq▸(by simp:X1∈({X1,X2}:Finset (Finset (Fin 13))))
   have hX2E0:X2∈E0:=hE0eq▸(by simp:X2∈({X1,X2}:Finset (Finset (Fin 13))))
   have hX1ex:=(Finset.mem_filter.mp hX1E0).1;have hq0X1:=(Finset.mem_filter.mp hX1E0).2
   have hX2ex:=(Finset.mem_filter.mp hX2E0).1;have hq0X2:=(Finset.mem_filter.mp hX2E0).2
   set I1:=Finset.univ.filter fun i:Fin 4=> (qOrd i.succ:Fin 13)∈X1
   set I2:=Finset.univ.filter fun i:Fin 4=> (qOrd i.succ:Fin 13)∈X2
   have hI12_dj:Disjoint I1 I2:=Finset.disjoint_left.mpr fun i h1' h2'=> by
    have hne0:(qOrd i.succ:Fin 13)≠q0:=fun h=> Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (h.trans hqOrd0.symm)))
    have h2s:({q0,(qOrd i.succ:Fin 13)}:Finset _)⊆X1∩X2:=fun w hw=> by
     simp at hw;rw[Finset.mem_inter];rcases hw with rfl|rfl;exact⟨hq0X1,hq0X2⟩;exact⟨(Finset.mem_filter.mp h1').2,(Finset.mem_filter.mp h2').2⟩
    have hc:=(Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX1ex).1).1
     X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX2ex).1).1 h12)
    rw[Finset.card_pair hne0.symm]at hc;omega
   have hI1_ge1:1≤ I1.card:=by
    have h2':=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX1ex).2
    obtain⟨y,hy⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hq0X1,hq0Q⟩)];omega:0< ((X1∩Q).erase q0).card)
    have hyne:y≠q0:=(Finset.mem_erase.mp hy).1
    have hyXQ:=Finset.mem_of_mem_erase hy
    let k:=qOrd.symm ⟨y,(Finset.mem_inter.mp hyXQ).2⟩
    have hk0:k≠0:=fun h=> hyne (by have:=congrArg (fun x=> (qOrd x:Fin 13)) h;simpa[k,hqOrd0] using this)
    have hk0':k.1≠0:=fun h=> hk0 (Fin.ext h)
    refine Finset.card_pos.mpr ⟨⟨k.1 -1,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    have hkeq:(⟨k.1 -1,by omega⟩:Fin 4).succ=k:=Fin.ext (by dsimp;omega)
    rw[hkeq];simpa[k] using (Finset.mem_inter.mp hyXQ).1
   have hI2_ge1:1≤ I2.card:=by
    have h2':=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX2ex).2
    obtain⟨y,hy⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hq0X2,hq0Q⟩)];omega:0< ((X2∩Q).erase q0).card)
    have hyne:y≠q0:=(Finset.mem_erase.mp hy).1
    have hyXQ:=Finset.mem_of_mem_erase hy
    let k:=qOrd.symm ⟨y,(Finset.mem_inter.mp hyXQ).2⟩
    have hk0:k≠0:=fun h=> hyne (by have:=congrArg (fun x=> (qOrd x:Fin 13)) h;simpa[k,hqOrd0] using this)
    have hk0':k.1≠0:=fun h=> hk0 (Fin.ext h)
    refine Finset.card_pos.mpr ⟨⟨k.1 -1,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    have hkeq:(⟨k.1 -1,by omega⟩:Fin 4).succ=k:=Fin.ext (by dsimp;omega)
    rw[hkeq];simpa[k] using (Finset.mem_inter.mp hyXQ).1
   have hok_of:∀a b:Fin 4,a≠b →¬(I1⊆{a,b}) →¬(I2⊆{a,b}) →
     ∀X∈extra,q0∈X →¬(X∩Q⊆{q0,(qOrd a.succ:Fin 13),(qOrd b.succ:Fin 13)}):=
    fun a b _ h1n h2n X hX hq0X hsub=> by
     have hXE:X∈E0:=Finset.mem_filter.mpr ⟨hX,hq0X⟩
     rw[hE0eq]at hXE;simp at hXE
     rcases hXE with rfl|rfl
     ·apply h1n;intro i hi
      have hm:=hsub (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,(qOrd i.succ).2⟩)
      simp only[Finset.mem_insert,Finset.mem_singleton]at hm
      rcases hm with h0'|ha'|hb'
      ·exact(Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (h0'.trans hqOrd0.symm)))).elim
      ·rw[Fin.succ_injective _ (qOrd.injective (Subtype.ext ha'))];simp
      ·rw[Fin.succ_injective _ (qOrd.injective (Subtype.ext hb'))];simp
     ·apply h2n;intro i hi
      have hm:=hsub (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,(qOrd i.succ).2⟩)
      simp only[Finset.mem_insert,Finset.mem_singleton]at hm
      rcases hm with h0'|ha'|hb'
      ·exact(Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (h0'.trans hqOrd0.symm)))).elim
      ·rw[Fin.succ_injective _ (qOrd.injective (Subtype.ext ha'))];simp
      ·rw[Fin.succ_injective _ (qOrd.injective (Subtype.ext hb'))];simp
   have hex_ab:∃a b:Fin 4,a≠b∧¬(I1⊆{a,b})∧¬(I2⊆{a,b}):=
    exists_avoid_pair_fin4 I1 I2 hI12_dj hI1_ge1 hI2_ge1
   obtain⟨a,b,hab,h1n,h2n⟩:=hex_ab
   exact⟨a,b,hab,hok_of a b hab h1n h2n⟩
 obtain⟨a0,b0,hab0,h_avoid_ab⟩:=hex_pair
 obtain⟨i1,i2,hi12,hp12_raw,h_avoid_i12⟩:
   ∃i1 i2:Fin 4,i1≠i2∧c1+s i1≠c2+s i2∧
    ∀X∈extra,q0∈X →¬(X∩Q⊆{q0,(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}):=by
  rcases exists_good_order_fin7 c1 c2 hc12 s a0 b0 with h1|h2
  ·exact⟨a0,b0,hab0,h1,h_avoid_ab⟩
  ·refine⟨b0,a0,hab0.symm,h2,fun X hX hq0X hsub=> h_avoid_ab X hX hq0X ?_⟩
   refine hsub.trans (fun w hw=> by simp at hw ⊢;tauto)
 set p1:Fin 7:=c1+s i1
 set p2:Fin 7:=c2+s i2
 let Mtmpl (c:Fin 7):Finset (Finset (Fin 13)):=
  if c=c1 then
   insert ({u,(eP p1:Fin 13)}:Finset (Fin 13))
    (insert ({(qOrd 0:Fin 13),(qOrd i1.succ:Fin 13)}:Finset (Fin 13))
     ((Finset.univ.erase i1).image fun i:Fin 4=> ({(qOrd i.succ:Fin 13),(eP (c1+s i):Fin 13)}:Finset (Fin 13))))
  else if c=c2 then
   insert ({u,(eP p2:Fin 13)}:Finset (Fin 13))
    (insert ({(qOrd 0:Fin 13),(qOrd i2.succ:Fin 13)}:Finset (Fin 13))
     ((Finset.univ.erase i2).image fun i:Fin 4=> ({(qOrd i.succ:Fin 13),(eP (c2+s i):Fin 13)}:Finset (Fin 13))))
  else if h0:c=pi 0 then
   insert ({u,(qOrd 0:Fin 13)}:Finset (Fin 13))
    (Finset.univ.image fun i:Fin 4=> ({(qOrd i.succ:Fin 13),(eP (pi 0+s i):Fin 13)}:Finset (Fin 13)))
  else if h1:∃k:Fin 4,c=pi k.succ then
   let k:=Classical.choose h1
   insert ({u,(qOrd k.succ:Fin 13)}:Finset (Fin 13))
    (insert ({(qOrd 0:Fin 13),(eP (pi k.succ+s k):Fin 13)}:Finset (Fin 13))
     ((Finset.univ.erase k).image fun i:Fin 4=> ({(qOrd i.succ:Fin 13),(eP (pi k.succ+s i):Fin 13)}:Finset (Fin 13))))
  else ∅
 let N06 (c:Fin 7):Finset (Finset (Fin 13)):=
  (Mtmpl c).filter fun e=> e∈L2s∧Disjoint e (B c)
 have hcover7:∀c:Fin 7,c=c1∨c=c2∨c=pi 0∨∃k:Fin 4,c=pi k.succ:=fun c=> by
  have himg:(Finset.univ.image pi∪{c1,c2}:Finset (Fin 7))=Finset.univ:=by
   refine Finset.eq_univ_of_card _ ?_
   rw[Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy=> by
    obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hx;simp at hy;rcases hy with h|h;exact(hpi_ne i).1 h;exact(hpi_ne i).2 h),
    Finset.card_image_of_injective _ hpi_inj,Finset.card_pair hc12,Finset.card_univ,Fintype.card_fin,Fintype.card_fin]
  have hm:c∈Finset.univ.image pi∪{c1,c2}:=himg▸Finset.mem_univ c
  rcases Finset.mem_union.mp hm with hpi'|hc12'
  ·obtain⟨k,_,rfl⟩:=Finset.mem_image.mp hpi'
   cases k using Fin.cases with
   | zero=> exact Or.inr (Or.inr (Or.inl rfl))
   | succ k'=> exact Or.inr (Or.inr (Or.inr ⟨k',rfl⟩))
  ·simp at hc12';rcases hc12' with rfl|rfl;exact Or.inl rfl;exact Or.inr (Or.inl rfl)
 have hM_c1:Mtmpl c1=insert ({u,(eP p1:Fin 13)}:Finset (Fin 13))
   (insert ({(qOrd 0:Fin 13),(qOrd i1.succ:Fin 13)}:Finset (Fin 13))
    ((Finset.univ.erase i1).image fun i:Fin 4=> ({(qOrd i.succ:Fin 13),(eP (c1+s i):Fin 13)}:Finset (Fin 13)))):=by
  dsimp only[Mtmpl];rw[if_pos rfl]
 have hM_c2:Mtmpl c2=insert ({u,(eP p2:Fin 13)}:Finset (Fin 13))
   (insert ({(qOrd 0:Fin 13),(qOrd i2.succ:Fin 13)}:Finset (Fin 13))
    ((Finset.univ.erase i2).image fun i:Fin 4=> ({(qOrd i.succ:Fin 13),(eP (c2+s i):Fin 13)}:Finset (Fin 13)))):=by
  dsimp only[Mtmpl];rw[if_neg hc12.symm,if_pos rfl]
 have hM_pi0:Mtmpl (pi 0)=insert ({u,(qOrd 0:Fin 13)}:Finset (Fin 13))
   (Finset.univ.image fun i:Fin 4=> ({(qOrd i.succ:Fin 13),(eP (pi 0+s i):Fin 13)}:Finset (Fin 13))):=by
  dsimp only[Mtmpl];rw[if_neg (hpi_ne 0).1,if_neg (hpi_ne 0).2,dif_pos rfl]
 have hM_pik:∀k:Fin 4,Mtmpl (pi k.succ)=insert ({u,(qOrd k.succ:Fin 13)}:Finset (Fin 13))
   (insert ({(qOrd 0:Fin 13),(eP (pi k.succ+s k):Fin 13)}:Finset (Fin 13))
    ((Finset.univ.erase k).image fun i:Fin 4=> ({(qOrd i.succ:Fin 13),(eP (pi k.succ+s i):Fin 13)}:Finset (Fin 13)))):=fun k=> by
  have hne0:pi k.succ≠pi 0:=fun h=> Fin.succ_ne_zero k (hpi_inj h)
  have hex:∃k':Fin 4,pi k.succ=pi k'.succ:=⟨k,rfl⟩
  have hch:Classical.choose hex=k:=Fin.succ_injective _ (hpi_inj (Classical.choose_spec hex).symm)
  dsimp only[Mtmpl];rw[if_neg (hpi_ne k.succ).1,if_neg (hpi_ne k.succ).2,dif_neg hne0,dif_pos hex,hch]
 have hshift_notBc:∀c:Fin 7,∀i:Fin 4,(eP (c+s i):Fin 13)∉B c:=fun c i hm=> by
  have hmP:(eP (c+s i):Fin 13)∈B c∩P:=Finset.mem_inter.mpr ⟨hm,(eP _).2⟩
  rw[hBP c]at hmP;simp only[Finset.mem_insert,Finset.mem_singleton]at hmP
  have h1:isFanoPt c (c+s i)=true:=by
   rcases hmP with h|h|h
   ·have heq:=eP.injective (Subtype.ext h);rw[heq];exact isFanoPt_self c
   ·have heq:=eP.injective (Subtype.ext h);rw[heq];exact isFanoPt_add1 c
   ·have heq:=eP.injective (Subtype.ext h);rw[heq];exact isFanoPt_add3 c
  rw[hs_notF c i]at h1;cases h1
 have hP_ne_Q:∀p∈P,∀q∈Q,p≠q:=fun p hp q hq h=> Finset.disjoint_left.mp hPQ hp (h▸hq)
 have hu_notBc:∀c:Fin 7,u∉B c:=fun c hm=> hu_notW (Finset.mem_biUnion.mpr ⟨B c,hBL3 c,hm⟩)
 have hpair_disj:∀a b x y:Fin 13,a≠x → a≠y → b≠x → b≠y → Disjoint ({a,b}:Finset (Fin 13)) {x,y}:=
  fun a b x y h1 h2 h3 h4=> Finset.disjoint_left.mpr fun w hw1 hw2=> by
   simp at hw1 hw2;rcases hw1 with rfl | rfl<;> rcases hw2 with rfl|rfl<;> contradiction
 have hM_match:∀c:Fin 7,∀e₁∈Mtmpl c,∀e₂∈Mtmpl c,e₁≠e₂ → Disjoint e₁ e₂:=fun c e₁ h1 e₂ h2 hne=> by
  rcases hcover7 c with rfl|rfl|rfl|⟨k,rfl⟩
  ·rw[hM_c1]at h1 h2
   simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h1 h2
   rcases h1 with rfl | rfl | ⟨j1,hj1,rfl⟩<;> rcases h2 with rfl|rfl|⟨j2,hj2,rfl⟩
   ·exact(hne rfl).elim
   ·exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i1.succ).2))
     (hP_ne_Q _ (eP p1).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p1).2 _ (qOrd i1.succ).2)
   ·exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (hP_ne_Q _ (eP p1).2 _ (qOrd j2.succ).2) (fun h=> hj2 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))
   ·exact(hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i1.succ).2))
     (hP_ne_Q _ (eP p1).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p1).2 _ (qOrd i1.succ).2)).symm
   ·exact(hne rfl).elim
   ·exact hpair_disj _ _ _ _ (fun h=> Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
     (fun h=> hj2 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd i1.succ).2).symm
   ·exact(hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (hP_ne_Q _ (eP p1).2 _ (qOrd j1.succ).2) (fun h=> hj1 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))).symm
   ·exact(hpair_disj _ _ _ _ (fun h=> Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
     (fun h=> hj1 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd i1.succ).2).symm).symm
   ·have hj12:j1≠j2:=fun h=> hne (by rw[h])
    exact hpair_disj _ _ _ _ (fun h=> hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
     (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
     (fun h=> hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
  ·rw[hM_c2]at h1 h2
   simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h1 h2
   rcases h1 with rfl | rfl | ⟨j1,hj1,rfl⟩<;> rcases h2 with rfl|rfl|⟨j2,hj2,rfl⟩
   ·exact(hne rfl).elim
   ·exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i2.succ).2))
     (hP_ne_Q _ (eP p2).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p2).2 _ (qOrd i2.succ).2)
   ·exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (hP_ne_Q _ (eP p2).2 _ (qOrd j2.succ).2) (fun h=> hj2 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))
   ·exact(hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i2.succ).2))
     (hP_ne_Q _ (eP p2).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p2).2 _ (qOrd i2.succ).2)).symm
   ·exact(hne rfl).elim
   ·exact hpair_disj _ _ _ _ (fun h=> Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
     (fun h=> hj2 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd i2.succ).2).symm
   ·exact(hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (hP_ne_Q _ (eP p2).2 _ (qOrd j1.succ).2) (fun h=> hj1 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))).symm
   ·exact(hpair_disj _ _ _ _ (fun h=> Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
     (fun h=> hj1 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd i2.succ).2).symm).symm
   ·have hj12:j1≠j2:=fun h=> hne (by rw[h])
    exact hpair_disj _ _ _ _ (fun h=> hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
     (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
     (fun h=> hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
  ·rw[hM_pi0]at h1 h2
   simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at h1 h2
   rcases h1 with rfl | ⟨j1,rfl⟩<;> rcases h2 with rfl|⟨j2,rfl⟩
   ·exact(hne rfl).elim
   ·exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (fun h=> Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm) (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
   ·exact(hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (fun h=> Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm) (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm).symm
   ·have hj12:j1≠j2:=fun h=> hne (by rw[h])
    exact hpair_disj _ _ _ _ (fun h=> hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
     (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
     (fun h=> hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
  ·rw[hM_pik k]at h1 h2
   simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h1 h2
   rcases h1 with rfl | rfl | ⟨j1,hj1,rfl⟩<;> rcases h2 with rfl|rfl|⟨j2,hj2,rfl⟩
   ·exact(hne rfl).elim
   ·exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (fun h=> Fin.succ_ne_zero k (qOrd.injective (Subtype.ext h))) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm
   ·exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (fun h=> hj2 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm
   ·exact(hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (fun h=> Fin.succ_ne_zero k (qOrd.injective (Subtype.ext h))) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm).symm
   ·exact(hne rfl).elim
   ·exact hpair_disj _ _ _ _ (fun h=> Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
     (fun h=> hj2 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))).symm)
   ·exact(hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
     (fun h=> hj1 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm).symm
   ·exact(hpair_disj _ _ _ _ (fun h=> Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm)
     (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2)
     (fun h=> hj1 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))).symm)).symm
   ·have hj12:j1≠j2:=fun h=> hne (by rw[h])
    exact hpair_disj _ _ _ _ (fun h=> hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
     (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
     (fun h=> hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
 have hpair_eq:∀a b x y:Fin 13,({a,b}:Finset (Fin 13))={x,y} → (a=x∧b=y)∨(a=y∧b=x):=fun a b x y h=> by
  have h1:a∈({x,y}:Finset (Fin 13)):=h▸(by simp:a∈({a,b}:Finset (Fin 13)))
  have h2:b∈({x,y}:Finset (Fin 13)):=h▸(by simp:b∈({a,b}:Finset (Fin 13)))
  have h3:x∈({a,b}:Finset (Fin 13)):=h.symm▸(by simp:x∈({x,y}:Finset (Fin 13)))
  have h4:y∈({a,b}:Finset (Fin 13)):=h.symm▸(by simp:y∈({x,y}:Finset (Fin 13)))
  simp at h1 h2 h3 h4;rcases h1 with rfl | rfl<;> rcases h2 with rfl|rfl<;> simp at h3 h4 ⊢<;> tauto
 have hM_disj_col:∀c₁ c₂:Fin 7,c₁≠c₂ → Disjoint (Mtmpl c₁) (Mtmpl c₂):=fun a b hab=> by
  rw[Finset.disjoint_left];intro e h1 h2
  have hqp_col:∀c:Fin 7,∀j:Fin 4,∀p:Fin 7,
    ({(qOrd j.succ:Fin 13),(eP p:Fin 13)}:Finset (Fin 13))∈Mtmpl c → c+s j=p:=fun c j p hm=> by
   rcases hcover7 c with rfl|rfl|rfl|⟨k,rfl⟩
   ·rw[hM_c1]at hm;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at hm
    rcases hm with h|h|⟨i,_,h⟩
    ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu2⟩
     ·exact(hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
     ·exact(hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
    ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨_,hqp⟩
     ·exact(hP_ne_Q _ (eP p).2 _ (qOrd i1.succ).2 hqp).elim
     ·exact(hP_ne_Q _ (eP p).2 _ (qOrd 0).2 hqp).elim
    ·rcases hpair_eq _ _ _ _ h with⟨hq,hp⟩|⟨hqp,_⟩
     ·have hij:i=j:=Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
      rw[← hij];exact eP.injective (Subtype.ext hp)
     ·exact(hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
   ·rw[hM_c2]at hm;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at hm
    rcases hm with h|h|⟨i,_,h⟩
    ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu2⟩
     ·exact(hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
     ·exact(hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
    ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨_,hqp⟩
     ·exact(hP_ne_Q _ (eP p).2 _ (qOrd i2.succ).2 hqp).elim
     ·exact(hP_ne_Q _ (eP p).2 _ (qOrd 0).2 hqp).elim
    ·rcases hpair_eq _ _ _ _ h with⟨hq,hp⟩|⟨hqp,_⟩
     ·have hij:i=j:=Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
      rw[← hij];exact eP.injective (Subtype.ext hp)
     ·exact(hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
   ·rw[hM_pi0]at hm;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at hm
    rcases hm with h|⟨i,h⟩
    ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu2⟩
     ·exact(hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
     ·exact(hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
    ·rcases hpair_eq _ _ _ _ h with⟨hq,hp⟩|⟨hqp,_⟩
     ·have hij:i=j:=Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
      rw[← hij];exact eP.injective (Subtype.ext hp)
     ·exact(hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
   ·rw[hM_pik k]at hm;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at hm
    rcases hm with h|h|⟨i,_,h⟩
    ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu2⟩
     ·exact(hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
     ·exact(hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
    ·rcases hpair_eq _ _ _ _ h with⟨hq,_⟩|⟨hqp,_⟩
     ·exact(Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq))).elim
     ·exact(hP_ne_Q _ (eP _).2 _ (qOrd j.succ).2 hqp.symm).elim
    ·rcases hpair_eq _ _ _ _ h with⟨hq,hp⟩|⟨hqp,_⟩
     ·have hij:i=j:=Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
      rw[← hij];exact eP.injective (Subtype.ext hp)
     ·exact(hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
  rcases hcover7 a with rfl|rfl|rfl|⟨ka,rfl⟩
  ·rw[hM_c1]at h1;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h1
   rcases h1 with rfl|rfl|⟨j,_,rfl⟩
   ·
    rcases hcover7 b with rfl|rfl|rfl|⟨kb,rfl⟩
    ·exact hab rfl
    ·rw[hM_c2]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hp⟩|⟨hu1,_⟩
      ·exact hp12_raw (eP.injective (Subtype.ext hp))
      ·exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    ·rw[hM_pi0]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at h2
     rcases h2 with h|⟨j,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hpq⟩|⟨hu1,_⟩
      ·exact hP_ne_Q _ (eP p1).2 _ (qOrd 0).2 hpq
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    ·rw[hM_pik kb]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hpq⟩|⟨hu1,_⟩
      ·exact hP_ne_Q _ (eP p1).2 _ (qOrd kb.succ).2 hpq
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
   ·
    rcases hcover7 b with rfl|rfl|rfl|⟨kb,rfl⟩
    ·exact hab rfl
    ·rw[hM_c2]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h with⟨_,hi⟩|⟨h0',_⟩
      ·exact hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext hi)))
      ·exact Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h0')).symm
     ·rcases hpair_eq _ _ _ _ h.symm with⟨_,hqp⟩|⟨hqp,_⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
    ·rw[hM_pi0]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at h2
     rcases h2 with h|⟨j,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h.symm with⟨_,hqp⟩|⟨hqp,_⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
    ·rw[hM_pik kb]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨hqp,_⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
     ·rcases hpair_eq _ _ _ _ h.symm with⟨_,hqp⟩|⟨hqp,_⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
   ·exact hab (add_right_cancel (hqp_col b j (c1+s j) h2).symm)
  ·rw[hM_c2]at h1;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h1
   rcases h1 with rfl|rfl|⟨j,_,rfl⟩
   ·rcases hcover7 b with rfl|rfl|rfl|⟨kb,rfl⟩
    ·rw[hM_c1]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hp⟩|⟨hu1,_⟩
      ·exact hp12_raw (eP.injective (Subtype.ext hp)).symm
      ·exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    ·exact hab rfl
    ·rw[hM_pi0]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at h2
     rcases h2 with h|⟨j,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hpq⟩|⟨hu1,_⟩
      ·exact hP_ne_Q _ (eP p2).2 _ (qOrd 0).2 hpq
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    ·rw[hM_pik kb]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hpq⟩|⟨hu1,_⟩
      ·exact hP_ne_Q _ (eP p2).2 _ (qOrd kb.succ).2 hpq
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
   ·rcases hcover7 b with rfl|rfl|rfl|⟨kb,rfl⟩
    ·rw[hM_c1]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h with⟨_,hi⟩|⟨h0',_⟩
      ·exact hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext hi))).symm
      ·exact Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h0')).symm
     ·rcases hpair_eq _ _ _ _ h.symm with⟨_,hqp⟩|⟨hqp,_⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
    ·exact hab rfl
    ·rw[hM_pi0]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at h2
     rcases h2 with h|⟨j,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h.symm with⟨_,hqp⟩|⟨hqp,_⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
    ·rw[hM_pik kb]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨hqp,_⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
     ·rcases hpair_eq _ _ _ _ h.symm with⟨_,hqp⟩|⟨hqp,_⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
   ·exact hab (add_right_cancel (hqp_col b j (c2+s j) h2).symm)
  ·rw[hM_pi0]at h1;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at h1
   rcases h1 with rfl|⟨j,rfl⟩
   ·
    rcases hcover7 b with rfl|rfl|rfl|⟨kb,rfl⟩
    ·rw[hM_c1]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨hu1,_⟩
      ·exact hP_ne_Q _ (eP p1).2 _ (qOrd 0).2 hqp.symm
      ·exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    ·rw[hM_c2]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨hu1,_⟩
      ·exact hP_ne_Q _ (eP p2).2 _ (qOrd 0).2 hqp.symm
      ·exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    ·exact hab rfl
    ·rw[hM_pik kb]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hq⟩|⟨hu1,_⟩
      ·exact Fin.succ_ne_zero kb (qOrd.injective (Subtype.ext hq)).symm
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
   ·exact hab (add_right_cancel (hqp_col b j (pi 0+s j) h2).symm)
  ·rw[hM_pik ka]at h1;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h1
   rcases h1 with rfl|rfl|⟨j,_,rfl⟩
   ·
    rcases hcover7 b with rfl|rfl|rfl|⟨kb,rfl⟩
    ·rw[hM_c1]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨hu1,_⟩
      ·exact hP_ne_Q _ (eP p1).2 _ (qOrd ka.succ).2 hqp.symm
      ·exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    ·rw[hM_c2]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨hu1,_⟩
      ·exact hP_ne_Q _ (eP p2).2 _ (qOrd ka.succ).2 hqp.symm
      ·exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    ·rw[hM_pi0]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at h2
     rcases h2 with h|⟨j,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hq⟩|⟨hu1,_⟩
      ·exact Fin.succ_ne_zero ka (qOrd.injective (Subtype.ext hq))
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    ·rw[hM_pik kb]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨_,hq⟩|⟨hu1,_⟩
      ·exact hab (congrArg (fun x=> pi x.succ) (Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))))
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
   ·
    rcases hcover7 b with rfl|rfl|rfl|⟨kb,rfl⟩
    ·rw[hM_c1]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨_,hqp⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hq,_⟩|⟨hqp,_⟩
      ·exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
      ·exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
    ·rw[hM_c2]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h with⟨_,hqp⟩|⟨_,hqp⟩<;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hq,_⟩|⟨hqp,_⟩
      ·exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
      ·exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
    ·rw[hM_pi0]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at h2
     rcases h2 with h|⟨j,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hq,_⟩|⟨hqp,_⟩
      ·exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
      ·exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
    ·rw[hM_pik kb]at h2;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at h2
     rcases h2 with h|h|⟨j,_,h⟩
     ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨_,hu1⟩
      ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
      ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
     ·rcases hpair_eq _ _ _ _ h with⟨_,hp⟩|⟨hqp,_⟩
      ·exact hab (congrArg (fun x=> pi x.succ) (hhmd_inj (eP.injective (Subtype.ext hp))))
      ·exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
     ·rcases hpair_eq _ _ _ _ h.symm with⟨hq,_⟩|⟨hqp,_⟩
      ·exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
      ·exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
   ·exact hab (add_right_cancel (hqp_col b j (pi ka.succ+s j) h2).symm)
 have hq_not_Bpi:∀k:Fin 5,(qOrd k:Fin 13)∉B (pi k):=fun k hm=> by
  cases k using Fin.cases with
  | zero=>
   rw[hqOrd0]at hm
   exact hq0_notT (Finset.mem_biUnion.mpr ⟨pi 0,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hm,hq0Q⟩⟩)
  | succ k'=>
   have hqT:(qOrd k'.succ:Fin 13)∈tailQ:=
    Finset.mem_biUnion.mpr ⟨pi k'.succ,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hm,(qOrd k'.succ).2⟩⟩
   obtain⟨j,hj⟩:=htail_in_123 _ hqT
   have hjk:(⟨j.1+1,by omega⟩:Fin 5)=k'.succ:=qOrd.injective (Subtype.ext hj)
   have hjk':(⟨j.1,by omega⟩:Fin 4)=k':=Fin.ext (by have h:=congrArg Fin.val hjk;dsimp only at h ⊢;rw[Fin.val_succ]at h;omega)
   have hcj:cols j=pi k'.succ:=by
    dsimp only[cols];rw[hj,hcolOf_eq _ (pi k'.succ) (Finset.mem_inter.mpr ⟨hm,(qOrd k'.succ).2⟩)]
   have h1:=hhmd_inF j
   rw[hcj,hjk,hjk']at h1
   have h2:=hs_notF (pi k'.succ) k'
   rw[h2]at h1;cases h1
 refine⟨qOrd,i1,i2,p1,p2,N06,hi12,hp12_raw,
  fun c e he=> (Finset.mem_filter.mp he).2.1,
  fun c e he=> (Finset.mem_filter.mp he).2.2,
  fun c e1 h1 e2 h2=> hM_match c e1 (Finset.mem_filter.mp h1).1 e2 (Finset.mem_filter.mp h2).1,
  fun c1' c2' hne=> Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_disj_col c1' c2' hne),
  ?_⟩
 dsimp only
 set used06:=Finset.univ.biUnion N06
 set rem06:=L2s \ used06
 have hu_Q_used:∀q∈Q,({u,q}:Finset (Fin 13))∈used06:=fun q hq=> by
  generalize hk:qOrd.symm ⟨q,hq⟩=k
  have hkeq:(qOrd k:Fin 13)=q:=by rw[← hk];simp
  refine Finset.mem_biUnion.mpr ⟨pi k,Finset.mem_univ _,Finset.mem_filter.mpr ⟨?_,hu_L2 q (Finset.mem_union_right _ hq),?_⟩⟩
  ·revert hkeq;cases k using Fin.cases with
   | zero=> intro hkeq;rw[hM_pi0,← hkeq];simp
   | succ k'=> intro hkeq;rw[hM_pik k',← hkeq];simp
  ·rw[Finset.disjoint_left];intro w hw hwB;simp at hw;rcases hw with rfl|rfl
   ·exact hu_notBc (pi k) hwB
   ·exact hq_not_Bpi k (hkeq.symm▸hwB)
 have hu_p1_used:({u,(eP p1:Fin 13)}:Finset (Fin 13))∈used06:=
  Finset.mem_biUnion.mpr ⟨c1,Finset.mem_univ _,Finset.mem_filter.mpr ⟨by rw[hM_c1];simp,hu_L2 _ (Finset.mem_union_left _ (eP p1).2),
   Finset.disjoint_left.mpr fun w hw hwB=> by simp at hw;rcases hw with rfl|rfl;exact hu_notBc c1 hwB;exact hshift_notBc c1 i1 hwB⟩⟩
 have hu_p2_used:({u,(eP p2:Fin 13)}:Finset (Fin 13))∈used06:=
  Finset.mem_biUnion.mpr ⟨c2,Finset.mem_univ _,Finset.mem_filter.mpr ⟨by rw[hM_c2];simp,hu_L2 _ (Finset.mem_union_left _ (eP p2).2),
   Finset.disjoint_left.mpr fun w hw hwB=> by simp at hw;rcases hw with rfl|rfl;exact hu_notBc c2 hwB;exact hshift_notBc c2 i2 hwB⟩⟩
 have hu_otherP_rem:∀p:Fin 7,p≠p1 → p≠p2 → ({u,(eP p:Fin 13)}:Finset (Fin 13))∈rem06:=fun p hp1 hp2=> by
  refine Finset.mem_sdiff.mpr ⟨hu_L2 _ (Finset.mem_union_left _ (eP p).2),fun hm=> ?_⟩
  obtain⟨c,_,hc⟩:=Finset.mem_biUnion.mp hm
  have hM:=(Finset.mem_filter.mp hc).1
  rcases hcover7 c with rfl|rfl|rfl|⟨k,rfl⟩
  ·rw[hM_c1]at hM;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at hM
   rcases hM with h|h|⟨j,_,h⟩
   ·rcases hpair_eq _ _ _ _ h with⟨_,hp'⟩|⟨hu1,_⟩
    ·exact hp1 (eP.injective (Subtype.ext hp'))
    ·exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
   ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
   ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
    ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
    ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
  ·rw[hM_c2]at hM;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at hM
   rcases hM with h|h|⟨j,_,h⟩
   ·rcases hpair_eq _ _ _ _ h with⟨_,hp'⟩|⟨hu1,_⟩
    ·exact hp2 (eP.injective (Subtype.ext hp'))
    ·exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
   ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩<;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
   ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
    ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
    ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
  ·rw[hM_pi0]at hM;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]at hM
   rcases hM with h|⟨j,h⟩
   ·rcases hpair_eq _ _ _ _ h with⟨_,hpq⟩|⟨hu1,_⟩
    ·exact hP_ne_Q _ (eP p).2 _ (qOrd 0).2 hpq
    ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
   ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
    ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
    ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
  ·rw[hM_pik k]at hM;simp only[Finset.mem_insert,Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]at hM
   rcases hM with h|h|⟨j,_,h⟩
   ·rcases hpair_eq _ _ _ _ h with⟨_,hpq⟩|⟨hu1,_⟩
    ·exact hP_ne_Q _ (eP p).2 _ (qOrd k.succ).2 hpq
    ·exact hu_ne _ (Finset.mem_union_right _ (qOrd k.succ).2) hu1
   ·rcases hpair_eq _ _ _ _ h with⟨hu1,_⟩|⟨hu1,_⟩
    ·exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
    ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
   ·rcases hpair_eq _ _ _ _ h.symm with⟨hu1,_⟩|⟨hu1,_⟩
    ·exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
    ·exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
 have hmiss1:({(qOrd 0:Fin 13),(qOrd i1.succ:Fin 13)}:Finset (Fin 13))∉rem06:=fun hm=> by
  obtain⟨hL2,hnotU⟩:=Finset.mem_sdiff.mp hm
  refine hnotU (Finset.mem_biUnion.mpr ⟨c1,Finset.mem_univ _,Finset.mem_filter.mpr ⟨by rw[hM_c1];simp,hL2,?_⟩⟩)
  rw[Finset.disjoint_left];intro w hw hwB;simp at hw
  rcases hw with rfl|rfl
  ·have:(qOrd 0:Fin 13)∈B c1∩Q:=Finset.mem_inter.mpr ⟨hwB,(qOrd 0).2⟩;rw[hBc1_empty]at this;simp at this
  ·have:(qOrd i1.succ:Fin 13)∈B c1∩Q:=Finset.mem_inter.mpr ⟨hwB,(qOrd i1.succ).2⟩;rw[hBc1_empty]at this;simp at this
 have hmiss2:({(qOrd 0:Fin 13),(qOrd i2.succ:Fin 13)}:Finset (Fin 13))∉rem06:=fun hm=> by
  obtain⟨hL2,hnotU⟩:=Finset.mem_sdiff.mp hm
  refine hnotU (Finset.mem_biUnion.mpr ⟨c2,Finset.mem_univ _,Finset.mem_filter.mpr ⟨by rw[hM_c2];simp,hL2,?_⟩⟩)
  rw[Finset.disjoint_left];intro w hw hwB;simp at hw
  rcases hw with rfl|rfl
  ·have:(qOrd 0:Fin 13)∈B c2∩Q:=Finset.mem_inter.mpr ⟨hwB,(qOrd 0).2⟩;rw[hBc2_empty]at this;simp at this
  ·have:(qOrd i2.succ:Fin 13)∈B c2∩Q:=Finset.mem_inter.mpr ⟨hwB,(qOrd i2.succ).2⟩;rw[hBc2_empty]at this;simp at this
 have hrem_card_eq_nbrs:∀v:Fin 13,(rem06.filter fun e=> v∈e).card=(Finset.univ.filter fun w:Fin 13=> ({v,w}:Finset (Fin 13))∈rem06).card:=fun v=> by
  refine Finset.card_bij (fun e he=> (e.erase v).min' (by
   have he2:e.card=2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).2
   rw[← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,he2];omega)) ?_ ?_ ?_
  ·intro e he
   have heR:=(Finset.mem_filter.mp he).1;have hv:=(Finset.mem_filter.mp he).2
   have he2:e.card=2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2
   have h1:(e.erase v).card=1:=by rw[Finset.card_erase_of_mem hv,he2]
   obtain⟨w,hw⟩:=Finset.card_eq_one.mp h1
   have hmin:(e.erase v).min' ⟨w,by rw[hw];simp⟩=w:=by simp[hw]
   have heeq:e={v,w}:=by rw[← Finset.insert_erase hv,hw]
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmin.symm▸heeq▸heR⟩
  ·intro e1 h1 e2 h2 heq
   have h1v:=(Finset.mem_filter.mp h1).2;have h2v:=(Finset.mem_filter.mp h2).2
   have h1c:(e1.erase v).card=1:=by rw[Finset.card_erase_of_mem h1v,(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).2]
   have h2c:(e2.erase v).card=1:=by rw[Finset.card_erase_of_mem h2v,(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2]
   obtain⟨w1,hw1⟩:=Finset.card_eq_one.mp h1c;obtain⟨w2,hw2⟩:=Finset.card_eq_one.mp h2c
   have hm1:(e1.erase v).min' ⟨w1,by rw[hw1];simp⟩=w1:=by simp[hw1]
   have hm2:(e2.erase v).min' ⟨w2,by rw[hw2];simp⟩=w2:=by simp[hw2]
   rw[hm1,hm2]at heq;subst heq
   rw[← Finset.insert_erase h1v,hw1,← Finset.insert_erase h2v,hw2]
  ·intro w hw
   have hwR:=(Finset.mem_filter.mp hw).2
   have hvw:v≠w:=fun h=> by
    have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hwR).1).2;rw[h,Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
   refine⟨{v,w},Finset.mem_filter.mpr ⟨hwR,by simp⟩,?_⟩
   have her:({v,w}:Finset (Fin 13)).erase v={w}:=by ext x;simp;intro h;rw[h];exact hvw.symm
   simp[her]
 have hQ_nbr_sub:∀q∈Q,(Finset.univ.filter fun w:Fin 13=> ({q,w}:Finset (Fin 13))∈rem06)⊆P∪Q:=fun q hq w hw=> by
  have hR:=(Finset.mem_filter.mp hw).2
  by_cases hwu:w=u
  ·subst hwu;exfalso;rw[Finset.pair_comm]at hR;exact(Finset.mem_sdiff.mp hR).2 (hu_Q_used q hq)
  ·
   by_contra hnotW
   have hcardW:(P∪Q).card=12:=by rw[Finset.card_union_of_disjoint hPQ,hP7,hQ5]
   have hsub:insert u (insert w (P∪Q))⊆Finset.univ:=Finset.subset_univ _
   have hc:=Finset.card_le_card hsub
   have hu_notIns:u∉insert w (P∪Q):=fun h=> by
    rcases Finset.mem_insert.mp h with h1|h2;exact hwu h1.symm;exact hu_notW (hW.symm▸h2)
   rw[Finset.card_insert_of_notMem hu_notIns,
    Finset.card_insert_of_notMem hnotW,hcardW,Finset.card_univ,Fintype.card_fin]at hc;omega
 have hQP_rem_cases:∀(j:Fin 4) (p:Fin 7),
   ({(qOrd j.succ:Fin 13),(eP p:Fin 13)}:Finset (Fin 13))∈rem06 →
   p -s j=pi j.succ∨(p -s j=c1∧j=i1)∨(p -s j=c2∧j=i2)∨(qOrd j.succ:Fin 13)∈B (p -s j):=fun j p hm=> by
  obtain⟨hL2,hnotU⟩:=Finset.mem_sdiff.mp hm
  set c:=p -s j
  have hcp:c+s j=p:=sub_add_cancel p (s j)
  by_contra hnone;push Not at hnone
  obtain⟨hne_pi,hne_c1,hne_c2,hnotB⟩:=hnone
  refine hnotU (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨?_,hL2,?_⟩⟩)
  ·rcases hcover7 c with hc|hc|hc|⟨k,hc⟩
   ·rw[hc,hM_c1];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
     ⟨j,Finset.mem_erase.mpr ⟨hne_c1 hc,Finset.mem_univ _⟩,by rw[← hc,hcp]⟩))
   ·rw[hc,hM_c2];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
     ⟨j,Finset.mem_erase.mpr ⟨hne_c2 hc,Finset.mem_univ _⟩,by rw[← hc,hcp]⟩))
   ·rw[hc,hM_pi0];exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw[← hc,hcp]⟩)
   ·have hjk:j≠k:=fun h=> hne_pi (hc.trans (by rw[h]))
    rw[hc,hM_pik k];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
     ⟨j,Finset.mem_erase.mpr ⟨hjk,Finset.mem_univ _⟩,by rw[← hc,hcp]⟩))
  ·rw[Finset.disjoint_left];intro w hw hwB;simp at hw;rcases hw with rfl|rfl
   ·exact hnotB hwB
   ·exact hshift_notBc c j (hcp.symm▸hwB)
 have hQ0P_rem:∀p:Fin 7,
   ({(qOrd 0:Fin 13),(eP p:Fin 13)}:Finset (Fin 13))∈rem06 →
   ∀k:Fin 4,p≠pi k.succ+s k:=fun p hm k heq=> by
  obtain⟨hL2,hnotU⟩:=Finset.mem_sdiff.mp hm
  refine hnotU (Finset.mem_biUnion.mpr ⟨pi k.succ,Finset.mem_univ _,Finset.mem_filter.mpr ⟨by rw[hM_pik k,heq];simp,hL2,?_⟩⟩)
  rw[Finset.disjoint_left];intro w hw hwB;simp at hw;rcases hw with rfl|rfl
  ·exact hq0_notT (Finset.mem_biUnion.mpr ⟨pi k.succ,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hqOrd0▸hwB,hq0Q⟩⟩)
  ·exact hshift_notBc (pi k.succ) k (heq▸hwB)
 have htail_hmd_notL2:∀(j:Fin 4) (c0:Fin 7),(qOrd j.succ:Fin 13)∈B c0 →
   ({(qOrd j.succ:Fin 13),(eP (pi j.succ+s j):Fin 13)}:Finset (Fin 13))∉rem06:=fun j c0 hmem hm=> by
  have hL2:=(Finset.mem_sdiff.mp hm).1
  have hqT:(qOrd j.succ:Fin 13)∈tailQ:=Finset.mem_biUnion.mpr ⟨c0,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hmem,(qOrd j.succ).2⟩⟩
  obtain⟨j3,hj3⟩:=htail_in_123 _ hqT
  have hjeq_succ:(⟨j3.1+1,by omega⟩:Fin 5)=j.succ:=qOrd.injective (Subtype.ext hj3)
  have hjeq:(⟨j3.1,by omega⟩:Fin 4)=j:=Fin.ext (by have h:=congrArg Fin.val hjeq_succ;dsimp only at h ⊢;rw[Fin.val_succ]at h;omega)
  have hcj:cols j3=c0:=by dsimp only[cols];rw[hj3,hcolOf_eq _ c0 (Finset.mem_inter.mpr ⟨hmem,(qOrd j.succ).2⟩)]
  have h1:=hhmd_inF j3;rw[hcj,hjeq_succ,hjeq]at h1
  have hpBc0:(eP (pi j.succ+s j):Fin 13)∈B c0:=by
   have hk':pi j.succ+s j=c0∨pi j.succ+s j=c0+1∨pi j.succ+s j=c0+3:=
    isFanoPt_true_cases c0 (pi j.succ+s j) h1
   have:(eP (pi j.succ+s j):Fin 13)∈B c0∩P:=by
    rw[hBP c0];simp only[Finset.mem_insert,Finset.mem_singleton]
    rcases hk' with h|h|h<;> simp[h]
   exact(Finset.mem_inter.mp this).1
  exact(mem_L2_iff L hsize hlin hcov (hP_ne_Q _ (eP _).2 _ (qOrd j.succ).2).symm).mp hL2 (B c0) (hBL3 c0) ⟨hmem,hpBc0⟩
 have hRP06:∀q∈Q,(P.filter fun p=> ({q,p}:Finset (Fin 13))∈rem06).card≤
   if q=(qOrd 0:Fin 13) then 3 else 2:=fun q hq=> by
  generalize hk:qOrd.symm ⟨q,hq⟩=k
  have hkeq:(qOrd k:Fin 13)=q:=by rw[← hk];simp
  revert hkeq;cases k using Fin.cases with
  | zero=>
   intro hkeq
   rw[if_pos hkeq.symm]
   set Hmd:=(Finset.univ:Finset (Fin 4)).image fun i=> (eP (pi i.succ+s i):Fin 13)
   have hHmd4:Hmd.card=4:=by
    rw[Finset.card_image_of_injective _ (fun a b h=> hhmd_inj (eP.injective (Subtype.ext h))),Finset.card_univ,Fintype.card_fin]
   have hHmd_sub:Hmd⊆P:=Finset.image_subset_iff.mpr fun i _=> (eP _).2
   have hsub:(P.filter fun p=> ({q,p}:Finset (Fin 13))∈rem06)⊆P \ Hmd:=fun p hp=> by
    obtain⟨hpP,hpR⟩:=Finset.mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨hpP,fun hH=> ?_⟩
    obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hH
    exact hQ0P_rem (pi i.succ+s i) (hkeq▸hpR) i rfl
   have hc:=Finset.card_le_card hsub
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hHmd_sub,hP7,hHmd4]at hc;exact hc
  | succ j=>
   intro hkeq
   have hne0:q≠(qOrd 0:Fin 13):=fun h=> Fin.succ_ne_zero j (qOrd.injective (Subtype.ext (hkeq.trans h)))
   rw[if_neg hne0]
   by_cases htail:∃c0:Fin 7,(qOrd j.succ:Fin 13)∈B c0
   ·obtain⟨c0,hc0⟩:=htail
    have hsub:(P.filter fun p=> ({q,p}:Finset (Fin 13))∈rem06)⊆
      {(eP (c0+s j):Fin 13),(eP (if j=i1 then p1 else p2):Fin 13)}:=fun p hp=> by
     obtain⟨hpP,hpR⟩:=Finset.mem_filter.mp hp
     set p':=eP.symm ⟨p,hpP⟩
     have hp'eq:(eP p':Fin 13)=p:=by simp[p']
     have hcas:=hQP_rem_cases j p' (hkeq▸hp'eq▸hpR)
     rcases hcas with h1|⟨h1,hji1⟩|⟨h1,hji2⟩|hB'
     ·exfalso;have:p'=pi j.succ+s j:=by rw[← h1,sub_add_cancel]
      exact htail_hmd_notL2 j c0 hc0 (this▸hkeq▸hp'eq▸hpR)
     ·have:p'=p1:=by dsimp only[p1];rw[← hji1,← h1,sub_add_cancel]
      simp[← hp'eq,this,hji1]
     ·have:p'=p2:=by dsimp only[p2];rw[← hji2,← h1,sub_add_cancel]
      have hne1:j≠i1:=hji2▸hi12.symm
      simp[← hp'eq,this,hne1]
     ·have hceq:p' -s j=c0:=by
       by_contra hne
       exact Finset.disjoint_left.mp (hBQ _ _ hne) (Finset.mem_inter.mpr ⟨hB',(qOrd j.succ).2⟩) (Finset.mem_inter.mpr ⟨hc0,(qOrd j.succ).2⟩)
      have:p'=c0+s j:=by rw[← hceq,sub_add_cancel]
      simp[← hp'eq,this]
    exact(Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
   ·push Not at htail
    have hsub:(P.filter fun p=> ({q,p}:Finset (Fin 13))∈rem06)⊆
      {(eP (pi j.succ+s j):Fin 13),(eP (if j=i1 then p1 else p2):Fin 13)}:=fun p hp=> by
     obtain⟨hpP,hpR⟩:=Finset.mem_filter.mp hp
     set p':=eP.symm ⟨p,hpP⟩
     have hp'eq:(eP p':Fin 13)=p:=by simp[p']
     have hcas:=hQP_rem_cases j p' (hkeq▸hp'eq▸hpR)
     rcases hcas with h1|⟨h1,hji1⟩|⟨h1,hji2⟩|hB'
     ·have:p'=pi j.succ+s j:=by rw[← h1,sub_add_cancel]
      simp[← hp'eq,this]
     ·have:p'=p1:=by dsimp only[p1];rw[← hji1,← h1,sub_add_cancel]
      simp[← hp'eq,this,hji1]
     ·have:p'=p2:=by dsimp only[p2];rw[← hji2,← h1,sub_add_cancel]
      have hne1:j≠i1:=hji2▸hi12.symm
      simp[← hp'eq,this,hne1]
     ·exact(htail _ hB').elim
    exact(Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
 have hRQ06:∀q∈Q,(Q.filter fun q'=> ({q,q'}:Finset (Fin 13))∈rem06).card≤
   if q=(qOrd 0:Fin 13) then 2 else if q=(qOrd i1.succ:Fin 13)∨q=(qOrd i2.succ:Fin 13) then 3 else 4:=fun q hq=> by
  have hnot_self:q∉Q.filter fun q'=> ({q,q'}:Finset (Fin 13))∈rem06:=fun hm=> by
   have h2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).2).1).2
   rw[Finset.pair_eq_singleton,Finset.card_singleton]at h2;omega
  split_ifs with h0 h12
  ·subst h0
   have hsub:(Q.filter fun q'=> ({(qOrd 0:Fin 13),q'}:Finset (Fin 13))∈rem06)⊆
     Q \ {(qOrd 0:Fin 13),(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}:=fun q' hq'=> by
    obtain⟨hq'Q,hR⟩:=Finset.mem_filter.mp hq'
    refine Finset.mem_sdiff.mpr ⟨hq'Q,fun hm=> ?_⟩
    simp only[Finset.mem_insert,Finset.mem_singleton]at hm
    rcases hm with rfl|rfl|rfl
    ·exact hnot_self hq'
    ·exact hmiss1 hR
    ·exact hmiss2 hR
   have h3sub:({(qOrd 0:Fin 13),(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}:Finset _)⊆Q:=fun w hw=> by
    simp only[Finset.mem_insert,Finset.mem_singleton]at hw;rcases hw with rfl|rfl|rfl;exact(qOrd 0).2;exact(qOrd i1.succ).2;exact(qOrd i2.succ).2
   have hne01:(qOrd 0:Fin 13)≠(qOrd i1.succ:Fin 13):=fun h=> Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h)).symm
   have hne02:(qOrd 0:Fin 13)≠(qOrd i2.succ:Fin 13):=fun h=> Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h)).symm
   have hne12:(qOrd i1.succ:Fin 13)≠(qOrd i2.succ:Fin 13):=fun h=> hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
   have hc:=Finset.card_le_card hsub
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr h3sub,Finset.card_insert_of_notMem (by simp[hne01,hne02]),Finset.card_pair hne12,hQ5]at hc
   exact hc
  ·have hsub:(Q.filter fun q'=> ({q,q'}:Finset (Fin 13))∈rem06)⊆Q \ {q,(qOrd 0:Fin 13)}:=fun q' hq'=> by
    obtain⟨hq'Q,hR⟩:=Finset.mem_filter.mp hq'
    refine Finset.mem_sdiff.mpr ⟨hq'Q,fun hm=> ?_⟩
    simp only[Finset.mem_insert,Finset.mem_singleton]at hm
    rcases hm with rfl|rfl
    ·exact hnot_self hq'
    ·rw[Finset.pair_comm]at hR;rcases h12 with rfl|rfl;exact hmiss1 hR;exact hmiss2 hR
   have h2sub:({q,(qOrd 0:Fin 13)}:Finset _)⊆Q:=fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hq;exact(qOrd 0).2
   have hc:=Finset.card_le_card hsub
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr h2sub,Finset.card_pair h0,hQ5]at hc;exact hc
  ·have hsub:(Q.filter fun q'=> ({q,q'}:Finset (Fin 13))∈rem06)⊆Q.erase q:=fun q' hq'=>
    Finset.mem_erase.mpr ⟨fun h=> hnot_self (h▸hq'),(Finset.mem_filter.mp hq').1⟩
   have hc:=Finset.card_le_card hsub;rw[Finset.card_erase_of_mem hq,hQ5]at hc;exact hc
 have hrd06_Q:∀q∈Q,(rem06.filter fun e=> q∈e).card≤ 5 -dex q:=fun q hq=> by
  rw[hrem_card_eq_nbrs q]
  set Nq:=Finset.univ.filter fun w:Fin 13=> ({q,w}:Finset (Fin 13))∈rem06
  have hsplit:Nq.card=(P.filter fun p=> ({q,p}:Finset (Fin 13))∈rem06).card+
    (Q.filter fun q'=> ({q,q'}:Finset (Fin 13))∈rem06).card:=by
   have hu:(P.filter fun p=> ({q,p}:Finset (Fin 13))∈rem06)∪(Q.filter fun q'=> ({q,q'}:Finset (Fin 13))∈rem06)=Nq:=by
    ext w;simp only[Nq,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    exact⟨fun h=> by rcases h with⟨_,h⟩|⟨_,h⟩<;> exact h,fun h=> by
     rcases Finset.mem_union.mp (hQ_nbr_sub q hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) with hP|hQ
     ·exact Or.inl ⟨hP,h⟩
     ·exact Or.inr ⟨hQ,h⟩⟩
   rw[← hu,Finset.card_union_of_disjoint (hPQ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  generalize hk:qOrd.symm ⟨q,hq⟩=k
  have hkeq:(qOrd k:Fin 13)=q:=by rw[← hk];simp
  revert hkeq;cases k using Fin.cases with
  | zero=>
   intro hkeq
   set Hmd:=(Finset.univ:Finset (Fin 4)).image fun i=> (eP (pi i.succ+s i):Fin 13)
   set AllQ:=Q \ {(qOrd 0:Fin 13),(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}
   set AllP:=P \ Hmd
   have hAllQ2:AllQ.card=2:=by
    have h3sub:({(qOrd 0:Fin 13),(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}:Finset _)⊆Q:=fun w hw=> by
     simp only[Finset.mem_insert,Finset.mem_singleton]at hw;rcases hw with rfl|rfl|rfl;exact(qOrd 0).2;exact(qOrd i1.succ).2;exact(qOrd i2.succ).2
    have hne01:(qOrd 0:Fin 13)≠(qOrd i1.succ:Fin 13):=fun h=> Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h)).symm
    have hne02:(qOrd 0:Fin 13)≠(qOrd i2.succ:Fin 13):=fun h=> Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h)).symm
    have hne12:(qOrd i1.succ:Fin 13)≠(qOrd i2.succ:Fin 13):=fun h=> hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr h3sub,Finset.card_insert_of_notMem (by simp[hne01,hne02]),Finset.card_pair hne12,hQ5]
   have hAllP3:AllP.card=3:=by
    have hHmd4:Hmd.card=4:=by
     rw[Finset.card_image_of_injective _ (fun a b h=> hhmd_inj (eP.injective (Subtype.ext h))),Finset.card_univ,Fintype.card_fin]
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.image_subset_iff.mpr fun i _=> (eP _).2),hP7,hHmd4]
   set All:=AllP∪AllQ
   have hAll5:All.card=5:=by
    rw[Finset.card_union_of_disjoint (hPQ.mono Finset.sdiff_subset Finset.sdiff_subset),hAllP3,hAllQ2]
   have hNq_sub:Nq⊆All:=fun w hw=> by
    have hR:=(Finset.mem_filter.mp hw).2
    rcases Finset.mem_union.mp (hQ_nbr_sub q hq hw) with hwP|hwQ
    ·refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwP,fun hH=> ?_⟩)
     obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hH;exact hQ0P_rem _ (hkeq▸hR) i rfl
    ·refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwQ,fun hm=> ?_⟩)
     simp only[Finset.mem_insert,Finset.mem_singleton]at hm
     rcases hm with h0|h1|h2
     ·have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
      rw[h0,hkeq,Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
     ·rw[← hkeq,h1]at hR;exact hmiss1 hR
     ·rw[← hkeq,h2]at hR;exact hmiss2 hR
   set E0:=extra.filter fun X=> q∈X
   have hpick:∀X∈E0,∃w∈All \ Nq,w∈X:=fun X hX=> by
    have hXex:=(Finset.mem_filter.mp hX).1;have hqX:=(Finset.mem_filter.mp hX).2
    have hnot:=h_avoid_i12 X hXex (hqOrd0.symm▸hkeq▸hqX)
    rw[Finset.not_subset]at hnot
    obtain⟨w,hwXQ,hw_not⟩:=hnot
    have hwX:=(Finset.mem_inter.mp hwXQ).1;have hwQ:=(Finset.mem_inter.mp hwXQ).2
    have hwne:w≠q:=fun h=> hw_not (by rw[h,← hkeq,hqOrd0];simp)
    refine⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwQ,fun hm=> hw_not (hqOrd0▸hm)⟩),fun hwNq=> ?_⟩,hwX⟩
    exact(mem_L2_iff L hsize hlin hcov hwne.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNq).2).1 X (Finset.mem_sdiff.mp hXex).1 ⟨hqX,hwX⟩
   let f:Finset (Fin 13) → Fin 13:=fun X=> if h:X∈E0 then Classical.choose (hpick X h) else q
   have hinj:E0.card≤ (All \ Nq).card:=Finset.card_le_card_of_injOn f (fun X hX=> by rw[Finset.mem_coe]at hX ⊢;dsimp only[f];rw[dif_pos hX];exact(Classical.choose_spec (hpick X hX)).1)
    (fun X1 h1 X2 h2 heq=> by
     rw[Finset.mem_coe]at h1 h2
     dsimp only[f]at heq;rw[dif_pos h1,dif_pos h2]at heq
     set w:=Classical.choose (hpick X1 h1)
     have hwAll:w∈All:=(Finset.mem_sdiff.mp (Classical.choose_spec (hpick X1 h1)).1).1
     have hwne:w≠q:=fun h=> by
      rw[h]at hwAll;rcases Finset.mem_union.mp hwAll with hP|hQ
      ·exact hP_ne_Q _ (Finset.mem_sdiff.mp hP).1 q hq rfl
      ·exact(Finset.mem_sdiff.mp hQ).2 (by rw[← hkeq];simp)
     by_contra hne
     have h2s:({q,w}:Finset _)⊆X1∩X2:=fun z hz=> by
      simp at hz;rw[Finset.mem_inter];rcases hz with rfl|rfl
      ·exact⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩
      ·exact⟨(Classical.choose_spec (hpick X1 h1)).2,heq▸(Classical.choose_spec (hpick X2 h2)).2⟩
     have hc:=(Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
      X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1 hne)
     rw[Finset.card_pair hwne.symm]at hc;omega)
   rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hNq_sub,hAll5]at hinj
   have hle5:Nq.card≤ 5:=(Finset.card_le_card hNq_sub).trans (by omega)
   dsimp only[dex];change Nq.card≤ 5 -E0.card;omega
  | succ j=>
   intro hkeq
   have hne0:q≠(qOrd 0:Fin 13):=fun h=> Fin.succ_ne_zero j (qOrd.injective (Subtype.ext (hkeq.trans h)))
   by_cases hj12:j=i1∨j=i2
   ·
    set AllQ:=Q \ {q,(qOrd 0:Fin 13)}
    have hAllQ3:AllQ.card=3:=by
     have h2s:({q,(qOrd 0:Fin 13)}:Finset _)⊆Q:=fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hq;exact(qOrd 0).2
     rw[Finset.card_sdiff,Finset.inter_eq_left.mpr h2s,Finset.card_pair hne0,hQ5]
    set pA:Fin 13:=if h:∃c0:Fin 7,q∈B c0 then (eP (Classical.choose h+s j):Fin 13) else (eP (pi j.succ+s j):Fin 13)
    set pB:Fin 13:=(eP (if j=i1 then p1 else p2):Fin 13)
    set AllP:Finset (Fin 13):={pA,pB}
    have hAllP_sub:AllP⊆P:=fun w hw=> by
     simp only[AllP,Finset.mem_insert,Finset.mem_singleton]at hw
     rcases hw with rfl|rfl
     ·dsimp only[pA];split_ifs<;> exact(eP _).2
     ·exact(eP _).2
    have hAllP_le2:AllP.card≤ 2:=(Finset.card_insert_le _ _).trans (by simp)
    set All:=AllP∪AllQ
    have hAll_le5:All.card≤ 5:=by
     calc All.card=AllP.card+AllQ.card:=Finset.card_union_of_disjoint (hPQ.mono hAllP_sub Finset.sdiff_subset)
       _≤ 5:=by omega
    have hNq_sub:Nq⊆All:=fun w hw=> by
     have hR:=(Finset.mem_filter.mp hw).2
     rcases Finset.mem_union.mp (hQ_nbr_sub q hq hw) with hwP|hwQ
     ·refine Finset.mem_union_left _ ?_
      set p':=eP.symm ⟨w,hwP⟩
      have hp'eq:(eP p':Fin 13)=w:=by simp[p']
      have hcas:=hQP_rem_cases j p' (hkeq▸hp'eq▸hR)
      rcases hcas with h1|⟨h1,hji1⟩|⟨h1,hji2⟩|hB'
      ·have hp1':p'=pi j.succ+s j:=by rw[← h1,sub_add_cancel]
       by_cases htail:∃c0:Fin 7,q∈B c0
       ·obtain⟨c0,hc0⟩:=htail
        exact(htail_hmd_notL2 j c0 (hkeq.symm▸hc0) (hp1'▸hkeq▸hp'eq▸hR)).elim
       ·simp[AllP,pA,htail,← hp'eq,hp1']
      ·have:p'=p1:=by dsimp only[p1];rw[← hji1,← h1,sub_add_cancel]
       simp[AllP,pB,← hp'eq,this,hji1]
      ·have:p'=p2:=by dsimp only[p2];rw[← hji2,← h1,sub_add_cancel]
       have hne1:j≠i1:=hji2▸hi12.symm
       simp[AllP,pB,← hp'eq,this,hne1]
      ·have htail:∃c0:Fin 7,q∈B c0:=⟨p' -s j,hkeq▸hB'⟩
       have hceq:p' -s j=Classical.choose htail:=by
        by_contra hne
        exact Finset.disjoint_left.mp (hBQ _ _ hne) (Finset.mem_inter.mpr ⟨hB',(qOrd j.succ).2⟩)
         (Finset.mem_inter.mpr ⟨hkeq.symm▸Classical.choose_spec htail,(qOrd j.succ).2⟩)
       have:p'=Classical.choose htail+s j:=by rw[← hceq,sub_add_cancel]
       simp[AllP,pA,htail,← hp'eq,this]
     ·refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwQ,fun hm=> ?_⟩)
      simp only[Finset.mem_insert,Finset.mem_singleton]at hm
      rcases hm with rfl|rfl
      ·have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2;rw[Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
      ·rw[Finset.pair_comm]at hR;rcases hj12 with rfl|rfl;exact hmiss1 (hkeq▸hR);exact hmiss2 (hkeq▸hR)
    set Eq:=extra.filter fun X=> q∈X
    have hpick:∀X∈Eq,∃w∈All \ Nq,w∈X:=fun X hX=> by
     have hXex:=(Finset.mem_filter.mp hX).1;have hqX:=(Finset.mem_filter.mp hX).2
     have hex_w:∃w∈X∩Q,w≠q∧w≠(qOrd 0:Fin 13):=by
      by_contra hno;push Not at hno
      have h2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hXex).2
      obtain⟨y,hy⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hqX,hq⟩)];omega:0< ((X∩Q).erase q).card)
      have hyne:y≠q:=(Finset.mem_erase.mp hy).1
      have hy0:y=(qOrd 0:Fin 13):=hno y (Finset.mem_of_mem_erase hy) hyne
      have hq0X:q0∈X:=hqOrd0▸hy0▸(Finset.mem_inter.mp (Finset.mem_of_mem_erase hy)).1
      refine h_avoid_i12 X hXex hq0X (fun z hz=> ?_)
      by_cases hzq:z=q
      ·subst hzq;rcases hj12 with rfl|rfl<;> simp[← hkeq]
      ·have:=hno z hz hzq;rw[this,hqOrd0];simp
     obtain⟨w,hwXQ,hwq,hw0⟩:=hex_w
     refine⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwXQ).2,by simp[hwq,hw0]⟩),fun hwNq=> ?_⟩,
      (Finset.mem_inter.mp hwXQ).1⟩
     exact(mem_L2_iff L hsize hlin hcov hwq.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNq).2).1 X (Finset.mem_sdiff.mp hXex).1 ⟨hqX,(Finset.mem_inter.mp hwXQ).1⟩
    let f:Finset (Fin 13) → Fin 13:=fun X=> if h:X∈Eq then Classical.choose (hpick X h) else q
    have hinj:Eq.card≤ (All \ Nq).card:=Finset.card_le_card_of_injOn f (fun X hX=> by rw[Finset.mem_coe]at hX ⊢;dsimp only[f];rw[dif_pos hX];exact(Classical.choose_spec (hpick X hX)).1)
     (fun X1 h1 X2 h2 heq=> by
      rw[Finset.mem_coe]at h1 h2
      dsimp only[f]at heq;rw[dif_pos h1,dif_pos h2]at heq
      set w:=Classical.choose (hpick X1 h1)
      have hwAll:w∈All:=(Finset.mem_sdiff.mp (Classical.choose_spec (hpick X1 h1)).1).1
      have hwne:w≠q:=fun h=> by
       rw[h]at hwAll;rcases Finset.mem_union.mp hwAll with hP|hQ
       ·exact hP_ne_Q _ (hAllP_sub hP) q hq rfl
       ·exact(Finset.mem_sdiff.mp hQ).2 (by simp)
      by_contra hne
      have h2s:({q,w}:Finset _)⊆X1∩X2:=fun z hz=> by
       simp at hz;rw[Finset.mem_inter];rcases hz with rfl|rfl
       ·exact⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩
       ·exact⟨(Classical.choose_spec (hpick X1 h1)).2,heq▸(Classical.choose_spec (hpick X2 h2)).2⟩
      have hc:=(Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
       X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1 hne)
      rw[Finset.card_pair hwne.symm]at hc;omega)
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hNq_sub]at hinj
    have hle5:Nq.card≤ All.card:=Finset.card_le_card hNq_sub
    dsimp only[dex];change Nq.card≤ 5 -Eq.card;omega
   ·
    push Not at hj12
    set AllQ:=Q.erase q
    have hAllQ4:AllQ.card=4:=by rw[Finset.card_erase_of_mem hq,hQ5]
    set pA:Fin 13:=if h:∃c0:Fin 7,q∈B c0 then (eP (Classical.choose h+s j):Fin 13) else (eP (pi j.succ+s j):Fin 13)
    set AllP:Finset (Fin 13):={pA}
    have hAllP_sub:AllP⊆P:=fun w hw=> by
     rw[Finset.mem_singleton]at hw;subst hw;dsimp only[pA];split_ifs<;> exact(eP _).2
    set All:=AllP∪AllQ
    have hAll5:All.card=5:=by
     rw[Finset.card_union_of_disjoint (hPQ.mono hAllP_sub (Finset.erase_subset _ _)),Finset.card_singleton,hAllQ4]
    have hNq_sub:Nq⊆All:=fun w hw=> by
     have hR:=(Finset.mem_filter.mp hw).2
     rcases Finset.mem_union.mp (hQ_nbr_sub q hq hw) with hwP|hwQ
     ·refine Finset.mem_union_left _ ?_
      set p':=eP.symm ⟨w,hwP⟩
      have hp'eq:(eP p':Fin 13)=w:=by simp[p']
      have hcas:=hQP_rem_cases j p' (hkeq▸hp'eq▸hR)
      rcases hcas with h1|⟨_,hji1⟩|⟨_,hji2⟩|hB'
      ·have hp1':p'=pi j.succ+s j:=by rw[← h1,sub_add_cancel]
       by_cases htail:∃c0:Fin 7,q∈B c0
       ·obtain⟨c0,hc0⟩:=htail
        exact(htail_hmd_notL2 j c0 (hkeq.symm▸hc0) (hp1'▸hkeq▸hp'eq▸hR)).elim
       ·simp[AllP,pA,htail,← hp'eq,hp1']
      ·exact(hj12.1 hji1).elim
      ·exact(hj12.2 hji2).elim
      ·have htail:∃c0:Fin 7,q∈B c0:=⟨p' -s j,hkeq▸hB'⟩
       have hceq:p' -s j=Classical.choose htail:=by
        by_contra hne
        exact Finset.disjoint_left.mp (hBQ _ _ hne) (Finset.mem_inter.mpr ⟨hB',(qOrd j.succ).2⟩)
         (Finset.mem_inter.mpr ⟨hkeq.symm▸Classical.choose_spec htail,(qOrd j.succ).2⟩)
       have:p'=Classical.choose htail+s j:=by rw[← hceq,sub_add_cancel]
       simp[AllP,pA,htail,← hp'eq,this]
     ·refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h=> ?_,hwQ⟩)
      subst h;have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2;rw[Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
    set Eq:=extra.filter fun X=> q∈X
    have hpick:∀X∈Eq,∃w∈All \ Nq,w∈X:=fun X hX=> by
     have hXex:=(Finset.mem_filter.mp hX).1;have hqX:=(Finset.mem_filter.mp hX).2
     have h2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hXex).2
     obtain⟨w,hw⟩:=Finset.card_pos.mp (by rw[Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hqX,hq⟩)];omega:0< ((X∩Q).erase q).card)
     have hwne:w≠q:=(Finset.mem_erase.mp hw).1
     have hwXQ:=Finset.mem_of_mem_erase hw
     refine⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwne,(Finset.mem_inter.mp hwXQ).2⟩),fun hwNq=> ?_⟩,
      (Finset.mem_inter.mp hwXQ).1⟩
     exact(mem_L2_iff L hsize hlin hcov hwne.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNq).2).1 X (Finset.mem_sdiff.mp hXex).1 ⟨hqX,(Finset.mem_inter.mp hwXQ).1⟩
    let f:Finset (Fin 13) → Fin 13:=fun X=> if h:X∈Eq then Classical.choose (hpick X h) else q
    have hinj:Eq.card≤ (All \ Nq).card:=Finset.card_le_card_of_injOn f (fun X hX=> by rw[Finset.mem_coe]at hX ⊢;dsimp only[f];rw[dif_pos hX];exact(Classical.choose_spec (hpick X hX)).1)
     (fun X1 h1 X2 h2 heq=> by
      rw[Finset.mem_coe]at h1 h2
      dsimp only[f]at heq;rw[dif_pos h1,dif_pos h2]at heq
      set w:=Classical.choose (hpick X1 h1)
      have hwAll:w∈All:=(Finset.mem_sdiff.mp (Classical.choose_spec (hpick X1 h1)).1).1
      have hwne:w≠q:=fun h=> by
       rw[h]at hwAll;rcases Finset.mem_union.mp hwAll with hP|hQ
       ·exact hP_ne_Q _ (hAllP_sub hP) q hq rfl
       ·exact(Finset.mem_erase.mp hQ).1 rfl
      by_contra hne
      have h2s:({q,w}:Finset _)⊆X1∩X2:=fun z hz=> by
       simp at hz;rw[Finset.mem_inter];rcases hz with rfl|rfl
       ·exact⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩
       ·exact⟨(Classical.choose_spec (hpick X1 h1)).2,heq▸(Classical.choose_spec (hpick X2 h2)).2⟩
      have hc:=(Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
       X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1 hne)
      rw[Finset.card_pair hwne.symm]at hc;omega)
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hNq_sub,hAll5]at hinj
    have hle5:Nq.card≤ 5:=(Finset.card_le_card hNq_sub).trans (by omega)
    dsimp only[dex];change Nq.card≤ 5 -Eq.card;omega
 let excP (p:Fin 7):ℕ:=(Finset.univ.filter fun j:Fin 4=> (qOrd j.succ:Fin 13)∈B (p -s j)).card
 let exc (v:Fin 13):ℕ:=if h:v∈P then excP (eP.symm ⟨v,h⟩) else 0
 have hexc_sum:∑v∈P,exc v≤ Etot:=by
  have h1:∑v∈P,exc v=∑p:Fin 7,excP p:=by
   refine Finset.sum_bij (fun v hv=> eP.symm ⟨v,hv⟩) (fun _ _=> Finset.mem_univ _)
    (fun a ha b hb h=> congrArg Subtype.val (eP.symm.injective h))
    (fun p _=> ⟨(eP p:Fin 13),(eP p).2,by simp⟩) (fun v hv=> by simp[exc,hv])
  rw[h1]
  calc∑p:Fin 7,excP p
      =∑p:Fin 7,∑j:Fin 4,(if (qOrd j.succ:Fin 13)∈B (p -s j) then 1 else 0):=
          Finset.sum_congr rfl fun p _=> by rw[← Finset.card_filter]
    _=∑j:Fin 4,∑p:Fin 7,(if (qOrd j.succ:Fin 13)∈B (p -s j) then 1 else 0):=Finset.sum_comm
    _=∑j:Fin 4,(Finset.univ.filter fun c:Fin 7=> (qOrd j.succ:Fin 13)∈B c).card:=
          Finset.sum_congr rfl fun j _=> by
            rw[← Finset.card_filter]
            exact Finset.card_bij (fun p _=> p -s j) (fun p hp=> Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩)
              (fun a _ b _ h=> by rw[← sub_add_cancel a (s j),h,sub_add_cancel])
              (fun c hc=> ⟨c+s j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[add_sub_cancel_right];exact(Finset.mem_filter.mp hc).2⟩,add_sub_cancel_right c (s j)⟩)
    _≤∑j:Fin 4,(if (qOrd j.succ:Fin 13)∈tailQ then 1 else 0):=
          Finset.sum_le_sum fun j _=> by
            split_ifs with hT
            · have hle1:(Finset.univ.filter fun c:Fin 7=> (qOrd j.succ:Fin 13)∈B c).card≤ 1:=
                Finset.card_le_one.mpr fun c1' h1 c2' h2=> by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hBQ c1' c2' hne)
                    (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2,(qOrd j.succ).2⟩)
                    (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2,(qOrd j.succ).2⟩)
              exact hle1
            · have hemp:(Finset.univ.filter fun c:Fin 7=> (qOrd j.succ:Fin 13)∈B c)=∅:=
                Finset.eq_empty_iff_forall_notMem.mpr fun c hc=>
                  hT (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hc).2,(qOrd j.succ).2⟩⟩)
              rw[hemp,Finset.card_empty]
    _≤ tailQ.card:=by
          rw[← Finset.card_filter]
          exact Finset.card_le_card_of_injOn (fun j=> (qOrd j.succ:Fin 13))
            (fun j hj=> by rw[Finset.mem_coe]at hj ⊢;exact(Finset.mem_filter.mp hj).2)
            (fun a _ b _ h=> Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
    _=Etot:=htail_card
 have hP_remW:∀p:Fin 7,(rem06.filter fun e=> (eP p:Fin 13)∈e∧u∉e).card≤
   (if p=p1∨p=p2 then 2 else 1)+exc (eP p):=fun p=> by
  have hexc_eq:exc (eP p)=excP p:=by simp[exc]
  rw[hexc_eq]
  have hcard_eq:(rem06.filter fun e=> (eP p:Fin 13)∈e∧u∉e).card=
    (Finset.univ.filter fun k:Fin 5=> ({(qOrd k:Fin 13),(eP p:Fin 13)}:Finset (Fin 13))∈rem06).card:=by
   refine Finset.card_bij (fun e he=> qOrd.symm ⟨(e.erase (eP p:Fin 13)).min' (by
     have h2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).2
     rw[← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_filter.mp he).2.1,h2];omega),by
    have hR:=(Finset.mem_filter.mp he).1;have hp_in:=(Finset.mem_filter.mp he).2.1;have hu_not:=(Finset.mem_filter.mp he).2.2
    have h2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
    have h1c:(e.erase (eP p:Fin 13)).card=1:=by rw[Finset.card_erase_of_mem hp_in,h2]
    obtain⟨w,hw⟩:=Finset.card_eq_one.mp h1c
    have hmin:(e.erase (eP p:Fin 13)).min' ⟨w,by rw[hw];simp⟩=w:=by simp[hw]
    rw[hmin]
    have heeq:e={w,(eP p:Fin 13)}:=by rw[← Finset.insert_erase hp_in,hw,Finset.pair_comm]
    have hwu:w≠u:=fun h=> hu_not (by rw[heeq,h];simp)
    have hwW:w∈P∪Q:=by
     by_contra hnotW
     have hcardW:(P∪Q).card=12:=by rw[Finset.card_union_of_disjoint hPQ,hP7,hQ5]
     have hc:=Finset.card_le_card (Finset.subset_univ (insert u (insert w (P∪Q))))
     have hu_notIns:u∉insert w (P∪Q):=fun h=> by
      rcases Finset.mem_insert.mp h with h1|h2;exact hwu h1.symm;exact hu_notW (hW.symm▸h2)
     rw[Finset.card_insert_of_notMem hu_notIns,
      Finset.card_insert_of_notMem hnotW,hcardW,Finset.card_univ,Fintype.card_fin]at hc;omega
    rcases Finset.mem_union.mp hwW with hwP|hwQ
    ·exact(not_mem_L2_of_mem_P L hsize hlin hcov hBL3 hBP hwP (eP p).2 (heeq▸(Finset.mem_sdiff.mp hR).1)).elim
    ·exact hwQ⟩) ?_ ?_ ?_
   ·intro e he
    have hR:=(Finset.mem_filter.mp he).1;have hp_in:=(Finset.mem_filter.mp he).2.1
    have h1c:(e.erase (eP p:Fin 13)).card=1:=by
     rw[Finset.card_erase_of_mem hp_in,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2]
    obtain⟨w,hw⟩:=Finset.card_eq_one.mp h1c
    have hmin:(e.erase (eP p:Fin 13)).min' ⟨w,by rw[hw];simp⟩=w:=by simp[hw]
    have heeq:e={w,(eP p:Fin 13)}:=by rw[← Finset.insert_erase hp_in,hw,Finset.pair_comm]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simpa[hmin,← heeq] using hR
   ·intro e1 h1 e2 h2 heq
    have h1p:=(Finset.mem_filter.mp h1).2.1;have h2p:=(Finset.mem_filter.mp h2).2.1
    have h1c:(e1.erase (eP p:Fin 13)).card=1:=by
     rw[Finset.card_erase_of_mem h1p,(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).2]
    have h2c:(e2.erase (eP p:Fin 13)).card=1:=by
     rw[Finset.card_erase_of_mem h2p,(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2]
    obtain⟨w1,hw1⟩:=Finset.card_eq_one.mp h1c;obtain⟨w2,hw2⟩:=Finset.card_eq_one.mp h2c
    have hval:=congrArg (fun k=> (qOrd k:Fin 13)) heq
    simp only[Equiv.apply_symm_apply]at hval
    have hm1:(e1.erase (eP p:Fin 13)).min' ⟨w1,by rw[hw1];simp⟩=w1:=by simp[hw1]
    have hm2:(e2.erase (eP p:Fin 13)).min' ⟨w2,by rw[hw2];simp⟩=w2:=by simp[hw2]
    rw[hm1,hm2]at hval;subst hval
    rw[← Finset.insert_erase h1p,hw1,← Finset.insert_erase h2p,hw2]
   ·intro k hk
    have hR:=(Finset.mem_filter.mp hk).2
    refine⟨{(qOrd k:Fin 13),(eP p:Fin 13)},Finset.mem_filter.mpr ⟨hR,by simp,fun hu=> ?_⟩,?_⟩
    ·simp at hu;rcases hu with h|h
     ·exact hu_ne _ (Finset.mem_union_right _ (qOrd k).2) h
     ·exact hu_ne _ (Finset.mem_union_left _ (eP p).2) h
    ·have her:({(qOrd k:Fin 13),(eP p:Fin 13)}:Finset (Fin 13)).erase (eP p:Fin 13)={(qOrd k:Fin 13)}:=by
      ext x;simp only[Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      exact⟨fun⟨h1,h2⟩=> h2.resolve_right h1,fun h=> ⟨h▸(hP_ne_Q _ (eP p).2 _ (qOrd k).2).symm,Or.inl h⟩⟩
     apply qOrd.injective;apply Subtype.ext;simp[her]
  rw[hcard_eq]
  set S5:=Finset.univ.filter fun k:Fin 5=> ({(qOrd k:Fin 13),(eP p:Fin 13)}:Finset (Fin 13))∈rem06
  set Shmd:=Finset.univ.filter fun k:Fin 5=> k=0∨∃j:Fin 4,k=j.succ∧p=pi j.succ+s j
  have hShmd_le1:(S5∩Shmd).card≤ 1:=Finset.card_le_one.mpr fun k1 h1 k2 h2=> by
   have h1S:=(Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
   have h2S:=(Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
   have h1H:=(Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
   have h2H:=(Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
   rcases h1H with rfl | ⟨j1,rfl,hp1⟩<;> rcases h2H with rfl|⟨j2,rfl,hp2⟩
   ·rfl
   ·exact(hQ0P_rem p h1S j2 hp2).elim
   ·exact(hQ0P_rem p h2S j1 hp1).elim
   ·exact congrArg Fin.succ (hhmd_inj (hp1.symm.trans hp2))
  set Sp12:=if p=p1 then ({i1.succ}:Finset (Fin 5)) else if p=p2 then {i2.succ} else ∅
  have hSp12_le:Sp12.card≤ if p=p1∨p=p2 then 1 else 0:=by
   by_cases hp1:p=p1
   ·simp only[Sp12,if_pos hp1,if_pos (Or.inl hp1),Finset.card_singleton,le_refl]
   ·by_cases hp2:p=p2
    ·simp only[Sp12,if_neg hp1,if_pos hp2,if_pos (Or.inr hp2),Finset.card_singleton,le_refl]
    ·simp only[Sp12,if_neg hp1,if_neg hp2,if_neg (not_or.mpr ⟨hp1,hp2⟩),Finset.card_empty,le_refl]
  set Sexc:=(Finset.univ.filter fun j:Fin 4=> (qOrd j.succ:Fin 13)∈B (p -s j)).image Fin.succ
  have hSexc_eq:Sexc.card=excP p:=Finset.card_image_of_injective _ (Fin.succ_injective _)
  have hcov5:S5⊆(S5∩Shmd)∪(Sp12∪Sexc):=fun k hk=> by
   have hkR:=(Finset.mem_filter.mp hk).2
   cases k using Fin.cases with
   | zero=> exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩⟩)
   | succ j=>
    rcases hQP_rem_cases j p hkR with h1|⟨h1,rfl⟩|⟨h1,rfl⟩|hB'
    ·exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨j,rfl,by rw[← h1,sub_add_cancel]⟩⟩⟩)
    ·have hp1':p=p1:=by dsimp only[p1];rw[← h1,sub_add_cancel]
     exact Finset.mem_union_right _ (Finset.mem_union_left _ (by dsimp only[Sp12];rw[if_pos hp1'];simp))
    ·have hp2':p=p2:=by dsimp only[p2];rw[← h1,sub_add_cancel]
     exact Finset.mem_union_right _ (Finset.mem_union_left _ (by dsimp only[Sp12];rw[if_neg (hp2'▸hp12_raw.symm),if_pos hp2'];simp))
    ·exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB'⟩,rfl⟩))
  have hc:=(Finset.card_le_card hcov5).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  split_ifs at hSp12_le ⊢<;> omega
 have hrd06_P:∀v∈P,(rem06.filter fun e=> v∈e).card≤ 2+Etot:=fun v hvP=> by
  let p:=eP.symm ⟨v,hvP⟩
  have hpeq:(eP p:Fin 13)=v:=by simp[p]
  have hsplit:(rem06.filter fun e=> v∈e).card=
    (rem06.filter fun e=> v∈e∧u∈e).card+(rem06.filter fun e=> v∈e∧u∉e).card:=by
   have h1:=Finset.card_filter_add_card_filter_not (s:=rem06.filter fun e=> v∈e) (p:=fun e=> u∈e)
   rw[Finset.filter_filter,Finset.filter_filter]at h1;exact h1.symm
  have hexc_le:exc v≤ Etot:=(Finset.single_le_sum (fun _ _=> Nat.zero_le _) hvP).trans hexc_sum
  have hWbound:=hP_remW p;rw[hpeq]at hWbound
  by_cases hp12:p=p1∨p=p2
  ·
   have h0:(rem06.filter fun e=> v∈e∧u∈e).card=0:=by
    rw[Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem];intro e he
    obtain⟨hR,hv_in,hu_in⟩:=Finset.mem_filter.mp he
    have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
    have huv:u≠v:=hu_ne v (Finset.mem_union_left _ hvP)
    have heeq:e={u,v}:=(Finset.eq_of_subset_of_card_le (fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hu_in;exact hv_in)
     (by rw[Finset.card_pair huv,he2])).symm
    rw[heeq]at hR
    rcases hp12 with hp1|hp2
    ·exact(Finset.mem_sdiff.mp hR).2 (hpeq▸hp1.symm▸hu_p1_used)
    ·exact(Finset.mem_sdiff.mp hR).2 (hpeq▸hp2.symm▸hu_p2_used)
   rw[if_pos hp12]at hWbound;omega
  ·
   have h1:(rem06.filter fun e=> v∈e∧u∈e).card≤ 1:=by
    have hsub:(rem06.filter fun e=> v∈e∧u∈e)⊆{{u,v}}:=fun e he=> by
     obtain⟨hR,hv_in,hu_in⟩:=Finset.mem_filter.mp he
     have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
     have huv:u≠v:=hu_ne v (Finset.mem_union_left _ hvP)
     rw[Finset.mem_singleton]
     exact(Finset.eq_of_subset_of_card_le (fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hu_in;exact hv_in)
      (by rw[Finset.card_pair huv,he2])).symm
    exact(Finset.card_le_card hsub).trans (by simp)
   rw[if_neg hp12]at hWbound;omega
 exact⟨hu_Q_used,hu_p1_used,hu_p2_used,hu_otherP_rem,hmiss1,hmiss2,
  fun X hX hm=> hqOrd0.symm▸h_avoid_i12 X hX (hqOrd0▸hm),hrd06_Q,hrd06_P,⟨exc,hexc_sum,hP_remW⟩,hRP06,hRQ06⟩
private lemma card_sdiff_filter_eq(L:Finset (Finset (Fin 13))) (U:Finset (Finset (Fin 13))) (v:Fin 13):
  ((L.filter fun e=> e.card=2∧v∈e) \ U).card=
  (((L.filter fun e=> e.card=2) \ U).filter fun e=> v∈e).card:=by
 congr 1;ext e;simp only[Finset.mem_sdiff,Finset.mem_filter];tauto
private lemma exists_c4_of_bipartite_2core(E:Finset (Finset (Fin 13)))
  (B:Finset (Fin 13)) (hB5:B.card≤ 5) (hBne:B.Nonempty)
  (col:Fin 13 → Fin 2)
  (hproper:∀e∈E,∀x∈e,∀y∈e,x≠y → col x≠col y)
  (hE2:∀e∈E,e.card=2)
  (hdeg2:∀x∈B,2≤ (E.filter fun e=> x∈e∧e⊆B).card):
  ∃a b c d:Fin 13,a∈B∧b∈B∧c∈B∧d∈B∧
   a≠c∧b≠d∧
   col a=0∧col c=0∧col b=1∧col d=1∧
   ({a,b}:Finset (Fin 13))∈E∧({b,c}:Finset (Fin 13))∈E∧
   ({c,d}:Finset (Fin 13))∈E∧({d,a}:Finset (Fin 13))∈E:=by
 set B0:=B.filter fun x=> col x=0
 set B1:=B.filter fun x=> col x=1
 have hB01_dj:Disjoint B0 B1:=Finset.disjoint_left.mpr fun x h0 h1=> by
  have:=(Finset.mem_filter.mp h0).2;have:=(Finset.mem_filter.mp h1).2;omega
 have hB01_u:B0∪B1=B:=by
  ext x;simp only[B0,B1,Finset.mem_union,Finset.mem_filter]
  exact⟨fun h=> by rcases h with⟨h,_⟩|⟨h,_⟩<;> exact h,fun h=> by
   generalize col x=cx;fin_cases cx;exact Or.inl ⟨h,rfl⟩;exact Or.inr ⟨h,rfl⟩⟩
 have hcard01:B0.card+B1.card=B.card:=by rw[← Finset.card_union_of_disjoint hB01_dj,hB01_u]
 have hnbrs:∀x∈B,2≤ (B.filter fun y=> ({x,y}:Finset (Fin 13))∈E∧col y≠col x).card:=fun x hx=> by
  set Inc:=E.filter fun e=> x∈e∧e⊆B
  have hpick:∀e∈Inc,∃y∈B,e={x,y}∧col y≠col x:=fun e he=> by
   obtain⟨heE,hx_in,heB⟩:=Finset.mem_filter.mp he
   have h1:(e.erase x).card=1:=by rw[Finset.card_erase_of_mem hx_in,hE2 e heE]
   obtain⟨y,hy⟩:=Finset.card_eq_one.mp h1
   have hy_in:y∈e:=Finset.mem_of_mem_erase (hy▸Finset.mem_singleton_self y)
   have hyx:y≠x:=Finset.ne_of_mem_erase (hy▸Finset.mem_singleton_self y)
   exact⟨y,heB hy_in,(Finset.insert_erase hx_in).symm.trans (by rw[hy]),hproper e heE y hy_in x hx_in hyx⟩
  let g:Finset (Fin 13) → Fin 13:=fun e=> if h:e∈Inc then Classical.choose (hpick e h) else x
  have hc:Inc.card≤ (B.filter fun y=> ({x,y}:Finset (Fin 13))∈E∧col y≠col x).card:=Finset.card_le_card_of_injOn g (fun e he=> by
   rw[Finset.mem_coe]at he ⊢
   dsimp only[g];rw[dif_pos he]
   obtain⟨hyB,heeq,hcol⟩:=Classical.choose_spec (hpick e he)
   exact Finset.mem_filter.mpr ⟨hyB,heeq▸(Finset.mem_filter.mp he).1,hcol⟩)
   (fun e1 h1 e2 h2 heq=> by
    rw[Finset.mem_coe]at h1 h2
    dsimp only[g]at heq;rw[dif_pos h1,dif_pos h2]at heq
    have h1':=(Classical.choose_spec (hpick e1 h1)).2.1
    have h2':=(Classical.choose_spec (hpick e2 h2)).2.1
    rw[h1',h2',heq])
  exact(hdeg2 x hx).trans hc
 have hB0_nbrs:∀x∈B0,2≤ (B1.filter fun y=> ({x,y}:Finset (Fin 13))∈E).card:=fun x hx=> by
  have h2:=hnbrs x (Finset.mem_filter.mp hx).1
  have hcx:col x=0:=(Finset.mem_filter.mp hx).2
  refine h2.trans (Finset.card_le_card fun y hy=> ?_)
  obtain⟨hyB,he,hcy⟩:=Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyB,by generalize col y=cy at*;fin_cases cy;omega;rfl⟩,he⟩
 have hB1_nbrs:∀y∈B1,2≤ (B0.filter fun x=> ({x,y}:Finset (Fin 13))∈E).card:=fun y hy=> by
  have h2:=hnbrs y (Finset.mem_filter.mp hy).1
  have hcy:col y=1:=(Finset.mem_filter.mp hy).2
  refine h2.trans (Finset.card_le_card fun x hx=> ?_)
  obtain⟨hxB,he,hcx⟩:=Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxB,by generalize col x=cx at*;fin_cases cx;rfl;omega⟩,Finset.pair_comm y x▸he⟩
 have hB0_ge2:2≤ B0.card:=by
  obtain⟨v,hv⟩:=hBne
  generalize hcv:col v=cv
  fin_cases cv
  ·have hv0:v∈B0:=Finset.mem_filter.mpr ⟨hv,hcv⟩
   have h1:2≤ B1.card:=(hB0_nbrs v hv0).trans (Finset.card_le_card (Finset.filter_subset _ _))
   obtain⟨w,hw1⟩:=Finset.card_pos.mp (by omega:0< B1.card)
   exact(hB1_nbrs w hw1).trans (Finset.card_le_card (Finset.filter_subset _ _))
  ·exact(hB1_nbrs v (Finset.mem_filter.mpr ⟨hv,hcv⟩)).trans (Finset.card_le_card (Finset.filter_subset _ _))
 have hB1_ge2:2≤ B1.card:=by
  obtain⟨v,hv0⟩:=Finset.card_pos.mp (by omega:0< B0.card)
  exact(hB0_nbrs v hv0).trans (Finset.card_le_card (Finset.filter_subset _ _))
 have h2or:B0.card=2∨B1.card=2:=by omega
 rcases h2or with h0_2|h1_2
 ·obtain⟨a,c,hac,hB0eq⟩:=Finset.card_eq_two.mp h0_2
  obtain⟨b,hb1,d,hd1,hbd⟩:=Finset.one_lt_card.mp (by omega:1< B1.card)
  have ha0:a∈B0:=hB0eq▸(by simp:a∈({a,c}:Finset (Fin 13)))
  have hc0:c∈B0:=hB0eq▸(by simp:c∈({a,c}:Finset (Fin 13)))
  have hall:∀y∈B1,({a,y}:Finset (Fin 13))∈E∧({c,y}:Finset (Fin 13))∈E:=fun y hy=> by
   have heq:B0.filter (fun x=> ({x,y}:Finset (Fin 13))∈E)=B0:=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by have:=hB1_nbrs y hy;omega)
   exact⟨by rw[← heq]at ha0;exact(Finset.mem_filter.mp ha0).2,by rw[← heq]at hc0;exact(Finset.mem_filter.mp hc0).2⟩
  exact⟨a,b,c,d,(Finset.mem_filter.mp ha0).1,(Finset.mem_filter.mp hb1).1,
   (Finset.mem_filter.mp hc0).1,(Finset.mem_filter.mp hd1).1,hac,hbd,
   (Finset.mem_filter.mp ha0).2,(Finset.mem_filter.mp hc0).2,
   (Finset.mem_filter.mp hb1).2,(Finset.mem_filter.mp hd1).2,
   (hall b hb1).1,Finset.pair_comm c b▸(hall b hb1).2,
   (hall d hd1).2,Finset.pair_comm a d▸(hall d hd1).1⟩
 ·obtain⟨b,d,hbd,hB1eq⟩:=Finset.card_eq_two.mp h1_2
  obtain⟨a,ha0,c,hc0,hac⟩:=Finset.one_lt_card.mp (by omega:1< B0.card)
  have hb1:b∈B1:=hB1eq▸(by simp:b∈({b,d}:Finset (Fin 13)))
  have hd1:d∈B1:=hB1eq▸(by simp:d∈({b,d}:Finset (Fin 13)))
  have hall:∀x∈B0,({x,b}:Finset (Fin 13))∈E∧({x,d}:Finset (Fin 13))∈E:=fun x hx=> by
   have heq:B1.filter (fun y=> ({x,y}:Finset (Fin 13))∈E)=B1:=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by have:=hB0_nbrs x hx;omega)
   exact⟨by rw[← heq]at hb1;exact(Finset.mem_filter.mp hb1).2,by rw[← heq]at hd1;exact(Finset.mem_filter.mp hd1).2⟩
  exact⟨a,b,c,d,(Finset.mem_filter.mp ha0).1,(Finset.mem_filter.mp hb1).1,
   (Finset.mem_filter.mp hc0).1,(Finset.mem_filter.mp hd1).1,hac,hbd,
   (Finset.mem_filter.mp ha0).2,(Finset.mem_filter.mp hc0).2,
   (Finset.mem_filter.mp hb1).2,(Finset.mem_filter.mp hd1).2,
   (hall a ha0).1,Finset.pair_comm c b▸(hall c hc0).1,
   (hall c hc0).2,Finset.pair_comm a d▸(hall a ha0).2⟩
set_option maxHeartbeats 16000000 in
theorem solve_H2_R1_H1:OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1:=by
 intro L hsize hlin hcov h55 hle5 hW12 u P Q eP B hu_notW hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost _ h2col
 set L3s:=L.filter fun b=> 3≤ b.card
 set L2s:=L.filter fun e=> e.card=2
 set K:=Finset.univ.image B
 set extra:=L3s \ K
 set Etot:=∑c:Fin 7,(B c∩Q).card
 have hEtot_le3:Etot≤ 3:=by omega
 have hu_ne:∀w∈P∪Q,u≠w:=fun w hw h=> hu_notW (h▸hW.symm▸hw)
 have hP_ne_Q:∀p∈P,∀q∈Q,p≠q:=fun p hp q hq h=> Finset.disjoint_left.mp hPQ hp (h▸hq)
 have hW_all:∀v:Fin 13,v=u∨v∈P∨v∈Q:=fun v=> by
  by_cases hvu:v=u
  ·exact Or.inl hvu
  ·right
   have hcardW:(P∪Q).card=12:=by rw[Finset.card_union_of_disjoint hPQ,hP7,hQ5]
   by_contra hnot
   have hnotPQ:v∉P∪Q:=fun hm=> by rcases Finset.mem_union.mp hm with h|h;exact hnot (Or.inl h);exact hnot (Or.inr h)
   have hc:=Finset.card_le_card (Finset.subset_univ (insert u (insert v (P∪Q))))
   rw[Finset.card_insert_of_notMem (by simp only[Finset.mem_insert,Finset.mem_union,not_or];exact⟨Ne.symm hvu,fun h=> hu_notW (hW.symm▸Finset.mem_union_left _ h),fun h=> hu_notW (hW.symm▸Finset.mem_union_right _ h)⟩),
    Finset.card_insert_of_notMem hnotPQ,hcardW,Finset.card_univ,Fintype.card_fin]at hc;omega
 obtain⟨qOrd,i1,i2,p1,p2,N06,hi12,hp12,hN06_sub,hN06_disjB,hN06_match,hN06_disjC,
  hu_Q_used,hu_p1_used,hu_p2_used,hu_otherP_rem,hmiss1,hmiss2,havoid0,hrd06_Q,hrd06_P,
  ⟨exc,hexc_sum,hP_remW⟩,hRP06,hRQ06⟩:=
  exists_fano_N06 L hsize hlin hcov u P Q eP B hu_notW hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost
 set used06:=Finset.univ.biUnion N06
 set rem06:=L2s \ used06
 change∀q∈Q,(rem06.filter fun e=> q∈e).card≤ 5 -(extra.filter fun X=> q∈X).card at hrd06_Q
 change∀p∈P,(rem06.filter fun e=> p∈e).card≤ 2+Etot at hrd06_P
 have hrem06_u_eq:(rem06.filter fun e=> u∈e)=
   ((Finset.univ \ ({p1,p2}:Finset (Fin 7))).image fun p:Fin 7=> ({u,(eP p:Fin 13)}:Finset (Fin 13))):=by
  ext e;simp only[Finset.mem_filter,Finset.mem_image,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  ·rintro⟨heR,hu_in⟩
   have he2:e.card=2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2
   have h1c:(e.erase u).card=1:=by rw[Finset.card_erase_of_mem hu_in,he2]
   obtain⟨w,hw⟩:=Finset.card_eq_one.mp h1c
   have heeq:e={u,w}:=(Finset.insert_erase hu_in).symm.trans (by rw[hw])
   have hwu:w≠u:=Finset.ne_of_mem_erase (hw▸Finset.mem_singleton_self w)
   rcases hW_all w with rfl|hwP|hwQ
   ·exact(hwu rfl).elim
   ·let p:=eP.symm ⟨w,hwP⟩
    have hpeq:(eP p:Fin 13)=w:=by simp[p]
    refine⟨p,?_,by rw[hpeq,heeq]⟩
    rintro (rfl | rfl)
    ·exact(Finset.mem_sdiff.mp heR).2 (by rw[heeq,← hpeq];exact hu_p1_used)
    ·exact(Finset.mem_sdiff.mp heR).2 (by rw[heeq,← hpeq];exact hu_p2_used)
   ·exact((Finset.mem_sdiff.mp heR).2 (heeq▸hu_Q_used w hwQ)).elim
  ·rintro⟨p,hnot,rfl⟩
   push Not at hnot
   exact⟨hu_otherP_rem p hnot.1 hnot.2,by simp⟩
 have hrd06_u:(rem06.filter fun e=> u∈e).card=5:=by
  rw[hrem06_u_eq,Finset.card_image_of_injective _ (fun a b h=> by
   have hm:(eP a:Fin 13)∈({u,(eP b:Fin 13)}:Finset (Fin 13)):=h▸by simp
   simp only[Finset.mem_insert,Finset.mem_singleton]at hm
   rcases hm with h1|h2
   ·exact(hu_ne _ (Finset.mem_union_left _ (eP a).2) h1.symm).elim
   ·exact eP.injective (Subtype.ext h2)),
   Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,Finset.card_pair hp12]
 have hK_idx:∀A∈K,∃c:Fin 7,B c=A:=fun A hA=> by obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hA;exact⟨c,rfl⟩
 have hcost_ex_ge2:∀X∈extra,2≤ X.card*(X.card -1)/2 -1:=fun X hX=> by
  have h3:3≤ X.card:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
  have h6:6≤ X.card*(X.card -1):=le_trans (by decide:6≤ 3*2) (Nat.mul_le_mul h3 (by omega))
  omega
 have hdisj_ex_le2:∀F⊆extra,(∀X∈F,∀Y∈F,X≠Y → Disjoint X Y) → F.card≤ 2:=fun F hFsub hFdj=> by
  have hbi_sub:F.biUnion (fun X=> X∩Q)⊆Q:=Finset.biUnion_subset.mpr fun _ _=> Finset.inter_subset_right
  have hbi_dj:(F:Set (Finset (Fin 13))).PairwiseDisjoint (fun X=> X∩Q):=fun X hX Y hY hne=>
   (hFdj X hX Y hY hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hc:=Finset.card_le_card hbi_sub
  rw[Finset.card_biUnion hbi_dj,hQ5]at hc
  have h2F:2*F.card≤∑X∈F,(X∩Q).card:=by
   calc 2*F.card=∑_X∈F,2:=by simp[mul_comm]
     _≤∑X∈F,(X∩Q).card:=Finset.sum_le_sum fun X hX=> (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hFsub hX)).2
  omega
 by_cases hex0:extra=∅
 ·let c7:↑L3s → Fin 7:=fun A=>
   Classical.choose (hK_idx A.1 (by by_contra hnot;have:A.1∈extra:=Finset.mem_sdiff.mpr ⟨A.2,hnot⟩;rw[hex0]at this;simp at this))
  have hc7_eq:∀A:↑L3s,B (c7 A)=A.1:=fun A=>
   Classical.choose_spec (hK_idx A.1 (by by_contra hnot;have:A.1∈extra:=Finset.mem_sdiff.mpr ⟨A.2,hnot⟩;rw[hex0]at this;simp at this))
  refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize 7 c7 N06
   (fun A₁ A₂ hne _ heq=> hne (Subtype.ext ((hc7_eq A₁).symm.trans (heq▸hc7_eq A₂))))
   hN06_match
   (fun A e he=> (hN06_disjB (c7 A) e he).symm |> fun hd=> by rwa[hc7_eq A]at hd)
   ?_ ?_
  ·intro v;rw[card_sdiff_filter_eq];change 7+(rem06.filter fun e=> v∈e).card≤ 13
   rcases hW_all v with rfl|hvP|hvQ
   ·omega
   ·have:=hrd06_P v hvP;omega
   ·have:=hrd06_Q v hvQ;omega
  ·intro S hS hSne;exfalso
   obtain⟨v,hvS⟩:=hSne
   have hv13:=(Finset.mem_filter.mp (hS hvS)).2
   rw[card_sdiff_filter_eq]at hv13
   change 7+(rem06.filter fun e=> v∈e).card=13 at hv13
   rcases hW_all v with rfl|hvP|hvQ
   ·omega
   ·have:=hrd06_P v hvP;omega
   ·have:=hrd06_Q v hvQ;omega
 have hex_pos:1≤ extra.card:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hex0)
 have hEtot_le2:Etot≤ 2:=by
  have hsum2:2*extra.card≤∑b∈extra,(b.card*(b.card -1)/2 -1):=by
   calc 2*extra.card=∑_b∈extra,2:=by simp[mul_comm]
     _≤∑b∈extra,(b.card*(b.card -1)/2 -1):=Finset.sum_le_sum hcost_ex_ge2
  omega
 by_cases hex1:∀X∈extra,∀Y∈extra,X≠Y → Disjoint X Y
 ·set S7:=extra.biUnion id
  have hex_le2:extra.card≤ 2:=hdisj_ex_le2 extra Subset.rfl hex1
  have hS7P_le2:(S7∩P).card≤ 2:=by
   have hsub:S7∩P⊆extra.biUnion (fun X=> X∩P):=fun v hv=> by
    obtain⟨hS,hP⟩:=Finset.mem_inter.mp hv
    obtain⟨X,hX,hvX⟩:=Finset.mem_biUnion.mp hS
    exact Finset.mem_biUnion.mpr ⟨X,hX,Finset.mem_inter.mpr ⟨hvX,hP⟩⟩
   calc(S7∩P).card≤ (extra.biUnion fun X=> X∩P).card:=Finset.card_le_card hsub
     _≤∑X∈extra,(X∩P).card:=Finset.card_biUnion_le
     _≤∑_X∈extra,1:=Finset.sum_le_sum fun X hX=> (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX).1
     _=extra.card:=by simp
     _≤ 2:=hex_le2
  have hex_p0:∃p0:Fin 7,p0≠p1∧p0≠p2∧(eP p0:Fin 13)∉S7:=by
   set BadP:=({p1,p2}:Finset (Fin 7))∪(Finset.univ.filter fun p:Fin 7=> (eP p:Fin 13)∈S7)
   have hBad_le4:BadP.card≤ 4:=by
    have h1:(Finset.univ.filter fun p:Fin 7=> (eP p:Fin 13)∈S7).card≤ (S7∩P).card:=
     Finset.card_le_card_of_injOn (fun p=> (eP p:Fin 13))
      (fun p hp=> Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2,(eP p).2⟩)
      (fun a _ b _ h=> eP.injective (Subtype.ext h))
    calc BadP.card≤ ({p1,p2}:Finset (Fin 7)).card+(Finset.univ.filter fun p:Fin 7=> (eP p:Fin 13)∈S7).card:=Finset.card_union_le _ _
      _≤ 2+2:=by rw[Finset.card_pair hp12];omega
   have hlt:BadP.card< (Finset.univ:Finset (Fin 7)).card:=by rw[Finset.card_univ,Fintype.card_fin];omega
   obtain⟨p0,_,hp0_not⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
   exact⟨p0,fun h=> hp0_not (Finset.mem_union_left _ (by simp[h])),
    fun h=> hp0_not (Finset.mem_union_left _ (by simp[h])),
    fun h=> hp0_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩
  obtain⟨p0,hp01,hp02,hp0_notS7⟩:=hex_p0
  set E7:=rem06.filter fun e=> u∉e∧Disjoint e (insert (eP p0:Fin 13) S7)
  let IsM7 (M:Finset (Finset (Fin 13))):Prop:=M⊆E7∧∀e1∈M,∀e2∈M,e1≠e2 → Disjoint e1 e2
  have hM7_ne:(E7.powerset.filter IsM7).Nonempty:=
   ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),Finset.empty_subset _,fun _ h=> by simp at h⟩⟩
  obtain⟨M7,hM7_mem,hM7_max⟩:=Finset.exists_max_image (E7.powerset.filter IsM7) Finset.card hM7_ne
  obtain⟨hM7_sub,hM7_match⟩:=(Finset.mem_filter.mp hM7_mem).2
  let c8:↑L3s → Fin 8:=fun A=>
   if hK:A.1∈K then ⟨(Classical.choose (hK_idx A.1 hK)).1,by omega⟩ else ⟨7,by decide⟩
  let N8:Fin 8 → Finset (Finset (Fin 13)):=fun col=>
   if h7:col.1< 7 then N06 ⟨col.1,h7⟩ else insert ({u,(eP p0:Fin 13)}:Finset (Fin 13)) M7
  have hU8_eq:Finset.univ.biUnion N8=used06∪insert ({u,(eP p0:Fin 13)}:Finset (Fin 13)) M7:=by
   ext e;simp only[Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union,used06]
   constructor
   ·rintro⟨col,hcol⟩;dsimp only[N8]at hcol
    split_ifs at hcol with h7
    ·exact Or.inl ⟨⟨col.1,h7⟩,hcol⟩
    ·exact Or.inr hcol
   ·rintro (⟨c,hc⟩ | h7)
    ·exact⟨⟨c.1,by omega⟩,by dsimp only[N8];rw[dif_pos c.2];exact hc⟩
    ·exact⟨⟨7,by decide⟩,by dsimp only[N8];rw[dif_neg (by decide)];exact h7⟩
  set rem8:=L2s \ Finset.univ.biUnion N8
  have hrem8_sub:rem8⊆rem06:=by
   intro e he
   have h1:=(Finset.mem_sdiff.mp he).1;have h2:=(Finset.mem_sdiff.mp he).2;rw[hU8_eq]at h2
   exact Finset.mem_sdiff.mpr ⟨h1,fun hm=> h2 (Finset.mem_union_left _ hm)⟩
  have hrd8_u:(rem8.filter fun e=> u∈e).card≤ 4:=by
   have hsub:rem8.filter (fun e=> u∈e)⊆(rem06.filter fun e=> u∈e).erase {u,(eP p0:Fin 13)}:=fun e he=> by
    obtain⟨hR8,hu_in⟩:=Finset.mem_filter.mp he
    refine Finset.mem_erase.mpr ⟨fun heq=> ?_,Finset.mem_filter.mpr ⟨hrem8_sub hR8,hu_in⟩⟩
    exact(Finset.mem_sdiff.mp hR8).2 (by rw[hU8_eq,heq];exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
   have hmem:({u,(eP p0:Fin 13)}:Finset (Fin 13))∈rem06.filter fun e=> u∈e:=
    Finset.mem_filter.mpr ⟨hu_otherP_rem p0 hp01 hp02,by simp⟩
   have hc:=Finset.card_le_card hsub;rw[Finset.card_erase_of_mem hmem,hrd06_u]at hc;exact hc
  have hrd8_P:∀v∈P,(rem8.filter fun e=> v∈e).card≤ 4:=fun v hvP=>
   (Finset.card_le_card (Finset.filter_subset_filter _ hrem8_sub)).trans ((hrd06_P v hvP).trans (by omega))
  have hrd8_Q:∀q∈Q,(rem8.filter fun e=> q∈e).card≤ 5:=fun q hq=>
   (Finset.card_le_card (Finset.filter_subset_filter _ hrem8_sub)).trans ((hrd06_Q q hq).trans (by omega))
  refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize 8 c8 N8 ?_ ?_ ?_ ?_ ?_
  ·
   intro A1 A2 hne hm heq;dsimp only[c8]at heq
   split_ifs at heq with h1 h2 h2'
   ·have hceq:Classical.choose (hK_idx A1.1 h1)=Classical.choose (hK_idx A2.1 h2):=Fin.ext (by simpa using congrArg Fin.val heq)
    exact hne (Subtype.ext ((Classical.choose_spec (hK_idx A1.1 h1)).symm.trans (hceq▸Classical.choose_spec (hK_idx A2.1 h2))))
   ·have:=congrArg Fin.val heq;simp at this;have:=(Classical.choose (hK_idx A1.1 h1)).2;omega
   ·have:=congrArg Fin.val heq;simp at this;have:=(Classical.choose (hK_idx A2.1 h2')).2;omega
   ·obtain⟨z,hz⟩:=hm
    exact Finset.disjoint_left.mp (hex1 A1.1 (Finset.mem_sdiff.mpr ⟨A1.2,h1⟩) A2.1 (Finset.mem_sdiff.mpr ⟨A2.2,h2'⟩) (fun h=> hne (Subtype.ext h)))
     (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
  ·
   intro col e1 h1 e2 h2 hne;dsimp only[N8]at h1 h2
   split_ifs at h1 h2 with h7
   ·exact hN06_match ⟨col.1,h7⟩ e1 h1 e2 h2 hne
   ·rcases Finset.mem_insert.mp h1 with rfl | h1M<;> rcases Finset.mem_insert.mp h2 with rfl|h2M
    ·exact(hne rfl).elim
    ·obtain⟨_,hu_not,hdj⟩:=Finset.mem_filter.mp (hM7_sub h2M)
     exact Finset.disjoint_left.mpr fun w hw1 hw2=> by
      simp at hw1;rcases hw1 with rfl|rfl;exact hu_not hw2;exact Finset.disjoint_left.mp hdj hw2 (Finset.mem_insert_self _ _)
    ·obtain⟨_,hu_not,hdj⟩:=Finset.mem_filter.mp (hM7_sub h1M)
     exact(Finset.disjoint_left.mpr fun w hw1 hw2=> by
      simp at hw1;rcases hw1 with rfl|rfl;exact hu_not hw2;exact Finset.disjoint_left.mp hdj hw2 (Finset.mem_insert_self _ _)).symm
    ·exact hM7_match e1 h1M e2 h2M hne
  ·
   intro A e he
   by_cases hK:A.1∈K
   ·dsimp only[c8,N8]at he;rw[dif_pos hK]at he;dsimp only at he;rw[dif_pos (Classical.choose (hK_idx A.1 hK)).2]at he
    exact(hN06_disjB _ e he).symm |> fun hd=> by rwa[Classical.choose_spec (hK_idx A.1 hK)]at hd
   ·dsimp only[c8,N8]at he;rw[dif_neg hK]at he;dsimp only at he;rw[dif_neg (by decide)]at he
    have hAex:A.1∈extra:=Finset.mem_sdiff.mpr ⟨A.2,hK⟩
    rcases Finset.mem_insert.mp he with rfl|heM
    ·exact Finset.disjoint_right.mpr fun w hw hwA=> by
      simp at hw;rcases hw with rfl|rfl
      ·exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1,A.2,hwA⟩)
      ·exact hp0_notS7 (Finset.mem_biUnion.mpr ⟨A.1,hAex,hwA⟩)
    ·have hdj:=(Finset.mem_filter.mp (hM7_sub heM)).2.2
     exact(hdj.mono_right (show A.1⊆insert (eP p0:Fin 13) S7 from
      fun w hw=> Finset.mem_insert_of_mem (show w∈extra.biUnion id from Finset.mem_biUnion.mpr ⟨A.1,hAex,hw⟩))).symm
  ·
   intro v;rw[card_sdiff_filter_eq];change 8+(rem8.filter fun e=> v∈e).card≤ 13
   rcases hW_all v with rfl|hvP|hvQ
   ·omega
   ·have:=hrd8_P v hvP;omega
   ·have:=hrd8_Q v hvQ;omega
  ·
   intro S hS hSne
   obtain⟨x,hxS⟩:=hSne
   refine⟨x,hxS,?_⟩
   have h0:(rem8.filter fun e=> x∈e∧e⊆S)=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun e he=> by
    obtain⟨heR8,hx_in,heS⟩:=Finset.mem_filter.mp he
    have he2:e.card=2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp heR8).1).2
    have h1c:(e.erase x).card=1:=by rw[Finset.card_erase_of_mem hx_in,he2]
    obtain⟨y,hy⟩:=Finset.card_eq_one.mp h1c
    have hy_in:y∈e:=Finset.mem_of_mem_erase (hy▸Finset.mem_singleton_self y)
    have hfree:∀z∈S,z∈Q∧z∉S7∧∀e'∈M7,z∉e':=fun z hzS=> by
     have hz13:=(Finset.mem_filter.mp (hS hzS)).2
     rw[card_sdiff_filter_eq]at hz13
     change 8+(rem8.filter fun e'=> z∈e').card=13 at hz13
     have hzQ:z∈Q:=by
      rcases hW_all z with rfl|hzP|hzQ
      ·omega
      ·have:=hrd8_P z hzP;omega
      ·exact hzQ
     have hrem06_le:(rem06.filter fun e'=> z∈e').card≤ 5 -(extra.filter fun X=> z∈X).card:=hrd06_Q z hzQ
     have hrem8_le:(rem8.filter fun e'=> z∈e').card≤ (rem06.filter fun e'=> z∈e').card:=
      Finset.card_le_card (Finset.filter_subset_filter _ hrem8_sub)
     have hnotS7:z∉S7:=fun hzS7=> by
      obtain⟨X,hXex,hzX⟩:=Finset.mem_biUnion.mp hzS7
      have h1:1≤ (extra.filter fun X=> z∈X).card:=Finset.card_pos.mpr ⟨X,Finset.mem_filter.mpr ⟨hXex,hzX⟩⟩
      omega
     have hnotM7:∀e'∈M7,z∉e':=fun e' he' hz'=> by
      have he'R06:e'∈rem06:=(Finset.mem_filter.mp (hM7_sub he')).1
      have hsub:rem8.filter (fun e''=> z∈e'')⊆(rem06.filter fun e''=> z∈e'').erase e':=fun e'' he''=>
       Finset.mem_erase.mpr ⟨fun heq=> (Finset.mem_sdiff.mp (Finset.mem_filter.mp he'').1).2
        (by rw[hU8_eq,heq];exact Finset.mem_union_right _ (Finset.mem_insert_of_mem he')),
        Finset.mem_filter.mpr ⟨hrem8_sub (Finset.mem_filter.mp he'').1,(Finset.mem_filter.mp he'').2⟩⟩
      have hc:=Finset.card_le_card hsub
      rw[Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he'R06,hz'⟩)]at hc;omega
     exact⟨hzQ,hnotS7,hnotM7⟩
    have hfx:=hfree x hxS
    have hfy:=hfree y (heS hy_in)
    have heeq:e={x,y}:=(Finset.insert_erase hx_in).symm.trans (by rw[hy])
    have heE7:e∈E7:=Finset.mem_filter.mpr ⟨hrem8_sub heR8,
     fun hu_in=> by rw[heeq]at hu_in;simp at hu_in;rcases hu_in with h|h;exact hu_ne x (Finset.mem_union_right _ hfx.1) h;exact hu_ne y (Finset.mem_union_right _ hfy.1) h,
     Finset.disjoint_left.mpr fun w hw hwS=> by
      rw[heeq]at hw;simp at hw;rcases hw with hw|hw<;> rw[hw]at hwS
      ·rcases Finset.mem_insert.mp hwS with h|h;exact hP_ne_Q _ (eP p0).2 x hfx.1 h.symm;exact hfx.2.1 h
      ·rcases Finset.mem_insert.mp hwS with h|h;exact hP_ne_Q _ (eP p0).2 y hfy.1 h.symm;exact hfy.2.1 h⟩
    have he_notM7:e∉M7:=fun hm=> hfx.2.2 e hm hx_in
    have hM7'_mem:insert e M7∈E7.powerset.filter IsM7:=Finset.mem_filter.mpr
     ⟨Finset.mem_powerset.mpr (Finset.insert_subset heE7 hM7_sub),Finset.insert_subset heE7 hM7_sub,
      fun e1 h1 e2 h2 hne=> by
       rcases Finset.mem_insert.mp h1 with rfl | h1M<;> rcases Finset.mem_insert.mp h2 with rfl|h2M
       ·exact(hne rfl).elim
       ·exact Finset.disjoint_left.mpr fun w hw1 hw2=> by
         rw[heeq]at hw1;simp at hw1;rcases hw1 with hw1|hw1<;> rw[hw1]at hw2;exact hfx.2.2 e2 h2M hw2;exact hfy.2.2 e2 h2M hw2
       ·exact(Finset.disjoint_left.mpr fun w hw1 hw2=> by
         rw[heeq]at hw1;simp at hw1;rcases hw1 with hw1|hw1<;> rw[hw1]at hw2;exact hfx.2.2 e1 h1M hw2;exact hfy.2.2 e1 h1M hw2).symm
       ·exact hM7_match e1 h1M e2 h2M hne⟩
    have hle:=hM7_max _ hM7'_mem;rw[Finset.card_insert_of_notMem he_notM7]at hle;omega
   change(rem8.filter fun e=> x∈e∧e⊆S).card≤ 1
   rw[h0,Finset.card_empty];omega
 obtain⟨cex,hcex⟩:=h2col
 set E0:=extra.filter fun X=>∃h:X∈extra,cex ⟨X,h⟩=0
 set E1:=extra.filter fun X=>∃h:X∈extra,cex ⟨X,h⟩=1
 have hE0_sub:E0⊆extra:=Finset.filter_subset _ _
 have hE1_sub:E1⊆extra:=Finset.filter_subset _ _
 have hE01_dj:Disjoint E0 E1:=Finset.disjoint_left.mpr fun X h0 h1=> by
  obtain⟨_,hX,h0'⟩:=Finset.mem_filter.mp h0;obtain⟨_,_,h1'⟩:=Finset.mem_filter.mp h1;rw[h0']at h1';simp at h1'
 have hE01_u:E0∪E1=extra:=by
  ext X;simp only[E0,E1,Finset.mem_union,Finset.mem_filter]
  exact⟨fun h=> by rcases h with⟨h,_⟩|⟨h,_⟩<;> exact h,fun h=> by
   generalize hc:cex ⟨X,h⟩=c
   fin_cases c
   ·exact Or.inl ⟨h,h,hc⟩
   ·exact Or.inr ⟨h,h,hc⟩⟩
 have hE0_pw:∀X∈E0,∀Y∈E0,X≠Y → Disjoint X Y:=fun X hX Y hY hne=> by
  by_contra hnd;obtain⟨hXex,_,h0⟩:=Finset.mem_filter.mp hX;obtain⟨hYex,_,h0'⟩:=Finset.mem_filter.mp hY
  exact hcex ⟨X,hXex⟩ ⟨Y,hYex⟩ (fun h=> hne (congrArg Subtype.val h)) (Finset.not_disjoint_iff_nonempty_inter.mp hnd) (h0.trans h0'.symm)
 have hE1_pw:∀X∈E1,∀Y∈E1,X≠Y → Disjoint X Y:=fun X hX Y hY hne=> by
  by_contra hnd;obtain⟨hXex,_,h1⟩:=Finset.mem_filter.mp hX;obtain⟨hYex,_,h1'⟩:=Finset.mem_filter.mp hY
  exact hcex ⟨X,hXex⟩ ⟨Y,hYex⟩ (fun h=> hne (congrArg Subtype.val h)) (Finset.not_disjoint_iff_nonempty_inter.mp hnd) (h1.trans h1'.symm)
 set S0:=E0.biUnion id
 set S1:=E1.biUnion id
 have hS01_meet:(S0∩S1).Nonempty:=by
  push Not at hex1;obtain⟨X,hX,Y,hY,hXY,hnd⟩:=hex1
  obtain⟨z,hz⟩:=Finset.not_disjoint_iff_nonempty_inter.mp hnd
  have hneq:cex ⟨X,hX⟩≠cex ⟨Y,hY⟩:=hcex ⟨X,hX⟩ ⟨Y,hY⟩ (fun h=> hXY (congrArg Subtype.val h)) ⟨z,hz⟩
  generalize hx:cex ⟨X,hX⟩=cx;generalize hy:cex ⟨Y,hY⟩=cy
  fin_cases cx<;> fin_cases cy
  ·exact(hneq (hx.trans hy.symm)).elim
  ·exact⟨z,Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨X,Finset.mem_filter.mpr ⟨hX,hX,hx⟩,(Finset.mem_inter.mp hz).1⟩,
    Finset.mem_biUnion.mpr ⟨Y,Finset.mem_filter.mpr ⟨hY,hY,hy⟩,(Finset.mem_inter.mp hz).2⟩⟩⟩
  ·exact⟨z,Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨Y,Finset.mem_filter.mpr ⟨hY,hY,hy⟩,(Finset.mem_inter.mp hz).2⟩,
    Finset.mem_biUnion.mpr ⟨X,Finset.mem_filter.mpr ⟨hX,hX,hx⟩,(Finset.mem_inter.mp hz).1⟩⟩⟩
  ·exact(hneq (hx.trans hy.symm)).elim
 have hE0_ge1:1≤ E0.card:=by
  obtain⟨z,hz⟩:=hS01_meet;obtain⟨X,hX,_⟩:=Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).1;exact Finset.card_pos.mpr ⟨X,hX⟩
 have hE1_ge1:1≤ E1.card:=by
  obtain⟨z,hz⟩:=hS01_meet;obtain⟨X,hX,_⟩:=Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).2;exact Finset.card_pos.mpr ⟨X,hX⟩
 have hE0_le2:E0.card≤ 2:=hdisj_ex_le2 E0 hE0_sub hE0_pw
 have hE1_le2:E1.card≤ 2:=hdisj_ex_le2 E1 hE1_sub hE1_pw
 have hex_ge2:2≤ extra.card:=by rw[← hE01_u,Finset.card_union_of_disjoint hE01_dj];omega
 have hEtot_le1:Etot≤ 1:=by
  have hsum2:2*extra.card≤∑b∈extra,(b.card*(b.card -1)/2 -1):=by
   calc 2*extra.card=∑_b∈extra,2:=by simp[mul_comm]
     _≤∑b∈extra,(b.card*(b.card -1)/2 -1):=Finset.sum_le_sum hcost_ex_ge2
  omega
 have hSP_le_E:∀(Ej:Finset (Finset (Fin 13))),Ej⊆extra → (∀X∈Ej,∀Y∈Ej,X≠Y → Disjoint X Y) →
   (Ej.biUnion id∩P).card≤ Ej.card∧2*Ej.card≤ (Ej.biUnion id∩Q).card:=fun Ej hsub hpw=> by
  refine⟨?_,?_⟩
  ·have hs:Ej.biUnion id∩P⊆Ej.biUnion fun X=> X∩P:=fun v hv=> by
    obtain⟨X,hX,hvX⟩:=Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).1
    exact Finset.mem_biUnion.mpr ⟨X,hX,Finset.mem_inter.mpr ⟨hvX,(Finset.mem_inter.mp hv).2⟩⟩
   calc(Ej.biUnion id∩P).card≤ (Ej.biUnion fun X=> X∩P).card:=Finset.card_le_card hs
     _≤∑X∈Ej,(X∩P).card:=Finset.card_biUnion_le
     _≤∑_X∈Ej,1:=Finset.sum_le_sum fun X hX=> (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hsub hX)).1
     _=Ej.card:=by simp
  ·have hs:Ej.biUnion (fun X=> X∩Q)⊆Ej.biUnion id∩Q:=fun v hv=> by
    obtain⟨X,hX,hvXQ⟩:=Finset.mem_biUnion.mp hv
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨X,hX,(Finset.mem_inter.mp hvXQ).1⟩,(Finset.mem_inter.mp hvXQ).2⟩
   have hdj:(Ej:Set (Finset (Fin 13))).PairwiseDisjoint (fun X=> X∩Q):=fun X hX Y hY hne=>
    (hpw X hX Y hY hne).mono Finset.inter_subset_left Finset.inter_subset_left
   calc 2*Ej.card=∑_X∈Ej,2:=by simp[mul_comm]
     _≤∑X∈Ej,(X∩Q).card:=Finset.sum_le_sum fun X hX=> (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hsub hX)).2
     _=(Ej.biUnion fun X=> X∩Q).card:=(Finset.card_biUnion hdj).symm
     _≤ (Ej.biUnion id∩Q).card:=Finset.card_le_card hs
 have hS0_b:(S0∩P).card≤ E0.card∧2*E0.card≤ (S0∩Q).card:=hSP_le_E E0 hE0_sub hE0_pw
 have hS1_b:(S1∩P).card≤ E1.card∧2*E1.card≤ (S1∩Q).card:=hSP_le_E E1 hE1_sub hE1_pw
 set rem06W:=rem06.filter fun e=> u∉e
 let IsValidState (st:(Fin 7×Fin 7)×(Finset (Finset (Fin 13))×Finset (Finset (Fin 13)))):Prop:=
  let pu0:=st.1.1;let pu1:=st.1.2;let M0:=st.2.1;let M1:=st.2.2
  pu0≠pu1∧pu0≠p1∧pu0≠p2∧pu1≠p1∧pu1≠p2∧
  (eP pu0:Fin 13)∉S0∧(eP pu1:Fin 13)∉S1∧
  M0⊆rem06W∧M1⊆rem06W∧Disjoint M0 M1∧
  (∀e∈M0,Disjoint e (insert (eP pu0:Fin 13) S0))∧
  (∀e∈M1,Disjoint e (insert (eP pu1:Fin 13) S1))∧
  (∀e1∈M0,∀e2∈M0,e1≠e2 → Disjoint e1 e2)∧
  (∀e1∈M1,∀e2∈M1,e1≠e2 → Disjoint e1 e2)
 set ValidStates:=((Finset.univ×ˢ Finset.univ)×ˢ (rem06W.powerset×ˢ rem06W.powerset)).filter IsValidState
 have hex_st0:∃st∈ValidStates,True:=by
  set B0P:=({p1,p2}:Finset (Fin 7))∪(Finset.univ.filter fun p:Fin 7=> (eP p:Fin 13)∈S0)
  have hB0P_le4:B0P.card≤ 4:=by
   have h1:(Finset.univ.filter fun p:Fin 7=> (eP p:Fin 13)∈S0).card≤ (S0∩P).card:=
    Finset.card_le_card_of_injOn (fun p=> (eP p:Fin 13))
     (fun p hp=> by rw[Finset.mem_coe]at hp ⊢;exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2,(eP p).2⟩)
     (fun a _ b _ h=> eP.injective (Subtype.ext h))
   exact(Finset.card_union_le _ _).trans (by rw[Finset.card_pair hp12];omega)
  obtain⟨pu0,_,hpu0_not⟩:=Finset.exists_mem_notMem_of_card_lt_card (by rw[Finset.card_univ,Fintype.card_fin];omega:B0P.card< (Finset.univ:Finset (Fin 7)).card)
  set B1P:=({p1,p2,pu0}:Finset (Fin 7))∪(Finset.univ.filter fun p:Fin 7=> (eP p:Fin 13)∈S1)
  have hB1P_le5:B1P.card≤ 5:=by
   have h1:(Finset.univ.filter fun p:Fin 7=> (eP p:Fin 13)∈S1).card≤ (S1∩P).card:=
    Finset.card_le_card_of_injOn (fun p=> (eP p:Fin 13))
     (fun p hp=> by rw[Finset.mem_coe]at hp ⊢;exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2,(eP p).2⟩)
     (fun a _ b _ h=> eP.injective (Subtype.ext h))
   have h2:({p1,p2,pu0}:Finset (Fin 7)).card≤ 3:=(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
   exact(Finset.card_union_le _ _).trans (by omega)
  obtain⟨pu1,_,hpu1_not⟩:=Finset.exists_mem_notMem_of_card_lt_card (by rw[Finset.card_univ,Fintype.card_fin];omega:B1P.card< (Finset.univ:Finset (Fin 7)).card)
  refine⟨((pu0,pu1),(∅,∅)),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,
   Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩,
   ?_,?_,?_,?_,?_,?_,?_,Finset.empty_subset _,Finset.empty_subset _,Finset.disjoint_empty_left _,
   fun _ h=> by simp at h,fun _ h=> by simp at h,fun _ h=> by simp at h,fun _ h=> by simp at h⟩,trivial⟩
  ·intro h;dsimp at h;exact hpu1_not (Finset.mem_union_left _ (by rw[h];simp))
  ·intro h;dsimp at h;exact hpu0_not (Finset.mem_union_left _ (by rw[h];simp))
  ·intro h;dsimp at h;exact hpu0_not (Finset.mem_union_left _ (by rw[h];simp))
  ·intro h;dsimp at h;exact hpu1_not (Finset.mem_union_left _ (by rw[h];simp))
  ·intro h;dsimp at h;exact hpu1_not (Finset.mem_union_left _ (by rw[h];simp))
  ·intro h;exact hpu0_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  ·intro h;exact hpu1_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
 let rdOf (M0 M1:Finset (Finset (Fin 13))) (v:Fin 13):ℕ:=((rem06W \ (M0∪M1)).filter fun e=> v∈e).card
 let Phi (st:(Fin 7×Fin 7)×(Finset (Finset (Fin 13))×Finset (Finset (Fin 13)))):ℕ:=
  100*(∑q∈Q,(rdOf st.2.1 st.2.2 q)*(rdOf st.2.1 st.2.2 q))+(100 -(st.2.1.card+st.2.2.card))
 obtain⟨st,hst_mem,hst_min⟩:=Finset.exists_min_image
  ValidStates Phi
  (let ⟨x,hx,_⟩:=hex_st0;⟨x,hx⟩)
 obtain⟨hpu01,hpu0_1,hpu0_2,hpu1_1,hpu1_2,hpu0_S0,hpu1_S1,
  hM0_sub,hM1_sub,hM01_dj,hM0_djS,hM1_djS,hM0_m,hM1_m⟩:=(Finset.mem_filter.mp hst_mem).2
 set pu0:=st.1.1;set pu1:=st.1.2;set M0:=st.2.1;set M1:=st.2.2
 set remW:=rem06W \ (M0∪M1)
 let rd (v:Fin 13):ℕ:=(remW.filter fun e=> v∈e).card
 have hM_sum_lt100:M0.card+M1.card< 100:=by
  have hle:(M0∪M1).card≤ rem06W.card:=Finset.card_le_card (Finset.union_subset hM0_sub hM1_sub)
  have h66:rem06W.card≤ 78:=by
   have h1:rem06W⊆L2s:=(Finset.filter_subset _ _).trans Finset.sdiff_subset
   have h2:L2s.card≤ 78:=by
    have hsub:L2s⊆(Finset.univ:Finset (Fin 13)).powersetCard 2:=fun e he=>
     Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp he).2⟩
    exact(Finset.card_le_card hsub).trans (by rw[Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin];decide)
   exact(Finset.card_le_card h1).trans h2
  rw[Finset.card_union_of_disjoint hM01_dj]at hle;omega
 let dQ (q:Fin 13):ℕ:=(if q∈S0 then 1 else 0)+(if q∈S1 then 1 else 0)
 let hQ (q:Fin 13):ℕ:=(if∃e∈M0,q∈e then 1 else 0)+(if∃e∈M1,q∈e then 1 else 0)
 have hdQ_eq:∀q∈Q,dQ q=(extra.filter fun X=> q∈X).card:=fun q _=> by
  have hsp:(extra.filter fun X=> q∈X).card=(E0.filter fun X=> q∈X).card+(E1.filter fun X=> q∈X).card:=by
   rw[← hE01_u,Finset.filter_union,Finset.card_union_of_disjoint (hE01_dj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have h0:(E0.filter fun X=> q∈X).card=if q∈S0 then 1 else 0:=by
   split_ifs with h
   ·obtain⟨X,hX,hqX⟩:=Finset.mem_biUnion.mp h
    refine Finset.card_eq_one.mpr ⟨X,Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hX,hqX⟩,fun Y hY=> ?_⟩⟩
    by_contra hne;exact Finset.disjoint_left.mp (hE0_pw Y (Finset.mem_filter.mp hY).1 X hX hne) (Finset.mem_filter.mp hY).2 hqX
   ·rw[Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem];intro X hX;exact h (Finset.mem_biUnion.mpr ⟨X,(Finset.mem_filter.mp hX).1,(Finset.mem_filter.mp hX).2⟩)
  have h1:(E1.filter fun X=> q∈X).card=if q∈S1 then 1 else 0:=by
   split_ifs with h
   ·obtain⟨X,hX,hqX⟩:=Finset.mem_biUnion.mp h
    refine Finset.card_eq_one.mpr ⟨X,Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hX,hqX⟩,fun Y hY=> ?_⟩⟩
    by_contra hne;exact Finset.disjoint_left.mp (hE1_pw Y (Finset.mem_filter.mp hY).1 X hX hne) (Finset.mem_filter.mp hY).2 hqX
   ·rw[Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem];intro X hX;exact h (Finset.mem_biUnion.mpr ⟨X,(Finset.mem_filter.mp hX).1,(Finset.mem_filter.mp hX).2⟩)
  dsimp only[dQ];omega
 have hrd_add_hQ:∀q∈Q,rd q+hQ q≤ 5 -dQ q:=fun q hq=> by
  have h06:(rem06W.filter fun e=> q∈e).card≤ 5 -dQ q:=by
   rw[hdQ_eq q hq];exact(Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hrd06_Q q hq)
  have hhit:((M0∪M1).filter fun e=> q∈e).card=hQ q:=by
   rw[Finset.filter_union,Finset.card_union_of_disjoint (hM01_dj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
   have hm:∀(M:Finset (Finset (Fin 13))),(∀e1∈M,∀e2∈M,e1≠e2 → Disjoint e1 e2) →
     (M.filter fun e=> q∈e).card=if∃e∈M,q∈e then 1 else 0:=fun M hM=> by
    split_ifs with h
    ·obtain⟨e,he,hqe⟩:=h
     refine Finset.card_eq_one.mpr ⟨e,Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨he,hqe⟩,fun e' he'=> ?_⟩⟩
     by_contra hne;exact Finset.disjoint_left.mp (hM e' (Finset.mem_filter.mp he').1 e he hne) (Finset.mem_filter.mp he').2 hqe
    ·rw[Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem];intro e he;exact h ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
   dsimp only[hQ];rw[hm M0 hM0_m,hm M1 hM1_m]
  have hsp:rd q+((M0∪M1).filter fun e=> q∈e).card=(rem06W.filter fun e=> q∈e).card:=by
   have hsub:(M0∪M1).filter (fun e=> q∈e)⊆rem06W.filter (fun e=> q∈e):=
    Finset.filter_subset_filter _ (Finset.union_subset hM0_sub hM1_sub)
   have heq:(rem06W.filter fun e=> q∈e) \ ((M0∪M1).filter fun e=> q∈e)=remW.filter (fun e=> q∈e):=by
    ext e;simp only[remW,Finset.mem_sdiff,Finset.mem_filter];tauto
   have h1:=Finset.card_sdiff_add_card_inter (rem06W.filter fun e=> q∈e) ((M0∪M1).filter fun e=> q∈e)
   rw[Finset.inter_eq_right.mpr hsub,heq]at h1;exact h1
  omega
 have hQ_disj_M0:∀q,q∈S0 →¬∃e∈M0,q∈e:=fun q hq ⟨e,he,hqe⟩=>
  Finset.disjoint_left.mp (hM0_djS e he) hqe (Finset.mem_insert_of_mem hq)
 have hQ_disj_M1:∀q,q∈S1 →¬∃e∈M1,q∈e:=fun q hq ⟨e,he,hqe⟩=>
  Finset.disjoint_left.mp (hM1_djS e he) hqe (Finset.mem_insert_of_mem hq)
 have hopt_move:∀(Sj:Finset (Fin 13)) (puj puj':Fin 7) (Mj Mj':Finset (Finset (Fin 13))),
   ((Sj=S0∧puj=pu0∧puj'=pu1∧Mj=M0∧Mj'=M1)∨
    (Sj=S1∧puj=pu1∧puj'=pu0∧Mj=M1∧Mj'=M0)) →
   (∀q∈Q,∀v:Fin 13,({q,v}:Finset (Fin 13))∈remW →
    q∉Sj → (∀e∈Mj,q∉e) →
    v∉Sj → v≠(eP puj:Fin 13) → (∀e∈Mj,v∉e) → False)∧
   (∀q∈Q,∀v w:Fin 13,({q,v}:Finset (Fin 13))∈remW →
    q∉Sj → (∀e∈Mj,q∉e) →
    v∉Sj → v≠(eP puj:Fin 13) → ({v,w}:Finset (Fin 13))∈Mj →
    w∈Q∧rd q -1≤ rd w)∧
   (∀q∈Q,({q,(eP puj:Fin 13)}:Finset (Fin 13))∈remW →
    q∉Sj → (∀e∈Mj,q∉e) →
    ∀p':Fin 7,p'≠p1 → p'≠p2 → p'≠pu0 → p'≠pu1 → (eP p':Fin 13)∉Sj →
    ∃w∈Q,({(eP p':Fin 13),w}:Finset (Fin 13))∈Mj∧rd q -1≤ rd w):=by
  intro Sj puj puj' Mj Mj' hsym
  have htest:∀(puj_new:Fin 7) (Mj_new:Finset (Finset (Fin 13))),
    puj_new≠puj' → puj_new≠p1 → puj_new≠p2 → (eP puj_new:Fin 13)∉Sj →
    Mj_new⊆rem06W → Disjoint Mj_new Mj' →
    (∀e∈Mj_new,Disjoint e (insert (eP puj_new:Fin 13) Sj)) →
    (∀e1∈Mj_new,∀e2∈Mj_new,e1≠e2 → Disjoint e1 e2) →
    Phi st≤ 100*(∑x∈Q,(rdOf Mj_new Mj' x)*(rdOf Mj_new Mj' x))+(100 -(Mj_new.card+Mj'.card)):=by
   intro puj_new Mj_new hne' hne1 hne2 hnotS hsub hdj hdjS hm
   rcases hsym with⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·have hmem:((puj_new,pu1),(Mj_new,M1))∈ValidStates:=
     Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hsub,Finset.mem_powerset.mpr hM1_sub⟩⟩,
      hne',hne1,hne2,hpu1_1,hpu1_2,hnotS,hpu1_S1,hsub,hM1_sub,hdj,hdjS,hM1_djS,hm,hM1_m⟩
    have hle:=hst_min _ hmem
    dsimp only[Phi]at hle;exact hle
   ·have hmem:((pu0,puj_new),(M0,Mj_new))∈ValidStates:=
     Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hM0_sub,Finset.mem_powerset.mpr hsub⟩⟩,
      hne'.symm,hpu0_1,hpu0_2,hne1,hne2,hpu0_S0,hnotS,hM0_sub,hsub,hdj.symm,hM0_djS,hdjS,hM0_m,hm⟩
    have hle:=hst_min _ hmem
    have heq_rd:∀x,rdOf M0 Mj_new x=rdOf Mj_new M0 x:=fun x=> by dsimp only[rdOf];rw[Finset.union_comm]
    have hsum_eq:∑x∈Q,rdOf M0 Mj_new x*rdOf M0 Mj_new x=∑x∈Q,rdOf Mj_new M0 x*rdOf Mj_new M0 x:=
     Finset.sum_congr rfl fun x _=> by rw[heq_rd x]
    dsimp only[Phi]at hle;rw[hsum_eq,add_comm M0.card Mj_new.card]at hle;exact hle
  have hbase:Mj⊆rem06W∧Disjoint Mj Mj'∧(∀e∈Mj,Disjoint e (insert (eP puj:Fin 13) Sj))∧
    (∀e1∈Mj,∀e2∈Mj,e1≠e2 → Disjoint e1 e2)∧
    puj≠puj'∧puj≠p1∧puj≠p2∧(eP puj:Fin 13)∉Sj∧
    Mj∪Mj'=M0∪M1∧Mj.card+Mj'.card=M0.card+M1.card:=by
   rcases hsym with⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
   ·exact⟨hM0_sub,hM01_dj,hM0_djS,hM0_m,hpu01,hpu0_1,hpu0_2,hpu0_S0,rfl,rfl⟩
   ·exact⟨hM1_sub,hM01_dj.symm,hM1_djS,hM1_m,hpu01.symm,hpu1_1,hpu1_2,hpu1_S1,Finset.union_comm _ _,add_comm _ _⟩
  have hrd_eq_base:∀x,rd x=rdOf Mj Mj' x:=fun x=> by dsimp only[rd,rdOf,remW];rw[hbase.2.2.2.2.2.2.2.2.1]
  have hPhi_st:Phi st=100*(∑x∈Q,rd x*rd x)+(100 -(Mj.card+Mj'.card)):=by
   dsimp only[Phi];rw[hbase.2.2.2.2.2.2.2.2.2]
  have hadd_contra:∀(puj_new:Fin 7) (q:Fin 13) (v:Fin 13),
    q∈Q → ({q,v}:Finset (Fin 13))∈remW →
    puj_new≠puj' → puj_new≠p1 → puj_new≠p2 → (eP puj_new:Fin 13)∉Sj →
    (∀e∈Mj,Disjoint e (insert (eP puj_new:Fin 13) Sj)) →
    q∉Sj → v∉Sj → v≠(eP puj_new:Fin 13) →
    (∀e∈Mj,q∉e) → (∀e∈Mj,v∉e) → False:=by
   intro puj_new q v hq hqv hne' hne1 hne2 hnotS hMdjS' hqS hvS hvp hqM hvM
   set e0:Finset (Fin 13):={q,v}
   have he0_sub:e0∈rem06W:=(Finset.mem_sdiff.mp hqv).1
   have he0_notM:e0∉Mj∧e0∉Mj':=by
    have hnotU:=(Finset.mem_sdiff.mp hqv).2;rw[← hbase.2.2.2.2.2.2.2.2.1,Finset.mem_union]at hnotU;push Not at hnotU;exact hnotU
   have hqv_ne:q≠v:=fun h=> by
    have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he0_sub).1).1).2
    dsimp only[e0]at this;rw[h,Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
   have hle:=htest puj_new (insert e0 Mj) hne' hne1 hne2 hnotS
    (Finset.insert_subset he0_sub hbase.1)
    (Finset.disjoint_insert_left.mpr ⟨he0_notM.2,hbase.2.1⟩)
    (fun e he=> by
     rcases Finset.mem_insert.mp he with rfl|heM
     ·exact Finset.disjoint_left.mpr fun w hw hwS=> by
       simp only[e0,Finset.mem_insert,Finset.mem_singleton]at hw
       rcases hw with hw|hw<;> rw[hw]at hwS
       ·rcases Finset.mem_insert.mp hwS with h|h;exact hP_ne_Q _ (eP puj_new).2 q hq h.symm;exact hqS h
       ·rcases Finset.mem_insert.mp hwS with h|h;exact hvp h;exact hvS h
     ·exact hMdjS' e heM)
    (fun e1 h1 e2 h2 hne=> by
     rcases Finset.mem_insert.mp h1 with rfl | h1M<;> rcases Finset.mem_insert.mp h2 with rfl|h2M
     ·exact(hne rfl).elim
     ·exact Finset.disjoint_left.mpr fun w hw1 hw2=> by simp only[e0,Finset.mem_insert,Finset.mem_singleton]at hw1;rcases hw1 with hw1|hw1<;> rw[hw1]at hw2;exact hqM e2 h2M hw2;exact hvM e2 h2M hw2
     ·exact(Finset.disjoint_left.mpr fun w hw1 hw2=> by simp only[e0,Finset.mem_insert,Finset.mem_singleton]at hw1;rcases hw1 with hw1|hw1<;> rw[hw1]at hw2;exact hqM e1 h1M hw2;exact hvM e1 h1M hw2).symm
     ·exact hbase.2.2.2.1 e1 h1M e2 h2M hne)
   rw[hPhi_st,Finset.card_insert_of_notMem he0_notM.1]at hle
   have hrd_new_le:∀x∈Q,rdOf (insert e0 Mj) Mj' x≤ rd x:=fun x _=> by
    rw[hrd_eq_base x];refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro e he;exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1,fun hm=> (Finset.mem_sdiff.mp he).2
     (Finset.mem_union.mpr (by rcases Finset.mem_union.mp hm with h1|h2;exact Or.inl (Finset.mem_insert_of_mem h1);exact Or.inr h2))⟩
   have hrd_q_lt:rdOf (insert e0 Mj) Mj' q< rd q:=by
    rw[hrd_eq_base q];dsimp only[rdOf]
    have hsub:((rem06W \ (insert e0 Mj∪Mj')).filter fun e=> q∈e)⊆((rem06W \ (Mj∪Mj')).filter fun e=> q∈e).erase e0:=fun e he=> by
     obtain⟨hR,hq_in⟩:=Finset.mem_filter.mp he
     refine Finset.mem_erase.mpr ⟨fun heq=> (Finset.mem_sdiff.mp hR).2 (by rw[heq];exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hR).1,fun hm=> (Finset.mem_sdiff.mp hR).2
       (by rcases Finset.mem_union.mp hm with h1|h2;exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1);exact Finset.mem_union_right _ h2)⟩,hq_in⟩⟩
    have hmem:e0∈(rem06W \ (Mj∪Mj')).filter fun e=> q∈e:=Finset.mem_filter.mpr ⟨by rw[hbase.2.2.2.2.2.2.2.2.1];exact hqv,by simp[e0]⟩
    have hc:=Finset.card_le_card hsub;rw[Finset.card_erase_of_mem hmem]at hc
    have hpos:0< ((rem06W \ (Mj∪Mj')).filter fun e=> q∈e).card:=Finset.card_pos.mpr ⟨e0,hmem⟩
    omega
   have hsum_lt:∑x∈Q,rdOf (insert e0 Mj) Mj' x*rdOf (insert e0 Mj) Mj' x<∑x∈Q,rd x*rd x:=by
    refine Finset.sum_lt_sum (fun x hx=> Nat.mul_le_mul (hrd_new_le x hx) (hrd_new_le x hx)) ⟨q,hq,?_⟩
    exact Nat.mul_lt_mul_of_lt_of_lt hrd_q_lt hrd_q_lt
   omega
  have hswap_ge:∀(puj_new:Fin 7) (q v a w:Fin 13),
    q∈Q → ({q,v}:Finset (Fin 13))∈remW → ({a,w}:Finset (Fin 13))∈Mj →
    puj_new≠puj' → puj_new≠p1 → puj_new≠p2 → (eP puj_new:Fin 13)∉Sj →
    (∀e∈Mj.erase {a,w},Disjoint e (insert (eP puj_new:Fin 13) Sj)) →
    q∉Sj → v∉Sj → v≠(eP puj_new:Fin 13) →
    (∀e∈Mj.erase {a,w},q∉e) → (∀e∈Mj.erase {a,w},v∉e) →
    (a∈Q → a=v) →
    w∈Q∧rd q -1≤ rd w:=by
   intro puj_new q v a w hq hqv haw hne' hne1 hne2 hnotS hMdjS' hqS hvS hvp hqM hvM haQ
   set e_new:Finset (Fin 13):={q,v}
   set e_old:Finset (Fin 13):={a,w}
   have he_new_sub:e_new∈rem06W:=(Finset.mem_sdiff.mp hqv).1
   have he_new_notM:e_new∉Mj∧e_new∉Mj':=by
    have hnotU:=(Finset.mem_sdiff.mp hqv).2;rw[← hbase.2.2.2.2.2.2.2.2.1,Finset.mem_union]at hnotU;push Not at hnotU;exact hnotU
   set Mj_new:=insert e_new (Mj.erase e_old)
   have hcard_eq:Mj_new.card=Mj.card:=by
    rw[Finset.card_insert_of_notMem (fun h=> he_new_notM.1 (Finset.mem_of_mem_erase h)),Finset.card_erase_of_mem haw]
    have hpos:0< Mj.card:=Finset.card_pos.mpr ⟨e_old,haw⟩;omega
   have hle:=htest puj_new Mj_new hne' hne1 hne2 hnotS
    (Finset.insert_subset he_new_sub ((Finset.erase_subset _ _).trans hbase.1))
    (Finset.disjoint_insert_left.mpr ⟨he_new_notM.2,hbase.2.1.mono_left (Finset.erase_subset _ _)⟩)
    (fun e he=> by
     rcases Finset.mem_insert.mp he with rfl|heM
     ·exact Finset.disjoint_left.mpr fun x hx hxS=> by
       simp only[e_new,Finset.mem_insert,Finset.mem_singleton]at hx
       rcases hx with hx|hx<;> rw[hx]at hxS
       ·rcases Finset.mem_insert.mp hxS with h|h;exact hP_ne_Q _ (eP puj_new).2 q hq h.symm;exact hqS h
       ·rcases Finset.mem_insert.mp hxS with h|h;exact hvp h;exact hvS h
     ·exact hMdjS' e heM)
    (fun e1 h1 e2 h2 hne=> by
     rcases Finset.mem_insert.mp h1 with rfl | h1M<;> rcases Finset.mem_insert.mp h2 with rfl|h2M
     ·exact(hne rfl).elim
     ·exact Finset.disjoint_left.mpr fun x hx1 hx2=> by simp only[e_new,Finset.mem_insert,Finset.mem_singleton]at hx1;rcases hx1 with hx1|hx1<;> rw[hx1]at hx2;exact hqM e2 h2M hx2;exact hvM e2 h2M hx2
     ·exact(Finset.disjoint_left.mpr fun x hx1 hx2=> by simp only[e_new,Finset.mem_insert,Finset.mem_singleton]at hx1;rcases hx1 with hx1|hx1<;> rw[hx1]at hx2;exact hqM e1 h1M hx2;exact hvM e1 h1M hx2).symm
     ·exact hbase.2.2.2.1 e1 (Finset.mem_of_mem_erase h1M) e2 (Finset.mem_of_mem_erase h2M) hne)
   rw[hPhi_st,hcard_eq]at hle
   have hsum_le:∑x∈Q,rd x*rd x≤∑x∈Q,rdOf Mj_new Mj' x*rdOf Mj_new Mj' x:=by omega
   have he_old_in:e_old∈rem06W:=hbase.1 haw
   have he_old_notM':e_old∉Mj':=fun hm=> Finset.disjoint_left.mp hbase.2.1 haw hm
   have hrem_new_eq:rem06W \ (Mj_new∪Mj')=insert e_old (remW.erase e_new):=by
    ext e;simp only[Mj_new,remW,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    rw[← hbase.2.2.2.2.2.2.2.2.1];simp only[Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
    constructor
    ·rintro⟨heR,hnot⟩;push Not at hnot
     by_cases h1:e=e_old;exact Or.inl h1
     exact Or.inr ⟨hnot.1.1,heR,fun hm=> by rcases hm with hM|hM';exact hnot.1.2 h1 hM;exact hnot.2 hM'⟩
    ·rintro (rfl | ⟨hne,heR,hnot⟩)
     ·refine⟨he_old_in,fun hm=> ?_⟩
      rcases hm with (h1|⟨h2,_⟩)|h3
      ·exact he_new_notM.1 (h1▸haw)
      ·exact h2 rfl
      ·exact he_old_notM' h3
     ·refine⟨heR,fun hm=> ?_⟩
      rcases hm with (h1|⟨_,h2⟩)|h3
      ·exact hne h1
      ·exact hnot (Or.inl h2)
      ·exact hnot (Or.inr h3)
   have he_old_not_remW:e_old∉remW:=fun h=> (Finset.mem_sdiff.mp h).2 (hbase.2.2.2.2.2.2.2.2.1▸Finset.mem_union_left _ haw)
   have hrd_formula:∀x:Fin 13,rdOf Mj_new Mj' x=rd x+(if x∈e_old then 1 else 0) -(if x∈e_new then 1 else 0):=fun x=> by
    dsimp only[rdOf,rd];rw[hrem_new_eq,Finset.filter_insert]
    have h2:(remW.erase e_new).filter (fun e=> x∈e)=(remW.filter fun e=> x∈e).erase e_new:=by
     ext e;simp only[Finset.mem_filter,Finset.mem_erase];exact⟨fun⟨⟨h1,h2⟩,h3⟩=> ⟨h1,h2,h3⟩,fun⟨h1,h2,h3⟩=> ⟨⟨h1,h2⟩,h3⟩⟩
    rw[h2]
    have hnot:e_old∉(remW.filter fun e=> x∈e).erase e_new:=fun hm=> he_old_not_remW (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
    by_cases ho:x∈e_old<;> by_cases hn:x∈e_new
    ·have hmem:e_new∈remW.filter fun e=> x∈e:=Finset.mem_filter.mpr ⟨hqv,hn⟩
     have hpos:0< (remW.filter fun e=> x∈e).card:=Finset.card_pos.mpr ⟨e_new,hmem⟩
     simp only[if_pos ho,if_pos hn];rw[Finset.card_insert_of_notMem hnot,Finset.card_erase_of_mem hmem];omega
    ·have hnm:e_new∉remW.filter fun e=> x∈e:=fun hm=> hn (Finset.mem_filter.mp hm).2
     simp only[if_pos ho,if_neg hn];rw[Finset.card_insert_of_notMem hnot,Finset.erase_eq_of_notMem hnm];omega
    ·have hmem:e_new∈remW.filter fun e=> x∈e:=Finset.mem_filter.mpr ⟨hqv,hn⟩
     simp only[if_neg ho,if_pos hn];rw[Finset.card_erase_of_mem hmem];omega
    ·have hnm:e_new∉remW.filter fun e=> x∈e:=fun hm=> hn (Finset.mem_filter.mp hm).2
     simp only[if_neg ho,if_neg hn];rw[Finset.erase_eq_of_notMem hnm];omega
   have hrdq_pos:1≤ rd q:=Finset.card_pos.mpr ⟨e_new,Finset.mem_filter.mpr ⟨hqv,by simp[e_new]⟩⟩
   have hqv_ne:q≠v:=fun h=> by
    have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he_new_sub).1).1).2
    dsimp only[e_new]at this;rw[h,Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
   have hqa:q≠a:=fun h=> hqv_ne (haQ (h▸hq)▸h)
   by_cases hwQ:w∈Q
   ·refine⟨hwQ,?_⟩
    by_cases hqw:q=w
    ·subst hqw;omega
    ·
     have hother:∀x∈Q,x≠q → x≠w → rdOf Mj_new Mj' x≤ rd x:=fun x hx hxq hxw=> by
      rw[hrd_formula x]
      by_cases hxo:x∈e_old
      ·simp only[e_old,Finset.mem_insert,Finset.mem_singleton]at hxo
       rcases hxo with rfl|rfl
       ·have hav:x=v:=haQ hx
        have hxn:x∈e_new:=by simp[e_new,hav]
        rw[if_pos hxn];split_ifs<;> omega
       ·exact(hxw rfl).elim
      ·simp[hxo]
     have hq_new:rdOf Mj_new Mj' q=rd q -1:=by
      rw[hrd_formula q]
      have hqno:q∉e_old:=by simp[e_old,hqa,hqw]
      have hqn:q∈e_new:=by simp[e_new]
      simp[hqno,hqn]
     have hw_new:rdOf Mj_new Mj' w≤ rd w+1:=by
      rw[hrd_formula w];split_ifs<;> omega
     have hqw_sub:({q,w}:Finset (Fin 13))⊆Q:=fun x hx=> by simp at hx;rcases hx with rfl|rfl;exact hq;exact hwQ
     have hsp1:=Finset.sum_sdiff hqw_sub (f:=fun x=> rd x*rd x)
     have hsp2:=Finset.sum_sdiff hqw_sub (f:=fun x=> rdOf Mj_new Mj' x*rdOf Mj_new Mj' x)
     have hrest_le:∑x∈Q \ {q,w},rdOf Mj_new Mj' x*rdOf Mj_new Mj' x≤∑x∈Q \ {q,w},rd x*rd x:=
      Finset.sum_le_sum fun x hx=> by
       have hle':=hother x (Finset.mem_sdiff.mp hx).1 (fun h=> (Finset.mem_sdiff.mp hx).2 (by simp[h]))
        (fun h=> (Finset.mem_sdiff.mp hx).2 (by simp[h]))
       exact Nat.mul_le_mul hle' hle'
     rw[Finset.sum_pair hqw]at hsp1 hsp2
     have hpair_le:rd q*rd q+rd w*rd w≤ rdOf Mj_new Mj' q*rdOf Mj_new Mj' q+rdOf Mj_new Mj' w*rdOf Mj_new Mj' w:=by omega
     rw[hq_new]at hpair_le
     have hw_sq:rdOf Mj_new Mj' w*rdOf Mj_new Mj' w≤ (rd w+1)*(rd w+1):=Nat.mul_le_mul hw_new hw_new
     have hsq:rd q*rd q+rd w*rd w≤ (rd q -1)*(rd q -1)+(rd w+1)*(rd w+1):=hpair_le.trans (Nat.add_le_add_left hw_sq _)
     have h1:(rd q -1)*(rd q -1)+2*rd q=rd q*rd q+1:=by
      obtain⟨t,ht⟩:=Nat.exists_eq_add_of_le hrdq_pos;rw[ht,Nat.add_sub_cancel_left];ring
     nlinarith
   ·exfalso
    have hall_le:∀x∈Q,rdOf Mj_new Mj' x≤ rd x:=fun x hx=> by
     rw[hrd_formula x]
     by_cases hxo:x∈e_old
     ·simp only[e_old,Finset.mem_insert,Finset.mem_singleton]at hxo
      rcases hxo with rfl|rfl
      ·have hav:x=v:=haQ hx
       have hxn:x∈e_new:=by simp[e_new,hav]
       rw[if_pos hxn];split_ifs<;> omega
      ·exact(hwQ hx).elim
     ·simp[hxo]
    have hq_lt:rdOf Mj_new Mj' q< rd q:=by
     rw[hrd_formula q]
     have hqw:q≠w:=fun h=> hwQ (h▸hq)
     have hqno:q∉e_old:=by simp[e_old,hqa,hqw]
     have hqn:q∈e_new:=by simp[e_new]
     simp[hqno,hqn];omega
    have hlt:∑x∈Q,rdOf Mj_new Mj' x*rdOf Mj_new Mj' x<∑x∈Q,rd x*rd x:=
     Finset.sum_lt_sum (fun x hx=> Nat.mul_le_mul (hall_le x hx) (hall_le x hx)) ⟨q,hq,Nat.mul_lt_mul_of_lt_of_lt hq_lt hq_lt⟩
    omega
  refine⟨?_,?_,?_⟩
  ·intro q hq v hqv hqS hqM hvS hvp hvM
   exact hadd_contra puj q v hq hqv hbase.2.2.2.2.1 hbase.2.2.2.2.2.1 hbase.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.1
    hbase.2.2.1 hqS hvS hvp hqM hvM
  ·intro q hq v w hqv hqS hqM hvS hvp hvw
   exact hswap_ge puj q v v w hq hqv hvw hbase.2.2.2.2.1 hbase.2.2.2.2.2.1 hbase.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.1
    (fun e he=> hbase.2.2.1 e (Finset.mem_of_mem_erase he)) hqS hvS hvp
    (fun e he=> hqM e (Finset.mem_of_mem_erase he))
    (fun e he hv_in=> Finset.disjoint_left.mp (hbase.2.2.2.1 e (Finset.mem_of_mem_erase he) {v,w} hvw (Finset.ne_of_mem_erase he)) hv_in (by simp))
    (fun _=> rfl)
  ·
   intro q hq hqp hqS hqM p' hp1' hp2' hpu0' hpu1' hp'S
   have hp'ne:p'≠puj':=by rcases hsym with⟨_,_,rfl,_,_⟩|⟨_,_,rfl,_,_⟩;exact hpu1';exact hpu0'
   have hp'ne_j:p'≠puj:=by rcases hsym with⟨_,rfl,_,_,_⟩|⟨_,rfl,_,_,_⟩;exact hpu0';exact hpu1'
   have hpuj_notM:∀e∈Mj,(eP puj:Fin 13)∉e:=fun e he hm=> Finset.disjoint_left.mp (hbase.2.2.1 e he) hm (Finset.mem_insert_self _ _)
   by_cases hp'M:∃e∈Mj,(eP p':Fin 13)∈e
   ·obtain⟨e,heM,hp'in⟩:=hp'M
    have he2:e.card=2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hbase.1 heM)).1).1).2
    have h1c:(e.erase (eP p':Fin 13)).card=1:=by rw[Finset.card_erase_of_mem hp'in,he2]
    obtain⟨w,hw⟩:=Finset.card_eq_one.mp h1c
    have heeq:e={(eP p':Fin 13),w}:=(Finset.insert_erase hp'in).symm.trans (by rw[hw])
    have hres:=hswap_ge p' q (eP puj:Fin 13) (eP p':Fin 13) w hq hqp (heeq▸heM)
     hp'ne hp1' hp2' hp'S
     (fun e' he'=> Finset.disjoint_right.mpr fun z hz hze'=> by
      rcases Finset.mem_insert.mp hz with rfl|hzS
      ·exact Finset.disjoint_left.mp (hbase.2.2.2.1 e' (Finset.mem_of_mem_erase he') e heM (heeq▸Finset.ne_of_mem_erase he')) hze' hp'in
      ·exact Finset.disjoint_left.mp (hbase.2.2.1 e' (Finset.mem_of_mem_erase he')) hze' (Finset.mem_insert_of_mem hzS))
     hqS hbase.2.2.2.2.2.2.2.1 (fun h=> hp'ne_j (eP.injective (Subtype.ext h)).symm)
     (fun e' he'=> hqM e' (Finset.mem_of_mem_erase he'))
     (fun e' he'=> hpuj_notM e' (Finset.mem_of_mem_erase he'))
     (fun h=> (hP_ne_Q _ (eP p').2 _ h rfl).elim)
    exact⟨w,hres.1,heeq▸heM,hres.2⟩
   ·push Not at hp'M
    exfalso
    exact hadd_contra p' q (eP puj:Fin 13) hq hqp hp'ne hp1' hp2' hp'S
     (fun e he=> Finset.disjoint_right.mpr fun z hz hze=> by
      rcases Finset.mem_insert.mp hz with rfl|hzS
      ·exact hp'M e he hze
      ·exact Finset.disjoint_left.mp (hbase.2.2.1 e he) hze (Finset.mem_insert_of_mem hzS))
     hqS hbase.2.2.2.2.2.2.2.1 (fun h=> hp'ne_j (eP.injective (Subtype.ext h)).symm) hqM hpuj_notM
 have hopt0:=hopt_move S0 pu0 pu1 M0 M1 (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
 have hopt1:=hopt_move S1 pu1 pu0 M1 M0 (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)
 set UP:Finset (Fin 7):=Finset.univ \ {p1,p2,pu0,pu1}
 have hUP3:UP.card=3:=by
  have hc4:({p1,p2,pu0,pu1}:Finset (Fin 7)).card=4:=by
   rw[Finset.card_insert_of_notMem (by simp[hp12,hpu0_1.symm,hpu1_1.symm]),
    Finset.card_insert_of_notMem (by simp[hpu0_2.symm,hpu1_2.symm]),Finset.card_pair hpu01]
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hc4]
 have hrd_Q_le4:∀q∈Q,rd q≤ 4:=by
  intro qstar hqstar
  by_contra hgt
  have hM5:rd qstar=5:=by have:=hrd_add_hQ qstar hqstar;omega
  have hd0:dQ qstar=0:=by have:=hrd_add_hQ qstar hqstar;omega
  have hh0:hQ qstar=0:=by have:=hrd_add_hQ qstar hqstar;omega
  have hq_notS0:qstar∉S0:=by dsimp only[dQ]at hd0;split_ifs at hd0<;> omega
  have hq_notS1:qstar∉S1:=by dsimp only[dQ]at hd0;split_ifs at hd0<;> omega
  have hq_notM0:∀e∈M0,qstar∉e:=fun e he hm=> by
   have hm0:∃e∈M0,qstar∈e:=⟨e,he,hm⟩
   dsimp only[hQ]at hh0;rw[if_pos hm0]at hh0;omega
  have hq_notM1:∀e∈M1,qstar∉e:=fun e he hm=> by
   have hm1:∃e∈M1,qstar∈e:=⟨e,he,hm⟩
   dsimp only[hQ]at hh0;rw[if_pos hm1]at hh0;omega
  set RQ:=Q.filter fun q'=> ({qstar,q'}:Finset (Fin 13))∈remW
  set RP:=P.filter fun p=> ({qstar,p}:Finset (Fin 13))∈remW
  have hR_sum5:RQ.card+RP.card=5:=by
   have hcard_eq:rd qstar=(RQ∪RP).card:=by
    refine Finset.card_bij (fun e he=> (e.erase qstar).min' (by
     have h2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1).2
     rw[← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,h2];omega)) ?_ ?_ ?_
    ·intro e he
     have heR:=(Finset.mem_filter.mp he).1;have hq_in:=(Finset.mem_filter.mp he).2
     have h2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).1).1).2
     have h1c:(e.erase qstar).card=1:=by rw[Finset.card_erase_of_mem hq_in,h2]
     obtain⟨w,hw⟩:=Finset.card_eq_one.mp h1c
     have hmin:(e.erase qstar).min' ⟨w,by rw[hw];simp⟩=w:=by simp[hw]
     have heeq:e={qstar,w}:=(Finset.insert_erase hq_in).symm.trans (by rw[hw])
     rw[hmin]
     rcases hW_all w with rfl|hwP|hwQ
     ·exact((Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2 (by rw[heeq];simp)).elim
     ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwP,heeq▸heR⟩)
     ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwQ,heeq▸heR⟩)
    ·intro e1 h1 e2 h2 heq
     have h1q:=(Finset.mem_filter.mp h1).2;have h2q:=(Finset.mem_filter.mp h2).2
     have h1c:(e1.erase qstar).card=1:=by rw[Finset.card_erase_of_mem h1q,(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1).1).2]
     have h2c:(e2.erase qstar).card=1:=by rw[Finset.card_erase_of_mem h2q,(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1).1).2]
     obtain⟨w1,hw1⟩:=Finset.card_eq_one.mp h1c;obtain⟨w2,hw2⟩:=Finset.card_eq_one.mp h2c
     have hm1:(e1.erase qstar).min' ⟨w1,by rw[hw1];simp⟩=w1:=by simp[hw1]
     have hm2:(e2.erase qstar).min' ⟨w2,by rw[hw2];simp⟩=w2:=by simp[hw2]
     rw[hm1,hm2]at heq;subst heq;rw[← Finset.insert_erase h1q,hw1,← Finset.insert_erase h2q,hw2]
    ·intro w hw
     have hwR:({qstar,w}:Finset (Fin 13))∈remW:=by
      rcases Finset.mem_union.mp hw with h|h<;> exact(Finset.mem_filter.mp h).2
     have hne:qstar≠w:=fun h=> by
      have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwR).1).1).1).2
      rw[h,Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
     refine⟨{qstar,w},Finset.mem_filter.mpr ⟨hwR,by simp⟩,?_⟩
     have her:({qstar,w}:Finset (Fin 13)).erase qstar={w}:=by ext x;simp;intro h;rw[h];exact hne.symm
     simp[her]
   rw[Finset.card_union_of_disjoint (hPQ.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),hM5]at hcard_eq
   exact hcard_eq.symm
  have hRP_le3:RP.card≤ 3:=by
   have hsub:RP⊆P.filter fun p=> ({qstar,p}:Finset (Fin 13))∈rem06:=fun p hp=>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2).1).1⟩
   have h1:=(Finset.card_le_card hsub).trans (hRP06 qstar hqstar)
   split_ifs at h1<;> omega
  have hRQ_sub:RQ⊆Q.erase qstar:=fun q' hq'=> Finset.mem_erase.mpr ⟨fun h=> by
   subst h;have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq').2).1).1).1).2
   rw[Finset.pair_eq_singleton,Finset.card_singleton]at this;omega,(Finset.mem_filter.mp hq').1⟩
  set H:=(Q.erase qstar).filter fun q=> 4≤ rd q
  have hH_dh1:∀q∈H,dQ q+hQ q≤ 1:=fun q hq=> by
   have:=hrd_add_hQ q (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
   have:=(Finset.mem_filter.mp hq).2;omega
  have hRQ_H_dj:Disjoint RQ H:=Finset.disjoint_left.mpr fun q hqRQ hqH=> by
   have hdh:=hH_dh1 q hqH
   have hqQ:=(Finset.mem_filter.mp hqRQ).1
   have hR:=(Finset.mem_filter.mp hqRQ).2
   have hq_not_pu0:q≠(eP pu0:Fin 13):=(hP_ne_Q _ (eP pu0).2 q hqQ).symm
   have hq_not_pu1:q≠(eP pu1:Fin 13):=(hP_ne_Q _ (eP pu1).2 q hqQ).symm
   by_cases h0S:q∈S0
   ·have h1S:q∉S1:=by dsimp only[dQ]at hdh;rw[if_pos h0S]at hdh;split_ifs at hdh<;> omega
    have h1M:∀e∈M1,q∉e:=fun e he hm=> by
     have hm1:∃e∈M1,q∈e:=⟨e,he,hm⟩
     dsimp only[dQ,hQ]at hdh;rw[if_pos h0S,if_pos hm1]at hdh;omega
    exact hopt1.1 qstar hqstar q hR hq_notS1 hq_notM1 h1S hq_not_pu1 h1M
   ·by_cases h0M:∃e∈M0,q∈e
    ·have h1S:q∉S1:=by dsimp only[dQ,hQ]at hdh;rw[if_pos h0M]at hdh;split_ifs at hdh<;> omega
     have h1M:∀e∈M1,q∉e:=fun e he hm=> by
      have hm1:∃e∈M1,q∈e:=⟨e,he,hm⟩
      dsimp only[hQ]at hdh;rw[if_pos h0M,if_pos hm1]at hdh;omega
     exact hopt1.1 qstar hqstar q hR hq_notS1 hq_notM1 h1S hq_not_pu1 h1M
    ·push Not at h0M
     exact hopt0.1 qstar hqstar q hR hq_notS0 hq_notM0 h0S hq_not_pu0 h0M
  have hH_le:H.card+RQ.card≤ 4:=by
   have hsub:H∪RQ⊆Q.erase qstar:=Finset.union_subset (Finset.filter_subset _ _) hRQ_sub
   have hc:=Finset.card_le_card hsub
   rw[Finset.card_union_of_disjoint hRQ_H_dj.symm,Finset.card_erase_of_mem hqstar,hQ5]at hc;exact hc
  set H_M0:=H.filter fun q=>∃e∈M0,q∈e
  set H_M1:=H.filter fun q=>∃e∈M1,q∈e
  have hHM_sum:H_M0.card+H_M1.card+(H.filter fun q=> q∈S0).card+(H.filter fun q=> q∈S1).card≤ H.card:=by
   have h1:∀q∈H,(if∃e∈M0,q∈e then 1 else 0)+(if∃e∈M1,q∈e then 1 else 0)+
     (if q∈S0 then 1 else 0)+(if q∈S1 then 1 else 0)≤ 1:=fun q hq=> by
    have:=hH_dh1 q hq;dsimp only[dQ,hQ]at this;omega
   have hs:=Finset.sum_le_sum h1
   simp only[Finset.sum_add_distrib,← Finset.card_filter,Finset.sum_const,smul_eq_mul,mul_one]at hs
   omega
  have hcol_P_bound:∀(Sj:Finset (Fin 13)) (puj:Fin 7) (Mj:Finset (Finset (Fin 13))) (HMj:Finset (Fin 13)),
    ((Sj=S0∧puj=pu0∧Mj=M0∧HMj=H_M0)∨(Sj=S1∧puj=pu1∧Mj=M1∧HMj=H_M1)) →
    RP.card≤ (Sj∩P).card+HMj.card∧
    ((eP puj:Fin 13)∈RP → 3≤ (Sj∩P).card+HMj.card)∧
    (HMj.card=0 → RQ⊆Sj∧RP⊆Sj∩P):=by
   intro Sj puj Mj HMj hsym
   have hoptj:(∀q∈Q,∀v:Fin 13,({q,v}:Finset (Fin 13))∈remW →
     q∉Sj → (∀e∈Mj,q∉e) → v∉Sj → v≠(eP puj:Fin 13) → (∀e∈Mj,v∉e) → False)∧
    (∀q∈Q,∀v w:Fin 13,({q,v}:Finset (Fin 13))∈remW →
     q∉Sj → (∀e∈Mj,q∉e) → v∉Sj → v≠(eP puj:Fin 13) → ({v,w}:Finset (Fin 13))∈Mj →
     w∈Q∧rd q -1≤ rd w)∧
    (∀q∈Q,({q,(eP puj:Fin 13)}:Finset (Fin 13))∈remW →
     q∉Sj → (∀e∈Mj,q∉e) →
     ∀p':Fin 7,p'≠p1 → p'≠p2 → p'≠pu0 → p'≠pu1 → (eP p':Fin 13)∉Sj →
     ∃w∈Q,({(eP p':Fin 13),w}:Finset (Fin 13))∈Mj∧rd q -1≤ rd w):=by
    rcases hsym with⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩;exact hopt0;exact hopt1
   have hqS:qstar∉Sj:=by rcases hsym with⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩;exact hq_notS0;exact hq_notS1
   have hqM:∀e∈Mj,qstar∉e:=by rcases hsym with⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩;exact hq_notM0;exact hq_notM1
   have hMj_m:∀e1∈Mj,∀e2∈Mj,e1≠e2 → Disjoint e1 e2:=by rcases hsym with⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩;exact hM0_m;exact hM1_m
   have hMj_sub:Mj⊆rem06W:=by rcases hsym with⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩;exact hM0_sub;exact hM1_sub
   have hHM_eq:∀w,w∈HMj ↔ w∈H∧∃e∈Mj,w∈e:=fun w=> by
    rcases hsym with⟨_,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩<;> simp[H_M0,H_M1]
   have hmatch_le:∀(SP:Finset (Fin 13)),SP⊆P →
     (∀p∈SP,p∉Sj →∃w∈HMj,({p,w}:Finset (Fin 13))∈Mj) →
     SP.card≤ (Sj∩P).card+HMj.card:=fun SP hSPsub hblk=> by
    set Uncov:=SP \ (Sj∩P)
    have hUncov_le:Uncov.card≤ HMj.card:=by
     let g:Fin 13 → Fin 13:=fun p=> if h:p∈Uncov then
      Classical.choose (hblk p (Finset.mem_sdiff.mp h).1 (fun hS=> (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mpr ⟨hS,hSPsub (Finset.mem_sdiff.mp h).1⟩))) else qstar
     refine Finset.card_le_card_of_injOn g (fun p hp=> by
      rw[Finset.mem_coe]at hp ⊢;dsimp only[g];rw[dif_pos hp]
      exact(Classical.choose_spec (hblk p (Finset.mem_sdiff.mp hp).1 (fun hS=> (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mpr ⟨hS,hSPsub (Finset.mem_sdiff.mp hp).1⟩)))).1)
      (fun a ha b hb heq=> by
       rw[Finset.mem_coe]at ha hb
       dsimp only[g]at heq;rw[dif_pos ha,dif_pos hb]at heq
       have ha':a∉Sj:=fun hS=> (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨hS,hSPsub (Finset.mem_sdiff.mp ha).1⟩)
       have hb':b∉Sj:=fun hS=> (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr ⟨hS,hSPsub (Finset.mem_sdiff.mp hb).1⟩)
       set w:=Classical.choose (hblk a (Finset.mem_sdiff.mp ha).1 ha')
       have hwHM:w∈HMj:=(Classical.choose_spec (hblk a (Finset.mem_sdiff.mp ha).1 ha')).1
       have h1:({a,w}:Finset (Fin 13))∈Mj:=(Classical.choose_spec (hblk a (Finset.mem_sdiff.mp ha).1 ha')).2
       have h2:({b,w}:Finset (Fin 13))∈Mj:=by rw[heq];exact(Classical.choose_spec (hblk b (Finset.mem_sdiff.mp hb).1 hb')).2
       have he_eq:({a,w}:Finset (Fin 13))={b,w}:=by
        by_contra hne
        exact Finset.disjoint_left.mp (hMj_m _ h1 _ h2 hne)
         (by simp:w∈({a,w}:Finset (Fin 13))) (by simp:w∈({b,w}:Finset (Fin 13)))
       have ha_in:a∈({b,w}:Finset (Fin 13)):=he_eq▸(by simp:a∈({a,w}:Finset (Fin 13)))
       simp only[Finset.mem_insert,Finset.mem_singleton]at ha_in
       rcases ha_in with hab|haw
       ·exact hab
       ·exact(hP_ne_Q a (hSPsub (Finset.mem_sdiff.mp ha).1) w (Finset.mem_of_mem_erase (Finset.mem_filter.mp ((hHM_eq w).mp hwHM).1).1) haw).elim)
    have hcov:SP⊆(Sj∩P)∪Uncov:=fun p hp=> by by_cases h:p∈Sj∩P;exact Finset.mem_union_left _ h;exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
    exact(Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hUncov_le _))
   have hUP_blk:(eP puj:Fin 13)∈RP → 3≤ (Sj∩P).card+HMj.card:=fun hpuRP=> by
    have hR:=(Finset.mem_filter.mp hpuRP).2
    have h3:(UP.image fun p=> (eP p:Fin 13)).card=3:=by
     rw[Finset.card_image_of_injective _ (fun a b h=> eP.injective (Subtype.ext h)),hUP3]
    rw[← h3]
    refine hmatch_le (UP.image fun p=> (eP p:Fin 13)) (Finset.image_subset_iff.mpr fun p _=> (eP p).2) (fun p hp hpS=> ?_)
    obtain⟨p',hp'UP,rfl⟩:=Finset.mem_image.mp hp
    have hnot:=(Finset.mem_sdiff.mp hp'UP).2;simp only[Finset.mem_insert,Finset.mem_singleton]at hnot;push Not at hnot
    obtain⟨w,hwQ,hwM,hwrd⟩:=hoptj.2.2 qstar hqstar hR hqS hqM p' hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2 hpS
    have hwne:w≠qstar:=fun h=> hqM _ hwM (by rw[h];simp)
    exact⟨w,(hHM_eq w).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne,hwQ⟩,by omega⟩,_,hwM,by simp⟩,hwM⟩
   have hRP_blk:∀p∈RP,p≠(eP puj:Fin 13) → p∉Sj →∃w∈HMj,({p,w}:Finset (Fin 13))∈Mj:=fun p hp hne hpS=> by
    have hR:=(Finset.mem_filter.mp hp).2
    by_cases hpM:∃e∈Mj,p∈e
    ·obtain⟨e,heM,hp_in⟩:=hpM
     have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hMj_sub heM)).1).1).2
     have h1c:(e.erase p).card=1:=by rw[Finset.card_erase_of_mem hp_in,he2]
     obtain⟨w,hw⟩:=Finset.card_eq_one.mp h1c
     have heeq:e={p,w}:=(Finset.insert_erase hp_in).symm.trans (by rw[hw])
     obtain⟨hwQ,hwrd⟩:=hoptj.2.1 qstar hqstar p w hR hqS hqM hpS hne (heeq▸heM)
     have hwne:w≠qstar:=fun h=> hqM e heM (by rw[heeq,h];simp)
     exact⟨w,(hHM_eq w).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne,hwQ⟩,by omega⟩,e,heM,by rw[heeq];simp⟩,heeq▸heM⟩
    ·push Not at hpM;exact(hoptj.1 qstar hqstar p hR hqS hqM hpS hne hpM).elim
   refine⟨?_,hUP_blk,?_⟩
   ·by_cases hpuRP:(eP puj:Fin 13)∈RP
    ·exact hRP_le3.trans (hUP_blk hpuRP)
    ·exact hmatch_le RP (Finset.filter_subset _ _) (fun p hp hpS=> hRP_blk p hp (fun h=> hpuRP (h▸hp)) hpS)
   ·intro hHM0
    have hnoHM:∀w,w∉HMj:=fun w hm=> by rw[Finset.card_eq_zero.mp hHM0]at hm;simp at hm
    have hSjP_le2:(Sj∩P).card≤ 2:=by rcases hsym with⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩;omega;omega
    have hpu_notRP:(eP puj:Fin 13)∉RP:=fun h=> by have:=hUP_blk h;omega
    refine⟨fun q' hq'=> ?_,fun p hp=> ?_⟩
    ·by_contra hnotS
     have hR:=(Finset.mem_filter.mp hq').2;have hq'Q:=(Finset.mem_filter.mp hq').1
     have hne_pu:q'≠(eP puj:Fin 13):=(hP_ne_Q _ (eP puj).2 q' hq'Q).symm
     by_cases hq'M:∃e∈Mj,q'∈e
     ·obtain⟨e,heM,hq'_in⟩:=hq'M
      have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hMj_sub heM)).1).1).2
      have h1c:(e.erase q').card=1:=by rw[Finset.card_erase_of_mem hq'_in,he2]
      obtain⟨w,hw⟩:=Finset.card_eq_one.mp h1c
      have heeq:e={q',w}:=(Finset.insert_erase hq'_in).symm.trans (by rw[hw])
      obtain⟨hwQ,hwrd⟩:=hoptj.2.1 qstar hqstar q' w hR hqS hqM hnotS hne_pu (heeq▸heM)
      have hwne:w≠qstar:=fun h=> hqM e heM (by rw[heeq,h];simp)
      exact hnoHM w ((hHM_eq w).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne,hwQ⟩,by omega⟩,e,heM,by rw[heeq];simp⟩)
     ·push Not at hq'M;exact hoptj.1 qstar hqstar q' hR hqS hqM hnotS hne_pu hq'M
    ·by_contra hnotSP
     have hpP:=(Finset.mem_filter.mp hp).1
     have hpS:p∉Sj:=fun h=> hnotSP (Finset.mem_inter.mpr ⟨h,hpP⟩)
     obtain⟨w,hw,_⟩:=hRP_blk p hp (fun h=> hpu_notRP (h▸hp)) hpS
     exact hnoHM w hw
  have hb0:=hcol_P_bound S0 pu0 M0 H_M0 (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
  have hb1:=hcol_P_bound S1 pu1 M1 H_M1 (Or.inr ⟨rfl,rfl,rfl,rfl⟩)
  have hSP2_covQ:∀(Ej:Finset (Finset (Fin 13))) (Sj:Finset (Fin 13)),
    ((Ej=E0∧Sj=S0)∨(Ej=E1∧Sj=S1)) →
    (Sj∩P).card=2 → Q.erase qstar⊆Sj∧Ej.card=2:=by
   intro Ej Sj hsym h2
   have hEj2:Ej.card=2:=by rcases hsym with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;> omega
   have h4:4≤ (Sj∩Q).card:=by rcases hsym with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;> omega
   have hqnot:qstar∉Sj:=by rcases hsym with⟨_,rfl⟩|⟨_,rfl⟩;exact hq_notS0;exact hq_notS1
   have hsub:Sj∩Q⊆Q.erase qstar:=fun q hq=> Finset.mem_erase.mpr ⟨fun h=> hqnot (h▸(Finset.mem_inter.mp hq).1),(Finset.mem_inter.mp hq).2⟩
   have heq:Sj∩Q=Q.erase qstar:=Finset.eq_of_subset_of_card_le hsub (by rw[Finset.card_erase_of_mem hqstar,hQ5];omega)
   exact⟨fun q hq=> (Finset.mem_inter.mp (heq.symm▸hq)).1,hEj2⟩
  have hno_both_cov4:∀p∈P,p∈S0 → p∈S1 → Q.erase qstar⊆S0 → Q.erase qstar⊆S1 → False:=fun p hpP hp0 hp1 hcov0 hcov1=> by
   obtain⟨X0,hX0E0,hpX0⟩:=Finset.mem_biUnion.mp hp0
   obtain⟨X1,hX1E1,hpX1⟩:=Finset.mem_biUnion.mp hp1
   have hX01_ne:X0≠X1:=fun h=> Finset.disjoint_left.mp hE01_dj hX0E0 (h▸hX1E1)
   have hX01_djQ:Disjoint (X0∩Q) (X1∩Q):=Finset.disjoint_left.mpr fun q h1 h2=> by
    have h2s:({p,q}:Finset _)⊆X0∩X1:=fun w hw=> by simp at hw;rw[Finset.mem_inter];rcases hw with rfl|rfl;exact⟨hpX0,hpX1⟩;exact⟨(Finset.mem_inter.mp h1).1,(Finset.mem_inter.mp h2).1⟩
    have hc:=(Finset.card_le_card h2s).trans (hlin X0 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hE0_sub hX0E0)).1).1
     X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hE1_sub hX1E1)).1).1 hX01_ne)
    rw[Finset.card_pair (hP_ne_Q p hpP q (Finset.mem_inter.mp h1).2)]at hc;omega
   have hX0Q_sub:X0∩Q⊆Q.erase qstar:=fun q hq=> Finset.mem_erase.mpr ⟨fun h=> hq_notS0 (Finset.mem_biUnion.mpr ⟨X0,hX0E0,h▸(Finset.mem_inter.mp hq).1⟩),(Finset.mem_inter.mp hq).2⟩
   have hX1Q_sub:X1∩Q⊆Q.erase qstar:=fun q hq=> Finset.mem_erase.mpr ⟨fun h=> hq_notS1 (Finset.mem_biUnion.mpr ⟨X1,hX1E1,h▸(Finset.mem_inter.mp hq).1⟩),(Finset.mem_inter.mp hq).2⟩
   have hX0Q_2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hE0_sub hX0E0)).2
   have hX1Q_2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hE1_sub hX1E1)).2
   have hpart4:(X0∩Q)∪(X1∩Q)=Q.erase qstar:=Finset.eq_of_subset_of_card_le (Finset.union_subset hX0Q_sub hX1Q_sub)
    (by rw[Finset.card_union_of_disjoint hX01_djQ,Finset.card_erase_of_mem hqstar,hQ5];omega)
   obtain⟨q1,hq1⟩:=Finset.card_pos.mp (by omega:0< (X1∩Q).card)
   obtain⟨X0',hX0'E0,hq1X0'⟩:=Finset.mem_biUnion.mp (hcov0 (hX1Q_sub hq1))
   have hX0'_ne:X0'≠X0:=fun h=> Finset.disjoint_left.mp hX01_djQ (h▸Finset.mem_inter.mpr ⟨hq1X0',(Finset.mem_inter.mp hq1).2⟩) hq1
   have hX0'Q_sub:X0'∩Q⊆X1∩Q:=fun q hq=> by
    have hm:q∈(X0∩Q)∪(X1∩Q):=hpart4.symm▸Finset.mem_erase.mpr
     ⟨fun h=> hq_notS0 (Finset.mem_biUnion.mpr ⟨X0',hX0'E0,h▸(Finset.mem_inter.mp hq).1⟩),(Finset.mem_inter.mp hq).2⟩
    rcases Finset.mem_union.mp hm with h0|h1
    ·exact(Finset.disjoint_left.mp (hE0_pw X0' hX0'E0 X0 hX0E0 hX0'_ne) (Finset.mem_inter.mp hq).1 (Finset.mem_inter.mp h0).1).elim
    ·exact h1
   have hX0'Q_2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hE0_sub hX0'E0)).2
   have hX0'1_ne:X0'≠X1:=fun h=> Finset.disjoint_left.mp hE01_dj hX0'E0 (h▸hX1E1)
   have hle1:=(Finset.card_le_card (show X0'∩Q⊆X0'∩X1 from fun q hq=>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq).1,(Finset.mem_inter.mp (hX0'Q_sub hq)).1⟩)).trans
    (hlin X0' (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hE0_sub hX0'E0)).1).1
       X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hE1_sub hX1E1)).1).1 hX0'1_ne)
   omega
  have hRP_cases:RP.card=1∨RP.card=2∨RP.card=3:=by omega
  rcases hRP_cases with hRP1|hRP2|hRP3
  ·
   have hH0:H.card=0:=by omega
   have h00:H_M0.card=0:=by omega
   have h01:H_M1.card=0:=by omega
   have hRQ_eq:RQ=Q.erase qstar:=Finset.eq_of_subset_of_card_le hRQ_sub (by rw[Finset.card_erase_of_mem hqstar,hQ5];omega)
   obtain⟨p,hpRP⟩:=Finset.card_pos.mp (by omega:0< RP.card)
   exact hno_both_cov4 p (Finset.mem_filter.mp hpRP).1 (Finset.mem_inter.mp ((hb0.2.2 h00).2 hpRP)).1
    (Finset.mem_inter.mp ((hb1.2.2 h01).2 hpRP)).1 (hRQ_eq▸(hb0.2.2 h00).1) (hRQ_eq▸(hb1.2.2 h01).1)
  ·
   have hH1:H.card≤ 1:=by omega
   have hHM_le1:H_M0.card+H_M1.card≤ 1:=by omega
   have hboth0:H_M0.card=0∧H_M1.card=0:=by
    by_cases hz0:H_M0.card=0
    ·have hS0P2:(S0∩P).card=2:=by have:=Finset.card_le_card (hb0.2.2 hz0).2;omega
     have hHsub:H⊆S0:=fun q hq=> (hSP2_covQ E0 S0 (Or.inl ⟨rfl,rfl⟩) hS0P2).1 (Finset.mem_filter.mp hq).1
     have hHS0:(H.filter fun q=> q∈S0).card=H.card:=by rw[Finset.filter_true_of_mem hHsub]
     omega
    ·have hz1:H_M1.card=0:=by omega
     have hS1P2:(S1∩P).card=2:=by have:=Finset.card_le_card (hb1.2.2 hz1).2;omega
     have hHsub:H⊆S1:=fun q hq=> (hSP2_covQ E1 S1 (Or.inr ⟨rfl,rfl⟩) hS1P2).1 (Finset.mem_filter.mp hq).1
     have hHS1:(H.filter fun q=> q∈S1).card=H.card:=by rw[Finset.filter_true_of_mem hHsub]
     omega
   have hS0P2:(S0∩P).card=2:=by have:=Finset.card_le_card (hb0.2.2 hboth0.1).2;omega
   have hS1P2:(S1∩P).card=2:=by have:=Finset.card_le_card (hb1.2.2 hboth0.2).2;omega
   obtain⟨p,hpRP⟩:=Finset.card_pos.mp (by omega:0< RP.card)
   exact hno_both_cov4 p (Finset.mem_filter.mp hpRP).1 (Finset.mem_inter.mp ((hb0.2.2 hboth0.1).2 hpRP)).1
    (Finset.mem_inter.mp ((hb1.2.2 hboth0.2).2 hpRP)).1
    (hSP2_covQ E0 S0 (Or.inl ⟨rfl,rfl⟩) hS0P2).1 (hSP2_covQ E1 S1 (Or.inr ⟨rfl,rfl⟩) hS1P2).1
  ·
   have hH2:H.card≤ 2:=by omega
   have h1:=hb0.1;have h2:=hb1.1
   have hS0P2:(S0∩P).card=2:=by omega
   have hHsub:H⊆S0:=fun q hq=> (hSP2_covQ E0 S0 (Or.inl ⟨rfl,rfl⟩) hS0P2).1 (Finset.mem_filter.mp hq).1
   have hHS0:(H.filter fun q=> q∈S0).card=H.card:=by rw[Finset.filter_true_of_mem hHsub]
   omega
 let c9:↑L3s → Fin 9:=fun A=>
  if hK:A.1∈K then ⟨(Classical.choose (hK_idx A.1 hK)).1,by omega⟩
  else ⟨7+(cex ⟨A.1,Finset.mem_sdiff.mpr ⟨A.2,hK⟩⟩).1,by omega⟩
 let N9:Fin 9 → Finset (Finset (Fin 13)):=fun col=>
  if h7:col.1< 7 then N06 ⟨col.1,h7⟩
  else if col.1=7 then insert ({u,(eP pu0:Fin 13)}:Finset (Fin 13)) M0
  else insert ({u,(eP pu1:Fin 13)}:Finset (Fin 13)) M1
 have hU9_eq:Finset.univ.biUnion N9=used06∪
   (insert ({u,(eP pu0:Fin 13)}:Finset (Fin 13)) M0∪insert ({u,(eP pu1:Fin 13)}:Finset (Fin 13)) M1):=by
  ext e;simp only[Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union,used06]
  constructor
  ·rintro⟨col,hcol⟩;dsimp only[N9]at hcol
   split_ifs at hcol with h7 h7eq
   ·exact Or.inl ⟨⟨col.1,h7⟩,hcol⟩
   ·exact Or.inr (Or.inl hcol)
   ·exact Or.inr (Or.inr hcol)
  ·rintro (⟨c,hc⟩ | h7 | h8)
   ·exact⟨⟨c.1,by omega⟩,by dsimp only[N9];rw[dif_pos c.2];exact hc⟩
   ·exact⟨⟨7,by decide⟩,by dsimp only[N9];rw[dif_neg (by decide),if_pos rfl];exact h7⟩
   ·exact⟨⟨8,by decide⟩,by dsimp only[N9];rw[dif_neg (by decide),if_neg (by decide)];exact h8⟩
 set rem9:=L2s \ Finset.univ.biUnion N9
 have hrem9_sub06:rem9⊆rem06:=fun e he=> by
  have h1:=(Finset.mem_sdiff.mp he).1;have h2:=(Finset.mem_sdiff.mp he).2;rw[hU9_eq]at h2
  exact Finset.mem_sdiff.mpr ⟨h1,fun hm=> h2 (Finset.mem_union_left _ hm)⟩
 have hrem9_W:∀e,e∈rem9 → u∉e → e∈remW:=fun e he hu_not=> by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrem9_sub06 he,hu_not⟩,fun hm=> ?_⟩
  have hnotU:=(Finset.mem_sdiff.mp he).2;rw[hU9_eq]at hnotU
  exact hnotU (Finset.mem_union_right _ (by
   rcases Finset.mem_union.mp hm with h0|h1
   ·exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h0)
   ·exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h1)))
 have hremW_sub9:remW⊆rem9:=fun e he=> by
  obtain⟨h06W,hnotM⟩:=Finset.mem_sdiff.mp he
  obtain⟨h06,hu_not⟩:=Finset.mem_filter.mp h06W
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h06).1,fun hm=> ?_⟩
  rw[hU9_eq]at hm
  rcases Finset.mem_union.mp hm with hU|h78
  ·exact(Finset.mem_sdiff.mp h06).2 hU
  ·rcases Finset.mem_union.mp h78 with h7|h8
   ·rcases Finset.mem_insert.mp h7 with rfl|hM;exact hu_not (by simp);exact hnotM (Finset.mem_union_left _ hM)
   ·rcases Finset.mem_insert.mp h8 with rfl|hM;exact hu_not (by simp);exact hnotM (Finset.mem_union_right _ hM)
 have hrd9_u:(rem9.filter fun e=> u∈e).card≤ 3:=by
  have hsub:rem9.filter (fun e=> u∈e)⊆(rem06.filter fun e=> u∈e) \ {{u,(eP pu0:Fin 13)},{u,(eP pu1:Fin 13)}}:=fun e he=> by
   obtain⟨hR9,hu_in⟩:=Finset.mem_filter.mp he
   refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrem9_sub06 hR9,hu_in⟩,fun hm=> ?_⟩
   simp only[Finset.mem_insert,Finset.mem_singleton]at hm
   have hnotU:=(Finset.mem_sdiff.mp hR9).2;rw[hU9_eq]at hnotU
   exact hnotU (Finset.mem_union_right _ (by rcases hm with rfl|rfl;exact Finset.mem_union_left _ (Finset.mem_insert_self _ _);exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have h2sub:({{u,(eP pu0:Fin 13)},{u,(eP pu1:Fin 13)}}:Finset (Finset (Fin 13)))⊆rem06.filter fun e=> u∈e:=fun e he=> by
   simp at he;rcases he with rfl|rfl
   ·exact Finset.mem_filter.mpr ⟨hu_otherP_rem pu0 hpu0_1 hpu0_2,by simp⟩
   ·exact Finset.mem_filter.mpr ⟨hu_otherP_rem pu1 hpu1_1 hpu1_2,by simp⟩
  have hne:({u,(eP pu0:Fin 13)}:Finset (Fin 13))≠{u,(eP pu1:Fin 13)}:=fun h=> by
   have hm:(eP pu0:Fin 13)∈({u,(eP pu1:Fin 13)}:Finset (Fin 13)):=h▸(by simp:(eP pu0:Fin 13)∈({u,(eP pu0:Fin 13)}:Finset (Fin 13)))
   simp at hm;rcases hm with h1|h2
   ·exact hu_ne _ (Finset.mem_union_left _ (eP pu0).2) h1.symm
   ·exact hpu01 h2
  have hc:=Finset.card_le_card hsub
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr h2sub,Finset.card_pair hne,hrd06_u]at hc;exact hc
 have hrd9_P:∀v∈P,(rem9.filter fun e=> v∈e).card≤ 3:=fun v hvP=>
  (Finset.card_le_card (Finset.filter_subset_filter _ hrem9_sub06)).trans ((hrd06_P v hvP).trans (by omega))
 have hrd9_Q_eq:∀q∈Q,(rem9.filter fun e=> q∈e).card=rd q:=fun q hq=> by
  congr 1;ext e;simp only[Finset.mem_filter];constructor
  ·rintro⟨he9,hq_in⟩
   have hu_not:u∉e:=fun hu_in=> by
    have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hrem9_sub06 he9)).1).2
    have heeq:e={u,q}:=(Finset.eq_of_subset_of_card_le (fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hu_in;exact hq_in)
     (by rw[Finset.card_pair (hu_ne q (Finset.mem_union_right _ hq)),he2])).symm
    exact(Finset.mem_sdiff.mp (hrem9_sub06 he9)).2 (heeq▸hu_Q_used q hq)
   exact⟨hrem9_W e he9 hu_not,hq_in⟩
  ·rintro⟨heW,hq_in⟩;exact⟨hremW_sub9 heW,hq_in⟩
 refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize 9 c9 N9 ?_ ?_ ?_ ?_ ?_
 ·
  intro A1 A2 hne hm heq;dsimp only[c9]at heq
  split_ifs at heq with h1 h2 h2'
  ·have hceq:Classical.choose (hK_idx A1.1 h1)=Classical.choose (hK_idx A2.1 h2):=Fin.ext (by simpa using congrArg Fin.val heq)
   exact hne (Subtype.ext ((Classical.choose_spec (hK_idx A1.1 h1)).symm.trans (hceq▸Classical.choose_spec (hK_idx A2.1 h2))))
  ·have:=congrArg Fin.val heq;simp at this;have:=(Classical.choose (hK_idx A1.1 h1)).2;omega
  ·have:=congrArg Fin.val heq;simp at this;have:=(Classical.choose (hK_idx A2.1 h2')).2;omega
  ·have hceq:cex ⟨A1.1,Finset.mem_sdiff.mpr ⟨A1.2,h1⟩⟩=cex ⟨A2.1,Finset.mem_sdiff.mpr ⟨A2.2,h2'⟩⟩:=
    Fin.ext (by have:=congrArg Fin.val heq;dsimp at this;omega)
   exact hcex ⟨A1.1,Finset.mem_sdiff.mpr ⟨A1.2,h1⟩⟩ ⟨A2.1,Finset.mem_sdiff.mpr ⟨A2.2,h2'⟩⟩
    (fun h=> hne (Subtype.ext (Subtype.mk.inj h))) hm hceq
 ·
  intro col e1 h1 e2 h2 hne;dsimp only[N9]at h1 h2
  split_ifs at h1 h2 with h7 h7eq
  ·exact hN06_match ⟨col.1,h7⟩ e1 h1 e2 h2 hne
  ·rcases Finset.mem_insert.mp h1 with rfl | h1M<;> rcases Finset.mem_insert.mp h2 with rfl|h2M
   ·exact(hne rfl).elim
   ·exact Finset.disjoint_left.mpr fun w hw1 hw2=> by
     simp at hw1;rcases hw1 with rfl|rfl
     ·exact(Finset.mem_filter.mp (hM0_sub h2M)).2 hw2
     ·exact Finset.disjoint_left.mp (hM0_djS e2 h2M) hw2 (Finset.mem_insert_self _ _)
   ·exact(Finset.disjoint_left.mpr fun w hw1 hw2=> by
     simp at hw1;rcases hw1 with rfl|rfl
     ·exact(Finset.mem_filter.mp (hM0_sub h1M)).2 hw2
     ·exact Finset.disjoint_left.mp (hM0_djS e1 h1M) hw2 (Finset.mem_insert_self _ _)).symm
   ·exact hM0_m e1 h1M e2 h2M hne
  ·rcases Finset.mem_insert.mp h1 with rfl | h1M<;> rcases Finset.mem_insert.mp h2 with rfl|h2M
   ·exact(hne rfl).elim
   ·exact Finset.disjoint_left.mpr fun w hw1 hw2=> by
     simp at hw1;rcases hw1 with rfl|rfl
     ·exact(Finset.mem_filter.mp (hM1_sub h2M)).2 hw2
     ·exact Finset.disjoint_left.mp (hM1_djS e2 h2M) hw2 (Finset.mem_insert_self _ _)
   ·exact(Finset.disjoint_left.mpr fun w hw1 hw2=> by
     simp at hw1;rcases hw1 with rfl|rfl
     ·exact(Finset.mem_filter.mp (hM1_sub h1M)).2 hw2
     ·exact Finset.disjoint_left.mp (hM1_djS e1 h1M) hw2 (Finset.mem_insert_self _ _)).symm
   ·exact hM1_m e1 h1M e2 h2M hne
 ·
  intro A e he
  by_cases hK:A.1∈K
  ·dsimp only[c9,N9]at he;rw[dif_pos hK]at he;dsimp only at he;rw[dif_pos (Classical.choose (hK_idx A.1 hK)).2]at he
   exact(hN06_disjB _ e he).symm |> fun hd=> by rwa[Classical.choose_spec (hK_idx A.1 hK)]at hd
  ·dsimp only[c9,N9]at he;rw[dif_neg hK]at he;dsimp only at he;rw[dif_neg (by omega)]at he
   have hval:(cex ⟨A.1,Finset.mem_sdiff.mpr ⟨A.2,hK⟩⟩).1=0∨(cex ⟨A.1,Finset.mem_sdiff.mpr ⟨A.2,hK⟩⟩).1=1:=by omega
   rcases hval with h0|h1
   ·have hc:cex ⟨A.1,Finset.mem_sdiff.mpr ⟨A.2,hK⟩⟩=0:=Fin.ext h0
    rw[if_pos (by omega)]at he
    have hAE0:A.1∈E0:=Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨A.2,hK⟩,Finset.mem_sdiff.mpr ⟨A.2,hK⟩,hc⟩
    rcases Finset.mem_insert.mp he with rfl|heM
    ·exact Finset.disjoint_right.mpr fun w hw hwA=> by
      simp at hw;rcases hw with rfl|rfl
      ·exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1,A.2,hwA⟩)
      ·exact hpu0_S0 (Finset.mem_biUnion.mpr ⟨A.1,hAE0,hwA⟩)
    ·exact((hM0_djS e heM).mono_right (show A.1⊆insert (eP pu0:Fin 13) S0 from
      fun w hw=> Finset.mem_insert_of_mem (show w∈E0.biUnion id from Finset.mem_biUnion.mpr ⟨A.1,hAE0,hw⟩))).symm
   ·have hc:cex ⟨A.1,Finset.mem_sdiff.mpr ⟨A.2,hK⟩⟩=1:=Fin.ext h1
    rw[if_neg (by omega)]at he
    have hAE1:A.1∈E1:=Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨A.2,hK⟩,Finset.mem_sdiff.mpr ⟨A.2,hK⟩,hc⟩
    rcases Finset.mem_insert.mp he with rfl|heM
    ·exact Finset.disjoint_right.mpr fun w hw hwA=> by
      simp at hw;rcases hw with rfl|rfl
      ·exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1,A.2,hwA⟩)
      ·exact hpu1_S1 (Finset.mem_biUnion.mpr ⟨A.1,hAE1,hwA⟩)
    ·exact((hM1_djS e heM).mono_right (show A.1⊆insert (eP pu1:Fin 13) S1 from
      fun w hw=> Finset.mem_insert_of_mem (show w∈E1.biUnion id from Finset.mem_biUnion.mpr ⟨A.1,hAE1,hw⟩))).symm
 ·
  intro v;rw[card_sdiff_filter_eq];change 9+(rem9.filter fun e=> v∈e).card≤ 13
  rcases hW_all v with rfl|hvP|hvQ
  ·omega
  ·have:=hrd9_P v hvP;omega
  ·rw[hrd9_Q_eq v hvQ];have:=hrd_Q_le4 v hvQ;omega
 ·
  intro T hTsub hTne
  by_contra hdeg_all2;push Not at hdeg_all2
  have hT_Q:T⊆Q:=fun v hvT=> by
   have hv13:=(Finset.mem_filter.mp (hTsub hvT)).2
   rw[card_sdiff_filter_eq]at hv13
   change 9+(rem9.filter fun e'=> v∈e').card=13 at hv13
   rcases hW_all v with rfl|hvP|hvQ;omega;have:=hrd9_P v hvP;omega;exact hvQ
  have hT_rd4:∀v∈T,rd v=4:=fun v hvT=> by
   have hv13:=(Finset.mem_filter.mp (hTsub hvT)).2
   rw[card_sdiff_filter_eq]at hv13
   change 9+(rem9.filter fun e'=> v∈e').card=13 at hv13
   rw[hrd9_Q_eq v (hT_Q hvT)]at hv13;omega
  have hT_dh1:∀v∈T,dQ v+hQ v≤ 1:=fun v hvT=> by
   have:=hrd_add_hQ v (hT_Q hvT);have:=hT_rd4 v hvT;omega
  let fcol (v:Fin 13):Fin 2:=if v∉S0∧∀e∈M0,v∉e then 0 else 1
  have hfcol_free:∀v∈T,(fcol v=0 → v∉S0∧∀e∈M0,v∉e)∧(fcol v=1 → v∉S1∧∀e∈M1,v∉e):=fun v hvT=> by
   have hdh:=hT_dh1 v hvT
   refine⟨fun h0=> by dsimp only[fcol]at h0;split_ifs at h0 with h;exact h;simp at h0,
    fun h1=> by
     dsimp only[fcol]at h1;split_ifs at h1 with h;simp at h1
     push Not at h
     by_cases h0S:v∈S0
     ·refine⟨by dsimp only[dQ]at hdh;rw[if_pos h0S]at hdh;split_ifs at hdh<;> omega,
       fun e he hm=> by
        have hm1:∃e∈M1,v∈e:=⟨e,he,hm⟩
        dsimp only[dQ,hQ]at hdh;rw[if_pos h0S,if_pos hm1]at hdh;omega⟩
     ·obtain⟨e0,he0,hv0⟩:=h h0S
      have hm0:∃e∈M0,v∈e:=⟨e0,he0,hv0⟩
      refine⟨by dsimp only[dQ,hQ]at hdh;rw[if_pos hm0]at hdh;split_ifs at hdh<;> omega,
       fun e he hm=> by
        have hm1:∃e∈M1,v∈e:=⟨e,he,hm⟩
        dsimp only[hQ]at hdh;rw[if_pos hm0,if_pos hm1]at hdh;omega⟩⟩
  set ET:=rem9.filter fun e=> e⊆T
  have hET_subW:ET⊆remW:=fun e he=> by
   obtain⟨he9,heT⟩:=Finset.mem_filter.mp he
   exact hrem9_W e he9 (fun hu_in=> hu_ne u (Finset.mem_union_right _ (hT_Q (heT hu_in))) rfl)
  have hET_proper:∀e∈ET,∀x∈e,∀y∈e,x≠y → fcol x≠fcol y:=fun e he x hx y hy hxy hceq=> by
   have heW:=hET_subW he
   have hxT:=(Finset.mem_filter.mp he).2 hx;have hyT:=(Finset.mem_filter.mp he).2 hy
   have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp heW).1).1).1).2
   have heeq:e={x,y}:=(Finset.eq_of_subset_of_card_le (fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hx;exact hy)
    (by rw[Finset.card_pair hxy,he2])).symm
   generalize hcx:fcol x=cx
   fin_cases cx
   ·have hfx:=(hfcol_free x hxT).1 hcx
    have hfy:=(hfcol_free y hyT).1 (hceq.symm.trans hcx)
    exact hopt0.1 x (hT_Q hxT) y (heeq▸heW) hfx.1 hfx.2 hfy.1 (hP_ne_Q _ (eP pu0).2 y (hT_Q hyT)).symm hfy.2
   ·have hfx:=(hfcol_free x hxT).2 hcx
    have hfy:=(hfcol_free y hyT).2 (hceq.symm.trans hcx)
    exact hopt1.1 x (hT_Q hxT) y (heeq▸heW) hfx.1 hfx.2 hfy.1 (hP_ne_Q _ (eP pu1).2 y (hT_Q hyT)).symm hfy.2
  obtain⟨qa,qb,qc,qd,haT,hbT,hcT,hdT,hac,hbd,hca,hcc,hcb,hcd,habE,hbcE,hcdE,hdaE⟩:=
   exists_c4_of_bipartite_2core ET T ((Finset.card_le_card hT_Q).trans (by omega)) hTne fcol hET_proper
    (fun e he=> (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).2)
    (fun x hx=> by
     have h1:=hdeg_all2 x hx
     change 1< (rem9.filter fun e=> x∈e∧e⊆T).card at h1
     have heq:ET.filter (fun e=> x∈e∧e⊆T)=rem9.filter (fun e=> x∈e∧e⊆T):=by
      ext e;simp only[ET,Finset.mem_filter];tauto
     rw[heq];omega)
  have hfa:=(hfcol_free qa haT).1 hca;have hfc:=(hfcol_free qc hcT).1 hcc
  have hfb:=(hfcol_free qb hbT).2 hcb;have hfd:=(hfcol_free qd hdT).2 hcd
  have haQ:=hT_Q haT;have hbQ:=hT_Q hbT;have hcQ:=hT_Q hcT;have hdQ:=hT_Q hdT
  have hab:qa≠qb:=fun h=> by rw[h,hcb]at hca;simp at hca
  have had:qa≠qd:=fun h=> by rw[h,hcd]at hca;simp at hca
  have hcb_ne:qc≠qb:=fun h=> by rw[h,hcb]at hcc;simp at hcc
  have hcd_ne:qc≠qd:=fun h=> by rw[h,hcd]at hcc;simp at hcc
  have h4sub:({qa,qb,qc,qd}:Finset (Fin 13))⊆Q:=fun w hw=> by simp at hw;rcases hw with rfl|rfl|rfl|rfl<;> assumption
  have h4c:({qa,qb,qc,qd}:Finset (Fin 13)).card=4:=by
   rw[Finset.card_insert_of_notMem (by simp[hab,hac,had]),Finset.card_insert_of_notMem (by simp[hcb_ne.symm,hbd]),Finset.card_pair hcd_ne]
  have hrem1:(Q \ {qa,qb,qc,qd}).card=1:=by rw[Finset.card_sdiff,Finset.inter_eq_left.mpr h4sub,hQ5,h4c]
  obtain⟨qe,hqeeq⟩:=Finset.card_eq_one.mp hrem1
  have hqeQ:qe∈Q:=(Finset.mem_sdiff.mp (hqeeq▸Finset.mem_singleton_self qe)).1
  have hQeq5:Q={qa,qb,qc,qd,qe}:=by
   ext w;constructor
   ·intro hw;by_cases h4:w∈({qa,qb,qc,qd}:Finset _)
    ·simp at h4 ⊢;tauto
    ·have:w∈Q \ {qa,qb,qc,qd}:=Finset.mem_sdiff.mpr ⟨hw,h4⟩
     rw[hqeeq,Finset.mem_singleton]at this;simp[this]
   ·intro hw;simp at hw;rcases hw with rfl|rfl|rfl|rfl|rfl<;> assumption
  have hS0Q_sub:S0∩Q⊆{qb,qd,qe}:=fun w hw=> by
   have hwQ:=(Finset.mem_inter.mp hw).2;have hwS:=(Finset.mem_inter.mp hw).1
   rw[hQeq5]at hwQ;simp at hwQ;rcases hwQ with rfl|rfl|rfl|rfl|rfl
   ·exact(hfa.1 hwS).elim
   ·simp
   ·exact(hfc.1 hwS).elim
   ·simp
   ·simp
  have hS1Q_sub:S1∩Q⊆{qa,qc,qe}:=fun w hw=> by
   have hwQ:=(Finset.mem_inter.mp hw).2;have hwS:=(Finset.mem_inter.mp hw).1
   rw[hQeq5]at hwQ;simp at hwQ;rcases hwQ with rfl|rfl|rfl|rfl|rfl
   ·simp
   ·exact(hfb.1 hwS).elim
   ·simp
   ·exact(hfd.1 hwS).elim
   ·simp
  have hE0_1:E0.card=1:=by
   have hc3:(S0∩Q).card≤ 3:=
    (Finset.card_le_card hS0Q_sub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _))
   omega
  have hE1_1:E1.card=1:=by
   have hc3:(S1∩Q).card≤ 3:=
    (Finset.card_le_card hS1Q_sub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _))
   omega
  obtain⟨B0,hE0eq⟩:=Finset.card_eq_one.mp hE0_1
  obtain⟨B1,hE1eq⟩:=Finset.card_eq_one.mp hE1_1
  have hS0_eq:S0=B0:=by simp[S0,hE0eq]
  have hS1_eq:S1=B1:=by simp[S1,hE1eq]
  have hB0_ex:B0∈extra:=hE0_sub (hE0eq▸Finset.mem_singleton_self B0)
  have hB1_ex:B1∈extra:=hE1_sub (hE1eq▸Finset.mem_singleton_self B1)
  have hqb_B0:qb∈B0:=by
   by_contra hnot
   have hsub2:B0∩Q⊆{qd,qe}:=fun w hw=> by
    have hm:=hS0Q_sub (hS0_eq.symm▸hw);simp at hm;rcases hm with rfl|rfl|rfl;exact(hnot (Finset.mem_inter.mp hw).1).elim;simp;simp
   have h2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hB0_ex).2
   have hde_ne:qd≠qe:=fun h=> (Finset.mem_sdiff.mp (hqeeq▸Finset.mem_singleton_self qe)).2 (by rw[← h];simp)
   have heq2:B0∩Q={qd,qe}:=Finset.eq_of_subset_of_card_le hsub2 (by rw[Finset.card_pair hde_ne];omega)
   have hqd0:qd∈S0:=hS0_eq.symm▸(Finset.mem_inter.mp (by rw[heq2];simp:qd∈B0∩Q)).1
   have hqe0:qe∈S0:=hS0_eq.symm▸(Finset.mem_inter.mp (by rw[heq2];simp:qe∈B0∩Q)).1
   have hqb_M0:∃e∈M0,qb∈e:=by
    by_contra hno;push Not at hno
    exact hopt0.1 qa haQ qb (hET_subW habE) hfa.1 hfa.2 (hS0_eq.symm▸hnot) (hP_ne_Q _ (eP pu0).2 qb hbQ).symm hno
   obtain⟨e,heM,hqb_in⟩:=hqb_M0
   have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM0_sub heM)).1).1).2
   obtain⟨w,hw⟩:=Finset.card_eq_one.mp (by rw[Finset.card_erase_of_mem hqb_in,he2]:(e.erase qb).card=1)
   have heeq:e={qb,w}:=(Finset.insert_erase hqb_in).symm.trans (by rw[hw])
   obtain⟨hwQ,_⟩:=hopt0.2.1 qa haQ qb w (hET_subW habE) hfa.1 hfa.2 (hS0_eq.symm▸hnot) (hP_ne_Q _ (eP pu0).2 qb hbQ).symm (heeq▸heM)
   rw[hQeq5]at hwQ;simp at hwQ
   rcases hwQ with hwQ|hwQ|hwQ|hwQ|hwQ<;> rw[hwQ]at hw heeq
   ·exact hfa.2 e heM (by rw[heeq];simp)
   ·exact Finset.ne_of_mem_erase (hw▸Finset.mem_singleton_self qb) rfl
   ·exact hfc.2 e heM (by rw[heeq];simp)
   ·exact hQ_disj_M0 qd hqd0 ⟨e,heM,by rw[heeq];simp⟩
   ·exact hQ_disj_M0 qe hqe0 ⟨e,heM,by rw[heeq];simp⟩
  have hqd_B0:qd∈B0:=by
   by_contra hnot
   have hsub2:B0∩Q⊆{qb,qe}:=fun w hw=> by
    have hm:=hS0Q_sub (hS0_eq.symm▸hw);simp at hm;rcases hm with rfl|rfl|rfl;simp;exact(hnot (Finset.mem_inter.mp hw).1).elim;simp
   have h2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hB0_ex).2
   have hbe_ne:qb≠qe:=fun h=> (Finset.mem_sdiff.mp (hqeeq▸Finset.mem_singleton_self qe)).2 (by rw[← h];simp)
   have heq2:B0∩Q={qb,qe}:=Finset.eq_of_subset_of_card_le hsub2 (by rw[Finset.card_pair hbe_ne];omega)
   have hqb0:qb∈S0:=hS0_eq.symm▸(Finset.mem_inter.mp (by rw[heq2];simp:qb∈B0∩Q)).1
   have hqe0:qe∈S0:=hS0_eq.symm▸(Finset.mem_inter.mp (by rw[heq2];simp:qe∈B0∩Q)).1
   have hqd_M0:∃e∈M0,qd∈e:=by
    by_contra hno;push Not at hno
    exact hopt0.1 qa haQ qd (Finset.pair_comm qd qa▸hET_subW hdaE) hfa.1 hfa.2 (hS0_eq.symm▸hnot) (hP_ne_Q _ (eP pu0).2 qd hdQ).symm hno
   obtain⟨e,heM,hqd_in⟩:=hqd_M0
   have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM0_sub heM)).1).1).2
   obtain⟨w,hw⟩:=Finset.card_eq_one.mp (by rw[Finset.card_erase_of_mem hqd_in,he2]:(e.erase qd).card=1)
   have heeq:e={qd,w}:=(Finset.insert_erase hqd_in).symm.trans (by rw[hw])
   obtain⟨hwQ,_⟩:=hopt0.2.1 qa haQ qd w (Finset.pair_comm qd qa▸hET_subW hdaE) hfa.1 hfa.2 (hS0_eq.symm▸hnot) (hP_ne_Q _ (eP pu0).2 qd hdQ).symm (heeq▸heM)
   rw[hQeq5]at hwQ;simp at hwQ
   rcases hwQ with hwQ|hwQ|hwQ|hwQ|hwQ<;> rw[hwQ]at hw heeq
   ·exact hfa.2 e heM (by rw[heeq];simp)
   ·exact hQ_disj_M0 qb hqb0 ⟨e,heM,by rw[heeq];simp⟩
   ·exact hfc.2 e heM (by rw[heeq];simp)
   ·exact Finset.ne_of_mem_erase (hw▸Finset.mem_singleton_self qd) rfl
   ·exact hQ_disj_M0 qe hqe0 ⟨e,heM,by rw[heeq];simp⟩
  have hqa_B1:qa∈B1:=by
   by_contra hnot
   have hsub2:B1∩Q⊆{qc,qe}:=fun w hw=> by
    have hm:=hS1Q_sub (hS1_eq.symm▸hw);simp at hm;rcases hm with rfl|rfl|rfl;exact(hnot (Finset.mem_inter.mp hw).1).elim;simp;simp
   have h2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hB1_ex).2
   have hce_ne:qc≠qe:=fun h=> (Finset.mem_sdiff.mp (hqeeq▸Finset.mem_singleton_self qe)).2 (by rw[← h];simp)
   have heq2:B1∩Q={qc,qe}:=Finset.eq_of_subset_of_card_le hsub2 (by rw[Finset.card_pair hce_ne];omega)
   have hqc1:qc∈S1:=hS1_eq.symm▸(Finset.mem_inter.mp (by rw[heq2];simp:qc∈B1∩Q)).1
   have hqe1:qe∈S1:=hS1_eq.symm▸(Finset.mem_inter.mp (by rw[heq2];simp:qe∈B1∩Q)).1
   have hqa_M1:∃e∈M1,qa∈e:=by
    by_contra hno;push Not at hno
    exact hopt1.1 qb hbQ qa (Finset.pair_comm qa qb▸hET_subW habE) hfb.1 hfb.2 (hS1_eq.symm▸hnot) (hP_ne_Q _ (eP pu1).2 qa haQ).symm hno
   obtain⟨e,heM,hqa_in⟩:=hqa_M1
   have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM1_sub heM)).1).1).2
   obtain⟨w,hw⟩:=Finset.card_eq_one.mp (by rw[Finset.card_erase_of_mem hqa_in,he2]:(e.erase qa).card=1)
   have heeq:e={qa,w}:=(Finset.insert_erase hqa_in).symm.trans (by rw[hw])
   obtain⟨hwQ,_⟩:=hopt1.2.1 qb hbQ qa w (Finset.pair_comm qa qb▸hET_subW habE) hfb.1 hfb.2 (hS1_eq.symm▸hnot) (hP_ne_Q _ (eP pu1).2 qa haQ).symm (heeq▸heM)
   rw[hQeq5]at hwQ;simp at hwQ
   rcases hwQ with hwQ|hwQ|hwQ|hwQ|hwQ<;> rw[hwQ]at hw heeq
   ·exact Finset.ne_of_mem_erase (hw▸Finset.mem_singleton_self qa) rfl
   ·exact hfb.2 e heM (by rw[heeq];simp)
   ·exact hQ_disj_M1 qc hqc1 ⟨e,heM,by rw[heeq];simp⟩
   ·exact hfd.2 e heM (by rw[heeq];simp)
   ·exact hQ_disj_M1 qe hqe1 ⟨e,heM,by rw[heeq];simp⟩
  have hqc_B1:qc∈B1:=by
   by_contra hnot
   have hsub2:B1∩Q⊆{qa,qe}:=fun w hw=> by
    have hm:=hS1Q_sub (hS1_eq.symm▸hw);simp at hm;rcases hm with rfl|rfl|rfl;simp;exact(hnot (Finset.mem_inter.mp hw).1).elim;simp
   have h2:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hB1_ex).2
   have hae_ne:qa≠qe:=fun h=> (Finset.mem_sdiff.mp (hqeeq▸Finset.mem_singleton_self qe)).2 (by rw[← h];simp)
   have heq2:B1∩Q={qa,qe}:=Finset.eq_of_subset_of_card_le hsub2 (by rw[Finset.card_pair hae_ne];omega)
   have hqa1:qa∈S1:=hS1_eq.symm▸(Finset.mem_inter.mp (by rw[heq2];simp:qa∈B1∩Q)).1
   have hqe1:qe∈S1:=hS1_eq.symm▸(Finset.mem_inter.mp (by rw[heq2];simp:qe∈B1∩Q)).1
   have hqc_M1:∃e∈M1,qc∈e:=by
    by_contra hno;push Not at hno
    exact hopt1.1 qb hbQ qc (hET_subW hbcE) hfb.1 hfb.2 (hS1_eq.symm▸hnot) (hP_ne_Q _ (eP pu1).2 qc hcQ).symm hno
   obtain⟨e,heM,hqc_in⟩:=hqc_M1
   have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM1_sub heM)).1).1).2
   obtain⟨w,hw⟩:=Finset.card_eq_one.mp (by rw[Finset.card_erase_of_mem hqc_in,he2]:(e.erase qc).card=1)
   have heeq:e={qc,w}:=(Finset.insert_erase hqc_in).symm.trans (by rw[hw])
   obtain⟨hwQ,_⟩:=hopt1.2.1 qb hbQ qc w (hET_subW hbcE) hfb.1 hfb.2 (hS1_eq.symm▸hnot) (hP_ne_Q _ (eP pu1).2 qc hcQ).symm (heeq▸heM)
   rw[hQeq5]at hwQ;simp at hwQ
   rcases hwQ with hwQ|hwQ|hwQ|hwQ|hwQ<;> rw[hwQ]at hw heeq
   ·exact hQ_disj_M1 qa hqa1 ⟨e,heM,by rw[heeq];simp⟩
   ·exact hfb.2 e heM (by rw[heeq];simp)
   ·exact Finset.ne_of_mem_erase (hw▸Finset.mem_singleton_self qc) rfl
   ·exact hfd.2 e heM (by rw[heeq];simp)
   ·exact hQ_disj_M1 qe hqe1 ⟨e,heM,by rw[heeq];simp⟩
  have hq0_not4:∀q∈({qa,qb,qc,qd}:Finset (Fin 13)),q≠(qOrd 0:Fin 13):=fun q hq heq=> by
   have hne01:(qOrd 0:Fin 13)≠(qOrd i1.succ:Fin 13):=fun h=> Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h)).symm
   have hne02:(qOrd 0:Fin 13)≠(qOrd i2.succ:Fin 13):=fun h=> Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h)).symm
   have hne12:(qOrd i1.succ:Fin 13)≠(qOrd i2.succ:Fin 13):=fun h=> hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
   have hkill_q0:∀(q1 q2 q3:Fin 13) (Bj:Finset (Fin 13)),Bj∈extra → q=q1 → q1∈Bj →
     ({q1,q2}:Finset (Fin 13))∈rem06 → ({q1,q3}:Finset (Fin 13))∈rem06 →
     q2≠q3 → q2∈Q → q3∈Q → Bj∩Q⊆Q \ {q2,q3} → False:=
    fun q1 q2 q3 Bj hBj hqq1 hq1B h12R h13R h23 hq2Q hq3Q hBj_sub=> by
     have heq1:q1=(qOrd 0:Fin 13):=hqq1.symm.trans heq
     rw[← heq1]at hmiss1 hmiss2 havoid0
     have hq2_not:q2∉({q1,(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}:Finset (Fin 13)):=fun hm=> by
      simp at hm;rcases hm with rfl|rfl|rfl
      ·have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp h12R).1).2;rw[Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
      ·exact hmiss1 h12R
      ·exact hmiss2 h12R
     have hq3_not:q3∉({q1,(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}:Finset (Fin 13)):=fun hm=> by
      simp at hm;rcases hm with rfl|rfl|rfl
      ·have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp h13R).1).2;rw[Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
      ·exact hmiss1 h13R
      ·exact hmiss2 h13R
     have hsub3:({q1,(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}:Finset (Fin 13))⊆Q \ {q2,q3}:=fun w hw=> by
      refine Finset.mem_sdiff.mpr ⟨by simp at hw;rcases hw with rfl|rfl|rfl;exact heq1▸(qOrd 0).2;exact(qOrd i1.succ).2;exact(qOrd i2.succ).2,
       fun hm=> by simp at hm;rcases hm with rfl|rfl;exact hq2_not hw;exact hq3_not hw⟩
     have h3eq:Q \ {q2,q3}={q1,(qOrd i1.succ:Fin 13),(qOrd i2.succ:Fin 13)}:=
      (Finset.eq_of_subset_of_card_le hsub3 (by
       rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (fun w hw=> by simp at hw;rcases hw with rfl|rfl;exact hq2Q;exact hq3Q),
        Finset.card_pair h23,hQ5,Finset.card_insert_of_notMem (by rw[heq1];simp[hne01,hne02]),Finset.card_pair hne12])).symm
     exact havoid0 Bj hBj hq1B (h3eq▸hBj_sub)
   simp at hq;rcases hq with hq|hq|hq|hq
   ·exact hkill_q0 qa qb qd B1 hB1_ex hq hqa_B1 (hrem9_sub06 (Finset.mem_filter.mp habE).1)
     (Finset.pair_comm qd qa▸hrem9_sub06 (Finset.mem_filter.mp hdaE).1) hbd hbQ hdQ
     (fun w hw=> Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2,fun hm=> by simp at hm;rcases hm with rfl|rfl;exact hfb.1 (hS1_eq▸(Finset.mem_inter.mp hw).1);exact hfd.1 (hS1_eq▸(Finset.mem_inter.mp hw).1)⟩)
   ·exact hkill_q0 qb qa qc B0 hB0_ex hq hqb_B0 (Finset.pair_comm qa qb▸hrem9_sub06 (Finset.mem_filter.mp habE).1)
     (hrem9_sub06 (Finset.mem_filter.mp hbcE).1) hac haQ hcQ
     (fun w hw=> Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2,fun hm=> by simp at hm;rcases hm with rfl|rfl;exact hfa.1 (hS0_eq▸(Finset.mem_inter.mp hw).1);exact hfc.1 (hS0_eq▸(Finset.mem_inter.mp hw).1)⟩)
   ·exact hkill_q0 qc qb qd B1 hB1_ex hq hqc_B1 (Finset.pair_comm qb qc▸hrem9_sub06 (Finset.mem_filter.mp hbcE).1)
     (hrem9_sub06 (Finset.mem_filter.mp hcdE).1) hbd hbQ hdQ
     (fun w hw=> Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2,fun hm=> by simp at hm;rcases hm with rfl|rfl;exact hfb.1 (hS1_eq▸(Finset.mem_inter.mp hw).1);exact hfd.1 (hS1_eq▸(Finset.mem_inter.mp hw).1)⟩)
   ·exact hkill_q0 qd qa qc B0 hB0_ex hq hqd_B0 (hrem9_sub06 (Finset.mem_filter.mp hdaE).1)
     (Finset.pair_comm qc qd▸hrem9_sub06 (Finset.mem_filter.mp hcdE).1) hac haQ hcQ
     (fun w hw=> Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2,fun hm=> by simp at hm;rcases hm with rfl|rfl;exact hfa.1 (hS0_eq▸(Finset.mem_inter.mp hw).1);exact hfc.1 (hS0_eq▸(Finset.mem_inter.mp hw).1)⟩)
  have hqe_q0:qe=(qOrd 0:Fin 13):=by
   have hm:(qOrd 0:Fin 13)∈({qa,qb,qc,qd,qe}:Finset (Fin 13)):=(Finset.ext_iff.mp hQeq5 _).mp (qOrd 0).2
   simp at hm
   rcases hm with h|h|h|h|h
   ·exact(hq0_not4 qa (by simp) h.symm).elim
   ·exact(hq0_not4 qb (by simp) h.symm).elim
   ·exact(hq0_not4 qc (by simp) h.symm).elim
   ·exact(hq0_not4 qd (by simp) h.symm).elim
   ·exact h.symm
  have hqi1_in4:(qOrd i1.succ:Fin 13)∈({qa,qb,qc,qd}:Finset (Fin 13)):=by
   have hm:(qOrd i1.succ:Fin 13)∈({qa,qb,qc,qd,qe}:Finset (Fin 13)):=(Finset.ext_iff.mp hQeq5 _).mp (qOrd i1.succ).2
   simp at hm
   rcases hm with h|h|h|h|h
   ·simp[h]
   ·simp[h]
   ·simp[h]
   ·simp[h]
   ·exact(Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext (h.trans hqe_q0)))).elim
  have hfinal_kill:∀(q_hit q_opp:Fin 13) (B_free B_in:Finset (Fin 13)) (puj:Fin 7) (Mj:Finset (Finset (Fin 13))),
    q_hit=(qOrd i1.succ:Fin 13) →
    q_hit∈T → q_hit∈B_in → q_opp∈B_in → q_opp≠q_hit → q_opp∈Q → q_opp∈({qa,qb,qc,qd}:Finset (Fin 13)) →
    ((B_free=B0∧B_in=B1∧puj=pu0∧Mj=M0)∨(B_free=B1∧B_in=B0∧puj=pu1∧Mj=M1)) →
    (∀q∈({qa,qb,qc,qd}:Finset (Fin 13)),∀e∈Mj,q∉e) →
    q_hit∉B_free → False:=by
   intro q_hit q_opp B_free B_in puj Mj hqeq hqT hqBin hqoppBin hqopp_ne hqoppQ hqopp4 hsym h4notM hqnotBf
   have hqQ:=hT_Q hqT
   have hqrd4:=hT_rd4 q_hit hqT
   have hBin_L3:B_in∈L3s:=(Finset.mem_sdiff.mp (by rcases hsym with⟨_,rfl,_,_⟩|⟨_,rfl,_,_⟩;exact hB1_ex;exact hB0_ex)).1
   have hQnbr_le2:(Q.filter fun q'=> ({q_hit,q'}:Finset (Fin 13))∈remW).card≤ 2:=by
    have hsub:(Q.filter fun q'=> ({q_hit,q'}:Finset (Fin 13))∈remW)⊆Q \ {q_hit,qe,q_opp}:=fun q' hq'=> by
     obtain⟨hq'Q,hR⟩:=Finset.mem_filter.mp hq'
     refine Finset.mem_sdiff.mpr ⟨hq'Q,fun hm=> ?_⟩
     simp only[Finset.mem_insert,Finset.mem_singleton]at hm
     rcases hm with hm|hm|hm<;> rw[hm]at hR
     ·have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).1).1).2
      rw[Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
     ·have hR06:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).1
      rw[hqeq,hqe_q0,Finset.pair_comm]at hR06;exact hmiss1 hR06
     ·exact(mem_L2_iff L hsize hlin hcov hqopp_ne.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).1).1 B_in hBin_L3 ⟨hqBin,hqoppBin⟩
    have hqe_ne1:qe≠q_hit:=fun h=> Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext (hqeq.symm.trans (h.symm.trans hqe_q0))))
    have hqe_ne2:qe≠q_opp:=fun h=> (Finset.mem_sdiff.mp (hqeeq▸Finset.mem_singleton_self qe)).2 (h▸hqopp4)
    have h3sub:({q_hit,qe,q_opp}:Finset _)⊆Q:=fun w hw=> by simp at hw;rcases hw with rfl|rfl|rfl<;> assumption
    have hc:=Finset.card_le_card hsub
    rw[Finset.card_sdiff,Finset.inter_eq_left.mpr h3sub,Finset.card_insert_of_notMem (by simp[hqe_ne1.symm,hqopp_ne.symm]),Finset.card_pair hqe_ne2,hQ5]at hc
    exact hc
   set RPhit:=P.filter fun p=> ({q_hit,p}:Finset (Fin 13))∈remW
   have hRPhit_ge2:2≤ RPhit.card:=by
    have hsum4:(Q.filter fun q'=> ({q_hit,q'}:Finset (Fin 13))∈remW).card+RPhit.card=4:=by
     have hcard_eq:rd q_hit=((Q.filter fun q'=> ({q_hit,q'}:Finset (Fin 13))∈remW)∪RPhit).card:=by
      refine Finset.card_bij (fun e he=> (e.erase q_hit).min' (by
       have h2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1).2
       rw[← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,h2];omega)) ?_ ?_ ?_
      ·intro e he
       have heR:=(Finset.mem_filter.mp he).1;have hq_in:=(Finset.mem_filter.mp he).2
       have h2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).1).1).2
       obtain⟨w,hw⟩:=Finset.card_eq_one.mp (by rw[Finset.card_erase_of_mem hq_in,h2]:(e.erase q_hit).card=1)
       have hmin:(e.erase q_hit).min' ⟨w,by rw[hw];simp⟩=w:=by simp[hw]
       have heeq:e={q_hit,w}:=(Finset.insert_erase hq_in).symm.trans (by rw[hw])
       rw[hmin];rcases hW_all w with rfl|hwP|hwQ
       ·exact((Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2 (by rw[heeq];simp)).elim
       ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwP,heeq▸heR⟩)
       ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwQ,heeq▸heR⟩)
      ·intro e1 h1 e2 h2 heq
       have h1q:=(Finset.mem_filter.mp h1).2;have h2q:=(Finset.mem_filter.mp h2).2
       obtain⟨w1,hw1⟩:=Finset.card_eq_one.mp (by rw[Finset.card_erase_of_mem h1q,(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1).1).2]:(e1.erase q_hit).card=1)
       obtain⟨w2,hw2⟩:=Finset.card_eq_one.mp (by rw[Finset.card_erase_of_mem h2q,(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1).1).2]:(e2.erase q_hit).card=1)
       have hm1:(e1.erase q_hit).min' ⟨w1,by rw[hw1];simp⟩=w1:=by simp[hw1]
       have hm2:(e2.erase q_hit).min' ⟨w2,by rw[hw2];simp⟩=w2:=by simp[hw2]
       rw[hm1,hm2]at heq;subst heq;rw[← Finset.insert_erase h1q,hw1,← Finset.insert_erase h2q,hw2]
      ·intro w hw
       have hwR:({q_hit,w}:Finset (Fin 13))∈remW:=by rcases Finset.mem_union.mp hw with h|h<;> exact(Finset.mem_filter.mp h).2
       have hne:q_hit≠w:=fun h=> by
        have:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwR).1).1).1).2
        rw[h,Finset.pair_eq_singleton,Finset.card_singleton]at this;omega
       refine⟨{q_hit,w},Finset.mem_filter.mpr ⟨hwR,by simp⟩,?_⟩
       have her:({q_hit,w}:Finset (Fin 13)).erase q_hit={w}:=by ext x;simp;intro h;rw[h];exact hne.symm
       simp[her]
     rw[Finset.card_union_of_disjoint (hPQ.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),hqrd4]at hcard_eq;exact hcard_eq.symm
    omega
   have hBfP_le1:(B_free∩P).card≤ 1:=(extra_inter_P_le1 L hlin hW hPQ hBL3 hBP
    (by rcases hsym with⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩;exact hB0_ex;exact hB1_ex)).1
   have hoptj:(∀q∈Q,∀v:Fin 13,({q,v}:Finset (Fin 13))∈remW →
     q∉B_free → (∀e∈Mj,q∉e) → v∉B_free → v≠(eP puj:Fin 13) → (∀e∈Mj,v∉e) → False)∧
    (∀q∈Q,∀v w:Fin 13,({q,v}:Finset (Fin 13))∈remW →
     q∉B_free → (∀e∈Mj,q∉e) → v∉B_free → v≠(eP puj:Fin 13) → ({v,w}:Finset (Fin 13))∈Mj →
     w∈Q∧rd q -1≤ rd w)∧
    (∀q∈Q,({q,(eP puj:Fin 13)}:Finset (Fin 13))∈remW →
     q∉B_free → (∀e∈Mj,q∉e) →
     ∀p':Fin 7,p'≠p1 → p'≠p2 → p'≠pu0 → p'≠pu1 → (eP p':Fin 13)∉B_free →
     ∃w∈Q,({(eP p':Fin 13),w}:Finset (Fin 13))∈Mj∧rd q -1≤ rd w):=by
    rcases hsym with⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    ·simpa[hS0_eq] using hopt0
    ·simpa[hS1_eq] using hopt1
   have hMj_m:∀e1∈Mj,∀e2∈Mj,e1≠e2 → Disjoint e1 e2:=by rcases hsym with⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩;exact hM0_m;exact hM1_m
   have hMj_sub:Mj⊆rem06W:=by rcases hsym with⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩;exact hM0_sub;exact hM1_sub
   have hMj_djB:∀e∈Mj,Disjoint e (insert (eP puj:Fin 13) B_free):=by
    rcases hsym with⟨rfl,_,rfl,rfl⟩|⟨rfl,_,rfl,rfl⟩
    ·simpa[hS0_eq] using hM0_djS
    ·simpa[hS1_eq] using hM1_djS
   have hqhit_notM:∀e∈Mj,q_hit∉e:=h4notM q_hit (hqeq▸hqi1_in4)
   set PMj:=P.filter fun p=> ({p,qe}:Finset (Fin 13))∈Mj
   have hPMj_le1:PMj.card≤ 1:=Finset.card_le_one.mpr fun a ha b hb=> by
    by_contra hne
    have hene:({a,qe}:Finset (Fin 13))≠{b,qe}:=fun h=> by
     have hm:a∈({b,qe}:Finset (Fin 13)):=h▸(by simp:a∈({a,qe}:Finset (Fin 13)));simp at hm
     rcases hm with rfl|rfl;exact hne rfl;exact hP_ne_Q a (Finset.mem_filter.mp ha).1 a hqeQ rfl
    exact Finset.disjoint_left.mp (hMj_m _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 hene)
     (by simp:qe∈({a,qe}:Finset (Fin 13))) (by simp:qe∈({b,qe}:Finset (Fin 13)))
   have hpuj_not:(eP puj:Fin 13)∉RPhit:=fun hpuR=> by
    have hUP_sub:UP.image (fun p=> (eP p:Fin 13))⊆(B_free∩P)∪PMj:=fun p hp=> by
     obtain⟨p',hp'UP,rfl⟩:=Finset.mem_image.mp hp
     by_cases hB:(eP p':Fin 13)∈B_free
     ·exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hB,(eP p').2⟩)
     ·apply Finset.mem_union_right
      have hnot:=(Finset.mem_sdiff.mp hp'UP).2;simp only[Finset.mem_insert,Finset.mem_singleton]at hnot;push Not at hnot
      obtain⟨w,hwQ,hwM,_⟩:=hoptj.2.2 q_hit hqQ (Finset.mem_filter.mp hpuR).2 hqnotBf hqhit_notM p' hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2 hB
      have hwe:w=qe:=by
       rw[hQeq5]at hwQ;simp at hwQ;rcases hwQ with hw|hw|hw|hw|hw
       ·exact(h4notM qa (by simp) _ hwM (by rw[← hw];simp)).elim
       ·exact(h4notM qb (by simp) _ hwM (by rw[← hw];simp)).elim
       ·exact(h4notM qc (by simp) _ hwM (by rw[← hw];simp)).elim
       ·exact(h4notM qd (by simp) _ hwM (by rw[← hw];simp)).elim
       ·exact hw
      exact Finset.mem_filter.mpr ⟨(eP p').2,hwe▸hwM⟩
    have hc:=(Finset.card_le_card hUP_sub).trans (Finset.card_union_le _ _)
    rw[Finset.card_image_of_injective _ (fun a b h=> eP.injective (Subtype.ext h)),hUP3]at hc;omega
   have hRP_sub:RPhit⊆(B_free∩P)∪PMj:=fun p hp=> by
    have hpP:=(Finset.mem_filter.mp hp).1;have hR:=(Finset.mem_filter.mp hp).2
    by_cases hB:p∈B_free
    ·exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hB,hpP⟩)
    ·apply Finset.mem_union_right
     have hne_pu:p≠(eP puj:Fin 13):=fun h=> hpuj_not (h▸hp)
     by_cases hpM:∃e∈Mj,p∈e
     ·obtain⟨e,heM,hp_in⟩:=hpM
      have he2:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hMj_sub heM)).1).1).2
      obtain⟨w,hw⟩:=Finset.card_eq_one.mp (by rw[Finset.card_erase_of_mem hp_in,he2]:(e.erase p).card=1)
      have heeq:e={p,w}:=(Finset.insert_erase hp_in).symm.trans (by rw[hw])
      obtain⟨hwQ,_⟩:=hoptj.2.1 q_hit hqQ p w hR hqnotBf hqhit_notM hB hne_pu (heeq▸heM)
      have hwe:w=qe:=by
       rw[hQeq5]at hwQ;simp at hwQ;rcases hwQ with hw|hw|hw|hw|hw
       ·exact(h4notM qa (by simp) e heM (by rw[heeq,← hw];simp)).elim
       ·exact(h4notM qb (by simp) e heM (by rw[heeq,← hw];simp)).elim
       ·exact(h4notM qc (by simp) e heM (by rw[heeq,← hw];simp)).elim
       ·exact(h4notM qd (by simp) e heM (by rw[heeq,← hw];simp)).elim
       ·exact hw
      exact Finset.mem_filter.mpr ⟨hpP,hwe▸heeq▸heM⟩
     ·push Not at hpM;exact(hoptj.1 q_hit hqQ p hR hqnotBf hqhit_notM hB hne_pu hpM).elim
   have hcards:(B_free∩P).card=1∧PMj.card=1:=by
    have hc:=(Finset.card_le_card hRP_sub).trans (Finset.card_union_le _ _);omega
   obtain⟨px,hpxeq⟩:=Finset.card_eq_one.mp hcards.1
   obtain⟨py,hpyeq⟩:=Finset.card_eq_one.mp hcards.2
   have hpx_in:px∈B_free∩P:=hpxeq▸Finset.mem_singleton_self px
   have hpy_in:py∈PMj:=hpyeq▸Finset.mem_singleton_self py
   have hqe_notBf:qe∉B_free:=fun h=> Finset.disjoint_left.mp (hMj_djB _ (Finset.mem_filter.mp hpy_in).2) (by simp) (Finset.mem_insert_of_mem h)
   have hpx_RP:px∈RPhit:=by
    have hdj:Disjoint (B_free∩P) PMj:=Finset.disjoint_left.mpr fun w h1 h2=>
     Finset.disjoint_left.mp (hMj_djB _ (Finset.mem_filter.mp h2).2) (by simp) (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).1)
    have heq:RPhit=(B_free∩P)∪PMj:=Finset.eq_of_subset_of_card_le hRP_sub (by rw[Finset.card_union_of_disjoint hdj,hcards.1,hcards.2];omega)
    rw[heq];exact Finset.mem_union_left _ hpx_in
   obtain⟨z,hz⟩:=hS01_meet
   have hz_both:z∈B_free∧z∈B_in:=by
    rcases hsym with⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩
    ·exact⟨hS0_eq▸(Finset.mem_inter.mp hz).1,hS1_eq▸(Finset.mem_inter.mp hz).2⟩
    ·exact⟨hS1_eq▸(Finset.mem_inter.mp hz).2,hS0_eq▸(Finset.mem_inter.mp hz).1⟩
   have hz_eq_px:z=px:=by
    have hzW:z∈P∪Q:=hW▸Finset.mem_biUnion.mpr ⟨B_in,hBin_L3,hz_both.2⟩
    rcases Finset.mem_union.mp hzW with hzP|hzQ
    ·have:z∈B_free∩P:=Finset.mem_inter.mpr ⟨hz_both.1,hzP⟩
     rw[hpxeq,Finset.mem_singleton]at this;exact this
    ·exfalso
     rcases hsym with⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩
     ·have h0:=hS0Q_sub (hS0_eq.symm▸Finset.mem_inter.mpr ⟨hz_both.1,hzQ⟩)
      have h1:=hS1Q_sub (hS1_eq.symm▸Finset.mem_inter.mpr ⟨hz_both.2,hzQ⟩)
      simp at h0 h1;rcases h0 with h0|h0|h0<;> rw[h0]at h1 hz_both
      ·rcases h1 with h|h|h;exact hab h.symm;exact hcb_ne h.symm;exact hqe_notBf (h▸hz_both.1)
      ·rcases h1 with h|h|h;exact had h.symm;exact hcd_ne h.symm;exact hqe_notBf (h▸hz_both.1)
      ·exact hqe_notBf hz_both.1
     ·have h1:=hS1Q_sub (hS1_eq.symm▸Finset.mem_inter.mpr ⟨hz_both.1,hzQ⟩)
      have h0:=hS0Q_sub (hS0_eq.symm▸Finset.mem_inter.mpr ⟨hz_both.2,hzQ⟩)
      simp at h0 h1;rcases h1 with h1|h1|h1<;> rw[h1]at h0 hz_both
      ·rcases h0 with h|h|h;exact hab h;exact had h;exact hqe_notBf (h▸hz_both.1)
      ·rcases h0 with h|h|h;exact hcb_ne h;exact hcd_ne h;exact hqe_notBf (h▸hz_both.1)
      ·exact hqe_notBf hz_both.1
   have hpx_Bin:px∈B_in:=hz_eq_px▸hz_both.2
   exact(mem_L2_iff L hsize hlin hcov (hP_ne_Q px (Finset.mem_inter.mp hpx_in).2 q_hit hqQ).symm).mp
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpx_RP).2).1).1).1
    B_in hBin_L3 ⟨hqBin,hpx_Bin⟩
  have h4notM0:∀q∈({qa,qb,qc,qd}:Finset (Fin 13)),∀e∈M0,q∉e:=fun q hq e he hqe=> by
   simp at hq;rcases hq with hq|hq|hq|hq<;> rw[hq]at hqe
   ·exact hfa.2 e he hqe
   ·exact hQ_disj_M0 qb (hS0_eq.symm▸hqb_B0) ⟨e,he,hqe⟩
   ·exact hfc.2 e he hqe
   ·exact hQ_disj_M0 qd (hS0_eq.symm▸hqd_B0) ⟨e,he,hqe⟩
  have h4notM1:∀q∈({qa,qb,qc,qd}:Finset (Fin 13)),∀e∈M1,q∉e:=fun q hq e he hqe=> by
   simp at hq;rcases hq with hq|hq|hq|hq<;> rw[hq]at hqe
   ·exact hQ_disj_M1 qa (hS1_eq.symm▸hqa_B1) ⟨e,he,hqe⟩
   ·exact hfb.2 e he hqe
   ·exact hQ_disj_M1 qc (hS1_eq.symm▸hqc_B1) ⟨e,he,hqe⟩
   ·exact hfd.2 e he hqe
  simp at hqi1_in4;rcases hqi1_in4 with h|h|h|h
  ·exact hfinal_kill qa qc B0 B1 pu0 M0 h.symm haT hqa_B1 hqc_B1 hac.symm hcQ (by simp) (Or.inl ⟨rfl,rfl,rfl,rfl⟩) h4notM0 (hS0_eq▸hfa.1)
  ·exact hfinal_kill qb qd B1 B0 pu1 M1 h.symm hbT hqb_B0 hqd_B0 hbd.symm hdQ (by simp) (Or.inr ⟨rfl,rfl,rfl,rfl⟩) h4notM1 (hS1_eq▸hfb.1)
  ·exact hfinal_kill qc qa B0 B1 pu0 M0 h.symm hcT hqc_B1 hqa_B1 hac haQ (by simp) (Or.inl ⟨rfl,rfl,rfl,rfl⟩) h4notM0 (hS0_eq▸hfc.1)
  ·exact hfinal_kill qd qb B1 B0 pu1 M1 h.symm hdT hqd_B0 hqb_B0 hbd hbQ (by simp) (Or.inr ⟨rfl,rfl,rfl,rfl⟩) h4notM1 (hS1_eq▸hfd.1)
end E19N13H3H2H1Proof
theorem sub_H1:OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1:=
 E19N13H3H2H1Proof.solve_H2_R1_H1
end
section
namespace E19TwelveFano
open Finset
private abbrev V:=Fin 13
private abbrev Block:=Finset V
private abbrev Family:=Finset Block
private def pt(i:Fin 7):V:=⟨i.val,by omega⟩
private def line(i:Fin 7):Block:={pt i,pt (i+1),pt (i+3)}
private def seed(s:ℕ):Family:=
 univ.image fun i:Fin 7=> if i=0∧s=1 then insert 7 (line i) else line i
private theorem extra_shapes(X:Family) (s:ℕ)
  (hmin:∀x∈X,3≤ x.card)
  (hcost:3*s+∑b∈X,(b.card*(b.card -1)/2 -1)≤ 9)
  (hno:¬∃c:↑X → Fin 2,
   ∀A B,A≠B → (A.1∩B.1).Nonempty → c A≠c B):
  (s≤ 1∧X.card=3∧∀x∈X,x.card=3)∨
  (s=0∧X.card=4∧∀x∈X,x.card=3)∨
  (s=0∧∃q∈X,q.card=4∧(X.erase q).card=2∧
   ∀x∈X.erase q,x.card=3):=by
 classical
 have hlo:3≤ X.card:=by
  by_contra! h
  have hc:Fintype.card (↑X)≤ Fintype.card (Fin 2):=by
   simpa using (show X.card≤ 2 by omega)
  obtain⟨f⟩:=Function.Embedding.nonempty_of_card_le hc
  exact hno ⟨f,fun _ _ hn _ he=> hn (f.injective he)⟩
 let fee (b:Block):=b.card*(b.card -1)/2 -1
 change 3*s+∑b∈X,fee b≤ 9 at hcost
 have lower (Y:Family) (hy:Y⊆X):2*Y.card≤∑b∈Y,fee b:=by
  calc
    _=∑_∈Y,(2:ℕ):=by simp[Nat.mul_comm]
    _≤ _:=sum_le_sum fun b hb=> by
      have h:=hmin b (hy hb)
      have:=Nat.mul_le_mul h (show 2≤ b.card -1 by omega)
      dsimp[fee]
      omega
 have hX:=lower X (Subset.refl _)
 by_cases trip:∀x∈X,x.card=3
 ·by_cases hc:X.card=3
  ·exact .inl ⟨by omega,hc,trip⟩
  ·exact .inr (.inl ⟨by omega,by omega,trip⟩)
 have large (x:Block) (hx:x∈X) (hne:x.card≠3):5≤ fee x:=by
  have h:=hmin x hx
  have:=Nat.mul_le_mul (show 4≤ x.card by omega) (show 3≤ x.card -1 by omega)
  dsimp[fee]
  omega
 push Not at trip
 obtain⟨q,hq,hne⟩:=trip
 have hq5:=large q hq hne
 have hrest:=lower _ (erase_subset q X)
 have hsize:=card_erase_of_mem hq
 rw[← add_sum_erase _ fee hq]at hcost
 have hq4:q.card=4:=by
  have:=hmin q hq
  by_contra! h
  have hbig:9≤ fee q:=by
   have:=Nat.mul_le_mul (show 5≤ q.card by omega) (show 4≤ q.card -1 by omega)
   dsimp[fee]
   omega
  omega
 refine .inr (.inr ⟨by omega,q,hq,hq4,by omega,?_⟩)
 intro x hx
 by_contra h
 have hx5:=large x (mem_of_mem_erase hx) h
 rw[← add_sum_erase _ fee hx]at hcost
 omega
private def fanoPin{α:Type} (x:V) (f:α → V):Option α → V
 | none=> x
 | some i=> f i
private theorem fanoPin_inj{α:Type} (x:V) (f:α → V)
  (hf:Function.Injective f) (hx:∀i,f i≠x):
  Function.Injective (fanoPin x f):=by
 intro i j h
 cases i with
 | none=>
  cases j with
  | none=> rfl
  | some j=> exact((hx j) h.symm).elim
 | some i=>
  cases j with
  | none=> exact((hx i) h).elim
  | some j=> exact congrArg some (hf h)
private theorem fano_outer(B:Fin 7 → Block) (Q:Block) (hq:Q.card=5)
  (hs:(∑c:Fin 7,(B c∩Q).card)≤ 1):
  ∃d:Fin 7,∃v∈Q,∀i:Fin 7,B i∩Q=
   if i=d∧(∑c:Fin 7,(B c∩Q).card)=1 then {v} else ∅:=by
 by_cases h:∀i,B i∩Q=∅
 ·obtain⟨v,hv⟩:=card_pos.mp (show 0< Q.card by omega)
  exact⟨0,v,hv,fun i=> by simp[h]⟩
 push Not at h
 obtain⟨d,hd⟩:=h
 have hspl:=sum_erase_add (f:=fun c=> (B c∩Q).card) univ (mem_univ d)
 have hn:=card_pos.mpr hd
 have hd1:(B d∩Q).card=1:=by omega
 have hs1:(∑c:Fin 7,(B c∩Q).card)=1:=by omega
 obtain⟨v,hv⟩:=card_eq_one.mp hd1
 have hvQ:v∈Q:=(mem_inter.mp (show v∈B d∩Q by simp[hv])).2
 refine⟨d,v,hvQ,?_⟩
 intro i
 by_cases hi:i=d
 ·subst i
  simp[hs1,hv]
 ·have hle:(B i∩Q).card≤∑c∈univ.erase d,(B c∩Q).card:=
   single_le_sum (f:=fun c=> (B c∩Q).card) (fun _ _=> Nat.zero_le _)
    (mem_erase.mpr ⟨hi,mem_univ i⟩)
  simp only[hi,false_and,if_false,← card_eq_zero]
  omega
private theorem fano_permutation(u v:V) (P Q:Block) (eP:Fin 7 ≃ P) (d:Fin 7)
  (hu:u∉P∪Q) (hpq:Disjoint P Q) (hv:v∈Q):
  ∃e:Equiv.Perm V,e u=12∧e v=7∧∀i:Fin 7,e (eP i)=pt (i -d):=by
 let f:Fin 7 → V:=fun i=> (eP i:V)
 let g:Fin 7 → V:=fun i=> pt (i -d)
 have hf:Function.Injective f:=fun _ _ h=> eP.injective (Subtype.ext h)
 have hg:Function.Injective g:=by
  intro i j h
  have he:(g i).val=(g j).val:=congrArg Fin.val h
  have hij:i -d=j -d:=Fin.ext he
  simpa using congrArg (fun t=> t+d) hij
 have hfv:∀i,f i≠v:=by
  intro i hi
  have hm:f i∈P:=(eP i).property
  exact disjoint_left.mp hpq (hi▸hm) hv
 have hgu:∀i,fanoPin v f i≠u:=by
  intro i hi
  apply hu
  rw[←hi]
  cases i with
  | none=> exact mem_union_right _ hv
  | some i=> exact mem_union_left _ (eP i).property
 have hg7:∀i,g i≠7:=by
  intro i hi
  have hh:=congrArg (fun z:V=> z.val) hi
  change(i-d).val=7 at hh
  omega
 have hg12:∀i,fanoPin 7 g i≠12:=by
  intro j
  cases j with
  | none=> exact(by decide:(7:V)≠12)
  | some i=>
   intro hi
   have hh:=congrArg (fun z:V=> z.val) hi
   change(i-d).val=12 at hh
   omega
 obtain⟨e,he⟩:=Equiv.Perm.exists_extending_pair _ _
  (fanoPin_inj u _ (fanoPin_inj v f hf hfv) hgu)
  (fanoPin_inj 12 _ (fanoPin_inj 7 g hg hg7) hg12)
 exact⟨e,he none,he (some none),fun i=> he (some (some i))⟩
private theorem normalize_seed(u:V) (P Q:Block) (eP:Fin 7 ≃ P) (B:Fin 7 → Block)
  (hu:u∉P∪Q) (hpq:Disjoint P Q) (_hp:P.card=7) (hq:Q.card=5)
  (hsub:∀i,B i⊆P∪Q)
  (hline:∀c:Fin 7,B c∩P={(eP c:V),(eP (c+1):V),(eP (c+3):V)})
  (hs:(∑c:Fin 7,(B c∩Q).card)≤ 1):
  ∃e:Equiv.Perm V,e u=12∧
   (univ.image B).image (Finset.map e.toEmbedding)=
    seed (∑c:Fin 7,(B c∩Q).card):=by
 obtain⟨d,v,hv,hout⟩:=fano_outer B Q hq hs
 obtain⟨e,heu,hev,hep⟩:=fano_permutation u v P Q eP d hu hpq hv
 refine⟨e,heu,?_⟩
 let s:=∑c:Fin 7,(B c∩Q).card
 let target:=fun i:Fin 7=> if i=0∧s=1 then insert 7 (line i) else line i
 have he:∀i,(B i).map e.toEmbedding=target (i -d):=by
  intro i
  have hdec:B i=B i∩P∪B i∩Q:=by
   rw[← inter_union_distrib_left,inter_eq_left.mpr (hsub i)]
  have hP:(B i∩P).map e.toEmbedding=line (i -d):=by
   rw[hline]
   have h1:i+1 -d=i -d+1:=by abel
   have h3:i+3 -d=i -d+3:=by abel
   simp only[map_insert,map_singleton,Equiv.toEmbedding_apply,hep,h1,h3,line]
  rw[hdec,map_union,hP,hout]
  change line (i-d)∪(if i=d∧s=1 then {v} else ∅:Block).map e.toEmbedding=
   if i -d=0∧s=1 then insert 7 (line (i-d)) else line (i-d)
  simp only[sub_eq_zero]
  split
  ·rw[map_singleton,Equiv.toEmbedding_apply,hev,union_comm,singleton_union]
  ·rw[map_empty,union_empty]
 change(univ.image B).image (Finset.map e.toEmbedding)=univ.image target
 ext b
 constructor
 ·intro hb
  obtain⟨b0,hb0,rfl⟩:=mem_image.mp hb
  obtain⟨i,_,rfl⟩:=mem_image.mp hb0
  exact mem_image.mpr ⟨i -d,mem_univ _,(he i).symm⟩
 ·intro hb
  obtain⟨i,_,rfl⟩:=mem_image.mp hb
  exact mem_image.mpr ⟨B (i+d),mem_image.mpr ⟨i+d,mem_univ _,rfl⟩,
   by rw[he,add_sub_cancel_right]⟩
private def verts:=List.finRange 13
private def sel(a:ℕ):=verts.filter (fun i=> a.testBit i.val)
private def edge(a:ℕ):=(sel a).toFinset
private def sys(L:List ℕ):=(L.map edge).toFinset
private def one(i:V):ℕ:=2 ^i.val
private def unpack:ℕ → ℕ → List ℕ
 | 0,_=> []
 | n+1,t=> t %4096::unpack n (t/4096)
private def candidates:List ℕ:=
 (verts.filter fun k=> k.val< 12).flatMap fun k=>
 (verts.filter fun j=> j< k).flatMap fun j=>
 (verts.filter fun i=> i< j).map fun i=> one i ||| (one j ||| one k)
private def thin(v:ℕ):Bool:=
 let w:=v %8192
 w &&& (w -1)==0
private def choices(L:List ℕ):List ℕ:=
 candidates.filter fun a=> L.all fun b=> thin (a &&& b)
private def point(p:ℕ) (i:V):V:=
 if i.val< 12 then ⟨(p/12 ^i.val) %12,Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
 else i
private def move(p a:ℕ):ℕ:=
 (sel a).foldr (fun i z=> one (point p i) ||| z) 0
private def related(n:ℕ) (L R:List ℕ) (a z:ℕ):Bool:=
 let j:=z/8916100448256
 let T:=(a::L).map (move z)
 let K:=unpack (n+1) (R[j]?.getD 0)
 (move z 8191==8191) && j< R.length &&
  (T.all fun x=> K.contains x) && (K.all fun x=> T.contains x)
private def grows(n:ℕ) (L R:List ℕ):List ℕ → ℕ → Bool
 | [],_=> true
 | a::A,z=> related n L R a (z %285315214344192) &&
   grows n L R A (z/285315214344192)
private def steps(n:ℕ) (R:List ℕ) (u z:ℕ):Bool:=
 let L:=unpack n u
 grows n L R (choices L) z
private def pairs:List ℕ:=
 verts.flatMap fun i=> (verts.filter (fun j=> i< j)).map (fun j=> one i ||| one j)
private def required(L:List ℕ):List ℕ:=
 (pairs.filter fun a=> 4096≤ a)++
  (L++(pairs.filter fun a=> a< 4096 && !(L.any fun b=> a &&& b==a)))
private def code(t:ℕ):=8842413667692+t*8916100448256
private def hue(t:ℕ):Fin 13:=
 ⟨t %12,Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
private def assign:List ℕ → ℕ → List (ℕ×Fin 13)
 | [],_=> []
 | a::A,t=> (a,hue t)::assign A (t/12)
private def stamp(u:ℕ×Fin 13):ℕ:=u.1<<< (13*u.2.val)
private def clean:List (ℕ×Fin 13) → ℕ → Bool
 | [],_=> true
 | u::U,w=> (w &&& stamp u==0) && clean U (w ||| stamp u)
private def paints(L:List ℕ) (t:ℕ):=clean (assign (required L) (code t)) 0
private def colors(n u t:ℕ):Bool:=paints (unpack n u) t
private def audit(S Z:List ℕ) (f:ℕ → ℕ → Bool):Bool:=
 S.length==Z.length && (S.zip Z).all fun r=> f r.1 r.2
private def smallSet:Finset (Fin 13):=univ.filter fun i=> i.val< 12
private def paintable(F:Finset (Finset (Fin 13))):Prop:=
 ∃c:Finset (Fin 13) → Fin 13,∀A B:Finset (Fin 13),
  A∈F∪((univ.powersetCard 2).filter fun z=>∀a∈F,¬z⊆a) →
  B∈F∪((univ.powersetCard 2).filter fun z=>∀a∈F,¬z⊆a) →
  A≠B → (A∩B).Nonempty → c A≠c B
private theorem vmem(i:Fin 13):i∈verts:=by simp[verts]
private theorem emem{i:Fin 13} {a:ℕ}:i∈edge a ↔ a.testBit i.val=true:=by
 simp[edge,sel,vmem]
private theorem ecard(a:ℕ):(edge a).card=(sel a).length:=by
 apply List.toFinset_card_of_nodup
 exact(List.nodup_finRange 13).filter _
private theorem einter(a b:ℕ):edge (a &&& b)=edge a∩edge b:=by
 ext i
 simp[emem]
private theorem eadd(a:ℕ) (j:Fin 13):edge (one j ||| a)=insert j (edge a):=by
 ext i
 simp only[emem,one,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
  decide_eq_true_eq,Finset.mem_insert,Fin.ext_iff]
 rw[eq_comm]
private theorem eempty:edge 0=∅:=by
 ext i
 simp[emem]
private theorem encoded_triple(A:Block) (h:A.card=3) (ha:A⊆smallSet):
  ∃a∈candidates,edge a=A:=by
 let f:=A.orderEmbOfFin h
 have hij:f 0< f 1:=f.strictMono (by decide)
 have hjk:f 1< f 2:=f.strictMono (by decide)
 have hk:(f 2).val< 12:=
  (Finset.mem_filter.mp (ha (A.orderEmbOfFin_mem h 2))).2
 refine⟨one (f 0) ||| (one (f 1) ||| one (f 2)),?_,?_⟩
 ·refine List.mem_flatMap.mpr ⟨f 2,List.mem_filter.mpr ⟨vmem _,decide_eq_true hk⟩,
   List.mem_flatMap.mpr ⟨f 1,List.mem_filter.mpr ⟨vmem _,decide_eq_true hjk⟩,
   List.mem_map.mpr ⟨f 0,List.mem_filter.mpr ⟨vmem _,decide_eq_true hij⟩,rfl⟩⟩⟩
 have he:univ.image f=A:=A.image_orderEmbOfFin_univ h
 rw[show(univ:Finset (Fin 3))={0,1,2} by decide,
  Finset.image_insert,Finset.image_insert,Finset.image_singleton]at he
 have hone:edge (one (f 2))={f 2}:=by simpa[eempty] using eadd 0 (f 2)
 rw[eadd,eadd,hone,he]
private theorem pair_mem{A:Finset (Fin 13)} (h:A.card=2):
  ∃a∈pairs,edge a=A:=by
 have aux (i j:Fin 13) (hij:i< j):∃a∈pairs,edge a={i,j}:=by
  refine⟨one i ||| one j,List.mem_flatMap.mpr ⟨i,vmem i,
   List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨vmem j,by simpa using hij⟩,rfl⟩⟩,?_⟩
  rw[eadd]
  have h1:edge (one j)={j}:=by simpa[eempty] using eadd 0 j
  rw[h1]
 obtain⟨i,j,hij,rfl⟩:=Finset.card_eq_two.mp h
 rcases lt_or_gt_of_ne hij with hlt|hgt
 ·exact aux i j hlt
 ·rw[Finset.pair_comm]
  exact aux j i hgt
private theorem smem{A:Finset (Fin 13)} {L:List ℕ}:
  A∈sys L ↔∃a∈L,edge a=A:=by simp[sys]
private theorem clean_excludes{U:List (ℕ×Fin 13)} {w:ℕ} (h:clean U w)
  {u:ℕ×Fin 13} (hu:u∈U) {i:ℕ} (hw:w.testBit i)
  (hi:(stamp u).testBit i):False:=by
 induction U generalizing w with
 | nil=> simp at hu
 | cons a U ih=>
  simp only[clean,Bool.and_eq_true]at h
  rcases List.mem_cons.mp hu with rfl|huTail
  ·have h0:=congrArg (fun x:ℕ=> x.testBit i) (eq_of_beq h.1)
   simp[hw,hi]at h0
  ·exact ih h.2 huTail (by simp[hw])
private theorem clean_unique{U:List (ℕ×Fin 13)} {w:ℕ} (h:clean U w)
  {u v:ℕ×Fin 13} (hu:u∈U) (hv:v∈U) {i:ℕ}
  (hi:(stamp u).testBit i) (hj:(stamp v).testBit i):u=v:=by
 induction U generalizing w with
 | nil=> simp at hu
 | cons a U ih=>
  simp only[clean,Bool.and_eq_true]at h
  rcases List.mem_cons.mp hu with rfl|huTail
  ·rcases List.mem_cons.mp hv with he|hv
   ·exact he.symm
   ·exact(clean_excludes h.2 hv (by simp[hi]) hj).elim
  rcases List.mem_cons.mp hv with rfl|hv
  ·exact(clean_excludes h.2 huTail (by simp[hj]) hi).elim
  exact ih h.2 huTail hv
private theorem stamped{a:ℕ} {v:Fin 13} (c:Fin 13) (hv:v∈edge a):
  (stamp (a,c)).testBit (13*c.val+v.val):=by
 rw[emem]at hv
 simp[stamp,Nat.testBit_shiftLeft,hv]
private theorem assigned(L:List ℕ) (t:ℕ) {a:ℕ} (ha:a∈L):
  ∃c:Fin 13,c≠12∧(a,c)∈assign L t:=by
 induction L generalizing t with
 | nil=> simp at ha
 | cons b L ih=>
  rcases List.mem_cons.mp ha with rfl|ha
  ·refine⟨hue t,?_,by simp[assign]⟩
   intro h
   have he:t %12=12:=congrArg Fin.val h
   exact(Nat.mod_lt t (by decide:0< 12)).ne he
  obtain⟨c,hn,hc⟩:=ih (t/12) ha
  exact⟨c,hn,List.mem_cons.mpr (Or.inr hc)⟩
private theorem cover_of_paints(L:List ℕ) (t:ℕ) (ht:paints L t)
  (X:Finset (Fin 13)):
  paintable (insert X (sys L)):=by
 let F:=insert X (sys L)
 let D:=F∪((univ.powersetCard 2).filter fun z=>∀a∈F,¬z⊆a)
 let U:=assign (required L) (code t)
 have cov (A:Finset (Fin 13)) (ha:A∈D):
   ∃i:Fin 13,(i=12∧A=X)∨(i≠12∧∃a,(a,i)∈U∧edge a=A):=by
  by_cases heq:A=X
  ·exact⟨12,Or.inl ⟨rfl,heq⟩⟩
  have aux (a:ℕ) (h:a∈required L) (he:edge a=A):
    ∃i:Fin 13,(i=12∧A=X)∨(i≠12∧∃a,(a,i)∈U∧edge a=A):=by
   obtain⟨i,hn,hm⟩:=assigned _ (code t) h
   exact⟨i,Or.inr ⟨hn,a,hm,he⟩⟩
  rcases Finset.mem_union.mp ha with ha|ha
  ·obtain⟨a,hL,he⟩:=smem.mp ((Finset.mem_insert.mp ha).resolve_left heq)
   exact aux a (List.mem_append_right _ (List.mem_append_left _ hL)) he
  obtain⟨ha,hnot⟩:=Finset.mem_filter.mp ha
  obtain⟨a,hp,he⟩:=pair_mem (Finset.mem_powersetCard.mp ha).2
  by_cases big:4096≤ a
  ·exact aux a (List.mem_append_left _ (List.mem_filter.mpr ⟨hp,decide_eq_true big⟩)) he
  refine aux a (List.mem_append_right _ (List.mem_append_right _
   (List.mem_filter.mpr ⟨hp,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (lt_of_not_ge big),?_⟩⟩))) he
  have hsub (b:ℕ) (h:a &&& b==a):A⊆edge b:=by
   have hc:=einter a b
   rw[eq_of_beq h,he]at hc
   exact fun i hh=> (Finset.mem_inter.mp (show i∈A∩edge b from hc▸hh)).2
  rw[Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hor
  obtain⟨b,hb,h⟩:=List.any_eq_true.mp hor
  exact hnot (edge b) (Finset.mem_insert_of_mem
   (smem.mpr ⟨b,hb,rfl⟩)) (hsub b h)
 classical
 choose c hc using cov
 refine⟨fun A=> if h:A∈D then c A h else 0,?_⟩
 intro A B ha hb hne meet heq
 change A∈D at ha
 change B∈D at hb
 simp only[dif_pos ha,dif_pos hb]at heq
 have hb':=hc B hb
 rw[← heq]at hb'
 rcases hc A ha with⟨h,hA⟩|⟨h,hA⟩
 ·rcases hb' with⟨_,hB⟩|⟨hn,_⟩
  ·exact hne (hA.trans hB.symm)
  ·exact hn h
 rcases hb' with⟨he,_⟩|⟨_,hB⟩
 ·exact h he
 obtain⟨a,ha',rfl⟩:=hA
 obtain⟨b,hb'',rfl⟩:=hB
 obtain⟨v,hv⟩:=meet
 obtain⟨hva,hvb⟩:=Finset.mem_inter.mp hv
 have hu:=clean_unique (show clean U 0 from ht) ha' hb''
  (stamped (c _ ha) hva) (stamped (c _ ha) hvb)
 exact hne (congrArg edge (congrArg Prod.fst hu))
private theorem testmove(p a:ℕ) (i:Fin 13):
  (move p a).testBit i.val ↔∃j∈sel a,point p j=i:=by
 unfold move
 generalize sel a=S
 induction S with
 | nil=> simp
 | cons j S ih=>
  have hbit:(one (point p j)).testBit i.val=true ↔ point p j=i:=by
   simp[one,Nat.testBit_two_pow,Fin.ext_iff]
  simp only[List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,hbit,List.mem_cons]
  constructor
  ·rintro (h | ⟨k,hk,he⟩)
   ·exact⟨j,Or.inl rfl,h⟩
   ·exact⟨k,Or.inr hk,he⟩
  ·rintro⟨k,rfl | hk,he⟩
   ·exact Or.inl he
   ·exact Or.inr ⟨k,hk,he⟩
private theorem moved(p:ℕ) (e:Equiv.Perm (Fin 13)) (he:∀i,e i=point p i)
  (a:ℕ):edge (move p a)=(edge a).map e.toEmbedding:=by
 ext i
 rw[emem,testmove,Finset.mem_map]
 simp only[edge,List.mem_toFinset,Equiv.toEmbedding_apply,he]
private def represented(u:V) (G:Family) (n:ℕ) (S:List ℕ):Prop:=
 ∃b∈S,∃e:Equiv.Perm V,e u=12∧
  G.image (Finset.map e.toEmbedding)=sys (unpack n b)
private theorem cons_sys(a:ℕ) (L:List ℕ):sys (a::L)=insert (edge a) (sys L):=by
 simp[sys]
private theorem audit_sound{S Z:List ℕ} {f:ℕ → ℕ → Bool}
  (h:audit S Z f) (L:ℕ) (hl:L∈S):∃z,f L z:=by
 simp only[audit,Bool.and_eq_true,List.all_eq_true]at h
 have he:S.length=Z.length:=eq_of_beq h.1
 have hm:L∈(S.zip Z).map Prod.fst:=by rw[List.map_fst_zip he.le];exact hl
 obtain⟨⟨_,z⟩,hz,rfl⟩:=List.mem_map.mp hm
 exact⟨z,h.2 _ hz⟩
private theorem lookup{n:ℕ} {L:List ℕ} {R:List ℕ} {C:List ℕ} {z a:ℕ}
  (h:grows n L R C z) (ha:a∈C):∃p,related n L R a p:=by
 induction C generalizing z with
 | nil=> simp at ha
 | cons b C ih=>
  simp only[grows,Bool.and_eq_true]at h
  rcases List.mem_cons.mp ha with rfl|ht
  ·exact⟨_,h.1⟩
  exact ih h.2 ht
private theorem expands{S R Z:List ℕ} {n:ℕ}
  (h:audit S Z (steps n R)) (u:ℕ) (hu:u∈S)
  (a:ℕ) (ha:a∈choices (unpack n u)):
  represented 12 (sys (a::unpack n u)) (n+1) R:=by
 let L:=unpack n u
 obtain⟨z,hz⟩:=audit_sound h u hu
 obtain⟨p,hr⟩:=lookup (n:=n) (L:=L) (R:=R) (z:=z) hz ha
 let j:=p/8916100448256
 let b:=R[j]?.getD 0
 let K:=unpack (n+1) b
 let M:=(a::L).map (move p)
 simp only[related,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
  List.contains_iff_mem]at hr
 obtain⟨⟨⟨hinv,hj⟩,hmk⟩,hkm⟩:=hr
 have hi:Function.Surjective (point p):=by
  intro i
  have he:i∈edge (move p 8191):=by
   rw[eq_of_beq hinv,show edge 8191=univ by decide]
   exact Finset.mem_univ _
  obtain⟨a,_,ha⟩:=(testmove p 8191 i).mp (emem.mp he)
  exact⟨a,ha⟩
 let e:=Equiv.ofBijective (point p) (Finite.surjective_iff_bijective.mp hi)
 have hb:b∈R:=by
  change j< R.length at hj
  dsimp only[b]
  rw[List.getElem?_eq_getElem hj]
  exact List.getElem_mem _
 refine⟨b,hb,e,?_,?_⟩
 ·change point p 12=12
  exact if_neg (by decide)
 have he:sys M=sys K:=by
  ext A
  rw[smem,smem]
  exact⟨fun⟨b,hb,h⟩=> ⟨b,hmk b hb,h⟩,fun⟨b,hb,h⟩=> ⟨b,hkm b hb,h⟩⟩
 change(sys (a::L)).image (Finset.map e.toEmbedding)=sys K
 rw[← he]
 ext A
 rw[Finset.mem_image,smem]
 constructor
 ·rintro⟨B,hb,rfl⟩
  obtain⟨b,hbm,rfl⟩:=smem.mp hb
  exact⟨move p b,List.mem_map.mpr ⟨b,hbm,rfl⟩,moved p e (fun _=> rfl) b⟩
 ·rintro⟨b,hb,rfl⟩
  obtain⟨c,hcm,rfl⟩:=List.mem_map.mp hb
  exact⟨edge c,smem.mpr ⟨c,hcm,rfl⟩,(moved p e (fun _=> rfl) c).symm⟩
private theorem maps_twice{F:Finset (Finset (Fin 13))} (e d:Equiv.Perm (Fin 13)):
  F.image (Finset.map (e.trans d).toEmbedding)=
  (F.image (Finset.map e.toEmbedding)).image (Finset.map d.toEmbedding):=by
 rw[Finset.image_image]
 exact Finset.image_congr (fun A _=> (Finset.map_map e.toEmbedding d.toEmbedding A).symm)
private theorem pullback{F:Finset (Finset (Fin 13))} (e:Equiv.Perm (Fin 13))
  (hp:paintable (F.image (Finset.map e.toEmbedding))):paintable F:=by
 let L:=F.image (Finset.map e.toEmbedding)
 obtain⟨c,hc⟩:=hp
 have hmem (A:Finset (Fin 13))
   (ha:A∈F∪((univ.powersetCard 2).filter fun z=>∀a∈F,¬z⊆a)):
   A.map e.toEmbedding∈L∪((univ.powersetCard 2).filter fun z=>∀a∈L,¬z⊆a):=by
  rcases Finset.mem_union.mp ha with ha|ha
  ·exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  obtain⟨ha,hn⟩:=Finset.mem_filter.mp ha
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
   ⟨Finset.subset_univ _,by rw[Finset.card_map];exact(Finset.mem_powersetCard.mp ha).2⟩,?_⟩)
  intro B hB hsub
  obtain⟨b,hb,rfl⟩:=Finset.mem_image.mp hB
  exact hn b hb (Finset.map_subset_map.mp hsub)
 refine⟨fun A=> c (A.map e.toEmbedding),?_⟩
 intro A B ha hb hne hmeet
 refine hc _ _ (hmem A ha) (hmem B hb) (fun h=> hne (Finset.map_injective _ h)) ?_
 rw[← Finset.map_inter]
 exact hmeet.map
private theorem edge_same_bits{a b:ℕ} (h:edge a=edge b):a %8192=b %8192:=by
 change a %(2^13)=b %(2^13)
 apply Nat.eq_of_testBit_eq
 intro i
 rw[Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
 by_cases hi:i< 13
 ·have he:a.testBit i=b.testBit i:=by
   apply Bool.eq_iff_iff.mpr
   change a.testBit (⟨i,hi⟩:V).val=true ↔ b.testBit (⟨i,hi⟩:V).val=true
   rw[← emem,← emem,h]
  rw[he]
 ·simp[hi]
private theorem thin_ok(v:ℕ) (h:(edge v).card≤ 1):thin v:=by
 unfold thin
 by_cases hz:(edge v).card=0
 ·have hv:v %8192=0:=
   edge_same_bits ((Finset.card_eq_zero.mp hz).trans eempty.symm)
  simp[hv]
 obtain⟨i,hi⟩:=Finset.card_eq_one.mp (show(edge v).card=1 by omega)
 have hone:edge (one i)={i}:=by simpa[eempty] using eadd 0 i
 have hlt:one i< 8192:=Nat.pow_lt_pow_right (by decide:1< 2) i.isLt
 have hv:v %8192=2^i.val:=
  (edge_same_bits (hi.trans hone.symm)).trans (Nat.mod_eq_of_lt hlt)
 simp[hv]
private theorem extend{u:V} {F:Family} {n:ℕ} {S R Z:List ℕ}
  (test:audit S Z (steps n R)) (prev:represented u F n S)
  (X:Block) (hx:X.card=3) (hu:u∉X)
  (hlin:∀Y∈F,(X∩Y).card≤ 1):
  represented u (insert X F) (n+1) R:=by
 obtain⟨b,hb,e,he,hform⟩:=prev
 let L:=unpack n b
 have hsub:X.map e.toEmbedding⊆smallSet:=by
  intro i hi
  obtain⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
  have hne:e j≠12:=fun h=> hu ((e.injective (h.trans he.symm))▸hj)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change(e j).val< 12
  have hi:(e j).val≠12:=fun h=> hne (Fin.ext h)
  have hjlt:(e j).val< 13:=(e j).isLt
  omega
 obtain⟨a,ha,hA⟩:=encoded_triple _ (by rw[Finset.card_map,hx]) hsub
 have ht:(insert X F).image (Finset.map e.toEmbedding)=sys (a::L):=by
  rw[cons_sys,hA,Finset.image_insert,hform]
 have hel:a∈choices L:=by
  refine List.mem_filter.mpr ⟨ha,List.all_eq_true.mpr ?_⟩
  intro c hc
  apply thin_ok
  have hB:edge c∈sys L:=smem.mpr ⟨c,hc,rfl⟩
  rw[← hform]at hB
  obtain⟨Y,hY,hY'⟩:=Finset.mem_image.mp hB
  rw[einter,hA,← hY',← Finset.map_inter,Finset.card_map]
  exact hlin Y hY
 obtain⟨b',hb',d,hd,hbd⟩:=expands test b hb a hel
 refine⟨b',hb',e.trans d,?_,?_⟩
 ·rw[Equiv.trans_apply,he,hd]
 rw[maps_twice,ht,hbd]
private def staged(u:V) (K:Family) (k:ℕ) (S:List ℕ):Prop:=
 ∀H:Family,H.card=k → (∀x∈H,x.card=3∧u∉x∧x∉K) →
  (∀a∈K∪H,∀b∈K∪H,a≠b → (a∩b).card≤ 1) →
  represented u (K∪H) (7+k) S
private theorem stage0{u:V} {K:Family} {S:List ℕ} (prev:represented u K 7 S):
  staged u K 0 S:=by
 intro H h _ _
 simpa only[Finset.card_eq_zero.mp h,Finset.union_empty] using prev
private theorem advance{u:V} {K:Family} {k:ℕ} {S R Z:List ℕ}
  (prev:staged u K k S) (test:audit S Z (steps (7+k) R)):
  staged u K (k+1) R:=by
 intro H hcard h hl
 obtain⟨x,hx⟩:=Finset.card_pos.mp (show 0< H.card by omega)
 have hs:K∪H.erase x⊆K∪H:=
  Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)
 have hp:=prev (H.erase x) (by rw[Finset.card_erase_of_mem hx,hcard,Nat.add_sub_cancel])
  (fun y hy=> h y (Finset.mem_of_mem_erase hy))
  (fun a ha b hb=> hl a (hs ha) b (hs hb))
 obtain⟨h3,hu,hn⟩:=h x hx
 have hlin (y:Block) (hy:y∈K∪H.erase x):(x∩y).card≤ 1:=by
  apply hl x (Finset.mem_union_right _ hx) y (hs hy)
  rintro rfl
  exact(Finset.mem_union.mp hy).elim hn (Finset.notMem_erase _ _)
 have he:=extend test hp x h3 hu hlin
 rw[← Finset.union_insert,Finset.insert_erase hx]at he
 exact he
private theorem solved{u:V} {F:Family} {n:ℕ} {S Z:List ℕ}
  (prev:represented u F n S) (hc:audit S Z (colors n)) (X:Block):
  paintable (insert X F):=by
 obtain⟨b,hb,e,_,he⟩:=prev
 obtain⟨t,ht⟩:=audit_sound hc b hb
 apply pullback e
 rw[Finset.image_insert,he]
 exact cover_of_paints _ t ht _
private def fS00:List ℕ:=[
  0x6205804503102c01600b]
private def fS01:List ℕ:=[
  0x18106205804503102c01600b,
  0x38006205804503102c01600b]
private def fZ01:List ℕ:=[
  0x2ad150b69620e1a9d1c61571dcb2731e98ab816292946696ccf2c43c2d5eaa3227ecc662aa8d5f351ed7043a58fcc0b430a73135914f46435089fada18e2121b0805c53abae7baa30f6da6d93c41be3e87d3692c5aa412f24ea60acd0d68338e37d4b375aa30fb44a584dfa4d7fae434975aec7f50cb5006f7ee3fa05e79ec7d0e468e9c0fdaf97a78bcb4ed200017a34df69e3c42a9643d7506469455ab28f8810772e14f4a9e518a05d0f83c7b460bbfeab78396b13c2910a6644e623831adfab95f6e1046ea7154f3363bb9ba52158bfe74f3a2597c202f281ff9a6e64a69b54fafcdbc37f5aaa05a22f71af0f158f396034ca349f2d180bf1a5e246a6b98df70b6115d844d1be57143a4cc0c6b8e49527cc20046f57815a32b0d5799ef59ae586dd3d57532c3e257f7c129734c81d2d1505c4d6ec5af1dc84d0325c55f30fb05e2eaa8741776fe8848e46062551f685bbe2a1479c3c9fbfef716e3cacb17fab3333fd22c85ae247684d89892e8adfe323a478aa50e4dde3bc25a2ff6d149fa0bd9baa6779b472ff1879827ee08302ba22f8585774ecd974f38b29389bca494f72f0df97641e0e2ce95d09e041b028afeadb288551bab97c7f7ca7dbc18928c5b4e81e92c387cd61d09dabd1c73abac6612187cd648a823f03bb4e8ecf56c]
private def fS02:List ℕ:=[
  0x28218106205804503102c01600b,
  0x60118106205804503102c01600b,
  0x60218106205804503102c01600b,
  0x68018106205804503102c01600b,
  0xe0018106205804503102c01600b,
  0xc8038006205804503102c01600b]
private def fZ02:List ℕ:=[
  0x5f0ef29f0ae65db4ff219e640aa63d790124a6981323765fe65bcd40c344579a62e5917a91c82201d3b58544519dea5b8be58947f22a02fdbe931aae1ca2413495e931ca7068e1666223f35c2360a029ba70f9d3739afd02f7158bee570f68340f10789d43e29b088d99a3fcc9ebab617172794ec9bb7c47111bc51756f30a985fc8685d8cf872966fbde6fd07b7c3fd26e465cbdca0f701739dd092b94ee17e008f6d64897acda00521a47e4ae027e12514272228a37acf368f7c3debdb228c8d5c9701401b6d38e36a93c213e32ccc02a846f242fb647add04787694956b390300814f708eac61a2a5eb51ff8715e794de98fa5c5f5bebfd9e0c1279fbda6d22bd829fd4ebf070c2ffb8b0ec5ab7a460b6a6ab68e6ca1620ebea7fd8f4aa3c589e14979929a93bcb9209ee268cb6206a2849694f174f9ca75476c58fdd5b8c7010e7ea7c14925dd6c11a8c9f55de706501cc7a8dc48022bc767636cabfd2f6eddbc2c21908c20a7d46677d81cc08c7d89822e7e166adcf90a3ecdfc8ecf56c,
  0x60f5989df6699f3bf246a19a7f635b04b2c0b9229c0bfbaa1cd0c2b6bbac2f456b9d09fc110cd362893f81e14af0f07319accee459db8013282cee5fe208a1bee15add5f43f3427472d5d983c83bca8c2e9b64daf7a6f61f69cca14ce90ecfe6b4fed5c275f037bfe11fb6d66e81276b74699e5755c8995c5698f6474dbab946600840d0037de44e58bcb06af1a347c05f4880688878098e844087edf7a9bb7292ff4df20debb8fa59166fdd02e401316e9ddeaa718e7e9818d1c3fdfdf8a132981bb3c14c2820c1bed0358ab0045809da6794a93108ebe249a574dfaebe51b2eeff0dbd3e59cfb06d8e5f29496888f5b77cdf8e48977f4b9cac320a7f89d2e812ffaacaff7ea292f9c42ba68616e00c11f66d725566f053680b0c068e774194304929c8c104694efd4b2bd3f29cdf5244b7f3ed33f9f56c]
private def fC02:List ℕ:=[
  0x97476f0c70f0f1382643b1e9315fe9570e795a695de,
  0x8de2e940e8bb16f1820be0075f93352e2b540145611,
  0x8cc769404d8bc3aba214a44ec86f4b6b0e8a907485f,
  0xd355bc320f35bbc02b42ce69673d1067acbe9deec4e,
  0x39df7517277b685130450df923affc21a93aabf61dc,
  0x63c174d500427065ed3969c16506f3fc4053480b2f0]
private def fS03:List ℕ:=[
  0x30428218106205804503102c01600b,
  0x30828218106205804503102c01600b,
  0x48428218106205804503102c01600b,
  0x48828218106205804503102c01600b,
  0x50228218106205804503102c01600b,
  0x50428218106205804503102c01600b,
  0x50828218106205804503102c01600b,
  0x70028218106205804503102c01600b,
  0xc0128218106205804503102c01600b,
  0xc0428218106205804503102c01600b,
  0xc0828218106205804503102c01600b,
  0xc8028218106205804503102c01600b,
  0xd0028218106205804503102c01600b,
  0xa8060118106205804503102c01600b,
  0xa8060218106205804503102c01600b,
  0xb0068018106205804503102c01600b]
private def fZ03:List ℕ:=[
  0xcf6f4b29e81fc4af5ca35cb49f75feaf590fced63c40d3d0cab019f3d76502a2ded08b7c992d29c17bac00c1a484a89a718b01cdf1beafcba6ee01d6b7716514512a90461498f6611f51e6070890de8a4f5c90dd9f5d2fec7735f40cd5ea03bad23c5e12bbf5c44cb32d2efe365edd2437255203e4dd8095d3ef1a9901f3beebda2ebac34a0dad390dad32c7b6d9c884dee07dfe357b97d5ad82917461c00101b8723a7dfde2a3a62b17b96865b449ffefa0d37ae99050d2fb2ea2cddf8e51f5ae20347b869d56b6cb016b8e7adbf548448a5c298f4f8955215b37365f87388fae9f2e1597837f57032d2910c3b71f4d30e744f72380d43cb9db0a54ceb32112f1d97e289aed47a91c6cd3832da7e8db89abdeb6792e3c0fc849ccb64abfaa505a7a369ed7a28f27f9db462ab5e048ecf56c,
  0xe25ad73813691a3bc11e372e226c0b513b3e357cb22d13b5fc99fc7307d2cc83d9d8ce961deb0f46141c86101d1b71d12cefe7cf3c02e835e9432bc05b32189ddaa65b74b0015a12434c04ffdeeb5d0bc98fe5e106243c63b1bf833112a27ca959a6cdf58f30c2848786b59658f57b31c240b09511f67c2440870fbbbdd7458ecf20584c05ce47049179fe8b9a60ae93678fe27b4d20eefe1f767a8a63f0985ac60c1d6fb3b1792ac4eaee621d54884dcdfdc75798839da8029c9d4e59234ffe18461147f28fb9c37e183b1af459ea3f0bf0dffb3ccf0f0ff55636f73bbf5c5d5fe7842af3d097c5f328e10587cc1a788412b56ac56eee4b9172f26e9c0a5f3f474679c8176b135cb7b601f854fb7b0123da3006ebe80b0af2b6b116cfb1d01ffb7f5d23e2bcd381533dafe4c64cbb717532636a92a77761,
  0xe5be488231694563c5b35b67ea2f9ef810f3ee0d4cff32ada2ccd34b56d3a1292533cfbac9a0fc3661add24d0f6e3f2f38851a396ae9028339f73b11977e1dff671960b806bb515e397553c479759913d2f52de3a2ac45506a90c495acd6e93649f667ed0e43d4288df420e649c143faaf63988e27f58a530d68ccc75ad6a703cf0d9afd1766a6e3de07f23749ca1ac455e50cbe17390d79ab42636ee0076c7621811f44b4d12d0cd41115d942d7ffb3437e78d5574026ad8a33b4746ae3bed7cccf03d351fe245e06cfa70862fcdae63960b6653b081907cec62c84348af945983a20c645730aa5bca77c444be80220575a3a13f326f4e538aa65245da2b4b906d9bcd7a46e31175e3b1962415185b18883cb9e64f111d8198ec1540379ed19,
  0xdbe57e504146c36a9cb0510de05f9b2a7170ad634a280453f31eaf32cc4d35f05bf783507c7f72e59f1384de3dac44118a04a1e4782d48bd40e395dd917eb7d951004b8185c680cbaab6320101c034eea62ce92ff2adb5108854b3c3ddfe362160b5a30da180418504a9279c765c8d095c56e9b9c5f14d1b2f2b1663e5fb8ce23a07ed25ed4b30e3b0d8a5411b77a24ef05f5f76154e4f462d342f6ecba1c0bfeb4abf396f4cb71571d65dee161445dae0400517cbabcd575f81ad70620d9f4e9659032ce87820ddf14ede92ecbf066f34daf5a506a39f6fabd9e56211ad9f928bc5a37cc03c962107b0dda3486eb56c,
  0xa620579a837bff57b4a9aded8e881bc012f38520a4e09cf6202001279dc479adbbe2c76f7fb662a39d06d8a64430098ad3febe795ba76189886d86674994b1a97e4939e48154d01ac875e229b39ce91106fa9eb98871940a08a49fd3250ff7333a150f2143afe40a94c7ff64b0c29fd45f18996ce752fd6b56ae75a7254c1f1cc97a0cb1229180d284a95edee40d54a7a9ffbb3429991c6650134ad01aa0dc835c3e3c858abebbc3ecfa8952beba1b59e1440a6f976cb9aa66753abef3edb629b2794daa94558119f313221de22ed82a5632a44a1aa77761,
  0xb81d6a5be188bae53ec4d629773a182400217d75ed3a3abc3ca92d236eccfacf4c8bf3ec0966386533e15cf726eadaadd45bd8a2e2268211bca40f7d499bc9892f36fac65ecba6b77611c2de0bd4048d93e072c46210ade7213a8093d8e3d093f4efccaf04ef90f0d00a10dce4477049edef47aca9f2b16fe0db36bef44005aff44919c9eac884e9b0e68fcfd2f98faaffb1a97034616b7e3bb0d06f695028c6fa91c53c50fd756c]
private def fC03:List ℕ:=[
  0x14fd7d931d57ae8d158a907a24c97436749db0e771,
  0xe35444fc224b13b686b8c80bfad7605e85a16b599,
  0x5d9584dc4a41fd8188ccd78ac8dfc27fb6ed702ca,
  0x8c86c2c44000d00a2193a1fd68c232b8e89818f08,
  0x644304ff0a124ad33356e2faedf63b64923b7bab9,
  0x9a0a22dbeefd5882a415957d17143044dd9b51eb9,
  0x1193ea93a8edb47380a6e8a421f141e241f788ada9,
  0x859c8d1d6268c8df2ccb3e280e47919b3d61781b9,
  0x28cfd39cb7e77650da2501bc764ac89cb2457e8ea,
  0x10c5733555e228e0a5920ab8508b2838c2c2bd07e6,
  0x1d49545ea9cbbf24e16e801009845e1a049275dc9,
  0x66b889d0b4fb8e8b4767ccc780a833884bd389047,
  0xf47ab031d163386f7ceae5c9ab735f043f357457a,
  0x149500895ac5381cfc0a73a7b5029d3c00a35baaf,
  0xeb522b9969c8abf3195a3f699b002fac33b0b1dbf,
  0x77bf8ac79be56b5b326daffba7be4e8dec0e6f842]
private def fS10:List ℕ:=[
  0x8b06205804503102c016]
private def fS11:List ℕ:=[
  0x18408b06205804503102c016,
  0x30108b06205804503102c016,
  0x30408b06205804503102c016,
  0x38008b06205804503102c016,
  0x70008b06205804503102c016]
private def fZ11:List ℕ:=[
  0x62878cd1e961c45f71b97fa5ffc7238283a22b29c16fd8471de30e1c02680a4a15b4b0f2d8ca976c488efb91d2f44e941845fa8fda7c23c93e115d3ae0c3a1c19e5a14b61d906223b5196c89f673281a424d5727b70292e986b64af7fa566e3e70fad7857c641997764c1f14cd907ca14aab6f3cc5a594e469042dcc9533b302ffdf52b0f3fbd362ca87307fc2a4d6f1d5193f861615a4870944561d04cfc995c008143f807f3bce7a1aad0c7d5363dc33ff64a7614e59c262eb41f6478a876ea7d7f134a31fd60d19b8ee7f8b4d7f568ad38541191732b9ceb6aebcc43797e3847b0c689fe948cfc98b4d3418bf756a1cbf4e58edd6e53943eb469f32ad4c4dcf4bd247d1729875ca3705d41afbe4a9f7e49338375eccccfa199018580eb994fd9b406bf8eaaab4dd5410525a52748eb791fd21dcdb82ac79ab101e71b35ff19b55890d9f0ef1e8f302bdf5d14a36e4269372375019f4e34a2bebe0c71531fc1aec018f6098ddc270aef8b148010d5511ea91af3be73f55d098b6785114f04ce2743511208cb108509f14b2319ab6237119230448ecf56c]
private def fS12:List ℕ:=[
  0x29018408b06205804503102c016,
  0x30118408b06205804503102c016,
  0x31018408b06205804503102c016,
  0x60118408b06205804503102c016,
  0x60418408b06205804503102c016,
  0x61018408b06205804503102c016,
  0x68018408b06205804503102c016,
  0x70018408b06205804503102c016,
  0xe0018408b06205804503102c016,
  0x50230108b06205804503102c016,
  0x50430108b06205804503102c016,
  0x58030108b06205804503102c016,
  0xc0130108b06205804503102c016,
  0xc0230108b06205804503102c016,
  0xc0430108b06205804503102c016,
  0xc8030108b06205804503102c016,
  0xd0030108b06205804503102c016,
  0x51030408b06205804503102c016,
  0x58030408b06205804503102c016,
  0xc0430408b06205804503102c016,
  0xc1030408b06205804503102c016,
  0xc8030408b06205804503102c016,
  0xd0030408b06205804503102c016,
  0xc8038008b06205804503102c016,
  0xd0038008b06205804503102c016]
private def fZ12:List ℕ:=[
  0x97922e05b35bbbda45981e0d45dd434d1d3b90487559f67d7ed0418730e8b25cce016660eca678e0888d7565820ce837fd5dc840fa43ec3ceabbcac1442d5ef34624d3ebeada14a92ba70d922d807213dcea2ec53af58fc196a0d205779a8a493bbb15c0c95e2280cd95ee727aad5133e0ed6bf1fc2f26c50b36f656cf8bead19b5547086afe70b46956783e49d02b0c2fe1be496576dd5f67dff186d021f3775b677d00c213b19599a4b3dcc50d30e31f025736c4558cb9ceb27ae2a928fba880485e1a71579b39289bdc288d518828ee65c65c4b6b38303a64d9314da13e6b7f85c06622380e57d2632fe9e8502d541a23f372d861b6e8d7bcc28bf5f6604b21c43a9f742fa5f3d9b1fc3902575eb39e236320983b4889c1c454f2a3ac0393c012ee56b90f83852dfa7e1c5c943a107e5ffa42e7d5722ac0e45febe931a2a37225694be9a348ecf56c,
  0x11a8f86848a887201ed23374522179cd07f380a7f35218b64cfa1669c07e28dcc160087a5d4bdcd350a9c556d949717c941dd9cb7143bf17b96546b3a3e20a22e344b88906ecb6812ad111483085326ac65872f8cd395d6d728a431b1311a4db3dc796a9d5669a564d94fce8ba74bd93752b05682f5dec161f865fec357374608f3e7614f14c8635a2d30a58e07addb526300b5761641a464b3ce0cf38a620d0785968387df1e512d31d97076d517642f4c9a2ce431267b55dc94b1cc68c4e7dee431653f9aca88730c1f5ee2c2a975c3a5a5522155f67ced257d5700f281391e1957bceee62387ec6c50aa0d58c9cc3e04bd86aaf36b9fe3d790d3c7daa55eb68138fc297e9b1d36d3ed48ad04eb1e6371378ae0500e3861f40a8cbe737e070d3ec16fb84c1087ad559c6d0e19537321f6bfc6bb6499c2f95516f9ba8d392b2039ecf56c,
  0x1741dd443872fc8999c5c537c93d0240506c52eca30ac01b0aa12b5e0af484bb6b93ef32426902627f08054f990e4ffd4317625469b9dadccdff2504e6a4a3c7c34fdec6b6d255abc49e008ba0b8f6b9f31cf8f23cfb0347147cc5b371e331808aa71f851fe5704740f25c066d13e76406964f210f4dfc8ace07970d7f6d014f37151c85ef39aa57980625d285b8edcbd2e712698203995fba76e32168a52a1f0491e29f11801ac1385c07fa4dcf0251683f1310087c90f0b8aec1bbd6f0c9b607a63dc798910e86b9609707fa09b500c161709e7646834ef97ebf1a7b3ed32cac441f5e822e80eab972af30cec68d0e3d81efdeb9e3a507d4e50d42eb216cd12dbc503b9c1cd809a4ae212afe42bc38f798a37f6f005e54687bd781ef7838f233a20628522794b4761898b32e5beb8fe93227adf2ac2908c,
  0x174e6a9bbb8f5d30991da50301d377021e5fdbf782cadb571c307d96abb9a0a39541cafe5adc5d4a9a5a87c06829fea23db1fd15dc500ecf845cad36c021793ae56eb1cdb7845a1f45fe745e8c4e3fec7c57c7fb5af91eab3c98b2d2a3d2582dfe5b03400928a1ace75077f48ffa154148a18aa81b6140cc370419c51a4ed9e336d60019442a8254738831ea810627880ec687fb3febfc180906d922e6a2ad3d44cdff67f20709f550fa440f37c2406fb09e223362b9b301d744e3046771785b57583d32cce5cd1c94808b65aadd418706bdcefce25f42ecde6b0080de59da0279af5fcb319868f56196e54a34fe68ac6398b4d6d7c7ca148b7ef48f849acbb90b5ca3d64dd74394311d61792e640f39066f9f56c,
  0x155528f26e71bc1827ffdf373042dc13a360887e4b4320d70587309d7dbf724aab7e715418100e943aca08b4a634b80c183394fa7c8995223273759c0fddd76fe23a0f1158c01249d940a0404aa45e2b87747f3e1cfa65db149008c6108a8b3e54fe8bfab69ebea1cdd2900ac78b8775f6ac6ebe7db20442112ad286fdfe85d4f2c3b9c62c56928b7bee3c763e191f866f8951aadea63b99bfe8c3f409babf75e00a022f2fbab190afce27d295045a5e9181d2ec1a9bfa7417f44b4ab765424c6d7b14cced82a9ad2a611715be6fd33cde2df6eeb70c95995628ee786fbf248eddc79d8a42a008f4535f95bc7dfecf56c]
private def fC12:List ℕ:=[
  0x13bf1f1d257b8dfae25a1bc1f97459f9e8af3ecc,
  0x16e0c7b9746fbb3ef533e97a683ffa2bc551cdf21,
  0x1e1bf1b6b5c595527eb35ccee811658bafba20ce4,
  0x1cb1c0856d54b635b257f5b1e075a3329cf72fd59,
  0x42dbda617de0dcecc6a2a1f845175cfd40ca3df8,
  0x145e8e540cf93a1e20c6a3532a33abf02d25aa32f,
  0x18c2138d3d5429e9d810ccc6e9c2220d4d35a3fab,
  0x17c1dd165f3541aabc98fac08fe4d484adf21b5d6,
  0x2931bd78233b78d3116256b8323d35612d4e72d5,
  0x81a050b9555d741ed972ee60e2454ba3d641f594,
  0x199c6cf49d4634a9a0faa3bae5f8d2425853dad51,
  0x10f164c544116f553e8b423e128aed2a91a2e16a1,
  0x13bf915bfe63b45037f9aa0e0c1efffa280788738,
  0xdd59e3d857c99712738e02c6eb0b9cd2bbc02f99,
  0x159318873ccdf1bb2a1a2ec4cc92254798e92dc5,
  0x15b35d9ff7045ffbefb8ae75218c8b20a1d2abd1,
  0x1510573f642bd4a0a7a96fe5b5e4feb15aa6d2d51,
  0xbba94d2073e52165b9e1340477509dcfab395e13,
  0x1b6aca411aeaa432b2820abc057cdf60d52ef025b,
  0x1c5294c0157ab927266c1285acb81cc28ba44a97b,
  0x14a5942f1c744a90427f7abf4ecbea9128d5e31c7,
  0xa528dee496716b35789b5e74b0b3a679e0782bff,
  0x1c52166ecd3452df14fd30693bacbb0dfe554fd2a,
  0x2166d556f07bdd13a9b8b47897d90046cbfad718f,
  0x22c90a639af3a2b61cc56f41a7ed90a50bca05981]
set_option maxHeartbeats 1000000 in
private theorem seed0:seed 0=sys (unpack 7 0x6205804503102c01600b):=by
 decide+kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step01:audit fS00 fZ01 (steps 7 fS01):=by
 decide+kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step02:audit fS01 fZ02 (steps 8 fS02):=by
 decide+kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem paint02:audit fS02 fC02 (colors 9):=by
 decide+kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step03:audit fS02 fZ03 (steps 9 fS03):=by
 decide+kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem paint03:audit fS03 fC03 (colors 10):=by
 decide+kernel
set_option maxHeartbeats 1000000 in
private theorem seed1:seed 1=sys (unpack 7 0x8b06205804503102c016):=by
 decide+kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step11:audit fS10 fZ11 (steps 7 fS11):=by
 decide+kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem step12:audit fS11 fZ12 (steps 8 fS12):=by
 decide+kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem paint12:audit fS12 fC12 (colors 9):=by
 decide+kernel
private theorem complete{u:V} {K H:Family} {s:ℕ}
  (hn:∃e:Equiv.Perm V,e u=12∧K.image (Finset.map e.toEmbedding)=seed s)
  (hk:(s≤ 1∧H.card=2)∨(s=0∧H.card=3))
  (ht:∀x∈H,x.card=3∧u∉x∧x∉K)
  (hl:∀a∈K∪H,∀b∈K∪H,a≠b → (a∩b).card≤ 1)
  (X:Block):paintable (insert X (K∪H)):=by
 obtain⟨e,he,heq⟩:=hn
 by_cases hs:s=0
 ·rw[hs,seed0]at heq
  have p:represented u K 7 fS00:=⟨0x6205804503102c01600b,by simp[fS00],e,he,heq⟩
  have q:=advance (advance (stage0 p) step01) step02
  rcases hk with⟨_,h⟩|⟨_,h⟩
  ·exact solved (q H h ht hl) paint02 X
  ·exact solved (advance q step03 H h ht hl) paint03 X
 ·have h':s=1∧H.card=2:=by omega
  rw[h'.1,seed1]at heq
  have p:represented u K 7 fS10:=⟨0x8b06205804503102c016,by simp[fS10],e,he,heq⟩
  have q:=advance (advance (stage0 p) step11) step12
  exact solved (q H h'.2 ht hl) paint12 X
private theorem restrict_colors(L:Family) (hsize:∀a∈L,2≤ a.card)
  (hlin:∀a∈L,∀b∈L,a≠b → (a∩b).card≤ 1)
  (hp:paintable (L.filter fun b=> 3≤ b.card)):
  ∃c:L → Fin 13,∀A B:L,A≠B → (A.val∩B.val).Nonempty → c A≠c B:=by
 let H:=L.filter fun b=> 3≤ b.card
 obtain⟨c,hc⟩:=hp
 have cov (a:Block) (ha:a∈L):
   a∈H∪((univ.powersetCard 2).filter fun z=>∀b∈H,¬z⊆b):=by
  by_cases h3:3≤ a.card
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,h3⟩)
  have h2:a.card=2:=by have:=hsize a ha;omega
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
   ⟨Finset.subset_univ _,h2⟩,?_⟩)
  intro b hb hab
  obtain⟨hL,hB⟩:=Finset.mem_filter.mp hb
  have hne:a≠b:=fun h=> h3 (h.symm▸hB)
  have h:=hlin a ha b hL hne
  rw[Finset.inter_eq_left.mpr hab,h2]at h
  omega
 exact⟨fun A=> c A.1,fun A B h=> hc _ _ (cov _ A.2) (cov _ B.2)
  (fun he=> h (Subtype.ext he))⟩
end E19TwelveFano
open E19TwelveFano in
theorem sub_H2:OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2:=by
 classical
 intro L hsize hlin _ _ _ _ u P Q eP B hu hW hd hP hQ hB _ hline _ hcost _ hno
 let W:=L.filter fun b=> 3≤ b.card
 let K:=Finset.univ.image B
 let X:=W \ K
 let s:=∑c:Fin 7,(B c∩Q).card
 have hK:K⊆W:=by
  intro b hb
  obtain⟨c,_,rfl⟩:=Finset.mem_image.mp hb
  exact hB c
 have hX (x:Block) (hx:x∈X):3≤ x.card:=
  (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
 have hsub (i:Fin 7):B i⊆P∪Q:=by
  rw[← hW]
  exact fun _ h=> Finset.mem_biUnion.mpr ⟨B i,hB i,h⟩
 have hu':u∉P∪Q:=by rwa[← hW]
 apply restrict_colors L hsize hlin
 have done (q:Block) (hq:q∈X)
   (hk:(s≤ 1∧(X.erase q).card=2)∨(s=0∧(X.erase q).card=3))
   (ht:∀x∈X.erase q,x.card=3):paintable W:=by
  have hs:s≤ 1:=by omega
  have hn:=normalize_seed u P Q eP B hu' hd hP hQ hsub hline hs
  have heq:K∪X=W:=Finset.union_sdiff_of_subset hK
  have hf:K∪X.erase q⊆W:=
   (Finset.union_subset_union (Finset.Subset.refl K) (Finset.erase_subset q X)).trans heq.subset
  have htr (x:Block) (hx:x∈X.erase q):x.card=3∧u∉x∧x∉K:=by
   obtain⟨hwa,hnk⟩:=Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)
   exact⟨ht x hx,fun h=> hu (Finset.mem_biUnion.mpr ⟨x,hwa,h⟩),hnk⟩
  have hL (a:Block) (ha:a∈K∪X.erase q):a∈L:=
   (Finset.mem_filter.mp (hf ha)).1
  have h:=complete hn hk htr (fun a ha b hb=> hlin a (hL a ha) b (hL b hb)) q
  change paintable (insert q (K∪X.erase q)) at h
  rw[← Finset.union_insert,Finset.insert_erase hq,heq]at h
  exact h
 rcases extra_shapes X s hX hcost hno with⟨hs,hc,ht⟩|⟨hs,hc,ht⟩|⟨hs,q,hq,_,hc,ht⟩
 ·obtain⟨q,hq⟩:=Finset.card_pos.mp (show 0< X.card by omega)
  exact done q hq (Or.inl ⟨hs,by rw[Finset.card_erase_of_mem hq,hc]⟩)
   (fun x hx=> ht x (Finset.mem_of_mem_erase hx))
 ·obtain⟨q,hq⟩:=Finset.card_pos.mp (show 0< X.card by omega)
  exact done q hq (Or.inr ⟨hs,by rw[Finset.card_erase_of_mem hq,hc]⟩)
   (fun x hx=> ht x (Finset.mem_of_mem_erase hx))
 ·exact done q hq (Or.inl ⟨by omega,hc⟩) ht
end
theorem OMA.solution:OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2:=
 OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.main sub_H1 sub_H2
