import OMAReductions.R_ramsey_number_odd_linked_double_stars_R1
import Mathlib
namespace OMA.P_ramsey_number_odd_linked_double_stars_R1_H2
open OMA.S_ramsey_number_odd_linked_double_stars SimpleGraph
open scoped Classical
open Finset (univ card_insert_le disjoint_biUnion_right biUnion_subset eq_univ_of_card insert_subset exists_max_image sum_union sum_comm card_filter sum_insert filter_union filter_insert insert_erase inter_eq_right)
open Finset renaming mem_of_mem_erase → mFE, mem_toList → mTL, mem_filter → mF, mem_sdiff → mS, mem_erase → mE, mem_image → mI, mem_union_left → mUL, mem_union_right → mUR, mem_union → mU, mem_inter → mIn, mem_insert_self → mIS, mem_insert_of_mem → mIO, mem_insert → mIs, mem_singleton → mSg, mem_univ → mUv, card_image_of_injective → cII, card_sdiff_of_subset → cSd, card_erase_of_mem → cEr, card_union_of_disjoint → cUD, card_insert_of_notMem → cIn, card_le_card → cLE, card_union_le → cUL, card_pos → cPs, one_lt_card → oLC, le_card_sdiff → lSd, exists_subset_card_eq → exS, disjoint_left → dL, filter_subset → fSb, subset_univ → sUv, nodup_toList → nTL, inter_subset_left → iSL, inter_subset_right → iSR, eq_of_subset_of_card_le → eSC, card_univ → cUv, length_toList → lTL, mem_biUnion → mBU, card_biUnion → cBU, filter_subset_filter → fSF, card_image_le → cIL, card_union_add_card_inter → cUAI, card_le_univ → cLU, card_singleton → cSg, disjoint_singleton_right → dSR, disjoint_insert_right → dIR, notMem_erase → nME, union_subset → uSb, erase_subset → eSb, union_sdiff_of_subset → uSd, sdiff_eq_empty_iff_subset → sES, add_sum_erase → aSE, sum_add_distrib → sAD, sum_le_sum → sLS, sum_congr → sCg, mem_Icc → mIc
open List (mem_flatMap mem_finRange toFinset_append getLast_cons_cons getLast_singleton prefix_rfl prefix_append idxOf_lt_length_iff getElem_idxOf length_flatMap length_eq_one_iff)
open List renaming mem_of_mem_erase → mOE, mem_of_mem_take → mOT, mem_of_mem_drop → mOD, mem_toFinset → mTF, getElem_append_left → gAL, getElem_append_right → gAR, getElem_cons_succ → gCS, getElem_cons_zero → gCZ, getElem_reverse → gRv, getElem_take → gTk, getElem_drop → gDr, getElem_ofFn → gFn, getElem_mem → gM, getElem_of_mem → gOM, nodup_iff_injective_getElem → nInj, toFinset_card_of_nodup → tFC, length_append → lAp, length_drop → lDr, length_take → lTk, length_reverse → lRv, length_ofFn → lFn, getLast_eq_getElem → gLE, head_eq_getElem → hGE, mem_append → mAp, mem_reverse → mRv, mem_ofFn → mFn, length_pos_of_ne_nil → lPN, nodup_append → nAp, nodup_cons → nCs, nodup_singleton → nSg, take_append_drop → tAD, eq_nil_of_length_eq_zero → eNL, length_cons → lCs, flatMap_cons → fMC, length_map → lMp, getElem_map → gMp, mem_cons → mCs, length_nil → lNl, mem_of_mem_tail → mOTl, exists_cons_of_ne_nil → eCN, drop_sublist → dSb, take_sublist → tSb, nodup_reverse → nRv, nodup_ofFn → nOF, not_mem_nil → nMN, getLast_append_of_ne_nil → gLA, head_append_of_ne_nil → hAp
private abbrev cFV {n} {a b : Fin n} (h : a=b):=congrArg Fin.val h
private abbrev nML:=@Nat.mod_eq_of_lt
private abbrev nAR:=@Nat.add_mod_right
private abbrev nDM:=@Nat.div_add_mod
private abbrev nAM:=@Nat.add_mul_mod_self_left
private abbrev nMS:=@Nat.mod_self
private abbrev nLt:=@Nat.mod_lt
private abbrev nSM:=@Nat.mod_eq_sub_mod
private abbrev nMM:=@Nat.mod_add_mod
private abbrev nAdM:=@Nat.add_mod
private abbrev nMdM:=@Nat.mod_mod
private abbrev aS {V} {G : SimpleGraph V} {u v : V} (h : G.Adj u v):=h.symm
private abbrev sG (V : Type*):=SimpleGraph V
private abbrev oL:=oddLinkedDoubleStar
private abbrev fI {α β : Sort*} (f : α→β):=Function.Injective f
private abbrev oSI {α : Type*} {a b : α} (h : some a=some b):=Option.some.inj h
private lemma cCS {n m p : ℕ} {V : Type} {G : sG V}
  (h : oL n m p ⊑ Gᶜ∨oL n m p ⊑ Gᶜᶜ) :
  oL n m p ⊑ G∨oL n m p ⊑ Gᶜ:=by
 rw [compl_compl] at h
 exact h.symm
private def IP {V : Type*} (G : sG V) (l : List V) : Prop :=
 l.Nodup∧∀ (i : ℕ) (hi : i+1 < l.length),G.Adj l[i] l[i+1]
private def IC {V : Type*} (G : sG V) (l : List V) : Prop :=
 3≤ l.length∧l.Nodup∧∀ (i : ℕ) (hi : i < l.length),G.Adj l[i] (l[(i+1)%l.length]'(nLt _ (by omega)))
private lemma iPNl {V : Type*} {G : sG V} : IP G [] :=
 ⟨List.nodup_nil,fun _ h=>by simp at h⟩
private lemma iPS {V : Type*} {G : sG V} (x : V) : IP G [x] :=
 ⟨nSg x,fun _ h=>by simp at h⟩
private lemma iPCT {V : Type*} {G : sG V} {l : List V}
  (hc : IC G l) {k : ℕ} (hk : k≤ l.length) : IP G (l.take k):=by
 refine ⟨hc.2.1.sublist (tSb k l),fun i hi=>?_⟩
 have hlen : (l.take k).length=k:=by simp [lTk,Nat.min_eq_left hk]
 have hi2 : i+1 < l.length:=by omega
 have hadj:=hc.2.2 i (by omega)
 simp [nML hi2] at hadj
 simpa [gTk] using hadj
private lemma iPR {V : Type*} {G : sG V} {l : List V}
  (hp : IP G l) : IP G l.reverse:=by
 refine ⟨nRv.mpr hp.1,fun i hi=>?_⟩
 rw [lRv] at hi
 rw [gRv,gRv]
 have hlt : l.length - 1 - (i+1)+1 < l.length:=by omega
 have h:=hp.2 (l.length - 1 - (i+1)) hlt
 have heq : l[l.length - 1 - (i+1)+1]'hlt=l[l.length - 1 - i]'(by omega):=by congr 1;omega
 rw [heq] at h
 exact aS h
private lemma iPDr {V : Type*} {G : sG V} {l : List V}
  (hp : IP G l) (k : ℕ) : IP G (l.drop k):=by
 refine ⟨hp.1.sublist (dSb k l),fun i hi=>?_⟩
 rw [lDr] at hi
 rw [gDr,gDr]
 simpa [Nat.add_assoc] using hp.2 (k+i) (by omega)
private lemma iPTk {V : Type*} {G : sG V} {l : List V}
  (hp : IP G l) (k : ℕ) : IP G (l.take k):=by
 refine ⟨hp.1.sublist (tSb k l),fun i hi=>?_⟩
 rw [lTk] at hi
 rw [gTk,gTk]
 exact hp.2 i (by omega)
private lemma iPA {V : Type*} {G : sG V} {l₁ l₂ : List V}
  (h₁ : IP G l₁) (h₂ : IP G l₂)
  (hdisj : ∀ x∈l₁,x∉l₂)
  (hlink : ∀ (hne₁ : l₁≠[]) (hne₂ : l₂≠[]),G.Adj (l₁.getLast hne₁) (l₂.head hne₂)) :
  IP G (l₁++l₂):=by
 refine ⟨nAp.mpr ⟨h₁.1,h₂.1,fun a ha b hb he=>hdisj a ha (he▸hb)⟩,fun i hi=>?_⟩
 rw [lAp] at hi
 by_cases hlt : i+1 < l₁.length
 · rw [gAL (by omega),gAL hlt]
   exact h₁.2 i hlt
 · by_cases heq : i+1=l₁.length
   · have hi_lt : i < l₁.length:=by omega
     have hne₁ : l₁≠[]:=by intro h;simp [h] at hi_lt
     have hne₂ : l₂≠[]:=by intro h;simp [h] at hi;omega
     rw [gAL hi_lt,gAR (by omega)]
     have hl1 : l₁[i]'hi_lt=l₁.getLast hne₁:=by rw [gLE];congr 1;omega
     have hl2 : l₂[i+1 - l₁.length]'(by omega)=l₂.head hne₂:=by rw [hGE];congr 1;omega
     rw [hl1,hl2];exact hlink hne₁ hne₂
   · rw [gAR (by omega),gAR (by omega)]
     simpa [show i+1 - l₁.length=i - l₁.length+1 by omega] using h₂.2 (i - l₁.length) (by omega)
private lemma iPC {V : Type*} {G : sG V} {x : V} {l : List V}
  (hp : IP G l) (hnot : x∉l)
  (hlink : ∀ (hne : l≠[]),G.Adj x (l.head hne)) : IP G (x::l):=by
 simpa using iPA (iPS x) hp
  (fun a ha=>by simp at ha;subst ha;exact hnot)
  (fun _ hne=>by simpa using hlink hne)
private lemma iPN {V : Type*} {G : sG V} {l : List V} {x : V}
  (hp : IP G l) (hnot : x∉l)
  (hlink : ∀ (hne : l≠[]),G.Adj (l.getLast hne) x) : IP G (l++[x]) :=
 iPA hp (iPS x)
  (fun a ha hb=>by simp at hb;subst hb;exact hnot ha)
  (fun hne _=>by simpa using hlink hne)
private lemma iPF {V : Type*} {G : sG V} {k : ℕ} (f : Fin k→ V)
  (hinj : fI f)
  (hadj : ∀ (i : ℕ) (hi : i+1 < k),G.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩)) :
  IP G (List.ofFn f) :=
 ⟨nOF.mpr hinj,fun i hi=>by
  simp [lFn] at hi;simp [gFn];exact hadj i hi⟩
private lemma iCF {V : Type*} {G : sG V} {k : ℕ} (hk : 3≤ k) (f : Fin k→ V)
  (hinj : fI f)
  (hadj : ∀ (i : ℕ) (hi : i < k),G.Adj (f ⟨i,hi⟩) (f ⟨(i+1)%k,nLt _ (by omega)⟩)) :
  IC G (List.ofFn f) :=
 ⟨by simp [hk],nOF.mpr hinj,fun i hi=>by
  simp [lFn] at hi;simp [lFn,gFn];exact hadj i hi⟩
private lemma iCP {V : Type*} {G : sG V} {l : List V}
  (hp : IP G l) (hlen : 3≤ l.length)
  (hclose : G.Adj (l[l.length - 1]'(by omega)) (l[0]'(by omega))) : IC G l:=by
 refine ⟨hlen,hp.1,fun i hi=>?_⟩
 by_cases hlt : i+1 < l.length
 · simpa [nML hlt] using hp.2 i hlt
 · have hi_eq : i=l.length - 1:=by omega
   have hmod : (i+1)%l.length=0:=by rw [show i+1=l.length by omega,nMS]
   rw [show l[i]'(by omega)=l[l.length - 1]'(by omega) by congr 1,
     show l[(i+1)%l.length]'(nLt _ (by omega))=l[0]'(by omega) by congr 1]
   exact hclose
private lemma iCGR {V : Type*} {l : List V} (r i : ℕ)
  (hpos : 0 < l.length) (hi : i < l.length) :
  (l.drop (r%l.length)++l.take (r%l.length))[i]'(by
   simp [lAp,lDr,lTk];omega) =
  l[(r+i)%l.length]'(nLt _ hpos):=by
 set k:=r%l.length
 have hk_lt : k < l.length:=nLt r hpos
 have hsub_case : ∀ h : ¬ k+i < l.length,(k+i)%l.length=k+i - l.length:=fun h=>by
  rw [nSM (by omega),nML (by omega)]
 have hmod : (r+i)%l.length=(k+i)%l.length:=by simp [k,nAdM]
 have heq_idx : l[(r+i)%l.length]'(nLt _ hpos)=l[(k+i)%l.length]'(nLt _ hpos):=by congr 1
 rw [heq_idx]
 by_cases h : k+i < l.length
 · have h1 : l[(k+i)%l.length]'(nLt _ hpos)=l[k+i]'h:=by congr 1;exact nML h
   rw [h1,gAL (by simp [lDr];omega),gDr]
 · have hsub:=hsub_case h
   have h1 : l[(k+i)%l.length]'(nLt _ hpos)=l[k+i - l.length]'(by omega):=by congr 1
   rw [h1,gAR (by simp [lDr];omega),gTk];congr 1;simp [lDr];omega
private lemma iCR {V : Type*} {G : sG V} {l : List V}
  (hc : IC G l) (r : ℕ) : IC G (l.drop (r%l.length)++l.take (r%l.length)):=by
 set k:=r%l.length
 have hpos : 0 < l.length:=by have:=hc.1;omega
 have hlen : (l.drop k++l.take k).length=l.length:=by simp [lAp,lDr,lTk];omega
 refine ⟨by rw [hlen];exact hc.1,?_,fun i hi=>?_⟩
 · have hnod : (l.take k++l.drop k).Nodup:=by simpa [tAD] using hc.2.1
   rw [nAp] at hnod ⊢
   exact ⟨hnod.2.1,hnod.1,fun a ha b hb=>(hnod.2.2 b hb a ha).symm⟩
 · have hi' : i < l.length:=by omega
   have h1:=iCGR (l:=l) r i hpos hi'
   have h2 : (l.drop k++l.take k)[(i+1)%(l.drop k++l.take k).length]'(nLt _ (by omega))=
     l[(r+(i+1)%l.length)%l.length]'(nLt _ hpos):=by
    have hidx : (i+1)%(l.drop k++l.take k).length=(i+1)%l.length:=by rw [hlen]
    have ha : (l.drop k++l.take k)[(i+1)%(l.drop k++l.take k).length]'(nLt _ (by omega))=
      (l.drop k++l.take k)[(i+1)%l.length]'(by rw [hlen];exact nLt _ hpos):=by congr 1
    rw [ha];exact iCGR (l:=l) r ((i+1)%l.length) hpos (nLt _ hpos)
   rw [h1,h2]
   have heq : (r+(i+1)%l.length)%l.length=((r+i)%l.length+1)%l.length:=by
    rw [Nat.add_mod_mod,nMM,Nat.add_assoc]
   rw [show l[(r+(i+1)%l.length)%l.length]'(nLt _ hpos)=l[((r+i)%l.length+1)%l.length]'(nLt _ hpos) by congr 1]
   exact hc.2.2 ((r+i)%l.length) (nLt _ hpos)
private lemma iCMR {V : Type*} {l : List V} (r : ℕ) (x : V) :
  x∈l.drop (r%l.length)++l.take (r%l.length)↔x∈l:=by
 rw [mAp,or_comm, ← mAp,tAD]
private lemma iCRv {V : Type*} {G : sG V} {l : List V}
  (hc : IC G l) : IC G l.reverse:=by
 have hpos : 0 < l.length:=by have:=hc.1;omega
 refine ⟨by simpa using hc.1,nRv.mpr hc.2.1,fun i hi=>?_⟩
 rw [lRv] at hi
 rw [gRv,gRv]
 by_cases hlast : i+1 < l.length
 · have hidx : (i+1)%l.reverse.length=i+1:=by rw [lRv];exact nML hlast
   have h:=hc.2.2 (l.length - 2 - i) (by omega)
   rw [show l[l.length - 1 - i]'(by omega)=l[l.length - 2 - i+1]'(by omega) by congr 1;omega,
     show l[l.length - 1 - (i+1)%l.reverse.length]'(by omega)=l[l.length - 2 - i]'(by omega) by congr 1;rw [hidx];omega]
   have h2 : l[(l.length - 2 - i+1)%l.length]'(nLt _ hpos)=l[l.length - 2 - i+1]'(by omega):=by congr 1;exact nML (by omega)
   rw [h2] at h;exact aS h
 · have hi_eq : i=l.length - 1:=by omega
   have hmod : (i+1)%l.reverse.length=0:=by rw [lRv,show i+1=l.length by omega,nMS]
   have h:=hc.2.2 (l.length - 1) (by omega)
   have h2 : l[(l.length - 1+1)%l.length]'(nLt _ hpos)=l[0]'(by omega):=by congr 1;rw [show l.length - 1+1=l.length by omega,nMS]
   rw [h2] at h
   rw [show l[l.length - 1 - i]'(by omega)=l[0]'(by omega) by congr 1;omega,
     show l[l.length - 1 - (i+1)%l.reverse.length]'(by omega)=l[l.length - 1]'(by omega) by congr 1;rw [hmod];omega]
   exact aS h
private lemma cIA {V : Type*} {G : sG V} {C M : List V}
  (hC : IC G C) (hM : IP G M) (hMne : M≠[])
  {a b : ℕ} (ha : a < C.length) (hb : b < C.length) (hab : a≠b)
  (hdisj : ∀ z∈M,z∉C)
  (h1 : G.Adj (C[b]'hb) (M.head hMne)) (h2 : G.Adj (M.getLast hMne) (C[a]'ha)) :
  let d:=(b+C.length - a)%C.length
  ∃ C' : List V,IC G C' ∧C'.length=d+1+M.length:=by
 intro d
 have hpos : 0 < C.length:=by have:=hC.1;omega
 have hd_lt : d < C.length:=nLt _ hpos
 let Cr:=C.drop (a%C.length)++C.take (a%C.length)
 have hCr : IC G Cr:=iCR hC a
 have hCrl : Cr.length=C.length:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
 let seg:=Cr.take (d+1)
 have hsegl : seg.length=d+1:=by simp [seg,lTk];omega
 have hget : ∀ i (hi : i < d+1),seg[i]'(by omega)=C[(a+i)%C.length]'(nLt _ hpos):=fun i hi=>by
  dsimp [seg,Cr];rw [gTk,iCGR _ _ hpos (by omega)]
 have h0 : seg[0]'(by omega)=C[a]'ha:=by simpa [nML ha] using hget 0 (by omega)
 have hl : seg[d]'(by omega)=C[b]'hb:=by
  rw [hget d (by omega)];congr 1
  by_cases hle : a≤ b
  · have : d=b - a:=by dsimp [d];rw [show b+C.length - a=(b - a)+C.length by omega,nAR,nML (by omega)]
    rw [this,show a+(b - a)=b by omega,nML hb]
  · have : d=b+C.length - a:=by dsimp [d];exact nML (by omega)
    rw [this,show a+(b+C.length - a)=b+C.length by omega,nAR,nML hb]
 have hCp : IP G (seg++M):=iPA (iPCT hCr (by omega)) hM
  (fun z hz1 hz2=>hdisj z hz2 ((iCMR a z).mp (mOT hz1)))
  (fun _ _=>by rw [gLE];simp [hsegl,hl];exact h1)
 have hCl : (seg++M).length=d+1+M.length:=by simp [hsegl]
 have hlen3 : 3≤(seg++M).length:=by
  have:=lPN hMne
  have : 1≤ d:=by
   by_contra hc;have h0' : d=0:=by omega
   by_cases hle : a≤ b
   · have : d=b - a:=by dsimp [d];rw [show b+C.length - a=(b - a)+C.length by omega,nAR,nML (by omega)]
     omega
   · have : d=b+C.length - a:=by dsimp [d];exact nML (by omega)
     omega
  omega
 refine ⟨seg++M,iCP hCp hlen3 (by
  have:=lPN hMne
  rw [show (seg++M)[(seg++M).length - 1]'(by omega)=M.getLast hMne by
     rw [gLE,gAR (by rw [hsegl,hCl];omega)];congr 1;rw [hsegl,hCl];omega,
    gAL (by omega),h0];exact h2),hCl⟩
private lemma cCA {V : Type*} {G : sG V} {C M : List V}
  (hC : IC G C) (hM : IP G M)
  {a b : ℕ} (ha : a < b) (hb : b < C.length) {x : V}
  (hxC : x∉C) (hxM : x∉M) (hMC : ∀ z∈M,z∉C)
  (hxa : G.Adj x (C[a]'(by omega))) (hxb : G.Adj x (C[b]'(by omega)))
  (hlink : ∀ (_hne : M=[]),G.Adj (C[(b+1)%C.length]'(nLt _ (by have:=hC.1;omega))) (C[a+1]'(by omega)))
  (hlink1 : ∀ (hne : M≠[]),G.Adj (C[(b+1)%C.length]'(nLt _ (by have:=hC.1;omega))) (M.head hne))
  (hlink2 : ∀ (hne : M≠[]),G.Adj (M.getLast hne) (C[a+1]'(by omega))) :
  ∃ C' : List V,IC G C' ∧C'.length=C.length+1+M.length:=by
 set L:=C.length;have hpos : 0 < L:=by have:=hC.1;omega
 have hCinj:=nInj.mp hC.2.1
 let seg1:=(C.take (a+1)).reverse++(C.drop (b+1)).reverse
 let seg2:=(C.drop (a+1)).take (b - a)
 have hs1l : seg1.length=L - (b - a):=by simp [seg1,lTk,lDr];omega
 have hs2l : seg2.length=b - a:=by simp [seg2,lTk,lDr];omega
 have hnotC : ∀ z,z∈seg1∨z∈seg2→ z∈C:=fun z hz=>by
  simp [seg1,seg2,mAp,mRv] at hz
  rcases hz with (h | h) | h<;>[exact mOT h;exact mOD h;exact mOD (mOT h)]
 have hs1p : IP G seg1:=iPA
  (iPR (iPTk (by simpa using iPCT hC le_rfl) _))
  (iPR (iPDr (by simpa using iPCT hC le_rfl) _))
  (fun z h1 h2=>by
   obtain ⟨i,hi,rfl⟩:=gOM (mRv.mp h1)
   obtain ⟨j,hj,he⟩:=gOM (mRv.mp h2)
   simp [lTk] at hi;simp [lDr] at hj;rw [gTk,gDr] at he
   have:=cFV (hCinj (a₁:=⟨b+1+j,by omega⟩) (a₂:=⟨i,by omega⟩) he);dsimp at this;omega)
  (fun h1 h2=>by
   have h1' : (C.take (a+1)).reverse.getLast h1=C[0]'(by omega):=by
    rw [gLE,gRv];simp [lTk,gTk]
   have h2' : (C.drop (b+1)).reverse.head h2=C[L - 1]'(by omega):=by
    have hbl : b+1 < L:=by by_contra hc;simp [List.drop_eq_nil_of_le (by omega : C.length≤ b+1)] at h2
    rw [hGE,gRv];simp [lDr,gDr];congr 1;omega
   rw [h1',h2'];have:=hC.2.2 (L - 1) (by omega)
   have h0c : C[(L - 1+1)%C.length]'(nLt _ hpos)=C[0]'(by omega):=by
    congr 1;change (L - 1+1)%L=0;rw [show L - 1+1=L by omega,nMS]
   rw [h0c] at this;exact aS this)
 have hs2p : IP G seg2:=iPTk (iPDr (by simpa using iPCT hC le_rfl) _) _
 have hdisj12 : ∀ z∈seg1,z∉seg2:=fun z h1 h2=>by
  obtain ⟨j,hj,rfl⟩:=gOM h2;simp [seg2,lTk,lDr] at hj;rw [gTk,gDr] at *
  simp [seg1,mAp,mRv] at h1
  rcases h1 with h' | h'
  · obtain ⟨i,hi,he⟩:=gOM h';simp [lTk] at hi;rw [gTk] at he
    have:=cFV (hCinj (a₁:=⟨i,by omega⟩) (a₂:=⟨a+1+j,by omega⟩) he);dsimp at this;omega
  · obtain ⟨i,hi,he⟩:=gOM h';simp [lDr] at hi;rw [gDr] at he
    have:=cFV (hCinj (a₁:=⟨b+1+i,by omega⟩) (a₂:=⟨a+1+j,by omega⟩) he);dsimp at this;omega
 have hs1_0 : seg1[0]'(by omega)=C[a]'(by omega):=by
  dsimp [seg1];rw [gAL (by simp [lTk];omega),gRv];simp [lTk,gTk];congr 1;omega
 have hs1_last : seg1[seg1.length - 1]'(by omega)=C[(b+1)%L]'(nLt _ hpos):=by
  by_cases hbl : b+1=L
  · have hd0 : (C.drop (b+1)).reverse=[]:=by simp [List.drop_eq_nil_of_le (by omega : L≤ b+1)]
    dsimp [seg1];rw [gAL (by simp [lTk,hd0];omega),gRv]
    simp [lTk,gTk,hbl];congr 1;omega
  · dsimp [seg1];rw [gAR (by simp [lTk,lDr];omega),gRv]
    simp [lTk,lDr,gDr,nML (by omega : b+1 < L)];congr 1;omega
 have hs2_0 : seg2[0]'(by omega)=C[a+1]'(by omega):=by simp [seg2,gTk,gDr]
 have hs2_last : seg2[seg2.length - 1]'(by omega)=C[b]'(by omega):=by
  simp [seg2,gTk,gDr];congr 1;omega
 have hms2 : IP G (M++seg2):=iPA hM hs2p
  (fun z h1 h2=>hMC z h1 (hnotC z (Or.inr h2)))
  (fun hne _=>by rw [hGE,hs2_0];exact hlink2 hne)
 have hmid : IP G (seg1++(M++seg2)):=iPA hs1p hms2
  (fun z h1 h2=>(mAp.mp h2).elim (fun hm=>hMC z hm (hnotC z (Or.inl h1))) (hdisj12 z h1))
  (fun _ _=>by
   rw [gLE,hs1_last]
   by_cases hMnil : M=[]
   · subst hMnil;simp [List.nil_append];rw [hGE,hs2_0];exact hlink rfl
   · rw [hAp hMnil];exact hlink1 hMnil)
 let C' :=x::(seg1++(M++seg2))
 have hCp : IP G C' :=iPC hmid
  (fun h=>by
   simp [mAp] at h;rcases h with h1 | h2 | h3
   · exact hxC (hnotC x (Or.inl h1))
   · exact hxM h2
   · exact hxC (hnotC x (Or.inr h3)))
  (fun _=>by rw [hGE,gAL (by omega),hs1_0];exact hxa)
 have hCl : C'.length=L+1+M.length:=by simp [C',hs1l,hs2l];omega
 refine ⟨C',iCP hCp (by omega) (by
  have hlast : C'[C'.length - 1]'(by omega)=C[b]'(by omega):=by
   have h1 : C'[C'.length - 1]'(by omega)=C'[(seg1++(M++seg2)).length - 1+1]'(by simp [C',hs1l,hs2l];omega):=by congr 1;simp [C',hs1l,hs2l];omega
   rw [h1];dsimp [C'];rw [gAR (by simp [hs1l,hs2l];omega),gAR (by simp [hs2l];omega)]
   convert hs2_last using 2;simp only [hs1l,hs2l,lAp];omega
  rw [hlast];exact aS hxb),hCl⟩
private lemma iCB {V : Type*} {G : sG V}
  {A B : Finset V} {k : ℕ} (hk : 2≤ k) (hA : k≤ A.card) (hB : k≤ B.card)
  (hdisj : Disjoint A B) (hadj : ∀ a∈A, ∀ b∈B,G.Adj a b) :
  ∃ l : List V,IC G l∧l.length=2*k∧(∀ x∈l,x∈A∨x∈B) ∧
   (∀ (j : ℕ) (hj : 2*j < l.length),l[2*j]'hj∈A):=by
 obtain ⟨A',hA'sub,hA'card⟩:=exS hA
 obtain ⟨B',hB'sub,hB'card⟩:=exS hB
 let aL:=A'.toList
 let bL:=B'.toList
 have ha_len : aL.length=k:=by simp [aL,hA'card]
 have hb_len : bL.length=k:=by simp [bL,hB'card]
 let f : Fin (2*k)→ V:=fun i =>
  if i.val%2=0 then aL[i.val / 2]'(by omega) else bL[i.val / 2]'(by omega)
 have ha_mem : ∀ j (hj : j < k),aL[j]'(by omega)∈A:=fun j hj =>
  hA'sub (mTL.mp (gM _))
 have hb_mem : ∀ j (hj : j < k),bL[j]'(by omega)∈B:=fun j hj =>
  hB'sub (mTL.mp (gM _))
 have ha_inj:=nInj.mp (show aL.Nodup from nTL A')
 have hb_inj:=nInj.mp (show bL.Nodup from nTL B')
 have hfinj : fI f:=fun i j hij=>by
  ext;dsimp [f] at hij
  by_cases h1 : i.val%2=0<;>by_cases h2 : j.val%2=0
  · simp [h1,h2] at hij
    have:=cFV (ha_inj (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij)
    dsimp at this;omega
  · simp [h1,h2] at hij
    exact absurd (hij▸hb_mem _ (by omega)) (dL.mp hdisj (ha_mem _ (by omega)))
  · simp [h1,h2] at hij
    exact absurd (hij.symm▸hb_mem _ (by omega)) (dL.mp hdisj (ha_mem _ (by omega)))
  · simp [h1,h2] at hij
    have:=cFV (hb_inj (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij)
    dsimp at this;omega
 have hcyc : IC G (List.ofFn f):=iCF (by omega) f hfinj fun i hi=>by
  dsimp [f]
  by_cases hp : i%2=0
  · have hnext : (i+1)%(2*k)=i+1:=nML (by omega)
    simp [hp,hnext,show (i+1)%2≠0 by omega,
     show (i+1) / 2=i / 2 by omega]
    exact hadj _ (ha_mem _ (by omega)) _ (hb_mem _ (by omega))
  · have hev : ((i+1)%(2*k))%2=0:=by
     by_cases hl : i+1=2*k
     · rw [hl,nMS]
     · rw [nML (by omega : i+1 < 2*k)];omega
    have hlt' : (i+1)%(2*k) < 2*k:=nLt _ (by omega)
    simp [hp,hev]
    exact aS (hadj _ (ha_mem _ (by omega)) _ (hb_mem _ (by omega)))
 exact ⟨List.ofFn f,hcyc,by simp,fun x hx=>by
  obtain ⟨i,rfl⟩:=mFn.mp hx;dsimp [f]
  split_ifs<;>[exact Or.inl (ha_mem _ (by omega));exact Or.inr (hb_mem _ (by omega))],
  fun j hj=>by simp [lFn] at hj;simp [gFn,f,show (2*j)%2=0 by omega];exact ha_mem j (by omega)⟩
private lemma bCp {n m p : ℕ} {V : Type} {G : sG V}
  (P : List V) (hP : IP G P) (hPlen : P.length=2*p+1)
  (L M : Finset V) (hL : n≤ L.card) (hM : m≤ M.card)
  (hLdisj : ∀ x∈L,x∉P) (hMdisj : ∀ x∈M,x∉P) (hLMdisj : Disjoint L M)
  (hLadj : ∀ x∈L,G.Adj (P[0]'(by omega)) x)
  (hMadj : ∀ x∈M,G.Adj (P[2*p]'(by omega)) x) :
  oL n m p ⊑ G:=by
 obtain ⟨L',hL'sub,hL'card⟩:=exS hL
 obtain ⟨M',hM'sub,hM'card⟩:=exS hM
 let lL:=L'.toList
 let mL:=M'.toList
 have hlL_len : lL.length=n:=by simp [lL,hL'card]
 have hmL_len : mL.length=m:=by simp [mL,hM'card]
 let φ : (Fin (2*p+1) ⊕ (Fin n ⊕ Fin m))→ V
  | .inl i=>P[i.val]'(by omega)
  | .inr (.inl x)=>lL[x.val]'(by omega)
  | .inr (.inr y)=>mL[y.val]'(by omega)
 have hP_inj:=nInj.mp hP.1
 have hlL_inj:=nInj.mp (show lL.Nodup from nTL L')
 have hmL_inj:=nInj.mp (show mL.Nodup from nTL M')
 have hφ_inj : fI φ:=by
  intro a b hab
  cases a with
  | inl i =>
   cases b with
   | inl j =>
    dsimp [φ] at hab
    have:=cFV (hP_inj (a₁:=⟨i.val,by omega⟩) (a₂:=⟨j.val,by omega⟩) hab)
    exact congrArg Sum.inl (Fin.ext this)
   | inr b' =>
    cases b' with
    | inl x=>dsimp [φ] at hab;exact absurd (hab▸gM _) (hLdisj _ (hL'sub (mTL.mp (gM _))))
    | inr y=>dsimp [φ] at hab;exact absurd (hab▸gM _) (hMdisj _ (hM'sub (mTL.mp (gM _))))
  | inr a' =>
   cases a' with
   | inl x =>
    cases b with
    | inl i=>dsimp [φ] at hab;exact absurd (hab.symm▸gM _) (hLdisj _ (hL'sub (mTL.mp (gM _))))
    | inr b' =>
     cases b' with
     | inl x' =>
      dsimp [φ] at hab
      have:=cFV (hlL_inj (a₁:=⟨x.val,by omega⟩) (a₂:=⟨x'.val,by omega⟩) hab)
      exact congrArg (fun z=>Sum.inr (Sum.inl z)) (Fin.ext this)
     | inr y =>
      dsimp [φ] at hab
      have h1:=hL'sub (mTL.mp (gM (l:=lL) (n:=x.val) (by omega)))
      have h2:=hM'sub (mTL.mp (gM (l:=mL) (n:=y.val) (by omega)))
      exact absurd (hab▸h1) (fun hh=>dL.mp hLMdisj hh h2)
   | inr y =>
    cases b with
    | inl i=>dsimp [φ] at hab;exact absurd (hab.symm▸gM _) (hMdisj _ (hM'sub (mTL.mp (gM _))))
    | inr b' =>
     cases b' with
     | inl x =>
      dsimp [φ] at hab
      have h1:=hL'sub (mTL.mp (gM (l:=lL) (n:=x.val) (by omega)))
      have h2:=hM'sub (mTL.mp (gM (l:=mL) (n:=y.val) (by omega)))
      exact absurd (hab.symm▸h1) (fun hh=>dL.mp hLMdisj hh h2)
     | inr y' =>
      dsimp [φ] at hab
      have:=cFV (hmL_inj (a₁:=⟨y.val,by omega⟩) (a₂:=⟨y'.val,by omega⟩) hab)
      exact congrArg (fun z=>Sum.inr (Sum.inr z)) (Fin.ext this)
 have hdir : ∀ u v : Fin (2*p+1) ⊕ (Fin n ⊕ Fin m),
   (match u,v with
    | .inl i,.inl j=>(pathGraph (2*p+1)).Adj i j
    | .inl i,.inr (.inl _)=>i=0
    | .inl i,.inr (.inr _)=>i=Fin.last (2*p)
    | _,_=>False)→ G.Adj (φ u) (φ v):=by
  intro u v h
  cases u with
  | inl i =>
   cases v with
   | inl j =>
    dsimp at h;rw [SimpleGraph.pathGraph_adj] at h
    rcases h with h | h
    · simpa [h] using hP.2 i.val (by omega)
    · exact aS (by simpa [h] using hP.2 j.val (by omega))
   | inr v' =>
    cases v' with
    | inl _=>dsimp at h;subst h;exact hLadj _ (hL'sub (mTL.mp (gM _)))
    | inr _=>dsimp at h;subst h;exact hMadj _ (hM'sub (mTL.mp (gM _)))
  | inr u' =>cases u'<;>cases v<;>dsimp at h
 exact ⟨⟨⟨φ,fun {u v} huv=>by
  change (SimpleGraph.fromRel _).Adj u v at huv;rw [SimpleGraph.fromRel_adj] at huv
  rcases huv.2 with h | h
  · exact hdir u v h
  · exact aS (hdir v u h)⟩,hφ_inj⟩⟩
private noncomputable def dIn {V : Type*} (G : sG V) (S : Finset V) (v : V) : ℕ :=
 (S.filter (G.Adj v)).card
private lemma dEq {V : Type*} (G : sG V) (S : Finset V) (v : V) [DecidablePred (G.Adj v)] :
  (S.filter (G.Adj v)).card=dIn G S v:=congrArg Finset.card (by ext z;simp)
private lemma degIn_compl_add {V : Type*} (G : sG V) (S : Finset V) (v : V) :
  dIn G S v+dIn Gᶜ S v=(S.erase v).card:=by
 have h1 : S.filter (G.Adj v)∪S.filter (Gᶜ.Adj v)=S.erase v:=by
  ext x;simp [mU,mF,mE,SimpleGraph.compl_adj]
  constructor
  · rintro (⟨hx,hadj⟩ | ⟨hx,hne,_⟩)
    · exact ⟨fun h=>G.loopless.irrefl v (h▸hadj),hx⟩
    · exact ⟨fun h=>hne h.symm,hx⟩
  · rintro ⟨hne,hx⟩
    by_cases hadj : G.Adj v x
    · exact Or.inl ⟨hx,hadj⟩
    · exact Or.inr ⟨hx,fun h=>hne h.symm,hadj⟩
 have hdisj : Disjoint (S.filter (G.Adj v)) (S.filter (Gᶜ.Adj v)) :=
  dL.mpr fun x h1 h2=>(mF.mp h2).2.2 (mF.mp h1).2
 rw [dIn,dIn];convert (cUD hdisj).symm.trans (congrArg Finset.card h1)
private lemma dCN {V : Type*} (G : sG V) (S : Finset V) {v : V}
  (hv : v∉S) : dIn G S v+dIn Gᶜ S v=S.card:=by
 rw [degIn_compl_add,Finset.erase_eq_of_notMem hv]
private lemma dCM {V : Type*} (G : sG V) (S : Finset V) {v : V}
  (hv : v∈S) : dIn G S v+dIn Gᶜ S v=S.card - 1:=by
 rw [degIn_compl_add,cEr hv]
private lemma dMn {V : Type*} (G : sG V) {S T : Finset V} (h : S⊆T) (v : V) :
  dIn G S v≤ dIn G T v :=
 cLE (fSF _ h)
private lemma dDG {V : Type*} (G : sG V) (S T : Finset V) (v : V) :
  dIn G S v - T.card≤ dIn G (S \ T) v:=by
 have h : (S.filter (G.Adj v)) \ T⊆(S \ T).filter (G.Adj v):=by
  intro x hx;simp [mS,mF] at hx ⊢;exact ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
 exact (lSd T _).trans (cLE h)
private lemma dSS {V : Type*} (G : sG V) (S T : Finset V) :
  ∑ u∈S,dIn G T u=∑ v∈T,dIn G S v:=by
 simp only [dIn,card_filter];rw [sum_comm]
 refine sCg rfl fun v _=>sCg rfl fun u _=>?_
 by_cases h : G.Adj u v
 · simp [h,aS h]
 · simp [h,show ¬ G.Adj v u from fun hh=>h (aS hh)]
private lemma dUD {V : Type*} (G : sG V) {S T : Finset V}
  (hd : Disjoint S T) (v : V) : dIn G (S∪T) v=dIn G S v+dIn G T v:=by
 rw [dIn,dIn,dIn,filter_union]
 exact cUD (hd.mono (fSb _ _) (fSb _ _))
private lemma cNG {V : Type*} (G : sG V) (S : Finset V) (u v : V) :
  dIn G S u+dIn G S v - S.card≤(S.filter (fun x=>G.Adj u x∧G.Adj v x)).card:=by
 have hu:=fSb (G.Adj u) S
 have hv:=fSb (G.Adj v) S
 have h1:=cUAI (S.filter (G.Adj u)) (S.filter (G.Adj v))
 have h2 : (S.filter (G.Adj u)∪S.filter (G.Adj v)).card≤ S.card :=
  cLE (uSb hu hv)
 have h3 : S.filter (G.Adj u)∩S.filter (G.Adj v)=S.filter (fun x=>G.Adj u x∧G.Adj v x):=by
  ext x;simp [mIn,mF];tauto
 rw [h3] at h1;dsimp [dIn];omega
private lemma pCr {V : Type*} {G : sG V} {P : List V}
  (hP : IP G P) (hlen : 3≤ P.length)
  (hdeg : P.length ≤
   ((univ : Finset (Fin P.length)).filter (fun i=>G.Adj (P[0]'(by omega)) P[i.val])).card +
   ((univ : Finset (Fin P.length)).filter (fun j=>G.Adj (P[P.length - 1]'(by omega)) P[j.val])).card) :
  ∃ C : List V,IC G C∧C.length=P.length∧∀ x,x∈C↔x∈P:=by
 set L:=P.length
 let A:=(univ : Finset (Fin L)).filter (fun i=>G.Adj (P[0]'(by omega)) P[i.val])
 let B:=(univ : Finset (Fin L)).filter (fun j=>G.Adj (P[L - 1]'(by omega)) P[j.val])
 have h0_not : (⟨0,by omega⟩ : Fin L)∉A:=by
  simp [A,mF,mUv]
 have hlast_not : (⟨L - 1,by omega⟩ : Fin L)∉B:=by
  simp [B,mF,mUv]
 let f : Fin L→ Fin (L - 1):=fun i=>⟨i.val - 1,by omega⟩
 let g : Fin L→ Fin (L - 1):=fun j=>⟨if j.val < L - 1 then j.val else 0,by split_ifs<;>omega⟩
 have hXcard : (A.image f).card=A.card:=Finset.card_image_of_injOn fun a ha b hb hab=>by
  have ha0 : a.val≠0:=fun h=>h0_not ((show a=⟨0,by omega⟩ from Fin.ext h)▸ha)
  have hb0 : b.val≠0:=fun h=>h0_not ((show b=⟨0,by omega⟩ from Fin.ext h)▸hb)
  have hv:=cFV hab;dsimp [f] at hv;exact Fin.ext (by omega)
 have hYcard : (B.image g).card=B.card:=Finset.card_image_of_injOn fun a ha b hb hab=>by
  have hal : a.val < L - 1:=by
   by_contra hc;exact hlast_not ((show a=⟨L - 1,by omega⟩ from Fin.ext (by dsimp;omega))▸ha)
  have hbl : b.val < L - 1:=by
   by_contra hc;exact hlast_not ((show b=⟨L - 1,by omega⟩ from Fin.ext (by dsimp;omega))▸hb)
  have hv:=cFV hab;dsimp [g] at hv;simp [hal,hbl] at hv;exact Fin.ext hv
 have hnot_disj : ¬ Disjoint (A.image f) (B.image g):=fun hd=>by
  have hsum : (A.image f).card+(B.image g).card≤ Fintype.card (Fin (L - 1)):=by
   rw [← cUD hd];exact cLU _
  have hdeg' : L≤ A.card+B.card:=by convert hdeg
  simp [Fintype.card_fin] at hsum;rw [hXcard,hYcard] at hsum;omega
 obtain ⟨k,hkX,hkY⟩:=Finset.not_disjoint_iff.mp hnot_disj
 obtain ⟨i,hiA,hfi⟩:=mI.mp hkX
 obtain ⟨j,hjB,hgj⟩:=mI.mp hkY
 have hi0 : i.val≠0:=fun h=>h0_not ((show i=⟨0,by omega⟩ from Fin.ext h)▸hiA)
 have hjl : j.val < L - 1:=by
  by_contra hc;exact hlast_not ((show j=⟨L - 1,by omega⟩ from Fin.ext (by dsimp;omega))▸hjB)
 have hij : i.val=j.val+1:=by
  have h1:=cFV hfi;dsimp [f] at h1
  have h2:=cFV hgj;dsimp [g] at h2;simp [hjl] at h2;omega
 have hadj0 : G.Adj (P[0]'(by omega)) (P[j.val+1]'(by omega)):=by
  simpa [hij] using (mF.mp hiA).2
 have hadjL : G.Adj (P[L - 1]'(by omega)) (P[j.val]'(by omega)):=(mF.mp hjB).2
 let p1:=(P.take (j.val+1)).reverse
 let p2:=P.drop (j.val+1)
 have hp1_len : p1.length=j.val+1:=by simp [p1,lTk];omega
 have hClen : (p1++p2).length=L:=by simp [p2,lAp,hp1_len,lDr];omega
 have hdisj12 : ∀ x∈p1,x∉p2:=fun x hx1 hx2=>by
  have hnod : (P.take (j.val+1)++P.drop (j.val+1)).Nodup:=by simpa [tAD] using hP.1
  exact (nAp.mp hnod).2.2 x (mRv.mp hx1) x hx2 rfl
 have hCpath : IP G (p1++p2) :=
  iPA (iPR (iPTk hP _)) (iPDr hP _) hdisj12 fun hne1 hne2=>by
   have h1 : p1.getLast hne1=P[0]'(by omega):=by
    rw [gLE];dsimp [p1];rw [gRv]
    simp [lTk,gTk]
   have h2 : p2.head hne2=P[j.val+1]'(by omega):=by
    rw [hGE];dsimp [p2];rw [gDr]
   rw [h1,h2];exact hadj0
 have hCclose : G.Adj ((p1++p2)[(p1++p2).length - 1]'(by omega)) ((p1++p2)[0]'(by omega)):=by
  have h1 : (p1++p2)[(p1++p2).length - 1]'(by omega)=P[L - 1]'(by omega):=by
   rw [gAR (by omega)];dsimp [p2];rw [gDr];congr 1;rw [hClen,hp1_len];omega
  have h2 : (p1++p2)[0]'(by omega)=P[j.val]'(by omega):=by
   rw [gAL (by omega)];dsimp [p1];rw [gRv]
   simp [lTk,gTk];congr 1;omega
  rw [h1,h2];exact hadjL
 refine ⟨p1++p2,iCP hCpath (by omega) hCclose,hClen,fun x=>?_⟩
 simp [p1,p2,mAp,mRv];rw [← mAp,tAD]
private lemma xPI {V : Type*} {G : sG V} {S : Finset V}
  (P : List V) (hP : IP G P) (hPS : ∀ x∈P,x∈S) (hne : P≠[])
  (k : ℕ) (hdeg : ∀ v∈S,P.length+k - 1≤ dIn G S v) :
  ∃ Q : List V,IP G Q∧(∀ x∈Q,x∈S)∧P.length+k≤ Q.length∧P.IsPrefix Q:=by
 induction k generalizing P with
 | zero=>exact ⟨P,hP,hPS,by omega,prefix_rfl⟩
 | succ k ih =>
  let last:=P.getLast hne
  have hlast_mem : last∈S:=hPS last (List.getLast_mem hne)
  have hPcard : P.toFinset.card=P.length:=tFC hP.1
  have hpos : 0 < dIn G (S \ P.toFinset) last:=by
   have hsub : (S.filter (G.Adj last)) \ (P.toFinset.erase last)⊆(S \ P.toFinset).filter (G.Adj last):=by
    intro x hx;simp [mS,mF,mE] at hx ⊢
    exact ⟨⟨hx.1.1,fun hp=>by
     by_cases he : x=last
     · subst he;exact G.loopless.irrefl _ hx.1.2
     · exact hx.2 he hp⟩,hx.1.2⟩
   have hd:=hdeg last hlast_mem
   have hcard_er : (P.toFinset.erase last).card=P.length - 1:=by
    rw [cEr (mTF.mpr (List.getLast_mem hne)),hPcard]
   have hle:=lSd (P.toFinset.erase last) (S.filter (G.Adj last))
   have hle2:=cLE hsub
   have:=lPN hne;dsimp [dIn] at hd ⊢;omega
  obtain ⟨w,hw⟩:=cPs.mp hpos
  simp [mF,mS,mTF] at hw
  let P' :=P++[w]
  have hP'len : P'.length=P.length+1:=by simp [P']
  obtain ⟨Q,hQ,hQS,hQlen,hQpref⟩:=ih P' (iPN hP hw.1.2 (fun _=>hw.2))
   (fun x hx=>by simp [P',mAp] at hx;rcases hx with h | rfl<;>[exact hPS x h;exact hw.1.1])
   (by simp [P']) (fun v hv=>by rw [hP'len];have:=hdeg v hv;omega)
  exact ⟨Q,hQ,hQS,by rw [hP'len] at hQlen;omega,(prefix_append P [w]).trans hQpref⟩
private lemma eLP {V : Type*} [Fintype V] {G : sG V}
  {S : Finset V} (hS : S.Nonempty) :
  ∃ P : List V,IP G P∧(∀ x∈P,x∈S)∧P≠[] ∧
   ∀ Q : List V,IP G Q→(∀ x∈Q,x∈S)→ Q.length≤ P.length:=by
 let cands:=(Finset.Icc 1 S.card).filter fun k =>
  ∃ P : List V,IP G P∧(∀ x∈P,x∈S)∧P.length=k
 obtain ⟨v,hv⟩:=hS
 have hne : cands.Nonempty:=⟨1,mF.mpr
  ⟨mIc.mpr ⟨le_rfl,cPs.mpr ⟨v,hv⟩⟩,
   [v],iPS v,(fun x hx=>by simp at hx;subst hx;exact hv),rfl⟩⟩
 let m:=cands.max' hne
 obtain ⟨hmI,P,hP,hPS,hlen⟩:=mF.mp (Finset.max'_mem cands hne)
 have hm1 : 1 ≤ m := (mIc.mp hmI).1
 refine ⟨P,hP,hPS,by intro h;subst h;simp at hlen;omega,fun Q hQ hQS=>?_⟩
 by_cases hQne : Q=[]
 · subst hQne;simp
 · have hQpos : 1≤ Q.length:=lPN hQne
   have hQle : Q.length≤ S.card:=by
    rw [← tFC hQ.1]
    exact cLE (fun x hx=>hQS x (mTF.mp hx))
   rw [hlen]
   exact Finset.le_max' cands Q.length
    (mF.mpr ⟨mIc.mpr ⟨hQpos,hQle⟩,Q,hQ,hQS,rfl⟩)
private def HasPath {V : Type*} (G : sG V) (S : Finset V) (t : ℕ) : Prop :=
 ∃ P : List V,IP G P∧(∀ x∈P,x∈S)∧P.length=t
private lemma hasPath_of_ge {V : Type*} {G : sG V} {S : Finset V} {t : ℕ}
  {P : List V} (hP : IP G P) (hPS : ∀ x∈P,x∈S) (hge : t≤ P.length) : HasPath G S t :=
 ⟨P.take t,iPTk hP t,fun x hx=>hPS x (mOT hx),
  by simp [lTk,Nat.min_eq_left hge]⟩
private lemma gLk {V : Type*} {G : sG V} {W : Finset V}
  (qs : List V) (hqs : qs.Nodup) (hqW : ∀ q∈qs,q∉W) (hne : qs≠[])
  (hcomm : ∀ (i : ℕ) (hi : i+1 < qs.length),
   qs.length - 1≤(W.filter (fun x=>G.Adj qs[i] x∧G.Adj qs[i+1] x)).card) :
  ∃ P : List V,IP G P∧P.length=2*qs.length - 1 ∧
   (∀ h0 : 0 < P.length,P[0]'h0=qs[0]'(lPN hne)) ∧
   (∀ hl : P.length - 1 < P.length,P[P.length - 1]'hl=qs[qs.length - 1]'(by have:=lPN hne;omega)) ∧
   (∀ x∈P,x∈qs∨x∈W) ∧
   (P.toFinset∩W).card=qs.length - 1:=by
 have hbuild : ∀ (k : ℕ) (hk : k < qs.length),
   ∃ P : List V,IP G P∧P.length=2*k+1 ∧
    (∀ h0 : 0 < P.length,P[0]'h0=qs[0]'(by omega)) ∧
    (∀ hl : P.length - 1 < P.length,P[P.length - 1]'hl=qs[k]'hk) ∧
    (∀ x∈P,x∈qs.take (k+1)∨x∈W) ∧
    (P.toFinset∩W).card=k:=by
  intro k
  induction k with
  | zero =>
   intro hk
   exact ⟨[qs[0]'hk],iPS _,rfl,fun _=>rfl,fun _=>rfl,
    (fun x hx=>by simp at hx;subst hx;left;exact List.mem_iff_getElem.mpr ⟨0,by simp [lTk];omega,by rw [gTk]⟩),
    by simp [hqW _ (gM hk)]⟩
  | succ k ih =>
   intro hk
   obtain ⟨P,hP,hPlen,hP0,hPlast,hPmem,hPcard⟩:=ih (by omega)
   have hc:=hcomm k hk
   have hsub_pos : 0 < ((W.filter (fun x=>G.Adj qs[k] x∧G.Adj qs[k+1] x)) \ (P.toFinset∩W)).card:=by
    have:=lSd (P.toFinset∩W) (W.filter (fun x=>G.Adj qs[k] x∧G.Adj qs[k+1] x))
    omega
   obtain ⟨x,hx⟩:=cPs.mp hsub_pos
   have ⟨hxf,hxnot⟩:=mS.mp hx
   have ⟨hxW,hxadj1,hxadj2⟩:=mF.mp hxf
   have hx_not_P : x∉P:=fun h=>hxnot (mIn.mpr ⟨mTF.mpr h,hxW⟩)
   have hq_not_P : qs[k+1]'hk∉P:=fun h=>by
    rcases hPmem _ h with ht | hw
    · obtain ⟨j,hj,heq⟩:=gOM ht
      simp [lTk] at hj;rw [gTk] at heq
      have:=cFV ((nInj.mp hqs) (a₁:=⟨j,by omega⟩) (a₂:=⟨k+1,hk⟩) heq)
      dsimp at this;omega
    · exact hqW _ (gM hk) hw
   have hq_ne_x : qs[k+1]'hk≠x:=fun h=>hqW _ (gM hk) (h▸hxW)
   let P1:=P++[x]
   let P2:=P1++[qs[k+1]'hk]
   have hP1 : IP G P1:=iPN hP hx_not_P (fun _=>by
    rw [gLE,hPlast (by omega)];exact hxadj1)
   have hP2 : IP G P2:=iPN hP1
    (fun h=>by simp [P1,mAp] at h;rcases h with h' | rfl<;>[exact hq_not_P h';exact hq_ne_x rfl])
    (fun _=>by simp [P1,aS hxadj2])
   have hP2len : P2.length=2*(k+1)+1:=by simp [P2,P1,hPlen];omega
   refine ⟨P2,hP2,hP2len,?_,?_,?_,?_⟩
   · intro _;dsimp [P2,P1];rw [gAL (by simp),gAL (by omega),hP0 (by omega)]
   · intro _;dsimp [P2];rw [gAR (by simp [P1,hPlen])];simp [P1,hPlen]
   · intro y hy;simp [P2,P1,mAp] at hy
     rcases hy with h | rfl | rfl
     · rcases hPmem y h with ht | hw
       · left
         obtain ⟨j,hj,rfl⟩:=gOM ht
         simp [lTk] at hj;rw [gTk]
         exact List.mem_iff_getElem.mpr ⟨j,by simp [lTk];omega,by rw [gTk]⟩
       · right;exact hw
     · right;exact hxW
     · left;exact List.mem_iff_getElem.mpr ⟨k+1,by simp [lTk];omega,by rw [gTk]⟩
   · have heq : P2.toFinset∩W=insert x (P.toFinset∩W):=by
      ext y;simp [P2,P1,mIn,mTF,mIs]
      constructor
      · rintro ⟨rfl | rfl | hy,hyW⟩
        · exact Or.inl rfl
        · exact absurd hyW (hqW _ (gM hk))
        · exact Or.inr ⟨hy,hyW⟩
      · rintro (rfl | ⟨hy,hyW⟩)
        · exact ⟨Or.inl rfl,hxW⟩
        · exact ⟨Or.inr (Or.inr hy),hyW⟩
     rw [heq,cIn hxnot,hPcard]
 have hpos:=lPN hne
 obtain ⟨P,hP,hPlen,hP0,hPlast,hPmem,hPcard⟩:=hbuild (qs.length - 1) (by omega)
 exact ⟨P,hP,by omega,hP0,hPlast,
  fun x hx=>(hPmem x hx).imp mOT id,hPcard⟩
private lemma eGP {V : Type*} [Fintype V] (G : sG V) (S : Finset V)
  (t : ℕ) (ht : 2≤ t) (hno : ¬ HasPath G S t) :
  ∑ v∈S,dIn G S v≤(t - 2)*S.card:=by
 induction hn : S.card using Nat.strong_induction_on generalizing S with
 | h k ih =>
  by_cases hsmall : S.card≤ t - 1
  · calc ∑ v∈S,dIn G S v ≤ ∑ _v∈S,(S.card - 1):=sLS fun v hv=>(by have:=dCM G S hv;omega)
    _ = S.card*(S.card - 1):=by simp
    _ ≤ (t - 2)*S.card:=by rw [Nat.mul_comm];exact Nat.mul_le_mul_right S.card (by omega)
    _ = (t - 2)*k:=by rw [hn]
  · push Not at hsmall
    by_cases hlow : ∃ v∈S,2*dIn G S v≤ t - 2
    · obtain ⟨v,hv,hdv⟩:=hlow
      let S' :=S.erase v
      have hS'card : S'.card=S.card - 1:=cEr hv
      have hih:=ih S'.card (by omega) S'
       (fun ⟨P,hP,hPS,hl⟩=>hno ⟨P,hP,fun x hx=>mFE (hPS x hx),hl⟩) rfl
      have hsum_eq : ∑ u∈S,dIn G S u=∑ u∈S',dIn G S' u+2*dIn G S v:=by
       rw [← aSE S (fun u=>dIn G S u) hv]
       have hsub : ∑ u∈S',dIn G S u=∑ u∈S',dIn G S' u+∑ u∈S',(if G.Adj u v then 1 else 0):=by
        rw [← sAD]
        refine sCg rfl fun u _=>?_
        have : S=insert v S' :=(insert_erase hv).symm
        rw [dIn,dIn,this,filter_insert]
        by_cases h : G.Adj u v
        · simp only [h, ↓reduceIte,cIn (show v∉S'.filter (G.Adj u) from fun hm=>(mE.mp (mF.mp hm).1).1 rfl)]
        · simp [h]
       have hvdeg : ∑ u∈S',(if G.Adj u v then 1 else 0)=dIn G S v:=by
        rw [dIn,card_filter, ← aSE S _ hv]
        simp only [G.loopless.irrefl, ↓reduceIte,zero_add]
        refine sCg rfl fun u _=>by
         by_cases h : G.Adj u v
         · simp [h,aS h]
         · simp [h,show ¬ G.Adj v u from fun hh=>h (aS hh)]
       dsimp [S'] at hsub hvdeg ⊢;omega
      rw [hS'card,Nat.mul_sub_left_distrib,mul_one] at hih;rw [hsum_eq, ← hn]
      have:=Nat.le_mul_of_pos_right (t - 2) (by omega : 0 < S.card);omega
    · push Not at hlow
      by_cases ht2 : t=2
      · subst ht2;obtain ⟨v,hv⟩:=cPs.mp (by omega : 0 < S.card)
        obtain ⟨w,hw⟩:=cPs.mp (show 0 < (S.filter (G.Adj v)).card by have:=hlow v hv;dsimp [dIn] at this;omega)
        exact absurd ⟨[v,w],⟨by simp [show v≠w from fun h=>G.loopless.irrefl v (h▸(mF.mp hw).2)],
          fun i hi=>match i with | 0=>(mF.mp hw).2 | _+1=>by simp only [lCs,lNl] at hi;omega⟩,
          fun x hx=>by simp at hx;rcases hx with rfl | rfl<;>[exact hv;exact (mF.mp hw).1],rfl⟩ hno
      by_cases ht3 : t=3
      · by_cases hge2 : ∃ v∈S,2≤ dIn G S v
        · obtain ⟨v,hv,hdv⟩:=hge2
          obtain ⟨a,ha,b,hb,hab⟩:=oLC.mp (show 1 < (S.filter (G.Adj v)).card by dsimp [dIn] at hdv;omega)
          simp [mF] at ha hb
          have hva : v≠a:=fun h=>G.loopless.irrefl v (h▸ha.2)
          have hvb : v≠b:=fun h=>G.loopless.irrefl v (h▸hb.2)
          exact absurd ⟨[a,v,b],⟨by simp [hva.symm,hvb,hab],fun i hi=>by
           match i with
           | 0=>exact aS ha.2
           | 1=>exact hb.2
           | i+2=>simp only [lCs,lNl] at hi;omega⟩,
           (fun x hx=>by simp at hx;rcases hx with rfl | rfl | rfl<;>[exact ha.1;exact hv;exact hb.1]),
           by simp [ht3]⟩ hno
        · push Not at hge2
          calc ∑ v∈S,dIn G S v ≤ ∑ _v∈S,1:=sLS fun v hv=>by have:=hge2 v hv;omega
            _ = (t - 2)*k:=by simp [ht3,hn]
      · have ht4 : 4≤ t:=by omega
        have hdeg2 : ∀ v∈S,2≤ dIn G S v:=fun v hv=>by have:=hlow v hv;omega
        obtain ⟨v₀,hv₀⟩:=cPs.mp (by omega : 0 < S.card)
        let reach : V→ Prop:=fun w=>∃ p : List V,IP G p∧(∀ x∈p,x∈S) ∧
         ∃ (hne : p≠[]),p.head hne=v₀∧p.getLast hne=w
        let C:=S.filter reach
        have hv₀C : v₀∈C:=mF.mpr ⟨hv₀,[v₀],iPS v₀,
         (fun x hx=>by simp at hx;subst hx;exact hv₀),by simp,rfl,rfl⟩
        have hCno_edge : ∀ u∈C, ∀ w∈S \ C, ¬ G.Adj u w:=fun u hu w hw hadj=>by
         obtain ⟨_,p,hp,hpS,hne,hhead,hlast⟩:=mF.mp hu
         have hwS : w∈S:=(mS.mp hw).1
         have hw_not_p : w∉p:=fun hwp=>(mS.mp hw).2 (mF.mpr ⟨hwS,by
          let idx:=p.idxOf w
          have hidx : idx < p.length:=idxOf_lt_length_iff.mpr hwp
          refine ⟨p.take (idx+1),iPTk hp _,fun x hx=>hpS x (mOT hx),
           by simp;omega,
           by rw [hGE,gTk];rw [hGE] at hhead;exact hhead,
           by rw [gLE];simp [lTk,Nat.min_eq_left (by omega : idx+1≤ p.length),
            gTk,idx,getElem_idxOf hidx]⟩⟩)
         exact (mS.mp hw).2 (mF.mpr ⟨hwS,p++[w],
          iPN hp hw_not_p (fun _=>hlast▸hadj),
          (fun x hx=>by simp [mAp] at hx;rcases hx with h | rfl<;>[exact hpS x h;exact hwS]),
          by simp,by rw [hAp hne];exact hhead,by simp⟩)
        by_cases hdisc : (S \ C).Nonempty
        · let D:=S \ C
          have hsubC : C⊆S:=fSb _ _
          have hCcard_lt : C.card < k:=by
           have:=cSd hsubC;have:=cPs.mpr hdisc;omega
          have hDcard_lt : D.card < k:=by
           have:=cPs.mpr ⟨v₀,hv₀C⟩;have:=cSd hsubC;change D.card=S.card - C.card at this;omega
          have hihC:=ih C.card hCcard_lt C
           (fun ⟨P,hP,hPC,hl⟩=>hno ⟨P,hP,fun x hx=>hsubC (hPC x hx),hl⟩) rfl
          have hihD:=ih D.card hDcard_lt D
           (fun ⟨P,hP,hPD,hl⟩=>hno ⟨P,hP,fun x hx=>(mS.mp (hPD x hx)).1,hl⟩) rfl
          have hsplit : ∑ u∈S,dIn G S u=∑ u∈C,dIn G C u+∑ w∈D,dIn G D w:=by
           have hu : C∪D=S:=uSd hsubC
           rw [← hu,sum_union disjoint_sdiff_self_right]
           refine congrArg₂ (·+·) (sCg rfl fun u hu' =>?_) (sCg rfl fun w hw' =>?_)
           · dsimp [dIn];congr 1;ext w;simp [mF,mU]
             exact fun ha hwD=>absurd ha (hCno_edge u hu' w hwD)
           · dsimp [dIn];congr 1;ext u;simp [mF,mU]
             exact fun ha huC=>absurd (aS ha) (hCno_edge u huC w hw')
          have hcards : C.card+D.card=S.card:=by have:=cSd hsubC;change D.card=S.card - C.card at this;omega
          rw [hsplit];calc ∑ u∈C,dIn G C u+∑ w∈D,dIn G D w ≤ (t - 2)*C.card+(t - 2)*D.card:=Nat.add_le_add hihC hihD
            _ = (t - 2)*k:=by rw [← Nat.mul_add,hcards,hn]
        · rw [Finset.not_nonempty_iff_eq_empty] at hdisc
          have hCeq : C=S:=Finset.Subset.antisymm (fSb _ _)
           (sES.mp hdisc)
          obtain ⟨P,hP,hPS,hPne,hPmax⟩:=eLP (G:=G) ⟨v₀,hv₀⟩
          have hPL_lt : P.length < t:=by by_contra hc;exact hno (hasPath_of_ge hP hPS (by omega))
          have hN0 : S.filter (G.Adj (P[0]'(lPN hPne)))⊆P.toFinset:=fun w hw=>by
           simp [mF] at hw;rw [mTF];by_contra hwP
           have hle:=hPmax (w::P) (iPC hP hwP (fun _=>by rw [hGE];exact aS hw.2))
            (fun x hx=>by simp at hx;rcases hx with rfl | hx'<;>[exact hw.1;exact hPS x hx'])
           simp at hle
          have hPL_ge3 : 3≤ P.length:=by
           have h0deg:=hdeg2 _ (hPS _ (gM (l:=P) (n:=0) (lPN hPne)))
           have hsub : S.filter (G.Adj (P[0]'(lPN hPne))) ⊆
             P.toFinset.erase (P[0]'(lPN hPne)):=fun w hw =>
            mE.mpr ⟨fun h=>G.loopless.irrefl _ (h▸(mF.mp hw).2),hN0 hw⟩
           have hc:=cLE hsub
           rw [cEr (mTF.mpr (gM _)),
             tFC hP.1] at hc
           dsimp [dIn] at h0deg;omega
          have hNL : S.filter (G.Adj (P[P.length - 1]'(by omega)))⊆P.toFinset:=fun w hw=>by
           simp [mF] at hw;rw [mTF];by_contra hwP
           have hle:=hPmax (P++[w]) (iPN hP hwP (fun _=>by rw [gLE];exact hw.2))
            (fun x hx=>by simp [mAp] at hx;rcases hx with h | rfl<;>[exact hPS x h;exact hw.1])
           simp at hle
          have hcount : ∀ v,S.filter (G.Adj v)⊆P.toFinset →
            dIn G S v≤((univ : Finset (Fin P.length)).filter (fun i=>G.Adj v P[i.val])).card:=fun v hsub=>by
           have himg : ((univ : Finset (Fin P.length)).filter (fun i=>G.Adj v P[i.val])).image (fun i=>P[i.val]) =
             S.filter (G.Adj v):=by
            ext w;simp [mI,mF,mUv,true_and]
            exact ⟨fun ⟨i,ha,he⟩=>he▸⟨hPS _ (gM _),ha⟩,
             fun hw=>by obtain ⟨i,hi,rfl⟩:=gOM (mTF.mp (hsub (mF.mpr hw)));exact ⟨⟨i,hi⟩,hw.2,rfl⟩⟩
           rw [← dEq, ← himg];exact cIL
          have hsum_ge : P.length ≤
            ((univ : Finset (Fin P.length)).filter (fun i=>G.Adj (P[0]'(by omega)) P[i.val])).card +
            ((univ : Finset (Fin P.length)).filter (fun j=>G.Adj (P[P.length - 1]'(by omega)) P[j.val])).card:=by
           have:=hcount _ hN0;have:=hcount _ hNL
           have:=hlow _ (hPS _ (gM (l:=P) (n:=0) (by omega)))
           have:=hlow _ (hPS _ (gM (l:=P) (n:=P.length - 1) (by omega)))
           omega
          obtain ⟨Cy,hCy,hCyl,hCymem⟩:=pCr hP hPL_ge3 hsum_ge
          have hCsub : Cy.toFinset⊆S:=fun x hx=>hPS x ((hCymem x).mp (mTF.mp hx))
          have hCcard : Cy.toFinset.card=P.length:=by rw [tFC hCy.2.1,hCyl]
          obtain ⟨z,hz⟩:=cPs.mp (by have:=cSd hCsub;omega : 0 < (S \ Cy.toFinset).card)
          have hzS : z∈S:=(mS.mp hz).1
          have hzC : z∉Cy:=fun h=>(mS.mp hz).2 (mTF.mpr h)
          have hc0S : Cy[0]'(by omega)∈S:=hPS _ ((hCymem _).mp (gM _))
          have hex_path : ∃ q : List V,IP G q∧(∀ a∈q,a∈S) ∧
            ∃ (hne : q≠[]),q.head hne∈Cy∧q.getLast hne∉Cy:=by
           by_cases h0in : v₀∈Cy
           · obtain ⟨pz,hpz,hpzS,hnez,hhdz,hltz⟩:=(mF.mp (hCeq▸hzS)).2
             exact ⟨pz,hpz,hpzS,hnez,hhdz▸h0in,hltz▸hzC⟩
           · obtain ⟨pc,hpc,hpcS,hnec,hhdc,hltc⟩:=(mF.mp (hCeq▸hc0S)).2
             exact ⟨pc.reverse,iPR hpc,fun a ha=>hpcS a (mRv.mp ha),
              by simp [hnec],by rw [List.head_reverse,hltc];exact gM _,
              by rw [List.getLast_reverse,hhdc];exact h0in⟩
          obtain ⟨q,hq,hqS,hneq,hqhd,hqlt⟩:=hex_path
          let idxs:=(univ : Finset (Fin q.length)).filter (fun i=>q[i.val]∈Cy)
          have hidxs_ne : idxs.Nonempty:=⟨⟨0,lPN hneq⟩,
           mF.mpr ⟨mUv _,by rw [hGE] at hqhd;exact hqhd⟩⟩
          let imax:=idxs.max' hidxs_ne
          have himax_in : q[imax.val]∈Cy:=(mF.mp (Finset.max'_mem idxs hidxs_ne)).2
          have himax_lt : imax.val+1 < q.length:=by
           by_contra hc;have heq : imax.val=q.length - 1:=by omega
           have : q[q.length - 1]'(by omega)∈Cy:=by simpa [heq] using himax_in
           rw [gLE] at hqlt;exact hqlt this
          have hnext_not : q[imax.val+1]'himax_lt∉Cy:=fun hin =>
           Nat.not_succ_le_self imax.val (Fin.le_def.mp (Finset.le_max' idxs ⟨imax.val+1,himax_lt⟩ (mF.mpr ⟨mUv _,hin⟩)))
          obtain ⟨r,hr,hrc⟩:=gOM himax_in
          let Cr:=Cy.drop (r%Cy.length)++Cy.take (r%Cy.length)
          have hCr : IC G Cr:=iCR hCy r
          have hCr_len : Cr.length=P.length:=by
           dsimp [Cr];simp [lAp,lDr,lTk];omega
          have hCr_hd : Cr[0]'(by omega)=q[imax.val]:=by
           rw [iCGR (l:=Cy) r 0 (by omega) (by omega)]
           simpa [nML hr] using hrc
          have hnext_not_Cr : q[imax.val+1]'himax_lt∉Cr:=fun h=>hnext_not ((iCMR r _).mp h)
          have hle:=hPmax (q[imax.val+1]'himax_lt::Cr)
           (iPC (by simpa using iPCT hCr le_rfl) hnext_not_Cr
            (fun _=>by rw [hGE,hCr_hd];exact aS (hq.2 imax.val himax_lt)))
           (fun a ha=>by
            simp [mCs] at ha
            rcases ha with rfl | ha'
            · exact hqS _ (gM _)
            · exact hPS a ((hCymem a).mp ((iCMR r a).mp ha')))
          simp [hCr_len] at hle
private lemma bFP {n p k : ℕ} (hp : 1≤ p) {V : Type} {G : sG V}
  {x : V} {XB XR : Finset V} (hdisj : Disjoint XB XR) (hxB : x∉XB) (hxR : x∉XR)
  (hXBcard : XB.card=n+p+k) (hxadj : ∀ v∈XB,G.Adj x v)
  (Q : List V) (hQ : IP G Q) (hQlen : Q.length=2*p+1)
  (hQ0 : Q[0]'(by omega)∈XB) (hQmem : ∀ v∈Q,v∈XB∨v∈XR)
  (hQt : p+1 - k≤(Q.toFinset∩XR).card) (hk : k≤ p) :
  oL n 1 p ⊑ G:=by
 let P:=x::Q.take (2*p)
 have hxQ : x∉Q:=fun h=>(hQmem x h).elim hxB hxR
 have hP : IP G P:=iPC (iPTk hQ (2*p))
  (fun h=>hxQ (mOT h))
  (fun _=>by rw [hGE,gTk];exact hxadj _ hQ0)
 have hPlen : P.length=2*p+1:=by simp [P,lTk];omega
 let w:=Q[2*p]'(by omega)
 have hw_not_P : w∉P:=fun h=>by
  simp [P,mCs] at h
  rcases h with he | hmem
  · exact hxQ (he▸gM _)
  · obtain ⟨i,hi,heq⟩:=gOM hmem
    simp [lTk] at hi;rw [gTk] at heq
    have:=cFV ((nInj.mp hQ.1)
     (a₁:=⟨i,by omega⟩) (a₂:=⟨2*p,by omega⟩) heq)
    dsimp at this;omega
 have hP_last_w : G.Adj (P[2*p]'(by omega)) w:=by
  have h1 : P[2*p]'(by omega)=Q[2*p - 1]'(by omega):=by
   rw [show P[2*p]'(by omega)=P[(2*p - 1)+1]'(by omega) by congr 1;omega]
   dsimp [P];rw [gTk]
  rw [h1];simpa [show 2*p - 1+1=2*p by omega] using hQ.2 (2*p - 1) (by omega)
 let L:=XB \ Q.toFinset
 have hQ_part : (Q.toFinset∩XB).card+(Q.toFinset∩XR).card=Q.toFinset.card:=by
  rw [← cUD (hdisj.mono iSR iSR)]
  congr 1;ext v;simp [mU,mIn,mTF]
  exact ⟨fun h=>h.elim And.left And.left,fun hv=>(hQmem v hv).elim (fun h=>Or.inl ⟨hv,h⟩) (fun h=>Or.inr ⟨hv,h⟩)⟩
 have hQcard : Q.toFinset.card=2*p+1:=by rw [tFC hQ.1,hQlen]
 have hLcard : n≤ L.card:=by
  have : L.card+(Q.toFinset∩XB).card=XB.card:=by
   rw [← cUD (dL.mpr fun v h1 h2 =>
    (mS.mp h1).2 (mIn.mp h2).1)]
   congr 1;ext v;simp [mU,mS,mIn];tauto
  omega
 refine bCp P hP hPlen L {w} hLcard (by simp)
  (fun v hv hp=>by
   simp [P,mCs] at hp
   rcases hp with rfl | hp'
   · exact hxB (mS.mp hv).1
   · exact (mS.mp hv).2 (mTF.mpr (mOT hp')))
  (fun v hv=>by simp at hv;subst hv;exact hw_not_P)
  (dSR.mpr fun h =>
   (mS.mp h).2 (mTF.mpr (gM _)))
  (fun v hv=>by simpa [P] using hxadj v (mS.mp hv).1)
  (fun v hv=>by simp at hv;subst hv;exact hP_last_w)
private lemma bEx {n p k : ℕ} {V : Type} [Fintype V] {G : sG V}
  (hp : 2≤ p) (hn : 2*p+1≤ n) (hk : k≤ p)
  {x : V} {XB XR : Finset V} (hpart : XB∪XR=univ.erase x)
  (hdisj : Disjoint XB XR) (hXBcard : XB.card=n+p+k) (hxadj : ∀ v∈XB,G.Adj x v)
  (hmin : ∀ v : V,n+(p - k)≤ dIn G univ v)
  (Q₀ : List V) (hQ₀ : IP G Q₀) (hQ₀ne : Q₀≠[]) (hQ₀len : Q₀.length≤2*p+1)
  (hQ₀0 : Q₀[0]'(lPN hQ₀ne)∈XB)
  (hQ₀mem : ∀ v∈Q₀,v∈XB∨v∈XR)
  (hQ₀t : p+1 - k≤(Q₀.toFinset∩XR).card) :
  oL n 1 p ⊑ G:=by
 have hxB : x∉XB:=fun h=>(mE.mp (hpart▸mUL XR h)).1 rfl
 have hxR : x∉XR:=fun h=>(mE.mp (hpart▸mUR XB h)).1 rfl
 let S:=XB∪XR
 have hdegS : ∀ v∈S,2*p≤ dIn G S v:=fun v _=>by
  have h1:=dDG G univ {x} v
  rw [show (univ \ {x} : Finset V)=S by
   ext z;simp [S,hpart,mS,mUv,true_and,mSg,mE,and_true]] at h1
  simp [cSg] at h1
  have:=hmin v;omega
 obtain ⟨Q,hQ,hQS,hQge,hpref⟩:=xPI Q₀ hQ₀
  (fun v hv=>mU.mpr (hQ₀mem v hv)) hQ₀ne (2*p+1 - Q₀.length)
  (fun v hv=>by have:=hdegS v hv;change 2*p≤ dIn G (XB∪XR) v at this;omega)
 let Q' :=Q.take (2*p+1)
 have hQ'len : Q'.length=2*p+1:=by simp [Q',lTk];omega
 have hQ₀_sub_Q' : ∀ v∈Q₀,v∈Q' :=fun v hv=>by
  obtain ⟨i,hi,rfl⟩:=gOM hv
  have hgi:=List.IsPrefix.getElem hpref hi
  exact List.mem_iff_getElem.mpr ⟨i,by rw [hQ'len];omega,by simp [Q',gTk,hgi]⟩
 have hQ'0 : Q'[0]'(by omega)∈XB:=by
  have h0:=List.IsPrefix.getElem hpref (lPN hQ₀ne)
  simp [Q',gTk, ← h0];exact hQ₀0
 refine bFP (by omega) hdisj hxB hxR hXBcard hxadj Q' (iPTk hQ _) hQ'len hQ'0
  (fun v hv=>mU.mp (hQS v (mOT hv)))
  (hQ₀t.trans (cLE fun v hv=>by
   simp [mIn,mTF] at hv ⊢
   exact ⟨hQ₀_sub_Q' v hv.1,hv.2⟩)) hk
private lemma bPO {V : Type*} {G : sG V} {XB XR : Finset V}
  (hdisj : Disjoint XB XR) {P : List V} (hP : IP G P)
  (hbip : ∀ (i : ℕ) (hi : i+1 < P.length),
   (P[i]∈XB∧P[i+1]∈XR)∨(P[i]∈XR∧P[i+1]∈XB))
  (t : ℕ) (ht : 1≤ t) (hlen : P.length=2*t) :
  ∃ Q : List V,IP G Q∧Q.length=2*t ∧
   (∀ (i : ℕ) (hi : i < Q.length),(i%2=0→ Q[i]∈XB)∧(i%2=1→ Q[i]∈XR)):=by
 have halt_of : ∀ (R : List V) (hRlen : R.length=2*t)
   (hRbip : ∀ i (hi : i+1 < R.length),(R[i]∈XB∧R[i+1]∈XR)∨(R[i]∈XR∧R[i+1]∈XB)),
   (R[0]'(by omega)∈XB→∀ i (hi : i < R.length),(i%2=0→ R[i]∈XB)∧(i%2=1→ R[i]∈XR)) ∧
   (R[0]'(by omega)∈XR→∀ i (hi : i < R.length),(i%2=0→ R[i]∈XR)∧(i%2=1→ R[i]∈XB)):=by
  intro R hRlen hRbip
  constructor
  · intro h0 i hi;induction i with
    | zero=>exact ⟨fun _=>h0,fun h=>by simp at h⟩
    | succ i ih =>
     have ⟨he,ho⟩:=ih (by omega)
     by_cases hp : i%2=0
     · rcases hRbip i hi with ⟨_,hR'⟩ | ⟨hR',_⟩
       · exact ⟨fun h=>by omega,fun _=>hR'⟩
       · exact absurd hR' (dL.mp hdisj (he hp))
     · rcases hRbip i hi with ⟨hB',_⟩ | ⟨_,hB'⟩
       · exact absurd (ho (by omega)) (dL.mp hdisj hB')
       · exact ⟨fun _=>hB',fun h=>by omega⟩
  · intro h0 i hi;induction i with
    | zero=>exact ⟨fun _=>h0,fun h=>by simp at h⟩
    | succ i ih =>
     have ⟨he,ho⟩:=ih (by omega)
     by_cases hp : i%2=0
     · rcases hRbip i hi with ⟨hB',_⟩ | ⟨_,hB'⟩
       · exact absurd (he hp) (dL.mp hdisj hB')
       · exact ⟨fun h=>by omega,fun _=>hB'⟩
     · rcases hRbip i hi with ⟨_,hR'⟩ | ⟨hR',_⟩
       · exact ⟨fun _=>hR',fun h=>by omega⟩
       · exact absurd hR' (dL.mp hdisj (ho (by omega)))
 rcases hbip 0 (by omega) with ⟨h0B,_⟩ | ⟨h0R,_⟩
 · exact ⟨P,hP,hlen,(halt_of P hlen hbip).1 h0B⟩
 · have hPalt:=(halt_of P hlen hbip).2 h0R
   let Q:=P.reverse
   have hQlen : Q.length=2*t:=by simp [Q,hlen]
   refine ⟨Q,iPR hP,hQlen,fun i hi=>?_⟩
   have hidx : P.length - 1 - i < P.length:=by omega
   constructor<;>intro hp
   · dsimp [Q];rw [gRv];exact (hPalt _ hidx).2 (by omega)
   · dsimp [Q];rw [gRv];exact (hPalt _ hidx).1 (by omega)
private def enc5 (p a b t : ℕ) : ℕ :=
 if t < 2*a - 1 then t+2
 else if t=2*a - 1 then 1
 else if t < 2*a+2*(p - b) then 2*b+2+(t - 2*a)
 else if t < 2*p then 2*b - (t - (2*a+2*(p - b)))
 else 2*b+1
private lemma e5P {p a b : ℕ} (ha1 : 1≤ a) (hab : a < b) (hbp : b < p) :
  (∀ x < 2*p+1,enc5 p a b x < 2*p+2) ∧
  (∀ x < 2*p+1,enc5 p a b x=2*p+2∨(1≤ enc5 p a b x / 2∧enc5 p a b x / 2≤ p)∨enc5 p a b x%2=1) ∧
  (∀ x y,x < 2*p+1→ y < 2*p+1→ enc5 p a b x=enc5 p a b y→ x=y) ∧
  (enc5 p a b 0 < 2*p+2∧enc5 p a b 0%2=0) ∧
  (enc5 p a b (2*p)≠2*p+2) ∧
  (∀ t < 2*p,t≠2*a - 2→ t≠2*a - 1→ t≠2*a+2*(p - b) - 1→ t≠2*p - 1→ enc5 p a b t+1=enc5 p a b (t+1)∨enc5 p a b (t+1)+1=enc5 p a b t) := by
 refine ⟨fun x hx=>by dsimp [enc5];split_ifs<;>omega,
  fun x hx=>by dsimp [enc5];split_ifs<;>omega,
  fun x y hx hy he=>by dsimp [enc5] at he;split_ifs at he<;>omega,
  by dsimp [enc5];rw [if_pos (by omega)];omega,
  by dsimp [enc5];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];omega,
  fun t ht m1 m2 m3 m4=>by
   dsimp [enc5]
   by_cases c1 : t < 2*a - 1
   · rw [if_pos c1,if_pos (by omega)];omega
   by_cases c2 : t < 2*a+2*(p - b)
   · rw [if_neg c1,if_neg (by omega),if_pos c2,if_neg (by omega),if_neg (by omega),if_pos (by omega)];omega
   · rw [if_neg c1,if_neg (by omega),if_neg c2,if_pos (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)];omega⟩
private lemma bK0N {n p : ℕ} {V : Type} [Fintype V] {G : sG V}
  (hp : 2≤ p) (hn : 2*p+1≤ n) {x : V} {XB XR : Finset V}
  (hdisj : Disjoint XB XR) (hXB : XB.card=n+p) (hXR : XR.card=n+p)
  (hxB : ∀ v∈XB,G.Adj x v) (hx_not_B : x∉XB) (hx_not_R : x∉XR)
  (hnbr_B_eq : ∀ w∈XR,(∀ z∈XR, ¬ G.Adj w z)→∀ u∈XB,G.Adj w u)
  (hR_edge : ∀ ra∈XR, ∀ rb∈XR, ¬ G.Adj ra rb) :
  oL n 1 p ⊑ G:=by
 let XR' :=insert x XR
 have hXR'c : XR'.card=n+p+1:=by rw [cIn hx_not_R,hXR]
 have hdisj' : Disjoint XB XR' :=dIR.mpr ⟨hx_not_B,hdisj⟩
 have hbip : ∀ a∈XB, ∀ b∈XR',G.Adj a b:=fun a ha b hb =>
  (mIs.mp hb).elim (fun h=>h▸aS (hxB a ha)) (fun hbR=>aS (hnbr_B_eq b hbR (hR_edge b hbR) a ha))
 obtain ⟨A1,hA1s,hA1c⟩:=exS (show p+1≤ XB.card by omega)
 obtain ⟨B1,hB1s,hB1c⟩:=exS (show p≤ XR'.card by omega)
 let aL:=A1.toList;let bL:=B1.toList
 have haLl : aL.length=p+1:=by simp [aL,hA1c]
 have hbLl : bL.length=p:=by simp [bL,hB1c]
 let f : Fin (2*p+1)→ V:=fun i=>if h : i.val%2=0 then aL[i.val / 2]'(by omega) else bL[i.val / 2]'(by omega)
 have hfinj : fI f:=fun i j he=>by
  ext;dsimp [f] at he
  by_cases h1 : i.val%2=0<;>by_cases h2 : j.val%2=0<;>simp [h1,h2] at he
  · have:=cFV ((nInj.mp (show aL.Nodup from nTL A1)) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega
  · exact absurd (he▸hB1s (mTL.mp (gM _))) (dL.mp hdisj' (hA1s (mTL.mp (gM _))))
  · exact absurd (he.symm▸hB1s (mTL.mp (gM _))) (dL.mp hdisj' (hA1s (mTL.mp (gM _))))
  · have:=cFV ((nInj.mp (show bL.Nodup from nTL B1)) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega
 let P0:=List.ofFn f
 have hP0 : IP G P0:=iPF f hfinj fun i hi=>by
  dsimp [f];by_cases he : i%2=0
  · simp only [dif_pos he,dif_neg (show (i+1)%2≠0 by omega),show (i+1) / 2=i / 2 by omega]
    exact hbip _ (hA1s (mTL.mp (gM _))) _ (hB1s (mTL.mp (gM _)))
  · simp only [dif_neg he,dif_pos (show (i+1)%2=0 by omega)]
    exact aS (hbip _ (hA1s (mTL.mp (gM _))) _ (hB1s (mTL.mp (gM _))))
 let L:=XR' \ B1
 have hLc : n+1≤ L.card:=by dsimp [L];rw [cSd hB1s];omega
 obtain ⟨w,hwL⟩:=cPs.mp (by omega : 0 < L.card)
 have hnotP0 : ∀ z∈L,z∉P0:=fun z hz hm=>by
  obtain ⟨i,rfl⟩:=mFn.mp hm;dsimp [f] at hz;split_ifs at hz
  · exact dL.mp hdisj' (hA1s (mTL.mp (gM _))) (mS.mp hz).1
  · exact (mS.mp hz).2 (mTL.mp (gM _))
 exact bCp P0 hP0 (by simp [P0]) (L.erase w) {w} (by rw [cEr hwL];omega) (by simp)
  (fun z hz=>hnotP0 z (mFE hz))
  (fun z hz=>by simp at hz;subst hz;exact hnotP0 z hwL)
  (dSR.mpr (nME w L))
  (fun z hz=>by dsimp [P0];rw [gFn];dsimp [f];exact hbip _ (hA1s (mTL.mp (gM (l:=aL) (n:=0) (by omega)))) z (mS.mp (mFE hz)).1)
  (fun z hz=>by simp at hz;subst hz;dsimp [P0];rw [gFn];dsimp [f];rw [dif_pos (show (2*p)%2=0 by omega)];exact hbip _ (hA1s (mTL.mp (gM (l:=aL) (n:=2*p / 2) (by omega)))) z (mS.mp hwL).1)
private lemma bK0C {n p : ℕ} {V : Type} [Fintype V] {G : sG V}
  (hN : Fintype.card V=2*n+2*p+1) (hp : 2≤ p) (hn : 2*p+1≤ n)
  {x : V} {XB XR : Finset V} (hpart : XB∪XR=univ.erase x)
  (hdisj : Disjoint XB XR) (hXB : XB.card=n+p) (hXR : XR.card=n+p)
  (hxB : ∀ v∈XB,G.Adj x v) (hxR : ∀ v∈XR, ¬ G.Adj x v)
  (hreg : ∀ v : V,dIn G univ v=n+p)
  (P : List V) (hP : IP G P) (hPlen : P.length=2*p+2)
  (hPalt : ∀ (i : ℕ) (hi : i < P.length),(i%2=0→ P[i]∈XB)∧(i%2=1→ P[i]∈XR)) :
  oL n 1 p ⊑ G:=by
 by_contra hno
 let v : (i : ℕ)→ i < p+1→ V:=fun i hi=>P[2*i]'(by omega)
 let r : (i : ℕ)→ i < p+1→ V:=fun i hi=>P[2*i+1]'(by omega)
 have hvB : ∀ i hi,v i hi∈XB:=fun i hi=>(hPalt (2*i) (by omega)).1 (by omega)
 have hrR : ∀ i hi,r i hi∈XR:=fun i hi=>(hPalt (2*i+1) (by omega)).2 (by omega)
 have hvr : ∀ i hi,G.Adj (v i hi) (r i hi):=fun i hi=>by simpa [v,r] using hP.2 (2*i) (by omega)
 have hrv : ∀ i (hi : i+1 < p+1),G.Adj (r i (by omega)) (v (i+1) hi):=fun i hi=>by
  simpa [v,r,show 2*i+1+1=2*(i+1) by omega] using hP.2 (2*i+1) (by omega)
 have hPinj:=nInj.mp hP.1
 have hv_inj : ∀ i j hi hj,v i hi=v j hj→ i=j:=fun i j hi hj h=>by
  have:=cFV (hPinj (a₁:=⟨2*i,by omega⟩) (a₂:=⟨2*j,by omega⟩) h);dsimp at this;omega
 have hr_inj : ∀ i j hi hj,r i hi=r j hj→ i=j:=fun i j hi hj h=>by
  have:=cFV (hPinj (a₁:=⟨2*i+1,by omega⟩) (a₂:=⟨2*j+1,by omega⟩) h);dsimp at this;omega
 have hvr_ne : ∀ i j hi hj,v i hi≠r j hj:=fun i j hi hj h =>
  dL.mp hdisj (hvB i hi) (h▸hrR j hj)
 have hx_not_B : x∉XB:=fun h=>(mE.mp (hpart▸mUL XR h)).1 rfl
 have hx_not_R : x∉XR:=fun h=>(mE.mp (hpart▸mUR XB h)).1 rfl
 have hwin : ∀ (Q : List V),IP G Q→∀ (hQl : Q.length=2*p+1),Q[0]'(by omega)∈XB →
   (∀ a∈Q,a∈XB∨a∈XR)→ p+1≤(Q.toFinset∩XR).card→ False :=
  fun Q hQ hQl hQ0 hQm hQt =>
   hno (bFP (k:=0) (by omega) hdisj hx_not_B hx_not_R (by omega) hxB Q hQ hQl hQ0 hQm (by omega) (Nat.zero_le p))
 have hwin_vr : ∀ (Q : List V),IP G Q→∀ (hQl : Q.length=2*p+1),Q[0]'(by omega)∈XB →
   (∀ a∈Q,a∈XB∨a∈XR) →
   (∀ a∈Q,a∈XB→∃ (i : ℕ), 1 ≤ i ∧ i ≤ p ∧ ∃ (hi : i < p+1), a = v i hi)→ False:=by
  intro Q hQ hQl hQ0 hQm hQv
  refine hwin Q hQ hQl hQ0 hQm ?_
  let vS : Finset V:=(Finset.Icc 1 p).image fun i=>if hi : i≤ p then v i (by omega) else x
  have hvSc : vS.card≤ p:=cIL.trans (by simp)
  have hsub : Q.toFinset∩XB⊆vS:=fun a ha=>by
   obtain ⟨h1,h2⟩:=mIn.mp ha
   obtain ⟨i,h1',h2',hi,rfl⟩:=hQv a (mTF.mp h1) h2
   exact mI.mpr ⟨i,mIc.mpr ⟨h1',h2'⟩,by simp [h2']⟩
  have hpartQ : (Q.toFinset∩XB).card+(Q.toFinset∩XR).card=Q.toFinset.card:=by
   rw [← cUD (hdisj.mono iSR iSR)]
   congr 1;ext a;simp [mU,mIn,mTF]
   exact ⟨fun h=>h.elim And.left And.left,fun ha=>(hQm a ha).elim (fun h=>Or.inl ⟨ha,h⟩) (fun h=>Or.inr ⟨ha,h⟩)⟩
  have hQc : Q.toFinset.card=2*p+1:=by rw [tFC hQ.1,hQl]
  have:=cLE hsub;omega
 have hnbr_B_eq : ∀ w∈XR,(∀ z∈XR, ¬ G.Adj w z)→∀ u∈XB,G.Adj w u:=fun w hw hnoR u hu=>by
  have hsub : univ.filter (G.Adj w)⊆XB:=fun z hz=>by
   have ha:=(mF.mp hz).2
   by_cases hzx : z=x
   · subst hzx;exact absurd (aS ha) (hxR w hw)
   · exact (mU.mp (hpart▸mE.mpr ⟨hzx,mUv _⟩)).resolve_right (fun hR=>hnoR z hR ha)
  have hc : (univ.filter (G.Adj w)).card=XB.card:=by have:=hreg w;dsimp [dIn] at this;omega
  exact (mF.mp ((eSC hsub (by omega)).symm▸hu)).2
 have hno_R_of_univ : ∀ w∈XR,(∀ u∈XB,G.Adj w u)→∀ z∈XR, ¬ G.Adj w z:=fun w _ hu z hz ha=>by
  have hsub : XB⊆univ.filter (G.Adj w):=fun u hu' =>mF.mpr ⟨mUv _,hu u hu'⟩
  have hc : (univ.filter (G.Adj w)).card=XB.card:=by have:=hreg w;dsimp [dIn] at this;omega
  exact dL.mp hdisj ((eSC hsub (by omega)).symm▸mF.mpr ⟨mUv _,ha⟩) hz
 have hrun : ∀ (enc : ℕ→ℕ) (rz : V) (hr' : rz ∈ XR)
   (hr'_not : ∀ i (hi : i < p+1),enc (2*p)=2*p+2 → rz ≠ r i hi),
   let dec : ℕ→ V:=fun t =>
    let c:=enc t
    if hc : c < 2*p+2 then (if c%2=0 then v (c / 2) (by omega) else r (c / 2) (by omega)) else rz
   (∀ t < 2*p+1,enc t=2*p+2∨(1≤ enc t / 2∧enc t / 2≤ p)∨enc t%2=1) →
   (∀ t < 2*p+1,enc t < 2*p+2∨(t=2*p∧enc t=2*p+2)) →
   (∀ a b,a < 2*p+1→ b < 2*p+1→ enc a=enc b→ a=b) →
   (∀ t < 2*p,G.Adj (dec t) (dec (t+1))) →
   (enc 0 < 2*p+2∧enc 0%2=0)→ False:=by
  intro enc r' hr' hr'_not dec hrange hlast hinj hadj ⟨h0l,h0e⟩
  have hdec_inj : fI (fun i : Fin (2*p+1)=>dec i.val):=fun ⟨a,ha⟩ ⟨b,hb⟩ he=>by
   ext;dsimp [dec] at he
   by_cases h1 : enc a < 2*p+2<;>by_cases h2 : enc b < 2*p+2
   · simp [h1,h2] at he
     by_cases p1 : enc a%2=0<;>by_cases p2 : enc b%2=0
     · simp [p1,p2] at he;have:=hv_inj _ _ (by omega) (by omega) he;exact hinj a b ha hb (by omega)
     · simp [p1,p2] at he;exact absurd he (hvr_ne _ _ (by omega) (by omega))
     · simp [p1,p2] at he;exact absurd he.symm (hvr_ne _ _ (by omega) (by omega))
     · simp [p1,p2] at he;have:=hr_inj _ _ (by omega) (by omega) he;exact hinj a b ha hb (by omega)
   · have ⟨hbe,hce⟩:=(hlast b hb).resolve_left h2
     rw [hbe] at hce
     simp [h1,h2] at he
     by_cases p1 : enc a%2=0
     · simp [p1] at he;exact absurd (he▸hr') (dL.mp hdisj (hvB _ (by omega)))
     · simp [p1] at he;exact absurd he.symm (hr'_not _ (by omega) hce)
   · have ⟨hae,hce⟩:=(hlast a ha).resolve_left h1
     rw [hae] at hce
     simp [h1,h2] at he
     by_cases p2 : enc b%2=0
     · simp [p2] at he;exact absurd (he.symm▸hr') (dL.mp hdisj (hvB _ (by omega)))
     · simp [p2] at he;exact absurd he (hr'_not _ (by omega) hce)
   · dsimp;exact ((hlast a ha).resolve_left h1).1.trans ((hlast b hb).resolve_left h2).1.symm
  let Q:=List.ofFn fun i : Fin (2*p+1)=>dec i.val
  refine hwin_vr Q (iPF _ hdec_inj fun i hi=>hadj i (by omega)) (by simp [Q])
   (by simp [Q,dec,h0l,h0e,hvB])
   (fun z hz=>by
    obtain ⟨⟨i,hi⟩,rfl⟩:=mFn.mp hz;dsimp [dec]
    by_cases h1 : enc i < 2*p+2
    · rw [dif_pos h1];by_cases h2 : enc i%2=0
      · rw [if_pos h2];exact Or.inl (hvB _ (by omega))
      · rw [if_neg h2];exact Or.inr (hrR _ (by omega))
    · rw [dif_neg h1];exact Or.inr hr')
   (fun z hz hzB=>by
    obtain ⟨⟨i,hi⟩,rfl⟩:=mFn.mp hz;dsimp [dec] at hzB ⊢
    split_ifs at hzB ⊢ with h1 h2
    · rcases hrange i hi with h3 | ⟨h3,h4⟩ | h3<;>[omega;exact ⟨enc i / 2,h3,h4,by omega,rfl⟩;omega]
    · exact absurd (hrR _ (by omega)) (dL.mp hdisj hzB)
    · exact absurd hr' (dL.mp hdisj hzB))
 have hadj_of_enc : ∀ (c1 c2 : ℕ) (h1 : c1 < 2*p+2) (h2 : c2 < 2*p+2),
   (c1+1=c2∨c2+1=c1) →
   G.Adj (if c1%2=0 then v (c1 / 2) (by omega) else r (c1 / 2) (by omega))
      (if c2%2=0 then v (c2 / 2) (by omega) else r (c2 / 2) (by omega)):=by
  intro c1 c2 h1 h2 hd
  rcases hd with h | h
  · by_cases he : c1%2=0
    · simp [he,show c2%2≠0 by omega,show c2 / 2=c1 / 2 by omega];exact hvr _ (by omega)
    · simp [he,show c2%2=0 by omega,show c2 / 2=c1 / 2+1 by omega];exact hrv _ (by omega)
  · by_cases he : c2%2=0
    · simp [he,show c1%2≠0 by omega,show c1 / 2=c2 / 2 by omega];exact aS (hvr _ (by omega))
    · simp [he,show c1%2=0 by omega,show c1 / 2=c2 / 2+1 by omega];exact aS (hrv _ (by omega))
 have hrp_univ : ∀ u∈XB,G.Adj (r p (by omega)) u:=by
  refine hnbr_B_eq _ (hrR p (by omega)) fun r' hr' hadj=>?_
  by_cases hhit : ∃ (j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p), r j (by omega) = r'
  · obtain ⟨j,hj1,hjp,rfl⟩:=hhit
    let enc : ℕ→ℕ:=fun t=>if t < 2*(p - j) then 2*j+2+t else 2*j+1 - (t - 2*(p - j))
    refine hrun enc (r j (by omega)) hr' (fun _ _ h=>by dsimp [enc] at h;split_ifs at h<;>omega)
     (fun t ht=>by dsimp [enc];split_ifs<;>omega) (fun t ht=>Or.inl (by dsimp [enc];split_ifs<;>omega))
     (fun a b ha hb he=>by dsimp [enc] at he;split_ifs at he<;>omega)
     (fun t ht=>by
      have h1 : enc t < 2*p+2:=by dsimp [enc];split_ifs<;>omega
      have h2 : enc (t+1) < 2*p+2:=by dsimp [enc];split_ifs<;>omega
      simp [h1,h2]
      by_cases hm : t+1=2*(p - j)
      · have e1 : 2*j+2+t=2*p+1:=by omega
        have e2 : 2*j+1 - (t+1 - 2*(p - j))=2*j+1:=by omega
        simp [enc,show t < 2*(p - j) by omega,show ¬ t+1 < 2*(p - j) by omega,e1,show (2*p+1) / 2=p by omega,show (2*j+1) / 2=j by omega];exact hadj
      · exact hadj_of_enc _ _ h1 h2 (by dsimp [enc];split_ifs<;>omega))
     ⟨by dsimp [enc];split_ifs<;>omega,by dsimp [enc];split_ifs<;>omega⟩
  · by_cases hr0' : r 0 (by omega)= r'
    · subst hr0'
      let enc : ℕ→ℕ:=fun t=>if t < 2*p then t+2 else 1
      refine hrun enc (r 0 (by omega)) hr' (fun _ _ h=>by dsimp [enc] at h;split_ifs at h<;>omega)
       (fun t ht=>by dsimp [enc];split_ifs<;>omega) (fun t ht=>Or.inl (by dsimp [enc];split_ifs<;>omega))
       (fun a b ha hb he=>by dsimp [enc] at he;split_ifs at he<;>omega)
       (fun t ht=>by
        have h1 : enc t < 2*p+2:=by dsimp [enc];split_ifs<;>omega
        have h2 : enc (t+1) < 2*p+2:=by dsimp [enc];split_ifs<;>omega
        simp [h1,h2]
        by_cases hl : t=2*p - 1
        · subst hl;simp [enc,show 2*p - 1 < 2*p by omega,show ¬ 2*p - 1+1 < 2*p by omega,
          show 2*p - 1+2=2*p+1 by omega,show (1 : ℕ)%2≠0 by omega,
          show (2*p+1) / 2=p by omega,show (1 : ℕ) / 2=0 by omega];exact hadj
        · exact hadj_of_enc _ _ h1 h2 (by dsimp [enc];split_ifs<;>omega))
       ⟨by dsimp [enc];split_ifs<;>omega,by dsimp [enc];split_ifs<;>omega⟩
    · let enc : ℕ→ℕ:=fun t=>if t < 2*p then t+2 else 2*p+2
      refine hrun enc r' hr' (fun i hi _ he=>by
       by_cases hip : i=p; · subst hip;exact G.loopless.irrefl _ (he▸hadj)
       by_cases hi0 : i=0; · subst hi0;exact hr0' he.symm
       exact hhit ⟨i,by omega,by omega,he.symm⟩)
       (fun t ht=>by dsimp [enc];split_ifs<;>omega) (fun t ht=>by dsimp [enc];split_ifs<;>omega)
       (fun a b ha hb he=>by dsimp [enc] at he;split_ifs at he<;>omega)
       (fun t ht=>by
        by_cases hl : t=2*p - 1
        · subst hl;simp [enc,show 2*p - 1 < 2*p by omega,show ¬ 2*p - 1+1 < 2*p by omega,
          show 2*p - 1+2=2*p+1 by omega,show 2*p+1 < 2*p+2 by omega,show (2*p+1) / 2=p by omega];exact hadj
        · have h1 : enc t < 2*p+2:=by dsimp [enc];split_ifs<;>omega
          have h2 : enc (t+1) < 2*p+2:=by dsimp [enc];split_ifs<;>omega
          simp [h1,h2];exact hadj_of_enc _ _ h1 h2 (by dsimp [enc];split_ifs<;>omega))
       ⟨by dsimp [enc];split_ifs<;>omega,by dsimp [enc];split_ifs<;>omega⟩
 have hr0_univ : ∀ u∈XB,G.Adj (r 0 (by omega)) u:=by
  refine hnbr_B_eq _ (hrR 0 (by omega)) fun r' hr' hadj=>?_
  by_cases hhit : ∃ (j : ℕ) (hj1 : 1 ≤ j) (hjp : j < p), r j (by omega) = r'
  · obtain ⟨j,hj1,hjp,rfl⟩:=hhit
    let enc : ℕ→ℕ:=fun t=>if t < 2*j then 2*j - t else if t=2*j then 2*j+1 else t+1
    refine hrun enc (r j (by omega)) hr' (fun _ _ h=>by dsimp [enc] at h;split_ifs at h<;>omega)
     (fun t ht=>by dsimp [enc];split_ifs<;>omega) (fun t ht=>Or.inl (by dsimp [enc];split_ifs<;>omega))
     (fun a b ha hb he=>by dsimp [enc] at he;split_ifs at he<;>omega)
     (fun t ht=>by
      have h1 : enc t < 2*p+2:=by dsimp [enc];split_ifs<;>omega
      have h2 : enc (t+1) < 2*p+2:=by dsimp [enc];split_ifs<;>omega
      simp [h1,h2]
      by_cases hm : t+1=2*j
      · simp [enc,show t < 2*j by omega,hm,
        show 2*j - t=1 by omega,show (1 : ℕ)%2≠0 by omega,
        show (1 : ℕ) / 2=0 by omega,show (2*j+1) / 2=j by omega];exact hadj
      · exact hadj_of_enc _ _ h1 h2 (by dsimp [enc];split_ifs<;>omega))
     ⟨by dsimp [enc];split_ifs<;>omega,by dsimp [enc];split_ifs<;>omega⟩
  · by_cases hrp' : r p (by omega)= r'
    · exact hno_R_of_univ _ (hrR p (by omega)) hrp_univ _ (hrR 0 (by omega)) (hrp' ▸aS hadj)
    · let enc : ℕ→ℕ:=fun t=>if t < 2*p then 2*p - t else 2*p+2
      refine hrun enc r' hr' (fun i hi _ he=>by
       by_cases hi0 : i=0
       · subst hi0;exact G.loopless.irrefl _ (he▸hadj)
       · by_cases hip : i=p
         · subst hip;exact hrp' he.symm
         · exact hhit ⟨i,by omega,by omega,he.symm⟩)
       (fun t ht=>by dsimp [enc];split_ifs<;>omega) (fun t ht=>by dsimp [enc];split_ifs<;>omega)
       (fun a b ha hb he=>by dsimp [enc] at he;split_ifs at he<;>omega)
       (fun t ht=>by
        by_cases hl : t=2*p - 1
        · subst hl;simp [enc,show 2*p - 1 < 2*p by omega,show ¬ 2*p - 1+1 < 2*p by omega,
          show 2*p - (2*p - 1)=1 by omega,show (1 : ℕ) < 2*p+2 by omega,show (1 : ℕ)%2≠0 by omega,show (1 : ℕ) / 2=0 by omega];exact hadj
        · have h1 : enc t < 2*p+2:=by dsimp [enc];split_ifs<;>omega
          have h2 : enc (t+1) < 2*p+2:=by dsimp [enc];split_ifs<;>omega
          simp [h1,h2];exact hadj_of_enc _ _ h1 h2 (by dsimp [enc];split_ifs<;>omega))
       ⟨by dsimp [enc];split_ifs<;>omega,by dsimp [enc];split_ifs<;>omega⟩
 have hri_univ : ∀ j (hj : j < p+1), ∀ u∈XB,G.Adj (r j hj) u:=by
  intro j hj
  by_cases hj0 : j=0; · subst hj0;exact hr0_univ
  by_cases hjp : j=p; · subst hjp;exact hrp_univ
  refine hnbr_B_eq _ (hrR j hj) fun r' hr' hadj=>?_
  by_cases hhit : ∃ (l : ℕ) (hl1 : 1 ≤ l) (hlp : l < p), r l (by omega) = r'
  · obtain ⟨l,hl1,hlp,rfl⟩:=hhit
    have hjl : j≠l:=fun h=>by subst h;exact G.loopless.irrefl _ hadj
    have hcase : ∀ (a b : ℕ) (ha1 : 1≤ a) (hab : a < b) (hbp : b < p),G.Adj (r a (by omega)) (r b (by omega))→ False:=by
     intro a b ha1 hab hbp hradj
     obtain ⟨h5lt,h5rng,h5inj,h50,h5ne,h5stp⟩:=e5P ha1 hab hbp
     refine hrun (enc5 p a b) (r 0 (by omega)) (hrR 0 (by omega)) (fun _ _ h=>absurd h h5ne)
      h5rng (fun t ht=>Or.inl (h5lt t ht)) h5inj
      (fun t ht=>by
       have h1:=h5lt t (by omega);have h2:=h5lt (t+1) (by omega)
       simp only [h1,h2,↓reduceDIte]
       by_cases m1 : t=2*a - 2
       · have e1 : enc5 p a b t=2*a:=by dsimp [enc5];rw [if_pos (by omega)];omega
         have e2 : enc5 p a b (t+1)=1:=by dsimp [enc5];rw [if_neg (by omega),if_pos (by omega)]
         simp only [e1,e2,show (2*a)%2=0 by omega,show (1 : ℕ)%2≠0 by omega,↓reduceIte,
          show (2*a) / 2=a by omega,show (1 : ℕ) / 2=0 by omega];exact aS (hr0_univ _ (hvB a (by omega)))
       by_cases m2 : t=2*a - 1
       · have e1 : enc5 p a b t=1:=by dsimp [enc5];rw [if_neg (by omega),if_pos (by omega)]
         have e2 : enc5 p a b (t+1)=2*b+2:=by dsimp [enc5];rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)];omega
         simp only [e1,e2,show (1 : ℕ)%2≠0 by omega,show (2*b+2)%2=0 by omega,↓reduceIte,
          show (1 : ℕ) / 2=0 by omega,show (2*b+2) / 2=b+1 by omega];exact hr0_univ _ (hvB (b+1) (by omega))
       by_cases m3 : t=2*a+2*(p - b) - 1
       · have e1 : enc5 p a b t=2*p+1:=by dsimp [enc5];rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)];omega
         have e2 : enc5 p a b (t+1)=2*b:=by dsimp [enc5];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)];omega
         simp only [e1,e2,show (2*p+1)%2≠0 by omega,show (2*b)%2=0 by omega,↓reduceIte,
          show (2*p+1) / 2=p by omega,show (2*b) / 2=b by omega];exact hrp_univ _ (hvB b (by omega))
       by_cases m4 : t=2*p - 1
       · have e1 : enc5 p a b t=2*a+1:=by dsimp [enc5];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)];omega
         have e2 : enc5 p a b (t+1)=2*b+1:=by dsimp [enc5];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
         simp only [e1,e2,show (2*a+1)%2≠0 by omega,show (2*b+1)%2≠0 by omega,↓reduceIte,
          show (2*a+1) / 2=a by omega,show (2*b+1) / 2=b by omega];exact hradj
       · exact hadj_of_enc _ _ h1 h2 (h5stp t ht m1 m2 m3 m4))
      h50
    exact (Nat.lt_or_gt_of_ne hjl).elim (fun h=>hcase j l (by omega) h hlp hadj) (fun h=>hcase l j hl1 h (by omega) (aS hadj))
  · by_cases hr0' : r 0 (by omega)= r'
    · exact hno_R_of_univ _ (hrR 0 (by omega)) hr0_univ _ (hrR j hj) (hr0' ▸aS hadj)
    by_cases hrp' : r p (by omega)= r'
    · exact hno_R_of_univ _ (hrR p (by omega)) hrp_univ _ (hrR j hj) (hrp' ▸aS hadj)
    let enc : ℕ→ℕ:=fun t=>if t < 2*(p - j) then 2*j+2+t else if t < 2*p then t - 2*(p - j)+2 else 2*p+2
    refine hrun enc r' hr' (fun i hi _ he=>by
     by_cases hi0 : i=0; · subst hi0;exact hr0' he.symm
     by_cases hip : i=p; · subst hip;exact hrp' he.symm
     exact hhit ⟨i,by omega,by omega,he.symm⟩)
     (fun t ht=>by dsimp [enc];split_ifs<;>omega) (fun t ht=>by dsimp [enc];split_ifs<;>omega)
     (fun a b ha hb he=>by dsimp [enc] at he;split_ifs at he<;>omega)
     (fun t ht=>by
      by_cases m1 : t=2*(p - j) - 1
      · have e1 : enc t=2*p+1:=by dsimp only [enc];rw [if_pos (by omega)];omega
        have e2 : enc (t+1)=2:=by dsimp only [enc];rw [if_neg (by omega),if_pos (by omega)];omega
        simp only [e1,e2,show 2*p+1 < 2*p+2 by omega,show (2 : ℕ) < 2*p+2 by omega,↓reduceDIte,
         show (2*p+1)%2≠0 by omega,show (2 : ℕ)%2=0 by omega,↓reduceIte,
         show (2*p+1) / 2=p by omega,show (2 : ℕ) / 2=1 by omega]
        exact hrp_univ _ (hvB 1 (by omega))
      by_cases m2 : t=2*p - 1
      · have e1 : enc t=2*j+1:=by dsimp only [enc];rw [if_neg (by omega),if_pos (by omega)];omega
        have e2 : enc (t+1)=2*p+2:=by dsimp only [enc];rw [if_neg (by omega),if_neg (by omega)]
        simp only [e1,e2,show 2*j+1 < 2*p+2 by omega,show ¬ 2*p+2 < 2*p+2 by omega,↓reduceDIte,
         show (2*j+1)%2≠0 by omega,↓reduceIte,show (2*j+1) / 2=j by omega];exact hadj
      · have h1 : enc t < 2*p+2:=by dsimp [enc];split_ifs<;>omega
        have h2 : enc (t+1) < 2*p+2:=by dsimp [enc];split_ifs<;>omega
        simp [h1,h2];exact hadj_of_enc _ _ h1 h2 (by dsimp [enc];split_ifs<;>omega))
     ⟨by dsimp [enc];split_ifs<;>omega,by dsimp [enc];split_ifs<;>omega⟩
 by_cases hR_edge : ∃ ra∈XR, ∃ rb∈XR,G.Adj ra rb
 · obtain ⟨ra,hraR,rb,hrbR,harb⟩:=hR_edge
   have hra_nU : ∀ j (hj : j < p+1),ra≠r j hj:=fun j hj he=>hno_R_of_univ _ (hrR j hj) (hri_univ j hj) rb hrbR (he▸harb)
   have hrb_nU : ∀ j (hj : j < p+1),rb≠r j hj:=fun j hj he=>hno_R_of_univ _ (hrR j hj) (hri_univ j hj) ra hraR (he▸aS harb)
   have hne_ab : ra≠rb:=fun h=>G.loopless.irrefl _ (h▸harb)
   have hex_vs : ∃ vs∈XB,G.Adj vs ra:=by
    have hsub : univ.filter (G.Adj ra)⊆XB.filter (G.Adj ra)∪XR.erase ra:=fun w hw=>by
     have ha:=(mF.mp hw).2
     by_cases hwx : w=x
     · subst hwx;exact absurd (aS ha) (hxR _ hraR)
     · rcases mU.mp (hpart▸mE.mpr ⟨hwx,mUv _⟩) with hB | hR'
       · exact mUL _ (mF.mpr ⟨hB,ha⟩)
       · exact mUR _ (mE.mpr ⟨fun h=>G.loopless.irrefl _ (h▸ha),hR'⟩)
    have hpos : 0 < (XB.filter (G.Adj ra)).card:=by
     have:=(cLE hsub).trans (cUL _ _)
     rw [cEr hraR,hXR] at this;have:=hreg ra;dsimp [dIn] at this;omega
    obtain ⟨vs,hvs⟩:=cPs.mp hpos
    exact ⟨vs,(mF.mp hvs).1,aS (mF.mp hvs).2⟩
   obtain ⟨vs,hvsB,hvsra⟩:=hex_vs
   obtain ⟨W,hWsub,hWcard⟩:=exS (show p - 1≤(XB.erase vs).card by
    rw [cEr hvsB,hXB];omega)
   let wL:=W.toList
   have hwLl : wL.length=p - 1:=by simp [wL,hWcard]
   let f : Fin (2*p+1)→ V:=fun i =>
    if h : i.val < 2*(p - 1) then (if i.val%2=0 then wL[i.val / 2]'(by omega) else r (i.val / 2) (by omega))
    else if i.val=2*p - 2 then vs else if i.val=2*p - 1 then ra else rb
   have hwB : ∀ j (hj : j < p - 1),wL[j]'(by omega)∈XB:=fun j hj=>mFE (hWsub (mTL.mp (gM _)))
   have hfinj : fI f:=fun ⟨a,ha⟩ ⟨b,hb⟩ he=>by
    ext;dsimp [f] at he
    have hsep : ∀ (z : V),z∈XB→ z≠ra∧z≠rb:=fun z hz =>
     ⟨fun h=>dL.mp hdisj hz (h▸hraR),fun h=>dL.mp hdisj hz (h▸hrbR)⟩
    by_cases h1 : a < 2*(p - 1)<;>by_cases h2 : b < 2*(p - 1)
    · simp [h1,h2] at he
      by_cases p1 : a%2=0<;>by_cases p2 : b%2=0<;>simp [p1,p2] at he
      · have:=cFV ((nInj.mp (show wL.Nodup from nTL W)) (a₁:=⟨a / 2,by omega⟩) (a₂:=⟨b / 2,by omega⟩) he);dsimp at this ⊢;omega
      · exact absurd (he▸hrR _ (by omega)) (dL.mp hdisj (hwB _ (by omega)))
      · exact absurd (he.symm▸hrR _ (by omega)) (dL.mp hdisj (hwB _ (by omega)))
      · have:=hr_inj _ _ (by omega) (by omega) he;dsimp;omega
    · simp [h1,h2] at he
      by_cases p1 : a%2=0<;>simp [p1] at he<;>split_ifs at he
      · exact absurd he (mE.mp (hWsub (mTL.mp (gM _)))).1
      · exact absurd he (hsep _ (hwB _ (by omega))).1
      · exact absurd he (hsep _ (hwB _ (by omega))).2
      · exact absurd (he.symm▸hrR _ (by omega)) (dL.mp hdisj hvsB)
      · exact absurd he.symm (hra_nU _ (by omega))
      · exact absurd he.symm (hrb_nU _ (by omega))
    · simp [h1,h2] at he
      by_cases p2 : b%2=0<;>simp [p2] at he<;>split_ifs at he
      · exact absurd he.symm (mE.mp (hWsub (mTL.mp (gM _)))).1
      · exact absurd he.symm (hsep _ (hwB _ (by omega))).1
      · exact absurd he.symm (hsep _ (hwB _ (by omega))).2
      · exact absurd (he▸hrR _ (by omega)) (dL.mp hdisj hvsB)
      · exact absurd he (hra_nU _ (by omega))
      · exact absurd he (hrb_nU _ (by omega))
    · simp [h1,h2] at he
      split_ifs at he<;>first | (dsimp;omega) | exact absurd he (hsep vs hvsB).1 | exact absurd he (hsep vs hvsB).2 |
       exact absurd he.symm (hsep vs hvsB).1 | exact absurd he.symm (hsep vs hvsB).2 |
       exact absurd he hne_ab | exact absurd he.symm hne_ab
   let Q:=List.ofFn f
   have hQ : IP G Q:=iPF f hfinj fun i hi=>by
    dsimp [f];by_cases h1 : i < 2*(p - 1)
    · by_cases h1' : i+1 < 2*(p - 1)
      · simp [h1,h1']
        by_cases he : i%2=0
        · simp [he,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega];exact aS (hri_univ _ (by omega) _ (hwB _ (by omega)))
        · simp [he,show (i+1)%2=0 by omega];exact hri_univ _ (by omega) _ (hwB _ (by omega))
      · simp [h1,show i+1=2*p - 2 by omega,show ¬ 2*p - 2 < 2*(p - 1) by omega,show i%2≠0 by omega];exact hri_univ (i / 2) (by omega) vs hvsB
    · rcases (show i=2*p - 2∨i=2*p - 1 by omega) with rfl | rfl <;>
      simp [show ¬ 2*p - 2 < 2*(p - 1) by omega,show ¬ 2*p - 1 < 2*(p - 1) by omega,
       show ¬ 2*p < 2*(p - 1) by omega,show 2*p - 2+1=2*p - 1 by omega,
       show 2*p - 1+1=2*p by omega,show 2*p - 1≠2*p - 2 by omega,
       show 2*p≠2*p - 2 by omega,show 2*p≠2*p - 1 by omega,hvsra,harb]
   have hQr : p+1≤(Q.toFinset∩XR).card:=by
    let g : Fin (p+1)→ Fin (2*p+1):=fun m=>⟨if m.val < p - 1 then 2*m.val+1 else if m.val=p - 1 then 2*p - 1 else 2*p,by split_ifs<;>omega⟩
    have hginj : fI g:=fun a b hab=>by have:=cFV hab;dsimp [g] at this;ext;split_ifs at this<;>omega
    have hsub : (univ.image g).image f⊆Q.toFinset∩XR:=fun z hz=>by
     obtain ⟨i,hi,rfl⟩:=mI.mp hz;obtain ⟨m,_,rfl⟩:=mI.mp hi
     refine mIn.mpr ⟨mTF.mpr (mFn.mpr ⟨g m,rfl⟩),?_⟩
     dsimp [f,g]
     by_cases hm1 : m.val < p - 1
     · simp only [if_pos hm1,dif_pos (show 2*m.val+1 < 2*(p - 1) by omega),if_neg (show (2*m.val+1)%2≠0 by omega)];exact hrR _ (by omega)
     · by_cases hm2 : m.val=p - 1
       · simp only [if_neg hm1,if_pos hm2,dif_neg (show ¬ 2*p - 1 < 2*(p - 1) by omega),if_neg (show 2*p - 1≠2*p - 2 by omega)];exact hraR
       · simp only [if_neg hm1,if_neg hm2,dif_neg (show ¬ 2*p < 2*(p - 1) by omega),if_neg (show 2*p≠2*p - 2 by omega),if_neg (show 2*p≠2*p - 1 by omega)];exact hrbR
    have hc:=cLE hsub
    rw [cII _ hfinj,cII _ hginj] at hc;simpa using hc
   exact hwin Q hQ (by simp [Q]) (by simp [Q,f,show 0 < 2*(p - 1) by omega];exact hwB 0 (by omega))
    (fun z hz=>by
     obtain ⟨i,rfl⟩:=mFn.mp hz;dsimp [f]
     by_cases h1 : i.val < 2*(p - 1)
     · rw [dif_pos h1];by_cases h2 : i.val%2=0<;>[rw [if_pos h2];rw [if_neg h2]]
       · exact Or.inl (hwB _ (by omega))
       · exact Or.inr (hrR _ (by omega))
     · rw [dif_neg h1];by_cases h2 : i.val=2*p - 2
       · rw [if_pos h2];exact Or.inl hvsB
       · rw [if_neg h2];by_cases h3 : i.val=2*p - 1
         · rw [if_pos h3];exact Or.inr hraR
         · rw [if_neg h3];exact Or.inr hrbR) hQr
 · push Not at hR_edge
   exact hno (bK0N hp hn hdisj hXB hXR hxB hx_not_B hx_not_R hnbr_B_eq hR_edge)
private lemma bBM1 {n p k : ℕ} {V : Type} [Fintype V] {G : sG V}
  (hN : Fintype.card V=2*n+2*p+1) (hp : 2≤ p) (hn : 2*p+1≤ n) (hk : k≤ p)
  {x : V} {XB XR : Finset V} (hpart : XB∪XR=univ.erase x)
  (hdisj : Disjoint XB XR) (hXB : XB.card=n+p+k) (hXR : XR.card=n+p - k)
  (hxB : ∀ v∈XB,G.Adj x v) (hxR : ∀ v∈XR, ¬ G.Adj x v)
  (hmax : ∀ v : V,dIn G univ v≤ n+p+k∧dIn Gᶜ univ v≤ n+p+k) :
  oL n 1 p ⊑ G:=by
 set s:=p - k
 set t:=s+1
 have hminB : ∀ v : V,n+s≤ dIn G univ v:=fun v=>by
  have h1:=dCM G univ (mUv v);rw [cUv,hN] at h1
  have:=(hmax v).2;omega
 have hminR : ∀ v : V,n+s≤ dIn Gᶜ univ v:=fun v=>by
  have h1:=dCM G univ (mUv v);rw [cUv,hN] at h1
  have:=(hmax v).1;omega
 have hx_not_B : x∉XB:=fun h=>(mE.mp (hpart▸mUL XR h)).1 rfl
 have hx_not_R : x∉XR:=fun h=>(mE.mp (hpart▸mUR XB h)).1 rfl
 by_cases hPt : HasPath G XR t
 · obtain ⟨R,hR,hRR,hRlen⟩:=hPt
   have hRne : R≠[]:=by intro h;simp [h] at hRlen
   let r0:=R[0]'(by omega)
   have hr0R : r0∈XR:=hRR r0 (gM _)
   have hex_v0 : ∃ v0∈XB,G.Adj v0 r0:=by
    have hsub : univ.filter (G.Adj r0)⊆XB∪XR.erase r0:=fun w hw=>by
     have hadj:=(mF.mp hw).2
     by_cases hwx : w=x
     · subst hwx;exact absurd (aS hadj) (hxR _ hr0R)
     · rcases mU.mp (hpart▸mE.mpr ⟨hwx,mUv _⟩) with hB | hR'
       · exact mUL _ hB
       · exact mUR _ (mE.mpr ⟨fun h=>G.loopless.irrefl _ (h▸hadj),hR'⟩)
    have hpos : 0 < (XB.filter (G.Adj r0)).card:=by
     have hc : (univ.filter (G.Adj r0)).card≤(XB.filter (G.Adj r0)).card+(XR.erase r0).card:=by
      have : univ.filter (G.Adj r0)⊆XB.filter (G.Adj r0)∪XR.erase r0:=fun w hw=>by
       rcases mU.mp (hsub hw) with hB | hR'
       · exact mUL _ (mF.mpr ⟨hB,(mF.mp hw).2⟩)
       · exact mUR _ hR'
      exact (cLE this).trans (cUL _ _)
     have hcard_er : (XR.erase r0).card=n+s - 1:=by rw [cEr hr0R,hXR];omega
     have:=hminB r0;dsimp [dIn] at this;omega
    obtain ⟨v0,hv0⟩:=cPs.mp hpos
    exact ⟨v0,(mF.mp hv0).1,aS (mF.mp hv0).2⟩
   obtain ⟨v0,hv0B,hv0r0⟩:=hex_v0
   let Q₀:=v0::R
   refine bEx hp hn hk hpart hdisj hXB hxB hminB Q₀
    (iPC hR (fun h=>dL.mp hdisj hv0B (hRR v0 h)) (fun _=>by rw [hGE];exact hv0r0))
    (by simp [Q₀]) (by simp [Q₀,hRlen];omega) (by simp [Q₀,hv0B])
    (fun a ha=>by simp [Q₀] at ha;rcases ha with rfl | h'<;>[exact Or.inl hv0B;exact Or.inr (hRR a h')])
    (by
     have hsub : R.toFinset⊆Q₀.toFinset∩XR:=fun a ha =>
      mIn.mpr ⟨mTF.mpr (by simp [Q₀,mTF.mp ha]),hRR a (mTF.mp ha)⟩
     have:=cLE hsub
     rw [tFC hR.1,hRlen] at this;omega)
 ·
   let GB : sG V :=
    { Adj:=fun a b=>G.Adj a b∧((a∈XB∧b∈XR)∨(a∈XR∧b∈XB))
      symm:=⟨fun _ _ h=>⟨aS h.1,h.2.symm.imp And.symm And.symm⟩⟩
      loopless:=⟨fun a h=>G.loopless.irrefl a h.1⟩ }
   by_cases hP2t : HasPath GB (XB∪XR) (2*t)
   · obtain ⟨P,hP,_,hPlen⟩:=hP2t
     have hP_G : IP G P:=⟨hP.1,fun i hi=>(hP.2 i hi).1⟩
     have hP_bip : ∀ i (hi : i+1 < P.length),(P[i]∈XB∧P[i+1]∈XR)∨(P[i]∈XR∧P[i+1]∈XB) :=
      fun i hi=>(hP.2 i hi).2
     obtain ⟨Q,hQ,hQlen,hQalt⟩:=bPO hdisj hP_G hP_bip t (by omega) hPlen
     by_cases hk0 : k=0
     · subst hk0
       have hreg : ∀ v : V,dIn G univ v=n+p:=fun v=>by
        have:=(hmax v).1;have:=hminB v;omega
       exact bK0C hN hp hn hpart hdisj (by omega) (by omega) hxB hxR hreg Q hQ (by omega) (by intro i hi;exact hQalt i (by omega))
     · have h2t_le : 2*t≤2*p+1:=by omega
       refine bEx hp hn hk hpart hdisj hXB hxB hminB Q hQ
        (by intro h;simp [h] at hQlen) (by omega)
        ((hQalt 0 (by omega)).1 (by omega))
        (fun a ha=>by
         obtain ⟨i,hi,rfl⟩:=gOM ha
         by_cases he : i%2=0<;>[exact Or.inl ((hQalt i hi).1 he);exact Or.inr ((hQalt i hi).2 (by omega))])
        (by
         let img:=(univ : Finset (Fin t)).image fun j=>Q[2*j.val+1]'(by omega)
         have hsub : img⊆Q.toFinset∩XR:=fun a ha=>by
          obtain ⟨j,_,rfl⟩:=mI.mp ha
          exact mIn.mpr ⟨mTF.mpr (gM _),(hQalt _ (by omega)).2 (by omega)⟩
         have hcard : img.card=t:=by
          rw [cII]; · simp
          · intro a b hab
            have:=cFV ((nInj.mp hQ.1)
             (a₁:=⟨2*a.val+1,by omega⟩) (a₂:=⟨2*b.val+1,by omega⟩) hab)
            dsimp at this;exact Fin.ext (by omega)
         have:=cLE hsub;omega)
   ·
     exfalso
     by_cases hs0 : s=0
     · have ht1 : t=1:=by omega
       obtain ⟨r0,hr0⟩:=cPs.mp (by omega : 0 < XR.card)
       exact hPt ⟨[r0],iPS r0,(fun a ha=>by simp at ha;subst ha;exact hr0),by simp [ht1]⟩
     · have ht2 : 2≤ t:=by omega
       have heR : ∑ r∈XR,dIn G XR r≤(t - 2)*XR.card:=eGP G XR t ht2 hPt
       have heBip : ∑ v∈XB∪XR,dIn GB (XB∪XR) v≤(2*t - 2)*(XB∪XR).card :=
        eGP GB (XB∪XR) (2*t) (by omega) hP2t
       have hsum_eq : ∑ r∈XR,dIn G XB r=∑ r∈XR,dIn G univ r - ∑ r∈XR,dIn G XR r:=by
        have hadd : ∑ r∈XR,dIn G XB r+∑ r∈XR,dIn G XR r=∑ r∈XR,dIn G univ r:=by
         rw [← sAD]
         refine sCg rfl fun r hr=>?_
         rw [← dUD G hdisj r,hpart]
         dsimp [dIn];congr 1;ext w;simp [mF,mE,mUv,and_true]
         exact fun ha he=>absurd (he▸aS ha) (hxR r hr)
        omega
       have he_lower : (n+s)*(n+1)≤∑ r∈XR,dIn G XB r:=by
        have htot : XR.card*(n+s)≤∑ r∈XR,dIn G univ r:=by
         calc XR.card*(n+s)=∑ _r∈XR,(n+s):=by simp
           _ ≤ ∑ r∈XR,dIn G univ r:=sLS fun r _=>hminB r
        have hXR' : XR.card=n+s:=by omega
        rw [hXR'] at htot heR
        have hmul : (t - 2)*(n+s)+(n+s)*(n+1)=(n+s)*(n+s):=by
         rw [Nat.mul_comm (t - 2),← Nat.mul_add,show (t - 2)+(n+1)=n+s by omega]
        omega
       have he_upper : 2*∑ r∈XR,dIn G XB r≤(2*t - 2)*(2*n+2*p):=by
        have hcardU : (XB∪XR).card=2*n+2*p:=by
         rw [cUD hdisj];omega
        have hbip_eq : ∑ v∈XB∪XR,dIn GB (XB∪XR) v=2*∑ r∈XR,dIn G XB r:=by
         rw [sum_union hdisj]
         have h1 : ∑ b∈XB,dIn GB (XB∪XR) b=∑ b∈XB,dIn G XR b :=
          sCg rfl fun b hb=>by
           dsimp [dIn];congr 1;ext w;simp [mF,mU,GB]
           exact ⟨fun ⟨_,ha,hs⟩=>hs.elim (fun ⟨_,hR⟩=>⟨hR,ha⟩) (fun ⟨hR,_⟩=>absurd hR (dL.mp hdisj hb)),
            fun ⟨hR,ha⟩=>⟨Or.inr hR,ha,Or.inl ⟨hb,hR⟩⟩⟩
         have h2 : ∑ r∈XR,dIn GB (XB∪XR) r=∑ r∈XR,dIn G XB r :=
          sCg rfl fun r hr=>by
           dsimp [dIn];congr 1;ext w;simp [mF,mU,GB]
           exact ⟨fun ⟨_,ha,hs⟩=>hs.elim (fun ⟨hB,_⟩=>absurd hr (dL.mp hdisj hB)) (fun ⟨_,hB⟩=>⟨hB,ha⟩),
            fun ⟨hB,ha⟩=>⟨Or.inl hB,ha,Or.inr ⟨hr,hB⟩⟩⟩
         rw [h1,h2,dSS G XB XR];omega
        rw [← hbip_eq, ← hcardU];exact heBip
       have hE : ∑ r∈XR,dIn G XB r≤2*s*(n+p):=by
        have h2t : 2*t - 2=2*s:=by omega
        rw [h2t] at he_upper
        have : 2*(2*s*(n+p))=2*s*(2*n+2*p):=by ring
        omega
       have hAB : 2*s*(n+p)<(n+s)*(n+1):=by
        have h1 : 2*s*(n+p)=s*n+s*(n+2*p):=by ring
        have h2 : (n+s)*(n+1)=s*n+n*n+n+s:=by ring
        have h3 : s*(n+2*p)≤ s*(2*n):=Nat.mul_le_mul_left s (by omega)
        have h4 : s*(2*n)=(2*s)*n:=by ring
        have h5 : (2*s)*n≤ n*n:=Nat.mul_le_mul_right n (by omega)
        omega
       omega
private lemma cKLp (p : ℕ) (hp : 2≤ p) :
  ∀ (m n : ℕ),1≤ m→2*p+1≤ n →
   ∀ {V : Type} [Fintype V] (G : sG V),
    Fintype.card V=2*n+2*m+2*p - 1 →
    (∀ v : V,dIn G univ v≤ n+m+2*p - 1∧dIn Gᶜ univ v≤ n+m+2*p - 1) →
    oL n m p ⊑ G∨oL n m p ⊑ Gᶜ:=by
 intro m
 induction m with
 | zero=>intro _ hm;omega
 | succ m ih =>
  intro n hm hn V _ G hN hmax
  cases m with
  | zero =>
   have hne : (univ : Finset V).Nonempty:=cPs.mp (by rw [cUv,hN];omega)
   let fmax : V→ℕ:=fun v=>max (dIn G univ v) (dIn Gᶜ univ v)
   obtain ⟨x,_,hxmax⟩:=exists_max_image univ fmax hne
   have hcore : ∀ (H : sG V),
     dIn H univ x=fmax x →
     (∀ v : V,dIn H univ v≤ dIn H univ x∧dIn Hᶜ univ v≤ dIn H univ x) →
     oL n 1 p ⊑ H:=by
    intro H hxH hHmax
    let XB:=(univ.erase x).filter (H.Adj x)
    let XR:=(univ.erase x).filter (fun w=>¬ H.Adj x w)
    have hpart : XB∪XR=univ.erase x:=by
     ext w;simp [XB,XR,mU,mF];tauto
    have hdisj : Disjoint XB XR:=dL.mpr fun w h1 h2 =>
     (mF.mp h2).2 (mF.mp h1).2
    have hXB : XB.card=dIn H univ x:=by
     dsimp [XB,dIn];congr 1;ext w
     simp [mF,mE,mUv,and_true,true_and]
     exact fun h he=>H.loopless.irrefl x (he▸h)
    have hXB_ge : n+p≤ XB.card:=by
     have hsum:=dCM H univ (mUv x);rw [cUv,hN] at hsum
     have hle:=(hHmax x).2;omega
    have hXB_le : XB.card≤ n+p+p:=by
     have:=(hmax x).1;have:=(hmax x).2
     have : fmax x≤ n+p+p:=by dsimp [fmax];omega
     omega
    let k:=XB.card - (n+p)
    have hXR : XR.card=n+p - k:=by
     have hu:=cUD hdisj
     rw [hpart,cEr (mUv x),cUv,hN] at hu;omega
    exact bBM1 (by omega) hp hn (by omega) hpart hdisj (by omega) hXR
     (fun w hw=>(mF.mp hw).2)
     (fun w hw=>(mF.mp hw).2)
     (fun v=>⟨by have:=(hHmax v).1;omega,by have:=(hHmax v).2;omega⟩)
   by_cases hside : dIn Gᶜ univ x≤ dIn G univ x
   · left
     have hxG : dIn G univ x=fmax x:=by dsimp [fmax];omega
     exact hcore G hxG fun v=>⟨(le_max_left _ _).trans (hxG▸hxmax v (mUv v)),
      (le_max_right _ _).trans (hxG▸hxmax v (mUv v))⟩
   · right
     have hxGc : dIn Gᶜ univ x=fmax x:=by dsimp [fmax];omega
     exact hcore Gᶜ hxGc fun v=>⟨(le_max_right _ _).trans (hxGc▸hxmax v (mUv v)),
      by rw [compl_compl];exact (le_max_left _ _).trans (hxGc▸hxmax v (mUv v))⟩
  | succ m' =>
   have hstep : oL (n+1) (m' +1) p ⊑ G∨oL (n+1) (m' +1) p ⊑ Gᶜ :=
    ih (n+1) (by omega) (by omega) G (by omega) (fun v=>⟨by have:=(hmax v).1;omega,by have:=(hmax v).2;omega⟩)
   have hlift : ∀ (H : sG V),
     (∀ v : V,dIn Hᶜ univ v≤ n+(m' +1+1)+2*p - 1) →
     oL (n+1) (m' +1) p ⊑ H →
     oL n (m' +1+1) p ⊑ H:=by
    intro H hHmax ⟨c⟩
    let P : List V:=List.ofFn fun i : Fin (2*p+1)=>c (Sum.inl i)
    let A : Finset V:=univ.image fun i : Fin (n+1)=>c (Sum.inr (Sum.inl i))
    let B : Finset V:=univ.image fun j : Fin (m' +1)=>c (Sum.inr (Sum.inr j))
    have hPlen : P.length=2*p+1:=by simp [P]
    have hP : IP H P:=iPF _ (fun i j h=>Sum.inl.inj (c.injective h)) fun i hi=>by
     apply c.toHom.map_rel;change (SimpleGraph.fromRel _).Adj _ _;rw [SimpleGraph.fromRel_adj]
     exact ⟨by intro he;have:=cFV (Sum.inl.inj he);dsimp at this;omega,
      Or.inl (by dsimp;rw [SimpleGraph.pathGraph_adj];left;rfl)⟩
    have hAcard : A.card=n+1:=by
     dsimp [A];rw [cII]; · simp
     · exact fun i j h=>Sum.inl.inj (Sum.inr.inj (c.injective h))
    have hBcard : B.card=m' +1:=by
     dsimp [B];rw [cII]; · simp
     · exact fun i j h=>Sum.inr.inj (Sum.inr.inj (c.injective h))
    have hAdisjP : ∀ a∈A,a∉P:=fun a ha hmem=>by
     obtain ⟨i,_,rfl⟩:=mI.mp ha
     obtain ⟨j,hj⟩:=mFn.mp hmem
     cases c.injective hj
    have hBdisjP : ∀ b∈B,b∉P:=fun b hb hmem=>by
     obtain ⟨i,_,rfl⟩:=mI.mp hb
     obtain ⟨j,hj⟩:=mFn.mp hmem
     cases c.injective hj
    have hABdisj : Disjoint A B:=dL.mpr fun a ha hb=>by
     obtain ⟨i,_,rfl⟩:=mI.mp ha
     obtain ⟨j,_,he⟩:=mI.mp hb
     cases c.injective he
    have hAadj : ∀ a∈A,H.Adj (P[0]'(by omega)) a:=fun a ha=>by
     obtain ⟨i,_,rfl⟩:=mI.mp ha
     dsimp [P];rw [gFn];apply c.toHom.map_rel
     change (SimpleGraph.fromRel _).Adj _ _;rw [SimpleGraph.fromRel_adj]
     exact ⟨(fun h=>by cases h),Or.inl rfl⟩
    have hBadj : ∀ b∈B,H.Adj (P[2*p]'(by omega)) b:=fun b hb=>by
     obtain ⟨j,_,rfl⟩:=mI.mp hb
     dsimp [P];rw [gFn];apply c.toHom.map_rel
     change (SimpleGraph.fromRel _).Adj _ _;rw [SimpleGraph.fromRel_adj]
     exact ⟨(fun h=>by cases h),Or.inl (by ext;simp [Fin.last])⟩
    let a2p:=P[2*p]'(by omega)
    by_cases hwin : ∃ w : V,w∉P∧w∉B∧H.Adj a2p w
    · obtain ⟨w,hwP,hwB,hwa⟩:=hwin
      by_cases hwA : w∈A
      · exact bCp P hP hPlen (A.erase w) (insert w B)
         (by rw [cEr hwA,hAcard];omega)
         (by rw [cIn hwB,hBcard])
         (fun a ha=>hAdisjP a (mFE ha))
         (fun b hb=>by rcases mIs.mp hb with rfl | hb'<;>[exact hwP;exact hBdisjP b hb'])
         (dL.mpr fun a ha hb=>by
          rcases mIs.mp hb with rfl | hb'
          · exact (mE.mp ha).1 rfl
          · exact dL.mp hABdisj (mFE ha) hb')
         (fun a ha=>hAadj a (mFE ha))
         (fun b hb=>by rcases mIs.mp hb with rfl | hb'<;>[exact hwa;exact hBadj b hb'])
      · obtain ⟨v,hv⟩:=cPs.mp (by omega : 0 < A.card)
        exact bCp P hP hPlen (A.erase v) (insert w B)
         (by rw [cEr hv,hAcard];omega)
         (by rw [cIn hwB,hBcard])
         (fun a ha=>hAdisjP a (mFE ha))
         (fun b hb=>by rcases mIs.mp hb with rfl | hb'<;>[exact hwP;exact hBdisjP b hb'])
         (dL.mpr fun a ha hb=>by
          rcases mIs.mp hb with rfl | hb'
          · exact hwA (mFE ha)
          · exact dL.mp hABdisj (mFE ha) hb')
         (fun a ha=>hAadj a (mFE ha))
         (fun b hb=>by rcases mIs.mp hb with rfl | hb'<;>[exact hwa;exact hBadj b hb'])
    · exfalso;push Not at hwin
      have hsub : univ.filter (H.Adj a2p)⊆(P.toFinset.erase a2p)∪B:=fun w hw=>by
       have hadj:=(mF.mp hw).2
       by_cases hwP : w∈P
       · exact mUL _ (mE.mpr ⟨fun he=>H.loopless.irrefl _ (he▸hadj),mTF.mpr hwP⟩)
       · by_cases hwB : w∈B
         · exact mUR _ hwB
         · exact absurd hadj (hwin w hwP hwB)
      have hd_le : dIn H univ a2p≤2*p+(m' +1):=by
       have:=cLE hsub
       have hu:=cUL (P.toFinset.erase a2p) B
       rw [cEr (mTF.mpr (gM _)),
         tFC hP.1,hPlen,hBcard] at hu
       dsimp [dIn];omega
      have hsum:=dCM H univ (mUv a2p);rw [cUv,hN] at hsum
      have:=hHmax a2p;omega
   rcases hstep with hG | hGc
   · exact Or.inl (hlift G (fun v=>(hmax v).2) hG)
   · exact Or.inr (hlift Gᶜ (fun v=>by rw [compl_compl];exact (hmax v).1) hGc)
private lemma jBC {V : Type*} [Fintype V] (G : sG V)
  (A B : Finset V) (k : ℕ) (hdisj : Disjoint A B)
  (hA2 : 2≤ A.card) (hAk : A.card≤ k) (hBk : B.card≤2*k - 2)
  (hdeg : ∀ a∈A,k≤ dIn G B a) :
  ∃ C : List V,IC G C∧C.length=2*A.card ∧
   (∀ (i : ℕ) (hi : i < C.length),(i%2=0→ C[i]∈A)∧(i%2=1→ C[i]∈B)):=by
 let isAlt : List V→ Prop:=fun C =>
  IC G C∧∃ m : ℕ,2≤ m∧C.length=2*m ∧
   ∀ (i : ℕ) (hi : i < C.length),(i%2=0→ C[i]∈A)∧(i%2=1→ C[i]∈B)
 have hA_ne_B : ∀ a∈A, ∀ b∈B,a≠b:=fun a ha b hb he=>dL.mp hdisj ha (he▸hb)
 have hcntA : ∀ C,isAlt C→ C.length / 2≤ A.card:=fun C ⟨hC,m,_,hml,hma⟩=>by
  let img:=(univ : Finset (Fin m)).image fun j=>C[2*j.val]'(by omega)
  have hc : img.card=m:=by
   rw [cII]; · simp
   · intro a b hab;have:=cFV ((nInj.mp hC.2.1) (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) hab);dsimp at this;ext;omega
  have hsub : img⊆A:=fun x hx=>by obtain ⟨j,_,rfl⟩:=mI.mp hx;exact (hma _ (by omega)).1 (by omega)
  have:=cLE hsub;omega
 have hexC4 : ∃ C,isAlt C:=by
  obtain ⟨a1,ha1,a2,ha2,hne⟩:=oLC.mp (by omega : 1 < A.card)
  have hcomm:=cNG G B a1 a2;have:=hdeg a1 ha1;have:=hdeg a2 ha2
  obtain ⟨b1,hb1,b2,hb2,hbne⟩:=oLC.mp (by omega : 1 < (B.filter fun b=>G.Adj a1 b∧G.Adj a2 b).card)
  have ⟨hb1B,ha1b1,ha2b1⟩:=mF.mp hb1
  have ⟨hb2B,ha1b2,ha2b2⟩:=mF.mp hb2
  exact ⟨[a1,b1,a2,b2],⟨by simp,by simp [hne,hbne,hA_ne_B _ ha1 _ hb1B,hA_ne_B _ ha1 _ hb2B,hA_ne_B _ ha2 _ hb1B,hA_ne_B _ ha2 _ hb2B,(hA_ne_B _ ha2 _ hb1B).symm],
   fun i hi=>match i with | 0=>ha1b1 | 1=>aS ha2b1 | 2=>ha2b2 | 3=>by simpa using aS ha1b2 | _+4=>by simp only [lCs,lNl] at hi;omega⟩,
   2,le_rfl,rfl,fun i hi=>match i with
    | 0=>⟨fun _=>ha1,by simp⟩ | 1=>⟨by simp,fun _=>hb1B⟩
    | 2=>⟨fun _=>ha2,by simp⟩ | 3=>⟨by simp,fun _=>hb2B⟩ | _+4=>by simp only [lCs,lNl] at hi;omega⟩
 let cands:=(Finset.Icc 2 A.card).filter fun r=>∃ C,isAlt C∧C.length=2*r
 obtain ⟨C0,hC0⟩:=hexC4;obtain ⟨r0,hr0_ge,hC0l,_⟩:=hC0.2
 have hcne : cands.Nonempty:=⟨r0,mF.mpr ⟨mIc.mpr ⟨hr0_ge,by have:=hcntA C0 hC0;omega⟩,C0,hC0,hC0l⟩⟩
 let r:=cands.max' hcne
 obtain ⟨hrI,C,hC,hClen⟩:=mF.mp (Finset.max'_mem cands hcne)
 change C.length=2*r at hClen
 have hr_ge : 2 ≤ r := (mIc.mp hrI).1
 have hr_le : r≤ A.card:=(mIc.mp hrI).2
 have hCalt : ∀ i (hi : i < C.length),(i%2=0→ C[i]∈A)∧(i%2=1→ C[i]∈B):=by obtain ⟨_,_,_,ha⟩:=hC.2;exact ha
 by_cases hdone : r=A.card
 · exact ⟨C,hC.1,by omega,hCalt⟩
 exfalso
 have hno_big : ∀ C',isAlt C' → C'.length≤2*r:=fun C' hC' =>by
  obtain ⟨m,hm2,hml,_⟩:=hC'.2
  have:=Finset.le_max' cands m (mF.mpr ⟨mIc.mpr ⟨hm2,by have:=hcntA C' hC';omega⟩,C',hC',hml⟩);omega
 let w : Fin r→ V:=fun i=>C[2*i.val]'(by omega)
 let b : Fin r→ V:=fun i=>C[2*i.val+1]'(by omega)
 have hwA : ∀ i,w i∈A:=fun i=>(hCalt _ (by omega)).1 (by omega)
 have hbB : ∀ i,b i∈B:=fun i=>(hCalt _ (by omega)).2 (by omega)
 have hCinj:=nInj.mp hC.1.2.1
 let CA : Finset V:=univ.image w;let CB : Finset V:=univ.image b
 have hCAc : CA.card=r:=by
  rw [cII]; · simp
  · intro i j he;ext;have:=cFV (hCinj (a₁:=⟨2*i.val,by omega⟩) (a₂:=⟨2*j.val,by omega⟩) he);dsimp at this;omega
 have hCBc : CB.card=r:=by
  rw [cII]; · simp
  · intro i j he;ext;have:=cFV (hCinj (a₁:=⟨2*i.val+1,by omega⟩) (a₂:=⟨2*j.val+1,by omega⟩) he);dsimp at this;omega
 obtain ⟨x,hx⟩:=cPs.mp (by have:=cSd (show CA⊆A from fun a ha=>by obtain ⟨i,_,rfl⟩:=mI.mp ha;exact hwA i);omega : 0 < (A \ CA).card)
 have ⟨hxA,hxCA⟩:=mS.mp hx
 have hxC : x∉C:=fun h=>by
  obtain ⟨i,hi,rfl⟩:=gOM h
  by_cases he : i%2=0
  · exact hxCA (mI.mpr ⟨⟨i / 2,by omega⟩,mUv _,by simp [w];congr 1;omega⟩)
  · exact hA_ne_B _ hxA _ ((hCalt i hi).2 (by omega)) rfl
 let B' :=B \ CB
 have hB'c : B'.card=B.card - r:=by rw [cSd (fun v hv=>by obtain ⟨i,_,rfl⟩:=mI.mp hv;exact hbB i),hCBc]
 have hnotC_B' : ∀ y∈B',y∉C:=fun y hy hm=>by
  obtain ⟨j,hj,he⟩:=gOM hm
  by_cases hp : j%2=0
  · exact hA_ne_B _ ((hCalt j hj).1 hp) y (mS.mp hy).1 he
  · exact (mS.mp hy).2 (mI.mpr ⟨⟨j / 2,by omega⟩,mUv _,by dsimp [b];rw [← he];congr 1;omega⟩)
 let Nx:=B'.filter (G.Adj x)
 let N : Fin r→ Finset V:=fun i=>B'.filter (G.Adj (w i))
 let I : Finset (Fin r):=univ.filter fun i=>G.Adj x (b i)
 set s:=I.card
 let nxt : Fin r→ Fin r:=fun i=>⟨(i.val+1)%r,nLt _ (by omega)⟩
 have hNx_ge : k - s≤ Nx.card:=by
  have hsub : B.filter (G.Adj x)⊆Nx∪I.image b:=fun y hy=>by
   obtain ⟨hyB,ha⟩:=mF.mp hy
   by_cases hc : y∈CB
   · obtain ⟨i,_,rfl⟩:=mI.mp hc;exact mUR _ (mI.mpr ⟨i,mF.mpr ⟨mUv _,ha⟩,rfl⟩)
   · exact mUL _ (mF.mpr ⟨mS.mpr ⟨hyB,hc⟩,ha⟩)
  have:=(cLE hsub).trans (cUL _ _)
  have : (I.image b).card≤ s:=cIL
  have:=hdeg x hxA;dsimp [dIn] at this;omega
 have hNi_ge : ∀ i : Fin r,k - r≤(N i).card:=fun i=>by
  have h1:=dDG G B CB (w i);rw [hCBc] at h1;have h2:=hdeg (w i) (hwA i);dsimp [N,B',dIn] at h1 h2 ⊢;omega
 have hno_insert_xy : ∀ (C0 : List V) (y : V),IC G C0→∀ (hC0l : C0.length=2*r),(∀ z,z∈C0↔z∈C) →
   (∀ t (ht : t < C0.length),(t%2=0→ C0[t]∈B)∧(t%2=1→ C0[t]∈A)) →
   y∈B' → G.Adj x y→ G.Adj x (C0[0]'(by omega))→ G.Adj (C0[2*r - 1]'(by omega)) y→ False:=by
  intro C0 y hC0 hC0l hC0m hC0a hyB' hxy hx0 hly
  let C' :=x::(C0++[y])
  have hCp : IP G C' :=iPC
   (iPN (by simpa using iPCT hC0 le_rfl) (fun h=>hnotC_B' y hyB' ((hC0m y).mp h))
    (fun _=>by rw [gLE];simpa [hC0l] using hly))
   (fun h=>by simp at h;rcases h with h' | h'<;>[exact hxC ((hC0m x).mp h');exact hA_ne_B _ hxA y (mS.mp hyB').1 h'])
   (fun _=>by rw [hGE,gAL (by omega)];exact hx0)
  have hCl : C'.length=2*(r+1):=by simp [C',hC0l];omega
  have:=hno_big C' ⟨iCP hCp (by omega) (by
   have hl : C'[C'.length - 1]'(by omega)=y:=by dsimp [C'];simp [hC0l]
   rw [hl];exact aS hxy),r+1,by omega,hCl,fun t ht=>by
   cases t with
   | zero=>exact ⟨fun _=>hxA,by simp⟩
   | succ t' =>
    dsimp [C']
    by_cases hlt : t' < C0.length
    · rw [gAL hlt];exact ⟨fun hp=>(hC0a t' hlt).2 (by omega),fun hp=>(hC0a t' hlt).1 (by omega)⟩
    · rw [gAR (by omega)];simp [show t' - C0.length=0 by omega,gCZ]
      exact ⟨fun hp=>by omega,fun _=>(mS.mp hyB').1⟩⟩;omega
 have hrot_alt : ∀ (rot : ℕ) (rev : Bool),
   let Cr0:=C.drop (rot%C.length)++C.take (rot%C.length)
   let Cr:=if rev then Cr0.reverse else Cr0
   IC G Cr∧Cr.length=2*r∧(∀ z,z∈Cr↔z∈C) ∧
   (rot%2=1→ rev=false→∀ t (ht : t < Cr.length),(t%2=0→ Cr[t]∈B)∧(t%2=1→ Cr[t]∈A)) ∧
   (rot%2=0→ rev=true→∀ t (ht : t < Cr.length),(t%2=0→ Cr[t]∈B)∧(t%2=1→ Cr[t]∈A)):=by
  intro rot rev Cr0 Cr
  have hCr0 : IC G Cr0:=iCR hC.1 rot
  have hCr0l : Cr0.length=2*r:=by dsimp [Cr0];simp [lAp,lDr,lTk];omega
  refine ⟨by dsimp [Cr];split_ifs<;>[exact iCRv hCr0;exact hCr0],
   by dsimp [Cr];split_ifs<;>simp [hCr0l],
   fun z=>by dsimp [Cr];split_ifs<;>[exact mRv.trans (iCMR rot z);exact iCMR rot z],
   fun hp hr t ht=>by
    subst hr;dsimp [Cr,Cr0] at ht ⊢
    have htl : t < C.length:=by rw [hClen,← hCr0l];exact ht
    rw [iCGR rot t (by omega) htl];simp only [hClen]
    have hpar : ((rot+t)%(2*r))%2=(rot+t)%2:=Nat.mod_mod_of_dvd _ ⟨r,rfl⟩
    have hidx : (rot+t)%(2*r) < C.length:=by rw [hClen];exact nLt _ (by omega)
    exact ⟨fun he=>(hCalt _ hidx).2 (by omega),fun ho=>(hCalt _ hidx).1 (by omega)⟩,
   fun hp hr t ht=>by
    subst hr;dsimp [Cr] at ht ⊢;rw [lRv] at ht
    simp only [gRv,hCr0l];dsimp [Cr0]
    rw [iCGR rot (2*r - 1 - t) (by omega) (by omega)];simp only [hClen]
    have hpar : ((rot+(2*r - 1 - t))%(2*r))%2=(rot+(2*r - 1 - t))%2:=Nat.mod_mod_of_dvd _ ⟨r,rfl⟩
    have hidx : (rot+(2*r - 1 - t))%(2*r) < C.length:=by rw [hClen];exact nLt _ (by omega)
    exact ⟨fun he=>(hCalt _ hidx).2 (by omega),fun ho=>(hCalt _ hidx).1 (by omega)⟩⟩
 by_cases hs0 : s=0
 · let i0 : Fin r:=⟨0,by omega⟩;let i1 : Fin r:=nxt i0
   have hcomm : ∀ i : Fin r,2≤(Nx∩N i).card:=fun i=>by
    have h1:=cUAI Nx (N i)
    have h2:=cLE (uSb (fSb _ _) (fSb _ _) : Nx∪N i⊆B')
    have:=hNi_ge i;omega
   obtain ⟨y,hy⟩:=cPs.mp (by have:=hcomm i0;omega : 0 < (Nx∩N i0).card)
   obtain ⟨z,hz⟩:=cPs.mp (by have h1:=lSd {y} (Nx∩N i1);have h2:=hcomm i1;rw [cSg] at h1;omega : 0 < ((Nx∩N i1) \ {y}).card)
   have ⟨hyNx,hyN0⟩:=mIn.mp hy
   have ⟨hzI,hzy⟩:=mS.mp hz;have ⟨hzNx,hzN1⟩:=mIn.mp hzI
   have hyB' :=(mF.mp hyNx).1;have hzB' :=(mF.mp hzNx).1
   let Cr:=C.drop (2%C.length)++C.take (2%C.length)
   have hCr : IC G Cr:=iCR hC.1 2
   have hCrl : Cr.length=2*r:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
   let seg:=Cr.take (2*r - 1)
   have hsegl : seg.length=2*r - 1:=by simp [seg,lTk];omega
   have h0 : seg[0]'(by omega)=w i1:=by
    dsimp [seg,Cr,w,i1,nxt,i0];rw [gTk,iCGR _ _ (by omega) (by omega)];simp only [hClen]
    congr 1;by_cases hl : 1=r; · omega
    · rw [nML (by omega),nML (by omega)]
   have hl : seg[2*r - 2]'(by omega)=w i0:=by
    dsimp [seg,Cr,w,i0];rw [gTk,iCGR _ _ (by omega) (by omega)];simp only [hClen]
    congr 1;rw [show 2+(2*r - 2)=2*r by omega,nMS]
   have htail : IP G [y,x,z]:=⟨by simp [hA_ne_B _ hxA y (mS.mp hyB').1 |>.symm,hA_ne_B _ hxA z (mS.mp hzB').1,(by simp at hzy;exact Ne.symm hzy)],
    fun j hj=>match j with | 0=>aS (mF.mp hyNx).2 | 1=>(mF.mp hzNx).2 | _+2=>by simp only [lCs,lNl] at hj;omega⟩
   let C' :=seg++[y,x,z]
   have hCp : IP G C' :=iPA (iPCT hCr (by omega)) htail
    (fun u hu ht=>by
     have hm:=(iCMR 2 u).mp (mOT hu)
     simp at ht;rcases ht with rfl | rfl | rfl<;>[exact hnotC_B' u hyB' hm;exact hxC hm;exact hnotC_B' u hzB' hm])
    (fun _ _=>by rw [gLE];simp [hsegl,show 2*r - 1 - 1=2*r - 2 by omega,hl,List.head_cons];exact (mF.mp hyN0).2)
   have hCl : C'.length=2*(r+1):=by simp [C',hsegl];omega
   have:=hno_big C' ⟨iCP hCp (by omega) (by
    rw [show C'[C'.length - 1]'(by omega)=z by rw [← gLE (by simp [C'])];simp [C'],
      gAL (by omega),h0];exact aS (mF.mp hzN1).2),
    r+1,by omega,hCl,fun t ht=>by
    dsimp [C'];by_cases h1 : t < seg.length
    · rw [gAL h1];dsimp [seg,Cr];rw [gTk,iCGR _ _ (by omega) (by omega)]
      have hpar : ((2+t)%C.length)%2=(2+t)%2:=Nat.mod_mod_of_dvd _ ⟨r,hClen⟩
      have hidx : (2+t)%C.length < C.length:=nLt _ (by omega)
      exact ⟨fun hp=>(hCalt _ hidx).1 (by omega),fun hp=>(hCalt _ hidx).2 (by omega)⟩
    · rw [gAR (by omega)]
      rcases (show t - seg.length=0∨t - seg.length=1∨t - seg.length=2 by omega) with h | h | h <;>
       simp [h,hxA,(mS.mp hyB').1,(mS.mp hzB').1]<;>omega⟩
   omega
 · have hdx : ∀ i∈I,Disjoint Nx (N i)∧Disjoint Nx (N (nxt i)):=fun i hi=>by
    have hbi : G.Adj x (b i):=(mF.mp hi).2
    constructor<;>refine dL.mpr fun y hyNx hyN=>?_
    · obtain ⟨hC0,hC0l,hC0m,hC0a,_⟩:=hrot_alt (2*i.val+1) false
      refine hno_insert_xy _ y hC0 hC0l hC0m (hC0a (by omega) rfl) (mF.mp hyNx).1 (mF.mp hyNx).2 ?_ ?_
      · dsimp;rw [iCGR (2*i.val+1) 0 (by omega) (by omega)];simp only [hClen,Nat.add_zero,nML (show 2*i.val+1 < 2*r by omega)];exact hbi
      · dsimp;rw [iCGR (2*i.val+1) (2*r - 1) (by omega) (by omega)];simp only [hClen,show 2*i.val+1+(2*r - 1)=2*i.val+2*r by omega,nAR,nML (show 2*i.val < 2*r by omega)]
        exact (mF.mp hyN).2
    · obtain ⟨hC0,hC0l,hC0m,_,hC0a⟩:=hrot_alt (2*i.val+2) true
      refine hno_insert_xy _ y hC0 hC0l hC0m (hC0a (by omega) rfl) (mF.mp hyNx).1 (mF.mp hyNx).2 ?_ ?_
      · have hrl : (C.drop ((2*i.val+2)%C.length)++C.take ((2*i.val+2)%C.length)).length=2*r:=by simp [lAp,lDr,lTk];omega
        dsimp;simp only [gRv,hrl,Nat.sub_zero]
        rw [iCGR (2*i.val+2) (2*r - 1) (by omega) (by omega)];simp only [hClen,show 2*i.val+2+(2*r - 1)=2*i.val+1+2*r by omega,nAR,nML (show 2*i.val+1 < 2*r by omega)]
        exact hbi
      · have hrl : (C.drop ((2*i.val+2)%C.length)++C.take ((2*i.val+2)%C.length)).length=2*r:=by simp [lAp,lDr,lTk];omega
        dsimp;simp only [gRv,hrl,Nat.sub_self]
        rw [iCGR (2*i.val+2) 0 (by omega) (by omega)];simp only [hClen,Nat.add_zero]
        have : (2*i.val+2)%(2*r)=2*((i.val+1)%r):=by
         by_cases hl : i.val+1=r; · rw [show 2*i.val+2=2*r by omega,nMS,hl,nMS]
         · rw [nML (by omega),nML (by omega)];omega
        simpa [w,nxt,this] using (mF.mp hyN).2
   by_cases hs1 : s=1
   · obtain ⟨i,hi⟩:=cPs.mp (by omega : 0 < I.card)
     have hle:=cLE (uSb (fSb _ _) (fSb _ _) : Nx∪N i⊆B')
     rw [cUD (hdx i hi).1] at hle;have:=hNi_ge i;omega
   · have hdisj_p : ∀ i∈I, ∀ j∈I,i≠j→ Disjoint (N (nxt i)) (N (nxt j)):=fun i hi j hj hij =>
      dL.mpr fun z hz1 hz2=>by
       have hzB' :=(mF.mp hz1).1
       let d:=(j.val+r - i.val)%r
       have hdl : d < r:=nLt _ (by omega)
       have hjd : (i.val+d)%r=j.val:=by
        by_cases hle : i.val≤ j.val
        · have : d=j.val - i.val:=by dsimp [d];rw [show j.val+r - i.val=(j.val - i.val)+r by omega,nAR,nML (by omega)]
          rw [this,show i.val+(j.val - i.val)=j.val by omega,nML j.isLt]
        · have : d=j.val+r - i.val:=nML (by omega)
          rw [this,show i.val+(j.val+r - i.val)=j.val+r by omega,nAR,nML j.isLt]
       have hd1 : 1≤ d:=by
        by_contra hc;have h0 : d=0:=by omega
        exact hij (Fin.ext (by rw [h0,Nat.add_zero,nML i.isLt] at hjd;exact hjd))
       let Cr0:=C.drop ((2*i.val+2)%C.length)++C.take ((2*i.val+2)%C.length)
       let Cr1:=Cr0.reverse
       have hCr1 : IC G Cr1:=iCRv (iCR hC.1 (2*i.val+2))
       have hCr1l : Cr1.length=2*r:=by simp [Cr1,Cr0,lAp,lDr,lTk];omega
       have hget : ∀ t (ht : t < 2*r),Cr1[t]'(by omega)=C[(2*i.val+1+2*r - t)%(2*r)]'(by rw [hClen];exact nLt _ (by omega)):=fun t ht=>by
        have h0l : Cr0.length=2*r:=by simp [Cr0,lAp,lDr,lTk];omega
        dsimp [Cr1];simp only [gRv,h0l];dsimp [Cr0]
        rw [iCGR (2*i.val+2) (2*r - 1 - t) (by omega) (by omega)];simp only [hClen];congr 1;congr 1;omega
       let s1:=Cr1.take (2*(r - d));let s2:=Cr1.drop (2*(r - d))
       have hs1l : s1.length=2*(r - d):=by simp [s1,lTk];omega
       have hs2l : s2.length=2*d:=by simp [s2,lDr];omega
       have h0_s1 : s1[0]'(by omega)=b i:=by
        dsimp [s1];rw [gTk,hget 0 (by omega)];dsimp [b];congr 1
        rw [nAR,nML (by omega)]
       have hl_s1 : s1[2*(r - d) - 1]'(by omega)=w (nxt j):=by
        dsimp [s1];rw [gTk,hget _ (by omega)];dsimp [w,nxt];congr 1
        have h1:=nDM (i.val+d) r;have hm2 : 2*r*((i.val+d) / r)=2*(r*((i.val+d) / r)):=Nat.mul_assoc 2 r _
        rw [show 2*i.val+1+2*r - (2*(r - d) - 1)=2*(j.val+1)+2*r*((i.val+d) / r) by omega,nAM,Nat.mul_mod_mul_left]
       have h0_s2 : s2[0]'(by omega)=b j:=by
        dsimp [s2];rw [gDr,hget _ (by omega)];dsimp [b];congr 1
        have h1:=nDM (i.val+d) r;have hm2 : 2*r*((i.val+d) / r)=2*(r*((i.val+d) / r)):=Nat.mul_assoc 2 r _
        rw [show 2*i.val+1+2*r - 2*(r - d)=(2*j.val+1)+2*r*((i.val+d) / r) by omega,nAM,nML (by omega)]
       have hl_s2 : s2[2*d - 1]'(by omega)=w (nxt i):=by
        dsimp [s2];rw [gDr,hget _ (by omega)];dsimp [w,nxt];congr 1
        rw [show 2*i.val+1+2*r - (2*(r - d)+(2*d - 1))=2*(i.val+1) by omega]
        by_cases hl : i.val+1=r; · rw [hl,nMS,nMS]
        · rw [nML (by omega),nML (by omega)]
       have hdj12 : ∀ u∈s1,u∉s2:=fun u h1 h2=>by
        have hn : (Cr1.take (2*(r - d))++Cr1.drop (2*(r - d))).Nodup:=by simpa [tAD] using hCr1.2.1
        exact (nAp.mp hn).2.2 u h1 u h2 rfl
       have hz_nCr : z∉Cr1:=fun h=>hnotC_B' z hzB' ((iCMR _ z).mp (mRv.mp h))
       have hx_nCr : x∉Cr1:=fun h=>hxC ((iCMR _ x).mp (mRv.mp h))
       let C' :=x::((s1++[z])++s2.reverse)
       have hCp : IP G C' :=iPC
        (iPA (iPN (iPCT hCr1 (by omega)) (fun h=>hz_nCr (mOT h))
         (fun _=>by rw [gLE];simp [hs1l,hl_s1];exact (mF.mp hz2).2))
         (iPR (iPDr (by simpa using iPCT hCr1 le_rfl) _))
         (fun u h1 h2=>by simp at h1;rcases h1 with h1' | rfl<;>[exact hdj12 u h1' (mRv.mp h2);exact hz_nCr (mOD (mRv.mp h2))])
         (fun _ h2=>by rw [gLA _ (by simp),getLast_singleton,hGE,gRv];simp [hs2l,hl_s2];exact aS (mF.mp hz1).2))
        (fun h=>by simp at h;rcases h with h1 | h1 | h2<;>[exact hx_nCr (mOT h1);exact hA_ne_B _ hxA z (mS.mp hzB').1 h1;exact hx_nCr (mOD h2)])
        (fun _=>by rw [hGE,gAL (by simp [hs1l]),gAL (by omega),h0_s1];exact (mF.mp hi).2)
       have hCl : C'.length=2*(r+1):=by simp [C',hs1l,hs2l];omega
       have:=hno_big C' ⟨iCP hCp (by omega) (by
        have hl : C'[C'.length - 1]'(by omega)=b j:=by
         have hs2n : s2≠[]:=by intro h;simp [h] at hs2l;omega
         rw [← gLE (by simp [C'])];dsimp [C']
         rw [List.getLast_cons (by simp [hs2n]),gLA _ (by simpa using hs2n),List.getLast_reverse,hGE,h0_s2]
        rw [hl];exact aS (mF.mp hj).2),r+1,by omega,hCl,fun t ht=>by
        cases t with
        | zero=>exact ⟨fun _=>hxA,by simp⟩
        | succ t' =>
         dsimp [C']
         by_cases h1 : t' < s1.length
         · rw [gAL (by simp;omega),gAL h1];dsimp [s1];rw [gTk,hget t' (by omega)]
           have hpar : ((2*i.val+1+2*r - t')%(2*r))%2=(2*i.val+1+2*r - t')%2:=Nat.mod_mod_of_dvd _ ⟨r,rfl⟩
           have hidx : (2*i.val+1+2*r - t')%(2*r) < C.length:=by rw [hClen];exact nLt _ (by omega)
           exact ⟨fun hp=>(hCalt _ hidx).1 (by omega),fun hp=>(hCalt _ hidx).2 (by omega)⟩
         · by_cases h2 : t' =s1.length
           · rw [gAL (by simp;omega),gAR (by omega)];simp [h2,gCZ]
             exact ⟨fun hp=>by omega,fun _=>(mS.mp hzB').1⟩
           · rw [gAR (by simp;omega),gRv];dsimp [s2]
             rw [gDr,hget _ (by simp [hs1l] at ht ⊢;omega)]
             simp [hs1l,hCr1l,show 2*r - 2*(r - d)=2*d by omega] at ht ⊢
             set idx':=2*i.val+1+2*r - (2*(r - d)+(2*d - 1 - (t' - (2*(r - d)+1))))
             have hpar : (idx'%(2*r))%2=idx'%2:=Nat.mod_mod_of_dvd _ ⟨r,rfl⟩
             have hidx : idx'%(2*r) < C.length:=by rw [hClen];exact nLt _ (by omega)
             exact ⟨fun hp=>(hCalt _ hidx).1 (by omega),fun hp=>(hCalt _ hidx).2 (by omega)⟩⟩
       omega
     have htot : Nx.card+∑ i∈I,(N (nxt i)).card≤ B'.card:=by
      have hsub : Nx∪I.biUnion (fun i=>N (nxt i))⊆B' :=uSb (fSb _ _) (biUnion_subset.mpr fun _ _=>fSb _ _)
      have hcard:=cLE hsub
      rw [cUD (dL.mpr fun z hz1 hz2=>by obtain ⟨i,hi,hzi⟩:=mBU.mp hz2;exact dL.mp (hdx i hi).2 hz1 hzi),cBU hdisj_p] at hcard;exact hcard
     have hsum_lb : s*(k - r)≤∑ i∈I,(N (nxt i)).card:=by
      calc s*(k - r)=∑ _i∈I,(k - r):=by simp [s]
        _ ≤ ∑ i∈I,(N (nxt i)).card:=sLS fun i _=>hNi_ge (nxt i)
     have hsr : s≤ r:=by have:=cLU I;simpa using this
     have hmul : s - 1≤(s - 1)*(k - r):=Nat.le_mul_of_pos_right _ (by omega)
     have hsplit : s*(k - r)=(k - r)+(s - 1)*(k - r):=by
      conv_lhs=>rw [show s=1+(s - 1) by omega]
      rw [Nat.add_mul,Nat.one_mul]
     omega
private lemma ramsey_c4 {V : Type*} [Fintype V] (G : sG V) (hN : 6≤ Fintype.card V) :
  (∃ C : List V,IC G C∧C.length=4)∨(∃ C : List V,IC Gᶜ C∧C.length=4):=by
 obtain ⟨W,_,hWcard⟩:=exS (show 6≤(univ : Finset V).card by simpa using hN)
 obtain ⟨v,hv⟩:=cPs.mp (by omega : 0 < W.card)
 have hmain : ∀ (H : sG V),3≤ dIn H (W.erase v) v →
    (∃ C : List V,IC H C∧C.length=4)∨(∃ C : List V,IC Hᶜ C∧C.length=4):=by
   intro H hdv
   let S:=(W.erase v).filter (H.Adj v)
   have hvS : v∉S:=fun h=>(mE.mp (mF.mp h).1).1 rfl
   by_cases hred_pair : ∃ u∈S, ∃ w∈S,u≠w∧∃ z∈W.erase v,z≠u∧z≠w∧H.Adj u z∧H.Adj w z
   · obtain ⟨u,hu,w,hw,huw,z,hzW,hzu,hzw,huz,hwz⟩:=hred_pair
     have hzv : z≠v:=(mE.mp hzW).1
     left;refine ⟨[v,u,z,w],⟨by simp,by
      simp [show v≠u from fun h=>hvS (h▸hu),hzv.symm,
       show v≠w from fun h=>hvS (h▸hw),hzu.symm,huw,hzw],fun i hi=>by
       match i with
       | 0=>exact (mF.mp hu).2
       | 1=>exact huz
       | 2=>exact aS hwz
       | 3=>simpa using aS (mF.mp hw).2
       | i+4=>simp only [lCs,lNl] at hi;omega⟩,rfl⟩
   · push Not at hred_pair
     by_cases hS4 : 4≤ S.card
     · obtain ⟨S4,hS4sub,hS4card⟩:=exS hS4
       let l:=S4.toList
       have hl_len : l.length=4:=by simp [l,hS4card]
       have hinj:=nInj.mp (show l.Nodup from nTL S4)
       have hne : ∀ x y : Fin 4,x≠y→ l[x.val]'(by omega)≠l[y.val]'(by omega):=fun x y h he =>
        h (Fin.ext (by simpa using cFV (hinj (a₁:=⟨x.val,by omega⟩) (a₂:=⟨y.val,by omega⟩) he)))
       have hnt : ∀ i j k : Fin 4,i≠j→ j≠k→ i≠k→ H.Adj (l[i.val]'(by omega)) (l[j.val]'(by omega))→
         ¬ H.Adj (l[k.val]'(by omega)) (l[j.val]'(by omega)):=fun i j k hij hjk hik h1 h2 =>
        hred_pair _ (hS4sub (mTL.mp (gM _))) _ (hS4sub (mTL.mp (gM _))) (hne i k hik)
         _ (mF.mp (hS4sub (mTL.mp (gM _)))).1 (hne j i hij.symm) (hne j k hjk) h1 h2
       have hmk : ∀ a b c d : Fin 4,a≠b→ a≠c→ a≠d→ b≠c→ b≠d→ c≠d →
         ¬ H.Adj (l[a.val]'(by omega)) (l[b.val]'(by omega)) →
         ¬ H.Adj (l[b.val]'(by omega)) (l[c.val]'(by omega)) →
         ¬ H.Adj (l[c.val]'(by omega)) (l[d.val]'(by omega)) →
         ¬ H.Adj (l[d.val]'(by omega)) (l[a.val]'(by omega)) →
         ∃ C : List V,IC Hᶜ C∧C.length=4:=fun a b c d hab hac had hbc hbd hcd h1 h2 h3 h4 =>
        ⟨[l[a.val]'(by omega),l[b.val]'(by omega),l[c.val]'(by omega),l[d.val]'(by omega)],
         ⟨by simp,by simp [hne a b hab,hne a c hac,hne a d had,hne b c hbc,hne b d hbd,hne c d hcd],
          fun i hi=>by
           match i with
           | 0=>exact ⟨hne a b hab,h1⟩
           | 1=>exact ⟨hne b c hbc,h2⟩
           | 2=>exact ⟨hne c d hcd,h3⟩
           | 3=>simpa using (⟨hne d a had.symm,h4⟩ : Hᶜ.Adj _ _)
           | i+4=>simp only [lCs,lNl] at hi;omega⟩,rfl⟩
       right
       by_cases e01 : H.Adj (l[0]'(by omega)) (l[1]'(by omega))
       · exact hmk 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun h=>hnt 1 0 2 (by decide) (by decide) (by decide) (aS e01) (aS h))
          (fun h=>hnt 0 1 2 (by decide) (by decide) (by decide) e01 h)
          (fun h=>hnt 0 1 3 (by decide) (by decide) (by decide) e01 (aS h))
          (fun h=>hnt 1 0 3 (by decide) (by decide) (by decide) (aS e01) h)
       · by_cases e23 : H.Adj (l[2]'(by omega)) (l[3]'(by omega))
         · exact hmk 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fun h=>hnt 3 2 0 (by decide) (by decide) (by decide) (aS e23) h)
            (fun h=>hnt 3 2 1 (by decide) (by decide) (by decide) (aS e23) (aS h))
            (fun h=>hnt 2 3 1 (by decide) (by decide) (by decide) e23 h)
            (fun h=>hnt 2 3 0 (by decide) (by decide) (by decide) e23 (aS h))
         · by_cases e02 : H.Adj (l[0]'(by omega)) (l[2]'(by omega))
           · exact hmk 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              e01 (fun h=>hnt 0 2 1 (by decide) (by decide) (by decide) e02 h) e23
              (fun h=>hnt 2 0 3 (by decide) (by decide) (by decide) (aS e02) h)
           · by_cases e13 : H.Adj (l[1]'(by omega)) (l[3]'(by omega))
             · exact hmk 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                e01 (fun h=>hnt 3 1 2 (by decide) (by decide) (by decide) (aS e13) (aS h)) e23
                (fun h=>hnt 1 3 0 (by decide) (by decide) (by decide) e13 (aS h))
             · exact hmk 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                e01 e13 (fun h=>e23 (aS h)) (fun h=>e02 (aS h))
     · have hSc3 : S.card=3:=by dsimp [dIn] at hdv;dsimp [S] at hS4 ⊢;omega
       let T:=(W.erase v) \ S
       have hTcard : T.card=2:=by
        have:=cSd (fSb (H.Adj v) (W.erase v))
        rw [cEr hv,hWcard,hSc3] at this;omega
       obtain ⟨x,hx,y,hy,hxy⟩:=oLC.mp (by omega : 1 < T.card)
       let U:=insert v S
       have hUcard : U.card=4:=by rw [cIn hvS,hSc3]
       have hdegU : ∀ z∈T,3≤ dIn Hᶜ U z:=fun z hz=>by
        have hzW : z∈W.erase v:=(mS.mp hz).1
        have hzS : z∉S:=(mS.mp hz).2
        have hzv : z≠v:=(mE.mp hzW).1
        have hzU : z∉U:=fun h=>(mIs.mp h).elim hzv hzS
        have hred_le : dIn H U z≤1:=by
         by_contra hc;obtain ⟨u,hu,w,hw,huw⟩:=oLC.mp (by dsimp [dIn] at hc;omega : 1 < (U.filter (H.Adj z)).card)
         have hnot_v : ∀ a∈U,H.Adj z a→ a∈S:=fun a ha hza=>by
          rcases mIs.mp ha with rfl | haS
          · exact absurd (aS hza|>fun h=>mF.mpr ⟨hzW,h⟩) hzS
          · exact haS
         have huS:=hnot_v u (mF.mp hu).1 (mF.mp hu).2
         have hwS:=hnot_v w (mF.mp hw).1 (mF.mp hw).2
         exact hred_pair u huS w hwS huw z hzW (fun h=>hzS (h▸huS)) (fun h=>hzS (h▸hwS))
          (aS (mF.mp hu).2) (aS (mF.mp hw).2)
        have hsum:=dCN H U hzU;omega
       have hcomm:=cNG Hᶜ U x y
       have hcomm' : dIn Hᶜ U x+dIn Hᶜ U y - U.card≤(U.filter fun a=>Hᶜ.Adj x a∧Hᶜ.Adj y a).card:=by convert hcomm
       have:=hdegU x hx;have:=hdegU y hy;rw [hUcard] at hcomm'
       obtain ⟨u,hu,w,hw,huw⟩:=oLC.mp (by omega : 1 < (U.filter fun a=>Hᶜ.Adj x a∧Hᶜ.Adj y a).card)
       have ⟨huU,hxu,hyu⟩:=mF.mp hu
       have ⟨hwU,hxw,hyw⟩:=mF.mp hw
       have hne_TU : ∀ z∈T, ∀ a∈U,z≠a:=fun z hz a ha he=>by
        rcases mIs.mp (he▸ha) with h | h
        · exact (mE.mp (mS.mp hz).1).1 h
        · exact (mS.mp hz).2 h
       right;refine ⟨[x,u,y,w],⟨by simp,by
        simp [hne_TU x hx u huU,hxy,hne_TU x hx w hwU,(hne_TU y hy u huU).symm,huw,hne_TU y hy w hwU],
        fun i hi=>by
         match i with
         | 0=>exact hxu
         | 1=>exact aS hyu
         | 2=>exact hyw
         | 3=>simpa using aS hxw
         | i+4=>simp only [lCs,lNl] at hi;omega⟩,rfl⟩
 have hsum:=dCM G W hv
 by_cases h : 3≤ dIn G W v
 · exact hmain G (by
   have heq : dIn G (W.erase v) v=dIn G W v:=by
    dsimp [dIn];congr 1;ext w;simp [mF,mE]
    exact fun ha _ he=>G.loopless.irrefl v (he▸ha)
   omega)
 · have h' :=hmain Gᶜ (by
    have heq : dIn Gᶜ (W.erase v) v=dIn Gᶜ W v:=by
     dsimp [dIn];congr 1;ext w;simp [mF,mE]
     exact fun hne _ _ he=>hne he.symm
    omega)
   rw [compl_compl] at h';exact h'.symm
private lemma mCE {p : ℕ} (hp : 3≤ p) {V : Type*} (G : sG V)
  {t : ℕ} (ht : 2*p≤ t)
  (hc : (∃ C : List V,IC G C∧C.length=t)∨(∃ C : List V,IC Gᶜ C∧C.length=t)) :
  (∃ C : List V,IC G C∧C.length=2*p)∨(∃ C : List V,IC Gᶜ C∧C.length=2*p):=by
 have hodd_step : ∀ (H : sG V) (C : List V) (q : ℕ),p≤ q→ IC H C→ C.length=2*q+1 →
   (∃ C' : List V,IC H C' ∧C'.length=2*q)∨(∃ C' : List V,IC Hᶜ C' ∧C'.length=2*q):=by
  intro H C q hq hC hClen
  by_cases h2 : ∃ (i : ℕ) (hi : i < 2*q+1),H.Adj (C[i]'(by omega)) (C[(i+2)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega)))
  · obtain ⟨i,hi,hadj⟩:=h2
    let Cr:=C.drop ((i+2)%C.length)++C.take ((i+2)%C.length)
    have hCr : IC H Cr:=iCR hC (i+2)
    have hCr_len : Cr.length=2*q+1:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
    let P:=Cr.take (2*q)
    have hPlen : P.length=2*q:=by simp [P,lTk];omega
    have h0 : P[0]'(by omega)=C[(i+2)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega)):=by
     dsimp [P,Cr];rw [gTk,iCGR (i+2) 0 (by omega) (by omega)];simp only [hClen,Nat.add_zero]
    have hl : P[2*q - 1]'(by omega)=C[i]'(by omega):=by
     dsimp [P,Cr];rw [gTk,iCGR (i+2) (2*q - 1) (by omega) (by omega)];simp only [hClen]
     congr 1;rw [show i+2+(2*q - 1)=i+(2*q+1) by omega,nAR,nML hi]
    left;exact ⟨P,iCP (iPCT hCr (by omega)) (by omega) (by simp only [hPlen,hl,h0];exact hadj),hPlen⟩
  · push Not at h2
    have h2c : ∀ i (hi : i < 2*q+1),Hᶜ.Adj (C[i]'(by omega)) (C[(i+2)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega))):=fun i hi =>
     ⟨fun he=>by
      have:=cFV ((nInj.mp hC.2.1) (a₁:=⟨i,by omega⟩)
       (a₂:=⟨(i+2)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩) he);dsimp at this
      by_cases hlt : i+2 < 2*q+1
      · rw [nML hlt] at this;omega
      · rw [show i+2=(i+2 - (2*q+1))+(2*q+1) by omega,nAR,nML (by omega)] at this;omega,h2 i hi⟩
    by_cases h4 : ∃ (i : ℕ) (hi : i < 2*q+1),Hᶜ.Adj (C[i]'(by omega)) (C[(i+4)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega)))
    · obtain ⟨i,hi,hadj⟩:=h4
      let f : Fin (2*q)→ V:=fun j=>C[(i+4+2*j.val)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega))
      have hfinj : fI f:=fun a b hab=>by
       have:=cFV ((nInj.mp hC.2.1)
        (a₁:=⟨(i+4+2*a.val)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩)
        (a₂:=⟨(i+4+2*b.val)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩) hab);dsimp at this
       ext
       set ka:=(i+4+2*a.val) / (2*q+1) with hka_e;set kb:=(i+4+2*b.val) / (2*q+1) with hkb_e
       have h1:=nDM (i+4+2*a.val) (2*q+1);rw [← hka_e] at h1
       have h2':=nDM (i+4+2*b.val) (2*q+1);rw [← hkb_e] at h2'
       have hka : ka < 3:=Nat.div_lt_of_lt_mul (by omega)
       have hkb : kb < 3:=Nat.div_lt_of_lt_mul (by omega)
       interval_cases ka<;>interval_cases kb<;>omega
      right;refine ⟨List.ofFn f,iCF (by omega) f hfinj fun j hj=>?_,by simp⟩
      dsimp [f]
      by_cases hl : j+1 < 2*q
      · simp only [nML hl]
        have h:=h2c ((i+4+2*j)%(2*q+1)) (nLt _ (by omega))
        have hmeq : ((i+4+2*j)%(2*q+1)+2)%(2*q+1)=(i+4+2*(j+1))%(2*q+1):=by rw [nMM,show i+4+2*j+2=i+4+2*(j+1) by omega]
        simpa [hmeq] using h
      · have hj_eq : j=2*q - 1:=by omega
        simp only [show (j+1)%(2*q)=0 by rw [show j+1=2*q by omega,nMS]]
        have he1 : (i+4+2*j)%(2*q+1)=i:=by
         rw [show i+4+2*j=i+2*(2*q+1) by omega,Nat.add_mul_mod_self_right,nML hi]
        have he2 : (i+4+2*0)%(2*q+1)=(i+4)%(2*q+1):=by simp
        simp only [he1,he2];exact hadj
    · push Not at h4
      have h4H : ∀ i (hi : i < 2*q+1),H.Adj (C[i]'(by omega)) (C[(i+4)%(2*q+1)]'(by rw [hClen];exact nLt _ (by omega))):=fun i hi=>by
       by_contra hc;exact h4 i hi ⟨fun he=>by
        have:=cFV ((nInj.mp hC.2.1)
         (a₁:=⟨i,by omega⟩) (a₂:=⟨(i+4)%(2*q+1),by rw [hClen];exact nLt _ (by omega)⟩) he);dsimp at this
        by_cases hlt : i+4 < 2*q+1
        · rw [nML hlt] at this;omega
        · rw [show i+4=(i+4 - (2*q+1))+(2*q+1) by omega,nAR,nML (by omega)] at this;omega,hc⟩
      let idx : ℕ→ℕ:=fun j =>
       if j=0 then 0 else if j=1 then 1 else if j=2 then 2*q - 2 else if j=3 then 2*q - 1 else j - 2
      let f : Fin (2*q)→ V:=fun j=>C[idx j.val]'(by dsimp [idx];split_ifs<;>omega)
      have hfinj : fI f:=fun a b hab=>by
       have:=cFV ((nInj.mp hC.2.1)
        (a₁:=⟨idx a.val,by dsimp [idx];split_ifs<;>omega⟩)
        (a₂:=⟨idx b.val,by dsimp [idx];split_ifs<;>omega⟩) hab);dsimp [idx] at this
       ext;split_ifs at this<;>omega
      left;refine ⟨List.ofFn f,iCF (by omega) f hfinj fun j hj=>?_,by simp⟩
      dsimp [f]
      by_cases h0 : j=0
      · subst h0;simpa [idx,nML (by omega : 1 < 2*q),hClen,nML (by omega : 1 < 2*q+1)] using hC.2.2 0 (by omega)
      · by_cases h1 : j=1
        · subst h1;simpa [idx,nML (by omega : 2 < 2*q),
          show (2*q - 2+4)%(2*q+1)=1 by rw [show 2*q - 2+4=1+(2*q+1) by omega,nAR,nML (by omega)]]
          using aS (h4H (2*q - 2) (by omega))
        · by_cases h2' : j=2
          · subst h2';have h:=hC.2.2 (2*q - 2) (by omega);simp only [hClen,show 2*q - 2+1=2*q - 1 by omega,nML (show 2*q - 1 < 2*q+1 by omega)] at h;simpa [idx,nML (by omega : 3 < 2*q)] using h
          · by_cases h3 : j=3
            · subst h3;simpa [idx,nML (by omega : 4 < 2*q),
              show (2*q - 1+4)%(2*q+1)=2 by rw [show 2*q - 1+4=2+(2*q+1) by omega,nAR,nML (by omega)]]
              using h4H (2*q - 1) (by omega)
            · by_cases hl : j+1 < 2*q
              · have:=hC.2.2 (j - 2) (by omega)
                simp only [hClen,nML (by omega : j - 2+1 < 2*q+1)] at this
                simpa [idx,h0,h1,h2',h3,nML hl,
                 show ¬ j+1=0 by omega,show ¬ j+1=1 by omega,show ¬ j+1=2 by omega,show ¬ j+1=3 by omega,
                 show j+1 - 2=j - 2+1 by omega] using this
              · have hj_eq : j=2*q - 1:=by omega
                have:=h4H (2*q - 3) (by omega)
                simp only [show (2*q - 3+4)%(2*q+1)=0 by rw [show 2*q - 3+4=2*q+1 by omega,nMS]] at this
                simpa [idx,hj_eq,show 2*q - 1≠0 by omega,show 2*q - 1≠1 by omega,
                 show 2*q - 1≠2 by omega,show 2*q - 1≠3 by omega,
                 show (2*q - 1+1)%(2*q)=0 by rw [show 2*q - 1+1=2*q by omega,nMS],
                 show 2*q - 1 - 2=2*q - 3 by omega] using this
 have heven_step : ∀ (H : sG V) (C : List V) (q : ℕ),p+1≤ q→ IC H C→ C.length=2*q →
   (∃ C' : List V,IC H C' ∧C'.length=2*q - 1) ∨
   (∃ C' : List V,IC H C' ∧C'.length=2*q - 2) ∨
   (∃ C' : List V,IC Hᶜ C' ∧C'.length=2*p):=by
  intro H C q hq hC hClen
  by_cases h2 : ∃ (i : ℕ) (hi : i < 2*q),H.Adj (C[i]'(by omega)) (C[(i+2)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)))
  · obtain ⟨i,hi,hadj⟩:=h2
    let Cr:=C.drop ((i+2)%C.length)++C.take ((i+2)%C.length)
    have hCr : IC H Cr:=iCR hC (i+2)
    have hCr_len : Cr.length=2*q:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
    let P:=Cr.take (2*q - 1)
    have hPlen : P.length=2*q - 1:=by simp [P,lTk];omega
    have h0 : P[0]'(by omega)=C[(i+2)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)):=by
     dsimp [P,Cr];rw [gTk,iCGR (i+2) 0 (by omega) (by omega)];simp only [hClen,Nat.add_zero]
    have hl : P[2*q - 2]'(by omega)=C[i]'(by omega):=by
     dsimp [P,Cr];rw [gTk,iCGR (i+2) (2*q - 2) (by omega) (by omega)];simp only [hClen]
     congr 1;rw [show i+2+(2*q - 2)=i+2*q by omega,nAR,nML hi]
    left;exact ⟨P,iCP (iPCT hCr (by omega)) (by omega) (by simp only [hPlen,show 2*q - 1 - 1=2*q - 2 by omega,hl,h0];exact hadj),hPlen⟩
  · push Not at h2
    by_cases h3 : ∃ (i : ℕ) (hi : i < 2*q),H.Adj (C[i]'(by omega)) (C[(i+3)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)))
    · obtain ⟨i,hi,hadj⟩:=h3
      let Cr:=C.drop ((i+3)%C.length)++C.take ((i+3)%C.length)
      have hCr : IC H Cr:=iCR hC (i+3)
      have hCr_len : Cr.length=2*q:=by dsimp [Cr];simp [lAp,lDr,lTk];omega
      let P:=Cr.take (2*q - 2)
      have hPlen : P.length=2*q - 2:=by simp [P,lTk];omega
      have h0 : P[0]'(by omega)=C[(i+3)%(2*q)]'(by rw [hClen];exact nLt _ (by omega)):=by
       dsimp [P,Cr];rw [gTk,iCGR (i+3) 0 (by omega) (by omega)];simp only [hClen,Nat.add_zero]
      have hl : P[2*q - 3]'(by omega)=C[i]'(by omega):=by
       dsimp [P,Cr];rw [gTk,iCGR (i+3) (2*q - 3) (by omega) (by omega)];simp only [hClen]
       congr 1;rw [show i+3+(2*q - 3)=i+2*q by omega,nAR,nML hi]
      right;left;exact ⟨P,iCP (iPCT hCr (by omega)) (by omega) (by simp only [hPlen,show 2*q - 2 - 1=2*q - 3 by omega,hl,h0];exact hadj),hPlen⟩
    · push Not at h3
      let idx : ℕ→ℕ:=fun j=>if j < p then 2*j else 2*(2*p - 1 - j)+3
      let f : Fin (2*p)→ V:=fun j=>C[idx j.val]'(by dsimp [idx];split_ifs<;>omega)
      have hfinj : fI f:=fun a b hab=>by
       have:=cFV ((nInj.mp hC.2.1)
        (a₁:=⟨idx a.val,by dsimp [idx];split_ifs<;>omega⟩)
        (a₂:=⟨idx b.val,by dsimp [idx];split_ifs<;>omega⟩) hab);dsimp [idx] at this
       ext;split_ifs at this<;>omega
      right;right;refine ⟨List.ofFn f,iCF (by omega) f hfinj fun j hj=>?_,by simp⟩
      dsimp [f]
      have hne_c : ∀ a b : ℕ,(ha : a < 2*q)→(hb : b < 2*q)→ a≠b→ C[a]'(by omega)≠C[b]'(by omega) :=
       fun a b ha hb h he=>h (cFV ((nInj.mp hC.2.1)
        (a₁:=⟨a,by omega⟩) (a₂:=⟨b,by omega⟩) he))
      by_cases h1 : j+1 < p
      · refine ⟨hne_c _ _ (by dsimp [idx];split_ifs<;>omega) (by dsimp [idx];split_ifs<;>omega) (by simp [idx,h1,nML (by omega : j+1 < 2*p),show j < p by omega]),?_⟩
        simpa [idx,show j < p by omega,nML (by omega : j+1 < 2*p),h1,
         nML (by omega : 2*j+2 < 2*q),show 2*(j+1)=2*j+2 by omega] using h2 (2*j) (by omega)
      · by_cases h2' : j=p - 1
        · subst h2'
          refine ⟨hne_c _ _ (by dsimp [idx];split_ifs<;>omega) (by dsimp [idx];split_ifs<;>omega) (by simp [idx,show p - 1 < p by omega,nML (by omega : p - 1+1 < 2*p),show ¬ p - 1+1 < p by omega];omega),?_⟩
          simpa [idx,show p - 1 < p by omega,nML (by omega : p - 1+1 < 2*p),
           show ¬ p - 1+1 < p by omega,nML (by omega : 2*(p - 1)+3 < 2*q),
           show 2*(2*p - 1 - (p - 1+1))+3=2*(p - 1)+3 by omega] using h3 (2*(p - 1)) (by omega)
        · by_cases hl : j+1 < 2*p
          · refine ⟨hne_c _ _ (by dsimp [idx];split_ifs<;>omega) (by dsimp [idx];split_ifs<;>omega) (by simp [idx,show ¬ j < p by omega,nML hl,show ¬ j+1 < p by omega];omega),?_⟩
            have:=h2 (2*(2*p - 1 - (j+1))+3) (by omega)
            simp only [nML (by omega : 2*(2*p - 1 - (j+1))+3+2 < 2*q)] at this
            have heq : 2*(2*p - 1 - (j+1))+3+2=2*(2*p - 1 - j)+3:=by omega
            simp only [heq] at this
            simpa [idx,show ¬ j < p by omega,nML hl,show ¬ j+1 < p by omega] using fun hh=>this (aS hh)
          · have hj_eq : j=2*p - 1:=by omega
            subst hj_eq
            refine ⟨hne_c _ _ (by dsimp [idx];split_ifs<;>omega) (by dsimp [idx];split_ifs<;>omega) (by simp [idx,show 0 < p by omega,show ¬ 2*p - 1 < p by omega,show (2*p - 1+1)%(2*p)=0 by rw [show 2*p - 1+1=2*p by omega,nMS]] <;> omega),?_⟩
            have:=h3 0 (by omega)
            simp only [nML (by omega : 0+3 < 2*q)] at this
            simpa [idx,show 0 < p by omega,show ¬ 2*p - 1 < p by omega,show (2*p - 1+1)%(2*p)=0 by rw [show 2*p - 1+1=2*p by omega,nMS]] using fun hh=>this (aS hh)
 induction hd : t - 2*p using Nat.strong_induction_on generalizing t with
 | h d ih =>
  by_cases heq : t=2*p
  · subst heq;exact hc
  · by_cases hp_par : t%2=1
    · let q:=t / 2
      have hq : p≤ q:=by omega
      have ht_eq : t=2*q+1:=by omega
      have hstep : (∃ C' : List V,IC G C' ∧C'.length=2*q)∨(∃ C' : List V,IC Gᶜ C' ∧C'.length=2*q):=match hc with
       | Or.inl ⟨C,hC,hCl⟩=>hodd_step G C q hq hC (by omega)
       | Or.inr ⟨C,hC,hCl⟩=>Or.symm ((hodd_step Gᶜ C q hq hC (by omega)).imp (fun h=>h)
         (fun ⟨C',hC',hCl'⟩=>(⟨C',by rwa [compl_compl] at hC',hCl'⟩ : ∃ C' : List V,IC G C' ∧C'.length=2*q)))
      exact ih (2*q - 2*p) (by omega) (by omega) hstep rfl
    · let q:=t / 2
      have hq : p+1≤ q:=by omega
      have ht_eq : t=2*q:=by omega
      rcases hc with ⟨C,hC,hCl⟩ | ⟨C,hC,hCl⟩
      · rcases heven_step G C q hq hC (by omega) with h1 | h2 | h3
        · exact ih (2*q - 1 - 2*p) (by omega) (by omega) (Or.inl h1) rfl
        · exact ih (2*q - 2 - 2*p) (by omega) (by omega) (Or.inl h2) rfl
        · exact Or.inr h3
      · rcases heven_step Gᶜ C q hq hC (by omega) with h1 | h2 | h3
        · exact ih (2*q - 1 - 2*p) (by omega) (by omega) (Or.inr h1) rfl
        · exact ih (2*q - 2 - 2*p) (by omega) (by omega) (Or.inr h2) rfl
        · rw [compl_compl] at h3;exact Or.inl h3
private lemma interleave_list {α : Type*} :
  ∀ (l : List α) (ws : List α),
   (l.length - 1≤ ws.length) →
   ∃ out : List α,out.length=l.length - 1∧∀ x∈out,x∈ws:=by
 intro l ws h;exact ⟨ws.take (l.length - 1),by simp [lTk,Nat.min_eq_left h],fun x hx=>mOT hx⟩
private lemma bSA {V : Type*} (cs : List V) (hcs_nodup : cs.Nodup) (hk : 2≤ cs.length)
  (uStar : V) (hu_not : uStar∉cs) :
  let slots:=(cs.drop 1)++[uStar,cs[0]'(by omega)]
  slots.length=cs.length+1∧slots.Nodup ∧
  slots[0]'(by simp [slots])≠cs[0]'(by omega) ∧
  (∀ (r : ℕ) (hr : r+1 < cs.length),
   slots[r+1]'(by simp [slots];omega)≠cs[r]'(by omega) ∧
   slots[r+1]'(by simp [slots];omega)≠cs[r+1]'hr) ∧
  slots[cs.length]'(by simp [slots];omega)≠cs[cs.length - 1]'(by omega):=by
 intro slots
 have hlen : slots.length=cs.length+1:=by simp [slots,lDr];omega
 have hinj:=nInj.mp hcs_nodup
 have hnod : slots.Nodup:=by
  have hd1 : (cs.drop 1).Nodup:=hcs_nodup.sublist (dSb 1 cs)
  have h0_not_d1 : cs[0]'(by omega)∉cs.drop 1:=fun h=>by
   obtain ⟨j,hj,heq⟩:=gOM h;rw [gDr] at heq
   have:=cFV (hinj (a₁:=⟨1+j,by simp [lDr] at hj;omega⟩) (a₂:=⟨0,by omega⟩) heq);dsimp at this;omega
  have hu_ne_0 : uStar≠cs[0]'(by omega):=fun h=>hu_not (h▸gM _)
  refine nAp.mpr ⟨hd1,by simp [hu_ne_0],fun a ha b hb=>?_⟩
  simp at hb;rcases hb with rfl | rfl
  · exact fun he=>hu_not (he▸mOD ha)
  · exact fun he=>h0_not_d1 (he▸ha)
 have hne : ∀ i j (hi : i < cs.length) (hj : j < cs.length),i≠j→ cs[i]'hi≠cs[j]'hj :=
  fun i j hi hj h he=>h (cFV (hinj (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) he))
 refine ⟨hlen,hnod,?_,?_,?_⟩
 · dsimp [slots];rw [gAL (by simp [lDr];omega),gDr]
   exact hne 1 0 (by omega) (by omega) (by omega)
 · intro r hr
   by_cases hlt : r+1 < cs.length - 1
   · dsimp [slots];rw [gAL (by simp [lDr];omega),gDr]
     exact ⟨hne (1+(r+1)) r (by omega) (by omega) (by omega),
         hne (1+(r+1)) (r+1) (by omega) hr (by omega)⟩
   · have hr_eq : r=cs.length - 2:=by omega
     dsimp [slots];rw [gAR (by simp [lDr];omega)]
     simp [lDr,show r+1 - (cs.length - 1)=0 by omega,gCZ]
     exact ⟨fun h=>hu_not (h▸gM _),fun h=>hu_not (h▸gM _)⟩
 · dsimp [slots];rw [gAR (by simp [lDr])]
   simp [lDr,show cs.length - (cs.length - 1)=1 by omega,gCS,gCZ]
   exact hne 0 (cs.length - 1) (by omega) (by omega) (by omega)
private noncomputable def swH {V : Type*} (l : List V) (c : Option V) (atSecond : Bool) : List V :=
 match l with
 | a::b::r=>if c=some (if atSecond then b else a) then b::a::r else a::b::r
 | _=>l
private lemma swapHead_nodup {V : Type*} {l : List V} (h : l.Nodup) (c : Option V) (s : Bool) :
  (swH l c s).Nodup:=by
 cases l with
 | nil=>exact h
 | cons a t=>cases t with
  | nil=>exact h
  | cons b r =>
   dsimp only [swH]
   by_cases h1 : c=some (if s then b else a)
   · rw [if_pos h1];simp only [nCs] at h ⊢
     exact ⟨fun hm=>by simp at hm;exact hm.elim (fun he=>h.1 (by simp [he])) h.2.1,fun hm=>h.1 (by simp [hm]),h.2.2⟩
   · rw [if_neg h1];exact h
private lemma swapHead_mem {V : Type*} (l : List V) (c : Option V) (s : Bool) (x : V) :
  x∈swH l c s↔x∈l:=by
 cases l with
 | nil=>rfl
 | cons a t=>cases t with
  | nil=>rfl
  | cons b r=>dsimp only [swH];split_ifs<;>simp [mCs]<;>tauto
private lemma swapHead_f0 {V : Type*} {l : List V} (h : l.Nodup) (c : Option V) (s : Bool)
  (h2 : 2≤(swH l c s).length) :
  c≠some ((swH l c s)[if s then 1 else 0]'(by cases s<;>simp<;>omega)):=by
 cases l with
 | nil=>simp [swH] at h2
 | cons a t=>cases t with
  | nil=>simp [swH] at h2
  | cons b r =>
   have hab : a≠b:=fun he=>(nCs.mp h).1 (by simp [he])
   dsimp only [swH] at h2 ⊢
   cases s<;>dsimp
   · by_cases hf : c=some a<;>simp [hf]
     first | exact hab | exact fun he=>hab he.symm
   · by_cases hf : c=some b<;>simp [hf]
     first | exact hab | exact fun he=>hab he.symm
private def bB {V : Type*} (blk : V→ List V) : List V→ List V→ List V→ List V × List V
 | [],_,s::_=>([],[s])
 | [c],ws,s0::s1::_ =>
  let b:=blk c
  (b,s0::ws.take (b.length - 1)++[s1])
 | c::c' ::rest,ws,s0::irest =>
  let b:=blk c
  let m:=b.length - 1
  let (ds',us'):=bB blk (c' ::rest) (ws.drop m) irest
  (b++ds',s0::(ws.take m++us'))
 | _,_,_=>([],[])
private lemma sAS {V : Type*} (U : Finset V) (D : Finset V) (f : V→ Option V)
  (forbid0 : Option V)
  (hcard : D.card+1=U.card) (hU3 : 3≤ U.card)
  (hnot_mono : ∀ u∈U,(D.filter fun y=>f y=some u).card < D.card) :
  ∃ (ds us : List V),ds.Nodup∧us.Nodup∧ds.length=D.card∧us.length=U.card ∧
   (∀ d∈ds,d∈D)∧(∀ u∈us,u∈U) ∧
   (∀ h0 : 0 < us.length,forbid0≠some (us[0]'h0)) ∧
   (∀ (i : ℕ) (hi : i < ds.length) (hui : i < us.length),f ds[i]≠some (us[i]'hui)) ∧
   (∀ (i : ℕ) (hi : i < ds.length) (hui : i+1 < us.length),f ds[i]≠some (us[i+1]'hui)):=by
 let cols : Finset V:=U.filter fun u=>∃ y∈D,f y=some u
 let cs:=swH cols.toList forbid0 true
 have hcs_nodup : cs.Nodup:=swapHead_nodup (nTL cols) forbid0 true
 have hcs_mem : ∀ x,x∈cs↔x∈cols:=fun x=>(swapHead_mem _ _ _ x).trans mTL
 have hcs_f0 : ∀ (h2 : 2≤ cs.length),forbid0≠some (cs[1]'(by omega)):=fun h2=>by
  simpa using swapHead_f0 (nTL cols) forbid0 true h2
 let unused:=swH (U \ cols).toList forbid0 false
 have hun_nodup : unused.Nodup:=swapHead_nodup (nTL _) forbid0 false
 have hun_mem : ∀ x,x∈unused↔x∈U \ cols:=fun x=>(swapHead_mem _ _ _ x).trans mTL
 have hun_f0 : ∀ (h2 : 2≤ unused.length),forbid0≠some (unused[0]'(by omega)):=fun h2=>by
  simpa using swapHead_f0 (nTL _) forbid0 false h2
 have hcs_un_disj : ∀ a∈cs,a∉unused:=fun a ha hu =>
  (mS.mp ((hun_mem a).mp hu)).2 ((hcs_mem a).mp ha)
 have hlen_cs : cs.length=cols.card:=by
  rw [← tFC hcs_nodup];congr 1;ext x;exact by simpa using hcs_mem x
 have hlen_un : unused.length=(U \ cols).card:=by
  rw [← tFC hun_nodup];congr 1;ext x;exact by simpa using hun_mem x
 have hlen_sum : cs.length+unused.length=U.card:=by
  have hsub : cols⊆U:=fSb _ U
  rw [hlen_cs,hlen_un,cSd hsub]
  have : cols.card≤ U.card:=cLE hsub;omega
 let blk : V→ List V:=fun c=>(D.filter fun y=>f y=some c).toList
 let nones : List V:=(D.filter fun y=>f y∉cols.image some).toList
 have hblk_nodup : ∀ c,(blk c).Nodup:=fun c=>nTL _
 have hblk_ne : ∀ c∈cs,0 < (blk c).length:=fun c hc=>by
  obtain ⟨y,hyD,hyf⟩:=(mF.mp ((hcs_mem c).mp hc)).2
  have : 0 < (D.filter fun y=>f y=some c).card:=cPs.mpr ⟨y,mF.mpr ⟨hyD,hyf⟩⟩
  simpa [blk] using this
 have hD_part : (cs.flatMap blk).length+nones.length=D.card:=by
  have h1 : (cs.flatMap blk).length=∑ c∈cols,(D.filter fun y=>f y=some c).card:=by
   have : ∀ (l : List V),l.Nodup→(l.flatMap blk).length=∑ c∈l.toFinset,(D.filter fun y=>f y=some c).card:=by
    intro l;induction l with
    | nil=>intro _;simp
    | cons c l ih =>
     intro hnd;rw [fMC,lAp,List.toFinset_cons,
      sum_insert (by simpa using (nCs.mp hnd).1),ih (nCs.mp hnd).2]
     simp [blk]
   have hset : cs.toFinset=cols:=by ext x;simpa using hcs_mem x
   rw [← hset];exact this cs hcs_nodup
  rw [h1]
  have h2 : ∑ c∈cols,(D.filter fun y=>f y=some c).card=(D.filter fun y=>f y∈cols.image some).card:=by
   have hbi : cols.biUnion (fun c=>D.filter fun y=>f y=some c)=D.filter fun y=>f y∈cols.image some:=by
    ext y;simp [mBU,mF,mI];tauto
   rw [← hbi,cBU]
   intro a _ b _ hab;exact dL.mpr fun y h1 h2 =>
    hab (oSI ((mF.mp h1).2.symm.trans (mF.mp h2).2))
  rw [h2];simp only [nones,lTL]
  have hdj : Disjoint (D.filter fun y=>f y∈cols.image some) (D.filter fun y=>f y∉cols.image some):=
   dL.mpr fun y h1 h2=>(mF.mp h2).2 (mF.mp h1).2
  rw [← cUD hdj]
  congr 1;ext y;simp only [mU,mF];tauto
 have hds_nodup : (cs.flatMap blk++nones).Nodup:=by
  have hflat : (cs.flatMap blk).Nodup:=by
   have : ∀ (l : List V),l.Nodup→(l.flatMap blk).Nodup:=fun l=>by
    induction l with
    | nil=>intro _;simp
    | cons c l ih =>
     intro hnd;rw [fMC]
     refine nAp.mpr ⟨hblk_nodup c,ih (nCs.mp hnd).2,fun a ha b hb he=>?_⟩
     subst he;obtain ⟨c',hc',hbc'⟩:=mem_flatMap.mp hb
     have h1:=(mF.mp (mTL.mp ha)).2
     have h2:=(mF.mp (mTL.mp hbc')).2
     exact (nCs.mp hnd).1 ((oSI (h1.symm.trans h2))▸hc')
   exact this cs hcs_nodup
  refine nAp.mpr ⟨hflat,nTL _,fun a ha b hb he=>?_⟩
  subst he;obtain ⟨c,hc,hac⟩:=mem_flatMap.mp ha
  exact (mF.mp (mTL.mp hb)).2
   (mI.mpr ⟨c,(hcs_mem c).mp hc,(mF.mp (mTL.mp hac)).2.symm⟩)
 have hspec : ∀ (xs : List V) (ws inter : List V),
   xs.Nodup→(∀ c∈xs,0 < (blk c).length) →
   (xs.flatMap blk).length - xs.length≤ ws.length →
   ∀ (hilen : inter.length=xs.length+1),
   (∀ c∈xs, ∀ w∈ws,w≠c) →
   (∀ (r : ℕ) (hr : r < xs.length),inter[r]'(by omega)≠xs[r]'hr∧inter[r+1]'(by omega)≠xs[r]'hr) →
   ws.Nodup→ inter.Nodup→(∀ w∈ws,w∉inter) →
   let (ds,us):=bB blk xs ws inter
   ds=xs.flatMap blk∧us.length=ds.length+1∧us.Nodup ∧
   (∀ u∈us,u∈ws∨u∈inter) ∧
   (∀ (i : ℕ) (hi : i < ds.length) (hu0 : i < us.length) (hu1 : i+1 < us.length),f ds[i]≠some (us[i]'hu0)∧f ds[i]≠some (us[i+1]'hu1)):=by
  intro xs
  induction xs with
  | nil =>
   intro ws inter _ _ _ hilen _ _ _ _ _
   cases inter with
   | nil=>simp at hilen
   | cons s ir =>
    have hir : ir=[]:=by simpa using hilen
    subst hir;simp [bB]
  | cons c rest ih =>
   intro ws inter hnd hpos hwl hilen hwne hne hwn hind hwi
   cases rest with
   | nil =>
    match inter with
    | []=>simp at hilen
    | [_]=>simp at hilen
    | s0::s1::ir =>
     have hir : ir=[]:=by simpa using hilen
     subst hir
     have hbl : 0 < (blk c).length:=hpos c (by simp)
     have hml : (blk c).length - 1≤ ws.length:=by simp at hwl;omega
     have htlen : (ws.take ((blk c).length - 1)).length=(blk c).length - 1:=by simp [lTk,Nat.min_eq_left hml]
     have hnod_u : (s0::ws.take ((blk c).length - 1)++[s1]).Nodup:=by
      have hs01 : s0≠s1:=fun he=>(nCs.mp hind).1 (by simp [he])
      have hs0w : s0∉ws.take ((blk c).length - 1):=fun h=>hwi s0 (mOT h) (by simp)
      have hs1w : s1∉ws.take ((blk c).length - 1):=fun h=>hwi s1 (mOT h) (by simp)
      refine nAp.mpr ⟨nCs.mpr ⟨hs0w,hwn.sublist (tSb _ _)⟩,
       nSg s1,fun a ha b hb he=>by simp at hb;subst hb;simp at ha;rcases ha with rfl | h<;>[exact hs01 he;exact hs1w (he▸h)]⟩
     refine ⟨by simp [bB],by simp [bB,htlen];omega,hnod_u,
      fun u hu=>by simp [bB] at hu;rcases hu with rfl | h | rfl<;>[exact Or.inr (by simp);exact Or.inl (mOT h);exact Or.inr (by simp)],
      fun i hi _ _=>by
       simp [bB,List.append_nil] at hi ⊢
       have hf : f ((blk c)[i]'hi)=some c:=(mF.mp (mTL.mp (gM hi))).2
       rw [hf];constructor<;>intro he<;>have hval:=oSI he
       · cases i with
         | zero=>simp at hval;exact (hne 0 (by simp)).1 hval.symm
         | succ i' =>
          have : (s0::(ws.take ((blk c).length - 1)++[s1]))[i' +1]'(by simp [htlen];omega)=ws[i']'(by omega):=by
           rw [gCS,gAL (by simp [htlen];omega),gTk]
          rw [this] at hval;exact hwne c (by simp) _ (gM _) hval.symm
       · by_cases hl : i+1 < (blk c).length
         · rw [gAL (by simp [htlen];omega),gTk] at hval;exact hwne c (by simp) _ (gM _) hval.symm
         · have : i=(blk c).length - 1:=by omega
           rw [gAR (by simp [htlen];omega)] at hval;simp [htlen,this] at hval
           exact (hne 0 (by simp)).2 hval.symm⟩
   | cons c' rest' =>
    match inter with
    | []=>simp at hilen
    | s0::irest =>
     have hbl : 0 < (blk c).length:=hpos c (by simp)
     have hrest_pos : ∀ x∈c' ::rest',0 < (blk x).length:=fun x hx=>hpos x (by simp [hx])
     have hsum_flat : ((c::c' ::rest').flatMap blk).length=(blk c).length+((c' ::rest').flatMap blk).length:=by simp
     have hml : (blk c).length - 1≤ ws.length:=by
      have hge : (c' ::rest').length≤((c' ::rest').flatMap blk).length:=by
       have : ∀ (ys : List V),(∀ x∈ys,0 < (blk x).length)→ ys.length≤(ys.flatMap blk).length:=fun ys=>by
        induction ys with
        | nil=>intro _;simp
        | cons a as iha=>intro hp';simp only [fMC,lAp,lCs];have:=hp' a (by simp);have:=iha (fun x hx=>hp' x (by simp [hx]));omega
       exact this (c' ::rest') hrest_pos
      have hlen_c : (c::c' ::rest').length=(c' ::rest').length+1:=rfl
      omega
     have hih:=ih (ws.drop ((blk c).length - 1)) irest (nCs.mp hnd).2 hrest_pos
      (by rw [lDr];have hlen_c : (c::c' ::rest').length=(c' ::rest').length+1:=rfl;omega) (by simp at hilen ⊢;omega)
      (fun x hx w hw=>hwne x (by simp [hx]) w (mOD hw))
      (fun r hr=>by have:=hne (r+1) (by simp at hr ⊢;omega);simpa using this)
      (hwn.sublist (dSb _ _)) (nCs.mp hind).2
      (fun w hw hmem=>hwi w (mOD hw) (by simp [hmem]))
     obtain ⟨hds',hus'l,hus'n,hus'm,hus'a⟩:=hih
     have htlen : (ws.take ((blk c).length - 1)).length=(blk c).length - 1:=by simp [lTk,Nat.min_eq_left hml]
     have hnod_u : (s0::(ws.take ((blk c).length - 1)++(bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2)).Nodup:=by
      have hdisj_tw : ∀ a∈ws.take ((blk c).length - 1),a∉(bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2:=by
       intro a ha hb
       rcases hus'm a hb with hw | hi
       · have hnd_td : (ws.take ((blk c).length - 1)++ws.drop ((blk c).length - 1)).Nodup:=by simpa [tAD] using hwn
         exact (nAp.mp hnd_td).2.2 a ha a hw rfl
       · exact hwi a (mOT ha) (by simp [hi])
      have hs0_not : s0∉ws.take ((blk c).length - 1)++(bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2:=fun h=>by
       rcases mAp.mp h with h1 | h2
       · exact hwi s0 (mOT h1) (by simp)
       · rcases hus'm s0 h2 with hw | hi
         · exact hwi s0 (mOD hw) (by simp)
         · exact (nCs.mp hind).1 hi
      exact nCs.mpr ⟨hs0_not,nAp.mpr ⟨hwn.sublist (tSb _ _),hus'n,fun a ha b hb he=>hdisj_tw a ha (he▸hb)⟩⟩
     have hus'_0 : ∀ (hne' : irest≠[]),(bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2[0]'(by omega)=irest.head hne' :=by
      intro hne';cases rest' with
      | nil =>
       match irest with
       | []=>exact absurd rfl hne'
       | [_]=>simp at hilen
       | t0::t1::_=>simp [bB]
      | cons c'' r'' =>
       match irest with
       | []=>exact absurd rfl hne'
       | t0::_=>simp [bB]
     have hir_ne : irest≠[]:=by intro h;simp [h] at hilen
     refine ⟨by simp [bB,hds'],by simp [bB,hus'l,htlen,hds'];omega,hnod_u,
      fun u hu=>by
       simp [bB] at hu;rcases hu with rfl | h1 | h2
       · exact Or.inr (by simp)
       · exact Or.inl (mOT h1)
       · rcases hus'm u h2 with hw | hi
         · exact Or.inl (mOD hw)
         · exact Or.inr (by simp [hi]),
      fun i hi _ _=>by
       simp [bB,fMC] at hi ⊢
       by_cases hlt : i < (blk c).length
       · rw [gAL hlt]
         have hf : f ((blk c)[i]'hlt)=some c:=(mF.mp (mTL.mp (gM hlt))).2
         rw [hf];constructor<;>intro he<;>have hval:=oSI he
         · cases i with
           | zero=>simp at hval;exact (hne 0 (by simp)).1 hval.symm
           | succ i' =>
            have : (s0::(ws.take ((blk c).length - 1)++(bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2))[i' +1]'(by simp [htlen,hus'l,hds'];omega)=ws[i']'(by omega):=by
             rw [gCS,gAL (by omega),gTk]
            rw [this] at hval;exact hwne c (by simp) _ (gM _) hval.symm
         · by_cases hl : i+1 < (blk c).length
           · rw [gAL (by simp [htlen];omega),gTk] at hval;exact hwne c (by simp) _ (gM _) hval.symm
           · have hi_eq : i=(blk c).length - 1:=by omega
             rw [gAR (by simp [htlen];omega)] at hval
             have he2 : (bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2[i - (ws.take ((blk c).length - 1)).length]'(by rw [htlen,hus'l,hds'];omega)=irest.head hir_ne:=by
              simp [htlen,hi_eq,Nat.sub_self];exact hus'_0 hir_ne
             rw [he2,hGE] at hval
             exact (hne 0 (by simp)).2 hval.symm
       · rw [gAR (by omega)];rw [hds'] at hi
         have ha:=hus'a (i - (blk c).length) (by rw [hds'];omega) (by rw [hus'l,hds'];omega) (by rw [hus'l,hds'];omega)
         have h1 : (s0::(ws.take ((blk c).length - 1)++(bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2))[i]'(by simp only [lCs,lAp,htlen,hus'l,hds'];omega) =
           (bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2[i - (blk c).length]'(by rw [hus'l,hds'];omega):=by
          have hpos_i : 0 < i:=by omega
          cases i with
          | zero=>omega
          | succ i' =>
           rw [gCS,gAR (by omega)];congr 1;omega
         have h2 : (ws.take ((blk c).length - 1)++(bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2)[i]'(by simp only [lAp,htlen,hus'l,hds'];omega) =
           (bB blk (c' ::rest') (ws.drop ((blk c).length - 1)) irest).2[i - (blk c).length+1]'(by rw [hus'l,hds'];omega):=by
          rw [gAR (by omega)];congr 1;omega
         simpa [hds',h1,h2] using ha⟩
 have hmem_D : ∀ y∈cs.flatMap blk++nones,y∈D:=fun y hy=>by
  rcases mAp.mp hy with h1 | h2
  · obtain ⟨c,_,hc⟩:=mem_flatMap.mp h1;exact (mF.mp (mTL.mp hc)).1
  · exact (mF.mp (mTL.mp h2)).1
 have hnone_av : ∀ y∈nones, ∀ u∈U,f y≠some u:=fun y hy u hu he =>
  (mF.mp (mTL.mp hy)).2
   (mI.mpr ⟨u,mF.mpr ⟨hu,y,(mF.mp (mTL.mp hy)).1,he⟩,he.symm⟩)
 have hcs_U : ∀ c∈cs,c∈U:=fun c hc=>(mF.mp ((hcs_mem c).mp hc)).1
 have hun_U : ∀ u∈unused,u∈U:=fun u hu=>(mS.mp ((hun_mem u).mp hu)).1
 by_cases hk0 : cs.length=0
 · have hcs_nil : cs=[]:=eNL hk0
   refine ⟨nones,unused,nTL _,hun_nodup,
    by simpa [hcs_nil] using hD_part,by omega,
    fun y hy=>(mF.mp (mTL.mp hy)).1,hun_U,
    fun _=>hun_f0 (by omega),
    fun i hi _=>hnone_av _ (gM _) _ (hun_U _ (gM _)),
    fun i hi _=>hnone_av _ (gM _) _ (hun_U _ (gM _))⟩
 · by_cases hk1 : cs.length=1
   · obtain ⟨c1,hc1_eq⟩:=length_eq_one_iff.mp hk1
     have hc1_mem : c1∈cs:=by simp [hc1_eq]
     have hc1_U : c1∈U:=hcs_U c1 hc1_mem
     have hnon_pos : 0 < nones.length:=by
      by_contra hc;have hn0 : nones.length=0:=by omega
      have hbl : (blk c1).length=D.card:=by simpa [hc1_eq,hn0] using hD_part
      have:=hnot_mono c1 hc1_U;simp [blk,lTL] at hbl;omega
     have hun_len : unused.length=D.card:=by omega
     have hbn : (blk c1).length+nones.length=D.card:=by simpa [hc1_eq] using hD_part
     let ds:=blk c1++nones
     let us:=unused++[c1]
     refine ⟨ds,us,by simpa [hc1_eq] using hds_nodup,
      nAp.mpr ⟨hun_nodup,nSg c1,fun a ha b hb=>by simp at hb;subst hb;exact fun he=>hcs_un_disj b hc1_mem (he▸ha)⟩,
      by simpa [ds,hc1_eq] using hD_part,by simp [us,hun_len,hcard],
      fun y hy=>hmem_D y (by rw [hc1_eq,fMC,List.flatMap_nil,List.append_nil];exact hy),
      fun u hu=>by simp [us] at hu;rcases hu with h | rfl<;>[exact hun_U u h;exact hc1_U],
      fun _=>by dsimp [us];rw [gAL (by omega)];exact hun_f0 (by omega),
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;rw [lAp] at hi;by_cases h1 : i < (blk c1).length
       · rw [gAL h1,gAL (by omega)]
         rw [(mF.mp (mTL.mp (gM h1))).2]
         exact fun he=>hcs_un_disj c1 hc1_mem (oSI he▸gM _)
       · rw [gAR (by omega),gAL (by omega)]
         exact hnone_av _ (gM _) _ (hun_U _ (gM _)),
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;rw [lAp] at hi;by_cases h1 : i < (blk c1).length
       · rw [gAL h1,gAL (by omega)]
         rw [(mF.mp (mTL.mp (gM h1))).2]
         exact fun he=>hcs_un_disj c1 hc1_mem (oSI he▸gM _)
       · rw [gAR (by omega)]
         by_cases hl : i+1 < unused.length
         · rw [gAL hl];exact hnone_av _ (gM _) _ (hun_U _ (gM _))
         · have : i+1 - unused.length=0:=by omega
           rw [gAR (by omega)];simp [this,gCZ]
           exact hnone_av _ (gM _) c1 hc1_U⟩
   ·
     have hk2 : 2≤ cs.length:=by omega
     have hflat_ge : cs.length≤(cs.flatMap blk).length:=by
      have : ∀ (ys : List V),(∀ x∈ys,0 < (blk x).length)→ ys.length≤(ys.flatMap blk).length:=fun ys=>by
       induction ys with
       | nil=>intro _;simp
       | cons a as iha=>intro hp';simp only [fMC,lAp,lCs];have:=hp' a (by simp);have:=iha (fun x hx=>hp' x (by simp [hx]));omega
      exact this cs hblk_ne
     have hflat_le : (cs.flatMap blk).length≤ D.card:=by omega
     have hneed_u : (cs.flatMap blk).length - cs.length+1≤ unused.length:=by omega
     obtain ⟨uStar,ws,hws_eq⟩:=eCN (by intro h;simp [h] at hneed_u : unused≠[])
     have hu_not_cs : uStar∉cs:=fun h=>hcs_un_disj uStar h (by simp [hws_eq])
     have ⟨hslen,hsnod,hs0,hs_mid,hslast⟩:=bSA cs hcs_nodup hk2 uStar hu_not_cs
     let slots:=(cs.drop 1)++[uStar,cs[0]'(by omega)]
     have hslen' : slots.length=cs.length+1:=hslen
     have hws_nd : ws.Nodup:=(nCs.mp (hws_eq▸hun_nodup)).2
     have hws_ne_cs : ∀ c∈cs, ∀ w∈ws,w≠c:=fun c hc w hw he =>
      hcs_un_disj c hc (he▸by simp [hws_eq,hw])
     have hws_not_s : ∀ w∈ws,w∉slots:=fun w hw hs=>by
      simp [slots,mAp,mCs,nMN,or_false] at hs
      rcases hs with h1 | rfl | rfl
      · exact hws_ne_cs w (mOTl h1) w hw rfl
      · exact (nCs.mp (hws_eq▸hun_nodup)).1 hw
      · exact hws_ne_cs _ (gM _) _ hw rfl
     have hs_av : ∀ (r : ℕ) (hr : r < cs.length),slots[r]'(by omega)≠cs[r]'hr∧slots[r+1]'(by omega)≠cs[r]'hr:=by
      intro r hr
      constructor
      · cases r with
        | zero=>exact hs0
        | succ r' =>exact (hs_mid r' hr).2
      · by_cases hl : r+1 < cs.length
        · exact (hs_mid r hl).1
        · have hr_eq : r=cs.length - 1:=by omega
          subst hr_eq;have he : slots[cs.length - 1+1]'(by omega)=slots[cs.length]'(by omega):=by congr 1;omega
          rw [he];exact hslast
     have ⟨hds1,hus1_l,hus1_n,hus1_m,hus1_a⟩:=hspec cs ws slots hcs_nodup hblk_ne
      (by rw [hws_eq,lCs] at hneed_u;omega) hslen hws_ne_cs hs_av hws_nd hsnod hws_not_s
     let ds1:=(bB blk cs ws slots).1
     let us1:=(bB blk cs ws slots).2
     have hds1' : ds1=cs.flatMap blk:=hds1
     have hus1_l' : us1.length=ds1.length+1:=hus1_l
     have hws_rem_len : (U \ us1.toFinset).card=nones.length:=by
      have hsub : us1.toFinset⊆U:=fun u hu=>by
       rcases hus1_m u (mTF.mp hu) with hw | hs
       · exact hun_U u (by simp [hws_eq,hw])
       · simp [slots,mAp,mCs,nMN,or_false] at hs
         rcases hs with h1 | rfl | rfl<;>[exact hcs_U _ (mOTl h1);exact hun_U u (by simp [hws_eq]);exact hcs_U _ (gM _)]
      rw [cSd hsub,tFC hus1_n,hus1_l',hds1'];omega
     let tail_us:=(U \ us1.toFinset).toList
     let ds:=ds1++nones
     let us:=us1++tail_us
     refine ⟨ds,us,by dsimp [ds,ds1];rwa [hds1],
      nAp.mpr ⟨hus1_n,nTL _,fun a ha b hb he =>
       (mS.mp (mTL.mp (he▸hb))).2 (mTF.mpr ha)⟩,
      by simp only [ds,lAp,hds1'];exact hD_part,
      by simp only [us,tail_us,lAp,lTL,hus1_l',hws_rem_len,hds1'];omega,
      fun y hy=>hmem_D y (by dsimp [ds,ds1] at hy;rwa [← hds1]),
      fun u hu=>by
       rcases mAp.mp hu with h1 | h2
       · rcases hus1_m u h1 with hw | hs
         · exact hun_U u (by simp [hws_eq,hw])
         · simp [slots,mAp,mCs,nMN,or_false] at hs
           rcases hs with h' | rfl | rfl<;>[exact hcs_U _ (mOTl h');exact hun_U u (by simp [hws_eq]);exact hcs_U _ (gM _)]
       · exact (mS.mp (mTL.mp h2)).1,
      fun _=>by
       have hus1_0 : us1[0]'(by omega)=cs[1]'(by omega):=by
        obtain ⟨a,t,hcs_e⟩:=eCN (by intro h;simp [h] at hk2 : cs≠[])
        obtain ⟨b,rest,hcs_t⟩:=eCN (by intro h;simp [hcs_e,h] at hk2 : t≠[])
        dsimp [us1];simp [bB,slots,hcs_e,hcs_t]
       dsimp [us];rw [gAL (by omega),hus1_0];exact hcs_f0 hk2,
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;by_cases h1 : i < ds1.length
       · rw [gAL h1,gAL (by omega)]
         exact (hus1_a i h1 (by rw [hus1_l'];omega) (by rw [hus1_l'];omega)).1
       · rw [gAR (by omega)]
         exact hnone_av _ (gM _) _ (by
          by_cases h2 : i < us1.length
          · rw [gAL h2]
            rcases hus1_m _ (gM h2) with hw | hs
            · exact hun_U _ (by simp [hws_eq,hw])
            · simp [slots,mAp,mCs,nMN,or_false] at hs
              rcases hs with h' | he | he<;>[exact hcs_U _ (mOTl h');exact he▸hun_U _ (by simp [hws_eq]);exact he▸hcs_U _ (gM _)]
          · rw [gAR (by omega)];exact (mS.mp (mTL.mp (gM _))).1),
      fun i hi _=>by
       dsimp [ds,us] at hi ⊢;by_cases h1 : i < ds1.length
       · rw [gAL h1,gAL (by omega)]
         exact (hus1_a i h1 (by rw [hus1_l'];omega) (by rw [hus1_l'];omega)).2
       · rw [gAR (by omega)]
         exact hnone_av _ (gM _) _ (by
          by_cases h2 : i+1 < us1.length
          · rw [gAL h2]
            rcases hus1_m _ (gM h2) with hw | hs
            · exact hun_U _ (by simp [hws_eq,hw])
            · simp [slots,mAp,mCs,nMN,or_false] at hs
              rcases hs with h' | he | he<;>[exact hcs_U _ (mOTl h');exact he▸hun_U _ (by simp [hws_eq]);exact he▸hcs_U _ (gM _)]
          · rw [gAR (by omega)];exact (mS.mp (mTL.mp (gM _))).1)⟩
private lemma cFF {V : Type*} (G : sG V) {x : V} {U X' : Finset V}
  (hdisj : Disjoint (insert x X') U) (hxX : x∉X') (hU3 : 3≤ U.card) (hX'card : X'.card=U.card+1)
  (f : V→ Option V) (hadj_f : ∀ y∈X', ∀ u∈U,f y≠some u→ G.Adj y u)
  (hxU : ∀ u∈U,G.Adj x u)
  (hf_bd : ∀ u∈U,(X'.filter fun y=>f y=some u).card≤ U.card - 1) :
  ∃ C : List V,IC G C∧C.length=2*U.card:=by
 obtain ⟨a,ha⟩:=cPs.mp (by omega : 0 < X'.card)
 have hex_b : ∃ b∈X'.erase a, ∀ u∈U, ¬ (f a=some u∧f b=some u):=by
  cases hfa : f a with
  | none =>
   obtain ⟨b,hb⟩:=cPs.mp (by rw [cEr ha];omega : 0 < (X'.erase a).card)
   exact ⟨b,hb,fun u _ ⟨h,_⟩=>by simp at h⟩
  | some u0 =>
   by_cases hu0 : u0∈U
   · have hpos : 0 < (X' \ (X'.filter fun y=>f y=some u0)).card:=by
      have:=cSd (fSb (fun y=>f y=some u0) X');have:=hf_bd u0 hu0;omega
     obtain ⟨b,hb⟩:=cPs.mp hpos
     have ⟨hbX,hbf⟩:=mS.mp hb
     exact ⟨b,mE.mpr ⟨fun he=>by subst he;exact hbf (mF.mpr ⟨ha,hfa⟩),hbX⟩,
      fun u _ ⟨h1,h2⟩=>hbf (mF.mpr ⟨hbX,by rw [oSI h1];exact h2⟩)⟩
   · obtain ⟨b,hb⟩:=cPs.mp (by rw [cEr ha];omega : 0 < (X'.erase a).card)
     exact ⟨b,hb,fun u hu ⟨h,_⟩=>hu0 (oSI h▸hu)⟩
 obtain ⟨b,hb,hab_ne⟩:=hex_b
 obtain ⟨E,hEsub,hEcard⟩:=exS (show U.card - 3≤((X'.erase a).erase b).card by
  rw [cEr hb,cEr ha];omega)
 let D:=insert a (insert b E)
 have hDsub : D⊆X' :=fun y hy=>by
  simp [D] at hy;rcases hy with rfl | rfl | h'
  · exact ha
  · exact mFE hb
  · exact mFE (mFE (hEsub h'))
 have ha_not : a∉insert b E:=fun h=>by
  rcases mIs.mp h with rfl | h'
  · exact (mE.mp hb).1 rfl
  · exact (mE.mp (mFE (hEsub h'))).1 rfl
 have hb_not : b∉E:=fun h=>(mE.mp (hEsub h)).1 rfl
 have hDcard : D.card=U.card - 1:=by
  rw [cIn ha_not,cIn hb_not,hEcard];omega
 have hnot_mono : ∀ u∈U,(D.filter fun y=>f y=some u).card < D.card:=fun u hu=>by
  by_contra hc;have heq:=eSC (fSb (fun y=>f y=some u) D) (by omega)
  have hfa' :=(mF.mp (heq.symm▸(show a∈D from mIS a (insert b E)))).2
  have hfb' :=(mF.mp (heq.symm▸(show b∈D from mIO (mIS b E)))).2
  exact hab_ne u hu ⟨hfa',hfb'⟩
 obtain ⟨ds,us,hdsn,husn,hdsl,husl,hdsD,husU,_,hav0,hav1⟩:=sAS U D f none (by omega) hU3 hnot_mono
 let g : Fin (2*U.card)→ V:=fun i =>
  if i.val=0 then x
  else if i.val%2=1 then us[i.val / 2]'(by omega)
  else ds[i.val / 2 - 1]'(by omega)
 have hginj : fI g:=fun i j hij=>by
  ext;dsimp [g] at hij
  by_cases h1 : i.val=0<;>by_cases h2 : j.val=0
  · omega
  · simp [h1,h2] at hij;split_ifs at hij
    · exact absurd (hij▸husU _ (gM _)) (dL.mp hdisj (mIS x X'))
    · exact absurd (hij.symm▸hDsub (hdsD _ (gM _))) hxX
  · simp [h1,h2] at hij;split_ifs at hij
    · exact absurd (hij.symm▸husU _ (gM _)) (dL.mp hdisj (mIS x X'))
    · exact absurd (hij▸hDsub (hdsD _ (gM _))) hxX
  · simp [h1,h2] at hij
    by_cases p1 : i.val%2=1<;>by_cases p2 : j.val%2=1
    · simp [p1,p2] at hij
      have:=cFV ((nInj.mp husn) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij);dsimp at this;omega
    · simp [p1,p2] at hij
      exact absurd (hij▸husU _ (gM _)) (dL.mp hdisj (mIO (hDsub (hdsD _ (gM _)))))
    · simp [p1,p2] at hij
      exact absurd (hij.symm▸husU _ (gM _)) (dL.mp hdisj (mIO (hDsub (hdsD _ (gM _)))))
    · simp [p1,p2] at hij
      have:=cFV ((nInj.mp hdsn) (a₁:=⟨i.val / 2 - 1,by omega⟩) (a₂:=⟨j.val / 2 - 1,by omega⟩) hij);dsimp at this;omega
 refine ⟨List.ofFn g,iCF (by omega) g hginj fun i hi=>?_,by simp⟩
 dsimp [g]
 by_cases h0 : i=0
 · subst h0;simp [nML (by omega : 1 < 2*U.card),hxU _ (husU _ (gM _))]
 · by_cases hl : i+1=2*U.card
   · simp [h0,show i%2=1 by omega,hl,nMS]
     exact aS (hxU _ (husU _ (gM _)))
   · simp only [nML (by omega : i+1 < 2*U.card)]
     simp [h0,show i+1≠0 by omega]
     by_cases hp : i%2=1
     · simp [hp,show (i+1)%2≠1 by omega]
       exact aS (hadj_f _ (hDsub (hdsD _ (gM _))) _ (husU _ (gM _))
        (by simpa [show (i+1) / 2 - 1=i / 2 by omega] using hav0 (i / 2) (by omega) (by omega)))
     · simp [hp,show (i+1)%2=1 by omega]
       exact hadj_f _ (hDsub (hdsD _ (gM _))) _ (husU _ (gM _))
        (by simpa [show (i+1) / 2=i / 2 - 1+1 by omega] using hav1 (i / 2 - 1) (by omega) (by omega))
private lemma pFF {V : Type*} (G : sG V) {x r1 r2 : V} {U X' : Finset V}
  (hdisj : Disjoint (insert x (insert r1 (insert r2 X'))) U)
  (hxr1 : x≠r1) (hxr2 : x≠r2) (hr12 : r1≠r2)
  (hxX : x∉X') (hr1X : r1∉X') (hr2X : r2∉X')
  (hU3 : 3≤ U.card) (hX'card : X'.card=U.card+1)
  (f : V→ Option V) (hadj_f : ∀ y∈insert r2 X', ∀ u∈U,f y≠some u→ G.Adj y u)
  (hxU : ∀ u∈U,G.Adj x u) (hxr1_adj : G.Adj x r1) (hr12_adj : G.Adj r1 r2)
  (hf_bd : ∀ u∈U,(X'.filter fun y=>f y=some u).card≤ U.card) :
  ∃ C : List V,IC G C∧C.length=2*U.card+2:=by
 obtain ⟨a,ha⟩:=cPs.mp (by omega : 0 < X'.card)
 have hex_b : ∃ b∈X'.erase a, ∀ u∈U, ¬ (f a=some u∧f b=some u):=by
  cases hfa : f a with
  | none =>
   obtain ⟨b,hb⟩:=cPs.mp (by rw [cEr ha];omega : 0 < (X'.erase a).card)
   exact ⟨b,hb,fun u _ ⟨h,_⟩=>by simp at h⟩
  | some u0 =>
   by_cases hu0 : u0∈U
   · have hpos : 0 < (X' \ (X'.filter fun y=>f y=some u0)).card:=by
      have:=cSd (fSb (fun y=>f y=some u0) X');have:=hf_bd u0 hu0;omega
     obtain ⟨b,hb⟩:=cPs.mp hpos
     have ⟨hbX,hbf⟩:=mS.mp hb
     exact ⟨b,mE.mpr ⟨fun he=>by subst he;exact hbf (mF.mpr ⟨ha,hfa⟩),hbX⟩,
      fun u _ ⟨h1,h2⟩=>hbf (mF.mpr ⟨hbX,by rw [oSI h1];exact h2⟩)⟩
   · obtain ⟨b,hb⟩:=cPs.mp (by rw [cEr ha];omega : 0 < (X'.erase a).card)
     exact ⟨b,hb,fun u hu ⟨h,_⟩=>hu0 (oSI h▸hu)⟩
 obtain ⟨b,hb,hab_ne⟩:=hex_b
 obtain ⟨E,hEsub,hEcard⟩:=exS (show U.card - 3≤((X'.erase a).erase b).card by
  rw [cEr hb,cEr ha];omega)
 let D:=insert a (insert b E)
 have hDsub : D⊆X' :=fun y hy=>by
  simp [D] at hy;rcases hy with rfl | rfl | h'
  · exact ha
  · exact mFE hb
  · exact mFE (mFE (hEsub h'))
 have ha_not : a∉insert b E:=fun h=>by
  rcases mIs.mp h with rfl | h'
  · exact (mE.mp hb).1 rfl
  · exact (mE.mp (mFE (hEsub h'))).1 rfl
 have hb_not : b∉E:=fun h=>(mE.mp (hEsub h)).1 rfl
 have hDcard : D.card=U.card - 1:=by
  rw [cIn ha_not,cIn hb_not,hEcard];omega
 have hnot_mono : ∀ u∈U,(D.filter fun y=>f y=some u).card < D.card:=fun u hu=>by
  by_contra hc;have heq:=eSC (fSb (fun y=>f y=some u) D) (by omega)
  have ha' : a∈D.filter (fun y=>f y=some u):=heq.symm▸mIS a (insert b E)
  have hb' : b∈D.filter (fun y=>f y=some u):=heq.symm▸mIO (mIS b E)
  exact hab_ne u hu ⟨(mF.mp ha').2,(mF.mp hb').2⟩
 obtain ⟨ds,us,hdsn,husn,hdsl,husl,hdsD,husU,hforb,hav0,hav1⟩ :=
  sAS U D f (f r2) (by omega) hU3 hnot_mono
 let rest : List V:=List.ofFn fun i : Fin (2*U.card - 1) =>
  if h : i.val%2=0 then us[i.val / 2]'(by omega) else ds[i.val / 2]'(by omega)
 let C : List V:=x::r1::r2::rest
 have hrest_l : rest.length=2*U.card - 1:=by simp [rest]
 have hrest_p : IP G rest:=iPF _
  (fun i j hij=>by
   ext;by_cases p1 : i.val%2=0<;>by_cases p2 : j.val%2=0
   · simp [p1,p2] at hij
     have:=cFV ((nInj.mp husn) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij);dsimp at this;omega
   · simp [p1,p2] at hij
     exact absurd (hij▸husU _ (gM _)) (dL.mp hdisj (mIO (mIO (mIO (hDsub (hdsD _ (gM _)))))))
   · simp [p1,p2] at hij
     exact absurd (hij.symm▸husU _ (gM _)) (dL.mp hdisj (mIO (mIO (mIO (hDsub (hdsD _ (gM _)))))))
   · simp [p1,p2] at hij
     have:=cFV ((nInj.mp hdsn) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) hij);dsimp at this;omega)
  (fun i hi=>by
   by_cases hp : i%2=0
   · simp [hp,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega]
     exact aS (hadj_f _ (mIO (hDsub (hdsD _ (gM _)))) _ (husU _ (gM _)) (hav0 (i / 2) (by omega) (by omega)))
   · simp [hp,show (i+1)%2=0 by omega]
     exact hadj_f _ (mIO (hDsub (hdsD _ (gM _)))) _ (husU _ (gM _)) (by simpa [show (i+1) / 2=i / 2+1 by omega] using hav1 (i / 2) (by omega) (by omega)))
 have hnot_rest : ∀ z∈({x,r1,r2} : Finset V),z∉rest:=fun z hz hm=>by
  obtain ⟨i,rfl⟩:=mFn.mp hm
  simp [mIs,mSg] at hz
  split_ifs at hz
  · rcases hz with h | h | h
    · exact dL.mp hdisj (mIS x _) (h▸husU _ (gM _))
    · exact dL.mp hdisj (mIO (mIS r1 _)) (h▸husU _ (gM _))
    · exact dL.mp hdisj (mIO (mIO (mIS r2 _))) (h▸husU _ (gM _))
  · rcases hz with h | h | h
    · exact hxX (h▸hDsub (hdsD _ (gM _)))
    · exact hr1X (h▸hDsub (hdsD _ (gM _)))
    · exact hr2X (h▸hDsub (hdsD _ (gM _)))
 have hCp : IP G C:=iPC
  (iPC (iPC hrest_p (hnot_rest r2 (by simp)) (fun _=>by
   rw [hGE];simp [rest];exact hadj_f r2 (mIS r2 X') _ (husU _ (gM _)) (hforb (by omega))))
   (fun h=>by simp at h;rcases h with rfl | h'<;>[exact hr12 rfl;exact hnot_rest r1 (by simp) h'])
   (fun _=>hr12_adj))
  (fun h=>by simp at h;rcases h with rfl | rfl | h'<;>[exact hxr1 rfl;exact hxr2 rfl;exact hnot_rest x (by simp) h'])
  (fun _=>hxr1_adj)
 have hCl : C.length=2*U.card+2:=by simp [C,hrest_l];omega
 refine ⟨C,iCP hCp (by omega) (by
  have hlast : C[C.length - 1]'(by omega)=us[U.card - 1]'(by omega):=by
   have he : C[C.length - 1]'(by omega)=C[(2*U.card - 2)+3]'(by omega):=by congr 1;omega
   rw [he];dsimp [C]
   simp [rest,show (2*U.card - 2)%2=0 by omega,show (2*U.card - 2) / 2=U.card - 1 by omega]
  rw [hlast];exact aS (hxU _ (husU _ (gM _)))),hCl⟩
set_option maxHeartbeats 800000 in
private lemma rEC_core {V : Type*} [Fintype V] {q L : ℕ} (hq3 : 3≤ q) (hL_ge : 2*q - 2≤ L) (hL_le : L≤2*q - 1)
  (hN : Fintype.card V=3*q+1) (H : sG V) (C : List V) (hC : IC H C) (hClen : C.length=L)
  (hnoH : ∀ t,L < t→¬ ∃ C',IC H C' ∧C'.length=t)
  (hnoHc : ∀ t, 2*q≤ t→¬ ∃ C',IC Hᶜ C' ∧C'.length=t) : False:=by
 let Cset:=C.toFinset
 have hCcard : Cset.card=L:=by rw [tFC hC.2.1,hClen]
 let X:=univ \ Cset
 have hXcard : X.card=3*q+1 - L:=by rw [cSd (sUv _),cUv,hN,hCcard]
 have hno_consec : ∀ (C' : List V) (hC' : IC H C') (hC'l : C'.length=L),(∀ z,z∈C' ↔z∈C) →
   ∀ y∈X, ∀ i (hi : i < L), ¬ (H.Adj y (C'[i]'(by omega))∧H.Adj y (C'[(i+1)%L]'(by rw [hC'l];exact nLt _ (by omega)))):=by
  intro C' hC' hC'l hC'm y hy i hi ⟨h1,h2⟩
  obtain ⟨Cy,hCy,hCyl⟩:=cIA hC' (iPS y) (by simp) (a:=(i+1)%L) (b:=i) (by rw [hC'l];exact nLt _ (by omega)) (by omega)
   (by intro he;exact (lt_or_eq_of_le (show i+1≤L by omega)).elim (fun h=>by rw [nML h] at he;omega) (fun h=>by rw [h,nMS] at he;omega))
   (fun z hz hm=>by simp at hz;subst hz;exact (mS.mp hy).2 (mTF.mpr ((hC'm z).mp hm)))
   (aS h1) h2
  have hd : (i+C'.length - (i+1)%L)%C'.length=L - 1:=by
   rw [hC'l];by_cases hl : i+1=L
   · rw [hl,nMS,Nat.sub_zero,show i+L=(L - 1)+L by omega,nAR,nML (by omega)]
   · rw [nML (by omega : i+1 < L),show i+L - (i+1)=L - 1 by omega,nML (by omega)]
  exact hnoH (L+1) (by omega) ⟨Cy,hCy,by rw [hCyl,hd];simp;omega⟩
 have hdeg_le : ∀ x∈X,dIn H Cset x≤ q - 1:=fun x hx=>by
  let idxs:=(univ : Finset (Fin L)).filter fun i=>H.Adj x (C[i.val]'(by omega))
  have hce : dIn H Cset x=idxs.card:=by
   have himg : idxs.image (fun i=>C[i.val]'(by omega))=Cset.filter (H.Adj x):=by
    ext w;simp [idxs,mI,mF,mUv,true_and,Cset,mTF]
    exact ⟨fun ⟨i,ha,he⟩=>he▸⟨gM _,ha⟩,fun ⟨hw,ha⟩=>by obtain ⟨i,hi,rfl⟩:=gOM hw;exact ⟨⟨i,by omega⟩,ha,rfl⟩⟩
   rw [dIn, ← himg,cII];intro i j he;ext
   exact Fin.mk.inj ((nInj.mp hC.2.1) (a₁:=⟨i.val,by omega⟩) (a₂:=⟨j.val,by omega⟩) he)
  let sh:=idxs.image fun i : Fin L=>(⟨(i.val+1)%L,nLt _ (by omega)⟩ : Fin L)
  have hd : Disjoint idxs sh:=dL.mpr fun j h1 h2=>by
   obtain ⟨i,hi,hji⟩:=mI.mp h2
   exact hno_consec C hC hClen (fun _=>Iff.rfl) x hx i.val i.isLt ⟨(mF.mp hi).2,by simpa [← cFV hji] using (mF.mp h1).2⟩
  have hsc : sh.card=idxs.card:=cII _ fun i j he=>by
   have hv:=cFV he;dsimp at hv;ext;by_cases hi : i.val+1 < L<;>by_cases hj : j.val+1 < L<;>[rw [nML hi,nML hj] at hv;rw [nML hi,show j.val+1=L by omega,nMS] at hv;rw [show i.val+1=L by omega,nMS,nML hj] at hv;rw [show i.val+1=L by omega,show j.val+1=L by omega] at hv]<;>omega
  have hle : (idxs∪sh).card≤L:=by simpa using cLU (idxs∪sh)
  rw [cUD hd,hsc] at hle;omega
 have hdeg_ex : ∃ x∈X,dIn H Cset x=q - 1:=by
  by_contra hall;push Not at hall
  obtain ⟨A,hAs,hAc⟩:=exS (show q≤ X.card by omega)
  obtain ⟨Cy,hCy,hCyl,_⟩:=jBC Hᶜ A Cset (L - (q - 2))
   (dL.mpr fun a ha hb=>(mS.mp (hAs ha)).2 hb) (by omega) (by omega) (by omega)
   (fun a ha=>by have:=dCN H Cset (fun h=>(mS.mp (hAs ha)).2 h);have:=hdeg_le a (hAs ha);have:=hall a (hAs ha);omega)
  exact hnoHc (2*q) le_rfl ⟨Cy,hCy,by omega⟩
 obtain ⟨x,hxX,hxd⟩:=hdeg_ex
 have hxC : x∉C:=fun h=>(mS.mp hxX).2 (mTF.mpr h)
 let I : Finset (Fin L):=univ.filter fun i=>H.Adj x (C[i.val]'(by omega))
 have hIc : I.card=q - 1:=by
  have himg : I.image (fun i=>C[i.val]'(by omega))=Cset.filter (H.Adj x):=by
   ext w;simp [I,mI,mF,mUv,true_and,Cset,mTF]
   exact ⟨fun ⟨i,ha,he⟩=>he▸⟨gM _,ha⟩,fun ⟨hw,ha⟩=>by obtain ⟨i,hi,rfl⟩:=gOM hw;exact ⟨⟨i,by omega⟩,ha,rfl⟩⟩
  have hc:=hxd;rw [dIn, ← himg,cII] at hc
  · exact hc
  · intro i j he;ext;exact Fin.mk.inj ((nInj.mp hC.2.1) (a₁:=⟨i.val,by omega⟩) (a₂:=⟨j.val,by omega⟩) he)
 let cov : Finset (Fin L):=I∪I.image fun i=>(⟨(i.val+1)%L,nLt _ (by omega)⟩ : Fin L)
 have hcovc : cov.card=2*q - 2:=by
  have hd : Disjoint I (I.image fun i : Fin L=>(⟨(i.val+1)%L,nLt _ (by omega)⟩ : Fin L)) :=
   dL.mpr fun j h1 h2=>by obtain ⟨i,hi,hji⟩:=mI.mp h2;exact hno_consec C hC hClen (fun _=>Iff.rfl) x hxX i.val i.isLt ⟨(mF.mp hi).2,by simpa [← cFV hji] using (mF.mp h1).2⟩
  rw [cUD hd,cII]; · omega
  · intro i j he;have hv:=cFV he;dsimp at hv;ext;by_cases hi : i.val+1 < L<;>by_cases hj : j.val+1 < L<;>[rw [nML hi,nML hj] at hv;rw [nML hi,show j.val+1=L by omega,nMS] at hv;rw [show i.val+1=L by omega,nMS,nML hj] at hv;rw [show i.val+1=L by omega,show j.val+1=L by omega] at hv]<;>omega
 have hex_rot : ∃ rot : ℕ, ∀ j (hj : j < q - 1),H.Adj x (C[(rot+2*j)%L]'(by rw [hClen];exact nLt _ (by omega))):=by
  have hind_cov : ∀ (r : ℕ),(∀ k (hk : k < q - 1),(⟨(r+2*k)%L,nLt _ (by omega)⟩ : Fin L)∈cov) →
    (⟨(r+L - 1)%L,nLt _ (by omega)⟩ : Fin L)∉I →
    ∀ k (hk : k < q - 1),H.Adj x (C[(r+2*k)%L]'(by rw [hClen];exact nLt _ (by omega))):=fun r hmem hnlast k=>by
   have hstep : ∀ k (hk : k < q - 1),H.Adj x (C[(r+2*k)%L]'(by rw [hClen];exact nLt _ (by omega)))∧¬ H.Adj x (C[(r+2*k+1)%L]'(by rw [hClen];exact nLt _ (by omega))):=by
    intro k;induction k with
    | zero =>
     intro _;have h0 : H.Adj x (C[r%L]'(by rw [hClen];exact nLt _ (by omega))):=by
      have h0m : (⟨r%L,nLt _ (by omega)⟩ : Fin L)∈I∪I.image (fun i=>(⟨(i.val+1)%L,nLt _ (by omega)⟩ : Fin L)):=by simpa [cov] using hmem 0 (by omega)
      rcases mU.mp h0m with h1 | h2
      · exact (mF.mp h1).2
      · obtain ⟨i,hi,he⟩:=mI.mp h2;have hv:=cFV he;dsimp at hv
        have hmod : (r+L - 1)%L=(r%L+L - 1)%L:=by rw [show r+L - 1=r+(L - 1) by omega,show r%L+L - 1=r%L+(L - 1) by omega,nMM]
        have heq_v : i.val=(r+L - 1)%L:=by
         rw [hmod]
         have hrl : r%L < L:=nLt _ (by omega)
         by_cases hi1 : i.val+1 < L
         · rw [nML hi1] at hv
           by_cases hr0 : r%L=0
           · rw [hr0] at hv ⊢;simp [nML (by omega : L - 1 < L)] at *
           · rw [show r%L+L - 1=(r%L - 1)+L by omega,nAR,nML (by omega)];omega
         · rw [show i.val+1=L by omega,nMS] at hv
           by_cases hr0 : r%L=0
           · rw [hr0,Nat.zero_add,nML (by omega)];omega
           · rw [show r%L+L - 1=(r%L - 1)+L by omega,nAR,nML (by omega)];omega
        have : i=⟨(r+L - 1)%L,nLt _ (by omega)⟩:=Fin.ext heq_v
        exact absurd (this▸hi) hnlast
     exact ⟨by simpa using h0,fun h1=>hno_consec C hC hClen (fun _=>Iff.rfl) x hxX (r%L) (nLt _ (by omega)) ⟨h0,by simpa [nAdM,nMdM] using h1⟩⟩
    | succ k ihk =>
     intro hk;have ⟨_,hprev⟩:=ihk (by omega)
     have h0 : H.Adj x (C[(r+2*(k+1))%L]'(by rw [hClen];exact nLt _ (by omega))):=by
      rcases mU.mp (show (⟨(r+2*(k+1))%L,nLt _ (by omega)⟩ : Fin L)∈I∪I.image (fun i=>(⟨(i.val+1)%L,nLt _ (by omega)⟩ : Fin L)) from hmem (k+1) hk) with h1 | h2
      · exact (mF.mp h1).2
      · obtain ⟨i,hi,he⟩:=mI.mp h2;have hv:=cFV he;dsimp at hv
        have h1 : (r+2*(k+1))%L=((r+2*k+1)%L+1)%L:=by rw [nMM];exact congrArg (·%L) (by omega)
        rw [h1] at hv
        have : i.val=(r+2*k+1)%L:=by have hrl : (r+2*k+1)%L < L:=nLt _ (by omega);by_cases hi : i.val+1 < L<;>by_cases hr : (r+2*k+1)%L+1 < L<;>[rw [nML hi,nML hr] at hv;rw [nML hi,show (r+2*k+1)%L+1=L by omega,nMS] at hv;rw [show i.val+1=L by omega,nMS,nML hr] at hv;rw [show i.val+1=L by omega,show (r+2*k+1)%L+1=L by omega] at hv]<;>omega
        exact (hprev (by simpa only [this] using (mF.mp hi).2)).elim
     exact ⟨h0,fun h1=>hno_consec C hC hClen (fun _=>Iff.rfl) x hxX ((r+2*(k+1))%L) (nLt _ (by omega)) ⟨h0,by simpa [nAdM,nMdM] using h1⟩⟩
   exact fun hk=>(hstep k hk).1
  by_cases hLo : L=2*q - 1
  · obtain ⟨s,hs⟩:=cPs.mp (by have:=cSd (sUv cov);simp at this;omega : 0 < (univ \ cov).card)
    have hs_not : s∉cov:=(mS.mp hs).2
    refine ⟨s.val+1,hind_cov (s.val+1) (fun k hk=>by
     by_contra hc;have hsub : cov⊆(univ.erase s).erase ⟨(s.val+1+2*k)%L,nLt _ (by omega)⟩:=fun a ha =>
      mE.mpr ⟨fun h=>hc (h▸ha),mE.mpr ⟨fun h=>hs_not (h▸ha),mUv _⟩⟩
     have hne_s : (⟨(s.val+1+2*k)%L,nLt _ (by omega)⟩ : Fin L)≠s:=fun h=>by
      have:=cFV h;dsimp at this;exact (lt_or_ge (s.val+1+2*k) L).elim (fun h1=>by rw [nML h1] at this;omega) (fun h1=>by rw [nSM h1,nML (by omega)] at this;omega)
     have:=cLE hsub;rw [cEr (mE.mpr ⟨hne_s,mUv _⟩),cEr (mUv _)] at this;simp at this;omega)
     (fun h=>by have heq : (⟨(s.val+1+L - 1)%L,nLt _ (by omega)⟩ : Fin L)=s:=Fin.ext (by dsimp;rw [show s.val+1+L - 1=s.val+L by omega,nAR,nML s.isLt]);exact hs_not (mUL _ (heq▸h)))⟩
  · have hcov_all : cov=univ:=eq_univ_of_card cov (by simp [hcovc];omega)
    obtain ⟨i0,hi0⟩:=cPs.mp (by omega : 0 < I.card)
    exact ⟨i0.val,hind_cov i0.val (fun _ _=>hcov_all.symm▸mUv _) (fun hlast =>
     hno_consec C hC hClen (fun _=>Iff.rfl) x hxX ((i0.val+L - 1)%L) (nLt _ (by omega))
      ⟨(mF.mp hlast).2,by simpa [show ((i0.val+L - 1)%L+1)%L=i0.val by rw [nMM,show i0.val+L - 1+1=i0.val+L by omega,nAR,nML i0.isLt]] using (mF.mp hi0).2⟩)⟩
 obtain ⟨rot,hrot⟩:=hex_rot
 let C' :=C.drop (rot%C.length)++C.take (rot%C.length)
 have hC' : IC H C' :=iCR hC rot
 have hC'l : C'.length=L:=by dsimp [C'];simp [lAp,lDr,lTk];omega
 have hC'm:=iCMR (l:=C) rot
 have hC'inj:=nInj.mp hC'.2.1
 have hxeven : ∀ j (hj : j < q - 1),H.Adj x (C'[2*j]'(by omega)):=fun j hj=>by
  dsimp [C'];rw [iCGR _ _ (by omega) (by omega)];simpa only [hClen] using hrot j hj
 have hno_c' :=hno_consec C' hC' hC'l hC'm
 have hnotC' : ∀ y∈X,y∉C' :=fun y hy hm=>(mS.mp hy).2 (mTF.mpr ((hC'm y).mp hm))
 let U : Finset V:=(univ : Finset (Fin (q - 1))).image fun j=>C'[2*j.val+1]'(by omega)
 have hUcard : U.card=q - 1:=by
  rw [cII]; · simp
  · intro a b he;ext;have:=cFV (hC'inj (a₁:=⟨2*a.val+1,by omega⟩) (a₂:=⟨2*b.val+1,by omega⟩) he);dsimp at this;omega
 have hUsub : U⊆Cset:=fun u hu=>by obtain ⟨j,_,rfl⟩:=mI.mp hu;exact mTF.mpr ((hC'm _).mp (gM _))
 have hU_cl : ∀ a b (ha : a < q - 1) (hb : b < q - 1),a≠b→ Hᶜ.Adj (C'[2*a+1]'(by omega)) (C'[2*b+1]'(by omega)):=by
  intro a b ha hb hab
  have hne : C'[2*a+1]'(by omega)≠C'[2*b+1]'(by omega):=fun h=>hab (by have:=cFV (hC'inj (a₁:=⟨2*a+1,by omega⟩) (a₂:=⟨2*b+1,by omega⟩) h);dsimp at this;omega)
  refine ⟨hne,fun ha' =>?_⟩
  have hc : ∀ a' b' (ha' : a' < q - 1) (hb' : b' < q - 1),a' < b' → H.Adj (C'[2*a' +1]'(by omega)) (C'[2*b' +1]'(by omega))→ False:=fun a' b' ha' hb' hlt hadj=>by
   obtain ⟨Cy,hCy,hCyl⟩:=cCA (M:=[]) hC' iPNl (a:=2*a') (b:=2*b') (by omega) (by omega)
    (hnotC' x hxX) (by simp) (by simp) (hxeven a' ha') (hxeven b' hb')
    (fun _=>by simpa [hC'l,nML (by omega : 2*b' +1 < L)] using aS hadj)
    (fun h=>absurd rfl h) (fun h=>absurd rfl h)
   exact hnoH (L+1) (by omega) ⟨Cy,hCy,by simp [hC'l] at hCyl;exact hCyl⟩
  exact (Nat.lt_or_gt_of_ne hab).elim (fun h=>hc a b ha hb h ha') (fun h=>hc b a hb ha h (aS ha'))
 have hno_y_two : ∀ y∈X.erase x, ∀ a b (ha : a < q - 1) (hb : b < q - 1),a≠b→¬ (H.Adj y (C'[2*a+1]'(by omega))∧H.Adj y (C'[2*b+1]'(by omega))):=by
  intro y hy a b ha hb hab ⟨h1,h2⟩
  have hc : ∀ a' b' (ha' : a' < q - 1) (hb' : b' < q - 1),a' < b' → H.Adj y (C'[2*a' +1]'(by omega))→ H.Adj y (C'[2*b' +1]'(by omega))→ False:=fun a' b' ha' hb' hlt ha1 hb1=>by
   obtain ⟨Cy,hCy,hCyl⟩:=cCA (M:=[y]) hC' (iPS y) (a:=2*a') (b:=2*b') (by omega) (by omega)
    (hnotC' x hxX) (by simp [(mE.mp hy).1.symm])
    (fun z hz=>by simp at hz;subst hz;exact hnotC' z (mFE hy))
    (hxeven a' ha') (hxeven b' hb') (fun h=>by simp at h)
    (fun _=>by simpa [hC'l,nML (by omega : 2*b' +1 < L)] using aS hb1)
    (fun _=>by simpa using ha1)
   exact hnoH (L+2) (by omega) ⟨Cy,hCy,by simp [hC'l] at hCyl;omega⟩
  exact (Nat.lt_or_gt_of_ne hab).elim (fun h=>hc a b ha hb h h1 h2) (fun h=>hc b a hb ha h h2 h1)
 let f : V→ Option V:=fun y=>if h : ∃ u∈U,H.Adj y u then some h.choose else none
 have hf_adj : ∀ y∈X.erase x, ∀ u∈U,f y≠some u→ Hᶜ.Adj y u:=fun y hy u hu hne=>by
  refine ⟨fun he=>(mS.mp (mFE hy)).2 (he▸hUsub hu),fun ha=>?_⟩
  have hex : ∃ u' ∈U,H.Adj y u' :=⟨u,hu,ha⟩
  have heq : hex.choose=u:=by
   obtain ⟨i,_,hi⟩:=mI.mp hex.choose_spec.1;obtain ⟨j,_,hj⟩:=mI.mp hu
   by_contra h';exact hno_y_two y hy i.val j.val i.isLt j.isLt (fun h=>h' (by rw [← hi, ← hj];congr 1;omega)) ⟨hi.symm▸hex.choose_spec.2,hj.symm▸ha⟩
  exact hne (by simp [f,hex,heq])
 have hx_U_Hc : ∀ u∈U,Hᶜ.Adj x u:=fun u hu=>by
  obtain ⟨j,_,rfl⟩:=mI.mp hu
  exact ⟨fun h=>hxC ((hC'm x).mp (h▸gM _)),fun ha=>hno_c' x hxX (2*j.val) (by omega) ⟨hxeven j.val j.isLt,by simpa only [nML (by omega : 2*j.val+1 < L)] using ha⟩⟩
 let XR:=(X.erase x).filter (Hᶜ.Adj x)
 let XB:=(X.erase x).filter (H.Adj x)
 have hXpart : XR∪XB=X.erase x:=by
  ext y;simp [XR,XB,mU,mF,SimpleGraph.compl_adj]
  exact ⟨fun h=>h.elim And.left And.left,fun hy=>if ha : H.Adj x y then Or.inr ⟨hy,ha⟩ else Or.inl ⟨hy,Ne.symm hy.1,ha⟩⟩
 have hXB_U_Hc : ∀ y∈XB, ∀ u∈U,Hᶜ.Adj y u:=fun y hy u hu=>by
  obtain ⟨hyX,hxy⟩:=mF.mp hy;obtain ⟨j,_,rfl⟩:=mI.mp hu
  refine ⟨fun h=>(mS.mp (mFE hyX)).2 (mTF.mpr ((hC'm _).mp (h▸gM _))),fun hyu=>?_⟩
  obtain ⟨Cy,hCy,hCyl⟩:=cIA hC' (iPC (iPS y) (by simp [(mE.mp hyX).1.symm]) (fun _=>hxy)) (by simp)
   (a:=2*j.val+1) (b:=2*j.val) (by omega) (by omega) (by omega)
   (fun z hz=>by simp at hz;rcases hz with rfl | rfl<;>[exact hxC ∘ (hC'm _).mp;exact hnotC' _ (mFE hyX)])
   (aS (hxeven j.val j.isLt)) hyu
  have hd : (2*j.val+C'.length - (2*j.val+1))%C'.length=L - 1:=by
   rw [hC'l,show 2*j.val+L - (2*j.val+1)=L - 1 by omega,nML (by omega)]
  exact hnoH (L+2) (by omega) ⟨Cy,hCy,by rw [hCyl,hd];simp;omega⟩
 by_cases hLo : L=2*q - 1
 · let T:=insert (C'[2*q - 2]'(by omega)) U
   have hlnU : C'[2*q - 2]'(by omega)∉U:=fun h=>by obtain ⟨j,_,he⟩:=mI.mp h;have:=cFV (hC'inj (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨2*q - 2,by omega⟩) he);dsimp at this;omega
   have hTc : T.card=q:=by rw [cIn hlnU,hUcard];omega
   have hTs : T⊆Cset:=insert_subset (mTF.mpr ((hC'm _).mp (gM _))) hUsub
   have hno_y_T : ∀ y∈X.erase x, ∀ t1∈T, ∀ t2∈T,t1≠t2→¬ (H.Adj y t1∧H.Adj y t2):=fun y hy t1 ht1 t2 ht2 hne ⟨h1,h2⟩=>by
    have hyl : ∀ a (ha : a < q - 2), ¬ (H.Adj y (C'[2*q - 2]'(by omega))∧H.Adj y (C'[2*a+1]'(by omega))):=fun a ha ⟨ha1,ha2⟩=>by
     obtain ⟨Cy,hCy,hCyl⟩:=cCA (M:=[x]) hC' (iPS x) (a:=2*a+1) (b:=2*q - 2) (by omega) (by omega)
      (hnotC' y (mFE hy)) (by simp [(mE.mp hy).1]) (fun z hz=>by simp at hz;subst hz;exact hnotC' z hxX)
      ha2 ha1 (fun h=>by simp at h)
      (fun _=>by simpa [hC'l,show (2*q - 2+1)%L=0 by rw [show 2*q - 2+1=L by omega,nMS]] using aS (hxeven 0 (by omega)))
      (fun _=>by simpa [show 2*(a+1)=2*a+2 by omega] using hxeven (a+1) (by omega))
     exact hnoH (L+2) (by omega) ⟨Cy,hCy,by simp [hC'l] at hCyl;omega⟩
    rcases mIs.mp ht1 with rfl | h1U<;>rcases mIs.mp ht2 with rfl | h2U
    · exact hne rfl
    · obtain ⟨a,_,rfl⟩:=mI.mp h2U
      by_cases hl : a.val=q - 2
      · exact hno_c' y (mFE hy) (2*q - 3) (by omega) ⟨by simpa [show 2*a.val+1=2*q - 3 by omega] using h2,by simpa only [show 2*q - 3+1=2*q - 2 by omega,nML (by omega : 2*q - 2 < L)] using h1⟩
      · exact hyl a.val (by omega) ⟨h1,h2⟩
    · obtain ⟨a,_,rfl⟩:=mI.mp h1U
      by_cases hl : a.val=q - 2
      · exact hno_c' y (mFE hy) (2*q - 3) (by omega) ⟨by simpa [show 2*a.val+1=2*q - 3 by omega] using h1,by simpa only [show 2*q - 3+1=2*q - 2 by omega,nML (by omega : 2*q - 2 < L)] using h2⟩
      · exact hyl a.val (by omega) ⟨h2,h1⟩
    · obtain ⟨a,_,rfl⟩:=mI.mp h1U;obtain ⟨b,_,rfl⟩:=mI.mp h2U
      exact hno_y_two y hy a.val b.val a.isLt b.isLt (fun h=>hne (by simp [h])) ⟨h1,h2⟩
   let fT : V→ Option V:=fun y=>if h : ∃ t∈T,H.Adj y t then some h.choose else none
   have hfT : ∀ y∈X.erase x, ∀ t∈T,fT y≠some t→ Hᶜ.Adj y t:=fun y hy t ht hne=>by
    refine ⟨fun he=>(mS.mp (mFE hy)).2 (he▸hTs ht),fun ha=>?_⟩
    have hex : ∃ t' ∈T,H.Adj y t' :=⟨t,ht,ha⟩
    have heq : hex.choose=t:=by by_contra h';exact hno_y_T y hy hex.choose hex.choose_spec.1 t ht h' ⟨hex.choose_spec.2,ha⟩
    exact hne (by simp [fT,hex,heq])
   have hxT : ∀ t∈T,Hᶜ.Adj x t:=fun t ht=>(mIs.mp ht).elim
    (fun he=>he▸⟨fun h=>hxC ((hC'm x).mp (h▸gM _)),fun ha=>hno_c' x hxX (2*q - 2) (by omega) ⟨ha,by simpa only [show (2*q - 2+1)%L=0 by rw [show 2*q - 2+1=L by omega,nMS]] using hxeven 0 (by omega)⟩⟩)
    (hx_U_Hc t)
   by_cases hbig : ∃ t0∈T,q≤((X.erase x).filter fun y=>fT y=some t0).card
   · obtain ⟨t0,ht0,hfib⟩:=hbig
     let F0:=(X.erase x).filter fun y=>fT y=some t0
     have hF0_XR : F0⊆XR:=fun y hy=>by
      have ⟨hyX,hyf⟩:=mF.mp hy
      refine mF.mpr ⟨hyX,(mE.mp hyX).1.symm,fun hxy=>?_⟩
      have hex : ∃ t' ∈T,H.Adj y t' :=by by_contra hc;simp [fT,hc] at hyf
      have hyt : H.Adj y t0:=by simp [fT,hex,Option.some.injEq] at hyf;rw [← hyf];exact hex.choose_spec.2
      rcases mIs.mp ht0 with rfl | htU
      · obtain ⟨Cy,hCy,hCyl⟩:=cIA hC' (iPC (iPS x) (by simp [(mE.mp hyX).1]) (fun _=>aS hxy)) (by simp)
         (a:=0) (b:=2*q - 2) (by omega) (by omega) (by omega)
         (fun z hz=>by simp at hz;rcases hz with rfl | rfl<;>[exact hnotC' _ (mFE hyX);exact hxC ∘ (hC'm _).mp])
         (aS hyt) (hxeven 0 (by omega))
        have hd : (2*q - 2+C'.length - 0)%C'.length=L - 1:=by rw [hC'l,Nat.sub_zero,show 2*q - 2+L=(L - 1)+L by omega,nAR,nML (by omega)]
        exact hnoH (L+2) (by omega) ⟨Cy,hCy,by rw [hCyl,hd];simp;omega⟩
      · exact (hXB_U_Hc y (mF.mpr ⟨hyX,hxy⟩) t0 htU).2 hyt
     have hex_tl : ∃ tl∈T.erase t0,Hᶜ.Adj t0 tl:=by
      rcases mIs.mp ht0 with rfl | htU
      · have hne : C'[2*q - 2]'(by omega)≠C'[1]'(by omega):=fun h=>by have:=cFV (hC'inj (a₁:=⟨2*q - 2,by omega⟩) (a₂:=⟨1,by omega⟩) h);dsimp at this;omega
        refine ⟨C'[1]'(by omega),mE.mpr ⟨hne.symm,mIO (mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩)⟩,⟨hne,fun ha=>?_⟩⟩
        let segR:=(C'.drop 2).reverse
        have hsRl : segR.length=L - 2:=by simp [segR,lDr,hC'l]
        have hnoR : ∀ k (hk : k < 2),C'[k]'(by omega)∉segR:=fun k hk hm=>by
         obtain ⟨j,hj,he⟩:=gOM (mRv.mp hm);rw [gDr] at he
         have:=cFV (hC'inj (a₁:=⟨2+j,by simp [lDr] at hj;omega⟩) (a₂:=⟨k,by omega⟩) he);dsimp at this;omega
        let Cy:=x::C'[0]'(by omega)::C'[1]'(by omega)::segR
        have hCyp : IP H Cy:=iPC
         (iPC (iPC (iPR (iPDr (by simpa using iPCT hC' le_rfl) 2))
          (hnoR 1 (by omega)) (fun _=>by rw [hGE];dsimp [segR];rw [gRv];simp [lDr,gDr,hC'l];exact aS (by convert ha using 2;congr 1;omega)))
          (fun h=>by simp at h;rcases h with he | hm<;>[exact absurd (cFV (hC'inj (a₁:=⟨0,by omega⟩) (a₂:=⟨1,by omega⟩) he)) (by dsimp;omega);exact hnoR 0 (by omega) hm])
          (fun _=>by simpa [hC'l,nML (by omega : 1 < L)] using hC'.2.2 0 (by omega)))
         (fun h=>by simp at h;rcases h with he | he | hm<;>[exact hnotC' x hxX (he▸gM _);exact hnotC' x hxX (he▸gM _);exact hnotC' x hxX (mOD (mRv.mp hm))])
         (fun _=>hxeven 0 (by omega))
        exact hnoH (L+1) (by omega) ⟨Cy,iCP hCyp (by simp [Cy,hsRl]) (by
         rw [show Cy[Cy.length - 1]'(by simp [Cy,hsRl])=C'[2]'(by omega) by
          have he : Cy[Cy.length - 1]'(by simp [Cy,hsRl])=Cy[(L - 3)+3]'(by simp [Cy,hsRl];omega):=by congr 1;simp [Cy,hsRl];omega
          rw [he];dsimp [Cy,segR];rw [gRv];simp [lDr,gDr,hC'l];congr 1;omega]
         exact aS (hxeven 1 (by omega))),by simp [Cy,hsRl];omega⟩
      · obtain ⟨a,_,rfl⟩:=mI.mp htU
        let b : Fin (q - 1):=⟨if a.val=0 then 1 else 0,by split_ifs<;>omega⟩
        have hcl:=hU_cl a.val b.val a.isLt b.isLt (by dsimp [b];split_ifs<;>omega)
        exact ⟨C'[2*b.val+1]'(by omega),mE.mpr ⟨hcl.1.symm,mIO (mI.mpr ⟨b,mUv _,rfl⟩)⟩,hcl⟩
     obtain ⟨tl,htl_m,ht0_tl⟩:=hex_tl
     let Trest:=(T.erase t0).erase tl
     have hTrc : Trest.card=q - 2:=by rw [cEr htl_m,cEr ht0,hTc];omega
     obtain ⟨Rset,hRs,hRc⟩:=exS (show q - 1≤ F0.card by dsimp [F0];omega)
     let rL:=Rset.toList;let tL:=Trest.toList
     have hrLl : rL.length=q - 1:=by simp [rL,hRc]
     have htLl : tL.length=q - 2:=by simp [tL,hTrc]
     have hR_T : ∀ r∈Rset, ∀ t∈T.erase t0,Hᶜ.Adj r t:=fun r hr t ht =>
      hfT r (mF.mp (hRs hr)).1 t (mFE ht) (by rw [(mF.mp (hRs hr)).2];exact fun h=>(mE.mp ht).1 (oSI h).symm)
     let g : Fin (2*q)→ V:=fun i =>
      if h0 : i.val=0 then t0 else if h1 : i.val=1 then x else if hl : i.val=2*q - 1 then tl
      else if he : i.val%2=0 then rL[i.val / 2 - 1]'(by omega) else tL[i.val / 2 - 1]'(by omega)
     have hRX : ∀ j (hj : j < q - 1),rL[j]'(by omega)∈X.erase x:=fun j hj=>(mF.mp (hRs (mTL.mp (gM _)))).1
     have htT : ∀ j (hj : j < q - 2),tL[j]'(by omega)∈Trest:=fun j hj=>mTL.mp (gM _)
     have hdisjTX : ∀ t∈T, ∀ y∈X,t≠y:=fun t ht y hy he=>(mS.mp hy).2 (he▸hTs ht)
     have hginj : fI g:=fun i j he=>by
      have hp : ∀ a b : Fin (2*q),a.val < b.val→ g a=g b→ False:=fun a b hlt he' =>by
       dsimp only [g] at he';split_ifs at he'<;>try omega
       · exact hdisjTX t0 ht0 x hxX he'
       · exact (mE.mp htl_m).1 he'.symm
       · exact hdisjTX t0 ht0 _ (mFE (hRX _ (by omega))) he'
       · exact (mE.mp (mFE (htT _ (by omega)))).1 he'.symm
       · exact hdisjTX tl (mFE htl_m) x hxX he'.symm
       · exact (mE.mp (hRX _ (by omega))).1 he'.symm
       · exact hdisjTX _ (mFE (mFE (htT _ (by omega)))) x hxX he'.symm
       · exact hdisjTX tl (mFE htl_m) _ (mFE (hRX (a.val / 2 - 1) (by omega))) he'.symm
       · have:=cFV ((nInj.mp (show rL.Nodup from nTL Rset)) (a₁:=⟨a.val / 2 - 1,by omega⟩) (a₂:=⟨b.val / 2 - 1,by omega⟩) he');dsimp at this;omega
       · exact hdisjTX _ (mFE (mFE (htT _ (by omega)))) _ (mFE (hRX _ (by omega))) he'.symm
       · exact (mE.mp (htT (a.val / 2 - 1) (by omega))).1 he'
       · exact hdisjTX _ (mFE (mFE (htT _ (by omega)))) _ (mFE (hRX _ (by omega))) he'
       · have:=cFV ((nInj.mp (show tL.Nodup from nTL Trest)) (a₁:=⟨a.val / 2 - 1,by omega⟩) (a₂:=⟨b.val / 2 - 1,by omega⟩) he');dsimp at this;omega
      exact (lt_trichotomy i.val j.val).elim (fun h=>(hp i j h he).elim) (fun h=>h.elim Fin.ext (fun h' =>(hp j i h' he.symm).elim))
     exact hnoHc (2*q) le_rfl ⟨List.ofFn g,iCF (by omega) g hginj (fun i hi=>by
      dsimp [g]
      by_cases h0 : i=0
      · subst h0;simp [nML (by omega : 1 < 2*q),aS (hxT t0 ht0)]
      by_cases h1 : i=1
      · subst h1;simp [nML (by omega : 2 < 2*q),show 2≠2*q - 1 by omega];exact (mF.mp (hF0_XR (hRs (mTL.mp (gM _))))).2
      by_cases hl1 : i=2*q - 2
      · subst hl1;simp [show 2*q - 2≠0 by omega,show 2*q - 2≠1 by omega,show 2*q - 2≠2*q - 1 by omega,show (2*q - 2)%2=0 by omega,nML (by omega : 2*q - 2+1 < 2*q),show 2*q - 2+1=2*q - 1 by omega,show 2*q - 1≠0 by omega,show q≠1 by omega];exact hR_T _ (mTL.mp (gM _)) tl htl_m
      by_cases hl : i=2*q - 1
      · subst hl;simp [show 2*q - 1≠0 by omega,show 2*q - 1≠1 by omega,show (2*q - 1+1)%(2*q)=0 by rw [show 2*q - 1+1=2*q by omega,nMS]];exact aS ht0_tl
      simp only [nML (by omega : i+1 < 2*q)];simp [h0,h1,hl,show i+1≠0 by omega,show i+1≠1 by omega,show i+1≠2*q - 1 by omega]
      by_cases he : i%2=0
      · simp [he,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega];exact hR_T _ (mTL.mp (gM _)) _ (mFE (htT _ (by omega)))
      · simp [he,show (i+1)%2=0 by omega];exact aS (hR_T _ (mTL.mp (gM _)) _ (mFE (htT _ (by omega))))),by simp⟩
   · push Not at hbig
     obtain ⟨Cy,hCy,hCyl⟩:=cFF Hᶜ (x:=x) (U:=T) (X' :=X.erase x)
      (dL.mpr fun a ha ht=>(mS.mp ((mIs.mp ha).elim (·▸hxX) (mFE))).2 (hTs ht))
      (nME x X) (by omega) (by rw [cEr hxX,hXcard,hTc];omega)
      fT hfT hxT (fun t ht=>by have:=hbig t ht;omega)
     exact hnoHc (2*q) le_rfl ⟨Cy,hCy,by omega⟩
 ·
   have hLev : L=2*q - 2:=by omega
   let W : Finset V:=(univ : Finset (Fin (q - 1))).image fun j=>C'[2*j.val]'(by omega)
   have hWc : W.card=q - 1:=by
    rw [cII]; · simp
    · intro a b he;ext;have:=cFV (hC'inj (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨2*b.val,by omega⟩) he);dsimp at this;omega
   have hWU : Disjoint W U:=dL.mpr fun z h1 h2=>by
    obtain ⟨i,_,rfl⟩:=mI.mp h1;obtain ⟨j,_,he⟩:=mI.mp h2
    have:=cFV (hC'inj (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨2*i.val,by omega⟩) he);dsimp at this;omega
   have hWsub : W⊆Cset:=fun z hz=>by obtain ⟨j,_,rfl⟩:=mI.mp hz;exact mTF.mpr ((hC'm _).mp (gM _))
   have hno_M_W : ∀ (M : List V) (hM : IP H M) (hMne : M≠[]),2≤ M.length→(∀ a∈M,a∈X) →
     M.head hMne=x→∀ j (hj : j < q - 1), ¬ H.Adj (M.getLast hMne) (C'[2*j]'(by omega)):=fun M hM hMne hM2 hMX hMh j hj hlast=>by
    let a:=(2*j+2)%L
    have ha_eq : a=2*((j+1)%(q - 1)):=by
     exact (lt_or_eq_of_le (show j+1≤q - 1 by omega)).elim (fun h=>by dsimp [a];rw [nML h,nML (by omega)];omega) (fun h=>by dsimp [a];rw [h,nMS,show 2*j+2=L by omega,nMS])
    obtain ⟨Cy,hCy,hCyl⟩:=cIA hC' (iPR hM) (by simp [hMne]) (a:=a) (b:=2*j) (by rw [hC'l];exact nLt _ (by omega)) (by omega)
     (by exact (lt_or_eq_of_le (show 2*j+2≤L by omega)).elim (fun h=>by dsimp [a];rw [nML h];omega) (fun h=>by dsimp [a];rw [h,nMS];omega))
     (fun z hz=>hnotC' z (hMX z (mRv.mp hz))) (by rw [List.head_reverse];exact aS hlast)
     (by rw [List.getLast_reverse,hMh];simpa only [ha_eq] using hxeven ((j+1)%(q - 1)) (nLt _ (by omega)))
    have hd : (2*j+C'.length - a)%C'.length=L - 2:=by
     rw [hC'l];by_cases hl : j+1=q - 1
     · have ha0 : a=0:=by dsimp [a];rw [show 2*j+2=L by omega,nMS]
       rw [ha0,Nat.sub_zero,show 2*j+L=(L - 2)+L by omega,nAR,nML (by omega)]
     · have ha' : a=2*j+2:=nML (by omega)
       rw [ha',show 2*j+L - (2*j+2)=L - 2 by omega,nML (by omega)]
    exact hnoH (L - 1+M.length) (by omega) ⟨Cy,hCy,by rw [hCyl,hd,lRv];omega⟩
   have hfib_le : ∀ u∈U,((X.erase x).filter fun y=>f y=some u).card≤ q - 1:=fun u hu=>by
    by_contra hc;obtain ⟨a,_,rfl⟩:=mI.mp hu
    let F0:=(X.erase x).filter fun y=>f y=some (C'[2*a.val+1]'(by omega))
    let T' :=insert (C'[2*a.val]'(by omega)) (insert (C'[(2*a.val+2)%L]'(by rw [hC'l];exact nLt _ (by omega))) (U.erase (C'[2*a.val+1]'(by omega))))
    have hneW : C'[2*a.val]'(by omega)≠C'[(2*a.val+2)%L]'(by rw [hC'l];exact nLt _ (by omega)):=fun he=>by
     have:=cFV (hC'inj (a₁:=⟨2*a.val,by omega⟩) (a₂:=⟨(2*a.val+2)%L,by rw [hC'l];exact nLt _ (by omega)⟩) he);dsimp at this;exact (lt_or_eq_of_le (show 2*a.val+2≤L by omega)).elim (fun h=>by rw [nML h] at this;omega) (fun h=>by rw [h,nMS] at this;omega)
    have hT'c : T'.card=q:=by
     rw [cIn (fun h=>(mIs.mp h).elim hneW fun hU' =>by obtain ⟨j,_,he⟩:=mI.mp (mFE hU');have:=cFV (hC'inj (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨2*a.val,by omega⟩) he);dsimp at this;omega),
       cIn (fun hU' =>by obtain ⟨j,_,he⟩:=mI.mp (mFE hU');have:=cFV (hC'inj (a₁:=⟨2*j.val+1,by omega⟩) (a₂:=⟨(2*a.val+2)%L,by rw [hC'l];exact nLt _ (by omega)⟩) he);dsimp at this;exact (lt_or_eq_of_le (show 2*a.val+2≤L by omega)).elim (fun h=>by rw [nML h] at this;omega) (fun h=>by rw [h,nMS] at this;omega)),
       cEr hu,hUcard];omega
    have hT's : T' ⊆Cset:=fun z hz=>by
     simp [T'] at hz;rcases hz with rfl | rfl | hU'<;>[exact mTF.mpr ((hC'm _).mp (gM _));exact mTF.mpr ((hC'm _).mp (gM _));exact hUsub hU'.2]
    have hdj : Disjoint F0 T' :=dL.mpr fun y h1 h2=>(mS.mp (mFE (mF.mp h1).1)).2 (hT's h2)
    obtain ⟨Cy,hCy,hCyl,_,_⟩:=iCB (G:=Hᶜ) (k:=q) (by omega) (by dsimp [F0];omega) (by omega) hdj fun y hy t ht=>by
     have ⟨hyX,hyf⟩:=mF.mp hy
     have hex : ∃ u' ∈U,H.Adj y u' :=by by_contra hc';simp [f,hc'] at hyf
     have hyu : H.Adj y (C'[2*a.val+1]'(by omega)):=by simp [f,hex,Option.some.injEq] at hyf;rw [← hyf];exact hex.choose_spec.2
     rcases mIs.mp ht with rfl | ht'
     · exact ⟨fun he=>dL.mp hdj hy (he▸ht),fun hyw=>hno_c' y (mFE hyX) (2*a.val) (by omega) ⟨hyw,by simpa only [nML (by omega : 2*a.val+1 < L)] using hyu⟩⟩
     rcases mIs.mp ht' with rfl | htU
     · exact ⟨fun he=>dL.mp hdj hy (he▸ht),fun hyw=>hno_c' y (mFE hyX) (2*a.val+1) (by omega) ⟨hyu,hyw⟩⟩
     exact hf_adj y hyX t (mFE htU) (by rw [hyf];exact fun h=>(mE.mp htU).1 (oSI h).symm)
    exact hnoHc (2*q) le_rfl ⟨Cy,hCy,hCyl⟩
   by_cases hred_edge : ∃ r1∈XR, ∃ r2∈(X.erase x).erase r1,Hᶜ.Adj r1 r2
   · obtain ⟨r1,hr1,r2,hr2,hr12⟩:=hred_edge
     have hr1X:=(mF.mp hr1).1;have hr2X:=mFE hr2
     by_cases hq4 : 4≤ q
     · let X' :=((X.erase x).erase r1).erase r2
       obtain ⟨Cy,hCy,hCyl⟩:=pFF Hᶜ (x:=x) (r1:=r1) (r2:=r2) (U:=U) (X' :=X')
        (dL.mpr fun a ha hu=>(mS.mp (by simp [X'] at ha;rcases ha with rfl | rfl | rfl | h'<;>[exact hxX;exact mFE hr1X;exact mFE hr2X;exact h'.2.2.2])).2 (hUsub hu))
        (mE.mp hr1X).1.symm (mE.mp hr2X).1.symm (mE.mp hr2).1.symm
        (fun h=>(mE.mp (mFE (mFE h))).1 rfl)
        (fun h=>(mE.mp (mFE h)).1 rfl) (nME r2 _)
        (by omega) (by dsimp [X'];rw [cEr hr2,cEr hr1X,cEr hxX,hXcard,hUcard];omega)
        f (fun y hy u hu hne=>hf_adj y ((mIs.mp hy).elim (·▸hr2X) (fun h' =>mFE (mFE h'))) u hu hne)
        hx_U_Hc (mF.mp hr1).2 hr12 (fun u hu=>(cLE (fSF _ fun y hy=>mFE (mFE hy))).trans ((hfib_le u hu).trans hUcard.ge))
       exact hnoHc (2*q) le_rfl ⟨Cy,hCy,by omega⟩
     · have hq3' : q=3:=by omega
       let u1:=C'[1]'(by omega);let u2:=C'[3]'(by omega)
       let w1:=C'[0]'(by omega);let w2:=C'[2]'(by omega)
       have hu1U : u1∈U:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
       have hu2U : u2∈U:=mI.mpr ⟨⟨1,by omega⟩,mUv _,rfl⟩
       have hu12 : u1≠u2:=fun h=>by have:=cFV (hC'inj (a₁:=⟨1,by omega⟩) (a₂:=⟨3,by omega⟩) h);dsimp at this;omega
       let Z:=(X.erase x).filter fun y=>f y=none
       let F1:=(X.erase x).filter fun y=>f y=some u1
       let F2:=(X.erase x).filter fun y=>f y=some u2
       have hpart3 : Z.card+F1.card+F2.card=5:=by
        have hsub : X.erase x=Z∪F1∪F2:=by
         ext y;simp only [Z,F1,F2,mU,mF]
         constructor
         · intro hy;cases hf : f y with
           | none=>exact Or.inl (Or.inl ⟨hy,rfl⟩)
           | some a =>
            have haU : a∈U:=by
             have hex : ∃ u' ∈U,H.Adj y u' :=by by_contra hc';simp [f,hc'] at hf
             simp [f,hex,Option.some.injEq] at hf;exact hf▸hex.choose_spec.1
            obtain ⟨j,_,rfl⟩:=mI.mp haU
            rcases (show j.val=0∨j.val=1 by omega) with h0 | h1<;>[exact Or.inl (Or.inr ⟨hy,by simp [u1,h0,hf]⟩);exact Or.inr ⟨hy,by simp [u2,h1,hf]⟩]
         · rintro ((⟨hy,_⟩ | ⟨hy,_⟩) | ⟨hy,_⟩)<;>exact hy
        have hc:=congrArg Finset.card hsub
        rw [cUD (dL.mpr fun y h1 h2=>(mU.mp h1).elim (fun h' =>by have h1':=(mF.mp h').2;have h2':=(mF.mp h2).2;rw [h1'] at h2';cases h2') (fun h' =>hu12 (oSI ((mF.mp h').2.symm.trans (mF.mp h2).2)))),
          cUD (dL.mpr fun y h1 h2=>by have h1':=(mF.mp h1).2;have h2':=(mF.mp h2).2;rw [h1'] at h2';cases h2'),
          cEr hxX,hXcard] at hc;omega
       by_cases hz_ex : ∃ z∈Z,z≠r1∧z≠r2
       · obtain ⟨z,hz,hzr1,hzr2⟩:=hz_ex
         have hzX:=(mF.mp hz).1;have hzf:=(mF.mp hz).2
         obtain ⟨a,b,haU,hbU,hab,hfa⟩ : ∃ a b,a∈U∧b∈U∧a≠b∧f r2≠some a :=
          if h1 : f r2=some u1 then ⟨u2,u1,hu2U,hu1U,hu12.symm,by rw [h1];exact fun h=>hu12 (oSI h)⟩
          else ⟨u1,u2,hu1U,hu2U,hu12,h1⟩
         have hne_XU : ∀ y∈X, ∀ u∈U,y≠u:=fun y hy u hu he=>(mS.mp hy).2 (he▸hUsub hu)
         exact hnoHc 6 (by omega) ⟨[x,r1,r2,a,z,b],⟨by simp,by simp [
          (mE.mp hr1X).1.symm,(mE.mp hr2X).1.symm,hne_XU x hxX a haU,(mE.mp hzX).1.symm,hne_XU x hxX b hbU,
          (mE.mp hr2).1.symm,hne_XU r1 (mFE hr1X) a haU,hzr1.symm,hne_XU r1 (mFE hr1X) b hbU,
          hne_XU r2 (mFE hr2X) a haU,hzr2.symm,hne_XU r2 (mFE hr2X) b hbU,
          (hne_XU z (mFE hzX) a haU).symm,hab,hne_XU z (mFE hzX) b hbU],
          fun i hi=>match i with
           | 0=>(mF.mp hr1).2 | 1=>hr12 | 2=>hf_adj r2 hr2X a haU hfa
           | 3=>aS (hf_adj z hzX a haU (by simp [hzf])) | 4=>hf_adj z hzX b hbU (by simp [hzf])
           | 5=>by simpa using aS (hx_U_Hc b hbU) | _+6=>by simp only [lCs,lNl] at hi;omega⟩,by simp [hq3']⟩
       · push Not at hz_ex
         have hZl : Z.card≤2:=(cLE (show Z⊆{r1,r2} from fun z hz=>by simp [mIs,mSg];exact (em (z=r1)).elim Or.inl (fun h1=>Or.inr (hz_ex z hz h1)))).trans ((card_insert_le _ _).trans (by simp))
         have hF1l : F1.card≤ q - 1:=hfib_le u1 hu1U;have hF2l : F2.card≤ q - 1:=hfib_le u2 hu2U
         have hw6 : ∀ (j1 j2 : ℕ) (hj1 : j1 < 2) (hj2 : j2 < 2),j1≠j2 →
           2≤((X.erase x).filter fun y=>f y=some (C'[2*j1+1]'(by omega))).card →
           1≤((X.erase x).filter fun y=>f y=some (C'[2*j2+1]'(by omega))).card→ False:=fun j1 j2 hj1 hj2 hjne h1 h2=>by
          let ua:=C'[2*j1+1]'(by omega);let ub:=C'[2*j2+1]'(by omega)
          have hne_u : ua≠ub:=fun h=>hjne (by have:=cFV (hC'inj (a₁:=⟨2*j1+1,by omega⟩) (a₂:=⟨2*j2+1,by omega⟩) h);dsimp at this;omega)
          have hubU : ub∈U:=mI.mpr ⟨⟨j2,by omega⟩,mUv _,rfl⟩
          obtain ⟨a1,ha1,a2,ha2,ha12⟩:=oLC.mp (by dsimp [ua];omega : 1 < ((X.erase x).filter fun y=>f y=some ua).card)
          obtain ⟨b1,hb1⟩:=cPs.mp (by dsimp [ub];omega : 0 < ((X.erase x).filter fun y=>f y=some ub).card)
          have hf_W : ∀ y∈X.erase x, ∀ m (hm : m < 2),f y=some (C'[2*m+1]'(by omega))→∀ w∈W,Hᶜ.Adj y w:=fun y hy m hm hyf w hw=>by
           obtain ⟨t,_,rfl⟩:=mI.mp hw
           have hex : ∃ u' ∈U,H.Adj y u' :=by by_contra hc';simp [f,hc'] at hyf
           have hyu : H.Adj y (C'[2*m+1]'(by omega)):=by simp [f,hex,Option.some.injEq] at hyf;rw [← hyf];exact hex.choose_spec.2
           refine ⟨fun he=>hnotC' y (mFE hy) (he▸gM _),fun hyw=>?_⟩
           rcases (show t.val=m∨t.val=(m+1)%2 by omega) with h0 | h1
           · exact hno_c' y (mFE hy) (2*m) (by omega) ⟨by simpa [h0] using hyw,by simpa only [nML (by omega : 2*m+1 < L)] using hyu⟩
           · exact hno_c' y (mFE hy) (2*m+1) (by omega) ⟨hyu,by simpa [show (2*m+1+1)%L=2*((m+1)%2) by rcases (show m=0∨m=1 by omega) with rfl | rfl<;>simp [hLev,hq3'],h1] using hyw⟩
          have hw1W : w1∈W:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
          have hw2W : w2∈W:=mI.mpr ⟨⟨1,by omega⟩,mUv _,rfl⟩
          have hw12 : w1≠w2:=fun h=>by have:=cFV (hC'inj (a₁:=⟨0,by omega⟩) (a₂:=⟨2,by omega⟩) h);dsimp at this;omega
          have ha1X:=(mF.mp ha1).1;have ha1f:=(mF.mp ha1).2
          have ha2X:=(mF.mp ha2).1;have ha2f:=(mF.mp ha2).2
          have hb1X:=(mF.mp hb1).1;have hb1f:=(mF.mp hb1).2
          have hXC : ∀ y∈X, ∀ c∈Cset,y≠c:=fun y hy c hc he=>(mS.mp hy).2 (he▸hc)
          have h1u : w1≠ub:=fun h=>dL.mp hWU hw1W (h.symm▸hubU)
          have h2u : w2≠ub:=fun h=>dL.mp hWU hw2W (h.symm▸hubU)
          have ha1b : a1≠b1:=fun h=>hne_u (oSI (ha1f.symm.trans (h▸hb1f)))
          have ha2b : a2≠b1:=fun h=>hne_u (oSI (ha2f.symm.trans (h▸hb1f)))
          exact hnoHc 6 (by omega) ⟨[w1,a1,ub,a2,w2,b1],⟨by simp,by simp [
           (hXC a1 (mFE ha1X) w1 (hWsub hw1W)).symm,h1u,
           (hXC a2 (mFE ha2X) w1 (hWsub hw1W)).symm,hw12,(hXC b1 (mFE hb1X) w1 (hWsub hw1W)).symm,
           hXC a1 (mFE ha1X) ub (hUsub hubU),ha12,hXC a1 (mFE ha1X) w2 (hWsub hw2W),ha1b,
           (hXC a2 (mFE ha2X) ub (hUsub hubU)).symm,h2u.symm,
           (hXC b1 (mFE hb1X) ub (hUsub hubU)).symm,hXC a2 (mFE ha2X) w2 (hWsub hw2W),
           ha2b,(hXC b1 (mFE hb1X) w2 (hWsub hw2W)).symm],
           fun i hi=>match i with
            | 0=>aS (hf_W a1 ha1X j1 hj1 ha1f w1 hw1W) | 1=>hf_adj a1 ha1X ub hubU (by rw [ha1f];exact fun h=>hne_u (oSI h))
            | 2=>aS (hf_adj a2 ha2X ub hubU (by rw [ha2f];exact fun h=>hne_u (oSI h))) | 3=>hf_W a2 ha2X j1 hj1 ha2f w2 hw2W
            | 4=>aS (hf_W b1 hb1X j2 hj2 hb1f w2 hw2W) | 5=>by simpa using hf_W b1 hb1X j2 hj2 hb1f w1 hw1W | _+6=>by simp only [lCs,lNl] at hi;omega⟩,by simp [hq3']⟩
         exact if h1 : 2≤ F1.card then hw6 0 1 (by omega) (by omega) (by omega) h1 (show 1≤ F2.card by omega) else hw6 1 0 (by omega) (by omega) (by omega) (show 2≤ F2.card by omega) (show 1≤ F1.card by omega)
   · push Not at hred_edge
     by_cases hXB_ne : XB.Nonempty
     · obtain ⟨y,hy⟩:=hXB_ne;have hyX:=(mF.mp hy).1;have hxy:=(mF.mp hy).2
       have hall_W : ∀ z∈X.erase x, ∀ w∈W,Hᶜ.Adj z w:=fun z hz w hw=>by
        obtain ⟨j,_,rfl⟩:=mI.mp hw
        refine ⟨fun he=>hnotC' z (mFE hz) (he▸gM _),fun hzw=>?_⟩
        by_cases hzB : z∈XB
        · exact hno_M_W [x,z] (iPC (iPS z) (by simp [(mE.mp hz).1.symm]) (fun _=>(mF.mp hzB).2)) (by simp) (by simp)
           (fun a ha=>by simp at ha;rcases ha with rfl | rfl<;>[exact hxX;exact mFE hz]) rfl j.val j.isLt hzw
        · have hzR : z∈XR:=(mU.mp (hXpart.symm▸hz)).resolve_right hzB
          have hynz : y≠z:=fun he=>hzB (he▸hy)
          have hzy : H.Adj y z:=by by_contra hc;exact hred_edge z hzR y (mE.mpr ⟨hynz,hyX⟩) ⟨hynz.symm,fun h=>hc (aS h)⟩
          exact hno_M_W [x,y,z] ⟨by simp [(mE.mp hyX).1.symm,(mE.mp hz).1.symm,hynz],
           fun i hi=>match i with | 0=>hxy | 1=>hzy | _+2=>by simp only [lCs,lNl] at hi;omega⟩ (by simp) (by simp)
           (fun a ha=>by simp at ha;rcases ha with rfl | rfl | rfl<;>[exact hxX;exact mFE hyX;exact mFE hz]) rfl j.val j.isLt hzw
       let u1:=C'[1]'(by omega);have hu1U : u1∈U:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
       let g1:=(X.erase x) \ ((X.erase x).filter fun z=>f z=some u1)
       have hg1c : 2≤ g1.card:=by dsimp [g1];have h1:=cSd (fSb (fun z=>f z=some u1) (X.erase x));have:=hfib_le u1 hu1U;rw [cEr hxX,hXcard] at h1;omega
       obtain ⟨a1,ha1,a2,ha2,ha12⟩:=oLC.mp (by omega : 1 < g1.card)
       obtain ⟨Ar,hArs,hArc⟩:=exS (show q - 2≤(((X.erase x).erase a1).erase a2).card by
        rw [cEr (mE.mpr ⟨ha12.symm,(mS.mp ha2).1⟩),cEr (mS.mp ha1).1,cEr hxX,hXcard];omega)
       let aL:=a1::(Ar.toList++[a2]);let wL:=W.toList
       have haLl : aL.length=q:=by simp [aL,hArc];omega
       have hwLl : wL.length=q - 1:=by simp [wL,hWc]
       have haL_nd : aL.Nodup:=nCs.mpr ⟨fun h=>by simp at h;rcases h with h' | rfl<;>[exact (mE.mp (mFE (hArs h'))).1 rfl;exact ha12 rfl],
        nAp.mpr ⟨nTL _,nSg _,fun a ha b hb he=>by simp at hb;exact (mE.mp (hArs (mTL.mp (hb▸he▸ha)))).1 rfl⟩⟩
       have haLX : ∀ z∈aL,z∈X.erase x:=fun z hz=>by simp [aL] at hz;rcases hz with rfl | h' | rfl<;>[exact (mS.mp ha1).1;exact mFE (mFE (hArs h'));exact (mS.mp ha2).1]
       let g : Fin (2*q)→ V:=fun i=>if i.val=0 then u1 else if i.val%2=1 then aL[i.val / 2]'(by omega) else wL[i.val / 2 - 1]'(by omega)
       have hginj : fI g:=fun i j he=>by
        ext;dsimp [g] at he;split_ifs at he
        · omega
        · exact absurd (he▸hUsub hu1U) (mS.mp (mFE (haLX _ (gM _)))).2
        · exact absurd (he▸hu1U) (dL.mp hWU (mTL.mp (gM _)))
        · exact absurd (he.symm▸hUsub hu1U) (mS.mp (mFE (haLX _ (gM _)))).2
        · have:=cFV ((nInj.mp haL_nd) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega
        · exact absurd (he▸hWsub (mTL.mp (gM _))) (mS.mp (mFE (haLX _ (gM _)))).2
        · exact absurd (he.symm▸hu1U) (dL.mp hWU (mTL.mp (gM _)))
        · exact absurd (he.symm▸hWsub (mTL.mp (gM _))) (mS.mp (mFE (haLX _ (gM _)))).2
        · have:=cFV ((nInj.mp (show wL.Nodup from nTL W)) (a₁:=⟨i.val / 2 - 1,by omega⟩) (a₂:=⟨j.val / 2 - 1,by omega⟩) he);dsimp at this;omega
       exact hnoHc (2*q) le_rfl ⟨List.ofFn g,iCF (by omega) g hginj (fun i hi=>by
        dsimp [g]
        by_cases h0 : i=0
        · subst h0;simp [nML (by omega : 1 < 2*q),aL];exact aS (hf_adj a1 (mS.mp ha1).1 u1 hu1U (fun h=>(mS.mp ha1).2 (mF.mpr ⟨(mS.mp ha1).1,h⟩)))
        by_cases hl : i=2*q - 1
        · subst hl;simp [show 2*q - 1≠0 by omega,show (2*q - 1)%2=1 by omega,show (2*q - 1+1)%(2*q)=0 by rw [show 2*q - 1+1=2*q by omega,nMS]]
          rw [show aL[(2*q - 1) / 2]'(by omega)=a2 from (show aL[(2*q - 1) / 2]'(by omega)=aL[Ar.toList.length+1]'(by simp [aL]) by congr 1;simp [hArc];omega).trans (by dsimp only [aL];rw [gCS,gAR (by omega)];simp)]
          exact hf_adj a2 (mS.mp ha2).1 u1 hu1U (fun h=>(mS.mp ha2).2 (mF.mpr ⟨(mS.mp ha2).1,h⟩))
        simp only [nML (by omega : i+1 < 2*q)];simp [h0,show i+1≠0 by omega]
        by_cases ho : i%2=1
        · simp [ho,show (i+1)%2≠1 by omega];exact hall_W _ (haLX _ (gM _)) _ (mTL.mp (gM _))
        · simp [ho,show (i+1)%2=1 by omega];exact aS (hall_W _ (haLX _ (gM _)) _ (mTL.mp (gM _)))),by simp⟩
     · rw [Finset.not_nonempty_iff_eq_empty] at hXB_ne
       have hXReq : XR=X.erase x:=by simpa [hXB_ne] using hXpart
       have hXRcl : ∀ a∈XR, ∀ b∈XR,a≠b→ H.Adj a b:=fun a ha b hb hne=>by by_contra hc;exact hred_edge a ha b (mE.mpr ⟨hne.symm,hXReq▸hb⟩) ⟨hne,hc⟩
       have hex_cl : ∃ XR' ⊆XR, ∃ W' ⊆W,q+1≤ XR'.card∧q - 2≤ W'.card∧∀ r∈XR', ∀ w∈W',Hᶜ.Adj r w:=by
        by_cases hnW : ∀ j (hj : j < q - 1), ∀ r∈XR, ¬ H.Adj r (C'[2*j]'(by omega))
        · exact ⟨XR,le_rfl,W,le_rfl,by rw [hXReq,cEr hxX,hXcard];omega,by omega,
          fun r hr w hw=>by obtain ⟨j,_,rfl⟩:=mI.mp hw;exact ⟨fun he=>hnotC' r (mFE (hXReq▸hr)) (he▸gM _),hnW j.val j.isLt r hr⟩⟩
        push Not at hnW;obtain ⟨j0,hj0,r0,hr0,hr0j0⟩:=hnW
        have hsp : ∀ a b (ha : a < q - 1) (hb : b < q - 1) ra rb,ra∈XR→ rb∈XR→ ra≠rb→ H.Adj ra (C'[2*a]'(by omega))→ H.Adj rb (C'[2*b]'(by omega)) →
          ∀ d, 1≤ d→2*d≤ q - 1→(a+d)%(q - 1)=b→ False:=fun a b ha hb ra rb hra hrb hne hra' hrb' d hd1 hd2 habd=>by
         obtain ⟨mid,hms,hmc⟩:=exS (show 2*d - 2≤((XR.erase ra).erase rb).card by
          rw [cEr (mE.mpr ⟨hne.symm,hrb⟩),cEr hra,hXReq,cEr hxX,hXcard];omega)
         let pR:=ra::(mid.toList++[rb])
         have hpRl : pR.length=2*d:=by simp [pR,hmc];omega
         have hpRX : ∀ z∈pR,z∈XR:=fun z hz=>by simp [pR] at hz;rcases hz with rfl | h' | rfl<;>[exact hra;exact mFE (mFE (hms h'));exact hrb]
         have hpRn : pR.Nodup:=nCs.mpr ⟨fun h=>by simp at h;rcases h with h' | rfl<;>[exact (mE.mp (mFE (hms h'))).1 rfl;exact hne rfl],
          nAp.mpr ⟨nTL _,nSg _,fun a' ha' b' hb' he=>by simp at hb';exact (mE.mp (hms (mTL.mp (hb' ▸he▸ha')))).1 rfl⟩⟩
         obtain ⟨Cy,hCy,hCyl⟩:=cIA hC' ⟨hpRn,fun i hi=>hXRcl _ (hpRX _ (gM _)) _ (hpRX _ (gM _)) (fun he=>by have:=cFV ((nInj.mp hpRn) (a₁:=⟨i,by omega⟩) (a₂:=⟨i+1,hi⟩) he);dsimp at this;omega)⟩
          (by simp [pR]) (a:=2*b) (b:=2*a) (by omega) (by omega) (by intro he;exact (lt_or_ge (a+d) (q - 1)).elim (fun h=>by rw [nML h] at habd;omega) (fun h=>by rw [nSM h,nML (by omega)] at habd;omega))
          (fun z hz=>hnotC' z (mFE (hXReq▸hpRX z hz))) (aS hra')
          (by rw [show pR.getLast (by simp [pR])=rb by simp [pR]];exact hrb')
         have hd_eq : (2*a+C'.length - 2*b)%C'.length=L - 2*d:=by
          rw [hC'l];by_cases h : a+d < q - 1
          · rw [nML h] at habd;rw [show 2*a+L - 2*b=L - 2*d by omega,nML (by omega)]
          · rw [nSM (by omega),nML (by omega)] at habd;rw [show 2*a+L - 2*b=(L - 2*d)+L by omega,nAR,nML (by omega)]
         exact hnoH (L+1) (by omega) ⟨Cy,hCy,by rw [hCyl,hd_eq,hpRl];omega⟩
        refine ⟨XR.erase r0,eSb _ _,W.erase (C'[2*j0]'(by omega)),eSb _ _,
         by rw [cEr hr0,hXReq,cEr hxX,hXcard];omega,
         by rw [cEr (show C'[2*j0]'(by omega)∈W from mI.mpr ⟨⟨j0,hj0⟩,mUv _,rfl⟩),hWc];omega,fun r hr w hw=>?_⟩
        obtain ⟨hwne,hwW⟩:=mE.mp hw;obtain ⟨j,_,rfl⟩:=mI.mp hwW
        refine ⟨fun he=>hnotC' r (mFE (hXReq▸mFE hr)) (he▸gM _),fun hrj=>?_⟩
        let d1:=(j.val+(q - 1) - j0)%(q - 1);have hdl : d1 < q - 1:=nLt _ (by omega)
        have hd1p : 1≤ d1:=by
         by_contra hc;have h0 : d1=0:=by omega
         exact (lt_or_ge j.val j0).elim (fun h=>by rw [show d1=j.val+(q - 1) - j0 from nML (by omega)] at h0;omega) (fun h=>by rw [show d1=j.val - j0 by dsimp [d1];rw [show j.val+(q - 1) - j0=(j.val - j0)+(q - 1) by omega,nAR,nML (by omega)]] at h0;exact hwne (by congr 1;omega))
        have hne_rr:=(mE.mp hr).1;have hrXR:=mFE hr
        exact if h2d : 2*d1≤ q - 1 then hsp j0 j.val hj0 j.isLt r0 r hr0 hrXR hne_rr.symm hr0j0 hrj d1 hd1p h2d
         (by rw [show (j0+d1)%(q - 1)=j.val%(q - 1) by dsimp [d1];rw [nAdM,nMdM, ← nAdM,show j0+(j.val+(q - 1) - j0)=j.val+(q - 1) by omega,nAR],nML j.isLt])
        else hsp j.val j0 j.isLt hj0 r r0 hrXR hr0 hne_rr hrj hr0j0 (q - 1 - d1) (by omega) (by omega)
         (by dsimp [d1];exact (lt_or_ge j.val j0).elim (fun h=>by rw [nML (by omega : j.val+(q - 1) - j0 < q - 1),show j.val+(q - 1 - (j.val+(q - 1) - j0))=j0 by omega,nML hj0]) (fun h=>by rw [show j.val+(q - 1) - j0=(j.val - j0)+(q - 1) by omega,nAR,nML (by omega : j.val - j0 < q - 1),show j.val+(q - 1 - (j.val - j0))=j0+(q - 1) by omega,nAR,nML hj0]))
       obtain ⟨XR',hXR's,W',hW's,hXR'c,hW'c,hXW'⟩:=hex_cl
       let u1:=C'[1]'(by omega);let u2:=C'[3]'(by omega)
       have hu1U : u1∈U:=mI.mpr ⟨⟨0,by omega⟩,mUv _,rfl⟩
       have hu2U : u2∈U:=mI.mpr ⟨⟨1,by omega⟩,mUv _,rfl⟩
       have hu12 : u1≠u2:=fun h=>by have:=cFV (hC'inj (a₁:=⟨1,by omega⟩) (a₂:=⟨3,by omega⟩) h);dsimp at this;omega
       obtain ⟨a1,ha1⟩:=cPs.mp (by have:=lSd ((X.erase x).filter fun z=>f z=some u1) XR';have:=hfib_le u1 hu1U;omega : 0 < (XR' \ ((X.erase x).filter fun z=>f z=some u1)).card)
       obtain ⟨aL',haL'⟩:=cPs.mp (by have:=lSd ((X.erase x).filter fun z=>f z=some u2) XR';have:=hfib_le u2 hu2U;exact (em (a1∈XR' \ ((X.erase x).filter fun z=>f z=some u2))).elim (fun h1=>by rw [cEr h1];omega) (fun h1=>by rw [Finset.erase_eq_of_notMem h1];omega) : 0 < ((XR' \ ((X.erase x).filter fun z=>f z=some u2)).erase a1).card)
       have haL'ne:=(mE.mp haL').1;have haL's:=mFE haL'
       obtain ⟨Am,hAms,hAmc⟩:=exS (show q - 3≤((XR'.erase a1).erase aL').card by rw [cEr (mE.mpr ⟨haL'ne,(mS.mp haL's).1⟩),cEr (mS.mp ha1).1];omega)
       obtain ⟨W1,hW1s,hW1c⟩:=exS hW'c
       let aSeq:=a1::(Am.toList++[aL']);let wSeq:=W1.toList
       have haSl : aSeq.length=q - 1:=by simp [aSeq,hAmc];omega
       have hwSl : wSeq.length=q - 2:=by simp [wSeq,hW1c]
       have haSin : ∀ z∈aSeq,z∈XR' :=fun z hz=>by simp [aSeq] at hz;rcases hz with rfl | h' | rfl<;>[exact (mS.mp ha1).1;exact mFE (mFE (hAms h'));exact (mS.mp haL's).1]
       have haSnd : aSeq.Nodup:=nCs.mpr ⟨fun h=>by simp at h;rcases h with h' | rfl<;>[exact (mE.mp (mFE (hAms h'))).1 rfl;exact haL'ne rfl],
        nAp.mpr ⟨nTL _,nSg _,fun a ha b hb he=>by simp at hb;exact (mE.mp (hAms (mTL.mp (hb▸he▸ha)))).1 rfl⟩⟩
       let alt : List V:=List.ofFn fun i : Fin (2*q - 3)=>if h : i.val%2=0 then aSeq[i.val / 2]'(by omega) else wSeq[i.val / 2]'(by omega)
       have haltl : alt.length=2*q - 3:=by simp [alt]
       have haltp : IP Hᶜ alt:=iPF _ (fun i j he=>by
        ext;by_cases p1 : i.val%2=0<;>by_cases p2 : j.val%2=0<;>simp [p1,p2] at he
        · have:=cFV ((nInj.mp haSnd) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega
        · exact absurd (he▸hWsub (hW's (hW1s (mTL.mp (gM _))))) (mS.mp (mFE (hXReq▸hXR's (haSin _ (gM _))))).2
        · exact absurd (he.symm▸hWsub (hW's (hW1s (mTL.mp (gM _))))) (mS.mp (mFE (hXReq▸hXR's (haSin _ (gM _))))).2
        · have:=cFV ((nInj.mp (show wSeq.Nodup from nTL W1)) (a₁:=⟨i.val / 2,by omega⟩) (a₂:=⟨j.val / 2,by omega⟩) he);dsimp at this;omega)
        (fun i hi=>by
         by_cases he : i%2=0
         · simp [he,show (i+1)%2≠0 by omega,show (i+1) / 2=i / 2 by omega];exact hXW' _ (haSin _ (gM _)) _ (hW1s (mTL.mp (gM _)))
         · simp [he,show (i+1)%2=0 by omega];exact aS (hXW' _ (haSin _ (gM _)) _ (hW1s (mTL.mp (gM _)))))
       have hna : ∀ z,(z=x∨z=u1∨z=u2)→ z∉alt:=fun z hz hm=>by
        obtain ⟨i,rfl⟩:=mFn.mp hm;split_ifs at hz
        · have hX : aSeq[i.val / 2]'(by omega)∈X.erase x:=hXReq▸hXR's (haSin _ (gM _))
          rcases hz with h | h | h<;>[exact (mE.mp hX).1 h;exact (mS.mp (mFE hX)).2 (h▸hUsub hu1U);exact (mS.mp (mFE hX)).2 (h▸hUsub hu2U)]
        · have hwW : wSeq[i.val / 2]'(by omega)∈W:=hW's (hW1s (mTL.mp (gM _)))
          rcases hz with h | h | h<;>[exact hxC (mTF.mp (h▸hWsub hwW));exact dL.mp hWU hwW (h▸hu1U);exact dL.mp hWU hwW (h▸hu2U)]
       let Cy:=x::u1::(alt++[u2])
       have hCyp : IP Hᶜ Cy:=iPC
        (iPC (iPN haltp (hna u2 (Or.inr (Or.inr rfl))) (fun _=>by
         rw [gLE];simp [haltl,alt,gFn,show (2*q - 3 - 1)%2=0 by omega]
         rw [show aSeq[(2*q - 3 - 1) / 2]'(by omega)=aL' from (show aSeq[(2*q - 3 - 1) / 2]'(by omega)=aSeq[Am.toList.length+1]'(by simp [aSeq]) by congr 1;simp [hAmc];omega).trans (by dsimp only [aSeq];rw [gCS,gAR (by omega)];simp)]
         exact hf_adj aL' (hXReq▸hXR's (mS.mp haL's).1) u2 hu2U (fun h=>(mS.mp haL's).2 (mF.mpr ⟨hXReq▸hXR's (mS.mp haL's).1,h⟩))))
         (fun h=>by simp at h;rcases h with h' | he<;>[exact hna u1 (Or.inr (Or.inl rfl)) h';exact hu12 he])
         (fun _=>by rw [hGE,gAL (by omega)];simp [alt,gFn,Nat.zero_mod,aSeq];exact aS (hf_adj a1 (hXReq▸hXR's (mS.mp ha1).1) u1 hu1U (fun h=>(mS.mp ha1).2 (mF.mpr ⟨hXReq▸hXR's (mS.mp ha1).1,h⟩)))))
        (fun h=>by simp at h;rcases h with he | h' | he<;>[exact (mS.mp hxX).2 (he.symm▸hUsub hu1U);exact hna x (Or.inl rfl) h';exact (mS.mp hxX).2 (he.symm▸hUsub hu2U)])
        (fun _=>hx_U_Hc u1 hu1U)
       exact hnoHc (2*q) le_rfl ⟨Cy,iCP hCyp (by simp [Cy,haltl]) (by
        rw [show Cy[Cy.length - 1]'(by simp [Cy,haltl])=u2 from (show Cy[Cy.length - 1]'(by simp [Cy,haltl])=Cy[((2*q - 3)+1)+1]'(by simp [Cy,haltl]) by congr 1;simp [Cy,haltl]).trans (by dsimp only [Cy];rw [gCS,gCS,gAR (by omega)];simp [haltl])]
        exact aS (hx_U_Hc u2 hu2U)),by simp [Cy,haltl];omega⟩
private lemma rEC :
  ∀ (p : ℕ),2≤ p→∀ {V : Type*} [Fintype V] (G : sG V),
   Fintype.card V=3*p+1 →
   (∃ C : List V,IC G C∧C.length=2*p) ∨
   (∃ C : List V,IC Gᶜ C∧C.length=2*p):=by
 intro p hp;induction p with
 | zero=>omega
 | succ p ih =>
  intro V _ G hN;cases p with
  | zero=>omega
  | succ p' =>
   cases p' with
   | zero=>exact ramsey_c4 G (by omega)
   | succ k =>
    set q:=k+3;have hq3 : 3≤ q:=by omega
    by_contra hno
    have hno_ge : ∀ t, 2*q≤ t→¬ ((∃ C,IC G C∧C.length=t)∨(∃ C,IC Gᶜ C∧C.length=t)) :=
     fun t ht hc=>hno (mCE hq3 G ht hc)
    obtain ⟨W0,_,hW0c⟩:=exS (show 3*(q - 1)+1≤(univ : Finset V).card by rw [cUv,hN];omega)
    have hhas_2qm2 : (∃ C : List V,IC G C∧C.length=2*q - 2)∨(∃ C : List V,IC Gᶜ C∧C.length=2*q - 2):=by
     rcases ih (by omega) (G.induce (W0 : Set V)) (by simpa [q] using hW0c) with ⟨C,hC,hCl⟩ | ⟨C,hC,hCl⟩
     · exact Or.inl ⟨C.map Subtype.val,⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by simpa using hC.2.2 i (by simpa using hi)⟩,by simp [hCl,q];omega⟩
     · exact Or.inr ⟨C.map Subtype.val,⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by
       have:=hC.2.2 i (by simpa using hi);simp [lMp,gMp] at this ⊢;exact ⟨fun he=>this.1 he,this.2⟩⟩,by simp [hCl,q];omega⟩
    let cands:=(Finset.Icc (2*q - 2) (2*q - 1)).filter fun L=>(∃ C,IC G C∧C.length=L)∨(∃ C,IC Gᶜ C∧C.length=L)
    have hcne : cands.Nonempty:=⟨2*q - 2,mF.mpr ⟨mIc.mpr ⟨le_rfl,by omega⟩,hhas_2qm2⟩⟩
    let L:=cands.max' hcne
    obtain ⟨hLI,hLhas⟩:=mF.mp (Finset.max'_mem cands hcne)
    have hL_ge : 2*q - 2 ≤ L := (mIc.mp hLI).1
    have hL_le : L≤2*q - 1:=(mIc.mp hLI).2
    have hno_gt : ∀ t,L < t→¬ ((∃ C,IC G C∧C.length=t)∨(∃ C,IC Gᶜ C∧C.length=t)):=fun t ht hc =>
     if h2q : 2*q≤ t then hno_ge t h2q hc else by have:=Finset.le_max' cands t (mF.mpr ⟨mIc.mpr ⟨by omega,by omega⟩,hc⟩);omega
    rcases hLhas with ⟨C,hC,hCl⟩ | ⟨C,hC,hCl⟩
    · exact rEC_core hq3 hL_ge hL_le hN G C hC hCl (fun t ht h=>hno_gt t ht (Or.inl h)) (fun t ht h=>hno_ge t ht (Or.inr h))
    · exact rEC_core hq3 hL_ge hL_le hN Gᶜ C hC hCl (fun t ht h=>hno_gt t ht (Or.inr h)) (fun t ht h=>by rw [compl_compl] at h;exact hno_ge t ht (Or.inl h))
private lemma l36 {n m p : ℕ} {V : Type} [Fintype V] (G : sG V)
  (hm : 2≤ m) (hp : 2≤ p) (hn : 2*p+1≤ n)
  (hN : Fintype.card V=2*n+2*m+2*p - 1)
  {u : V} {A : Finset V} (hAcard : n+m+2*p≤ A.card) (huA : u∉A)
  (huadj : ∀ a∈A,G.Adj u a)
  (Q : List V) (hQ : IC G Q) (hQlen : Q.length=2*p) (hQA : ∀ q∈Q,q∈A) :
  oL n m p ⊑ G∨oL n m p ⊑ Gᶜ:=by
 by_contra hno;rw [not_or] at hno
 let X:=(univ \ Q.toFinset).erase u
 have huQ : u∉Q:=fun h=>huA (hQA u h)
 have hQcard : Q.toFinset.card=2*p:=by rw [tFC hQ.2.1,hQlen]
 have hXcard : X.card=2*n+2*m - 2:=by
  rw [cEr (mS.mpr ⟨mUv u,fun h=>huQ (mTF.mp h)⟩),
    cSd (sUv _),cUv,hN,hQcard];omega
 have hred_le : ∀ q∈Q,dIn G X q≤ m - 1:=fun q hq=>by
  by_contra hc;have hge : m≤ dIn G X q:=by omega
  obtain ⟨M,hMsub,hMcard⟩:=exS hge
  have hMX : M⊆X:=hMsub.trans (fSb _ _)
  obtain ⟨i,hi,rfl⟩:=gOM hq
  let Qr:=Q.drop ((i+1)%Q.length)++Q.take ((i+1)%Q.length)
  have hQr : IC G Qr:=iCR hQ (i+1)
  have hQrl : Qr.length=2*p:=by dsimp [Qr];simp [lAp,lDr,lTk];omega
  let P:=u::Qr
  have hP : IP G P:=iPC (by simpa using iPCT hQr le_rfl)
   (fun h=>huQ ((iCMR _ u).mp h))
   (fun _=>by rw [hGE];exact huadj _ (hQA _ ((iCMR _ _).mp (gM _))))
  have hPl : P[2*p]'(by simp [P,hQrl])=Q[i]'hi:=by
   rw [show P[2*p]'(by simp [P,hQrl])=P[(2*p - 1)+1]'(by simp [P,hQrl];omega) by congr 1;omega]
   dsimp only [P,Qr];rw [gCS,iCGR _ _ (by omega) (by omega)]
   congr 1;rw [hQlen,show i+1+(2*p - 1)=i+2*p by omega,nAR,nML (by omega)]
  let L:=(A \ Q.toFinset) \ M
  have hLcard : n≤ L.card:=by
   have h1:=cSd (fun x hx=>hQA x (mTF.mp hx) : Q.toFinset⊆A)
   have h2:=lSd M (A \ Q.toFinset);dsimp [L];omega
  exact hno.1 (bCp P hP (by simp [P,hQrl]) L M hLcard (by omega)
   (fun a ha hp=>by
    simp [P] at hp;rcases hp with rfl | hp'
    · exact huA (mS.mp (mS.mp ha).1).1
    · exact (mS.mp (mS.mp ha).1).2 (mTF.mpr ((iCMR _ a).mp hp')))
   (fun b hb hp=>by
    have hbX:=hMX hb;simp [P] at hp;rcases hp with rfl | hp'
    · exact (mE.mp hbX).1 rfl
    · exact (mS.mp (mE.mp hbX).2).2 (mTF.mpr ((iCMR _ b).mp hp')))
   (dL.mpr fun a ha hb=>(mS.mp ha).2 hb)
   (fun a ha=>by simpa [P] using huadj a (mS.mp (mS.mp ha).1).1)
   (fun b hb=>by rw [hPl];exact (mF.mp (hMsub hb)).2))
 have hblue_ge : ∀ q∈Q,2*n+m - 1≤ dIn Gᶜ X q:=fun q hq=>by
  have:=dCN G X (fun h=>(mS.mp (mE.mp h).2).2 (mTF.mpr hq))
  have:=hred_le q hq;omega
 let qs:=Q.take (p+1)
 have hqs_l : qs.length=p+1:=by simp [qs,lTk];omega
 obtain ⟨P,hP,hPl,hP0,hPlast,hPmem,hPcard⟩:=gLk (G:=Gᶜ) (W:=X) qs
  (hQ.2.1.sublist (tSb _ _))
  (fun q hq hqX=>(mS.mp (mE.mp hqX).2).2 (mTF.mpr (mOT hq)))
  (by intro h;simp [h] at hqs_l)
  (fun i hi=>by
   have hc:=cNG Gᶜ X qs[i] qs[i+1]
   have:=hblue_ge _ (mOT (gM (l:=qs) (n:=i) (by omega)))
   have:=hblue_ge _ (mOT (gM (l:=qs) (n:=i+1) hi))
   omega)
 let M_cand:=(X \ P.toFinset).filter (Gᶜ.Adj (P[P.length - 1]'(by omega)))
 have hMge : m≤ M_cand.card:=by
  have h1:=dDG Gᶜ X (P.toFinset∩X) (P[P.length - 1]'(by omega))
  rw [show X \ (P.toFinset∩X)=X \ P.toFinset by ext z;simp only [mS,mIn];tauto,hPcard,hqs_l] at h1
  have h2:=hblue_ge _ (hPlast (by omega)▸mOT (gM _))
  dsimp [M_cand];rw [dEq];omega
 obtain ⟨M,hMsub,hMcard⟩:=exS hMge
 let L:=(X \ (P.toFinset∪M)).filter (Gᶜ.Adj (P[0]'(by omega)))
 have hLge : n≤ L.card:=by
  have h1:=dDG Gᶜ X ((P.toFinset∩X)∪M) (P[0]'(by omega))
  rw [show X \ ((P.toFinset∩X)∪M)=X \ (P.toFinset∪M) by ext z;simp only [mS,mU,mIn];tauto] at h1
  have hu:=cUL (P.toFinset∩X) M;rw [hPcard,hqs_l,hMcard] at hu
  have h2:=hblue_ge _ (hP0 (by omega)▸mOT (gM _))
  dsimp [L];rw [dEq];omega
 exact hno.2 (bCp P hP (by omega) L M hLge (by omega)
  (fun a ha hp=>(mS.mp (mF.mp ha).1).2 (mUL _ (mTF.mpr hp)))
  (fun b hb hp=>(mS.mp (mF.mp (hMsub hb)).1).2 (mTF.mpr hp))
  (dL.mpr fun a ha hb=>(mS.mp (mF.mp ha).1).2 (mUR _ hb))
  (fun a ha=>(mF.mp ha).2)
  (fun b hb=>by have:=(mF.mp (hMsub hb)).2;simpa [show P.length - 1=2*p by omega] using this))
private lemma l37 {n m p : ℕ} {V : Type} [Fintype V] (G : sG V)
  (hm : 2≤ m) (hp : 2≤ p) (hn : 2*p+1≤ n)
  (hN : Fintype.card V=2*n+2*m+2*p - 1)
  {u : V} {A : Finset V} (hAcard : n+m+2*p≤ A.card) (huA : u∉A)
  (huadj : ∀ a∈A,G.Adj u a)
  (Q : List V) (hQ : IC G Q) (hQlen : Q.length=2*p+2) (huQ : u∉Q)
  (hQeven : ∀ (j : ℕ) (hj : j < p+1),Q[2*j]'(by omega)∈A) :
  oL n m p ⊑ G∨oL n m p ⊑ Gᶜ:=by
 by_contra hno;rw [not_or] at hno
 let X:=(univ \ Q.toFinset).erase u
 have hQcard : Q.toFinset.card=2*p+2:=by rw [tFC hQ.2.1,hQlen]
 have hXcard : X.card=2*n+2*m - 4:=by
  rw [cEr (mS.mpr ⟨mUv u,fun h=>huQ (mTF.mp h)⟩),
    cSd (sUv _),cUv,hN,hQcard];omega
 let zs : List V:=List.ofFn fun j : Fin (p+1)=>Q[2*j.val+1]'(by omega)
 have hzs_l : zs.length=p+1:=by simp [zs]
 have hzs_nd : zs.Nodup:=nOF.mpr fun a b hab=>by
  ext;have:=cFV ((nInj.mp hQ.2.1)
   (a₁:=⟨2*a.val+1,by omega⟩) (a₂:=⟨2*b.val+1,by omega⟩) hab);dsimp at this;omega
 have hred_le : ∀ j (hj : j < p+1),dIn G X (Q[2*j+1]'(by omega))≤ m - 1:=fun j hj=>by
  by_contra hc;obtain ⟨M,hMsub,hMcard⟩:=exS (show m≤ dIn G X (Q[2*j+1]'(by omega)) by omega)
  have hMX : M⊆X:=hMsub.trans (fSb _ _)
  let Qr' :=Q.drop ((2*j+4)%Q.length)++Q.take ((2*j+4)%Q.length)
  have hQr' : IC G Qr' :=iCR hQ (2*j+4)
  have hQr'l : Qr'.length=2*p+2:=by dsimp [Qr'];simp [lAp,lDr,lTk];omega
  let seg' :=Qr'.take (2*p)
  have hseg'0 : seg'[0]'(by simp [seg'];omega)∈A:=by
   dsimp [seg',Qr'];rw [gTk,iCGR _ _ (by omega) (by omega)]
   have hev : (2*j+4+0)%Q.length=2*((j+2)%(p+1)):=by
    rw [hQlen];by_cases h : j+2 < p+1
    · rw [nML h,nML (by omega)];omega
    · rw [nSM (by omega),nML (by omega),nSM (by omega),nML (by omega)];omega
   simpa only [hev] using hQeven _ (nLt _ (by omega))
  have hseg'last : seg'[2*p - 1]'(by simp [seg'];omega)=Q[2*j+1]'(by omega):=by
   dsimp [seg',Qr'];rw [gTk,iCGR _ _ (by omega) (by omega)]
   congr 1;rw [hQlen,show 2*j+4+(2*p - 1)=(2*j+1)+(2*p+2) by omega,nAR,nML (by omega)]
  let P:=u::seg'
  have hP : IP G P:=iPC (iPCT hQr' (by omega))
   (fun h=>huQ ((iCMR _ u).mp (mOT h)))
   (fun _=>by rw [hGE];exact huadj _ hseg'0)
  let L:=(A \ P.toFinset) \ M
  have hLcard : n≤ L.card:=by
   have hsub:=cSd (iSL : A∩P.toFinset⊆A)
   rw [show A \ (A∩P.toFinset)=A \ P.toFinset by ext z;simp only [mS,mIn];tauto] at hsub
   have h1 : (A∩P.toFinset).card≤2*p:=
    (cLE (fun z hz=>by
     have ⟨hzA,hzP⟩:=mIn.mp hz
     simp [P] at hzP;rcases hzP with rfl | h'
     · exact absurd hzA huA
     · exact mTF.mpr h' : A∩P.toFinset⊆seg'.toFinset)).trans (by rw [tFC (iPCT hQr' (by omega)).1];simp [seg',lTk])
   have h2:=lSd M (A \ P.toFinset);dsimp [L];omega
  exact hno.1 (bCp P hP (by simp [P,seg',lTk];omega) L M hLcard (by omega)
   (fun a ha hp=>(mS.mp (mS.mp ha).1).2 (mTF.mpr hp))
   (fun b hb hp=>by
    have hbX:=hMX hb;simp [P] at hp;rcases hp with rfl | hp'
    · exact (mE.mp hbX).1 rfl
    · exact (mS.mp (mE.mp hbX).2).2 (mTF.mpr ((iCMR _ b).mp (mOT hp'))))
   (dL.mpr fun a ha hb=>(mS.mp ha).2 hb)
   (fun a ha=>by simpa [P] using huadj a (mS.mp (mS.mp ha).1).1)
   (fun b hb=>by
    have : P[2*p]'(by simp [P,seg',lTk];omega)=Q[2*j+1]'(by omega):=by
     rw [show P[2*p]'(by simp [P,seg',lTk];omega)=P[(2*p - 1)+1]'(by simp [P,seg',lTk];omega) by congr 1;omega]
     dsimp only [P];rw [gCS];exact hseg'last
    rw [this];exact (mF.mp (hMsub hb)).2))
 have hblue_ge : ∀ j (hj : j < p+1),2*n+m - 3≤ dIn Gᶜ X (Q[2*j+1]'(by omega)):=fun j hj=>by
  have hsum:=dCN G X (v:=Q[2*j+1]'(by omega)) (fun h=>(mS.mp (mE.mp h).2).2 (mTF.mpr (gM _)))
  have:=hred_le j hj;omega
 obtain ⟨P,hP,hPl,hP0,hPlast,hPmem,hPcard⟩:=gLk (G:=Gᶜ) (W:=X) zs hzs_nd
  (fun z hz hzX=>by obtain ⟨j,rfl⟩:=mFn.mp hz;exact (mS.mp (mE.mp hzX).2).2 (mTF.mpr (gM _)))
  (by intro h;simp [h] at hzs_l)
  (fun i hi=>by
   have hc:=cNG Gᶜ X zs[i] zs[i+1]
   have h1:=hblue_ge i (by simp [zs] at hi;omega);have h2:=hblue_ge (i+1) (by simp [zs] at hi;omega)
   have hz1 : zs[i]=Q[2*i+1]'(by omega):=by dsimp only [zs];rw [gFn]
   have hz2 : zs[i+1]=Q[2*(i+1)+1]'(by omega):=by dsimp only [zs];rw [gFn]
   rw [← hz1] at h1;rw [← hz2] at h2;omega)
 let M_cand:=(X \ P.toFinset).filter (Gᶜ.Adj (P[P.length - 1]'(by omega)))
 have hMge : m≤ M_cand.card:=by
  have h1:=dDG Gᶜ X (P.toFinset∩X) (P[P.length - 1]'(by omega))
  rw [show X \ (P.toFinset∩X)=X \ P.toFinset by ext z;simp only [mS,mIn];tauto,hPcard,hzs_l] at h1
  have h2:=hblue_ge p (by omega)
  have hlast_eq : P[P.length - 1]'(by omega)=Q[2*p+1]'(by omega):=by
   rw [hPlast (by omega),show zs[zs.length - 1]'(by omega)=zs[p]'(by omega) by congr 1;omega];dsimp only [zs];rw [gFn]
  rw [hlast_eq] at h1;dsimp [M_cand];rw [dEq,hlast_eq];omega
 obtain ⟨M,hMsub,hMcard⟩:=exS hMge
 let L:=(X \ (P.toFinset∪M)).filter (Gᶜ.Adj (P[0]'(by omega)))
 have hLge : n≤ L.card:=by
  have h1:=dDG Gᶜ X ((P.toFinset∩X)∪M) (P[0]'(by omega))
  rw [show X \ ((P.toFinset∩X)∪M)=X \ (P.toFinset∪M) by ext z;simp only [mS,mU,mIn];tauto] at h1
  have hu:=cUL (P.toFinset∩X) M;rw [hPcard,hzs_l,hMcard] at hu
  have h2:=hblue_ge 0 (by omega)
  have h0_eq : P[0]'(by omega)=Q[1]'(by omega):=by rw [hP0 (by omega)];dsimp only [zs];rw [gFn];rfl
  rw [h0_eq] at h1;dsimp [L];rw [dEq,h0_eq];change 2*n+m - 3≤ dIn Gᶜ X (Q[1]'(by omega)) at h2;omega
 exact hno.2 (bCp P hP (by omega) L M hLge (by omega)
  (fun a ha hp=>(mS.mp (mF.mp ha).1).2 (mUL _ (mTF.mpr hp)))
  (fun b hb hp=>(mS.mp (mF.mp (hMsub hb)).1).2 (mTF.mpr hp))
  (dL.mpr fun a ha hb=>(mS.mp (mF.mp ha).1).2 (mUR _ hb))
  (fun a ha=>(mF.mp ha).2)
  (fun b hb=>by have:=(mF.mp (hMsub hb)).2;simpa [show P.length - 1=2*p by omega] using this))
private lemma l310 {n m p : ℕ} {V : Type} [Fintype V] (G : sG V)
  (hm : 2≤ m) (hp : 2≤ p) (hn : 2*p+1≤ n)
  (hN : Fintype.card V=2*n+2*m+2*p - 1)
  {u : V} {A : Finset V} (hAcard : n+m+2*p≤ A.card) (huA : u∉A)
  (huadj : ∀ a∈A,G.Adj u a)
  {v : V} {A' : Finset V} (hvA : v∈A) (hA'sub : A' ⊆A) (hA'card : m+2*p≤ A'.card)
  (hvadj : ∀ a∈A',Gᶜ.Adj v a)
  (Q : List V) (hQ : IC Gᶜ Q) (hQlen : Q.length=2*p) (hQA : ∀ q∈Q,q∈A)
  (hvQ : v∉Q) (hQinter : p+1≤(A' ∩Q.toFinset).card) :
  oL n m p ⊑ G∨oL n m p ⊑ Gᶜ:=by
 by_contra hno;rw [not_or] at hno
 have hQcard : Q.toFinset.card=2*p:=by rw [tFC hQ.2.1,hQlen]
 have hDge : m≤(A' \ Q.toFinset).card:=by
  have:=cSd (iSL : A' ∩Q.toFinset⊆A')
  rw [show A' \ (A' ∩Q.toFinset)=A' \ Q.toFinset by ext z;simp only [mS,mIn];tauto] at this
  have : (A' ∩Q.toFinset).card≤2*p:=(cLE iSR).trans hQcard.le
  omega
 obtain ⟨D,hDsub,hDcard⟩:=exS hDge
 have hvD : v∉D:=fun h=>Gᶜ.loopless.irrefl v (hvadj v (mS.mp (hDsub h)).1)
 let X:=(univ \ (Q.toFinset∪D)).erase v
 have hDQ_disj : Disjoint Q.toFinset D:=dL.mpr fun a h1 h2=>(mS.mp (hDsub h2)).2 h1
 have hvQD : v∉Q.toFinset∪D:=fun h=>(mU.mp h).elim (fun h' =>hvQ (mTF.mp h')) hvD
 have hXcard : X.card=2*n+m - 2:=by
  rw [cEr (mS.mpr ⟨mUv v,hvQD⟩),
    cSd (sUv _),cUD hDQ_disj,
    cUv,hN,hQcard,hDcard];omega
 let Q'idx : Finset (Fin (2*p)):=univ.filter fun i=>Q[i.val]'(by omega)∈A'
 have hQ'_card : p+1≤ Q'idx.card:=by
  have himg : Q'idx.image (fun i=>Q[i.val]'(by omega))=A' ∩Q.toFinset:=by
   ext z;simp [Q'idx,mI,mF,mUv,true_and,mIn,mTF]
   exact ⟨fun ⟨i,ha,he⟩=>he▸⟨ha,gM _⟩,
    fun ⟨h1,h2⟩=>by obtain ⟨i,hi,rfl⟩:=gOM h2;exact ⟨⟨i,by omega⟩,h1,rfl⟩⟩
  have hinj : Q'idx.card=(A' ∩Q.toFinset).card:=by
   rw [← himg,cII];intro i j hij;ext
   exact Fin.mk.inj ((nInj.mp hQ.2.1) (a₁:=⟨i.val,by omega⟩) (a₂:=⟨j.val,by omega⟩) hij)
  omega
 let Q'' : Finset V:=Q'idx.image fun i=>Q[(i.val+1)%(2*p)]'(by rw [hQlen];exact nLt _ (by omega))
 have hQ''card : p+1≤ Q''.card:=by
  rw [cII]
  · exact hQ'_card
  · intro i j hij;have hv:=cFV ((nInj.mp hQ.2.1)
     (a₁:=⟨(i.val+1)%(2*p),by rw [hQlen];exact nLt _ (by omega)⟩) (a₂:=⟨(j.val+1)%(2*p),by rw [hQlen];exact nLt _ (by omega)⟩) hij)
    dsimp at hv;ext
    by_cases h1 : i.val+1=2*p<;>by_cases h2 : j.val+1=2*p
    · omega
    · rw [h1,nMS,nML (by omega)] at hv;omega
    · rw [h2,nMS,nML (by omega)] at hv;omega
    · rw [nML (by omega),nML (by omega)] at hv;omega
 have hQ''Q : Q'' ⊆Q.toFinset:=fun q hq=>by obtain ⟨i,_,rfl⟩:=mI.mp hq;exact mTF.mpr (gM _)
 have hblue_le : ∀ q∈Q'',dIn Gᶜ X q≤ n - 1:=fun q hq=>by
  by_contra hc;obtain ⟨i,hi,rfl⟩:=mI.mp hq
  have hiA' : Q[i.val]'(by omega)∈A' :=(mF.mp hi).2
  let Qr:=Q.drop ((i.val+1)%Q.length)++Q.take ((i.val+1)%Q.length)
  have hQr : IC Gᶜ Qr:=iCR hQ (i.val+1)
  have hQrl : Qr.length=2*p:=by dsimp [Qr];simp [lAp,lDr,lTk];omega
  have h0 : Qr[0]'(by omega)=Q[(i.val+1)%(2*p)]'(by rw [hQlen];exact nLt _ (by omega)):=by
   dsimp [Qr];rw [iCGR _ _ (by omega) (by omega)];congr 1;simp [hQlen]
  have hl : Qr[2*p - 1]'(by omega)=Q[i.val]'(by omega):=by
   dsimp [Qr];rw [iCGR _ _ (by omega) (by omega)]
   congr 1;rw [hQlen,show i.val+1+(2*p - 1)=i.val+2*p by omega,nAR,nML i.isLt]
  let P:=Qr++[v]
  have hP : IP Gᶜ P:=iPN (by simpa using iPCT hQr le_rfl)
   (fun h=>hvQ ((iCMR _ v).mp h))
   (fun _=>by rw [gLE];simp [hQrl,hl];exact aS (hvadj _ hiA'))
  let L:=X.filter (Gᶜ.Adj (Q[(i.val+1)%(2*p)]'(by rw [hQlen];exact nLt _ (by omega))))
  exact hno.2 (bCp P hP (by simp [P,hQrl]) L D (by dsimp [L];rw [dEq];omega) (by omega)
   (fun a ha hp=>by
    have haX:=(mF.mp ha).1;simp [P] at hp;rcases hp with hp' | rfl
    · exact (mS.mp (mE.mp haX).2).2 (mUL _ (mTF.mpr ((iCMR _ a).mp hp')))
    · exact (mE.mp haX).1 rfl)
   (fun b hb hp=>by
    simp [P] at hp;rcases hp with hp' | rfl
    · exact (mS.mp (hDsub hb)).2 (mTF.mpr ((iCMR _ b).mp hp'))
    · exact hvD hb)
   (dL.mpr fun a ha hb=>(mS.mp (mE.mp (mF.mp ha).1).2).2 (mUR _ hb))
   (fun a ha=>by rw [gAL (by omega),h0];exact (mF.mp ha).2)
   (fun b hb=>by
    have : P[2*p]'(by simp [P,hQrl])=v:=by dsimp [P];rw [gAR (by omega)];simp [hQrl]
    rw [this];exact hvadj b (mS.mp (hDsub hb)).1))
 have hred_ge : ∀ q∈Q'',n+m - 1≤ dIn G X q:=fun q hq=>by
  have:=dCN G X (fun h=>(mS.mp (mE.mp h).2).2 (mUL _ (hQ''Q hq)))
  have:=hblue_le q hq;omega
 obtain ⟨Q1,hQ1sub,hQ1card⟩:=exS hQ''card
 obtain ⟨S,hS,hSlen,hSalt⟩:=jBC G Q1 X (n+m - 1)
  (dL.mpr fun a ha hb=>(mS.mp (mE.mp hb).2).2 (mUL _ (hQ''Q (hQ1sub ha))))
  (by omega) (by omega) (by omega) (fun a ha=>hred_ge a (hQ1sub ha))
 by_cases huS : u∉S
 · exact (l37 G hm hp hn hN hAcard huA huadj S hS (by omega) huS
    (fun j hj=>hQA _ (mTF.mp (hQ''Q (hQ1sub ((hSalt (2*j) (by omega)).1 (by omega))))))).elim hno.1 hno.2
 · push Not at huS
   obtain ⟨iu,hiu,hiu_eq⟩:=gOM huS
   have hiu_odd : iu%2=1:=by
    by_contra hc;exact huA (hQA _ (mTF.mp (hQ''Q (hQ1sub (hiu_eq▸(hSalt iu hiu).1 (by omega))))))
   let Sr:=S.drop (iu%S.length)++S.take (iu%S.length)
   have hSr : IC G Sr:=iCR hS iu
   have hSrl : Sr.length=2*p+2:=by dsimp [Sr];simp [lAp,lDr,lTk];omega
   let PS:=Sr.take (2*p+1)
   have hPS_len : PS.length=2*p+1:=by simp [PS,lTk];omega
   have hPS_0 : PS[0]'(by omega)=u:=by
    dsimp [PS,Sr];rw [gTk,iCGR _ _ (by omega) (by omega)];rw [← hiu_eq];congr 1;exact nML hiu
   let x:=PS[2*p]'(by omega)
   have hxS : x∈S:=(iCMR iu x).mp (mOT (gM (l:=PS) (n:=2*p) (by omega)))
   have hxX : x∈X:=by
    dsimp [x,PS,Sr];rw [gTk,iCGR _ _ (by omega) (by omega)]
    exact (hSalt _ (nLt _ (by omega))).2 (by rw [show S.length=2*p+2 by omega];exact (lt_or_ge (iu+2*p) (2*p+2)).elim (fun h=>by rw [nML h];omega) (fun h=>by rw [nSM h,nML (by omega : iu+2*p - (2*p+2) < 2*p+2)];omega))
   let Y:=univ \ (Q.toFinset∪D∪S.toFinset∪{v})
   have hYcard : 2*n+m - p - 3≤ Y.card:=by
    have hS_Q : (S.toFinset \ Q.toFinset).card≤ p+1:=by
     let img:=(univ : Finset (Fin (p+1))).image fun j=>S[2*j.val+1]'(by omega)
     have hsub : S.toFinset \ Q.toFinset⊆img:=fun z hz=>by
      obtain ⟨j,hj,rfl⟩:=gOM (mTF.mp (mS.mp hz).1)
      by_cases he : j%2=0
      · exact absurd (hQ''Q (hQ1sub ((hSalt j hj).1 he))) (mS.mp hz).2
      · exact mI.mpr ⟨⟨j / 2,by omega⟩,mUv _,by dsimp;congr 1;omega⟩
     exact (cLE hsub).trans ((cIL).trans (by simp))
    have hU_le : (Q.toFinset∪D∪S.toFinset∪{v}).card≤3*p+m+2:=by
     have heq : Q.toFinset∪D∪S.toFinset∪{v}=Q.toFinset∪D∪(S.toFinset \ Q.toFinset)∪{v}:=by
      ext z;simp;tauto
     rw [heq]
     calc _ ≤ (Q.toFinset∪D∪(S.toFinset \ Q.toFinset)).card+1:=by simpa using cUL _ {v}
       _ ≤ (Q.toFinset∪D).card+(S.toFinset \ Q.toFinset).card+1:=by linarith [cUL (Q.toFinset∪D) (S.toFinset \ Q.toFinset)]
       _ ≤ Q.toFinset.card+D.card+(p+1)+1:=by linarith [cUL Q.toFinset D]
       _ = 3*p+m+2:=by omega
    have:=cSd (sUv (Q.toFinset∪D∪S.toFinset∪{v}))
    rw [cUv,hN] at this;dsimp [Y];omega
   have hred_Y : dIn G Y x≤ m - 1:=by
    by_contra hc;obtain ⟨M,hMsub,hMcard⟩:=exS (show m≤ dIn G Y x by omega)
    let L:=(A \ PS.toFinset) \ M
    have hLcard : n≤ L.card:=by
     have h1:=cSd (iSL : A∩PS.toFinset⊆A)
     rw [show A \ (A∩PS.toFinset)=A \ PS.toFinset by ext z;simp only [mS,mIn];tauto] at h1
     have h2 : (A∩PS.toFinset).card≤2*p:=by
      have hsub : A∩PS.toFinset⊆PS.toFinset.erase u:=fun z hz =>
       mE.mpr ⟨fun he=>huA (he▸(mIn.mp hz).1),(mIn.mp hz).2⟩
      have hc' :=cLE hsub
      rw [cEr (mTF.mpr (hPS_0▸gM _)),
        tFC (iPCT hSr (by omega)).1,hPS_len] at hc';omega
     have h3:=lSd M (A \ PS.toFinset);dsimp [L];omega
    exact hno.1 (bCp PS (iPCT hSr (by omega)) hPS_len L M hLcard (by omega)
     (fun a ha hp=>(mS.mp (mS.mp ha).1).2 (mTF.mpr hp))
     (fun b hb hp=>by
      have hbY:=(mF.mp (hMsub hb)).1
      have hbS : b∈S:=(iCMR iu b).mp (mOT hp)
      exact (mS.mp hbY).2 (mUL _ (mUR _ (mTF.mpr hbS))))
     (dL.mpr fun a ha hb=>(mS.mp ha).2 hb)
     (fun a ha=>by rw [hPS_0];exact huadj a (mS.mp (mS.mp ha).1).1)
     (fun b hb=>(mF.mp (hMsub hb)).2))
   let T:=Y.filter (Gᶜ.Adj x)
   have hTcard : n+1≤ T.card:=by
    have hsum:=dCN G Y (fun h=>(mS.mp h).2 (mUL _ (mUR _ (mTF.mpr hxS))))
    dsimp [T];rw [dEq];omega
   let Q''' : Finset V:=Q'idx.image fun i=>Q[(i.val+3)%(2*p)]'(by rw [hQlen];exact nLt _ (by omega))
   have hQ'''card : p+1≤ Q'''.card:=by
    rw [cII]
    · exact hQ'_card
    · intro i j hij;have hv:=cFV ((nInj.mp hQ.2.1)
       (a₁:=⟨(i.val+3)%(2*p),by rw [hQlen];exact nLt _ (by omega)⟩) (a₂:=⟨(j.val+3)%(2*p),by rw [hQlen];exact nLt _ (by omega)⟩) hij)
      dsimp at hv;ext
      by_cases hi : i.val+3 < 2*p<;>by_cases hj : j.val+3 < 2*p<;>[rw [nML hi,nML hj] at hv;rw [nML hi,nSM (by omega),nML (by omega)] at hv;rw [nSM (by omega),nML (by omega),nML hj] at hv;rw [nSM (by omega),nML (by omega),nSM (by omega),nML (by omega)] at hv]<;>omega
   have hQ'''Q : Q''' ⊆Q.toFinset:=fun q hq=>by obtain ⟨i,_,rfl⟩:=mI.mp hq;exact mTF.mpr (gM _)
   have hno_blue_QT : ∀ q∈Q''', ∀ t∈T, ¬ Gᶜ.Adj t q:=by
    intro q hq t ht htq
    obtain ⟨i,hi,rfl⟩:=mI.mp hq
    have hiA' : Q[i.val]'(by omega)∈A' :=(mF.mp hi).2
    have htY : t∈Y:=(mF.mp ht).1
    let Qr:=Q.drop ((i.val+3)%Q.length)++Q.take ((i.val+3)%Q.length)
    have hQr : IC Gᶜ Qr:=iCR hQ (i.val+3)
    have hQrl : Qr.length=2*p:=by dsimp [Qr];simp [lAp,lDr,lTk];omega
    let seg:=Qr.take (2*p - 2)
    have hsegl : seg.length=2*p - 2:=by simp [seg,lTk];omega
    have hseg0 : seg[0]'(by omega)=Q[(i.val+3)%(2*p)]'(by rw [hQlen];exact nLt _ (by omega)):=by
     dsimp [seg,Qr];rw [gTk,iCGR _ _ (by omega) (by omega)];congr 1;simp [hQlen]
    have hseglast : seg[2*p - 3]'(by omega)=Q[i.val]'(by omega):=by
     dsimp [seg,Qr];rw [gTk,iCGR _ _ (by omega) (by omega)]
     congr 1;rw [hQlen,show i.val+3+(2*p - 3)=i.val+2*p by omega,nAR,nML i.isLt]
    have hnot_seg : ∀ z,(z=x∨z=t∨z=v)→ z∉seg:=fun z hz hm=>by
     have hQmem : z∈Q.toFinset:=mTF.mpr ((iCMR _ z).mp (mOT hm))
     rcases hz with rfl | rfl | rfl
     · exact (mS.mp (mE.mp hxX).2).2 (mUL _ hQmem)
     · exact (mS.mp htY).2 (mUL _ (mUL _ (mUL _ hQmem)))
     · exact hvQ (mTF.mp hQmem)
    have hxt_ne : x≠t:=fun h=>(mS.mp (h.symm▸htY)).2 (mUL _ (mUR _ (mTF.mpr hxS)))
    have hxv_ne : x≠v:=(mE.mp hxX).1
    have htv_ne : t≠v:=fun h=>(mS.mp htY).2 (mUR _ (by simp [h]))
    let P:=x::t::(seg++[v])
    have hP : IP Gᶜ P:=iPC
     (iPC
      (iPN (iPCT hQr (by omega)) (hnot_seg v (Or.inr (Or.inr rfl)))
       (fun _=>by rw [gLE];simp [hsegl,show 2*p - 2 - 1=2*p - 3 by omega,hseglast];exact aS (hvadj _ hiA')))
      (fun h=>by simp at h;rcases h with h' | he<;>[exact hnot_seg t (Or.inr (Or.inl rfl)) h';exact htv_ne he])
      (fun _=>by rw [hGE,gAL (by omega),hseg0];exact htq))
     (fun h=>by simp at h;rcases h with he | h' | he<;>[exact hxt_ne he;exact hnot_seg x (Or.inl rfl) h';exact hxv_ne he])
     (fun _=>(mF.mp ht).2)
    have hPlen : P.length=2*p+1:=by simp [P,hsegl];omega
    exact hno.2 (bCp P hP hPlen (T.erase t) D
     (by rw [cEr ht];omega) (by omega)
     (fun a ha hp=>by
      have haY:=(mF.mp (mFE ha)).1
      simp [P] at hp;rcases hp with rfl | rfl | hp' | rfl
      · exact (mS.mp haY).2 (mUL _ (mUR _ (mTF.mpr hxS)))
      · exact (mE.mp ha).1 rfl
      · exact (mS.mp haY).2 (mUL _ (mUL _ (mUL _ (mTF.mpr ((iCMR _ a).mp (mOT hp'))))))
      · exact (mS.mp haY).2 (mUR _ (by simp)))
     (fun b hb hp=>by
      simp [P] at hp;rcases hp with rfl | rfl | hp' | rfl
      · exact (mS.mp (mE.mp hxX).2).2 (mUR _ hb)
      · exact (mS.mp htY).2 (mUL _ (mUL _ (mUR _ hb)))
      · exact (mS.mp (hDsub hb)).2 (mTF.mpr ((iCMR _ b).mp (mOT hp')))
      · exact hvD hb)
     (dL.mpr fun a ha hb=>(mS.mp (mF.mp (mFE ha)).1).2
      (mUL _ (mUL _ (mUR _ hb))))
     (fun a ha=>by simpa [P] using (mF.mp (mFE ha)).2)
     (fun b hb=>by
      have : P[2*p]'(by omega)=v:=by
       have he : P[2*p]'(by omega)=P[((2*p - 2)+1)+1]'(by simp [P,hsegl]):=by congr 1;omega
       rw [he];dsimp only [P];rw [gCS,gCS,gAR (by omega)];simp [hsegl]
      rw [this];exact hvadj b (mS.mp (hDsub hb)).1))
   have hdisj_QT : Disjoint Q''' T:=dL.mpr fun a ha hb =>
    (mS.mp (mF.mp hb).1).2
     (mUL _ (mUL _ (mUL _ (hQ'''Q ha))))
   obtain ⟨Cy,hCy,hCyl,hCymem,hCyeven⟩:=iCB (G:=G) (k:=p+1) (by omega) hQ'''card (by omega) hdisj_QT
    (fun q hq t ht=>by
     by_contra hc;exact hno_blue_QT q hq t ht ⟨fun he=>dL.mp hdisj_QT hq (he▸ht),fun h=>hc (aS h)⟩)
   exact (l37 G hm hp hn hN hAcard huA huadj Cy hCy (by omega)
    (fun hm=>by
     rcases hCymem u hm with h1 | h2
     · exact huA (hQA u (mTF.mp (hQ'''Q h1)))
     · exact (mS.mp (mF.mp h2).1).2 (mUL _ (mUR _ (mTF.mpr huS))))
    (fun j hj=>hQA _ (mTF.mp (hQ'''Q (hCyeven j (by omega)))))).elim hno.1 hno.2
private lemma l311 {n m p : ℕ} {V : Type} [Fintype V] (G : sG V)
  (hm : 2≤ m) (hp : 2≤ p) (hn : 2*p+1≤ n)
  (hN : Fintype.card V=2*n+2*m+2*p - 1)
  {u : V} {A : Finset V} (hAcard : n+m+2*p≤ A.card) (huA : u∉A)
  (huadj : ∀ a∈A,G.Adj u a)
  {v : V} {A' : Finset V} (hvA : v∈A) (hA'sub : A' ⊆A) (hA'card : m+2*p≤ A'.card)
  (hvadj : ∀ a∈A',Gᶜ.Adj v a) :
  oL n m p ⊑ G∨oL n m p ⊑ Gᶜ:=by
 have hvA' : v∉A' :=fun h=>Gᶜ.loopless.irrefl v (hvadj v h)
 by_cases hm_big : p+1≤ m
 · obtain ⟨A'',hA''sub,hA''card⟩:=exS (show 3*p+1≤ A'.card by omega)
   rcases rEC p hp (G.induce (A'' : Set V)) (by simpa using hA''card) with ⟨C,hC,hCl⟩ | ⟨C,hC,hCl⟩
   · exact l36 G hm hp hn hN hAcard huA huadj (C.map Subtype.val)
      ⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by simpa using hC.2.2 i (by simpa using hi)⟩
      (by simp [hCl]) (fun q hq=>by obtain ⟨x,_,rfl⟩:=List.mem_map.mp hq;exact hA'sub (hA''sub x.2))
   · let Q:=C.map Subtype.val
     have hQ : IC Gᶜ Q:=⟨by simpa [Q] using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by
      have:=hC.2.2 i (by simpa [Q] using hi);simp [Q,lMp,gMp] at this ⊢
      exact ⟨fun he=>this.1 he,this.2⟩⟩
     have hQA' : ∀ q∈Q,q∈A' :=fun q hq=>by obtain ⟨x,_,rfl⟩:=List.mem_map.mp hq;exact hA''sub x.2
     exact l310 G hm hp hn hN hAcard huA huadj hvA hA'sub hA'card hvadj Q hQ (by simp [Q,hCl])
      (fun q hq=>hA'sub (hQA' q hq)) (fun h=>hvA' (hQA' v h))
      (by
        have heq : A' ∩Q.toFinset=Q.toFinset:=inter_eq_right.mpr (fun q hq=>hQA' q (mTF.mp hq))
        rw [heq,tFC hQ.2.1];simp [Q,hCl];omega)
 · obtain ⟨A'1,hA'1sub,hA'1card⟩:=exS hA'card
   have hDge : p+1 - m≤((A.erase v) \ A'1).card:=by
    have h1:=cSd (fun a ha=>mE.mpr ⟨fun he=>hvA' (hA'1sub (he▸ha)),hA'sub (hA'1sub ha)⟩ : A'1⊆A.erase v)
    rw [cEr hvA,hA'1card] at h1;omega
   obtain ⟨D,hDsub,hDcard⟩:=exS hDge
   let A'' :=D∪A'1
   have hdj : Disjoint D A'1:=dL.mpr fun a h1 h2=>(mS.mp (hDsub h1)).2 h2
   have hA''card : A''.card=3*p+1:=by rw [cUD hdj,hDcard,hA'1card];omega
   have hA''sub : A'' ⊆A:=uSb (fun a ha=>mFE (mS.mp (hDsub ha)).1) (hA'1sub.trans hA'sub)
   have hvA'' : v∉A'' :=fun h=>by
    rcases mU.mp h with h1 | h2
    · exact (mE.mp (mS.mp (hDsub h1)).1).1 rfl
    · exact hvA' (hA'1sub h2)
   rcases rEC p hp (G.induce (A'' : Set V)) (by simpa using hA''card) with ⟨C,hC,hCl⟩ | ⟨C,hC,hCl⟩
   · exact l36 G hm hp hn hN hAcard huA huadj (C.map Subtype.val)
      ⟨by simpa using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by simpa using hC.2.2 i (by simpa using hi)⟩
      (by simp [hCl]) (fun q hq=>by obtain ⟨x,_,rfl⟩:=List.mem_map.mp hq;exact hA''sub x.2)
   · let Q:=C.map Subtype.val
     have hQ : IC Gᶜ Q:=⟨by simpa [Q] using hC.1,hC.2.1.map Subtype.val_injective,fun i hi=>by
      have:=hC.2.2 i (by simpa [Q] using hi);simp [Q,lMp,gMp] at this ⊢
      exact ⟨fun he=>this.1 he,this.2⟩⟩
     have hQA'' : ∀ q∈Q,q∈A'' :=fun q hq=>by obtain ⟨x,_,rfl⟩:=List.mem_map.mp hq;exact x.2
     exact l310 G hm hp hn hN hAcard huA huadj hvA hA'sub hA'card hvadj Q hQ (by simp [Q,hCl])
      (fun q hq=>hA''sub (hQA'' q hq)) (fun h=>hvA'' (hQA'' v h))
      (by
       have hsub : Q.toFinset \ D⊆A' ∩Q.toFinset:=fun q hq=>by
        have ⟨h1,h2⟩:=mS.mp hq
        have hqA'' :=hQA'' q (mTF.mp h1)
        exact mIn.mpr ⟨hA'1sub ((mU.mp hqA'').resolve_left h2),h1⟩
       have hle:=lSd D Q.toFinset
       rw [tFC hQ.2.1] at hle
       have hc:=cLE hsub;rw [show Q.length=2*p by simp [Q,hCl]] at hle;omega)
private lemma cKGp {n m p : ℕ} {V : Type} [Fintype V] (G : sG V)
  (hm : 2≤ m) (hp : 2≤ p) (hn : 2*p+1≤ n)
  (hN : Fintype.card V=2*n+2*m+2*p - 1)
  {u : V} {A : Finset V} (hAcard : n+m+2*p≤ A.card) (huA : u∉A)
  (huadj : ∀ a∈A,G.Adj u a) :
  oL n m p ⊑ G∨oL n m p ⊑ Gᶜ:=by
 by_contra hno;rw [not_or] at hno
 have hredA : ∀ a∈A,n≤ dIn G A a:=fun a ha=>by
  by_contra hc
  have hblue : m+2*p≤ dIn Gᶜ A a:=by
   have:=dCM G A ha;omega
  rcases l311 G hm hp hn hN hAcard huA huadj ha (fSb _ _) (by rw [dEq];exact hblue)
   (fun x hx=>(mF.mp hx).2) with h1 | h2
  · exact hno.1 h1
  · exact hno.2 h2
 obtain ⟨P,hP,hPA,hPne,hPmax⟩:=eLP (G:=G) (cPs.mp (by omega : 0 < A.card))
 have hPL_ge : n+1≤ P.length:=by
  obtain ⟨a0,ha0⟩:=cPs.mp (by omega : 0 < A.card)
  obtain ⟨Q0,hQ0,hQ0A,hQ0l,_⟩:=xPI [a0] (iPS a0)
   (fun x hx=>by simp at hx;subst hx;exact ha0) (by simp) n
   (fun v hv=>by have:=hredA v hv;simp;omega)
  have:=hPmax Q0 hQ0 hQ0A;simp at hQ0l;omega
 have hex_qs : ∃ (qs : List V) (Qs : Fin (p+1)→ List V),
   qs.Nodup∧qs.length=p+1∧(∀ q∈qs,q∈A) ∧
   ∀ (i : Fin (p+1)),IP G (Qs i)∧(Qs i).length=2*p ∧
    (∀ x∈Qs i,x∈A)∧∀ (h1 : 0 < (Qs i).length) (h2 : i.val < qs.length),(Qs i)[0]'h1=qs[i.val]'h2:=by
  by_cases hL3p : 3*p≤ P.length
  · refine ⟨P.take (p+1),fun i=>(P.drop i.val).take (2*p),
    hP.1.sublist (tSb _ _),by simp [lTk];omega,
    fun q hq=>hPA q (mOT hq),
    fun i=>⟨iPTk (iPDr hP _) _,by simp [lTk,lDr];omega,
     fun x hx=>hPA x (mOD (mOT hx)),
     fun _ _=>by simp [gTk,gDr]⟩⟩
  · have hN0 : A.filter (G.Adj (P[0]'(by omega)))⊆P.toFinset:=fun w hw=>by
     simp [mF] at hw;rw [mTF];by_contra hwP
     have hle:=hPmax (w::P) (iPC hP hwP (fun _=>by rw [hGE];exact aS hw.2))
      (fun x hx=>by simp at hx;rcases hx with rfl | hx'<;>[exact hw.1;exact hPA x hx'])
     simp at hle
    have hNL : A.filter (G.Adj (P[P.length - 1]'(by omega)))⊆P.toFinset:=fun w hw=>by
     simp [mF] at hw;rw [mTF];by_contra hwP
     have hle:=hPmax (P++[w]) (iPN hP hwP (fun _=>by rw [gLE];exact hw.2))
      (fun x hx=>by simp [mAp,List.mem_singleton] at hx;rcases hx with h | rfl<;>[exact hPA x h;exact hw.1])
     simp at hle
    have hcnt : ∀ v,A.filter (G.Adj v)⊆P.toFinset →
      dIn G A v≤((univ : Finset (Fin P.length)).filter fun i=>G.Adj v P[i.val]).card:=fun v hs=>by
     have himg : ((univ : Finset (Fin P.length)).filter fun i=>G.Adj v P[i.val]).image (fun i=>P[i.val]) =
       A.filter (G.Adj v):=by
      ext w;simp [mI,mF,mUv,true_and]
      exact ⟨fun ⟨i,ha,he⟩=>he▸⟨hPA _ (gM _),ha⟩,
       fun hw=>by obtain ⟨i,hi,rfl⟩:=gOM (mTF.mp (hs (mF.mpr hw)));exact ⟨⟨i,hi⟩,hw.2,rfl⟩⟩
     rw [← dEq, ← himg];exact cIL
    have hsum_ge : P.length ≤
      ((univ : Finset (Fin P.length)).filter fun i=>G.Adj (P[0]'(by omega)) P[i.val]).card +
      ((univ : Finset (Fin P.length)).filter fun j=>G.Adj (P[P.length - 1]'(by omega)) P[j.val]).card:=by
     have:=hcnt _ hN0;have:=hcnt _ hNL
     have:=hredA _ (hPA _ (gM (l:=P) (n:=0) (by omega)))
     have:=hredA _ (hPA _ (gM (l:=P) (n:=P.length - 1) (by omega)))
     omega
    obtain ⟨Cy,hCy,hCyl,hCym⟩:=pCr hP (by omega) hsum_ge
    refine ⟨Cy.take (p+1),fun i=>(Cy.drop (i.val%Cy.length)++Cy.take (i.val%Cy.length)).take (2*p),
     hCy.2.1.sublist (tSb _ _),by simp [lTk];omega,
     fun q hq=>hPA q ((hCym q).mp (mOT hq)),
     fun i=>by
      have hCr:=iCR hCy i.val
      have hCrl : (Cy.drop (i.val%Cy.length)++Cy.take (i.val%Cy.length)).length=P.length:=by
       simp [lAp,lDr,lTk];omega
      exact ⟨iPCT hCr (by omega),by simp [lTk,hCrl];omega,
       fun x hx=>hPA x ((hCym x).mp ((iCMR i.val x).mp (mOT hx))),
       fun _ _=>by rw [gTk,iCGR _ _ (by omega) (by omega),gTk];congr 1;exact nML (by omega)⟩⟩
 obtain ⟨qs,Qs,hqs_nd,hqs_l,hqs_A,hQs⟩:=hex_qs
 have hred_out : ∀ i : Fin (p+1),dIn G ((univ \ (Qs i).toFinset).erase u) (qs[i.val]'(by omega))≤ m - 1:=by
  intro i;by_contra hc
  let Zi:=(univ \ (Qs i).toFinset).erase u
  obtain ⟨M,hMsub,hMcard⟩:=exS (show m≤ dIn G Zi (qs[i.val]'(by omega)) by dsimp [Zi];omega)
  have ⟨hQi,hQil,hQiA,hQi0⟩:=hQs i
  let Pi:=u::(Qs i).reverse
  have huQi : u∉Qs i:=fun h=>huA (hQiA u h)
  have hPi : IP G Pi:=iPC (iPR hQi) (fun h=>huQi (mRv.mp h))
   (fun _=>by rw [hGE];exact huadj _ (hQiA _ (mRv.mp (gM _))))
  have hPilast : Pi[2*p]'(by simp [Pi,hQil])=qs[i.val]'(by omega):=by
   rw [show Pi[2*p]'(by simp [Pi,hQil])=Pi[(2*p - 1)+1]'(by simp [Pi,hQil];omega) by congr 1;omega]
   dsimp only [Pi];rw [gCS,gRv];simp [hQil,show 2*p - 1 - (2*p - 1)=0 by omega,hQi0 (by omega) (by omega)]
  let L:=(A \ (Qs i).toFinset) \ M
  have hLcard : n≤ L.card:=by
   have h1:=cSd (iSL : A∩(Qs i).toFinset⊆A)
   rw [show A \ (A∩(Qs i).toFinset)=A \ (Qs i).toFinset by ext z;simp only [mS,mIn];tauto] at h1
   have h2 : (A∩(Qs i).toFinset).card≤2*p :=
    (cLE iSR).trans (by rw [tFC hQi.1,hQil])
   have h3:=lSd M (A \ (Qs i).toFinset);dsimp [L];omega
  exact hno.1 (bCp Pi hPi (by simp [Pi,hQil]) L M hLcard (by omega)
   (fun a ha hp=>by
    simp [Pi] at hp;rcases hp with rfl | hp'
    · exact huA (mS.mp (mS.mp ha).1).1
    · exact (mS.mp (mS.mp ha).1).2 (mTF.mpr hp'))
   (fun b hb hp=>by
    have hbZ:=(mF.mp (hMsub hb)).1;simp [Pi] at hp;rcases hp with rfl | hp'
    · exact (mE.mp hbZ).1 rfl
    · exact (mS.mp (mE.mp hbZ).2).2 (mTF.mpr hp'))
   (dL.mpr fun a ha hb=>(mS.mp ha).2 hb)
   (fun a ha=>by simpa [Pi] using huadj a (mS.mp (mS.mp ha).1).1)
   (fun b hb=>by rw [hPilast];exact (mF.mp (hMsub hb)).2))
 let W:=(univ \ qs.toFinset).erase u
 have huqs : u∉qs:=fun h=>huA (hqs_A u h)
 have hWcard : W.card=2*n+2*m+p - 3:=by
  rw [cEr (mS.mpr ⟨mUv u,fun h=>huqs (mTF.mp h)⟩),
    cSd (sUv _),cUv,hN,
    tFC hqs_nd,hqs_l];omega
 have hblueW : ∀ i : Fin (p+1),2*n+m - p - 1≤ dIn Gᶜ W (qs[i.val]'(by omega)):=fun i=>by
  have ⟨hQi,hQil,hQiA,hQi0⟩:=hQs i
  have hredW : dIn G W (qs[i.val]'(by omega))≤ m+2*p - 2:=by
   have hsub : W.filter (G.Adj (qs[i.val]'(by omega))) ⊆
     ((univ \ (Qs i).toFinset).erase u).filter (G.Adj (qs[i.val]'(by omega))) ∪
     ((Qs i).toFinset.erase (qs[i.val]'(by omega))):=fun w hw=>by
    have ⟨hwW,hadj⟩:=mF.mp hw
    by_cases hwQ : w∈Qs i
    · exact mUR _ (mE.mpr ⟨fun he=>G.loopless.irrefl _ (he▸hadj),mTF.mpr hwQ⟩)
    · exact mUL _ (mF.mpr ⟨mE.mpr ⟨(mE.mp hwW).1,mS.mpr ⟨mUv _,fun h=>hwQ (mTF.mp h)⟩⟩,hadj⟩)
   have hc:=(cLE hsub).trans (cUL _ _)
   rw [cEr (mTF.mpr (hQi0 (by omega) (by omega)▸gM _)),tFC hQi.1,hQil] at hc
   have:=hred_out i;rw [dEq,dEq] at hc;omega
  have hsum:=dCN G W (v:=qs[i.val]'(by omega)) (fun h=>(mS.mp (mE.mp h).2).2 (mTF.mpr (gM _)))
  omega
 obtain ⟨Lnk,hLnk,hLnkl,hLnk0,hLnklast,hLnkmem,hLnkcard⟩:=gLk (G:=Gᶜ) (W:=W) qs hqs_nd
  (fun q hq hqW=>(mS.mp (mE.mp hqW).2).2 (mTF.mpr hq))
  (by intro h;simp [h] at hqs_l)
  (fun i hi=>by
   have hc:=cNG Gᶜ W qs[i] qs[i+1]
   have h1:=hblueW ⟨i,by omega⟩;have h2:=hblueW ⟨i+1,by omega⟩;dsimp at h1 h2;omega)
 let M_cand:=(W \ Lnk.toFinset).filter (Gᶜ.Adj (Lnk[Lnk.length - 1]'(by omega)))
 have hMge : m≤ M_cand.card:=by
  have h1:=dDG Gᶜ W (Lnk.toFinset∩W) (Lnk[Lnk.length - 1]'(by omega))
  rw [show W \ (Lnk.toFinset∩W)=W \ Lnk.toFinset by ext z;simp only [mS,mIn];tauto,hLnkcard,hqs_l] at h1
  have h2:=hblueW ⟨p,by omega⟩;dsimp at h2
  have hl : Lnk[Lnk.length - 1]'(by omega)=qs[p]'(by omega):=by rw [hLnklast (by omega)];simp [hqs_l]
  rw [hl] at h1;dsimp [M_cand];rw [dEq,hl];omega
 obtain ⟨M,hMsub,hMcard⟩:=exS hMge
 let U:=(Qs ⟨0,by omega⟩).toFinset∪qs.toFinset∪(Lnk.toFinset∩W)∪M∪{u}
 have hU_le : U.card≤ m+4*p+1:=by
  have ⟨hQ0,hQ0l,_,hQ00⟩:=hQs ⟨0,by omega⟩
  have hq0_in : qs[0]'(by omega)∈(Qs ⟨0,by omega⟩).toFinset:=mTF.mpr (hQ00 (by omega) (by omega)▸gM _)
  have heq : (Qs ⟨0,by omega⟩).toFinset∪qs.toFinset=(Qs ⟨0,by omega⟩).toFinset∪(qs.toFinset.erase (qs[0]'(by omega))):=by
   ext z;simp;by_cases h : z=qs[0]'(by omega)
   · subst h;exact ⟨fun _=>Or.inl (mTF.mp hq0_in),fun _=>Or.inl (mTF.mp hq0_in)⟩
   · simp [h]
  have h1:=cUL ((Qs ⟨0,by omega⟩).toFinset∪qs.toFinset∪(Lnk.toFinset∩W)∪M) {u}
  have h2:=cUL ((Qs ⟨0,by omega⟩).toFinset∪qs.toFinset∪(Lnk.toFinset∩W)) M
  have h3:=cUL ((Qs ⟨0,by omega⟩).toFinset∪qs.toFinset) (Lnk.toFinset∩W)
  have h4:=cUL (Qs ⟨0,by omega⟩).toFinset (qs.toFinset.erase (qs[0]'(by omega)))
  rw [← heq] at h4;rw [cSg] at h1;rw [hMcard] at h2;rw [hLnkcard,hqs_l] at h3;rw [tFC hQ0.1,hQ0l,cEr (mTF.mpr (gM _)),tFC hqs_nd,hqs_l] at h4;change U.card≤ _ at h1;omega
 let VU:=univ \ U
 have hLge : n≤ dIn Gᶜ VU (qs[0]'(by omega)):=by
  have hq0_not : qs[0]'(by omega)∉VU:=fun h=>(mS.mp h).2
   (mUL _ (mUL _ (mUL _ (mUR _ (mTF.mpr (gM _))))))
  have hred_VU : dIn G VU (qs[0]'(by omega))≤ m - 1:=(dMn G (fun z hz =>
   mE.mpr ⟨fun he=>(mS.mp hz).2 (mUR _ (by simp [he])),
    mS.mpr ⟨mUv _,fun h=>(mS.mp hz).2 (mUL _ (mUL _ (mUL _ (mUL _ h))))⟩⟩) _).trans (hred_out ⟨0,by omega⟩)
  have hsum:=dCN G VU hq0_not
  have hVUcard:=cSd (sUv U)
  rw [cUv,hN] at hVUcard;change VU.card=2*n+2*m+2*p - 1 - U.card at hVUcard;omega
 exact hno.2 (bCp Lnk hLnk (by omega) (VU.filter (Gᶜ.Adj (qs[0]'(by omega)))) M (by rw [dEq];exact hLge) (by omega)
  (fun a ha hp=>by
   have haVU:=(mF.mp ha).1
   rcases hLnkmem a hp with h1 | h2
   · exact (mS.mp haVU).2 (mUL _ (mUL _ (mUL _ (mUR _ (mTF.mpr h1)))))
   · exact (mS.mp haVU).2 (mUL _ (mUL _ (mUR _ (mIn.mpr ⟨mTF.mpr hp,h2⟩)))))
  (fun b hb hp=>(mS.mp (mF.mp (hMsub hb)).1).2 (mTF.mpr hp))
  (dL.mpr fun a ha hb=>(mS.mp (mF.mp ha).1).2 (mUL _ (mUR _ hb)))
  (fun a ha=>by rw [hLnk0 (by omega)];exact (mF.mp ha).2)
  (fun b hb=>by have:=(mF.mp (hMsub hb)).2;simpa [show Lnk.length - 1=2*p by omega] using this))
lemma solution_body : OMA.R_ramsey_number_odd_linked_double_stars_R1.H2:=by
 intro n m p hm hmn hp hn G
 have hN : Fintype.card (Fin (2*n+2*m+2*p - 1))=2*n+2*m+2*p - 1:=Fintype.card_fin _
 by_cases hbig : ∃ u : Fin (2*n+2*m+2*p - 1),
   n+m+2*p≤ dIn G univ u ∨
   n+m+2*p≤ dIn Gᶜ univ u
 · obtain ⟨u,hu | hu⟩:=hbig
   · exact cKGp G hm hp hn hN (by rw [dEq];exact hu)
      (fun h=>G.loopless.irrefl u (mF.mp h).2)
      (fun a ha=>(mF.mp ha).2)
   · exact cCS
      (cKGp Gᶜ hm hp hn hN (by rw [dEq];exact hu)
       (fun h=>Gᶜ.loopless.irrefl u (mF.mp h).2)
       (fun a ha=>(mF.mp ha).2))
 · push Not at hbig
   exact cKLp p hp m n (by omega) hn G hN
    (fun u=>⟨by have:=(hbig u).1;omega,by have:=(hbig u).2;omega⟩)
end OMA.P_ramsey_number_odd_linked_double_stars_R1_H2
theorem OMA.solution : OMA.R_ramsey_number_odd_linked_double_stars_R1.H2:=
 OMA.P_ramsey_number_odd_linked_double_stars_R1_H2.solution_body
