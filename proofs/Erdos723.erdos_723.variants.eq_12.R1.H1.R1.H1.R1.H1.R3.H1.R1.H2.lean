import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1
import Mathlib
section
namespace OMA.aO
def H1:Prop:= ∀S:Finset (Finset (Fin 157)),S.card=135->(∀b∈S,b.card=13)->(∀b∈S, ∀c∈S,b≠c-> ∃! x,x∈b/\x∈c)->(∀p:Fin 157,(S.filter (p∈ ·)).card≠12)->(∀A B:Finset (Fin 157),A∪B=Finset.univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)->Disjoint A B->(∀x∈A, ∀y∈B, ∃L∈S,x∈L/\y∈L)->A.Nonempty->B.Nonempty->False)->
  ∃T:Finset (Finset (Fin 157)),S⊆T/\T.card=136/\(∀b∈T,b.card=13)/\ ∀b∈T, ∀c∈T,b≠c-> ∃! x,x∈b/\x∈c
def H2:Prop:= ∀S:Finset (Finset (Fin 157)),S.card=135->(∀b∈S,b.card=13)->(∀b∈S, ∀c∈S,b≠c-> ∃! x,x∈b/\x∈c)->(∀p:Fin 157,(S.filter (p∈ ·)).card≠12)-> ¬(∀A B:Finset (Fin 157),A∪B=Finset.univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)->Disjoint A B->(∀x∈A, ∀y∈B, ∃L∈S,x∈L/\y∈L)->A.Nonempty->B.Nonempty->False)->
  ∃T:Finset (Finset (Fin 157)),S⊆T/\T.card=136/\(∀b∈T,b.card=13)/\ ∀b∈T, ∀c∈T,b≠c-> ∃! x,x∈b/\x∈c
theorem main:H1->H2->OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1.H2:=by
 intro yes no S hc hs hm hn
 by_cases h:(∀A B:Finset (Fin 157),
   A∪B=Finset.univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)->Disjoint A B->(∀x∈A, ∀y∈B, ∃L∈S,x∈L/\y∈L)->A.Nonempty->B.Nonempty->False)
 ·exact yes S hc hs hm hn h
 ·exact no S hc hs hm hn h
end OMA.aO
end
section
open OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1
namespace b8
open Finset
private def a7 (test:ℤ->Bool):ℕ->Bool
 | 0=>test 0
 | i+1=>test (i+1:ℕ)&&a7 test i
private theorem ah {test:ℤ->Bool} {m:ℕ} (h:a7 test m=true)
  (j:ℤ) (lo:0≤j) (hi:j≤ m):test j=true:=by
 induction m with
 | zero=>
  have:j=0:=by omega
  subst j
  exact h
 | succ m ih=>
  rw [a7,Bool.and_eq_true] at h
  by_cases he:j=((m+1:ℕ):ℤ)
  ·exact he.symm▸h.1
  exact ih h.2 (by omega)
abbrev al (d L:ℤ):Prop:=(d=3->L∈({-3,-1,1,3,8,10,12,19,21}:Finset ℤ))/\(d=5-> -7≤L)/\(d=6-> -17≤L)/\(d=7-> -14≤L\/L= -16\/L= -18\/L= -20)
private def aJ (d k b:ℤ):=max (max b (-b)) (max (d-k) (d-k-2*b-18))
private def clip (t:ℤ):=max (-11) (min 11 t)
private def test (d k b:ℤ):Bool:=
 let u:=clip (k-b)
 if (d-k-b)%2 != 0 ||22*aJ d k b+11*k^2+2*u*(b-k)+u^2>22*d
 then true else decide (al d (b+10*k))
set_option maxHeartbeats 4000000 in
private theorem bg:(a7 (fun i=>a7 (fun j=>
   test 3 (i-4) (j-22)&&test 5 (i-4) (j-22)&&
   test 6 (i-4) (j-22)&&test 7 (i-4) (j-22)) 44) 8)=true:=by
 decide+kernel
private theorem e6 (t:ℤ) (x:ℝ) (lo: -11≤x) (hi:x≤11):(clip t:ℝ)^2-2*(clip t:ℝ)*t≤x^2-2*x*t:=by
 unfold clip
 rcases le_total t (-11) with ht|ht
 ·rw [max_eq_left ((min_le_right _ _).trans ht)]
  have h:(t:ℝ)≤ -11:=by exact_mod_cast ht
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr h)]
 rcases le_total 11 t with hu|hu
 ·rw [min_eq_left hu,max_eq_right (by decide:(-11:ℤ)≤11)]
  have h:(11:ℝ)≤t:=by exact_mod_cast hu
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)]
 rw [min_eq_right hu,max_eq_right ht]
 nlinarith [sq_nonneg (x-t)]
theorem d1 (d n k b:ℤ) (a:ℝ)
  (hd:d=3\/d=5\/d=6\/d=7)
  (hk: -4≤k/\k≤4) (hb: -22≤b/\b≤22)
  (par:(d-k-b)%2=0)
  (hn:b≤n/\ -b≤n/\d-k≤n/\d-k-2*b-18≤n)
  (ha: |a| ≤1/2)
  (hs:(n:ℝ)+2*a*b+20*a^2+((k:ℝ)-2*a)^2/2≤d):al d (b+10*k):=by
 have x:=ah bg (k+4) (by omega) (by omega)
 have y:=ah x (b+22) (by omega) (by omega)
 simp only [Int.add_sub_cancel,Bool.and_eq_true] at y
 have t:test d k b=true:=by
  rcases hd with rfl|rfl|rfl|rfl
  ·exact y.1.1.1
  ·exact y.1.1.2
  ·exact y.1.2
  ·exact y.2
 have a1:aJ d k b≤n:=by unfold aJ;omega
 obtain ⟨lo,hi⟩:=abs_le.mp ha
 have e:=e6 (k-b) (22*a) (by linarith) (by linarith)
 rw [Int.cast_sub] at e
 have f:(aJ d k b:ℝ)≤n:=by exact_mod_cast a1
 have h:22*aJ d k b+11*k^2+2*clip (k-b)*(b-k)+clip (k-b)^2≤22*d:=by
  have l:22*(aJ d k b:ℝ)+11*(k:ℝ)^2+2*(clip (k-b):ℝ)*(b-k)+
    (clip (k-b):ℝ)^2≤22*d:=by linarith only [f,hs,e]
  exact_mod_cast l
 unfold test at t
 dsimp only at t
 split at t
 ·rename_i bad
  simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at bad
  omega
 exact of_decide_eq_true t
theorem cN {α:Type*} (T:Finset α) (x:α->ℤ)
  (hx: ∀i∈T,x i∈({-11,-9,-7,-5,0,2,4,11,13}:Finset ℤ))
  (sx: ∑i∈T,x i=4) (sq: ∑i∈T,x i^2=64):False:=by
 have small (i) (hi:i∈T):x i^2≤64:=by
  rw [<-sq]
  exact single_le_sum (f:=fun j=>x j^2) (fun _ _=>sq_nonneg _) hi
 let r (i):=x i^2%4
 have nonneg (i) (_:i∈T):0≤r i:=Int.emod_nonneg _ (by decide)
 have lower:25* ∑i∈T,r i≤64:=by
  rw [<-sq,mul_sum]
  apply sum_le_sum
  intro i hi
  have a1:=hx i hi
  simp only [mem_insert,mem_singleton] at a1
  unfold r
  rcases a1 with h|h|h|h|h|h|h|h|h<;>rw [h]<;>norm_num
 have eq:(∑i∈T,r i)+4* ∑i∈T,x i^2/4=64:=by
  rw [<-sq,mul_sum,<-sum_add_distrib]
  exact sum_congr rfl (fun _ _=>Int.emod_add_mul_ediv _ _)
 have h:(64:ℤ)≤4*4:=by
  rw [<-sq,show (4:ℤ)*4=4*(∑i∈T,x i) by rw [sx],mul_sum]
  apply sum_le_sum
  intro i hi
  have a2:r i≤ ∑j∈T,r j:=single_le_sum nonneg hi
  have zero:r i=0:=by have:=nonneg i hi;omega
  have val:=hx i hi
  simp only [mem_insert,mem_singleton] at val
  have lim:=small i hi
  unfold r at zero
  rcases val with h|h|h|h|h|h|h|h|h<;>rw [h] at zero lim⊢ <;>norm_num at*
 omega
theorem df {α:Type*} (T:Finset α) (L:α->ℤ) (u v:ℤ)
  (triples: ∀i∈T,al 3 (L i))
  (ab:al 7 v)
  (a1:(T.card=47/\u=0/\4*v= -110)\/(T.card=42/\al 5 u/\2*u+4*v= -110)\/(T.card=39/\al 6 u/\3*u+4*v= -110))
  (total:(∑i∈T,L i)+u+v=286)
  (a2:(∑i∈T,L i^2)+u^2+v^2=3124):False:=by
 have hv:=ab.2.2.2 rfl
 obtain ⟨card,hu,hv⟩:T.card=39/\u= -10/\v= -20:=by
  rcases a1 with ⟨_,_,h⟩|⟨_,ax,h⟩|⟨card,ay,h⟩
  ·omega
  ·have:=ax.2.1 rfl;omega
  ·have:=ay.2.2.1 rfl;omega
 subst u v
 apply cN T (fun i=>L i-8)
 ·intro i hi
  have val:=(triples i hi).1 rfl
  simp only [mem_insert,mem_singleton] at val⊢
  omega
 ·rw [sum_sub_distrib,sum_const,card,nsmul_eq_mul]
  norm_num
  omega
 ·have expand (i):(L i-8)^2=L i^2-16*L i+64:=by ring
  simp_rw [expand,sum_add_distrib,sum_sub_distrib,<-mul_sum,sum_const,card,nsmul_eq_mul]
  norm_num at a2⊢
  omega
set_option maxHeartbeats 1000000 in
theorem column {ι:Type*} [Fintype ι] (s z:ι->ℤ) (a p q:ℝ) (d:ℤ)
  (card:Fintype.card ι=20) (sign: ∀i,s i=1\/s i= -1)
  (a1: ∑i,s i=2)
  (hd:d=3\/d=5\/d=6\/d=7)
  (ha: |a| ≤1/2)
  (mass:(∑i,((z i:ℝ)+a*s i))+p+q=d)
  (norm:(∑i,((z i:ℝ)+a*s i)^2)+p^2+q^2=d):
  ∃L:ℤ,al d L/\(∑i,(s i:ℝ)*((z i:ℝ)+a*s i))+10*(p+q)=L:=by
 let n:= ∑i,z i^2
 let b:= ∑i,s i*z i
 let k:=d- ∑i,z i
 have term (i:ι):((z i:ℝ)+a*s i)^2=
   ((z i^2:ℤ):ℝ)+2*a*((s i*z i:ℤ):ℝ)+a^2:=by
  rcases sign i with h|h<;>rw [h]<;>push_cast<;>ring
 simp_rw [term,sum_add_distrib,<-mul_sum,<-Int.cast_sum,sum_const,card_univ,card,nsmul_eq_mul] at norm
 norm_num only [Nat.cast_ofNat] at norm
 change (n:ℝ)+2*a*b+20*a^2+p^2+q^2=d at norm
 rw [sum_add_distrib,<-mul_sum,<-Int.cast_sum,<-Int.cast_sum,a1] at mass
 have a2:(k:ℝ)-2*a=p+q:=by
  unfold k
  push_cast at mass⊢
  linarith
 refine ⟨b+10*k,?_,?_⟩
 ·have lim:(n:ℝ)+2*a*b+20*a^2+((k:ℝ)-2*a)^2/2≤d:=by
   rw [a2]
   nlinarith only [norm,sq_nonneg (p-q)]
  have sq:(b:ℝ)^2≤20*n:=by
   have h:=sum_mul_sq_le_sq_mul_sq univ s z
   have one (i:ι):s i^2=1:=by rcases sign i with e|e<;>rw [e]<;>norm_num
   simp_rw [one,sum_const,card_univ,card,nsmul_eq_mul] at h
   norm_num at h
   exact_mod_cast h
  have dd:(d:ℝ)≤7:=by exact_mod_cast (show d≤7 by omega)
  have lim':((k:ℝ)-2*a)^2≤14:=by
   nlinarith only [dd,lim,sq,sq_nonneg ((b:ℝ)+20*a)]
  have bound:((b:ℝ)+20*a)^2≤140:=by
   nlinarith only [dd,lim,sq,sq_nonneg ((k:ℝ)-2*a)]
  obtain ⟨lo,hi⟩:=abs_le.mp ha
  have hk:(-4:ℤ)≤k/\k≤4:=by
   have aux:(-5:ℝ)<k/\(k:ℝ)<5:=by constructor<;>nlinarith
   have:(-5:ℤ)<k/\k<5:=by exact_mod_cast aux
   omega
  have hb:(-22:ℤ)≤b/\b≤22:=by
   have aux:(-22:ℝ)≤b/\(b:ℝ)≤22:=by constructor<;>nlinarith
   exact_mod_cast aux
  apply d1 d n k b a hd hk hb _ _ ha lim
  ·have eq:d-k-b=2*∑i,if s i=1 then 0 else z i:=by
    unfold k b
    rw [sub_sub_cancel,<-sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rcases sign i with e|e<;>simp [e];ring
   rw [eq]
   omega
  ·unfold n k b
   rw [sub_sub_cancel]
   have count: ∑ _i:ι,(1:ℤ)=20:=by simp [card]
   rw [show (∑i,z i)-2*(∑i,s i*z i)-18=
     ∑i,(z i-2*(s i*z i)+s i-1) by
      rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,<-mul_sum,a1,count];ring,<-sum_neg_distrib]
   refine ⟨sum_le_sum ?_,sum_le_sum ?_,sum_le_sum ?_,sum_le_sum ?_⟩<;>
    intro i _<;>rcases sign i with e|e<;>try rw [e]
   all_goals
    rcases le_or_gt (z i) 0 with h|h
    ·nlinarith
    ·rcases le_or_gt (z i) 1 with h'|h'<;>nlinarith
 ·have e (i:ι):(s i:ℝ)*((z i:ℝ)+a*s i)=((s i*z i:ℤ):ℝ)+a:=by
   rcases sign i with h|h<;>rw [h]<;>push_cast<;>ring
  simp_rw [e,sum_add_distrib,<-Int.cast_sum,sum_const,card_univ,card,nsmul_eq_mul]
  change (b:ℝ)+(20:ℕ)*a+10*(p+q)= _
  rw [Int.cast_add,Int.cast_mul]
  norm_num
  linarith
end b8
namespace o
open Finset
open scoped BigOperators
def H2:Prop:= ∀S:Finset (Finset (Fin 157)),S.card=135->(∀b∈S,b.card=13)->(∀b∈S, ∀c∈S,b≠c-> ∃! x,x∈b/\x∈c)->(∀p:Fin 157,(S.filter (p∈ ·)).card≠12)-> ∃T:Finset (Finset (Fin 157)),S⊆T/\T.card=136/\(∀b∈T,b.card=13)/\ ∀b∈T, ∀c∈T,b≠c-> ∃! x,x∈b/\x∈c
section Incidence
lemma aZ {S:Finset (Finset (Fin 157))}
  (a1: ∀b∈S, ∀c∈S,b≠c-> ∃! x,x∈b/\x∈c)
  {b c:Finset (Fin 157)} (hb:b∈S) (hc:c∈S) (a2:b≠c):
  (b∩c).card=1:=by
 apply Finset.card_eq_one_iff_existsUnique.mpr
 simpa using a1 b hb c hc a2
lemma bJ (S:Finset (Finset (Fin 157)))
  (b1: ∀b∈S,b.card=13)
  (ay: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1) (x:Fin 157):
  ((S.filter (x∈ ·)).biUnion fun L=>L.erase x).card=12*(S.filter (x∈ ·)).card:=by
 classical
 have ax:((S.filter (x∈ ·)):Set (Finset (Fin 157))).PairwiseDisjoint
   fun L=>L.erase x:=by
  intro L hL M hM bn
  have a1:=mem_filter.mp hL
  have a2:=mem_filter.mp hM
  apply disjoint_left.mpr
  intro z ab br
  have h1:=card_eq_one_iff_existsUnique.mp (ay L a1.1 M a2.1 bn)
  exact (mem_erase.mp ab).1 (h1.unique
   (mem_inter.mpr ⟨(mem_erase.mp ab).2,(mem_erase.mp br).2⟩)
   (mem_inter.mpr ⟨a1.2,a2.2⟩))
 rw [card_biUnion ax]
 have b2: ∀L∈S.filter (x∈ ·),(L.erase x).card=12:=fun L hL=>by
  have a1:=mem_filter.mp hL
  rw [card_erase_of_mem a1.2,b1 L a1.1]
 rw [sum_congr rfl b2,sum_const,smul_eq_mul,mul_comm]
lemma ai (S:Finset (Finset (Fin 157)))
  (a2: ∀b∈S,b.card=13)
  (a1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1) (x:Fin 157):
  (S.filter (x∈ ·)).card≤13:=by
 have ab:((S.filter (x∈ ·)).biUnion fun L=>L.erase x)⊆univ.erase x:=by
  intro y hy
  rcases mem_biUnion.mp hy with ⟨L, _,ax⟩
  exact mem_erase.mpr ⟨(mem_erase.mp ax).1,mem_univ _⟩
 have hle:=card_le_card ab
 rw [bJ S a2 a1 x,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hle
 omega
lemma cK (S:Finset (Finset (Fin 157))) (x:Fin 157):univ.filter (fun y:Fin 157=>y≠x/\ ∀L∈S,x∈L->y∉L)=
   univ\insert x ((S.filter (x∈ ·)).biUnion fun L=>L.erase x):=by
 ext y
 simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_insert,mem_biUnion,mem_erase,not_or,not_exists,not_and]
 constructor
 ·rintro ⟨a1,a2⟩
  exact ⟨a1,fun L hL _ ab=>a2 L hL.1 hL.2 ab⟩
 ·rintro ⟨a1,a2⟩
  exact ⟨a1,fun L hL ax ab=>a2 L ⟨hL,ax⟩ a1 ab⟩
lemma aE (S:Finset (Finset (Fin 157)))
  (a2: ∀b∈S,b.card=13)
  (a1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1) (x:Fin 157):
  (univ.filter (fun y:Fin 157=>y≠x/\ ∀L∈S,x∈L->y∉L)).card=
   12*(13-(S.filter (x∈ ·)).card):=by
 rw [cK,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
 have hnot:x∉(S.filter (x∈ ·)).biUnion fun L=>L.erase x:=by simp
 rw [card_insert_of_notMem hnot,bJ S a2 a1 x]
 have hle:=ai S a2 a1 x
 omega
lemma bc (S:Finset (Finset (Fin 157))) (a1: ∀b∈S,b.card=13): ∑x:Fin 157,(S.filter (x∈ ·)).card=13*S.card:=by
 simp_rw [card_filter]
 rw [sum_comm]
 have hL: ∀L∈S,(∑x:Fin 157,if x∈L then 1 else 0)=13:=fun L hL=>by
  rw [<-card_filter,filter_mem_eq_inter,univ_inter,a1 L hL]
 rw [sum_congr rfl hL,sum_const,smul_eq_mul,mul_comm]
lemma bk (S:Finset (Finset (Fin 157)))
  (ab: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1):
  ∑x:Fin 157,(S.filter (x∈ ·)).card*((S.filter (x∈ ·)).card-1)=S.card*(S.card-1):=by
 classical
 have a1: ∀n:ℕ,n*(n-1)=n*n-n:=fun n=>by
  rw [Nat.mul_sub_left_distrib,mul_one]
 have h1: ∀x:Fin 157,
   (S.filter (x∈ ·)).card*((S.filter (x∈ ·)).card-1)= ∑p∈S.offDiag,if x∈p.1/\x∈p.2 then 1 else 0:=by
  intro x
  rw [a1,<-offDiag_card,<-card_filter]
  congr 1
  ext ⟨L,M⟩
  simp only [mem_offDiag,mem_filter]
  tauto
 simp_rw [h1]
 rw [sum_comm]
 have h2: ∀p∈S.offDiag,(∑x:Fin 157,if x∈p.1/\x∈p.2 then 1 else 0)=1:=by
  rintro ⟨L,M⟩ hp
  obtain ⟨hL,hM,ax⟩:=mem_offDiag.mp hp
  have a2:(∑x:Fin 157,if x∈L/\x∈M then 1 else 0)=(L∩M).card:=by
   rw [<-card_filter]
   congr 1;ext x;simp
  rw [a2,ab L hL M hM ax]
 rw [sum_congr rfl h2,sum_const,smul_eq_mul,mul_one,offDiag_card,a1]
lemma au (S:Finset (Finset (Fin 157))) (a2:S.card=135)
  (a1: ∀b∈S,b.card=13)
  (ab: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1):
  ∑x:Fin 157,(13-(S.filter (x∈ ·)).card)=286:=by
 have hsum:=bc S a1
 rw [a2] at hsum
 have hle: ∀x:Fin 157,(S.filter (x∈ ·)).card≤13:=ai S a1 ab
 have ax:(∑x:Fin 157,(13-(S.filter (x∈ ·)).card))+
   ∑x:Fin 157,(S.filter (x∈ ·)).card= ∑ _x:Fin 157,13:=by
  rw [<-sum_add_distrib]
  exact sum_congr rfl fun x _=>Nat.sub_add_cancel (hle x)
 simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ax
 omega
lemma aH (S:Finset (Finset (Fin 157))) (a1:S.card=135)
  (ab: ∀b∈S,b.card=13)
  (a2: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1):
  ∑x:Fin 157,(13-(S.filter (x∈ ·)).card)^2=748:=by
 have h1:(∑x:Fin 157,((S.filter (x∈ ·)).card:ℤ))=13*135:=by
  exact_mod_cast (a1▸bc S ab)
 have h2:(∑x:Fin 157,((S.filter (x∈ ·)).card:ℤ)*
   (((S.filter (x∈ ·)).card:ℤ)-1))=135*134:=by
  have hn:=bk S a2
  rw [a1] at hn
  have hcast: ∀x:Fin 157,(((S.filter (x∈ ·)).card*((S.filter (x∈ ·)).card-1):ℕ):ℤ)=
    ((S.filter (x∈ ·)).card:ℤ)*(((S.filter (x∈ ·)).card:ℤ)-1):=by
   intro x
   cases h:(S.filter (x∈ ·)).card with
   | zero=>simp
   | succ k=>push_cast;ring
  have hz:(∑x:Fin 157,(((S.filter (x∈ ·)).card*((S.filter (x∈ ·)).card-1):ℕ):ℤ))=
    ((135*134:ℕ):ℤ):=by exact_mod_cast hn
  simp_rw [hcast] at hz
  simpa using hz
 have ay:(∑x:Fin 157,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)^2)=748:=by
  have ax: ∀x:Fin 157,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)^2=
    169-25*((S.filter (x∈ ·)).card:ℤ)+((S.filter (x∈ ·)).card:ℤ)*(((S.filter (x∈ ·)).card:ℤ)-1):=by
   intro x
   have hle:=ai S ab a2 x
   rw [Nat.cast_sub hle]
   push_cast
   ring
  simp_rw [ax,sum_add_distrib,sum_sub_distrib,<-mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith
 exact_mod_cast ay
lemma aM (S:Finset (Finset (Fin 157))) (a1:S.card=135)
  (ab: ∀b∈S,b.card=13)
  (a2: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1):
  ∑x:Fin 157,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)*(((13-(S.filter (x∈ ·)).card:ℕ):ℤ)-2)=176:=by
 have h1:(∑x:Fin 157,((13-(S.filter (x∈ ·)).card:ℕ):ℤ))=286:=by
  exact_mod_cast au S a1 ab a2
 have h2:(∑x:Fin 157,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)^2)=748:=by
  exact_mod_cast aH S a1 ab a2
 have ax: ∀x:Fin 157,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)*(((13-(S.filter (x∈ ·)).card:ℕ):ℤ)-2)=
   ((13-(S.filter (x∈ ·)).card:ℕ):ℤ)^2-2*((13-(S.filter (x∈ ·)).card:ℕ):ℤ):=fun _=>by ring
 simp_rw [ax,sum_sub_distrib,<-mul_sum]
 linarith
lemma aR (S:Finset (Finset (Fin 157))) (cr:S.card=135)
  (b2: ∀b∈S,b.card=13)
  (ax: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1) (x:Fin 157):
  ∑y∈univ.filter (fun y:Fin 157=>y≠x/\ ∀L∈S,x∈L->y∉L),(13-(S.filter (y∈ ·)).card)=
   (13-(S.filter (x∈ ·)).card)*(34-(13-(S.filter (x∈ ·)).card)):=by
 classical
 let H:=univ.filter (fun y:Fin 157=>y≠x/\ ∀L∈S,x∈L->y∉L)
 let D:=S.filter (x∈ ·)
 let a1:=S.filter (x∉ ·)
 have cj:a1.card=135-D.card:=by
  have bs:Disjoint D a1:=disjoint_left.mpr fun L h1 h2=>(mem_filter.mp h2).2 (mem_filter.mp h1).2
  have cb:D∪a1=S:=by ext L;simp only [D,a1,mem_union,mem_filter];tauto
  have h:=congrArg Finset.card cb
  rw [card_union_of_disjoint bs,cr] at h
  omega
 have c5: ∑y∈H,(S.filter (y∈ ·)).card=
   (13-D.card)*a1.card:=by
  have h1: ∀y∈H,(S.filter (y∈ ·)).card= ∑L∈a1,if y∈L then 1 else 0:=by
   intro y hy
   rw [<-card_filter]
   congr 1
   ext L
   simp only [mem_filter,a1]
   have dv:=(mem_filter.mp hy).2
   constructor
   ·rintro ⟨a2,bn⟩
    exact ⟨⟨a2,fun b1=>dv.2 L a2 b1 bn⟩,bn⟩
   ·rintro ⟨⟨a2, _⟩,bn⟩
    exact ⟨a2,bn⟩
  rw [sum_congr rfl h1,sum_comm]
  have hL: ∀L∈a1,(∑y∈H,if y∈L then 1 else 0)=13-D.card:=by
   intro L hL
   obtain ⟨a2,b1⟩:=mem_filter.mp hL
   have c3:(∑y∈H,if y∈L then 1 else 0)=(L∩H).card:=by
    rw [<-card_filter];congr 1;ext y;simp [and_comm]
   rw [c3]
   let J:=D.biUnion fun M=>M.erase x
   have bs:(D:Set (Finset (Fin 157))).PairwiseDisjoint fun M=>L∩M.erase x:=by
    intro M hM K hK dr
    have ay:=mem_filter.mp hM
    have c2:=mem_filter.mp hK
    apply disjoint_left.mpr
    intro z ab dx
    have h1:=card_eq_one_iff_existsUnique.mp (ax M ay.1 K c2.1 dr)
    exact (mem_erase.mp (mem_inter.mp ab).2).1 (h1.unique
     (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp ab).2).2,(mem_erase.mp (mem_inter.mp dx).2).2⟩)
     (mem_inter.mpr ⟨ay.2,c2.2⟩))
   have dd:(L∩J).card=D.card:=by
    rw [inter_biUnion,card_biUnion bs]
    have cx: ∀M∈D,(L∩M.erase x).card=1:=fun M hM=>by
     have ay:=mem_filter.mp hM
     have e:L∩M.erase x=L∩M:=by
      ext z;by_cases hz:z=x
      ·subst hz;simp [b1]
      ·simp [hz]
     rw [e]
     exact ax L a2 M ay.1 (fun h=>b1 (h▸ay.2))
    rw [sum_congr rfl cx,sum_const,smul_eq_mul,mul_one]
   have db:L∩H=L\J:=by
    ext z
    simp only [mem_inter,mem_sdiff,H,J,mem_filter,mem_univ,true_and,mem_biUnion,mem_erase,not_exists,not_and]
    constructor
    ·rintro ⟨br,c0,bz⟩
     exact ⟨br,fun M hM _ ab=>bz M (mem_filter.mp hM).1 (mem_filter.mp hM).2 ab⟩
    ·rintro ⟨br,bz⟩
     have c0:z≠x:=fun h=>b1 (h▸br)
     exact ⟨br,c0,fun M dm du ab=>bz M (mem_filter.mpr ⟨dm,du⟩) c0 ab⟩
   rw [db]
   have ca:=card_sdiff_add_card_inter L J
   rw [dd,b2 L a2] at ca
   omega
  rw [sum_congr rfl hL,sum_const,smul_eq_mul,mul_comm]
 have hle: ∀y∈H,(S.filter (y∈ ·)).card≤13:=fun y _=>ai S b2 ax y
 have c1:(∑y∈H,(13-(S.filter (y∈ ·)).card))+
   ∑y∈H,(S.filter (y∈ ·)).card=13*H.card:=by
  rw [<-sum_add_distrib,show (∑y∈H,(13-(S.filter (y∈ ·)).card+(S.filter (y∈ ·)).card))=
   ∑ _y∈H,13 from sum_congr rfl fun y hy=>Nat.sub_add_cancel (hle y hy),sum_const,smul_eq_mul,mul_comm]
 have c6:H.card=12*(13-D.card):=aE S b2 ax x
 have da:D.card≤13:=ai S b2 ax x
 rw [c5,cj,c6] at c1
 have cy:(∑y∈H,(13-(S.filter (y∈ ·)).card))+(13-D.card)*(135-D.card)=
   (13-D.card)*(34-(13-D.card))+(13-D.card)*(135-D.card):=by
  rw [c1]
  zify [da,show D.card≤135 by omega,show 13-D.card≤34 by omega]
  ring
 exact Nat.add_right_cancel cy
lemma aQ (S:Finset (Finset (Fin 157)))
  (a2: ∀b∈S,b.card=13)
  (a1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (ay: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  {x y:Fin 157} (hy:y∈univ.filter (fun y:Fin 157=>y≠x/\ ∀L∈S,x∈L->y∉L)):
  2≤13-(S.filter (y∈ ·)).card:=by
 have hle:=ai S a2 a1 y
 have bs:=ay y
 have bz:(S.filter (y∈ ·)).card≠13:=by
  intro b1
  have h0:=aE S a2 a1 y
  rw [b1] at h0
  simp only [Nat.sub_self,mul_zero,card_eq_zero] at h0
  have ab:x∈univ.filter (fun z:Fin 157=>z≠y/\ ∀L∈S,y∈L->z∉L):=by
   have ax:=(mem_filter.mp hy).2
   exact mem_filter.mpr ⟨mem_univ _,ax.1.symm,fun L b2 br bn=>ax.2 L b2 bn br⟩
  rw [h0] at ab
  exact notMem_empty x ab
 omega
lemma az (S:Finset (Finset (Fin 157))) (ax:S.card=135)
  (a2: ∀b∈S,b.card=13)
  (a1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (ay: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12) (x:Fin 157):
  13-(S.filter (x∈ ·)).card≤10:=by
 let H:=univ.filter (fun y:Fin 157=>y≠x/\ ∀L∈S,x∈L->y∉L)
 have hsum:=aR S ax a2 a1 x
 have ab:2*H.card≤ ∑y∈H,(13-(S.filter (y∈ ·)).card):=by
  calc 2*H.card= ∑ _y∈H,2:=by rw [sum_const,smul_eq_mul,mul_comm]
   _≤ ∑y∈H,(13-(S.filter (y∈ ·)).card):=sum_le_sum fun y hy=>aQ S a2 a1 ay hy
 rw [hsum,aE S a2 a1 x] at ab
 by_contra b1
 push Not at b1
 have h1:13-(S.filter (x∈ ·)).card≤13:=Nat.sub_le _ _
 have h2:13-(S.filter (x∈ ·)).card≤34:=by omega
 zify [h2] at ab
 nlinarith
lemma bl (S:Finset (Finset (Fin 157))) (b2:S.card=135)
  (ab: ∀b∈S,b.card=13)
  (a2: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (bn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12):
  57≤(univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)).card:=by
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 let X:=univ.filter (fun x:Fin 157=>3≤13-(S.filter (x∈ ·)).card)
 have cx:2*(R.card:ℤ)+ ∑x∈X,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)=286:=by
  have b1:(∑x:Fin 157,((13-(S.filter (x∈ ·)).card:ℕ):ℤ))=286:=by
   exact_mod_cast au S b2 ab a2
  rw [<-b1]
  have c3: ∀x:Fin 157,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)=
    (if x∈R then 2 else 0)+(if x∈X then ((13-(S.filter (x∈ ·)).card:ℕ):ℤ) else 0):=by
   intro x
   have hle:=ai S ab a2 x
   have c2:=bn x
   by_cases ax:(S.filter (x∈ ·)).card=11
   ·have ay:x∈R:=mem_filter.mpr ⟨mem_univ _,ax⟩
    have a1:x∉X:=by simp [X,ax]
    simp [ay,a1,ax]
   ·have ay:x∉R:=by simp [R,ax]
    by_cases bs:(S.filter (x∈ ·)).card=13
    ·have a1:x∉X:=by simp [X,bs]
     simp [ay,a1,bs]
    ·have a1:x∈X:=by simp [X];omega
     simp [ay,a1]
  have cj: ∑x:Fin 157,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)=
    2*(R.card:ℤ)+ ∑x∈X,((13-(S.filter (x∈ ·)).card:ℕ):ℤ):=by
   have bz:(∑x:Fin 157,if x∈R then (2:ℤ) else 0)=2*(R.card:ℤ):=by
    rw [<-sum_subset (subset_univ R) (fun x _ hx=>if_neg hx),
     sum_congr rfl (fun x hx=>if_pos hx),sum_const,nsmul_eq_mul];ring
   have c0:(∑x:Fin 157,if x∈X then ((13-(S.filter (x∈ ·)).card:ℕ):ℤ) else 0)=
     ∑x∈X,((13-(S.filter (x∈ ·)).card:ℕ):ℤ):=by
    rw [<-sum_subset (subset_univ X) (fun x _ hx=>if_neg hx)]
    exact sum_congr rfl fun x hx=>if_pos hx
   rw [sum_congr rfl fun x _=>c3 x,sum_add_distrib,bz,c0]
  linarith
 have br: ∑x∈X,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)*
   (((13-(S.filter (x∈ ·)).card:ℕ):ℤ)-2)=176:=by
  have b1:=aM S b2 ab a2
  rw [<-b1,<-sum_subset (subset_univ X)]
  intro x _ a1
  have hle:=ai S ab a2 x
  have c2:=bn x
  simp only [X,mem_filter,mem_univ,true_and,not_le] at a1
  have cb:13-(S.filter (x∈ ·)).card=0\/13-(S.filter (x∈ ·)).card=2:=by omega
  rcases cb with h | h<;>simp [h]
 have cr:0≤ ∑x∈X,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)*
   (((13-(S.filter (x∈ ·)).card:ℕ):ℤ)-3):=by
  apply sum_nonneg
  intro x hx
  have cy:3≤13-(S.filter (x∈ ·)).card:=(mem_filter.mp hx).2
  apply mul_nonneg<;>omega
 have c6: ∑x∈X,((13-(S.filter (x∈ ·)).card:ℕ):ℤ)*(((13-(S.filter (x∈ ·)).card:ℕ):ℤ)-3)=
   176- ∑x∈X,((13-(S.filter (x∈ ·)).card:ℕ):ℤ):=by
  rw [<-br,<-sum_sub_distrib]
  exact sum_congr rfl fun _ _=>by ring
 have ca: ∃x∈X,4≤13-(S.filter (x∈ ·)).card:=by
  by_contra! h
  have c5: ∀x∈X,13-(S.filter (x∈ ·)).card=3:=by
   intro x hx
   have hl:3≤13-(S.filter (x∈ ·)).card:=(mem_filter.mp hx).2
   have:=h x hx
   omega
  have he:(∑ _x∈X,(3:ℤ))=176:=by
   rw [<-br]
   apply sum_congr rfl
   intro x hx
   rw [c5 x hx]
   norm_num
  rw [sum_const,nsmul_eq_mul] at he
  omega
 obtain ⟨p,hp,c1⟩:=ca
 have a9:(4:ℤ)≤176- ∑x∈X,((13-(S.filter (x∈ ·)).card:ℕ):ℤ):=by
  rw [<-c6]
  refine le_trans ?_ (single_le_sum ?_ hp)
  ·have ha:(4:ℤ)≤((13-(S.filter (p∈ ·)).card:ℕ):ℤ):=by exact_mod_cast c1
   nlinarith
  ·intro x hx
   have hl:3≤13-(S.filter (x∈ ·)).card:=(mem_filter.mp hx).2
   apply mul_nonneg<;>omega
 change 57≤R.card
 omega
lemma aS (S:Finset (Finset (Fin 157))) (ay:S.card=135)
  (a2: ∀b∈S,b.card=13)
  (a1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (bn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  {r:Fin 157} (hr:(S.filter (r∈ ·)).card=11):
  8≤(univ.filter (fun s:Fin 157=>(S.filter (s∈ ·)).card=11/\s≠r/\
   ∀L∈S,r∈L->s∉L)).card:=by
 let H:=univ.filter (fun y:Fin 157=>y≠r/\ ∀L∈S,r∈L->y∉L)
 let HR:=H.filter (fun y=>(S.filter (y∈ ·)).card=11)
 let HX:=H.filter (fun y=>(S.filter (y∈ ·)).card≠11)
 have hsum:=aR S ay a2 a1 r
 have ab:=aE S a2 a1 r
 rw [hr] at hsum ab
 change ∑y∈H,(13-(S.filter (y∈ ·)).card)=(13-11)*(34-(13-11)) at hsum
 change H.card=12*(13-11) at ab
 have br: ∀y∈HX,3≤13-(S.filter (y∈ ·)).card:=by
  intro y hy
  have h1:=aQ S a2 a1 bn (mem_filter.mp hy).1
  have h2:(S.filter (y∈ ·)).card≠11:=(mem_filter.mp hy).2
  have h3:=ai S a2 a1 y
  omega
 have c1: ∑y∈H,(13-(S.filter (y∈ ·)).card)=(∑y∈HR,(13-(S.filter (y∈ ·)).card))+ ∑y∈HX,(13-(S.filter (y∈ ·)).card):=
  (sum_filter_add_sum_filter_not H (fun y=>(S.filter (y∈ ·)).card=11) _).symm
 have bs: ∑y∈HR,(13-(S.filter (y∈ ·)).card)=2*HR.card:=by
  have h2: ∀y∈HR,13-(S.filter (y∈ ·)).card=2:=fun y hy=>by
   have:=(mem_filter.mp hy).2;omega
  rw [sum_congr rfl h2,sum_const,smul_eq_mul,mul_comm]
 have bz:3*HX.card≤ ∑y∈HX,(13-(S.filter (y∈ ·)).card):=by
  calc 3*HX.card= ∑ _y∈HX,3:=by rw [sum_const,smul_eq_mul,mul_comm]
   _≤ _:=sum_le_sum br
 have c0:HR.card+HX.card=H.card:=by
  have b1:Disjoint HR HX:=disjoint_left.mpr fun y h1 h2=>(mem_filter.mp h2).2 (mem_filter.mp h1).2
  have ax:HR∪HX=H:=by ext y;simp only [HR,HX,mem_union,mem_filter];tauto
  rw [<-card_union_of_disjoint b1,ax]
 have b2:HR=univ.filter (fun s:Fin 157=>(S.filter (s∈ ·)).card=11/\s≠r/\
   ∀L∈S,r∈L->s∉L):=by
  ext s;simp only [HR,H,mem_filter,mem_univ,true_and];tauto
 rw [<-b2]
 omega
end Incidence
section EuclideanFrame
lemma b4 (S:Finset (Finset (Fin 157))) (c1:S.card=135)
  (ay: ∀b∈S,b.card=13)
  (b2: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1):
  ∃(V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
   (u:Fin 157->EuclideanSpace ℝ (Fin 157))
   (v0:EuclideanSpace ℝ (Fin 157)),Module.finrank ℝ V=22/\(∀x,u x∈V)/\v0∈V/\(∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))/\
   (∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)/\(∀L∈S, ∑x∈L,u x=v0)/\(∑x:Fin 157,u x=(13:ℝ)•v0)/\(∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))/\inner ℝ v0 v0=22/\
   (∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0):=by
 classical
 let A:EuclideanSpace ℝ (Fin 157)→ₗ[ℝ] ({L:Finset (Fin 157)//L∈S}->ℝ):=
  {toFun:=fun w L=> ∑p∈L.1,w.ofLp p
   map_add':=fun x y=>by ext L;simp [sum_add_distrib]
   map_smul':=fun c x=>by ext L;simp [mul_sum]}
 let V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)):=LinearMap.ker A
 let r:Fin 157->ℝ:=fun p=>((S.filter (p∈ ·)).card:ℝ)
 let delta:Fin 157->ℝ:=fun p=>((13-(S.filter (p∈ ·)).card:ℕ):ℝ)
 have bz: ∀p,delta p=13-r p:=fun p=>by
  simp only [delta,r]
  rw [Nat.cast_sub (ai S ay b2 p)]
  norm_num
 have eV: ∀L∈S, ∑p∈L,r p=147:=by
  intro L hL
  have f8: ∑p∈L,(S.filter (p∈ ·)).card=147:=by
   have h1: ∀p∈L,(S.filter (p∈ ·)).card= ∑M∈S,if p∈M then 1 else 0:=fun p _=>by
    rw [card_filter]
   rw [sum_congr rfl h1,sum_comm]
   have hM: ∀M∈S,(∑p∈L,if p∈M then 1 else 0)=if M=L then 13 else 1:=by
    intro M hM
    have cb:(∑p∈L,if p∈M then 1 else 0)=(L∩M).card:=by
     rw [<-card_filter];rfl
    rw [cb]
    by_cases b1:M=L
    ·subst b1;simp [ay M hM]
    ·simp [b1,b2 L hL M hM (Ne.symm b1)]
   rw [sum_congr rfl hM]
   have br: ∑M∈S,(if M=L then (13:ℕ) else 1)=12+S.card:=by
    have h1: ∀M∈S,(if M=L then (13:ℕ) else 1)=(if M=L then 12 else 0)+1:=
     fun M _=>by split_ifs<;>rfl
    rw [sum_congr rfl h1,sum_add_distrib,sum_ite_eq',if_pos hL,sum_const,smul_eq_mul,mul_one]
   rw [br,c1]
  have hcast:((∑p∈L,(S.filter (p∈ ·)).card:ℕ):ℝ)=147:=by exact_mod_cast f8
  simpa [r] using hcast
 have c5: ∀L∈S, ∑p∈L,r p=147:=eV
 have f3:Function.Surjective A:=by
  intro b
  let sB:ℝ:= ∑L:{L//L∈S},b L
  let w:EuclideanSpace ℝ (Fin 157):=
   WithLp.toLp 2 (fun p:Fin 157=>
    (1/12:ℝ)*(∑L:{L//L∈S},if p∈L.1 then b L else 0)-(1/1764:ℝ)*sB*r p)
  refine ⟨w, ?_⟩
  ext ⟨L,hL⟩
  change ∑p∈L,((1/12:ℝ)*(∑M:{M//M∈S},if p∈M.1 then b M else 0)-(1/1764:ℝ)*sB*r p)=b ⟨L,hL⟩
  rw [sum_sub_distrib,<-mul_sum,<-mul_sum,c5 L hL]
  have dy: ∑p∈L, ∑M:{M//M∈S},(if p∈M.1 then b M else 0)=
    ∑M:{M//M∈S},(if M.1=L then 13*b M else b M):=by
   rw [sum_comm]
   apply sum_congr rfl
   intro M _
   have cb:(∑p∈L,if p∈M.1 then b M else 0)=((L∩M.1).card:ℝ)*b M:=by
    rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul];rfl
   rw [cb]
   by_cases b1:M.1=L
   ·simp [b1,ay L hL]
   ·simp [b1,b2 L hL M.1 M.2 (Ne.symm b1)]
  rw [dy]
  have br: ∑M:{M//M∈S},(if M.1=L then 13*b M else b M)=
    12*b ⟨L,hL⟩+sB:=by
   have h1: ∀M:{M//M∈S},(if M.1=L then 13*b M else b M)=
     (if M=⟨L,hL⟩ then 12*b M else 0)+b M:=by
    intro M
    by_cases h:M=⟨L,hL⟩
    ·subst h;simp;ring
    ·have ax:M.1≠L:=fun h1=>h (Subtype.ext h1)
     simp [h,ax]
   simp_rw [h1,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
   rfl
  rw [br]
  ring
 have eX:Module.finrank ℝ V=22:=by
  have fK:=LinearMap.finrank_range_add_finrank_ker A
  have f9:LinearMap.range A= ⊤ :=LinearMap.range_eq_top.mpr f3
  have fJ:Module.finrank ℝ (LinearMap.range A)=135:=by
   rw [f9,finrank_top,Module.finrank_pi,Fintype.card_coe,c1]
  have fH:Module.finrank ℝ (EuclideanSpace ℝ (Fin 157))=157:=by
   rw [finrank_euclideanSpace_fin]
  have fI:Module.finrank ℝ (LinearMap.ker A)=Module.finrank ℝ V:=rfl
  omega
 let y0:EuclideanSpace ℝ (Fin 157):=WithLp.toLp 2 (fun p=>1-(13/147:ℝ)*r p)
 have fp:y0∈V:=by
  change A y0=0
  ext ⟨L,hL⟩
  change ∑p∈L,(1-(13/147:ℝ)*r p)=0
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,ay L hL,<-mul_sum,c5 L hL]
  norm_num
 have eO: ∑p:Fin 157,r p=13*135:=by
  have h:=bc S ay;rw [c1] at h
  have hcast:((∑p:Fin 157,(S.filter (p∈ ·)).card:ℕ):ℝ)=((13*135:ℕ):ℝ):=by
   exact_mod_cast h
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at hcast
  exact hcast
 have f0: ∑p:Fin 157,r p^2=135*147:=by
  have h2:=bk S b2;rw [c1] at h2
  have fD:(∑p:Fin 157,r p)=13*135:=eO
  have fE: ∑p:Fin 157,r p*(r p-1)=135*134:=by
   have hcast: ∀p:Fin 157,(((S.filter (p∈ ·)).card*((S.filter (p∈ ·)).card-1):ℕ):ℝ)=
     r p*(r p-1):=by
    intro p;simp only [r]
    cases h:(S.filter (p∈ ·)).card with
    | zero=>simp
    | succ k=>push_cast;ring
   have eG:(∑p:Fin 157,(((S.filter (p∈ ·)).card*((S.filter (p∈ ·)).card-1):ℕ):ℝ))=
     ((135*134:ℕ):ℝ):=by exact_mod_cast h2
   simp_rw [hcast] at eG
   push_cast at eG
   linarith [eG]
  have eH: ∑p:Fin 157,r p^2= ∑p:Fin 157,(r p*(r p-1)+r p):=
   sum_congr rfl fun _ _=>by ring
  rw [eH,sum_add_distrib,fE,fD];norm_num
 have c0: ∀v w:EuclideanSpace ℝ (Fin 157),
   inner ℝ v w= ∑p:Fin 157,v.ofLp p*w.ofLp p:=fun v w=>by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun p _=>by simp [mul_comm]
 have fc:inner ℝ y0 y0=38808/21609:=by
  rw [c0]
  have bs: ∀p:Fin 157,y0.ofLp p*y0.ofLp p=
    1-(26/147:ℝ)*r p+(169/21609:ℝ)*r p^2:=fun p=>by
   simp only [y0];ring
  simp_rw [bs,sum_add_distrib,sum_sub_distrib,<-mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eO,f0]
  norm_num
 let Pi:EuclideanSpace ℝ (Fin 157)->EuclideanSpace ℝ (Fin 157):=fun w=>
  WithLp.toLp 2 (fun p:Fin 157=>
   w.ofLp p-(1/12:ℝ)*(∑L∈S,if p∈L then (∑q∈L,w.ofLp q) else 0)+(1/1764:ℝ)*(∑q:Fin 157,r q*w.ofLp q)*r p)
 have eQ: ∀w,Pi w∈V:=by
  intro w
  change A (Pi w)=0
  ext ⟨L,hL⟩
  change ∑p∈L,(w.ofLp p-(1/12:ℝ)*(∑M∈S,if p∈M then (∑q∈M,w.ofLp q) else 0)+(1/1764:ℝ)*(∑q:Fin 157,r q*w.ofLp q)*r p)=0
  rw [sum_add_distrib,sum_sub_distrib,<-mul_sum,<-mul_sum,c5 L hL]
  have f4: ∑q:Fin 157,r q*w.ofLp q= ∑M∈S, ∑q∈M,w.ofLp q:=by
   have h1: ∀q:Fin 157,r q*w.ofLp q= ∑M∈S,if q∈M then w.ofLp q else 0:=by
    intro q
    simp only [r,card_filter,Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun M _=>by split_ifs<;>simp
   simp_rw [h1]
   rw [sum_comm]
   exact sum_congr rfl fun M _=>by rw [<-sum_filter,filter_mem_eq_inter,univ_inter]
  have dy: ∑p∈L, ∑M∈S,(if p∈M then (∑q∈M,w.ofLp q) else 0)=
    12*(∑q∈L,w.ofLp q)+ ∑M∈S, ∑q∈M,w.ofLp q:=by
   rw [sum_comm]
   have hM: ∀M∈S,(∑p∈L,if p∈M then (∑q∈M,w.ofLp q) else 0)=
     (if M=L then 12*(∑q∈M,w.ofLp q) else 0)+ ∑q∈M,w.ofLp q:=by
    intro M hM
    have cb:(∑p∈L,if p∈M then (∑q∈M,w.ofLp q) else 0)=
      ((L∩M).card:ℝ)*(∑q∈M,w.ofLp q):=by
     rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul];rfl
    rw [cb]
    by_cases b1:M=L
    ·subst b1;rw [inter_self,ay M hM];simp;ring
    ·rw [b2 L hL M hM (Ne.symm b1)];simp [b1]
   rw [sum_congr rfl hM,sum_add_distrib,sum_ite_eq',if_pos hL]
  rw [dy,f4]
  ring
 have c6: ∀w∈V,Pi w=w:=by
  intro w hw
  have da: ∀L∈S, ∑q∈L,w.ofLp q=0:=fun L hL=>by
   have h0:=congrFun hw ⟨L,hL⟩
   simpa [A] using h0
  have fC: ∑q:Fin 157,r q*w.ofLp q=0:=by
   have h1: ∀q:Fin 157,r q*w.ofLp q= ∑M∈S,if q∈M then w.ofLp q else 0:=by
    intro q
    simp only [r,card_filter,Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun M _=>by split_ifs<;>simp
   simp_rw [h1]
   rw [sum_comm]
   exact sum_eq_zero fun M hM=>by
    rw [<-sum_filter,filter_mem_eq_inter,univ_inter];exact da M hM
  ext p
  change w.ofLp p-(1/12:ℝ)*(∑L∈S,if p∈L then (∑q∈L,w.ofLp q) else 0)+(1/1764:ℝ)*(∑q:Fin 157,r q*w.ofLp q)*r p=w.ofLp p
  have h0: ∑L∈S,(if p∈L then (∑q∈L,w.ofLp q) else 0)=0:=
   sum_eq_zero fun L hL=>by rw [da L hL];simp
  rw [h0,fC];ring
 have c3: ∀v w,inner ℝ (Pi v) w=inner ℝ v (Pi w):=by
  intro v w
  rw [c0,c0]
  have eN: ∀a b:EuclideanSpace ℝ (Fin 157), ∑p:Fin 157,(∑L∈S,if p∈L then (∑q∈L,a.ofLp q) else 0)*b.ofLp p=
    ∑L∈S,(∑q∈L,a.ofLp q)*(∑p∈L,b.ofLp p):=by
   intro a b
   have h0: ∀p:Fin 157,(∑L∈S,if p∈L then (∑q∈L,a.ofLp q) else 0)*b.ofLp p=
     ∑L∈S,(if p∈L then (∑q∈L,a.ofLp q) else 0)*b.ofLp p:=fun p=>sum_mul _ _ _
   simp_rw [h0]
   rw [sum_comm]
   apply sum_congr rfl
   intro L _
   have h1: ∀p:Fin 157,(if p∈L then (∑q∈L,a.ofLp q) else 0)*b.ofLp p=
     if p∈L then (∑q∈L,a.ofLp q)*b.ofLp p else 0:=fun p=>by split_ifs<;>ring
   calc ∑p:Fin 157,(if p∈L then (∑q∈L,a.ofLp q) else 0)*b.ofLp p
     = ∑p∈L,(∑q∈L,a.ofLp q)*b.ofLp p:=by
         simp_rw [h1,<-sum_filter,filter_mem_eq_inter,univ_inter]
    _=(∑q∈L,a.ofLp q)* ∑p∈L,b.ofLp p:=(mul_sum _ _ _).symm
  have fv: ∑p:Fin 157,(Pi v).ofLp p*w.ofLp p=(∑p:Fin 157,v.ofLp p*w.ofLp p)-(1/12:ℝ)*(∑L∈S,(∑q∈L,v.ofLp q)*(∑p∈L,w.ofLp p))+
    (1/1764:ℝ)*(∑q:Fin 157,r q*v.ofLp q)*(∑p:Fin 157,r p*w.ofLp p):=by
   have bs: ∀p:Fin 157,(Pi v).ofLp p*w.ofLp p=v.ofLp p*w.ofLp p-(1/12:ℝ)*((∑L∈S,if p∈L then (∑q∈L,v.ofLp q) else 0)*w.ofLp p)+
     (1/1764:ℝ)*(∑q:Fin 157,r q*v.ofLp q)*(r p*w.ofLp p):=fun p=>by
    simp only [Pi];ring
   simp_rw [bs,sum_add_distrib,sum_sub_distrib,<-mul_sum,eN]
  have fx: ∑p:Fin 157,v.ofLp p*(Pi w).ofLp p=(∑p:Fin 157,v.ofLp p*w.ofLp p)-(1/12:ℝ)*(∑L∈S,(∑q∈L,w.ofLp q)*(∑p∈L,v.ofLp p))+
    (1/1764:ℝ)*(∑q:Fin 157,r q*w.ofLp q)*(∑p:Fin 157,r p*v.ofLp p):=by
   have bs: ∀p:Fin 157,v.ofLp p*(Pi w).ofLp p=v.ofLp p*w.ofLp p-(1/12:ℝ)*((∑L∈S,if p∈L then (∑q∈L,w.ofLp q) else 0)*v.ofLp p)+
     (1/1764:ℝ)*(∑q:Fin 157,r q*w.ofLp q)*(r p*v.ofLp p):=fun p=>by
    simp only [Pi];ring
   simp_rw [bs,sum_add_distrib,sum_sub_distrib,<-mul_sum,eN]
  rw [fv,fx]
  have fi: ∑L∈S,(∑q∈L,v.ofLp q)*(∑p∈L,w.ofLp p)= ∑L∈S,(∑q∈L,w.ofLp q)*(∑p∈L,v.ofLp p):=
   sum_congr rfl fun _ _=>mul_comm _ _
  rw [fi]
  ring
 let ab:ℝ:=147/Real.sqrt 38808
 let a2:EuclideanSpace ℝ (Fin 157):=ab•y0
 have ca:a2∈V:=V.smul_mem ab fp
 have cy:inner ℝ a2 a2=1:=by
  rw [inner_smul_left,inner_smul_right,fc]
  simp only [ab,conj_trivial]
  have eE:Real.sqrt 38808^2=38808:=Real.sq_sqrt (by norm_num)
  have ax:Real.sqrt 38808≠0:=by positivity
  field_simp
  nlinarith [eE]
 let v0:EuclideanSpace ℝ (Fin 157):=Real.sqrt 22•a2
 have fo:v0∈V:=V.smul_mem _ ca
 have dx:inner ℝ v0 v0=22:=by
  rw [inner_smul_left,inner_smul_right,cy]
  simp only [conj_trivial,mul_one]
  exact Real.mul_self_sqrt (by norm_num)
 let a1:EuclideanSpace ℝ (Fin 157)->EuclideanSpace ℝ (Fin 157):=
  fun w=>Pi w-inner ℝ a2 w•a2
 have eM: ∀w,a1 w∈V:=fun w=>V.sub_mem (eQ w) (V.smul_mem _ ca)
 have c2: ∀w,inner ℝ (a1 w) a2=0:=fun w=>by
  simp only [a1,inner_sub_left,inner_smul_left,conj_trivial,cy,mul_one]
  rw [c3,c6 a2 ca,real_inner_comm]
  ring
 let eb:Fin 157->EuclideanSpace ℝ (Fin 157):=fun x=>
  WithLp.toLp 2 (fun p=>if p=x then (1:ℝ) else 0)
 have du: ∀w x,inner ℝ w (eb x)=w.ofLp x:=fun w x=>by
  rw [c0]
  simp [eb]
 let u:Fin 157->EuclideanSpace ℝ (Fin 157):=fun x=>
  Real.sqrt 12•a1 (eb x)+(delta x/Real.sqrt 22)•a2
 have fy: ∀x,u x∈V:=fun x=>
  V.add_mem (V.smul_mem _ (eM _)) (V.smul_mem _ ca)
 have eP: ∀x y:Fin 157,
   inner ℝ (u x) (u y)=(if x=y then (12:ℝ) else 0)+1-((S.filter (fun L=>x∈L/\y∈L)).card:ℝ):=by
  intro x y
  have eS:inner ℝ (a1 (eb x)) a2=0:=c2 (eb x)
  have fB:inner ℝ a2 (a1 (eb y))=0:=by
   rw [real_inner_comm];exact c2 (eb y)
  have br:inner ℝ (u x) (u y)=
    12*inner ℝ (a1 (eb x)) (a1 (eb y))+(delta x*delta y)/22:=by
   simp only [u,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,conj_trivial,eS,fB,cy,mul_zero,add_zero,zero_add,mul_one]
   have eD:Real.sqrt 12*Real.sqrt 12=12:=Real.mul_self_sqrt (by norm_num)
   have cj:Real.sqrt 22*Real.sqrt 22=22:=Real.mul_self_sqrt (by norm_num)
   have fG:Real.sqrt 22≠0:=by positivity
   calc Real.sqrt 12*(Real.sqrt 12*inner ℝ (a1 (eb x)) (a1 (eb y)))+delta y/Real.sqrt 22*(delta x/Real.sqrt 22)
     =(Real.sqrt 12*Real.sqrt 12)*inner ℝ (a1 (eb x)) (a1 (eb y))+(delta x*delta y)/(Real.sqrt 22*Real.sqrt 22):=by ring
    _=12*inner ℝ (a1 (eb x)) (a1 (eb y))+(delta x*delta y)/22:=by
         rw [eD,cj]
  have f1:inner ℝ (a1 (eb x)) (a1 (eb y))=
    inner ℝ (Pi (eb x)) (eb y)-inner ℝ a2 (eb x)*inner ℝ a2 (eb y):=by
   have h1:inner ℝ (a1 (eb x)) (a1 (eb y))=
     inner ℝ (a1 (eb x)) (Pi (eb y)):=by
    simp only [a1,inner_sub_right,inner_smul_right,eS,mul_zero,sub_zero]
   rw [h1]
   simp only [a1,inner_sub_left,inner_smul_left,conj_trivial]
   have ha:inner ℝ (Pi (eb x)) (Pi (eb y))=inner ℝ (Pi (eb x)) (eb y):=by
    rw [c3 (eb x) (Pi (eb y)),c6 (Pi (eb y)) (eQ _),<-c3]
   have hb:inner ℝ a2 (Pi (eb y))=inner ℝ a2 (eb y):=by
    rw [real_inner_comm,c3,c6 a2 ca,real_inner_comm]
   rw [ha,hb]
  have f6:inner ℝ (Pi (eb x)) (eb y)=(if x=y then (1:ℝ) else 0)-
    (1/12:ℝ)*((S.filter (fun L=>x∈L/\y∈L)).card:ℝ)+
    (1/1764:ℝ)*r x*r y:=by
   rw [du]
   change (eb x).ofLp y-(1/12:ℝ)*(∑L∈S,if y∈L then (∑q∈L,(eb x).ofLp q) else 0)+(1/1764:ℝ)*(∑q:Fin 157,r q*(eb x).ofLp q)*r y= _
   have fj:(eb x).ofLp y=if x=y then 1 else 0:=by simp [eb,eq_comm]
   have f5: ∑q:Fin 157,r q*(eb x).ofLp q=r x:=by simp [eb]
   have fa: ∑L∈S,(if y∈L then (∑q∈L,(eb x).ofLp q) else 0)=
     ((S.filter (fun L=>x∈L/\y∈L)).card:ℝ):=by
    have bn: ∀L∈S,(if y∈L then (∑q∈L,(eb x).ofLp q) else 0)=
      if x∈L/\y∈L then (1:ℝ) else 0:=by
     intro L _
     by_cases cr:x∈L<;>by_cases cx:y∈L<;>simp [eb,cr,cx]
    rw [sum_congr rfl bn,card_filter,Nat.cast_sum]
    exact sum_congr rfl fun _ _=>by split_ifs<;>simp
   rw [fj,f5,fa]
  have eL: ∀z,inner ℝ a2 (eb z)=ab*(1-(13/147:ℝ)*r z):=fun z=>by
   rw [du];rfl
  have f7:ab*ab=21609/38808:=by
   simp only [ab]
   have eE:Real.sqrt 38808*Real.sqrt 38808=38808:=Real.mul_self_sqrt (by norm_num)
   have ax:Real.sqrt 38808≠0:=by positivity
   field_simp
   nlinarith [eE]
  rw [br,f1,f6,eL x,eL y,bz x,bz y]
  have fl:ab*(1-13/147*r x)*(ab*(1-13/147*r y))=
    (ab*ab)*((1-13/147*r x)*(1-13/147*r y)):=by ring
  rw [fl,f7]
  split_ifs<;>ring
 have dm: ∀x,inner ℝ (u x) (u x)=delta x:=fun x=>by
  rw [eP x x,if_pos rfl,bz x]
  have fk:S.filter (fun L=>x∈L/\x∈L)=S.filter (x∈ ·):=by
   ext L;simp
  rw [fk];simp only [r];ring
 have dr: ∀x y,x≠y->inner ℝ (u x) (u y)=
   if (∀L∈S,x∈L->y∉L) then 1 else 0:=by
  intro x y dd
  rw [eP x y,if_neg dd]
  by_cases db: ∀L∈S,x∈L->y∉L
  ·have ft:S.filter (fun L=>x∈L/\y∈L)= ∅ :=by
    ext L;simp only [mem_filter,notMem_empty,iff_false,not_and]
    exact fun eF cr cx=>db L eF cr cx
   rw [ft,if_pos db];norm_num
  ·push Not at db
   obtain ⟨L0,es,ew,eC⟩:=db
   have fm:S.filter (fun L=>x∈L/\y∈L)={L0}:=by
    ext L
    simp only [mem_filter,mem_singleton]
    constructor
    ·rintro ⟨eF,cr,cx⟩
     by_contra ax
     have h1:=card_eq_one_iff_existsUnique.mp (b2 L eF L0 es ax)
     exact dd (h1.unique (mem_inter.mpr ⟨cr,ew⟩) (mem_inter.mpr ⟨cx,eC⟩))
    ·rintro rfl;exact ⟨es,ew,eC⟩
   rw [fm,card_singleton,if_neg (by push Not;exact ⟨L0,es,ew,eC⟩)]
   norm_num
 have ep: ∀x,inner ℝ v0 (u x)=delta x:=fun x=>by
  simp only [v0,u,inner_add_right,inner_smul_left,inner_smul_right,conj_trivial]
  rw [real_inner_comm (a1 (eb x)) a2,c2,cy]
  have ax:Real.sqrt 22≠0:=by positivity
  field_simp
  ring
 have f2: ∀L∈S, ∑x∈L,u x=v0:=by
  intro L hL
  have dv:inner ℝ ((∑x∈L,u x)-v0) ((∑x∈L,u x)-v0)=0:=by
   rw [inner_sub_left,inner_sub_right,inner_sub_right,dx]
   have h1:inner ℝ (∑x∈L,u x) v0=22:=by
    rw [sum_inner]
    have bn: ∀x∈L,inner ℝ (u x) v0=13-r x:=fun x _=>by
     rw [real_inner_comm,ep,bz]
    rw [sum_congr rfl bn,sum_sub_distrib,sum_const,nsmul_eq_mul,ay L hL,c5 L hL]
    norm_num
   have h2:inner ℝ v0 (∑x∈L,u x)=22:=by rw [real_inner_comm];exact h1
   have h3:inner ℝ (∑x∈L,u x) (∑x∈L,u x)=22:=by
    rw [sum_inner]
    have bn: ∀x∈L,inner ℝ (u x) (∑y∈L,u y)=13-r x:=by
     intro x hx
     rw [inner_sum]
     have dd: ∀y∈L,inner ℝ (u x) (u y)=if y=x then delta x else 0:=by
      intro y hy
      by_cases h:y=x
      ·subst h;rw [if_pos rfl,dm]
      ·rw [if_neg h,dr x y (Ne.symm h),if_neg]
       push Not;exact ⟨L,hL,hx,hy⟩
     rw [sum_congr rfl dd,sum_ite_eq' L x,if_pos hx,bz]
    rw [sum_congr rfl bn,sum_sub_distrib,sum_const,nsmul_eq_mul,ay L hL,c5 L hL]
    norm_num
   linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp dv)
 have eY: ∑x:Fin 157,u x=(13:ℝ)•v0:=by
  have dv:inner ℝ ((∑x:Fin 157,u x)-(13:ℝ)•v0)
    ((∑x:Fin 157,u x)-(13:ℝ)•v0)=0:=by
   have eK: ∑x:Fin 157,delta x=286:=by
    have h:=au S c1 ay b2
    have hc:((∑x:Fin 157,(13-(S.filter (x∈ ·)).card):ℕ):ℝ)=((286:ℕ):ℝ):=by
     exact_mod_cast h
    simp only [Nat.cast_sum,Nat.cast_ofNat] at hc
    exact hc
   have h1:inner ℝ (∑x:Fin 157,u x) v0=286:=by
    rw [sum_inner]
    have ht: ∀x:Fin 157,inner ℝ (u x) v0=delta x:=fun x=>by
     rw [real_inner_comm];exact ep x
    rw [sum_congr rfl fun x _=>ht x,eK]
   have h2:inner ℝ v0 (∑x:Fin 157,u x)=286:=by rw [real_inner_comm];exact h1
   have h3:inner ℝ (∑x:Fin 157,u x) (∑y:Fin 157,u y)=3718:=by
    rw [sum_inner]
    have hx: ∀x:Fin 157,inner ℝ (u x) (∑y:Fin 157,u y)=13*delta x:=by
     intro x
     rw [inner_sum]
     have br: ∑y:Fin 157,inner ℝ (u x) (u y)=inner ℝ (u x) (u x)+ ∑y∈univ.erase x,inner ℝ (u x) (u y):=
      (add_sum_erase univ (fun y=>inner ℝ (u x) (u y)) (mem_univ x)).symm
     rw [br,dm]
     have fw: ∑y∈univ.erase x,inner ℝ (u x) (u y)=
       ((univ.filter (fun y:Fin 157=>y≠x/\ ∀L∈S,x∈L->y∉L)).card:ℝ):=by
      have fA: ∀y∈univ.erase x,inner ℝ (u x) (u y)=
        if (∀L∈S,x∈L->y∉L) then 1 else 0:=fun y hy=>
       dr x y (Ne.symm (mem_erase.mp hy).1)
      have fu:(univ.erase x).filter (fun y=> ∀L∈S,x∈L->y∉L)=
        univ.filter (fun y:Fin 157=>y≠x/\ ∀L∈S,x∈L->y∉L):=by
       ext y;simp [mem_erase]
      rw [sum_congr rfl fA,sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one,fu]
     rw [fw,aE S ay b2 x]
     simp only [delta,Nat.cast_mul,Nat.cast_ofNat]
     ring
    rw [sum_congr rfl fun x _=>hx x,<-mul_sum,eK]
    norm_num
   have fe:inner ℝ (∑x:Fin 157,u x) ((13:ℝ)•v0)=13*286:=by
    rw [inner_smul_right,h1]
   have ff:inner ℝ ((13:ℝ)•v0) (∑x:Fin 157,u x)=13*286:=by
    rw [inner_smul_left,conj_trivial,h2]
   have fh:inner ℝ ((13:ℝ)•v0) ((13:ℝ)•v0)=169*22:=by
    rw [inner_smul_left,inner_smul_right,conj_trivial,dx];norm_num
   rw [inner_sub_left,inner_sub_right,inner_sub_right,h3,fe,ff,fh]
   norm_num
  exact sub_eq_zero.mp (inner_self_eq_zero.mp dv)
 have fb: ∀w∈V, ∀w'∈V,
   ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0:=by
  intro w hw w' eI
  have eU: ∀z∈V, ∀x:Fin 157,
    inner ℝ z (u x)=Real.sqrt 12*(a1 z).ofLp x+(inner ℝ z v0/22)*delta x:=by
   intro z hz x
   have h1:inner ℝ z (a1 (eb x))=(a1 z).ofLp x:=by
    rw [<-du (a1 z) x]
    simp only [a1,inner_sub_right,inner_sub_left,inner_smul_right,inner_smul_left,conj_trivial]
    rw [c3 z (eb x),real_inner_comm a2 z]
    ring
   have h2:inner ℝ z a2=inner ℝ z v0/Real.sqrt 22:=by
    simp only [v0,inner_smul_right]
    have ax:Real.sqrt 22≠0:=by positivity
    field_simp
   simp only [u,inner_add_right,inner_smul_right,h1,h2]
   have cj:Real.sqrt 22^2=22:=Real.sq_sqrt (by norm_num)
   have ax:Real.sqrt 22≠0:=by positivity
   field_simp
   rw [cj];ring
  have eJ: ∀z∈V, ∑x:Fin 157,(a1 z).ofLp x*delta x=0:=by
   intro z hz
   have fF:a1 z∈V:=eM z
   have da: ∀L∈S, ∑q∈L,(a1 z).ofLp q=0:=fun L hL=>by
    have h0:=congrFun fF ⟨L,hL⟩;simpa [A] using h0
   have eT: ∑x:Fin 157,(a1 z).ofLp x*r x=0:=by
    have h1: ∀x:Fin 157,(a1 z).ofLp x*r x=
      ∑L∈S,if x∈L then (a1 z).ofLp x else 0:=by
     intro x
     simp only [r,card_filter,Nat.cast_sum,mul_sum]
     exact sum_congr rfl fun L _=>by split_ifs<;>simp
    simp_rw [h1];rw [sum_comm]
    exact sum_eq_zero fun L hL=>by
     rw [<-sum_filter,filter_mem_eq_inter,univ_inter];exact da L hL
   have eR:inner ℝ (a1 z) y0=0:=by
    have h:=c2 z
    simp only [a2,inner_smul_right] at h
    have ax:ab≠0:=by simp only [ab];positivity
    exact (mul_eq_zero.mp h).resolve_left ax
   have fq: ∑x:Fin 157,(a1 z).ofLp x=0:=by
    rw [c0] at eR
    have bs: ∀x:Fin 157,(a1 z).ofLp x*y0.ofLp x=
      (a1 z).ofLp x-(13/147:ℝ)*((a1 z).ofLp x*r x):=fun x=>by
     simp only [y0];ring
    simp_rw [bs,sum_sub_distrib,<-mul_sum,eT] at eR
    linarith
   have bn: ∀x:Fin 157,(a1 z).ofLp x*delta x=
     13*(a1 z).ofLp x-(a1 z).ofLp x*r x:=fun x=>by
    rw [bz x];ring
   simp_rw [bn,sum_sub_distrib,<-mul_sum,fq,eT]
   norm_num
  have eZ: ∑x:Fin 157,delta x*delta x=748:=by
   have h:=aH S c1 ay b2
   have hz:((∑x:Fin 157,(13-(S.filter (x∈ ·)).card)^2:ℕ):ℝ)=((748:ℕ):ℝ):=by
    exact_mod_cast h
   simp only [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] at hz
   have eH: ∀x:Fin 157,delta x*delta x=delta x^2:=fun x=>(sq (delta x)).symm
   simp_rw [eH]
   exact hz
  have eW:inner ℝ (a1 w) (a1 w')=
    inner ℝ w w'-inner ℝ w v0*inner ℝ w' v0/22:=by
   have h1:inner ℝ (a1 w) (a1 w')=inner ℝ (a1 w) (Pi w'):=by
    simp only [a1,inner_sub_right,inner_smul_right,c2 w,mul_zero,sub_zero]
   rw [h1,c6 w' eI]
   simp only [a1,inner_sub_left,inner_smul_left,conj_trivial,c6 w hw]
   have h2: ∀z,inner ℝ a2 z=inner ℝ z v0/Real.sqrt 22:=fun z=>by
    rw [real_inner_comm]
    simp only [v0,inner_smul_right]
    have ax:Real.sqrt 22≠0:=by positivity
    field_simp
   rw [h2 w,h2 w']
   have cj:Real.sqrt 22^2=22:=Real.sq_sqrt (by norm_num)
   have ax:Real.sqrt 22≠0:=by positivity
   field_simp
   rw [cj];ring
  have bn: ∀x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*((a1 w).ofLp x*(a1 w').ofLp x)+(Real.sqrt 12*(inner ℝ w' v0/22))*((a1 w).ofLp x*delta x)+(Real.sqrt 12*(inner ℝ w v0/22))*((a1 w').ofLp x*delta x)+
    ((inner ℝ w v0*inner ℝ w' v0)/484)*(delta x*delta x):=by
   intro x
   rw [eU w hw x,eU w' eI x]
   have eD:Real.sqrt 12^2=12:=Real.sq_sqrt (by norm_num)
   calc (Real.sqrt 12*(a1 w).ofLp x+inner ℝ w v0/22*delta x)*(Real.sqrt 12*(a1 w').ofLp x+inner ℝ w' v0/22*delta x)
     =Real.sqrt 12^2*((a1 w).ofLp x*(a1 w').ofLp x)+(Real.sqrt 12*(inner ℝ w' v0/22))*((a1 w).ofLp x*delta x)+(Real.sqrt 12*(inner ℝ w v0/22))*((a1 w').ofLp x*delta x)+((inner ℝ w v0*inner ℝ w' v0)/484)*(delta x*delta x):=by ring
    _= _:=by rw [eD]
  simp_rw [bn,sum_add_distrib,<-mul_sum,eJ w hw,eJ w' eI,eZ]
  rw [<-c0 (a1 w) (a1 w'),eW]
  ring
 exact ⟨V,u,v0,eX,fy,fo,dm,dr,f2,eY,ep,dx,fb⟩
lemma aP (S:Finset (Finset (Fin 157)))
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (b2: ∀L∈S, ∑x∈L,u x=v0)
  (ay: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (bn: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (w:EuclideanSpace ℝ (Fin 157)) (ax:w∈V)
  (b1:inner ℝ w w=1) (a1:inner ℝ w v0=1)
  (br: ∀x:Fin 157, ∃k:ℤ,inner ℝ w (u x)=(k:ℝ)):
  ∃N:Finset (Fin 157),N.card=13/\ ∀L∈S,(N∩L).card=1:=by
 classical
 have a2: ∑x:Fin 157,inner ℝ w (u x)=13:=by
  rw [<-inner_sum,ay,inner_smul_right,a1];norm_num
 have bs: ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w (u x)=13:=by
  rw [bn w ax w ax,b1,a1];norm_num
 have hzero: ∑x:Fin 157,inner ℝ w (u x)*(inner ℝ w (u x)-1)=0:=by
  have h: ∀x:Fin 157,inner ℝ w (u x)*(inner ℝ w (u x)-1)=
    inner ℝ w (u x)*inner ℝ w (u x)-inner ℝ w (u x):=fun _=>by ring
  simp_rw [h,sum_sub_distrib,bs,a2];norm_num
 have c2: ∀x∈(univ:Finset (Fin 157)),0≤ inner ℝ w (u x)*(inner ℝ w (u x)-1):=by
  intro x _
  obtain ⟨k,hk⟩:=br x
  rw [hk]
  have c1:(0:ℤ)≤k*(k-1):=by
   rcases le_or_gt k 0 with h | h
   ·nlinarith
   ·nlinarith
  exact_mod_cast c1
 have bz: ∀x:Fin 157,inner ℝ w (u x)=0\/inner ℝ w (u x)=1:=by
  intro x
  have hx:=(sum_eq_zero_iff_of_nonneg c2).mp hzero x (mem_univ x)
  rcases mul_eq_zero.mp hx with h | h
  ·exact Or.inl h
  ·exact Or.inr (by linarith)
 let N:Finset (Fin 157):=univ.filter (fun x=>inner ℝ w (u x)=1)
 have ab: ∀x:Fin 157,inner ℝ w (u x)=if x∈N then 1 else 0:=by
  intro x
  rcases bz x with h | h
  ·have:x∉N:=by simp [N,h]
   simp [this,h]
  ·have:x∈N:=by simp [N,h]
   simp [this,h]
 refine ⟨N, ?_, ?_⟩
 ·have hN:(N.card:ℝ)=13:=by
   rw [<-a2]
   simp_rw [ab,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hN
 ·intro L hL
  have c0:((N∩L).card:ℝ)=1:=by
   have h1: ∑x∈L,inner ℝ w (u x)=1:=by
    rw [<-inner_sum,b2 L hL,a1]
   rw [<-h1]
   simp_rw [ab,<-sum_filter]
   have heq:L.filter (· ∈N)=N∩L:=by ext x;simp [and_comm]
   rw [heq,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast c0
end EuclideanFrame
def ch:Prop:= ∀(S:Finset (Finset (Fin 157))),S.card=135->(∀b∈S,b.card=13)->(∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)->(∀p:Fin 157,(S.filter (p∈ ·)).card≠12)-> ∀(V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
   (u:Fin 157->EuclideanSpace ℝ (Fin 157))
   (v0:EuclideanSpace ℝ (Fin 157)),(Module.finrank ℝ V=22/\(∀x,u x∈V)/\v0∈V/\(∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))/\
   (∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)/\(∀L∈S, ∑x∈L,u x=v0)/\(∑x:Fin 157,u x=(13:ℝ)•v0)/\(∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))/\inner ℝ v0 v0=22/\
   (∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0))->
   ∃w∈V,inner ℝ w w=1/\inner ℝ w v0=1/\ ∀x:Fin 157, ∃k:ℤ,inner ℝ w (u x)=(k:ℝ)
theorem en (direction:ch):H2:=by
 classical
 intro S hc hs hm hn
 have meet: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1:=
  fun _ hb _ hd h=>aZ hm hb hd h
 obtain ⟨V,u,v,F⟩:=b4 S hc hs meet
 obtain ⟨w,hw,h1,h2,hi⟩:=direction S hc hs meet hn V u v F
 obtain ⟨_,_,_,_,_,lines,total,_,_,ax⟩:=F
 obtain ⟨N,size,cross⟩:=aP S V u v lines total ax w hw h1 h2 hi
 have ab:N∉S:=by
  intro mem
  have ay:=cross N mem
  rw [inter_self,size] at ay
  omega
 refine ⟨insert N S,subset_insert _ _, ?_, ?_, ?_⟩
 ·rw [card_insert_of_notMem ab,hc]
 ·intro b hb
  rcases mem_insert.mp hb with rfl | hb
  ·exact size
  ·exact hs b hb
 ·intro b hb c hd h
  rcases mem_insert.mp hb with rfl | a1<;>rcases mem_insert.mp hd with rfl | a2
  ·exact absurd rfl h
  ·simpa using card_eq_one_iff_existsUnique.mp (cross c a2)
  ·have eq:=cross b a1
   rw [inter_comm] at eq
   simpa using card_eq_one_iff_existsUnique.mp eq
  ·exact hm b a1 c a2 h
end o
namespace ak
def mass (a b c d e f g i:ℕ):=3*a+4*b+5*c+6*d+7*e+8*f+9*g+10*i
def count (a b c d e f g i:ℕ):=a+b+c+d+e+f+g+i
def det (n q:ℕ):=n*(176+2*q)-q*q
def den (n q:ℕ):=169*(176+2*q)+1156*n-(884*q+det n q)
private def a7 (test:ℕ->Bool):ℕ->Bool
 | 0=>test 0
 | k+1=>test (k+1)&&a7 test k
private theorem ah {test:ℕ->Bool} {k:ℕ} (h:a7 test k=true)
  (j:ℕ) (hj:j≤k):test j=true:=by
 induction k with
 | zero=>
  have:j=0:=by omega
  subst j
  exact h
 | succ k ih=>
  rw [a7,Bool.and_eq_true] at h
  by_cases he:j=k+1
  ·exact he.symm▸h.1
  exact ih h.2 (by omega)
private def test (a b c d e f g i:ℕ):Bool:=
 let q:=mass a b c d e f g i
 let n:=count a b c d e f g i
 let R:=(286-q)/2
 let D:=det n q
 let T:=den n q
 if 2*R+q != 286 ||(i != 0&&R<120) ||(g != 0&&R<99) ||
   (f != 0&&R<80) ||(e != 0&&R<63) then true
 else decide (q*q≤n*(176+2*q)/\0<T/\57≤R/\153*(12*D)≤376*T/\(R<62->R=57/\a=56/\b=1/\c+d+e+f+g+i=0)/\(22*T≤21*(12*D)->14≤a)/\(30*T≤21*(12*D)->23≤a)/\(46*T≤21*(12*D)->39≤a)/\(2*T≤12*D->32≤a/\c+d+e+f+g+i≤3)/\
  (11*T≤5*(12*D)->b+f+g+i=0/\e=1/\((a=47/\c=0/\d=0)\/(a=42/\c=1/\d=0)\/(a=39/\c=0/\d=1))))
private def check:Bool:=a7 (fun i=>let u:=176-80*i
  a7 (fun g=>let v:=u-63*g
   a7 (fun f=>let w:=v-48*f
    a7 (fun e=>let x:=w-35*e
     a7 (fun d=>let y:=x-24*d
      a7 (fun c=>let z:=y-15*c
       a7 (fun b=>let t:=z-8*b
        t%3 != 0 ||test (t/3) b c d e f g i) (z/8))
      (y/15))
     (x/24))
    (w/35))
   (v/48))
  (u/63))
 (176/80)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem bg:check=true:=by decide+kernel
set_option maxHeartbeats 2000000 in
theorem aw {a b c d e f g i R:ℕ}
  (a0:3*a+8*b+15*c+24*d+35*e+48*f+63*g+80*i=176)
  (total:2*R+mass a b c d e f g i=286)
  (a2:e≠0->63≤R) (ab:f≠0->80≤R)
  (ax:g≠0->99≤R) (a1:i≠0->120≤R):
  let q:=mass a b c d e f g i
  let n:=count a b c d e f g i
  let D:=det n q
  let T:=den n q
  q*q≤n*(176+2*q)/\0<T/\57≤R/\153*(12*D)≤376*T/\(R<62->R=57/\a=56/\b=1/\c+d+e+f+g+i=0)/\(22*T≤21*(12*D)->14≤a)/\(30*T≤21*(12*D)->23≤a)/\(46*T≤21*(12*D)->39≤a)/\(2*T≤12*D->32≤a/\c+d+e+f+g+i≤3)/\
  (11*T≤5*(12*D)->b+f+g+i=0/\e=1/\((a=47/\c=0/\d=0)\/(a=42/\c=1/\d=0)\/(a=39/\c=0/\d=1))):=by
 have hi:=ah bg i (by omega)
 have hg:=ah hi g (by omega)
 have hf:=ah hg f (by omega)
 have he:=ah hf e (by omega)
 have hd:=ah he d (by omega)
 have hc:=ah hd c (by omega)
 have hb:=ah hc b (by omega)
 have last:176-80*i-63*g-48*f-35*e-24*d-15*c-8*b=3*a:=by omega
 dsimp only at hb
 rw [last] at hb
 have h3:3*a%3=0:=by omega
 have ha:3*a/3=a:=by omega
 rw [h3,ha] at hb
 have ht:test a b c d e f g i=true:=hb
 unfold test at ht
 dsimp only at ht
 have hr:(286-mass a b c d e f g i)/2=R:=by omega
 rw [hr] at ht
 split at ht
 ·rename_i bad
  simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at bad
  omega
 exact of_decide_eq_true ht
end ak
namespace o
open Finset
lemma bd (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (hn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12) (x:Fin 157):
  let d:=fun y:Fin 157=>13-(S.filter (y∈ ·)).card
  (∑y,if d y≤2 then 0 else d y)+6*(12*d x)≤286+2*(d x*(34-d x)):=by
 intro d
 let H:=univ.filter (fun y:Fin 157=>y≠x/\ ∀L∈S,x∈L->y∉L)
 have he: ∀y:Fin 157,(if d y≤2 then 0 else d y)+(if y∈H then 6 else 0)
   ≤d y+(if y∈H then 2*d y else 0):=by
  intro y
  by_cases hy:y∈H
  ·have h:2≤d y:=aQ S hs hm hn hy
   rw [if_pos hy,if_pos hy]
   split<;>omega
  ·rw [if_neg hy,if_neg hy]
   split<;>omega
 have h:=sum_le_sum (s:=univ) fun y _=>he y
 have hu:univ.filter (fun y=>y∈H)=H:=by ext;simp
 have size:H.card=12*d x:=aE S hs hm x
 have mass: ∑y∈H,d y=d x*(34-d x):=aR S hc hs hm x
 have total: ∑y,d y=286:=au S hc hs hm
 rw [sum_add_distrib,sum_add_distrib,<-sum_filter,<-sum_filter,hu,sum_const,smul_eq_mul,size,total,<-mul_sum,mass] at h
 omega
open ak
def O (d:Fin 157->ℕ) (j:ℕ):=(univ.filter (fun x=>d x=j)).card
set_option maxHeartbeats 1000000 in
lemma ac (d:Fin 157->ℕ) (a1: ∀x,d x≤10/\d x≠1)
  (f:ℕ->ℕ) (hz:f 0=0):
  ∑x,f (d x)=f 2*O d 2+f 3*O d 3+f 4*O d 4+f 5*O d 5+f 6*O d 6+f 7*O d 7+f 8*O d 8+f 9*O d 9+f 10*O d 10:=by
 have e (j:ℕ):f j*O d j= ∑x,if d x=j then f j else 0:=by
  rw [<-sum_filter,sum_const,smul_eq_mul,mul_comm]
  rfl
 simp_rw [e,<-sum_add_distrib]
 apply sum_congr rfl
 intro x _
 obtain ⟨le,ne⟩:=a1 x
 interval_cases d x<;>(first | contradiction | norm_num [hz])
set_option maxHeartbeats 2000000 in
theorem bj
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (hn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12):
  let d:=fun y:Fin 157=>13-(S.filter (y∈ ·)).card
  let X:=univ.filter (fun x=>3≤d x)
  let q:= ∑x∈X,d x
  let n:=X.card
  let D:=det n q
  let T:=den n q
  (∑x∈X,d x^2)=176+2*q/\q*q≤n*(176+2*q)/\0<T/\153*(12*D)≤376*T/\(2*T≤12*D->32≤O d 3/\O d 5+O d 6+O d 7+O d 8+O d 9+O d 10≤3):=by
 intro d X q n D T
 have a1 (x):d x≤10/\d x≠1:=by
  refine ⟨az S hc hs hm hn x, ?_⟩
  have:=hn x
  unfold d
  omega
 let a:=O d
 have total:2*a 2+mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10)=286:=by
  have h: ∑x,d x=286:=au S hc hs hm
  have t:=ac d a1 (fun i=>i) rfl
  unfold mass a
  omega
 have eqn:n=count (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10):=by
  have t:=ac d a1 (fun i=>if 3≤ i then 1 else 0) rfl
  rw [<-sum_filter,sum_const,smul_eq_mul,mul_one] at t
  norm_num [count,n,X,a] at t⊢
  exact t
 have a2:q=mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10):=by
  have t:=ac d a1 (fun i=>if 3≤ i then i else 0) rfl
  rw [<-sum_filter] at t
  norm_num [mass,q,X,a] at t⊢
  exact t
 have a0:3*a 3+8*a 4+15*a 5+24*a 6+35*a 7+48*a 8+63*a 9+80*a 10=176:=by
  have h: ∑x,d x^2=748:=aH S hc hs hm
  have t:=ac d a1 (fun i=>i^2) rfl
  change ∑x,d x^2= _ at t
  norm_num at t
  unfold mass at total
  unfold a at total⊢
  omega
 have ss:(∑x∈X,d x^2)=176+2*q:=by
  have t:=ac d a1 (fun i=>if 3≤ i then i^2 else 0) rfl
  rw [<-sum_filter] at t
  rw [a2]
  norm_num [X,mass,a] at a0 t⊢
  omega
 have ge (k:ℕ) (hk:a k≠0):q+6*(12*k)≤286+2*(k*(34-k)):=by
  obtain ⟨x,hx⟩:=card_pos.mp (Nat.pos_of_ne_zero hk:0<(univ.filter (fun x=>d x=k)).card)
  have h:=bd S hc hs hm hn x
  change (∑y,if d y≤2 then 0 else d y)+6*(12*d x)≤286+2*(d x*(34-d x)) at h
  have he (y):(if d y≤2 then 0 else d y)=if 3≤d y then d y else 0:=by split<;>split<;>omega
  simp_rw [he] at h
  rw [<-sum_filter,(mem_filter.mp hx).2] at h
  exact h
 have h:=aw a0 total
 rw [<-a2] at total
 have r:=h (fun p=>by have:=ge 7 p;norm_num at this;omega)
  (fun p=>by have:=ge 8 p;norm_num at this;omega)
  (fun p=>by have:=ge 9 p;norm_num at this;omega)
  (fun p=>by have:=ge 10 p;norm_num at this;omega)
 unfold T D
 rw [eqn,a2]
 exact ⟨by rw [<-a2];exact ss,r.1,r.2.1,r.2.2.2.1,r.2.2.2.2.2.2.2.2.1⟩
end o
namespace ak
open Finset
theorem projection (X:Finset (Fin 157)) (d:Fin 157->ℕ) (z:Fin 157->ℝ)
  (h:ℝ) (hh:0≤h)
  (ss: ∑x∈X,(d x)^2=176+2*(∑x∈X,d x))
  (sz: ∑x∈X,z x=13*h)
  (ab: ∑x∈X,(d x:ℝ)*z x=34*h)
  (ax: ∑x∈X,(z x)^2=12*h+h^2)
  (hp:0<den X.card (∑x∈X,d x))
  (hd:(∑x∈X,d x)*(∑x∈X,d x)≤X.card*(176+2*(∑x∈X,d x))):
  h*(den X.card (∑x∈X,d x):ℝ)≤12*(det X.card (∑x∈X,d x):ℝ):=by
 let q:= ∑x∈X,d x
 let n:=X.card
 let D:=(det n q:ℝ)
 let T:=(den n q:ℝ)
 let t:ℝ:=176+2*q
 have ts: ∑x∈X,(d x:ℝ)^2=t:=by
  unfold t q
  exact_mod_cast ss
 have qs: ∑x∈X,(d x:ℝ)=(q:ℝ):=by simp [q]
 have a2:D=(n:ℝ)*t-q*q:=by
  unfold D det t
  rw [Nat.cast_sub (show q*q≤n*(176+2*q) from hd)]
  push_cast
  ring
 have a1:T=169*t+1156*n-(884*q+D):=by
  have pos:0<169*(176+2*q)+1156*n-(884*q+det n q):=hp
  have le:884*q+det n q≤169*(176+2*q)+1156*n:=by omega
  unfold T den t D
  rw [Nat.cast_sub le]
  push_cast
  ring
 let a:ℝ:=13*t-34*q
 let b:ℝ:=34*n-13*q
 let w (x:Fin 157):=a+b*d x
 have dot: ∑x∈X,w x*z x=(T+D)*h:=by
  have expand (x:Fin 157):w x*z x=a*z x+b*((d x:ℝ)*z x):=by unfold w;ring
  simp_rw [expand]
  rw [sum_add_distrib,<-mul_sum,<-mul_sum,sz,ab,a1]
  unfold a b
  ring
 have norm: ∑x∈X,w x^2=(T+D)*D:=by
  have expand (x:Fin 157):w x^2=
    a^2+(2*a*b)*d x+b^2*(d x:ℝ)^2:=by unfold w;ring
  simp_rw [expand]
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,<-mul_sum,<-mul_sum,qs,ts,a1,a2]
  unfold a b n
  ring
 have cs:=sum_mul_sq_le_sq_mul_sq X w z
 rw [dot,norm,ax] at cs
 change h*T≤12*D
 have pd:0≤D:=Nat.cast_nonneg _
 rcases hh.eq_or_lt with eq|pos
 ·rw [<-eq,zero_mul]
  positivity
 have pt:0<T:=Nat.cast_pos.mpr hp
 apply le_of_mul_le_mul_left _ (show 0<(T+D)*h by positivity)
 nlinarith only [cs]
end ak
namespace o
open Finset ak b8
set_option maxHeartbeats 2000000 in
private theorem dM
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (hn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12):
  let d:=fun y:Fin 157=>13-(S.filter (y∈ ·)).card
  let X:=univ.filter (fun x=>3≤d x)
  let q:= ∑x∈X,d x
  let n:=X.card
  let D:=det n q
  let T:=den n q
  (∑x∈X,d x^2)=176+2*q/\q*q≤n*(176+2*q)/\0<T/\(11*T≤5*(12*D)->O d 4+O d 8+O d 9+O d 10=0/\O d 7=1/\((O d 3=47/\O d 5=0/\O d 6=0)\/(O d 3=42/\O d 5=1/\O d 6=0)\/(O d 3=39/\O d 5=0/\O d 6=1))):=by
 intro d X q n D T
 have a1 (x):d x≤10/\d x≠1:=by
  refine ⟨az S hc hs hm hn x, ?_⟩
  have:=hn x
  unfold d
  omega
 let a:=O d
 have total:2*a 2+mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10)=286:=by
  have h: ∑x,d x=286:=au S hc hs hm
  have t:=ac d a1 (fun i=>i) rfl
  unfold mass a
  omega
 have eqn:n=count (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10):=by
  have t:=ac d a1 (fun i=>if 3≤ i then 1 else 0) rfl
  rw [<-sum_filter,sum_const,smul_eq_mul,mul_one] at t
  norm_num [count,n,X,a] at t⊢
  exact t
 have a2:q=mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10):=by
  have t:=ac d a1 (fun i=>if 3≤ i then i else 0) rfl
  rw [<-sum_filter] at t
  norm_num [mass,q,X,a] at t⊢
  exact t
 have a0:3*a 3+8*a 4+15*a 5+24*a 6+35*a 7+48*a 8+63*a 9+80*a 10=176:=by
  have h: ∑x,d x^2=748:=aH S hc hs hm
  have t:=ac d a1 (fun i=>i^2) rfl
  change ∑x,d x^2= _ at t
  norm_num at t
  unfold mass at total
  unfold a at total⊢
  omega
 have ss:(∑x∈X,d x^2)=176+2*q:=by
  have t:=ac d a1 (fun i=>if 3≤ i then i^2 else 0) rfl
  rw [<-sum_filter] at t
  rw [a2]
  norm_num [X,mass,a] at a0 t⊢
  omega
 have ge (k:ℕ) (hk:a k≠0):q+6*(12*k)≤286+2*(k*(34-k)):=by
  obtain ⟨x,hx⟩:=card_pos.mp (Nat.pos_of_ne_zero hk:0<(univ.filter (fun x=>d x=k)).card)
  have h:=bd S hc hs hm hn x
  change (∑y,if d y≤2 then 0 else d y)+6*(12*d x)≤286+2*(d x*(34-d x)) at h
  have he (y):(if d y≤2 then 0 else d y)=if 3≤d y then d y else 0:=by split<;>split<;>omega
  simp_rw [he] at h
  rw [<-sum_filter,(mem_filter.mp hx).2] at h
  exact h
 have h:=aw a0 total
 rw [<-a2] at total
 have r:=h (fun p=>by have:=ge 7 p;norm_num at this;omega)
  (fun p=>by have:=ge 8 p;norm_num at this;omega)
  (fun p=>by have:=ge 9 p;norm_num at this;omega)
  (fun p=>by have:=ge 10 p;norm_num at this;omega)
 unfold T D
 rw [eqn,a2]
 exact ⟨by rw [<-a2];exact ss,r.1,r.2.1,r.2.2.2.2.2.2.2.2.2⟩
private theorem b3 (I:Finset (Fin 157)) (L:Fin 157->ℤ)
  (d:ℤ) (hc:I.card≤1) (h: ∀x∈I,al d (L x)):
  let t:= ∑x∈I,L x
  (∑x∈I,L x^2)=t^2/\(I.card=0->t=0)/\(I.card=1->al d t):=by
 rcases Nat.eq_zero_or_pos I.card with he|he
 ·rw [card_eq_zero.mp he]
  simp
 obtain ⟨x,rfl⟩:=card_eq_one.mp (show I.card=1 by omega)
 simp
 exact h x (by simp)
set_option maxHeartbeats 2000000 in
private theorem d3 (d:Fin 157->ℕ) (L:Fin 157->ℤ)
  (possible: ∀x,3≤d x->d x=3\/d x=5\/d x=6\/d x=7)
  (a1:O d 7=1)
  (cases:(O d 3=47/\O d 5=0/\O d 6=0)\/(O d 3=42/\O d 5=1/\O d 6=0)\/(O d 3=39/\O d 5=0/\O d 6=1))
  (valid: ∀x,3≤d x->al (d x) (L x))
  (total: ∑x∈univ.filter (fun x=>3≤d x),L x=286)
  (square: ∑x∈univ.filter (fun x=>3≤d x),L x^2=3124)
  (weight: ∑x∈univ.filter (fun x=>3≤d x),((d x:ℤ)-3)*L x= -110):
  False:=by
 let F (k:ℕ):=univ.filter (fun x=>d x=k)
 have he (x) (j:ℕ) (h:x∈F j):d x=j:=(mem_filter.mp h).2
 have allowed (j:ℕ) (hj:3≤j) (x) (hx:x∈F j):al j (L x):=by
  have ha:=he x j hx
  rw [<-ha]
  exact valid x (by omega)
 have split (f:Fin 157->ℤ):
   ∑x∈univ.filter (fun x=>3≤d x),f x=
    (∑x∈F 3,f x)+(∑x∈F 5,f x)+(∑x∈F 6,f x)+(∑x∈F 7,f x):=by
  unfold F
  simp_rw [sum_filter,<-sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h:3≤d x
  ·rcases possible x h with e|e|e|e<;>simp [e]
  ·split_ifs<;>omega
 rw [split] at total square weight
 have wt (k:ℕ): ∑x∈F k,((d x:ℤ)-3)*L x=((k:ℤ)-3)* ∑x∈F k,L x:=by
  rw [mul_sum]
  exact sum_congr rfl (fun x hx=>by rw [he x k hx])
 simp_rw [wt] at weight
 norm_num at weight
 change (F 7).card=1 at a1
 have c5:(F 5).card≤1:=by change O d 5≤1;omega
 have c6:(F 6).card≤1:=by change O d 6≤1;omega
 obtain ⟨s5,z5,v5⟩:=b3 (F 5) L 5 c5 (allowed 5 (by decide))
 obtain ⟨s6,z6,v6⟩:=b3 (F 6) L 6 c6 (allowed 6 (by decide))
 obtain ⟨s7,_,v7⟩:=b3 (F 7) L 7 a1.le (allowed 7 (by decide))
 rw [s5,s6,s7] at square
 have finish:=fun u=>df (F 3) L u _ (allowed 3 (by decide)) (v7 a1)
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 ·rw [z5 b,z6 c] at total weight square
  exact finish 0 (Or.inl ⟨a,rfl,by linarith⟩) (by linarith) (by linarith)
 ·rw [z6 c] at total weight square
  exact finish _ (Or.inr (Or.inl ⟨a,v5 b,by linarith⟩)) (by linarith) (by linarith)
 ·rw [z5 b] at total weight square
  exact finish _ (Or.inr (Or.inr ⟨a,v6 c,by linarith⟩)) (by linarith) (by linarith)
set_option maxHeartbeats 2000000 in
theorem ef
  (S:Finset (Finset (Fin 157))) (ab:S.card=135)
  (ay: ∀b∈S,b.card=13)
  (ax: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (a1: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (bs: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (bz: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (a2: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (hv:v0∈V) (c2:inner ℝ v0 v0=22)
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (w:EuclideanSpace ℝ (Fin 157)) (hw:w∈V)
  (proj:inner ℝ w v0=inner ℝ w w)
  (c1: ∀x,(S.filter (x∈ ·)).card=11->inner ℝ w (u x)=0)
  (hh:inner ℝ w w=11/5)
  (allowed: ∀x,let d:=13-(S.filter (x∈ ·)).card
          d=3\/d=5\/d=6\/d=7-> ∃L:ℤ,al d L/\10*inner ℝ w (u x)=(L:ℝ)):False:=by
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 let X:=univ.filter (fun x=>3≤d x)
 let z:=fun x=>inner ℝ w (u x)
 let h:=inner ℝ w w
 have zero (x) (hx:x∉X):z x=0:=by
  have low:d x<3:=by simpa [X] using hx
  by_cases he:d x=0
  ·have hu:inner ℝ (u x) (u x)=0:=by
    rw [bs,show 13-(S.filter (x∈ ·)).card=0 from he]
    norm_num
   unfold z
   rw [inner_self_eq_zero.mp hu,inner_zero_right]
  ·apply c1
   have:=a1 x
   unfold d at*
   omega
 have sz: ∑x∈X,z x=13*h:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>zero x hx)]
  unfold z h
  rw [<-inner_sum,total,inner_smul_right,proj]
 have b1: ∑x∈X,(d x:ℝ)*z x=34*h:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>by rw [zero x hx,mul_zero])]
  have ht:=a2 v0 hv w hw
  rw [c2,real_inner_comm w v0,proj] at ht
  simp_rw [bz] at ht
  unfold d z h
  linarith
 have b2: ∑x∈X,z x^2=12*h+h^2:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>by simp [zero x hx])]
  unfold z h
  simp_rw [sq]
  rw [a2 w hw w hw,proj]
 obtain ⟨ss,hd,hp,high⟩:=dM S ab ay ax a1
 let T:=den X.card (∑x∈X,d x)
 let D:=det X.card (∑x∈X,d x)
 have hT:0<(T:ℝ):=by exact_mod_cast (show 0<T from hp)
 have bound:h*(T:ℝ)≤12*(D:ℝ):=projection X d z h (real_inner_self_nonneg) ss sz b1 b2 hp hd
 change h=11/5 at hh
 have he:11*T≤5*(12*D):=by
  have step:(11:ℝ)*T≤5*(12*(D:ℝ)):=by rw [hh] at bound;linarith
  exact_mod_cast step
 obtain ⟨none,c0,bn⟩:=high he
 change O d 4+O d 8+O d 9+O d 10=0 at none
 have possible (x) (hx:3≤d x):d x=3\/d x=5\/d x=6\/d x=7:=by
  have hu:d x≤10:=az S ab ay ax a1 x
  have pos:0<O d (d x):=card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  by_contra c3
  have alt:d x=4\/d x=8\/d x=9\/d x=10:=by omega
  rcases alt with e|e|e|e<;>rw [e] at pos<;>omega
 have br (x): ∃L:ℤ,3≤d x->al (d x) L/\10*z x=(L:ℝ):=by
  by_cases hx:3≤d x
  ·obtain ⟨L,hL⟩:=allowed x (possible x hx)
   exact ⟨L,fun _=>hL⟩
  exact ⟨0,fun h=>False.elim (hx h)⟩
 choose L data using br
 apply d3 d L possible c0 bn (fun x hx=>(data x hx).1)
 ·have e: ∑x∈X,(L x:ℝ)=286:=by
   rw [sum_congr rfl (fun x hx=>(data x (mem_filter.mp hx).2).2.symm),<-mul_sum,sz,hh]
   norm_num
  exact_mod_cast e
 ·have e: ∑x∈X,(L x:ℝ)^2=3124:=by
   have eq (x) (hx:x∈X):(L x:ℝ)^2=100*(z x)^2:=by
    rw [<-(data x (mem_filter.mp hx).2).2]
    ring
   rw [sum_congr rfl eq,<-mul_sum,b2,hh]
   norm_num
  exact_mod_cast e
 ·have e: ∑x∈X,((d x:ℝ)-3)*(L x:ℝ)= -110:=by
   have eq (x) (hx:x∈X):((d x:ℝ)-3)*(L x:ℝ)=10*((d x:ℝ)*z x)-30*z x:=by
    rw [<-(data x (mem_filter.mp hx).2).2]
    ring
   rw [sum_congr rfl eq,sum_sub_distrib,<-mul_sum,<-mul_sum,b1,sz,hh]
   norm_num
  exact_mod_cast e
end o
namespace o
open Seed136Frame
open Finset
open scoped BigOperators
section RootGraphAndRank
lemma bh
  (S:Finset (Finset (Fin 157)))
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (ax: ∀x,u x∈V)
  (a1: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (ab: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (a2: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (b1: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (r s:Fin 157)
  (hr:(S.filter (r∈ ·)).card=11) (hs:(S.filter (s∈ ·)).card=11)
  (ay:inner ℝ (u r) (u s)=0):
  ((univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)).filter
   (fun t=>inner ℝ (u r) (u t)=1/\inner ℝ (u s) (u t)=1)).card≤4:=by
 classical
 let T:=(univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)).filter
  (fun t=>inner ℝ (u r) (u t)=1/\inner ℝ (u s) (u t)=1)
 have br:=b1 (u r) (ax r) (u s) (ax s)
 have b2:inner ℝ (u r) v0=2:=by rw [real_inner_comm,a2,hr];norm_num
 have bn:inner ℝ (u s) v0=2:=by rw [real_inner_comm,a2,hs];norm_num
 rw [ay,b2,bn] at br
 have bs: ∀x:Fin 157,0≤ inner ℝ (u r) (u x)*inner ℝ (u s) (u x):=by
  intro x
  have h1:0≤ inner ℝ (u r) (u x):=by
   by_cases h:r=x
   ·subst h;rw [a1];exact Nat.cast_nonneg _
   ·rw [ab r x h];split_ifs<;>norm_num
  have h2:0≤ inner ℝ (u s) (u x):=by
   by_cases h:s=x
   ·subst h;rw [a1];exact Nat.cast_nonneg _
   ·rw [ab s x h];split_ifs<;>norm_num
  exact mul_nonneg h1 h2
 have hle:(T.card:ℝ)≤4:=by
  calc (T.card:ℝ)
    = ∑ _t∈T,(1:ℝ):=by rw [sum_const,nsmul_eq_mul,mul_one]
   _= ∑t∈T,inner ℝ (u r) (u t)*inner ℝ (u s) (u t):=sum_congr rfl fun t ht=>by
        obtain ⟨_,h1,h2⟩:=mem_filter.mp ht
        rw [h1,h2,mul_one]
   _≤ ∑x:Fin 157,inner ℝ (u r) (u x)*inner ℝ (u s) (u x):=sum_le_sum_of_subset_of_nonneg (subset_univ T) fun x _ _=>bs x
   _=4:=by linarith
 exact_mod_cast hle
end RootGraphAndRank
section UnsignedEdgeModel
lemma bW
  (R:Finset (Fin 157)) (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (dv: ∀r∈R,inner ℝ (u r) (u r)=2)
  (c6: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0\/inner ℝ (u r) (u s)=1)
  (f2: ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->(∀a∈A, ∀b∈B,inner ℝ (u a) (u b)=0)->A.Nonempty->B.Nonempty->False)
  (eG:11≤Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157)))))
  (fj:Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))≤22)
  (eS: ∀r∈R,8≤(R.filter (fun s=>inner ℝ (u r) (u s)=1)).card)
  (eE: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0->(R.filter (fun t=>inner ℝ (u r) (u t)=1/\inner ℝ (u s) (u t)=1)).card≤4):
  ∃(m0:ℕ) (_:m0≤23) (a b:{r//r∈R}->Fin m0),(∀r,a r≠b r)/\(∀r s,r≠s->({a r,b r}:Finset (Fin m0))≠{a s,b s})/\(∀i:Fin m0, ∃r,i=a r\/i=b r)/\(∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):=by
 classical
 obtain ⟨α, _,eK,eP,eO,f5,eJ⟩:=exists_simple_root_basis R u dv c6 f2
 obtain ⟨m,fk,β,eL⟩:=tree_classification_AD eG α eK eP eO eJ
 have fq:m≤23:=by omega
 choose c hc using fun r:{r//r∈R}=>f5 r.1 r.2
 let z:{r//r∈R}->Fin m->ℤ:=fun r t=> ∑i,c r i*β i t
 have bn: ∀r s:{r//r∈R},
   inner ℝ (u r.1) (u s.1)= ∑t:Fin m,(z r t:ℝ)*(z s t:ℝ):=by
  intro r s
  rw [hc r,hc s,sum_inner]
  have h1: ∀i,inner ℝ ((c r i:ℝ)•α i) (∑j,(c s j:ℝ)•α j)=
    ∑j,(c r i:ℝ)*(c s j:ℝ)* ∑t:Fin m,(β i t:ℝ)*(β j t:ℝ):=by
   intro i
   rw [inner_sum]
   exact sum_congr rfl fun j _=>by
    rw [inner_smul_left,inner_smul_right,conj_trivial,eL i j];ring
  simp_rw [h1]
  have h2: ∑t:Fin m,(z r t:ℝ)*(z s t:ℝ)=
    ∑t:Fin m, ∑i, ∑j,(c r i:ℝ)*(c s j:ℝ)*((β i t:ℝ)*(β j t:ℝ)):=by
   apply sum_congr rfl;intro t _
   simp only [z,Int.cast_sum,Int.cast_mul]
   rw [sum_mul]
   apply sum_congr rfl;intro i _
   rw [mul_sum]
   apply sum_congr rfl;intro j _
   ring
  rw [h2]
  calc ∑i, ∑j,(c r i:ℝ)*(c s j:ℝ)* ∑t:Fin m,(β i t:ℝ)*(β j t:ℝ)
    = ∑i, ∑j, ∑t:Fin m,(c r i:ℝ)*(c s j:ℝ)*((β i t:ℝ)*(β j t:ℝ)):=by
        apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [mul_sum]
   _= ∑i, ∑t:Fin m, ∑j,(c r i:ℝ)*(c s j:ℝ)*((β i t:ℝ)*(β j t:ℝ)):=by
        apply sum_congr rfl;intro i _;rw [sum_comm]
   _= ∑t:Fin m, ∑i, ∑j,(c r i:ℝ)*(c s j:ℝ)*((β i t:ℝ)*(β j t:ℝ)):=by
        rw [sum_comm]
 have dr: ∀r:{r//r∈R}, ∑t:Fin m,z r t^2=2:=by
  intro r
  have h:=bn r r
  rw [dv r.1 r.2] at h
  have hcast:((∑t:Fin m,z r t^2:ℤ):ℝ)=2:=by
   push_cast;simpa [sq] using h.symm
  exact_mod_cast hcast
 have a1: ∀r:{r//r∈R}, ∀t:Fin m,z r t=0\/z r t=1\/z r t= -1:=by
  intro r t
  have hle:z r t^2≤2:=by
   rw [<-dr r]
   exact single_le_sum (fun x _=>sq_nonneg (z r x)) (mem_univ t)
  have fp:z r t<2:=by nlinarith
  have fl: -2<z r t:=by nlinarith
  omega
 have b1: ∀r:{r//r∈R},(univ.filter (fun t:Fin m=>z r t≠0)).card=2:=by
  intro r
  have hsum: ∑t∈univ.filter (fun t:Fin m=>z r t≠0),z r t^2=2:=by
   rw [<-dr r]
   exact sum_subset (subset_univ _) fun t _ ht=>by
    simp only [mem_filter,mem_univ,true_and,not_not] at ht;simp [ht]
  have h1: ∀t∈univ.filter (fun t:Fin m=>z r t≠0),z r t^2=1:=by
   intro t ht
   have a2:z r t≠0:=(mem_filter.mp ht).2
   rcases a1 r t with h | h | h
   ·exact absurd h a2
   ·simp [h]
   ·simp [h]
  rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one] at hsum
  exact_mod_cast hsum
 have db: ∀r1 r2:{r//r∈R},r1≠r2->
   univ.filter (fun t:Fin m=>z r1 t≠0)≠univ.filter (fun t:Fin m=>z r2 t≠0):=by
  intro r1 r2 ay heq
  obtain ⟨i,j,hij,br⟩:=Finset.card_eq_two.mp (b1 r1)
  have bs:univ.filter (fun t:Fin m=>z r2 t≠0)={i,j}:=heq.symm.trans br
  have du: ∀t:Fin m,t≠i->t≠j->z r1 t=0:=fun t cy da=>by
   by_contra a2
   have hm:t∈({i,j}:Finset (Fin m)):=br▸mem_filter.mpr ⟨mem_univ _,a2⟩
   simp [cy,da] at hm
  have eZ: ∀t:Fin m,t≠i->t≠j->z r2 t=0:=fun t cy da=>by
   by_contra a2
   have hm:t∈({i,j}:Finset (Fin m)):=bs▸mem_filter.mpr ⟨mem_univ _,a2⟩
   simp [cy,da] at hm
  have c3:z r1 i≠0:=by
   have hm:i∈univ.filter (fun t:Fin m=>z r1 t≠0):=by rw [br];simp
   exact (mem_filter.mp hm).2
  have c5:z r1 j≠0:=by
   have hm:j∈univ.filter (fun t:Fin m=>z r1 t≠0):=by rw [br];simp
   exact (mem_filter.mp hm).2
  have cb:z r2 i≠0:=by
   have hm:i∈univ.filter (fun t:Fin m=>z r2 t≠0):=by rw [bs];simp
   exact (mem_filter.mp hm).2
  have cj:z r2 j≠0:=by
   have hm:j∈univ.filter (fun t:Fin m=>z r2 t≠0):=by rw [bs];simp
   exact (mem_filter.mp hm).2
  have eT: ∑t:Fin m,z r1 t*z r2 t=z r1 i*z r2 i+z r1 j*z r2 j:=by
   rw [<-sum_subset (subset_univ ({i,j}:Finset (Fin m))) (fun t _ ht=>by
    simp only [mem_insert,mem_singleton,not_or] at ht;rw [du t ht.1 ht.2,zero_mul]),
    sum_insert (by simp [hij]),sum_singleton]
  have c0:inner ℝ (u r1.1) (u r2.1)=((z r1 i*z r2 i+z r1 j*z r2 j:ℤ):ℝ):=by
   rw [bn r1 r2,<-eT];push_cast;rfl
  have dd:inner ℝ (u r1.1) (u r2.1)=0/\z r1 i*z r2 i+z r1 j*z r2 j=0:=by
   rcases c6 r1.1 r1.2 r2.1 r2.2 (fun h=>ay (Subtype.ext h)) with h0 | h1
   ·refine ⟨h0, ?_⟩
    rw [h0] at c0;exact_mod_cast c0.symm
   ·exfalso
    rw [h1] at c0
    have fA:z r1 i*z r2 i+z r1 j*z r2 j=1:=by exact_mod_cast c0.symm
    have fv:z r1 i*z r2 i=1\/z r1 i*z r2 i= -1:=by
     rcases a1 r1 i with h|h|h<;>rcases a1 r2 i with h'|h'|h'
     ·exact absurd h c3
     ·exact absurd h c3
     ·exact absurd h c3
     ·exact absurd h' cb
     ·left;rw [h,h'];norm_num
     ·right;rw [h,h'];norm_num
     ·exact absurd h' cb
     ·right;rw [h,h'];norm_num
     ·left;rw [h,h'];norm_num
    have fw:z r1 j*z r2 j=1\/z r1 j*z r2 j= -1:=by
     rcases a1 r1 j with h|h|h<;>rcases a1 r2 j with h'|h'|h'
     ·exact absurd h c5
     ·exact absurd h c5
     ·exact absurd h c5
     ·exact absurd h' cj
     ·left;rw [h,h'];norm_num
     ·right;rw [h,h'];norm_num
     ·exact absurd h' cj
     ·right;rw [h,h'];norm_num
     ·left;rw [h,h'];norm_num
    omega
  have eN:R.filter (fun s=>inner ℝ (u r1.1) (u s)=1)⊆
    R.filter (fun s=>inner ℝ (u r1.1) (u s)=1/\inner ℝ (u r2.1) (u s)=1):=by
   intro s hs
   obtain ⟨cx,ca⟩:=mem_filter.mp hs
   refine mem_filter.mpr ⟨cx,ca, ?_⟩
   let sr:{r//r∈R}:=⟨s,cx⟩
   have ab:z r1 i*z sr i+z r1 j*z sr j=1:=by
    have h:=bn r1 sr
    rw [ca] at h
    have hsum: ∑t:Fin m,(z r1 t:ℝ)*(z sr t:ℝ)=
      ((z r1 i*z sr i+z r1 j*z sr j:ℤ):ℝ):=by
     rw [<-sum_subset (subset_univ ({i,j}:Finset (Fin m))) (fun t _ ht=>by
      simp only [mem_insert,mem_singleton,not_or] at ht
      rw [du t ht.1 ht.2];simp),sum_insert (by simp [hij]),sum_singleton]
     push_cast;ring
    rw [hsum] at h
    exact_mod_cast h.symm
   have eM:inner ℝ (u r2.1) (u s)=((z r2 i*z sr i+z r2 j*z sr j:ℤ):ℝ):=by
    have h:=bn r2 sr
    rw [<-sum_subset (subset_univ ({i,j}:Finset (Fin m))) (fun t _ ht=>by
     simp only [mem_insert,mem_singleton,not_or] at ht
     rw [eZ t ht.1 ht.2];simp),sum_insert (by simp [hij]),sum_singleton] at h
    push_cast;exact h
   have eW:s≠r2.1:=by
    intro h;subst h;rw [dd.1] at ca;norm_num at ca
   have dm:(0:ℝ)≤ inner ℝ (u r2.1) (u s):=by
    rcases c6 r2.1 r2.2 s cx eW.symm with h | h<;>linarith
   rw [eM] at dm⊢
   have ax:0≤z r2 i*z sr i+z r2 j*z sr j:=by exact_mod_cast dm
   have eY:z r2 i*z sr i+z r2 j*z sr j=1:=by
    have c2:z r1 i=1\/z r1 i= -1:=(a1 r1 i).resolve_left c3
    have c1:z r1 j=1\/z r1 j= -1:=(a1 r1 j).resolve_left c5
    have f1:z r2 i=1\/z r2 i= -1:=(a1 r2 i).resolve_left cb
    have eQ:z r2 j=1\/z r2 j= -1:=(a1 r2 j).resolve_left cj
    have f9:(z sr i=0/\(z sr j=1\/z sr j= -1))\/
      ((z sr i=1\/z sr i= -1)/\z sr j=0):=by
     rcases a1 sr i with si|si|si<;>rcases a1 sr j with sj|sj|sj
     ·rw [si,sj] at ab;norm_num at ab
     ·left;exact ⟨si,Or.inl sj⟩
     ·left;exact ⟨si,Or.inr sj⟩
     ·right;exact ⟨Or.inl si,sj⟩
     ·rcases c2 with a|a<;>rcases c1 with b|b<;>(rw [a,b,si,sj] at ab;norm_num at ab)
     ·rcases c2 with a|a<;>rcases c1 with b|b<;>(rw [a,b,si,sj] at ab;norm_num at ab)
     ·right;exact ⟨Or.inr si,sj⟩
     ·rcases c2 with a|a<;>rcases c1 with b|b<;>(rw [a,b,si,sj] at ab;norm_num at ab)
     ·rcases c2 with a|a<;>rcases c1 with b|b<;>(rw [a,b,si,sj] at ab;norm_num at ab)
    rcases f9 with ⟨ff,f7⟩ | ⟨f6,fh⟩
    ·rw [ff,mul_zero,zero_add] at ax⊢
     rcases eQ with a|a<;>rcases f7 with b|b<;>(rw [a,b] at ax⊢;omega)
    ·rw [fh,mul_zero,add_zero] at ax⊢
     rcases f1 with a|a<;>rcases f6 with b|b<;>(rw [a,b] at ax⊢;omega)
   rw [eY];norm_num
  have ft:=eS r1.1 r1.2
  have h4:=eE r1.1 r1.2 r2.1 r2.2 (fun h=>ay (Subtype.ext h)) dd.1
  have hle:=card_le_card eN
  omega
 have eH: ∀t:Fin m, ∀r1 r2:{r//r∈R},
   z r1 t≠0->z r2 t≠0->z r1 t=z r2 t:=by
  intro t r1 r2 h1 h2
  by_cases ay:r1=r2
  ·rw [ay]
  ·obtain ⟨i1,j1,fm,br⟩:=Finset.card_eq_two.mp (b1 r1)
   obtain ⟨i2,j2,fo,bs⟩:=Finset.card_eq_two.mp (b1 r2)
   have fx:t∈({i1,j1}:Finset (Fin m)):=br▸mem_filter.mpr ⟨mem_univ _,h1⟩
   have fy:t∈({i2,j2}:Finset (Fin m)):=bs▸mem_filter.mpr ⟨mem_univ _,h2⟩
   have eC:(univ.filter (fun x:Fin m=>z r1 x≠0))∩
     (univ.filter (fun x:Fin m=>z r2 x≠0))={t}:=by
    apply eq_of_subset_of_card_le
    ·have eF:=db r1 r2 ay
     have fi:((univ.filter (fun x:Fin m=>z r1 x≠0))∩
       (univ.filter (fun x:Fin m=>z r2 x≠0))).card<2:=by
      have hle:=card_le_card (inter_subset_left (s₁:=univ.filter (fun x=>z r1 x≠0))
       (s₂:=univ.filter (fun x=>z r2 x≠0)))
      rw [b1 r1] at hle
      by_contra fu
      have dy:((univ.filter (fun x:Fin m=>z r1 x≠0))∩
        (univ.filter (fun x:Fin m=>z r2 x≠0))).card=2:=by omega
      have f3:=eq_of_subset_of_card_le inter_subset_left (by rw [b1 r1,dy])
      have f4:=eq_of_subset_of_card_le inter_subset_right (by rw [b1 r2,dy])
      exact eF (f3.symm.trans f4)
     have cr:t∈(univ.filter (fun x:Fin m=>z r1 x≠0))∩
       (univ.filter (fun x:Fin m=>z r2 x≠0)):=mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,mem_filter.mpr ⟨mem_univ _,h2⟩⟩
     have eR:((univ.filter (fun x:Fin m=>z r1 x≠0))∩
       (univ.filter (fun x:Fin m=>z r2 x≠0))).card=1:=by
      have:=card_pos.mpr ⟨t,cr⟩;omega
     obtain ⟨w,hw⟩:=card_eq_one.mp eR
     rw [hw] at cr⊢
     have fc:t=w:=mem_singleton.mp cr
     rw [fc]
    ·rw [card_singleton]
     exact card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,mem_filter.mpr ⟨mem_univ _,h2⟩⟩⟩
   have f8:inner ℝ (u r1.1) (u r2.1)=((z r1 t*z r2 t:ℤ):ℝ):=by
    rw [bn r1 r2]
    rw [<-sum_subset (subset_univ ({t}:Finset (Fin m))) (fun x _ hx=>by
     have fe:x≠t:=by simpa using hx
     by_contra a2
     have fa:z r1 x≠0:=fun h=>a2 (by simp [h])
     have fb:z r2 x≠0:=fun h=>a2 (by simp [h])
     have hm:x∈({t}:Finset (Fin m)):=eC▸
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fa⟩,mem_filter.mpr ⟨mem_univ _,fb⟩⟩
     exact fe (mem_singleton.mp hm)),sum_singleton]
    push_cast;rfl
   have eb:(0:ℝ)≤ inner ℝ (u r1.1) (u r2.1):=by
    rcases c6 r1.1 r1.2 r2.1 r2.2 (fun h=>ay (Subtype.ext h)) with h | h<;>linarith
   rw [f8] at eb
   have ax:0≤z r1 t*z r2 t:=by exact_mod_cast eb
   rcases (a1 r1 t).resolve_left h1 with ha|ha<;>
    rcases (a1 r2 t).resolve_left h2 with hb|hb
   ·rw [ha,hb]
   ·rw [ha,hb] at ax;norm_num at ax
   ·rw [ha,hb] at ax;norm_num at ax
   ·rw [ha,hb]
 let V0:Finset (Fin m):=univ.filter (fun t:Fin m=> ∃r:{r//r∈R},z r t≠0)
 let m0:ℕ:=V0.card
 have eU:m0≤23:=by
  have:V0.card≤ m:=(card_le_card (subset_univ V0)).trans (by simp)
  omega
 let eV:Fin m0≃{t:Fin m//t∈V0}:=(Fintype.equivFinOfCardEq (by simp [m0])).symm
 let σ:Fin m->ℤ:=fun t=>
  if h: ∃r:{r//r∈R},z r t≠0 then z h.choose t else 1
 have f0: ∀t:Fin m,σ t*σ t=1:=by
  intro t
  by_cases h: ∃r:{r//r∈R},z r t≠0
  ·simp only [σ,dif_pos h]
   rcases a1 h.choose t with h0 | h1 | h1
   ·exact absurd h0 h.choose_spec
   ·simp [h1]
   ·simp [h1]
  ·simp only [σ,dif_neg h,mul_one]
 have dx: ∀(r:{r//r∈R}) (t:Fin m),
   σ t*z r t=if z r t≠0 then 1 else 0:=by
  intro r t
  by_cases a2:z r t≠0
  ·have hex: ∃s:{s//s∈R},z s t≠0:=⟨r,a2⟩
   simp only [σ,dif_pos hex,if_pos a2]
   rw [eH t hex.choose r hex.choose_spec a2]
   rcases a1 r t with h0 | h1 | h1
   ·exact absurd h0 a2
   ·simp [h1]
   ·simp [h1]
  ·push Not at a2;simp [a2]
 have eI: ∀r:{r//r∈R},
   (univ.filter (fun i:Fin m0=>z r (eV i).1≠0)).card=2:=by
  intro r
  have eD:(univ.filter (fun i:Fin m0=>z r (eV i).1≠0)).card=
    (univ.filter (fun t:Fin m=>z r t≠0)).card:=by
   apply Finset.card_bij (fun i _=>(eV i).1)
   ·intro i hi;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
   ·intro i1 _ i2 _ h;exact eV.injective (Subtype.ext h)
   ·intro t ht
    have bz:t∈V0:=mem_filter.mpr ⟨mem_univ _,r,(mem_filter.mp ht).2⟩
    refine ⟨eV.symm ⟨t,bz⟩,mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    ·simpa [Equiv.apply_symm_apply] using (mem_filter.mp ht).2
    ·simp [Equiv.apply_symm_apply]
  rw [eD,b1 r]
 choose a b hab b2 using fun r:{r//r∈R}=>Finset.card_eq_two.mp (eI r)
 refine ⟨m0,eU,a,b,hab, ?_, ?_, ?_⟩
 ·
  intro r1 r2 ay heq
  apply db r1 r2 ay
  ext t
  simp only [mem_filter,mem_univ,true_and]
  constructor
  ·intro h1
   have bz:t∈V0:=mem_filter.mpr ⟨mem_univ _,r1,h1⟩
   let i:=eV.symm ⟨t,bz⟩
   have ep:i∈({a r1,b r1}:Finset (Fin m0)):=by
    rw [<-b2 r1];exact mem_filter.mpr ⟨mem_univ _,by simpa [i] using h1⟩
   rw [heq,<-b2 r2] at ep
   simpa [i] using (mem_filter.mp ep).2
  ·intro h2
   have bz:t∈V0:=mem_filter.mpr ⟨mem_univ _,r2,h2⟩
   let i:=eV.symm ⟨t,bz⟩
   have es:i∈({a r2,b r2}:Finset (Fin m0)):=by
    rw [<-b2 r2];exact mem_filter.mpr ⟨mem_univ _,by simpa [i] using h2⟩
   rw [<-heq,<-b2 r1] at es
   simpa [i] using (mem_filter.mp es).2
 ·
  intro i
  obtain ⟨r,hr⟩:=(mem_filter.mp (eV i).2).2
  have hi:i∈({a r,b r}:Finset (Fin m0)):=by
   rw [<-b2 r];exact mem_filter.mpr ⟨mem_univ _,hr⟩
  exact ⟨r,by simpa using hi⟩
 ·
  intro r s
  rw [bn r s]
  have eX: ∑t:Fin m,(z r t:ℝ)*(z s t:ℝ)=
    ∑t∈V0,((σ t*z r t:ℤ):ℝ)*((σ t*z s t:ℤ):ℝ):=by
   rw [<-sum_subset (subset_univ V0) (fun t _ ht=>by
    simp only [V0,mem_filter,mem_univ,true_and,not_exists,not_not] at ht
    rw [ht r];simp)]
   apply sum_congr rfl;intro t _
   have ew:((σ t*σ t:ℤ):ℝ)=1:=by rw [f0 t];norm_num
   push_cast at ew⊢
   calc (z r t:ℝ)*(z s t:ℝ)
     =((σ t:ℝ)*(σ t:ℝ))*((z r t:ℝ)*(z s t:ℝ)):=by rw [ew,one_mul]
    _=(σ t:ℝ)*(z r t:ℝ)*((σ t:ℝ)*(z s t:ℝ)):=by ring
  rw [eX]
  apply Finset.sum_bij (fun t ht=>eV.symm ⟨t,ht⟩)
  ·intro _ _;exact mem_univ _
  ·intro t1 h1 t2 h2 heq
   exact congrArg Subtype.val (eV.symm.injective heq)
  ·intro i _;exact ⟨(eV i).1,(eV i).2,by simp⟩
  ·intro t ht
   rw [dx r t,dx s t]
   have hm: ∀(w:{r//r∈R}),
     (z w t≠0)↔(eV.symm ⟨t,ht⟩=a w\/eV.symm ⟨t,ht⟩=b w):=by
    intro w
    have h1:eV.symm ⟨t,ht⟩∈({a w,b w}:Finset (Fin m0))↔
      eV.symm ⟨t,ht⟩∈univ.filter (fun i:Fin m0=>z w (eV i).1≠0):=by
     rw [b2 w]
    simpa [Equiv.apply_symm_apply] using h1.symm
   by_cases hr:z r t≠0<;>by_cases hs:z s t≠0<;>
    simp [hr,hs,(hm r).mp,(hm s).mp,mt (hm r).mpr,mt (hm s).mpr]
end UnsignedEdgeModel
section EdgeModelWalks
lemma an {m0:ℕ}
  (R:Finset (Fin 157)) (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (a b:{r//r∈R}->Fin m0)
  (a1: ∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (c1 c2:{r//r∈R}->ℝ):
  inner ℝ (∑r:{r//r∈R},c1 r•u r.1) (∑s:{r//r∈R},c2 s•u s.1)= ∑i:Fin m0,(∑r:{r//r∈R},if i=a r\/i=b r then c1 r else 0)*(∑s:{r//r∈R},if i=a s\/i=b s then c2 s else 0):=by
 rw [sum_inner]
 have h1: ∀r:{r//r∈R},
   inner ℝ (c1 r•u r.1) (∑s:{r//r∈R},c2 s•u s.1)= ∑s:{r//r∈R},c1 r*c2 s* ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0):=by
  intro r
  rw [inner_sum]
  apply sum_congr rfl;intro s _
  rw [inner_smul_left,inner_smul_right,conj_trivial,a1 r s];ring
 simp_rw [h1]
 have h2: ∑i:Fin m0,(∑r:{r//r∈R},if i=a r\/i=b r then c1 r else 0)*(∑s:{r//r∈R},if i=a s\/i=b s then c2 s else 0)=
   ∑i:Fin m0, ∑r:{r//r∈R}, ∑s:{r//r∈R},c1 r*c2 s*((if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):=by
  apply sum_congr rfl;intro i _
  rw [sum_mul]
  apply sum_congr rfl;intro r _
  rw [mul_sum]
  apply sum_congr rfl;intro s _
  by_cases hr:i=a r\/i=b r<;>by_cases hs:i=a s\/i=b s<;>
   simp [hr,hs]
 rw [h2]
 calc ∑r:{r//r∈R}, ∑s:{r//r∈R},c1 r*c2 s*
    ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)
   = ∑r:{r//r∈R}, ∑s:{r//r∈R}, ∑i:Fin m0,c1 r*c2 s*((if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):=by
       apply sum_congr rfl;intro r _;apply sum_congr rfl;intro s _;rw [mul_sum]
  _= ∑r:{r//r∈R}, ∑i:Fin m0, ∑s:{r//r∈R},c1 r*c2 s*((if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):=by
       apply sum_congr rfl;intro r _;rw [sum_comm]
  _= ∑i:Fin m0, ∑r:{r//r∈R}, ∑s:{r//r∈R},c1 r*c2 s*((if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):=by
       rw [sum_comm]
lemma b0 {m0:ℕ}
  (R:Finset (Fin 157)) (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (a b:{r//r∈R}->Fin m0)
  (a1: ∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (c1 c2:{r//r∈R}->ℝ)
  (hS: ∀i:Fin m0,(∑r:{r//r∈R},if i=a r\/i=b r then c1 r else 0)=(∑r:{r//r∈R},if i=a r\/i=b r then c2 r else 0)):
  (∑r:{r//r∈R},c1 r•u r.1)= ∑r:{r//r∈R},c2 r•u r.1:=by
 apply sub_eq_zero.mp
 apply (inner_self_eq_zero (𝕜:=ℝ)).mp
 have a2:(∑r:{r//r∈R},c1 r•u r.1)-(∑r:{r//r∈R},c2 r•u r.1)=
   ∑r:{r//r∈R},(c1 r-c2 r)•u r.1:=by
  rw [<-sum_sub_distrib];exact sum_congr rfl fun r _=>(sub_smul _ _ _).symm
 rw [a2,an R u a b a1]
 apply sum_eq_zero;intro i _
 have h0:(∑r:{r//r∈R},if i=a r\/i=b r then c1 r-c2 r else 0)=0:=by
  have ab: ∀r:{r//r∈R},(if i=a r\/i=b r then c1 r-c2 r else 0)=(if i=a r\/i=b r then c1 r else 0)-(if i=a r\/i=b r then c2 r else 0):=
   fun r=>by split_ifs<;>ring
  simp_rw [ab,sum_sub_distrib,hS i,sub_self]
 rw [h0,mul_zero]
lemma aC {m0:ℕ}
  (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m0) (_hab: ∀r,a r≠b r)
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x))
  {x y:Fin m0} (w:G.Walk x y):
  ∃c:{r//r∈R}->ℝ, ∀t:Fin m0,(∑r:{r//r∈R},if t=a r\/t=b r then c r else 0)=(if t=x then (1:ℝ) else 0)-((-1:ℝ)^w.length)*(if t=y then (1:ℝ) else 0):=by
 classical
 induction w with
 | nil=>
  refine ⟨fun _=>0,fun t=> ?_⟩
  simp
 | @cons u v z hadj w' ih=>
  obtain ⟨r0,ay⟩:=(hG u v).mp hadj
  obtain ⟨c',hc'⟩:=ih
  let c:{r//r∈R}->ℝ:=fun r=>(if r=r0 then 1 else 0)-c' r
  refine ⟨c,fun t=> ?_⟩
  have b2: ∀r:{r//r∈R},(if t=a r\/t=b r then c r else 0)=(if r=r0 then (if t=a r0\/t=b r0 then (1:ℝ) else 0) else 0)-
    (if t=a r\/t=b r then c' r else 0):=fun r=>by
   simp only [c]
   by_cases b1:r=r0
   ·subst b1;split_ifs<;>ring
   ·split_ifs<;>simp
  simp_rw [b2,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,hc' t]
  have ab:u≠v:=hadj.ne
  have ax:(if t=a r0\/t=b r0 then (1:ℝ) else 0)=
    (if t=u then (1:ℝ) else 0)+(if t=v then (1:ℝ) else 0):=by
   rcases ay with ⟨h1,h2⟩ | ⟨h1,h2⟩
   ·rw [h1,h2]
    by_cases a1:t=u<;>by_cases a2:t=v
    ·exact absurd (a1.symm.trans a2) ab
    ·simp [a1,ab]
    ·simp [a2,ab.symm]
    ·simp [a1,a2]
   ·rw [h1,h2]
    by_cases a1:t=u<;>by_cases a2:t=v
    ·exact absurd (a1.symm.trans a2) ab
    ·simp [a1,ab]
    ·simp [a2,ab.symm]
    ·simp [a1,a2]
  rw [ax,SimpleGraph.Walk.length_cons,pow_succ]
  ring
lemma av {m0:ℕ}
  (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m0)
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x))
  (g:Fin m0->ℝ) (hg: ∀r:{r//r∈R}, ∃k:ℤ,g (a r)+g (b r)=(k:ℝ))
  {x y:Fin m0} (w:G.Walk x y):
  ∃k:ℤ,g x-((-1:ℝ)^w.length)*g y=(k:ℝ):=by
 induction w with
 | nil=>exact ⟨0,by simp⟩
 | @cons u v z hadj w' ih=>
  obtain ⟨r0,a2⟩:=(hG u v).mp hadj
  obtain ⟨k1,a1⟩:=hg r0
  obtain ⟨k2,ab⟩:=ih
  have ax:g u+g v=(k1:ℝ):=by
   rcases a2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   ·rwa [<-h1,<-h2]
   ·rw [add_comm,<-h1,<-h2];exact a1
  refine ⟨k1-k2, ?_⟩
  rw [SimpleGraph.Walk.length_cons,pow_succ]
  push_cast
  linarith
lemma aT {m0:ℕ}
  (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m0)
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x))
  (g:Fin m0->ℝ) (hg: ∀r:{r//r∈R},g (a r)+g (b r)=0)
  {x y:Fin m0} (w:G.Walk x y):
  g x=((-1:ℝ)^w.length)*g y:=by
 induction w with
 | nil=>simp
 | @cons u v z hadj w' ih=>
  obtain ⟨r0,a1⟩:=(hG u v).mp hadj
  have a2:g u+g v=0:=by
   rcases a1 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   ·rw [<-h1,<-h2];exact hg r0
   ·rw [add_comm,<-h1,<-h2];exact hg r0
  rw [SimpleGraph.Walk.length_cons,pow_succ]
  linarith
lemma bi {m0:ℕ}
  (R:Finset (Fin 157)) (cb:R.Nonempty)
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (c1: ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->(∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0)->A.Nonempty->B.Nonempty->False)
  (a b:{r//r∈R}->Fin m0)
  (c0: ∀i:Fin m0, ∃r,i=a r\/i=b r)
  (c2: ∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x)):
  G.Connected:=by
 classical
 obtain ⟨r0,ay⟩:=cb
 let i0:Fin m0:=a ⟨r0,ay⟩
 have:Nonempty (Fin m0):=⟨i0⟩
 have b2: ∀v:Fin m0,G.Reachable i0 v:=by
  intro v
  by_contra bz
  let U1:=univ.filter (fun x:Fin m0=>G.Reachable i0 x)
  let U2:=univ.filter (fun x:Fin m0=> ¬G.Reachable i0 x)
  let A:=R.filter (fun r=> ∃hr:r∈R,a ⟨r,hr⟩∈U1)
  let B:=R.filter (fun r=> ∃hr:r∈R,a ⟨r,hr⟩∈U2)
  have ax: ∀r:{r//r∈R},a r∈U1↔b r∈U1:=by
   intro r
   have bn:G.Adj (a r) (b r):=(hG _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩
   simp only [U1,mem_filter,mem_univ,true_and]
   exact ⟨fun h=>h.trans bn.reachable,fun h=>h.trans bn.symm.reachable⟩
  have cy:A∪B=R:=by
   ext r
   simp only [A,B,U1,U2,mem_union,mem_filter,mem_univ,true_and]
   constructor
   ·rintro (⟨hr, _⟩ | ⟨hr, _⟩)<;>exact hr
   ·intro hr
    by_cases h:G.Reachable i0 (a ⟨r,hr⟩)
    ·exact Or.inl ⟨hr,hr,h⟩
    ·exact Or.inr ⟨hr,hr,h⟩
  have c3:Disjoint A B:=disjoint_left.mpr fun r h1 h2=>by
   obtain ⟨hr, _,ab⟩:=mem_filter.mp h1
   obtain ⟨_, _,da⟩:=mem_filter.mp h2
   exact (mem_filter.mp da).2 (mem_filter.mp ab).2
  have c5: ∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0:=by
   intro x hx y hy
   obtain ⟨a1, _,cj⟩:=mem_filter.mp hx
   obtain ⟨a2, _,br⟩:=mem_filter.mp hy
   have dm:b ⟨x,a1⟩∈U1:=(ax ⟨x,a1⟩).mp cj
   have cx:b ⟨y,a2⟩∈U2:=by
    simp only [U2,mem_filter,mem_univ,true_and]
    intro cr
    exact (mem_filter.mp br).2 (mem_filter.mp ((ax ⟨y,a2⟩).mpr
     (mem_filter.mpr ⟨mem_univ _,cr⟩))).2
   rw [c2 ⟨x,a1⟩ ⟨y,a2⟩]
   apply sum_eq_zero;intro i _
   by_cases b1:i=a ⟨x,a1⟩\/i=b ⟨x,a1⟩
   ·have bs:i∈U1:=by rcases b1 with rfl | rfl<;>assumption
    have dd: ¬(i=a ⟨y,a2⟩\/i=b ⟨y,a2⟩):=by
     rintro (rfl | rfl)
     ·exact (mem_filter.mp br).2 (mem_filter.mp bs).2
     ·exact (mem_filter.mp cx).2 (mem_filter.mp bs).2
    simp [b1,dd]
   ·simp [b1]
  have c6:A.Nonempty:=⟨r0,mem_filter.mpr ⟨ay,ay,mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl i0⟩⟩⟩
  have ca:B.Nonempty:=by
   obtain ⟨rv,db⟩:=c0 v
   refine ⟨rv.1,mem_filter.mpr ⟨rv.2,rv.2,mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
   intro ab
   rcases db with rfl | rfl
   ·exact bz ab
   ·exact bz (mem_filter.mp ((ax rv).mp (mem_filter.mpr ⟨mem_univ _,ab⟩))).2
  exact c1 A B cy c3 c5 c6 ca
 exact SimpleGraph.Connected.mk fun x y=>(b2 x).symm.trans (b2 y)
end EdgeModelWalks
theorem cw
  (S:Finset (Finset (Fin 157))) (bz:S.card=135)
  (c2: ∀b∈S,b.card=13)
  (c1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (a1: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (dm:Module.finrank ℝ V=22)
  (c3: ∀x,u x∈V)
  (ay: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (a2: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (cy: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (cr: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (b2: ∀A B:Finset (Fin 157),A∪B=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)->Disjoint A B->(∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0)->A.Nonempty->B.Nonempty->False)
  :let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
   ∃(m:ℕ) (_:m≤23) (a b:{r//r∈R}->Fin m) (G:SimpleGraph (Fin m)),(∀r,a r≠b r)/\(∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})/\(∀i, ∃r,i=a r\/i=b r)/\(∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))/\(∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))/\G.Connected:=by
  classical
  let R:Finset (Fin 157):=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
  have dr:57≤R.card:=bl S bz c2 c1 a1
  have da:R.Nonempty:=card_pos.mp (by omega)
  have bn: ∀r∈R,inner ℝ (u r) (u r)=2:=fun r hr=>by
   rw [ay r,(mem_filter.mp hr).2];norm_num
  have bs: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0\/inner ℝ (u r) (u s)=1:=by
   intro r _ s _ dd
   rw [a2 r s dd];split_ifs
   ·exact Or.inr rfl
   ·exact Or.inl rfl
  have ca:11≤Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157)))):=
   two_distance_rank_ge_11 R (by omega) u bn bs
  have c6:Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))≤22:=by
   have hle:Submodule.span ℝ (u '' (R:Set (Fin 157)))≤V:=
    Submodule.span_le.mpr (by rintro _ ⟨x, _,rfl⟩;exact c3 x)
   have:=Submodule.finrank_mono hle;omega
  have a1: ∀r∈R,8≤(R.filter (fun s=>inner ℝ (u r) (u s)=1)).card:=by
   intro r hr
   have db:=aS S bz c2 c1 a1 (mem_filter.mp hr).2
   have heq:R.filter (fun s=>inner ℝ (u r) (u s)=1)=
     univ.filter (fun s:Fin 157=>(S.filter (s∈ ·)).card=11/\s≠r/\
      ∀L∈S,r∈L->s∉L):=by
    ext s
    simp only [R,mem_filter,mem_univ,true_and]
    constructor
    ·rintro ⟨ab,h1⟩
     have ax:s≠r:=by
      intro h;subst h;rw [ay s,ab] at h1;norm_num at h1
     rw [a2 r s ax.symm] at h1
     have b1: ∀L∈S,r∈L->s∉L:=by
      by_contra h;rw [if_neg h] at h1;norm_num at h1
     exact ⟨ab,ax,b1⟩
    ·rintro ⟨ab,ax,b1⟩
     exact ⟨ab,by rw [a2 r s ax.symm,if_pos b1]⟩
   rw [heq];exact db
  have c5: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0->
    (R.filter (fun t=>inner ℝ (u r) (u t)=1/\inner ℝ (u s) (u t)=1)).card≤4:=
   fun r hr s hs _ h0=>
    bh S V u v0 c3 ay a2 cy cr r s
     (mem_filter.mp hr).2 (mem_filter.mp hs).2 h0
  obtain ⟨m0,cj,a,b,hab,cx,br,c0⟩:=bW R u bn bs b2 ca c6 a1 c5
  let G:SimpleGraph (Fin m0):=
   {Adj:=fun x y=> ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x)
    symm:=⟨fun x y ⟨r,h⟩=>⟨r,h.symm⟩⟩
    loopless:=⟨fun x ⟨r,h⟩=>by rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩<;>exact hab r (h1.trans h2.symm)⟩}
  have hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x):=
   fun _ _=>Iff.rfl
  have cb:G.Connected:=bi R da u b2 a b br c0 G hG
  exact ⟨m0,cj,a,b,G,hab,cx,br,c0,hG,cb⟩
end o
namespace o
open Finset
theorem coords {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m:ℕ} {ι:Type} [Fintype ι]
  (dim:Module.finrank ℝ E=22) (hm:m≤22)
  (v:E) (u:ι->E) (a b:ι->Fin m) (ab: ∀r,a r≠b r)
  (vv:inner ℝ v v=22) (vu: ∀r,inner ℝ v (u r)=2)
  (gram: ∀r s,inner ℝ (u r) (u s)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):
  ∃e:E≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m⊕Fin (22-m)),(∀i,e v i=1)/\ ∀r x,inner ℝ (u r) x=e x (.inl (a r))+e x (.inl (b r)):=by
 classical
 let I:=Fin m⊕Fin (22-m)
 let one:EuclideanSpace ℝ I:=WithLp.toLp 2 (fun _=>(1:ℝ))
 let root:ι->EuclideanSpace ℝ I:=fun r=>WithLp.toLp 2
  (Sum.elim (fun i=>if i=a r\/i=b r then (1:ℝ) else 0) (fun _=>0))
 have count:Fintype.card I=22:=by
  simp only [I,Fintype.card_sum,Fintype.card_fin]
  omega
 have a1 (r:ι) (x:EuclideanSpace ℝ I):
   inner ℝ (root r) x=x (.inl (a r))+x (.inl (b r)):=by
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  simp only [root,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero,RCLike.inner_apply,conj_trivial,mul_ite,mul_one,mul_zero]
  have he:(univ.filter (fun i=>i=a r\/i=b r))={a r,b r}:=by ext;simp
  rw [<-sum_filter,he,sum_pair (ab r)]
 let src:Option ι->E:=fun i=>Option.elim i v u
 let dst:Option ι->EuclideanSpace ℝ I:=fun i=>Option.elim i one root
 have a2:Module.finrank ℝ E=Module.finrank ℝ (EuclideanSpace ℝ I):=by
  rw [dim,finrank_euclideanSpace,count]
 have equal (i j:Option ι):inner ℝ (src i) (src j)=inner ℝ (dst i) (dst j):=by
  cases i<;>cases j
  ·change inner ℝ v v=inner ℝ one one
   rw [vv,PiLp.inner_apply]
   simp [one,count]
  ·rename_i r
   change inner ℝ v (u r)=inner ℝ one (root r)
   rw [vu,real_inner_comm (root r) one,a1]
   norm_num [one]
  ·rename_i r
   change inner ℝ (u r) v=inner ℝ (root r) one
   rw [real_inner_comm v (u r),vu,a1]
   norm_num [one]
  ·rename_i r s
   change inner ℝ (u r) (u s)=inner ℝ (root r) (root s)
   rw [gram,PiLp.inner_apply,Fintype.sum_sum_type]
   simp only [root,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero,RCLike.inner_apply,conj_trivial,mul_zero]
   apply sum_congr rfl
   intro i _
   rw [mul_comm]
 obtain ⟨e,he⟩:=Seed136Frame.match_gram src dst a2 equal
 refine ⟨e, ?_, ?_⟩
 ·intro i
  rw [show e v=one from he none]
 ·intro r x
  rw [<-e.inner_map_map,show e (u r)=root r from he (some r),a1]
abbrev a4 (m:ℕ):=Fin m⊕Fin (22-m)
def a3 {m:ℕ} (A B:Finset (Fin m)):a4 m->ℤ:=Sum.elim (fun i=>if i∈A then 1 else-1) (fun _=>(B.card:ℤ)-A.card)
theorem e3 {m:ℕ} (hm:m=21\/m=22)
  (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m)
  (G:SimpleGraph (Fin m))
  (adj: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (conn:G.Connected) (A B:Finset (Fin m)) (i:Fin m)
  (walk: ∀(x:Fin m) (w:G.Walk x i),(-1:ℝ)^w.length=if x∈A then (1:ℝ) else-1)
  (a1:m=21->(∑j,a3 A B j)=0)
  (y:a4 m->ℝ) (d:ℕ) (mass: ∑j,y j=d)
  (edge: ∀r, ∃k:ℤ,y (.inl (a r))+y (.inl (b r))=k):
  ∃(t:ℝ) (z:a4 m->ℤ), |t| ≤1/2/\ ∀j,y j=(z j:ℝ)+t*a3 A B j:=by
 let t:=y (.inl i)-(round (y (.inl i)):ℝ)
 have left (j:Fin m): ∃k:ℤ,y (.inl j)-t*a3 A B (.inl j)=k:=by
  obtain ⟨w⟩:=conn j i
  obtain ⟨k,h⟩:=av R a b G adj (fun l=>y (.inl l)) edge w
  refine ⟨k+round (y (.inl i))*a3 A B (.inl j), ?_⟩
  rw [walk j w] at h
  simp only [a3,Sum.elim_inl,t]
  split_ifs at h⊢ <;>push_cast<;>linarith
 choose k hk using left
 have all (j:a4 m): ∃n:ℤ,y j-t*a3 A B j=n:=by
  cases j with
  | inl l=>exact ⟨_,hk l⟩
  | inr l=>
   have a2:m=21:=by have:=l.isLt;omega
   have total: ∑j,(y j-t*a3 A B j)=(d:ℝ):=by
    rw [sum_sub_distrib,mass,<-mul_sum,<-Int.cast_sum,a1 a2]
    simp
   rw [Fintype.sum_sum_type,sum_congr rfl (fun j _=>hk j)] at total
   have single:(univ:Finset (Fin (22-m)))={l}:=by
    ext x
    simp only [mem_univ,mem_singleton,true_iff]
    exact Fin.ext (by omega)
   rw [single,sum_singleton] at total
   refine ⟨(d:ℤ)- ∑j,k j, ?_⟩
   push_cast
   linarith
 choose z hz using all
 exact ⟨t,z,abs_sub_round _,fun j=>by linarith [hz j]⟩
end o
namespace o
open Finset
private theorem aj {ι:Type} [Fintype ι] (x y:EuclideanSpace ℝ ι):inner ℝ x y= ∑i,x i*y i:=by
 rw [PiLp.inner_apply]
 exact sum_congr rfl fun i _=>by simp [mul_comm]
set_option maxHeartbeats 2800000 in
theorem de
  (S:Finset (Finset (Fin 157))) (bs:S.card=135)
  (c2: ∀b∈S,b.card=13)
  (c0: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (c1: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (cj: ∀x,u x∈V)
  (ab: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (c6: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (_hsum_L: ∀L∈S, ∑x∈L,u x=v0)
  (ax: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (c3: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  {m0:ℕ} (size:m0=20) (hv:v0∈V) (vv:inner ℝ v0 v0=22)
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (bz: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (bn:G.Connected)
  (dim:Module.finrank ℝ V=22)
  (A B:Finset (Fin m0)) (i:Fin m0)
  (cover:A∪B=univ) (a1:Disjoint A B)
  (walk: ∀(x:Fin m0) (w:G.Walk x i),(-1:ℝ)^w.length=if x∈A then (1:ℝ) else-1)
  (cross: ∀r,(a r∈A/\b r∈B)\/(a r∈B/\b r∈A))
  (b2: |(A.card:ℤ)-B.card| =2):False:=by
 classical
 subst m0
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 let m:=20
 let v:=v0
 have hu:=cj
 have vu:=ax
 have diag:=ab
 have off:=c6
 let U:Fin 157->V:=fun x=>⟨u x,hu x⟩
 let v':V:=⟨v,hv⟩
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 have root (r:{r//r∈R}):inner ℝ v' (U r.val)=2:=by
  change inner ℝ v (u r.val)=2
  rw [vu,(mem_filter.mp r.property).2]
  norm_num
 obtain ⟨e,ev,edge⟩:=coords dim (show m≤22 by decide) v' (fun r:{r//r∈R}=>U r.val) a b hab vv root bz
 let Y:Fin 157->a4 m->ℝ:=fun x j=>e (U x) j
 have pair (x y:Fin 157):(∑j,Y x j*Y y j)=inner ℝ (u x) (u y):=by
  exact (aj (e (U x)) (e (U y))).symm.trans (e.inner_map_map (U x) (U y))
 have ca (x y:Fin 157): ∃k:ℤ,inner ℝ (u x) (u y)=k:=by
  by_cases h:x=y
  ·subst y
   exact ⟨(d x:ℤ),by rw [diag];simp [d]⟩
  rw [off x y h]
  split
  ·exact ⟨1,by norm_num⟩
  ·exact ⟨0,by norm_num⟩
 have mass (x:Fin 157): ∑j,Y x j=(d x:ℝ):=by
  have h:=e.inner_map_map v' (U x)
  rw [aj] at h
  simp_rw [ev,one_mul] at h
  exact h.trans (vu x)
 have norm (x:Fin 157): ∑j,(Y x j)^2=(d x:ℝ):=by
  simp_rw [sq]
  exact (pair x x).trans (diag x)
 have edges (x:Fin 157) (r:{r//r∈R}):
   ∃k:ℤ,Y x (.inl (a r))+Y x (.inl (b r))=k:=by
  obtain ⟨k,hk⟩:=ca r.val x
  exact ⟨k,(edge r (U x)).symm.trans hk⟩
 have left: ∑j:Fin m,a3 A B (.inl j)=(A.card:ℤ)-B.card:=by
  rw [<-cover,sum_union a1]
  have ha: ∀j∈A,a3 A B (.inl j)=1:=fun j hj=>by simp [a3,hj]
  have hb: ∀j∈B,a3 A B (.inl j)= -1:=fun j hj=>by
   have no:j∉A:=fun ha=>disjoint_left.mp a1 ha hj
   simp [a3,no]
  rw [sum_congr rfl ha,sum_congr rfl hb,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring
 obtain ⟨σ,pm,sig⟩: ∃σ:ℤ,(σ=1\/σ= -1)/\σ*((A.card:ℤ)-B.card)=2:=by
  by_cases h:(A.card:ℤ)-B.card<0
  ·rw [abs_of_neg h] at b2
   exact ⟨-1,Or.inr rfl,by linarith⟩
  rw [abs_of_nonneg (not_lt.mp h)] at b2
  exact ⟨1,Or.inl rfl,by linarith⟩
 let s:Fin m->ℤ:=fun j=>σ*a3 A B (.inl j)
 have ay: ∑j,s j=2:=by unfold s;rw [<-mul_sum,left,sig]
 have sign (j):s j=1\/s j= -1:=by
  simp only [s,a3,Sum.elim_inl]
  rcases pm with h|h<;>rw [h]<;>split<;>norm_num
 let g:EuclideanSpace ℝ (a4 m):=
  WithLp.toLp 2 (Sum.elim (fun j:Fin m=>(s j:ℝ)/10) (fun _=>(1:ℝ)))
 let W:V:=e.symm g
 have a2 (x:V):inner ℝ W x= ∑j,g j*e x j:=by
  rw [<-e.inner_map_map W x,aj]
  simp [W]
 have wv:inner ℝ W v'=11/5:=by
  rw [a2,Fintype.sum_sum_type]
  simp only [ev,mul_one,g,Sum.elim_inl,Sum.elim_inr]
  rw [<-sum_div,<-Int.cast_sum,ay]
  norm_num [m]
 have ww:inner ℝ W W=11/5:=by
  have term (j):(s j:ℝ)/10*((s j:ℝ)/10)=1/100:=by
   rcases sign j with h|h<;>rw [h]<;>norm_num
  rw [a2,Fintype.sum_sum_type]
  simp only [W,LinearIsometryEquiv.apply_symm_apply,g,WithLp.ofLp_toLp,Sum.elim_inl,Sum.elim_inr,term]
  norm_num [m]
 have cb (x) (hx:(S.filter (x∈ ·)).card=11):inner ℝ W.val (u x)=0:=by
  let t:{r//r∈R}:=⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have opposite:s (a t)+s (b t)=0:=by
   rcases cross t with ⟨h1,h2⟩|⟨h1,h2⟩
   ·have out:b t∉A:=fun h=>disjoint_left.mp a1 h h2
    simp [s,a3,h1,out]
   ·have out:a t∉A:=fun h=>disjoint_left.mp a1 h h1
    simp [s,a3,h2,out]
  change inner ℝ W (U t.val)=0
  rw [real_inner_comm,edge]
  simp only [W,LinearIsometryEquiv.apply_symm_apply,g,WithLp.ofLp_toLp,Sum.elim_inl]
  rw [<-add_div,<-Int.cast_add,opposite]
  norm_num
 apply ef S bs c2 c0 c1 V u v ab ax c3 hv vv total
  W.val W.property (wv.trans ww.symm) cb ww
 intro x dx cr
 let t:=Y x (.inl i)-(round (Y x (.inl i)):ℝ)
 have br (j:Fin m): ∃k:ℤ,Y x (.inl j)-t*a3 A B (.inl j)=k:=by
  obtain ⟨p⟩:=bn j i
  obtain ⟨k,h⟩:=av R a b G hG (fun l=>Y x (.inl l)) (edges x) p
  refine ⟨k+round (Y x (.inl i))*a3 A B (.inl j), ?_⟩
  rw [walk j p] at h
  simp only [a3,Sum.elim_inl,t]
  split_ifs at h⊢ <;>push_cast<;>linarith
 choose z hz using br
 let L:=fun j=>Y x (.inl j)
 let P:=fun j:Fin 2=>Y x (.inr j)
 have hg: ∀j,L j=(z j:ℝ)+((σ:ℝ)*t)*s j:=by
  intro j
  unfold L s
  rw [Int.cast_mul]
  rcases pm with h|h<;>rw [h]<;>push_cast<;>linarith [hz j]
 have c5: |(σ:ℝ)*t| ≤1/2:=by
  have ht: |t| ≤1/2:=abs_sub_round _
  rcases pm with h|h<;>simpa [h] using ht
 have ms:(∑j,L j)+P 0+P 1=((dx:ℤ):ℝ):=by
  have h:=mass x
  rw [Fintype.sum_sum_type] at h
  change (∑j,L j)+(∑j,P j)=(dx:ℝ) at h
  rw [Fin.sum_univ_two] at h
  rw [add_assoc,Int.cast_natCast]
  exact h
 have ns:(∑j,(L j)^2)+(P 0)^2+(P 1)^2=((dx:ℤ):ℝ):=by
  have h:=norm x
  rw [Fintype.sum_sum_type] at h
  change (∑j,(L j)^2)+(∑j,(P j)^2)=(dx:ℝ) at h
  rw [Fin.sum_univ_two] at h
  rw [add_assoc,Int.cast_natCast]
  exact h
 simp_rw [hg] at ms ns
 obtain ⟨n,hn,b1⟩:=b8.column s z ((σ:ℝ)*t) (P 0) (P 1) dx
  (by simp [m]) sign ay (by omega) c5 ms ns
 simp_rw [<-hg] at b1
 refine ⟨n,hn,?_⟩
 change 10*inner ℝ W (U x)=(n:ℝ)
 rw [a2,Fintype.sum_sum_type,<-b1]
 simp only [g,Sum.elim_inl,Sum.elim_inr,one_mul]
 change 10*((∑j,(s j:ℝ)/10*L j)+ ∑j,P j)= _
 rw [Fin.sum_univ_two,mul_add,mul_sum]
 congr 1
 exact sum_congr rfl fun _ _=>by ring
end o
namespace o
open Finset
theorem bM
  (S:Finset (Finset (Fin 157))) (_hcard:S.card=135)
  (_hsize: ∀b∈S,b.card=13)
  (_hmeet: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (_hno12: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (ay: ∀x,u x∈V)
  (_hdiag: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (_hsum_all: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (ab: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (_htight: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  {m0:ℕ}
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (a2: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (hv:v0∈V) (b1:inner ℝ v0 v0=22)
  (res: ∀w∈V,inner ℝ w v0=inner ℝ w w->(∀x,(S.filter (x∈ ·)).card=11->inner ℝ w (u x)=0)->153*inner ℝ w w≤376):
  ∃y:Fin m0->ℝ,153*(∑i,(y i*y i-2*y i+1))≤153*(m0:ℝ)-2990/\ ∀s:Fin m0->ℝ,(∀r,s (a r)+s (b r)=0)-> ∑i,s i*y i=0:=by
 classical
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 let T:({r//r∈R}->ℝ)→ₗ[ℝ] EuclideanSpace ℝ (Fin 157):=
  {toFun:=fun c=> ∑r,c r•u r.val
   map_add':=by intros;simp [add_smul,sum_add_distrib]
   map_smul':=by intros;simp [smul_sum,mul_smul]}
 let W:=LinearMap.range T
 let p:=W.starProjection v0
 have hp:p∈W:=W.starProjection_apply_mem v0
 obtain ⟨c,hc⟩:=(show ∃c,T c=p from hp)
 change ∑r,c r•u r.val=p at hc
 have ax:p∈V:=by
  rw [<-hc]
  exact V.sum_mem fun r _=>V.smul_mem _ (ay _)
 have a1:=(Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal v0)
 have po:inner ℝ (v0-p) p=0:=a1 p hp
 have proj:inner ℝ (v0-p) v0=inner ℝ (v0-p) (v0-p):=by
  rw [inner_sub_right,po,sub_zero]
 have b2 (x:Fin 157) (hx:(S.filter (x∈ ·)).card=11):
   inner ℝ (v0-p) (u x)=0:=by
  apply a1
  let r:{r//r∈R}:=⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  refine ⟨fun i=>if i=r then 1 else 0, ?_⟩
  simp [T,ite_smul,r]
 have bound:=res _ (V.sub_mem hv ax) proj b2
 let y:Fin m0->ℝ:=fun i=> ∑r,if i=a r\/i=b r then c r else 0
 have norm:inner ℝ p p= ∑i,y i*y i:=by
  rw [<-hc]
  exact an R u a b a2 c c
 have mass: ∑i,y i=inner ℝ v0 p:=by
  unfold y
  rw [sum_comm,<-hc,inner_sum]
  apply sum_congr rfl
  intro r _
  have hr:=(mem_filter.mp r.property).2
  rw [inner_smul_right,ab,hr]
  have he:(univ.filter fun i=>i=a r\/i=b r)={a r,b r}:=by ext;simp
  rw [<-sum_filter,he,sum_pair (hab r)]
  norm_num
  ring
 refine ⟨y, ?_, ?_⟩
 ·rw [sum_add_distrib,sum_sub_distrib,<-mul_sum,<-norm,mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [inner_sub_left] at po
  rw [<-proj,inner_sub_left,b1,real_inner_comm v0 p] at bound
  linarith
 ·intro s hs
  unfold y
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  have he:(univ.filter fun i=>i=a r\/i=b r)={a r,b r}:=by ext;simp
  simp_rw [mul_ite,mul_zero]
  rw [<-sum_filter,he,sum_pair (hab r),<-add_mul,hs,zero_mul]
theorem dk
  (S:Finset (Finset (Fin 157))) (ab:S.card=135)
  (bn: ∀b∈S,b.card=13)
  (b1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (b2: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (bs: ∀x,u x∈V)
  (ax: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (a1: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (br: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (a2: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  {m0:ℕ}
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (ay: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (hv:v0∈V) (bz:inner ℝ v0 v0=22)
  (res: ∀w∈V,inner ℝ w v0=inner ℝ w w->(∀x,(S.filter (x∈ ·)).card=11->inner ℝ w (u x)=0)->153*inner ℝ w w≤376):20≤ m0:=by
 obtain ⟨y,h,_⟩:=bM S ab bn b1 b2 V u v0 bs ax a1 br a2 a b hab ay hv bz res
 have err:0≤ ∑i,(y i*y i-2*y i+1):=
  sum_nonneg fun i _=>by nlinarith [sq_nonneg (y i-1)]
 by_contra! small
 have:(m0:ℝ)≤19:=by exact_mod_cast (show m0≤19 by omega)
 linarith
theorem dj
  (S:Finset (Finset (Fin 157))) (bz:S.card=135)
  (c5: ∀b∈S,b.card=13)
  (c2: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (c3: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (cr: ∀x,u x∈V)
  (c0: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (b2: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (c6: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (bs: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  {m0:ℕ}
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (c1: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (hv:v0∈V) (cx:inner ℝ v0 v0=22)
  (res: ∀w∈V,inner ℝ w v0=inner ℝ w w->(∀x,(S.filter (x∈ ·)).card=11->inner ℝ w (u x)=0)->153*inner ℝ w w≤376)
  (hm:m0=20\/m0=21\/m0=22)
  (A0 B0:Finset (Fin m0))
  (ay:A0∪B0=univ) (ab:Disjoint A0 B0)
  (ca: ∀r,(a r∈A0/\b r∈B0)\/(a r∈B0/\b r∈A0)):(A0.card+B0.card=20/\9≤A0.card/\A0.card≤11)\/(A0.card+B0.card=21/\8≤A0.card/\A0.card≤13)\/
  (A0.card+B0.card=22/\8≤A0.card/\A0.card≤14):=by
 classical
 obtain ⟨y,h,cb⟩:=bM S bz c5 c2 c3 V u v0 cr c0 b2 c6 bs a b hab c1 hv cx res
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 let a1:Fin m0->ℝ:=fun i=>if i∈A0 then 1 else-1
 have br: ∀i:Fin m0,a1 i*a1 i=1:=fun i=>by simp only [a1];split_ifs<;>norm_num
 have b1: ∀r:{r//r∈R},a1 (a r)+a1 (b r)=0:=fun r=>by
  rcases ca r with ⟨ha,hb⟩ | ⟨ha,hb⟩
  ·have cj:b r∉A0:=fun h=>disjoint_left.mp ab h hb
   simp [a1,ha,cj]
  ·have ax:a r∉A0:=fun h=>disjoint_left.mp ab h ha
   simp [a1,ax,hb]
 have cy:A0.card+B0.card=m0:=by
  have hc:=congrArg Finset.card ay
  rw [card_union_of_disjoint ab,card_univ,Fintype.card_fin] at hc;omega
 let p:ℤ:=(A0.card:ℤ)
 let q:ℤ:=(B0.card:ℤ)
 have bn: ∑i:Fin m0,a1 i=((p-q:ℤ):ℝ):=by
  rw [<-ay,sum_union ab]
  have hA: ∑i∈A0,a1 i=(A0.card:ℝ):=by
   have h1: ∀i∈A0,a1 i=1:=fun i hi=>by simp [a1,hi]
   rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one]
  have hB: ∑i∈B0,a1 i= -(B0.card:ℝ):=by
   have h1: ∀i∈B0,a1 i= -1:=fun i hi=>by
    have ax:i∉A0:=fun h=>disjoint_left.mp ab h hi;simp [a1,ax]
   rw [sum_congr rfl h1,sum_const,nsmul_eq_mul];ring
  rw [hA,hB];simp only [p,q];push_cast;ring
 have hz:=cb a1 b1
 have test (t:ℝ):0≤(∑i,(y i*y i-2*y i+1))-
   2*t*((p-q:ℤ):ℝ)+(m0:ℝ)*t^2:=by
  have nn:0≤ ∑i,((y i*y i-2*y i+1)+2*t*(a1 i*y i)-
    2*t*a1 i+t^2):=by
   apply sum_nonneg
   intro i _
   nlinarith [sq_nonneg (y i-1+t*a1 i),
    congrArg (fun x:ℝ=>t^2*x) (br i)]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,<-mul_sum,hz,<-mul_sum,bn,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at nn
  linarith
 rcases hm with hm|hm|hm
 ·have both:(-4:ℝ)<((p-q:ℤ):ℝ)/\((p-q:ℤ):ℝ)<4:=by
   have a2:(m0:ℝ)=20:=by exact_mod_cast hm
   rw [a2] at h
   have l:=test (-1/5)
   have r:=test (1/5)
   rw [a2] at l r
   norm_num at l r h⊢
   constructor<;>linarith
  have: -4<p-q/\p-q<4:=by exact_mod_cast both
  unfold p q at this
  omega
 ·have both:(-7:ℝ)<((p-q:ℤ):ℝ)/\((p-q:ℤ):ℝ)<7:=by
   have a2:(m0:ℝ)=21:=by exact_mod_cast hm
   rw [a2] at h
   have l:=test (-1/3)
   have r:=test (1/3)
   rw [a2] at l r
   norm_num at l r h⊢
   constructor<;>linarith
  have: -7<p-q/\p-q<7:=by exact_mod_cast both
  unfold p q at this
  omega
 ·have both:(-8:ℝ)<((p-q:ℤ):ℝ)/\((p-q:ℤ):ℝ)<8:=by
   have a2:(m0:ℝ)=22:=by exact_mod_cast hm
   rw [a2] at h
   have l:=test (-4/11)
   have r:=test (4/11)
   rw [a2] at l r
   norm_num at l r h⊢
   constructor<;>linarith
  have: -8<p-q/\p-q<8:=by exact_mod_cast both
  unfold p q at this
  omega
end o
namespace o
open Finset
open scoped BigOperators
lemma aX {m0:ℕ}
  (G:SimpleGraph (Fin m0)) (bz:G.Connected) (i0:Fin m0)
  (ay: ∀(v:Fin m0) (w:G.Walk v v), ¬Odd w.length):
  ∃A0 B0:Finset (Fin m0),i0∈A0/\A0∪B0=univ/\Disjoint A0 B0/\(∀x y:Fin m0,G.Adj x y->(x∈A0/\y∈B0)\/(x∈B0/\y∈A0))/\(∀(x:Fin m0) (w:G.Walk x i0),(-1:ℝ)^w.length=if x∈A0 then (1:ℝ) else-1):=by
 classical
 let A0:Finset (Fin m0):=univ.filter (fun v=> ∃w:G.Walk i0 v,Even w.length)
 let B0:Finset (Fin m0):=univ.filter (fun v=> ¬ ∃w:G.Walk i0 v,Even w.length)
 have c5:i0∈A0:=mem_filter.mpr ⟨mem_univ _,SimpleGraph.Walk.nil,by simp⟩
 have c1:A0∪B0=univ:=by
  ext v;simp only [A0,B0,mem_union,mem_filter,mem_univ,true_and];tauto
 have c2:Disjoint A0 B0:=
  disjoint_left.mpr fun v h1 h2=>(mem_filter.mp h2).2 (mem_filter.mp h1).2
 have bs: ∀x y:Fin m0,G.Adj x y->(x∈A0/\y∈B0)\/(x∈B0/\y∈A0):=by
  intro x y bn
  by_cases hx:x∈A0
  ·left
   refine ⟨hx,mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
   rintro ⟨wy,c6⟩
   obtain ⟨wx,ax⟩:=(mem_filter.mp hx).2
   let a2:G.Walk i0 i0:=(wx.concat bn).append wy.reverse
   have hlen:a2.length=wx.length+1+wy.length:=by
    simp [a2,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_concat,SimpleGraph.Walk.length_reverse]
   have c3:Odd a2.length:=by
    rcases ax with ⟨a,ha⟩;rcases c6 with ⟨b,hb⟩
    exact ⟨a+b,by omega⟩
   exact ay i0 a2 c3
  ·right
   have b2:x∈B0:=mem_filter.mpr ⟨mem_univ _,fun h=>hx (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
   refine ⟨b2,mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
   obtain ⟨wx⟩:=bz i0 x
   have c0:Odd wx.length:=by
    rcases Nat.even_or_odd wx.length with a1 | ab
    ·exact absurd ⟨wx,a1⟩ (mem_filter.mp b2).2
    ·exact ab
   refine ⟨wx.concat bn, ?_⟩
   rw [SimpleGraph.Walk.length_concat]
   rcases c0 with ⟨a,ha⟩
   exact ⟨a+1,by omega⟩
 have br: ∀(x:Fin m0) (w:G.Walk x i0),
   (-1:ℝ)^w.length=if x∈A0 then (1:ℝ) else-1:=by
  intro x w
  by_cases hx:x∈A0
  ·rw [if_pos hx]
   obtain ⟨wx,ax⟩:=(mem_filter.mp hx).2
   have b1:=ay i0 (wx.append w)
   rw [SimpleGraph.Walk.length_append] at b1
   have a1:Even w.length:=by
    rcases Nat.even_or_odd w.length with h | h
    ·exact h
    ·exfalso
     rcases ax with ⟨a,ha⟩;rcases h with ⟨b,hb⟩
     exact b1 ⟨a+b,by omega⟩
   exact a1.neg_one_pow
  ·rw [if_neg hx]
   have hnot: ¬Even w.length:=fun a1=>
    hx (mem_filter.mpr ⟨mem_univ _,w.reverse,by rw [SimpleGraph.Walk.length_reverse];exact a1⟩)
   have ab:Odd w.length:=(Nat.even_or_odd w.length).resolve_left hnot
   exact ab.neg_one_pow
 exact ⟨A0,B0,c5,c1,c2,bs,br⟩
lemma aY {m0:ℕ}
  (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m0) (hab: ∀r,a r≠b r)
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x))
  (ax:G.Connected)
  (A0:Finset (Fin m0)) (i0:Fin m0) (_hi0:i0∈A0)
  (ab: ∀(x:Fin m0) (w:G.Walk x i0),(-1:ℝ)^w.length=if x∈A0 then (1:ℝ) else-1)
  (z:Fin m0->ℝ)
  (hz: ∑i:Fin m0,z i*(if i∈A0 then (1:ℝ) else-1)=0):
  ∃c:{r//r∈R}->ℝ, ∀t:Fin m0,(∑r:{r//r∈R},if t=a r\/t=b r then c r else 0)=z t:=by
 classical
 have hex: ∀i:Fin m0, ∃c:{r//r∈R}->ℝ, ∀t:Fin m0,
   (∑r:{r//r∈R},if t=a r\/t=b r then c r else 0)=(if t=i then (1:ℝ) else 0)-(if i∈A0 then (1:ℝ) else-1)*(if t=i0 then (1:ℝ) else 0):=by
  intro i
  obtain ⟨w⟩:=ax i i0
  obtain ⟨c,hc⟩:=aC R a b hab G hG w
  refine ⟨c,fun t=> ?_⟩
  rw [hc t,ab i w]
 choose a1 ay using hex
 refine ⟨fun r=> ∑i:Fin m0,z i*a1 i r,fun t=> ?_⟩
 have h1: ∀r:{r//r∈R},(if t=a r\/t=b r then ∑i:Fin m0,z i*a1 i r else 0)=
   ∑i:Fin m0,z i*(if t=a r\/t=b r then a1 i r else 0):=fun r=>by
  split_ifs
  ·rfl
  ·simp
 simp_rw [h1]
 rw [sum_comm]
 have h2: ∀i:Fin m0,(∑r:{r//r∈R},z i*(if t=a r\/t=b r then a1 i r else 0))=
   (if i=t then z t else 0)-(z i*(if i∈A0 then (1:ℝ) else-1))*(if t=i0 then (1:ℝ) else 0):=fun i=>by
  rw [<-mul_sum,ay i t]
  by_cases a2:i=t
  ·subst a2;rw [if_pos rfl,if_pos rfl];ring
  ·rw [if_neg a2,if_neg (Ne.symm a2)];ring
 simp_rw [h2,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,<-sum_mul,hz,zero_mul,sub_zero]
lemma bX
  (S:Finset (Finset (Fin 157)))
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (eM:Module.finrank ℝ V=22)
  (eJ: ∀x,u x∈V)
  (eC:v0∈V)
  (dy: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (dr:inner ℝ v0 v0=22)
  {m0:ℕ} (c3:m0=23)
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (ab: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (bs:G.Connected)
  (A0 B0:Finset (Fin m0)) (i0:Fin m0) (ax:i0∈A0)
  (dm:A0∪B0=univ) (a2:Disjoint A0 B0)
  (ew: ∀r,(a r∈A0/\b r∈B0)\/(a r∈B0/\b r∈A0))
  (b2: ∀(x:Fin m0) (w:G.Walk x i0),(-1:ℝ)^w.length=if x∈A0 then (1:ℝ) else-1):False:=by
 classical
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 let W:Submodule ℝ (EuclideanSpace ℝ (Fin 157)):=Submodule.span ℝ (u '' (R:Set (Fin 157)))
 have bz:W≤V:=Submodule.span_le.mpr (by rintro _ ⟨x, _,rfl⟩;exact eJ x)
 let a1:Fin m0->ℝ:=fun i=>if i∈A0 then 1 else-1
 have c0: ∀i:Fin m0,a1 i*a1 i=1:=fun i=>by simp only [a1];split_ifs<;>norm_num
 have c6: ∀r:{r//r∈R},a1 (a r)+a1 (b r)=0:=fun r=>by
  rcases ew r with ⟨ha,hb⟩ | ⟨ha,hb⟩
  ·have eF:b r∉A0:=fun h=>disjoint_left.mp a2 h hb
   simp [a1,ha,eF]
  ·have b1:a r∉A0:=fun h=>disjoint_left.mp a2 h ha
   simp [a1,b1,hb]
 have dv: ∀j:{j:Fin m0//j≠i0}, ∃c:{r//r∈R}->ℝ, ∀t:Fin m0,
   (∑r:{r//r∈R},if t=a r\/t=b r then c r else 0)=(if t=j.1 then (1:ℝ) else 0)-a1 j.1*(if t=i0 then (1:ℝ) else 0):=by
  intro j
  apply aY R a b hab G hG bs A0 i0 ax b2
  change ∑t:Fin m0,((if t=j.1 then (1:ℝ) else 0)-a1 j.1*(if t=i0 then (1:ℝ) else 0))*a1 t=0
  have h1: ∀t:Fin m0,((if t=j.1 then (1:ℝ) else 0)-a1 j.1*(if t=i0 then (1:ℝ) else 0))*a1 t=
    (if t=j.1 then a1 j.1 else 0)-(if t=i0 then a1 j.1*a1 i0 else 0):=fun t=>by
   by_cases h1:t=j.1<;>by_cases h2:t=i0
   ·exact absurd (h1.symm.trans h2) j.2
   ·subst h1;simp [h2]
   ·subst h2;simp [h1]
   ·simp [h1,h2]
  simp_rw [h1,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
  simp [a1,ax]
 choose cj eE using dv
 let wj:{j:Fin m0//j≠i0}->EuclideanSpace ℝ (Fin 157):=fun j=>
  ∑r:{r//r∈R},cj j r•u r.1
 have ep: ∀j,wj j∈W:=fun j=>
  W.sum_mem fun r _=>W.smul_mem _ (Submodule.subset_span ⟨r.1,r.2,rfl⟩)
 have db:LinearIndependent ℝ (fun j:{j:Fin m0//j≠i0}=>(⟨wj j,ep j⟩:W)):=by
  rw [Fintype.linearIndependent_iff]
  intro g hg j0
  have eD:(∑j:{j:Fin m0//j≠i0},g j•wj j)=0:=by
   have:=congrArg Subtype.val hg;simpa using this
  have du:(∑j:{j:Fin m0//j≠i0},g j•wj j)=
    ∑r:{r//r∈R},(∑j:{j:Fin m0//j≠i0},g j*cj j r)•u r.1:=by
   simp only [wj,smul_sum,smul_smul]
   rw [sum_comm]
   exact sum_congr rfl fun r _=>by rw [Finset.sum_smul]
  have h0:inner ℝ (∑r:{r//r∈R},(∑j:{j:Fin m0//j≠i0},g j*cj j r)•u r.1)
    (∑r:{r//r∈R},(∑j:{j:Fin m0//j≠i0},g j*cj j r)•u r.1)=0:=by
   rw [<-du,eD,inner_zero_left]
  rw [an R u a b ab] at h0
  have dd: ∀t∈(univ:Finset (Fin m0)),(0:ℝ)≤
    (∑r:{r//r∈R},if t=a r\/t=b r then ∑j,g j*cj j r else 0)*(∑s:{s//s∈R},if t=a s\/t=b s then ∑j,g j*cj j s else 0):=
   fun _ _=>mul_self_nonneg _
  have eI:=(sum_eq_zero_iff_of_nonneg dd).mp h0 j0.1 (mem_univ _)
  have hzero:(∑r:{r//r∈R},if j0.1=a r\/j0.1=b r then ∑j,g j*cj j r else 0)=0:=mul_self_eq_zero.mp eI
  have heval:(∑r:{r//r∈R},if j0.1=a r\/j0.1=b r then ∑j,g j*cj j r else 0)=
    g j0:=by
   have h1: ∀r:{r//r∈R},(if j0.1=a r\/j0.1=b r then ∑j,g j*cj j r else 0)= ∑j:{j:Fin m0//j≠i0},g j*(if j0.1=a r\/j0.1=b r then cj j r else 0):=
    fun r=>by split_ifs<;>simp
   simp_rw [h1]
   rw [sum_comm]
   have h2: ∀j:{j:Fin m0//j≠i0},(∑r:{r//r∈R},g j*(if j0.1=a r\/j0.1=b r then cj j r else 0))=
     if j=j0 then g j0 else 0:=fun j=>by
    rw [<-mul_sum,eE j j0.1,if_neg j0.2,mul_zero,sub_zero]
    by_cases ay:j=j0
    ·subst ay;simp
    ·have eG:j0.1≠j.1:=fun h=>ay (Subtype.ext h.symm)
     simp [ay,eG]
   simp_rw [h2,sum_ite_eq',mem_univ,if_true]
  linarith
 have cr:W=V:=by
  have eL:Fintype.card {j:Fin m0//j≠i0}=22:=by
   rw [Fintype.card_subtype]
   have heq:(univ.filter (fun j:Fin m0=>j≠i0))=univ.erase i0:=by
    ext j;simp [mem_erase]
   rw [heq,card_erase_of_mem (mem_univ i0),card_univ,Fintype.card_fin];omega
  have eU:22≤Module.finrank ℝ W:=by
   have:=db.fintype_card_le_finrank;omega
  have hle:Module.finrank ℝ W≤Module.finrank ℝ V:=Submodule.finrank_mono bz
  exact Submodule.eq_of_le_of_finrank_eq bz (by omega)
 let p:ℤ:=(A0.card:ℤ)
 let q:ℤ:=(B0.card:ℤ)
 have br: ∑i:Fin m0,a1 i=((p-q:ℤ):ℝ):=by
  rw [<-dm,sum_union a2]
  have hA: ∑i∈A0,a1 i=(A0.card:ℝ):=by
   have h1: ∀i∈A0,a1 i=1:=fun i hi=>by simp [a1,hi]
   rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one]
  have hB: ∑i∈B0,a1 i= -(B0.card:ℝ):=by
   have h1: ∀i∈B0,a1 i= -1:=fun i hi=>by
    have b1:i∉A0:=fun h=>disjoint_left.mp a2 h hi
    simp [a1,b1]
   rw [sum_congr rfl h1,sum_const,nsmul_eq_mul];ring
  rw [hA,hB];simp only [p,q];push_cast;ring
 let z1:Fin m0->ℝ:=fun i=>1-(((p-q:ℤ):ℝ)/23)*a1 i
 have cb: ∑i:Fin m0,z1 i*a1 i=0:=by
  have h1: ∀i:Fin m0,z1 i*a1 i=a1 i-((p-q:ℤ):ℝ)/23:=fun i=>by
   simp only [z1]
   calc (1-((p-q:ℤ):ℝ)/23*a1 i)*a1 i
     =a1 i-((p-q:ℤ):ℝ)/23*(a1 i*a1 i):=by ring
    _=a1 i-((p-q:ℤ):ℝ)/23:=by rw [c0 i,mul_one]
  simp_rw [h1,sum_sub_distrib,br,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,c3]
  push_cast;ring
 obtain ⟨c1,c2⟩:=aY R a b hab G hG bs A0 i0 ax b2 z1 cb
 let w1:EuclideanSpace ℝ (Fin 157):= ∑r:{r//r∈R},c1 r•u r.1
 have eb:w1∈W:=W.sum_mem fun r _=>W.smul_mem _ (Submodule.subset_span ⟨r.1,r.2,rfl⟩)
 have ca:w1=v0:=by
  have cx:w1-v0∈W:=W.sub_mem eb (cr.symm▸eC)
  have da: ∀r:{r//r∈R},inner ℝ (w1-v0) (u r.1)=0:=by
   intro r
   rw [inner_sub_left]
   have eO:inner ℝ w1 (u r.1)=2:=by
    have eK:u r.1= ∑s:{s//s∈R},(if s=r then (1:ℝ) else 0)•u s.1:=by simp
    rw [eK]
    simp only [w1]
    rw [an R u a b ab]
    have dx: ∀i:Fin m0,(∑s:{s//s∈R},if i=a s\/i=b s then c1 s else 0)*(∑s:{s//s∈R},if i=a s\/i=b s then (if s=r then (1:ℝ) else 0) else 0)=
      if i=a r\/i=b r then z1 i else 0:=fun i=>by
     rw [c2 i]
     have h2:(∑s:{s//s∈R},if i=a s\/i=b s then (if s=r then (1:ℝ) else 0) else 0)=
       if i=a r\/i=b r then 1 else 0:=by
      have h3: ∀s:{s//s∈R},(if i=a s\/i=b s then (if s=r then (1:ℝ) else 0) else 0)=
        if s=r then (if i=a r\/i=b r then 1 else 0) else 0:=fun s=>by
       by_cases c5:s=r
       ·subst c5;simp
       ·simp [c5]
      simp_rw [h3,sum_ite_eq',mem_univ,if_true]
     rw [h2];split_ifs<;>ring
    simp_rw [dx]
    rw [<-sum_subset (subset_univ ({a r,b r}:Finset (Fin m0))) (fun i _ hi=>by
     simp only [mem_insert,mem_singleton,not_or] at hi;simp [hi.1,hi.2]),
     sum_insert (by simp [hab r]),sum_singleton]
    simp only [or_true,true_or,↓reduceIte,z1]
    have h0:=c6 r
    linear_combination-(((p-q:ℤ):ℝ)/23)*h0
   have eN:inner ℝ v0 (u r.1)=2:=by rw [dy,(mem_filter.mp r.2).2];norm_num
   linarith
  have cy: ∀z∈W,inner ℝ (w1-v0) z=0:=by
   intro z hz
   refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
   ·rintro _ ⟨r,hr,rfl⟩;exact da ⟨r,hr⟩
   ·simp
   ·intro x y _ _ hx hy;rw [inner_add_right,hx,hy,add_zero]
   ·intro c x _ hx;rw [inner_smul_right,hx,mul_zero]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℝ)).mp (cy (w1-v0) cx))
 have bn:inner ℝ w1 w1=23-((p-q:ℤ):ℝ)^2/23:=by
  simp only [w1]
  rw [an R u a b ab]
  have h1: ∀i:Fin m0,(∑r:{r//r∈R},if i=a r\/i=b r then c1 r else 0)*(∑s:{s//s∈R},if i=a s\/i=b s then c1 s else 0)=
    1-(2*((p-q:ℤ):ℝ)/23)*a1 i+((p-q:ℤ):ℝ)^2/529:=fun i=>by
   rw [c2 i]
   simp only [z1]
   have eH:=c0 i
   calc (1-((p-q:ℤ):ℝ)/23*a1 i)*(1-((p-q:ℤ):ℝ)/23*a1 i)
     =1-(2*((p-q:ℤ):ℝ)/23)*a1 i+((p-q:ℤ):ℝ)^2/529*(a1 i*a1 i):=by ring
    _=1-(2*((p-q:ℤ):ℝ)/23)*a1 i+((p-q:ℤ):ℝ)^2/529:=by
         rw [eH,mul_one]
  simp_rw [h1,sum_add_distrib,sum_sub_distrib,<-mul_sum,br,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,c3]
  push_cast;ring
 rw [ca,dr] at bn
 have es:(((p-q)^2:ℤ):ℝ)=((23:ℤ):ℝ):=by
  push_cast at bn⊢;linarith
 have eP:(p-q)^2=23:=by exact_mod_cast es
 rcases le_or_gt (p-q) 4 with eS | eQ
 ·rcases le_or_gt (p-q) (-5) with eT | eR
  ·nlinarith
  ·nlinarith
 ·nlinarith
theorem dn
  (S:Finset (Finset (Fin 157)))
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (bn:Module.finrank ℝ V=22)
  (c1: ∀x,u x∈V)
  (da:v0∈V)
  (cb: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (c6:inner ℝ v0 v0=22)
  {m0:ℕ} (du:m0=23)
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (ax: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (ab:G.Connected)
  :False:=by
 classical
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 by_cases odd: ∃(i:Fin m0) (w:G.Walk i i),Odd w.length
 ·obtain ⟨w0,br,cr⟩:=odd
  have c2: ∀i:Fin m0, ∃c:{r//r∈R}->ℝ,
    ∀t:Fin m0,(∑r:{r//r∈R},if t=a r\/t=b r then c r else 0)=if t=i then (1:ℝ) else 0:=by
   obtain ⟨c0,dd⟩:=aC R a b hab G hG br
   have ca:(-1:ℝ)^br.length= -1:=cr.neg_one_pow
   intro i
   obtain ⟨wi⟩:=ab i w0
   obtain ⟨ci,dm⟩:=aC R a b hab G hG wi
   let s:ℝ:=(-1:ℝ)^wi.length
   refine ⟨fun r=>ci r+(s/2)*c0 r,fun t=> ?_⟩
   have dv: ∀r:{r//r∈R},(if t=a r\/t=b r then ci r+s/2*c0 r else 0)=
     (if t=a r\/t=b r then ci r else 0)+(s/2)*(if t=a r\/t=b r then c0 r else 0):=fun r=>by split_ifs<;>ring
   simp_rw [dv,sum_add_distrib,<-mul_sum,dm t,dd t,ca]
   simp only [s]
   ring
  choose a1 a2 using c2
  let f:Fin m0->EuclideanSpace ℝ (Fin 157):=fun i=>
   ∑r:{r//r∈R},a1 i r•u r.1
  have dr: ∀i:Fin m0,f i∈V:=fun i=>
   V.sum_mem fun r _=>V.smul_mem _ (c1 r.1)
  have c3: ∀i j:Fin m0,inner ℝ (f i) (f j)=if i=j then 1 else 0:=by
   intro i j
   simp only [f]
   rw [an R u a b ax]
   have ay: ∀t:Fin m0,(∑r:{r//r∈R},if t=a r\/t=b r then a1 i r else 0)*(∑s:{r//r∈R},if t=a s\/t=b s then a1 j s else 0)=
     if t=i then (if i=j then (1:ℝ) else 0) else 0:=fun t=>by
    rw [a2 i t,a2 j t]
    by_cases bz:t=i
    ·subst bz;split_ifs<;>norm_num
    ·simp [bz]
   simp_rw [ay,sum_ite_eq',mem_univ,if_true]
  have dy: ∀r:{r//r∈R},u r.1=f (a r)+f (b r):=by
   intro r
   have hL:u r.1= ∑s:{s//s∈R},(if s=r then (1:ℝ) else 0)•u s.1:=by
    simp
   have hR:f (a r)+f (b r)= ∑s:{s//s∈R},(a1 (a r) s+a1 (b r) s)•u s.1:=by
    simp only [f,<-sum_add_distrib]
    exact sum_congr rfl fun s _=>(add_smul _ _ _).symm
   rw [hL,hR]
   apply b0 R u a b ax
   intro i
   have cx:(∑s:{s//s∈R},if i=a s\/i=b s then (if s=r then (1:ℝ) else 0) else 0)=
     if i=a r\/i=b r then 1 else 0:=by
    have h1: ∀s:{s//s∈R},(if i=a s\/i=b s then (if s=r then (1:ℝ) else 0) else 0)=
      if s=r then (if i=a r\/i=b r then 1 else 0) else 0:=fun s=>by
     by_cases bs:s=r
     ·subst bs;simp
     ·simp [bs]
    simp_rw [h1,sum_ite_eq',mem_univ,if_true]
   have cy:(∑s:{s//s∈R},if i=a s\/i=b s then a1 (a r) s+a1 (b r) s else 0)=
     (if i=a r then (1:ℝ) else 0)+(if i=b r then (1:ℝ) else 0):=by
    have h1: ∀s:{s//s∈R},(if i=a s\/i=b s then a1 (a r) s+a1 (b r) s else 0)=(if i=a s\/i=b s then a1 (a r) s else 0)+
      (if i=a s\/i=b s then a1 (b r) s else 0):=fun s=>by split_ifs<;>ring
    simp_rw [h1,sum_add_distrib,a2 (a r) i,a2 (b r) i]
   rw [cx,cy]
   by_cases b1:i=a r<;>by_cases b2:i=b r
   ·exact absurd (b1.symm.trans b2) (hab r)
   ·simp [b1,hab r]
   ·simp [b2,(hab r).symm]
   ·simp [b1,b2]
  have dx:m0≤22:=by
   have cj:LinearIndependent ℝ (fun i:Fin m0=>(⟨f i,dr i⟩:V)):=by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h0:inner ℝ (∑i:Fin m0,g i•f i) (f j)=0:=by
     have db:(∑i:Fin m0,g i•f i)=0:=by
      have:=congrArg Subtype.val hg
      simpa using this
     rw [db,inner_zero_left]
    rw [sum_inner] at h0
    have ay: ∀i:Fin m0,inner ℝ (g i•f i) (f j)=if i=j then g j else 0:=fun i=>by
     rw [inner_smul_left,conj_trivial,c3 i j]
     by_cases hij:i=j
     ·subst hij;simp
     ·simp [hij]
    simp_rw [ay,sum_ite_eq',mem_univ,if_true] at h0
    exact h0
   have hle:=cj.fintype_card_le_finrank
   rw [Fintype.card_fin,bn] at hle
   exact hle
  omega
 ·push Not at odd
  let i0:Fin m0:=⟨0,by omega⟩
  obtain ⟨A,B,hi,hu,hd,c5,hs⟩:=aX G ab i0 odd
  apply bX S V u v0 bn c1 da cb c6 du a b hab ax
   G hG ab A B i0 hi hu hd _ hs
  intro r
  exact c5 _ _ ((hG _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩)
end o
namespace o
open Finset ak
theorem b7
  (S:Finset (Finset (Fin 157))) (ab:S.card=135)
  (b1: ∀b∈S,b.card=13)
  (ay: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (a2: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (ax: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (b2: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (a1: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (hv:v0∈V) (bs:inner ℝ v0 v0=22)
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (w:EuclideanSpace ℝ (Fin 157)) (hw:w∈V)
  (proj:inner ℝ w v0=inner ℝ w w)
  (br: ∀x,(S.filter (x∈ ·)).card=11->inner ℝ w (u x)=0):
  153*inner ℝ w w≤376/\(2≤ inner ℝ w w->32≤O (fun x=>13-(S.filter (x∈ ·)).card) 3):=by
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 let X:=univ.filter (fun x=>3≤d x)
 let z:=fun x=>inner ℝ w (u x)
 let h:=inner ℝ w w
 have zero (x) (hx:x∉X):z x=0:=by
  have low:d x<3:=by simpa [X] using hx
  by_cases he:d x=0
  ·have hu:inner ℝ (u x) (u x)=0:=by
    rw [ax,show 13-(S.filter (x∈ ·)).card=0 from he]
    norm_num
   unfold z
   rw [inner_self_eq_zero.mp hu,inner_zero_right]
  ·apply br
   have:=a2 x
   unfold d at*
   omega
 have sz: ∑x∈X,z x=13*h:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>zero x hx)]
  unfold z h
  rw [<-inner_sum,total,inner_smul_right,proj]
 have bz: ∑x∈X,(d x:ℝ)*z x=34*h:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>by rw [zero x hx,mul_zero])]
  have ht:=a1 v0 hv w hw
  rw [bs,real_inner_comm w v0,proj] at ht
  simp_rw [b2] at ht
  unfold d z h
  linarith
 have c0: ∑x∈X,z x^2=12*h+h^2:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>by simp [zero x hx])]
  unfold z h
  simp_rw [sq]
  rw [a1 w hw w hw,proj]
 obtain ⟨ss,hd,hp,ratio,high⟩:=bj S ab b1 ay a2
 let T:=den X.card (∑x∈X,d x)
 let D:=det X.card (∑x∈X,d x)
 have hT:0<(T:ℝ):=by exact_mod_cast (show 0<T from hp)
 have hr:(153:ℝ)*(12*(D:ℝ))≤376*(T:ℝ):=by
  exact_mod_cast (show 153*(12*D)≤376*T from ratio)
 have bound:h*(T:ℝ)≤12*(D:ℝ):=projection X d z h (real_inner_self_nonneg) ss sz bz c0 hp hd
 constructor
 ·apply (mul_le_mul_iff_left₀ hT).mp
  change (153*h)*(T:ℝ)≤ _
  nlinarith only [hr,bound]
 ·intro bn
  have he:2*T≤12*D:=by
   have q:=(mul_le_mul_of_nonneg_right (show (2:ℝ)≤h from bn) hT.le).trans bound
   exact_mod_cast q
  exact (high he).1
end o
namespace aG
open Finset
variable {α:Type*} [DecidableEq α] {S:Finset (Finset α)} {P M K:Finset α}
def degree (S:Finset (Finset α)) (x:α):ℕ:=(S.filter (x∈ ·)).card
lemma aI
  (meet: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  {x:α} {A:Finset α} (hx:x∉A):
  ∑b∈S.filter (x∈ ·),(b∩A).card≤A.card:=by
 classical
 have hd:((S.filter (x∈ ·)):Set (Finset α)).PairwiseDisjoint
   fun b=>b∩A:=by
  intro b hb c hc a2
  obtain ⟨a1,xb⟩:=mem_filter.mp hb
  obtain ⟨hc',xc⟩:=mem_filter.mp hc
  apply disjoint_left.mpr
  intro y hy ab
  have h:=card_eq_one_iff_existsUnique.mp (meet b a1 c hc' a2)
  have eq:y=x:=h.unique
   (mem_inter.mpr ⟨(mem_inter.mp hy).1,(mem_inter.mp ab).1⟩)
   (mem_inter.mpr ⟨xb,xc⟩)
  exact hx (eq▸(mem_inter.mp hy).2)
 rw [<-card_biUnion hd]
 exact card_le_card (by
  intro y hy
  obtain ⟨b, _,h⟩:=mem_biUnion.mp hy
  exact (mem_inter.mp h).2)
lemma bN
  (meet: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (shift: ∀b∈S,(b∩P).card%3=(b∩M).card%3)
  (ax:Disjoint P M) (sub:K⊆P)
  (a2: ∀b∈S,(b∩K).card≤1)
  {x:α} (hx:x∈K):
  2*degree S x+K.card≤2*M.card+P.card:=by
 have hm:=aI meet (disjoint_left.mp ax (sub hx))
 have hp:=aI (x:=x) (A:=P\K) meet
  (fun h=>(mem_sdiff.mp h).2 hx)
 have h: ∑ _b∈S.filter (x∈ ·),2≤
   ∑b∈S.filter (x∈ ·),(2*(b∩M).card+(b∩(P\K)).card):=by
  apply sum_le_sum
  intro b hb
  obtain ⟨a1,xb⟩:=mem_filter.mp hb
  have hs:=shift b a1
  have ay:0<(b∩P).card:=card_pos.mpr ⟨x,mem_inter.mpr ⟨xb,sub hx⟩⟩
  have ha:=a2 b a1
  have ab:b∩(P\K)=(b∩P)\(b∩K):=by ext;simp;tauto
  rw [ab,card_sdiff_of_subset (inter_subset_inter (Subset.refl b) sub)]
  omega
 rw [sum_const,smul_eq_mul,sum_add_distrib,<-mul_sum] at h
 rw [card_sdiff_of_subset sub] at hp
 have b1:=card_le_card sub
 unfold degree
 omega
lemma bQ
  (meet: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (shift: ∀b∈S,(b∩P).card%3=(b∩M).card%3)
  (ax:Disjoint P M) (sub:K⊆P)
  (a2: ∀b∈S,(b∩K).card≤1)
  (kp:(P\K).card=2) (mc:M.card=9)
  {x:α} (hx:x∈K) (deg:degree S x=10):
  ∃b∈S,x∈b/\P\K⊆b:=by
 have hm:=aI meet (disjoint_left.mp ax (sub hx))
 have he: ∃b∈S.filter (x∈ ·),(b∩M).card=0:=by
  by_contra! h
  have hle: ∑ _b∈S.filter (x∈ ·),1≤ ∑b∈S.filter (x∈ ·),(b∩M).card:=
   sum_le_sum fun b hb=>Nat.one_le_iff_ne_zero.mpr (h b hb)
  rw [sum_const,smul_eq_mul,mul_one] at hle
  unfold degree at deg
  omega
 obtain ⟨b,hb,he⟩:=he
 obtain ⟨a1,xb⟩:=mem_filter.mp hb
 refine ⟨b,a1,xb,?_⟩
 have hs:=shift b a1
 have ay:0<(b∩P).card:=card_pos.mpr ⟨x,mem_inter.mpr ⟨xb,sub hx⟩⟩
 have ha:=a2 b a1
 have heq:b∩(P\K)=P\K:=by
  apply eq_of_subset_of_card_le inter_subset_right
  have ab:b∩(P\K)=(b∩P)\(b∩K):=by ext;simp;tauto
  rw [ab,card_sdiff_of_subset (inter_subset_inter (Subset.refl b) sub)]
  omega
 exact fun y hy=>(mem_inter.mp (heq.symm▸hy:y∈b∩(P\K))).1
theorem cE
  (meet: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (shift: ∀b∈S,(b∩P).card%3=(b∩M).card%3)
  (ab:Disjoint P M) (sub:K⊆P)
  (a1: ∀b∈S,(b∩K).card≤1)
  (a2: ∀x∈K,degree S x=10)
  (kc:K.card=4) (pc:P.card=6) (mc:M.card=9):False:=by
 have kp:(P\K).card=2:=by rw [card_sdiff_of_subset sub,kc,pc]
 obtain ⟨x,hx,y,hy,bn⟩:=one_lt_card.mp (show 1<K.card by omega)
 obtain ⟨b,hb,xb,ax⟩:=bQ meet shift ab sub a1 kp mc hx (a2 x hx)
 obtain ⟨c,hc,yc,ay⟩:=bQ meet shift ab sub a1 kp mc hy (a2 y hy)
 have eq:b=c:=by
  by_contra b2
  have hle:=card_le_card (subset_inter ax ay)
  rw [meet b hb c hc b2,kp] at hle
  omega
 subst c
 have b1:1<(b∩K).card:=one_lt_card.mpr ⟨x,mem_inter.mpr ⟨xb,hx⟩,y,mem_inter.mpr ⟨yc,hy⟩,bn⟩
 exact (not_lt.mpr (a1 b hb)) b1
lemma bq
  (meet: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (shift: ∀b∈S,(b∩P).card%3=(b∩M).card%3)
  (a2:Disjoint P M) {x:α} (hx:x∈P):
  2*degree S x+1≤2*M.card+P.card:=by
 have a1:({x}:Finset α)⊆P:=singleton_subset_iff.mpr hx
 have ha: ∀b∈S,(b∩({x}:Finset α)).card≤1:=fun b _=>by
  simpa using card_le_card (inter_subset_right (s₁:=b) (s₂:=({x}:Finset α)))
 simpa using bN meet shift a2 a1 ha (mem_singleton_self x)
def a0 (S:Finset (Finset α)) (x:α):ℕ:=(13-degree S x)*(11-degree S x)
lemma b6 {A U:Finset α}
  (a1: ∑x∈U,a0 S x≤147)
  (sub:A⊆U) (low: ∀x∈A,degree S x≤5):A.card≤3:=by
 have h: ∑ _x∈A,48≤ ∑x∈A,a0 S x:=by
  apply sum_le_sum
  intro x hx
  have a2:=low x hx
  exact Nat.mul_le_mul (show 8≤13-degree S x by omega)
   (show 6≤11-degree S x by omega)
 have hu:=sum_le_sum_of_subset (f:=a0 S) sub
 rw [sum_const,smul_eq_mul] at h
 omega
theorem eB
  (meet: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (shift: ∀b∈S,(b∩P).card%3=(b∩M).card%3)
  (a1:Disjoint P M) (sub:K⊆P)
  (ax: ∀b∈S,(b∩K).card≤1)
  (ab: ∀x∈K,degree S x=10)
  (bound:K.card≤4) (pc:P.card%3=0) (mc:M.card%3=0)
  (weight:20*(P.card+M.card)≤180+36*K.card)
  (lower: ∀x∈P∪M,4≤degree S x)
  (a2: ∑x∈P∪M,a0 S x≤147):P.card+M.card=0:=by
 by_cases hk:0<K.card
 ·obtain ⟨x,hx⟩:=card_pos.mp hk
  have h:=bN meet shift a1 sub ax hx
  rw [ab x hx] at h
  have b1:=card_le_card sub
  exact (cE meet shift a1 sub ax ab (by omega) (by omega)
   (by omega)).elim
 have hp:=fun x hx=>bq meet shift a1 (x:=x) hx
 have hm:=fun x hx=>
  bq meet (fun b hb=>(shift b hb).symm) a1.symm (x:=x) hx
 have ps:P.card≤3:=by
  by_contra! h
  apply not_le_of_gt h
  apply b6 a2 subset_union_left
  intro x hx
  have h':=hp x hx
  omega
 have ms:M.card≤3:=by
  by_contra! h
  apply not_le_of_gt h
  apply b6 a2 subset_union_right
  intro x hx
  have h':=hm x hx
  omega
 have total:(P∪M).card≤3:=by
  apply b6 a2 (Subset.refl _)
  intro x hx
  rcases mem_union.mp hx with h|h
  ·have h':=hp x h
   omega
  ·have h':=hm x h
   omega
 rw [card_union_of_disjoint a1] at total
 by_contra b2
 obtain ⟨x,hx⟩:=card_pos.mp
  (show 0<(P∪M).card by rw [card_union_of_disjoint a1];omega)
 have ay:=lower x hx
 rcases mem_union.mp hx with h|h
 ·have h':=hp x h
  omega
 ·have h':=hm x h
  omega
end aG
namespace aa
open Finset
theorem ba {α:Type*} [DecidableEq α]
  (S:Finset (Finset α)) (F:Finset α) (d:α->ℕ)
  (a2:F.Nonempty)
  (meet: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (deg: ∀x∈F,d x+(S.filter (x∈ ·)).card=13)
  (upper: ∀x∈F,d x≤10)
  (ax: ∑x∈F,d x*(d x-2)≤176)
  (support: ∀b∈S,(b∩F).card≠1):
  ∃x∈F,d x≤5:=by
 obtain ⟨x,hx,a1⟩:=exists_min_image F d a2
 refine ⟨x,hx,?_⟩
 by_contra! h
 have ay:(S.filter (x∈ ·)).card≤(F.erase x).card:=by
  apply le_trans _ (aG.aI meet (notMem_erase x F))
  calc
   _= ∑ _b∈S.filter (x∈ ·),(1:ℕ):=by simp
   _≤ _:=by
    apply sum_le_sum
    intro b hb
    obtain ⟨hb,ab⟩:=mem_filter.mp hb
    have pos:=card_pos.mpr (show (b∩F).Nonempty from ⟨x,mem_inter.mpr ⟨ab,hx⟩⟩)
    have diff:b∩F.erase x=(b∩F).erase x:=by ext;simp;tauto
    rw [diff,card_erase_of_mem (mem_inter.mpr ⟨ab,hx⟩)]
    have:=support b hb
    omega
 rw [card_erase_of_mem hx] at ay
 have b1:=card_pos.mpr a2
 have hd:=deg x hx
 have hu:=upper x hx
 have a0:(14-d x)*(d x*(d x-2))≤176:=by
  calc
   _≤F.card*(d x*(d x-2)):=Nat.mul_le_mul_right _ (by omega)
   _= ∑ _y∈F,d x*(d x-2):=by simp
   _≤ _:=le_trans (sum_le_sum (fun y hy=>
    Nat.mul_le_mul (a1 y hy) (Nat.sub_le_sub_right (a1 y hy) 2))) ax
 interval_cases d x<;>norm_num at a0
end aa
namespace o
open Finset
lemma bo (z:Fin 157->ℝ) (b:Finset (Fin 157))
  (line: ∑x∈b,z x=1) (F:Finset (Fin 157))
  (hf: ∀x,x∈F↔ ¬ ∃k:ℤ,z x=(k:ℝ)):
  (b∩F).card≠1:=by
 classical
 intro h
 obtain ⟨x,hx,uniq⟩:=card_eq_one_iff_existsUnique.mp h
 obtain ⟨hb,a2⟩:=mem_inter.mp hx
 have others: ∀y∈b.erase x, ∃k:ℤ,z y=(k:ℝ):=by
  intro y hy
  obtain ⟨ne,mem⟩:=mem_erase.mp hy
  by_contra a1
  exact ne (uniq y (mem_inter.mpr ⟨mem,(hf y).mpr a1⟩))
 choose! k hk using others
 apply (hf x).mp a2
 refine ⟨1- ∑y∈b.erase x,k y, ?_⟩
 rw [<-add_sum_erase _ _ hb,sum_congr rfl hk] at line
 push_cast
 linarith
theorem cI
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (hn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (z:Fin 157->ℝ) (lines: ∀b∈S, ∑x∈b,z x=1)
  (m:ℕ) (lo:20≤ m)
  (ax: ∀x,(¬ ∃k:ℤ,z x=(k:ℝ))->m≤4*(13-(S.filter (x∈ ·)).card))
  (ay:m=20->32≤O (fun x=>13-(S.filter (x∈ ·)).card) 3):
  ∀x, ∃k:ℤ,z x=(k:ℝ):=by
 classical
 intro w
 by_contra hw
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 let F:=univ.filter (fun x=> ¬ ∃k:ℤ,z x=(k:ℝ))
 have hf (x):x∈F↔ ¬ ∃k:ℤ,z x=(k:ℝ):=by simp only [F,mem_filter,mem_univ,true_and]
 have nonempty:F.Nonempty:=⟨w,(hf w).mpr hw⟩
 have support (b) (hb:b∈S):=bo z b (lines b hb) F hf
 have deg (x) (_:x∈F):d x+(S.filter (x∈ ·)).card=13:=Nat.sub_add_cancel (ai S hs hm x)
 have high (x) (hx:x∈F):m≤4*d x:=ax x ((hf x).mp hx)
 have total: ∑x,d x*(d x-2)=176:=by
  have h:(∑x,((d x*(d x-2):ℕ):ℤ))=176:=by
   rw [<-aM S hc hs hm]
   apply sum_congr rfl
   intro x _
   change ((d x*(d x-2):ℕ):ℤ)=(d x:ℤ)*((d x:ℤ)-2)
   by_cases h0:d x=0
   ·simp [h0]
   have hx:=hn x
   have h2:2≤d x:=by unfold d at*;omega
   rw [Nat.cast_mul,Nat.cast_sub h2]
   norm_num
  exact_mod_cast h
 have a2: ∑x∈F,d x*(d x-2)≤176:=le_trans (sum_le_sum_of_subset (subset_univ F)) total.le
 obtain ⟨x,hx,small⟩:=aa.ba S F d nonempty hm deg
  (fun y _=>az S hc hs hm hn y) a2 support
 have b2:=high x hx
 have triples:32≤O d 3:=ay (by omega)
 have ab:(S.filter (x∈ ·)).card≤(F.erase x).card:=by
  apply le_trans _ (aG.aI hm (notMem_erase x F))
  calc
   _= ∑ _b∈S.filter (x∈ ·),(1:ℕ):=by simp
   _≤ _:=by
    apply sum_le_sum
    intro b hb
    obtain ⟨hb,a1⟩:=mem_filter.mp hb
    have pos:=card_pos.mpr (show (b∩F).Nonempty from ⟨x,mem_inter.mpr ⟨a1,hx⟩⟩)
    have diff:b∩F.erase x=(b∩F).erase x:=by ext;simp only [mem_inter,mem_erase,and_left_comm]
    rw [diff,card_erase_of_mem (mem_inter.mpr ⟨a1,hx⟩)]
    have:=support b hb
    omega
 rw [card_erase_of_mem hx] at ab
 have b1:=deg x hx
 have both:15*F.card+3*O d 3≤176:=by
  calc
   _= ∑y,((if y∈F then 15 else 0)+(if d y=3 then 3 else 0)):=by
    have hu:univ.filter (fun y=>y∈F)=F:=by ext;simp
    rw [sum_add_distrib,<-sum_filter,<-sum_filter,hu,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    unfold O
    ring
   _≤ _:=by
    rw [<-total]
    apply sum_le_sum
    intro y _
    by_cases hy:y∈F
    ·have hv:=high y hy
     have h5:5≤d y:=by omega
     rw [if_pos hy,if_neg (show d y≠3 by omega)]
     exact Nat.mul_le_mul h5 (show 3≤d y-2 by omega)
    ·rw [if_neg hy]
     split
     ·rename_i h3
      norm_num [h3]
     ·simp
 omega
end o
namespace o
open Finset
set_option maxHeartbeats 1500000 in
theorem cR
  (S:Finset (Finset (Fin 157))) (cb:S.card=135)
  (cy: ∀b∈S,b.card=13)
  (cr: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (cx: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (eQ: ∀x,u x∈V)
  (br: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (eF: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (dx: ∀L∈S, ∑x∈L,u x=v0)
  (da: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (eC: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  {m0:ℕ} (size:20≤ m0) (hv:v0∈V) (vv:inner ℝ v0 v0=22)
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (cj: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (ay:G.Connected)
  (w0:Fin m0) (ab:G.Walk w0 w0) (bz:Odd ab.length):
  ∃w∈V,inner ℝ w w=1/\inner ℝ w v0=1/\ ∀x, ∃k:ℤ,inner ℝ w (u x)=(k:ℝ):=by
 classical
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 have dv: ∀i:Fin m0, ∃c:{r//r∈R}->ℝ,
   ∀t:Fin m0,(∑r:{r//r∈R},if t=a r\/t=b r then c r else 0)=if t=i then (1:ℝ) else 0:=by
  obtain ⟨c0,eK⟩:=aC R a b hab G hG ab
  have es:(-1:ℝ)^ab.length= -1:=bz.neg_one_pow
  intro i
  obtain ⟨wi⟩:=ay i w0
  obtain ⟨ci,eL⟩:=aC R a b hab G hG wi
  let s:ℝ:=(-1:ℝ)^wi.length
  refine ⟨fun r=>ci r+(s/2)*c0 r,fun t=> ?_⟩
  have eP: ∀r:{r//r∈R},(if t=a r\/t=b r then ci r+s/2*c0 r else 0)=
    (if t=a r\/t=b r then ci r else 0)+(s/2)*(if t=a r\/t=b r then c0 r else 0):=fun r=>by split_ifs<;>ring
  simp_rw [eP,sum_add_distrib,<-mul_sum,eL t,eK t,es]
  simp only [s]
  ring
 choose a1 bn using dv
 let f:Fin m0->EuclideanSpace ℝ (Fin 157):=fun i=>
  ∑r:{r//r∈R},a1 i r•u r.1
 have db: ∀i:Fin m0,f i∈V:=fun i=>
  V.sum_mem fun r _=>V.smul_mem _ (eQ r.1)
 have b1: ∀i j:Fin m0,inner ℝ (f i) (f j)=if i=j then 1 else 0:=by
  intro i j
  simp only [f]
  rw [an R u a b cj]
  have ew: ∀t:Fin m0,(∑r:{r//r∈R},if t=a r\/t=b r then a1 i r else 0)*(∑s:{r//r∈R},if t=a s\/t=b s then a1 j s else 0)=
    if t=i then (if i=j then (1:ℝ) else 0) else 0:=fun t=>by
   rw [bn i t,bn j t]
   by_cases dr:t=i
   ·subst dr;split_ifs<;>norm_num
   ·simp [dr]
  simp_rw [ew,sum_ite_eq',mem_univ,if_true]
 have bs: ∀r:{r//r∈R},u r.1=f (a r)+f (b r):=by
  intro r
  have hL:u r.1= ∑s:{s//s∈R},(if s=r then (1:ℝ) else 0)•u s.1:=by
   simp
  have hR:f (a r)+f (b r)= ∑s:{s//s∈R},(a1 (a r) s+a1 (b r) s)•u s.1:=by
   simp only [f,<-sum_add_distrib]
   exact sum_congr rfl fun s _=>(add_smul _ _ _).symm
  rw [hL,hR]
  apply b0 R u a b cj
  intro i
  have eG:(∑s:{s//s∈R},if i=a s\/i=b s then (if s=r then (1:ℝ) else 0) else 0)=
    if i=a r\/i=b r then 1 else 0:=by
   have h1: ∀s:{s//s∈R},(if i=a s\/i=b s then (if s=r then (1:ℝ) else 0) else 0)=
     if s=r then (if i=a r\/i=b r then 1 else 0) else 0:=fun s=>by
    by_cases dm:s=r
    ·subst dm;simp
    ·simp [dm]
   simp_rw [h1,sum_ite_eq',mem_univ,if_true]
  have eH:(∑s:{s//s∈R},if i=a s\/i=b s then a1 (a r) s+a1 (b r) s else 0)=
    (if i=a r then (1:ℝ) else 0)+(if i=b r then (1:ℝ) else 0):=by
   have h1: ∀s:{s//s∈R},(if i=a s\/i=b s then a1 (a r) s+a1 (b r) s else 0)=(if i=a s\/i=b s then a1 (a r) s else 0)+
     (if i=a s\/i=b s then a1 (b r) s else 0):=fun s=>by split_ifs<;>ring
   simp_rw [h1,sum_add_distrib,bn (a r) i,bn (b r) i]
  rw [eG,eH]
  by_cases c1:i=a r<;>by_cases c2:i=b r
  ·exact absurd (c1.symm.trans c2) (hab r)
  ·simp [c1,hab r]
  ·simp [c2,(hab r).symm]
  ·simp [c1,c2]
 have a2: ∀i:Fin m0,inner ℝ (f i) v0=1:=by
  let g:Fin m0->ℝ:=fun i=>inner ℝ (f i) v0-1
  have hg: ∀r:{r//r∈R},g (a r)+g (b r)=0:=fun r=>by
   simp only [g]
   have hsum:inner ℝ (f (a r)) v0+inner ℝ (f (b r)) v0=inner ℝ (u r.1) v0:=by
    rw [bs r,inner_add_left]
   have eR:inner ℝ (u r.1) v0=2:=by
    rw [real_inner_comm,da,(mem_filter.mp r.2).2];norm_num
   linarith
  have dy:=aT R a b G hG g hg ab
  rw [bz.neg_one_pow] at dy
  have eN:g w0=0:=by linarith
  intro i
  obtain ⟨wi⟩:=ay i w0
  have ep:=aT R a b G hG g hg wi
  rw [eN,mul_zero] at ep
  linarith
 have eb: ∀x:Fin 157,(∀i:Fin m0, ∃k:ℤ,inner ℝ (f i) (u x)=(k:ℝ))\/
   (∀i:Fin m0, ∃k:ℤ,2*inner ℝ (f i) (u x)=(2*k+1:ℤ)):=by
  intro x
  let g:Fin m0->ℝ:=fun i=>inner ℝ (f i) (u x)
  have hg: ∀r:{r//r∈R}, ∃k:ℤ,g (a r)+g (b r)=(k:ℝ):=fun r=>by
   have hsum:g (a r)+g (b r)=inner ℝ (u r.1) (u x):=by
    simp only [g];rw [<-inner_add_left,<-bs r]
   rw [hsum]
   by_cases dd:r.1=x
   ·subst dd;exact ⟨2,by rw [br,(mem_filter.mp r.2).2];norm_num⟩
   ·rw [eF r.1 x dd]
    split_ifs
    ·exact ⟨1,by norm_num⟩
    ·exact ⟨0,by norm_num⟩
  obtain ⟨k0,eO⟩:=av R a b G hG g hg ab
  rw [bz.neg_one_pow] at eO
  have b2:2*g w0=(k0:ℝ):=by linarith
  rcases Int.even_or_odd k0 with ⟨m,hm⟩ | ⟨m,hm⟩
  ·left
   have ca:g w0=(m:ℝ):=by
    rw [hm] at b2;push_cast at b2;linarith
   intro i
   obtain ⟨wi⟩:=ay i w0
   obtain ⟨ki,ax⟩:=av R a b G hG g hg wi
   rcases Nat.even_or_odd wi.length with c3 | c5
   ·rw [c3.neg_one_pow,one_mul,ca] at ax
    exact ⟨ki+m,by push_cast;linarith⟩
   ·rw [c5.neg_one_pow,ca] at ax
    exact ⟨ki-m,by push_cast;linarith⟩
  ·right
   have c6:2*g w0=((2*m+1:ℤ):ℝ):=by
    rw [hm] at b2;exact b2
   intro i
   obtain ⟨wi⟩:=ay i w0
   obtain ⟨ki,ax⟩:=av R a b G hG g hg wi
   rcases Nat.even_or_odd wi.length with c3 | c5
   ·rw [c3.neg_one_pow,one_mul] at ax
    refine ⟨m+ki, ?_⟩
    push_cast at c6⊢
    linarith
   ·rw [c5.neg_one_pow] at ax
    refine ⟨ki-m-1, ?_⟩
    push_cast at c6⊢
    linarith
 let w:=v0- ∑i,f i
 have wv:inner ℝ w v0=22-(m0:ℝ):=by
  simp only [w,inner_sub_left,vv,sum_inner,a2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have ww:inner ℝ w w=22-(m0:ℝ):=by
  have wf (i:Fin m0):inner ℝ w (f i)=0:=by
   rw [real_inner_comm]
   simp [w,inner_sub_right,a2,inner_sum,b1]
  conv=>lhs;rhs;unfold w
  rw [inner_sub_right,wv,inner_sum]
  simp [wf]
 refine ⟨f w0,db w0,by rw [b1,if_pos rfl],a2 w0, ?_⟩
 apply cI S cb cy cr cx (fun x=>inner ℝ (f w0) (u x)) _ m0 size
 ·intro x eJ
  rcases eb x with eD|eE
  ·exact (eJ (eD w0)).elim
  let c:=fun i=>inner ℝ (f i) (u x)
  let p:= ∑i,c i•f i
  have eM (i):inner ℝ (f i) p=c i:=by
   simp [p,inner_sum,inner_smul_right,b1]
  have pp:inner ℝ p p= ∑i,(c i)^2:=by
   conv=>lhs;lhs;unfold p
   rw [sum_inner]
   simp_rw [real_inner_smul_left,eM,sq]
  have px:inner ℝ p (u x)= ∑i,(c i)^2:=by
   rw [show p= ∑i,c i•f i from rfl,sum_inner]
   simp [real_inner_smul_left,c,sq]
  have pos:=real_inner_self_nonneg (x:=u x-p)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm p (u x),pp,px,br] at pos
  have lower:(m0:ℝ)≤4* ∑i,(c i)^2:=by
   rw [mul_sum]
   calc
    _= ∑ _i:Fin m0,(1:ℝ):=by simp
    _≤ _:=by
     apply sum_le_sum
     intro i _
     obtain ⟨k,hk⟩:=eE i
     push_cast at hk
     unfold c
     rcases le_or_gt 0 k with h|h
     ·have hh:0≤(k:ℝ):=by exact_mod_cast h
      nlinarith
     ·have hh:(k:ℝ)≤ -1:=by exact_mod_cast (show k≤ -1 by omega)
      nlinarith
  have h:(m0:ℝ)≤4*((13-(S.filter (x∈ ·)).card:ℕ):ℝ):=by linarith
  exact_mod_cast h
 ·intro h
  have eI (x) (hx:(S.filter (x∈ ·)).card=11):inner ℝ w (u x)=0:=by
   have du (i):inner ℝ w (f i)=0:=by
    rw [real_inner_comm]
    simp [w,inner_sub_right,a2,inner_sum,b1]
   let r:{r//r∈R}:=⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
   change inner ℝ w (u r.val)=0
   rw [bs,inner_add_right,du,du,add_zero]
  have hw:w∈V:=V.sub_mem hv (V.sum_mem fun i _=>db i)
  exact (b7 S cb cy cr cx V u v0 br da eC hv vv total
   w hw (wv.trans ww.symm) eI).2 (by rw [ww,h];norm_num)
 ·intro b hb
  rw [<-inner_sum,dx b hb,a2]
end o
namespace o
open Finset Submodule
private theorem cF {m:ℕ} (size:m=20)
  (s z:Fin m->ℤ) (a:ℝ)
  (sign: ∀i,s i=1\/s i= -1) (a2: |a|≤1/2)
  (mass: ∑i,z i=3)
  (norm: ∑i,((z i:ℝ)+a*s i)^2≤3):
  (∀i,z i=0\/z i=1)/\(|∑i,s i*z i|=1\/ |∑i,s i*z i|=3):=by
 let q:= ∑i,z i^2
 let b:= ∑i,s i*z i
 have a9 (i):z i=0\/z i=1\/2≤z i^2-z i:=by
  rcases show z i≤ -1\/z i=0\/z i=1\/2≤z i by omega with h|h|h|h
  ·right;right;nlinarith
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·right;right;nlinarith
 have a1 (i): |s i*z i| ≤z i^2:=by
  rw [abs_mul,show |s i|=1 by rcases sign i with h|h<;>norm_num [h],one_mul,abs_le]
  rcases show z i≤ -1\/z i=0\/1≤z i by omega with h|h|h<;>constructor<;>nlinarith
 have bound: |b| ≤q:=(abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _=>a1 i))
 have expand (i):((z i:ℝ)+a*s i)^2=
   ((z i^2:ℤ):ℝ)+2*a*((s i*z i:ℤ):ℝ)+a^2:=by
  rcases sign i with h|h<;>rw [h]<;>push_cast<;>ring
 simp_rw [expand] at norm
 rw [sum_add_distrib,sum_add_distrib,<-mul_sum,<-Int.cast_sum,<-Int.cast_sum,
   sum_const,card_univ,show Fintype.card (Fin m)=20 by rw [Fintype.card_fin,size],nsmul_eq_mul] at norm
 have norm':(q:ℝ)+2*a*(b:ℝ)+20*a^2≤3:=by
  simpa only [Nat.cast_ofNat] using norm
 have bin (i):z i=0\/z i=1:=by
  by_contra! bad
  have low:2≤q-3:=by
   rw [<-mass]
   unfold q
   rw [<-sum_sub_distrib]
   refine (((a9 i).resolve_left bad.1).resolve_left bad.2).trans
    (single_le_sum (f:=fun j=>z j^2-z j) ?_ (mem_univ i))
   intro j _
   rcases a9 j with h|h|h
   ·simp [h]
   ·simp [h]
   ·omega
  have hq:5≤(q:ℝ):=by exact_mod_cast (show 5≤q by omega)
  have hb: -(a*(b:ℝ))≤ |a| *(q:ℝ):=by
   refine (neg_le_abs _).trans ?_
   rw [abs_mul]
   exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (abs_nonneg _)
  have a0:=mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr a2)
  nlinarith only [norm',hb,a0,sq_nonneg (4*|a| -1),sq_abs a]
 have eq:q=3:=by
  apply Eq.trans _ mass
  exact sum_congr rfl fun i _=>by rcases bin i with h|h<;>simp [h]
 have odd:2∣b-3:=by
  rw [<-mass]
  unfold b
  rw [<-sum_sub_distrib]
  apply dvd_sum
  intro i _
  rcases sign i with h|h<;>rw [h]<;>ring_nf<;>omega
 refine ⟨bin,?_⟩
 change |b| =1\/ |b| =3
 rcases le_total 0 b with h|h
 ·rw [abs_of_nonneg h] at bound⊢;omega
 ·rw [abs_of_nonpos h] at bound⊢;omega
private lemma bC {ι:Type} [Fintype ι] (y:EuclideanSpace ℝ ι): ‖y‖^2= ∑i,(y i)^2:=by
 rw [<-real_inner_self_eq_norm_sq,PiLp.inner_apply]
 exact sum_congr rfl fun i _=>by simp [sq]
set_option maxHeartbeats 900000 in
theorem e4 {m:ℕ} (size:m=20) (s z:Fin m->ℤ) (a:ℝ)
  (y:EuclideanSpace ℝ (a4 m)) (sign: ∀i,s i=1\/s i= -1)
  (bal: ∑i,s i=0) (a2: |a|≤1/2)
  (shift: ∀i,y (.inl i)=(z i:ℝ)+a*s i)
  (mass: ∑i,y i=3) (norm: ∑i,(y i)^2=3)
  (pad: ∑j:Fin (22-m),y (.inr j)=0):(∀i,z i=0\/z i=1)/\(∑i,z i)=3/\(|∑i,s i*z i|=1\/ |∑i,s i*z i|=3)/\
  ∃e:EuclideanSpace ℝ (a4 m)≃ₗᵢ[ℝ] EuclideanSpace ℝ (a4 m),(∀i,e y (.inl i)=z i)/\(∀j,e y (.inr j)=0)/\(∀x,∑i,e x i= ∑i,x i)/\(∀x,∑j:Fin (22-m),e x (.inr j)= ∑j:Fin (22-m),x (.inr j))/\(∀x,∃b:ℝ, ∀i:Fin m,e x (.inl i)=x (.inl i)+b*s i):=by
 classical
 have sz: ∑i,z i=3:=by
  have h:=mass
  rw [Fintype.sum_sum_type,pad,add_zero] at h
  simp_rw [shift] at h
  rw [sum_add_distrib,<-mul_sum,<-Int.cast_sum,<-Int.cast_sum,bal,Int.cast_zero,mul_zero,add_zero] at h
  exact_mod_cast h
 have nn: ∑i,((z i:ℝ)+a*s i)^2≤3:=by
  have h:=norm
  rw [Fintype.sum_sum_type] at h
  simp_rw [shift] at h
  have tail:0≤ ∑j:Fin (22-m),y (.inr j)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
  linarith
 obtain ⟨bin,small⟩:=cF size s z a sign a2 sz nn
 let Z:EuclideanSpace ℝ (a4 m):=WithLp.toLp 2
  (Sum.elim (fun i=>(z i:ℝ)) (fun _=>(0:ℝ)))
 have left (i):Z (.inl i)=z i:=rfl
 have right (i):Z (.inr i)=0:=rfl
 have a1: ∑i,Z i=3:=by
  rw [Fintype.sum_sum_type]
  simp_rw [left,right,sum_const_zero,add_zero,<-Int.cast_sum,sz]
  norm_num
 have ab: ‖y‖=‖Z‖ :=by
  rw [<-sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),bC,bC,norm,<-a1]
  refine sum_congr rfl fun i _=> ?_
  cases i with
  | inl j=>rcases bin j with h|h<;>norm_num [left,h]
  | inr j=>norm_num [right]
 let e:=reflection (ℝ∙(y-Z))ᗮ
 have mapped:e y=Z:=reflection_sub ab
 have coeff (x): ∃c:ℝ,e x=x+c•(y-Z):=by
  unfold e
  rw [reflection_orthogonal_apply,reflection_singleton_apply]
  refine ⟨-2*(inner ℝ (y-Z) x/(RCLike.ofReal ‖y-Z‖ :ℝ)^2), ?_⟩
  rw [two_smul,neg_mul,neg_smul,mul_smul,two_smul]
  abel
 refine ⟨bin,sz,small,e,fun i=>by rw [mapped,left],fun j=>by rw [mapped,right],?_,?_,?_⟩
 ·intro x
  obtain ⟨c,h⟩:=coeff x
  rw [h]
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  rw [sum_add_distrib,<-mul_sum,sum_sub_distrib,mass,a1]
  ring
 ·intro x
  obtain ⟨c,h⟩:=coeff x
  rw [h]
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,right]
  rw [sum_add_distrib,<-mul_sum,sum_sub_distrib,pad,sum_const_zero]
  ring
 ·intro x
  obtain ⟨c,h⟩:=coeff x
  refine ⟨c*a,fun i=> ?_⟩
  rw [h]
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,left,shift]
  ring
theorem eu {m:ℕ} (s:Fin m->ℤ)
  (e:EuclideanSpace ℝ (a4 m)≃ₗᵢ[ℝ] EuclideanSpace ℝ (a4 m))
  (delta: ∀x,∃b:ℝ, ∀i:Fin m,e x (.inl i)=x (.inl i)+b*s i)
  (i j:Fin m) (cross:s i+s j=0) (x:EuclideanSpace ℝ (a4 m)):
  e x (.inl i)+e x (.inl j)=x (.inl i)+x (.inl j):=by
 obtain ⟨c,h⟩:=delta x
 rw [h,h]
 have z:(s i:ℝ)+s j=0:=by exact_mod_cast cross
 linear_combination c*z
theorem ey {m:ℕ} (e:EuclideanSpace ℝ (a4 m)≃ₗᵢ[ℝ] EuclideanSpace ℝ (a4 m))
  (a1: ∀x,∑i,e x i= ∑i,x i)
  (v:EuclideanSpace ℝ (a4 m)) (one: ∀i,v i=1):e v=v:=by
 have dot (x):inner ℝ x v= ∑i,x i:=by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun i _=>by simp [one]
 have h (x):inner ℝ x (e v-v)=0:=by
  obtain ⟨z,rfl⟩:=e.surjective x
  rw [inner_sub_right,e.inner_map_map,dot,dot,a1,sub_self]
 exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℝ)).mp (h _))
end o
namespace o
open Finset
theorem dh {ι:Type} [Fintype ι] (s:ι->ℤ)
  (Y:Fin 157->ι->ℝ) (z:Fin 157->ι->ℤ)
  (j q:Fin 157->ℤ) (l r:Fin 157->ℝ)
  (ss: ∑i,(s i)^2=20)
  (shift: ∀x i,Y x i=(z x i:ℝ)+(j x:ℝ)/3*s i)
  (a1: ∀x,l x+r x=(q x:ℝ))
  (pair: ∀x y, ∃k:ℤ,(∑i,Y x i*Y y i)+l x*l y+r x*r y=(k:ℝ)):
  let y:=fun x=>3*(l x-r x)
  (∀x z, ∃k:ℤ,y x*y z=(k:ℝ))/\
  (∀x, ∃n:ℤ,(y x)^2=(n:ℝ)/\2∣n-q x/\3∣n+(j x)^2):=by
 intro y
 choose K hK using pair
 let Z:=fun x i=>3*z x i+j x*s i
 let D:=fun x w=>18*K x w-2*(∑i,Z x i*Z w i)-9*q x*q w
 have identity (x w):y x*y w=(D x w:ℝ):=by
  have a2:((∑i,Z x i*Z w i:ℤ):ℝ)=9*(∑i,Y x i*Y w i):=by
   rw [Int.cast_sum,mul_sum]
   apply sum_congr rfl
   intro i _
   rw [shift,shift]
   unfold Z
   push_cast
   ring
  unfold D y
  rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_mul,a2,<-hK,<-a1,<-a1]
  norm_num
  ring
 refine ⟨fun x w=>⟨D x w,identity x w⟩,?_⟩
 intro x
 refine ⟨D x x,by rw [sq,identity],?_,?_⟩
 ·have even:2∣q x*q x-q x:=by
   rcases Int.even_or_odd (q x) with ⟨m,hm⟩|⟨m,hm⟩
   ·refine ⟨2*m^2-m,?_⟩
    rw [hm]
    ring
   ·refine ⟨2*m^2+m,?_⟩
    rw [hm]
    ring
  unfold D
  rw [mul_assoc 9]
  omega
 ·let C:= ∑i,(3*z x i^2+2*z x i*j x*s i)
  have e:(∑i,Z x i*Z x i)=3*C+j x^2*20:=by
   unfold C
   rw [<-ss,mul_sum,mul_sum,<-sum_add_distrib]
   apply sum_congr rfl
   intro i _
   unfold Z
   ring
  refine ⟨6*K x x-2*C-13*j x^2-3*q x^2,?_⟩
  unfold D
  rw [e]
  ring
end o
namespace o
open Finset
private theorem cW (s u m k:ℕ) (hs:Squarefree s) (hu:u≠0)
  (pair:u^2*s*m=k^2):s∣m:=by
 have ud:u∣k:=(Nat.pow_dvd_pow_iff two_ne_zero).mp
  (show u^2∣k^2 from ⟨s*m,by rw [<-pair,mul_assoc]⟩)
 obtain ⟨l,rfl⟩:=ud
 rw [mul_pow,mul_assoc] at pair
 have eq:=mul_left_cancel₀ (pow_ne_zero 2 hu) pair
 have sd:s∣l:=(hs.dvd_pow_iff_dvd two_ne_zero).mp ⟨m,eq.symm⟩
 obtain ⟨v,rfl⟩:=sd
 refine ⟨v^2,mul_left_cancel₀ hs.ne_zero ?_⟩
 rw [eq]
 ring
private theorem bR (x:ℤ):x^2%3=0\/x^2%3=1:=by
 rw [sq,Int.mul_emod]
 have:x%3=0\/x%3=1\/x%3=2:=by omega
 rcases this with h|h|h<;>rw [h]<;>norm_num
theorem e0 (y:Fin 157->ℝ) (j q:Fin 157->ℤ)
  (pair: ∀x z, ∃k:ℤ,y x*y z=(k:ℝ))
  (total: ∑x,(y x)^2=216)
  (a2: ∀x, ∃n:ℤ,(y x)^2=(n:ℝ)/\2∣n-q x/\3∣n+(j x)^2)
  (a1: ∃x,Odd (q x)): ∀x,3∣j x:=by
 choose n hn hp hm using a2
 have pos (x):0≤n x:=by
  have h:(0:ℝ)≤n x:=by rw [<-hn];exact sq_nonneg _
  exact_mod_cast h
 simp_rw [hn] at total
 have nt: ∑x,n x=216:=by exact_mod_cast total
 intro x
 by_contra ab
 have nonzero: ¬(3:ℤ)∣(j x)^2:=fun hd=>
  ab ((show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow hd)
 have b1:=hm x
 have two:n x%3=2:=by
  have:=bR (j x)
  omega
 obtain ⟨s,u,he,hs⟩:=Nat.sq_mul_squarefree (n x).natAbs
 have hu:u≠0:=by
  intro h
  rw [h] at he
  norm_num at he
  omega
 have sd (i):(s:ℤ)∣n i:=by
  obtain ⟨k,hk⟩:=pair x i
  have eq:n x*n i=k^2:=by
   have e:(n x:ℝ)*(n i:ℝ)=(k:ℝ)^2:=by
    rw [<-hk,mul_pow,hn,hn]
   exact_mod_cast e
  have e:=congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_pow,<-he] at e
  have d:=cW _ _ _ _ hs hu e
  exact Int.natAbs_dvd_natAbs.mp (by simpa using d)
 have st:(s:ℤ)∣216:=nt▸dvd_sum (fun i _=>sd i)
 have s6:s∣6:=(hs.dvd_pow_iff_dvd (by decide:3≠0)).mp
  (show s∣6^3 by norm_num;exact_mod_cast st)
 have upper:=Nat.le_of_dvd (by norm_num:0<6) s6
 obtain ⟨i,w,hw⟩:=a1
 have odd: ¬(2:ℤ)∣s:=by
  intro h
  have:=dvd_trans h (sd i)
  have:=hp i
  omega
 have nd: ¬(3:ℤ)∣s:=by
  intro h
  have:=dvd_trans h (sd x)
  omega
 have one:s=1:=by
  have ay:s≠5:=by intro h;rw [h] at s6;norm_num at s6
  omega
 have e:(u:ℤ)^2=n x:=by
  rw [one,mul_one] at he
  have ax:(u:ℤ)^2=((n x).natAbs:ℤ):=by exact_mod_cast he
  simpa [Int.natCast_natAbs,abs_of_nonneg (pos x)] using ax
 rw [<-e] at two
 have:=bR u
 omega
end o
namespace o
open Finset
theorem dA (q:Fin 157->ℤ) (total: ∑x,q x=26)
  (square: ∑x,(q x)^2=28) (D:Finset (Fin 157)) (many:32≤D.card):
  (∃x∈D,q x=0)/\ ∃x,Odd (q x):=by
 constructor
 ·by_contra! h
  have lower:(D.card:ℤ)≤ ∑x,(q x)^2:=by
   calc
    _= ∑ _x∈D,(1:ℤ):=by simp
    _≤ ∑x∈D,(q x)^2:=by
     apply sum_le_sum
     intro x hx
     have:=sq_pos_of_ne_zero (h x hx)
     omega
    _≤ _:=sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun x _ _=>sq_nonneg _)
  omega
 ·by_contra! h
  have lower: ∑x,2*q x≤ ∑x,(q x)^2:=by
   apply sum_le_sum
   intro x _
   rcases Int.even_or_odd (q x) with ⟨k,hk⟩|odd
   ·rcases le_or_gt k 0 with l|l
    ·nlinarith
    ·have h1:1≤k:=by omega
     nlinarith
   ·exact (h x odd).elim
  rw [<-mul_sum,total,square] at lower
  norm_num at lower
end o
namespace o
open Finset
private theorem aU {ι:Type} [Fintype ι] (x y:EuclideanSpace ℝ ι):inner ℝ x y= ∑i,x i*y i:=by
 rw [PiLp.inner_apply]
 exact sum_congr rfl fun i _=>by simp [mul_comm]
private theorem bv {m:ℕ} (L R:Fin (22-m)) (ne:L≠R)
  (all:(univ:Finset (Fin (22-m)))={L,R})
  (Y:Fin 157->EuclideanSpace ℝ (a4 m))
  (a1: ∀w:EuclideanSpace ℝ (a4 m), ∑x,(inner ℝ w (Y x))^2=12*inner ℝ w w+(∑i,w i)^2)
  (c d:ℝ):
  ∑x,(c*Y x (.inr L)+d*Y x (.inr R))^2=12*(c*c+d*d)+(c+d)^2:=by
 let w:EuclideanSpace ℝ (a4 m):=WithLp.toLp 2
  (Sum.elim (fun _=>(0:ℝ)) (fun i=>if i=L then c else d))
 have wl:w (.inr L)=c:=by simp [w]
 have wr:w (.inr R)=d:=by simp [w,ne.symm]
 have wu (i):w (.inl i)=0:=rfl
 have eval (x):inner ℝ w x=c*x (.inr L)+d*x (.inr R):=by
  rw [aU,Fintype.sum_sum_type,all,sum_pair ne,wl,wr]
  simp [wu]
 have h:=a1 w
 simp_rw [eval] at h
 rw [wl,wr,Fintype.sum_sum_type,all,sum_pair ne,wl,wr] at h
 simpa only [wu,sum_const_zero,zero_add] using h
private theorem cH {m:ℕ} (s:Fin m->ℤ)
  (z:Fin 157->Fin m->ℤ) (b:Fin 157->ℝ)
  (T:Fin 157->EuclideanSpace ℝ (a4 m))
  (shift: ∀x i,T x (.inl i)=(z x i:ℝ)+b x*s i)
  (pair: ∀x y, ∃k:ℤ,inner ℝ (T x) (T y)=(k:ℝ))
  (p:Fin 157)
  (small: |∑i,s i*z p i|=1\/ |∑i,s i*z p i|=3)
  (used: ∀i,T p (.inl i)=z p i) (a1: ∀j,T p (.inr j)=0):
  ∀x, ∃j:ℤ,b x=(j:ℝ)/3:=by
 intro x
 obtain ⟨k,hk⟩:=pair x p
 rw [aU,Fintype.sum_sum_type] at hk
 simp_rw [used,a1,mul_zero,sum_const_zero,add_zero,shift x,add_mul,mul_assoc,sum_add_distrib,<-mul_sum] at hk
 let n:=k- ∑i,z x i*z p i
 let B:= ∑i,s i*z p i
 have eq:b x*(B:ℝ)=(n:ℝ):=by
  unfold B n
  push_cast
  linarith
 have div:B∣3:=by
  rw [<-abs_dvd]
  unfold B;rcases small with h|h<;>norm_num [h]
 obtain ⟨q,hq⟩:=div
 have a2:(3:ℝ)=(B:ℝ)*q:=by exact_mod_cast hq
 refine ⟨n*q,?_⟩
 rw [Int.cast_mul,<-eq]
 nlinarith [congrArg (fun t=>b x*t) a2]
set_option maxHeartbeats 1600000 in
theorem dS {m:ℕ} (size:m=20) (s:Fin m->ℤ)
  (z:Fin 157->Fin m->ℤ) (a:Fin 157->ℝ)
  (Y:Fin 157->EuclideanSpace ℝ (a4 m)) (d:Fin 157->ℕ)
  (sign: ∀i,s i=1\/s i= -1) (bal: ∑i,s i=0) (ay: ∀x, |a x|≤1/2)
  (shift: ∀x i,Y x (.inl i)=(z x i:ℝ)+a x*s i)
  (mass: ∀x, ∑i,Y x i=(d x:ℝ)) (norm: ∀x, ∑i,(Y x i)^2=(d x:ℝ))
  (pair: ∀x y, ∃k:ℤ,inner ℝ (Y x) (Y y)=(k:ℝ))
  (many:32≤(univ.filter (fun x=>d x=3)).card)
  (sum: ∀i, ∑x,Y x i=13)
  (a2: ∀w:EuclideanSpace ℝ (a4 m), ∑x,(inner ℝ w (Y x))^2=12*inner ℝ w w+(∑i,w i)^2):
  ∃w:EuclideanSpace ℝ (a4 m),inner ℝ w w=1/\(∑i,w i)=1/\ ∀x,∃k:ℤ,inner ℝ w (Y x)=(k:ℝ):=by
 classical
 let L:Fin (22-m):=⟨0,by omega⟩
 let R:Fin (22-m):=⟨1,by omega⟩
 have ne:L≠R:=by intro e;have:=congrArg Fin.val e;simp [L,R] at this
 have all:(univ:Finset (Fin (22-m)))={L,R}:=by
  ext i
  simp only [mem_univ,mem_insert,mem_singleton,true_iff]
  change i=⟨0,_⟩\/i=⟨1,_⟩
  rcases show i.val=0\/i.val=1 by omega with h|h
  ·exact Or.inl (Fin.ext h)
  ·exact Or.inr (Fin.ext h)
 let q:=fun x=>(d x:ℤ)- ∑i,z x i
 have pad (x): ∑j:Fin (22-m),Y x (.inr j)=(q x:ℝ):=by
  have h:=mass x
  rw [Fintype.sum_sum_type] at h
  simp_rw [shift x] at h
  rw [sum_add_distrib,<-mul_sum,<-Int.cast_sum,<-Int.cast_sum,bal,Int.cast_zero,mul_zero,add_zero] at h
  unfold q
  rw [Int.cast_sub,Int.cast_natCast]
  linarith
 have row (x):Y x (.inr L)+Y x (.inr R)=(q x:ℝ):=by
  rw [<-pad,all,sum_pair ne]
 have qs: ∑x,q x=26:=by
  have t: ∑x,(q x:ℝ)=26:=by
   simp_rw [<-row]
   rw [sum_add_distrib,sum,sum]
   norm_num
  exact_mod_cast t
 have qq: ∑x,(q x)^2=28:=by
  have t:=bv L R ne all Y a2 1 1
  simp_rw [one_mul,row] at t
  norm_num at t
  exact_mod_cast t
 obtain ⟨⟨p,hp,zero⟩,odd⟩:=dA q qs qq _ many
 have dp:=(mem_filter.mp hp).2
 obtain ⟨_,_,small,e,used,b1,a1,psum,ab⟩:=
  e4 size s (z p) (a p) (Y p) sign bal (ay p) (shift p)
   (by rw [mass,dp];norm_num) (by rw [norm,dp];norm_num) (by rw [pad,zero,Int.cast_zero])
 let T:=fun x=>e (Y x)
 have gram (x y): ∃k:ℤ,inner ℝ (T x) (T y)=(k:ℝ):=by
  unfold T
  rw [e.inner_map_map]
  exact pair x y
 have tT (w:EuclideanSpace ℝ (a4 m)):
   ∑x,(inner ℝ w (T x))^2=12*inner ℝ w w+(∑i,w i)^2:=by
  obtain ⟨v,rfl⟩:=e.surjective w
  unfold T
  simp_rw [e.inner_map_map,a1]
  exact a2 v
 choose b hb using fun x=>ab (Y x)
 let c:=fun x=>a x+b x
 have trans (x i):T x (.inl i)=(z x i:ℝ)+c x*s i:=by
  unfold T c
  rw [hb,shift]
  ring
 choose j hj using cH s z c T trans gram p small used b1
 let l:=fun x=>T x (.inr L)
 let r:=fun x=>T x (.inr R)
 have lr (x):l x+r x=(q x:ℝ):=by
  rw [<-pad,<-psum (Y x),all,sum_pair ne]
 have ss: ∑i,(s i)^2=20:=by
  have h (i):(s i)^2=1:=by rcases sign i with h|h<;>norm_num [h]
  simp [h,size]
 have ax (x y): ∃k:ℤ,(∑i,T x (.inl i)*T y (.inl i))+l x*l y+r x*r y=(k:ℝ):=by
  obtain ⟨k,hk⟩:=gram x y
  rw [aU,Fintype.sum_sum_type,all,sum_pair ne,<-add_assoc] at hk
  exact ⟨k,hk⟩
 obtain ⟨py,sy⟩:=dh s (fun x i=>T x (.inl i)) z j q l r ss
  (fun x i=>by rw [trans,hj]) lr ax
 have total: ∑x,(3*(l x-r x))^2=216:=by
  have h:=bv L R ne all T tT 3 (-3)
  norm_num at h
  unfold l r
  simp_rw [mul_sub,sub_eq_add_neg]
  exact h
 have div:=e0 (fun x=>3*(l x-r x)) j q py total sy odd
 let i:Fin m:=⟨0,by omega⟩
 let v:EuclideanSpace ℝ (a4 m):=WithLp.toLp 2 (fun u=>if u=Sum.inl i then (1:ℝ) else 0)
 have eval (x:EuclideanSpace ℝ (a4 m)):inner ℝ v x=x (.inl i):=by
  rw [aU]
  simp [v,ite_mul]
 refine ⟨e.symm v,?_,?_,?_⟩
 ·rw [e.symm.inner_map_map,eval]
  simp [v]
 ·rw [<-a1 (e.symm v),e.apply_symm_apply]
  simp [v]
 ·intro x
  obtain ⟨k,hk⟩:=div x
  refine ⟨z x i+k*s i,?_⟩
  rw [<-e.inner_map_map,e.apply_symm_apply,eval]
  change T x (.inl i)= _
  rw [trans,hj,hk]
  push_cast
  ring
end o
namespace o
open Finset
set_option maxHeartbeats 1200000 in
theorem eg
  (S:Finset (Finset (Fin 157))) (a2:S.card=135)
  (b2: ∀b∈S,b.card=13)
  (ay: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (b1: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (bs: ∀x,u x∈V)
  (ab: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (_hoff: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (_hsum_L: ∀L∈S, ∑x∈L,u x=v0)
  (a1: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (bn: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  {m0:ℕ} (size:m0=20) (hv:v0∈V) (vv:inner ℝ v0 v0=22)
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (ax: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (dim:Module.finrank ℝ V=22)
  (A B:Finset (Fin m0)) (_cover:A∪B=univ) (_disj:Disjoint A B)
  (_cross: ∀r,(a r∈A/\b r∈B)\/(a r∈B/\b r∈A))
  (_bal:A.card=B.card):
  32≤O (fun x=>13-(S.filter (x∈ ·)).card) 3:=by
 classical
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 let U:Fin 157->V:=fun x=>⟨u x,bs x⟩
 let v':V:=⟨v0,hv⟩
 have root (r:{r//r∈R}):inner ℝ v' (U r.val)=2:=by
  change inner ℝ v0 (u r.val)=2
  rw [a1,(mem_filter.mp r.property).2]
  norm_num
 obtain ⟨e,ev,edge⟩:=coords dim (show m0≤22 by omega) v'
  (fun r:{r//r∈R}=>U r.val) a b hab vv root ax
 let W:EuclideanSpace ℝ (a4 m0):=WithLp.toLp 2
  (Sum.elim (fun _=>(0:ℝ)) (fun _=>(1:ℝ)))
 let w:=e.symm W
 have ew:e w=W:=e.apply_symm_apply W
 have tail:22-m0=2:=by omega
 have ww:inner ℝ w w=2:=by
  rw [<-e.inner_map_map,ew,aj,Fintype.sum_sum_type]
  change (∑ _:Fin m0,(0:ℝ)*0)+ ∑ _:Fin (22-m0),(1:ℝ)*1= _
  simp [tail]
 have wv:inner ℝ w v'=inner ℝ w w:=by
  rw [ww,<-e.inner_map_map,ew,aj]
  simp_rw [ev,mul_one]
  rw [Fintype.sum_sum_type]
  change (∑ _:Fin m0,(0:ℝ))+ ∑ _:Fin (22-m0),(1:ℝ)= _
  simp [tail]
 have br (x) (hx:(S.filter (x∈ ·)).card=11):inner ℝ w (U x)=0:=by
  let r:{r//r∈R}:=⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  change inner ℝ w (U r.val)=0
  rw [real_inner_comm,edge r w,ew]
  exact add_zero _
 exact (b7 S a2 b2 ay b1 V u v0 ab a1 bn hv vv total
  w.val w.property wv br).2 ww.ge
end o
namespace o
open Finset
private lemma cT (m k B E:ℤ) (t:ℝ)
  (lo:1≤ m) (hi:m≤5)
  (a1:(m:ℝ)*t=k)
  (norm:(E:ℝ)+2*t*B+22*t^2=0):
  ∃q:ℤ,t=q:=by
 let q:=k/m
 let r:=k%m
 have h:=Int.emod_add_mul_ediv k m
 have split:(m:ℝ)*(t-q)=r:=by
  have hk:(r:ℝ)+m*(q:ℝ)=k:=by exact_mod_cast h
  linarith
 have eq:m^2*(E+2*q*B+22*q^2)+2*r*m*(B+22*q)+22*r^2=0:=by
  have e:(m:ℝ)^2*((E:ℝ)+2*q*(B:ℝ)+22*(q:ℝ)^2)+
    2*r*(m:ℝ)*((B:ℝ)+22*q)+22*(r:ℝ)^2=0:=by
   rw [<-split]
   linear_combination (m:ℝ)^2*norm
  exact_mod_cast e
 have arith (n j C D:ℤ) (l:1≤n) (u:n≤5) (p:0≤j) (s:j<n)
   (e:n^2*C+2*j*n*D+22*j^2=0):j=0:=by
  interval_cases n<;>interval_cases j<;>norm_num at e⊢ <;>omega
 have hz:=arith m r _ _ lo hi (Int.emod_nonneg k (by omega:m≠0))
  (Int.emod_lt_of_pos k (by omega:0< m)) eq
 rw [hz,Int.cast_zero] at split
 have pos:0<(m:ℝ):=by exact_mod_cast (by omega:0< m)
 exact ⟨q,sub_eq_zero.mp ((mul_eq_zero.mp split).resolve_left pos.ne')⟩
private lemma cG (E B:ℤ) (a:ℝ) (bound: |B| ≤5+E)
  (pos:0≤E) (even:Even E) (ax: |a| ≤1/2)
  (norm:(E:ℝ)+2*a*B+22*a^2=0):
  E=0\/(E=2/\B^2=49):=by
 have b: |(B:ℝ)| ≤5+E:=by exact_mod_cast bound
 have low: ¬4≤E:=by
  intro a1
  have he:(4:ℝ)≤E:=by exact_mod_cast a1
  have h1:=mul_le_mul_of_nonneg_left b (abs_nonneg a)
  have h2:0≤(1-2*|a|)*((E:ℝ)-4):=
   mul_nonneg (by linarith) (by linarith)
  have h3:=neg_abs_le (a*(B:ℝ))
  rw [abs_mul] at h3
  nlinarith only [h1,h2,h3,norm,sq_abs a,sq_nonneg (22*|a|-9)]
 obtain ⟨n,hn⟩:=even
 by_cases z:E=0
 ·exact Or.inl z
 have he:E=2:=by omega
 refine Or.inr ⟨he,?_⟩
 rw [he] at norm bound
 norm_num at norm
 have ab:(44:ℝ)≤(B:ℝ)^2:=by
  nlinarith only [norm,sq_nonneg ((B:ℝ)+22*a)]
 have h:(44:ℤ)≤B^2:=by exact_mod_cast ab
 obtain ⟨l,u⟩:=abs_le.mp bound
 have a2:B= -7\/B=7:=by
  by_contra! bad
  have bs: -6≤B/\B≤6:=by omega
  nlinarith
 rcases a2 with rfl|rfl<;>norm_num
private lemma dJ {ι:Type} [Fintype ι] (y:ι->ℝ) (x:ι)
  (a1: ∀i, ∃k:ℤ,y x*y i=k)
  (a2: ∀i, ∃k:ℤ,(y i)^2=k)
  (total: ∑i,(y i)^2=264):(y x)^2≠5:=by
 intro ab
 choose z hz using a2
 have div:5∣ ∑i,z i:=by
  apply dvd_sum
  intro i _
  obtain ⟨k,hk⟩:=a1 i
  have e:(5:ℤ)*z i=k^2:=by
   have h:(5:ℝ)*z i=(k:ℝ)^2:=by
    rw [<-hk,mul_pow,ab,hz]
   exact_mod_cast h
  have hd:(5:ℤ)∣k:=(show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow
   (show (5:ℤ)∣k^2 from ⟨z i,e.symm⟩)
  obtain ⟨a,rfl⟩:=hd
  exact ⟨a^2,by nlinarith⟩
 simp_rw [hz] at total
 have t: ∑i,z i=264:=by exact_mod_cast total
 rw [t] at div
 norm_num at div
theorem ck {ι:Type} [Fintype ι] (s z:ι->ℤ) (d:ℕ)
  (sign: ∀i,s i=1\/s i= -1)
  (mass: ∑i,z i=(d:ℤ)) (low:d≤5):
  let E:=(∑i,(z i)^2)-(d:ℤ)
  let B:= ∑i,s i*z i
  |B| ≤5+E/\0≤E/\Even E:=by
 intro E B
 have h (x:ℤ): |x| ≤x^2:=by
  by_cases h:0≤x
  ·rw [abs_of_nonneg h]
   rcases h.eq_or_lt with rfl|l
   ·norm_num
   ·have h1:1≤x:=by omega
    nlinarith
  ·rw [abs_of_neg (lt_of_not_ge h)]
   have h1:x≤ -1:=by omega
   nlinarith
 refine ⟨?_,?_,?_⟩
 ·have he: |B| ≤ ∑i,z i^2:=by
   apply le_trans (abs_sum_le_sum_abs _ _)
   apply sum_le_sum
   intro i _
   rcases sign i with hi|hi<;>simpa [hi] using h (z i)
  unfold E
  omega
 ·unfold E
  rw [<-mass]
  exact sub_nonneg.mpr (sum_le_sum (fun i _=>(le_abs_self _).trans (h (z i))))
 ·unfold E
  rw [<-mass,<-sum_sub_distrib,even_iff_two_dvd]
  apply dvd_sum
  intro i _
  rcases Int.even_or_odd (z i) with ⟨k,hk⟩|⟨k,hk⟩
  ·exact ⟨2*k^2-k,by rw [hk];ring⟩
  ·exact ⟨2*k^2+k,by rw [hk];ring⟩
theorem dq {ι:Type} [Fintype ι] (B E:ι->ℤ) (a y:ι->ℝ) (x:ι)
  (nonzero:y x≠0) (bound: |B x| ≤5+E x) (pos:0≤E x)
  (even:Even (E x)) (ax: |a x| ≤1/2)
  (ab: ∀i,y i=B i+22*a i)
  (norm: ∀i,(E i:ℝ)+2*a i*B i+22*(a i)^2=0)
  (pair: ∀i, ∃k:ℤ,y x*y i-(B x:ℝ)*B i=22*k)
  (total: ∑i,(y i)^2=264):
  E x=0/\ ∃σ:ℤ,(σ=1\/σ= -1)/\ ∀i, ∃n:ℤ,(σ:ℝ)*y i-B i=22*n:=by
 have a1 (i):(y i)^2=(B i:ℝ)^2-22*E i:=by
  rw [ab]
  linear_combination 22*norm i
 have ex:E x=0:=by
  rcases cG (E x) (B x) (a x) bound pos even ax (norm x) with h|⟨h,hb⟩
  ·exact h
  exfalso
  apply dJ y x _ _ total
  ·have b:(B x:ℝ)^2=49:=by exact_mod_cast hb
   rw [a1,b,h]
   norm_num
  ·intro i
   obtain ⟨k,hk⟩:=pair i
   exact ⟨B x*B i+22*k,by push_cast;linarith⟩
  ·intro i
   exact ⟨B i^2-22*E i,by push_cast;exact a1 i⟩
 have e:(y x)^2=(B x:ℝ)^2:=by rw [a1,ex];norm_num
 have bn:B x≠0:=by
  intro h
  rw [h,Int.cast_zero] at e
  exact nonzero (by nlinarith)
 obtain ⟨σ,hs,hy⟩: ∃σ:ℤ,(σ=1\/σ= -1)/\y x=B x*(σ:ℝ):=by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he|he
  ·exact ⟨1,Or.inl rfl,by simpa using he⟩
  ·exact ⟨-1,Or.inr rfl,by simpa using he⟩
 refine ⟨ex,σ,hs,?_⟩
 intro i
 let t:=((σ:ℝ)*y i-B i)/22
 have a2:(σ:ℝ)*y i=(B i:ℝ)+22*t:=by unfold t;ring
 have invariant:((σ:ℝ)*y i)^2=(B i:ℝ)^2-22*E i:=by
  rcases hs with h|h<;>rw [h]<;>simpa using a1 i
 rw [a2] at invariant
 have eq:(E i:ℝ)+2*t*B i+22*t^2=0:=by nlinarith
 obtain ⟨k,hk⟩:=pair i
 rw [hy,mul_assoc,a2] at hk
 have ay:(B x:ℝ)*t=k:=by linarith
 obtain ⟨r,hr⟩: ∃r:ℤ,(|B x|:ℤ)*t=(r:ℝ):=by
  rcases le_total 0 (B x) with h|h
  ·exact ⟨k,by rw [abs_of_nonneg h];exact ay⟩
  ·exact ⟨-k,by rw [abs_of_nonpos h];push_cast;linarith⟩
 have lo:1≤ |B x| :=by have:=abs_pos.mpr bn;omega
 obtain ⟨q,hq⟩:=cT _ r _ _ t lo (by omega) hr eq
 exact ⟨q,by rw [a2,hq];ring⟩
end o
namespace o
private lemma dK (δ N m k B E:ℤ) (t:ℝ)
  (a2: |δ| =1\/ |δ| =3\/ |δ| =5)
  (hN:N=21+δ^2)
  (odd:Odd m) (bound: |m| ≤ |δ| +2) (good: |δ| =3-> |m| ≠5)
  (a1:(m:ℝ)*t=k) (norm:(E:ℝ)+2*t*B+N*t^2=0):
  ∃n:ℤ,(δ:ℝ)*t=n:=by
 have hd:m∣N*k^2:=by
  refine ⟨-(m*E+2*k*B),?_⟩
  have he:(N:ℝ)*(k:ℝ)^2=m*(-((m:ℝ)*E+2*k*B)):=by
   rw [<-a1]
   linear_combination (m:ℝ)^2*norm
  exact_mod_cast he
 obtain ⟨z,hz⟩:=odd
 have mn:m≠0:=by omega
 have dm: |m| ∣δ*k:=by
  have arith (d n b j C:ℤ)
    (ab:d=1\/d=3\/d=5)
    (hn:n=21+d^2)
    (sizes:b=1\/b=3\/b=5\/b=7)
    (hb:b≤d+2) (hg:d=3->b≠5)
    (lo:0≤j) (hi:j<b)
    (eq:n*j^2=b*C):b∣d*j:=by
   subst n
   rcases ab with rfl|rfl|rfl<;>rcases sizes with rfl|rfl|rfl|rfl<;>interval_cases j<;>norm_num at* <;>omega
  have sizes: |m| =1\/ |m| =3\/ |m| =5\/ |m| =7:=by
   rcases le_total 0 m with h|h
   ·rw [abs_of_nonneg h] at bound good⊢
    omega
   ·rw [abs_of_nonpos h] at bound good⊢
    omega
  have pos:=abs_pos.mpr mn
  have dv: |m| ∣N*(k%|m|)^2:=by
   obtain ⟨a,ha⟩:=(show |m| ∣N*k^2 by simpa only [abs_dvd] using hd)
   refine ⟨a-N*(k/|m|)*(k+k%|m|),?_⟩
   have decomp:=Int.emod_add_mul_ediv k |m|
   linear_combination ha+N*(k+k%|m|)*decomp
  obtain ⟨a,ha⟩:=dv
  have h:=arith |δ| N |m| (k%|m|) a a2 (by rw [sq_abs];exact hN)
   sizes bound good (Int.emod_nonneg k pos.ne') (Int.emod_lt_of_pos k pos) ha
  obtain ⟨u,hu⟩:=h
  have du: |m| ∣ |δ| *k:=by
   refine ⟨u+ |δ| *(k/|m|),?_⟩
   have decomp:=Int.emod_add_mul_ediv k |m|
   linear_combination hu- |δ| *decomp
  rcases le_total 0 δ with h|h
  ·rwa [abs_of_nonneg h] at du
  ·rw [abs_of_nonpos h,neg_mul] at du;simpa using du
 obtain ⟨n,hn⟩:=(show m∣δ*k by simpa only [abs_dvd] using dm)
 refine ⟨n,mul_left_cancel₀ (show (m:ℝ)≠0 by exact_mod_cast mn) ?_⟩
 have he:(δ:ℝ)*k=(m:ℝ)*n:=by exact_mod_cast hn
 rw [<-a1] at he
 linarith
theorem dP {ι:Type} (δ N:ℤ) (B E:ι->ℤ) (a y:ι->ℝ) (x:ι)
  (ab: |δ| =1\/ |δ| =3\/ |δ| =5)
  (hN:N=21+δ^2)
  (zero:E x=0) (odd:Odd (B x)) (bound: |B x| ≤ |δ| +2)
  (good: |δ| =3-> |B x| ≠5)
  (ax: ∀i,y i=(B i:ℝ)+N*a i)
  (norm: ∀i,(E i:ℝ)+2*a i*B i+N*(a i)^2=0)
  (pair: ∀i, ∃k:ℤ,y x*y i-(B x:ℝ)*B i=(N:ℝ)*k):
  ∃σ:ℤ,(σ=1\/σ= -1)/\ ∀i, ∃n:ℤ,(δ:ℝ)*((σ:ℝ)*y i-B i)=(N:ℝ)*n:=by
 have pos:0<(N:ℝ):=by exact_mod_cast (show 0<N by nlinarith)
 have a2 (i):(y i)^2=(B i:ℝ)^2-N*(E i:ℝ):=by
  rw [ax]
  linear_combination (N:ℝ)*norm i
 have e:(y x)^2=(B x:ℝ)^2:=by rw [a2,zero];norm_num
 obtain ⟨σ,hs,hy⟩: ∃σ:ℤ,(σ=1\/σ= -1)/\y x=B x*(σ:ℝ):=by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he|he
  ·exact ⟨1,Or.inl rfl,by simpa using he⟩
  ·exact ⟨-1,Or.inr rfl,by simpa using he⟩
 refine ⟨σ,hs,?_⟩
 intro i
 let t:=((σ:ℝ)*y i-B i)/N
 have a1:(σ:ℝ)*y i=(B i:ℝ)+N*t:=by
  unfold t
  rw [mul_div_cancel₀ _ pos.ne']
  ring
 have invariant:((σ:ℝ)*y i)^2=(B i:ℝ)^2-N*(E i:ℝ):=by
  rcases hs with h|h<;>rw [h]<;>simpa using a2 i
 rw [a1] at invariant
 have eq:(E i:ℝ)+2*t*B i+N*t^2=0:=by
  apply mul_left_cancel₀ pos.ne'
  linear_combination invariant
 obtain ⟨k,hk⟩:=pair i
 rw [hy,mul_assoc,a1] at hk
 have ay:(B x:ℝ)*t=k:=by
  apply mul_left_cancel₀ pos.ne'
  linear_combination hk
 obtain ⟨q,hq⟩:=dK δ N _ k _ _ t ab hN odd bound good ay eq
 exact ⟨q,by rw [a1,<-hq];ring⟩
end o
namespace o
open Finset
private theorem cS (δ E B k:ℤ) (a:ℝ)
  (side:δ=1\/δ=3\/δ=5)
  (nonneg:0≤E) (par:Even E) (odd:Odd B)
  (a0: |B+δ*k| ≤E+3-k^2)
  (ay:k^2-k≤E)
  (ab: |a| ≤1/2)
  (norm:(E:ℝ)+2*a*B+a^2*(21+(δ:ℝ)^2)=0):
  E=0\/(δ=5/\k=2/\B= -11/\E=2/\((B:ℝ)+(21+(δ:ℝ)^2)*a)^2=29):=by
 by_cases zero:E=0
 ·exact Or.inl zero
 obtain ⟨l,hl⟩:=par
 have low:2≤E:=by omega
 have bound: |B| ≤E+3+δ^2/4:=by
  have a₁:=sq_nonneg (2*k-δ)
  have a₂:=sq_nonneg (2*k+δ)
  rw [abs_le] at a0⊢
  have: -(4*(E+3)+δ^2)≤4*B/\4*B≤4*(E+3)+δ^2:=by
   constructor<;>nlinarith [a0.1,a0.2]
  omega
 have br: |(B:ℝ)| ≤(E:ℝ)+3+((δ^2/4:ℤ):ℝ):=by exact_mod_cast bound
 have a1: -(a*(B:ℝ))≤ |a| *((E:ℝ)+3+((δ^2/4:ℤ):ℝ)):=by
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left br (abs_nonneg _)
 have aux:=mul_nonneg (show 0≤(E:ℝ)-2 by exact_mod_cast (by omega:0≤E-2))
  (sub_nonneg.mpr ab)
 rcases side with h|h|h
 ·subst δ
  norm_num at norm a1
  nlinarith only [aux,norm,a1,sq_nonneg (22*|a| -5),sq_abs a]
 ·subst δ
  norm_num at norm a1
  nlinarith only [aux,norm,a1,sq_nonneg (30*|a| -7),sq_abs a]
 subst δ
 norm_num at norm a1
 have val:E=2:=by
  by_contra b1
  have aux4:=mul_nonneg (show 0≤(E:ℝ)-4 by exact_mod_cast (by omega:0≤E-4))
   (sub_nonneg.mpr ab)
  nlinarith only [aux4,norm,a1,sq_nonneg (46*|a| -13),sq_abs a]
 clear hl
 subst E
 norm_num at norm
 have eq:((B:ℝ)+46*a)^2=(B:ℝ)^2-92:=by nlinarith
 have ax:92≤B^2:=by
  exact_mod_cast (show (92:ℝ)≤(B:ℝ)^2 by nlinarith [sq_nonneg ((B:ℝ)+46*a)])
 have kb: -1≤k/\k≤2:=by constructor<;>nlinarith
 have b2:B≤ -10\/10≤B:=by
  by_contra! hh
  have l: -9≤B:=by omega
  have r:B≤9:=by omega
  nlinarith
 have a2:k=2/\B= -11:=by
  obtain ⟨m,hm⟩:=odd
  rw [abs_le] at a0
  obtain ⟨kl,ku⟩:=kb
  interval_cases k<;>norm_num at a0<;>omega
 right
 refine ⟨rfl,a2.1,a2.2,rfl,?_⟩
 rw [a2.2] at eq⊢
 norm_num at eq⊢
 exact eq
set_option maxHeartbeats 900000 in
theorem cM {ι:Type} [Fintype ι] (p:ι) (t z:ι->ℤ) (δ:ℤ) (a:ℝ)
  (card:Fintype.card ι=22) (pad:t p= -δ)
  (side:δ=1\/δ=3\/δ=5)
  (sign: ∀j,j≠p->t j=1\/t j= -1)
  (bal: ∑j,t j=0) (ab: |a| ≤1/2)
  (mass: ∑i,((z i:ℝ)+a*t i)=3)
  (norm: ∑i,((z i:ℝ)+a*t i)^2=3):
  let B:= ∑i,t i*z i
  let y:= ∑i,(t i:ℝ)*((z i:ℝ)+a*t i)
  ((∀i,z i=0\/z i=1)/\Odd B/\ |B| ≤δ+2/\(a=0\/(21+(δ:ℝ)^2)*a= -2*(B:ℝ)))\/(δ=5/\z p=2/\B= -11/\ ∑i,z i^2=5/\y^2=29):=by
 classical
 intro B y
 let E:=(∑i,z i^2)-3
 have sz: ∑i,z i=3:=by
  rw [sum_add_distrib,<-mul_sum,<-Int.cast_sum,<-Int.cast_sum,bal] at mass
  simp only [Int.cast_zero,mul_zero,add_zero] at mass
  exact_mod_cast mass
 have st: ∑i,(t i:ℝ)^2=21+(δ:ℝ)^2:=by
  have sq (i:ι):(t i:ℝ)^2=1+(if i=p then (δ:ℝ)^2-1 else 0):=by
   by_cases h:i=p
   ·subst i;norm_num [pad]
   ·rcases sign i h with he|he<;>norm_num [he,h]
  simp_rw [sq,sum_add_distrib]
  simp [card]
  ring
 have expand (i:ι):
   ((z i:ℝ)+a*t i)^2=((z i^2:ℤ):ℝ)+2*a*((t i*z i:ℤ):ℝ)+a^2*(t i:ℝ)^2:=by
  push_cast
  ring
 simp_rw [expand] at norm
 rw [sum_add_distrib,sum_add_distrib,<-mul_sum,<-mul_sum,st,<-Int.cast_sum,<-Int.cast_sum] at norm
 have eq:(E:ℝ)+2*a*B+a^2*(21+(δ:ℝ)^2)=0:=by
  unfold E B
  rw [Int.cast_sub]
  norm_num
  push_cast at norm
  linarith
 have a1 (i:ι):0≤z i^2-z i:=by
  rcases le_or_gt (z i) 0 with h|h
  ·nlinarith
  ·have:1≤z i:=by omega
   nlinarith
 have es:E= ∑i,(z i^2-z i):=by rw [sum_sub_distrib,sz]
 have a2 (i:ι):z i^2-z i≤E:=by
  rw [es]
  exact single_le_sum (f:=fun j=>z j^2-z j) (fun j _=>a1 j) (mem_univ i)
 have par:Even E:=by
  rw [even_iff_two_dvd,es]
  apply dvd_sum
  intro i _
  rw [sq,<-mul_sub_one]
  rcases Int.even_or_odd (z i) with ⟨k,h⟩|⟨k,h⟩
  ·exact dvd_mul_of_dvd_left (by omega) _
  ·exact dvd_mul_of_dvd_right (by omega) _
 have odd:Odd B:=by
  have hd:2∣B- ∑i,z i:=by
   unfold B
   rw [<-sum_sub_distrib]
   apply dvd_sum
   intro i _
   rw [<-sub_one_mul]
   apply dvd_mul_of_dvd_left
   by_cases h:i=p
   ·rw [h,pad];omega
   ·rcases sign i h with e|e<;>rw [e]<;>norm_num
  rw [sz] at hd
  obtain ⟨k,hk⟩:=hd
  exact ⟨k+1,by omega⟩
 have a0: |B+δ*z p| ≤E+3-z p^2:=by
  let U:=univ.erase p
  have hb:(∑i∈U,t i*z i)=B+δ*z p:=by
   have h:=sum_erase_add (s:=univ) (fun i=>t i*z i) (mem_univ p)
   rw [pad] at h
   unfold U B
   linarith
  have hq:(∑i∈U,z i^2)=E+3-z p^2:=by
   unfold U E
   linarith [sum_erase_add (s:=univ) (fun i=>z i^2) (mem_univ p)]
  rw [<-hb,<-hq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  have ne:=(mem_erase.mp hj).1
  have c:0≤z j^2+z j:=by
   by_cases h:z j≥0
   ·nlinarith
   ·have:z j≤ -1:=by omega
    nlinarith
  rw [abs_le]
  rcases sign j ne with s|s<;>rw [s]<;>constructor<;>linarith [a1 j]
 rcases cS δ E B (z p) a side ((a1 p).trans (a2 p)) par odd a0 (a2 p) ab eq with h|h
 ·have bin (i):z i=0\/z i=1:=by
   have zero:z i*(z i-1)=0:=by nlinarith [a2 i,a1 i]
   rcases mul_eq_zero.mp zero with h|h<;>omega
  have small: |B| ≤δ+2:=by
   rw [h,abs_le] at a0
   rw [abs_le]
   rcases bin p with hp|hp<;>rw [hp] at a0<;>norm_num at a0<;>omega
  have hz:a*(2*(B:ℝ)+(21+(δ:ℝ)^2)*a)=0:=by
   rw [h,Int.cast_zero] at eq
   linarith
  left
  refine ⟨bin,odd,small,?_⟩
  rcases mul_eq_zero.mp hz with h|h
  ·exact Or.inl h
  ·exact Or.inr (by linarith)
 ·obtain ⟨b1,hp,hb,he,hy⟩:=h
  right
  refine ⟨b1,hp,hb,by unfold E at he;omega,?_⟩
  have ay:y=(B:ℝ)+(21+(δ:ℝ)^2)*a:=by
   have ax (j:ι):(t j:ℝ)*((z j:ℝ)+a*t j)=
     ((t j*z j:ℤ):ℝ)+(t j:ℝ)^2*a:=by push_cast;ring
   unfold y B
   simp_rw [ax]
   rw [sum_add_distrib,<-sum_mul,st,<-Int.cast_sum]
  rw [ay]
  exact hy
theorem d0 {α:Type} [Fintype α] (y:α->ℝ)
  (pair: ∀i j, ∃n:ℤ,y i*y j=n)
  (total: ∑i,(y i)^2=552) (i:α):(y i)^2≠29:=by
 intro hi
 choose n hn using pair
 have div (j:α):29∣n j j:=by
  have e:(n i j)^2=29*n j j:=by
   have t:((n i j:ℤ):ℝ)^2=29*((n j j:ℤ):ℝ):=by
    rw [<-hn,<-hn,mul_pow,hi,sq]
   exact_mod_cast t
  have prime:Prime (29:ℤ):=by norm_num
  have h:29∣n i j:=prime.dvd_of_dvd_pow (show 29∣(n i j)^2 from ⟨_,e⟩)
  obtain ⟨m,hm⟩:=h
  refine ⟨m^2, ?_⟩
  rw [hm] at e
  linarith
 have e: ∑j,n j j=552:=by
  simp_rw [sq,hn] at total
  exact_mod_cast total
 have h:29∣ ∑j,n j j:=dvd_sum (fun j _=>div j)
 rw [e] at h
 norm_num at h
end o
namespace o
open Finset
theorem dz {α:Type} [Fintype α] (D:Finset α) (y:α->ℝ)
  (many:15≤D.card) (total: ∑i,(y i)^2=360):
  ∃x∈D,(y x)^2<25:=by
 by_contra! bad
 have h:(D.card:ℝ)*25≤ ∑i,(y i)^2:=by
  calc
   _= ∑ _i∈D,(25:ℝ):=by simp
   _≤ ∑i∈D,(y i)^2:=sum_le_sum (fun i hi=>bad i hi)
   _≤ _:=sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun i _ _=>sq_nonneg _)
 have:(15:ℝ)≤D.card:=by exact_mod_cast many
 linarith
theorem cZ {α:Type} [Fintype α]
  (δ:ℤ) (D:Finset α) (y:α->ℝ) (B E:α->ℤ)
  (side:δ=1\/δ=3\/δ=5)
  (a1:D.Nonempty) (many:δ=3->15≤D.card)
  (total: ∑x,(y x)^2=12*(21+(δ:ℝ)^2))
  (pair: ∀i j, ∃n:ℤ,y i*y j=n)
  (a2: ∀x∈D,(y x)^2=(B x:ℝ)^2-(21+(δ:ℝ)^2)*(E x:ℝ))
  (cases: ∀x∈D,((Odd (B x)/\ |B x| ≤δ+2/\E x=0)\/(δ=5/\y x^2=29))):
  ∃x∈D,Odd (B x)/\ |B x| ≤δ+2/\E x=0/\(δ=3-> |B x| ≤3):=by
 obtain ⟨x,hx,small⟩: ∃x∈D,(δ=3->(y x)^2<25):=by
  rcases side with h|h|h
  ·obtain ⟨x,hx⟩:=a1
   exact ⟨x,hx,fun h'=>by omega⟩
  ·obtain ⟨x,hx,low⟩:=dz D y (many h) (by rw [h] at total;norm_num at total;exact total)
   exact ⟨x,hx,fun _=>low⟩
  ·obtain ⟨x,hx⟩:=a1
   exact ⟨x,hx,fun h'=>by omega⟩
 rcases cases x hx with ⟨odd,upper,zero⟩|⟨ab,ax⟩
 ·refine ⟨x,hx,odd,upper,zero,?_⟩
  intro h
  have e:=a2 x hx
  rw [zero,Int.cast_zero,mul_zero,sub_zero] at e
  have low:(B x)^2<25:=by
   exact_mod_cast (show (B x:ℝ)^2<25 by rw [<-e];exact small h)
  obtain ⟨k,hk⟩:=odd
  have l: -5<B x:=by nlinarith
  have r:B x<5:=by nlinarith
  rw [abs_le]
  omega
 ·rw [ab] at total
  norm_num at total
  exact (d0 y pair total x ax).elim
end o
namespace o
open Finset
private theorem bH {ι:Type} [Fintype ι]
  (p:ι) (t z:ι->ℤ) (δ:ℤ) (a:ℝ) (B E:ℤ)
  (card:Fintype.card ι=22) (pad:t p= -δ)
  (side:δ=1\/δ=3\/δ=5)
  (sign: ∀j,j≠p->t j=1\/t j= -1)
  (bal: ∑j,t j=0) (ab: |a| ≤1/2)
  (mass: ∑i,((z i:ℝ)+a*t i)=3)
  (norm: ∑i,((z i:ℝ)+a*t i)^2=3)
  (a1:B= ∑i,t i*z i) (a2:E=(∑i,z i^2)-3):
  (Odd B/\ |B| ≤δ+2/\E=0)\/(δ=5/\B^2=121/\E=2):=by
 rcases cM p t z δ a card pad side sign bal ab mass norm with
  ⟨bin,odd,small,_⟩|⟨five,_,neg,eq,_⟩
 ·have sz: ∑i,z i=3:=by
   rw [sum_add_distrib,<-mul_sum,<-Int.cast_sum,<-Int.cast_sum,bal] at mass
   simp only [Int.cast_zero,mul_zero,add_zero] at mass
   exact_mod_cast mass
  have sq: ∑i,(z i)^2= ∑i,z i:=by
   apply sum_congr rfl
   intro i _
   rcases bin i with h|h<;>simp [h]
  rw [a1,a2,sq,sz,sub_self]
  exact Or.inl ⟨odd,small,rfl⟩
 ·right
  rw [a1,a2,neg,eq]
  exact ⟨five,by norm_num,by norm_num⟩
set_option maxHeartbeats 800000 in
theorem e5 {ι:Type} [Fintype ι]
  (p:ι) (t:ι->ℤ) (δ:ℤ) (D:Finset (Fin 157))
  (z:Fin 157->ι->ℤ) (a y:Fin 157->ℝ) (B E:Fin 157->ℤ)
  (card:Fintype.card ι=22) (pad:t p= -δ)
  (side: |δ| =1\/ |δ| =3\/ |δ| =5)
  (sign: ∀j,j≠p->t j=1\/t j= -1)
  (bal: ∑j,t j=0) (b2:D.Nonempty) (many: |δ|=3->15≤D.card)
  (total: ∑x,(y x)^2=12*(21+(δ:ℝ)^2))
  (pair: ∀i j, ∃n:ℤ,y i*y j=n)
  (ay: ∀x, |a x| ≤1/2)
  (mass: ∀x∈D, ∑i,((z x i:ℝ)+a x*t i)=3)
  (norm: ∀x∈D, ∑i,((z x i:ℝ)+a x*t i)^2=3)
  (a1: ∀x,B x= ∑i,t i*z x i)
  (a2: ∀x∈D,E x=(∑i,z x i^2)-3)
  (_defy: ∀x,y x=(B x:ℝ)+(21+(δ:ℝ)^2)*a x)
  (ab: ∀x∈D,(y x)^2=(B x:ℝ)^2-(21+(δ:ℝ)^2)*(E x:ℝ)):
  ∃x∈D,Odd (B x)/\ |B x| ≤ |δ|+2/\E x=0/\(|δ| =3-> |B x| ≠5):=by
 have cases (x) (hx:x∈D):
   (Odd (B x)/\ |B x| ≤ |δ|+2/\E x=0)\/(|δ| =5/\(B x)^2=121/\E x=2):=by
  by_cases nonneg:0≤δ
  ·rw [abs_of_nonneg nonneg] at side⊢
   exact bH p t (z x) δ (a x) (B x) (E x) card pad side sign bal (ay x)
    (mass x hx) (norm x hx) (a1 x) (a2 x hx)
  rw [abs_of_neg (lt_of_not_ge nonneg)] at side⊢
  have a3 (j) (hj:j≠p): -t j=1\/ -t j= -1:=by
   rcases sign j hj with h|h<;>norm_num [h]
  have flipped:=bH p (fun j=> -t j) (z x) (-δ) (-a x) (-(B x)) (E x)
   card (by simp [pad]) side a3 (by rw [sum_neg_distrib,bal,neg_zero])
   (by rw [abs_neg];exact ay x) (by simpa using mass x hx)
   (by simpa using norm x hx) (by simp [a1,sum_neg_distrib]) (a2 x hx)
  simpa only [neg_sq,abs_neg,odd_neg] using flipped
 have sq:((|δ|:ℤ):ℝ)^2=(δ:ℝ)^2:=by rw [Int.cast_abs,sq_abs]
 have b1 (x) (hx:x∈D):
   (Odd (B x)/\ |B x| ≤ |δ|+2/\E x=0)\/(|δ| =5/\(y x)^2=29):=by
  rcases cases x hx with h|⟨ax,b,e⟩
  ·exact Or.inl h
  have t:(δ:ℝ)^2=25:=by rw [<-sq,ax];norm_num
  have u:(B x:ℝ)^2=121:=by exact_mod_cast b
  right
  refine ⟨ax, ?_⟩
  rw [ab x hx,u,e,t]
  norm_num
 obtain ⟨x,hx,odd,b,e,small⟩:=cZ |δ| D y B E side b2 many
  (by rw [sq];exact total) pair (by rw [sq];exact ab) b1
 exact ⟨x,hx,odd,b,e,fun h=>ne_of_lt ((small h).trans_lt (by norm_num))⟩
end o
namespace o
open Finset
theorem di {ι:Type} [Fintype ι] (s:ι->ℤ) (N:ℤ)
  (d:Fin 157->ℕ) (z:Fin 157->ι->ℤ) (a:Fin 157->ℝ)
  (Y:Fin 157->ι->ℝ) (sz: ∑j,s j=0) (ss: ∑j,(s j)^2=N)
  (shift: ∀x j,Y x j=(z x j:ℝ)+a x*s j)
  (mass: ∀x, ∑j,Y x j=(d x:ℝ))
  (norm: ∀x, ∑j,(Y x j)^2=(d x:ℝ))
  (pair: ∀x y, ∃k:ℤ, ∑j,Y x j*Y y j=(k:ℝ)):
  let B:=fun x=> ∑j,s j*z x j
  let E:=fun x=>(∑j,(z x j)^2)-(d x:ℤ)
  let y:=fun x=> ∑j,(s j:ℝ)*Y x j
  (∀x, ∑j,z x j=(d x:ℤ))/\(∀x,y x=(B x:ℝ)+N*a x)/\(∀x,(E x:ℝ)+2*a x*B x+N*(a x)^2=0)/\
  (∀x i, ∃k:ℤ,y x*y i-(B x:ℝ)*B i=(N:ℝ)*k):=by
 intro B E y
 have expansion (x i:Fin 157):
   ∑j,Y x j*Y i j=((∑j,z x j*z i j:ℤ):ℝ)+a x*B i+a i*B x+(a x*a i)*N:=by
  have term (j:ι):Y x j*Y i j=((z x j*z i j:ℤ):ℝ)+a x*((s j*z i j:ℤ):ℝ)+
    a i*((s j*z x j:ℤ):ℝ)+(a x*a i)*(((s j)^2:ℤ):ℝ):=by
   rw [shift,shift]
   push_cast
   ring
  simp_rw [term,sum_add_distrib,<-mul_sum,<-Int.cast_sum,ss]
  rfl
 have proj (x:Fin 157):y x=(B x:ℝ)+N*a x:=by
  have term (j:ι):(s j:ℝ)*Y x j=
    ((s j*z x j:ℤ):ℝ)+a x*(((s j)^2:ℤ):ℝ):=by
   rw [shift]
   push_cast
   ring
  unfold y B
  simp_rw [term,sum_add_distrib,<-mul_sum,<-Int.cast_sum,ss,mul_comm (a x)]
 refine ⟨?_,proj,?_,?_⟩
 ·intro x
  have h:=mass x
  simp_rw [shift,sum_add_distrib,<-mul_sum,<-Int.cast_sum,sz] at h
  rw [Int.cast_zero,mul_zero,add_zero] at h
  exact_mod_cast h
 ·intro x
  have hx:=expansion x x
  simp_rw [<-sq] at hx
  rw [norm] at hx
  unfold E
  rw [Int.cast_sub,Int.cast_natCast]
  linarith
 ·intro x i
  obtain ⟨k,hk⟩:=pair x i
  refine ⟨k- ∑j,z x j*z i j,?_⟩
  rw [proj,proj,Int.cast_sub,<-hk,expansion]
  ring
end o
namespace o
open Finset
theorem bG {ι:Type} [Fintype ι] (p:ι) (s:ι->ℤ) (N:ℤ)
  (Y:Fin 157->ι->ℝ) (z:Fin 157->ι->ℤ) (a y:Fin 157->ℝ)
  (B:Fin 157->ℤ) (sz: ∑j,s j=0) (ss: ∑j,(s j)^2=N)
  (pos:0<N) (shift: ∀x j,Y x j=(z x j:ℝ)+a x*s j)
  (a1: ∀x,y x=(B x:ℝ)+N*a x)
  (dot: ∀x,y x= ∑j,(s j:ℝ)*Y x j)
  (σ:ℤ) (pm:σ=1\/σ= -1)
  (a2: ∀x, ∃k:ℤ,(s p:ℝ)*((σ:ℝ)*y x-B x)=(N:ℝ)*k):
  ∃g:ι->ℝ,(∑j,(g j)^2)=1/\(∑j,g j)=1/\ ∀x, ∃k:ℤ, ∑j,g j*Y x j=(k:ℝ):=by
 classical
 let c:=((σ:ℝ)-1)*s p/N
 let e:=fun j:ι=>if j=p then (1:ℝ) else 0
 have ne:(N:ℝ)≠0:=by exact_mod_cast pos.ne'
 have h1: ∑j,e j=1:=by simp [e]
 have h2: ∑j,(e j)^2=1:=by simp [e,ite_pow]
 have he (w:ι->ℝ): ∑j,e j*w j=w p:=by simp [e,ite_mul]
 have hs: ∑j,(s j:ℝ)^2=(N:ℝ):=by exact_mod_cast ss
 have hz: ∑j,(s j:ℝ)=0:=by exact_mod_cast sz
 refine ⟨fun j=>e j+c*s j, ?_, ?_, ?_⟩
 ·have term (j):(e j+c*s j)^2=(e j)^2+2*c*(e j*s j)+c^2*(s j:ℝ)^2:=by ring
  simp_rw [term,sum_add_distrib,<-mul_sum,h2,he (fun j=>(s j:ℝ)),hs]
  unfold c
  rcases pm with h|h<;>rw [h]<;>push_cast<;>field_simp<;>ring
 ·rw [sum_add_distrib,<-mul_sum,h1,hz,mul_zero,add_zero]
 ·intro x
  obtain ⟨k,hk⟩:=a2 x
  refine ⟨z x p+k,?_⟩
  simp_rw [add_mul,mul_assoc c,sum_add_distrib,he (Y x),<-mul_sum,<-dot x]
  rw [shift,Int.cast_add]
  unfold c
  field_simp
  linear_combination hk-(s p:ℝ)*(a1 x)
end o
namespace o
open Finset
set_option maxHeartbeats 1500000 in
theorem bL {ι:Type} [Fintype ι] (p:ι) (s:ι->ℤ) (N:ℤ)
  (d:Fin 157->ℕ) (z:Fin 157->ι->ℤ) (a:Fin 157->ℝ)
  (Y:Fin 157->ι->ℝ) (sz: ∑j,s j=0) (ss: ∑j,(s j)^2=N)
  (shift: ∀x j,Y x j=(z x j:ℝ)+a x*s j)
  (mass: ∀x, ∑j,Y x j=(d x:ℝ))
  (norm: ∀x, ∑j,(Y x j)^2=(d x:ℝ))
  (pair: ∀x y, ∃k:ℤ, ∑j,Y x j*Y y j=(k:ℝ))
  (a2: ∀x, |a x| ≤1/2) (card:Fintype.card ι=22)
  (side: ∀j,j≠p->s j=1\/s j= -1)
  (total: ∑x,(∑j,(s j:ℝ)*Y x j)^2=12*(N:ℝ))
  (cases:(N=22/\(s p=1\/s p= -1)/\ ∃x,(∑j,(s j:ℝ)*Y x j)≠0/\d x≤5)\/(∃δ:ℤ,s p= -δ/\(|δ|=1\/ |δ|=3\/ |δ|=5)/\N=21+δ^2/\14≤(univ.filter (fun x=>d x=3)).card/\
    (|δ|=3->23≤(univ.filter (fun x=>d x=3)).card))):
  ∃g:ι->ℝ,(∑j,(g j)^2)=1/\(∑j,g j)=1/\ ∀x, ∃k:ℤ, ∑j,g j*Y x j=(k:ℝ):=by
 classical
 let B:=fun x=> ∑j,s j*z x j
 let E:=fun x=>(∑j,(z x j)^2)-(d x:ℤ)
 let y:=fun x=> ∑j,(s j:ℝ)*Y x j
 obtain ⟨mz,dy,eq,prod⟩:=di s N d z a Y sz ss shift mass norm pair
 change ∀x,y x=(B x:ℝ)+N*a x at dy
 change ∀x,(E x:ℝ)+2*a x*B x+N*(a x)^2=0 at eq
 change ∀x i, ∃k:ℤ,y x*y i-(B x:ℝ)*B i=(N:ℝ)*k at prod
 change ∑x,(y x)^2=12*(N:ℝ) at total
 rcases cases with ⟨rfl,hp,x,hx,low⟩|⟨δ,pad,opts,rfl,num,many⟩
 ·have sign (j):s j=1\/s j= -1:=by
   by_cases h:j=p
   ·exact h.symm▸hp
   exact side j h
  obtain ⟨ay,pos,even⟩:=ck s (z x) (d x) sign (mz x) low
  norm_num at dy eq prod total
  obtain ⟨_,σ,pm,a1⟩:=dq B E a y x hx ay pos even (a2 x) dy eq (prod x) total
  apply bG p s 22 Y z a y B sz ss (by norm_num) shift (by simpa using dy) (fun _=>rfl) σ pm
  intro i
  obtain ⟨k,hk⟩:=a1 i
  exact ⟨s p*k,by rw [hk];push_cast;ring⟩
 ·let D:=univ.filter (fun x=>d x=3)
  have inside (x) (hx:x∈D):d x=3:=(mem_filter.mp hx).2
  have yi (i j): ∃n:ℤ,y i*y j=n:=by
   obtain ⟨k,hk⟩:=prod i j
   exact ⟨(21+δ^2)*k+B i*B j,by push_cast at hk⊢;linarith⟩
  have ax (x) (_:x∈D):
    (y x)^2=(B x:ℝ)^2-(21+(δ:ℝ)^2)*(E x:ℝ):=by
   rw [dy]
   push_cast at eq⊢
   linear_combination (21+(δ:ℝ)^2)*eq x
  have ab:D.Nonempty:=card_pos.mp (lt_of_lt_of_le (by decide) num)
  obtain ⟨x,_,odd,bound,zero,good⟩:=e5 p s δ D z a y B E card pad opts side sz ab
   (fun h=>le_trans (by decide) (many h)) (by push_cast at total;exact total) yi a2
   (fun i hi=>by simpa only [shift,inside i hi,Nat.cast_ofNat] using mass i)
   (fun i hi=>by simpa only [shift,inside i hi,Nat.cast_ofNat] using norm i)
   (fun _=>rfl) (fun i hi=>by simp [E,inside i hi]) (by push_cast at dy;exact dy) ax
  obtain ⟨σ,pm,a1⟩:=dP δ (21+δ^2) B E a y x opts rfl zero odd bound good dy eq (prod x)
  apply bG p s (21+δ^2) Y z a y B sz ss (by positivity) shift dy (fun _=>rfl) σ pm
  intro i
  obtain ⟨k,hk⟩:=a1 i
  exact ⟨-k,by rw [pad,Int.cast_neg,neg_mul,hk,Int.cast_neg,mul_neg]⟩
end o
namespace o
open Finset
theorem el
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (hn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (y:Fin 157->ℝ) (lines: ∀b∈S, ∑x∈b,y x=0)
  (total: ∑x,(y x)^2=264):
  ∃x,y x≠0/\13-(S.filter (x∈ ·)).card≤5:=by
 classical
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 let F:=univ.filter (fun x=>y x≠0)
 have hf (x):x∈F↔y x≠0:=by simp [F]
 have nonempty:F.Nonempty:=by
  by_contra empty
  have zero (x):y x=0:=by
   by_contra ne
   exact empty ⟨x,(hf x).mpr ne⟩
  simp [zero] at total
 have support (b) (hb:b∈S):(b∩F).card≠1:=by
  intro single
  obtain ⟨x,hx,uniq⟩:=card_eq_one_iff_existsUnique.mp single
  obtain ⟨ab,a2⟩:=mem_inter.mp hx
  have others: ∀z∈b.erase x,y z=0:=by
   intro z hz
   obtain ⟨ne,ax⟩:=mem_erase.mp hz
   by_contra nonzero
   exact ne (uniq z (mem_inter.mpr ⟨ax,(hf z).mpr nonzero⟩))
  have eq:=lines b hb
  rw [<-add_sum_erase _ _ ab,sum_eq_zero others,add_zero] at eq
  exact (hf x).mp a2 eq
 have deg (x) (_:x∈F):d x+(S.filter (x∈ ·)).card=13:=Nat.sub_add_cancel (ai S hs hm x)
 have total: ∑x,d x*(d x-2)=176:=by
  have h:(∑x,((d x*(d x-2):ℕ):ℤ))=176:=by
   rw [<-aM S hc hs hm]
   apply sum_congr rfl
   intro x _
   change ((d x*(d x-2):ℕ):ℤ)=(d x:ℤ)*((d x:ℤ)-2)
   by_cases h0:d x=0
   ·simp [h0]
   have hx:=hn x
   have h2:2≤d x:=by unfold d at*;omega
   rw [Nat.cast_mul,Nat.cast_sub h2]
   norm_num
  exact_mod_cast h
 have a1: ∑x∈F,d x*(d x-2)≤176:=le_trans (sum_le_sum_of_subset (subset_univ F)) total.le
 obtain ⟨x,hx,small⟩:=aa.ba S F d nonempty hm deg
  (fun y _=>az S hc hs hm hn y) a1 support
 exact ⟨x,(hf x).mp hx,small⟩
end o
namespace o
open Finset ak
set_option maxHeartbeats 2000000 in
private theorem dN
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (hn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12):
  let d:=fun y:Fin 157=>13-(S.filter (y∈ ·)).card
  let X:=univ.filter (fun x=>3≤d x)
  let q:= ∑x∈X,d x
  let n:=X.card
  let D:=det n q
  let T:=den n q
  (∑x∈X,d x^2)=176+2*q/\q*q≤n*(176+2*q)/\0<T/\(22*T≤21*(12*D)->14≤O d 3)/\(30*T≤21*(12*D)->23≤O d 3):=by
 intro d X q n D T
 have a1 (x):d x≤10/\d x≠1:=by
  refine ⟨az S hc hs hm hn x, ?_⟩
  have:=hn x
  unfold d
  omega
 let a:=O d
 have total:2*a 2+mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10)=286:=by
  have h: ∑x,d x=286:=au S hc hs hm
  have t:=ac d a1 (fun i=>i) rfl
  unfold mass a
  omega
 have eqn:n=count (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10):=by
  have t:=ac d a1 (fun i=>if 3≤ i then 1 else 0) rfl
  rw [<-sum_filter,sum_const,smul_eq_mul,mul_one] at t
  norm_num [count,n,X,a] at t⊢
  exact t
 have a2:q=mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10):=by
  have t:=ac d a1 (fun i=>if 3≤ i then i else 0) rfl
  rw [<-sum_filter] at t
  norm_num [mass,q,X,a] at t⊢
  exact t
 have a0:3*a 3+8*a 4+15*a 5+24*a 6+35*a 7+48*a 8+63*a 9+80*a 10=176:=by
  have h: ∑x,d x^2=748:=aH S hc hs hm
  have t:=ac d a1 (fun i=>i^2) rfl
  change ∑x,d x^2= _ at t
  norm_num at t
  unfold mass at total
  unfold a at total⊢
  omega
 have ss:(∑x∈X,d x^2)=176+2*q:=by
  have t:=ac d a1 (fun i=>if 3≤ i then i^2 else 0) rfl
  rw [<-sum_filter] at t
  rw [a2]
  norm_num [X,mass,a] at a0 t⊢
  omega
 have ge (k:ℕ) (hk:a k≠0):q+6*(12*k)≤286+2*(k*(34-k)):=by
  obtain ⟨x,hx⟩:=card_pos.mp (Nat.pos_of_ne_zero hk:0<(univ.filter (fun x=>d x=k)).card)
  have h:=bd S hc hs hm hn x
  change (∑y,if d y≤2 then 0 else d y)+6*(12*d x)≤286+2*(d x*(34-d x)) at h
  have he (y):(if d y≤2 then 0 else d y)=if 3≤d y then d y else 0:=by split<;>split<;>omega
  simp_rw [he] at h
  rw [<-sum_filter,(mem_filter.mp hx).2] at h
  exact h
 have h:=aw a0 total
 rw [<-a2] at total
 have r:=h (fun p=>by have:=ge 7 p;norm_num at this;omega)
  (fun p=>by have:=ge 8 p;norm_num at this;omega)
  (fun p=>by have:=ge 9 p;norm_num at this;omega)
  (fun p=>by have:=ge 10 p;norm_num at this;omega)
 unfold T D
 rw [eqn,a2]
 exact ⟨by rw [<-a2];exact ss,r.1,r.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2.1⟩
theorem eh
  (S:Finset (Finset (Fin 157))) (ax:S.card=135)
  (b2: ∀b∈S,b.card=13)
  (b1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (a2: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (ay: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (bn: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (a1: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (hv:v0∈V) (bs:inner ℝ v0 v0=22)
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (w:EuclideanSpace ℝ (Fin 157)) (hw:w∈V)
  (proj:inner ℝ w v0=inner ℝ w w)
  (br: ∀x,(S.filter (x∈ ·)).card=11->inner ℝ w (u x)=0)
  (δ:ℤ) (ab: |δ| =1\/ |δ| =3\/ |δ| =5)
  (hh:inner ℝ w w=1+(δ:ℝ)^2/21):
  14≤O (fun x=>13-(S.filter (x∈ ·)).card) 3/\
  (|δ| =3->23≤O (fun x=>13-(S.filter (x∈ ·)).card) 3):=by
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 let X:=univ.filter (fun x=>3≤d x)
 let z:=fun x=>inner ℝ w (u x)
 let h:=inner ℝ w w
 have zero (x) (hx:x∉X):z x=0:=by
  have low:d x<3:=by simpa [X] using hx
  by_cases he:d x=0
  ·have hu:inner ℝ (u x) (u x)=0:=by
    rw [ay,show 13-(S.filter (x∈ ·)).card=0 from he]
    norm_num
   unfold z
   rw [inner_self_eq_zero.mp hu,inner_zero_right]
  ·apply br
   have:=a2 x
   unfold d at*
   omega
 have sz: ∑x∈X,z x=13*h:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>zero x hx)]
  unfold z h
  rw [<-inner_sum,total,inner_smul_right,proj]
 have bz: ∑x∈X,(d x:ℝ)*z x=34*h:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>by rw [zero x hx,mul_zero])]
  have ht:=a1 v0 hv w hw
  rw [bs,real_inner_comm w v0,proj] at ht
  simp_rw [bn] at ht
  unfold d z h
  linarith
 have c0: ∑x∈X,z x^2=12*h+h^2:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>by simp [zero x hx])]
  unfold z h
  simp_rw [sq]
  rw [a1 w hw w hw,proj]
 obtain ⟨ss,hd,hp,ratio,high⟩:=dN S ax b2 b1 a2
 let T:=den X.card (∑x∈X,d x)
 let D:=det X.card (∑x∈X,d x)
 have hT:0<(T:ℝ):=by exact_mod_cast (show 0<T from hp)
 have bound:h*(T:ℝ)≤12*(D:ℝ):=projection X d z h (real_inner_self_nonneg) ss sz bz c0 hp hd
 have c1:1≤(δ:ℝ)^2:=by
  rw [<-sq_abs,<-Int.cast_abs]
  rcases ab with e|e|e<;>rw [e]<;>norm_num
 have step (k:ℕ) (l:(k:ℝ)≤21*h):k*T≤21*(12*D):=by
  have e:(k:ℝ)*T≤21*(12*(D:ℝ)):=by
   linarith only [mul_le_mul_of_nonneg_right l hT.le,bound]
  exact_mod_cast e
 change h= _ at hh
 constructor
 ·apply ratio
  apply step
  push_cast
  linarith
 ·intro three
  apply high
  apply step
  have h9:(δ:ℝ)^2=9:=by
   rw [<-sq_abs,<-Int.cast_abs,three]
   norm_num
  push_cast
  linarith
end o
namespace o
open Finset
set_option maxHeartbeats 1200000 in
theorem dL
  (S:Finset (Finset (Fin 157))) (ay:S.card=135)
  (bs: ∀b∈S,b.card=13)
  (bn: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (br: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (c1: ∀x,u x∈V)
  (b1: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (_hoff: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (_hsum_L: ∀L∈S, ∑x∈L,u x=v0)
  (a2: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (bz: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  {m0:ℕ} (size:m0=21) (hv:v0∈V) (vv:inner ℝ v0 v0=22)
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (b2: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (dim:Module.finrank ℝ V=22)
  (A B:Finset (Fin m0)) (cover:A∪B=univ) (a1:Disjoint A B)
  (cross: ∀r,(a r∈A/\b r∈B)\/(a r∈B/\b r∈A))
  (δ:ℤ) (delta:δ=(A.card:ℤ)-B.card)
  (ab: |δ| =1\/ |δ| =3\/ |δ| =5):
  14≤O (fun x=>13-(S.filter (x∈ ·)).card) 3/\
  (|δ| =3->23≤O (fun x=>13-(S.filter (x∈ ·)).card) 3):=by
 classical
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 let U:Fin 157->V:=fun x=>⟨u x,c1 x⟩
 let v':V:=⟨v0,hv⟩
 have root (r:{r//r∈R}):inner ℝ v' (U r.val)=2:=by
  change inner ℝ v0 (u r.val)=2
  rw [a2,(mem_filter.mp r.property).2]
  norm_num
 obtain ⟨e,ev,edge⟩:=coords dim (show m0≤22 by omega) v'
  (fun r:{r//r∈R}=>U r.val) a b hab vv root b2
 let s:Fin m0->ℝ:=fun i=>if i∈A then 1 else-1
 have ax: ∑i,s i=(δ:ℝ):=by
  rw [<-cover,sum_union a1]
  have ha: ∀j∈A,s j=1:=fun j hj=>by simp [s,hj]
  have hb: ∀j∈B,s j= -1:=fun j hj=>by
   have no:j∉A:=fun ha=>disjoint_left.mp a1 ha hj
   simp [s,no]
  rw [sum_congr rfl ha,sum_congr rfl hb,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,delta]
  push_cast
  ring
 let W:EuclideanSpace ℝ (a4 m0):=WithLp.toLp 2
  (Sum.elim (fun i=>(δ:ℝ)/21*s i) (fun _=>(1:ℝ)))
 let w:=e.symm W
 have ew:e w=W:=e.apply_symm_apply W
 have tail:22-m0=1:=by omega
 have ww:inner ℝ w w=1+(δ:ℝ)^2/21:=by
  rw [<-e.inner_map_map,ew,aj,Fintype.sum_sum_type]
  have sq (i:Fin m0):W (.inl i)*W (.inl i)=(δ:ℝ)^2/441:=by
   change ((δ:ℝ)/21*s i)*((δ:ℝ)/21*s i)= _
   unfold s
   split<;>ring
  have one (i:Fin (22-m0)):W (.inr i)*W (.inr i)=1:=one_mul _
  simp_rw [sq,one,sum_const,card_univ,Fintype.card_fin,tail,size,nsmul_eq_mul]
  norm_num
  ring
 have wv:inner ℝ w v'=inner ℝ w w:=by
  rw [ww,<-e.inner_map_map,ew,aj]
  simp_rw [ev,mul_one]
  rw [Fintype.sum_sum_type]
  change (∑i,(δ:ℝ)/21*s i)+ ∑ _:Fin (22-m0),(1:ℝ)= _
  rw [<-mul_sum,ax,sum_const,card_univ,Fintype.card_fin,tail]
  norm_num
  ring
 have c0 (x) (hx:(S.filter (x∈ ·)).card=11):inner ℝ w (U x)=0:=by
  let r:{r//r∈R}:=⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  change inner ℝ w (U r.val)=0
  rw [real_inner_comm,edge r w,ew]
  change (δ:ℝ)/21*s (a r)+(δ:ℝ)/21*s (b r)=0
  rcases cross r with ⟨ha,hb⟩|⟨ha,hb⟩
  ·have no:b r∉A:=fun h=>disjoint_left.mp a1 h hb
   simp [s,ha,no]
  ·have no:a r∉A:=fun h=>disjoint_left.mp a1 h ha
   simp [s,no,hb]
 exact eh S ay bs bn br V u v0 b1 a2 bz hv vv total
  w.val w.property wv c0 δ ab ww
end o
namespace o
open Finset
theorem d4 {ι:Type} [Fintype ι] (s z:ι->ℤ) (a:ℝ) (d:ℕ)
  (card:Fintype.card ι=22)
  (sign: ∀i,s i=1\/s i= -1)
  (b1: |∑i,s i| =2\/ |∑i,s i| =4\/ |∑i,s i| =6)
  (ax: |a| ≤1/2)
  (mass: ∑i,((z i:ℝ)+a*s i)=d)
  (norm: ∑i,((z i:ℝ)+a*s i)^2=d):a=0:=by
 rw [sum_add_distrib,<-mul_sum,<-Int.cast_sum,<-Int.cast_sum] at mass
 have div:(∑i,s i)∣(12:ℤ):=by
  rw [<-abs_dvd]
  rcases b1 with h|h|h<;>rw [h]<;>norm_num
 obtain ⟨t,ht⟩:=div
 let k:ℤ:=t*((d:ℤ)-∑i,z i)
 have hk:12*a=(k:ℝ):=by
  have ay:(12:ℝ)=(∑i,s i:ℤ)*(t:ℝ):=by exact_mod_cast ht
  unfold k
  rw [ay]
  push_cast at mass⊢
  linear_combination (t:ℝ)*mass
 have a2: -6≤k/\k≤6:=by
  obtain ⟨l,r⟩:=abs_le.mp ax
  have e:(-6:ℝ)≤k/\(k:ℝ)≤6:=by constructor<;>linarith
  exact_mod_cast e
 have a1: ∑i,(12*z i+k*s i)^2=144*(d:ℤ):=by
  have eq: ∑i,(12*(z i:ℝ)+(k:ℝ)*s i)^2=144*(d:ℝ):=by
   rw [<-hk,<-norm,mul_sum]
   exact sum_congr rfl fun _ _=>by ring
  exact_mod_cast eq
 have term (i:ι):(12*z i+k*s i)^2=
   144*(z i)^2+24*k*(s i*z i)+k^2:=by
  rcases sign i with e|e<;>rw [e]<;>ring
 simp_rw [term,sum_add_distrib,<-mul_sum,sum_const,card_univ,card,nsmul_eq_mul] at a1
 have ab (j B C:ℤ) (lo: -6≤j) (hi:j≤6)
   (eq:144*C+24*j*B+22*j^2=144*(d:ℤ)):j=0:=by
  interval_cases j<;>norm_num at eq⊢ <;>omega
 have zero:=ab k _ _ a2.1 a2.2 (by simpa only [Nat.cast_ofNat] using a1)
 rw [zero,Int.cast_zero] at hk
 linarith
end o
namespace o
open Finset
set_option maxHeartbeats 2800000 in
theorem cJ
  (S:Finset (Finset (Fin 157))) (ay:S.card=135)
  (bs: ∀b∈S,b.card=13)
  (bn: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (br: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (c5: ∀x,u x∈V)
  (b1: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (c1: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (ab: ∀L∈S, ∑x∈L,u x=v0)
  (bz: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (a2: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  {m0:ℕ} (size:m0=20\/m0=21\/m0=22) (hv:v0∈V) (vv:inner ℝ v0 v0=22)
  (a b:{r//r∈univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)}->Fin m0)
  (hab: ∀r,a r≠b r)
  (b2: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (ca:G.Connected)
  (dim:Module.finrank ℝ V=22)
  (A B:Finset (Fin m0)) (i:Fin m0)
  (cover:A∪B=univ) (a1:Disjoint A B)
  (walk: ∀(x:Fin m0) (w:G.Walk x i),(-1:ℝ)^w.length=if x∈A then (1:ℝ) else-1)
  (cross: ∀r,(a r∈A/\b r∈B)\/(a r∈B/\b r∈A))
  (sizes:8≤A.card/\A.card≤13+(m0-21))
  (da:m0=20->A.card=B.card):
  ∃w∈V,inner ℝ w w=1/\inner ℝ w v0=1/\ ∀x, ∃k:ℤ,inner ℝ w (u x)=(k:ℝ):=by
 classical
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 let m:=m0
 have du:m=20\/m=21\/m=22:=size
 have cy:=congrArg Finset.card cover
 rw [card_union_of_disjoint a1,card_univ,Fintype.card_fin] at cy
 let v:=v0
 have hu:=c5
 have vu:=bz
 have diag:=b1
 have off:=c1
 let U:Fin 157->V:=fun x=>⟨u x,hu x⟩
 let v':V:=⟨v,hv⟩
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 have root (r:{r//r∈R}):inner ℝ v' (U r.val)=2:=by
  change inner ℝ v (u r.val)=2
  rw [vu,(mem_filter.mp r.property).2]
  norm_num
 obtain ⟨e,ev,edge⟩:=coords dim (show m≤22 by omega) v' (fun r:{r//r∈R}=>U r.val) a b hab vv root b2
 let Y:Fin 157->a4 m->ℝ:=fun x j=>e (U x) j
 have pair (x y:Fin 157):(∑j,Y x j*Y y j)=inner ℝ (u x) (u y):=by
  exact (aj (e (U x)) (e (U y))).symm.trans (e.inner_map_map (U x) (U y))
 have c2 (x y:Fin 157): ∃k:ℤ,inner ℝ (u x) (u y)=k:=by
  by_cases h:x=y
  ·subst y
   exact ⟨(d x:ℤ),by rw [diag];simp [d]⟩
  rw [off x y h]
  split
  ·exact ⟨1,by norm_num⟩
  ·exact ⟨0,by norm_num⟩
 have mass (x:Fin 157): ∑j,Y x j=(d x:ℝ):=by
  have h:=e.inner_map_map v' (U x)
  rw [aj] at h
  simp_rw [ev,one_mul] at h
  exact h.trans (vu x)
 have norm (x:Fin 157): ∑j,(Y x j)^2=(d x:ℝ):=by
  simp_rw [sq]
  exact (pair x x).trans (diag x)
 have edges (x:Fin 157) (r:{r//r∈R}):
   ∃k:ℤ,Y x (.inl (a r))+Y x (.inl (b r))=k:=by
  obtain ⟨k,hk⟩:=c2 r.val x
  exact ⟨k,(edge r (U x)).symm.trans hk⟩
 have left: ∑j:Fin m,a3 A B (.inl j)=(A.card:ℤ)-B.card:=by
  rw [<-cover,sum_union a1]
  have ha: ∀j∈A,a3 A B (.inl j)=1:=fun j hj=>by simp [a3,hj]
  have hb: ∀j∈B,a3 A B (.inl j)= -1:=fun j hj=>by
   have no:j∉A:=fun ha=>disjoint_left.mp a1 ha hj
   simp [a3,no]
  rw [sum_congr rfl ha,sum_congr rfl hb,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring
 by_cases c3:m=20
 ·have cr:=da c3
  let s:Fin m->ℤ:=fun j=>a3 A B (.inl j)
  have sign (j:Fin m):s j=1\/s j= -1:=by
   simp [s,a3];exact Classical.em _
  have zero: ∑j,s j=0:=left.trans (by rw [cr,sub_self])
  let t (x:Fin 157):=Y x (.inl i)-(round (Y x (.inl i)):ℝ)
  have used (x:Fin 157) (j:Fin m): ∃k:ℤ,Y x (.inl j)=k+t x*s j:=by
   obtain ⟨p⟩:=ca j i
   obtain ⟨k,hk⟩:=av R a b G hG (fun l=>Y x (.inl l)) (edges x) p
   refine ⟨k+round (Y x (.inl i))*s j, ?_⟩
   rw [walk j p] at hk
   simp only [s,a3,Sum.elim_inl,t]
   split_ifs at hk⊢ <;>push_cast<;>linarith
  choose z hz using used
  have many:=eg S ay bs bn br V u v0 c5 b1 c1 ab bz
    total a2 c3 hv vv a b hab b2 dim A B cover a1 cross cr
  have db (j:a4 m): ∑x,e (U x) j=13:=by
   have h: ∑x,U x=(13:ℝ)•v':=by
    apply Subtype.ext
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,U,v'] using total
   have he:=congrArg (fun l=>l j) (show ∑x,e (U x)=(13:ℝ)•e v' by rw [<-map_sum,h,map_smul])
   simpa [ev] using he
  have frame (W:EuclideanSpace ℝ (a4 m)):
    ∑x,(inner ℝ W (e (U x)))^2=12*inner ℝ W W+(∑j,W j)^2:=by
   let q:=e.symm W
   have eq:e q=W:=e.apply_symm_apply W
   have he (x):inner ℝ W (e (U x))=inner ℝ q.val (u x):=by
    rw [<-eq,e.inner_map_map];rfl
   have dd: ∑j,W j=inner ℝ q.val v0:=by
    change _=inner ℝ q v'
    rw [<-e.inner_map_map,eq,aj]
    simp_rw [ev,mul_one]
   have hw:inner ℝ W W=inner ℝ q.val q.val:=by rw [<-eq,e.inner_map_map];rfl
   simp_rw [he,dd,hw,sq]
   exact a2 q.val q.property q.val q.property
  obtain ⟨W,ww,wv,wi⟩:=dS c3 s z t (fun x=>e (U x)) d sign zero
   (fun _=>abs_sub_round _) hz mass norm
   (fun x y=>by rw [e.inner_map_map];exact c2 x y) many db frame
  let q:=e.symm W
  have eq:e q=W:=e.apply_symm_apply W
  refine ⟨q.val,q.property,?_,?_,?_⟩
  ·change inner ℝ q q=1
   rw [<-e.inner_map_map,eq,ww]
  ·change inner ℝ q v'=1
   rw [<-e.inner_map_map,eq,aj]
   simp_rw [ev,mul_one];exact wv
  ·intro x
   change ∃k:ℤ,inner ℝ q (U x)=(k:ℝ)
   rw [<-e.inner_map_map,eq]
   exact wi x
 have sz:m=21\/m=22:=by omega
 have count: ∑j,a3 A B j=
   (A.card:ℤ)-B.card+((22-m:ℕ):ℤ)*((B.card:ℤ)-A.card):=by
  rw [Fintype.sum_sum_type,left]
  simp [a3];ring
 have bal (h:m=21): ∑j,a3 A B j=0:=by rw [count,show 22-m=1 by omega];norm_num
 choose t z c0 shift using fun x=>e3 sz R a b G hG ca A B i walk bal
  (Y x) (d x) (mass x) (edges x)
 have card:Fintype.card (a4 m)=22:=by
  simp only [a4,Fintype.card_sum,Fintype.card_fin]
  omega
 let s:=a3 A B
 have lift (g:a4 m->ℝ): ∃w∈V,inner ℝ w w= ∑j,(g j)^2/\
   inner ℝ w v= ∑j,g j/\ ∀x,inner ℝ w (u x)= ∑j,g j*Y x j:=by
  let W:EuclideanSpace ℝ (a4 m):=WithLp.toLp 2 g
  let q:=e.symm W
  have eq:e q=W:=e.apply_symm_apply W
  refine ⟨q.val,q.property,?_,?_,?_⟩
  ·change inner ℝ q q= _
   rw [<-e.inner_map_map,eq,aj]
   simp [W,sq]
  ·change inner ℝ q v'= _
   rw [<-e.inner_map_map,eq,aj]
   simp [W,ev]
  ·intro x
   change inner ℝ q (U x)= _
   rw [<-e.inner_map_map,eq,aj]
 have finish (g:a4 m->ℝ) (ww: ∑j,(g j)^2=1) (wv: ∑j,g j=1)
   (wi: ∀x, ∃k:ℤ, ∑j,g j*Y x j=(k:ℝ)):
   ∃w∈V,inner ℝ w w=1/\inner ℝ w v0=1/\ ∀x, ∃k:ℤ,inner ℝ w (u x)=(k:ℝ):=by
  obtain ⟨w,hw,h1,h2,h3⟩:=lift g
  exact ⟨w,hw,h1.trans ww,h2.trans wv,fun x=>by rw [h3];exact wi x⟩
 by_cases simple:m=22/\A.card≠B.card
 ·obtain ⟨h,dr⟩:=simple
  have sign (j:a4 m):a3 A B j=1\/a3 A B j= -1:=by
   cases j with
   | inl j=>simp [a3];exact Classical.em _
   | inr j=>have:=j.isLt;omega
  have dm: |∑j,a3 A B j| =2\/ |∑j,a3 A B j| =4\/ |∑j,a3 A B j| =6:=by
   rw [count,show 22-m=0 by omega]
   norm_num
   rw [abs_eq (by norm_num:(0:ℤ)≤2),abs_eq (by norm_num:(0:ℤ)≤4),abs_eq (by norm_num:(0:ℤ)≤6)]
   omega
  let g:a4 m->ℝ:=fun l=>if l=.inl i then 1 else 0
  apply finish g (by simp [g,ite_pow]) (by simp [g])
  intro x
  have ht:=d4 (a3 A B) (z x) (t x) (d x) card sign dm (c0 x)
   (by simpa only [shift] using mass x) (by simpa only [shift] using norm x)
  exact ⟨z x (.inl i),by simp [g,ite_mul,shift,ht]⟩
 have zero: ∑j,s j=0:=by
  rcases sz with h|h
  ·exact bal h
  have eq:A.card=B.card:=by omega
  unfold s
  rw [count,eq]
  ring
 let N:= ∑j,(s j)^2
 let y:=fun x=> ∑j,(s j:ℝ)*Y x j
 obtain ⟨w,hw,ww,wv,wy⟩:=lift (fun j=>(s j:ℝ))
 have cj:inner ℝ w v0=0:=by rw [wv];exact_mod_cast zero
 have ax: ∑x,(y x)^2=12*(N:ℝ):=by
  have c6:=a2 w hw w hw
  rw [cj,ww,mul_zero,add_zero] at c6
  simp_rw [wy] at c6
  unfold N y
  push_cast
  simpa only [sq] using c6
 have cb (x y:Fin 157): ∃k:ℤ, ∑j,Y x j*Y y j=(k:ℝ):=by
  rw [pair]
  exact c2 x y
 have sl (j:Fin m):s (.inl j)=1\/s (.inl j)= -1:=by
  simp [s,a3];exact Classical.em _
 have ss:N=(m:ℤ)+((22-m:ℕ):ℤ)*((A.card:ℤ)-B.card)^2:=by
  have h (j:Fin m):(s (.inl j))^2=1:=by rcases sl j with h|h<;>rw [h]<;>norm_num
  unfold N
  rw [Fintype.sum_sum_type,sum_congr rfl (fun j _=>h j)]
  simp [s,a3];ring
 have cert: ∃g:a4 m->ℝ,(∑j,(g j)^2)=1/\(∑j,g j)=1/\
   ∀x, ∃k:ℤ, ∑j,g j*Y x j=(k:ℝ):=by
  rcases sz with h|h
  ·let l:Fin (22-m):=⟨0,by omega⟩
   let δ:=(A.card:ℤ)-B.card
   have opts: |δ|=1\/ |δ|=3\/ |δ|=5:=by
    unfold δ
    rw [abs_eq (by norm_num:(0:ℤ)≤1),abs_eq (by norm_num:(0:ℤ)≤3),abs_eq (by norm_num:(0:ℤ)≤5)]
    omega
   have many:=dL S ay bs bn br V u v0 c5 b1 c1 ab bz
    total a2 h hv vv a b hab b2 dim A B cover a1 cross δ rfl opts
   apply bL (.inr l) s N d z t Y zero rfl shift mass norm cb c0 card _ ax
   ·right
    refine ⟨δ,?_,opts,?_,many⟩
    ·simp [s,a3,δ]
    ·rw [ss,h];norm_num [δ]
   ·intro j hj
    cases j with
    | inl j=>exact sl j
    | inr j=>exact (hj (congrArg Sum.inr (Fin.ext (by omega)))).elim
  ·have cx:N=22:=by rw [ss,h];norm_num
   have line (b) (hb:b∈S): ∑x∈b,y x=0:=by
    rw [sum_congr rfl (fun x _=>show y x=inner ℝ w (u x) from (wy x).symm)]
    rw [<-inner_sum,ab b hb,cj]
   have small:=el S ay bs bn br y line (by rw [ax,cx];norm_num)
   apply bL (.inl i) s N d z t Y zero rfl shift mass norm cb c0 card _ ax
   ·exact Or.inl ⟨cx,sl i,small⟩
   ·intro j _
    cases j with
    | inl j=>exact sl j
    | inr j=>have:=j.isLt;omega
 obtain ⟨g,g1,g2,g3⟩:=cert
 exact finish g g1 g2 g3
end o
namespace o
open Finset
lemma cu (S:Finset (Finset (Fin 157)))
  (b1: ∀b∈S,b.card=13)
  (ay: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (p:Fin 157) (b2:(S.filter (p∈ ·)).card=12):
  ∃N:Finset (Fin 157),N.card=13/\ ∀L∈S,(N∩L).card=1:=by
 classical
 let D:=S.filter (p∈ ·)
 let U:=D.biUnion fun L=>L.erase p
 have a1: ∀L∈D,L∈S/\p∈L:=fun L hL=>mem_filter.mp hL
 have ax:(D:Set (Finset (Fin 157))).PairwiseDisjoint fun L=>L.erase p:=by
  intro L hL M hM c0
  apply disjoint_left.mpr
  intro z ab c3
  have h1:=card_eq_one_iff_existsUnique.mp (ay L (a1 L hL).1 M (a1 M hM).1 c0)
  exact (mem_erase.mp ab).1 (h1.unique
   (mem_inter.mpr ⟨(mem_erase.mp ab).2,(mem_erase.mp c3).2⟩)
   (mem_inter.mpr ⟨(a1 L hL).2,(a1 M hM).2⟩))
 have c1:p∉U:=by simp [U]
 refine ⟨univ\U, ?_, ?_⟩
 ·have hu:U.card=144:=by
   rw [card_biUnion ax]
   have bz: ∀L∈D,(L.erase p).card=12:=fun L hL=>by
    rw [card_erase_of_mem (a1 L hL).2,b1 L (a1 L hL).1]
   rw [sum_congr rfl bz,sum_const,smul_eq_mul,b2]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hu]
 ·intro L hL
  have heq:(univ\U)∩L=L\U:=by ext z;simp [and_comm]
  rw [heq]
  by_cases a2:p∈L
  ·suffices h:L\U={p} by rw [h,card_singleton]
   ext z
   by_cases hz:z=p
   ·subst hz;simp [a2,c1]
   ·have bs:z∈L->z∈U:=fun ab=>
     mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨hL,a2⟩,mem_erase.mpr ⟨hz,ab⟩⟩
    simpa [hz,mem_sdiff] using bs
  ·have bn:(D:Set (Finset (Fin 157))).PairwiseDisjoint fun M=>L∩M.erase p:=
    fun x hx y hy c2=>(ax hx hy c2).mono inter_subset_right inter_subset_right
   have hsum:(L∩U).card=12:=by
    rw [inter_biUnion,card_biUnion bn]
    have br: ∀M∈D,(L∩M.erase p).card=1:=fun M hM=>by
     have e:L∩M.erase p=L∩M:=by
      ext z;by_cases hz:z=p
      ·subst hz;simp [a2]
      ·simp [hz]
     rw [e]
     exact ay L hL M (a1 M hM).1 (fun h=>a2 (h▸(a1 M hM).2))
    rw [sum_congr rfl br,sum_const,smul_eq_mul,b2]
   have h:=card_sdiff_add_card_inter L U
   rw [hsum,b1 L hL] at h
   omega
set_option maxHeartbeats 2600000 in
theorem cd
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (meet: ∀b∈S, ∀c∈S,b≠c-> ∃! x,x∈b/\x∈c)
  (conn: ∀A B:Finset (Fin 157),A∪B=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)->Disjoint A B->(∀x∈A, ∀y∈B, ∃L∈S,x∈L/\y∈L)->A.Nonempty->B.Nonempty->False):
  ∃T:Finset (Finset (Fin 157)),S⊆T/\T.card=136/\(∀b∈T,b.card=13)/\ ∀b∈T, ∀c∈T,b≠c-> ∃! x,x∈b/\x∈c:=by
 classical
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 have hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1:=
  fun _ hb _ hd h=>aZ meet hb hd h
 have extend (N:Finset (Fin 157)) (size:N.card=13) (cross: ∀L∈S,(N∩L).card=1):
   ∃T:Finset (Finset (Fin 157)),S⊆T/\T.card=136/\(∀b∈T,b.card=13)/\ ∀b∈T, ∀c∈T,b≠c-> ∃! x,x∈b/\x∈c:=by
  have b2:N∉S:=by
   intro mem
   have ab:=cross N mem
   rw [inter_self,size] at ab
   omega
  refine ⟨insert N S,subset_insert _ _, ?_, ?_, ?_⟩
  ·rw [card_insert_of_notMem b2,hc]
  ·intro b hb
   rcases mem_insert.mp hb with rfl | hb
   ·exact size
   ·exact hs b hb
  ·intro b hb c hd h
   rcases mem_insert.mp hb with rfl | ax<;>rcases mem_insert.mp hd with rfl | ay
   ·exact absurd rfl h
   ·simpa using card_eq_one_iff_existsUnique.mp (cross c ay)
   ·have eq:=cross b ax
    rw [inter_comm] at eq
    simpa using card_eq_one_iff_existsUnique.mp eq
   ·exact meet b ax c ay h
 by_cases hn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12
 swap
 ·push Not at hn
  obtain ⟨p,hp⟩:=hn
  obtain ⟨N,size,cross⟩:=cu S hs hm p hp
  exact extend N size cross
 obtain ⟨V,u,v,dim,hu,hv,diag,off,lines,total,vu,vv,a1⟩:=b4 S hc hs hm
 have connected: ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->
   (∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0)->A.Nonempty->B.Nonempty->False:=by
  intro A B he hd zero
  apply conn A B he hd
  intro x hx y hy
  have ne:x≠y:=fun e=>disjoint_left.mp hd hx (e.symm▸hy)
  have h:=zero x hx y hy
  rw [off x y ne] at h
  by_contra! ab
  rw [if_pos ab] at h
  norm_num at h
 obtain ⟨m,hi,a,b,G,hab,_,_,gram,adj,gc⟩:=cw S hc hs hm hn V u v dim hu diag off vu a1 connected
 have res:=fun w hw hp ho=>(b7 S hc hs hm hn V u v diag vu a1 hv vv total w hw hp ho).1
 have lo:=dk S hc hs hm hn V u v hu diag total vu a1 a b hab gram hv vv res
 have ne:m≠23:=fun h=>dn S V u v dim hu hv vu vv h a b hab gram G adj gc
 have size:m=20\/m=21\/m=22:=by omega
 by_cases odd: ∃(i:Fin m) (p:G.Walk i i),Odd p.length
 ·obtain ⟨i,p,hp⟩:=odd
  obtain ⟨w,hw,h1,h2,h3⟩:=cR S hc hs hm hn V u v hu diag off lines vu
   total a1 lo hv vv a b hab gram G adj gc i p hp
  obtain ⟨N,sz,cross⟩:=aP S V u v lines total a1 w hw h1 h2 h3
  exact extend N sz cross
 push Not at odd
 obtain ⟨A,B,_,un,a2,br,walk⟩:=aX G gc ⟨0,by omega⟩ odd
 have cross:=fun r=>br (a r) (b r) ((adj _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩)
 have classes:=dj S hc hs hm hn V u v hu diag total vu a1 a b hab gram hv vv res size A B un a2 cross
 have bn:=congrArg Finset.card un
 rw [card_union_of_disjoint a2,card_univ,Fintype.card_fin] at bn
 have b1 (h:m=20):A.card=B.card:=by
  by_contra bz
  have bs: |(A.card:ℤ)-B.card| =2:=by
   rw [abs_eq (by norm_num:(0:ℤ)≤2)]
   omega
  exact de S hc hs hm hn V u v hu diag off lines vu total a1 h hv vv
   a b hab gram G adj gc dim A B ⟨0,by omega⟩ un a2 walk cross bs
 obtain ⟨w,hw,h1,h2,h3⟩:=cJ S hc hs hm hn V u v hu diag off lines vu
  total a1 size hv vv a b hab gram G adj gc dim A B ⟨0,by omega⟩ un a2 walk cross (by omega) b1
 obtain ⟨N,sz,cr⟩:=aP S V u v lines total a1 w hw h1 h2 h3
 exact extend N sz cr
end o
open Finset o
theorem ej:OMA.aO.H1:=by
 intro S hc hs meet hn conn
 exact o.cd S hc hs meet conn
end
section
open OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1
namespace o
open Finset
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
lemma ad (W:Submodule ℝ E) (x y:E) (hy:y∈W):inner ℝ (W.starProjection x) y=inner ℝ x y:=by
 have h:=(Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal x) y hy
 rw [inner_sub_left] at h
 exact (sub_eq_zero.mp h).symm
lemma dH (W:Submodule ℝ E) (u:Fin 157->E) (v:E)
  (ht: ∀y∈W, ∑x,inner ℝ y (u x)*inner ℝ y (u x)=12*inner ℝ y y+inner ℝ y v*inner ℝ y v):
  ∑x,inner ℝ (W.starProjection (u x)) (W.starProjection (u x))=12*(Module.finrank ℝ W:ℝ)+inner ℝ (W.starProjection v) (W.starProjection v):=by
 let b:=stdOrthonormalBasis ℝ W
 have parse (x:E):inner ℝ (W.starProjection x) (W.starProjection x)=
   ∑i,inner ℝ (b i:E) x*inner ℝ (b i:E) x:=by
  let p:W:=⟨_,W.starProjection_apply_mem x⟩
  change inner ℝ p p= _
  rw [<-b.sum_inner_mul_inner p p]
  apply sum_congr rfl
  intro i _
  simp only [Submodule.coe_inner,p,real_inner_comm _ (b i:E),ad W x _ (b i).property]
 simp_rw [parse]
 rw [sum_comm]
 have one (i):inner ℝ (b i:E) (b i:E)=1:=by
  change inner ℝ (b i) (b i)= _
  simp
 simp_rw [fun i=>ht _ (b i).property,one]
 rw [sum_add_distrib]
 simp [mul_comm]
end o
namespace o
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n:ℕ}
def aq (α:Fin n->E) (w:E):Prop:= ∀c:Fin n->ℤ,let r:= ∑i,(c i:ℝ)•α i
         inner ℝ r r=2-> |inner ℝ w r| ≤1
private lemma cQ (α:Fin n->E) (li:LinearIndependent ℝ α): ∃h:E, ∀i,inner ℝ h (α i)=1:=by
 let S:=Submodule.span ℝ (Set.range α)
 let b:=Module.Basis.span li
 let:FiniteDimensional ℝ S:=Module.Finite.of_basis b
 let:CompleteSpace S:=FiniteDimensional.complete ℝ S
 let f:S→L[ℝ] ℝ:=LinearMap.toContinuousLinearMap (b.constr ℝ (fun _=>(1:ℝ)))
 let y:=(InnerProductSpace.toDual ℝ S).symm f
 refine ⟨y.val,fun i=> ?_⟩
 rw [<-Module.Basis.coe_span_apply li i]
 change inner ℝ ((InnerProductSpace.toDual ℝ S).symm f) (b i)=1
 rw [InnerProductSpace.toDual_symm_apply]
 exact b.constr_basis ℝ (fun _=>(1:ℝ)) i
private def mirror (a w:E):=w-(inner ℝ w a)•a
private lemma bK (a w:E) (ha:inner ℝ a a=2):inner ℝ (mirror a w) (mirror a w)=inner ℝ w w:=by
 simp only [mirror,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,ha,real_inner_comm w a]
 ring
private lemma cX (α:Fin n->E) (diag: ∀i,inner ℝ (α i) (α i)=2)
  (gram: ∀i j, ∃k:ℤ,inner ℝ (α i) (α j)=(k:ℝ))
  (w:E) (i:Fin n) (hw:aq α w):
  aq α (mirror (α i) w):=by
 intro c r hr
 choose m hm using fun j=>gram j i
 let t:ℤ:= ∑j,c j*m j
 have ht:inner ℝ r (α i)=(t:ℝ):=by
  simp [r,t,sum_inner,real_inner_smul_left,hm]
 let d:=fun j=>c j-if j=i then t else 0
 have hd:(∑j,(d j:ℝ)•α j)=mirror (α i) r:=by
  simp [mirror,ht,d,sub_smul,Finset.sum_sub_distrib,ite_smul,r]
 specialize hw d
 dsimp only at hw
 rw [hd] at hw
 have eq:inner ℝ (mirror (α i) w) r=inner ℝ w (mirror (α i) r):=by
  simp only [mirror,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm r (α i)]
  ring
 rw [eq]
 exact hw ((bK _ r (diag i)).trans hr)
theorem dY (α:Fin n->E) (li:LinearIndependent ℝ α)
  (diag: ∀i,inner ℝ (α i) (α i)=2)
  (gram: ∀i j, ∃k:ℤ,inner ℝ (α i) (α j)=(k:ℝ))
  (w:E) (mem:w∈Submodule.span ℝ (Set.range α))
  (integral: ∀i, ∃k:ℤ,inner ℝ w (α i)=(k:ℝ)):
  ∃z∈Submodule.span ℝ (Set.range α),inner ℝ z z=inner ℝ w w/\(∀i, ∃k:ℤ,0≤k/\inner ℝ z (α i)=(k:ℝ))/\(aq α w->aq α z):=by
 obtain ⟨h,hh⟩:=cQ α li
 obtain ⟨N,hN⟩:=exists_nat_gt (inner ℝ w w+inner ℝ h h-2*inner ℝ h w)
 induction N generalizing w with
 | zero=>
  have hp:=real_inner_self_nonneg (x:=w-h)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm h w] at hp
  rw [Nat.cast_zero] at hN
  linarith
 | succ N ih=>
  choose k hk using integral
  by_cases pos: ∀i,0≤k i
  ·exact ⟨w,mem,rfl,fun i=>⟨k i,pos i,hk i⟩,id⟩
  push Not at pos
  obtain ⟨i,hi⟩:=pos
  let v:=mirror (α i) w
  have hv:inner ℝ v v=inner ℝ w w:=bK _ _ (diag i)
  have vm:v∈Submodule.span ℝ (Set.range α):=
   Submodule.sub_mem _ mem (Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))
  have vi: ∀j, ∃m:ℤ,inner ℝ v (α j)=(m:ℝ):=by
   intro j
   obtain ⟨m,hm⟩:=gram i j
   refine ⟨k j-k i*m, ?_⟩
   simp only [v,mirror,inner_sub_left,real_inner_smul_left,hk,hm,Int.cast_sub,Int.cast_mul]
  have vn:inner ℝ v v+inner ℝ h h-2*inner ℝ h v<N:=by
   have a1:(k i:ℝ)≤ -1:=by exact_mod_cast (show k i≤ -1 by omega)
   rw [hv,show inner ℝ h v=inner ℝ h w-(k i:ℝ)*1 by
    simp only [v,mirror,inner_sub_right,real_inner_smul_right,hk,hh]]
   rw [Nat.cast_succ] at hN
   linarith
  obtain ⟨z,mz,hz,pz,bz⟩:=ih v vm vi vn
  exact ⟨z,mz,hz.trans hv,pz,bz∘cX α diag gram w i⟩
end o
namespace o
open Finset
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma dw (u:Fin 157->E) (v r:E)
  (hv:inner ℝ v v=22) (hr:inner ℝ r r=2) (even: ∃k:ℤ,inner ℝ v r=2*(k:ℝ))
  (hs: ∑x,u x=(13:ℝ)•v)
  (ht: ∑x,inner ℝ r (u x)*inner ℝ r (u x)=12*inner ℝ r r+inner ℝ r v*inner ℝ r v)
  (hi: ∀x, ∃k:ℤ,inner ℝ r (u x)=k): |inner ℝ r v| ≤2:=by
 have small:=real_inner_self_nonneg (x:=v-(inner ℝ r v/2)•r)
 rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm r v,hr,hv] at small
 have bound: |∑x,inner ℝ r (u x)| ≤ ∑x,inner ℝ r (u x)*inner ℝ r (u x):=by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _=> ?_)
  obtain ⟨k,hk⟩:=hi x
  rw [hk]
  have h: |k| ≤k*k:=by
   rcases le_total k 0 with h|h
   ·rw [abs_of_nonpos h];rcases eq_or_lt_of_le h with h|h
    ·simp [h]
    ·nlinarith [show k≤ -1 by omega]
   ·rw [abs_of_nonneg h];nlinarith
  exact_mod_cast h
 rw [<-inner_sum,hs,real_inner_smul_right,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<13),ht,hr] at bound
 have low: -7≤ inner ℝ r v:=by nlinarith
 have high:inner ℝ r v≤7:=by nlinarith
 obtain ⟨k,hk⟩:=even
 rw [real_inner_comm r v] at hk
 rcases le_total (inner ℝ r v) 0 with h|h
 ·rw [abs_of_nonpos h] at bound⊢
  by_contra! hn
  have a1:k< -1:=by exact_mod_cast (show (k:ℝ)< -1 by linarith)
  have a2:(k:ℝ)≤ -2:=by exact_mod_cast (show k≤ -2 by omega)
  nlinarith [mul_nonneg (show 0≤ inner ℝ r v+7 by linarith) (show 0≤ -inner ℝ r v-4 by linarith)]
 ·rw [abs_of_nonneg h] at bound⊢
  by_contra! hn
  have a1:1<k:=by exact_mod_cast (show 1<(k:ℝ) by linarith)
  have a2:2≤(k:ℝ):=by exact_mod_cast (show 2≤k by omega)
  nlinarith [mul_nonneg (show 0≤7-inner ℝ r v by linarith) (show 0≤ inner ℝ r v-4 by linarith)]
end o
namespace o
open Finset
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
lemma dt (W:Submodule ℝ E) (u:Fin 157->E) (v w:E)
  (R:Finset (Fin 157)) (hm: ∀r∈R,u r∈W)
  (hd: ∀r∈R,inner ℝ (u r) (u r)=2)
  (a1: ∀r∈R,inner ℝ w (u r)=1)
  (hw:w∈W) (hp:W.starProjection v=(2:ℝ)•w)
  (hs: ∑x,u x=(13:ℝ)•v)
  (ht: ∀y∈W, ∑x,inner ℝ y (u x)*inner ℝ y (u x)=12*inner ℝ y y+inner ℝ y v*inner ℝ y v)
  (lo: ∀x,W.starProjection (u x)≠0->inner ℝ w w≤ inner ℝ (W.starProjection (u x)) (W.starProjection (u x))):
  let a:=inner ℝ w w
  4*a*(14*a-4*a^2)+2*(R.card:ℝ)≤12*(Module.finrank ℝ W:ℝ)+4*a:=by
 let a:=inner ℝ w w
 have ha:0≤a:=real_inner_self_nonneg
 have project (y:E):inner ℝ w y=inner ℝ (W.starProjection y) w:=by
  rw [ad W y w hw,real_inner_comm]
 have point (x:Fin 157):
   4*a*(inner ℝ w (u x)-inner ℝ w (u x)*inner ℝ w (u x))+(if x∈R then 2 else 0)≤ inner ℝ (W.starProjection (u x)) (W.starProjection (u x)):=by
  by_cases h:x∈R
  ·rw [if_pos h,a1 x h,Submodule.starProjection_eq_self_iff.mpr (hm x h),hd x h]
   norm_num
  rw [if_neg h,add_zero]
  by_cases hz:W.starProjection (u x)=0
  ·rw [project (u x),hz,inner_zero_left,inner_zero_left]
   norm_num
  apply le_trans _ (lo x hz)
  change _≤a
  nlinarith only [mul_nonneg ha (sq_nonneg (2*inner ℝ w (u x)-1))]
 have hv:inner ℝ w v=2*a:=by
  rw [project v,hp,real_inner_smul_left]
 have a0:(∑x:Fin 157,if x∈R then (2:ℝ) else 0)=2*(R.card:ℝ):=by
  rw [sum_ite_mem univ R (fun _=>(2:ℝ)),univ_inter,sum_const,nsmul_eq_mul,mul_comm]
 have total:=sum_le_sum (s:=univ) (fun x _=>point x)
 rw [sum_add_distrib,a0,<-mul_sum,sum_sub_distrib,<-inner_sum,hs,real_inner_smul_right,ht w hw,hv,dH W u v ht,hp,real_inner_smul_left,real_inner_smul_right] at total
 dsimp [a] at total⊢
 linarith only [total]
end o
namespace o
open Finset
def ar (i j:ℕ):ℤ:=if i=j then 2 else
 if (i=0/\(j=1\/j=2\/j=4))\/(j=0/\(i=1\/i=2\/i=4))\/(i=2/\j=3)\/(j=2/\i=3)\/(4≤ i/\j=i+1)\/(4≤j/\i=j+1) then-1 else 0
private def aD {n:ℕ} (θ:Fin n->ℤ) (M:Fin n->Fin n->ℤ) (p q:ℤ):Prop:=0<q/\(∀i,0<θ i)/\(∑i, ∑j,θ i*ar i.val j.val*θ j)=2/\(∀i j, ∑k,ar i.val k.val*M k j=if i=j then q else 0)/\(∀i j,M i j=M j i)/\(∀i j,0<M i j)/\(∀i,p≤M i i)/\(∀i,θ i=1->M i i=p)/\((n=6/\p=4/\q=3)\/(n=7/\p=3/\q=2)\/(n=8/\ ∀i,1<θ i))
set_option maxHeartbeats 2000000 in
private theorem ea:aD (n:=6)
  ![3,2,2,1,2,1]
  ![![18,9,12,6,12,6], ![9,6,6,3,6,3], ![12,6,10,5,8,4], ![6,3,5,4,4,2], ![12,6,8,4,10,5], ![6,3,4,2,5,4]] 4 3:=by
 unfold aD
 decide+kernel
set_option maxHeartbeats 2000000 in
private theorem ec:aD (n:=7)
  ![4,2,3,2,3,2,1]
  ![![24,12,16,8,18,12,6], ![12,7,8,4,9,6,3], ![16,8,12,6,12,8,4], ![8,4,6,4,6,4,2], ![18,9,12,6,15,10,5], ![12,6,8,4,10,8,4], ![6,3,4,2,5,4,3]] 3 2:=by
 unfold aD
 decide+kernel
set_option maxHeartbeats 2000000 in
private theorem ed:aD (n:=8)
  ![6,3,4,2,5,4,3,2]
  ![![30,15,20,10,24,18,12,6], ![15,8,10,5,12,9,6,3], ![20,10,14,7,16,12,8,4], ![10,5,7,4,8,6,4,2], ![24,12,16,8,20,15,10,5], ![18,9,12,6,15,12,8,4], ![12,6,8,4,10,8,6,3], ![6,3,4,2,5,4,3,2]] 2 1:=by
 unfold aD
 decide+kernel
theorem ct {n:ℕ} (rank:n=6\/n=7\/n=8)
  (C:Fin n->Fin n->ℝ) (gram: ∀i j,C i j=(ar i.val j.val:ℝ)):
  ∃(θ:Fin n->ℤ) (D:Fin n->Fin n->ℝ) (a:ℝ),(∀i,0<θ i)/\(∑i, ∑j,(θ i:ℝ)*C i j*θ j)=2/\(∀i j, ∑k,C i k*D k j=if i=j then 1 else 0)/\(∀i j,D i j=D j i)/\(∀i j,0<D i j)/\(∀i,a≤D i i)/\(∀i,θ i=1->D i i=a)/\((n=6/\a=4/3)\/(n=7/\a=3/2)\/(n=8/\ ∀i,1<θ i)):=by
 obtain ⟨θ,M,p,q,cert⟩: ∃(θ:Fin n->ℤ) (M:Fin n->Fin n->ℤ) (p q:ℤ),
   aD θ M p q:=by
  rcases rank with rfl | rfl | rfl
  ·exact ⟨_, _, _, _,ea⟩
  ·exact ⟨_, _, _, _,ec⟩
  ·exact ⟨_, _, _, _,ed⟩
 obtain ⟨hq,pos,root,inv,symm,a2,diag,a1,cases⟩:=cert
 have qr:(0:ℝ)<q:=by exact_mod_cast hq
 refine ⟨θ,fun i j=>(M i j:ℝ)/q,(p:ℝ)/q,pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·simp_rw [gram]
  exact_mod_cast root
 ·intro i j
  simp_rw [gram,<-mul_div_assoc,<-Finset.sum_div]
  rw [div_eq_iff qr.ne']
  by_cases h:i=j
  ·simpa [h] using congrArg (Int.cast:ℤ->ℝ) (inv i j)
  ·simpa [h] using congrArg (Int.cast:ℤ->ℝ) (inv i j)
 ·intro i j
  simp only [symm i j]
 ·intro i j
  exact div_pos (by exact_mod_cast a2 i j) qr
 ·intro i
  exact div_le_div_of_nonneg_right (by exact_mod_cast diag i) qr.le
 ·intro i hi
  simp only [a1 i hi]
 ·rcases cases with ⟨hn,rfl,rfl⟩ | ⟨hn,rfl,rfl⟩ | h
  ·exact Or.inl ⟨hn,by norm_num⟩
  ·exact Or.inr (Or.inl ⟨hn,by norm_num⟩)
  ·exact Or.inr (Or.inr h)
end o
namespace o
open Finset
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n:ℕ}
private lemma cm (α:Fin n->E) (z:E)
  (mem:z∈Submodule.span ℝ (Set.range α)) (k:Fin n->ℤ)
  (hk: ∀i,inner ℝ z (α i)=(k i:ℝ)) (D:Fin n->Fin n->ℝ)
  (inv: ∀i j, ∑l,inner ℝ (α i) (α l)*D l j=if i=j then 1 else 0):
  inner ℝ z z= ∑i,(k i:ℝ)* ∑j,D i j*(k j:ℝ):=by
 have rep: ∀x∈Submodule.span ℝ (Set.range α),
   inner ℝ z x= ∑i,inner ℝ x (α i)* ∑j,D i j*(k j:ℝ):=by
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  ·rintro _ ⟨t,rfl⟩
   simp_rw [mul_sum,<-mul_assoc]
   rw [sum_comm]
   simp_rw [<-sum_mul,inv]
   simp [hk]
  ·simp
  ·intro x y _ _ h₁ h₂
   simp only [inner_add_right,inner_add_left,add_mul,sum_add_distrib,h₁,h₂]
  ·intro c x _ h₁
   simp only [real_inner_smul_right,real_inner_smul_left,h₁,mul_assoc,mul_sum]
 simpa only [hk] using rep z mem
private lemma dR (α:Fin n->E) (z:E) (k θ:Fin n->ℤ)
  (hk: ∀i,inner ℝ z (α i)=(k i:ℝ)) (a1: ∀i,0<θ i)
  (hr:(∑i, ∑j,(θ i:ℝ)*inner ℝ (α i) (α j)*θ j)=2)
  (nn: ∀i,0≤k i) (i:Fin n) (hi:1≤k i) (bz:aq α z):
  θ i=1/\k i=1/\ ∀j,j≠i->k j=0:=by
 specialize bz θ
 dsimp only at bz
 have hb:=bz (by
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  convert hr using 1
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=> ?_
  rw [real_inner_comm (α a) (α b)]
  ring)
 have hu:=(abs_le.mp hb).2
 simp only [inner_sum,real_inner_smul_right,hk] at hu
 have b: ∑j,θ j*k j≤1:=by exact_mod_cast hu
 have pos (j):0≤θ j*k j:=mul_nonneg (a1 j).le (nn j)
 have lo:1≤θ i*k i:=one_le_mul_of_one_le_of_one_le (a1 i) hi
 have s:=sum_erase_add (univ:Finset (Fin n)) (fun j=>θ j*k j) (mem_univ i)
 have sn:0≤ ∑j∈univ.erase i,θ j*k j:=sum_nonneg fun j _=>pos j
 have t:θ i≤θ i*k i:=le_mul_of_one_le_right (a1 i).le hi
 have u:k i≤θ i*k i:=le_mul_of_one_le_left (nn i) (a1 i)
 have:=a1 i
 refine ⟨by omega,by omega,?_⟩
 intro j hj
 have sj:θ j*k j≤ ∑l∈univ.erase i,θ l*k l:=
  single_le_sum (f:=fun l=>θ l*k l) (fun l _=>pos l) (by simp [hj])
 have v:k j≤θ j*k j:=le_mul_of_one_le_left (nn j) (a1 j)
 have:=nn j
 omega
theorem d9 (α:Fin n->E) (li:LinearIndependent ℝ α)
  (diag: ∀i,inner ℝ (α i) (α i)=2)
  (gram: ∀i j, ∃k:ℤ,inner ℝ (α i) (α j)=(k:ℝ))
  (rank:n=6\/n=7\/n=8)
  (a2: ∀i j,inner ℝ (α i) (α j)=(ar i.val j.val:ℝ))
  (w:E) (mem:w∈Submodule.span ℝ (Set.range α))
  (integral: ∀i, ∃k:ℤ,inner ℝ w (α i)=(k:ℝ)) (ax:w≠0):(n=6/\4/3≤ inner ℝ w w/\(aq α w->inner ℝ w w=4/3))\/(n=7/\3/2≤ inner ℝ w w/\(aq α w->inner ℝ w w=3/2))\/
  (n=8/\ ¬aq α w):=by
 obtain ⟨θ,D,a,ay,hr,inv,_,dp,lo,eq,cases⟩:=
  ct rank (fun i j=>inner ℝ (α i) (α j)) a2
 obtain ⟨z,mz,nz,hz,bz⟩:=dY α li diag gram w mem integral
 choose k nn hk using hz
 have norm:=nz.symm.trans (cm α z mz k hk D inv)
 obtain ⟨i,hi⟩: ∃i,1≤k i:=by
  by_contra! bad
  have zero (i):k i=0:=by have:=nn i;have:=bad i;omega
  apply ax
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  simpa only [zero,Int.cast_zero,zero_mul,sum_const_zero] using norm
 have kr (j):(0:ℝ)≤k j:=by exact_mod_cast nn j
 have ki:(1:ℝ)≤k i:=by exact_mod_cast hi
 have lower:a≤ inner ℝ w w:=by
  rw [norm]
  calc
   a≤D i i:=lo i
   _≤D i i*(k i:ℝ):=le_mul_of_one_le_right (dp i i).le ki
   _≤ ∑j,D i j*(k j:ℝ):=single_le_sum (f:=fun j=>D i j*(k j:ℝ))
    (fun j _=>mul_nonneg (dp i j).le (kr j)) (mem_univ i)
   _≤(k i:ℝ)* ∑j,D i j*(k j:ℝ):=le_mul_of_one_le_left (sum_nonneg fun j _=>mul_nonneg (dp i j).le (kr j)) ki
   _≤ _:=single_le_sum (f:=fun l=>(k l:ℝ)* ∑j,D l j*(k j:ℝ))
    (fun l _=>mul_nonneg (kr l) (sum_nonneg fun j _=>
     mul_nonneg (dp l j).le (kr j))) (mem_univ i)
 have a1 (hw:aq α w):θ i=1/\inner ℝ w w=a:=by
  obtain ⟨ti,one,zero⟩:=dR α z k θ hk ay hr nn i hi (bz hw)
  have delta (j):k j=if j=i then 1 else 0:=by
   by_cases h:j=i
   ·simp [h,one]
   ·simp [h,zero j h]
  exact ⟨ti,by simpa [delta,eq i ti] using norm⟩
 rcases cases with ⟨r,rfl⟩ | ⟨r,rfl⟩ | ⟨r,ab⟩
 ·exact Or.inl ⟨r,lower,fun hw=>(a1 hw).2⟩
 ·exact Or.inr (Or.inl ⟨r,lower,fun hw=>(a1 hw).2⟩)
 ·exact Or.inr (Or.inr ⟨r,fun hw=>(ab i).ne (a1 hw).1.symm⟩)
end o
namespace o
open Finset
open scoped Classical
lemma dQ {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (W:Submodule ℝ E) (hw:Module.finrank ℝ W≤8)
  (u:Fin 157->E) (R:Finset (Fin 157)) (hm: ∀r∈R,u r∈W)
  (hd: ∀r∈R,inner ℝ (u r) (u r)=2)
  (ay: ∀r∈R,8≤(R.filter fun s=>inner ℝ (u r) (u s)=1).card)
  (b1:R.Nonempty):10≤R.card:=by
 by_contra! small
 have a2 (r: ↥R):
   insert r.val (R.filter fun s=>inner ℝ (u r) (u s)=1)=R/\9≤R.card:=by
  let N:=R.filter fun s=>inner ℝ (u r) (u s)=1
  have ax:r.val∉N:=by
   intro h
   have ab:=(mem_filter.mp h).2
   rw [hd r r.property] at ab
   norm_num at ab
  have sub:insert r.val N⊆R:=insert_subset r.property (filter_subset _ _)
  have size:9≤(insert r.val N).card:=by
   rw [card_insert_of_notMem ax]
   exact Nat.succ_le_succ (ay r r.property)
  exact ⟨eq_of_subset_of_card_le sub ((show R.card≤9 by omega).trans size),size.trans (card_le_card sub)⟩
 let v: ↥R->W:=fun r=>⟨u r,hm r r.property⟩
 have gram (r s: ↥R):inner ℝ (v r) (v s)=1+if r=s then 1 else 0:=by
  change inner ℝ (u r) (u s)= _
  by_cases eq:r=s
  ·subst s
   rw [hd r r.property,if_pos rfl]
   norm_num
  ·have mem:=((congrArg (fun T:Finset (Fin 157)=>s.val∈T) (a2 r).1).mpr s.property)
   have adj:=(mem_insert.mp mem).resolve_left (fun h=>eq (Subtype.ext h.symm))
   simpa only [if_neg eq,add_zero] using (mem_filter.mp adj).2
 have independent:LinearIndependent ℝ v:=by
  rw [Fintype.linearIndependent_iff]
  intro g rel
  have coeff (r: ↥R):(∑s,g s)+g r=0:=by
   have h:=congrArg (fun x=>inner ℝ (v r) x) rel
   simpa only [inner_sum,real_inner_smul_right,gram,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true,inner_zero_right] using h
  have a1:=Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl (fun r _=>coeff r)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_const_zero,<-add_one_mul] at a1
  have hsum:=(mul_eq_zero.mp a1).resolve_left (by positivity)
  intro i
  simpa only [hsum,zero_add] using coeff i
 have bound:=independent.fintype_card_le_finrank.trans hw
 rw [Fintype.card_coe] at bound
 obtain ⟨r,hr⟩:=b1
 exact (show ¬(9≤8) by decide) ((a2 ⟨r,hr⟩).2.trans bound)
end o
namespace o
open Finset
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma bb (u:Fin 157->E) (v:E) (R:Finset (Fin 157))
  (hint: ∀x, ∀r∈R, ∃k:ℤ,inner ℝ (u x) (u r)=k)
  (hv: ∀r∈R,inner ℝ v (u r)=2)
  (y:E) (hy:y∈AddSubgroup.closure (u '' (R:Set (Fin 157)))):
  (∀x, ∃k:ℤ,inner ℝ (u x) y=k)/\ ∃k:ℤ,inner ℝ v y=2*(k:ℝ):=by
 have extend (z:E) (a:ℝ)
   (hz: ∀r∈R, ∃k:ℤ,inner ℝ z (u r)=a*(k:ℝ)):
   ∃k:ℤ,inner ℝ z y=a*(k:ℝ):=by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
  ·rintro _ ⟨r,hr,rfl⟩
   exact hz r hr
  ·exact ⟨0,by simp⟩
  ·rintro x w _ _ ⟨i,hi⟩ ⟨j,hj⟩
   exact ⟨i+j,by rw [inner_add_right,hi,hj,Int.cast_add,mul_add]⟩
  ·rintro x _ ⟨i,hi⟩
   exact ⟨-i,by rw [inner_neg_right,hi,Int.cast_neg,mul_neg]⟩
 constructor
 ·intro x
  simpa only [one_mul] using extend (u x) 1 (by simpa only [one_mul] using hint x)
 ·exact extend v 2 (fun r hr=>⟨1,by simp [hv r hr]⟩)
lemma dU {n:ℕ} (α:Fin n->E) (G:AddSubgroup E)
  (h: ∀i,α i∈G) (c:Fin n->ℤ): ∑i,(c i:ℝ)•α i∈G:=by
 apply G.sum_mem
 intro i _
 rw [Int.cast_smul_eq_zsmul ℝ (c i) (α i)]
 exact G.zsmul_mem (h i) (c i)
end o
namespace o
open Finset
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open scoped Classical
lemma cL {n:ℕ}
  (u:Fin 157->E) (v:E) (R:Finset (Fin 157))
  (a2:R.Nonempty)
  (hd: ∀r∈R,inner ℝ (u r) (u r)=2)
  (ab: ∀r∈R,8≤(R.filter fun s=>inner ℝ (u r) (u s)=1).card)
  (hint: ∀x, ∀r∈R, ∃k:ℤ,inner ℝ (u x) (u r)=k)
  (hv: ∀r∈R,inner ℝ v (u r)=2)
  (ax:inner ℝ v v=22)
  (hs: ∑x,u x=(13:ℝ)•v)
  (ht: ∀y∈Submodule.span ℝ (u '' (R:Set (Fin 157))), ∑x,inner ℝ y (u x)*inner ℝ y (u x)=12*inner ℝ y y+inner ℝ y v*inner ℝ y v)
  (α:Fin n->E) (li:LinearIndependent ℝ α)
  (a1: ∀i,α i∈AddSubgroup.closure (u '' (R:Set (Fin 157))))
  (span:Submodule.span ℝ (Set.range α)=Submodule.span ℝ (u '' (R:Set (Fin 157))))
  (rank:n=6\/n=7\/n=8)
  (hc: ∀i j,inner ℝ (α i) (α j)=(ar i.val j.val:ℝ)):False:=by
 let W:=Submodule.span ℝ (Set.range α)
 have dim:Module.finrank ℝ W=n:=by
  simpa [W] using finrank_span_eq_card li
 have hm (r) (hr:r∈R):u r∈W:=by
  unfold W
  rw [span]
  exact Submodule.subset_span ⟨r,hr,rfl⟩
 have ma (i):α i∈W:=Submodule.subset_span (Set.mem_range_self i)
 rw [<-span] at ht
 have ay:=dQ W (by rw [dim];omega) u R hm hd ab a2
 let w:=(1/2:ℝ)•W.starProjection v
 have mw:w∈W:=W.smul_mem _ (W.starProjection_apply_mem v)
 have pair (y:E) (hy:y∈W):inner ℝ w y=1/2*inner ℝ v y:=by
  unfold w
  rw [real_inner_smul_left,ad W v y hy]
 have one (r) (hr:r∈R):inner ℝ w (u r)=1:=by
  rw [pair _ (hm r hr),hv r hr];norm_num
 have nz:w≠0:=by
  obtain ⟨r,hr⟩:=a2
  intro eq
  simpa [eq] using one r hr
 have iw (i): ∃k:ℤ,inner ℝ w (α i)=k:=by
  obtain ⟨k,hk⟩:=(bb u v R hint hv _ (a1 i)).2
  exact ⟨k,by rw [pair _ (ma i),hk];ring⟩
 have br:aq α w:=by
  intro c r hr
  have mr:r∈W:=W.sum_mem fun i _=>W.smul_mem _ (ma i)
  obtain ⟨ir,ev⟩:=bb u v R hint hv r (dU α _ a1 c)
  have height:=dw u v r ax hr ev hs (ht r mr)
   (fun x=>by rw [real_inner_comm (u x) r];exact ir x)
  rw [pair _ mr,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<1/2),real_inner_comm r v]
  linarith
 have dual:=d9 α li (fun i=>by rw [hc];simp [ar])
  (fun i j=>⟨_,hc i j⟩) rank hc
 have shape:(n=6/\inner ℝ w w=4/3)\/(n=7/\inner ℝ w w=3/2):=by
  rcases dual w mw iw nz with ⟨h,_,e⟩|⟨h,_,e⟩|⟨_,e⟩
  ·exact .inl ⟨h,e br⟩
  ·exact .inr ⟨h,e br⟩
  ·exact (e br).elim
 have bp:=dt W u v w R hm hd one mw
  (by simp [w,smul_smul]) hs ht (by
   intro x hx
   have ix (i): ∃k:ℤ,inner ℝ (W.starProjection (u x)) (α i)=k:=by
    rw [ad _ _ _ (ma i)]
    exact (bb u v R hint hv _ (a1 i)).1 x
   rcases dual _ (W.starProjection_apply_mem _) ix hx with ⟨h,t,_⟩|⟨h,t,_⟩|⟨h,_⟩<;>
    rcases shape with ⟨e,d⟩|⟨e,d⟩<;>first | omega | exact d.le.trans t)
 dsimp only at bp
 have tr:(10:ℝ)≤R.card:=by exact_mod_cast ay
 rcases shape with ⟨e,d⟩|⟨e,d⟩<;>rw [dim,e,d] at bp<;>norm_num at bp<;>linarith
end o
namespace o
open Finset
open scoped BigOperators
section Incidence
end Incidence
section EuclideanFrame
end EuclideanFrame
end o
namespace o
open Seed136Frame
open Finset
open scoped BigOperators
section RootGraphAndRank
end RootGraphAndRank
section UnsignedEdgeModel
end UnsignedEdgeModel
section EdgeModelWalks
end EdgeModelWalks
end o
namespace o
open Seed136Frame
open Finset
open scoped BigOperators
lemma cf
  (R:Finset (Fin 157)) (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (eW: ∀r∈R,inner ℝ (u r) (u r)=2)
  (cr: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0\/inner ℝ (u r) (u s)=1)
  (eM: ∀r∈R,8≤(R.filter (fun s=>inner ℝ (u r) (u s)=1)).card)
  (eD: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0->(R.filter (fun t=>inner ℝ (u r) (u t)=1/\inner ℝ (u s) (u t)=1)).card≤4)
  {k m:ℕ} (α:Fin k->EuclideanSpace ℝ (Fin 157))
  (eZ: ∀r∈R, ∃c:Fin k->ℤ,u r= ∑i,(c i:ℝ)•α i)
  (β:Fin k->Fin m->ℤ)
  (eH: ∀i j,inner ℝ (α i) (α j)= ∑t:Fin m,(β i t:ℝ)*(β j t:ℝ)):
  ∃(m0:ℕ) (_:m0≤ m) (a b:{r//r∈R}->Fin m0),(∀r,a r≠b r)/\(∀r s,r≠s->({a r,b r}:Finset (Fin m0))≠{a s,b s})/\(∀i:Fin m0, ∃r,i=a r\/i=b r)/\(∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):=by
 classical
 choose c hc using fun r:{r//r∈R}=>eZ r.1 r.2
 let z:{r//r∈R}->Fin m->ℤ:=fun r t=> ∑i,c r i*β i t
 have bn: ∀r s:{r//r∈R},
   inner ℝ (u r.1) (u s.1)= ∑t:Fin m,(z r t:ℝ)*(z s t:ℝ):=by
  intro r s
  rw [hc r,hc s,sum_inner]
  have h1: ∀i,inner ℝ ((c r i:ℝ)•α i) (∑j,(c s j:ℝ)•α j)=
    ∑j,(c r i:ℝ)*(c s j:ℝ)* ∑t:Fin m,(β i t:ℝ)*(β j t:ℝ):=by
   intro i
   rw [inner_sum]
   exact sum_congr rfl fun j _=>by
    rw [inner_smul_left,inner_smul_right,conj_trivial,eH i j];ring
  simp_rw [h1]
  have h2: ∑t:Fin m,(z r t:ℝ)*(z s t:ℝ)=
    ∑t:Fin m, ∑i, ∑j,(c r i:ℝ)*(c s j:ℝ)*((β i t:ℝ)*(β j t:ℝ)):=by
   apply sum_congr rfl;intro t _
   simp only [z,Int.cast_sum,Int.cast_mul]
   rw [sum_mul]
   apply sum_congr rfl;intro i _
   rw [mul_sum]
   apply sum_congr rfl;intro j _
   ring
  rw [h2]
  calc ∑i, ∑j,(c r i:ℝ)*(c s j:ℝ)* ∑t:Fin m,(β i t:ℝ)*(β j t:ℝ)
    = ∑i, ∑j, ∑t:Fin m,(c r i:ℝ)*(c s j:ℝ)*((β i t:ℝ)*(β j t:ℝ)):=by
        apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [mul_sum]
   _= ∑i, ∑t:Fin m, ∑j,(c r i:ℝ)*(c s j:ℝ)*((β i t:ℝ)*(β j t:ℝ)):=by
        apply sum_congr rfl;intro i _;rw [sum_comm]
   _= ∑t:Fin m, ∑i, ∑j,(c r i:ℝ)*(c s j:ℝ)*((β i t:ℝ)*(β j t:ℝ)):=by
        rw [sum_comm]
 have dr: ∀r:{r//r∈R}, ∑t:Fin m,z r t^2=2:=by
  intro r
  have h:=bn r r
  rw [eW r.1 r.2] at h
  have hcast:((∑t:Fin m,z r t^2:ℤ):ℝ)=2:=by
   push_cast;simpa [sq] using h.symm
  exact_mod_cast hcast
 have a1: ∀r:{r//r∈R}, ∀t:Fin m,z r t=0\/z r t=1\/z r t= -1:=by
  intro r t
  have hle:z r t^2≤2:=by
   rw [<-dr r]
   exact single_le_sum (fun x _=>sq_nonneg (z r x)) (mem_univ t)
  have ff:z r t<2:=by nlinarith
  have fb: -2<z r t:=by nlinarith
  omega
 have b1: ∀r:{r//r∈R},(univ.filter (fun t:Fin m=>z r t≠0)).card=2:=by
  intro r
  have hsum: ∑t∈univ.filter (fun t:Fin m=>z r t≠0),z r t^2=2:=by
   rw [<-dr r]
   exact sum_subset (subset_univ _) fun t _ ht=>by
    simp only [mem_filter,mem_univ,true_and,not_not] at ht;simp [ht]
  have h1: ∀t∈univ.filter (fun t:Fin m=>z r t≠0),z r t^2=1:=by
   intro t ht
   have a2:z r t≠0:=(mem_filter.mp ht).2
   rcases a1 r t with h | h | h
   ·exact absurd h a2
   ·simp [h]
   ·simp [h]
  rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one] at hsum
  exact_mod_cast hsum
 have db: ∀r1 r2:{r//r∈R},r1≠r2->
   univ.filter (fun t:Fin m=>z r1 t≠0)≠univ.filter (fun t:Fin m=>z r2 t≠0):=by
  intro r1 r2 ay heq
  obtain ⟨i,j,hij,br⟩:=Finset.card_eq_two.mp (b1 r1)
  have bs:univ.filter (fun t:Fin m=>z r2 t≠0)={i,j}:=heq.symm.trans br
  have du: ∀t:Fin m,t≠i->t≠j->z r1 t=0:=fun t cy da=>by
   by_contra a2
   have hm:t∈({i,j}:Finset (Fin m)):=br▸mem_filter.mpr ⟨mem_univ _,a2⟩
   simp [cy,da] at hm
  have eS: ∀t:Fin m,t≠i->t≠j->z r2 t=0:=fun t cy da=>by
   by_contra a2
   have hm:t∈({i,j}:Finset (Fin m)):=bs▸mem_filter.mpr ⟨mem_univ _,a2⟩
   simp [cy,da] at hm
  have c3:z r1 i≠0:=by
   have hm:i∈univ.filter (fun t:Fin m=>z r1 t≠0):=by rw [br];simp
   exact (mem_filter.mp hm).2
  have c5:z r1 j≠0:=by
   have hm:j∈univ.filter (fun t:Fin m=>z r1 t≠0):=by rw [br];simp
   exact (mem_filter.mp hm).2
  have ca:z r2 i≠0:=by
   have hm:i∈univ.filter (fun t:Fin m=>z r2 t≠0):=by rw [bs];simp
   exact (mem_filter.mp hm).2
  have cb:z r2 j≠0:=by
   have hm:j∈univ.filter (fun t:Fin m=>z r2 t≠0):=by rw [bs];simp
   exact (mem_filter.mp hm).2
  have eN: ∑t:Fin m,z r1 t*z r2 t=z r1 i*z r2 i+z r1 j*z r2 j:=by
   rw [<-sum_subset (subset_univ ({i,j}:Finset (Fin m))) (fun t _ ht=>by
    simp only [mem_insert,mem_singleton,not_or] at ht;rw [du t ht.1 ht.2,zero_mul]),
    sum_insert (by simp [hij]),sum_singleton]
  have c0:inner ℝ (u r1.1) (u r2.1)=((z r1 i*z r2 i+z r1 j*z r2 j:ℤ):ℝ):=by
   rw [bn r1 r2,<-eN];push_cast;rfl
  have dd:inner ℝ (u r1.1) (u r2.1)=0/\z r1 i*z r2 i+z r1 j*z r2 j=0:=by
   rcases cr r1.1 r1.2 r2.1 r2.2 (fun h=>ay (Subtype.ext h)) with h0 | h1
   ·refine ⟨h0, ?_⟩
    rw [h0] at c0;exact_mod_cast c0.symm
   ·exfalso
    rw [h1] at c0
    have fo:z r1 i*z r2 i+z r1 j*z r2 j=1:=by exact_mod_cast c0.symm
    have fj:z r1 i*z r2 i=1\/z r1 i*z r2 i= -1:=by
     rcases a1 r1 i with h|h|h<;>rcases a1 r2 i with h'|h'|h'
     ·exact absurd h c3
     ·exact absurd h c3
     ·exact absurd h c3
     ·exact absurd h' ca
     ·left;rw [h,h'];norm_num
     ·right;rw [h,h'];norm_num
     ·exact absurd h' ca
     ·right;rw [h,h'];norm_num
     ·left;rw [h,h'];norm_num
    have fk:z r1 j*z r2 j=1\/z r1 j*z r2 j= -1:=by
     rcases a1 r1 j with h|h|h<;>rcases a1 r2 j with h'|h'|h'
     ·exact absurd h c5
     ·exact absurd h c5
     ·exact absurd h c5
     ·exact absurd h' cb
     ·left;rw [h,h'];norm_num
     ·right;rw [h,h'];norm_num
     ·exact absurd h' cb
     ·right;rw [h,h'];norm_num
     ·left;rw [h,h'];norm_num
    omega
  have eJ:R.filter (fun s=>inner ℝ (u r1.1) (u s)=1)⊆
    R.filter (fun s=>inner ℝ (u r1.1) (u s)=1/\inner ℝ (u r2.1) (u s)=1):=by
   intro s hs
   obtain ⟨cx,c6⟩:=mem_filter.mp hs
   refine mem_filter.mpr ⟨cx,c6, ?_⟩
   let sr:{r//r∈R}:=⟨s,cx⟩
   have ab:z r1 i*z sr i+z r1 j*z sr j=1:=by
    have h:=bn r1 sr
    rw [c6] at h
    have hsum: ∑t:Fin m,(z r1 t:ℝ)*(z sr t:ℝ)=
      ((z r1 i*z sr i+z r1 j*z sr j:ℤ):ℝ):=by
     rw [<-sum_subset (subset_univ ({i,j}:Finset (Fin m))) (fun t _ ht=>by
      simp only [mem_insert,mem_singleton,not_or] at ht
      rw [du t ht.1 ht.2];simp),sum_insert (by simp [hij]),sum_singleton]
     push_cast;ring
    rw [hsum] at h
    exact_mod_cast h.symm
   have eI:inner ℝ (u r2.1) (u s)=((z r2 i*z sr i+z r2 j*z sr j:ℤ):ℝ):=by
    have h:=bn r2 sr
    rw [<-sum_subset (subset_univ ({i,j}:Finset (Fin m))) (fun t _ ht=>by
     simp only [mem_insert,mem_singleton,not_or] at ht
     rw [eS t ht.1 ht.2];simp),sum_insert (by simp [hij]),sum_singleton] at h
    push_cast;exact h
   have eP:s≠r2.1:=by
    intro h;subst h;rw [dd.1] at c6;norm_num at c6
   have dm:(0:ℝ)≤ inner ℝ (u r2.1) (u s):=by
    rcases cr r2.1 r2.2 s cx eP.symm with h | h<;>linarith
   rw [eI] at dm⊢
   have ax:0≤z r2 i*z sr i+z r2 j*z sr j:=by exact_mod_cast dm
   have eR:z r2 i*z sr i+z r2 j*z sr j=1:=by
    have c2:z r1 i=1\/z r1 i= -1:=(a1 r1 i).resolve_left c3
    have c1:z r1 j=1\/z r1 j= -1:=(a1 r1 j).resolve_left c5
    have eU:z r2 i=1\/z r2 i= -1:=(a1 r2 i).resolve_left ca
    have eK:z r2 j=1\/z r2 j= -1:=(a1 r2 j).resolve_left cb
    have f3:(z sr i=0/\(z sr j=1\/z sr j= -1))\/
      ((z sr i=1\/z sr i= -1)/\z sr j=0):=by
     rcases a1 sr i with si|si|si<;>rcases a1 sr j with sj|sj|sj
     ·rw [si,sj] at ab;norm_num at ab
     ·left;exact ⟨si,Or.inl sj⟩
     ·left;exact ⟨si,Or.inr sj⟩
     ·right;exact ⟨Or.inl si,sj⟩
     ·rcases c2 with a|a<;>rcases c1 with b|b<;>(rw [a,b,si,sj] at ab;norm_num at ab)
     ·rcases c2 with a|a<;>rcases c1 with b|b<;>(rw [a,b,si,sj] at ab;norm_num at ab)
     ·right;exact ⟨Or.inr si,sj⟩
     ·rcases c2 with a|a<;>rcases c1 with b|b<;>(rw [a,b,si,sj] at ab;norm_num at ab)
     ·rcases c2 with a|a<;>rcases c1 with b|b<;>(rw [a,b,si,sj] at ab;norm_num at ab)
    rcases f3 with ⟨f8,f1⟩ | ⟨f0,f9⟩
    ·rw [f8,mul_zero,zero_add] at ax⊢
     rcases eK with a|a<;>rcases f1 with b|b<;>(rw [a,b] at ax⊢;omega)
    ·rw [f9,mul_zero,add_zero] at ax⊢
     rcases eU with a|a<;>rcases f0 with b|b<;>(rw [a,b] at ax⊢;omega)
   rw [eR];norm_num
  have fh:=eM r1.1 r1.2
  have h4:=eD r1.1 r1.2 r2.1 r2.2 (fun h=>ay (Subtype.ext h)) dd.1
  have hle:=card_le_card eJ
  omega
 have eF: ∀t:Fin m, ∀r1 r2:{r//r∈R},
   z r1 t≠0->z r2 t≠0->z r1 t=z r2 t:=by
  intro t r1 r2 h1 h2
  by_cases ay:r1=r2
  ·rw [ay]
  ·obtain ⟨i1,j1,fc,br⟩:=Finset.card_eq_two.mp (b1 r1)
   obtain ⟨i2,j2,fe,bs⟩:=Finset.card_eq_two.mp (b1 r2)
   have fl:t∈({i1,j1}:Finset (Fin m)):=br▸mem_filter.mpr ⟨mem_univ _,h1⟩
   have fm:t∈({i2,j2}:Finset (Fin m)):=bs▸mem_filter.mpr ⟨mem_univ _,h2⟩
   have ew:(univ.filter (fun x:Fin m=>z r1 x≠0))∩
     (univ.filter (fun x:Fin m=>z r2 x≠0))={t}:=by
    apply eq_of_subset_of_card_le
    ·have eE:=db r1 r2 ay
     have fa:((univ.filter (fun x:Fin m=>z r1 x≠0))∩
       (univ.filter (fun x:Fin m=>z r2 x≠0))).card<2:=by
      have hle:=card_le_card (inter_subset_left (s₁:=univ.filter (fun x=>z r1 x≠0))
       (s₂:=univ.filter (fun x=>z r2 x≠0)))
      rw [b1 r1] at hle
      by_contra fi
      have dx:((univ.filter (fun x:Fin m=>z r1 x≠0))∩
        (univ.filter (fun x:Fin m=>z r2 x≠0))).card=2:=by omega
      have eX:=eq_of_subset_of_card_le inter_subset_left (by rw [b1 r1,dx])
      have eY:=eq_of_subset_of_card_le inter_subset_right (by rw [b1 r2,dx])
      exact eE (eX.symm.trans eY)
     have cj:t∈(univ.filter (fun x:Fin m=>z r1 x≠0))∩
       (univ.filter (fun x:Fin m=>z r2 x≠0)):=mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,mem_filter.mpr ⟨mem_univ _,h2⟩⟩
     have eL:((univ.filter (fun x:Fin m=>z r1 x≠0))∩
       (univ.filter (fun x:Fin m=>z r2 x≠0))).card=1:=by
      have:=card_pos.mpr ⟨t,cj⟩;omega
     obtain ⟨w,hw⟩:=card_eq_one.mp eL
     rw [hw] at cj⊢
     have f6:t=w:=mem_singleton.mp cj
     rw [f6]
    ·rw [card_singleton]
     exact card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,mem_filter.mpr ⟨mem_univ _,h2⟩⟩⟩
   have f2:inner ℝ (u r1.1) (u r2.1)=((z r1 t*z r2 t:ℤ):ℝ):=by
    rw [bn r1 r2]
    rw [<-sum_subset (subset_univ ({t}:Finset (Fin m))) (fun x _ hx=>by
     have f7:x≠t:=by simpa using hx
     by_contra a2
     have f4:z r1 x≠0:=fun h=>a2 (by simp [h])
     have f5:z r2 x≠0:=fun h=>a2 (by simp [h])
     have hm:x∈({t}:Finset (Fin m)):=ew▸
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,f4⟩,mem_filter.mpr ⟨mem_univ _,f5⟩⟩
     exact f7 (mem_singleton.mp hm)),sum_singleton]
    push_cast;rfl
   have dy:(0:ℝ)≤ inner ℝ (u r1.1) (u r2.1):=by
    rcases cr r1.1 r1.2 r2.1 r2.2 (fun h=>ay (Subtype.ext h)) with h | h<;>linarith
   rw [f2] at dy
   have ax:0≤z r1 t*z r2 t:=by exact_mod_cast dy
   rcases (a1 r1 t).resolve_left h1 with ha|ha<;>
    rcases (a1 r2 t).resolve_left h2 with hb|hb
   ·rw [ha,hb]
   ·rw [ha,hb] at ax;norm_num at ax
   ·rw [ha,hb] at ax;norm_num at ax
   ·rw [ha,hb]
 let V0:Finset (Fin m):=univ.filter (fun t:Fin m=> ∃r:{r//r∈R},z r t≠0)
 let m0:ℕ:=V0.card
 have eO:m0≤ m:=(card_le_card (subset_univ V0)).trans (by simp)
 let eV:Fin m0≃{t:Fin m//t∈V0}:=(Fintype.equivFinOfCardEq (by simp [m0])).symm
 let σ:Fin m->ℤ:=fun t=>
  if h: ∃r:{r//r∈R},z r t≠0 then z h.choose t else 1
 have eT: ∀t:Fin m,σ t*σ t=1:=by
  intro t
  by_cases h: ∃r:{r//r∈R},z r t≠0
  ·simp only [σ,dif_pos h]
   rcases a1 h.choose t with h0 | h1 | h1
   ·exact absurd h0 h.choose_spec
   ·simp [h1]
   ·simp [h1]
  ·simp only [σ,dif_neg h,mul_one]
 have dv: ∀(r:{r//r∈R}) (t:Fin m),
   σ t*z r t=if z r t≠0 then 1 else 0:=by
  intro r t
  by_cases a2:z r t≠0
  ·have hex: ∃s:{s//s∈R},z s t≠0:=⟨r,a2⟩
   simp only [σ,dif_pos hex,if_pos a2]
   rw [eF t hex.choose r hex.choose_spec a2]
   rcases a1 r t with h0 | h1 | h1
   ·exact absurd h0 a2
   ·simp [h1]
   ·simp [h1]
  ·push Not at a2;simp [a2]
 have eG: ∀r:{r//r∈R},
   (univ.filter (fun i:Fin m0=>z r (eV i).1≠0)).card=2:=by
  intro r
  have eC:(univ.filter (fun i:Fin m0=>z r (eV i).1≠0)).card=
    (univ.filter (fun t:Fin m=>z r t≠0)).card:=by
   apply Finset.card_bij (fun i _=>(eV i).1)
   ·intro i hi;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
   ·intro i1 _ i2 _ h;exact eV.injective (Subtype.ext h)
   ·intro t ht
    have bz:t∈V0:=mem_filter.mpr ⟨mem_univ _,r,(mem_filter.mp ht).2⟩
    refine ⟨eV.symm ⟨t,bz⟩,mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    ·simpa [Equiv.apply_symm_apply] using (mem_filter.mp ht).2
    ·simp [Equiv.apply_symm_apply]
  rw [eC,b1 r]
 choose a b hab b2 using fun r:{r//r∈R}=>Finset.card_eq_two.mp (eG r)
 refine ⟨m0,eO,a,b,hab, ?_, ?_, ?_⟩
 ·
  intro r1 r2 ay heq
  apply db r1 r2 ay
  ext t
  simp only [mem_filter,mem_univ,true_and]
  constructor
  ·intro h1
   have bz:t∈V0:=mem_filter.mpr ⟨mem_univ _,r1,h1⟩
   let i:=eV.symm ⟨t,bz⟩
   have eb:i∈({a r1,b r1}:Finset (Fin m0)):=by
    rw [<-b2 r1];exact mem_filter.mpr ⟨mem_univ _,by simpa [i] using h1⟩
   rw [heq,<-b2 r2] at eb
   simpa [i] using (mem_filter.mp eb).2
  ·intro h2
   have bz:t∈V0:=mem_filter.mpr ⟨mem_univ _,r2,h2⟩
   let i:=eV.symm ⟨t,bz⟩
   have ep:i∈({a r2,b r2}:Finset (Fin m0)):=by
    rw [<-b2 r2];exact mem_filter.mpr ⟨mem_univ _,by simpa [i] using h2⟩
   rw [<-heq,<-b2 r1] at ep
   simpa [i] using (mem_filter.mp ep).2
 ·
  intro i
  obtain ⟨r,hr⟩:=(mem_filter.mp (eV i).2).2
  have hi:i∈({a r,b r}:Finset (Fin m0)):=by
   rw [<-b2 r];exact mem_filter.mpr ⟨mem_univ _,hr⟩
  exact ⟨r,by simpa using hi⟩
 ·
  intro r s
  rw [bn r s]
  have eQ: ∑t:Fin m,(z r t:ℝ)*(z s t:ℝ)=
    ∑t∈V0,((σ t*z r t:ℤ):ℝ)*((σ t*z s t:ℤ):ℝ):=by
   rw [<-sum_subset (subset_univ V0) (fun t _ ht=>by
    simp only [V0,mem_filter,mem_univ,true_and,not_exists,not_not] at ht
    rw [ht r];simp)]
   apply sum_congr rfl;intro t _
   have es:((σ t*σ t:ℤ):ℝ)=1:=by rw [eT t];norm_num
   push_cast at es⊢
   calc (z r t:ℝ)*(z s t:ℝ)
     =((σ t:ℝ)*(σ t:ℝ))*((z r t:ℝ)*(z s t:ℝ)):=by rw [es,one_mul]
    _=(σ t:ℝ)*(z r t:ℝ)*((σ t:ℝ)*(z s t:ℝ)):=by ring
  rw [eQ]
  apply Finset.sum_bij (fun t ht=>eV.symm ⟨t,ht⟩)
  ·intro _ _;exact mem_univ _
  ·intro t1 h1 t2 h2 heq
   exact congrArg Subtype.val (eV.symm.injective heq)
  ·intro i _;exact ⟨(eV i).1,(eV i).2,by simp⟩
  ·intro t ht
   rw [dv r t,dv s t]
   have hm: ∀(w:{r//r∈R}),
     (z w t≠0)↔(eV.symm ⟨t,ht⟩=a w\/eV.symm ⟨t,ht⟩=b w):=by
    intro w
    have h1:eV.symm ⟨t,ht⟩∈({a w,b w}:Finset (Fin m0))↔
      eV.symm ⟨t,ht⟩∈univ.filter (fun i:Fin m0=>z w (eV i).1≠0):=by
     rw [b2 w]
    simpa [Equiv.apply_symm_apply] using h1.symm
   by_cases hr:z r t≠0<;>by_cases hs:z s t≠0<;>
    simp [hr,hs,(hm r).mp,(hm s).mp,mt (hm r).mpr,mt (hm s).mpr]
end o
namespace o
open Finset Seed136Frame
open scoped BigOperators
section TreeClassification
private def IsExceptional {k:ℕ} (α:Fin k->EuclideanSpace ℝ (Fin 157)):Prop:=6≤k/\k≤8/\ ∃e:Equiv.Perm (Fin k), ∀i j:Fin k,inner ℝ (α (e i)) (α (e j))=(ar i.val j.val:ℝ)
private def ap (i:ℕ):ℕ:=if i≤1 then i else if i≤3 then i-1 else i-3
private def aL (i:ℕ):ℕ:=if i≤1 then 1 else if i≤3 then 2 else 3
private def aK (i j:ℕ):Prop:=ap j=ap i+1/\(i=0\/aL i=aL j)
private instance (i j:ℕ):Decidable (aK i j):=by unfold aK;infer_instance
private lemma cV: ∀i j:Fin 8,ar i.val j.val=if i.val=j.val then 2 else
   if aK i.val j.val\/aK j.val i.val then-1 else 0:=by decide
private lemma ce {k:ℕ}
  (α:Fin k->EuclideanSpace ℝ (Fin 157))
  (bs: ∀i,inner ℝ (α i) (α i)=2)
  (bz: ∀i j,i≠j->inner ℝ (α i) (α j)=0\/inner ℝ (α i) (α j)= -1)
  (G:SimpleGraph (Fin k)) [DecidableRel G.Adj]
  (ab: ∀i j,G.Adj i j↔inner ℝ (α i) (α j)= -1)
  (a1:G.IsTree)
  (c0 w1 w2 w3:Fin k) (b1:w1≠w2) (b2:w1≠w3) (bn:w2≠w3)
  (c3:w1∈G.neighborFinset c0) (c5:w2∈G.neighborFinset c0)
  (c6:w3∈G.neighborFinset c0) (h6:6≤k) (h8:k≤8):
  let P:(u:Fin k)->{p:G.Walk c0 u//p.IsPath}:=fun u=>
   ⟨(a1.existsUnique_path c0 u).choose,(a1.existsUnique_path c0 u).choose_spec.1⟩
  let arm:Fin k->Finset (Fin k):=fun u=>
   (univ.erase c0).filter (fun v=>(P v).1.getVert 1=u)
  (P c0).1.length=0->(arm w1).card=1->(arm w2).card=2->(arm w3).card=k-4->
  (∀u∈G.neighborFinset c0, ∀d:ℕ,1≤d->d≤(arm u).card-> ∃v∈arm u,(P v).1.length=d)->
  (∀u∈G.neighborFinset c0, ∀d:ℕ, ∀v1∈arm u, ∀v2∈arm u,(P v1).1.length=d->(P v2).1.length=d->v1=v2)->
  (∀u∈G.neighborFinset c0, ∀v1∈arm u, ∀v2∈arm u,(P v2).1.length=(P v1).1.length+1->G.Adj v1 v2)->(∀u∈G.neighborFinset c0,u∈arm u/\(P u).1.length=1)->(∀x y:Fin k,x≠y->Disjoint (arm x) (arm y))->
  (∀u∈G.neighborFinset c0, ∀v∈arm u, ∀w:Fin k,G.Adj v w->(P w).1.length=(P v).1.length+1->w∈arm u)->
  IsExceptional α:=by
 classical
 intro P arm hc h1 h2 h3 vert uniq step first ax br
 let side:Fin k->Fin k:=fun i=>
  if i.val≤1 then w1 else if i.val≤3 then w2 else w3
 have hs: ∀i,side i∈G.neighborFinset c0:=by
  intro i
  unfold side
  split_ifs<;>assumption
 have a2: ∀i j,side i=side j↔aL i.val=aL j.val:=by
  intro i j
  unfold side aL
  split_ifs<;>simp [b1,b2,bn,Ne.symm b1,Ne.symm b2,Ne.symm bn]
 have hex: ∀i:Fin k, ∃v,(P v).1.length=ap i.val/\
   (i.val=0->v=c0)/\(i.val≠0->v∈arm (side i)):=by
  intro i
  by_cases hi:i.val=0
  ·exact ⟨c0,by rw [hc,hi];rfl,fun _=>rfl,fun h=>(h hi).elim⟩
  obtain ⟨v,hv,hd⟩:=vert (side i) (hs i) (ap i.val)
   (by unfold ap;split_ifs<;>omega)
   (by unfold side ap;split_ifs<;>omega)
  exact ⟨v,hd,fun h=>(hi h).elim,fun _=>hv⟩
 choose f hf using hex
 have hd (i):=(hf i).1
 have hm (i):=(hf i).2.2
 have hn (i j:Fin k) (h:f i=f j):ap i.val=ap j.val:=by
  rw [<-hd,<-hd,h]
 have inj:Function.Injective f:=by
  intro i j hij
  have h:=hn i j hij
  apply Fin.ext
  by_cases hi:i.val=0
  ·unfold ap at h;split_ifs at h<;>omega
  by_cases hj:j.val=0
  ·unfold ap at h;split_ifs at h<;>omega
  have he:side i=side j:=by
   by_contra ne
   exact disjoint_left.mp (ax _ _ ne) (hm i hi) (hij.symm▸hm j hj)
  have ht:=(a2 i j).mp he
  unfold ap at h
  unfold aL at ht
  split_ifs at h ht<;>omega
 have forward (i j:Fin k) (ha:G.Adj (f i) (f j))
   (hl:(P (f j)).1.length=(P (f i)).1.length+1):aK i.val j.val:=by
  refine ⟨by rw [<-hd,<-hd];exact hl, ?_⟩
  by_cases hi:i.val=0
  ·exact Or.inl hi
  have hj:j.val≠0:=by
   intro hz
   rw [(hf j).2.1 hz,hc] at hl
   omega
  right
  apply (a2 i j).mp
  by_contra h
  exact disjoint_left.mp (ax _ _ h) (br _ (hs i) _ (hm i hi) _ ha hl) (hm j hj)
 have backward (i j:Fin k) (h:aK i.val j.val):G.Adj (f i) (f j):=by
  have hl:(P (f j)).1.length=(P (f i)).1.length+1:=by rw [hd,hd];exact h.1
  have hj:j.val≠0:=by
   intro hz
   rw [(hf j).2.1 hz,hc] at hl
   omega
  by_cases hi:i.val=0
  ·rw [(hf i).2.1 hi,hc,zero_add] at hl
   have ht:=first _ (hs j)
   have he:=uniq _ (hs j) 1 _ (hm j hj) _ ht.1 hl ht.2
   rw [(hf i).2.1 hi,he]
   exact (SimpleGraph.mem_neighborFinset G _ _).mp (hs j)
  have he:=(a2 i j).mpr (h.2.resolve_left hi)
  exact step _ (hs i) _ (hm i hi) _ (by rw [he];exact hm j hj) hl
 refine ⟨h6,h8,Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
 intro i j
 change inner ℝ (α (f i)) (α (f j))=(ar i.val j.val:ℝ)
 have ay:=cV ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
 dsimp only at ay
 rw [ay]
 by_cases hij:i.val=j.val
 ·rw [if_pos hij,Fin.ext hij,bs]
  norm_num
 rw [if_neg hij]
 split_ifs with h
 ·have ha:=h.elim (backward i j) (fun c1=>(backward j i c1).symm)
  rw [(ab _ _).mp ha]
  norm_num
 ·have c2: ¬G.Adj (f i) (f j):=by
   intro ha
   rcases tree_edge_dichotomy G a1 c0 _ _ ha with p|p
   ·exact h (Or.inl (forward i j ha p.2))
   ·exact h (Or.inr (forward j i ha.symm p.2))
  rw [(bz _ _ (fun he=>hij (congrArg Fin.val (inj he)))).resolve_right
   (fun he=>c2 ((ab _ _).mpr he))]
  norm_num
private lemma bY {k:ℕ} (hk:1≤k)
  (α:Fin k->EuclideanSpace ℝ (Fin 157))
  (fv: ∀i,inner ℝ (α i) (α i)=2)
  (eS: ∀i j,i≠j->inner ℝ (α i) (α j)=0\/inner ℝ (α i) (α j)= -1)
  (fJ:LinearIndependent ℝ α)
  (fu: ∀A B:Finset (Fin k),A∪B=univ->Disjoint A B->(∀i∈A, ∀j∈B,inner ℝ (α i) (α j)=0)->A.Nonempty->B.Nonempty->False)
  (G:SimpleGraph (Fin k)) [DecidableRel G.Adj]
  (du: ∀i j,G.Adj i j↔inner ℝ (α i) (α j)= -1):
  G.IsTree/\(∀v:Fin k,(G.neighborFinset v).card≤3)/\(∀a b:Fin k,(G.neighborFinset a).card=3->(G.neighborFinset b).card=3->a=b):=by
 classical
 have a1: ∀{u w:Fin k},w∈G.neighborFinset u↔G.Adj u w:=fun {u w}=>
  SimpleGraph.mem_neighborFinset G u w
 have fm: ∀c:Fin k->ℝ,(∃i,c i≠0)->
   0<2*(∑i:Fin k,c i^2)- ∑i:Fin k, ∑j:Fin k,if G.Adj i j then c i*c j else 0:=by
  intro c ⟨i0,g0⟩
  let v:EuclideanSpace ℝ (Fin 157):= ∑i:Fin k,c i•α i
  have fC:v≠0:=by
   intro h0
   exact g0 ((Fintype.linearIndependent_iff.mp fJ) c h0 i0)
  have gq:0< inner ℝ v v:=lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr fC))
  have gm:inner ℝ v v=2*(∑i:Fin k,c i^2)-
    ∑i:Fin k, ∑j:Fin k,if G.Adj i j then c i*c j else 0:=by
   simp only [v,sum_inner]
   have h1: ∀i:Fin k,inner ℝ (c i•α i) (∑j:Fin k,c j•α j)=
     2*c i^2- ∑j:Fin k,if G.Adj i j then c i*c j else 0:=by
    intro i
    rw [inner_sum]
    have fB: ∀j:Fin k,inner ℝ (c i•α i) (c j•α j)=
      (if j=i then 2*c i^2 else 0)-if G.Adj i j then c i*c j else 0:=by
     intro j
     rw [inner_smul_left,inner_smul_right,conj_trivial]
     by_cases hij:j=i
     ·subst hij
      have eF: ¬G.Adj j j:=G.loopless.irrefl j
      rw [if_pos rfl,if_neg eF,fv j];ring
     ·rw [if_neg hij]
      rcases eS i j (Ne.symm hij) with h0 | h1
      ·have eF: ¬G.Adj i j:=by simp only [du,h0];norm_num
       rw [if_neg eF,h0];ring
      ·have ha:G.Adj i j:=(du i j).mpr h1
       rw [if_pos ha,h1];ring
    simp_rw [fB,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
   simp_rw [h1,sum_sub_distrib,<-mul_sum]
  linarith
 have dv: ∀(c:Fin k->ℝ),(∀i,0≤c i)->(∃i,c i≠0)->
   ∀(E:Finset (Fin k×Fin k)),(∀p∈E,G.Adj p.1 p.2)-> ∑p∈E,c p.1*c p.2<2* ∑i:Fin k,c i^2:=by
  intro c eY eG E hE
  have br:=fm c eG
  have hle: ∑p∈E,c p.1*c p.2≤
    ∑i:Fin k, ∑j:Fin k,if G.Adj i j then c i*c j else 0:=by
   have fy: ∑i:Fin k, ∑j:Fin k,(if G.Adj i j then c i*c j else 0)= ∑p:Fin k×Fin k,if G.Adj p.1 p.2 then c p.1*c p.2 else 0:=(Fintype.sum_prod_type' _).symm
   rw [fy]
   calc ∑p∈E,c p.1*c p.2
     = ∑p∈E,if G.Adj p.1 p.2 then c p.1*c p.2 else 0:=sum_congr rfl fun p hp=>by rw [if_pos (hE p hp)]
    _≤ ∑p:Fin k×Fin k,if G.Adj p.1 p.2 then c p.1*c p.2 else 0:=sum_le_sum_of_subset_of_nonneg (subset_univ E) fun p _ _=>by
         split_ifs
         ·exact mul_nonneg (eY p.1) (eY p.2)
         ·exact le_rfl
  linarith
 have eM:G.Connected:=by
  have:Nonempty (Fin k):=⟨⟨0,by omega⟩⟩
  let i0:Fin k:=⟨0,by omega⟩
  have eP: ∀v:Fin k,G.Reachable i0 v:=by
   intro v
   by_contra g3
   let A:=univ.filter (fun x:Fin k=>G.Reachable i0 x)
   let B:=univ.filter (fun x:Fin k=> ¬G.Reachable i0 x)
   have fP:A∪B=univ:=by ext x;simp only [A,B,mem_union,mem_filter,mem_univ,true_and];tauto
   have fE:Disjoint A B:=disjoint_left.mpr fun x h1 h2=>(mem_filter.mp h2).2 (mem_filter.mp h1).2
   have fF: ∀i∈A, ∀j∈B,inner ℝ (α i) (α j)=0:=by
    intro i hi j hj
    have eG:i≠j:=fun h=>(mem_filter.mp hj).2 (h▸(mem_filter.mp hi).2)
    rcases eS i j eG with h0 | h1
    ·exact h0
    ·exfalso
     exact (mem_filter.mp hj).2 ((mem_filter.mp hi).2.trans (SimpleGraph.Adj.reachable ((du i j).mpr h1)))
   exact fu A B fP fE fF
    ⟨i0,mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl i0⟩⟩
    ⟨v,mem_filter.mpr ⟨mem_univ _,g3⟩⟩
  exact SimpleGraph.Connected.mk fun u v=>(eP u).symm.trans (eP v)
 have f5:G.IsAcyclic:=by
  intro v w hw
  have hlen:3≤w.length:=hw.three_le_length
  have fo:w.support.tail.Nodup:=hw.support_nodup
  have eK:w.support.tail.length=w.length:=by
   rw [List.length_tail,SimpleGraph.Walk.length_support];omega
  have a2:Function.Injective (fun t:Fin w.length=>w.getVert t.val):=by
   intro t1 t2 heq
   have eR: ∀t:Fin w.length,
     w.getVert t.val=w.support.tail[(t.val+w.length-1)%w.length]'(by
      rw [eK];exact Nat.mod_lt _ (by omega)):=by
    intro t
    have eJ: ∀j (hj:j<w.length),
      w.support.tail[j]'(by rw [eK];exact hj)=w.getVert (j+1):=by
     intro j hj
     rw [List.getElem_tail,SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
    by_cases eZ:t.val=0
    ·have es:(t.val+w.length-1)%w.length=w.length-1:=by
      rw [eZ,zero_add,Nat.mod_eq_of_lt (by omega)]
     simp only [es]
     rw [eJ (w.length-1) (by omega),show w.length-1+1=w.length by omega,SimpleGraph.Walk.getVert_length,eZ,SimpleGraph.Walk.getVert_zero]
    ·have es:(t.val+w.length-1)%w.length=t.val-1:=by
      have h1:t.val+w.length-1=(t.val-1)+w.length:=by omega
      rw [h1,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     simp only [es]
     rw [eJ (t.val-1) (by omega),show t.val-1+1=t.val by omega]
   dsimp only at heq
   rw [eR t1,eR t2] at heq
   have gp:=(List.Nodup.getElem_inj_iff fo).mp heq
   ext
   by_cases h1:t1.val=0<;>by_cases h2:t2.val=0
   ·omega
   ·have m1:(t1.val+w.length-1)%w.length=w.length-1:=by
     rw [h1,zero_add,Nat.mod_eq_of_lt (by omega)]
    have m2:(t2.val+w.length-1)%w.length=t2.val-1:=by
     rw [show t2.val+w.length-1=(t2.val-1)+w.length by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
   ·have m1:(t1.val+w.length-1)%w.length=t1.val-1:=by
     rw [show t1.val+w.length-1=(t1.val-1)+w.length by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have m2:(t2.val+w.length-1)%w.length=w.length-1:=by
     rw [h2,zero_add,Nat.mod_eq_of_lt (by omega)]
    omega
   ·have m1:(t1.val+w.length-1)%w.length=t1.val-1:=by
     rw [show t1.val+w.length-1=(t1.val-1)+w.length by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have m2:(t2.val+w.length-1)%w.length=t2.val-1:=by
     rw [show t2.val+w.length-1=(t2.val-1)+w.length by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  let S:Finset (Fin k):=univ.image (fun t:Fin w.length=>w.getVert t.val)
  have dx:S.card=w.length:=by
   rw [card_image_of_injective _ a2,card_univ,Fintype.card_fin]
  let c:Fin k->ℝ:=fun i=>if i∈S then 1 else 0
  have eI: ∀t:Fin w.length,
    G.Adj (w.getVert t.val) (w.getVert ((t.val+1)%w.length)):=by
   intro t
   by_cases hlast:t.val+1=w.length
   ·rw [hlast,Nat.mod_self,SimpleGraph.Walk.getVert_zero]
    have h:=w.adj_getVert_succ (show t.val<w.length from t.2)
    rwa [hlast,SimpleGraph.Walk.getVert_length] at h
   ·rw [Nat.mod_eq_of_lt (by omega)]
    exact w.adj_getVert_succ t.2
  let f1:Fin w.length->Fin k×Fin k:=fun t=>
   (w.getVert t.val,w.getVert ((t.val+1)%w.length))
  let f2:Fin w.length->Fin k×Fin k:=fun t=>
   (w.getVert ((t.val+1)%w.length),w.getVert t.val)
  let E1:Finset (Fin k×Fin k):=univ.image f1
  let E2:Finset (Fin k×Fin k):=univ.image f2
  have fc:E1.card=w.length:=by
   rw [card_image_of_injective _ (fun t1 t2 h=>a2 (congrArg Prod.fst h)),card_univ,Fintype.card_fin]
  have fe:E2.card=w.length:=by
   rw [card_image_of_injective _ (fun t1 t2 h=>a2 (congrArg Prod.snd h)),card_univ,Fintype.card_fin]
  have dr:Disjoint E1 E2:=by
   apply disjoint_left.mpr
   intro p c6 ca
   rcases mem_image.mp c6 with ⟨t1, _,rfl⟩
   rcases mem_image.mp ca with ⟨t2, _,heq⟩
   have fH:w.getVert ((t2.val+1)%w.length)=w.getVert t1.val:=congrArg Prod.fst heq
   have fL:w.getVert t2.val=w.getVert ((t1.val+1)%w.length):=congrArg Prod.snd heq
   have fN:(⟨(t2.val+1)%w.length,Nat.mod_lt _ (by omega)⟩:Fin w.length)=t1:=a2 fH
   have fO:t2=⟨(t1.val+1)%w.length,Nat.mod_lt _ (by omega)⟩:=a2 fL
   have v1:(t2.val+1)%w.length=t1.val:=congrArg Fin.val fN
   have v2:t2.val=(t1.val+1)%w.length:=congrArg Fin.val fO
   have eQ:(t1.val+2)%w.length=t1.val:=by
    calc (t1.val+2)%w.length
      =((t1.val+1)+1)%w.length:=by rw [show t1.val+2=(t1.val+1)+1 by omega]
     _=((t1.val+1)%w.length+1)%w.length:=by
          rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega:1<w.length)]
     _=(t2.val+1)%w.length:=by rw [<-v2]
     _=t1.val:=v1
   have gn:t1.val<w.length:=t1.2
   by_cases fW:t1.val+2<w.length
   ·rw [Nat.mod_eq_of_lt fW] at eQ;omega
   ·have fM:t1.val+2=(t1.val+2-w.length)+w.length:=by omega
    rw [fM,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at eQ;omega
  have br:=dv c (fun i=>by simp only [c];split_ifs<;>norm_num)
   ⟨w.getVert 0,by
    have ay:w.getVert 0∈S:=mem_image.mpr ⟨⟨0,by omega⟩,mem_univ _,rfl⟩
    simp only [c,if_pos ay];norm_num⟩ (E1∪E2) (fun p hp=>by
     rcases mem_union.mp hp with c6 | ca
     ·rcases mem_image.mp c6 with ⟨t, _,rfl⟩;exact eI t
     ·rcases mem_image.mp ca with ⟨t, _,rfl⟩;exact (eI t).symm)
  have bs: ∑p∈E1∪E2,c p.1*c p.2=2*(w.length:ℝ):=by
   have h1: ∀p∈E1∪E2,c p.1*c p.2=1:=by
    intro p hp
    rcases mem_union.mp hp with c6 | ca
    ·rcases mem_image.mp c6 with ⟨t, _,rfl⟩
     have eD:w.getVert t.val∈S:=mem_image.mpr ⟨t,mem_univ _,rfl⟩
     have eE:w.getVert ((t.val+1)%w.length)∈S:=
      mem_image.mpr ⟨⟨(t.val+1)%w.length,Nat.mod_lt _ (by omega)⟩,mem_univ _,rfl⟩
     dsimp only [f1]
     simp only [c,if_pos eD,if_pos eE,mul_one]
    ·rcases mem_image.mp ca with ⟨t, _,rfl⟩
     have eD:w.getVert t.val∈S:=mem_image.mpr ⟨t,mem_univ _,rfl⟩
     have eE:w.getVert ((t.val+1)%w.length)∈S:=
      mem_image.mpr ⟨⟨(t.val+1)%w.length,Nat.mod_lt _ (by omega)⟩,mem_univ _,rfl⟩
     dsimp only [f2]
     simp only [c,if_pos eD,if_pos eE,mul_one]
   rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one,card_union_of_disjoint dr,fc,fe]
   push_cast;ring
  have bz: ∑i:Fin k,c i^2=(w.length:ℝ):=by
   have h1: ∀i:Fin k,c i^2=if i∈S then 1 else 0:=fun i=>by
    simp only [c];split_ifs<;>norm_num
   simp_rw [h1,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,dx]
  rw [bs,bz] at br
  linarith
 have eN:G.IsTree:=⟨eM,f5⟩
 have ep: ∀{u v:Fin k} (p q:G.Walk u v),p.IsPath->q.IsPath->p=q:=
  fun p q hp hq=>(eN.existsUnique_path _ _).unique hp hq
 have f9: ∀v:Fin k,(G.neighborFinset v).card≤3:=by
  intro v
  by_contra fY
  push Not at fY
  obtain ⟨T,dy,eO⟩:=Finset.exists_subset_card_eq (show 4≤(G.neighborFinset v).card by omega)
  have cb:v∉T:=fun g5=>G.loopless.irrefl v (a1.mp (dy g5))
  let c:Fin k->ℝ:=fun i=>if i=v then 2 else if i∈T then 1 else 0
  let E:Finset (Fin k×Fin k):=(T.image (fun x=>(v,x)))∪(T.image (fun x=>(x,v)))
  have dr:Disjoint (T.image (fun x=>(v,x))) (T.image (fun x=>(x,v))):=by
   apply disjoint_left.mpr
   intro p h1 h2
   rcases mem_image.mp h1 with ⟨x,hx,rfl⟩
   rcases mem_image.mp h2 with ⟨y,hy,heq⟩
   have gb:y=v:=(Prod.mk.inj heq).1
   exact cb (gb▸hy)
  have br:=dv c (fun i=>by simp only [c];split_ifs<;>norm_num) ⟨v,by simp [c]⟩ E (by
   intro p hp
   rcases mem_union.mp hp with h1 | h2
   ·rcases mem_image.mp h1 with ⟨x,hx,rfl⟩;exact a1.mp (dy hx)
   ·rcases mem_image.mp h2 with ⟨x,hx,rfl⟩;exact (a1.mp (dy hx)).symm)
  have bs: ∑p∈E,c p.1*c p.2=16:=by
   rw [sum_union dr,sum_image (fun _ _ _ _ h=>(Prod.mk.inj h).2),
    sum_image (fun _ _ _ _ h=>(Prod.mk.inj h).1)]
   have h1: ∀x∈T,c v*c x=2:=fun x hx=>by
    have g8:x≠v:=fun h=>cb (h▸hx)
    simp [c,g8,hx]
   have h2: ∀x∈T,c x*c v=2:=fun x hx=>by rw [mul_comm];exact h1 x hx
   rw [sum_congr rfl h1,sum_congr rfl h2,sum_const,nsmul_eq_mul,eO]
   norm_num
  have bz: ∑i:Fin k,c i^2=8:=by
   have fq: ∑i:Fin k,c i^2=c v^2+ ∑i∈T,c i^2:=by
    rw [<-sum_subset (subset_univ (insert v T))]
    ·rw [sum_insert cb]
    ·intro i _ hi
     simp only [mem_insert,not_or] at hi
     simp [c,hi.1,hi.2]
   rw [fq]
   have fX:c v^2=4:=by simp [c];norm_num
   have fR: ∀i∈T,c i^2=1:=fun i hi=>by
    have g2:i≠v:=fun h=>cb (h▸hi)
    simp [c,g2,hi]
   rw [fX,sum_congr rfl fR,sum_const,nsmul_eq_mul,mul_one,eO]
   norm_num
  rw [bs,bz] at br
  linarith
 have f3: ∀a b:Fin k,
   (G.neighborFinset a).card=3->(G.neighborFinset b).card=3->a=b:=by
  intro a b gr gs
  by_contra hab
  obtain ⟨p,hp⟩:=eM.exists_isPath a b
  have gl:1≤p.length:=by
   cases p with
   | nil=>exact absurd rfl hab
   | cons _ _=>simp
  let S:Finset (Fin k):=p.support.toFinset
  have eL:p.support.Nodup:=hp.support_nodup
  have dx:S.card=p.length+1:=by
   rw [List.toFinset_card_of_nodup eL,SimpleGraph.Walk.length_support]
  have fk:(G.neighborFinset a\{p.getVert 1}).card≥2:=by
   have h1:=card_sdiff_add_card_inter (G.neighborFinset a) {p.getVert 1}
   have h2:(G.neighborFinset a∩{p.getVert 1}).card≤1:=by
    exact (card_le_card inter_subset_right).trans (by simp)
   omega
  have fl:(G.neighborFinset b\{p.getVert (p.length-1)}).card≥2:=by
   have h1:=card_sdiff_add_card_inter (G.neighborFinset b) {p.getVert (p.length-1)}
   have h2:(G.neighborFinset b∩{p.getVert (p.length-1)}).card≤1:=by
    exact (card_le_card inter_subset_right).trans (by simp)
   omega
  obtain ⟨Xa,cj,dd⟩:=Finset.exists_subset_card_eq fk
  obtain ⟨Xb,cr,dm⟩:=Finset.exists_subset_card_eq fl
  have ab: ∀x∈Xa,x∉S:=by
   intro x hx g6
   have ay:=mem_sdiff.mp (cj hx)
   have eU:G.Adj a x:=a1.mp ay.1
   have ft:x≠p.getVert 1:=by simpa using ay.2
   have cx:x∈p.support:=List.mem_toFinset.mp g6
   have fA:=ep (p.takeUntil x cx) (SimpleGraph.Walk.cons eU SimpleGraph.Walk.nil)
    (hp.takeUntil cx) (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [eU.ne]))
   have fx:(p.takeUntil x cx).length=1:=by rw [fA];rfl
   have fI:p.getVert 1=x:=by
    have eb:=SimpleGraph.Walk.take_spec p cx
    conv_lhs=>rw [<-eb]
    rw [SimpleGraph.Walk.getVert_append]
    simp [fx]
   exact ft fI.symm
  have ax: ∀y∈Xb,y∉S:=by
   intro y hy g9
   have ay:=mem_sdiff.mp (cr hy)
   have eW:G.Adj b y:=a1.mp ay.1
   have fD:y≠p.getVert (p.length-1):=by simpa using ay.2
   have b1:y∈p.support:=List.mem_toFinset.mp g9
   have fw:=ep (p.dropUntil y b1) (SimpleGraph.Walk.cons eW.symm SimpleGraph.Walk.nil)
    (hp.dropUntil b1) (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [eW.ne']))
   have fa:(p.dropUntil y b1).length=1:=by rw [fw];rfl
   have fb:(p.takeUntil y b1).length=p.length-1:=by
    have h:=congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p b1)
    rw [SimpleGraph.Walk.length_append,fa] at h;omega
   have fZ:p.getVert (p.length-1)=y:=by
    have eb:=SimpleGraph.Walk.take_spec p b1
    conv_lhs=>rw [<-eb]
    rw [SimpleGraph.Walk.getVert_append]
    simp [fb]
   exact fD fZ.symm
  have fj:Disjoint Xa Xb:=by
   apply disjoint_left.mpr
   intro z f0 gf
   have eV:G.Adj a z:=a1.mp (mem_sdiff.mp (cj f0)).1
   have eX:G.Adj b z:=a1.mp (mem_sdiff.mp (cr gf)).1
   have fp:(SimpleGraph.Walk.cons eV (SimpleGraph.Walk.cons eX.symm SimpleGraph.Walk.nil)).IsPath:=by
    refine SimpleGraph.Walk.IsPath.cons
     (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [eX.ne'])) ?_
    simp [eV.ne,hab]
   have fK:=ep p _ hp fp
   have db:z∈S:=by
    rw [List.mem_toFinset,fK];simp
   exact ab z f0 db
  let c:Fin k->ℝ:=fun i=>if i∈S then 2 else if i∈Xa∪Xb then 1 else 0
  let b2:Finset (Fin k×Fin k):=
   univ.image (fun t:Fin p.length=>(p.getVert t.val,p.getVert (t.val+1)))
  let bn:Finset (Fin k×Fin k):=
   univ.image (fun t:Fin p.length=>(p.getVert (t.val+1),p.getVert t.val))
  let c0:Finset (Fin k×Fin k):=Xa.image (fun x=>(a,x))
  let c1:Finset (Fin k×Fin k):=Xa.image (fun x=>(x,a))
  let c2:Finset (Fin k×Fin k):=Xb.image (fun y=>(b,y))
  let c3:Finset (Fin k×Fin k):=Xb.image (fun y=>(y,b))
  have a2:Function.Injective (fun t:Fin (p.length+1)=>p.getVert t.val):=by
   intro t1 t2 heq
   dsimp only at heq
   rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
    SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at heq
   exact Fin.ext ((List.Nodup.getElem_inj_iff eL).mp heq)
  have f7:b2.card=p.length:=by
   rw [card_image_of_injective _ (fun t1 t2 h=>by
    have h1:p.getVert t1.val=p.getVert t2.val:=congrArg Prod.fst h
    have h2:=a2 (a₁:=⟨t1.val,by omega⟩) (a₂:=⟨t2.val,by omega⟩) h1
    exact Fin.ext (Fin.mk.inj h2)),card_univ,Fintype.card_fin]
  have f8:bn.card=p.length:=by
   rw [card_image_of_injective _ (fun t1 t2 h=>by
    have h1:p.getVert t1.val=p.getVert t2.val:=congrArg Prod.snd h
    have h2:=a2 (a₁:=⟨t1.val,by omega⟩) (a₂:=⟨t2.val,by omega⟩) h1
    exact Fin.ext (Fin.mk.inj h2)),card_univ,Fintype.card_fin]
  have fi:Disjoint b2 bn:=by
   apply disjoint_left.mpr
   intro q h1 h2
   rcases mem_image.mp h1 with ⟨t1, _,rfl⟩
   rcases mem_image.mp h2 with ⟨t2, _,heq⟩
   have ew:=Fin.mk.inj (a2 (a₁:=⟨t2.val+1,by omega⟩) (a₂:=⟨t1.val,by omega⟩) (congrArg Prod.fst heq))
   have eC:=Fin.mk.inj (a2 (a₁:=⟨t2.val,by omega⟩) (a₂:=⟨t1.val+1,by omega⟩) (congrArg Prod.snd heq))
   omega
  have c5:a∈S:=List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)
  have cy:b∈S:=List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support p)
  have f4:Disjoint (b2∪bn) (c0∪c1∪(c2∪c3)):=by
   apply disjoint_left.mpr
   intro q h1 h2
   have da:q.1∈S/\q.2∈S:=by
    rcases mem_union.mp h1 with h | h<;>rcases mem_image.mp h with ⟨t, _,rfl⟩
    ·exact ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _),List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)⟩
    ·exact ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _),List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)⟩
   rcases mem_union.mp h2 with ha | hb
   ·rcases mem_union.mp ha with h | h<;>rcases mem_image.mp h with ⟨x,hx,rfl⟩
    ·exact ab x hx da.2
    ·exact ab x hx da.1
   ·rcases mem_union.mp hb with h | h<;>rcases mem_image.mp h with ⟨y,hy,rfl⟩
    ·exact ax y hy da.2
    ·exact ax y hy da.1
  have ff:Disjoint c0 c1:=disjoint_left.mpr fun q h1 h2=>by
   rcases mem_image.mp h1 with ⟨x,hx,rfl⟩
   rcases mem_image.mp h2 with ⟨y,hy,heq⟩
   have eH:y=a:=(Prod.mk.inj heq).1
   exact ab y hy (eH▸c5)
  have fh:Disjoint c2 c3:=disjoint_left.mpr fun q h1 h2=>by
   rcases mem_image.mp h1 with ⟨x,hx,rfl⟩
   rcases mem_image.mp h2 with ⟨y,hy,heq⟩
   have ga:y=b:=(Prod.mk.inj heq).1
   exact ax y hy (ga▸cy)
  have f6:Disjoint (c0∪c1) (c2∪c3):=disjoint_left.mpr fun q h1 h2=>by
   rcases mem_union.mp h1 with ew | ew<;>rcases mem_image.mp ew with ⟨x,hx,rfl⟩<;>
    rcases mem_union.mp h2 with eC | eC<;>rcases mem_image.mp eC with ⟨y,hy,heq⟩
   ·exact hab (Prod.mk.inj heq).1.symm
   ·have eH:y=a:=(Prod.mk.inj heq).1
    exact ax y hy (eH▸c5)
   ·have g7:x=b:=(Prod.mk.inj heq).1.symm
    exact ab x hx (g7▸cy)
   ·exact hab (Prod.mk.inj heq).2.symm
  let E:=(b2∪bn)∪((c0∪c1)∪(c2∪c3))
  have br:=dv c (fun i=>by simp only [c];split_ifs<;>norm_num) ⟨a,by simp [c,c5]⟩ E (by
   intro q hq
   rcases mem_union.mp hq with g4 | fG
   ·rcases mem_union.mp g4 with h1 | h2
    ·rcases mem_image.mp h1 with ⟨t, _,rfl⟩;exact p.adj_getVert_succ t.2
    ·rcases mem_image.mp h2 with ⟨t, _,rfl⟩;exact (p.adj_getVert_succ t.2).symm
   ·rcases mem_union.mp fG with fT | fU
    ·rcases mem_union.mp fT with h1 | h1<;>rcases mem_image.mp h1 with ⟨x,hx,rfl⟩
     ·exact a1.mp (mem_sdiff.mp (cj hx)).1
     ·exact (a1.mp (mem_sdiff.mp (cj hx)).1).symm
    ·rcases mem_union.mp fU with h1 | h1<;>rcases mem_image.mp h1 with ⟨y,hy,rfl⟩
     ·exact a1.mp (mem_sdiff.mp (cr hy)).1
     ·exact (a1.mp (mem_sdiff.mp (cr hy)).1).symm)
  have bs: ∑q∈E,c q.1*c q.2=8*(p.length:ℝ)+16:=by
   simp only [E]
   rw [sum_union f4,sum_union fi,sum_union f6,sum_union ff,sum_union fh]
   have s1: ∑q∈b2,c q.1*c q.2=4*(p.length:ℝ):=by
    have h: ∀q∈b2,c q.1*c q.2=4:=fun q hq=>by
     rcases mem_image.mp hq with ⟨t, _,rfl⟩
     have m1:p.getVert t.val∈S:=List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
     have m2:p.getVert (t.val+1)∈S:=List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
     simp [c,m1,m2];norm_num
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,f7];ring
   have s2: ∑q∈bn,c q.1*c q.2=4*(p.length:ℝ):=by
    have h: ∀q∈bn,c q.1*c q.2=4:=fun q hq=>by
     rcases mem_image.mp hq with ⟨t, _,rfl⟩
     have m1:p.getVert t.val∈S:=List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
     have m2:p.getVert (t.val+1)∈S:=List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
     simp [c,m1,m2];norm_num
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,f8];ring
   have gg: ∑q∈c0,c q.1*c q.2=4:=by
    rw [sum_image (fun _ _ _ _ h=>(Prod.mk.inj h).2)]
    have h: ∀x∈Xa,c a*c x=2:=fun x hx=>by
     simp [c,c5,ab x hx,hx]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,dd];norm_num
   have gh: ∑q∈c1,c q.1*c q.2=4:=by
    rw [sum_image (fun _ _ _ _ h=>(Prod.mk.inj h).1)]
    have h: ∀x∈Xa,c x*c a=2:=fun x hx=>by
     simp [c,c5,ab x hx,hx]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,dd];norm_num
   have gj: ∑q∈c2,c q.1*c q.2=4:=by
    rw [sum_image (fun _ _ _ _ h=>(Prod.mk.inj h).2)]
    have h: ∀y∈Xb,c b*c y=2:=fun y hy=>by
     simp [c,cy,ax y hy,hy]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,dm];norm_num
   have gk: ∑q∈c3,c q.1*c q.2=4:=by
    rw [sum_image (fun _ _ _ _ h=>(Prod.mk.inj h).1)]
    have h: ∀y∈Xb,c y*c b=2:=fun y hy=>by
     simp [c,cy,ax y hy,hy]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,dm];norm_num
   rw [s1,s2,gg,gh,gj,gk];ring
  have bz: ∑i:Fin k,c i^2=4*(p.length:ℝ)+8:=by
   have eT:Disjoint S (Xa∪Xb):=disjoint_left.mpr fun z db gd=>by
    rcases mem_union.mp gd with h | h
    ·exact ab z h db
    ·exact ax z h db
   rw [<-sum_subset (subset_univ (S∪(Xa∪Xb)))]
   ·rw [sum_union eT]
    have fQ: ∑i∈S,c i^2=4*(S.card:ℝ):=by
     have h: ∀i∈S,c i^2=4:=fun i hi=>by simp [c,hi];norm_num
     rw [sum_congr rfl h,sum_const,nsmul_eq_mul];ring
    have fS: ∑i∈Xa∪Xb,c i^2=4:=by
     have h: ∀i∈Xa∪Xb,c i^2=1:=fun i hi=>by
      have g1:i∉S:=fun h=>disjoint_left.mp eT h hi
      rcases mem_union.mp hi with h | h<;>simp [c,g1,h]
     rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one,card_union_of_disjoint fj,dd,dm];norm_num
    rw [fQ,fS,dx];push_cast;ring
   ·intro i _ hi
    simp only [mem_union,not_or] at hi
    simp [c,hi.1,hi.2.1,hi.2.2]
  rw [bs,bz] at br
  linarith
 exact ⟨eN,f9,f3⟩
private lemma bZ {k:ℕ} (hk:1≤k)
  (α:Fin k->EuclideanSpace ℝ (Fin 157))
  (eZ: ∀i,inner ℝ (α i) (α i)=2)
  (f1: ∀i j,i≠j->inner ℝ (α i) (α j)=0\/inner ℝ (α i) (α j)= -1)
  (fc:LinearIndependent ℝ α)
  (G:SimpleGraph (Fin k)) [DecidableRel G.Adj]
  (a1: ∀i j,G.Adj i j↔inner ℝ (α i) (α j)= -1)
  (eK:G.IsTree)
  (fH: ∀v:Fin k,(G.neighborFinset v).card≤3)
  (fF: ∀a b:Fin k,(G.neighborFinset a).card=3->(G.neighborFinset b).card=3->a=b)
  (g7: ¬IsExceptional α)
  (c0:Fin k) (f8:(G.neighborFinset c0).card=3):
  let P:(u:Fin k)->{p:G.Walk c0 u//p.IsPath}:=fun u=>
   ⟨(eK.existsUnique_path c0 u).choose,(eK.existsUnique_path c0 u).choose_spec.1⟩
  let arm:Fin k->Finset (Fin k):=fun u=>
   (univ.erase c0).filter (fun v=>(P v).1.getVert 1=u)
  ∃w1 w2 w3:Fin k,w1≠w2/\w1≠w3/\w2≠w3/\G.neighborFinset c0={w1,w2,w3}/\(arm w1).card=1/\(arm w2).card=1/\(arm w3).card=k-3/\(∀u∈G.neighborFinset c0,(arm u).image (fun v=>(P v).1.length)=Finset.Icc 1 (arm u).card)/\
   (∀u∈G.neighborFinset c0, ∀d:ℕ, ∀v1∈arm u, ∀v2∈arm u,(P v1).1.length=d->(P v2).1.length=d->v1=v2)/\
   (∀u∈G.neighborFinset c0, ∀v1∈arm u, ∀v2∈arm u,(P v2).1.length=(P v1).1.length+1->G.Adj v1 v2)/\(∀u∈G.neighborFinset c0,u∈arm u/\(P u).1.length=1)/\(∀v:Fin k,v≠c0->(P v).1.getVert 1∈G.neighborFinset c0)/\(∀x y:Fin k,x≠y->Disjoint (arm x) (arm y))/\
   (∀u∈G.neighborFinset c0, ∀v∈arm u, ∀w:Fin k,G.Adj v w->(P w).1.length=(P v).1.length+1->w∈arm u):=by
  classical
  intro P arm
  have bn: ∀{u w:Fin k},w∈G.neighborFinset u↔G.Adj u w:=fun {u w}=>
   SimpleGraph.mem_neighborFinset G u w
  have f0: ∀{u v:Fin k} (p q:G.Walk u v),p.IsPath->q.IsPath->p=q:=
   fun p q hp hq=>(eK.existsUnique_path _ _).unique hp hq
  have fk:=tree_edge_dichotomy G eK
  have fG: ∀v:Fin k,v≠c0->(G.neighborFinset v).card≤2:=by
   intro v ep
   have hle:=fH v
   have gN:(G.neighborFinset v).card≠3:=fun h3=>ep (fF v c0 h3 f8)
   omega
  have eO:(P c0).1.length=0:=by
   have:(P c0).1=SimpleGraph.Walk.nil:=f0 _ _ (P c0).2 SimpleGraph.Walk.IsPath.nil
   rw [this];rfl
  have eH: ∀v:Fin k,v≠c0->1≤(P v).1.length:=by
   intro v hv
   cases h:(P v).1 with
   | nil=>exact absurd rfl hv
   | cons _ _=>simp
  obtain ⟨u1,u2,u3,gf,gg,gh,fP⟩:
    ∃u1 u2 u3:Fin k,u1≠u2/\u1≠u3/\u2≠u3/\G.neighborFinset c0={u1,u2,u3}:=by
   rw [Finset.card_eq_three] at f8
   exact f8
  have fo: ∀v:Fin k,v≠c0->(P v).1.getVert 1∈G.neighborFinset c0:=by
   intro v hv
   have h1:=eH v hv
   have ew:G.Adj c0 ((P v).1.getVert 1):=by
    have h:=(P v).1.adj_getVert_succ (show 0<(P v).1.length by omega)
    rwa [SimpleGraph.Walk.getVert_zero] at h
   exact bn.mpr ew
  have b1: ∀u∈G.neighborFinset c0,u∈arm u/\(P u).1.length=1:=by
   intro u hu
   have ew:G.Adj c0 u:=bn.mp hu
   have fy:(P u).1=SimpleGraph.Walk.cons ew SimpleGraph.Walk.nil:=
    f0 _ _ (P u).2 (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [ew.ne]))
   refine ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ew.ne',mem_univ _⟩, ?_⟩, ?_⟩
   ·rw [fy];rfl
   ·rw [fy];rfl
  have fl: ∀u∈G.neighborFinset c0, ∀v∈arm u,
    ∀w:Fin k,G.Adj v w->(P w).1.length=(P v).1.length+1->w∈arm u:=by
   intro u _ v hv w fB hlen
   have gz:w≠c0:=by intro h;subst h;rw [eO] at hlen;omega
   have fa:(P w).1=(P v).1.concat fB:=by
    rcases fk c0 v w fB with ⟨h1, _⟩ | ⟨_,h2⟩
    ·exact h1
    ·change (P v).1.length=(P w).1.length+1 at h2;omega
   have fb:(P w).1.getVert 1=(P v).1.getVert 1:=by
    rw [fa,SimpleGraph.Walk.concat_eq_append,SimpleGraph.Walk.getVert_append]
    have ep:v≠c0:=(mem_erase.mp (mem_filter.mp hv).1).1
    have eX:=eH v ep
    by_cases eQ:1<(P v).1.length
    ·rw [if_pos eQ]
    ·rw [if_neg eQ]
     have eP:(P v).1.length=1:=by omega
     rw [eP,Nat.sub_self,SimpleGraph.Walk.getVert_zero]
     conv_rhs=>rw [<-eP,SimpleGraph.Walk.getVert_length]
   exact mem_filter.mpr ⟨mem_erase.mpr ⟨gz,mem_univ _⟩,fb.trans (mem_filter.mp hv).2⟩
  have eI: ∀u∈G.neighborFinset c0, ∀v∈arm u,2≤(P v).1.length->
    ∃par∈arm u,G.Adj par v/\(P par).1.length+1=(P v).1.length:=by
   intro u _ v hv h2
   let par:=(P v).1.getVert ((P v).1.length-1)
   have eJ:G.Adj par v:=by
    have h:=(P v).1.adj_getVert_succ (show (P v).1.length-1<(P v).1.length by omega)
    rwa [show (P v).1.length-1+1=(P v).1.length by omega,SimpleGraph.Walk.getVert_length] at h
   have ft:(P par).1.length+1=(P v).1.length:=by
    have eN:par∈(P v).1.support:=SimpleGraph.Walk.getVert_mem_support _ _
    have g6:(P v).1.takeUntil par eN=(P par).1:=f0 _ _ ((P v).2.takeUntil eN) (P par).2
    have fY:(P v).1.dropUntil par eN=SimpleGraph.Walk.cons eJ SimpleGraph.Walk.nil:=
     f0 _ _ ((P v).2.dropUntil eN)
      (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [eJ.ne]))
    have fA:=congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (P v).1 eN)
    rw [SimpleGraph.Walk.length_append,g6,fY] at fA
    simpa using fA
   have fM:par≠c0:=by intro h;rw [h,eO] at ft;omega
   have fa:(P v).1=(P par).1.concat eJ:=by
    rcases fk c0 par v eJ with ⟨h1, _⟩ | ⟨_,fh⟩
    ·exact h1
    ·change (P par).1.length=(P v).1.length+1 at fh;omega
   have fb:(P par).1.getVert 1=(P v).1.getVert 1:=by
    have h1:(P v).1.getVert 1=(P par).1.getVert 1:=by
     rw [fa,SimpleGraph.Walk.concat_eq_append,SimpleGraph.Walk.getVert_append]
     by_cases eQ:1<(P par).1.length
     ·rw [if_pos eQ]
     ·rw [if_neg eQ]
      have eP:(P par).1.length=1:=by omega
      rw [eP,Nat.sub_self,SimpleGraph.Walk.getVert_zero]
      conv_rhs=>rw [<-eP,SimpleGraph.Walk.getVert_length]
    exact h1.symm
   exact ⟨par,mem_filter.mpr ⟨mem_erase.mpr ⟨fM,mem_univ _⟩,fb.trans (mem_filter.mp hv).2⟩,eJ,ft⟩
  have bz: ∀u∈G.neighborFinset c0, ∀d:ℕ, ∀v1∈arm u, ∀v2∈arm u,
    (P v1).1.length=d->(P v2).1.length=d->v1=v2:=by
   intro u hu d
   induction d with
   | zero=>
    intro v1 bs _ _ h1 _
    have:=eH v1 (mem_erase.mp (mem_filter.mp bs).1).1;omega
   | succ d ih=>
    cases d with
    | zero=>
     intro v1 bs v2 c6 h1 h2
     have gp:(P v1).1.length=1:=h1
     have fh:(P v2).1.length=1:=h2
     have e1:v1=u:=by
      have:=(mem_filter.mp bs).2
      rw [<-gp,SimpleGraph.Walk.getVert_length] at this;exact this
     have e2:v2=u:=by
      have:=(mem_filter.mp c6).2
      rw [<-fh,SimpleGraph.Walk.getVert_length] at this;exact this
     rw [e1,e2]
    | succ d'=>
     intro v1 bs v2 c6 h1 h2
     obtain ⟨p1,eX,fU,gH⟩:=eI u hu v1 bs (by omega)
     obtain ⟨p2,gw,fW,gI⟩:=eI u hu v2 c6 (by omega)
     have gd:p1=p2:=ih p1 eX p2 gw (by omega) (by omega)
     subst gd
     have fQ:p1≠c0:=(mem_erase.mp (mem_filter.mp eX).1).1
     have fZ: ∃q0:Fin k,G.Adj p1 q0/\(P q0).1.length=d':=by
      by_cases gq:d'=0
      ·subst gq
       have gb:p1=u:=by
        have:=(mem_filter.mp eX).2
        have fL:(P p1).1.length=1:=by omega
        rw [<-fL,SimpleGraph.Walk.getVert_length] at this;exact this
       subst gb
       exact ⟨c0,(bn.mp hu).symm,eO⟩
      ·obtain ⟨q0, _,g2,gJ⟩:=eI u hu p1 eX (by omega)
       exact ⟨q0,g2.symm,by omega⟩
     obtain ⟨q0,fN,gE⟩:=fZ
     by_contra gj
     have gx:q0≠v1:=fun h=>by subst h;omega
     have gy:q0≠v2:=fun h=>by subst h;omega
     have g5:({q0,v1,v2}:Finset (Fin k))⊆G.neighborFinset p1:=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      ·exact bn.mpr fN
      ·exact bn.mpr fU
      ·exact bn.mpr fW
     have gO:({q0,v1,v2}:Finset (Fin k)).card=3:=by
      rw [card_insert_of_notMem (by simp [gx,gy]),card_insert_of_notMem (by simp [gj]),card_singleton]
     have gM:=fG p1 fQ
     have hle:=card_le_card g5
     omega
  have fq: ∀u∈G.neighborFinset c0,
    (arm u).image (fun v=>(P v).1.length)=Finset.Icc 1 (arm u).card:=by
   intro u hu
   have hinj:Set.InjOn (fun v=>(P v).1.length) (arm u:Set (Fin k)):=
    fun v1 bs v2 c6 heq=>bz u hu _ v1 bs v2 c6 heq rfl
   have fm:((arm u).image (fun v=>(P v).1.length)).card=(arm u).card:=card_image_of_injOn hinj
   have fX: ∀d,1≤d->d+1∈(arm u).image (fun v=>(P v).1.length)->
     d∈(arm u).image (fun v=>(P v).1.length):=by
    intro d hd eC
    rcases mem_image.mp eC with ⟨v,hv,hlen⟩
    obtain ⟨par,fe, _,g0⟩:=eI u hu v hv (by omega)
    exact mem_image.mpr ⟨par,fe,by omega⟩
   have g8: ∀x∈(arm u).image (fun v=>(P v).1.length),1≤x:=by
    intro x hx;rcases mem_image.mp hx with ⟨v,hv,rfl⟩
    exact eH v (mem_erase.mp (mem_filter.mp hv).1).1
   have fK: ∀x∈(arm u).image (fun v=>(P v).1.length),x≤(arm u).card:=by
    intro x hx
    have fI:Finset.Icc 1 x⊆(arm u).image (fun v=>(P v).1.length):=by
     intro y hy
     obtain ⟨c5,gP⟩:=Finset.mem_Icc.mp hy
     have g4: ∀t,t≤x-1->x-t∈(arm u).image (fun v=>(P v).1.length):=by
      intro t
      induction t with
      | zero=>intro _;simpa using hx
      | succ t ih=>
       intro ht
       have g1:=ih (by omega)
       have h1:x-(t+1)+1=x-t:=by omega
       exact fX (x-(t+1)) (by omega) (h1▸g1)
     have cj:x-(x-y)=y:=by omega
     exact cj▸g4 (x-y) (by omega)
    have hc:=card_le_card fI
    rw [Nat.card_Icc,fm] at hc
    omega
   apply eq_of_subset_of_card_le
   ·intro x hx;exact Finset.mem_Icc.mpr ⟨g8 x hx,fK x hx⟩
   ·rw [Nat.card_Icc,fm];omega
  have ay: ∀u∈G.neighborFinset c0, ∀d:ℕ,1≤d->d≤(arm u).card->
    ∃v∈arm u,(P v).1.length=d:=by
   intro u hu d gr gs
   have eC:d∈(arm u).image (fun v=>(P v).1.length):=by
    rw [fq u hu];exact Finset.mem_Icc.mpr ⟨gr,gs⟩
   exact mem_image.mp eC
  have br: ∀u∈G.neighborFinset c0, ∀v1∈arm u, ∀v2∈arm u,
    (P v2).1.length=(P v1).1.length+1->G.Adj v1 v2:=by
   intro u hu v1 bs v2 c6 hlen
   have h1:=eH v1 (mem_erase.mp (mem_filter.mp bs).1).1
   obtain ⟨par,fe,ew,g0⟩:=eI u hu v2 c6 (by omega)
   have heq:par=v1:=bz u hu (P v1).1.length par fe v1 bs (by omega) rfl
   exact heq▸ew
  obtain ⟨w1,w2,w3,f2,f3,f4,eR,gK,gL⟩:
    ∃w1 w2 w3:Fin k,w1≠w2/\w1≠w3/\w2≠w3/\G.neighborFinset c0={w1,w2,w3}/\(arm w1).card≤(arm w2).card/\(arm w2).card≤(arm w3).card:=by
   have g3: ∀(x y z:Fin k),x≠y->x≠z->y≠z->G.neighborFinset c0={x,y,z}->
     ∃w1 w2 w3,w1≠w2/\w1≠w3/\w2≠w3/\G.neighborFinset c0={w1,w2,w3}/\(arm w1).card≤(arm w2).card/\(arm w2).card≤(arm w3).card:=by
    intro x y z cj eE eF eD
    by_cases c1:(arm x).card≤(arm y).card
    ·by_cases c2:(arm y).card≤(arm z).card
     ·exact ⟨x,y,z,cj,eE,eF,eD,c1,c2⟩
     ·by_cases c3:(arm x).card≤(arm z).card
      ·exact ⟨x,z,y,eE,cj,eF.symm,by rw [eD];ext;simp;tauto,c3,by omega⟩
      ·exact ⟨z,x,y,eE.symm,eF.symm,cj,by rw [eD];ext;simp;tauto,by omega,c1⟩
    ·by_cases c2:(arm x).card≤(arm z).card
     ·exact ⟨y,x,z,cj.symm,eF,eE,by rw [eD];ext;simp;tauto,by omega,c2⟩
     ·by_cases c3:(arm y).card≤(arm z).card
      ·exact ⟨y,z,x,eF,cj.symm,eE.symm,by rw [eD];ext;simp;tauto,c3,by omega⟩
      ·exact ⟨z,y,x,eF.symm,eE.symm,cj.symm,by rw [eD];ext;simp;tauto,by omega,by omega⟩
   exact g3 u1 u2 u3 gf gg gh fP
  have b2:w1∈G.neighborFinset c0:=by rw [eR];simp
  have ax:w2∈G.neighborFinset c0:=by rw [eR];simp
  have ab:w3∈G.neighborFinset c0:=by rw [eR];simp
  have cx: ∀x y:Fin k,x≠y->Disjoint (arm x) (arm y):=fun x y cj=>
   disjoint_left.mpr fun v bs c6=>cj ((mem_filter.mp bs).2.symm.trans (mem_filter.mp c6).2)
  have gA:1+(arm w1).card+(arm w2).card+(arm w3).card=k:=by
   have fS:arm w1∪arm w2∪arm w3=univ.erase c0:=by
    ext v
    simp only [mem_union,arm,mem_filter,mem_erase,mem_univ,and_true]
    constructor
    ·rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)<;>exact h
    ·intro ep
     have eC:=fo v ep
     rw [eR] at eC
     simp only [mem_insert,mem_singleton] at eC
     rcases eC with h | h | h
     ·exact Or.inl (Or.inl ⟨ep,h⟩)
     ·exact Or.inl (Or.inr ⟨ep,h⟩)
     ·exact Or.inr ⟨ep,h⟩
   have hc:=congrArg Finset.card fS
   rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨cx w1 w3 f3,cx w2 w3 f4⟩),card_union_of_disjoint (cx w1 w2 f2),card_erase_of_mem (mem_univ c0),card_univ,Fintype.card_fin] at hc
   omega
  have gD:1≤(arm w1).card:=card_pos.mpr ⟨w1,(b1 w1 b2).1⟩
  have f7: ∀u∈G.neighborFinset c0, ∀v∈arm u,c0≠v:=fun _ _ _ hv h=>
   (mem_erase.mp (mem_filter.mp hv).1).1 h.symm
  have gC: ∀f5 f6,f5≠f6-> ∀v1∈arm f5, ∀v2∈arm f6,v1≠v2:=
   fun f5 f6 gv v1 bs v2 c6 h=>disjoint_left.mp (cx f5 f6 gv) bs (h▸c6)
  let tag:Fin k->ℕ×ℕ:=fun v=>
   (if v=c0 then 0 else if v∈arm w1 then 1 else if v∈arm w2 then 2 else 3,(P v).1.length)
  have f9:tag c0=(0,0):=by simp [tag,eO]
  have eY: ∀v∈arm w1,tag v=(1,(P v).1.length):=fun v hv=>by
   simp [tag,(f7 w1 b2 v hv).symm,hv]
  have es: ∀v∈arm w2,tag v=(2,(P v).1.length):=fun v hv=>by
   have fi:v∉arm w1:=fun h1=>disjoint_left.mp (cx w1 w2 f2) h1 hv
   simp [tag,(f7 w2 ax v hv).symm,fi,hv]
  have cb: ∀v∈arm w3,tag v=(3,(P v).1.length):=fun v hv=>by
   have fi:v∉arm w1:=fun h1=>disjoint_left.mp (cx w1 w3 f3) h1 hv
   have gu:v∉arm w2:=fun h2=>disjoint_left.mp (cx w2 w3 f4) h2 hv
   simp [tag,(f7 w3 ab v hv).symm,fi,gu]
  have fp:(arm w1).card=1:=by
   by_contra ga
   have gF:2≤(arm w1).card:=by omega
   obtain ⟨x1,cy,dv⟩:=ay w1 b2 1 (by omega) (by omega)
   obtain ⟨x2,fC,gk⟩:=ay w1 b2 2 (by omega) (by omega)
   obtain ⟨y1,c5,dx⟩:=ay w2 ax 1 (by omega) (by omega)
   obtain ⟨y2,da,eU⟩:=ay w2 ax 2 (by omega) (by omega)
   obtain ⟨z1,ca,dy⟩:=ay w3 ab 1 (by omega) (by omega)
   obtain ⟨z2,cr,eW⟩:=ay w3 ab 2 (by omega) (by omega)
   have eS:x1=w1:=bz w1 b2 1 x1 cy w1 (b1 w1 b2).1 dv (b1 w1 b2).2
   have eT:y1=w2:=bz w2 ax 1 y1 c5 w2 (b1 w2 ax).1 dx (b1 w2 ax).2
   have eV:z1=w3:=bz w3 ab 1 z1 ca w3 (b1 w3 ab).1 dy (b1 w3 ab).2
   have db:G.Adj c0 x1:=eS▸bn.mp b2
   have dd:G.Adj c0 y1:=eT▸bn.mp ax
   have dm:G.Adj c0 z1:=eV▸bn.mp ab
   have fu:G.Adj x1 x2:=br w1 b2 x1 cy x2 fC (by omega)
   have dr:G.Adj y1 y2:=br w2 ax y1 c5 y2 da (by omega)
   have du:G.Adj z1 z2:=br w3 ab z1 ca z2 cr (by omega)
   let f:Fin 7->Fin k:= ![c0,x1,x2,y1,y2,z1,z2]
   let w:Fin 7->ℕ:= ![3,2,1,2,1,2,1]
   let Es:List (Fin 7×Fin 7):=[(0,1),(1,0),(1,2),(2,1),(0,3),(3,0),(3,4),(4,3),(0,5),(5,0),(5,6),(6,5)]
   let a2:Fin 7->ℕ×ℕ:= ![(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2)]
   have eb: ∀i:Fin 7,tag (f i)=a2 i:=fun i=>by
    fin_cases i
    ·exact f9
    ·simp [f,a2,eY x1 cy,dv]
    ·simp [f,a2,eY x2 fC,gk]
    ·simp [f,a2,es y1 c5,dx]
    ·simp [f,a2,es y2 da,eU]
    ·simp [f,a2,cb z1 ca,dy]
    ·simp [f,a2,cb z2 cr,eW]
   have eM:Function.Injective f:=fun a b hab=>by
    have ht:a2 a=a2 b:=by rw [<-eb a,<-eb b,hab]
    exact (by decide:Function.Injective a2) ht
   exact affine_subgraph_contra α eZ f1 fc f w Es eM ⟨0,by decide⟩ (by decide) (by
    intro p hp
    simp only [Es,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    ·exact (a1 _ _).mp db
    ·exact (a1 _ _).mp db.symm
    ·exact (a1 _ _).mp fu
    ·exact (a1 _ _).mp fu.symm
    ·exact (a1 _ _).mp dd
    ·exact (a1 _ _).mp dd.symm
    ·exact (a1 _ _).mp dr
    ·exact (a1 _ _).mp dr.symm
    ·exact (a1 _ _).mp dm
    ·exact (a1 _ _).mp dm.symm
    ·exact (a1 _ _).mp du
    ·exact (a1 _ _).mp du.symm) (by decide)
  have gB:(arm w2).card≤2:=by
   by_contra g9
   push Not at g9
   obtain ⟨x1,cy,dv⟩:=ay w1 b2 1 (by omega) (by omega)
   obtain ⟨y1,c5,dx⟩:=ay w2 ax 1 (by omega) (by omega)
   obtain ⟨y2,da,eU⟩:=ay w2 ax 2 (by omega) (by omega)
   obtain ⟨y3,fD,gl⟩:=ay w2 ax 3 (by omega) (by omega)
   obtain ⟨z1,ca,dy⟩:=ay w3 ab 1 (by omega) (by omega)
   obtain ⟨z2,cr,eW⟩:=ay w3 ab 2 (by omega) (by omega)
   obtain ⟨z3,eG,ff⟩:=ay w3 ab 3 (by omega) (by omega)
   have eS:x1=w1:=bz w1 b2 1 x1 cy w1 (b1 w1 b2).1 dv (b1 w1 b2).2
   have eT:y1=w2:=bz w2 ax 1 y1 c5 w2 (b1 w2 ax).1 dx (b1 w2 ax).2
   have eV:z1=w3:=bz w3 ab 1 z1 ca w3 (b1 w3 ab).1 dy (b1 w3 ab).2
   have db:G.Adj c0 x1:=eS▸bn.mp b2
   have dd:G.Adj c0 y1:=eT▸bn.mp ax
   have dm:G.Adj c0 z1:=eV▸bn.mp ab
   have dr:G.Adj y1 y2:=br w2 ax y1 c5 y2 da (by omega)
   have fv:G.Adj y2 y3:=br w2 ax y2 da y3 fD (by omega)
   have du:G.Adj z1 z2:=br w3 ab z1 ca z2 cr (by omega)
   have eL:G.Adj z2 z3:=br w3 ab z2 cr z3 eG (by omega)
   let f:Fin 8->Fin k:= ![c0,x1,y1,y2,y3,z1,z2,z3]
   let w:Fin 8->ℕ:= ![4,2,3,2,1,3,2,1]
   let Es:List (Fin 8×Fin 8):=[(0,1),(1,0),(0,2),(2,0),(2,3),(3,2),(3,4),(4,3),(0,5),(5,0),(5,6),(6,5),(6,7),(7,6)]
   let a2:Fin 8->ℕ×ℕ:= ![(0,0),(1,1),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)]
   have eb: ∀i:Fin 8,tag (f i)=a2 i:=fun i=>by
    fin_cases i
    ·exact f9
    ·simp [f,a2,eY x1 cy,dv]
    ·simp [f,a2,es y1 c5,dx]
    ·simp [f,a2,es y2 da,eU]
    ·simp [f,a2,es y3 fD,gl]
    ·simp [f,a2,cb z1 ca,dy]
    ·simp [f,a2,cb z2 cr,eW]
    ·simp [f,a2,cb z3 eG,ff]
   have eM:Function.Injective f:=fun a b hab=>by
    have ht:a2 a=a2 b:=by rw [<-eb a,<-eb b,hab]
    exact (by decide:Function.Injective a2) ht
   exact affine_subgraph_contra α eZ f1 fc f w Es eM ⟨0,by decide⟩ (by decide) (by
    intro p hp
    simp only [Es,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    ·exact (a1 _ _).mp db
    ·exact (a1 _ _).mp db.symm
    ·exact (a1 _ _).mp dd
    ·exact (a1 _ _).mp dd.symm
    ·exact (a1 _ _).mp dr
    ·exact (a1 _ _).mp dr.symm
    ·exact (a1 _ _).mp fv
    ·exact (a1 _ _).mp fv.symm
    ·exact (a1 _ _).mp dm
    ·exact (a1 _ _).mp dm.symm
    ·exact (a1 _ _).mp du
    ·exact (a1 _ _).mp du.symm
    ·exact (a1 _ _).mp eL
    ·exact (a1 _ _).mp eL.symm) (by decide)
  have fJ:(arm w2).card=1:=by
   by_contra ga
   have fT:(arm w2).card=2:=by omega
   by_cases fR:k≤8
   ·apply g7
    exact ce α eZ f1 G a1 eK c0
     w1 w2 w3 f2 f3 f4 b2 ax ab
     (by omega) fR eO fp fT (show (arm w3).card=k-4 by omega)
     ay bz br b1 cx fl
   have gG:5≤(arm w3).card:=by omega
   obtain ⟨x1,cy,dv⟩:=ay w1 b2 1 (by omega) (by omega)
   obtain ⟨y1,c5,dx⟩:=ay w2 ax 1 (by omega) (by omega)
   obtain ⟨y2,da,eU⟩:=ay w2 ax 2 (by omega) (by omega)
   obtain ⟨z1,ca,dy⟩:=ay w3 ab 1 (by omega) (by omega)
   obtain ⟨z2,cr,eW⟩:=ay w3 ab 2 (by omega) (by omega)
   obtain ⟨z3,eG,ff⟩:=ay w3 ab 3 (by omega) (by omega)
   obtain ⟨z4,fj,gm⟩:=ay w3 ab 4 (by omega) (by omega)
   obtain ⟨z5,fE,gn⟩:=ay w3 ab 5 (by omega) (by omega)
   have eS:x1=w1:=bz w1 b2 1 x1 cy w1 (b1 w1 b2).1 dv (b1 w1 b2).2
   have eT:y1=w2:=bz w2 ax 1 y1 c5 w2 (b1 w2 ax).1 dx (b1 w2 ax).2
   have eV:z1=w3:=bz w3 ab 1 z1 ca w3 (b1 w3 ab).1 dy (b1 w3 ab).2
   have db:G.Adj c0 x1:=eS▸bn.mp b2
   have dd:G.Adj c0 y1:=eT▸bn.mp ax
   have dm:G.Adj c0 z1:=eV▸bn.mp ab
   have dr:G.Adj y1 y2:=br w2 ax y1 c5 y2 da (by omega)
   have du:G.Adj z1 z2:=br w3 ab z1 ca z2 cr (by omega)
   have eL:G.Adj z2 z3:=br w3 ab z2 cr z3 eG (by omega)
   have fw:G.Adj z3 z4:=br w3 ab z3 eG z4 fj (by omega)
   have fx:G.Adj z4 z5:=br w3 ab z4 fj z5 fE (by omega)
   let f:Fin 9->Fin k:= ![c0,x1,y1,y2,z1,z2,z3,z4,z5]
   let w:Fin 9->ℕ:= ![6,3,4,2,5,4,3,2,1]
   let Es:List (Fin 9×Fin 9):=[(0,1),(1,0),(0,2),(2,0),(2,3),(3,2),(0,4),(4,0),(4,5),(5,4),(5,6),(6,5),(6,7),(7,6),(7,8),(8,7)]
   let a2:Fin 9->ℕ×ℕ:= ![(0,0),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(3,4),(3,5)]
   have eb: ∀i:Fin 9,tag (f i)=a2 i:=fun i=>by
    fin_cases i
    ·exact f9
    ·simp [f,a2,eY x1 cy,dv]
    ·simp [f,a2,es y1 c5,dx]
    ·simp [f,a2,es y2 da,eU]
    ·simp [f,a2,cb z1 ca,dy]
    ·simp [f,a2,cb z2 cr,eW]
    ·simp [f,a2,cb z3 eG,ff]
    ·simp [f,a2,cb z4 fj,gm]
    ·simp [f,a2,cb z5 fE,gn]
   have eM:Function.Injective f:=fun a b hab=>by
    have ht:a2 a=a2 b:=by rw [<-eb a,<-eb b,hab]
    exact (by decide:Function.Injective a2) ht
   exact affine_subgraph_contra α eZ f1 fc f w Es eM ⟨0,by decide⟩ (by decide) (by
    intro p hp
    simp only [Es,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    ·exact (a1 _ _).mp db
    ·exact (a1 _ _).mp db.symm
    ·exact (a1 _ _).mp dd
    ·exact (a1 _ _).mp dd.symm
    ·exact (a1 _ _).mp dr
    ·exact (a1 _ _).mp dr.symm
    ·exact (a1 _ _).mp dm
    ·exact (a1 _ _).mp dm.symm
    ·exact (a1 _ _).mp du
    ·exact (a1 _ _).mp du.symm
    ·exact (a1 _ _).mp eL
    ·exact (a1 _ _).mp eL.symm
    ·exact (a1 _ _).mp fw
    ·exact (a1 _ _).mp fw.symm
    ·exact (a1 _ _).mp fx
    ·exact (a1 _ _).mp fx.symm) (by decide)
  have fO:(arm w3).card=k-3:=by omega
  exact ⟨w1,w2,w3,f2,f3,f4,eR,fp,fJ,fO,fq,bz,br,b1,fo,cx,fl⟩
private lemma c7 {k:ℕ} (hk:1≤k)
  (α:Fin k->EuclideanSpace ℝ (Fin 157))
  (eN: ∀i,inner ℝ (α i) (α i)=2)
  (eQ: ∀i j,i≠j->inner ℝ (α i) (α j)=0\/inner ℝ (α i) (α j)= -1)
  (fc:LinearIndependent ℝ α)
  (G:SimpleGraph (Fin k)) [DecidableRel G.Adj]
  (ep: ∀i j,G.Adj i j↔inner ℝ (α i) (α j)= -1)
  (dm:G.IsTree)
  (f1: ∀v:Fin k,(G.neighborFinset v).card≤3)
  (eW: ∀a b:Fin k,(G.neighborFinset a).card=3->(G.neighborFinset b).card=3->a=b)
  (fa: ¬IsExceptional α)
  (c0:Fin k) (eM:(G.neighborFinset c0).card=3):
  ∃(m:ℕ) (_:m≤k+1) (β:Fin k->Fin m->ℤ), ∀i j:Fin k,inner ℝ (α i) (α j)= ∑t:Fin m,(β i t:ℝ)*(β j t:ℝ):=by
  classical
  let P:(u:Fin k)->{p:G.Walk c0 u//p.IsPath}:=fun u=>
   ⟨(dm.existsUnique_path c0 u).choose,(dm.existsUnique_path c0 u).choose_spec.1⟩
  let arm:Fin k->Finset (Fin k):=fun u=>
   (univ.erase c0).filter (fun v=>(P v).1.getVert 1=u)
  have dd: ∀{u w:Fin k},w∈G.neighborFinset u↔G.Adj u w:=fun {u w}=>
   SimpleGraph.mem_neighborFinset G u w
  have f8: ∀{u v:Fin k} (p q:G.Walk u v),p.IsPath->q.IsPath->p=q:=
   fun p q hp hq=>(dm.existsUnique_path _ _).unique hp hq
  have eH:=tree_edge_dichotomy G dm
  obtain ⟨w1,w2,w3,c1,es,ew,dv,eI,eJ,f3,harm_bij,harm_uniq,harm_adj_step,hu_in_arm,hfirst_nb,harm_disj,harm_step⟩:=bZ hk α eN eQ fc G ep dm f1 eW fa c0 eM
  have fo:4≤k:=by
   have hc:=card_le_card (show G.neighborFinset c0⊆univ.erase c0 from fun v hv=>
    mem_erase.mpr ⟨(dd.mp hv).ne.symm,mem_univ _⟩)
   rw [eM,card_erase_of_mem (mem_univ c0),card_univ,Fintype.card_fin] at hc
   omega
  have ab:w1∈G.neighborFinset c0:=by rw [dv];simp
  have ax:w2∈G.neighborFinset c0:=by rw [dv];simp
  have bn:w3∈G.neighborFinset c0:=by rw [dv];simp
  have eb: ∀u∈G.neighborFinset c0, ∀v∈arm u,c0≠v:=fun _ _ _ hv h=>
   (mem_erase.mp (mem_filter.mp hv).1).1 h.symm
  have eK: ∀dx dy,dx≠dy-> ∀v1∈arm dx, ∀v2∈arm dy,v1≠v2:=
   fun dx dy eE v1 c6 v2 ca h=>disjoint_left.mp (harm_disj dx dy eE) c6 (h▸ca)
  have eY:arm w1={w1}:=by
   apply eq_of_subset_of_card_le
   ·intro v hv
    have hlen:(P v).1.length=1:=by
     have c3:(P v).1.length∈Finset.Icc 1 (arm w1).card:=by
      rw [<-harm_bij w1 ab];exact mem_image.mpr ⟨v,hv,rfl⟩
     rw [eI] at c3
     have:=Finset.mem_Icc.mp c3;omega
    exact mem_singleton.mpr (harm_uniq w1 ab 1 v hv w1 (hu_in_arm w1 ab).1 hlen (hu_in_arm w1 ab).2)
   ·rw [card_singleton,eI]
  have eZ:arm w2={w2}:=by
   apply eq_of_subset_of_card_le
   ·intro v hv
    have hlen:(P v).1.length=1:=by
     have c3:(P v).1.length∈Finset.Icc 1 (arm w2).card:=by
      rw [<-harm_bij w2 ax];exact mem_image.mpr ⟨v,hv,rfl⟩
     rw [eJ] at c3
     have:=Finset.mem_Icc.mp c3;omega
    exact mem_singleton.mpr (harm_uniq w2 ax 1 v hv w2 (hu_in_arm w2 ax).1 hlen (hu_in_arm w2 ax).2)
   ·rw [card_singleton,eJ]
  have eL: ∀v:Fin k,c0=v\/w1=v\/w2=v\/v∈arm w3:=by
   intro v
   by_cases du:v=c0
   ·exact Or.inl du.symm
   ·have c3:=hfirst_nb v du
    rw [dv] at c3
    simp only [mem_insert,mem_singleton] at c3
    rcases c3 with h1 | h2 | h3
    ·have c6:v∈arm w1:=mem_filter.mpr ⟨mem_erase.mpr ⟨du,mem_univ _⟩,h1⟩
     rw [eY,mem_singleton] at c6;exact Or.inr (Or.inl c6.symm)
    ·have ca:v∈arm w2:=mem_filter.mpr ⟨mem_erase.mpr ⟨du,mem_univ _⟩,h2⟩
     rw [eZ,mem_singleton] at ca;exact Or.inr (Or.inr (Or.inl ca.symm))
    ·exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨du,mem_univ _⟩,h3⟩)))
  let β:Fin k->Fin k->ℤ:=fun v t=>
   if v=w1 then (if t.val=0 then 1 else if t.val=1 then 1 else 0)
   else if v=w2 then (if t.val=0 then 1 else if t.val=1 then-1 else 0)
   else if v=c0 then (if t.val=0 then-1 else if t.val=2 then 1 else 0)
   else (if t.val=(P v).1.length+1 then-1 else if t.val=(P v).1.length+2 then 1 else 0)
  refine ⟨k,by omega,β, ?_⟩
  have ay: ∀(a1 a2 b1 b2:ℕ) (s1 s2 r1 r2:ℝ),a1<k->a2<k->a1≠a2->b1<k->b2<k->b1≠b2->
    ∑t:Fin k,((if t.val=a1 then s1 else if t.val=a2 then s2 else 0)*(if t.val=b1 then r1 else if t.val=b2 then r2 else 0))=(if a1=b1 then s1*r1 else 0)+(if a1=b2 then s1*r2 else 0)+
    (if a2=b1 then s2*r1 else 0)+(if a2=b2 then s2*r2 else 0):=by
   intro a1 a2 b1 b2 s1 s2 r1 r2 fj fk eO fp fq eP
   let eC:Fin k:=⟨a1,fj⟩
   let eD:Fin k:=⟨a2,fk⟩
   have eE:eC≠eD:=fun h=>eO (congrArg Fin.val h)
   rw [<-sum_subset (subset_univ ({eC,eD}:Finset (Fin k))) (fun t _ ht=>by
    simp only [mem_insert,mem_singleton,not_or] at ht
    have h1:t.val≠a1:=fun h=>ht.1 (Fin.ext h)
    have h2:t.val≠a2:=fun h=>ht.2 (Fin.ext h)
    simp [h1,h2])]
   rw [sum_insert (by simp [eE]),sum_singleton]
   simp only [eC,eD,if_true,if_neg eO.symm]
   by_cases ff:a1=b1<;>by_cases fh:a1=b2<;>
    by_cases fi:a2=b1<;>by_cases da:a2=b2<;>
    simp [ff,fh,fi,da,eP,eP.symm]
  have f2: ∀v t,(β v t:ℝ)=if v=w1 then (if t.val=0 then 1 else if t.val=1 then 1 else 0)
    else if v=w2 then (if t.val=0 then 1 else if t.val=1 then-1 else 0)
    else if v=c0 then (if t.val=0 then-1 else if t.val=2 then 1 else 0)
    else (if t.val=(P v).1.length+1 then-1 else if t.val=(P v).1.length+2 then 1 else 0):=by
   intro v t;simp only [β];split_ifs<;>norm_num
  have cr: ∀v∈arm w3,1≤(P v).1.length/\(P v).1.length≤k-3/\
    v≠c0/\v≠w1/\v≠w2:=by
   intro v hv
   have c3:(P v).1.length∈Finset.Icc 1 (k-3):=by
    rw [<-f3,<-harm_bij w3 bn];exact mem_image.mpr ⟨v,hv,rfl⟩
   obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp c3
   exact ⟨h1,h2,(eb w3 bn v hv).symm,(eK w1 w3 es w1 (hu_in_arm w1 ab).1 v hv).symm,(eK w2 w3 ew w2 (hu_in_arm w2 ax).1 v hv).symm⟩
  have cx:c0≠w1:=eb w1 ab w1 (hu_in_arm w1 ab).1
  have cy:c0≠w2:=eb w2 ax w2 (hu_in_arm w2 ax).1
  have f0: ∀u v:Fin k,inner ℝ (α u) (α v)=
    if u=v then 2 else if G.Adj u v then-1 else 0:=by
   intro u v
   by_cases eF:u=v
   ·subst eF;rw [if_pos rfl,eN]
   ·rw [if_neg eF]
    rcases eQ u v eF with h0 | h1
    ·have br: ¬G.Adj u v:=by simp only [ep,h0];norm_num
     rw [if_neg br,h0]
    ·rw [if_pos ((ep u v).mpr h1),h1]
  have eX: ∀v1∈arm w3, ∀v2∈arm w3,
    G.Adj v1 v2↔(P v1).1.length+1=(P v2).1.length\/(P v2).1.length+1=(P v1).1.length:=by
   intro v1 c6 v2 ca
   constructor
   ·intro c5
    rcases eH c0 v1 v2 c5 with ⟨_,h⟩ | ⟨_,h⟩
    ·exact Or.inl h.symm
    ·exact Or.inr h.symm
   ·rintro (h | h)
    ·exact harm_adj_step w3 bn v1 c6 v2 ca h.symm
    ·exact (harm_adj_step w3 bn v2 ca v1 c6 h.symm).symm
  have eG: ∀v∈arm w3,G.Adj c0 v↔(P v).1.length=1:=by
   intro v hv
   constructor
   ·intro c5
    have fl:(P v).1=SimpleGraph.Walk.cons c5 SimpleGraph.Walk.nil:=
     f8 _ _ (P v).2 (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [c5.ne]))
    rw [fl];rfl
   ·intro hlen
    have f9:v=w3:=harm_uniq w3 bn 1 v hv w3 (hu_in_arm w3 bn).1 hlen (hu_in_arm w3 bn).2
    exact f9▸dd.mp bn
  have db: ∀x y:Fin k,x∈G.neighborFinset c0->y∈G.neighborFinset c0->x≠y->
    ∀v1∈arm x, ∀v2∈arm y, ¬G.Adj v1 v2:=by
   intro x y hx hy eV v1 c6 v2 ca c5
   rcases eH c0 v1 v2 c5 with ⟨_,h⟩ | ⟨_,h⟩
   ·exact disjoint_left.mp (harm_disj x y eV) (harm_step x hx v1 c6 v2 c5 h) ca
   ·exact disjoint_left.mp (harm_disj y x eV.symm) (harm_step y hy v2 ca v1 c5.symm h) c6
  intro i j
  simp_rw [f2]
  rw [f0 i j]
  rcases eL i with rfl | rfl | rfl | cb<;>rcases eL j with rfl | rfl | rfl | cj
  ·simp only [cx,cy,ite_false,ite_true]
   rw [ay 0 2 0 2 (-1) 1 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   norm_num
  ·simp only [cx,cy,c1,ite_false,ite_true,dd.mp ab]
   rw [ay 0 2 0 1 (-1) 1 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   norm_num
  ·simp only [cx,cy,c1.symm,ite_false,ite_true,dd.mp ax]
   rw [ay 0 2 0 1 (-1) 1 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   norm_num
  ·obtain ⟨h1,h2,c2,bs,bz⟩:=cr j cj
   simp only [cx,cy,c2,c2.symm,bs,bz,ite_false,ite_true,eG j cj]
   rw [ay 0 2 ((P j).1.length+1) ((P j).1.length+2) (-1) 1 (-1) 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   have eR:0≠(P j).1.length+1:=by omega
   have eS:0≠(P j).1.length+2:=by omega
   have da:2≠(P j).1.length+2:=by omega
   by_cases dr:(P j).1.length=1
   ·rw [if_pos dr,if_neg eR,if_neg eS,if_pos (by omega),if_neg da];norm_num
   ·rw [if_neg dr,if_neg eR,if_neg eS,if_neg (by omega),if_neg da];norm_num
  ·simp only [cx,cx.symm,cy,c1,ite_false,ite_true,(dd.mp ab).symm]
   rw [ay 0 1 0 2 1 1 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   norm_num
  ·simp only [ite_true]
   rw [ay 0 1 0 1 1 1 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   norm_num
  ·have br: ¬G.Adj w1 w2:=db w1 w2 ab ax c1 w1 (hu_in_arm w1 ab).1
    w2 (hu_in_arm w2 ax).1
   simp only [c1,c1.symm,br,ite_false,ite_true]
   rw [ay 0 1 0 1 1 1 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   norm_num
  ·obtain ⟨h1,h2,c2,bs,bz⟩:=cr j cj
   have br: ¬G.Adj w1 j:=db w1 w3 ab bn es w1 (hu_in_arm w1 ab).1 j cj
   simp only [bs,bs.symm,bz,c2,br,ite_false,ite_true]
   rw [ay 0 1 ((P j).1.length+1) ((P j).1.length+2) 1 1 (-1) 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];norm_num
  ·simp only [cx,cy,cy.symm,c1.symm,ite_false,ite_true,(dd.mp ax).symm]
   rw [ay 0 1 0 2 1 (-1) (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   norm_num
  ·have br: ¬G.Adj w2 w1:=db w2 w1 ax ab c1.symm w2 (hu_in_arm w2 ax).1
    w1 (hu_in_arm w1 ab).1
   simp only [c1.symm,br,ite_false,ite_true]
   rw [ay 0 1 0 1 1 (-1) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   norm_num
  ·simp only [c1.symm,ite_false,ite_true]
   rw [ay 0 1 0 1 1 (-1) 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   norm_num
  ·obtain ⟨h1,h2,c2,bs,bz⟩:=cr j cj
   have br: ¬G.Adj w2 j:=db w2 w3 ax bn ew w2 (hu_in_arm w2 ax).1 j cj
   simp only [c1.symm,bs,bz,bz.symm,c2,br,ite_false,ite_true]
   rw [ay 0 1 ((P j).1.length+1) ((P j).1.length+2) 1 (-1) (-1) 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];norm_num
  ·obtain ⟨h1,h2,c2,bs,bz⟩:=cr i cb
   have c5:G.Adj i c0↔(P i).1.length=1:=by
    rw [G.adj_comm];exact eG i cb
   simp only [cx,cy,c2,bs,bz,ite_false,ite_true,c5]
   rw [ay ((P i).1.length+1) ((P i).1.length+2) 0 2 (-1) 1 (-1) 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   have eT:(P i).1.length+1≠0:=by omega
   have eU:(P i).1.length+2≠0:=by omega
   have da:(P i).1.length+2≠2:=by omega
   by_cases dr:(P i).1.length=1
   ·rw [if_pos dr,if_neg eT,if_pos (by omega),if_neg eU,if_neg da];norm_num
   ·rw [if_neg dr,if_neg eT,if_neg (by omega),if_neg eU,if_neg da];norm_num
  ·obtain ⟨h1,h2,c2,bs,bz⟩:=cr i cb
   have br: ¬G.Adj i w1:=db w3 w1 bn ab es.symm i cb w1 (hu_in_arm w1 ab).1
   simp only [bs,bz,c2,br,ite_false,ite_true]
   rw [ay ((P i).1.length+1) ((P i).1.length+2) 0 1 (-1) 1 1 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];norm_num
  ·obtain ⟨h1,h2,c2,bs,bz⟩:=cr i cb
   have br: ¬G.Adj i w2:=db w3 w2 bn ax ew.symm i cb w2 (hu_in_arm w2 ax).1
   simp only [c1.symm,bs,bz,c2,br,ite_false,ite_true]
   rw [ay ((P i).1.length+1) ((P i).1.length+2) 0 1 (-1) 1 1 (-1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];norm_num
  ·obtain ⟨ft,fu,fb,f4,f5⟩:=cr i cb
   obtain ⟨fv,fw,fe,f6,f7⟩:=cr j cj
   simp only [fb,f4,f5,fe,f6,f7,ite_false,eX i cb j cj]
   rw [ay ((P i).1.length+1) ((P i).1.length+2) ((P j).1.length+1) ((P j).1.length+2)
    (-1) 1 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
   by_cases hij:i=j
   ·subst hij
    rw [if_pos rfl,if_pos rfl,if_neg (by omega),if_neg (by omega),if_pos rfl];norm_num
   ·have fm:(P i).1.length≠(P j).1.length:=fun h=>
     hij (harm_uniq w3 bn _ i cb j cj h rfl)
    rw [if_neg hij]
    by_cases h1:(P i).1.length+1=(P j).1.length
    ·rw [if_pos (Or.inl h1),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),if_neg (by omega)];norm_num
    ·by_cases h2:(P j).1.length+1=(P i).1.length
     ·rw [if_pos (Or.inr h2),if_neg (by omega),if_pos (by omega),
       if_neg (by omega),if_neg (by omega)];norm_num
     ·rw [if_neg (by tauto),if_neg (by omega),if_neg (by omega),
       if_neg (by omega),if_neg (by omega)];norm_num
private lemma c4 {k:ℕ} (hk:2≤k)
  (α:Fin k->EuclideanSpace ℝ (Fin 157))
  (dx: ∀i,inner ℝ (α i) (α i)=2)
  (eF: ∀i j,i≠j->inner ℝ (α i) (α j)=0\/inner ℝ (α i) (α j)= -1)
  (G:SimpleGraph (Fin k)) [DecidableRel G.Adj]
  (cr: ∀i j,G.Adj i j↔inner ℝ (α i) (α j)= -1)
  (a2:G.IsTree)
  (dm: ∀v:Fin k,(G.neighborFinset v).card≤2):
  ∃(m:ℕ) (_:m≤k+1) (β:Fin k->Fin m->ℤ), ∀i j:Fin k,inner ℝ (α i) (α j)= ∑t:Fin m,(β i t:ℝ)*(β j t:ℝ):=by
  classical
  have ab: ∀{u w:Fin k},w∈G.neighborFinset u↔G.Adj u w:=fun {u w}=>
   SimpleGraph.mem_neighborFinset G u w
  have bn: ∀{u v:Fin k} (p q:G.Walk u v),p.IsPath->q.IsPath->p=q:=
   fun p q hp hq=>(a2.existsUnique_path _ _).unique hp hq
  have c6:=tree_edge_dichotomy G a2
  let z0:Fin k:=⟨0,by omega⟩
  let P0:(u:Fin k)->{p:G.Walk z0 u//p.IsPath}:=fun u=>
   ⟨(a2.existsUnique_path z0 u).choose,(a2.existsUnique_path z0 u).choose_spec.1⟩
  obtain ⟨r0, _,cj⟩:=exists_max_image (univ:Finset (Fin k)) (fun u=>(P0 u).1.length)
   ⟨z0,mem_univ _⟩
  have eP:(G.neighborFinset r0).card≤1:=by
   have dv:r0≠z0:=by
    intro h
    subst h
    let z1:Fin k:=⟨1,by omega⟩
    have eI:z0≠z1:=fun heq=>by have:=congrArg Fin.val heq;simp [z0,z1] at this
    have db: ∀{u v:Fin k} (w:G.Walk u v),u≠v->1≤w.length:=by
     intro u v w eN
     cases w with
     | nil=>exact absurd rfl eN
     | cons _ _=>simp
    have eb:1≤(P0 z1).1.length:=db (P0 z1).1 eI
    have eV:(P0 z0).1.length=0:=by
     have:(P0 z0).1=SimpleGraph.Walk.nil:=bn _ _ (P0 z0).2 SimpleGraph.Walk.IsPath.nil
     rw [this];rfl
    have:=cj z1 (mem_univ _)
    omega
   have eO:1≤(P0 r0).1.length:=by
    cases h1:(P0 r0).1 with
    | nil=>exact absurd rfl dv
    | cons _ _=>simp
   let par:=(P0 r0).1.getVert ((P0 r0).1.length-1)
   have b1:G.neighborFinset r0⊆{par}:=by
    intro w hw
    have a1:G.Adj r0 w:=ab.mp hw
    rcases c6 z0 r0 w a1 with ⟨_,eE⟩ | ⟨c5, _⟩
    ·exfalso
     change (P0 w).1.length=(P0 r0).1.length+1 at eE
     have:=cj w (mem_univ _);omega
    ·rw [mem_singleton]
     change (P0 r0).1=(P0 w).1.concat a1.symm at c5
     have du:(P0 w).1.length=(P0 r0).1.length-1:=by
      have:=congrArg SimpleGraph.Walk.length c5
      rw [SimpleGraph.Walk.length_concat] at this;omega
     simp only [par]
     conv_rhs=>rw [c5,SimpleGraph.Walk.concat_eq_append,SimpleGraph.Walk.getVert_append]
     simp [du]
   exact (card_le_card b1).trans (by simp)
  let P:(u:Fin k)->{p:G.Walk r0 u//p.IsPath}:=fun u=>
   ⟨(a2.existsUnique_path r0 u).choose,(a2.existsUnique_path r0 u).choose_spec.1⟩
  have eC:(P r0).1.length=0:=by
   have:(P r0).1=SimpleGraph.Walk.nil:=bn _ _ (P r0).2 SimpleGraph.Walk.IsPath.nil
   rw [this];rfl
  have ax: ∀v:Fin k,1≤(P v).1.length->
    ∃par:Fin k,G.Adj par v/\(P par).1.length+1=(P v).1.length:=by
   intro v hv
   let par:=(P v).1.getVert ((P v).1.length-1)
   have a1:G.Adj par v:=by
    have h:=(P v).1.adj_getVert_succ (show (P v).1.length-1<(P v).1.length by omega)
    rwa [show (P v).1.length-1+1=(P v).1.length by omega,SimpleGraph.Walk.getVert_length] at h
   have ay:par∈(P v).1.support:=SimpleGraph.Walk.getVert_mem_support _ _
   have ew:(P v).1.takeUntil par ay=(P par).1:=bn _ _ ((P v).2.takeUntil ay) (P par).2
   have dy:(P v).1.dropUntil par ay=SimpleGraph.Walk.cons a1 SimpleGraph.Walk.nil:=
    bn _ _ ((P v).2.dropUntil ay)
     (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [a1.ne]))
   have da:=congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (P v).1 ay)
   rw [SimpleGraph.Walk.length_append,ew,dy] at da
   exact ⟨par,a1,by simpa using da⟩
  have b2: ∀d:ℕ, ∀v1 v2:Fin k,(P v1).1.length=d->(P v2).1.length=d->v1=v2:=by
   intro d
   induction d with
   | zero=>
    intro v1 v2 h1 h2
    have e1:v1=r0:=by
     cases h:(P v1).1 with
     | nil=>rfl
     | cons _ _=>rw [h] at h1;simp at h1
    have e2:v2=r0:=by
     cases h:(P v2).1 with
     | nil=>rfl
     | cons _ _=>rw [h] at h2;simp at h2
    rw [e1,e2]
   | succ d ih=>
    intro v1 v2 h1 h2
    obtain ⟨p1,c1,eb⟩:=ax v1 (by omega)
    obtain ⟨p2,c2,eU⟩:=ax v2 (by omega)
    have eH:p1=p2:=ih p1 p2 (by omega) (by omega)
    subst eH
    by_contra cy
    cases d with
    | zero=>
     have eG:p1=r0:=ih p1 r0 (by omega) eC
     rw [eG] at c1 c2
     have b1:({v1,v2}:Finset (Fin k))⊆G.neighborFinset r0:=by
      intro x hx;simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      ·exact ab.mpr c1
      ·exact ab.mpr c2
     have eW:({v1,v2}:Finset (Fin k)).card=2:=by
      rw [card_insert_of_notMem (by simp [cy]),card_singleton]
     have:=card_le_card b1;omega
    | succ d'=>
     obtain ⟨q0,dr,eQ⟩:=ax p1 (by omega)
     have eL:q0≠v1:=fun h=>by subst h;omega
     have eM:q0≠v2:=fun h=>by subst h;omega
     have es:({q0,v1,v2}:Finset (Fin k))⊆G.neighborFinset p1:=by
      intro x hx;simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      ·exact ab.mpr dr.symm
      ·exact ab.mpr c1
      ·exact ab.mpr c2
     have eX:({q0,v1,v2}:Finset (Fin k)).card=3:=by
      rw [card_insert_of_notMem (by simp [eL,eM]),card_insert_of_notMem (by simp [cy]),card_singleton]
     have:=dm p1
     have:=card_le_card es;omega
  have cb: ∀v:Fin k,(P v).1.length<k:=by
   intro v
   have hinj:Function.Injective (fun u:Fin k=>(P u).1.length):=
    fun u1 u2 h=>b2 _ u1 u2 h rfl
   have dd:(univ.image (fun u:Fin k=>(P u).1.length)).card=k:=by
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
   have b1:Finset.range ((P v).1.length+1)⊆univ.image (fun u:Fin k=>(P u).1.length):=by
    intro d hd
    have eR:d≤(P v).1.length:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have ep: ∀t,t≤(P v).1.length->(P v).1.length-t∈univ.image (fun u:Fin k=>(P u).1.length):=by
     intro t
     induction t with
     | zero=>intro _;exact mem_image.mpr ⟨v,mem_univ _,by simp⟩
     | succ t ih=>
      intro ht
      rcases mem_image.mp (ih (by omega)) with ⟨w, _,hw⟩
      obtain ⟨par, _,cx⟩:=ax w (by omega)
      exact mem_image.mpr ⟨par,mem_univ _,by omega⟩
    have eJ:(P v).1.length-((P v).1.length-d)=d:=by omega
    exact eJ▸ep ((P v).1.length-d) (by omega)
   have hc:=card_le_card b1
   rw [Finset.card_range,dd] at hc
   omega
  have ca: ∀u v:Fin k,
    G.Adj u v↔(P u).1.length+1=(P v).1.length\/(P v).1.length+1=(P u).1.length:=by
   intro u v
   constructor
   ·intro a1
    rcases c6 r0 u v a1 with ⟨_,h⟩ | ⟨_,h⟩
    ·exact Or.inl h.symm
    ·exact Or.inr h.symm
   ·rintro (h | h)
    ·obtain ⟨par,a1,cx⟩:=ax v (by omega)
     have heq:par=u:=b2 _ par u (by omega) rfl
     exact heq▸a1
    ·obtain ⟨par,a1,cx⟩:=ax u (by omega)
     have heq:par=v:=b2 _ par v (by omega) rfl
     exact (heq▸a1).symm
  let β:Fin k->Fin (k+1)->ℤ:=fun v t=>
   if t.val=(P v).1.length then 1 else if t.val=(P v).1.length+1 then-1 else 0
  refine ⟨k+1,le_rfl,β, ?_⟩
  intro i j
  have eS:=cb i
  have eT:=cb j
  have eD: ∑t:Fin (k+1),(β i t:ℝ)*(β j t:ℝ)=(if (P i).1.length=(P j).1.length then (1:ℝ) else 0)+(if (P i).1.length=(P j).1.length+1 then-1 else 0)+(if (P i).1.length+1=(P j).1.length then-1 else 0)+
    (if (P i).1.length+1=(P j).1.length+1 then 1 else 0):=by
   let br:Fin (k+1):=⟨(P i).1.length,by omega⟩
   let bs:Fin (k+1):=⟨(P i).1.length+1,by omega⟩
   have eK:br≠bs:=fun h=>by have:=congrArg Fin.val h;simp [br,bs] at this
   rw [<-sum_subset (subset_univ ({br,bs}:Finset (Fin (k+1)))) (fun t _ ht=>by
    simp only [mem_insert,mem_singleton,not_or] at ht
    have h1:t.val≠(P i).1.length:=fun h=>ht.1 (Fin.ext h)
    have h2:t.val≠(P i).1.length+1:=fun h=>ht.2 (Fin.ext h)
    simp [β,h1,h2])]
   rw [sum_insert (by simp [eK]),sum_singleton]
   simp only [β,br,bs,if_true,if_neg (show (P i).1.length+1≠(P i).1.length by omega)]
   by_cases h1:(P i).1.length=(P j).1.length<;>
    by_cases h2:(P i).1.length=(P j).1.length+1<;>
    by_cases h3:(P i).1.length+1=(P j).1.length<;>
    simp [h1,h2,h3]
  rw [eD]
  by_cases hij:i=j
  ·subst hij
   have h2:(P i).1.length≠(P i).1.length+1:=by omega
   have h3:(P i).1.length+1≠(P i).1.length:=by omega
   rw [dx i,if_pos rfl,if_neg h2,if_neg h3,if_pos rfl];norm_num
  ·have c3:(P i).1.length≠(P j).1.length:=fun h=>hij (b2 _ i j h rfl)
   have c0:(P i).1.length+1≠(P j).1.length+1:=by omega
   rcases eF i j hij with h0 | h1
   ·have bz: ¬G.Adj i j:=by simp only [cr,h0];norm_num
    rw [ca] at bz
    push Not at bz
    rw [h0,if_neg c3,if_neg bz.2.symm,if_neg bz.1,if_neg c0];norm_num
   ·have ha:G.Adj i j:=(cr i j).mpr h1
    rw [ca] at ha
    rw [h1]
    rcases ha with ha | ha
    ·have:(P i).1.length≠(P j).1.length+1:=by omega
     rw [if_neg c3,if_neg this,if_pos ha,if_neg c0];norm_num
    ·have:(P i).1.length+1≠(P j).1.length:=by omega
     rw [if_neg c3,if_pos ha.symm,if_neg this,if_neg c0];norm_num
lemma c8 {k:ℕ} (hk:1≤k)
  (α:Fin k->EuclideanSpace ℝ (Fin 157))
  (a1: ∀i,inner ℝ (α i) (α i)=2)
  (ax: ∀i j,i≠j->inner ℝ (α i) (α j)=0\/inner ℝ (α i) (α j)= -1)
  (bn:LinearIndependent ℝ α)
  (c1: ∀A B:Finset (Fin k),A∪B=univ->Disjoint A B->(∀i∈A, ∀j∈B,inner ℝ (α i) (α j)=0)->A.Nonempty->B.Nonempty->False):
  (∃(m:ℕ) (_:m≤k+1) (β:Fin k->Fin m->ℤ), ∀i j:Fin k,inner ℝ (α i) (α j)= ∑t:Fin m,(β i t:ℝ)*(β j t:ℝ))\/
  (6≤k/\k≤8/\ ∃e:Equiv.Perm (Fin k), ∀i j:Fin k,inner ℝ (α (e i)) (α (e j))=(ar i.val j.val:ℝ)):=by
 classical
 by_cases b2:IsExceptional α
 ·exact Or.inr b2
 left
 by_cases c2:k=1
 ·subst k
  refine ⟨2,by decide,fun _ _=>1, ?_⟩
  intro i j
  rw [Subsingleton.elim j i,a1]
  norm_num [Fin.sum_univ_two]
 let G:SimpleGraph (Fin k):=
  {Adj:=fun i j=>inner ℝ (α i) (α j)= -1
   symm:=⟨fun i j h=>by rw [real_inner_comm];exact h⟩
   loopless:=⟨fun i h=>by rw [a1 i] at h;norm_num at h⟩}
 have a2: ∀i j,G.Adj i j↔inner ℝ (α i) (α j)= -1:=fun _ _=>Iff.rfl
 obtain ⟨b1,ay,br⟩:=bY hk α a1 ax bn c1 G a2
 by_cases ab: ∃c0:Fin k,(G.neighborFinset c0).card=3
 ·obtain ⟨c0,bz⟩:=ab
  exact c7 hk α a1 ax bn G a2 b1 ay br b2 c0 bz
 ·push Not at ab
  have bs: ∀v:Fin k,(G.neighborFinset v).card≤2:=fun v=>by
   have:=ay v;have:=ab v;omega
  exact c4 (by omega) α a1 ax G a2 b1 bs
end TreeClassification
end o
namespace o
open Finset Seed136Frame
open scoped BigOperators
lemma cc
  (R:Finset (Fin 157)) (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (bn: ∀r∈R,inner ℝ (u r) (u r)=2)
  (fP: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0\/inner ℝ (u r) (u s)=1)
  (fB: ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->(∀a∈A, ∀b∈B,inner ℝ (u a) (u b)=0)->A.Nonempty->B.Nonempty->False):
  ∃(α:Fin (Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157)))))->EuclideanSpace ℝ (Fin 157)),(∀i,α i∈Submodule.span ℝ (u '' (R:Set (Fin 157))))/\(∀i,α i∈AddSubgroup.closure (u '' (R:Set (Fin 157))))/\(∀i,inner ℝ (α i) (α i)=2)/\(∀i j,i≠j->inner ℝ (α i) (α j)=0\/inner ℝ (α i) (α j)= -1)/\LinearIndependent ℝ α/\(∀r∈R, ∃c:Fin (Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157)))))->ℤ,u r= ∑i,(c i:ℝ)•α i)/\(∀A B:Finset (Fin (Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157)))))),A∪B=univ->Disjoint A B->(∀i∈A, ∀j∈B,inner ℝ (α i) (α j)=0)->A.Nonempty->B.Nonempty->False):=by
 classical
 let W:Submodule ℝ (EuclideanSpace ℝ (Fin 157)):=Submodule.span ℝ (u '' (R:Set (Fin 157)))
 let k:=Module.finrank ℝ W
 let Λ:AddSubgroup (EuclideanSpace ℝ (Fin 157)):=AddSubgroup.closure (u '' (R:Set (Fin 157)))
 have ep: ∀v∈Λ,v∈W:=by
  intro v hv
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
  ·rintro _ ⟨r,hr,rfl⟩;exact Submodule.subset_span ⟨r,hr,rfl⟩
  ·exact W.zero_mem
  ·intro x y _ _ hx hy;exact W.add_mem hx hy
  ·intro x _ hx;exact W.neg_mem hx
 have f3: ∀r∈R, ∀s∈R, ∃z:ℤ,inner ℝ (u r) (u s)=(z:ℝ):=by
  intro r hr s hs
  by_cases eY:r=s
  ·subst eY;exact ⟨2,by rw [bn r hr];norm_num⟩
  ·rcases fP r hr s hs eY with h | h
   ·exact ⟨0,by simp [h]⟩
   ·exact ⟨1,by simp [h]⟩
 have br: ∀v∈Λ, ∀s∈R, ∃z:ℤ,inner ℝ v (u s)=(z:ℝ):=by
  intro v hv s hs
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
  ·rintro _ ⟨r,hr,rfl⟩;exact f3 r hr s hs
  ·exact ⟨0,by simp⟩
  ·rintro x y _ _ ⟨zx,ay⟩ ⟨zy,c5⟩
   exact ⟨zx+zy,by rw [inner_add_left,ay,c5];push_cast;ring⟩
  ·rintro x _ ⟨zx,ay⟩
   exact ⟨-zx,by rw [inner_neg_left,ay];push_cast;ring⟩
 have eN: ∀v∈Λ, ∀w∈Λ, ∃z:ℤ,inner ℝ v w=(z:ℝ):=by
  intro v hv w hw
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hw
  ·rintro _ ⟨s,hs,rfl⟩;exact br v hv s hs
  ·exact ⟨0,by simp⟩
  ·rintro x y _ _ ⟨zx,ay⟩ ⟨zy,c5⟩
   exact ⟨zx+zy,by rw [inner_add_right,ay,c5];push_cast;ring⟩
  ·rintro x _ ⟨zx,ay⟩
   exact ⟨-zx,by rw [inner_neg_right,ay];push_cast;ring⟩
 have eJ: ∀v∈Λ, ∃z:ℤ,inner ℝ v v=(2*z:ℝ):=by
  intro v hv
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
  ·rintro _ ⟨r,hr,rfl⟩;exact ⟨1,by rw [bn r hr];norm_num⟩
  ·exact ⟨0,by simp⟩
  ·rintro x y hx hy ⟨zx,ay⟩ ⟨zy,c5⟩
   obtain ⟨gd,fW⟩:=eN x hx y hy
   refine ⟨zx+zy+gd, ?_⟩
   have b1:inner ℝ y x=inner ℝ x y:=real_inner_comm x y
   rw [inner_add_left,inner_add_right,inner_add_right,ay,c5,b1,fW]
   push_cast;ring
  ·rintro x _ ⟨zx,ay⟩
   exact ⟨zx,by rw [inner_neg_left,inner_neg_right,neg_neg,ay]⟩
 let c0:Set (EuclideanSpace ℝ (Fin 157)):={v | v∈Λ/\inner ℝ v v=2}
 have fi:c0.Finite:=by
  let Box:={r//r∈R}->{z:ℤ//z∈Finset.Icc (-2:ℤ) 2}
  let f:c0->Box:=fun v r=>
   let z:=(br v.1 v.2.1 r.1 r.2).choose
   ⟨z,by
    have hz:inner ℝ v.1 (u r.1)=(z:ℝ):=(br v.1 v.2.1 r.1 r.2).choose_spec
    have g0:=abs_real_inner_le_norm v.1 (u r.1)
    have g9:inner ℝ v.1 (u r.1)^2≤ inner ℝ v.1 v.1*inner ℝ (u r.1) (u r.1):=by
     have h1: ‖v.1‖ ^2=inner ℝ v.1 v.1:=(real_inner_self_eq_norm_sq v.1).symm
     have h2: ‖u r.1‖ ^2=inner ℝ (u r.1) (u r.1):=(real_inner_self_eq_norm_sq (u r.1)).symm
     have h3:(|inner ℝ v.1 (u r.1)|)^2≤(‖v.1‖ * ‖u r.1‖)^2:=pow_le_pow_left₀ (abs_nonneg _) g0 2
     rw [sq_abs,mul_pow,h1,h2] at h3
     exact h3
    rw [v.2.2,bn r.1 r.2,hz] at g9
    have gs:z^2≤4:=by exact_mod_cast (show (z:ℝ)^2≤4 by linarith)
    rw [Finset.mem_Icc]
    constructor<;>nlinarith⟩
  have fC:Function.Injective f:=by
   intro v1 v2 h
   apply Subtype.ext
   have fp:v1.1-v2.1∈W:=W.sub_mem (ep v1.1 v1.2.1) (ep v2.1 v2.2.1)
   have fD: ∀r∈R,inner ℝ (v1.1-v2.1) (u r)=0:=by
    intro r hr
    have g1:=congrArg Subtype.val (congrFun h ⟨r,hr⟩)
    have h1:=(br v1.1 v1.2.1 r hr).choose_spec
    have h2:=(br v2.1 v2.2.1 r hr).choose_spec
    rw [inner_sub_left,h1,h2]
    exact sub_eq_zero.mpr (congrArg (Int.cast:ℤ->ℝ) g1)
   have bs: ∀w∈W,inner ℝ (v1.1-v2.1) w=0:=by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    ·rintro _ ⟨r,hr,rfl⟩;exact fD r hr
    ·simp
    ·intro x y _ _ hx hy;rw [inner_add_right,hx,hy,add_zero]
    ·intro c x _ hx;rw [inner_smul_right,hx,mul_zero]
   exact sub_eq_zero.mp (inner_self_eq_zero.mp (bs (v1.1-v2.1) fp))
  have:Finite c0:=Finite.of_injective f fC
  exact Set.toFinite c0
 let Φ:Finset (EuclideanSpace ℝ (Fin 157)):=fi.toFinset
 have ab: ∀v,v∈Φ↔v∈Λ/\inner ℝ v v=2:=fun v=>by
  simp [Φ,c0]
 have c2: ∀v∈Φ,v∈W:=fun v hv=>ep v ((ab v).mp hv).1
 have fX: ∀v∈Φ,v≠0:=fun v hv h0=>by
  have h2:=((ab v).mp hv).2
  rw [h0,inner_zero_left] at h2;norm_num at h2
 obtain ⟨h, _hhW,eP⟩:=exists_generic_functional W Φ c2 fX
 let a2:Finset (EuclideanSpace ℝ (Fin 157)):=Φ.filter (fun v=>0< inner ℝ h v)
 let Δ:Finset (EuclideanSpace ℝ (Fin 157)):=
  a2.filter (fun v=> ∀a∈a2, ∀b∈a2,a+b≠v)
 have a1:Δ⊆a2:=filter_subset _ _
 have ax:a2⊆Φ:=filter_subset _ _
 have eI: ∀n:ℕ, ∀v∈a2,
   (a2.filter (fun w=>inner ℝ h w< inner ℝ h v)).card≤n->
   v∈AddSubmonoid.closure (Δ:Set (EuclideanSpace ℝ (Fin 157))):=by
  intro n
  induction n with
  | zero=>
   intro v hv gg
   by_cases b2:v∈Δ
   ·exact AddSubmonoid.subset_closure b2
   ·simp only [Δ,mem_filter,hv,true_and,not_forall,not_not] at b2
    obtain ⟨a,ha,b,hb,hab⟩:=b2
    have fm:0< inner ℝ h b:=(mem_filter.mp hb).2
    have dr:inner ℝ h a< inner ℝ h v:=by rw [<-hab,inner_add_right];linarith
    have fl:a∈a2.filter (fun w=>inner ℝ h w< inner ℝ h v):=mem_filter.mpr ⟨ha,dr⟩
    have ca:0<(a2.filter (fun w=>inner ℝ h w< inner ℝ h v)).card:=card_pos.mpr ⟨a,fl⟩
    omega
  | succ n ih=>
   intro v hv gh
   by_cases b2:v∈Δ
   ·exact AddSubmonoid.subset_closure b2
   ·simp only [Δ,mem_filter,hv,true_and,not_forall,not_not] at b2
    obtain ⟨a,ha,b,hb,hab⟩:=b2
    have gf:0< inner ℝ h a:=(mem_filter.mp ha).2
    have fm:0< inner ℝ h b:=(mem_filter.mp hb).2
    have dr:inner ℝ h a< inner ℝ h v:=by rw [<-hab,inner_add_right];linarith
    have fA:inner ℝ h b< inner ℝ h v:=by rw [<-hab,inner_add_right];linarith
    have eL: ∀x∈a2,inner ℝ h x< inner ℝ h v->
      (a2.filter (fun w=>inner ℝ h w< inner ℝ h x)).card≤n:=by
     intro x hx eZ
     have ga:a2.filter (fun w=>inner ℝ h w< inner ℝ h x)⊂
       a2.filter (fun w=>inner ℝ h w< inner ℝ h v):=by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw=>mem_filter.mpr ⟨(mem_filter.mp hw).1,lt_trans (mem_filter.mp hw).2 eZ⟩,
       fun heq=> ?_⟩
      have eQ:x∈a2.filter (fun w=>inner ℝ h w< inner ℝ h v):=mem_filter.mpr ⟨hx,eZ⟩
      rw [<-heq] at eQ
      exact lt_irrefl _ (mem_filter.mp eQ).2
     have eW:=card_lt_card ga
     omega
    rw [<-hab]
    exact AddSubmonoid.add_mem _ (ih a ha (eL a ha dr)) (ih b hb (eL b hb fA))
 have eF: ∀r∈R,u r∈AddSubgroup.closure (Δ:Set (EuclideanSpace ℝ (Fin 157))):=by
  intro r hr
  have dv:u r∈Φ:=(ab _).mpr ⟨AddSubgroup.subset_closure ⟨r,hr,rfl⟩,bn r hr⟩
  have c3:inner ℝ h (u r)≠0:=eP (u r) dv
  rcases lt_or_gt_of_ne c3 with eS | ca
  ·have fq: -u r∈Φ:=(ab _).mpr
    ⟨Λ.neg_mem ((ab _).mp dv).1,by rw [inner_neg_left,inner_neg_right,neg_neg,bn r hr]⟩
   have f4: -u r∈a2:=mem_filter.mpr ⟨fq,by rw [inner_neg_right];linarith⟩
   have ew:=eI a2.card (-u r) f4 (card_le_card (filter_subset _ _))
   have fK: -u r∈AddSubgroup.closure (Δ:Set (EuclideanSpace ℝ (Fin 157))):=
    AddSubmonoid.closure_le.mpr (fun x hx=>AddSubgroup.subset_closure hx) ew
   simpa using (AddSubgroup.closure (Δ:Set (EuclideanSpace ℝ (Fin 157)))).neg_mem fK
  ·have fv:u r∈a2:=mem_filter.mpr ⟨dv,ca⟩
   have ew:=eI a2.card (u r) fv (card_le_card (filter_subset _ _))
   exact AddSubmonoid.closure_le.mpr (fun x hx=>AddSubgroup.subset_closure hx) ew
 have eG: ∀x∈Δ, ∀y∈Δ,x≠y->inner ℝ x y=0\/inner ℝ x y= -1:=by
  intro x hx y hy da
  have eT:=ax (a1 hx)
  have eU:=ax (a1 hy)
  have dy:=((ab x).mp eT).1
  have eb:=((ab y).mp eU).1
  have cr:=((ab x).mp eT).2
  have db:=((ab y).mp eU).2
  obtain ⟨z,hz⟩:=eN x dy y eb
  have f6:0< inner ℝ (x-y) (x-y):=lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr (sub_ne_zero.mpr da)))
  have fc:x+y≠0:=by
   intro h0
   have gj:0< inner ℝ h x:=(mem_filter.mp (a1 hx)).2
   have gk:0< inner ℝ h y:=(mem_filter.mp (a1 hy)).2
   have fE:inner ℝ h (x+y)=0:=by rw [h0,inner_zero_right]
   rw [inner_add_right] at fE
   linarith
  have f2:0< inner ℝ (x+y) (x+y):=lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr fc))
  have b1:inner ℝ y x=inner ℝ x y:=real_inner_comm x y
  rw [inner_sub_left,inner_sub_right,inner_sub_right,cr,db,b1,hz] at f6
  rw [inner_add_left,inner_add_right,inner_add_right,cr,db,b1,hz] at f2
  have f7:z= -1\/z=0\/z=1:=by
   have eW:(z:ℝ)<2:=by linarith
   have cj:(-2:ℝ)<(z:ℝ):=by linarith
   have gr:z<2:=by exact_mod_cast eW
   have gq: -2<z:=by exact_mod_cast cj
   omega
  rcases f7 with rfl | rfl | rfl
  ·exact Or.inr (by simpa using hz)
  ·exact Or.inl (by simpa using hz)
  ·exfalso
   have eK:x-y∈Φ:=(ab _).mpr ⟨Λ.sub_mem dy eb,by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,cr,db,b1,hz]
    norm_num⟩
   have c3:=eP (x-y) eK
   rcases lt_or_gt_of_ne c3 with eS | ca
   ·have fF:y-x∈Φ:=(ab _).mpr ⟨Λ.sub_mem eb dy,by
     rw [inner_sub_left,inner_sub_right,inner_sub_right,cr,db,b1,hz]
     norm_num⟩
    have ff:y-x∈a2:=mem_filter.mpr ⟨fF,by
     rw [inner_sub_right] at eS⊢;linarith⟩
    exact (mem_filter.mp hy).2 (y-x) ff x (a1 hx) (sub_add_cancel y x)
   ·have fe:x-y∈a2:=mem_filter.mpr ⟨eK,ca⟩
    exact (mem_filter.mp hx).2 (x-y) fe y (a1 hy) (sub_add_cancel x y)
 have eM:LinearIndependent ℝ (Subtype.val:{v//v∈Δ}->EuclideanSpace ℝ (Fin 157)):=by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p:EuclideanSpace ℝ (Fin 157):= ∑x:{v//v∈Δ},max (c x) 0•x.1
  let q:EuclideanSpace ℝ (Fin 157):= ∑x:{v//v∈Δ},max (-c x) 0•x.1
  have hpq:p=q:=by
   apply sub_eq_zero.mp
   simp only [p,q,<-sum_sub_distrib,<-sub_smul]
   have bz: ∀x:{v//v∈Δ},(max (c x) 0-max (-c x) 0)•x.1=c x•x.1:=by
    intro x
    rcases le_or_gt (c x) 0 with hle | cj
    ·rw [max_eq_right hle,max_eq_left (by linarith)];congr 1;ring
    ·rw [max_eq_left (le_of_lt cj),max_eq_right (by linarith)];congr 1;ring
   simp_rw [bz]
   exact hc
  have ft:inner ℝ p p≤0:=by
   rw [show inner ℝ p p=inner ℝ p q by rw [hpq]]
   simp only [p,q]
   rw [sum_inner]
   apply sum_nonpos;intro x _
   rw [inner_sum]
   apply sum_nonpos;intro y _
   rw [inner_smul_left,inner_smul_right,conj_trivial]
   by_cases da:x=y
   ·subst da
    have fu:max (c x) 0*(max (-c x) 0*inner ℝ x.1 x.1)=0:=by
     rcases le_or_gt (c x) 0 with hle | cj
     ·rw [max_eq_right hle,zero_mul]
     ·rw [max_eq_right (show-c x≤0 by linarith),zero_mul,mul_zero]
    rw [fu]
   ·have c3:x.1≠y.1:=fun h1=>da (Subtype.ext h1)
    have hle:inner ℝ x.1 y.1≤0:=by
     rcases eG x.1 x.2 y.1 y.2 c3 with h0 | h1<;>linarith
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
     (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) hle)
  have eX:p=0:=inner_self_eq_zero.mp (le_antisymm ft real_inner_self_nonneg)
  have g8:q=0:=hpq▸eX
  have fJ: ∀x:{v//v∈Δ},max (c x) 0=0:=by
   have g2: ∑x:{v//v∈Δ},max (c x) 0*inner ℝ h x.1=0:=by
    have h0:inner ℝ h p=0:=by rw [eX,inner_zero_right]
    simp only [p,inner_sum,inner_smul_right] at h0
    exact h0
   have eC: ∀x∈(univ:Finset {v//v∈Δ}),0≤ max (c x) 0*inner ℝ h x.1:=
    fun x _=>mul_nonneg (le_max_right _ _) (le_of_lt (mem_filter.mp (a1 x.2)).2)
   intro x
   have eE:=(sum_eq_zero_iff_of_nonneg eC).mp g2 x (mem_univ x)
   exact (mul_eq_zero.mp eE).resolve_right (ne_of_gt (mem_filter.mp (a1 x.2)).2)
  have fI: ∀x:{v//v∈Δ},max (-c x) 0=0:=by
   have g3: ∑x:{v//v∈Δ},max (-c x) 0*inner ℝ h x.1=0:=by
    have h0:inner ℝ h q=0:=by rw [g8,inner_zero_right]
    simp only [q,inner_sum,inner_smul_right] at h0
    exact h0
   have eC: ∀x∈(univ:Finset {v//v∈Δ}),0≤ max (-c x) 0*inner ℝ h x.1:=
    fun x _=>mul_nonneg (le_max_right _ _) (le_of_lt (mem_filter.mp (a1 x.2)).2)
   intro x
   have eE:=(sum_eq_zero_iff_of_nonneg eC).mp g3 x (mem_univ x)
   exact (mul_eq_zero.mp eE).resolve_right (ne_of_gt (mem_filter.mp (a1 x.2)).2)
  intro x
  have h1:c x≤0:=max_eq_right_iff.mp (fJ x)
  have h2: -c x≤0:=max_eq_right_iff.mp (fI x)
  linarith
 have f9:Submodule.span ℝ (Δ:Set (EuclideanSpace ℝ (Fin 157)))=W:=by
  apply le_antisymm
  ·exact Submodule.span_le.mpr fun v hv=>c2 v (ax (a1 hv))
  ·refine Submodule.span_le.mpr ?_
   rintro _ ⟨r,hr,rfl⟩
   refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ (eF r hr)
   ·intro x hx;exact Submodule.subset_span hx
   ·exact Submodule.zero_mem _
   ·intro x y _ _ hx hy;exact Submodule.add_mem _ hx hy
   ·intro x _ hx;exact Submodule.neg_mem _ hx
 have f8:Δ.card=k:=by
  have h1:=finrank_span_eq_card eM
  have fw:Set.range (Subtype.val:{v//v∈Δ}->EuclideanSpace ℝ (Fin 157))=(Δ:Set (EuclideanSpace ℝ (Fin 157))):=Subtype.range_coe
  rw [fw,f9,Fintype.card_coe] at h1
  exact h1.symm
 let e:Fin k≃{v//v∈Δ}:=(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,f8])).symm
 let α:Fin k->EuclideanSpace ℝ (Fin 157):=fun i=>(e i).1
 have eO:LinearIndependent ℝ α:=eM.comp e e.injective
 have du: ∀r∈R, ∃c:Fin k->ℤ,u r= ∑i:Fin k,(c i:ℝ)•α i:=by
  intro r hr
  have fS: ∀v∈AddSubgroup.closure (Δ:Set (EuclideanSpace ℝ (Fin 157))),
    ∃c:Fin k->ℤ,v= ∑i:Fin k,(c i:ℝ)•α i:=by
   intro v hv
   refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
   ·intro x hx
    refine ⟨fun i=>if i=e.symm ⟨x,hx⟩ then 1 else 0, ?_⟩
    simp only [α]
    have bz: ∀i:Fin k,((if i=e.symm ⟨x,hx⟩ then (1:ℤ) else 0:ℤ):ℝ)•(e i).1=
      if i=e.symm ⟨x,hx⟩ then (e i).1 else 0:=fun i=>by split_ifs<;>simp
    simp_rw [bz,sum_ite_eq',mem_univ,if_true,Equiv.apply_symm_apply]
   ·exact ⟨fun _=>0,by simp⟩
   ·rintro x y _ _ ⟨cx,rfl⟩ ⟨cy,rfl⟩
    refine ⟨fun i=>cx i+cy i, ?_⟩
    simp only [Int.cast_add,add_smul,sum_add_distrib]
   ·rintro x _ ⟨cx,rfl⟩
    refine ⟨fun i=> -cx i, ?_⟩
    simp only [Int.cast_neg,neg_smul,sum_neg_distrib]
  exact fS (u r) (eF r hr)
 refine ⟨α,fun i=>c2 (e i).1 (ax (a1 (e i).2)),
  fun i=>((ab (e i).1).mp (ax (a1 (e i).2))).1,
  fun i=>((ab (e i).1).mp (ax (a1 (e i).2))).2,
  fun i j hij=>eG (e i).1 (e i).2 (e j).1 (e j).2 (fun h=>hij (e.injective (Subtype.ext h))),eO,du, ?_⟩
 intro A B es eR c6 fG fH
 have f5: ∀r∈R,(∀j∈B,inner ℝ (u r) (α j)=0)\/(∀i∈A,inner ℝ (u r) (α i)=0):=by
  intro r hr
  obtain ⟨c,hc⟩:=du r hr
  let vA:EuclideanSpace ℝ (Fin 157):= ∑i∈A,(c i:ℝ)•α i
  let vB:EuclideanSpace ℝ (Fin 157):= ∑j∈B,(c j:ℝ)•α j
  have eD:u r=vA+vB:=by
   rw [hc,<-sum_union eR,es]
  have fT:inner ℝ vA vB=0:=by
   simp only [vA,vB]
   rw [sum_inner]
   apply sum_eq_zero;intro i hi
   rw [inner_sum]
   apply sum_eq_zero;intro j hj
   rw [inner_smul_left,inner_smul_right,c6 i hi j hj];simp
  have fx:vA∈Λ:=Λ.sum_mem fun i _=>by
   have fM:α i∈Λ:=((ab _).mp (ax (a1 (e i).2))).1
   rw [Int.cast_smul_eq_zsmul ℝ (c i) (α i)]
   exact Λ.zsmul_mem fM (c i)
  have fy:vB∈Λ:=Λ.sum_mem fun j _=>by
   have fN:α j∈Λ:=((ab _).mp (ax (a1 (e j).2))).1
   rw [Int.cast_smul_eq_zsmul ℝ (c j) (α j)]
   exact Λ.zsmul_mem fN (c j)
  obtain ⟨zA,f0⟩:=eJ vA fx
  obtain ⟨zB,f1⟩:=eJ vB fy
  have gn:inner ℝ vA vA+inner ℝ vB vB=2:=by
   have h2:=bn r hr
   have b1:inner ℝ vB vA=inner ℝ vA vB:=real_inner_comm vA vB
   rw [eD,inner_add_left,inner_add_right,inner_add_right,b1,fT] at h2
   linarith
  have gl:0≤zA:=by
   have:(0:ℝ)≤(2*zA:ℝ):=f0▸real_inner_self_nonneg
   have:(0:ℝ)≤(zA:ℝ):=by linarith
   exact_mod_cast this
  have gm:0≤zB:=by
   have:(0:ℝ)≤(2*zB:ℝ):=f1▸real_inner_self_nonneg
   have:(0:ℝ)≤(zB:ℝ):=by linarith
   exact_mod_cast this
  have gp:zA+zB=1:=by
   have:(2*(zA+zB):ℝ)=2:=by linarith
   have:((zA+zB:ℤ):ℝ)=1:=by push_cast;linarith
   exact_mod_cast this
  have h0:zA=0\/zB=0:=by omega
  rcases h0 with fY | fZ
  ·right
   have dx:vA=0:=inner_self_eq_zero.mp (by rw [f0,fY];norm_num)
   intro i hi
   rw [eD,dx,zero_add]
   simp only [vB,sum_inner,inner_smul_left,conj_trivial]
   exact sum_eq_zero fun j hj=>by rw [real_inner_comm,c6 i hi j hj,mul_zero]
  ·left
   have fU:vB=0:=inner_self_eq_zero.mp (by rw [f1,fZ];norm_num)
   intro j hj
   rw [eD,fU,add_zero]
   simp only [vA,sum_inner,inner_smul_left,conj_trivial]
   exact sum_eq_zero fun i hi=>by rw [c6 i hi j hj,mul_zero]
 let RA:=R.filter (fun r=> ∀j∈B,inner ℝ (u r) (α j)=0)
 let RB:=R.filter (fun r=> ¬ ∀j∈B,inner ℝ (u r) (α j)=0)
 have dm:RA∪RB=R:=by ext x;simp only [RA,RB,mem_union,mem_filter];tauto
 have fa:Disjoint RA RB:=disjoint_left.mpr fun x h1 h2=>(mem_filter.mp h2).2 (mem_filter.mp h1).2
 have eH: ∀b∈RB, ∀i∈A,inner ℝ (u b) (α i)=0:=fun b hb=>
  (f5 b (mem_filter.mp hb).1).resolve_left (mem_filter.mp hb).2
 have fb: ∀a∈RA, ∀b∈RB,inner ℝ (u a) (u b)=0:=by
  intro a ha b hb
  obtain ⟨cb,eV⟩:=du b (mem_filter.mp hb).1
  rw [eV,inner_sum]
  have bz: ∀i:Fin k,inner ℝ (u a) ((cb i:ℝ)•α i)=0:=by
   intro i
   rw [inner_smul_right]
   have fL:i∈A∪B:=es.symm▸mem_univ i
   rcases mem_union.mp fL with g5 | g6
   ·have fh: ∀x∈A,inner ℝ (u b) (α x)=0:=eH b hb
    have dx:(∑x∈A,(cb x:ℝ)•α x)=0:=by
     apply (inner_self_eq_zero (𝕜:=ℝ)).mp
     have h1:inner ℝ (u b) (∑x∈A,(cb x:ℝ)•α x)=0:=by
      rw [inner_sum]
      exact sum_eq_zero fun x hx=>by rw [inner_smul_right,fh x hx,mul_zero]
     have h2:inner ℝ (∑y∈B,(cb y:ℝ)•α y) (∑x∈A,(cb x:ℝ)•α x)=0:=by
      rw [sum_inner];apply sum_eq_zero;intro y hy
      rw [inner_sum];apply sum_eq_zero;intro x hx
      rw [inner_smul_left,inner_smul_right,real_inner_comm,c6 x hx y hy];simp
     have gb:u b=(∑x∈A,(cb x:ℝ)•α x)+ ∑y∈B,(cb y:ℝ)•α y:=by
      rw [eV,<-sum_union eR,es]
     rw [gb,inner_add_left,h2,add_zero] at h1
     exact h1
    have fo:(cb i:ℝ)=0:=by
     have fO:=(Fintype.linearIndependent_iff.mp eO)
      (fun x=>if x∈A then (cb x:ℝ) else 0) (by
       have: ∑x:Fin k,(if x∈A then (cb x:ℝ) else 0)•α x= ∑x∈A,(cb x:ℝ)•α x:=by
        simp_rw [ite_smul,zero_smul,<-sum_filter,filter_mem_eq_inter,univ_inter]
        rfl
       rw [this,dx])
     simpa [g5] using fO i
    rw [fo,zero_mul]
   ·rw [(mem_filter.mp ha).2 i g6,mul_zero]
  exact sum_eq_zero fun i _=>bz i
 have fj:RA.Nonempty:=by
  by_contra c1
  rw [not_nonempty_iff_eq_empty] at c1
  obtain ⟨i0,g4⟩:=fG
  have dd: ∀r∈R,inner ℝ (u r) (α i0)=0:=fun r hr=>by
   have fR:r∈RB:=by
    have:=dm▸hr
    rcases mem_union.mp this with h | h
    ·rw [c1] at h;exact absurd h (notMem_empty _)
    ·exact h
   exact eH r fR i0 g4
  have bs: ∀w∈W,inner ℝ w (α i0)=0:=by
   intro w hw
   refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
   ·rintro _ ⟨r,hr,rfl⟩;exact dd r hr
   ·simp
   ·intro x y _ _ hx hy;rw [inner_add_left,hx,hy,add_zero]
   ·intro c x _ hx;rw [inner_smul_left,hx,mul_zero]
  have h0:inner ℝ (α i0) (α i0)=0:=bs (α i0) (c2 (e i0).1 (ax (a1 (e i0).2)))
  have h2:inner ℝ (α i0) (α i0)=2:=((ab (e i0).1).mp (ax (a1 (e i0).2))).2
  linarith
 have fk:RB.Nonempty:=by
  by_contra c1
  rw [not_nonempty_iff_eq_empty] at c1
  obtain ⟨j0,g7⟩:=fH
  have dd: ∀r∈R,inner ℝ (u r) (α j0)=0:=fun r hr=>by
   have fQ:r∈RA:=by
    have:=dm▸hr
    rcases mem_union.mp this with h | h
    ·exact h
    ·rw [c1] at h;exact absurd h (notMem_empty _)
   exact (mem_filter.mp fQ).2 j0 g7
  have bs: ∀w∈W,inner ℝ w (α j0)=0:=by
   intro w hw
   refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
   ·rintro _ ⟨r,hr,rfl⟩;exact dd r hr
   ·simp
   ·intro x y _ _ hx hy;rw [inner_add_left,hx,hy,add_zero]
   ·intro c x _ hx;rw [inner_smul_left,hx,mul_zero]
  have h0:inner ℝ (α j0) (α j0)=0:=bs (α j0) (c2 (e j0).1 (ax (a1 (e j0).2)))
  have h2:inner ℝ (α j0) (α j0)=2:=((ab (e j0).1).mp (ax (a1 (e j0).2))).2
  linarith
 exact fB RA RB dm fa fb fj fk
end o
namespace o
open Finset
open scoped Classical
lemma cv
  (u:Fin 157->EuclideanSpace ℝ (Fin 157)) (v:EuclideanSpace ℝ (Fin 157)) (R:Finset (Fin 157))
  (ab:R.Nonempty)
  (hd: ∀r∈R,inner ℝ (u r) (u r)=2)
  (a1: ∀r∈R,8≤(R.filter fun s=>inner ℝ (u r) (u s)=1).card)
  (hint: ∀x, ∀r∈R, ∃k:ℤ,inner ℝ (u x) (u r)=k)
  (hv: ∀r∈R,inner ℝ v (u r)=2)
  (b2:inner ℝ v v=22)
  (hs: ∑x,u x=(13:ℝ)•v)
  (ht: ∀y∈Submodule.span ℝ (u '' (R:Set (Fin 157))), ∑x,inner ℝ y (u x)*inner ℝ y (u x)=12*inner ℝ y y+inner ℝ y v*inner ℝ y v)
  (a2: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0\/inner ℝ (u r) (u s)=1)
  (ay: ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->(∀a∈A, ∀b∈B,inner ℝ (u a) (u b)=0)->A.Nonempty->B.Nonempty->False)
  (ax: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0->(R.filter (fun t=>inner ℝ (u r) (u t)=1/\inner ℝ (u s) (u t)=1)).card≤4):
  ∃(m:ℕ) (_:m≤Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))+1)
   (a b:{r//r∈R}->Fin m),(∀r,a r≠b r)/\(∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})/\(∀i:Fin m, ∃r,i=a r\/i=b r)/\
   (∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):=by
 obtain ⟨α,ma,br,diag,off,li,gen,conn⟩:=cc R u hd a2 ay
 let W:=Submodule.span ℝ (u '' (R:Set (Fin 157)))
 let k:=Module.finrank ℝ W
 have pos:1≤k:=by
  by_contra! bad
  have:IsEmpty (Fin k):=⟨fun i=>(Nat.not_lt_zero i.val) (by simpa [show k=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad)] using i.isLt)⟩
  obtain ⟨r,hr⟩:=ab
  obtain ⟨c,hc⟩:=gen r hr
  have z:u r=0:=hc.trans (Finset.sum_of_isEmpty _)
  simpa [z] using hd r hr
 rcases c8 pos α diag off li conn with ⟨m,hm,β,bn⟩|⟨lo,hi,e,hc⟩
 ·obtain ⟨d,b1,t⟩:=cf R u hd a2 a1 ax α gen β bn
  exact ⟨d,b1.trans hm,t⟩
 ·have span:Submodule.span ℝ (Set.range (α∘e))=W:=by
   rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]
   apply le_antisymm
   ·apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ma i
   ·apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨c,hc'⟩:=gen r hr
    rw [hc']
    exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact (cL u v R ab hd a1 hint hv b2 hs ht (α∘e)
   (li.comp e e.injective) (fun i=>br (e i)) span (by omega) hc).elim
end o
namespace o
open Finset
open scoped Classical
theorem dF
  (S:Finset (Finset (Fin 157))) (c5:S.card=135)
  (cb: ∀b∈S,b.card=13)
  (ca: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (c2: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (bs: ∀x,u x∈V)
  (b1: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (a1: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (bn: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (db:inner ℝ v0 v0=22)
  (hsum: ∑x,u x=(13:ℝ)•v0)
  (ay: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (R:Finset (Fin 157)) (br:R.Nonempty)
  (roots: ∀r∈R,(S.filter (r∈ ·)).card=11)
  (closed: ∀r∈R, ∀s:Fin 157,(S.filter (s∈ ·)).card=11->inner ℝ (u r) (u s)=1->s∈R)
  (a2: ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->(∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0)->A.Nonempty->B.Nonempty->False): ∃(m:ℕ) (_:m≤Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))+1) (a b:{r//r∈R}->Fin m) (G:SimpleGraph (Fin m)),(∀r,a r≠b r)/\(∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})/\(∀i, ∃r,i=a r\/i=b r)/\(∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))/\(∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))/\G.Connected:=by
  classical
  have ab: ∀r∈R,inner ℝ (u r) (u r)=2:=fun r hr=>by
   rw [b1 r,roots r hr];norm_num
  have c1: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0\/inner ℝ (u r) (u s)=1:=by
   intro r _ s _ cx
   rw [a1 r s cx];split_ifs
   ·exact Or.inr rfl
   ·exact Or.inl rfl
  have hle:Submodule.span ℝ (u '' (R:Set (Fin 157)))≤V:=
   Submodule.span_le.mpr (by rintro _ ⟨x, _,rfl⟩;exact bs x)
  have hint: ∀x, ∀r∈R, ∃k:ℤ,inner ℝ (u x) (u r)=k:=by
   intro x r hr
   by_cases e:x=r
   ·subst x;exact ⟨2,by simpa using ab r hr⟩
   rw [a1 _ _ e]
   split
   ·exact ⟨1,by norm_num⟩
   ·exact ⟨0,by norm_num⟩
  have hv: ∀r∈R,inner ℝ v0 (u r)=2:=fun r hr=>by
   rw [bn,roots r hr];norm_num
  have deg: ∀r∈R,8≤(R.filter fun s=>inner ℝ (u r) (u s)=1).card:=by
   intro r hr
   refine (aS S c5 cb ca c2 (roots r hr)).trans (card_le_card ?_)
   intro s hs
   obtain ⟨cj,cy,cr⟩:=(mem_filter.mp hs).2
   have h1:inner ℝ (u r) (u s)=1:=by rw [a1 r s cy.symm,if_pos cr]
   exact mem_filter.mpr ⟨closed r hr s cj h1,h1⟩
  have bz: ∀r∈R, ∀s∈R,r≠s->inner ℝ (u r) (u s)=0->
    (R.filter (fun t=>inner ℝ (u r) (u t)=1/\inner ℝ (u s) (u t)=1)).card≤4:=by
   intro r hr s hs _ h0
   refine le_trans (card_le_card ?_) (bh S V u v0 bs b1 a1 bn
    ay r s (roots r hr) (roots s hs) h0)
   intro t ht
   obtain ⟨mt,da⟩:=mem_filter.mp ht
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,roots t mt⟩,da⟩
  obtain ⟨m0,c3,a,b,hab,c6,ax,b2⟩:=
   cv u v0 R br ab deg hint hv db hsum
    (fun y hy=>ay y (hle hy) y (hle hy)) c1 a2 bz
  let G:SimpleGraph (Fin m0):=
   {Adj:=fun x y=> ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x)
    symm:=⟨fun x y ⟨r,h⟩=>⟨r,h.symm⟩⟩
    loopless:=⟨fun x ⟨r,h⟩=>by rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩<;>exact hab r (h1.trans h2.symm)⟩}
  have hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x):=
   fun _ _=>Iff.rfl
  have c0:G.Connected:=bi R br u a2 a b ax b2 G hG
  exact ⟨m0,c3,a,b,G,hab,c6,ax,b2,hG,c0⟩
end o
namespace o
open Finset
def af {m:ℕ} (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m):({r//r∈R}->ℝ)→ₗ[ℝ] (Fin m->ℝ) where
 toFun c i:= ∑r,if i=a r\/i=b r then c r else 0
 map_add':=by
  intro c d
  ext i
  simp only [Pi.add_apply,<-sum_add_distrib]
  apply sum_congr rfl
  intro r _
  split<;>simp
 map_smul':=by
  intro t c
  ext i
  simp [mul_sum,mul_ite]
lemma dO {m:ℕ}
  (R:Finset (Fin 157)) (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (a b:{r//r∈R}->Fin m)
  (a1: ∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):
  Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))=Module.finrank ℝ (LinearMap.range (af R a b)):=by
 let T:({r//r∈R}->ℝ)→ₗ[ℝ] EuclideanSpace ℝ (Fin 157):=
  {toFun:=fun c=> ∑r,c r•u r.val
   map_add':=by intros;simp [add_smul,sum_add_distrib]
   map_smul':=by intros;simp [smul_sum,mul_smul]}
 have span:Submodule.span ℝ (u '' (R:Set (Fin 157)))=LinearMap.range T:=by
  apply le_antisymm
  ·apply Submodule.span_le.mpr
   rintro _ ⟨x,hx,rfl⟩
   let r:{r//r∈R}:=⟨x,hx⟩
   refine ⟨fun i=>if i=r then 1 else 0, ?_⟩
   simp [T,ite_smul,r]
  ·rintro _ ⟨c,rfl⟩
   exact Submodule.sum_mem _ fun r _=>
    Submodule.smul_mem _ (c r) (Submodule.subset_span ⟨r.val,r.property,rfl⟩)
 have ker:LinearMap.ker T=LinearMap.ker (af R a b):=by
  ext c
  have h:inner ℝ (T c) (T c)=(af R a b c)⬝ᵥ (af R a b c):=an R u a b a1 c c
  rw [LinearMap.mem_ker,LinearMap.mem_ker,<-inner_self_eq_zero (𝕜:=ℝ),h,dotProduct_self_eq_zero]
 rw [span]
 have dim:=T.finrank_range_add_finrank_ker
 rw [ker] at dim
 exact Nat.add_right_cancel (dim.trans (af R a b).finrank_range_add_finrank_ker.symm)
end o
namespace o
open Finset
lemma bD {m0:ℕ}
  (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m0) (_hab: ∀r,a r≠b r)
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x))
  {x y:Fin m0} (w:G.Walk x y):
  ∃c:{r//r∈R}->ℤ, ∀t:Fin m0,af R a b (fun r=>(c r:ℝ)) t=
    (if t=x then (1:ℝ) else 0)-((-1:ℝ)^w.length)*(if t=y then (1:ℝ) else 0):=by
 induction w with
 | nil=>
  refine ⟨fun _=>0,fun t=> ?_⟩
  simp [af]
 | @cons u v z hadj w' ih=>
  obtain ⟨r0,a1⟩:=(hG u v).mp hadj
  obtain ⟨c,hc⟩:=ih
  let d:{r//r∈R}->ℤ:=fun r=>if r=r0 then 1 else 0
  refine ⟨d-c,fun t=> ?_⟩
  have step:af R a b (fun r=>(d r:ℝ)) t=
    (if t=u then (1:ℝ) else 0)+(if t=v then (1:ℝ) else 0):=by
   change (∑r,if t=a r\/t=b r then (d r:ℝ) else 0)= _
   rw [sum_eq_single r0]
   ·have adj:(t=a r0\/t=b r0)↔(t=u\/t=v):=by
     rcases a1 with ⟨h,k⟩ | ⟨h,k⟩<;>simp [h,k,or_comm]
    simp only [adj,d,if_true,Int.cast_one]
    by_cases hu:t=u
    ·simp [hu,hadj.ne]
    ·simp [hu]
   ·intro r _ h
    simp [d,h]
   ·simp
  have cast:(fun r=>((d-c) r:ℝ))=(fun r=>(d r:ℝ))-fun r=>(c r:ℝ):=by
   ext r
   simp
  rw [cast,map_sub,Pi.sub_apply,step,hc,SimpleGraph.Walk.length_cons,pow_succ]
  ring
end o
namespace o
open Matrix
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma dD (M:Matrix ι ι ℝ)
  (h: ∀i j,M i j=(if i=j then 1 else 0)+1):
  M.det=(Fintype.card ι:ℝ)+1:=by
 have he:M=1+replicateCol Unit (fun _:ι=>(1:ℝ))*
   replicateRow Unit (fun _:ι=>(1:ℝ)):=by
  ext i j
  simp [h,Matrix.one_apply,Matrix.mul_apply]
 rw [he,det_one_add_replicateCol_mul_replicateRow]
 simp [dotProduct,add_comm]
lemma dE (M:Matrix (ι⊕Unit) (ι⊕Unit) ℝ)
  (h: ∀i j,M (.inl i) (.inl j)=(if i=j then 1 else 0)+1)
  (hr: ∀i,M (.inl i) (.inr ())= -2)
  (hc: ∀i,M (.inr ()) (.inl i)= -2)
  (hd:M (.inr ()) (.inr ())=4):M.det=4:=by
 let A:Matrix ι ι ℝ:=M.submatrix Sum.inl Sum.inl
 let B:Matrix ι Unit ℝ:=Matrix.of fun _ _=> -2
 let C:Matrix Unit ι ℝ:=Matrix.of fun _ _=> -2
 let D:Matrix Unit Unit ℝ:=Matrix.of fun _ _=>4
 let F:Matrix Unit Unit ℝ:=Matrix.of fun _ _=>1/4
 have he:M=fromBlocks A B C D:=by
  ext (i|i) (j|j)<;>simp [A,B,C,D,hr,hc,hd]
 let:Invertible D:={
  invOf:=F
  invOf_mul_self:=by ext i j;norm_num [D,F,Matrix.mul_apply,Matrix.one_apply]
  mul_invOf_self:=by ext i j;norm_num [D,F,Matrix.mul_apply,Matrix.one_apply]}
 have hs:A-B*⅟D*C=1:=by
  change A-B*F*C=1
  ext i j
  norm_num [A,B,C,F,Matrix.mul_apply,Matrix.one_apply,h]
 rw [he,det_fromBlocks₂₂,hs,det_one,mul_one,det_unique]
 rfl
end o
namespace o
open Finset
end o
namespace o
open Finset
open scoped BigOperators
end o
namespace o
open Finset
variable {m0:ℕ} (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m0)
  (hab: ∀r,a r≠b r) (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x))
  (hG_conn:G.Connected)
include hab hG hG_conn
lemma bf (w0:Fin m0) (a1:G.Walk w0 w0) (b1:Odd a1.length):LinearMap.range (af R a b)= ⊤ :=by
 classical
 have ab: ∀i:Fin m0, ∃c:{r//r∈R}->ℝ,
   ∀t:Fin m0,(∑r:{r//r∈R},if t=a r\/t=b r then c r else 0)=if t=i then (1:ℝ) else 0:=by
  obtain ⟨c0,b2⟩:=aC R a b hab G hG a1
  have ax:(-1:ℝ)^a1.length= -1:=b1.neg_one_pow
  intro i
  obtain ⟨wi⟩:=hG_conn i w0
  obtain ⟨ci,bn⟩:=aC R a b hab G hG wi
  let s:ℝ:=(-1:ℝ)^wi.length
  refine ⟨fun r=>ci r+(s/2)*c0 r,fun t=> ?_⟩
  have br: ∀r:{r//r∈R},(if t=a r\/t=b r then ci r+s/2*c0 r else 0)=
    (if t=a r\/t=b r then ci r else 0)+(s/2)*(if t=a r\/t=b r then c0 r else 0):=fun r=>by split_ifs<;>ring
  simp_rw [br,sum_add_distrib,<-mul_sum,bn t,b2 t,ax]
  simp only [s]
  ring
 choose a2 ay using ab
 apply LinearMap.range_eq_top.mpr
 intro y
 refine ⟨∑i,y i•a2 i, ?_⟩
 rw [map_sum]
 ext t
 have h (i):af R a b (a2 i) t=if t=i then 1 else 0:=ay i t
 simp [Finset.sum_apply,h,mul_ite]
lemma bO (A:Finset (Fin m0)) (p:Fin m0) (hp:p∈A)
  (walk: ∀(x:Fin m0) (w:G.Walk x p),(-1:ℝ)^w.length=if x∈A then (1:ℝ) else-1):
  ∀z,z∈LinearMap.range (af R a b)↔
   ∑i,z i*(if i∈A then (1:ℝ) else-1)=0:=by
 intro z
 constructor
 ·rintro ⟨c,rfl⟩
  let s (i:Fin m0):ℝ:=if i∈A then 1 else-1
  change ∑i,(∑r,if i=a r\/i=b r then c r else 0)*s i=0
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  have adj:=(hG (a r) (b r)).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨w⟩:=hG_conn (b r) p
  have sign:s (a r)= -s (b r):=by
   unfold s
   rw [<-walk _ (SimpleGraph.Walk.cons adj w),<-walk _ w,SimpleGraph.Walk.length_cons,pow_succ]
   ring
  have split (i:Fin m0):(if i=a r\/i=b r then c r else 0)*s i=
    (if i=a r then c r*s i else 0)+(if i=b r then c r*s i else 0):=by
   by_cases h:i=a r
   ·subst i;simp [hab r]
   ·simp [h,ite_mul]
  simp_rw [split,sum_add_distrib]
  simp [sign]
 ·intro h
  obtain ⟨c,hc⟩:=aY R a b hab G hG hG_conn A p hp walk z h
  exact ⟨c,funext hc⟩
theorem bV (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (a1: ∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):
  let k:=Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))
  (k=m0/\ ∃p:Fin m0, ∃w:G.Walk p p,Odd w.length)\/
  (k+1=m0/\ ∃p:Fin m0, ∃A B:Finset (Fin m0),p∈A/\A∪B=univ/\Disjoint A B/\(∀x y,G.Adj x y->(x∈A/\y∈B)\/(x∈B/\y∈A))/\(∀(x:Fin m0) (w:G.Walk x p),(-1:ℝ)^w.length=if x∈A then (1:ℝ) else-1)):=by
 dsimp only
 rw [dO R u a b a1]
 by_cases odd: ∃p:Fin m0, ∃w:G.Walk p p,Odd w.length
 ·refine Or.inl ⟨?_,odd⟩
  obtain ⟨p,w,hw⟩:=odd
  rw [bf R a b hab G hG hG_conn p w hw]
  simp
 push Not at odd
 obtain ⟨p⟩:=hG_conn.nonempty
 obtain ⟨A,B,hp,hu,hd,he,hw⟩:=aX G hG_conn p odd
 refine Or.inr ⟨?_,p,A,B,hp,hu,hd,he,hw⟩
 let f:(Fin m0->ℝ)→ₗ[ℝ] ℝ:=
  {toFun:=fun z=> ∑i,z i*(if i∈A then (1:ℝ) else-1)
   map_add':=by intros;simp only [Pi.add_apply,add_mul,sum_add_distrib]
   map_smul':=by intros;simp [mul_sum]}
 have surj:LinearMap.range f= ⊤ :=by
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨fun i=>if i=p then y else 0, ?_⟩
  change ∑i,(if i=p then y else 0)*(if i∈A then (1:ℝ) else-1)=y
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,hp,mul_one]
 have ker:LinearMap.range (af R a b)=LinearMap.ker f:=by
  ext z
  exact bO R a b hab G hG hG_conn A p hp hw z
 rw [ker,add_comm]
 have eq:=f.finrank_range_add_finrank_ker
 rw [surj] at eq
 simpa using eq
end o
namespace o
open Finset
variable {m:ℕ} (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m)
  (hab: ∀r,a r≠b r) (G:SimpleGraph (Fin m))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x))
  (conn:G.Connected)
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (gram: ∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
def ae (c: ↥R->ℤ):= ∑r: ↥R,(c r:ℝ)•u r.val
def aA (c: ↥R->ℤ):=af R a b (fun r=>(c r:ℝ))
include gram in
lemma aW (c d: ↥R->ℤ):inner ℝ (ae R u c) (ae R u d)= ∑i,aA R a b c i*aA R a b d i:=an R u a b gram _ _
include hab hG conn gram in
lemma bu (p:Fin m): ∃c:{i:Fin m//i≠p}-> ↥R->ℤ,(∀i j,inner ℝ (ae R u (c i)) (ae R u (c j))=(if i=j then 1 else 0)+1)/\ ∀i,aA R a b (c i) p= -1:=by
 classical
 let I:={i:Fin m//i≠p}
 let w (i:I):G.Walk i.val p:=(conn i.val p).some
 let s (i:I):=(-1:ℝ)^(w i).length
 have sq (i:I):s i*s i=1:=by
  unfold s
  rw [<-mul_pow];norm_num
 choose d hd using fun i:I=>bD R a b hab G hG (w i)
 let c (i:I) (r: ↥R):=(-1:ℤ)^(w i).length*d i r
 have h (i:I) (t:Fin m):aA R a b (c i) t=
   (if t=i.val then s i else 0)-(if t=p then 1 else 0):=by
  have eq:(fun r=>(c i r:ℝ))=s i•(fun r=>(d i r:ℝ)):=by
   ext r;simp [c,s]
  unfold aA
  rw [eq,map_smul,Pi.smul_apply,smul_eq_mul,hd i t]
  change s i*(_-s i* _)= _
  rw [mul_sub,<-mul_assoc,sq]
  simp [mul_ite]
 have a1 (i:I):aA R a b (c i) p= -1:=by
  simp [h,Ne.symm i.property]
 refine ⟨c,?_,a1⟩
 intro i j
 rw [aW R a b u gram]
 simp_rw [fun t=>h i t,sub_mul,ite_mul,zero_mul]
 rw [sum_sub_distrib]
 simp only [sum_ite_eq',mem_univ,if_true,a1,one_mul]
 rw [h j i.val,if_neg i.property]
 by_cases e:i=j
 ·subst j;simp [sq]
 ·simp [e,show i.val≠j.val from fun q=>e (Subtype.ext q)]
end o
namespace o
open Finset
variable {m:ℕ} (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m)
  (hab: ∀r,a r≠b r) (G:SimpleGraph (Fin m))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x))
  (conn:G.Connected)
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (gram: ∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
noncomputable def aB {ι:Type} (c:ι-> ↥R->ℤ):Matrix ι ι ℝ:=Matrix.of fun i j=>inner ℝ (ae R u (c i)) (ae R u (c j))
lemma bP {ι:Type} [Fintype ι] [DecidableEq ι] {k:ℕ}
  (card:Fintype.card ι=k) (c:ι-> ↥R->ℤ):
  ∃d:Fin k-> ↥R->ℤ,(aB R u d).det=(aB R u c).det:=by
 let e:=(Fintype.equivFinOfCardEq card).symm
 exact ⟨c∘e,Matrix.det_submatrix_equiv_self e (aB R u c)⟩
include hab hG conn gram in
theorem cA:
  let k:=Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))
  ∃d:Fin k-> ↥R->ℤ,(k=m/\(aB R u d).det=4)\/(k+1=m/\(aB R u d).det=(m:ℝ)):=by
 classical
 let k:=Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))
 have size (p:Fin m):Fintype.card {i:Fin m//i≠p}+1=m:=by
  have eq:=Fintype.card_subtype_compl (fun i:Fin m=>i=p)
  change Fintype.card {i:Fin m//i≠p}= _ at eq
  rw [eq]
  simp
  have:=p.isLt
  omega
 rcases bV R a b hab G hG conn u gram with ⟨hk,p,w,ho⟩ | ⟨hk,p,_⟩
 ·let I:={i:Fin m//i≠p}
  obtain ⟨c,hc,ep⟩:=bu R a b hab G hG conn u gram p
  obtain ⟨v,hv⟩:=bD R a b hab G hG w
  have a1 (t):aA R a b v t=if t=p then 2 else 0:=by
   unfold aA
   rw [hv,ho.neg_one_pow]
   split<;>norm_num
  let d:I⊕Unit-> ↥R->ℤ:=Sum.elim c (fun _=>v)
  have card:Fintype.card (I⊕Unit)=k:=by
   rw [Fintype.card_sum,Fintype.card_unit,size p]
   exact hk.symm
  obtain ⟨d',hd⟩:=bP R u card d
  refine ⟨d',.inl ⟨hk,hd.trans (dE _ (fun i j=>hc i j) ?_ ?_ ?_)⟩⟩
  ·intro i
   change inner ℝ (ae R u (c i)) (ae R u v)= _
   rw [aW R a b u gram]
   simp only [a1,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,ep]
   norm_num
  ·intro i
   change inner ℝ (ae R u v) (ae R u (c i))= _
   rw [real_inner_comm,aW R a b u gram]
   simp only [a1,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,ep]
   norm_num
  ·change inner ℝ (ae R u v) (ae R u v)= _
   rw [aW R a b u gram]
   simp [a1,ite_mul,mul_ite]
   norm_num
 ·obtain ⟨c,hc,_⟩:=bu R a b hab G hG conn u gram p
  have card:Fintype.card {i:Fin m//i≠p}=k:=Nat.add_right_cancel ((size p).trans hk.symm)
  obtain ⟨d,hd⟩:=bP R u card c
  refine ⟨d,.inr ⟨hk,hd.trans ?_⟩⟩
  rw [dD (aB R u c) (fun i j=>hc i j)]
  exact_mod_cast size p
end o
namespace o
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
noncomputable def a5 (W:Submodule ℝ E) (v:E):ℝ:=inner ℝ (W.starProjection v) (W.starProjection v)
lemma cB (V W T:Submodule ℝ E) (v:E)
  (dim:Module.finrank ℝ V=22) (hv:v∈V) (vv:inner ℝ v v=22)
  (hw:W≤V) (ht:T≤V) (a1: ∀x∈W, ∀y∈T,inner ℝ x y=0):Module.finrank ℝ W+Module.finrank ℝ T≤22/\a5 W v+a5 T v≤22/\
  (Module.finrank ℝ W+Module.finrank ℝ T=22->a5 W v+a5 T v=22):=by
 have ab:Disjoint W T:=Submodule.disjoint_def.mpr fun x hx hy=>
  inner_self_eq_zero.mp (a1 x hx x hy)
 have sub:W⊔T≤V:=sup_le hw ht
 have rank:=Submodule.finrank_sup_add_finrank_inf_eq W T
 rw [show W⊓T= ⊥ from ab.eq_bot] at rank
 simp at rank
 let p:=W.starProjection v
 let q:=T.starProjection v
 have hp:p∈W:=W.starProjection_apply_mem v
 have hq:q∈T:=T.starProjection_apply_mem v
 let d:=v-(p+q)
 have a2 (x:E) (hx:x∈W⊔T):inner ℝ d x=0:=by
  obtain ⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.mp hx
  unfold d
  rw [inner_sub_left,inner_add_left,inner_add_right,inner_add_right,inner_add_right,a1 p hp z hz,real_inner_comm y q,a1 y hy q hq]
  rw [show inner ℝ p y=inner ℝ v y from ad W v y hy,
   show inner ℝ q z=inner ℝ v z from ad T v z hz]
  ring
 have residual:inner ℝ d d=22-(a5 W v+a5 T v):=by
  have pq:p+q∈W⊔T:=Submodule.mem_sup.mpr ⟨p,hp,q,hq,rfl⟩
  change inner ℝ d (v-(p+q))= _
  rw [inner_sub_right,a2 _ pq,sub_zero]
  change inner ℝ (v-(p+q)) v=22-(inner ℝ p p+inner ℝ q q)
  rw [inner_sub_left,vv,inner_add_left,real_inner_comm v p,real_inner_comm v q]
  rw [show inner ℝ p p=inner ℝ v p from ad W v p hp,
   show inner ℝ q q=inner ℝ v q from ad T v q hq]
 refine ⟨rank▸(Submodule.finrank_mono sub).trans_eq dim, ?_, ?_⟩
 ·exact sub_nonneg.mp (residual▸real_inner_self_nonneg (x:=d))
 ·intro full
  have eq:=Submodule.eq_of_le_of_finrank_eq sub (rank.trans (full.trans dim.symm))
  have hd:d∈W⊔T:=by
   rw [eq]
   exact V.sub_mem hv (V.add_mem (hw hp) (ht hq))
  exact (sub_eq_zero.mp (residual.symm.trans (a2 d hd))).symm
end o
namespace o
open Finset
lemma dB {m:ℕ} (A B:Finset (Fin m)) (hu:A∪B=Finset.univ)
  (hd:Disjoint A B) (hm:0< m):
  ∃z:Fin m->ℝ,(∑i,z i*(if i∈A then (1:ℝ) else-1))=0/\(∀y:Fin m->ℝ,(∑i,y i*(if i∈A then (1:ℝ) else-1))=0->(∑i,z i*y i)= ∑i,y i)/\(∑i,z i)=(m:ℝ)-((A.card:ℝ)-B.card)^2/m:=by
 let s:Fin m->ℝ:=fun i=>if i∈A then 1 else-1
 have hs: ∑i,s i=(A.card:ℝ)-B.card:=by
  rw [<-hu,sum_union hd]
  have sa: ∑i∈A,s i= ∑ _i∈A,(1:ℝ):=
   sum_congr rfl fun i hi=>if_pos hi
  have sb: ∑i∈B,s i= ∑ _i∈B,(-1:ℝ):=
   sum_congr rfl fun i hi=>if_neg (fun ha=>disjoint_left.mp hd ha hi)
  rw [sa,sb]
  simp [sub_eq_add_neg]
 have a1: ∑i,s i*s i=(m:ℝ):=by
  have h (i):s i*s i=1:=by unfold s;split<;>norm_num
  simp [h]
 let c:=((A.card:ℝ)-B.card)/m
 refine ⟨fun i=>1-c*s i, ?_, ?_, ?_⟩
 ·change ∑i,(1-c*s i)*s i=0
  simp_rw [sub_mul,one_mul,mul_assoc,sum_sub_distrib,<-mul_sum,hs,a1]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (by exact_mod_cast hm.ne')).symm
 ·intro y hy
  change ∑i,y i*s i=0 at hy
  simp_rw [sub_mul,one_mul,mul_assoc,fun i=>mul_comm (s i) (y i),sum_sub_distrib,<-mul_sum,hy,mul_zero,sub_zero]
 ·rw [sum_sub_distrib,<-mul_sum,hs]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,c]
  ring
end o
namespace o
open Finset
variable {m:ℕ} (R:Finset (Fin 157)) (a b:{r//r∈R}->Fin m)
  (hab: ∀r,a r≠b r) (G:SimpleGraph (Fin m))
  (hG: ∀x y,G.Adj x y↔ ∃r:{r//r∈R},(a r=x/\b r=y)\/(a r=y/\b r=x))
  (conn:G.Connected)
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (gram: ∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
variable (v:EuclideanSpace ℝ (Fin 157)) (hv: ∀r∈R,inner ℝ v (u r)=2)
include hab gram hv in
lemma bT (z:Fin m->ℝ) (hz:z∈LinearMap.range (af R a b))
  (a1: ∀y∈LinearMap.range (af R a b), ∑i,z i*y i= ∑i,y i):
  a5 (Submodule.span ℝ (u '' (R:Set (Fin 157)))) v= ∑i,z i:=by
 classical
 let W:=Submodule.span ℝ (u '' (R:Set (Fin 157)))
 let T:=fun c: ↥R->ℝ=> ∑r,c r•u r.val
 have tv (c: ↥R->ℝ):inner ℝ v (T c)= ∑i,af R a b c i:=by
  unfold T
  rw [inner_sum]
  change _= ∑i, ∑r,if i=a r\/i=b r then c r else 0
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i r=>if i=a r\/i=b r then c r else 0)]
  apply sum_congr rfl
  intro r _
  have split (i:Fin m):(if i=a r\/i=b r then c r else 0)=
    (if i=a r then c r else 0)+(if i=b r then c r else 0):=by
   by_cases e:i=a r
   ·subst i;simp [hab r]
   ·simp [e]
  simp_rw [split,sum_add_distrib]
  rw [real_inner_smul_right,hv _ r.property]
  simp [mul_two]
 obtain ⟨d,rfl⟩:=hz
 have md:T d∈W:=W.sum_mem fun r _=>
  W.smul_mem _ (Submodule.subset_span ⟨r.val,r.property,rfl⟩)
 have dot (x) (hx:x∈W):inner ℝ (T d) x=inner ℝ v x:=by
  induction hx using Submodule.span_induction with
  | mem y hy=>
   obtain ⟨r,hr,rfl⟩:=hy
   let c: ↥R->ℝ:=fun j=>if j=(⟨r,hr⟩: ↥R) then 1 else 0
   have tc:T c=u r:=by simp [T,c,ite_smul]
   rw [<-tc,tv]
   exact (an R u a b gram d c).trans (a1 _ ⟨c,rfl⟩)
  | zero=>simp
  | add x y _ _ hx hy=>rw [inner_add_right,inner_add_right,hx,hy]
  | smul t x _ hx=>rw [real_inner_smul_right,real_inner_smul_right,hx]
 let p:=W.starProjection v
 have mp:p∈W:=W.starProjection_apply_mem v
 change inner ℝ p p= _
 rw [ad W v p mp,<-dot p mp,real_inner_comm,ad W v _ md,tv]
include hab hG conn gram hv in
lemma dZ (p:Fin m) (w:G.Walk p p) (hw:Odd w.length):a5 (Submodule.span ℝ (u '' (R:Set (Fin 157)))) v=(m:ℝ):=by
 have full:=bf R a b hab G hG conn p w hw
 rw [bT R a b hab u gram v hv (fun _=>1)
  (by rw [full];trivial) (by intros;simp)]
 simp
include hab hG conn gram hv in
lemma dI (p:Fin m) (A B:Finset (Fin m)) (hp:p∈A)
  (hu:A∪B=univ) (hd:Disjoint A B)
  (walk: ∀(x:Fin m) (w:G.Walk x p),(-1:ℝ)^w.length=if x∈A then (1:ℝ) else-1):
  a5 (Submodule.span ℝ (u '' (R:Set (Fin 157)))) v=(m:ℝ)-((A.card:ℝ)-B.card)^2/m:=by
 obtain ⟨z,hz,dot,total⟩:=dB A B hu hd (Nat.zero_lt_of_lt p.isLt)
 have a1:=bO R a b hab G hG conn A p hp walk
 exact (bT R a b hab u gram v hv z ((a1 z).mpr hz)
  (fun y hy=>dot y ((a1 y).mp hy))).trans total
end o
namespace o
open Finset
open scoped Classical
theorem bm
  (S:Finset (Finset (Fin 157))) (br:S.card=135)
  (bz: ∀b∈S,b.card=13)
  (bs: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (b2: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (c1: ∀x,u x∈V)
  (a1: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (ax: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (a2: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (c2:inner ℝ v0 v0=22)
  (hsum: ∑x,u x=(13:ℝ)•v0)
  (bn: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (R:Finset (Fin 157)) (c0:R.Nonempty)
  (roots: ∀r∈R,(S.filter (r∈ ·)).card=11)
  (closed: ∀r∈R, ∀s:Fin 157,(S.filter (s∈ ·)).card=11->inner ℝ (u r) (u s)=1->s∈R)
  (ay: ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->(∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0)->A.Nonempty->B.Nonempty->False):
  let k:=Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))
  let mass:=a5 (Submodule.span ℝ (u '' (R:Set (Fin 157)))) v0
  ∃(m:ℕ) (a b: ↥R->Fin m) (G:SimpleGraph (Fin m))
   (d:Fin k-> ↥R->ℤ),(∀r,a r≠b r)/\(∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})/\(∀i, ∃r,i=a r\/i=b r)/\(∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))/\G.Connected/\(∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))/\(∀i,ae R u (d i)∈Submodule.span ℝ (u '' (R:Set (Fin 157))))/\(∀i x, ∃z:ℤ,inner ℝ (ae R u (d i)) (u x)=z)/\
   ((k=m/\(aB R u d).det=4/\mass=(m:ℝ)/\ ∃p, ∃w:G.Walk p p,Odd w.length)\/(k+1=m/\(aB R u d).det=(m:ℝ)/\ ∃A B:Finset (Fin m),A∪B=univ/\Disjoint A B/\mass=(m:ℝ)-((A.card:ℝ)-B.card)^2/m/\ ∀x y,G.Adj x y->(x∈A/\y∈B)\/(x∈B/\y∈A))):=by
 obtain ⟨m,_,a,b,G,hab,dist,b1,gram,hG,conn⟩:=
  dF S br bz bs b2 V u v0 c1 a1 ax a2 c2 hsum bn
   R c0 roots closed ay
 have hv (r) (hr:r∈R):inner ℝ v0 (u r)=2:=by
  rw [a2,roots r hr];norm_num
 obtain ⟨d,ab⟩:=cA R a b hab G hG conn u gram
 refine ⟨m,a,b,G,d,hab,dist,b1,gram,conn,hG,?_,?_,?_⟩
 ·intro i
  exact Submodule.sum_mem _ fun r _=>Submodule.smul_mem _ _
   (Submodule.subset_span ⟨r.val,r.property,rfl⟩)
 ·intro i x
  have hint (r: ↥R): ∃z:ℤ,inner ℝ (u r.val) (u x)=z:=by
   by_cases e:r.val=x
   ·rw [<-e,a1,roots _ r.property]
    exact ⟨2,by norm_num⟩
   rw [ax _ _ e]
   split
   ·exact ⟨1,by norm_num⟩
   ·exact ⟨0,by norm_num⟩
  choose z hz using hint
  refine ⟨∑r,d i r*z r, ?_⟩
  simp only [ae,sum_inner,real_inner_smul_left,hz,Int.cast_sum,Int.cast_mul]
 ·rcases bV R a b hab G hG conn u gram with ⟨hk,p,w,hw⟩|⟨hk,p,A,B,hp,hu,hd,he,walk⟩
  ·rcases ab with ⟨_,t⟩|⟨h,_⟩
   ·exact .inl ⟨hk,t,dZ R a b hab G hG conn u gram v0 hv p w hw,p,w,hw⟩
   ·omega
  ·rcases ab with ⟨h,_⟩|⟨_,t⟩
   ·omega
   ·exact .inr ⟨hk,t,A,B,hu,hd,dI R a b hab G hG conn u gram v0 hv p A B hp hu hd walk,he⟩
end o
namespace o
open scoped InnerProductSpace
theorem bt (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157)) (v:EuclideanSpace ℝ (Fin 157))
  (dim:Module.finrank ℝ V=22) (ab: ∀x,u x∈V)
  (hv:v∈V) (vv:inner ℝ v v=22) (R T:Finset (Fin 157))
  (a1: ∀r∈R, ∀t∈T,inner ℝ (u r) (u t)=0):
  let W:=Submodule.span ℝ (u '' (R:Set (Fin 157)))
  let U:=Submodule.span ℝ (u '' (T:Set (Fin 157)))
  (∀x∈W, ∀y∈U,inner ℝ x y=0)/\Module.finrank ℝ W+Module.finrank ℝ U≤22/\a5 W v+a5 U v≤22/\
  (Module.finrank ℝ W+Module.finrank ℝ U=22->a5 W v+a5 U v=22):=by
 intro W U
 have sub (A:Finset (Fin 157)):Submodule.span ℝ (u '' (A:Set (Fin 157)))≤V:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, _,rfl⟩
  exact ab x
 have a2:U≤Wᗮ:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,rfl⟩
  apply (Submodule.mem_orthogonal W _).mpr
  have incl:W≤(ℝ∙u t)ᗮ:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨r,hr,rfl⟩
   apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
   exact a1 r hr t ht
  intro x hx
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (incl hx)
 have zero: ∀x∈W, ∀y∈U,inner ℝ x y=0:=
  fun x hx y hy=>(Submodule.mem_orthogonal W _).mp (a2 hy) x hx
 exact ⟨zero,cB V W U v dim hv vv (sub R) (sub T) zero⟩
end o
namespace o
open Finset
variable (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (Q:Finset (Fin 157))
def ao (R:Finset (Fin 157)):Prop:=R⊆Q/\ ∀r∈R, ∀s∈Q,inner ℝ (u r) (u s)=1->s∈R
def ag (R:Finset (Fin 157)):Prop:= ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->(∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0)->A.Nonempty->B.Nonempty->False
noncomputable def a6 (R:Finset (Fin 157)):=Submodule.span ℝ (u '' (R:Set (Fin 157)))
lemma aV {R A B:Finset (Fin 157)} (cl:ao u Q R)
  (eq:A∪B=R) (a1: ∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0):
  ao u Q A:=by
 subst R
 refine ⟨Subset.trans subset_union_left cl.1, ?_⟩
 intro r hr s hs one
 rcases mem_union.mp (cl.2 r (mem_union_left _ hr) s hs one) with ha|hb
 ·exact ha
 ·exact (zero_ne_one ((a1 r hr s hb).symm.trans one)).elim
variable (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (v:EuclideanSpace ℝ (Fin 157)) (dim:Module.finrank ℝ V=22)
  (hu: ∀x,u x∈V) (hv:v∈V) (vv:inner ℝ v v=22)
  (lower: ∀R,ao u Q R->R.Nonempty->ag u R->9≤Module.finrank ℝ (a6 u R))
include dim hu hv vv lower
lemma bI (R:Finset (Fin 157)) (cl:ao u Q R) (ne:R.Nonempty):9≤Module.finrank ℝ (a6 u R)/\(Module.finrank ℝ (a6 u R)<18->ag u R):=by
 induction R using Finset.strongInductionOn with
 | _ R ih=>
  by_cases con:ag u R
  ·exact ⟨lower R cl ne con,fun _=>con⟩
  unfold ag at con
  push Not at con
  obtain ⟨A,B,eq,a2,a1,na,nb,_⟩:=con
  subst R
  have ay:A⊂A∪B:=by
   obtain ⟨b,hb⟩:=nb
   exact ⟨subset_union_left,fun h=>disjoint_left.mp a2 (h (mem_union_right _ hb)) hb⟩
  have b1:B⊂A∪B:=by
   obtain ⟨a,ha⟩:=na
   exact ⟨subset_union_right,fun h=>disjoint_left.mp a2 ha (h (mem_union_left _ ha))⟩
  have ra:=(ih A ay (aV u Q cl rfl a1) na).1
  have rb:=(ih B b1 (aV u Q cl (union_comm B A)
   (fun y hy x hx=>by rw [real_inner_comm];exact a1 x hx y hy)) nb).1
  have ax:=(bt V u v dim hu hv vv A B a1).1
  have d:Disjoint (a6 u A) (a6 u B):=
   Submodule.disjoint_def.mpr fun x hx hy=>inner_self_eq_zero.mp (ax x hx x hy)
  have add:=Submodule.finrank_sup_add_finrank_inf_eq (a6 u A) (a6 u B)
  rw [d.eq_bot] at add
  simp only [finrank_bot,add_zero] at add
  have ab:a6 u (A∪B)=a6 u A⊔a6 u B:=by
   simp only [a6,coe_union,Set.image_union,Submodule.span_union]
  rw [ab,add]
  exact ⟨by omega,fun h=>by omega⟩
theorem cO (a1: ¬ag u Q): ∃A B:Finset (Fin 157),A∪B=Q/\Disjoint A B/\A.Nonempty/\B.Nonempty/\ao u Q A/\ao u Q B/\ag u A/\ag u B/\
   let W:=a6 u A
   let T:=a6 u B
   (∀x∈W, ∀y∈T,inner ℝ x y=0)/\(9≤Module.finrank ℝ W/\Module.finrank ℝ W≤13)/\(9≤Module.finrank ℝ T/\Module.finrank ℝ T≤13)/\Module.finrank ℝ W+Module.finrank ℝ T≤22/\a5 W v+a5 T v≤22/\
   (Module.finrank ℝ W+Module.finrank ℝ T=22->a5 W v+a5 T v=22):=by
 unfold ag at a1
 push Not at a1
 obtain ⟨A,B,eq,b1,a2,na,nb,_⟩:=a1
 have cl:ao u Q Q:=⟨Subset.rfl,fun _ _ _ h _=>h⟩
 have ca:=aV u Q cl eq a2
 have cb:=aV u Q cl ((union_comm B A).trans eq)
  (fun y hy x hx=>by rw [real_inner_comm];exact a2 x hx y hy)
 obtain ⟨ra,ab⟩:=bI u Q V v dim hu hv vv lower A ca na
 obtain ⟨rb,ax⟩:=bI u Q V v dim hu hv vv lower B cb nb
 obtain ⟨ay,total,mass,full⟩:=bt V u v dim hu hv vv A B a2
 change Module.finrank ℝ (a6 u A)+Module.finrank ℝ (a6 u B)≤22 at total
 refine ⟨A,B,eq,b1,na,nb,ca,cb,ab (by omega),ax (by omega),ay,⟨ra,?_⟩,⟨rb,?_⟩,total,mass,full⟩<;>omega
end o
namespace o
open Finset
lemma cz {m:ℕ} (G:SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (pos:0< m) (a2: ∀x,0<G.degree x)
  (edge: ∀x y,G.Adj x y->10≤G.degree x+G.degree y)
  (A B:Finset (Fin m)) (hu:A∪B=Finset.univ) (hd:Disjoint A B)
  (cross: ∀x y,G.Adj x y->(x∈A/\y∈B)\/(x∈B/\y∈A)):10≤ m:=by
 let x:Fin m:=⟨0,pos⟩
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<(G.neighborFinset x).card by
  simpa using a2 x)
 have a1:=(G.mem_neighborFinset _ _).mp hy
 have b1:Disjoint (G.neighborFinset x) (G.neighborFinset y):=by
  apply Finset.disjoint_left.mpr
  intro z b2 bn
  have ax:=cross x z ((G.mem_neighborFinset _ _).mp b2)
  have ay:=cross y z ((G.mem_neighborFinset _ _).mp bn)
  have ab:=cross x y a1
  have sep:=Finset.disjoint_left.mp hd
  grind
 have sub:G.neighborFinset x∪G.neighborFinset y⊆A∪B:=by
  rw [hu]
  exact subset_univ _
 have bound:=Finset.card_le_card sub
 rw [card_union_of_disjoint b1,hu,card_univ,Fintype.card_fin] at bound
 exact (edge x y a1).trans bound
end o
namespace o
open Finset
lemma d6 {m:ℕ} (G:SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (pos:0< m) (a1: ∀x,0<G.degree x)
  (edge: ∀x y,G.Adj x y->10≤G.degree x+G.degree y)
  (a8:4*(∑x,G.degree x)≤ m*(m+8)):9≤ m:=by
 obtain ⟨v, _,hv⟩:=exists_min_image univ (fun i:Fin m=>G.degree i) ⟨⟨0,pos⟩,mem_univ _⟩
 let d:=G.degree v
 let N:=G.neighborFinset v
 have hN:N.card=d:=G.card_neighborFinset_eq_degree v
 have hd:0<d:=a1 v
 obtain ⟨w,hw⟩:=card_pos.mp (hN.symm▸hd:0<N.card)
 have ab:11≤ m+d:=by
  have h:=edge v w ((G.mem_neighborFinset v w).mp hw)
  have ax:G.degree w< m:=by simpa using G.degree_lt_card_verts w
  unfold d
  omega
 have hsum:m*d≤ ∑i,G.degree i:=by
  simpa using (sum_le_sum hv: ∑ _i:Fin m,d≤ ∑i,G.degree i)
 have ay:4*d≤ m+8:=by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
   m*(4*d)=4*(m*d):=by ring
   _≤4*(∑i,G.degree i):=Nat.mul_le_mul_left _ hsum
   _≤ _:=a8
 have hn:d*(10-d)≤ ∑i∈N,G.degree i:=by
  have h: ∀i∈N,10-d≤G.degree i:=by
   intro i hi
   have he:=edge v i ((G.mem_neighborFinset v i).mp hi)
   unfold d
   omega
  simpa [hN] using sum_le_sum h
 have hr:(m-d)*d≤ ∑i∈Nᶜ,G.degree i:=by
  have h: ∀i∈Nᶜ,d≤G.degree i:=fun i _=>hv i (mem_univ i)
  simpa [card_compl,hN] using sum_le_sum h
 have bound:4*(d*(10-d)+(m-d)*d)≤ m*(m+8):=by
  have h:=Nat.add_le_add hn hr
  rw [sum_add_sum_compl] at h
  exact (Nat.mul_le_mul_left 4 h).trans a8
 by_contra h
 have hm:m=8:=by omega
 have a2:d=3\/d=4:=by omega
 rcases a2 with he | he<;>norm_num [hm,he] at bound
end o
namespace o
open Finset
lemma bS {m:ℕ} (R:Finset (Fin 157)) (a b: ↥R->Fin m)
  (G:SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (hab: ∀r,a r≠b r)
  (dist: ∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x)):
  ∑x,G.degree x=2*R.card:=by
 let e: ↥R->Sym2 (Fin m):=fun r=>s(a r,b r)
 have inj:Function.Injective e:=by
  intro r t he
  by_contra h
  apply dist r t h
  simpa only [e,Sym2.toFinset_mk_eq] using congrArg Sym2.toFinset he
 have edges:G.edgeFinset=univ.image e:=by
  ext z
  induction z using Sym2.inductionOn with
  | _ x y=>
   rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
   by_cases h:x=y
   ·subst y
    simp only [G.loopless.irrefl,mem_image,mem_univ,true_and,e,Sym2.eq_iff,or_self,false_iff,not_exists]
    exact fun r ⟨ha,hb⟩=>hab r (ha.trans hb.symm)
   ·simp only [hG,mem_image,mem_univ,true_and,e,Sym2.eq_iff]
 rw [G.sum_degrees_eq_twice_card_edges,edges,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
end o
namespace o
open Finset
open scoped Classical
lemma bB {m:ℕ} (R:Finset (Fin 157)) (a b: ↥R->Fin m)
  (G:SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (dist: ∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (hd: ∀r∈R,inner ℝ (u r) (u r)=2)
  (deg: ∀r∈R,8≤(R.filter fun s=>inner ℝ (u r) (u s)=1).card)
  (gram: ∀r s: ↥R,inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):
  ∀x y,G.Adj x y->10≤G.degree x+G.degree y:=by
 let I (x:Fin m):=univ.filter fun r: ↥R=>x=a r\/x=b r
 have bound (x):(I x).card≤G.degree x:=by
  let f (s: ↥R):=if x=a s then b s else a s
  have adj (r) (hr:r∈I x):G.Adj x (f r):=by
   apply (hG _ _).mpr
   refine ⟨r,?_⟩
   unfold f
   split
   ·next h=>exact Or.inl ⟨h.symm,rfl⟩
   ·exact Or.inr ⟨rfl,(Or.resolve_left (mem_filter.mp hr).2 (by assumption)).symm⟩
  have pair (r) (hr:r∈I x):({a r,b r}:Finset (Fin m))={x,f r}:=by
   unfold f
   split
   ·next h=>rw [h]
   ·rw [Or.resolve_left (mem_filter.mp hr).2 (by assumption),pair_comm]
  rw [<-G.card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn f
  ·exact fun r hr=>(G.mem_neighborFinset _ _).mpr (adj r hr)
  ·intro r hr s hs eq
   by_contra ne
   apply dist r s ne
   rw [pair r hr,pair s hs,eq]
 have main (r: ↥R):10≤G.degree (a r)+G.degree (b r):=by
  let N:=R.filter fun s=>inner ℝ (u r.val) (u s)=1
  have nr:r.val∉N:=by
   intro h
   have eq:=(mem_filter.mp h).2
   rw [hd _ r.property] at eq
   norm_num at eq
  have sub:insert r.val N⊆((I (a r))∪(I (b r))).image Subtype.val:=by
   intro s hs
   rcases mem_insert.mp hs with e|h
   ·exact mem_image.mpr ⟨r,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,.inl rfl⟩),e.symm⟩
   obtain ⟨ms,dot⟩:=mem_filter.mp h
   let t: ↥R:=⟨s,ms⟩
   refine mem_image.mpr ⟨t,?_,rfl⟩
   by_contra a1
   simp only [I,mem_union,mem_filter,mem_univ,true_and,not_or] at a1
   have zero:inner ℝ (u r.val) (u t.val)=0:=by
    rw [gram r t]
    apply sum_eq_zero
    intro i _
    split
    ·next h=>rcases h with h|h<;>subst i<;>simp [a1.1.1,a1.1.2,a1.2.1,a1.2.2]
    ·simp
   exact zero_ne_one (zero.symm.trans dot)
  have size:=(card_le_card sub).trans card_image_le
  rw [card_insert_of_notMem nr] at size
  have a2:0<(I (a r)∩I (b r)).card:=
   card_pos.mpr ⟨r,by simp [I]⟩
  have lo:8≤N.card:=deg _ r.property
  have:=card_union_add_card_inter (I (a r)) (I (b r))
  have ha:=bound (a r)
  have hb:=bound (b r)
  omega
 intro x y h
 obtain ⟨r,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=(hG x y).mp h
 ·exact main r
 ·rw [add_comm];exact main r
end o
namespace o
open Finset
open scoped Classical
theorem cp
  (S:Finset (Finset (Fin 157))) (ax:S.card=135)
  (b2: ∀b∈S,b.card=13)
  (b1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (ab: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (c5: ∀x,u x∈V)
  (ay: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (bn: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (bz: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (c6:inner ℝ v0 v0=22)
  (hsum: ∑x,u x=(13:ℝ)•v0)
  (bs: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (R:Finset (Fin 157)) (a1:R.Nonempty)
  (roots: ∀r∈R,(S.filter (r∈ ·)).card=11)
  (closed: ∀r∈R, ∀s:Fin 157,(S.filter (s∈ ·)).card=11->inner ℝ (u r) (u s)=1->s∈R)
  (br: ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->(∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0)->A.Nonempty->B.Nonempty->False):
  let k:=Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))
  let mass:=a5 (Submodule.span ℝ (u '' (R:Set (Fin 157)))) v0
  k<9-> ∃(m:ℕ) (a b: ↥R->Fin m) (G:SimpleGraph (Fin m)),k=m/\6≤ m/\m≤8/\m*(m+8)<8*R.card/\mass=(m:ℝ)/\(∀r,a r≠b r)/\(∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})/\(∀i, ∃r,i=a r\/i=b r)/\(∀r s:{r//r∈R},inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))/\G.Connected/\(∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))/\ ∃p, ∃w:G.Walk p p,Odd w.length:=by
 intro k mass small
 obtain ⟨m,a,b,G,_,hab,dist,a2,gram,conn,hG,_,_,cases⟩:=
  bm S ax b2 b1 ab V u v0 c5 ay bn bz c6 hsum
   bs R a1 roots closed br
 have hd (r) (hr:r∈R):inner ℝ (u r) (u r)=2:=by
  rw [ay,roots r hr];norm_num
 have deg: ∀r∈R,8≤(R.filter fun s=>inner ℝ (u r) (u s)=1).card:=by
  intro r hr
  refine (aS S ax b2 b1 ab (roots r hr)).trans (card_le_card ?_)
  intro s hs
  obtain ⟨c0,c3,c2⟩:=(mem_filter.mp hs).2
  have h1:inner ℝ (u r) (u s)=1:=by rw [bn r s c3.symm,if_pos c2]
  exact mem_filter.mpr ⟨closed r hr s c0 h1,h1⟩
 have pos:0< m:=Nat.zero_lt_of_lt (a ⟨a1.choose,a1.choose_spec⟩).isLt
 have act (x):0<G.degree x:=by
  rw [<-G.card_neighborFinset_eq_degree]
  apply card_pos.mpr
  obtain ⟨r,h|h⟩:=a2 x
  ·exact ⟨b r,(G.mem_neighborFinset _ _).mpr ((hG _ _).mpr ⟨r,.inl ⟨h.symm,rfl⟩⟩)⟩
  ·exact ⟨a r,(G.mem_neighborFinset _ _).mpr ((hG _ _).mpr ⟨r,.inr ⟨rfl,h.symm⟩⟩)⟩
 have edge:=bB R a b G dist hG u hd deg gram
 change Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))<9 at small
 rcases cases with ⟨hk,_,hm,w⟩|⟨hk,_,A,B,hu,c1,_,cross⟩
 ·have ca:6≤ m:=by
   obtain ⟨r,hr⟩:=a1
   let i: ↥R:=⟨r,hr⟩
   have h:=edge (a i) (b i) ((hG _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩)
   have ha:G.degree (a i)< m:=by simpa using G.degree_lt_card_verts (a i)
   have hb:G.degree (b i)< m:=by simpa using G.degree_lt_card_verts (b i)
   omega
  refine ⟨m,a,b,G,hk,ca,by omega,?_,hm,hab,dist,a2,gram,conn,hG,w⟩
  by_contra! a8
  have nine:=d6 G pos act edge (by
   rw [bS R a b G hab dist hG]
   omega)
  omega
 ·have cb:=cz G pos act edge A B hu c1 cross
  omega
end o
namespace o
open Finset
theorem bE
  (S:Finset (Finset (Fin 157)))
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (ep: ∀x,u x∈V)
  (cx: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (dr: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (dm: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (R:Finset (Fin 157)) (roots: ∀r∈R,(S.filter (r∈ ·)).card=11)
  {m0:ℕ} (a b: ↥R->Fin m0)
  (hab: ∀r,a r≠b r)
  (c3: ∀r s,inner ℝ (u r.1) (u s.1)= ∑i:Fin m0,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0))
  (G:SimpleGraph (Fin m0))
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (ab:G.Connected)
  (w0:Fin m0) (ax:G.Walk w0 w0) (bn:Odd ax.length):
  ∃f:Fin m0->EuclideanSpace ℝ (Fin 157),(∀i,f i∈V)/\(∀i j,inner ℝ (f i) (f j)=if i=j then 1 else 0)/\(∀r: ↥R,u r.val=f (a r)+f (b r))/\(∀i,inner ℝ (f i) v0=1)/\ ∀x:Fin 157,(∀i, ∃k:ℤ,inner ℝ (f i) (u x)=(k:ℝ))\/(∀i, ∃k:ℤ,2*inner ℝ (f i) (u x)=(2*k+1:ℤ)):=by
 classical
 have cb: ∀i:Fin m0, ∃c:{r//r∈R}->ℝ,
   ∀t:Fin m0,(∑r:{r//r∈R},if t=a r\/t=b r then c r else 0)=if t=i then (1:ℝ) else 0:=by
  intro i
  obtain ⟨c,hc⟩:=LinearMap.range_eq_top.mp
   (bf R a b hab G hG ab w0 ax bn) (fun t=>if t=i then (1:ℝ) else 0)
  exact ⟨c,fun t=>congrFun hc t⟩
 choose a1 b1 using cb
 let f:Fin m0->EuclideanSpace ℝ (Fin 157):=fun i=>
  ∑r:{r//r∈R},a1 i r•u r.1
 have dx: ∀i:Fin m0,f i∈V:=fun i=>
  V.sum_mem fun r _=>V.smul_mem _ (ep r.1)
 have cj: ∀i j:Fin m0,inner ℝ (f i) (f j)=if i=j then 1 else 0:=by
  intro i j
  simp only [f]
  rw [an R u a b c3]
  have dd: ∀t:Fin m0,(∑r:{r//r∈R},if t=a r\/t=b r then a1 i r else 0)*(∑s:{r//r∈R},if t=a s\/t=b s then a1 j s else 0)=
    if t=i then (if i=j then (1:ℝ) else 0) else 0:=fun t=>by
   rw [b1 i t,b1 j t]
   by_cases ca:t=i
   ·subst ca;split_ifs<;>norm_num
   ·simp [ca]
  simp_rw [dd,sum_ite_eq',mem_univ,if_true]
 have b2: ∀r:{r//r∈R},u r.1=f (a r)+f (b r):=by
  intro r
  have hL:u r.1= ∑s:{s//s∈R},(if s=r then (1:ℝ) else 0)•u s.1:=by
   simp
  have hR:f (a r)+f (b r)= ∑s:{s//s∈R},(a1 (a r) s+a1 (b r) s)•u s.1:=by
   simp only [f,<-sum_add_distrib]
   exact sum_congr rfl fun s _=>(add_smul _ _ _).symm
  rw [hL,hR]
  apply b0 R u a b c3
  intro i
  have du:(∑s:{s//s∈R},if i=a s\/i=b s then (if s=r then (1:ℝ) else 0) else 0)=
    if i=a r\/i=b r then 1 else 0:=by
   have h1: ∀s:{s//s∈R},(if i=a s\/i=b s then (if s=r then (1:ℝ) else 0) else 0)=
     if s=r then (if i=a r\/i=b r then 1 else 0) else 0:=fun s=>by
    by_cases c6:s=r
    ·subst c6;simp
    ·simp [c6]
   simp_rw [h1,sum_ite_eq',mem_univ,if_true]
  have dv:(∑s:{s//s∈R},if i=a s\/i=b s then a1 (a r) s+a1 (b r) s else 0)=
    (if i=a r then (1:ℝ) else 0)+(if i=b r then (1:ℝ) else 0):=by
   have h1: ∀s:{s//s∈R},(if i=a s\/i=b s then a1 (a r) s+a1 (b r) s else 0)=(if i=a s\/i=b s then a1 (a r) s else 0)+
     (if i=a s\/i=b s then a1 (b r) s else 0):=fun s=>by split_ifs<;>ring
   simp_rw [h1,sum_add_distrib,b1 (a r) i,b1 (b r) i]
  rw [du,dv]
  by_cases br:i=a r<;>by_cases bs:i=b r
  ·exact absurd (br.symm.trans bs) (hab r)
  ·simp [br,hab r]
  ·simp [bs,(hab r).symm]
  ·simp [br,bs]
 have da: ∀i:Fin m0,inner ℝ (f i) v0=1:=by
  let g:Fin m0->ℝ:=fun i=>inner ℝ (f i) v0-1
  have hg: ∀r:{r//r∈R},g (a r)+g (b r)=0:=fun r=>by
   simp only [g]
   have hsum:inner ℝ (f (a r)) v0+inner ℝ (f (b r)) v0=inner ℝ (u r.1) v0:=by
    rw [b2 r,inner_add_left]
   have es:inner ℝ (u r.1) v0=2:=by
    rw [real_inner_comm,dm,roots _ r.2];norm_num
   linarith
  have cr:=aT R a b G hG g hg ax
  rw [bn.neg_one_pow] at cr
  have dy:g w0=0:=by linarith
  intro i
  obtain ⟨wi⟩:=ab i w0
  have db:=aT R a b G hG g hg wi
  rw [dy,mul_zero] at db
  linarith
 have cy: ∀x:Fin 157,(∀i:Fin m0, ∃k:ℤ,inner ℝ (f i) (u x)=(k:ℝ))\/
   (∀i:Fin m0, ∃k:ℤ,2*inner ℝ (f i) (u x)=(2*k+1:ℤ)):=by
  intro x
  let g:Fin m0->ℝ:=fun i=>inner ℝ (f i) (u x)
  have hg: ∀r:{r//r∈R}, ∃k:ℤ,g (a r)+g (b r)=(k:ℝ):=fun r=>by
   have hsum:g (a r)+g (b r)=inner ℝ (u r.1) (u x):=by
    simp only [g];rw [<-inner_add_left,<-b2 r]
   rw [hsum]
   by_cases c5:r.1=x
   ·subst c5;exact ⟨2,by rw [cx,roots _ r.2];norm_num⟩
   ·rw [dr r.1 x c5]
    split_ifs
    ·exact ⟨1,by norm_num⟩
    ·exact ⟨0,by norm_num⟩
  obtain ⟨k0,eb⟩:=av R a b G hG g hg ax
  rw [bn.neg_one_pow] at eb
  have ay:2*g w0=(k0:ℝ):=by linarith
  rcases Int.even_or_odd k0 with ⟨m,hm⟩ | ⟨m,hm⟩
  ·left
   have c2:g w0=(m:ℝ):=by
    rw [hm] at ay;push_cast at ay;linarith
   intro i
   obtain ⟨wi⟩:=ab i w0
   obtain ⟨ki,a2⟩:=av R a b G hG g hg wi
   rcases Nat.even_or_odd wi.length with bz | c0
   ·rw [bz.neg_one_pow,one_mul,c2] at a2
    exact ⟨ki+m,by push_cast;linarith⟩
   ·rw [c0.neg_one_pow,c2] at a2
    exact ⟨ki-m,by push_cast;linarith⟩
  ·right
   have c1:2*g w0=((2*m+1:ℤ):ℝ):=by
    rw [hm] at ay;exact ay
   intro i
   obtain ⟨wi⟩:=ab i w0
   obtain ⟨ki,a2⟩:=av R a b G hG g hg wi
   rcases Nat.even_or_odd wi.length with bz | c0
   ·rw [bz.neg_one_pow,one_mul] at a2
    refine ⟨m+ki, ?_⟩
    push_cast at c1⊢
    linarith
   ·rw [c0.neg_one_pow] at a2
    refine ⟨ki-m-1, ?_⟩
    push_cast at c1⊢
    linarith
 exact ⟨f,dx,cj,b2,da,cy⟩
end o
namespace o
open Finset
open scoped Classical
theorem dC
  (S:Finset (Finset (Fin 157))) (br:S.card=135)
  (bz: ∀b∈S,b.card=13)
  (bs: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (b2: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (ax: ∀x,u x∈V)
  (a1: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (ab: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (a2: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (c1:inner ℝ v0 v0=22)
  (hsum: ∑x,u x=(13:ℝ)•v0)
  (bn: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (R:Finset (Fin 157)) (c0:R.Nonempty)
  (roots: ∀r∈R,(S.filter (r∈ ·)).card=11)
  (closed: ∀r∈R, ∀s:Fin 157,(S.filter (s∈ ·)).card=11->inner ℝ (u r) (u s)=1->s∈R)
  (ay: ∀A B:Finset (Fin 157),A∪B=R->Disjoint A B->(∀x∈A, ∀y∈B,inner ℝ (u x) (u y)=0)->A.Nonempty->B.Nonempty->False):
  let k:=Module.finrank ℝ (Submodule.span ℝ (u '' (R:Set (Fin 157))))
  let mass:=a5 (Submodule.span ℝ (u '' (R:Set (Fin 157)))) v0
  k<9-> ∃(m:ℕ) (a b: ↥R->Fin m),k=m/\6≤ m/\m≤8/\m*(m+8)<8*R.card/\mass=(m:ℝ)/\(∀r,a r≠b r)/\
  ∃f:Fin m->EuclideanSpace ℝ (Fin 157),(∀i,f i∈V)/\(∀i j,inner ℝ (f i) (f j)=if i=j then 1 else 0)/\(∀r: ↥R,u r.val=f (a r)+f (b r))/\(∀i,inner ℝ (f i) v0=1)/\ ∀x:Fin 157,(∀i, ∃k:ℤ,inner ℝ (f i) (u x)=(k:ℝ))\/(∀i, ∃k:ℤ,2*inner ℝ (f i) (u x)=(2*k+1:ℤ)):=by
 intro k mass small
 obtain ⟨m,a,b,G,hk,lo,hi,b1,proj,hab,_,_,gram,conn,hG,p,w,odd⟩:=
  cp S br bz bs b2 V u v0 ax a1 ab a2 c1 hsum
   bn R c0 roots closed ay small
 exact ⟨m,a,b,hk,lo,hi,b1,proj,hab,bE S V u v0 ax a1 ab a2 R roots a b hab gram G hG conn p w odd⟩
end o
namespace aa
open Finset
theorem cY {α:Type*} (T F:Finset α)
  (m e:ℝ) (y p:α->ℝ) (hm:6≤ m)
  (subset:F⊆T) (size:12≤F.card)
  (a2: ∀i∈F,m/4≤p i)
  (integral: ∀i∈T,i∉F->y i≤p i/\0≤y i*(y i-1))
  (ys: ∑i∈T,y i=13*m-2*e)
  (yy: ∑i∈T,(y i)^2=12*m+m^2-4*e)
  (ps: ∑i∈T,p i=13*m-2*e):
  8*e≤ m*(m+8):=by
 classical
 let a0:=fun i=>2*(y i)^2-m*y i+(m-2)*p i
 have a1 (i) (hi:i∈F):m*(m-4)/8≤a0 i:=by
  unfold a0
  nlinarith [sq_nonneg (y i-m/4),
   mul_nonneg (show 0≤ m-2 by linarith) (sub_nonneg.mpr (a2 i hi))]
 have pos (i) (hi:i∈T):0≤a0 i:=by
  by_cases h:i∈F
  ·exact le_trans (by nlinarith) (a1 i h)
  obtain ⟨a,b⟩:=integral i hi h
  unfold a0
  nlinarith [mul_nonneg (show 0≤ m-2 by linarith) (sub_nonneg.mpr a)]
 have bound:12*(m*(m-4)/8)≤ ∑i∈T,a0 i:=by
  calc
   _≤(F.card:ℝ)*(m*(m-4)/8):=mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by nlinarith)
   _= ∑ _i∈F,m*(m-4)/8:=by simp
   _≤ ∑i∈F,a0 i:=sum_le_sum a1
   _≤ _:=sum_le_sum_of_subset_of_nonneg subset (fun i hi _=>pos i hi)
 unfold a0 at bound
 rw [sum_add_distrib,sum_sub_distrib,<-mul_sum,<-mul_sum,<-mul_sum,yy,ys,ps] at bound
 nlinarith
end aa
namespace o
open Finset
private lemma be (k:ℤ):(k:ℝ)≤(k:ℝ)^2:=by
 have h:k≤k^2:=by
  by_cases hk:k≤0
  ·exact hk.trans (sq_nonneg _)
  ·nlinarith [show 1≤k by omega]
 exact_mod_cast h
lemma dV {m:ℕ} (R F:Finset (Fin 157)) (z:Fin 157->Fin m->ℝ)
  (hm:6≤ m) (size:12≤F.card)
  (a1: ∀x∈F, ∀i, ∃k:ℤ,2*z x i=((2*k+1:ℤ):ℝ))
  (a2: ∀x,x∉F-> ∀i, ∃k:ℤ,z x i=(k:ℝ))
  (gen: ∀x∈R, ∃a b:Fin m,a≠b/\ ∀i,z x i=(if i=a then 1 else 0)+(if i=b then 1 else 0))
  (ys:(∑x, ∑i,z x i)=13*(m:ℝ))
  (yy:(∑x,(∑i,z x i)^2)=12*(m:ℝ)+(m:ℝ)^2)
  (ps:(∑x, ∑i,(z x i)^2)=13*(m:ℝ)):
  8*R.card≤ m*(m+8):=by
 let y x:= ∑i,z x i
 let p x:= ∑i,(z x i)^2
 have base (x) (hx:x∈R):y x=2/\p x=2/\x∉F:=by
  obtain ⟨a,b,ne,h⟩:=gen x hx
  have sq (i):(z x i)^2=z x i:=by
   rw [h]
   by_cases e:i=a
   ·subst i;simp [ne]
   ·simp [e]
  have two:y x=2:=by
   unfold y
   simp_rw [h,sum_add_distrib]
   norm_num
  refine ⟨two,?_,?_⟩
  ·unfold p
   simp_rw [sq]
   exact two
  ·intro hf
   obtain ⟨k,hk⟩:=a1 x hf a
   rw [h a,if_pos rfl,if_neg ne] at hk
   norm_num at hk
   have ab:(2:ℤ)=2*k+1:=by exact_mod_cast hk
   omega
 have bound:8*(R.card:ℝ)≤(m:ℝ)*(m+8):=by
  apply aa.cY Rᶜ F m R.card y p (by exact_mod_cast hm)
   (fun x hx=>mem_compl.mpr fun hr=>(base x hr).2.2 hx) size
  ·intro x hx
   calc
    (m:ℝ)/4= ∑ _:Fin m,(1:ℝ)/4:=by simp;ring
    _≤p x:=by
     apply sum_le_sum
     intro i _
     obtain ⟨k,hk⟩:=a1 x hx i
     push_cast at hk
     have eq:z x i=(k:ℝ)+1/2:=by linarith
     rw [eq]
     have neg:=be (-k)
     push_cast at neg
     nlinarith
  ·intro x _ hx
   choose k hk using a2 x hx
   constructor
   ·apply sum_le_sum
    intro i _
    rw [hk];exact be _
   ·have eq:y x=((∑i,k i:ℤ):ℝ):=by simp [y,hk]
    rw [eq]
    nlinarith [be (∑i,k i)]
  ·have eq:=sum_add_sum_compl R y
   rw [sum_congr (s₂:=R) rfl (fun i hi=>(base i hi).1),sum_const,nsmul_eq_mul] at eq
   change ∑x,y x= _ at ys
   linarith
  ·have eq:=sum_add_sum_compl R (fun i=>(y i)^2)
   rw [sum_congr (s₂:=R) rfl (fun i hi=>congrArg (fun t:ℝ=>t^2) (base i hi).1),sum_const,nsmul_eq_mul] at eq
   change ∑x,(y x)^2= _ at yy
   linarith
  ·have eq:=sum_add_sum_compl R p
   rw [sum_congr (s₂:=R) rfl (fun i hi=>(base i hi).2.1),sum_const,nsmul_eq_mul] at eq
   change ∑x,p x= _ at ps
   linarith
 exact_mod_cast bound
end o
namespace o
open Finset
lemma d7 {m:ℕ} (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157)) (v:EuclideanSpace ℝ (Fin 157))
  (hsum: ∑x,u x=(13:ℝ)•v)
  (a1: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v*inner ℝ w' v)
  (f:Fin m->EuclideanSpace ℝ (Fin 157))
  (mem: ∀i,f i∈V)
  (a2: ∀i j,inner ℝ (f i) (f j)=if i=j then 1 else 0)
  (one: ∀i,inner ℝ (f i) v=1):
  let y:=fun x=> ∑i,inner ℝ (f i) (u x)
  let p:=fun x=> ∑i,(inner ℝ (f i) (u x))^2
  (∑x,y x)=13*(m:ℝ)/\(∑x,(y x)^2)=12*(m:ℝ)+(m:ℝ)^2/\
  (∑x,p x)=13*(m:ℝ):=by
 intro y p
 let g:= ∑i,f i
 have mg:g∈V:=V.sum_mem fun i _=>mem i
 have gy (x):y x=inner ℝ g (u x):=(sum_inner _ _ _).symm
 have gv:inner ℝ g v=(m:ℝ):=by simp [g,sum_inner,one]
 have gg:inner ℝ g g=(m:ℝ):=by
  unfold g
  rw [sum_inner]
  simp [inner_sum,a2]
 refine ⟨?_, ?_, ?_⟩
 ·simp_rw [gy]
  rw [<-inner_sum,hsum,real_inner_smul_right,gv]
 ·simp_rw [gy,sq]
  rw [a1 g mg g mg,gg,gv]
 ·have diagonal (i): ∑x,(inner ℝ (f i) (u x))^2=13:=by
   simp_rw [sq]
   rw [a1 _ (mem i) _ (mem i),a2,one]
   norm_num
  unfold p
  rw [sum_comm]
  simp [diagonal,mul_comm]
end o
namespace ak
end ak
namespace o
open Finset
open ak
end o
namespace aG
open Finset
variable {α:Type*} [DecidableEq α] {S:Finset (Finset α)} {P M K:Finset α}
end aG
namespace aa
open Finset
end aa
namespace o
open Finset
end o
namespace o
open Finset
lemma d8
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (hn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (z:Fin 157->ℝ) (lines: ∀b∈S, ∑x∈b,z x=1)
  (F:Finset (Fin 157)) (hf: ∀x,x∈F↔ ¬ ∃k:ℤ,z x=(k:ℝ))
  (ax:F.Nonempty):9≤F.card:=by
 classical
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 have support (b) (hb:b∈S):=bo z b (lines b hb) F hf
 have deg (x) (_:x∈F):d x+(S.filter (x∈ ·)).card=13:=Nat.sub_add_cancel (ai S hs hm x)
 have total: ∑x,d x*(d x-2)=176:=by
  have h:(∑x,((d x*(d x-2):ℕ):ℤ))=176:=by
   rw [<-aM S hc hs hm]
   apply sum_congr rfl
   intro x _
   change ((d x*(d x-2):ℕ):ℤ)=(d x:ℤ)*((d x:ℤ)-2)
   by_cases h0:d x=0
   ·simp [h0]
   have hx:=hn x
   have h2:2≤d x:=by unfold d at*;omega
   rw [Nat.cast_mul,Nat.cast_sub h2]
   norm_num
  exact_mod_cast h
 have a2: ∑x∈F,d x*(d x-2)≤176:=le_trans (sum_le_sum_of_subset (subset_univ F)) total.le
 obtain ⟨x,hx,small⟩:=aa.ba S F d ax hm deg
  (fun y _=>az S hc hs hm hn y) a2 support
 have ab:(S.filter (x∈ ·)).card≤(F.erase x).card:=by
  apply le_trans _ (aG.aI hm (notMem_erase x F))
  calc
   _= ∑ _b∈S.filter (x∈ ·),(1:ℕ):=by simp
   _≤ _:=by
    apply sum_le_sum
    intro b hb
    obtain ⟨hb,a1⟩:=mem_filter.mp hb
    have pos:=card_pos.mpr (show (b∩F).Nonempty from ⟨x,mem_inter.mpr ⟨a1,hx⟩⟩)
    have diff:b∩F.erase x=(b∩F).erase x:=by ext;simp only [mem_inter,mem_erase,and_left_comm]
    rw [diff,card_erase_of_mem (mem_inter.mpr ⟨a1,hx⟩)]
    have:=support b hb
    omega
 rw [card_erase_of_mem hx] at ab
 have ay:=deg x hx
 omega
end o
namespace o
open Finset
lemma e9 (z:Fin 157->ℝ) (F:Finset (Fin 157))
  (hf: ∀x,x∈F↔ ¬ ∃k:ℤ,z x=(k:ℝ))
  (a1: ∀x∈F, ∃k:ℤ,2*z x=((2*k+1:ℤ):ℝ))
  (sq: ∑x,z x*z x=13) (lo:9≤F.card):12≤F.card:=by
 have term (x): ∃n:ℤ,4*(z x*z x)=
   4*(n:ℝ)+if x∈F then 1 else 0:=by
  by_cases h:x∈F
  ·obtain ⟨k,hk⟩:=a1 x h
   refine ⟨k*k+k, ?_⟩
   rw [if_pos h]
   push_cast at hk⊢
   linear_combination (2*z x+(2*(k:ℝ)+1))*hk
  ·obtain ⟨k,hk⟩:=not_not.mp (mt (hf x).mpr h)
   refine ⟨k*k, ?_⟩
   rw [if_neg h,hk,Int.cast_mul,add_zero]
 choose n hn using term
 have tot:=sum_congr (s₁:=univ) (s₂:=univ) rfl (fun x _=>hn x)
 rw [<-mul_sum,sq,sum_add_distrib,<-mul_sum,sum_boole] at tot
 have count:univ.filter (fun x=>x∈F)=F:=by ext;simp
 rw [count] at tot
 have eq:(4:ℤ)*13=4*(∑x,n x)+(F.card:ℤ):=by exact_mod_cast tot
 omega
end o
namespace o
open Finset
open scoped Classical
def aN (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157)) (v:EuclideanSpace ℝ (Fin 157)):Prop:=
 ∃w∈V,inner ℝ w w=1/\inner ℝ w v=1/\ ∀x, ∃k:ℤ,inner ℝ w (u x)=(k:ℝ)
theorem bx {m:ℕ}
  (S:Finset (Finset (Fin 157))) (b2:S.card=135)
  (br: ∀b∈S,b.card=13)
  (bn: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (ay: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (hsum: ∑x,u x=(13:ℝ)•v0)
  (a2: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (lines: ∀L∈S, ∑x∈L,u x=v0)
  (b1: ¬aN V u v0)
  (R:Finset (Fin 157)) (a b: ↥R->Fin m) (hm:6≤ m) (hab: ∀r,a r≠b r)
  (f:Fin m->EuclideanSpace ℝ (Fin 157))
  (mem: ∀i,f i∈V)
  (a1: ∀i j,inner ℝ (f i) (f j)=if i=j then 1 else 0)
  (gen: ∀r: ↥R,u r.val=f (a r)+f (b r))
  (one: ∀i,inner ℝ (f i) v0=1)
  (ab: ∀x,(∀i, ∃k:ℤ,inner ℝ (f i) (u x)=(k:ℝ))\/(∀i, ∃k:ℤ,2*inner ℝ (f i) (u x)=((2*k+1:ℤ):ℝ))):
  8*R.card≤ m*(m+8):=by
 let j:Fin m:=⟨0,by omega⟩
 let z (x:Fin 157):=inner ℝ (f j) (u x)
 let F:=univ.filter fun x=> ¬ ∃k:ℤ,z x=(k:ℝ)
 have hf (x):x∈F↔ ¬ ∃k:ℤ,z x=(k:ℝ):=by
  simp only [F,mem_filter,mem_univ,true_and]
 have ne:F.Nonempty:=by
  by_contra empty
  apply b1
  refine ⟨f j,mem j,by rw [a1,if_pos rfl],one j,?_⟩
  intro x
  by_contra bz
  exact empty ⟨x,(hf x).mpr bz⟩
 have line (L) (hL:L∈S): ∑x∈L,z x=1:=by
  unfold z
  rw [<-inner_sum,lines L hL,one]
 have lo:=d8 S b2 br bn ay z line F hf ne
 have ax (x) (hx:x∈F): ∀i, ∃k:ℤ,2*inner ℝ (f i) (u x)=((2*k+1:ℤ):ℝ):=
  (ab x).resolve_left fun h=>(hf x).mp hx (h j)
 have sq: ∑x,z x*z x=13:=by
  unfold z
  rw [a2 _ (mem j) _ (mem j),a1,if_pos rfl,one]
  norm_num
 have size:=e9 z F hf (fun x hx=>ax x hx j) sq lo
 have bs (x) (hx:x∉F): ∀i, ∃k:ℤ,inner ℝ (f i) (u x)=(k:ℝ):=by
  apply (ab x).resolve_right
  intro h
  apply hx
  apply (hf x).mpr
  rintro ⟨k,hk⟩
  obtain ⟨t,ht⟩:=h j
  unfold z at hk
  rw [hk] at ht
  have eq:2*k=2*t+1:=by exact_mod_cast ht
  omega
 obtain ⟨ys,yy,ps⟩:=d7 V u v0 hsum a2 f mem a1 one
 refine dV R F (fun x i=>inner ℝ (f i) (u x)) hm size ax bs ?_ ys yy ps
 intro x hx
 let r: ↥R:=⟨x,hx⟩
 refine ⟨a r,b r,hab r,fun i=> ?_⟩
 change inner ℝ (f i) (u r.val)= _
 rw [gen,inner_add_right,a1,a1]
end o
namespace o
open Finset
open scoped Classical
theorem bU
  (S:Finset (Finset (Fin 157))) (ab:S.card=135)
  (ay: ∀b∈S,b.card=13)
  (ax: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (a1: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (c1: ∀x,u x∈V)
  (bn: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (bz: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (br: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (c2:inner ℝ v0 v0=22)
  (hsum: ∑x,u x=(13:ℝ)•v0)
  (a2: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (lines: ∀L∈S, ∑x∈L,u x=v0)
  (b2: ¬aN V u v0)
  (R:Finset (Fin 157))
  (cl:ao u (univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)) R)
  (ne:R.Nonempty) (conn:ag u R):
  9≤Module.finrank ℝ (a6 u R):=by
 by_contra! small
 have roots (r) (hr:r∈R):=(mem_filter.mp (cl.1 hr)).2
 obtain ⟨m,a,b,_,lo,_,b1,_,hab,f,mem,c0,gen,one,bs⟩:=
  dC S ab ay ax a1 V u v0 c1 bn bz br c2 hsum a2
   R ne roots (fun r hr s hs=>cl.2 r hr s (mem_filter.mpr ⟨mem_univ _,hs⟩)) conn small
 exact (not_le_of_gt b1) (bx S ab ay ax a1 V u v0 hsum a2
  lines b2 R a b lo hab f mem c0 gen one bs)
theorem dc
  (S:Finset (Finset (Fin 157))) (b1:S.card=135)
  (br: ∀b∈S,b.card=13)
  (bn: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (ab: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (a1: ∀x,u x∈V)
  (b2: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (c0: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (bs: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (a2:inner ℝ v0 v0=22)
  (hsum: ∑x,u x=(13:ℝ)•v0)
  (ax: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (lines: ∀L∈S, ∑x∈L,u x=v0)
  (ay: ¬aN V u v0)
  (dim:Module.finrank ℝ V=22) (hv:v0∈V)
  (bz: ¬ag u (univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11))):
  let Q:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
  ∃A B:Finset (Fin 157),A∪B=Q/\Disjoint A B/\A.Nonempty/\B.Nonempty/\ao u Q A/\ao u Q B/\ag u A/\ag u B/\
   let W:=a6 u A
   let T:=a6 u B
   (∀x∈W, ∀y∈T,inner ℝ x y=0)/\(9≤Module.finrank ℝ W/\Module.finrank ℝ W≤13)/\(9≤Module.finrank ℝ T/\Module.finrank ℝ T≤13)/\Module.finrank ℝ W+Module.finrank ℝ T≤22/\a5 W v0+a5 T v0≤22/\
   (Module.finrank ℝ W+Module.finrank ℝ T=22->a5 W v0+a5 T v0=22):=by
 exact cO u _ V v0 dim a1 hv a2
  (bU S b1 br bn ab V u v0 a1 b2 c0 bs a2 hsum ax
   lines ay) bz
end o
namespace o
open Finset
lemma dG {m:ℕ} (R:Finset (Fin 157)) (a b: ↥R->Fin m)
  (G:SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (hab: ∀r,a r≠b r)
  (dist: ∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (A B:Finset (Fin m)) (hu:A∪B=Finset.univ) (hd:Disjoint A B)
  (cross: ∀x y,G.Adj x y->(x∈A/\y∈B)\/(x∈B/\y∈A)):(∑x∈A,(B.filter (G.Adj x)).card)=R.card/\(∀x∈A,(B.filter (G.Adj x)).card=G.degree x)/\
  (∀y∈B,(A.filter (fun x=>G.Adj x y)).card=G.degree y):=by
 have left (x) (hx:x∈A):(B.filter (G.Adj x)).card=G.degree x:=by
  rw [<-G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  rw [mem_filter,G.mem_neighborFinset]
  refine ⟨And.right,fun h=>⟨?_,h⟩⟩
  exact ((cross x y h).resolve_right fun hb=>disjoint_left.mp hd hx hb.1).2
 have right (y) (hy:y∈B):(A.filter (fun x=>G.Adj x y)).card=G.degree y:=by
  rw [<-G.card_neighborFinset_eq_degree]
  congr 1
  ext x
  rw [mem_filter,G.mem_neighborFinset]
  refine ⟨fun h=>h.2.symm,fun h=>⟨?_,h.symm⟩⟩
  exact ((cross x y h.symm).resolve_right fun ha=>disjoint_left.mp hd ha.2 hy).1
 refine ⟨?_,left,right⟩
 have swap:(∑x∈A,(B.filter (G.Adj x)).card)=
   ∑y∈B,(A.filter (fun x=>G.Adj x y)).card:=by
  simp_rw [card_filter]
  rw [sum_comm]
 have count:=bS R a b G hab dist hG
 rw [<-hu,sum_union hd,<-sum_congr (s₁:=A) rfl left,<-sum_congr (s₁:=B) rfl right,<-swap] at count
 omega
end o
namespace aa
open Finset
section
variable {α β:Type*} (L:Finset α) (R:Finset β)
  (E:α->β->Prop) [DecidableRel E]
theorem cq:(∑x∈L,(R.filter (E x)).card)≤L.card*R.card:=by
 calc
  _≤ ∑ _x∈L,R.card:=sum_le_sum (fun x _=>card_filter_le _ _)
  _= _:=by simp
theorem b5
  (upper: ∀x∈L, ∀y∈R,E x y->(R.filter (E x)).card+(L.filter (fun z=>E z y)).card≤11):(∑x∈L,(R.filter (E x)).card)≤L.card*(R.card-1)\/
  (∑x∈L,(R.filter (E x)).card)≤R.card*(11-R.card):=by
 by_cases h: ∃x∈L,(R.filter (E x)).card=R.card
 ·right
  obtain ⟨x,hx,full⟩:=h
  have row:=eq_of_subset_of_card_le (filter_subset (E x) R) full.ge
  have swap:(∑x∈L,(R.filter (E x)).card)=
    ∑y∈R,(L.filter (fun z=>E z y)).card:=by
   calc
    _= ∑x∈L, ∑y∈R,if E x y then (1:ℕ) else 0:=by
     apply sum_congr rfl
     intro x _
     rw [<-sum_filter]
     simp
    _= _:=by
     rw [sum_comm]
     apply sum_congr rfl
     intro y _
     rw [<-sum_filter]
     simp
  rw [swap]
  calc
   _≤ ∑ _y∈R,(11-R.card):=by
    apply sum_le_sum
    intro y hy
    have a1:E x y:=(mem_filter.mp (row.symm▸hy:y∈R.filter (E x))).2
    have:=upper x hx y hy a1
    omega
   _= _:=by simp
 ·left
  push Not at h
  calc
   _≤ ∑ _x∈L,(R.card-1):=by
    apply sum_le_sum
    intro x hx
    have:=h x hx
    have:=card_filter_le R (E x)
    omega
   _= _:=by simp
theorem b9
  (hl:L.card=5) (hr:R.card=6)
  (left: ∀x∈L, ∃y∈R,E x y)
  (right: ∀y∈R, ∃x∈L,E x y)
  (lower: ∀x∈L, ∀y∈R,E x y->10≤(R.filter (E x)).card+(L.filter (fun z=>E z y)).card):
  29≤ ∑x∈L,(R.filter (E x)).card:=by
 classical
 by_cases h: ∀x∈L, ∀y∈R,E x y
 ·have full: ∀x∈L,(R.filter (E x)).card=6:=by
   intro x hx
   rw [filter_true_of_mem (h x hx),hr]
  rw [sum_congr rfl full]
  simp [hl]
 push Not at h
 obtain ⟨x,hx,y,hy,missing⟩:=h
 obtain ⟨a,ha,a2⟩:=right y hy
 obtain ⟨b,hb,ab⟩:=left x hx
 have ay:5≤(R.filter (E x)).card:=by
  have:=lower x hx b hb ab
  have:=card_filter_le L (fun z=>E z b)
  omega
 have ys:L.filter (fun z=>E z y)=L.erase x:=by
  apply eq_of_subset_of_card_le
  ·intro z hz
   obtain ⟨hz,a1⟩:=mem_filter.mp hz
   exact mem_erase.mpr ⟨by rintro rfl;contradiction,hz⟩
  ·rw [card_erase_of_mem hx]
   have:=lower a ha y hy a2
   have:=card_filter_le R (E a)
   omega
 have others: ∀z∈L.erase x,6≤(R.filter (E z)).card:=by
  intro z hz
  obtain ⟨ax,a1⟩:=mem_filter.mp (ys.symm▸hz:z∈L.filter (fun t=>E t y))
  have hd:=lower z ax y hy a1
  rw [ys,card_erase_of_mem hx] at hd
  omega
 rw [<-add_sum_erase _ _ hx]
 have hs:=sum_le_sum others
 rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at hs
 omega
theorem er
  (shape:(L.card=5/\R.card=7)\/(L.card=6/\R.card=6))
  (upper: ∀x∈L, ∀y∈R,E x y->(R.filter (E x)).card+(L.filter (fun z=>E z y)).card≤11)
  {other:ℕ} (a8:other≤25):
  other+(∑x∈L,(R.filter (E x)).card)<57:=by
 have h:=b5 L R E upper
 rcases shape with ⟨a,b⟩ | ⟨a,b⟩<;>rw [a,b] at h<;>omega
theorem eo
  (hl:L.card=6) (hr:R.card=7)
  (upper: ∀x∈L, ∀y∈R,E x y->(R.filter (E x)).card+(L.filter (fun z=>E z y)).card≤11)
  {other:ℕ} (a8:other≤19):
  other+(∑x∈L,(R.filter (E x)).card)<57:=by
 have h:=b5 L R E upper
 rw [hl,hr] at h
 omega
end
theorem et {α β γ δ:Type*}
  (L:Finset α) (R:Finset β) (E:α->β->Prop) [DecidableRel E]
  (hl:L.card=5) (hr:R.card=6)
  (left: ∀x∈L, ∃y∈R,E x y)
  (right: ∀y∈R, ∃x∈L,E x y)
  (lower: ∀x∈L, ∀y∈R,E x y->10≤(R.filter (E x)).card+(L.filter (fun z=>E z y)).card)
  (P:Finset γ) (Q:Finset δ) (F:γ->δ->Prop) [DecidableRel F]
  (hp:P.card=5) (hq:Q.card=6)
  (p: ∀x∈P, ∃y∈Q,F x y)
  (q: ∀y∈Q, ∃x∈P,F x y)
  (other: ∀x∈P, ∀y∈Q,F x y->10≤(Q.filter (F x)).card+(P.filter (fun z=>F z y)).card):
  57<(∑x∈L,(R.filter (E x)).card)+ ∑x∈P,(Q.filter (F x)).card:=by
 have:=b9 L R E hl hr left right lower
 have:=b9 P Q F hp hq p q other
 omega
theorem co {α:Type*} [Fintype α]
  (d:α->ℕ) (H:Finset α)
  (none: ∀x,d x≠1)
  (mass: ∑x,d x=286)
  (a0: ∑x,(d x:ℤ)*((d x:ℤ)-2)=176)
  (roots:(univ.filter (fun x=>d x=2)).card=57)
  (size:H.card=24) (weight: ∑x∈H,d x=64)
  (le: ∀x∈H,2≤d x):
  8≤(H.filter (fun x=>d x=2)).card/\
   (H.filter (fun x=>d x=2)).card≤9:=by
 let r:α->ℤ:=fun x=>if d x=2 then 1 else 0
 have rs (U:Finset α): ∑x∈U,r x=((U.filter (fun x=>d x=2)).card:ℤ):=by
  unfold r
  rw [<-sum_filter]
  simp
 let c (x:α):=(d x:ℤ)*((d x:ℤ)-2)-d x+2*r x
 have total: ∑x,c x=4:=by
  have a1: ∑x,(d x:ℤ)=286:=by exact_mod_cast mass
  unfold c
  rw [sum_add_distrib,sum_sub_distrib,<-mul_sum,rs,a1,a0,roots]
  norm_num
 have bound: ∑x∈H,c x≤4:=by
  rw [<-total]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ H)
  intro x _ _
  unfold c r
  have hx:=none x
  split
  ·rename_i he
   norm_num [he]
  ·have hz:d x=0\/3≤(d x:ℤ):=by omega
   rcases hz with he | he
   ·simp [he]
   ·nlinarith
 have low:0≤ ∑x∈H,((d x:ℤ)-3+r x):=by
  apply sum_nonneg
  intro x hx
  have:=le x hx
  unfold r
  split<;>omega
 have high:4*(∑x∈H,((d x:ℤ)-3+r x))≤4:=by
  apply le_trans _ bound
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have:=le x hx
  unfold c r
  split
  ·rename_i he
   norm_num [he]
  ·have hz:d x=3\/4≤(d x:ℤ):=by omega
   rcases hz with he | he
   ·norm_num [he]
   ·nlinarith
 have hw: ∑x∈H,(d x:ℤ)=64:=by exact_mod_cast weight
 rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,size,rs,hw] at low high
 omega
end aa
namespace o
open Finset
lemma cC {m:ℕ} (R:Finset (Fin 157)) (a b: ↥R->Fin m)
  (G:SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (hab: ∀r,a r≠b r)
  (dist: ∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (A B:Finset (Fin m)) (hu:A∪B=Finset.univ) (hd:Disjoint A B)
  (cross: ∀x y,G.Adj x y->(x∈A/\y∈B)\/(x∈B/\y∈A))
  (order:A.card≤B.card) (a2: ∀i, ∃r,i=a r\/i=b r)
  (lo: ∀x y,G.Adj x y->10≤G.degree x+G.degree y) (pos:0< m):0<A.card/\R.card≤A.card*B.card/\(A.card=5->B.card=6->29≤R.card)/\
  ((∀x y,G.Adj x y->G.degree x+G.degree y≤11)->((A.card=5/\B.card=7\/A.card=6/\B.card=6)->R.card≤30)/\(A.card=6->B.card=7->R.card≤36)):=by
 obtain ⟨count,da,db⟩:=dG R a b G hab dist hG A B hu hd cross
 have a1 (x): ∃y,G.Adj x y:=by
  obtain ⟨r,h|h⟩:=a2 x
  ·exact ⟨b r,(hG _ _).mpr ⟨r,.inl ⟨h.symm,rfl⟩⟩⟩
  ·exact ⟨a r,(hG _ _).mpr ⟨r,.inr ⟨rfl,h.symm⟩⟩⟩
 have left (x) (hx:x∈A): ∃y∈B,G.Adj x y:=by
  obtain ⟨y,h⟩:=a1 x
  exact ⟨y,((cross x y h).resolve_right fun e=>disjoint_left.mp hd hx e.1).2,h⟩
 have right (y) (hy:y∈B): ∃x∈A,G.Adj x y:=by
  obtain ⟨x,h⟩:=a1 y
  exact ⟨x,((cross x y h.symm).resolve_right fun e=>disjoint_left.mp hd e.2 hy).1,h.symm⟩
 rw [<-count]
 refine ⟨?_,aa.cq A B G.Adj,?_,?_⟩
 ·have size:=card_union_of_disjoint hd
  rw [hu,card_univ,Fintype.card_fin] at size
  obtain ⟨y,hy⟩:=card_pos.mp (show 0<B.card by omega)
  obtain ⟨x,hx,_⟩:=right y hy
  exact card_pos.mpr ⟨x,hx⟩
 ·intro ha hb
  apply aa.b9 A B G.Adj ha hb left right
  intro x hx y hy h
  rw [da x hx,db y hy]
  exact lo x y h
 ·intro upper
  have bound:=aa.b5 A B G.Adj (by
   intro x hx y hy h
   rw [da x hx,db y hy]
   exact upper x y h)
  constructor
  ·rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)<;>rw [ha,hb] at bound<;>omega
  ·intro ha hb
   rw [ha,hb] at bound
   omega
end o
namespace o.aF
def den (r s:ℕ):=if s=0 then 1 else r+1
def num (r s:ℕ):=if s=0 then r else 4*s*(r+1-s)
def a8 (r s:ℕ):=if s=0 then r*(r+8)/8 else s*(r+1-s)
def am (r s:ℕ):=if s=0 then 4 else r+1
def upper (r s:ℕ):=if r=11/\(s=5\/s=6) then 30
 else if r=12/\s=6 then 36 else a8 r s
def lower (r s:ℕ):=if r=10/\s=5 then 29 else 0
def scale (r s t u:ℕ):=den r s*den t u
def used (r s t u:ℕ):=num r s*den t u+num t u*den r s
def a9 (r s t u:ℕ):=22*scale r s t u-used r s t u
private def test (r s t u:ℕ):Bool:=if 2*s>r+1 ||2*u>t+1 ||r+t>22 ||a8 r s+a8 t u<57 then true
 else if 22*scale r s t u<used r s t u ||
   (r+t==22&&a9 r s t u != 0) then true
 else if a8 r s+a8 t u<62 then
  decide (scale r s t u<2*a9 r s t u\/upper r s+upper t u<57\/57<lower r s+lower t u)
 else decide (r+t=21/\am r s*am t u=scale r s t u/\(a9 r s t u=12\/a9 r s t u=88\/a9 r s t u=56\/a9 r s t u=20))
private def a7 (test:ℕ->Bool):ℕ->Bool
 | 0=>test 0
 | k+1=>test (k+1)&&a7 test k
private theorem ah {test:ℕ->Bool} {k:ℕ} (h:a7 test k=true)
  (j:ℕ) (hj:j≤k):test j=true:=by
 induction k with
 | zero=>
  have:j=0:=by omega
  subst j
  exact h
 | succ k ih=>
  rw [a7,Bool.and_eq_true] at h
  by_cases he:j=k+1
  ·exact he.symm▸h.1
  exact ih h.2 (by omega)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked:a7 (fun i=>a7 (fun j=>a7 (fun s=>a7 (fun u=>
   test (i+9) s (j+9) u) 7) 7) 4) 4=true:=by decide+kernel
theorem ee {r s t u:ℕ}
  (rl:9≤r) (rh:r≤13) (tl:9≤t) (th:t≤13)
  (sl:2*s≤r+1) (ul:2*u≤t+1) (rank:r+t≤22)
  (roots:57≤a8 r s+a8 t u)
  (mass:used r s t u≤22*scale r s t u)
  (full:r+t=22-> a9 r s t u=0)
  (a1:a8 r s+a8 t u<62->2*a9 r s t u≤ scale r s t u/\57≤upper r s+upper t u/\lower r s+lower t u≤57):r+t=21/\am r s*am t u=scale r s t u/\
  (a9 r s t u=12\/a9 r s t u=88\/a9 r s t u=56\/a9 r s t u=20):=by
 have hi:=ah checked (r-9) (by omega)
 have hj:=ah hi (t-9) (by omega)
 have hs:=ah hj s (by omega)
 have h:=ah hs u (by omega)
 rw [Nat.sub_add_cancel rl,Nat.sub_add_cancel tl] at h
 simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,gt_iff_lt] at h
 split_ifs at h
 ·omega
 ·omega
 ·have f:=a1 (by omega)
  simp only [decide_eq_true_eq] at h
  omega
 ·exact of_decide_eq_true h
end o.aF
namespace o.aF
open Finset
lemma dT {m:ℕ} (R:Finset (Fin 157)) (a b: ↥R->Fin m)
  (G:SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (hab: ∀r,a r≠b r)
  (dist: ∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (A B:Finset (Fin m)) (hu:A∪B=Finset.univ) (hd:Disjoint A B)
  (cross: ∀x y,G.Adj x y->(x∈A/\y∈B)\/(x∈B/\y∈A))
  (ax: ∀i, ∃r,i=a r\/i=b r)
  (lo: ∀x y,G.Adj x y->10≤G.degree x+G.degree y)
  (pos:0< m) (k N:ℕ) (hk:k+1=m)
  (high:N=57-> ∀x y,G.Adj x y->G.degree x+G.degree y≤11)
  (x:ℝ) (mass:x=(m:ℝ)-((A.card:ℝ)-B.card)^2/m):
  ∃s:ℕ,2*s≤k+1/\R.card≤a8 k s/\x*(den k s:ℝ)=num k s/\m=am k s/\(N=57->lower k s≤R.card/\R.card≤upper k s):=by
 suffices ordered: ∀L T:Finset (Fin m),L∪T=univ->Disjoint L T->(∀i j,G.Adj i j->(i∈L/\j∈T)\/(i∈T/\j∈L))->L.card≤T.card->x=(m:ℝ)-((L.card:ℝ)-T.card)^2/m->
   ∃s:ℕ,2*s≤k+1/\R.card≤a8 k s/\x*(den k s:ℝ)=num k s/\m=am k s/\(N=57->lower k s≤R.card/\R.card≤upper k s) by
  rcases le_total A.card B.card with h|h
  ·exact ordered A B hu hd cross h mass
  ·exact ordered B A ((union_comm _ _).trans hu) hd.symm
    (fun i j hij=>(cross i j hij).symm) h (by rw [mass,sub_sq_comm])
 intro L T union sep ab order hx
 obtain ⟨positive,edges,ay,aw⟩:=cC R a b G hab dist hG L T union sep ab order ax lo pos
 have size:=card_union_of_disjoint sep
 rw [union,card_univ,Fintype.card_fin] at size
 have a1:k+1-L.card=T.card:=by omega
 have c:R.card≤a8 k L.card:=by
  rwa [a8,if_neg positive.ne',a1]
 refine ⟨L.card,by omega,c,?_,?_,?_⟩
 ·rw [hx,den,num,if_neg positive.ne',if_neg positive.ne',a1,hk,sub_mul,div_mul_cancel₀ _ (by exact_mod_cast pos.ne':(m:ℝ)≠0),congrArg (fun n:ℕ=>(n:ℝ)) size]
  push_cast
  ring
 ·rw [am,if_neg positive.ne',hk]
 ·intro h
  obtain ⟨b1,a2⟩:=aw (high h)
  constructor
  ·unfold lower
   split
   ·exact ay (by omega) (by omega)
   ·exact Nat.zero_le _
  ·unfold upper
   split
   ·exact b1 (by omega)
   ·split
    ·exact a2 (by omega) (by omega)
    ·exact c
end o.aF
namespace o
open Finset
open scoped Classical
lemma cg {m:ℕ} (R:Finset (Fin 157)) (a b: ↥R->Fin m)
  (G:SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (hab: ∀r,a r≠b r)
  (dist: ∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (hd: ∀r∈R,inner ℝ (u r) (u r)=2)
  (deg: ∀r∈R,(R.filter fun s=>inner ℝ (u r) (u s)=1).card≤9)
  (gram: ∀r s: ↥R,inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):
  ∀x y,G.Adj x y->G.degree x+G.degree y≤11:=by
 let I (x:Fin m):=univ.filter fun r: ↥R=>x=a r\/x=b r
 have bound (x):G.degree x≤(I x).card:=by
  let f (s: ↥R):=if x=a s then b s else a s
  rw [<-G.card_neighborFinset_eq_degree]
  apply le_trans _ (card_image_le (s:=I x) (f:=f))
  apply card_le_card
  intro y hy
  obtain ⟨s,⟨hs,ht⟩|⟨hs,ht⟩⟩:=(hG x y).mp ((G.mem_neighborFinset _ _).mp hy)
  ·exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,.inl hs.symm⟩,
    by rw [show f s=b s from if_pos hs.symm,ht]⟩
  ·exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,.inr ht.symm⟩,
    by rw [show f s=a s from if_neg (fun h=>hab s (h.symm.trans ht.symm)),hs]⟩
 have main (r: ↥R):G.degree (a r)+G.degree (b r)≤11:=by
  let N:=R.filter fun s=>inner ℝ (u r.val) (u s)=1
  have nr:r.val∉N:=by
   intro h
   have eq:=(mem_filter.mp h).2
   rw [hd _ r.property] at eq
   norm_num at eq
  have both (s) (ha:s∈I (a r)) (hb:s∈I (b r)):s=r:=by
   by_contra ne
   apply dist r s (Ne.symm ne)
   rcases (mem_filter.mp ha).2 with h1|h1<;>rcases (mem_filter.mp hb).2 with h2|h2
   ·exact (hab r (h1.trans h2.symm)).elim
   ·rw [h1,h2]
   ·rw [h1,h2,pair_comm]
   ·exact (hab r (h1.trans h2.symm)).elim
  have a1:(I (a r)∩I (b r)).card≤1:=by
   apply card_le_one.mpr
   intro s hs t ht
   exact (both s (mem_inter.mp hs).1 (mem_inter.mp hs).2).trans
    (both t (mem_inter.mp ht).1 (mem_inter.mp ht).2).symm
  have sub:((I (a r))∪(I (b r))).image Subtype.val⊆insert r.val N:=by
   intro x hx
   obtain ⟨s,hs,rfl⟩:=mem_image.mp hx
   by_cases he:s=r
   ·exact mem_insert.mpr (.inl (congrArg Subtype.val he))
   refine mem_insert.mpr (.inr (mem_filter.mpr ⟨s.property, ?_⟩))
   rw [gram r s]
   let f (i:Fin m):=if i=a s\/i=b s then (1:ℝ) else 0
   have split: ∀i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*f i=
     (if i=a r then f i else 0)+(if i=b r then f i else 0):=by
    intro i
    by_cases ha:i=a r
    ·simp [ha,hab r]
    ·simp [ha,ite_mul]
   change (∑i,(if i=a r\/i=b r then (1:ℝ) else 0)*f i)=1
   simp_rw [split,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
   rcases mem_union.mp hs with ha|hb
   ·have hn: ¬(b r=a s\/b r=b s):=
     fun h=>he (both s ha (mem_filter.mpr ⟨mem_univ _,h⟩))
    rw [show f (a r)=1 from if_pos (mem_filter.mp ha).2,
      show f (b r)=0 from if_neg hn,add_zero]
   ·have hn: ¬(a r=a s\/a r=b s):=
     fun h=>he (both s (mem_filter.mpr ⟨mem_univ _,h⟩) hb)
    rw [show f (a r)=0 from if_neg hn,
      show f (b r)=1 from if_pos (mem_filter.mp hb).2,zero_add]
  have size:=card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective,card_insert_of_notMem nr] at size
  have upper:N.card≤9:=deg _ r.property
  have:=card_union_add_card_inter (I (a r)) (I (b r))
  have ha:=bound (a r)
  have hb:=bound (b r)
  omega
 intro x y h
 obtain ⟨r,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩:=(hG x y).mp h
 ·exact main r
 ·rw [add_comm];exact main r
end o
namespace o
open Finset
theorem cn (S:Finset (Finset (Fin 157))) (ab:S.card=135)
  (a2: ∀b∈S,b.card=13)
  (a1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (ax: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (ay:(univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)).card=57)
  {r:Fin 157} (hr:(S.filter (r∈ ·)).card=11):
  let b:=(univ.filter (fun s:Fin 157=>(S.filter (s∈ ·)).card=11/\s≠r/\ ∀L∈S,r∈L->s∉L)).card
  8≤b/\b≤9:=by
 let H:=univ.filter (fun y:Fin 157=>y≠r/\ ∀L∈S,r∈L->y∉L)
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 have b1: ∀x,d x≠1:=by
  intro x
  unfold d
  have:=ax x
  omega
 have eq: ∀x,d x=2↔(S.filter (x∈ ·)).card=11:=by
  intro x
  unfold d
  omega
 have roots:(univ.filter (fun x=>d x=2)).card=57:=by
  simp_rw [eq]
  exact ay
 have weight:=aR S ab a2 a1 r
 have count:=aE S a2 a1 r
 rw [hr] at weight count
 have aw:=aa.co d H b1
  (au S ab a2 a1) (aM S ab a2 a1)
  roots count weight (fun _ hy=>aQ S a2 a1 ax hy)
 have members:H.filter (fun y=>d y=2)=
   univ.filter (fun s:Fin 157=>(S.filter (s∈ ·)).card=11/\s≠r/\
    ∀L∈S,r∈L->s∉L):=by
  ext s
  simp only [H,mem_filter,mem_univ,true_and,eq]
  tauto
 rw [members] at aw
 exact aw
end o
namespace o
open Finset
open scoped Classical
lemma d5
  (S:Finset (Finset (Fin 157))) (a2:S.card=135)
  (ax: ∀b∈S,b.card=13)
  (ab: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (a1: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (b1: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (ay: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (R:Finset (Fin 157))
  (roots: ∀r∈R,(S.filter (r∈ ·)).card=11)
  (closed: ∀r∈R, ∀s:Fin 157,(S.filter (s∈ ·)).card=11->inner ℝ (u r) (u s)=1->s∈R)
  {m:ℕ} (a b: ↥R->Fin m)
  (G:SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (hab: ∀r,a r≠b r)
  (dist: ∀r s,r≠s->({a r,b r}:Finset (Fin m))≠{a s,b s})
  (hG: ∀x y,G.Adj x y↔ ∃r,(a r=x/\b r=y)\/(a r=y/\b r=x))
  (gram: ∀r s: ↥R,inner ℝ (u r.1) (u s.1)= ∑i:Fin m,(if i=a r\/i=b r then (1:ℝ) else 0)*(if i=a s\/i=b s then (1:ℝ) else 0)):(∀x y,G.Adj x y->10≤G.degree x+G.degree y)/\
  ((univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)).card=57->
   ∀x y,G.Adj x y->G.degree x+G.degree y≤11):=by
 have hd (r) (hr:r∈R):inner ℝ (u r) (u r)=2:=by
  rw [b1,roots r hr]
  norm_num
 have eq (r) (hr:r∈R):(R.filter fun s=>inner ℝ (u r) (u s)=1)=
   univ.filter (fun s:Fin 157=>(S.filter (s∈ ·)).card=11/\s≠r/\
    ∀L∈S,r∈L->s∉L):=by
  ext s
  simp only [mem_filter,mem_univ,true_and]
  constructor
  ·rintro ⟨hs,dot⟩
   have ne:s≠r:=by
    intro he
    rw [he,hd r hr] at dot
    norm_num at dot
   refine ⟨roots s hs,ne, ?_⟩
   by_contra b2
   rw [ay r s ne.symm,if_neg b2] at dot
   exact zero_ne_one dot
  ·rintro ⟨hs,ne,missing⟩
   have dot:inner ℝ (u r) (u s)=1:=by rw [ay r s ne.symm,if_pos missing]
   exact ⟨closed r hr s hs dot,dot⟩
 constructor
 ·refine bB R a b G dist hG u hd ?_ gram
  intro r hr
  rw [eq r hr]
  exact aS S a2 ax ab a1 (roots r hr)
 ·intro count
  refine cg R a b G hab dist hG u hd ?_ gram
  intro r hr
  rw [eq r hr]
  exact (cn S a2 ax ab a1 count (roots r hr)).2
end o
namespace o
open Finset aF
open scoped Classical
theorem dW
  (S:Finset (Finset (Fin 157))) (a2:S.card=135)
  (ay: ∀b∈S,b.card=13)
  (ax: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (a1: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (br: ∀x,u x∈V)
  (ab: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (b1: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (bn: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (c0:inner ℝ v0 v0=22)
  (hsum: ∑x,u x=(13:ℝ)•v0)
  (b2: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (lines: ∀L∈S, ∑x∈L,u x=v0)
  (bs: ¬aN V u v0)
  (R:Finset (Fin 157))
  (cl:ao u (univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)) R)
  (ne:R.Nonempty) (conn:ag u R):
  let k:=Module.finrank ℝ (a6 u R)
  let N:=(univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)).card
  ∃(s:ℕ) (l:Fin k->EuclideanSpace ℝ (Fin 157)),(∀i,l i∈a6 u R)/\(∀i x, ∃z:ℤ,inner ℝ (l i) (u x)=(z:ℝ))/\(Matrix.of fun i j=>inner ℝ (l i) (l j)).det=(am k s:ℝ)/\2*s≤k+1/\R.card≤a8 k s/\a5 (a6 u R) v0*(den k s:ℝ)=num k s/\
   (N=57->lower k s≤R.card/\R.card≤upper k s):=by
 intro k N
 have roots (r) (hr:r∈R):=(mem_filter.mp (cl.1 hr)).2
 have closed (r) (hr:r∈R) (s:Fin 157) (hs:(S.filter (s∈ ·)).card=11):=cl.2 r hr s (mem_filter.mpr ⟨mem_univ _,hs⟩)
 obtain ⟨m,a,b,G,d,hab,dist,c1,gram,gc,hG,mem,bz,cases⟩:=
  bm S a2 ay ax a1 V u v0 br ab b1 bn c0 hsum
   b2 R ne roots closed conn
 have nine:9≤k:=bU S a2 ay ax a1 V u v0 br ab b1 bn
  c0 hsum b2 lines bs R cl ne conn
 rcases cases with ⟨hk,det,mass,p,w,odd⟩|⟨hk,det,A,B,un,cb,mass,cross⟩
 ·change k=m at hk
  obtain ⟨f,mf,c6,gen,one,c5⟩:=bE S V u v0 br ab b1 bn R roots
   a b hab gram G hG gc p w odd
  have a0:=bx S a2 ay ax a1 V u v0 hsum b2 lines bs
   R a b (by omega) hab f mf c6 gen one c5
  have bound:R.card≤a8 k 0:=by
   simp only [a8,if_true,hk]
   omega
  refine ⟨0,fun i=>ae R u (d i),mem,bz,?_,by omega,bound,?_,?_⟩
  ·exact det.trans (by norm_num [am])
  ·change a5 (a6 u R) v0=(m:ℝ) at mass
   simp [den,num,mass,hk]
  ·intro _
   simpa [lower,upper] using bound
 ·change k+1=m at hk
  obtain ⟨lo,hi⟩:=d5 S a2 ay ax a1 u ab b1 R roots closed
   a b G hab dist hG gram
  obtain ⟨s,side,c3,proj,ca,c2⟩:=dT R a b G hab dist hG A B un cb cross
   c1 lo (by omega) k N hk hi _ mass
  refine ⟨s,fun i=>ae R u (d i),mem,bz,?_,side,c3,proj,c2⟩
  exact det.trans (congrArg Nat.cast ca)
end o
namespace ak
open Finset
end ak
namespace o
open Finset ak
set_option maxHeartbeats 1500000 in
theorem e8
  (S:Finset (Finset (Fin 157))) (a2:S.card=135)
  (ay: ∀b∈S,b.card=13)
  (ab: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (ax: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (br: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (bs: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (b1: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (hv:v0∈V) (c1:inner ℝ v0 v0=22)
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (w:EuclideanSpace ℝ (Fin 157)) (hw:w∈V)
  (proj:inner ℝ w v0=inner ℝ w w)
  (c0: ∀x,(S.filter (x∈ ·)).card=11->inner ℝ w (u x)=0)
  (low:(univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)).card<62):
  (univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)).card=57/\
  2*inner ℝ w w≤1:=by
 let d:=fun x:Fin 157=>13-(S.filter (x∈ ·)).card
 let X:=univ.filter (fun x=>3≤d x)
 let z:=fun x=>inner ℝ w (u x)
 let h:=inner ℝ w w
 have zero (x) (hx:x∉X):z x=0:=by
  have low:d x<3:=by simpa [X] using hx
  by_cases he:d x=0
  ·have hu:inner ℝ (u x) (u x)=0:=by
    rw [br,show 13-(S.filter (x∈ ·)).card=0 from he]
    norm_num
   unfold z
   rw [inner_self_eq_zero.mp hu,inner_zero_right]
  ·apply c0
   have:=ax x
   unfold d at*
   omega
 have sz: ∑x∈X,z x=13*h:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>zero x hx)]
  unfold z h
  rw [<-inner_sum,total,inner_smul_right,proj]
 have c2: ∑x∈X,(d x:ℝ)*z x=34*h:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>by rw [zero x hx,mul_zero])]
  have ht:=b1 v0 hv w hw
  rw [c1,real_inner_comm w v0,proj] at ht
  simp_rw [bs] at ht
  unfold d z h
  linarith
 have c3: ∑x∈X,z x^2=12*h+h^2:=by
  rw [sum_subset (subset_univ X) (fun x _ hx=>by simp [zero x hx])]
  unfold z h
  simp_rw [sq]
  rw [b1 w hw w hw,proj]
 have a1 (x):d x≤10/\d x≠1:=by
  refine ⟨az S a2 ay ab ax x, ?_⟩
  have:=ax x
  unfold d
  omega
 let a:=O d
 have total:2*a 2+mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10)=286:=by
  have h: ∑x,d x=286:=au S a2 ay ab
  have t:=ac d a1 (fun i=>i) rfl
  unfold mass a
  omega
 have a0:3*a 3+8*a 4+15*a 5+24*a 6+35*a 7+48*a 8+63*a 9+80*a 10=176:=by
  have h: ∑x,d x^2=748:=aH S a2 ay ab
  have t:=ac d a1 (fun i=>i^2) rfl
  change ∑x,d x^2= _ at t
  norm_num at t
  unfold mass at total
  unfold a at total⊢
  omega
 have roots:a 2=(univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)).card:=by
  unfold a O d
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and]
  omega
 rw [<-roots] at low⊢
 have a7:=aw a0 total
 unfold mass at total
 have b2:=a7 (by omega) (by omega) (by omega) (by omega)
 obtain ⟨eq,na,nb,rem⟩:=b2.2.2.2.2.1 low
 refine ⟨eq, ?_⟩
 have bn:X.card=57:=by
  have t:=ac d a1 (fun i=>if 3≤ i then 1 else 0) rfl
  rw [<-sum_filter,sum_const,smul_eq_mul,mul_one] at t
  norm_num at t
  unfold a at na nb rem
  unfold X
  omega
 have bz:(∑x∈X,d x)=172:=by
  have t:=ac d a1 (fun i=>if 3≤ i then i else 0) rfl
  rw [<-sum_filter] at t
  norm_num at t
  unfold a at na nb rem
  unfold X
  omega
 obtain ⟨ss,hd,hp,_,_⟩:=bj S a2 ay ab ax
 have bound:=projection X d z h real_inner_self_nonneg ss sz c2 c3 hp hd
 rw [bn,bz] at bound
 norm_num [den,det] at bound
 change 2*h≤1
 linarith only [bound]
end o
namespace o
open Finset
lemma e7
  (S:Finset (Finset (Fin 157))) (ay:S.card=135)
  (br: ∀b∈S,b.card=13)
  (b2: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (bn: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (b1: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (bs: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (ax: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (hv:v0∈V) (ab:inner ℝ v0 v0=22)
  (total: ∑x:Fin 157,u x=(13:ℝ)•v0)
  (bz: ∀x,u x∈V)
  (A B:Finset (Fin 157))
  (split:A∪B=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11))
  (a2: ∀x∈a6 u A, ∀y∈a6 u B,inner ℝ x y=0)
  (low:(A∪B).card<62):
  (A∪B).card=57/\2*(22-(a5 (a6 u A) v0+a5 (a6 u B) v0))≤1:=by
 let W:=a6 u A
 let T:=a6 u B
 have sub (R:Finset (Fin 157)):a6 u R≤V:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, _,rfl⟩
  exact bz x
 let p:=W.starProjection v0
 let q:=T.starProjection v0
 have hp:p∈W:=W.starProjection_apply_mem v0
 have hq:q∈T:=T.starProjection_apply_mem v0
 let d:=v0-(p+q)
 have a1 (x:EuclideanSpace ℝ (Fin 157)) (hx:x∈W⊔T):inner ℝ d x=0:=by
  obtain ⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.mp hx
  unfold d
  rw [inner_sub_left,inner_add_left,inner_add_right,inner_add_right,inner_add_right,a2 p hp z hz,real_inner_comm y q,a2 y hy q hq]
  rw [show inner ℝ p y=inner ℝ v0 y from ad W v0 y hy,
   show inner ℝ q z=inner ℝ v0 z from ad T v0 z hz]
  ring
 have residual:inner ℝ d d=22-(a5 W v0+a5 T v0):=by
  have pq:p+q∈W⊔T:=Submodule.mem_sup.mpr ⟨p,hp,q,hq,rfl⟩
  change inner ℝ d (v0-(p+q))= _
  rw [inner_sub_right,a1 _ pq,sub_zero]
  change inner ℝ (v0-(p+q)) v0=22-(inner ℝ p p+inner ℝ q q)
  rw [inner_sub_left,ab,inner_add_left,real_inner_comm v0 p,real_inner_comm v0 q]
  rw [show inner ℝ p p=inner ℝ v0 p from ad W v0 p hp,
   show inner ℝ q q=inner ℝ v0 q from ad T v0 q hq]
 have hd:d∈V:=V.sub_mem hv (V.add_mem (sub A hp) (sub B hq))
 have proj:inner ℝ d v0=inner ℝ d d:=by
  have pq:p+q∈W⊔T:=Submodule.mem_sup.mpr ⟨p,hp,q,hq,rfl⟩
  change _=inner ℝ d (v0-(p+q))
  rw [inner_sub_right,a1 _ pq,sub_zero]
 have roots (x) (hx:(S.filter (x∈ ·)).card=11):inner ℝ d (u x)=0:=by
  apply a1
  have mem:x∈A∪B:=by rw [split];exact mem_filter.mpr ⟨mem_univ _,hx⟩
  rcases mem_union.mp mem with h | h
  ·exact Submodule.mem_sup_left (Submodule.subset_span ⟨x,h,rfl⟩)
  ·exact Submodule.mem_sup_right (Submodule.subset_span ⟨x,h,rfl⟩)
 rw [split] at low⊢
 rw [<-residual]
 exact e8 S ay br b2 bn V u v0 b1 bs ax hv ab total d hd proj roots low
end o
namespace aa
open Matrix
section
variable {P:Type*} [Fintype P] [DecidableEq P]
lemma dg (n:Fintype.card P=157) (G:Matrix P P ℝ)
  (h: ∀i j,G i j=12*(if i=j then 1 else 0)+1):
  G.det=(13*12^78:ℝ)^2:=by
 have eq:G=(12:ℝ)•(1+replicateCol Unit (fun _:P=>(1:ℝ))*
   replicateRow Unit (fun _:P=>(1/12:ℝ))):=by
  ext i j
  rw [h,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply]
  simp [replicateCol,replicateRow]
  split<;>norm_num
 rw [eq,det_smul,det_one_add_replicateCol_mul_replicateRow,n]
 simp only [dotProduct,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
 norm_num
lemma d2 (G:Matrix P P ℝ)
  (h: ∀i j, ∃r:ℚ,G i j=(r:ℝ)):
  ∃q:ℚ,G.det=(q:ℝ):=by
 choose r hr using h
 let R:Matrix P P ℚ:=Matrix.of r
 have eq:G=(algebraMap ℚ ℝ).mapMatrix R:=by
  ext i j
  exact hr i j
 refine ⟨R.det,?_⟩
 rw [eq,<-RingHom.map_det]
 rfl
end
variable {I K P:Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype P] [DecidableEq P]
theorem cU (A:Matrix I P ℝ) (U:Matrix K P ℝ) (M:Matrix K K ℝ)
  (n:Fintype.card P=157) (size:Fintype.card I+Fintype.card K=157)
  (hA: ∀i j, ∃r:ℚ,A i j=(r:ℝ))
  (a1: ∀i j, ∃r:ℚ,(M*U) i j=(r:ℝ))
  (frame: ∀i j,(Aᵀ*A+Uᵀ*U) i j=12*(if i=j then 1 else 0)+1):
  ∃q:ℚ,(M*Mᵀ).det=(q:ℝ)^2:=by
 let e:I⊕K≃P:=Fintype.equivOfCardEq (by rw [Fintype.card_sum,size,n])
 let W:=fromRows A U
 let V:=W.submatrix id e
 let D:=fromBlocks (1:Matrix I I ℝ) 0 0 M
 have am:V.det^2=(13*12^78:ℝ)^2:=by
  have gram:Vᵀ*V=(Wᵀ*W).submatrix e e:=by
   ext i j
   simp only [mul_apply,transpose_apply,V,submatrix_apply,id_eq]
  rw [sq]
  calc
   _=(Vᵀ*V).det:=by rw [det_mul,det_transpose]
   _= _:=by
    rw [gram,det_submatrix_equiv_self]
    unfold W
    rw [transpose_fromRows,fromCols_mul_fromRows]
    exact dg n _ frame
 have dv:D*V=(fromRows A (M*U)).submatrix id e:=by
  have prod:D*V=(D*W).submatrix id e:=by
   ext i j
   simp only [mul_apply,V,submatrix_apply,id_eq]
  rw [prod]
  unfold D W
  rw [fromBlocks_mul_fromRows,Matrix.one_mul,Matrix.zero_mul,Matrix.zero_mul,add_zero,zero_add]
 obtain ⟨r,hr⟩:=d2 (D*V) (by
  rw [dv]
  intro i j
  cases i with
  | inl i=>exact hA i (e j)
  | inr i=>exact a1 i (e j))
 have hd:D.det=M.det:=by
  unfold D
  rw [det_fromBlocks_zero₂₁,det_one,one_mul]
 rw [det_mul,hd] at hr
 refine ⟨r/(13*12^78),?_⟩
 rw [det_mul,det_transpose,<-sq]
 push_cast
 rw [div_pow,<-hr,mul_pow,am]
 exact (mul_div_cancel_right₀ _ (by positivity)).symm
theorem bw (x:ℝ) (h: ∃q:ℚ,x=(q:ℝ)^2)
  (a1:x=12\/x=88\/x=56\/x=20):False:=by
 obtain ⟨q,rfl⟩:=h
 have check (n:ℕ) (hn:(q:ℝ)^2=n):IsSquare (n:ℚ):=by
  have eq:q^2=(n:ℚ):=by exact_mod_cast hn
  exact ⟨q,by rw [<-eq,sq]⟩
 rcases a1 with a|a|a|a
 ·have:=check 12 (by simpa using a)
  norm_num at this
 ·have:=check 88 (by simpa using a)
  norm_num at this
 ·have:=check 56 (by simpa using a)
  norm_num at this
 ·have:=check 20 (by simpa using a)
  norm_num at this
omit [DecidableEq P]
theorem cD (B:Matrix I P ℝ) (C:Matrix K P ℝ)
  (a1:B*Cᵀ=0):
  ((fromRows B C)*(fromRows B C)ᵀ).det=(B*Bᵀ).det*(C*Cᵀ).det:=by
 rw [transpose_fromRows,fromRows_mul_fromCols,a1,det_fromBlocks_zero₁₂]
theorem eA (B:Matrix I P ℝ) (v:Matrix Unit P ℝ)
  (c:Matrix Unit I ℝ) (w:Matrix Unit P ℝ)
  (residual:w=v-c*B) (a1:B*wᵀ=0):
  ((fromRows B v)*(fromRows B v)ᵀ).det=(B*Bᵀ).det*(w*wᵀ) () ():=by
 let D:=fromBlocks (1:Matrix I I ℝ) 0 (-c) (1:Matrix Unit Unit ℝ)
 have d:D.det=1:=by
  unfold D
  rw [det_fromBlocks_zero₁₂,det_one,det_one,one_mul]
 have change:D*fromRows B v=fromRows B w:=by
  unfold D
  rw [fromBlocks_mul_fromRows,Matrix.one_mul,Matrix.zero_mul,add_zero,Matrix.neg_mul,Matrix.one_mul,add_comm,<-sub_eq_add_neg,<-residual]
 have h:=cD B w a1
 rw [det_unique (w*wᵀ),<-change,transpose_mul,Matrix.mul_assoc,<-Matrix.mul_assoc (fromRows B v),det_mul,det_mul,det_transpose,d,one_mul,mul_one] at h
 exact h
end aa
namespace o.aF
lemma ei {r s t u a b:ℕ} {x y:ℝ}
  (rl:9≤r) (rh:r≤13) (tl:9≤t) (th:t≤13)
  (sl:2*s≤r+1) (ul:2*u≤t+1) (rank:r+t≤22)
  (roots:57≤a+b) (ca:a≤a8 r s) (cb:b≤a8 t u)
  (mx:x*(den r s:ℝ)=num r s) (my:y*(den t u:ℝ)=num t u)
  (mass:x+y≤22) (full:r+t=22->x+y=22)
  (b1:a+b<62->a+b=57/\2*(22-(x+y))≤1)
  (da:a+b=57->lower r s≤a/\a≤upper r s)
  (db:a+b=57->lower t u≤b/\b≤upper t u)
  (square:r+t=21-> ∃q:ℚ,(am r s:ℝ)*(am t u:ℝ)*(22-(x+y))=(q:ℝ)^2):False:=by
 have ab:(used r s t u:ℝ)=(x+y)*(scale r s t u:ℝ):=by
  unfold used scale
  push_cast
  rw [<-mx,<-my]
  ring
 have nonneg:0≤(scale r s t u:ℝ):=Nat.cast_nonneg _
 have a2:used r s t u≤22*scale r s t u:=by
  have h:=mul_le_mul_of_nonneg_right mass nonneg
  rw [<-ab] at h
  exact_mod_cast h
 have a1:(a9 r s t u:ℝ)=(scale r s t u:ℝ)*(22-(x+y)):=by
  unfold a9
  rw [Nat.cast_sub a2,Nat.cast_mul,ab]
  push_cast
  ring
 have complete (h:r+t=22):a9 r s t u=0:=by
  rw [full h,sub_self,mul_zero] at a1
  exact_mod_cast a1
 have small (h:a8 r s+a8 t u<62):2*a9 r s t u≤ scale r s t u/\57≤upper r s+upper t u/\
   lower r s+lower t u≤57:=by
  obtain ⟨eq,residual⟩:=b1 (by omega)
  have l:=da eq
  have k:=db eq
  refine ⟨?_,by omega,by omega⟩
  have bound:=mul_le_mul_of_nonneg_left residual nonneg
  rw [mul_left_comm,<-a1,mul_one] at bound
  exact_mod_cast bound
 obtain ⟨size,ax,ay⟩:=ee rl rh tl th sl ul rank
  (by omega) a2 complete small
 apply aa.bw _ (square size)
 rw [<-Nat.cast_mul,ax,<-a1]
 exact_mod_cast ay
end o.aF
namespace o
open Finset Matrix
lemma cP (S:Finset (Finset (Fin 157)))
  (ax: ∀b∈S,b.card=13)
  (a1: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (ab: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (ay: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0):
  ∃A:Matrix ↥S (Fin 157) ℝ,(∀i j, ∃r:ℚ,A i j=(r:ℝ))/\ ∀i j,(Aᵀ*A) i j+inner ℝ (u i) (u j)=12*(if i=j then 1 else 0)+1:=by
 let A:Matrix ↥S (Fin 157) ℝ:=Matrix.of fun L i=>if i∈L.val then 1 else 0
 refine ⟨A, ?_, ?_⟩
 ·intro L i
  exact ⟨if i∈L.val then 1 else 0,by by_cases h:i∈L.val<;>simp [A,h]⟩
 intro i j
 have count:(Aᵀ*A) i j=((S.filter (fun L=>i∈L/\j∈L)).card:ℝ):=by
  rw [Matrix.mul_apply,card_filter,Nat.cast_sum,<-S.sum_attach]
  apply sum_congr (by simp)
  intro L _
  simp only [A,transpose_apply,of_apply]
  by_cases hi:i∈L.val<;>by_cases hj:j∈L.val<;>simp [hi,hj]
 rw [count]
 by_cases hij:i=j
 ·subst j
  rw [ab,Nat.cast_sub (ai S ax a1 i)]
  simp only [and_self,if_true]
  push_cast
  ring
 rw [ay i j hij,if_neg hij]
 by_cases h: ∀L∈S,i∈L->j∉L
 ·have empty:S.filter (fun L=>i∈L/\j∈L)= ∅ :=by
   apply filter_eq_empty_iff.mpr
   exact fun L hL a2=>h L hL a2.1 a2.2
  rw [if_pos h,empty]
  simp
 rw [if_neg h]
 push Not at h
 obtain ⟨L,hL,hi,hj⟩:=h
 have one:(S.filter (fun L=>i∈L/\j∈L)).card=1:=by
  refine card_eq_one_iff_existsUnique.mpr ⟨L,mem_filter.mpr ⟨hL,hi,hj⟩, ?_⟩
  intro K hK
  obtain ⟨hk,ki,kj⟩:=mem_filter.mp hK
  by_contra ne
  have uniq:=card_eq_one_iff_existsUnique.mp (a1 K hk L hL ne)
  exact hij (uniq.unique (mem_inter.mpr ⟨ki,hi⟩) (mem_inter.mpr ⟨kj,hj⟩))
 simp [one]
end o
namespace o
open Finset Matrix
theorem bF {K:Type} [Fintype K] [DecidableEq K]
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (dim:Module.finrank ℝ V=22) (hu: ∀x,u x∈V)
  (diag: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (off: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (size:Fintype.card K=22)
  (w:K->EuclideanSpace ℝ (Fin 157)) (hw: ∀i,w i∈V)
  (hi: ∀i x, ∃z:ℤ,inner ℝ (w i) (u x)=(z:ℝ)):
  ∃q:ℚ,(Matrix.of fun i j=>inner ℝ (w i) (w j)).det=(q:ℝ)^2:=by
 classical
 obtain ⟨A,ha,a1⟩:=cP S hs hm u diag off
 let e:Fin (Module.finrank ℝ V)≃K:=Fintype.equivOfCardEq (by simp [dim,size])
 let b:=(stdOrthonormalBasis ℝ V).reindex e
 let M:Matrix K K ℝ:=Matrix.of fun i j=>inner ℝ (w i) (b j:EuclideanSpace ℝ (Fin 157))
 let U:Matrix K (Fin 157) ℝ:=Matrix.of fun i j=>inner ℝ (b i:EuclideanSpace ℝ (Fin 157)) (u j)
 have parse (x y:EuclideanSpace ℝ (Fin 157)) (hx:x∈V) (hy:y∈V):
   (∑i,inner ℝ x (b i:EuclideanSpace ℝ (Fin 157))*inner ℝ (b i:EuclideanSpace ℝ (Fin 157)) y)=inner ℝ x y:=b.sum_inner_mul_inner ⟨x,hx⟩ ⟨y,hy⟩
 have prod (i j):(M*U) i j=inner ℝ (w i) (u j):=by
  rw [Matrix.mul_apply]
  exact parse _ _ (hw i) (hu j)
 have mu (i j): ∃q:ℚ,(M*U) i j=(q:ℝ):=by
  obtain ⟨k,hk⟩:=hi i j
  exact ⟨k,by rw [prod,hk];simp⟩
 have frame (i j):(Aᵀ*A+Uᵀ*U) i j=12*(if i=j then 1 else 0)+1:=by
  rw [<-a1 i j,Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply,Matrix.transpose_apply,U,Matrix.of_apply,real_inner_comm (u i) _]
  exact parse _ _ (hu i) (hu j)
 have eq:(Matrix.of fun i j=>inner ℝ (w i) (w j))=M*Mᵀ:=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,M,Matrix.of_apply,real_inner_comm _ (w j)]
  exact (parse _ _ (hw i) (hw j)).symm
 rw [eq]
 exact aa.cU A U M (by simp) (by simp [size,hc]) ha mu frame
end o
namespace o
open Finset
lemma dX {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {I:Type} [Fintype I] [DecidableEq I]
  (W:Submodule ℝ E) (r:I->E) (mem: ∀i,r i∈W)
  (dim:Module.finrank ℝ W=Fintype.card I)
  (det:(Matrix.of fun i j=>inner ℝ (r i) (r j)).det≠0)
  (x:E) (hx:x∈W): ∃c:I->ℝ,x= ∑i,c i•r i:=by
 let T:(I->ℝ)→ₗ[ℝ] E:=
  {toFun:=fun c=> ∑i,c i•r i
   map_add':=by intros;simp [add_smul,sum_add_distrib]
   map_smul':=by intros;simp [smul_sum,mul_smul]}
 have ker:LinearMap.ker T= ⊥ :=by
  apply eq_bot_iff.mpr
  intro c hc
  change c=0
  apply Matrix.eq_zero_of_mulVec_eq_zero det
  change (∑i,c i•r i)=0 at hc
  ext i
  have h:=congrArg (fun y=>inner ℝ (r i) y) hc
  simpa only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply,inner_sum,real_inner_smul_right,inner_zero_right,mul_comm] using h
 have sub:LinearMap.range T≤W:=by
  rintro _ ⟨c,rfl⟩
  exact W.sum_mem fun i _=>W.smul_mem (c i) (mem i)
 have rank:=T.finrank_range_add_finrank_ker
 rw [ker,Module.finrank_pi,<-dim] at rank
 have full:=Submodule.eq_of_le_of_finrank_eq sub (by simpa using rank)
 rw [<-full] at hx
 obtain ⟨c,hc⟩:=hx
 exact ⟨c,hc.symm⟩
end o
namespace o
open Matrix
lemma ds {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I:Type} [Fintype I] [DecidableEq I] (r:I->E) (v d:E) (c:I->ℝ)
  (res:d=v- ∑i,c i•r i) (a1: ∀i,inner ℝ (r i) d=0):
  let w:I⊕Unit->E:=Sum.elim r (fun _=>v)
  (Matrix.of fun i j=>inner ℝ (w i) (w j)).det=
   (Matrix.of fun i j=>inner ℝ (r i) (r j)).det*inner ℝ d d:=by
 intro w
 let M:=Matrix.of fun i j=>inner ℝ (w i) (w j)
 let C:Matrix I Unit ℝ:=Matrix.of fun i _=> -c i
 let T:Matrix (I⊕Unit) (I⊕Unit) ℝ:=fromBlocks 1 C 0 1
 have ht:T.det=1:=by simp [T]
 have last (x:E):(∑i,inner ℝ x (r i)* -c i)+inner ℝ x v=inner ℝ x d:=by
  rw [res,inner_sub_right,inner_sum]
  simp_rw [inner_smul_right,mul_neg,fun i=>mul_comm (inner ℝ x (r i)) (c i)]
  rw [Finset.sum_neg_distrib]
  ring
 have hv:inner ℝ v d=inner ℝ d d:=by
  conv_rhs=>lhs;rw [res]
  rw [inner_sub_left,sum_inner]
  simp [inner_smul_left,a1]
 let A:=Matrix.of fun i j=>inner ℝ (r i) (r j)
 let B:Matrix Unit I ℝ:=Matrix.of fun _ j=>inner ℝ v (r j)
 let D:Matrix Unit Unit ℝ:=Matrix.of fun _ _=>inner ℝ d d
 have prod:M*T=fromBlocks A 0 B D:=by
  ext (i|i) (j|j)<;>
   simp [M,T,A,B,C,D,w,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  ·simpa [a1] using last (r i)
  ·simpa [hv] using last v
 change M.det=A.det*inner ℝ d d
 rw [<-mul_one M.det,<-ht,<-det_mul,prod,det_fromBlocks_zero₁₂,det_unique D]
 rfl
end o
namespace o
open Finset Matrix
theorem bA {I J:Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (dim:Module.finrank ℝ V=22) (hu: ∀x,u x∈V)
  (diag: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (off: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (v:EuclideanSpace ℝ (Fin 157)) (hv:v∈V) (vv:inner ℝ v v=22)
  (vu: ∀x,inner ℝ v (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (W T:Submodule ℝ (EuclideanSpace ℝ (Fin 157))) (hw:W≤V) (ht:T≤V)
  (a1: ∀x∈W, ∀y∈T,inner ℝ x y=0)
  (l:I->EuclideanSpace ℝ (Fin 157)) (r:J->EuclideanSpace ℝ (Fin 157))
  (ml: ∀i,l i∈W) (mr: ∀i,r i∈T)
  (il: ∀i x, ∃z:ℤ,inner ℝ (l i) (u x)=(z:ℝ))
  (ir: ∀i x, ∃z:ℤ,inner ℝ (r i) (u x)=(z:ℝ))
  (dl:Module.finrank ℝ W=Fintype.card I) (dr:Module.finrank ℝ T=Fintype.card J)
  (size:Fintype.card I+Fintype.card J=21\/Fintype.card I+Fintype.card J=22):
  let H:=22-(a5 W v+a5 T v)
  ∃q:ℚ,(Matrix.of fun i j=>inner ℝ (l i) (l j)).det*
   (Matrix.of fun i j=>inner ℝ (r i) (r j)).det*
   (if Fintype.card I+Fintype.card J=21 then H else 1)=(q:ℝ)^2:=by
 let L:=Matrix.of fun i j=>inner ℝ (l i) (l j)
 let R:=Matrix.of fun i j=>inner ℝ (r i) (r j)
 let f:I⊕J->EuclideanSpace ℝ (Fin 157):=Sum.elim l r
 let B:=Matrix.of fun i j=>inner ℝ (f i) (f j)
 have prod:B.det=L.det*R.det:=by
  have eq:B=Matrix.fromBlocks L 0 0 R:=by
   ext i j
   cases i<;>cases j
   ·rfl
   ·exact a1 _ (ml _) _ (mr _)
   ·unfold B
    simp only [f,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
    rw [real_inner_comm];exact a1 _ (ml _) _ (mr _)
   ·rfl
  rw [eq,Matrix.det_fromBlocks_zero₁₂]
 have mf (i):f i∈W⊔T:=by
  cases i with
  | inl x=>exact Submodule.mem_sup_left (ml x)
  | inr x=>exact Submodule.mem_sup_right (mr x)
 have integral (i x): ∃z:ℤ,inner ℝ (f i) (u x)=(z:ℝ):=by
  cases i with
  | inl i=>exact il i x
  | inr i=>exact ir i x
 have sub:W⊔T≤V:=sup_le hw ht
 dsimp only
 change ∃q:ℚ,L.det*R.det* _= _
 rw [<-prod]
 rcases size with size|size
 swap
 ·rw [if_neg (by omega),mul_one]
  exact bF S hc hs hm V u dim hu diag off (by rw [Fintype.card_sum,size])
   f (fun i=>sub (mf i)) integral
 rw [if_pos size]
 by_cases zero:B.det=0
 ·exact ⟨0,by simp [zero]⟩
 have ab:Disjoint W T:=Submodule.disjoint_def.mpr fun x hx hy=>
  inner_self_eq_zero.mp (a1 x hx x hy)
 have rank:=Submodule.finrank_sup_add_finrank_inf_eq W T
 rw [ab.eq_bot,finrank_bot,add_zero,dl,dr,<-Fintype.card_sum] at rank
 let p:=W.starProjection v
 let q:=T.starProjection v
 have hp:p∈W:=W.starProjection_apply_mem v
 have hq:q∈T:=T.starProjection_apply_mem v
 let d:=v-(p+q)
 have a2 (x:EuclideanSpace ℝ (Fin 157)) (hx:x∈W⊔T):inner ℝ d x=0:=by
  obtain ⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.mp hx
  unfold d
  rw [inner_sub_left,inner_add_left,inner_add_right,inner_add_right,inner_add_right,a1 p hp z hz,real_inner_comm y q,a1 y hy q hq]
  rw [show inner ℝ p y=inner ℝ v y from ad W v y hy,
   show inner ℝ q z=inner ℝ v z from ad T v z hz]
  ring
 have residual:inner ℝ d d=22-(a5 W v+a5 T v):=by
  have pq:p+q∈W⊔T:=Submodule.mem_sup.mpr ⟨p,hp,q,hq,rfl⟩
  change inner ℝ d (v-(p+q))= _
  rw [inner_sub_right,a2 _ pq,sub_zero]
  change inner ℝ (v-(p+q)) v=22-(inner ℝ p p+inner ℝ q q)
  rw [inner_sub_left,vv,inner_add_left,real_inner_comm v p,real_inner_comm v q]
  rw [show inner ℝ p p=inner ℝ v p from ad W v p hp,
   show inner ℝ q q=inner ℝ v q from ad T v q hq]
 obtain ⟨c,hc'⟩:=dX (W⊔T) f mf rank zero (p+q)
  (Submodule.mem_sup.mpr ⟨p,hp,q,hq,rfl⟩)
 have adj:=ds f v d c (by unfold d;rw [hc'])
  (fun i=>by rw [real_inner_comm];exact a2 _ (mf i))
 rw [<-residual]
 change ∃t:ℚ,(Matrix.of fun i j=>inner ℝ (f i) (f j)).det*inner ℝ d d= _
 dsimp only at adj
 rw [<-adj]
 apply bF S hc hs hm V u dim hu diag off (by simp [size])
 ·rintro (i|i)
  ·exact sub (mf i)
  ·exact hv
 ·rintro (i|i) x
  ·exact integral i x
  ·exact ⟨((13-(S.filter (x∈ ·)).card:ℕ):ℤ),by simpa using vu x⟩
theorem ez {I J:Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (S:Finset (Finset (Fin 157))) (hc:S.card=135)
  (hs: ∀b∈S,b.card=13)
  (hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (dim:Module.finrank ℝ V=22) (hu: ∀x,u x∈V)
  (diag: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (off: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (v:EuclideanSpace ℝ (Fin 157)) (hv:v∈V) (vv:inner ℝ v v=22)
  (vu: ∀x,inner ℝ v (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (W T:Submodule ℝ (EuclideanSpace ℝ (Fin 157))) (hw:W≤V) (ht:T≤V)
  (b1: ∀x∈W, ∀y∈T,inner ℝ x y=0)
  (l:I->EuclideanSpace ℝ (Fin 157)) (r:J->EuclideanSpace ℝ (Fin 157))
  (ml: ∀i,l i∈W) (mr: ∀i,r i∈T)
  (il: ∀i x, ∃z:ℤ,inner ℝ (l i) (u x)=(z:ℝ))
  (ir: ∀i x, ∃z:ℤ,inner ℝ (r i) (u x)=(z:ℝ))
  (dl:Module.finrank ℝ W=Fintype.card I) (dr:Module.finrank ℝ T=Fintype.card J)
  (size:Fintype.card I+Fintype.card J=21)
  (m n:ℕ) (a b:ℝ)
  (ax:(Matrix.of fun i j=>inner ℝ (l i) (l j)).det=(m:ℝ))
  (ay:(Matrix.of fun i j=>inner ℝ (r i) (r j)).det=(n:ℝ))
  (a2:a5 W v=(m:ℝ)-a^2/m)
  (ab:a5 T v=(n:ℝ)-b^2/n)
  (pair:(m=10/\n=13/\ |a| =2/\ |b| =3)\/(m=10/\n=13/\ |a| =4/\ |b| =1)\/(m=11/\n=12/\ |a| =1/\ |b| =4)\/(m=11/\n=12/\ |a| =3/\ |b| =2)):False:=by
 have a1:=bA S hc hs hm V u dim hu diag off v hv vv vu W T hw ht b1
  l r ml mr il ir dl dr (.inl size)
 dsimp only at a1
 rw [if_pos size,ax,ay,a2,ab,<-sq_abs a,<-sq_abs b] at a1
 apply aa.bw _ a1
 rcases pair with ⟨rfl,rfl,ha,hb⟩|⟨rfl,rfl,ha,hb⟩|⟨rfl,rfl,ha,hb⟩|⟨rfl,rfl,ha,hb⟩<;>
  norm_num [ha,hb]
end o
namespace o
open Finset
open scoped Classical
theorem c9
  (S:Finset (Finset (Fin 157))) (a1:S.card=135)
  (ab: ∀b∈S,b.card=13)
  (a2: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1)
  (ay: ∀p:Fin 157,(S.filter (p∈ ·)).card≠12)
  (V:Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
  (u:Fin 157->EuclideanSpace ℝ (Fin 157))
  (v0:EuclideanSpace ℝ (Fin 157))
  (ax: ∀x,u x∈V)
  (b1: ∀x,inner ℝ (u x) (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (bs: ∀x y,x≠y->inner ℝ (u x) (u y)=if (∀L∈S,x∈L->y∉L) then 1 else 0)
  (b2: ∀x,inner ℝ v0 (u x)=((13-(S.filter (x∈ ·)).card:ℕ):ℝ))
  (bn:inner ℝ v0 v0=22)
  (hsum: ∑x,u x=(13:ℝ)•v0)
  (br: ∀w∈V, ∀w'∈V, ∑x:Fin 157,inner ℝ w (u x)*inner ℝ w' (u x)=12*inner ℝ w w'+inner ℝ w v0*inner ℝ w' v0)
  (lines: ∀L∈S, ∑x∈L,u x=v0)
  (dim:Module.finrank ℝ V=22) (hv:v0∈V)
  (cy: ¬ag u (univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11))):
  aN V u v0:=by
 by_contra c0
 obtain ⟨A,B,split,c2,na,nb,ca,cb,c6,cj,c1,⟨ra,ua⟩,⟨rb,ub⟩,rank,mass,full⟩:=
  dc S a1 ab a2 ay V u v0 ax b1 bs b2 bn hsum br
   lines c0 dim hv cy
 have data:=dW S a1 ab a2 ay V u v0 ax b1 bs b2 bn
  hsum br lines c0
 obtain ⟨s,l,ml,il,cr,sl,c3,mx,da⟩:=data A ca na c6
 obtain ⟨t,r,mr,ir,cx,tl,c5,my,db⟩:=data B cb nb cj
 have count:=congrArg Finset.card split
 rw [card_union_of_disjoint c2] at count
 have roots:=bl S a1 ab a2 ay
 rw [<-count] at roots
 refine aF.ei ra ua rb ub sl tl rank roots c3 c5 mx my mass full ?_
  (fun h=>da (count.symm.trans h)) (fun h=>db (count.symm.trans h)) ?_
 ·intro low
  have a9:=e7 S a1 ab a2 ay V u v0 b1 b2 br hv bn
   hsum ax A B split c1
  rw [card_union_of_disjoint c2] at a9
  exact a9 low
 ·intro size
  have sub (X:Finset (Fin 157)):a6 u X≤V:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨x,_,rfl⟩
   exact ax x
  have bz:=bA S a1 ab a2 V u dim ax b1 bs v0 hv bn b2
   _ _ (sub A) (sub B) c1 l r ml mr il ir (Fintype.card_fin _).symm
   (Fintype.card_fin _).symm (.inl (by simp only [Fintype.card_fin];exact size))
  dsimp only at bz
  rw [cr,cx,Fintype.card_fin,Fintype.card_fin,if_pos size] at bz
  exact bz
end o
open Finset o
theorem ek:OMA.aO.H2:=by
 intro S hc hs meet hn conn
 classical
 let R:=univ.filter (fun x:Fin 157=>(S.filter (x∈ ·)).card=11)
 have hm: ∀b∈S, ∀c∈S,b≠c->(b∩c).card=1:=
  fun _ hb _ hd h=>aZ meet hb hd h
 have extend (N:Finset (Fin 157)) (size:N.card=13) (cross: ∀L∈S,(N∩L).card=1):
   ∃T:Finset (Finset (Fin 157)),S⊆T/\T.card=136/\(∀b∈T,b.card=13)/\ ∀b∈T, ∀c∈T,b≠c-> ∃! x,x∈b/\x∈c:=by
  have ay:N∉S:=by
   intro mem
   have b2:=cross N mem
   rw [inter_self,size] at b2
   omega
  refine ⟨insert N S,subset_insert _ _, ?_, ?_, ?_⟩
  ·rw [card_insert_of_notMem ay,hc]
  ·intro b hb
   rcases mem_insert.mp hb with rfl | hb
   ·exact size
   ·exact hs b hb
  ·intro b hb c hd h
   rcases mem_insert.mp hb with rfl | ab<;>rcases mem_insert.mp hd with rfl | ax
   ·exact absurd rfl h
   ·simpa using card_eq_one_iff_existsUnique.mp (cross c ax)
   ·have eq:=cross b ab
    rw [inter_comm] at eq
    simpa using card_eq_one_iff_existsUnique.mp eq
   ·exact meet b ab c ax h
 obtain ⟨V,u,v,dim,hu,hv,diag,off,lines,total,vu,vv,a1⟩:=b4 S hc hs hm
 have b1: ¬ag u R:=by
  intro connected
  apply conn
  intro A B eq a2 common
  apply connected A B eq a2
  intro x hx y hy
  have ne:x≠y:=fun e=>disjoint_left.mp a2 hx (e.symm▸hy)
  obtain ⟨L,hL,bn,br⟩:=common x hx y hy
  rw [off x y ne,if_neg (fun h=>h L hL bn br)]
 obtain ⟨w,hw,h1,h2,h3⟩:=c9 S hc hs hm hn V u v hu diag off vu vv
  total a1 lines dim hv b1
 obtain ⟨N,sz,cross⟩:=aP S V u v lines total a1 w hw h1 h2 h3
 exact extend N sz cross
end
theorem OMA.solution:OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1.H2:=OMA.aO.main ej ek
