import OMAStatements.S_oeis_a259782
import Mathlib
open Nat renaming rec->í,mod_eq_of_lt->Ã,card->L,dist->K,lt_irrefl->ě,card_congr->R,card_sum->ñ,dist_comm->Ĝ,card_eq_fintype_card->Â,ofDigits->Ö,add_comm->ó,ofDigits_cons->Ò,add_mul_mod_self_left->Ñ,le_of_not_gt->Õ,shiftLeft_eq -> g,testBit_or->Ė,testBit_shiftLeft->Ú,mod_lt->v,testBit_eq_decide_div_mod_eq->Æ,div_div_eq_div_mul -> r,mod_mul_right_div_self->À,le_div_iff_mul_le->Û,eq_of_testBit_eq->x,zero_testBit->Ć,mod_add_div->Ď,mul_add->Ĭ,testBit_two_pow_mul_add->Ï,testBit_add_one->å,testBit_and->n,mul_assoc->Ğ,shiftRight_eq_div_pow->Á,testBit_xor->Ì,mul_comm->õ,div_one->ĭ,mul_le_mul->Ę,castRingHom->Đ,add_le_add->ã,succ_add->ø,pow_succ'->è,mod_mul_right_mod->È,add_assoc->ğ,add_sub_of_le->ù,div_le_self->đ
open List renaming range->E,finRange->h,map_cons->Ä,foldl_cons->k,mem_cons_of_mem->á,map_append->Č,ofFn->ą,map_map->Ħ
open Matrix renaming of->I,of_apply->Ĉ
open Finset renaming mul_sum->Ü,sum_congr->y,sum_eq_single->É,sum_eq_zero->é,sum_apply->ú,sum_erase_add->Ý,mem_univ->ċ,range->ģ,mem_filter->ð,mem_union->ý,mem_insert->t,mem_insert_of_mem->Ô,insert_erase->ä,univ->Ĩ,sum_le_sum->ö
open Fin renaming ext->Q,val->P,natAdd->ı,reduceAdd->Ó,reduceSub->Ě,sum_univ_succ->î,val_add->ħ,addCases->Í,addCases_left->ï,addCases_right->ê,cases->ĺ,val_succ->Ĥ,val_castSucc->þ
open Pi renaming single->ġ,zero_apply->ç,add_apply->Î
open RingHom renaming map_det->ĉ
open Int renaming castRingHom->Ê,cast_natCast->û
open Function renaming update->M,update_of_ne->N,comp_apply->m,update_self->l,Bijective->Ĳ,Injective->w,comp_def->Ĺ,iterate_succ_apply'->ď,iterate_zero_apply->Ĕ,iterate_succ_apply->ĕ
open Ne renaming symm->z
open Bool renaming toNat_true->Ċ,toNat_false->ü,eq_iff_iff->p,not_eq_true'->Å,eq_false_iff->f,eq_true_of_not_eq_false->Ë,and_eq_true -> o
open Eq renaming symm->ł
open Subtype renaming ext->H
open Or renaming inl->B,inr->F
open False renaming elim->Ð
open Prod renaming fst->Þ,snd->ß,ext->ľ
open Equiv renaming sumCompl->à,Perm->ë,ofBijective->ò,swap->ė
open Set renaming mem_setOf_eq->ÿ
open Classical renaming choose->Ā,choose_spec->Ç
open Fintype renaming card_of_subtype->Ģ,card_coe->Ļ,card_fin->ā,card_fun->ļ,card_bool->ĸ,ofFinite->Ă,equivFin->ă,card->Ń,sum_equiv->ô
open Module renaming End->e
open LinearMap renaming id->ń,comp_apply->ĩ,ker->ŀ,det->Ł,det_toMatrix->ĥ,charpoly_toMatrix->ē,aeval_self_charpoly->ć,charpoly_monic->ĝ,add_apply->į,sum_apply->İ,smul_apply->Ī,zero_apply->ī,proj->Ŀ,charpoly_natDegree->č
open Polynomial renaming aeval->Ľ,aeval_X->ĳ,aeval_C->Ĵ,map_mul->ì,map_add->ĵ,map_one->Ķ,coeff_map->Ù,finsetSum_coeff->Ē,coeff_monomial->ę,X_pow_dvd_iff->Ġ,natDegree_le_of_dvd->æ,natDegree_mul_le_of_le->Ø,coeff_divX->ķ,eval_mul->Į,eval->A
open Algebra renaming algebraMap_eq_smul_one->Ą
open ZMod renaming val_lt->â
noncomputable abbrev d:=Finset
section
namespace OMA.bc
open OMA.S_oeis_a259782 (sequence)
open Matrix
def H1:Prop:=
 let an:=fun(w p n:ℕ)=>í w (fun k a=>a||| (a<<<(3*(p<<<k)))) n
 let span:=fun(s:ℕ)=>(1<<<(3*s))-1
 let mask:=fun(i:ℕ)=>let s:=1<<<i;an ((span s)<<<(3*s)) (2*s) (18-(i+1))
 let full:=span 262144
 let ones:=an 1 1 18
 let h9:=(E 17).reverse.map fun i=>
   let a:=mask i;let b:=mask (i+1)
   (full^^^(a^^^b),a&&&(full^^^b),b&&&(full^^^a),1<<<i)
 let h0:=[0,9].map fun i=>(full^^^mask i,mask i,1<<<i)
 let move:=fun i j=>(mask i&&&mask j,(1<<<i)+(1<<<j))
 let h3:=(E 8).map (fun i=>move (i+1) 9)++(E 8).map (fun i=>move (9+i+1) 0)
 let advance:=fun(w:ℕ)=>
   let u:=h9.foldl (fun z (a,b,c,s)=>
     (z&&&a)||| ((z&&&b)<<<(3*s))||| ((z&&&c)>>>(3*s))) w
   let v:=h0.foldl (fun z (a,b,s)=>((z&&&a)<<<(3*s))||| ((z&&&b)>>>(3*s))) u
   h3.foldl (fun z (m,s)=>let q:=z+((z&&&m)>>>(3*s))
            q-3*(((q+ones)&&&(ones<<<2))>>>2)) v
 (∃c:Fin 24566->ℤ,c 0≠0/\∀n:ℕ,(sequence (n+24566):ℤ)= ∑j:Fin 24566,c j*(sequence (n+j.val):ℤ))/\ ∀i:ℕ,((advance^[i] 1%8:ℕ):ZMod 3)=(sequence i:ZMod 3)
def H2:Prop:=
 let an:=fun(w p n:ℕ)=>í w (fun k a=>a||| (a<<<(3*(p<<<k)))) n
 let span:=fun(s:ℕ)=>(1<<<(3*s))-1
 let mask:=fun(i:ℕ)=>let s:=1<<<i;an ((span s)<<<(3*s)) (2*s) (18-(i+1))
 let full:=span 262144
 let ones:=an 1 1 18
 let h9:=(E 17).reverse.map fun i=>
   let a:=mask i;let b:=mask (i+1)
   (full^^^(a^^^b),a&&&(full^^^b),b&&&(full^^^a),1<<<i)
 let h0:=[0,9].map fun i=>(full^^^mask i,mask i,1<<<i)
 let move:=fun i j=>(mask i&&&mask j,(1<<<i)+(1<<<j))
 let h3:=(E 8).map (fun i=>move (i+1) 9)++(E 8).map (fun i=>move (9+i+1) 0)
 let advance:=fun(w:ℕ)=>
   let u:=h9.foldl (fun z (a,b,c,s)=>
     (z&&&a)||| ((z&&&b)<<<(3*s))||| ((z&&&c)>>>(3*s))) w
   let v:=h0.foldl (fun z (a,b,s)=>((z&&&a)<<<(3*s))||| ((z&&&b)>>>(3*s))) u
   h3.foldl (fun z (m,s)=>let q:=z+((z&&&m)>>>(3*s))
            q-3*(((q+ones)&&&(ones<<<2))>>>2)) v
 (I fun i j:Fin 24566=>((advance^[i.val+j.val] 1%8:ℕ):ZMod 3)).det≠0
theorem a4F {K:Type*} [Field K] (a:Nat->K)
   {d:Nat} (hd:0<d) (c:Fin d->K) (hc:c ⟨0,hd⟩≠0)
   (h0:∀n,a (n+d)=∑j:Fin d,c j*a (n+j.val))
   {r N:Nat} (b:Fin r->K)
   (h9:∀n,N<=n->a (n+r)=∑j:Fin r,b j*a (n+j.val)):
   ∀n,a (n+r)=∑j:Fin r,b j*a (n+j.val):=by
 let w:=fun n=>a (n+r)-∑j:Fin r,b j*a (n+j.val)
 have hrec (n:Nat):w (n+d)=∑i:Fin d,c i*w (n+i.val):=by
   change a (n+d+r)-∑j:Fin r,b j*a (n+d+j.val)= ∑i:Fin d,c i*(a (n+i.val+r)-∑j:Fin r,b j*a (n+i.val+j.val))
   rw[show n+d+r=(n+r)+d by omega,h0 (n+r)]
   have heq (j:Fin r):
      a (n+d+j.val)=∑i:Fin d,c i*a (n+j.val+i.val):=by
     rw[show n+d+j.val=(n+j.val)+d by omega,h0 (n+j.val)]
   simp only[heq,mul_sub,Finset.sum_sub_distrib,Ü]
   congr 1
   · apply y rfl
     intro i _
     rw[show n+r+i.val=n+i.val+r by omega]
   · rw[Finset.sum_comm]
     apply y rfl
     intro i _
     apply y rfl
     intro j _
     rw[show n+j.val+i.val=n+i.val+j.val by omega]
     ring
 have hzero (t:Nat):∀n,N<=n+t->w n=0:=by
   induction t with
   | zero=>
      intro n h
      exact sub_eq_zero.mpr (h9 n (by simpa using h))
   | succ t ih=>
      intro n hn
      have h3:=ih (n+d) (by omega)
      apply(mul_eq_zero.mp ?_).resolve_left hc
      have hs:(∑i:Fin d,c i*w (n+i.val))=c ⟨0,hd⟩*w n:=by
       classical
       rw[É (⟨0,hd⟩:Fin d)]
       ·simp
       ·intro i _ hi
        have hh:0< i.val:=
         Nat.pos_of_ne_zero (fun h=>hi (Q h))
        rw[ih (n+i.val) (by omega),mul_zero]
       ·simp
      rw[hrec,hs]at h3
      exact h3
 intro n
 exact sub_eq_zero.mp (hzero N n (by omega))
theorem a4I {K:Type*} [Field K] (a:Nat->K) {d r:Nat}
   (h3:(I fun i j:Fin d=>a (i.val+j.val)).det≠0)
   (b:Fin r->K) (hrec:∀n,a (n+r)=∑j:Fin r,b j*a (n+j.val)):
   d<=r:=by
 classical
 by_contra h
 have hr:r<d:=by omega
 let z:Fin d:=⟨r,hr⟩
 let h0 (i:Fin r):Fin d:=⟨i.val,i.isLt.trans hr⟩
 let v:Fin d->K:=(ġ z 1:Fin d->K)-∑j:Fin r,(ġ (h0 j) (b j):Fin d->K)
 have hv:v z=1:=by
   have hs:(∑j:Fin r,(ġ (h0 j) (b j):Fin d->K) z)=0:=by
     apply é
     intro j _
     apply Pi.single_eq_of_ne
     intro he
     have h9:=congrArg P he
     change r=j.val at h9
     have:=j.isLt
     omega
   simp[v,ú,hs]
 have hk:(I fun i j:Fin d=>a (i.val+j.val))*ᵥ v=0:=by
   dsimp only[v]
   rw[Matrix.mulVec_sub,Matrix.mulVec_sum]
   simp only[Matrix.mulVec_single]
   funext i
   simpa only[Pi.sub_apply,ú,ç,Ĉ,z,h0,sub_eq_zero,Pi.smul_apply,op_smul_eq_mul,Matrix.col,Matrix.transpose_apply,mul_one,mul_comm]using hrec i.val
 have hz:=Matrix.eq_zero_of_mulVec_eq_zero h3 hk
 rw[hz,ç]at hv
 exact zero_ne_one hv
theorem a4B (a:Nat->Int) {d:Nat}
   (h:(I (fun i j:Fin d=>(a (i.val+j.val):ZMod 3))).det≠0):
   (I (fun i j:Fin d=>(a (i.val+j.val):ℚ))).det≠0:=by
 intro hq
 have hz:(I fun i j:Fin d=>a (i.val+j.val)).det=0:=by
   have hm:=ĉ (Ê ℚ) (I fun i j:Fin d=>a (i.val+j.val))
   have he:(Ê ℚ).mapMatrix (I fun i j:Fin d=>a (i.val+j.val))=
      I (fun i j:Fin d=>(a (i.val+j.val):ℚ)):=rfl
   rw[he,hq]at hm
   change((I fun i j:Fin d=>a (i.val+j.val)).det:ℚ)=0 at hm
   exact_mod_cast hm
 apply h
 have hm:=ĉ (Ê (ZMod 3)) (I fun i j:Fin d=>a (i.val+j.val))
 have he:(Ê (ZMod 3)).mapMatrix (I fun i j:Fin d=>a (i.val+j.val))=
     I (fun i j:Fin d=>(a (i.val+j.val):ZMod 3)):=rfl
 rw[he,hz,map_zero]at hm
 exact hm.symm
theorem assemble (a:ℕ->ZMod 3) (hu:(∃c:Fin 24566->ℤ,c 0≠0/\∀n:ℕ,(sequence (n+24566):ℤ)= ∑j:Fin 24566,c j*(sequence (n+j.val):ℤ)))
   (hm:∀i,a i=(sequence i:ZMod 3))
   (hh:(I fun i j:Fin 24566=>a (i.val+j.val)).det≠0):
   type_of%@OMA.S_oeis_a259782.main:=by
 have hl:=a4B (fun i=>(sequence i:ℤ))
   (d:=24566) (by simpa only[hm,û]using hh)
 obtain⟨c,hc,h9⟩:=hu
 let coeff:Fin 24566->ℚ:=fun j=>c j
 have hn:coeff 0≠0:=by dsimp only[coeff];exact_mod_cast hc
 have h0 (n:Nat):(sequence (n+24566):ℚ)=∑j,coeff j*(sequence (n+j.val):ℚ):=by
   dsimp only[coeff]
   exact_mod_cast h9 n
 constructor
 · exact⟨coeff,fun n _=>h0 n⟩
 · intro r N h
   obtain⟨b,hb⟩:=h
   have h3:=a4F (fun n=>(sequence n:ℚ))
     (d:=24566) (by decide) coeff hn h0 b hb
   exact a4I (fun n=>(sequence n:ℚ)) (d:=24566) (by simpa only[û]using hl) b h3
theorem main:H1->H2->type_of%@OMA.S_oeis_a259782.main:=by
 intro⟨hu,hm⟩ h0
 exact assemble _ hu hm h0
end OMA.bc
end
section
namespace a3G
open scoped BigOperators
private abbrev G:=Fin 18
private abbrev State:=G->Bool
private def blank:State:=fun _=>false
private def left (i:Fin 9):G:=Fin.castLE (by decide) i
private def right (i:Fin 9):G:=ı 9 i
private def side (i:G):=i+9
private def aa (b:State):State:=fun i=>
 if i=8\/i=17 then !(b (i+1))else b (i+1)
private def aP (b:State):State:=fun i=>
 if i=0\/i=9 then !(b (i-1))else b (i-1)
private def trans (b:State):State:=b∘side
private theorem a4d (b:State):aa (aP b)=b:=by
 funext i
 fin_cases i<;>simp[aa,aP,Ó,Ě,show(-1:G)=17 by decide]
private theorem a5P (b:State):aP (aa b)=b:=by
 funext i
 fin_cases i<;>simp[aa,aP,Ó,Ě,show(-1:G)=17 by decide]
private theorem a4e (b:State):trans (trans b)=b:=by
 funext i
 change b (i+9+9)=b i
 rw[add_assoc,show(9+9:G)=0 by decide,add_zero]
private theorem a6b (b:State):aa (trans b)=trans (aa b):=by
 funext i
 fin_cases i<;>simp[aa,trans,side,Ó]
private def set (b:State) (i:G):State:=M b i true
private theorem set_comm (b:State) (i j:G):set (set b i) j=set (set b j) i:=by
 funext k
 by_cases h0:k=i<;>by_cases h3:k=j<;>simp[set,M,h0,h3]
private def aTC (i:Fin 8):G×G:=(left i.succ,9)
private def aTD (i:Fin 8):G×G:=(0,right i.succ)
private def b5:=(h 8).map aTC
private def b8:=(h 8).map aTD
private def raise {R:Type*} [Zero R] (i:G) (f:State->R) (b:State):R:=if b i then 0 else f (set b i)
private def addEdge {R:Type*} [AddZeroClass R] (p:G×G) (f:State->R):State->R:=f+raise p.1 (raise p.2 f)
private def step {R:Type*} [AddZeroClass R] (f:State->R):State->R:=(b5++b8).foldl (fun f p=>addEdge p f) (f∘aa)
private theorem aX {R:Type*} [Zero R] (i j:G) (f:State->R):raise i (raise j f)=raise j (raise i f):=by
 by_cases h:i=j
 · subst j
   rfl
 funext b
 simp only[raise]
 have h1:set b i j=b j:=N (z h) _ _
 have h2:set b j i=b i:=N h _ _
 by_cases hi:b i=true<;>by_cases hj:b j=true<;>simp[hi,hj,h1,h2,set_comm b i j]
private theorem a5Z {R:Type*} [Zero R] (i:G) (f:State->R):raise i (raise i f)=0:=by
 funext b
 simp[raise,set]
private theorem a3E {R:Type*} [AddZeroClass R] (i:G) (f g:State->R):raise i (f+g)=raise i f+raise i g:=by
 funext b
 by_cases h:b i=true<;>simp[raise,h]
private theorem a5v {R:Type*} [AddCommMonoid R] (p q:G×G)
   (f:State->R):addEdge p (addEdge q f)=addEdge q (addEdge p f):=by
 simp only[addEdge,a3E]
 have h:raise p.1 (raise p.2 (raise q.1 (raise q.2 f)))=
     raise q.1 (raise q.2 (raise p.1 (raise p.2 f))):=by
   rw[aX p.2 q.1,aX p.1 q.1,aX p.2 q.2,aX p.1 q.2]
 rw[h]
 ac_rfl
private def initial {R:Type*} [Zero R] [One R] (b:State):R:=if b=blank then 1 else 0
private def balance (b:State):Prop:=(∑i:Fin 9,(b (left i)).toNat)=∑i:Fin 9,(b (right i)).toNat
private theorem a5i:balance blank:=by simp[balance,blank]
private theorem a5z (b:State):balance (aa b)↔balance b:=by
 simp only[balance,î,Fin.sum_univ_zero,add_zero]
 change((b 1).toNat+((b 2).toNat+((b 3).toNat+((b 4).toNat+((b 5).toNat+((b 6).toNat+((b 7).toNat+((b 8).toNat+((!(b 9)).toNat))))))))=(b 10).toNat+((b 11).toNat+((b 12).toNat+((b 13).toNat+((b 14).toNat+((b 15).toNat+((b 16).toNat+((b 17).toNat+((!(b 0)).toNat)))))))))↔
   ((b 0).toNat+((b 1).toNat+((b 2).toNat+((b 3).toNat+((b 4).toNat+((b 5).toNat+((b 6).toNat+((b 7).toNat+((b 8).toNat))))))))=(b 9).toNat+((b 10).toNat+((b 11).toNat+((b 12).toNat+((b 13).toNat+((b 14).toNat+((b 15).toNat+((b 16).toNat+((b 17).toNat)))))))))
 cases h0:b 0<;>cases h9:b 9<;>simp only[Bool.not_true,Bool.not_false,Ċ,ü]<;>omega
private theorem a3m (b:State):balance (trans b)↔balance b:=by
 have h1 (i:Fin 9):side (left i)=right i:=by
   apply Q
   simp[side,left,right,ħ,Ã (by have:=i.isLt;omega:i.val+9<18)]
 have h2 (i:Fin 9):side (right i)=left i:=by
   rw[←h1 i]
   change left i+9+9=left i
   rw[add_assoc,show(9+9:G)=0 by decide,add_zero]
 simp only[balance,trans,m,h1,h2]
 exact⟨ł,ł⟩
private theorem sum_set {n:ℕ} (b:State) (f:Fin n↪G) (i:Fin n):(∑j:Fin n,(set b (f i) (f j)).toNat)+(b (f i)).toNat=(∑j:Fin n,(b (f j)).toNat)+1:=by
 classical
 rw[←Ý _ _ (ċ i),←Ý _ _ (ċ i)]
 simp only[set,l,Ċ]
 have he:∑j∈Finset.univ.erase i,(M b (f i) true (f j)).toNat=
     ∑j∈Finset.univ.erase i,(b (f j)).toNat:=by
   apply y rfl
   intro j hj
   rw[N (fun h=>(Finset.mem_erase.mp hj).1 (f.injective h))]
 rw[he]
 omega
private def a4v:Fin 9↪G:=⟨left,Fin.castLE_injective (by decide)⟩
private def a4u:Fin 9↪G:=⟨right,Fin.natAdd_injective 9 9⟩
private theorem left_ne_right (i j:Fin 9):left i≠right j:=by
 intro h
 have he:=congrArg P h
 have hi:=i.isLt
 change i.val=9+j.val at he
 omega
private theorem a5J (b:State) (i j:Fin 9)
   (hi:b (left i)=false) (hj:b (right j)=false):
   balance (set (set b (left i)) (right j))↔balance b:=by
 have h3 (k:Fin 9):set (set b (left i)) (right j) (left k)=set b (left i) (left k):=N (left_ne_right k j) _ _
 have h0 (k:Fin 9):set b (left i) (right k)=b (right k):=N (z (left_ne_right i k)) _ _
 have hl:=sum_set b a4v i
 have hr:=sum_set (set b (left i)) a4u j
 change(∑k:Fin 9,(set b (left i) (left k)).toNat)+(b (left i)).toNat=(∑k:Fin 9,(b (left k)).toNat)+1 at hl
 change(∑k:Fin 9,(set (set b (left i)) (right j) (right k)).toNat)+(set b (left i) (right j)).toNat=(∑k:Fin 9,(set b (left i) (right k)).toNat)+1 at hr
 simp only[h0,hi,hj,ü,add_zero]at hl hr
 simp only[balance,h3]
 omega
private abbrev Edge:=ℕ×ℕ
private abbrev O:=d Edge
private def ai (E:O) (i:ℕ):=∀j,(i,j)∉E
private def ah (E:O) (j:ℕ):=∀i,(i,j)∉E
private def b1 (E:O):Prop:= ∀r c r' c',(r,c)∈E->(r',c')∈E->(r=r'->c=c')/\(c=c'-> r=r')
private structure af (n:ℕ) (A:Set Edge) (E:O):Prop where
 inside:∀e∈E,e.1<n/\e.2<n/\e∈A
 clash:b1 E
 closed:∀i,i+9<n->(∃j,(i,j)∈E)/\(∃j,(j,i)∈E)
private noncomputable def Z (n:ℕ) (E:O):State:=by
 classical
 exact fun k=>Í (motive:=fun _=>Bool) (fun i:Fin 9=>decide (i.val<n/\ai E (n-1-i.val)))
   (fun i:Fin 9=>decide (i.val<n/\ah E (n-1-i.val))) k
private theorem aw (n:ℕ) (E:O) (i:Fin 9):Z n E (left i)=true↔i.val<n/\ai E (n-1-i.val):=by
 classical
 change Í _ _ (Fin.castAdd 9 i)=true↔_
 rw[ï,decide_eq_true_eq]
private theorem av (n:ℕ) (E:O) (i:Fin 9):Z n E (right i)=true↔i.val<n/\ah E (n-1-i.val):=by
 classical
 change Í _ _ (ı 9 i)=true↔_
 rw[ê,decide_eq_true_eq]
private theorem aY (a b:State) (hl:∀i,a (left i)=b (left i))
   (hr:∀i,a (right i)=b (right i)):a=b:=by
 funext i
 exact Í (m:=9) (n:=9) (motive:=fun i=>a i=b i) hl hr i
private abbrev ax (n:ℕ) (A:Set Edge) (b:State):={E:O//af n A E/\Z n E=b}
private instance aV8 (n:ℕ) (A:Set Edge) (b:State):Finite (ax n A b):=by
 classical
 let box:O:=(ģ n).product (ģ n)
 let emb:ax n A b->↥box.powerset:=fun E=>
   ⟨E.val,Finset.mem_powerset.mpr (by
     intro e he
     have h:=E.prop.1.inside e he
     simp[box,h.1,h.2.1])⟩
 exact Finite.of_injective emb (fun a b h=>H (congrArg (fun x:↥box.powerset=>x.val) h))
private noncomputable def count (n:ℕ) (A:Set Edge) (b:State):ℕ:=L (ax n A b)
private def a0:Set Edge:={e | e.1≠e.2/\K e.1 e.2<=9}
private def aQ (n:ℕ):Set Edge:={e | e∈a0/\((e.1<n/\e.2<n)\/K e.1 e.2=9)}
private def strip (n:ℕ) (E:O):=E.filter (fun e=>e.1<n/\e.2<n)
private theorem aC {n:ℕ} {E:O} {e:Edge}:e∈strip n E↔e∈E/\e.1<n/\e.2<n:=ð
private noncomputable def extend (n:ℕ) (E:O):O:=by
 classical
 exact E∪(({(n-9,n),(n,n-9)}:O).filter fun e=>
   9<=n/\ai E e.1/\ah E e.2)
private theorem a3t {n:ℕ} {A:Set Edge} {E:O} (h:af n A E):ai E n:=fun j hj=>ě _ (h.inside _ hj).1
private theorem a3r {n:ℕ} {A:Set Edge} {E:O} (h:af n A E):ah E n:=fun j hj=>ě _ (h.inside _ hj).2.1
private theorem aA {n:ℕ} {A:Set Edge} {E:O} (h:af n A E) (e:Edge):e∈extend n E↔e∈E\/(9<=n/\e=(n-9,n)/\ai E (n-9))\/(9<=n/\e=(n,n-9)/\ah E (n-9)):=by
 classical
 simp only[extend,ý,ð,t,Finset.mem_singleton]
 constructor
 · rintro(he | ⟨he | he,hn,hr,hc⟩)
   · exact B he
   · subst e
     exact F (B ⟨hn,rfl,hr⟩)
   · subst e
     exact F (F ⟨hn,rfl,hc⟩)
 · rintro(he | ⟨hn,rfl,hr⟩ | ⟨hn,rfl,hc⟩)
   · exact B he
   · exact F ⟨B rfl,hn,hr,a3r h⟩
   · exact F ⟨F rfl,hn,a3t h,hc⟩
private theorem a3l {n:ℕ} {A:Set Edge} {E:O} (h:af n A E) (i:ℕ):ai (extend n E) i↔ai E i/\ ¬(9<=n/\((i=n-9/\ai E (n-9))\/(i=n/\ah E (n-9)))):=by
 change(∀j,(i,j)∉extend n E)↔_
 simp only[aA h,Prod.mk.injEq,not_or]
 constructor
 · intro H
   refine⟨fun j=>(H j).1, ?_⟩
   rintro⟨hn,⟨hi,hf⟩ | ⟨hi,hf⟩⟩
   · exact(H n).2.1 ⟨hn,⟨hi,rfl⟩,hf⟩
   · exact(H (n-9)).2.2 ⟨hn,⟨hi,rfl⟩,hf⟩
 · rintro⟨H,K⟩ j
   exact⟨H j,fun⟨hn,⟨hi,_⟩,hf⟩=>K ⟨hn,B ⟨hi,hf⟩⟩,
     fun⟨hn,⟨hi,_⟩,hf⟩=>K ⟨hn,F ⟨hi,hf⟩⟩⟩
private theorem a3k {n:ℕ} {A:Set Edge} {E:O} (h:af n A E) (j:ℕ):ah (extend n E) j↔ah E j/\ ¬(9<=n/\((j=n-9/\ah E (n-9))\/(j=n/\ai E (n-9)))):=by
 change(∀i,(i,j)∉extend n E)↔_
 simp only[aA h,Prod.mk.injEq,not_or]
 constructor
 · intro H
   refine⟨fun i=>(H i).1, ?_⟩
   rintro⟨hn,⟨hj,hf⟩ | ⟨hj,hf⟩⟩
   · exact(H n).2.2 ⟨hn,⟨rfl,hj⟩,hf⟩
   · exact(H (n-9)).2.1 ⟨hn,⟨rfl,hj⟩,hf⟩
 · rintro⟨H,K⟩ i
   exact⟨H i,fun⟨hn,⟨_,hj⟩,hf⟩=>K ⟨hn,F ⟨hj,hf⟩⟩,
     fun⟨hn,⟨_,hj⟩,hf⟩=>K ⟨hn,B ⟨hj,hf⟩⟩⟩
private theorem a5b {E:O} {r c:ℕ} (h:b1 E)
   (hr:ai E r) (hc:ah E c):b1 (insert (r,c) E):=by
 intro a b d e ha hd
 simp only[t,Prod.mk.injEq]at ha hd
 rcases ha with⟨rfl,rfl⟩ | ha<;>rcases hd with⟨rfl,rfl⟩ | hd
 · exact⟨fun _=>rfl,fun _=>rfl⟩
 · exact⟨fun he=>(hr e (he▸hd)).elim,fun he=>(hc d (he▸hd)).elim⟩
 · exact⟨fun he=>(hr b (he▸ha)).elim,fun he=>(hc a (he▸ha)).elim⟩
 · exact h a b d e ha hd
private theorem a5L {n:ℕ} {E:O} (h:af n a0 E):af (n+1) (aQ n) (extend n E):=by
 constructor
 · rintro e he
   rcases(aA h e).1 he with he | ⟨hn,rfl,_⟩ | ⟨hn,rfl,_⟩
   · have h':=h.inside e he
     exact⟨by omega,by omega,h'.2.2,B ⟨h'.1,h'.2.1⟩⟩
   · change n-9<n+1/\n<n+1/\((n-9≠n/\K (n-9) n<=9)/\_)
     simp[K]
     omega
   · change n<n+1/\n-9<n+1/\((n≠n-9/\K n (n-9)<=9)/\_)
     simp[K]
     omega
 · intro r c r' c' he h0
   rw[aA h]at he h0
   have h9 (a b:ℕ) (hh:(a,b)∈E):a<n/\b<n:=⟨(h.inside _ hh).1,(h.inside _ hh).2.1⟩
   rcases he with he | ⟨hn,h₁,hr⟩ | ⟨hn,h₁,hc⟩<;>
     rcases h0 with h0 | ⟨ho,h₂,ht⟩ | ⟨ho,h₂,hc'⟩
   · exact h.clash r c r' c' he h0
   all_goals
     simp only[Prod.mk.injEq]at *
     try have hE:=h9 r c he
     try have hu:=h9 r' c' h0
     constructor<;>intro heq<;>(first
      | omega
      | exact Ð (hr c' (by rwa[←h₁.1,heq]))
      | exact Ð (hc r' (by rwa[←h₁.2,heq]))
      | exact Ð (ht c (by rwa[←h₂.1,←heq]))
      | exact Ð (hc' r (by rwa[←h₂.2,←heq])))
 · intro i hi
   by_cases hl:i+9<n
   · obtain⟨⟨j,hj⟩,⟨k,hk⟩⟩:=h.closed i hl
     exact⟨⟨j,(aA h _).2 (B hj)⟩,⟨k,(aA h _).2 (B hk)⟩⟩
   have h3:i=n-9:=by omega
   have hn:9<=n:=by omega
   classical
   constructor
   · by_cases hf:ai E i
     ·exact⟨n,(aA h _).2 (F (B ⟨hn,by simp[h3],h3▸hf⟩))⟩
     ·simp only[ai,not_forall,not_not]at hf
      obtain⟨j,hj⟩:=hf
      exact⟨j,(aA h _).2 (B hj)⟩
   · by_cases hf:ah E i
     ·exact⟨n,(aA h _).2 (F (F ⟨hn,by simp[h3],h3▸hf⟩))⟩
     ·simp only[ah,not_forall,not_not]at hf
      obtain⟨j,hj⟩:=hf
      exact⟨j,(aA h _).2 (B hj)⟩
private theorem b7 {n:ℕ} {E:O} (h:af (n+1) (aQ n) E)
   {r c:ℕ} (he:(r,c)∈E):(r<n/\c<n)\/
   (9<=n/\r=n-9/\c=n)\/(9<=n/\r=n/\c=n-9):=by
 obtain⟨hr,hc,hA⟩:=h.inside _ he
 change((r≠c/\K r c<=9)/\((r<n/\c<n)\/K r c=9))at hA
 simp only[Þ,ß]at hr hc
 unfold K at hA
 omega
private theorem a3v {n:ℕ} {E:O} (h:af (n+1) (aQ n) E):af n a0 (strip n E):=by
 constructor
 · intro e he
   obtain⟨he,hr,hc⟩:=aC.1 he
   exact⟨hr,hc,(h.inside e he).2.2.1⟩
 · intro a b c d hab h0
   exact h.clash a b c d (aC.1 hab).1 (aC.1 h0).1
 · intro i hi
   obtain⟨⟨j,hj⟩,⟨k,hk⟩⟩:=h.closed i (by omega)
   have h3:=b7 h hj
   have h9:=b7 h hk
   exact⟨⟨j,aC.2 ⟨hj,by omega,by omega⟩⟩,⟨k,aC.2 ⟨hk,by omega,by omega⟩⟩⟩
private theorem a5G {n:ℕ} {E:O} (h:af n a0 E):strip n (extend n E)=E:=by
 ext e
 rw[aC,aA h]
 have h0:e∈E->e.1<n/\e.2<n:=fun he=>⟨(h.inside e he).1,(h.inside e he).2.1⟩
 grind
private theorem a3X {n:ℕ} {E:O} (h:af (n+1) (aQ n) E):extend n (strip n E)=E:=by
 ext ⟨r,c⟩
 rw[aA (a3v h),aC]
 simp only[Prod.mk.injEq,Þ,ß]
 constructor
 · rintro(h' | ⟨hn,⟨hr,hc⟩,hf⟩ | ⟨hn,⟨hr,hc⟩,hf⟩)
   · exact h'.1
   · rw[hr,hc]
     obtain⟨j,hj⟩:=(h.closed (n-9) (by omega)).1
     have he:=b7 h hj
     by_cases h0:j=n
     ·rwa[h0]at hj
     ·exact Ð (hf j (aC.2 ⟨hj,by omega,by omega⟩))
   · rw[hr,hc]
     obtain⟨j,hj⟩:=(h.closed (n-9) (by omega)).2
     have he:=b7 h hj
     by_cases h0:j=n
     ·rwa[h0]at hj
     ·exact Ð (hf j (aC.2 ⟨hj,by omega,by omega⟩))
 · intro he
   rcases b7 h he with h' | ⟨hn,rfl,rfl⟩ | ⟨hn,rfl,rfl⟩
   · exact B ⟨he,h'⟩
   · refine F (B ⟨hn,⟨rfl,rfl⟩,fun j hj=> ?_⟩)
     have hh:=aC.1 hj
     have hc:=(h.clash _ _ _ _ he hh.1).1 rfl
     simp only[ß]at hh
     omega
   · refine F (F ⟨hn,⟨rfl,rfl⟩,fun j hj=> ?_⟩)
     have hh:=aC.1 hj
     have hr:=(h.clash _ _ _ _ he hh.1).2 rfl
     simp only[Þ]at hh
     omega
private theorem a3V {n:ℕ} {E:O} (h:af n a0 E):Z (n+1) (extend n E)=aP (Z n E):=by
 apply aY
 · intro i
   cases i using ĺ with
   | zero=>
     change Z (n+1) (extend n E) (left 0)= !(Z n E (right 8))
     rw[p]
     simp only[Å,f,ne_eq,aw,av]
     change 0<n+1/\ai (extend n E) n↔¬(8<n/\ah E (n-9))
     by_cases hn:9<=n
     ·simp[a3l h,a3t h,hn,show 8<n by omega,show n≠n-9 by omega]
     ·simp[a3l h,a3t h,hn,show¬8<n by omega]
   | succ i=>
     have he:aP (Z n E) (left i.succ)=Z n E (left i.castSucc):=by
      fin_cases i<;>rfl
     rw[he,p,aw,aw,a3l h]
     have hi:=i.isLt
     simp only[Ĥ,þ]
     have hh:n+1-1-(i.val+1)=n-1-i.val:=by omega
     rw[hh,show i.val+1<n+1↔i.val<n by omega]
     by_cases hv:i.val<n
     ·have h0:¬(9<=n/\(n-1-i.val=n-9\/n-1-i.val=n)):=by omega
      simp[hv]
      tauto
     ·simp[hv]
 · intro i
   cases i using ĺ with
   | zero=>
     change Z (n+1) (extend n E) (right 0)= !(Z n E (left 8))
     rw[p]
     simp only[Å,f,ne_eq,aw,av]
     change 0<n+1/\ah (extend n E) n↔¬(8<n/\ai E (n-9))
     by_cases hn:9<=n
     ·simp[a3k h,a3r h,hn,show 8<n by omega,show n≠n-9 by omega]
     ·simp[a3k h,a3r h,hn,show¬8<n by omega]
   | succ i=>
     have he:aP (Z n E) (right i.succ)=Z n E (right i.castSucc):=by
      fin_cases i<;>rfl
     rw[he,p,av,av,a3k h]
     have hi:=i.isLt
     simp only[Ĥ,þ]
     have hh:n+1-1-(i.val+1)=n-1-i.val:=by omega
     rw[hh,show i.val+1<n+1↔i.val<n by omega]
     by_cases hv:i.val<n
     ·have h0:¬(9<=n/\(n-1-i.val=n-9\/n-1-i.val=n)):=by omega
      simp[hv]
      tauto
     ·simp[hv]
private theorem a5B (n:ℕ) (b:State):count (n+1) (aQ n) b=count n a0 (aa b):=by
 refine R (Equiv.symm ?_)
 refine
   { toFun:=fun E=>⟨extend n E.val,a5L E.prop.1,by
      rw[a3V E.prop.1,E.prop.2,a5P]⟩
     invFun:=fun E=>⟨strip n E.val,a3v E.prop.1,by
      have he:=a3V (a3v E.prop.1)
      rw[a3X E.prop.1,E.prop.2]at he
      exact(a4d _).symm.trans (congrArg aa he).symm⟩
     left_inv:=fun E=>H (a5G E.prop.1)
     right_inv:=fun E=>H (a3X E.prop.1)}
private def clear (b:State) (i:G):State:=M b i false
private def loc (n:ℕ) (i:Fin 9):=n-1-i.val
private theorem a3P (E:O) (r c i:ℕ):ai (insert (r,c) E) i↔ai E i/\i≠r:=by
 simp only[ai,t,Prod.mk.injEq,not_or]
 constructor
 · intro h
   exact⟨fun j=>(h j).2,fun hi=>(h c).1 ⟨hi,rfl⟩⟩
 · rintro⟨h,hi⟩ j
   exact⟨fun hh=>hi hh.1,h j⟩
private theorem a3O (E:O) (r c j:ℕ):ah (insert (r,c) E) j↔ah E j/\j≠c:=by
 simp only[ah,t,Prod.mk.injEq,not_or]
 constructor
 · intro h
   exact⟨fun i=>(h i).2,fun hj=>(h r).1 ⟨rfl,hj⟩⟩
 · rintro⟨h,hj⟩ i
   exact⟨fun hh=>hj hh.2,h i⟩
private theorem a3W (n:ℕ) (E:O) (i j:Fin 9)
   (hi:i.val<n) (hj:j.val<n):
   Z n (insert (loc n i,loc n j) E)=clear (clear (Z n E) (left i)) (right j):=by
 apply aY
 · intro k
   rw[clear,N (left_ne_right k j)]
   by_cases hk:k=i
   · subst k
     simp only[clear,l,f]
     simp only[ne_eq,aw,a3P]
     simp[loc]
   · have h0:left k≠left i:=fun h=>hk (a4v.injective h)
     rw[clear,N h0,p,aw,aw,a3P]
     have h9:k.val≠i.val:=fun h=>hk (Q h)
     by_cases hv:k.val<n
     ·have he:n-1-k.val≠loc n i:=by unfold loc;omega
      simp[hv,he]
     ·simp[hv]
 · intro k
   by_cases hk:k=j
   · subst k
     simp only[clear,l,f]
     simp only[ne_eq,av,a3O]
     simp[loc]
   · have h3:right k≠right j:=fun h=>hk (a4u.injective h)
     rw[clear,N h3,clear,N (z (left_ne_right i k)),p,av,av,a3O]
     have hh:k.val≠j.val:=fun h=>hk (Q h)
     by_cases hv:k.val<n
     ·have he:n-1-k.val≠loc n j:=by unfold loc;omega
      simp[hv,he]
     ·simp[hv]
private theorem a5M {n:ℕ} {A:Set Edge} {E:O} {r c:ℕ}
   (hE:af n A E) (hr:r<n) (hc:c<n)
   (h3:ai E r) (h0:ah E c):
   af n (insert (r,c) A) (insert (r,c) E):=by
 constructor
 · intro e he
   rcases Finset.mem_insert.1 he with rfl | he
   · exact⟨hr,hc,Set.mem_insert _ _⟩
   · exact⟨(hE.inside _ he).1,(hE.inside _ he).2.1,F (hE.inside _ he).2.2⟩
 · exact a5b hE.clash h3 h0
 · intro k hk
   obtain⟨⟨j,hj⟩,⟨l,hl⟩⟩:=hE.closed k hk
   exact⟨⟨j,Ô hj⟩,⟨l,Ô hl⟩⟩
private theorem a3Y {n:ℕ} {A:Set Edge} {E:O} {e:Edge}
   (h:af n (insert e A) E) (he:e∉E):af n A E:=by
 refine⟨fun q hq=> ?_,h.clash,h.closed⟩
 obtain⟨hr,hc,ha⟩:=h.inside q hq
 exact⟨hr,hc,(Set.mem_insert_iff.1 ha).resolve_left (fun h0=>he (h0▸hq))⟩
private theorem a6n {n:ℕ} {A B:Set Edge} {E:O}
   (h:af n A E) (hab:A⊆B):af n B E:=
 ⟨fun e he=>⟨(h.inside e he).1,(h.inside e he).2.1,hab (h.inside e he).2.2⟩,h.clash,h.closed⟩
private theorem a5W {n:ℕ} {A:Set Edge} {E:O} {r c:ℕ}
   (h:af n (insert (r,c) A) E) (hr:n<=r+9) (hc:n<=c+9):
   af n A (E.erase (r,c)):=by
 apply a3Y _ (Finset.notMem_erase _ _)
 constructor
 · exact fun e he=>h.inside e (Finset.mem_erase.1 he).2
 · exact fun a b d e hab h3=>h.clash a b d e (Finset.mem_erase.1 hab).2 (Finset.mem_erase.1 h3).2
 · intro k hk
   obtain⟨⟨i,hi⟩,⟨j,hj⟩⟩:=h.closed k hk
   refine⟨⟨i,Finset.mem_erase.2 ⟨?_,hi⟩⟩,⟨j,Finset.mem_erase.2 ⟨?_,hj⟩⟩⟩
   · intro he
     have h0:=congrArg Þ he
     change k=r at h0
     omega
   · intro he
     have h0:=congrArg ß he
     change k=c at h0
     omega
private theorem a5S {E:O} (h:b1 E) {r c:ℕ} (he:(r,c)∈E):ai (E.erase (r,c)) r/\ah (E.erase (r,c)) c:=by
 constructor
 · intro j hj
   obtain⟨h0,hm⟩:=Finset.mem_erase.1 hj
   exact h0 (by rw[(h r j r c hm he).1 rfl])
 · intro j hj
   obtain⟨h0,hm⟩:=Finset.mem_erase.1 hj
   exact h0 (by rw[(h j c r c hm he).2 rfl])
private theorem a4P {n:ℕ} {E:O} {i j:Fin 9}
   (hi:i.val<n) (hj:j.val<n)
   (h:b1 E) (he:(loc n i,loc n j)∈E):
   Z n (E.erase (loc n i,loc n j))=set (set (Z n E) (left i)) (right j):=by
 let E':=E.erase (loc n i,loc n j)
 have hf:=a5S h he
 have ha:Z n E=clear (clear (Z n E') (left i)) (right j):=by
   rw[←a3W n E' i j hi hj,ä he]
 have hl:=(aw n E' i).2 ⟨hi,hf.1⟩
 have hr:=(av n E' j).2 ⟨hj,hf.2⟩
 change Z n E'=_
 rw[ha]
 funext k
 by_cases h0:k=left i<;>by_cases h3:k=right j<;>simp_all[set,clear,M]
private theorem a6k (b:State) {x y:G} (h:x≠y)
   (hx:b x=false) (hy:b y=false):
   clear (clear (set (set b x) y) x) y=b:=by
 funext k
 by_cases h0:k=x<;>by_cases h3:k=y<;>simp_all[clear,set,M]
private theorem count_insert (n:ℕ) (A:Set Edge) (i j:Fin 9)
   (hi:i.val<n) (hj:j.val<n)
   (h9:(loc n i,loc n j)∉A):
   count n (insert (loc n i,loc n j) A)=addEdge (left i,right j) (count n A):=by
 classical
 funext b
 let e:Edge:=(loc n i,loc n j)
 let P (M:ax n (insert e A) b):=e∉M.val
 change L (ax n (insert e A) b)=addEdge (left i,right j) (count n A) b
 rw[←R (à P),ñ]
 have ht:L {M//P M}=count n A b:=by
   apply R
   exact
     { toFun:=fun M=>⟨M.val.val,a3Y M.val.prop.1 M.prop,M.val.prop.2⟩
       invFun:=fun M=>
         ⟨⟨M.val,a6n M.prop.1 (fun _ h=>F h),M.prop.2⟩,
           fun he=>h9 (M.prop.1.inside _ he).2.2⟩
       left_inv:=fun M=>H (H rfl)
       right_inv:=fun M=>H rfl}
 rw[ht]
 have h3 (M:{M//¬P M}):b (left i)=false/\b (right j)=false:=by
   have he:e∈M.val.val:=not_not.mp M.prop
   rw[←M.val.prop.2]
   constructor
   · simp only[f,ne_eq,aw]
     intro hh
     exact hh.2 _ he
   · simp only[f,ne_eq,av]
     intro hh
     exact hh.2 _ he
 have hs:set b (left i) (right j)=b (right j):=N (z (left_ne_right i j)) _ _
 simp only[addEdge,Î,raise,hs]
 by_cases hl:b (left i)=true
 · have h0:IsEmpty {M//¬P M}:=⟨fun M=>by have hh:=(h3 M).1;simp[hl]at hh⟩
   simp[hl,Nat.card_eq_zero.mpr (B h0)]
 by_cases hr:b (right j)=true
 · have h0:IsEmpty {M//¬P M}:=⟨fun M=>by have hh:=(h3 M).2;simp[hr]at hh⟩
   simp[hl,hr,Nat.card_eq_zero.mpr (B h0)]
 have ho:b (left i)=false:=Bool.eq_false_iff.2 hl
 have hv:b (right j)=false:=Bool.eq_false_iff.2 hr
 simp only[hl,hr,if_false,Nat.add_right_inj]
 change L {M//¬P M}=L (ax n A (set (set b (left i)) (right j)))
 apply R
 refine
   { toFun:=fun M=>⟨M.val.val.erase e,
      a5W M.val.prop.1 (by have:=i.isLt;unfold loc;omega)
       (by have:=j.isLt;unfold loc;omega),by
       rw[a4P hi hj M.val.prop.1.clash (not_not.mp M.prop),M.val.prop.2]⟩
     invFun:=fun M=>
      ⟨⟨insert e M.val, ?_, ?_⟩,fun h=>h (Finset.mem_insert_self _ _)⟩
     left_inv:=fun M=>H (H (ä (not_not.mp M.prop)))
     right_inv:=fun M=>H (Finset.erase_insert (fun he=>h9 (M.prop.1.inside _ he).2.2))}
 · have hn:Z n M.val (left i)=true:=by
     rw[M.prop.2,set,N (left_ne_right i j),set,l]
   have hu:Z n M.val (right j)=true:=by rw[M.prop.2,set,l]
   exact a5M M.prop.1 (by unfold loc;omega) (by unfold loc;omega)
     ((aw n M.val i).1 hn).2 ((av n M.val j).1 hu).2
 · rw[a3W n M.val i j hi hj,M.prop.2,a6k b (left_ne_right i j) ho hv]
private theorem a5m (n:ℕ) (A:Set Edge) (i j:Fin 9)
   (hinv:¬(i.val<n/\j.val<n)):
   count n A=addEdge (left i,right j) (count n A):=by
 classical
 funext b
 have hs:set b (left i) (right j)=b (right j):=N (z (left_ne_right i j)) _ _
 simp only[addEdge,Î,raise,hs]
 by_cases hl:b (left i)=true
 · simp[hl]
 by_cases hr:b (right j)=true
 · simp[hl,hr]
 simp only[hl,hr,if_false]
 have h:IsEmpty (ax n A (set (set b (left i)) (right j))):=by
   constructor
   intro M
   have h0:Z n M.val (left i)=true:=by
     rw[M.prop.2,set,N (left_ne_right i j),set,l]
   have h3:Z n M.val (right j)=true:=by rw[M.prop.2,set,l]
   exact hinv ⟨((aw n M.val i).1 h0).1,((av n M.val j).1 h3).1⟩
 simp[count,Nat.card_eq_zero.mpr (B h)]
private abbrev ak:=Fin 9×Fin 9
private def aN:List ak:=((h 8).map fun i=>(i.succ,0))++((h 8).map fun i=>(0,i.succ))
private def coords (p:ak):G×G:=(left p.1,right p.2)
private def admissible (p:ak):Prop:=(p.1.val=0/\0<p.2.val)\/(0<p.1.val/\p.2.val=0)
private instance aV7 (p:ak):Decidable (admissible p):=by unfold admissible;infer_instance
private theorem a3s:∀p:ak,p∈aN↔admissible p:=by decide
private theorem a5o:aN.Nodup:=by decide
private theorem a3n:aN.map coords=b5++b8:=by decide
private def atTime (n:ℕ) (p:ak):Edge:=(loc (n+1) p.1,loc (n+1) p.2)
private def present (n:ℕ) (p:ak):Prop:=p.1.val<n+1/\p.2.val<n+1
private def allowed (n:ℕ) (P:d ak):Set Edge:={e | e∈aQ n\/∃p∈P,present n p/\e=atTime n p}
private theorem a3U (n:ℕ) (p:ak) (hp:admissible p) (hn:present n p):(atTime n p).1≠(atTime n p).2/\K (atTime n p).1 (atTime n p).2<9/\((atTime n p).1=n\/(atTime n p).2=n):=by
 have h1:=p.1.isLt
 have h2:=p.2.isLt
 change p.1.val<n+1/\p.2.val<n+1 at hn
 unfold atTime loc K admissible at*
 simp only[Þ,ß]
 omega
private theorem a5c (n:ℕ) (P:d ak) (p:ak) (hp:admissible p)
   (hP:p∉P) (hn:present n p):atTime n p∉allowed n P:=by
 intro h
 have hd:=a3U n p hp hn
 rcases h with hf | ⟨q,hq,h0,heq⟩
 · exact hf.2.elim (fun hm=>by omega) (fun hm=>by omega)
 · have h1:=congrArg Þ heq
   have h2:=congrArg ß heq
   change n+1-1-p.1.val=n+1-1-q.1.val at h1
   change n+1-1-p.2.val=n+1-1-q.2.val at h2
   change p.1.val<n+1/\p.2.val<n+1 at hn
   change q.1.val<n+1/\q.2.val<n+1 at h0
   have he:q=p:=ľ (Q (by omega)) (Q (by omega))
   exact hP (he▸hq)
private theorem a4J (n:ℕ) (P:d ak) (p:ak)
   (hp:present n p):allowed n (insert p P)=insert (atTime n p) (allowed n P):=by
 ext e
 simp only[allowed,ÿ,t,Set.mem_insert_iff]
 constructor
 · rintro(h | ⟨q,hq | hq,hn,he⟩)
   · exact F (B h)
   · exact B (hq▸he)
   · exact F (F ⟨q,hq,hn,he⟩)
 · rintro(he | h | ⟨q,hq,hn,he⟩)
   · exact F ⟨p,B rfl,hp,he⟩
   · exact B h
   · exact F ⟨q,F hq,hn,he⟩
private theorem a4E (n:ℕ) (P:d ak) (p:ak)
   (hp:¬present n p):allowed n (insert p P)=allowed n P:=by
 ext e
 simp only[allowed,ÿ,t]
 constructor
 · rintro(h | ⟨q,hq | hq,hn,he⟩)
   · exact B h
   · exact(hp (hq▸hn)).elim
   · exact F ⟨q,hq,hn,he⟩
 · rintro(h | ⟨q,hq,hn,he⟩)
   · exact B h
   · exact F ⟨q,F hq,hn,he⟩
private theorem a5l (n:ℕ) (P:d ak) (p:ak)
   (hp:admissible p) (hP:p∉P):
   count (n+1) (allowed n (insert p P))=addEdge (coords p) (count (n+1) (allowed n P)):=by
 by_cases hv:present n p
 · rw[a4J n P p hv]
   exact count_insert (n+1) (allowed n P) p.1 p.2 hv.1 hv.2 (a5c n P p hp hP hv)
 · rw[a4E n P p hv]
   exact a5m (n+1) (allowed n P) p.1 p.2 hv
private theorem a5U (n:ℕ) (Q:List ak) (P:d ak)
   (hn:Q.Nodup) (ha:∀p∈Q,admissible p)
   (hd:∀p∈Q,p∉P):
   (Q.map coords).foldl (fun f p=>addEdge p f) (count (n+1) (allowed n P))=
     count (n+1) (allowed n (Q.toFinset∪P)):=by
 induction Q generalizing P with
 | nil=>simp
 | cons q Q ih=>
   have hm:=List.nodup_cons.mp hn
   simp only[Ä,k]
   rw[←a5l n P q (ha q (by simp)) (hd q (by simp))]
   rw[ih _ hm.2 (fun p h=>ha p (á _ h)) (by
     intro p hp h
     rcases Finset.mem_insert.1 h with rfl | h0
     ·exact hm.1 hp
     ·exact hd p (á _ hp) h0)]
   congr 2
   ext p
   simp only[List.toFinset_cons,ý,t]
   tauto
private theorem a5x (n:ℕ) (e:Edge) (hr:e.1<n+1) (hc:e.2<n+1):e∈allowed n aN.toFinset↔e∈a0:=by
 constructor
 · rintro(h | ⟨p,hp,hv,he⟩)
   · exact h.1
   · have ha:=a3s p|>.1 (List.mem_toFinset.1 hp)
     have hh:=a3U n p ha hv
     rw[he]
     exact⟨hh.1,Nat.le_of_lt hh.2.1⟩
 · intro h
   have hn:e.1≠e.2/\K e.1 e.2<=9:=h
   by_cases hh:e.1<n/\e.2<n
   · exact B ⟨h,B hh⟩
   by_cases hd:K e.1 e.2=9
   · exact B ⟨h,F hd⟩
   have h0:K e.1 e.2<9:=by omega
   have h3:=hn.2
   unfold K at h0
   let i:Fin 9:=⟨n-e.1,by omega⟩
   let j:Fin 9:=⟨n-e.2,by omega⟩
   have ha:admissible (i,j):=by
     change(n-e.1=0/\0<n-e.2)\/(0<n-e.1/\n-e.2=0)
     have:=hn.1
     omega
   exact F ⟨(i,j),List.mem_toFinset.2 ((a3s _).2 ha),
     ⟨by change n-e.1<n+1;omega,by change n-e.2<n+1;omega⟩,
     ľ (by change e.1=n+1-1-(n-e.1);omega) (by change e.2=n+1-1-(n-e.2);omega)⟩
private theorem a5K (n:ℕ) {A B:Set Edge}
   (h:∀e:Edge,e.1<n->e.2<n->(e∈A↔e∈B)):count n A=count n B:=by
 funext b
 apply R
 let aux (P Q:Set Edge) (hv:∀e:Edge,e.1<n->e.2<n->e∈P->e∈Q)
     (M:ax n P b):ax n Q b:=
   ⟨M.val,⟨fun e he=>by
     obtain⟨h1,h2,h3⟩:=M.prop.1.inside e he
     exact⟨h1,h2,hv e h1 h2 h3⟩,M.prop.1.clash,M.prop.1.closed⟩,M.prop.2⟩
 exact
   { toFun:=aux A B (fun e h1 h2=>(h e h1 h2).1)
     invFun:=aux B A (fun e h1 h2=>(h e h1 h2).2)
     left_inv:=fun _=>H rfl
     right_inv:=fun _=>H rfl}
private theorem a4g (n:ℕ):count (n+1) a0=step (count n a0):=by
 have h0:(count n a0∘aa)=count (n+1) (allowed n ∅):=by
   have ha:allowed n ∅ =aQ n:=by
     ext e
     simp[allowed]
   rw[ha]
   funext b
   exact(a5B n b).symm
 rw[step,←a3n,h0,a5U n aN ∅ a5o
   (fun p hp=>(a3s p).1 hp) (by simp),Finset.union_empty]
 exact(a5K (n+1) (a5x n)).symm
private theorem a4f (E:O):Z 0 E=blank:=by
 apply aY<;>intro i<;>simp[blank,f,aw,av]
private theorem a5V:af 0 a0 ∅ :=by
 constructor<;>simp[b1]
private theorem count_zero:count 0 a0=(initial:State->ℕ):=by
 classical
 funext b
 have h (M:ax 0 a0 b):M.val= ∅ :=by
   apply Finset.eq_empty_iff_forall_notMem.2
   intro e he
   exact Nat.not_lt_zero _ (M.prop.1.inside e he).1
 by_cases hb:b=blank
 · subst b
   simp only[initial,if_true]
   apply Nat.card_eq_one_iff_exists.2
   refine⟨⟨∅,a5V,a4f ∅⟩,fun M=>H ?_⟩
   exact h M
 · simp only[initial,hb,if_false]
   exact Nat.card_eq_zero.2 (B ⟨fun M=>hb (M.prop.2.symm.trans (a4f _))⟩)
private theorem covered (n:ℕ) (M:ax n a0 blank) (i:Fin n):(∃j,(i.val,j)∈M.val)/\(∃j,(j,i.val)∈M.val):=by
 by_cases h:i.val+9<n
 · exact M.prop.1.closed i.val h
 have hi:=i.isLt
 let k:Fin 9:=⟨n-1-i.val,by omega⟩
 have hl:¬(k.val<n/\ai M.val (n-1-k.val)):=by
   rw[←aw,M.prop.2]
   simp[blank]
 have hr:¬(k.val<n/\ah M.val (n-1-k.val)):=by
   rw[←av,M.prop.2]
   simp[blank]
 have hk:k.val<n:=by change n-1-i.val<n;omega
 have he:n-1-k.val=i.val:=by change n-1-(n-1-i.val)=i.val;omega
 rw[he]at hl hr
 have h0:¬ai M.val i.val:=fun hf=>hl ⟨hk,hf⟩
 have h3:¬ah M.val i.val:=fun hf=>hr ⟨hk,hf⟩
 simpa only[ai,ah,not_forall,not_not]using And.intro h0 h3
private def a4j (n:ℕ):={σ:ë (Fin n)//∀i:Fin n,σ i≠i/\K (σ i).val i.val<=9}
private def graph {n:ℕ} (σ:ë (Fin n)):O:=Finset.univ.image (fun i:Fin n=>(i.val,(σ i).val))
private theorem mem_graph {n:ℕ} (σ:ë (Fin n)) (r c:ℕ):(r,c)∈graph σ↔∃i:Fin n,i.val=r/\(σ i).val=c:=by
 simp[graph,Finset.mem_image]
private def a5N {n:ℕ} (S:a4j n):ax n a0 blank:=by
 let σ:=S.val
 refine⟨graph σ,⟨?_,?_,?_⟩,?_⟩
 · rintro⟨r,c⟩ he
   obtain⟨i,rfl,rfl⟩:=(mem_graph σ _ _).1 he
   refine⟨i.isLt,(σ i).isLt,?_⟩
   exact⟨fun h=>(S.prop i).1 (Q h.symm),by rw[Ĝ];exact(S.prop i).2⟩
 · intro r c r' c' he h0
   obtain⟨i,rfl,rfl⟩:=(mem_graph σ _ _).1 he
   obtain⟨j,rfl,rfl⟩:=(mem_graph σ _ _).1 h0
   exact⟨fun h=>congrArg (fun i=>(σ i).val) (Q h),
        fun h=>congrArg P (σ.injective (Q h))⟩
 · intro i hi
   let x:Fin n:=⟨i,by omega⟩
   exact⟨⟨(σ x).val,(mem_graph σ _ _).2 ⟨x,rfl,rfl⟩⟩,⟨(σ.symm x).val,(mem_graph σ _ _).2 ⟨σ.symm x,rfl,by simp[x]⟩⟩⟩
 · apply aY<;>intro i
   · simp only[blank,f,ne_eq,aw]
     rintro⟨hi,hf⟩
     let x:Fin n:=⟨loc n i,by unfold loc;omega⟩
     exact hf _ ((mem_graph σ _ _).2 ⟨x,rfl,rfl⟩)
   · simp only[blank,f,ne_eq,av]
     rintro⟨hi,hf⟩
     let x:Fin n:=⟨loc n i,by unfold loc;omega⟩
     exact hf _ ((mem_graph σ _ _).2 ⟨σ.symm x,rfl,congrArg P (σ.apply_symm_apply x)⟩)
private theorem a4S (n:ℕ):Ĳ (a5N (n:=n)):=by
 constructor
 · intro S T h
   apply H
   ext i
   have hg:graph S.val=graph T.val:=congrArg (fun M:ax n a0 blank=>M.val) h
   have he:=(mem_graph S.val i.val (S.val i).val).2 ⟨i,rfl,rfl⟩
   rw[hg]at he
   obtain⟨j,hj,hk⟩:=(mem_graph T.val _ _).1 he
   have heq:j=i:=Q hj
   subst j
   exact hk.symm
 · intro M
   classical
   let f (i:Fin n):Fin n:=
     ⟨Ā (covered n M i).1,(M.prop.1.inside _ (Ç (covered n M i).1)).2.1⟩
   have hm (i:Fin n):(i.val,(f i).val)∈M.val:=Ç (covered n M i).1
   have hf:w f:=by
     intro i j h
     exact Q ((M.prop.1.clash _ _ _ _ (hm i) (hm j)).2 (congrArg P h))
   let σ:=ò f (Finite.injective_iff_bijective.1 hf)
   have hσ (i:Fin n):σ i≠i/\K (σ i).val i.val<=9:=by
     have hs:=(M.prop.1.inside _ (hm i)).2.2
     exact⟨fun he=>hs.1 (congrArg P he).symm,by rw[Ĝ];exact hs.2⟩
   refine⟨⟨σ,hσ⟩,H ?_⟩
   change graph σ=M.val
   ext ⟨r,c⟩
   rw[mem_graph]
   constructor
   · rintro⟨i,rfl,rfl⟩
     exact hm i
   · intro he
     let i:Fin n:=⟨r,(M.prop.1.inside _ he).1⟩
     exact⟨i,rfl,(M.prop.1.clash _ _ _ _ (hm i) he).1 rfl⟩
private theorem a3S (n:ℕ):OMA.S_oeis_a259782.sequence n=count n a0 blank:=by
 classical
 have h:=R (ò _ (a4S n))
 change OMA.S_oeis_a259782.sequence n=L (ax n a0 blank)
 rw[←h,OMA.S_oeis_a259782.sequence]
 change _=L {σ:ë (Fin n)// ∀i:Fin n,σ i≠i/\K (σ i).val i.val<=9}
 rw[Â]
 exact(Ģ _ (fun σ=>by simp[a4j])).symm
private abbrev Balanced:={b:State//balance b}
private noncomputable def a3w:State≃d G:=by
 classical
 exact
   { toFun:=fun b=>Finset.univ.filter (fun i=>b i)
     invFun:=fun s i=>decide (i∈s)
     left_inv:=fun b=>by funext i;simp
     right_inv:=fun s=>by ext i;simp}
private def aE (b:State):State:=fun i=>if i.val<9 then b i else !(b i)
private noncomputable def a3q:State≃d G:=(Function.Involutive.toPerm aE (by intro b;funext i;by_cases hi:i.val<9<;>simp[aE,hi])).trans a3w
private theorem a5y (b:State):balance b↔(a3q b).card=9:=by
 classical
 have hsum (x:State):
     (a3w x).card=∑i:G,(x i).toNat:=by
   change(Finset.univ.filter (fun i:G=>x i)).card=_
   rw[←Nat.cast_id (Finset.univ.filter (fun i:G=>x i)).card,Finset.natCast_card_filter]
   apply y rfl
   intro i _
   cases x i<;>rfl
 have hL (i:Fin 9):aE b (left i)=b (left i):=by
   simp[aE,left,i.isLt]
 have hR (i:Fin 9):aE b (right i)= !(b (right i)):=by
   have h:¬(right i).val<9:=by change¬9+i.val<9;omega
   simp[aE,h]
 have hc:(∑i:Fin 9,(b (right i)).toNat)+
     (∑i:Fin 9,(!(b (right i))).toNat)=9:=by
   rw[←Finset.sum_add_distrib]
   have hf (i:Fin 9):(b (right i)).toNat+(!(b (right i))).toNat=1:=by
     cases b (right i)<;>decide
   simp[hf]
 change balance b↔(a3w (aE b)).card=9
 rw[hsum,Fin.sum_univ_add (a:=9) (b:=9)]
 change balance b↔
     (∑i:Fin 9,(aE b (left i)).toNat)+(∑i:Fin 9,(aE b (right i)).toNat)=9
 simp only[balance,hL,hR]
 omega
private theorem a5k:L Balanced=48620:=by
 classical
 let S:=(Ĩ:d G).powersetCard 9
 have e:Balanced≃↥S:=
   a3q.subtypeEquiv (fun b=>by
     change balance b↔a3q b∈S
     rw[Finset.mem_powersetCard_univ]
     exact a5y b)
 rw[R e,Â,Ļ]
 change((Ĩ:d G).powersetCard 9).card=_
 rw[Finset.card_powersetCard,Finset.card_univ,ā]
 decide
private def mirror (b:Balanced):Balanced:=⟨trans b.val,(a3m _).2 b.prop⟩
private theorem mirror_mirror (b:Balanced):mirror (mirror b)=b:=H (a4e _)
private theorem a3F (i:Fin 9):side (left i)=right i:=by
 apply Q
 simp[side,left,right,ħ,Ã (by have:=i.isLt;omega:i.val+9<18)]
private theorem bj (i:G):side (side i)=i:=by
 simp[side,add_assoc,show(9+9:G)=0 by decide]
private theorem a6d (i:Fin 9):side (right i)=left i:=by
 rw[←a3F,bj]
private theorem a5Q:L {b:Balanced//mirror b=b}=512:=by
 let h0 (l:Fin 9->Bool):State:=
   fun i=>Í (motive:=fun _=>Bool) l l i
 have hl (l:Fin 9->Bool) (i:Fin 9):h0 l (left i)=l i:=ï i
 have hr (l:Fin 9->Bool) (i:Fin 9):h0 l (right i)=l i:=ê i
 let h3 (l:Fin 9->Bool):{b:Balanced//mirror b=b}:=
   ⟨⟨h0 l,by simp[balance,hl,hr]⟩,H (by
     apply aY
     ·intro i
      simp[mirror,trans,a3F,hl,hr]
     ·intro i
      simp[mirror,trans,a6d,hl,hr])⟩
 have eq:{b:Balanced//mirror b=b}≃(Fin 9->Bool):=
   { toFun:=fun b i=>b.val.val (left i)
     invFun:=h3
     left_inv:=fun M=>H (H (by
      change h0 (fun i=>M.val.val (left i))=M.val.val
      apply aY
      ·intro i
       exact hl _ i
      ·intro i
       rw[hr]
       have h:=congrArg (fun x:Balanced=>x.val (left i)) M.prop
       change M.val.val (side (left i))=_ at h
       rwa[a3F,eq_comm]at h))
     right_inv:=fun l=>funext (hl l)}
 rw[R eq,Â,ļ,ā,ĸ]
 decide
private noncomputable instance aV6:Fintype Balanced:=Ă _
private noncomputable def al (b:Balanced):=(ă Balanced b).val
private theorem a4p:w al:=fun a b h=>
 (ă Balanced).injective (Q h)
private abbrev ab:={b:Balanced//al b<=al (mirror b)}
private noncomputable instance aV9:Fintype ab:=Ă _
private abbrev a4A:={b:Balanced//al b<al (mirror b)}
private abbrev a4z:={b:Balanced//al (mirror b)<al b}
private abbrev a6J:={b:Balanced//mirror b=b}
private noncomputable def rep (b:Balanced):ab:=if h:al b<=al (mirror b)then⟨b,h⟩else⟨mirror b,by rw[mirror_mirror];omega⟩
private theorem a6u (b:ab):rep b.val=b:=by
 simp[rep,b.prop]
private theorem a6a (b:Balanced):rep (mirror b)=rep b:=by
 unfold rep
 simp only[mirror_mirror]
 by_cases h:al b<=al (mirror b)
 · by_cases h':al (mirror b)<=al b
   · have he:mirror b=b:=a4p (by omega)
     simp[h,h',he]
   · simp[h,h',mirror_mirror]
 · have h':al (mirror b)<=al b:=by omega
   simp[h,h']
private theorem card_orbit:Ń ab=24566:=by
 classical
 have h₁:L Balanced=L ab+L a4z:=by
   let P (b:Balanced):=al b<=al (mirror b)
   rw[←R (à P),ñ]
   congr 1
   apply R
   exact Equiv.subtypeEquivRight (fun b=>by change(¬al b<=al (mirror b))↔_;omega)
 have h₂:L a4z=L a4A:=by
   apply R
   exact
     { toFun:=fun b=>⟨mirror b.val,by rw[mirror_mirror];exact b.prop⟩
       invFun:=fun b=>⟨mirror b.val,by rw[mirror_mirror];exact b.prop⟩
       left_inv:=fun b=>H (mirror_mirror _)
       right_inv:=fun b=>H (mirror_mirror _)}
 have h₃:L ab=L a6J+L a4A:=by
   let P (b:ab):=mirror b.val=b.val
   rw[←R (à P),ñ]
   congr 1
   · apply R
     exact
      { toFun:=fun b=>⟨b.val.val,b.prop⟩
        invFun:=fun b=>⟨⟨b.val,by rw[b.prop]⟩,b.prop⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl}
   · apply R
     exact
      { toFun:=fun b=>⟨b.val.val,lt_of_le_of_ne b.val.prop (fun h=>b.prop (a4p h.symm))⟩
        invFun:=fun b=>⟨⟨b.val,b.prop.le⟩,fun h=>b.prop.ne (by rw[h])⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl}
 rw[a5k,h₂]at h₁
 rw[a5Q]at h₃
 rw[←Â]
 omega
private def supported {R:Type*} [Zero R] (f:State->R):Prop:= ∀b,¬balance b->f b=0
private def symmetric {R:Type*} (f:State->R):Prop:= ∀b,f (trans b)=f b
private theorem a4Z {R:Type*} [AddZeroClass R] (i j:Fin 9) (f:State->R)
   (hf:supported f):supported (addEdge (left i,right j) f):=by
 intro b hb
 have hh:set b (left i) (right j)=b (right j):=N (z (left_ne_right i j)) _ _
 simp only[addEdge,Î,hf b hb,zero_add,raise,hh]
 by_cases hi:b (left i)=false
 · by_cases hj:b (right j)=false
   · simp[hi,hj,hf _ (fun h=>hb ((a5J b i j hi hj).1 h))]
   · simp[hi,Ë hj]
 · simp[Ë hi]
private theorem a5g {R:Type*} [AddZeroClass R] (f:State->R)
   (hf:supported f):supported (step f):=by
 rw[step,←a3n]
 have h₀:supported (f∘aa):=fun b hb=>hf (aa b) (fun h=>hb ((a5z _).1 h))
 generalize f∘aa=g at*
 generalize aN=Q
 induction Q generalizing g with
 | nil=>exact h₀
 | cons p Q ih=>
     simp only[Ä,k]
     exact ih _ (a4Z p.1 p.2 _ h₀)
private theorem a6w (b:State) (i:G):trans (set b i)=set (trans b) (side i):=by
 funext k
 have h:side k=i↔k=side i:=by
   constructor<;>intro h
   · rw[←h,bj]
   · rw[h,bj]
 simp[trans,set,M,h]
private theorem a4b {R:Type*} [Zero R] (i:G) (f:State->R):(raise i f)∘trans=raise (side i) (f∘trans):=by
 funext b
 simp only[m,raise,a6w,bj]
 rfl
private theorem a6g {R:Type*} [AddCommMonoid R] (p:G×G) (f:State->R):(addEdge p f)∘trans=addEdge (side p.2,side p.1) (f∘trans):=by
 change f∘trans+(raise p.1 (raise p.2 f))∘trans=_
 rw[a4b,a4b,aX (side p.1) (side p.2)]
 rfl
private theorem a6h {R:Type*} [AddCommMonoid R] (P:List (G×G)) (f:State->R):(P.foldl (fun f p=>addEdge p f) f)∘trans=
     (P.map fun p=>(side p.2,side p.1)).foldl (fun f p=>addEdge p f) (f∘trans):=by
 induction P generalizing f with
 | nil=>rfl
 | cons p P ih=>simp only[k,Ä,ih,a6g]
private theorem a4X {R:Type*} [AddCommMonoid R] (P:List (G×G))
   (p:G×G) (f:State->R):
   addEdge p (P.foldl (fun f p=>addEdge p f) f)=
     P.foldl (fun f p=>addEdge p f) (addEdge p f):=by
 induction P generalizing f with
 | nil=>rfl
 | cons q P ih=>
   simp only[k,ih,a5v p q]
private theorem a6l {R:Type*} [AddCommMonoid R] (P Q:List (G×G)) (f:State->R):(P++Q).foldl (fun f p=>addEdge p f) f=
     (Q++P).foldl (fun f p=>addEdge p f) f:=by
 simp only[List.foldl_append]
 induction Q generalizing f with
 | nil=>rfl
 | cons q Q ih=>
     simp only[k]
     rw[a4X,ih]
private theorem a5h {R:Type*} [AddCommMonoid R] (f:State->R)
   (hf:symmetric f):symmetric (step f):=by
 have h0:(f∘aa)∘trans=f∘aa:=by
   funext b
   simp only[m,a6b]
   exact hf (aa b)
 have he:b5.map (fun p=>(side p.2,side p.1))=b8:=by decide
 have hw:b8.map (fun p=>(side p.2,side p.1))=b5:=by decide
 have ht:step f∘trans=step f:=by
   rw[step,a6h,Č,he,hw,h0,a6l]
 exact fun b=>congrFun ht b
private theorem a4Y (p:G×G):w (addEdge p:(State->ℤ)->(State->ℤ)):=by
 let N:(State->ℤ)->(State->ℤ):=fun f=>raise p.1 (raise p.2 f)
 have hN (f:State->ℤ):N (N f)=0:=by
   change raise p.1 (raise p.2 (raise p.1 (raise p.2 f)))=0
   rw[aX p.2 p.1,a5Z]
 intro f g h
 have h₁:=congrArg N h
 change f+N f=g+N g at h
 change N (f+N f)=N (g+N g)at h₁
 simp only[N,a3E]at h₁
 change N f+N (N f)=N g+N (N g)at h₁
 simp only[hN,add_zero]at h₁
 rw[h₁]at h
 exact add_right_cancel h
private theorem a5f:w (step:(State->ℤ)->(State->ℤ)):=by
 have h0 (P:List (G×G)):
     w (fun f:State->ℤ=>P.foldl (fun f p=>addEdge p f) f):=by
   induction P with
   | nil=>exact fun _ _ h=>h
   | cons p P ih=>exact ih.comp (a4Y p)
 intro f g h
 have he:=h0 _ h
 funext b
 have hb:=congrFun he (aP b)
 simpa[m,a4d]using hb
private def a4t (i:G):e ℤ (State->ℤ)where
 toFun:=raise i
 map_add':=a3E i
 map_smul' a f:=by
   funext b
   by_cases hb:b i=true<;>simp[raise,hb]
private def a6F:e ℤ (State->ℤ)where
 toFun:=fun f=>f∘aa
 map_add':=by intros;rfl
 map_smul':=by intros;rfl
private def a4l (T:e ℤ (State->ℤ)) (p:G×G):e ℤ (State->ℤ):=(ń+(a4t p.1).comp (a4t p.2)).comp T
private def a3J:e ℤ (State->ℤ):=(b5++b8).foldl a4l a6F
private theorem a5t (f:State->ℤ):a3J f=step f:=by
 have h (P:List (G×G)) (A:e ℤ (State->ℤ)):
     (P.foldl a4l A) f=P.foldl (fun g p=>addEdge p g) (A f):=by
   induction P generalizing A with
   | nil=>rfl
   | cons p P ih=>exact ih _
 exact h _ _
private noncomputable def expand (f:ab->ℤ) (b:State):ℤ:=by
 classical
 exact if h:balance b then f (rep ⟨b,h⟩)else 0
private theorem a5T (f:ab->ℤ) (b:ab):expand f b.val.val=f b:=by
 simp[expand,b.val.prop,a6u]
private theorem a4L (f:ab->ℤ):supported (expand f):=by
 intro b h
 simp[expand,h]
private theorem a4M (f:ab->ℤ):symmetric (expand f):=by
 intro b
 by_cases hb:balance b
 · have ht:=(a3m b).2 hb
   simp only[expand,dif_pos hb,dif_pos ht]
   exact congrArg f (a6a (⟨b,hb⟩:Balanced))
 · have ht:¬balance (trans b):=fun h=>hb ((a3m b).1 h)
   simp[expand,hb,ht]
private theorem a3N (f:State->ℤ) (hs:supported f) (ht:symmetric f):expand (fun b=>f b.val.val)=f:=by
 classical
 funext b
 by_cases hb:balance b
 · simp only[expand,dif_pos hb,rep]
   split
   · rfl
   · exact ht b
 · simp[expand,hb,hs b hb]
private noncomputable def a3y:(ab->ℤ)→ₗ[ℤ] (State->ℤ)where
 toFun:=expand
 map_add' f g:=by
   funext b
   by_cases hb:balance b<;>simp[expand,hb]
 map_smul' a f:=by
   funext b
   by_cases hb:balance b<;>simp[expand,hb]
private def a4c:(State->ℤ)→ₗ[ℤ] (ab->ℤ)where
 toFun f b:=f b.val.val
 map_add':=by intros;rfl
 map_smul':=by intros;rfl
private noncomputable def aG:e ℤ (ab->ℤ):=a4c.comp (a3J.comp a3y)
private theorem a4R (f:ab->ℤ):a3y f=expand f:=rfl
private theorem a4K (f:State->ℤ) (b:ab):a4c f b=f b.val.val:=rfl
private theorem a4U (f:ab->ℤ):aG f=fun b:ab=>a3J (expand f) b.val.val:=by
 funext b
 simp only[aG,ĩ,a4R,a4K]
private theorem a3i (f:ab->ℤ):expand (aG f)=step (expand f):=by
 rw[a4U]
 calc
   _=expand (fun b:ab=>step (expand f) b.val.val):=
      congrArg (fun g:State->ℤ=>expand (fun b:ab=>g b.val.val))
       (a5t (expand f))
   _=_:=a3N _ (a5g _ (a4L f)) (a5h _ (a4M f))
private theorem a5q:w aG:=by
 intro f g h
 have he:expand f=expand g:=a5f (by
   rw[←a3i,←a3i,h])
 funext b
 simpa only[a5T]using congrFun he b
private theorem a4k {R:Type*} [AddMonoidWithOne R] (f:State->ℕ):(fun b=>((step (R:=ℕ) f b:ℕ):R))=step (fun b=>(f b:R)):=by
 have hcast (P:List (G×G)) (g:State->ℕ):
     (fun b=>((P.foldl (fun g p=>addEdge p g) g) b:R))=
      P.foldl (fun g p=>addEdge p g) (fun b=>(g b:R)):=by
   induction P generalizing g with
   | nil=>rfl
   | cons p P ih=>
      simp only[k,ih]
      congr 1
      funext b
      simp only[addEdge,Î,raise,Nat.cast_add]
      by_cases h:b p.1=true<;>by_cases h':set b p.1 p.2=true<;>simp[h,h']
 exact hcast _ (f∘aa)
private theorem a4Q (n:ℕ):(fun b=>(count (n+1) a0 b:ℤ))=step (fun b=>(count n a0 b:ℤ)):=by
 rw[a4g]
 exact a4k (R:=ℤ) (count n a0)
private noncomputable def b2 (b:ab):ℤ:=if b.val.val=blank then 1 else 0
private theorem a5C:expand b2=fun b=>(count 0 a0 b:ℤ):=by
 rw[count_zero]
 change expand (fun b=>(initial b.val.val:ℤ))=_
 have he (b:State):((initial b:ℕ):ℤ)=initial b:=by
   by_cases h:b=blank<;>simp[initial,h]
 simp only[he]
 apply a3N
 · intro b hb
   have h0:b≠blank:=fun h=>hb (h.symm▸a5i)
   simp[initial,h0]
 · intro b
   have h:trans b=blank↔b=blank:=by
     constructor
     ·intro h
      have he:=congrArg trans h
      rw[a4e]at he
      exact he
     ·rintro rfl
      rfl
   simp[initial,h]
private theorem a5O (n:ℕ):expand ((aG^n) b2)=(fun b=>(count n a0 b:ℤ)):=by
 induction n with
 | zero=>simpa using a5C
 | succ n ih=>
     rw[pow_succ',Module.End.mul_apply,a3i,ih,a4Q]
private theorem a4C {I:Type} [Fintype I]
   (T:e ℤ (I->ℤ)) (hT:w T) (v:I->ℤ)
   (L:(I->ℤ)→ₗ[ℤ] ℤ) (d:ℕ) (h3:T.charpoly.natDegree=d):
   ∃c:ℕ->ℤ,c 0≠0/\∀n:ℕ,L ((T^(n+d)) v)=∑j:Fin d,c j.val*L ((T^(n+j.val)) v):=by
 classical
 let p:=T.charpoly
 have hh:ŀ T= ⊥ :=LinearMap.ker_eq_bot.2 hT
 have h9:Ł T≠0:=
   fun h=>(LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) hh
 have hl:p.coeff 0≠0:=by
   intro hz
   apply h9
   let B:=Pi.basisFun ℤ I
   rw[←ĥ B,Matrix.det_eq_sign_charpoly_coeff,ē T B]
   change _*p.coeff 0=0
   rw[hz,mul_zero]
 refine⟨fun j=>-p.coeff j,neg_ne_zero.mpr hl,fun n=> ?_⟩
 have hP:Ľ T p=0:=ć T
 have heq:=(ĝ T).as_sum
 change p=_ at heq
 rw[h3]at heq
 rw[heq]at hP
 simp only[map_add,map_pow,ĳ,map_sum,map_mul,Ĵ,Ą,smul_mul_assoc,one_mul]at hP
 rw[←Fin.sum_univ_eq_sum_range]at hP
 have h0:=congrArg (fun A:e ℤ (I->ℤ)=>L (A ((T^n) v))) hP
 have hpow (k:ℕ):L ((T^k) ((T^n) v))=L ((T^(n+k)) v):=by
   rw[←Module.End.mul_apply,←pow_add,add_comm k n]
 simp only[į,İ,Ī,map_add,map_sum,map_smul,hpow,ī,map_zero]at h0
 simp only[zsmul_eq_mul]at h0
 change L ((T^(n+d)) v)+∑j:Fin d,p.coeff j.val*L ((T^(n+j.val)) v)=0 at h0
 simp only[neg_mul,Finset.sum_neg_distrib]
 omega
private theorem a4H: ∃c:Fin 24566->ℤ,c 0≠0/\∀n:ℕ,(OMA.S_oeis_a259782.sequence (n+24566):ℤ)= ∑j:Fin 24566,c j*(OMA.S_oeis_a259782.sequence (n+j.val):ℤ):=by
 let L:=(Ŀ (R:=ℤ) blank).comp a3y
 have h0:aG.charpoly.natDegree=24566:=by
   rw[č,Module.finrank_fintype_fun_eq_card,card_orbit]
 obtain⟨c,h₀,h⟩:=a4C aG a5q b2 L 24566 h0
 have h3 (k:ℕ):L ((aG^k) b2)=(OMA.S_oeis_a259782.sequence k:ℤ):=by
   change expand ((aG^k) b2) blank=_
   rw[a3S]
   exact congrFun (a5O k) blank
 exact⟨fun j=>c j.val,h₀,fun n=>by simpa only[h3]using h n⟩
private def an (w p n:ℕ):ℕ:=í w (fun k a=>a||| (a<<<(3*(p<<<k)))) n
private def span (s:ℕ):=(1<<<(3*s))-1
private def mask (i:ℕ):=
 let s:=1<<<i
 an ((span s)<<<(3*s)) (2*s) (18-(i+1))
private def full:=span 262144
private def ones:=an 1 1 18
private def digit (w i:ℕ):=w/8^i%8
private def ar (N:ℕ) (d:ℕ->ℕ):=Ö 8 (ą fun i:Fin N=>d i)
private theorem a5R (w i r:ℕ) (hr:r<3):(digit w i).testBit r=w.testBit (3*i+r):=by
 unfold digit
 rw[show(8:ℕ)=2^3 by decide,Nat.testBit_mod_two_pow]
 simp only[hr,decide_true,Bool.true_and]
 rw[←pow_mul,Nat.testBit_div_two_pow,ó]
private theorem a4N (l:List ℕ) (h:∀x∈l,x<8) (i:ℕ):digit (Ö 8 l) i=l[i]?.getD 0:=by
 unfold digit
 rw[Nat.ofDigits_div_pow_eq_ofDigits_drop i (by decide:0<8) l h]
 rw[show l[i]? =(l.drop i)[0]? by rw[List.getElem?_drop,Nat.add_zero]]
 cases he:l.drop i with
 | nil=>simp
 | cons a tl=>
     have ha:a<8:=h a (List.mem_of_mem_drop (by rw[he];simp))
     rw[Ò,Ñ,Ã ha]
     rfl
private theorem a4h {N:ℕ} (f:ℕ->ℕ) (hf:∀i,i<N->f i<8) (i:ℕ):digit (ar N f) i=if i<N then f i else 0:=by
 unfold ar
 rw[a4N]
 · by_cases hi:i<N
   · simp[hi,List.getElem?_eq_getElem]
   · rw[List.getElem?_eq_none (by simpa using Õ hi)]
     simp[hi]
 · intro x hx
   obtain⟨i,rfl⟩:=List.mem_ofFn.mp hx
   exact hf i i.isLt
private theorem a6C (N:ℕ) (f g:ℕ->ℕ):ar N (fun i=>f i+g i)=ar N f+ar N g:=by
 unfold ar
 rw[Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq
     (by simp:(ą (fun i:Fin N=>f i)).length=
           (ą (fun i:Fin N=>g i)).length)]
 congr 1
 apply List.ext_getElem
 · simp
 · intro i hi hj
   simp
private theorem a5D (m:ℕ) (l:List ℕ):Ö 8 (l.map (m* ·))=m*Ö 8 l:=by
 induction l with
 | nil=>simp
 | cons a l ih=>simp only[Ä,Ò,ih];ring
private theorem a6D (N m:ℕ) (f:ℕ->ℕ):ar N (fun i=>m*f i)=m*ar N f:=by
 unfold ar
 rw[←a5D,List.map_ofFn]
 rfl
private theorem a4a (w p n k:ℕ)
   (_hp:0<p) (hw:∀k≥3*p,w.testBit k=false):
   (an w p n).testBit k=(decide (k<3*p*2^n)&&w.testBit (k%(3*p))):=by
 induction n generalizing k with
 | zero=>
     simp only[an,Nat.rec_zero,pow_zero,mul_one]
     by_cases hk:k<3*p
     ·simp[hk,Ã hk]
     ·simp[hk,hw k (by omega)]
 | succ n ih=>
     change(an w p n||| (an w p n<<<(3*(p<<<n)))).testBit k=_
     have hs:3*(p<<<n)=3*p*2^n:=by rw[g];ac_rfl
     rw[Ė,Ú,hs,ih,ih,pow_succ,←mul_assoc]
     by_cases hk:k<3*p*2^n
     ·have hh:k<3*p*2^n*2:=by omega
      simp[hk,hh,show¬3*p*2^n<=k by omega]
     ·have hh:(k-3*p*2^n<3*p*2^n)↔k<3*p*2^n*2:=by omega
      have h0:(k-3*p*2^n)%(3*p)=k%(3*p):=by
       have he:k=(k-3*p*2^n)+(3*p)*2^n:=by omega
       conv_rhs=>rw[he,Ñ]
      simp[hk,show 3*p*2^n<=k by omega,hh,h0]
private theorem a4q (s k:ℕ):(span s).testBit k=decide (k<3*s):=by
 simp only[span,g,one_mul,Nat.testBit_two_pow_sub_one]
private theorem a6m (k:ℕ):full.testBit k=decide (k<3*262144):=a4q _ _
private theorem a6o (i k:ℕ) (hi:i<18):(mask i).testBit k=(decide (k<3*262144)&&(k/3).testBit i):=by
 have hpow:2^i*2^(18-(i+1))*2=(262144:ℕ):=by
   rw[←pow_add,←pow_succ,show i+(18-(i+1))+1=18 by omega]
   decide
 have h0 (t:ℕ):
     ((span (2^i))<<<(3*2^i)).testBit t=(decide (3*2^i<=t)&&decide (t<3*(2*2^i))):=by
   rw[Ú,a4q]
   rw[p]
   simp only[o,decide_eq_true_eq]
   omega
 unfold mask
 rw[g,one_mul,a4a _ _ _ _ (by positivity) (by intro t ht;simp[h0,show¬t<3*(2*2^i) by omega])]
 rw[h0]
 have h3:3*(2*2^i)*2^(18-(i+1))=3*262144:=by
   rw[←hpow]
   ring
 rw[h3,show decide (k%(3*(2*2^i))<3*(2*2^i))=true by
    exact decide_eq_true (v _ (by positivity))]
 simp only[Bool.and_true,Æ]
 congr 1
 congr 1
 have hs:0<3*2^i:=by positivity
 rw[show 3*(2*2^i)=(3*2^i)*2 by ring,r,←À]
 have hb:=v k (show 0<(3*2^i)*2 by positivity)
 have hd:=(Nat.div_lt_iff_lt_mul hs).2 (show k%(3*2^i*2)<2*(3*2^i) by omega)
 apply propext
 constructor
 · intro h
   have h':=(Û hs).2 (show 1*(3*2^i)<=k%(3*2^i*2) by omega)
   omega
 · intro h
   have h':=(Û hs).1 (show 1<=k%(3*2^i*2)/(3*2^i) by omega)
   omega
private def bk (b:State):BitVec 18:=(BitVec.ofBoolListLE (ą b)).cast (by simp)
private def Y (b:State):ℕ:=(bk b).toNat
private def bits (k:ℕ):State:=fun i=>k.testBit i.val
private theorem ba (b:State):Y b<262144:=(bk b).isLt
private theorem aZ (b:State) (i:G):(Y b).testBit i.val=b i:=by
 change(bk b).getLsbD i.val=b i
 simp only[bk,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
 rw[List.getElem?_eq_getElem (by simpa using i.isLt),Option.getD_some,List.getElem_ofFn]
private theorem a4s (b:State):bits (Y b)=b:=funext (aZ b)
private theorem b3 (k i:ℕ) (hk:k<262144) (hi:18<= i):k.testBit i=false:=Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by decide:0<2) hi))
private theorem a6B (k:ℕ) (hk:k<262144):Y (bits k)=k:=by
 apply x
 intro i
 by_cases hi:i<18
 · exact aZ (bits k) ⟨i,hi⟩
 · rw[b3 _ _ (ba _) (by omega),b3 _ _ hk (by omega)]
private def a6A:State≃Fin 262144 where
 toFun b:=⟨Y b,ba b⟩
 invFun k:=bits k.val
 left_inv:=a4s
 right_inv k:=Q (a6B k.val k.isLt)
private theorem a6j:Y blank=0:=by
 apply x
 intro i
 rw[Ć]
 by_cases hi:i<18
 · exact aZ blank ⟨i,hi⟩
 · exact b3 _ _ (ba _) (by omega)
private theorem a5H (k i j:ℕ) (hi:k.testBit i=false):(k+2^i).testBit j=(if i=j then true else k.testBit j):=by
 have hr:=v k (Nat.two_pow_pos i)
 have he:2^i*(k/2^i)+k%2^i=k:=by
   have:=Ď k (2^i)
   omega
 have hs:2^i*(k/2^i+1)+k%2^i=k+2^i:=by
   rw[Ĭ,mul_one]
   omega
 conv_lhs=>rw[←hs,Ï _ hr]
 conv_rhs=>rw[←he,Ï _ hr]
 have h0:k/2^i%2=0:=by
   rw[Æ]at hi
   have:k/2^i%2≠1:=of_decide_eq_false hi
   omega
 have hd:(k/2^i+1)/2=(k/2^i)/2:=by omega
 by_cases hj:j< i
 · simp[hj,show¬i=j by omega]
 · rcases Nat.eq_or_lt_of_le (show i<=j by omega)with rfl | hh
   · simp[Nat.testBit_zero,h0,show(k/2^i+1)%2=1 by omega]
   · have h9:j-i=(j-i-1)+1:=by omega
     have h3:i≠j:=by omega
     simp only[hj,if_false,h3]
     rw[h9,å,å,hd]
private theorem a3I (b:State) (i:G) (hi:b i=false):Y (set b i)=Y b+2^i.val:=by
 have he:=aZ b i
 rw[hi]at he
 apply x
 intro j
 rw[a5H _ _ _ he]
 by_cases hj:j<18
 · rw[aZ _ ⟨j,hj⟩,aZ _ ⟨j,hj⟩]
   simp[set,M,Fin.ext_iff,eq_comm]
 · rw[b3 _ _ (ba _) (by omega),b3 _ _ (ba _) (by omega)]
   simp[ne_of_lt (i.isLt.trans_le (Õ hj))]
private theorem a6q (N:ℕ) (d:ℕ->ℕ):ar N d=∑i:Fin N,d i.val*8^i.val:=by
 induction N generalizing d with
 | zero=>simp[ar]
 | succ n ih=>
     rw[ar,List.ofFn_succ,Ò,î]
     change d 0+8*ar n (fun i=>d (i+1))=_
     rw[ih,Ü]
     congr 1
     ·simp
     ·apply y rfl
      intro i _
      simp[pow_succ]
      ring
private theorem a3Z: ∃P:(State->ℕ)->ℕ,∀d,P d=ar 262144 (fun k=>d (bits k)):=
 ⟨fun d=>ar 262144 (fun k=>d (bits k)),fun _=>rfl⟩
private noncomputable def J:(State->ℕ)->ℕ:=Ā a3Z
private theorem b4 (d:State->ℕ):J d=ar 262144 (fun k=>d (bits k)):=Ç a3Z d
private theorem a3D (d:State->ℕ):J d=∑b:State,d b*8^(Y b):=by
 rw[b4,a6q]
 symm
 exact ô a6A
   (fun b=>d b*8^(Y b))
   (fun i:Fin 262144=>d (bits i.val)*8^i.val)
   (fun b=>by change d b*8^(Y b)=d (bits (Y b))*8^(Y b);rw[a4s])
private theorem a3z (f g:State->ℕ):J (fun b=>f b+g b)=J f+J g:=by
 simp only[b4]
 exact a6C 262144 (fun k=>f (bits k)) (fun k=>g (bits k))
private theorem a3A (m:ℕ) (f:State->ℕ):J (fun b=>m*f b)=m*J f:=by
 simp only[b4]
 exact a6D 262144 m (fun k=>f (bits k))
private theorem aH (f:State->ℕ) (hf:∀b,f b<8) (k r:ℕ) (hr:r<3):(J f).testBit (3*k+r)=(if k<262144 then f (bits k)else 0).testBit r:=by
 rw[←a5R _ _ _ hr,b4,a4h _ (fun i _=>hf _) k]
private theorem aW (m:ℕ) (P:State->Bool)
   (hm:∀k r,k<262144-> r<3->m.testBit (3*k+r)=P (bits k))
   (f:State->ℕ) (hf:∀b,f b<8):
   J f&&&m=J (fun b=>if P b then f b else 0):=by
 apply x
 intro l
 have hr:l%3<3:=v _ (by decide)
 have hl:3*(l/3)+l%3=l:=by omega
 rw[←hl,n,aH f hf _ _ hr,aH _ (by intro b;split<;>simp[hf]) _ _ hr]
 by_cases hk:l/3<262144
 · rw[hm _ _ hk hr]
   cases P (bits (l/3))<;>simp[hk]
 · simp[hk]
private theorem a3H (f g:State->ℕ) (hf:∀b,f b<8) (hg:∀b,g b<8)
   (hd:∀b,f b=0\/g b=0):
   J f||| J g=J (fun b=>f b+g b):=by
 apply x
 intro l
 have hr:l%3<3:=v _ (by decide)
 have hl:3*(l/3)+l%3=l:=by omega
 have hab (b:State):f b+g b<8:=by rcases hd b with h | h<;>simp[h,hf,hg]
 rw[←hl,Ė,aH f hf _ _ hr,aH g hg _ _ hr,aH _ hab _ _ hr]
 by_cases hk:l/3<262144
 · rcases hd (bits (l/3))with h | h<;>simp[hk,h]
 · simp[hk]
private theorem a5Y (f g:State->ℕ) (hf:∀b,f b<8) (hg:∀b,g b<8)
   (hh:∀b,f b&&&g b<8):
   J f&&&J g=J (fun b=>f b&&&g b):=by
 apply x
 intro l
 have hr:l%3<3:=v _ (by decide)
 have hl:3*(l/3)+l%3=l:=by omega
 rw[←hl,n,aH f hf _ _ hr,aH g hg _ _ hr,aH _ hh _ _ hr]
 by_cases hk:l/3<262144<;>simp[hk]
private theorem a3B (d:State->ℕ) (e:State≃State) (s:ℕ)
   (h:∀b,d b≠0->Y (e b)=Y b+s):
   J d<<<(3*s)=J (d∘e.symm):=by
 rw[g,pow_mul,a3D,a3D,Finset.sum_mul]
 apply ô e
 intro b
 simp only[m,Equiv.symm_apply_apply]
 by_cases hb:d b=0
 · simp[hb]
 · rw[h b hb,pow_add]
   exact Ğ _ _ _
private theorem a3C (d:State->ℕ) (e:State≃State) (s:ℕ)
   (h:∀b,d b≠0->Y b=Y (e b)+s):
   J d>>>(3*s)=J (d∘e.symm):=by
 have hs:=a3B (d∘e.symm) e.symm s (fun b hb=>by
   have h':=h (e.symm b) hb
   rwa[Equiv.apply_symm_apply]at h')
 have hcomp:(d∘e.symm)∘e.symm.symm=d:=by funext b;simp
 rw[hcomp]at hs
 rw[←hs,Á,g,Nat.mul_div_cancel _ (by positivity)]
private theorem bh (k r:ℕ) (hk:k<262144) (hr:r<3):full.testBit (3*k+r)=true:=by
 rw[a6m,decide_eq_true_eq]
 omega
private theorem aV (i:G) (k r:ℕ) (hk:k<262144) (hr:r<3):(mask i.val).testBit (3*k+r)=bits k i:=by
 rw[a6o _ _ i.isLt,show(3*k+r)/3=k by omega]
 simp[show 3*k+r<3*262144 by omega,bits]
private def ay (i:Fin 17):State≃State:=Function.Involutive.toPerm (fun b=>b∘ė i.castSucc i.succ) (by
   intro b
   funext j
   simp[m])
private def V (i:G):State≃State:=Function.Involutive.toPerm (fun b=>M b i (!(b i))) (by
   intro b
   funext j
   by_cases h:j=i<;>simp[M,h])
private theorem b9 (i:Fin 17) (b:State) (j:G):ay i b j=if j=i.castSucc then b i.succ else if j=i.succ then b i.castSucc else b j:=by
 change b (ė i.castSucc i.succ j)=_
 have hn:i.castSucc≠i.succ:=by intro h;have he:=congrArg P h;simp at he
 by_cases h₁:j=i.castSucc
 · subst j
   simp
 by_cases h₂:j=i.succ
 · subst j
   simp[hn.symm]
 · simp[h₁,h₂,Equiv.swap_apply_of_ne_of_ne]
private theorem aO (i:G) (b:State) (j:G):V i b j=if j=i then !(b i)else b j:=by
 change M b i (!(b i)) j=_
 simp[M]
private theorem swap_symm (i:Fin 17):(ay i).symm=ay i:=by
 ext b j
 rfl
private theorem a4m (i:G):(V i).symm=V i:=by
 ext b j
 rfl
private theorem a3R (i:G) (b:State) (h:b i=false):Y (V i b)=Y b+2^i.val:=by
 have he:V i b=set b i:=by
   funext j
   simp[aO,set,M,h]
 rw[he,a3I _ _ h]
private theorem a3o (i:G) (b:State) (h:b i=true):Y b=Y (V i b)+2^i.val:=by
 have he:=a3R i (V i b) (by simp[aO,h])
 have h0:V i (V i b)=b:=by
   exact(V i).symm_apply_apply b
 rwa[h0]at he
private theorem a3T (i:Fin 17) (b:State)
   (hl:b i.castSucc=true) (hr:b i.succ=false):
   Y (ay i b)=Y b+2^i.val:=by
 have hd:i.castSucc≠i.succ:=by intro h;have he:=congrArg P h;simp at he
 let d:=clear b i.castSucc
 have h1:set d i.castSucc=b:=by
   funext j
   by_cases hj:j=i.castSucc<;>simp[d,clear,set,M,hl,hj]
 have h2:set d i.succ=ay i b:=by
   funext j
   by_cases hj:j=i.succ<;>by_cases hk:j=i.castSucc<;>simp_all[d,clear,set,M,b9]
 rw[←h2,←h1]
 have h0:d i.castSucc=false:=l _ _ _
 have h3:d i.succ=false:=(N hd.symm _ _).trans hr
 rw[a3I _ _ h0,a3I _ _ h3]
 change Y d+2^(i.val+1)=Y d+2^i.val+2^i.val
 rw[pow_succ]
 omega
private theorem a5a (i:Fin 17) (b:State)
   (hl:b i.castSucc=false) (hr:b i.succ=true):
   Y b=Y (ay i b)+2^i.val:=by
 have hd:i.castSucc≠i.succ:=by intro h;have he:=congrArg P h;simp at he
 have he:=a3T i (ay i b) (by simp[b9,hr]) (by simp[b9,hd.symm,hl])
 have h0:ay i (ay i b)=b:=by
   exact(ay i).symm_apply_apply b
 rwa[h0]at he
private def aK (i:ℕ):ℕ×ℕ×ℕ×ℕ:=
 let a:=mask i
 let b:=mask (i+1)
 (full^^^(a^^^b),a&&&(full^^^b),b&&&(full^^^a),1<<<i)
private def aL (z:ℕ):ℕ×ℕ×ℕ×ℕ->ℕ:=fun(a,b,c,s)=>(z&&&a)||| ((z&&&b)<<<(3*s))||| ((z&&&c)>>>(3*s))
private def aF (i:ℕ):ℕ×ℕ×ℕ:=(full^^^mask i,mask i,1<<<i)
private def aI (z:ℕ):ℕ×ℕ×ℕ->ℕ:=fun(a,b,s)=>((z&&&a)<<<(3*s))||| ((z&&&b)>>>(3*s))
private def ao (i j:ℕ):ℕ×ℕ:=(mask i&&&mask j,(1<<<i)+(1<<<j))
private def b6 (z:ℕ):ℕ×ℕ->ℕ:=fun(m,s)=>let q:=z+((z&&&m)>>>(3*s))
          q-3*(((q+ones)&&&(ones<<<2))>>>2)
private theorem a4O (a b c f:State->ℕ) (hf:∀s,f s<8)
   (h:∀s,(a s=f s/\b s=0/\c s=0)\/(a s=0/\b s=f s/\c s=0)\/(a s=0/\b s=0/\c s=f s)):
   J a||| J b||| J c=J f:=by
 have ha s:a s<8:=by rcases h s with⟨h₁,_,_⟩ | ⟨h₁,_,_⟩ | ⟨h₁,_,_⟩<;>simp[h₁,hf]
 have hb s:b s<8:=by rcases h s with⟨_,h₁,_⟩ | ⟨_,h₁,_⟩ | ⟨_,h₁,_⟩<;>simp[h₁,hf]
 have hc s:c s<8:=by rcases h s with⟨_,_,h₁⟩ | ⟨_,_,h₁⟩ | ⟨_,_,h₁⟩<;>simp[h₁,hf]
 have hab s:a s+b s<8:=by rcases h s with⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩<;>simp[h₁,h₂,hf]
 have hab₀ s:a s=0\/b s=0:=by
   rcases h s with⟨_,h₂,_⟩ | ⟨h₁,_,_⟩ | ⟨h₁,_,_⟩
   · exact F h₂
   · exact B h₁
   · exact B h₁
 have hc₀ s:(a s+b s)=0\/c s=0:=by
   rcases h s with⟨_,_,h₁⟩ | ⟨_,_,h₁⟩ | ⟨h₁,h₂,_⟩
   · exact F h₁
   · exact F h₁
   · exact B (by simp[h₁,h₂])
 rw[a3H a b ha hb hab₀,a3H _ c hab hc hc₀]
 congr 1
 funext s
 rcases h s with⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩<;>simp[h₁,h₂,h₃]
private theorem a6t (i:Fin 17) (f:State->ℕ) (hf:∀b,f b<8):aL (J f) (aK i.val)=J (f∘ay i):=by
 let l:=i.castSucc
 let r:=i.succ
 have hl:l.val=i.val:=rfl
 have hr:r.val=i.val+1:=rfl
 let L (b:State):=b l&& !(b r)
 let R (b:State):=b r&& !(b l)
 let K (b:State):= !(b l^^b r)
 have hs (b:State) (h:b l=b r):ay i b=b:=by
   funext j
   by_cases h₁:j=l<;>by_cases h₂:j=r<;>simp[b9,←hl,←hr,l,r,h,h₁,h₂]
 have h0 (k t:ℕ) (hk:k<262144) (ht:t<3):(mask i.val).testBit (3*k+t)=bits k l:=aV l k t hk ht
 have h3 (k t:ℕ) (hk:k<262144) (ht:t<3):(mask (i.val+1)).testBit (3*k+t)=bits k r:=aV r k t hk ht
 have hL:J f&&&(mask i.val&&&(full^^^mask (i.val+1)))=
     J (fun b=>if L b then f b else 0):=by
   apply aW _ _ _ f hf
   intro k t hk ht
   simp only[n,Ì,bh _ _ hk ht,h0 _ _ hk ht,h3 _ _ hk ht,L]
   cases bits k r<;>simp
 have hR:J f&&&(mask (i.val+1)&&&(full^^^mask i.val))=
     J (fun b=>if R b then f b else 0):=by
   apply aW _ _ _ f hf
   intro k t hk ht
   simp only[n,Ì,bh _ _ hk ht,h0 _ _ hk ht,h3 _ _ hk ht,R]
   cases bits k l<;>simp
 have hK:J f&&&(full^^^(mask i.val^^^mask (i.val+1)))=
     J (fun b=>if K b then f b else 0):=by
   apply aW _ _ _ f hf
   intro k t hk ht
   simp only[Ì,bh _ _ hk ht,h0 _ _ hk ht,h3 _ _ hk ht,K]
   cases bits k l<;>cases bits k r<;>decide
 have hn:(J (fun b=>if L b then f b else 0)<<<(3*2^i.val))=
     J ((fun b=>if L b then f b else 0)∘ay i):=by
   rw[←swap_symm i]
   apply a3B
   intro b hb
   have hs:L b=true:=by by_contra hh;simp[hh]at hb
   simp only[L,o,Å]at hs
   exact a3T i b hs.1 hs.2
 have h9:(J (fun b=>if R b then f b else 0)>>>(3*2^i.val))=
     J ((fun b=>if R b then f b else 0)∘ay i):=by
   rw[←swap_symm i]
   apply a3C
   intro b hb
   have hs:R b=true:=by by_contra hh;simp[hh]at hb
   simp only[R,o,Å]at hs
   exact a5a i b hs.2 hs.1
 simp only[aL,aK,g (a:=1),one_mul]
 rw[hK,hL,hR,hn,h9]
 apply a4O _ _ _ _ (fun b=>hf _)
 intro b
 have ho:i.succ≠i.castSucc:=by intro h;have he:=congrArg P h;simp at he
 cases h₁:b l<;>cases h₂:b r<;>simp_all[K,L,R,l,r,m,b9]
private theorem a4o (i:G) (f:State->ℕ) (hf:∀b,f b<8):aI (J f) (aF i.val)=J (f∘V i):=by
 have ha:J f&&&(full^^^mask i.val)=J (fun b=>if !(b i)then f b else 0):=by
   apply aW _ _ _ f hf
   intro k r hk hr
   simp only[Ì,bh _ _ hk hr,aV _ _ _ hk hr]
   cases bits k i<;>decide
 have hb:J f&&&mask i.val=J (fun b=>if b i then f b else 0):=aW _ _ (aV i) _ hf
 have h3:J (fun b=>if !(b i)then f b else 0)<<<(3*2^i.val)=
     J ((fun b=>if !(b i)then f b else 0)∘V i):=by
   rw[←a4m i]
   apply a3B
   intro b h
   apply a3R
   cases hb:b i<;>simp[hb]at h⊢
 have h0:J (fun b=>if b i then f b else 0)>>>(3*2^i.val)=
     J ((fun b=>if b i then f b else 0)∘V i):=by
   rw[←a4m i]
   apply a3C
   intro b h
   apply a3o
   cases hb:b i<;>simp[hb]at h⊢
 simp only[aI,aF,g (a:=1),one_mul]
 rw[ha,hb,h3,h0,a3H]
 · congr 1
   funext b
   cases h:V i b i<;>simp[m,h]
 · intro b
   simp only[m]
   split<;>simp[hf]
 · intro b
   simp only[m]
   split<;>simp[hf]
 · intro b
   cases h:V i b i<;>simp[m,h]
private theorem a6s:ones=J (fun _=>1):=by
 apply x
 intro l
 have hr:l%3<3:=v _ (by decide)
 have hl:3*(l/3)+l%3=l:=by omega
 have h0:ones.testBit l=(decide (l<3*262144)&&decide (l%3=0)):=by
   unfold ones
   rw[a4a _ _ _ _ (by decide) (by
     intro k hk
     apply Bool.eq_false_iff.2
     exact Nat.testBit_one_eq_true_iff_self_eq_zero.not.2 (by omega))]
   have h2:3*1*2^18=(3*262144:ℕ):=by decide
   rw[h2]
   congr 1
   simp only[Nat.mul_one,Nat.testBit_two_pow (n:=0)]
   simp[eq_comm]
 have hs:=aH (fun _=>1) (fun _=>by decide) (l/3) (l%3) hr
 rw[hl]at hs
 rw[h0,hs,p]
 simp only[o,decide_eq_true_eq]
 by_cases hk:l/3<262144
 · rw[if_pos hk,Nat.testBit_one_eq_true_iff_self_eq_zero]
   omega
 · simp[hk,show¬l<3*262144 by omega]
private def aS (i j:G):State≃State:=(V i).trans (V j)
private theorem a5j (i j:G) (h:i≠j):(aS i j).symm=aS i j:=by
 apply Equiv.ext
 intro b
 funext k
 change V i (V j b) k=V j (V i b) k
 by_cases hi:k=i<;>by_cases hj:k=j<;>simp_all[aO]
private theorem a5A (i j:G) (h:i≠j) (b:State)
   (hi:b i=true) (hj:b j=true):
   Y b=Y (aS i j b)+(2^i.val+2^j.val):=by
 have h':V i b j=true:=by simp[aO,h.symm,hj]
 have h1:=a3o i b hi
 have h2:=a3o j (V i b) h'
 change Y b=Y (V j (V i b))+_
 omega
private theorem a4D (i j:G) (h:i≠j) (b:State)
   (hi:b i=false) (hj:b j=false):aS i j b=set (set b i) j:=by
 funext k
 change V j (V i b) k=_
 by_cases h0:k=i<;>by_cases h3:k=j<;>simp_all[aO,set,M]
private theorem a4V (i j:G) (h:i≠j) (f:State->ℕ) (hf:∀b,f b<8):((J f&&&(ao i.val j.val).1)>>>(3*(ao i.val j.val).2))=J (raise i (raise j f)):=by
 have hm:(ao i.val j.val).1.testBit=(mask i.val&&&mask j.val).testBit:=rfl
 have h0:J f&&&(ao i.val j.val).1=
     J (fun b=>if b i&&b j then f b else 0):=by
   apply aW _ _ _ f hf
   intro k r hk hr
   rw[hm,n,aV _ _ _ hk hr,aV _ _ _ hk hr]
 rw[h0]
 change J (fun b=>if b i&&b j then f b else 0)>>>(3*((1<<<i.val)+(1<<<j.val)))=_
 simp only[g (a:=1),one_mul]
 rw[a3C _ (aS i j) _ (by
   intro b hb
   have hs:(b i&&b j)=true:=by by_contra hn;simp[hn]at hb
   rw[o]at hs
   exact a5A i j h b hs.1 hs.2)]
 rw[a5j i j h]
 congr 1
 funext b
 have hi:aS i j b i= !(b i):=by change V j (V i b) i=_;simp[aO,h]
 have hj:aS i j b j= !(b j):=by change V j (V i b) j=_;simp[aO,h.symm]
 have hs:set b i j=b j:=N h.symm _ _
 simp only[m,hi,hj,raise,hs]
 cases h3:b i<;>cases h9:b j<;>simp[h3,h9,a4D i j h]
private theorem a4T (t:ℕ) (ht:t<=4):t=t%3+3*(((t+1)&&&4)/4):=by
 interval_cases t<;>decide
private theorem a6z (t:ℕ) (ht:t<=4):(t+1)&&&(4*1)=4*(((t+1)&&&4)/4):=by
 interval_cases t<;>decide
private theorem a5p (o:ℕ) (ho:o=J (fun _=>1))
   (f:State->ℕ) (hf:∀b,f b<=4):
   J f-3*(((J f+o)&&&(o<<<2))>>>2)=J (fun b=>f b%3):=by
 rw[ho,←a3z,g,(show(2:ℕ)^2=4 by decide)]
 rw[õ (J _),←a3A 4]
 rw[a5Y _ _ (fun b=>by have:=hf b;omega) (fun _=>by decide)
   (fun b=>Nat.and_le_right.trans_lt (by decide))]
 let flag (b:State):=((f b+1)&&&4)/4
 have h0:(fun b=>(f b+1)&&&(4*1))=fun b=>4*flag b:=by
   exact funext (fun b=>a6z (f b) (hf b))
 rw[h0,a3A,Á,(show(2:ℕ)^2=4 by decide),
   Nat.mul_div_cancel_left _ (by decide:0<4)]
 have he:J f=J (fun b=>f b%3)+3*J flag:=by
   rw[←a3A,←a3z]
   exact congrArg J (funext (fun b=>a4T (f b) (hf b)))
 exact(congrArg (fun k=>k-3*J flag) he).trans (Nat.add_sub_cancel _ _)
private theorem a6p (f:State->ℕ) (hf:∀b,f b<=4):J f-3*(((J f+ones)&&&(ones<<<2))>>>2)=J (fun b=>f b%3):=a5p ones a6s f hf
private noncomputable def au (f:State->ZMod 3):=J (fun b=>(f b).val)
private theorem a6r (i j:G) (h:i≠j) (f:State->ZMod 3):b6 (au f) (ao i.val j.val)=au (addEdge (i,j) f):=by
 have hb (b:State):(f b).val<3:=â _
 have h0 (b:State):(raise i (raise j f) b).val=raise i (raise j (fun b=>(f b).val)) b:=by
   simp only[raise]
   split
   · rfl
   · split<;>rfl
 have hv (b:State):raise i (raise j (fun b=>(f b).val)) b<3:=by
   rw[←h0]
   exact â _
 unfold b6 au
 change(let q:=J _+((J _&&&(ao i.val j.val).1)>>>(3*(ao i.val j.val).2))
       q-3*(((q+ones)&&&(ones<<<2))>>>2))=_
 rw[a4V i j h _ (by intro b;have:=hb b;omega),←a3z,a6p _ (by
   intro b
   have:=hb b
   have:=hv b
   omega)]
 congr 1
 funext b
 simp only[addEdge,Î,ZMod.val_add,h0]
private def a4r (i:Fin 17):G-> G:=ė i.castSucc i.succ
private def a3p (L:List (Fin 17)) (F:G-> G):G-> G:=L.foldl (fun F i=>a4r i∘F) F
private theorem a6v (L:List (Fin 17)) (F:G-> G) (f:State->ℕ)
   (hf:∀b,f b<8):
   (L.map (fun i=>aK i.val)).foldl aL (J (fun b=>f (b∘F)))=
     J (fun b=>f (b∘a3p L F)):=by
 induction L generalizing F with
 | nil=>rfl
 | cons i L ih=>
     simp only[Ä,k]
     rw[a6t i _ (fun b=>hf _)]
     exact ih (a4r i∘F)
private theorem a6c:a3p (h 17).reverse id=fun i=>i+1:=by
 funext i
 exact(show∀k:G,a3p (h 17).reverse id k=k+1 by decide) i
private theorem a6i (w:State->ℕ) (hw:∀b,w b<8):([0,9].map aF).foldl aI
     (((E 17).reverse.map aK).foldl aL (J w))=
     J (w∘aa):=by
 have hl:(E 17).reverse=(h 17).reverse.map P:=by decide
 rw[hl,Ħ]
 change([0,9].map aF).foldl aI
   ((((h 17).reverse).map (fun i=>aK i.val)).foldl aL
     (J (fun b=>w (b∘id))))=_
 rw[a6v _ _ _ hw,a6c]
 let g (b:State):=w (b∘fun i=>i+1)
 change aI (aI (J g) (aF (0:G).val)) (aF (9:G).val)=_
 rw[a4o (0:G) g (fun b=>hw _)]
 rw[a4o (9:G) (g∘V 0) (fun b=>hw _)]
 congr 1
 funext b
 apply congrArg w
 funext i
 change V 0 (V 9 b) (i+1)=aa b i
 fin_cases i<;>simp[aO,aa,Ó]
private def bf:=(E 8).map (fun i=>ao (i+1) 9)++
   (E 8).map (fun i=>ao (9+i+1) 0)
private theorem a5d:bf=(aN.map coords).map (fun p=>ao p.1.val p.2.val):=by
 have hc (i j:ℕ):ao i j=ao j i:=by
   simp only[ao,Nat.and_comm,ó]
 unfold bf
 rw[show(E 8).map (fun i=>ao (9+i+1) 0)=
     (E 8).map (fun i=>ao 0 (9+i+1)) by simp only[hc _ 0]]
 let P:List (ℕ×ℕ):=(E 8).map (fun i=>(i+1,9))++
   (E 8).map (fun i=>(0,9+i+1))
 have hp:P=(aN.map coords).map (fun p=>(p.1.val,p.2.val)):=by decide
 simpa only[P,Č,Ħ,Ĺ]using
   congrArg (fun L:List (ℕ×ℕ)=>L.map fun p=>ao p.1 p.2) hp
private theorem a5X (L:List ak) (f:State->ZMod 3):((L.map coords).map (fun p=>ao p.1.val p.2.val)).foldl b6 (au f)=
     au ((L.map coords).foldl (fun f p=>addEdge p f) f):=by
 induction L generalizing f with
 | nil=>rfl
 | cons p L ih=>
     simp only[Ä,k]
     have hd:(coords p).1≠(coords p).2:=left_ne_right p.1 p.2
     rw[a6r (coords p).1 (coords p).2 hd f]
     exact ih _
private def advance (w:ℕ):ℕ:=
 let u:=((E 17).reverse.map aK).foldl aL w
 let v:=([0,9].map aF).foldl aI u
 bf.foldl b6 v
private theorem a5w (f:State->ZMod 3):advance (au f)=au (step f):=by
 change bf.foldl b6 (([0,9].map aF).foldl aI
     (((E 17).reverse.map aK).foldl aL (au f)))=_
 rw[show([0,9].map aF).foldl aI
     (((E 17).reverse.map aK).foldl aL (au f))=
     au (f∘aa) from a6i _ (fun b=>(â (f b)).trans (by decide)),a5d,a5X,a3n]
 rfl
private theorem a5u:au (initial:State->ZMod 3)=1:=by
 classical
 rw[au,a3D,É blank]
 · simp[initial,a6j,ZMod.val_one_eq_one_mod]
 · intro b _ hb
   simp[initial,hb]
 · simp
private theorem a5E (f:State->ZMod 3):((au f%8:ℕ):ZMod 3)=f blank:=by
 have h0:bits 0=blank:=by funext b;exact Ć _
 have he:=a4h (N:=262144) (fun k=>(f (bits k)).val)
   (fun i _=>(â (f (bits i))).trans (by decide)) 0
 rw[←b4 (fun b=>(f b).val)]at he
 change au f/8^0%8=_ at he
 simp only[pow_zero,ĭ,Nat.zero_lt_succ,if_true,h0]at he
 rw[he,ZMod.natCast_zmod_val]
private theorem a5e (n:ℕ):(advance^[n]) 1=au (fun b=>(count n a0 b:ZMod 3)):=by
 induction n with
 | zero=>
     rw[count_zero]
     change 1=_
     have he (b:State):((initial b:ℕ):ZMod 3)=initial b:=by
      by_cases h:b=blank<;>simp[initial,h]
     simp only[he,a5u]
 | succ n ih=>
     rw[ď,ih,a5w,a4g,a4k]
private theorem a4W (n:ℕ):(((advance^[n]) 1%8:ℕ):ZMod 3)=(OMA.S_oeis_a259782.sequence n:ZMod 3):=by
 rw[a5e,a5E,a3S]
end a3G
theorem a6H:OMA.bc.H1:=by
 exact⟨a3G.a4H,a3G.a4W⟩
end
section
noncomputable section
namespace aT
open Polynomial
open scoped BigOperators
def bb {K:Type*} (d:Nat) (s:Nat->K):Matrix (Fin d) (Fin d) K:=
 fun i j=>s (i.val+j.val)
noncomputable def aM {K:Type*} [Semiring K] (d:Nat) (a:Fin d->K):K[X]:= ∑i:Fin d,monomial i.val (a i)
theorem a3Q {K:Type*} [Semiring K] {d:Nat} (a:Fin d->K) (n:Nat):(aM d a).coeff n=if h:n<d then a ⟨n,h⟩else 0:=by
 classical
 unfold aM
 rw[Ē]
 split
 · rename_i h
   rw[É (⟨n,h⟩:Fin d)]
   · simp
   · intro i _ h0
     rw[ę,if_neg]
     intro he
     exact h0 (Q (by simpa[eq_comm]using he))
   · simp
 · rename_i h
   apply é
   intro i _
   rw[ę,if_neg]
   intro he
   have:=i.isLt
   omega
theorem a3j {K:Type*} [Semiring K] {d:Nat} (a:Fin d->K):(aM d a).natDegree<=d-1:=by
 unfold aM
 apply natDegree_sum_le_of_forall_le
 intro i _
 have hi:=i.isLt
 exact(natDegree_monomial_le _).trans (by omega)
private theorem a5n {K:Type*} [Field K] {d:Nat}
   (s:K[X]) (v:Fin d->K) (i:Fin d):
   (s*aM d (fun j=>v j.rev)).coeff (i.val+(d-1))=
     ∑j:Fin d,s.coeff (i.val+j.val)*v j:=by
 unfold aM
 rw[Ü,Ē]
 calc
   _=∑j:Fin d,s.coeff (i.val+j.rev.val)*v j.rev:=by
     apply y rfl
     intro j _
     rw[show i.val+(d-1)=i.val+j.rev.val+j.val by
        have hj:=j.isLt
        simp only[Fin.val_rev]
        omega,coeff_mul_monomial]
   _=_:=Equiv.sum_comp Fin.revPerm (fun j:Fin d=>s.coeff (i.val+j.val)*v j)
theorem a4G {K:Type*} [Field K] {d:Nat}
   (hd:2<=d) (s q u a b:K[X])
   (hq:q.natDegree=d) (hu:u.natDegree<d)
   (hr:X^(2*d-1)∣s*q-u) (h3:a*q+b*u=1):
   (bb d s.coeff).det≠0:=by
 classical
 intro ht
 obtain⟨v,hv,hz⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr ht
 let c:=aM d (fun j=>v j.rev)
 let p:=aM (d-1) (fun j=>(s*c).coeff j.val)
 have hN:X^(2*d-1)∣s*c-p:=by
   rw[Ġ]
   intro n hn
   rw[coeff_sub]
   dsimp only[p]
   rw[a3Q]
   split
   · simp
   · rename_i hn'
     let i:Fin d:=⟨n-(d-1),by omega⟩
     rw[sub_zero,show n=i.val+(d-1) by dsimp [i];omega]
     rw[a5n]
     exact congrFun hz i
 have hK:q*p=u*c:=by
   have hdiv:X^(2*d-1)∣q*p-u*c:=by
     have hA:=dvd_sub (dvd_mul_of_dvd_left hr c) (dvd_mul_of_dvd_left hN q)
     convert hA using 1<;>ring
   by_contra h0
   have hl:=æ hdiv (sub_ne_zero.mpr h0)
   rw[natDegree_X_pow]at hl
   have hc:c.natDegree<=d-1:=a3j _
   have hp:p.natDegree<=d-2:=by
     have hh:=a3j (d:=d-1) (fun j=>(s*c).coeff j.val)
     dsimp only[p]
     omega
   have h9:(q*p).natDegree<=2*d-2:=
     (Ø hq.le hp).trans (by omega)
   have hR:u.natDegree<=d-1:=by omega
   have ho:(u*c).natDegree<=2*d-2:=
     (Ø hR hc).trans (by omega)
   have hT:=natDegree_sub_le_of_le h9 ho
   omega
 have hE:q∣c:=by
   refine⟨a*c+b*p, ?_⟩
   calc
     c=(a*q+b*u)*c:=by rw[h3,one_mul]
     _=a*(q*c)+b*(u*c):=by ring
     _=q*(a*c+b*p):=by rw[←hK];ring
 have hc:c=0:=by
   by_contra h0
   have hl:=æ hE h0
   rw[hq]at hl
   have hh:c.natDegree<=d-1:=a3j _
   omega
 apply hv
 funext j
 have hzero:c.coeff j.rev.val=0:=by
   rw[hc,coeff_zero]
 dsimp only[c]at hzero
 rw[a3Q,dif_pos j.rev.isLt]at hzero
 change v j.rev.rev=0 at hzero
 simpa only[Fin.rev_rev,ç]using hzero
end aT
namespace aJ
open Polynomial
noncomputable def decode:Nat->Nat->ℕ[X]
 | 0,_=>0
 | n+1,w=>decode n (w/4)*X+C (w%4)
def W:Nat->Nat->Nat
 | 0,_=>0
 | n+1,w=>W n (w/4)*1048576+w%4
theorem aR (n w:Nat):(decode n w).eval 1048576=W n w:=by
 induction n generalizing w with
 | zero=>simp[decode,W]
 | succ n ih=>simp[decode,W,ih]
def digit (base w i:Nat):=w/base^i%base
theorem bg (b w i:Nat):digit b w (i+1)=digit b (w/b) i:=by
 simp[digit,r,pow_succ,õ]
theorem bd (n w i:Nat):(decode n w).coeff i=if i<n then digit 4 w i else 0:=by
 induction n generalizing w i with
 | zero=>simp[decode]
 | succ n ih=>
   cases i with
   | zero=>simp[decode,digit]
   | succ i=>simp[decode,coeff_mul_X,ih,bg]
theorem small (n w i:Nat):(decode n w).coeff i<=3:=by
 rw[bd]
 split
 · exact Nat.le_of_lt_succ (v _ (by decide:0<4))
 · decide
theorem aVa (n w m v i:Nat):(decode n w*decode m v).coeff i<=(i+1)*9:=by
 rw[coeff_mul]
 calc
   _<=∑_x∈Finset.HasAntidiagonal.antidiagonal i,9:=by
     apply ö
     intro x _
     exact Ę (small _ _ _) (small _ _ _)
   _=_:=by simp
theorem a4i (p:ℕ[X]) (i:Nat) (h:∀j≤ i,p.coeff j<1048576):digit 1048576 (p.eval 1048576) i=p.coeff i:=by
 induction i generalizing p
 all_goals
   have h0:=h 0 (Nat.zero_le _)
   have e:p.eval 1048576=p.divX.eval 1048576*1048576+p.coeff 0:=by
     conv_lhs=>rw[←X_mul_divX_add p]
     simp[õ]
 case zero=>simp[e,digit,Ã h0]
 case succ i ih=>
   rw[bg,e,ó,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt h0,Nat.zero_add]
   rw[ih p.divX (fun j hj=>by rw[ķ];exact h (j+1) (by omega)),ķ]
def aj:Nat->Nat->Nat->Bool
 | 0,_,_=>true
 | n+1,a,b=>
   a%1048576%3==b%1048576%3&&aj n (a/1048576) (b/1048576)
theorem a5I {n a b:Nat} (h:aj n a b=true) (i:Nat) (hi:i<n):digit 1048576 a i%3=digit 1048576 b i%3:=by
 induction n generalizing a b i with
 | zero=>omega
 | succ n ih=>
   simp only[aj,o,beq_iff_eq]at h
   cases i with
   | zero=>simpa[digit]using h.1
   | succ i=>simpa[bg]using ih h.2 i (by omega)
noncomputable def aq (p:ℕ[X]):(ZMod 3)[X]:=p.map (Đ _)
theorem a4n {n:Nat} (p q:ℕ[X])
   (hp:∀i<n,p.coeff i<1048576) (hq:∀i<n,q.coeff i<1048576)
   (ha:aj n (p.eval 1048576) (q.eval 1048576)=true) (i:Nat) (hi:i<n):
   (aq p).coeff i=(aq q).coeff i:=by
 simp only[aq,Ù]
 apply(ZMod.natCast_eq_natCast_iff' (p.coeff i) (q.coeff i) 3).2
 have h:=a5I ha i hi
 rwa[a4i p i (fun j hj=>hp j (by omega)),
   a4i q i (fun j hj=>hq j (by omega))]at h
theorem aU (n w:Nat):(decode n w).natDegree<=n-1:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[bd,if_neg (by omega)]
end aJ
namespace aJ
open Polynomial
private theorem a3u (p q:ℕ[X]) (hp:∀i,p.coeff i<=3) (hq:∀i,q.coeff i<=3)
   (i:Nat):(p*q).coeff i<=(i+1)*9:=by
 rw[coeff_mul]
 calc
   _<=∑_x∈Finset.HasAntidiagonal.antidiagonal i,9:=by
     exact ö fun x _=>Ę (hp x.1) (hq x.2)
   _=_:=by simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem a5r (d:Nat) (hd:2<=d) (ho:2*d<=49132) (S Q U A B:ℕ[X])
   (hs:∀i,S.coeff i<=3) (hq:∀i,Q.coeff i<=3) (hu:∀i,U.coeff i<=3)
   (ha:∀i,A.coeff i<=3) (hb:∀i,B.coeff i<=3)
   (h9:Q.natDegree<=d) (top:Q.coeff d=1)
   (hh:U.natDegree<d) (h3:A.natDegree+Q.natDegree<2*d) (h0:B.natDegree+U.natDegree<2*d)
   (hl:aj (2*d-1) ((S*Q).eval 1048576) (U.eval 1048576)=true)
   (hn:aj (2*d) ((A*Q+B*U).eval 1048576) 1=true):
   (aT.bb d (aq S).coeff).det≠0:=by
 refine aT.a4G (K:=ZMod 3) (d:=d) hd (aq S) (aq Q)
   (aq U) (aq A) (aq B) ?_ ?_ ?_ ?_
 · apply Nat.le_antisymm (natDegree_map_le.trans h9)
   apply le_natDegree_of_ne_zero
   change((Q.map (Đ (ZMod 3))).coeff d)≠0
   rw[Ù,top,map_one]
   exact one_ne_zero
 · exact natDegree_map_le.trans_lt hh
 · rw[Ġ]
   intro i hi
   rw[coeff_sub,sub_eq_zero]
   have hp (j:Nat) (hj:j<2*d-1):(S*Q).coeff j<1048576:=
     (a3u S Q hs hq j).trans_lt (by omega)
   have eqn:=a4n (S*Q) U hp (fun j _=>(hu j).trans_lt (by decide)) hl i hi
   simpa only[aq,ì]using eqn
 · let L:=A*Q+B*U
   have bound (j:Nat) (hj:j<2*d):L.coeff j<1048576:=by
     dsimp only[L]
     rw[coeff_add]
     have h:=ã (a3u A Q ha hq j) (a3u B U hb hu j)
     omega
   have deg:L.natDegree<2*d:=
     (natDegree_add_le _ _).trans_lt (max_lt
      (natDegree_mul_le.trans_lt h3)
      (natDegree_mul_le.trans_lt h0))
   have hL:aq L=aq 1:=by
     ext i
     by_cases hi:i<2*d
     ·apply a4n (n:=2*d) L 1 bound _ _ i hi
      ·intro j _
       rw[coeff_one]
       split<;>decide
      ·rw[eval_one]
       exact hn
     ·simp only[aq,Ù,coeff_eq_zero_of_natDegree_lt (deg.trans_le (Õ hi)),coeff_one,if_neg (show i≠0 by omega),map_zero]
   simpa only[L,aq,ĵ,ì,Ķ]using hL
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a5s (d:Nat) (hd:2<=d) (h9:2*d<=49132)
   (s q u a b:Nat) (top:digit 4 q d=1)
   (h0:aj (2*d-1) (W (2*d) s*W (d+1) q) (W d u)=true)
   (h3:aj (2*d) (W d a*W (d+1) q+W d b*W d u) 1=true):
   (aT.bb d (aq (decode (2*d) s)).coeff).det≠0:=by
 refine a5r d hd h9 (decode (2*d) s) (decode (d+1) q) (decode d u) (decode d a) (decode d b)
   (small _ _) (small _ _) (small _ _) (small _ _) (small _ _) (aU _ _) ?_
   ((aU _ _).trans_lt (by omega))
   ((ã (aU d a) (aU (d+1) q)).trans_lt (by omega))
   ((ã (aU d b) (aU d u)).trans_lt (by omega)) ?_ ?_
 · rw[bd,if_pos (by omega),top]
 · rw[Į,aR,aR,aR]
   exact h0
 · rw[eval_add,Į,Į,aR,aR,aR,aR]
   exact h3
end aJ
end
open aJ
namespace a3x
def step:Nat->Nat:=
 let an:=fun(w p n:ℕ)=>í w (fun k a=>a||| (a<<<(3*(p<<<k)))) n
 let span:=fun(s:ℕ)=>(1<<<(3*s))-1
 let mask:=fun(i:ℕ)=>let s:=1<<<i;an ((span s)<<<(3*s)) (2*s) (18-(i+1))
 let full:=span 262144
 let ones:=an 1 1 18
 let h9:=(E 17).reverse.map fun i=>
   let a:=mask i;let b:=mask (i+1)
   (full^^^(a^^^b),a&&&(full^^^b),b&&&(full^^^a),1<<<i)
 let h0:=[0,9].map fun i=>(full^^^mask i,mask i,1<<<i)
 let move:=fun i j=>(mask i&&&mask j,(1<<<i)+(1<<<j))
 let h3:=(E 8).map (fun i=>move (i+1) 9)++(E 8).map (fun i=>move (9+i+1) 0)
 let advance:=fun(w:ℕ)=>
   let u:=h9.foldl (fun z (a,b,c,s)=>
     (z&&&a)||| ((z&&&b)<<<(3*s))||| ((z&&&c)>>>(3*s))) w
   let v:=h0.foldl (fun z (a,b,s)=>((z&&&a)<<<(3*s))||| ((z&&&b)>>>(3*s))) u
   h3.foldl (fun z (m,s)=>let q:=z+((z&&&m)>>>(3*s))
            q-3*(((q+ones)&&&(ones<<<2))>>>2)) v
 advance
def aD:Nat->Nat->Nat
| 0,_=>0
| n+1,w=>w%8%3+4*aD n (step w)
theorem a6E (n i w:Nat) (hi:i<n):digit 4 (aD n w) i=(step^[i] w)%8%3:=by
 induction n generalizing i w with
 | zero=>omega
 | succ n ih=>
   cases i with
   | zero=>
     simp only[aD,digit,pow_zero,ĭ,Ĕ]
     omega
   | succ i=>
     rw[bg,aD,show(w%8%3+4*aD n (step w))/4=aD n (step w) by omega,
      ih i (step w) (by omega),ĕ]
theorem a6G (s q u a b:Nat) (hs:aD 49132 1=s)
   (top:digit 4 q 24566=1)
   (h0:aj 49131 (W 49132 s*W 24567 q) (W 24566 u)=true)
   (h3:aj 49132 (W 24566 a*W 24567 q+W 24566 b*W 24566 u) 1=true):
   (I fun i j:Fin 24566=>((step^[i.val+j.val] 1%8:ℕ):ZMod 3)).det≠0:=by
 have he:(I fun i j:Fin 24566=>((step^[i.val+j.val] 1%8:ℕ):ZMod 3))=
     aT.bb 24566 (aq (decode 49132 s)).coeff:=by
   ext i j
   have lt:i.val+j.val<49132:=by omega
   simp only[Ĉ,aT.bb,aq,Ù,bd,if_pos lt,←hs,a6E _ _ _ lt]
   exact(ZMod.natCast_mod (step^[i.val+j.val] 1%8) 3).symm
 rw[he]
 exact a5s 24566 (by decide) (by decide) s q u a b top h0 h3
end a3x
open aJ a3x
namespace aB
def s:Nat:=0xa48926a69168922480aa9252a6692645462512689619250a426a82a960901a1a1255982840a058a5041a489065948808949916258968a249854050a895a89289614094aa868888499a8a99514588444268a41995698991a8611050980a05529210a2566a462201559085585681440549a85a9251859159a601656665aa56854645129a118a88644a5915142a9502aa6065249a56458408064980900865840800004969210a16a12a01208a60045641a9a665a214024464a94826852a1621a5196011884921aa2005806825a086915a2a119116089851282a8690a2205185a228599054205a14a911105a0810968060049810844119098851214428661519902088259a808696a196a59815a655a45198aa9995291a15441908465051a9a462504a42a8096690921460a909589500252a528260420816169a804190a0110a654990840806828212082852290259468410448451981280866a4405a102a629a419a4986065629112299915029a691545a644a514540165518550199205995a68a1964240452945204556295958584964151a9566a4a55a104491604984168018949a041545a15a89a5a68604161a521a114a9a2091a6a8856185400201a022a5962aa4a5066085002194a2945512a9084458948105550120611440495458112414611a1869151881a2940a169484a518118691a049648121859a1a9144a400912614481a101012a19280a2591944182aa60a1a901a50a949a1405926455212a66a09445158a125a456a60208998140a168952955494825509918962a1a229a58aaa1a0011892a9818810485846a556642489818549a114296004891158222aa4601a5821015144022944689aa21421484626a19a816585662902a40026816966811092669698805a0916219a925426aa992601162aaa180a98518a029aa664480a14950980686289a0014641915808815994aa61585519aaa48888a11125156a816829a485aa8665446552696964820661a62648a0008460966861a90a20428692059194502942198806a25850059a1146008821a515605995205a5a166a145168086481a6a6a2a645400a2a48556a142400590119925a2a6a4049054880a61a81a926a266a99a28a924a29859160a14905246a6160411211819266096a1602160246619642a8684112a9a02a115964899a610a01009026840224aa662216859624441209496285899649601a114a2024095414a916a12292686a288090a1185024689899aaa11620950814450982a8209a26624448062446545862aa5668906a01069968a8521016048881a4091554658125925459900869465012855522a6898a50a44a9a8566821296a65a0422958912aaa84992594a5224660459a044a509a415994a54150282495205a09689588480a900124a65a5095482264528629546448a886a2a1519090401409aa985a46a116a5228a86494928858689449689944a61a1244516a91544a14a52a28126646222006668490064845095495a58aa0915058a15a86a955542684a2048895441806a8a5094490a5a19598805858201811a88166844156159269198266911a894629651242aaa18aa620a4248014a996a5262442980aa12a8891460a419692912102a4859420108199056502a8521851a868a8a2918905559a98a6614589160089948585a9660540144206145598a92154a26548426a058965266066601401a511449024842668950591400a16aa6409560169a828869406a245a251805588519465942660aa8402189a8161856a182a820a6642280a648410801050626a052919a4a2a04a8128594664989a0a244a85560082408a1254a1a86214a5996a8405924a1901884a59514a65990401206668586451229254081a540294584a4084929a20a2a050844aa19865a6504209614020599651a651062a64aa4511182a9220289a46a595a8a609062a601840228521a9086422a049921628585954a9a98096a0a9089662241a8120546811a650166908029aa1068988900a159514808a2480052984840921969454a85aaaa40605a84a548929184691a22025a5845492a5aa6045080a5a69958a5169945a1281a08188864564a986059482892810018951992220aa0991248295a45a58448955842180648128818a5521944165a4a6592964956aa1990a4809a82446260060a149495a0181908864698a255592206486a2669180115252220450a6992160266084a4210666a5a89542419961452000a65a5041446a156845a2a129a1a812a1099155994a90296189a4aa996966a4462595204818852809112a688212282a2655a88491922146152451494921422996025955a5a2542511580841051a99a05521269011051a8186842628a244588281501086221a064669110205569a6189aa990014982aa4465921651aa55011aa445a5aa92011128091a080188560091555a65982651a5000a004118a199241620442460560989226511a959828a256442220085649a199a5811aaa94a25a98161954aaa2aa06216aaa11a21100169062266908a265150290918061550a856a08a1652aa669aa5412624a655040aa61905148696661a9860626a4424149a41920a1a80552a126522025a0459012a969a44265a88a9162015299500842a51a052894951056569a29452281852141645a400a988959aa4652a922a08a9a865645196a20262886a624689598068614891981a1865181008069a246a9920911a0954646a645aa9a5a9945a60605a259a49aaa1a5888564495a99548212a1a9258929521114641800289a41814161146a508946044a211896420a9a9419a68582416a298124a24044828198a51649866a46466626920a594456a584a641524118a442a900560458240a5465824a0146842848500a5262a818629205901668451882056a2a8a0a651180a885a681564841155969489829614121668a062982568a8101094a098aa885aa214590200424a41260449486689aa2a6118556954a1088159021810a18a5206156a5099064941480845285889125244a045256098696829544980054a19828a0548665889851a424008049a5a8805a02806109a9a425691204115148560255a285288148a2284291246090929416a6881128a91684a4689a201554180402a16880828699592841640504a81a4212919a290a222205681116201495958499242109664a884495a8088890596a824425985145659a6895415529aa9955615026190819aa5584180840618a6692420625489868a5a45a5256646a00985025159584a80a626a991006aa42a2528155021aaaa68260981208901168545a981264a549a0984015859a60180a45810aaaa08500888499a2a5a64650a269850482699859a295a8595aa24429a10594412290198a41059065222a526aa490642955a02805064289002668aaa1898185216461a554552482a410662a992118085191080898166a556208929908416144aa156955898a84a611692850995809198096a05660a291268249a804a568415a8141a528a8298441a0a185a112655a28565a96069a889810415518012a8824401922481140a186108902a5582420895a859082a96086492261915a94189596628166a8599898a9a4288a6a65a20825129a2596222264a94148682a01199146049aa0a019598946585148445510205a14296aa05955199540805561549029669a508052186156055696aa0a00014549014a408461586495126648121a590682455612406a912a64a6612a09294a60428a1408a22805165845616126914598516182a966025664a0a0918240a54248552265851a659556a66a0a41a155668809a904524a6809958aa9898a8591099461068625514542591998002a1601008a424020550054518910449992a229aa46a109806615296a8a4068540114a49412a4246a28821515818229582844204801a926969926a644956650684664485286159269821452206881126a458645a4a160625a256861082545925962aa4a58926648081886a61a4958a598129a402254541a96414586242822a2051669944a548209948166016a05904511259a2695651a629446a25458a10649a44a1212481a646a108189a6a25025628a16588160660641592a55052440a865160696806a299291a018a995a68126198a0595a1821861004949929140a146684481a6604a22048216864668a4894002245a1601651292959a94000500480688951522999a15465809541806416220096945658142240506a0685a052651820542941420995528a6215948854a418aa5522565919208158259a6082806920148040a58528158a84a50418048614a1496090aa2690a61806a095446a5a9a504522a4815424a61aa1298a10600912488912299451981512a082a6a5181850aa4a5200091a825884250869a1888951148846682224551628008416051698a5a681a629014115a41058a6a9252a6516612969659621622855261910a08189666645591a0549564aa6618528846556941049099604688a50861164448a1428481011840a9565040549a2408986aa444655544191816209a6a55525591aa99a052999a0185554558090822188a08022a225a90a592061161554216560a55616202548a9028188a5464890215211929a40544428a52186598a56841008a2a815a02a18400888691856aa844952455088928a4a44a6402a4062864a06054aa649805290a62686012961866a150564281006558890690a61a0225882888924aa44668181561626006286918aa06194aa24226582822986854a4811991026988151a8460621206540898064aa0a12212a490512a648890159045209946568806aaa1506024221a446496a2a541a26851511499211844568082468904500108580a2541a04618945084a90a520608214459a189406685519201a1026465698146119605452892a0a24856082014159102096041162584a462a688659a6861a04a6a44441125481608092a4844a21864610a550645480686802a188156969a00695a01a5958a0919416494a694215259159a1102640a6619a4944026048490264654194a64498925006a8222a9295425226922a6091a545949855805252489450918556192625a6446998a4a82091a456a1141196669655a4a44681145a86521885949a5482122454898a4616025688262849086624091545110a1966a4196a8a466299a8618556099465685a89558065a4669525a4612a25a86019121519491aa109a596144aa21181292a4968061211010a61296a56a455801a200a20518946a4861922291460a29a596888a026189691a660141260558698a52a19a860a919969a9221098aa5691925018284601891a8092545155981504626594464a800a8545668451106051a96482994a912a05585241568662925216520882659aa89a048a4620869998566255980a909006606501594882662951208aa106599a09a4492925a088429a64649515415244524a14910861aa65245869696122551150295a51280694a909a0924a6a609494158a12595804498885a806216904a696a8a50491a9414a8560a2281aa85a4909400a844aa452116848952592216a5464111601646aa18800a989095952069a4186891540425a095699a09aa928845599a25499651a466900a46a8a6a9145252085520286a801504412252855481659606a4456120216a46a25965686921116809141642185a989091104821044228501556885861228494455660504460595a86545a910a821252445864801a19512a992991012228881428855610181555104450258549a256185a46486416225469812426189a0984851aa6819926111414056061444294881081a88642018949019681255110108119101686868a806290a4a2aa89a054589290620460198408a4a91168664268122059a2009aa596a58524109514552468664525194826a856080240462698a60240aaa85819511a98666a2522a5140216a5685a1465945029a8a0291949201a996469525586611110200a5888061602568042a48989941a162822a246941511a18994186aa4608a669266965558242541264051680801a1800641aa8aa82a66564a188851584a4629aa0001a198599920928a0866258a21152a91152150995569005854668a500454a564894942554192a15890014a5812a82244a81126624a966001400819148a2951a1258911929080628605a5a952905650994a120055852a12816109566856a6660498a958894564a0464024856105026244458241681109158868a9410a14180615a9a066a4402055a4580689506002a9062221029899a4849902546128864019928944666a294080462a5284880450982521994292048296462a6650a0a560a250149950189624995496901244542115119a602192196928692418606268452029a2669206665090160a55819204082062220949aaa406a0516219540a861994041a945692641180600a6018a5402995959565541406656815a09469a58546141659a400200a4a96a042252a6655a28a69094a2801545559914004aa1a281260228206a0a92a46844860891926805a4660a1201181690a5210aa5299164895502010862400822a02280864a4882a11181164a16499460204a121668421080a0195982806a205a50104aa4955629aa268680208a241504854a160554a0a21196140526985012259a14618aa1921142481995124159a490a990508591a82a604450968669a200486125186480a40a1898051208041609660086146865848896a44628904855a550295265486484425aa8a4651461166a82aa2512a826a2609921a50600485210665a58215506a10560858851469a9091a4a424646a195185aa696942a0580521a668aaa691596881520a5258886a6106a604a9600614119215049199584858a0265a2a21892122a8668859018a25a8514664a56440916888281150088496286516a8995a0199824a95a2a465a60a84916962628aa65a91151828452918915a0165118590261550a6148844646a4426a6a2801815098a689a52a9061a859895900a94949aa451244a280466992965a0a424126945a82029005610aa008aa8950482969542490191226048a106628551255049904a19622189066052428a18921522a041aa8995681a544819565112058a60296521664aaa49415958899410452928146081920408a6861661565255215651655854840906260a4a8269604a4852616469826989546a088454416929505aaa5686008949046a08018552154a08a92895909145aa290456145660a6600a9aa5190618a5298212a951455625189a82145a2a6a65991690809606140120aa401505969a4416111a24264425251801965611206599a94559a141a68564a458192084999118922a08920509284a52111954a5a554505950815a88aa00621852459282225959014564291681221aa0a8589a201416989541291226a6a18088aa6a40581914658a0059a16266966462a10051a460052a96610a19168856a51894550988461681a986205a6a854954140952542919a41981815a922186658944145a85654640a96165262a4851916199a2206998a9902291a29a25810181048a9120152560408655081802046460505a0185404aa11882469a84495265a188906a016a5a8285266980025425408481646611a29440589496891a24448019055581a69945490648292a016161440259591409569121919a26864655602a94214a26461661922092022262a55962a040062208584152a4845602a4249025062a6901225a2a060906145855a0010452a85920a601256895665996015214250a0988846a45809421866915a61416a4829484a428a51254061a1a86594246864a00620858a00108aa2042aa52046096418926648520a1400650699268a561184a50294694512860918452a8028a20060a69a2044652692506259a4590645421089a00086246a969065959491491a2158410a48a52158a04988a4116120a9582210298569a1a410921454a1841a6a12215052451928290559889285811181611542202454894959450a111842915a69a1aa858590aa5666a0a014a946a42a102566126641292605608205aa585a90a1486650a2998898a690a1a898a5a08a982241846246a5a104a0818195818110a6214001614206a4a616999a96800a1124641845494840115a5a629a2080a48256259481a9101a814666055109029a984881629896454415860252a1492a16429a9149240a16005261915400009a190984001a822405099886049100102644491009a828926a0915a1099114850589a99825156459a8806454046a28510661a9456592864290261555099025821518298160559628426a89216406665618440244126a1685a9005998a69a806951186a5881a966aa56948a4141a281aa5a4461911449225965a50450911002266044610448004916228a8a659a8112829114555226894460460a59094a6586226a02985410a200102102868aa588859a61965215159586105a2508a89280a4288a591226699445860a49944445145511954689580421558015609098880a20106658696550a49468869541489a1a5894898182861918a1291164424899410502a861a84911964895a852a42612459854a48a1496485002a946a5228604a2a91a5219158524a4822591569814a40082854590480462426408929006294116558582a09619129a9a602508228980a9a595542590041258666929920212856a4691a99522a8288066825698105649a042a0281519584981414188006200996542a52a222260a0905859115406161554141a011956019a44494514a14588a45a42041188a5905565a4989629265044282020041040226a01a428a5152209984646856a5a9a61108254619612a6a005aa242111a29414488656010a096996556a6020aa551a0a1916001a525a245916662464102424250100249684909096516a5a4981a10445a46a461541a59992608446469852916186046264684aa14996a85a2265a699685294066a4496421009560aa2a08126689180828a516911480a8981666805119649258a1182598040a84926a56650428a901aa961a8541026914a82552025564241096610289804840a1192959000651186550844414aa0120a1960808816a258968808200a040605446a8aa2104419954a590005a904940480164a9a5a22a51149826656652260626514a908020120161a585a680985226a485099aaa599598648a515095464581025624096150295465a021000095a921822a406825062246aa4a88162506a9821096119586511616a249520a041182869a2649a89880269055048aa90961180019505012a4556aa2889054a56821196510906009899021858481590054992441520a8408455861284a6160665a256458a615185408548a42111010458262954a9466a550290491601a410844a2898095154098459546a26201520a296014129210015602995502140462024689929248212555510aa51099928a8664002a014904a121260a691294612a89508908a049852956985162116a98805105402111841948491aa5612a50046942192a0050126a06610a1020222aa41a4640a18119905a005951aa495a452288aa08a09945062219201448841242808a4051845210585086519411a411a89a561666446951a809a24554428624491901565124514a850908825049586011a5820149699401a24a82148512294606994625522111a9451109241908856646825a61621225058049642950014404592518220502655a18a8a8519216955592658a65219488a54191828a140521680421908514a99526aa0894826594444524a60824a4a68414894aa211228880202aa6a89141944065926168a4056946a9506825418555810209a945058288612449a0222869911a14491694200a62a12a2259a06952aa14251a48064200114882124585a42908a80924aa8a229a8464504690209a21554658a248229258a262a482488496956890a8a18886489210426016a9a00a1540a88188886269060a1aa240a4a69868aa9051448a0114a00419416a129a461659158492a01546246698162451052558221681811561a52219612aa048852442140822996868881280956165886404209a4114a020662522690a16025928118816a558941825968880622512489909508101581a54a8054551450961942a05aa168564a81825414a691220a460a4609080080a511441a6026aa646a515105414554a408452908aa21610452040aa984629124049411a9111628995051806a201564a00156622856511019a8a0086826110006a6019a448526a10548a6a1282126455659840990554404844a502128241a6a2aa64622155559559402682188290281160a84a0554255520911086916059808492520112a8590964449a689122a5a8414244580559889041a410840a215240152249145a1508822a118819469024a44481961292565aa688548458098146a44611229224806a8a0a59a509a8129158aaa410209940a11a414880a8929054546844829995a22082824444922a6894268112211692896999811991850842545111811999688a85902a6565a5562445011a1614a6008241050159228220814a69611448a04161016860958a526a8041406616a24a2940a0944620092519264a2a444658a44846646a055069a990a4204564946652855a15269a1158902892022980045805250502525946429181a2952600908669818a69a1166116a62060625a50162116450a284261422205962a895220299810916196105a11aa1a25069021a00a901444664195a41020492596a400a8a2985a81566a88a91290686a6a8105641600a2414a2400a416512022294685001a2912414a5196581a4a89065884840666960695116920648686a206800a9026822806055915054606a91886942841aa54a5488608258a1851688428424185454546859502815a685021948046508aa2899454995096191a4141169a5286a514aa848a12808129600096a055a9a468090a48595412289400009241a62266965a9001186069540a4559218208128410528192a42a2566406a09a956422550029665056a95446686a4a26614a920020a915206616610894951a512519a48295496228152011245a0420940a95295208996866554944a6a05a2200990495448aa46199949952848a1a16099a82910a4640692842408009255948a259886146206440252a0a55088a9264509459966a4a245a8a66651a5aa4a949a10992490a091501858446a02160854499861102246aa5aa06582511111a416621401850010a05664106069a06900901a64561426101516aa4868544121654a1629840629a060050605914511814058806aa1a2a800580528141681aaa42851401581402a96229a99a6a6442940509525849511684606219159662a56a6a1242948544a50a168164a5526a959688aa4a808808158895106289a626a6164845a8566828964486510450900666899418a68a9a49949965aa040661989a1a181850265066181802120808209498164129818121a61115905690054a4a299868918140a18685199a2a58815a1406a162414446904661105aa56a20619262020515988401080659488146962a81849016004a692046a94a5000961a04498091a802989220a9191289a88a52895895a81a69695a94819a9198049854886a561414016021a692249000254aa698902219a054900450292960a41519828125464015a01102a16555814998aa60946951064215a112a1115640a949209aa5190891084049645288244612920a256a904022408588a55a8215908aa8900099625601045161012420560046a85a0069448402a16a8010a65590a86909059198a29812a4606560a1808899249460601425a85406a01891648252692080a066a54a1645022004a16a1814a4085602a22689500606a62428a0885a485840210a2940649a4a0a55210148151a8028182244028200a01598984a8222440100225291609286940458861491a694a9892a258486aa66182940944909809a819aa09161619552425658146a4151018a85518a68281889520201905154495a846808812149492668685229428019a294151155481210a85449a188a684025506088050956164a14a962001664284295984a8a62499501a6429a14224016016004aa15261a246281550644a4154a156aaaa8158a056929558296916861118a129994565208161999624a909599644a26966864982156899446660515646266a21aa2019626960612488845022640a211648a5086568aa68a560518a8144821008a8161a428225895056896a869886068a692662629a189298625a46118a55aa0428a112126a2695998125962886a0910a66610196464404010489506614126645159680986a5882562084001445521a1a14a2222292a802169224a191a1519944582a0105004415a80491691401589645a5982448285a011aa2129626660aa446085949a51a82680995242a8a45a4291988269260669a19658410919228854005944829208982220a046519062415492519a16088480404268868462594024a9a48186542159215192255826658185682586861aa141a0420428a112429686918221a852a101144a8445546248662a12445a0a980128019200222656a60a42820422a0194890251154851205616a2085540aa4494a0a05901a804855186845654680486899589960598a289a5002a4a28501500a486248694aa21248a66a94a9556821661929210468621269656919066648112894428a86a59a6215a98449906551a6a02829a190029524a255881989a450592886952404211a146286886940a512860014a45a081654a1a129911a2a9604221140089916109a22a0aa00a42155905504440aa08489a0a0686510a85588a1014045166509511258859808121125a992502961604006a199a0a4405a9028925a686a259a5a666aa2452a08424a4255121151a92a96550099162002604442aa28a45a5520982a51955906045121449aa261462a5442608206181016466255604294200620261095002a0645a52a19054692849618064a60089254268558802046820a60125a65409601969614656864a99510482a28856261564195065aa9885a251a968a6a808a58698916859a8600192659a41619a28592aa6695484016855468219245a941a144168551801529a182591a5694a5410400210498102006961a522954888a112a915219501688995298985845964445864105a94a0a25aa95214a5028a40291444852455a002a069184992462292a468188256a85058982595aa85504208600546264851266684165991aa6aaa85844948541a62884988219429698a0468a6156159490180a9a449866489145548888615a826a05904680616940a8549400a0660649806192240596410459a06611a181294a50069214a129a96946a0484184805aa4945444a692609951a2122aa29082a09a2805949809a8a280919116126995220018889a820518aaaa4a81460655a5121519456262029218468914a5404a14991201580aa99509624924212802221944aa84145a6918291014a6466a91a4005a94160950a8254a1948991204681a19a84215a6a2a22829285256611986490109a26850aa2186648600450119a826a4406188464505144a89448855249829a415050a8490584168a59915924950a446688aa624494904651504846911815a2955908618589a2584a6a98898a91465661482624a8298989892a01000a2645086404026489949a2a928010824480a08506601a9225a5008064aa00420488945a826251148a0249a2a2a11081914940a4852464a596865406258902a615610185a52000a21a99a0a2885925692908168aa6062aa869152264612a09a266215201454a9266a5684150a1a00a514055a16189191051261025540181815255545482a5004048060a688192494000555858a1694556a92851220684569181a5261a1a98506169a2a6104895aa266814a0a1660212920a5a588a660241049005aa9aa66a44852a12a40902254aa6a24869642a6a0a051819a68062291525659958a0099a4911664944555aa91216202a45a598858095864a01682149855891091a5850052a581286068a1802114851021890a52158028891041968091291a6158811492801081941694498824210119a2115a92969842584805195a692912894100a28029682169a50a90a848256120959215841a968490aa6a560926650104009a54960509a6240159449a2266a9150aa529206491460941a80211a0401266862a6416a6490055a4028a811980914a1948a954594016111144109189196140291951894648a69a21560a458502066a1510950519265809a86855168280428541186164852a1541282052a559a940a86214866240828011265642a6288864980a5548815115419599212224568660155240658062281851a820a691800959a9425a904402812259958a20a261681aa29628988988616506092a9a9690891a6418156922a146928169604a922949025098816986216248084848a1299a48a201111452208246699209214204414266a6a445449085246185216049582865940a1506416224148408949214649629122528a46a116291208681492090a9280a48405a69958698244066a92925695a002089116169215a412944a4284824a546a281245899195284296189129682a29a8415482812688009a5a509aa0a806494298994941551004a1156845a01081a4861215445aaa06a25669488a4a9aa564144816a0212a6aa2128655a064504960115652092426a1606029aa01610220941062254156292928086459aa5614968059146a021261214aaa2089092924266080aa5a685446814208a4a281248456a80a500160014a2a020a866981408aa8148926185a5880661982295804a901558221a5966119100950a5992221454981aa28a921821628164295182aa98885a92006a1254422146055626416aa55529484944282406aa64490680229aa85288965a15164a1005a9996406254a2941a68a819a0852540651651190964054625a685a09522655280a2229244080a66681429549a61910169191a0aaa4568a466289442548a802669a9a440854948a695a454198126026a82218041055459529aa1a5056610a51a102205a8990a1a525565515686a9a095968a2884a4a56066190621a51184914152811662a442a86668292162910a04102490a8164448456165469694518462a160528a929992900a592a81069524812099668912554254251aa8226209069922126a2288a48966622410995296991a4a606688018626608601550a256a2992565440119665209a0066aa5109964295a00a095a5a411918a6a86a1a912164a641649255669a4a18a5a68150491419951019042a119644a812246590aa02a555a2804a82020628020144081aa8281420562a592445a20229604a64160a24602484511854a216a9218994116a50094845909a21a49915a1869911266a5a89619159a1a2850614a66225491229429649902681a506a019a46549908612980995a10a25420026598498110418100a6294615554149a194a5004511201a1949aa102098458a98544652452669295a4a66565a1046a44a851aa1221988a8a6582a9160266549506168468aa68264959121254921481591a589486120a8025191884462124460215088a4068986048652881489811119606516a4658515a152a80612488589a26110a592aa2a1850a4129881861225a4a0224a9448109088964a8462189258846821546a942286a9a51621542229aaa6145441a4880065162484191a0410664111402564992a25a116956090a25a8228501142021a082605056081a9129a25a8592269a1a68a142264a659105898460a46469522162258a2510a8a2051a101921984496020201a196081518a6082426602a258aa22484826916a184826aa44a855961aa156a682695668156905809680942590984159885aaa02aaaa216660209900952806902840900444988542812852428a052921002402109221a60a21284a889064a9a6909a2498019a292262226498189198892012669194a64a4262aaa592aa44a55600921590662519a1a8142958aa1a664105866841240441026095404688a68022a289a966468a6aaa192204411586221922149989689a55655891142a8a28604659512065a200206a581898aa41442210a0806258054142190898608a299259501a615440206a9045050a64810821a06426a4585899210088aa2990165644444468262050a868a4a00a46425645558142524aa6445455116a494551aaa6220089228660a01948a1856aa01669148054aa21aa66982a55624516a1189560804a409605509a2a142626245522845442065956844214aa801510091292406918855862a661a920580488a56242858a184425006204a264822599029a84689121445a21580540455055aa4a6985181a545a92a6a08159611865621114818a61a0046a84842428a6a0505215655264826100448a829240a6a091a85a515625085508a89858950966609a5a26204a458854a0858029891181a0a6686a5428441a22085a55499648125899549a49125a4611a6a184816691458129459a68565826201a9a968096a4aa66882494a80281809a0528296826626a504011508691298186061401402610889a45248a10a5040a90829a84512506a49220456545824561480950802984552062098918224114655012a404419a180155819659aa8191489a984166948a68254566aa8a15529a44591285491a469602094a5124422a686606025121695a49128aa128865644922888500a06a68a41a50491aa902a9681295256969004606909a11025224a04526a6262689a046182a15104a6a250a81a64a952a61860292695a855a0a944080912920a61545061a905950a06289414a6595280159a4406a8888801a800801246042655555a29164645a920915415a212a16554a0021154588548566a910a858a1a988809822566a8609658246a0269229450a01a068104a849092498986592929246600a06a51a05a12658091891
def q:Nat:=0x155a98510209850811189a584a5a49aa95a91951912429a855464a996095a6828a5818849894889205016682425006081466966804554994615291589562182a4a5aa549401aa12049066261a44686949496a88119a46a41a94692858500949465a0045a2955500451869588849a4500088a916aaa09a46551454648299a45a6010624a928985a1086a19999a5911559958900988464a5a88111060a189299462056a001456199a411650820a2a6aa69a68599a268200412a2020218955004a0269a219195215a6045925989089aa0629886600248954a56a98185962590251122400446402666811912051a292984968aa240951945228944242aa11a9516842569658a56a99652000a4540014869064186a9481844946665a16989066165009851004029089024a224288a0150459444a0a62aa822046a80529028844021855651560486a8616451166211500190a444815a46111a6488a9520168a815a9629158482941249461628880a0811088a8428489509590a5a8486aa4a209a15189088498511220449119805622584059aa5205496486a96299520a551056996254888256555552965924a591841a9590525898a2026926488441a264889a096404581458610156aa4600500650245548161a0861a52a816a89a65456665150aa542281855080661a28a55842258214419225a5440a290892992242868a9124aa908861805489914504265554068695166852640a8606620a6a1059985144920985a08511821681286026852962a54a9209aa619491988645a518a405a8944a2684a2aa552a4960809512214996285916520459544a9862a2a5589216668112292182260050a214a98109a159882226558a461919a969161454095aa86615a8202a9a86a52584a52a151525652019595926852a1619928a021859488902a8655a566689448650245a015059a461428a5482a049a8568852829898a01aaaa65808842586a9a19989594a9529885090062624a255554015919929596984188611894465081a664180a02600450455984502551a925002982a889440a0a182a228a15496181412684254a6a0aa865a21a4aa002064469a4551a9629a0914a060928982086961105402984211109895901204489106a80264a52126841a2a4a9989499aaa9119a2a4119661089149a998082826840a1019a66a25496928526aa065192a28044541a6806a96922929261a612aa1582019650450a6a188929266944100a1401208255189a1466105a86a25699640a91602a90868668812a098a5612912428916a8a50596529989405169518a51aa01205a9518801a888285965a5916429999504a2a4215844180a840960094a62685468a888420690089042550620561a015a922106494864a196646659062a9a0589a496251126a25059920216a11aa50aa8888682659805a690a98a515111698652489006496588045400589a2618850a0814045290501582161146a428948922845050011a019850444146565a5a44659452051859262982a6a809a00262a165811aa00260665829a899a455881562208a69112552949a416a5029295265a8a018886a99066a5065a00945a1a85482642a88a4984980198a0549268898a9241a625a6695604a4a1a628002455225504245481991a648618982448028290822118a255a498066949246646885408041218561a50652014aa19628a1a011880889009a086a212054a01a49298884842091682a4992a09602118a86a968419a9a0820415161556410905122a596160412a4a056206a81645a4055a5114894160926499129149a84949045919422412aa52216551426a0408966261220991a2908140960616829801961a6548899821094029a24419a8656495089a282481118018296259240a0a52aa2069119569546259220952521440a80a5a96911885881aa1a54821598690489454a01a288812298944929a6185568a85504815882246290540826a060569910518a54a0299205690062869504021584448545a0492141262644460606669210042469562212011a1100901a8896866169640a2a61818690126265842a429060119014428190491a2a1a9502546005540640928825984958a242460984a4214a81482a1185960166869059228549a641028412112a66202a0582a8954406244080654600124040284010a4166242a5014264014914914691215598261548669192a80a429955589449986856211682154599014880148a418824110042019258061896550a24019665426041904a2a082a0aa44286691169198a84968a4a25a1992288029a99022299a802191a6a6a2986951802494a2488192901190804160281800a522a64a2505010990a9814a950656545550626191562a029981291041808a6a8445950684a8658081882999484854044948a88a905059216a0912515812609540a1664a6590066416251566a10189a26484a5a0128406a1215650961949006aa290941102288695940092805199a6891aa962261681188125aa41968641884102599405402825240150640a8a5881159a544a49a41a46a0858190a4251822999618608511a215010668294646469286619465866926195409241642800981180200211aa96908120624551144a185a58994080200a15868586994545188854696019105a8265252841908480914a964a800125a2441405206511a54921a542a8110441829a1a2904a495945642a629920890929090004685221410810841095a2918a666510290612955545aaa455618a62a04892024666454614514245266a5269a10a551199644629265a669a295964849aa8105652965629605414868804916829a6424299408a18914a299418566946240a64451052a864902262a488a0485545218a16a909299860219a2085aa524180194995491126a912a60856288914584a4255810684a50a00454498aaa46148292906855a80019a8a2449a9561846252116485821212941290455918604426a5094a45659249149145a52150468444456162862110a2584016a865546256819a0486911825aa55215a884a0695812a55282580654aa01aa528561668a9a40448165a58110941661021112961104541902a22a28594521a0a2a189925242801622618250205a8118105a64518a990590586a4a056a58a40a09651664865229a089502446952599548292a05a09496926254a2480aa48511a26a8020941202921152486061a100555a91590914085812615821650540885a54229225948419222405542491084029aa969226141522629220819126454000280aa19804040515291062495180969a4629152699222925464a8002210122556061489a2a18824500046a9964402446244a262886a159854648a58081001844a1a49116241565a4240108151026249201210165496a5800808891129581428141a82a445a50a94449698a814a959684a594104954559081899840408a15824a6454a44895506a841080868890911559826261060894655590915061a99a614540121612425168620086606889095858846442a4849560650aa6544600969a4a9100925240195088a556a550684a54496288909501255a22a242452648905660955a24580a8680844489541a552241a1248a0412981665899261985095569085a6022056a989441509a0191a5a16150a1409a64108612a10645568941a942620a8210250685009669984a4265619062984428a9168482582480045569860212889a9956a021598a460280a880599a2498266921a249452a58a894a52a55208550856540981086008a045150a69615a84880a04680021054545555a60855956608a9451220114512500416284195880810228a6a5a11906016942a12586495596500448060188aaa9a846594aa5966906511a14529040104145558598a2680610486459a609241825054a906592450864466a12254452a6a62052500a9a49622a9162850621448521a10859412a445a809601654820260a29245842486805a584550590891a604998222248515a4a91265a6041416242695aa459a26081819868640205a502281900a62a140515402415a9a216801426401219a994446615866189408aa5869041692855019118160a04592221414658a124924824986422118909912a6459062096596a86018a51586a8a410a5965242246916052691604501604252408245859241259aa8259454a904455859088416981050264916188a01801291a092a005a55a21a6a06a190144aa92560a91022a489a605a90a109869551686622a2aaa64899510406a2a026951259a5a201994a5049948615992102445a12564554066a0441a926a522a6111610406950242645a455292819a50a240898410a9646084a44a8854958988a96854a94191a12154899112a482a6082908a6a92481a20651a62910222a50284a4a4024268a25a9a6181228956894402212a49164980554998552188685291104801288509212985a8884214a9159924911915429a25888029a14a18aa50889522488261055a1525a28069a04518a256994251a49aa0626aa292154559a9a86646a2425956a8295545904665a2054a48554922a94664a01066500065a84250a9a25511a062498059a2a060a902a8052269a5595a4850624015191862a91019696298058848585aa2140625069220584018820042a2804481651aa56088114555229504158a219a5010aa0a94855904a9a9a5062214049155a44509424016096850516a868a9a490a589592199110582921a442159409699698a081519856209a64a5486222292218554aa01a491a149152a18980444a02a8a164405982064a205594860a0116996a215406295195a121a814a64411228466068aa5a161514991028441840281a6629902565694925014695600aaa52994aa559a8a5528450255a654469051209a46288a096808499044164aa020698a016620a22a09844509a92214556288405626644a6249a18200a45055940209659416a902a891a9a642a9a989841118864a2a8168224516155150954696a48295550699a401118080811545108622a02424a15580068195048a6894a688646a94625809184244a1891552985960018941222a1268150a2a594460664922a1154921698a96460219184a165a24aa5592098215a666a6484a00048969161161264a11a866914a569a15a4946a554a4284884a2a51a68a9a1614015054620959169a0aa82168a9246914a2466a90206499985128a414280249994a5995418a158902a5a22295a8665a959aa640901819a86569021a886a18029946a98169010a9500010a094961828a58a8896a4896585a9a81a86a81850959a0a189a2492112694642260281529018019a4418a0a6142a918882222186aa118016468512a60540a5029410961650a5980516a408252aa2a28a1a8009494a58a18861a108a224896125102199901501521200022086a84660a5998819a924589a284a2a41510a18015854291651aa8869691410090502851a4a84a6a46691990aa4594454025084251916014410a825450aa809526048a4444594a5251a95a924186968a062048680995216a5681a410451149552249800016110485980450522519125014009659986a5411810aa004a526a581144a296411001988a12260105aa01065606581195a16a95060901a6a960192a62406400a0522a6a180249a60450505a8004964100401121589628512a58051580529a1a51128a5944505498586460112568a0920a6618529aa4a66a1080905156992a8a5a1255046a65650211a45190a21155809608a44509890981886119a4226140a2061299422a9891988a625091452a45900a81a96998520a1508a452425099a92a5611421504a20a884a62540884951414a69a88596a05a851528996420692566655149564890509a55400691280525a06106052965568405561149584989242421a8605296a9442468841526962651449411295546029129280919120116a654a05a09444a45081426145499485682016a154061841aa856594862a622514655459099aa4010a906a02162562125904458a1116980a46a056212491a8505951568010486165616a68a8691890028a625026990640028009a41805888558221818524a0284a1a5168428490a52066462810a052449564448061a000506a91282a581059449249454528116699a48a14588906aaa11501a069a4a48988929822296802a1012111a580288a66145098049044518140524144499a601a01a950a4585088442066892aa01440566aa04504210a9a0a688a0419a6295656a40918120541206692080418a66a6458a8965016162a2155a24a2865012662012106565851555282101468a86a04561066109000852a4221854aa89a005698208625552a058a6210044648a8188a084610008a292625565a48915aa0a56a21894a806a561589680201a65140981a85a09512450581aa92655a0a1a0280601154428486a068591668509641829144a011aa90226088248aa99218695920840a18082008624845210a94664a9929289695412121605042129169a5504285154429886aa24041212a04aa2806920a9428a012a4511125aaa2890952aa02111560a46841895211189825540824a0955a62915018a62a521005a99088998690251a69a9120642266668144415416128122594050211000a112461824698415a8640064045a5442122a812628198a01959256944a4460919a984944801aaaa4089095100189a606545420901651159488046591549a15585464a56224254206aa8142128a94211800060022a0265aa9299908100a4a09644609a0211a046a440a661866114000829660064125a6125a2a5a8589940815244648049866998209a61090520aa06194048a8529884a941042225105601a558148685245599554808a24a61a810404659056225462262421101aa29295651a4429a2564180a60a1a00069a14856a0840680aa19948110a84980150a49649a26568a5a0a4961606848a55060415046a9a864086a2a02a06411052a00a21481599191802a49a0598024804019449129291644901001648a49056285055895aa06026501668520145400a42a6a2a0662508128a011952a618828501226892894a01808811219821525a91699848a1018998898809955082a5518180299a218a095520aa28a615410418428922812188898141066a4044a2490165251a881994aa069225a10550240aa91028684a08842a9a1458506006820a6a28194a815a2a4190541598489024a162145aa626995a6489a218a559656021562a68884a0a98182922004a6080a98554560625905024a895a59292450658111665618a44a8a596691124002a546102a402118a95429480505980152a812918a920206895681822a2066280528849652a69185025589a800112a9019a295610580a1459a59148000009108a264a5241690925a2220482461a2421a2086858200100619666595889220241058a0521821486951445968805251618904a869a1220014486540a8a22a908859249aa191568850014a198a6191621096a1064055869041444148a2049154518084a2582485a4aa2265a46a2486aa01a4058a00a1a881a2986918844a2408525296a4555a88614128a150282555492a621a40a88101aa6981a9698465085259685a65698aa61966622186412949aa0651a190615864a516194414248250624a16066525521642265806210198a5616a185924962a10861a02586625221089621a9082211212952866a9128a452520425a69109a698694209684409a9459490155946481429a9964080a5646115a642a61a2061aa25a0648016449215a568855981a59405400212966404066591125a81281a44a41022928291612520882a864a821842a4a68051601102058000a9a54026660824a9221a9a69848a9116226a5a0260612a10694696555616514520642502001025898aaa01006862855915012452844505696268449942000529a888556086098614620584240040a9518a1a2108a890010499a6422551516024856082526256645869849646969699a89106064000995006021a51862206406a06a61959859888aa04a090a499884204a901048a0114519149295a81042968591a6a596a014891aa10aa8885a960a8860600100a450a85545695908990108115110298898aa0280969242a52aa55695122a25a098896040a996020a844a98890aa4a0020202266948619691214525495a6a1042015a9a8aa6a642600442861922604a29aa8a80122a290685862a6a155960684148a64194a9a95a01956214aa29981485500606a02894624584692051a4041010448a9a2166aa606468a66a56a950055440860650525a11084aa5505480486156046a8404488a9226224122599294a12908018a52088a82514155422415a4024a6aa61981058509a0589192650a0654500896250225429851908aa026a6841a14a82218a892a10501101254a01a09a56a0a55569922181450461498419819885812a14526665a01a41a99911129a5a005885a609265916
def u:Nat:=0x2904986155a86aaa01840851688895196a5489224a49615aa9204492401866102401621412982040081424292042088a861058a9511a68012620856a9051544a692822a260a2a56a4929022551926a9a6226a960011848894815aaa868a085414529a218821a90542565451a4525406240146521626982828a11a6a80596198192041222aa16a8a599185824852609002828665102a89515546488049951a06022092106924809a52a969982a16469496164100951aa85a2008456290616812854a5295aaa695a6a16260521215906201a4aa04282a1a54194916851680680615911a5a45811980251668208596941a9488a4565606925081440a45626581260a594691921a496500a40262868149a89645a895556a61810a069802991a106652608a6940114095aa26848a959016a6a15aa41615448528a11288a249a5a29802112a546461822481256689526a5194486114802060441248494485250414119aa54806252542145516810186484289441260900240a41686458942604616020206622a48552604a5084441802089a95485116260110559009848a48069a41228152061154161a2992a50551941a41411682450852682204010aa002019a56a55641a051556552aa99509a8548a805801522a05262a05966914925a4a55a5844a98a06a64021408809981510529498aa26550566801181aa505a9411a801216015659a900a094a6aa6948886214906aa49146a4682565466801464469168a11526865a6840a1250588a025aa4211541092a82584505a0914692a86a6212210946594146818919402818906491a1006866892aa462a451808118991692200049966965461149002125058949258064856089659984284a269644aa698a0468aa1681640256944aa1455515909911a85aa6885a90a19908814a6150a285a40a86510994850599a8441a4185502190a6a620801a509a0401055954491a14a86110586244822968022641514a850a24450a28a5182a42464295109954665985465165506a294a6646205210124a00806806a4950011aaa6565200460544558909260a84954a6514615505548489415a588555a886106a96961554a5861519a0665052265aaa644568982418466681a06125855a516419949a45945002416295a2a0490a1296150010994902a0260699461a6821422486199a282896196a82a40522866812824496211082a82166995821a15416591158692104a5a956a414826262555282109105a91619850200a49692a956985856560120694920605016611624651626524986666a6a1651254989855110989541a62184414494095a88205885229058549618265809081469495501222216661119625a904a68a29990158025449198946665922a215110118402011598940a0562899048465296a2524a298144640800a916811986966822505a955029241615954a5a0604845654181854658659814814a550a2a59809a80a84645881141544598892816a640964045892559221124802892248665a6686580a1a44056960284644a5006a92a18044a6080890a5a16a49560a5914a2a15891614a801802a44a20908a66068a1222a684850686a1120059a2068a68080a14585601248990a9928584224180a44422812a0616824282582026608586a98a28a590064a52441088460a590a08444542950666a99a91825986545220aa9141268952aa40a189169006016846a18a951aa0210185886a4a12a924495405496092652941a824811526216a58568a26962111649642680014445549556008a59a20864664a05291150591925a80610091028224a6400228025608120aa64254045614956098296209164000162680a40800a0410a1a2699159a59a625a884a498a5a12a068622a45202152486aaa4a825216a02024919649a60655102065425068621914a08964a29116159002615418992226548a1aa40404a22104625116124892015409204994a90409a846901945891a45a29422666561659aa2490699a2620a8291690a590920a5624a82151868090a592022a1902665494514205a61590928101126a0950904a1a85a8a5425598a596a25060a2496886601186462561596001145880288624446595154010a9890224999184091695a0904655a81990158085144480019062485a50a424088916500241a6052521456424894500146549422201a8485528a29152515aaa5aa8a4494a949628540a55aa961286186568965625198a202189669920149250a124a0a9294625959240560a2999504904a420a541641819a495909a02a2a526416484a4650a2a841258525949669a99924a0516616215a1221155814922084196a054921a0900286969a06650a2585954a925810a144054a1609458a0840002515860610869914a62064a44a4659199922462a495a4690910819a05241106aa1285aa96406862a645899a89a5642691654a9a9189494212155404a8585a6980656681589aa00a150928a66690a90520912912a4840a110a80a40860204062a60050a2815999994025a98951011aa28582a954085594555a402812a901204a4a918984664548614009a80029005614958046aa1405651888a82a202119a1099611522192050108215a165a1a266189965200928aa5240989881646894211162a05a698294a56822995aa1029624185aa0a198254a58414a02906a9582a25596699862819821a49826a0a48544085586654199861521419222608a24a86605a492658859645468452008061868a2a150a946265092650202a608a82a1500a28212a1a40a15015a92008a60628a928441689202220a0255092885aa6169820189822a595464a10029122a86a1a09580400a6925296909582910aa2a5151a614099998209a12469810408049994904990a6805a5626924988292560198144488059aa680298904898690a6165aa550491652696a8592522598502a40602626422420698459415982462206100022a94a958a2682510548422454694442241a0a891104099026a0244929412259a820200aa51416896465226618962089a80820689944462601901219299811912458200446511941682659282122115a29698a50051a26a818906916500111459621a228a4901448595664a6018892824652116056505598689a85982aa451a942280491a0116820160195694985509a4a6a12520815250921a4896aa985a99214969680aa900008a6088055466a194aa12a25166840a02a80a1a54246106a50a196a6420aa25a85090999a011452aa1055460986622655444019aa594aa15a1a889a1966592408295990509604a6a919a8a9a968591a0140809559a286669111a851964a450060104664049891880aa2a8a1416181922a04421a9552248905525564820900525a880158a6665218a1a8a285940620218058622a62182040926a686262898940088605116a2805182645a99909456115968518681085229a1168a415029121529012615980628a646aa84255290a690048659259a800109a29a5965a015299189a211a9a8016806500656962142604066124545aa61a59444606a22495091146a200492422601421a9056a800946288864a1199424aa06a0125456450a245a454a018284a54a96885146a699992452292165598811a44412460889852991661100a095291a45a28061a2146156169a565582a6a1091a21aa62620541546840640605584419506826582514a2602402809564054060985260a060aa2899a499660816a09906a45840645a11815289a5246002a08a55401a952822408a905960a8a850a2a84546680165644a9190a64168a26096a5a80210244212a124585a59885084142a22628444065a1a550544612a15620a009a0948a150091019220206596619a582a520a5504926265990655014845a4a682aa10518192602559a561568a5848986442a151968190126280048a60656641958954651619566a21925420a1555508898656060116160492928a6492864589a6064982498a0126096612610211144560118499145252a1589269aa459a56968a541a142544058a88912066920a445259690186aa9142a82651a104061600526221a054994448a000042651aa9a9490694054181118a41596a8505485a806020066499a98800a662648042488a909858118261a96044a845a1a126160220125a962489a12a6450256a2a040824028249808a12a12551a058228aa5290864641a64166a482581194028aa80411252a0184008aa882940a652215254601460255549508489a850a686a22a49615a402808461a115028440644401290618519018926402094586405696056024102281620166a0800810014041440645509921aaa48095a50a68aa0a801088402245158a6a15a58104a28165889445650a9629819120105041410115914825521625100206a121291018608605525891455691198501160a14240489008a58aa1a440160520a59a080219446a1285a68559890a10428049029988520049a89109aa604008a56a0aa51969906a0915201980492886a425a099a2aa26a609069085284a901410844960a48166264266948161a626619468a6a498a11922911616094508911444252a29a1811a9a4598808818560a6a65151260568886299a8a22824499461992251a89126619a5a65965214a1a6669548012062528a648818860a51488296a2060a642a1496aa18a0504a88120996a40610802400459901a046a6694558014052250661198a548986a4a81261285158a92a511a955401100084554a0121120111169540006925461452a84029926a0a60908246a5824802a216208964641252a6595a50502244aa96689122a501451012a52a251a8a082640680110656629686842aa8410a015559214458005999a5006865a6829146a525480584598a9a60549960880159008621a841442a08192460566262440aa02a9416a21a05501951194286a8616562525889615861981889512494a521a08a68a6a12494521586154840041981864869a52116802a08448164289a4242a88864916844688611a8218611a04618869a54448a06885065251828124886a0291aa020a2002814925025021a926a1960816522845510a06569264a9629a986696422164206a4205202162a5522914186454106000a608915605189641959890a585416648454a21880614a150124009056491068288a6449480529522a195208122585424885a22128625a4a88446288529490a02a099aa0898284065828a48111196140162418694619661a1545811a654a4585a0495a851158621a21a1249228119956425481262852529a8152919141549529564816028994a60498010568a452a60259444452214421184a2519a44252a659a8216848a459892aa460aaa26290a966849844822240140511818642860a90999621a45a1295aa6458624925a5a10214520a586a961a25a006a9509121a2a46206966a6892a81148425682a1185891a0106a9660585298145a9a519998982a469a42114a8181996aa44504596616594626144911150a818508691806a8051229a489812624561840424690998190469985a00126498285655a552665a65164446a65106684611552a45a5200a1548a52401010981650140a4102144a1516641a9656a58420102148a45454296858a94a0422881060a626a461191a256222268a00a995a05462658901a861926a510011166848a2652501654202a0816958595a162245642a52829092961914456aa60206880a909a265a490558114644520408a62a06591698110684516285065aa19018108246a9a44405005600191a049060522a04109a4480aa5a000445960a05511a5946860a051824051221a5942200a1165460a881a4865a69205059a086540a51208514241851945449824122a52a42a4859459685665290181950191a654580186a44006a2921059a86881846180452855441661086a21802002a26854894159a8442a9868214451252291242a25a2896058a9a4988644008058622a220a9641a424aa655a2a6a0555a08a4921099a58021195a6a14691a562246a284a10856a84918611186252885489164206450aa082446956982229059404299a09128024819a56858911912229101156429641a9852540594602a819968981a861856685919981600519a1142a5196aa1a002a000904809298a8855a4251aa40058a50808652aa455185129211a9051462649142102148609984a62024a964521050549a4a292a8948580149426a40060499542869a486a04846489a50205852a614964895aa80156816845159282265641a12110a486614481589015a49569a48890521145668a1a0228215650591aaa068902181615809960291528906502852020296a252591945050899419985a8505864458990a811a6298a99444a425a1814522814a645022aa6101899a095149508196521880a8a2204a948895a2521588259a54446a52261a88212a64052280a18a90a5989a5a41928a6222aa0108466995249514055a4584558a062068a0a4291a00152902066a46259055aa1849192465a450585650a55a41594611665841649a0a5aa82555a9011981a89208054a820a0591618592aa606a149a294940950520911041012460590a0156980800215124845016285a98629906610266a290a9801861896868504a20a498a40589a459064001505a59452a551005a892009020022a1451a96420a8988a29a04595018902089046a88a5089012940980120062660548098a28656251aa019aa10251a896149a69492a818196141a19244559a69264aa946296696269659116459050585188682222852a9495a86a9569a6694118206a5990820058864a165685121659118a90001958669a1a2102a62442244a8266494619110210a081858469195651896a60615128919a620185255516591964499244990a99a145890122080066548219a9a4845568888181a00599a88492824644500461064211528889926a99a69a19819958864154a56a1521a4251219128954a4444419649050829a6494245459a89906200612aa2142069192068998958844a00555a98946064865146a8a54969a1aa918021aa421a191404966291a462261212545a0a5941615068926251a49a88400155042511921154a5464498a1a42089a518009598885289420491629026a49028089906450646a5028204111996986490865916018611454802aaa8aa1844515a6124a68908a49295810a656a2015a225640195646849845149a66a6198a50521a12195550052200416a01601994a91188a46118601684a865060282512592a584a504a0a99229485222a6401a2806a2926194949a5a0a50821215408416812a9500a445a06406060a8192a218456881064965a991111aa9028524516955866856881664a1806912054468a0000450141144a1600550869954466900a84194246a4082225a29a4111162411054002a0258a8504a8516a15a5a0240026902499001816851a99a9629401a5a4a4445560a9a902669669a642805564a5a0209102852a4554824a64125952590462548522052196059989a45546095a481919698a915819059a0a54656088490a584a82a91854a46864a816645a4269a28a5469616040566a49a44a9096940958a45aaa5561286a0659959451196a6185984a1422482819941869452a841a56a291686a5956a1a08686a986541590a6a6a5680629169518429088025166a012245a646908654486028a1a5221406852984261151415655041221a8189461a2282080614aa0a184a66a50051208540145aa415105a5a68658a691960088a08aa95945505520a55490490528968668416996448a899a2a98a480a444242629a92921052508599a1809a8128455a2a2299a11646098585040464669a46a08121a6a10202445541660882a596a415542aa8a4185518216aa9615aa95a41140a9984921546696599608519a464890886aa605196a9a4186a98402a2615962189266966516a686548849165698a5554201059a051122441a461140414a68560602966409406aa2205a185a20495a406994980485566598218942052aa12801224aa106009861622a155128a1684001540126a605648806a490800810a81941a19299820828a2905a88962aa4812a86208642024288545465611a159a1a8014a21955848169164226a99652540a0181a540a8a5a94485529a02a929418969118aa015145a04528898090200a46a48649a662a682608226009929a88645086406194a498a48085952804a1466082568082a92956411082228060aa90604464a940a5140691906204142a4088288998a026515aa5a94481100a95114041599a1984592081611450001662a21a6498091112164001409964220192681248881041251a684944a56a81414168614a04288a619250846121a84850214116996898a842561644a1082046a6a4250585184a8252891000aa850951999551815220a145116942551985a4169809051916a608406696805085916616529a56a5694146a89246502210a4a98986
def a:Nat:=0x840429a9809a58aa64a206a4568050a69616866640458a09864440045a69281088196a6a0121461106402529610851869120988a55a8196a449aa64901949a61554664560a96980109a152829a8496a0662a4225810810899aa20948999a0986221824660a128518466aa6958a84992409586549806952495251a6922159529821a5228022a29291592844692288926a8118892426095684094498545422a0a645a9a2911a0564a2682568258520256a959a4508a501a1104125a94a08245212a0aaa911a0616069402211648095184a6986661262898a912082506641601552a210859a99215101812521511044814956209260408190028650884a84a29412489298041aa41291a11a0a04521460290a8218285a2a024128261a4604688012a184559aa84465645a68a8111522a25506005918a1000459168801945815642a5681a2429828104050580026060111469646491110920684492888006100085429829a0a064044295a2a46984a5a2a0151282852aa80a8056a6a405529240860584212254424a542088862aa0a15644150419924112125a0991821a5418651598881618a1a0262414684459155a1015951968400996802990a94105066604024aa2920482942858a6a69469a02490682a521a05044119a025089186a4665a92a981aa05aa88508a186402681aa69a966a0451558a018140200a1aa84a060a0a4220914a50890625029840155a51651164665192950592958921081922a15281201608a805a81821546a856a45960502a19191550294690901459a828a29469995a29190696990844aa1aa0560055146966a29004681914815814aa1408805a0428084465862024a25689a249891101296280a140859698016611921012a00521658989066a1494a55220a040522a85811924045925a8584458165a4145aa009a992524019152524112215161214062995a42480600081969a10415895552151696241446194aa511102589a24a88605680468944a9508512108149a591a654654828a6488aa5a4111141a0a082618990584a18968815015a992a004aa9a28528286585a8a1a68a105929a529a4a068448a419690962209a0a009294206440226a060a52a10151129869020520806885958a80450488828a894299048048a46055894460626a818004562999805a1565156520994a8420aa418621164444140a146a29665648644296525868165010929a952815864204862805095598888916a9a51aa089099555948a6a691420465885981655594552a448012262a1a6122641a86864011441808a228596494181450612905108a41a50658564651188564a40065954492458a9a5962842a828a96a26545a28962889599611292a1949a055162a90a298880491a55988649942548a8982918210962656961669a081a1a2409866955022506884942682a8050041011466605a5281a08955a291a22105a968200649182406521a6420580a5585a0aaa6084589564685225421aa2a4425611090945a25a928624029688a248098a42a1206600a9666085141904008056805282545a0051129a415a4120994289852681421880926a0a4249a464a8a2452118aa819009aa29291580495891450002a8a6a68051566652490242095a8882a2a968a04866a0158206260a6a01145815821a6a0242018696a8684588a92912a2599242692941441654422a069446219101689561588199518619290016998896a909861201114a561548215a52210291055110a18215914a450825a85060a09555960695402a96a908680266545a25181a94166aaa81105869505a11505918105aa224220958900156a99562a22a45808259198a0511260a258214425188198a4012085a8a811a5905899899548141816862124aa12a6414182a502854a892820688808a59501a1584292a8a65608129412655606029a1045456468096a16a996615a49484421104a61896190054410442606456622a142958a699261924620894561015802545a21815992661846854528066a0a91991608469968a91a08896a6285194900845420a402545a08882115214a5001810a1941582a4a2a2a619645a429499680026a4812a8a4662926a51508a251041482640860585981aa42198a288111a040aa1a06090652499106085016809a0914a202210886261901926a6aaa109065419549a69095592289969a212404665689826919562526981288105646990105568952a4815411459a98680a9a2220864219585254188499609a859a4285026904156516640452a90284440616a95429105854518226168241a6298258a1058642660089904aa12025aa8051a912880aaa6602801aa04511902004169091a5020221958594a186440116904a6a0614648585015195a4296492041065214585a15a2448421926954522015a096585a025169442015425442845816518226a5564128680488960849926196602801281a16925424924200128090611094206656402214a0165491a649106a065140818a61a89156954258955056656158581194151a8102a2856012415201490a2008a19266aa1a1658088aa912456412a98a6a22024558048629424296101496502919a2a908aa942845a650520212990004500462a241a90a24929180459215492406212116a2a2a614084840624a4256a84668912654580a5990500518aa9a1444988a0992446985a5a4a0049a282684a0a2205251a1014484288856a624a012591418529092194220602a682608a8a690241184809991292585298909a002885a99299421048548452209a58129204052951664a866421088619590869868499a046aa515250a94142aa020a20814a6986958605995622195105210416980588425aa9012a2405404165aa6684a542a4a224a8191a05006585a1480186a61a9564a28aa11564a0126090585025a292894a91122612a2540491a28419859266104549996a016196a12582669918264a5985a5802589090540a552924849a1026682a18846456082981865550991950058084425568805a640684220154a21926019554a9828aa49a9a091a926414956a506a1695606621288198a2902845298228a9a2944460144884a2919926808202444049286199082114658228565a6481109a02555a01698961194552408188215089450a4044260518956445595502191a868a514569852052a11a2a8515aa22aa164954188062586889841a9a824a6a9191114a11201660610920a8040606a119a862191550042906648664604418926581a91156128244aa828286642aa51955a9a00401826269989a1096466066a46622a0209515405406002994269810a80a9688400105654a48a6406a1a64494010521151968240500a585419a96059165a5088a49644a11590116a56961556a1486596a0a5680618644a46a09a642898641a5a080692804a96181196055862100912459a104a46144842245641165821658618a2846892a8a54445896599a150665a8600106604a49452926646182a65952884161055aa04210881199a59a1095a98968188a146261a1148685590168a99201624820416a44588521812681a4a614a09840898414450a294552aa226201894544561661461901281aaa946a04090641545980164426aa4a609224205108159060a2488401696a692a2666955055a689562a95a44a22482416692a99524068106258941022604212852082928a0a8060a40a94082655210011811a2a90196a625619644222694556410a82229a9091284219416686251a9019684a45a544408a18440a2686a819250511259468405996840640145a5015a481a5502684886115816a696458a556818594458a80028828850206588a06552281222812215168005a54064468220880964a41a598051a12448209826565150965aa98259641499580195482598826155555a16a0418408a0860484422515960a5990a998a414160021848682420506556142289a500620a68815119868622166228482a65a516916016954a092468256a6118012894041940955054968612660411529965804a864a085a612104a8919100282248490258a01451468698149492404448692994665412284920408691506885168a2aa0a6190592588a1004041a40969459a9a264951246608850a22814919a2aa91920a861a9296564969a4299252008916a01149a44902444890104141518106100145a4458908696169146495086645a6624614619a4a1a4a949204690590126a26450659509282559a0a8881692924a202658906066085a419255251508a095965852a85569092850442215864a8125818948028991188a60469615929510aaa9a09612996944626289841a8a214a1810801046a4424266564441a42a09648a992848a48a59569444909964a01656a092011962661559aa18210560500096406858a4aa595858584486894a452542921a400a1190a201585249445885655914201a6508820052808a655920620502aa01202286aa922a4a416166a6a0422a95442221514141446488109265a882285816260aa466444516984242940529285508580602669589640a119650a9086944002a5111569250202184a0144669a12216268692208a45911146661a18a012695205902a8a25682889142498a41612092195465991260946a8102a6048a44965080408105544485a169615288a514928192a408249542250aa5015011a620a5a62860229214146510a50890446a8408255898144585161502666126a285594094129928aa205962056210004a02a85129a41904a129a994868945644a6996aa196999296422121469aa09159694990591406291421986689aa6160450a815a64885481586888150a892525699855a004a1686469a89a422106646698981499488694a619980a8a950040a540282804254a52209426940a2861a64aa94988a9144292696250185660424412a2599081a9511980a221901a962068a8159986a942664a099a52651500496962a5165624664059a92a82600899802a88650a86029a14a145605a8896401a950218240456a899242519a5502905802522264920a55226a00529a668a126a51a010450156925416a28694929851402a016a6660694452525282524865a9669285aa245aa492055a41561468611900a522112508aa4a5411281aa56244a2a044144898251669905024a5459aa209545265268a559988122050114566295a20209a0941aa8958216122a1a5291809264a4a4a942406299885a405858a04856aa245582aa1425158041a959802a15049889201414995a91121855026212a9a404925122650a422021469516688891a16518491898402466a698654608419189848a66509059165064866214055a9116a46a90aa6840440626519522266818560181664049125a08a40692211955859a699851666861096986a60292a51991050568a8984680120222245046a2a8909180888240a51a1018660485989a846251512a6004455422508580228865a424a610225028908a925602a856621a0486645202841198a6915190556645954a1a49459682480a6a4aa5650a9610a6190010161825058a45954456069919a80a62a16aa188616246a9824105462254a4a6a8191649a04205a2121a8482a49261a82a06a811901541215829a48a6a6129862545851055548841908666a46648108a50a845a5a528040014688616259258a500a2119606825099a990218145106940880961044581206482a500911159aa56965244400a05a1486a602559004159855591005080056481aa9081908a5081861258612194245a88614aa866660a450561990555164425a25811544298086520084402291a00220a580512a1568186910456680802622a0862156524218656252055261a24124896896a484a8a69698882a1822959a628102611820428a80a65a598a090056055a2092945a9648156a1591041521a00460965924a69a52a6998955915a999a066205110a10506205aa64a408a56842586691aa0a2822980a8549264491046691541a050410018841256a60a825115164a28621922125422902262912218065a45802012162600999129042991544958680900084a1825999818895686401a416411529245119689a0814595824a2a90a5468109aa924220689a256a46a9282218a6455691024992126911a410a050a506152a6096844219a0aa555aaa2009409a8a56450248a10a191022118022898492a186a956942256406611161280895a222946aa004296268060824950480295194a0540a499802190599958086a260456894945a96814924685605451996699102641aa84aa58106498840a002688050454a1901480924916966660922a81024606486a4a052501a18a055899a6926a062065a6a682a261282a468a0899259191645492651a981486029441aa450181a494a850a084829684a51529544259814604a0262a854a16894980851a61a5425800451aaa415610a9551a6869290aa2aaa48841a000908512202a62842510050524229914409922021402914811a616400a4641a209209622854942419126a2465950610102a99128a0a99920218992998585a1a11951a082562221402484691026141625045998206144266810002a4500546896090419240002854052a8a054a8a44581210469916046610a4219a552460541849206816518650a54854a128118092156510492046818102402a65961a8641860109aa585a882a46414a991604a46412942a5a66822891a684006211a880448209811165445a00aa980292a100a48081185184146a66581689a988954a9969294242a902989642a5a991242a109644982a1491465615289a6a480a12a0a82664aa9808a181102025598a6a28904919228669158211021165544696505a4096461a20a25aa21964880a6566169604a50a28060a6a9298594854509a86145616128a0840689a8948a2900590964a26414158aa110246a44a98919891950820414195555a4080a085848858482558651aa66642a526461025204a54408a054994521a48582421500440896a269599a19aa2928100200a58098950104218a6128a044542a96855a85966502415902444040a69a4526252480aa1a844651826292868006a65801985629641aa2459651561262a918081a22a696111896042098aa69225a2504185426885250264498058a128104994a2251a40aa2244994011640220645910aa142855a288599a2aa6009849522669908a4462406469484848028a0122465222868864969280651aa246a004a281948262498086664826a22209698280020590504881449860510498a05411500120461126890aa492510168a4008a16926408a96606a685492a2a855a54244882948109144aa425a108884a9662a0494689a8488469494a696a9a0010029092026964081190549a1a1422914a22681889064606940602516065804aa605a101608a8122065148a6168941a9a40116945692a0588825928648454a564515a8645025251a01284a561681945905616599624440500899198a50a6a8661a629a1188982856919a202645989486258a411a8a22604060aa446806a854508242109a11825a44249211449812a9a42154624252554a155812802889609996660245194460921a10a05949829096a6821695511194904568090025202091516624168969810941624859229149a6525a1214905210528550a1a618602242641a421159a5246251a1811596955a4421089a4a050aa95945a80645a209518291619815024914961a416120119a128950140621a65a26a4695a96911649065a8688098444165558595845620902124480496112921845a595469a859040650015655220520829191a1a888419a55a2a14a6656444584606928692aa54111201820529128146126195011645a9118a15a45a481644910264a1885a6884a8844a9140244a8a18985a1589a11a0194a081521805886061115919085821994215a6041299986a6aa54a59a8a21656226625a665995a90828124255886145459a2a6a464504a11814890182884a4945415a24060624891a8199a66a5062a124284024820255400148599464518429998064211054aa4a40941a04662845a49465a125a98aa88156006002512a96281a5a65806525a1a26212229a291a196669885a52299221a510920594a8402490045518124a08119244a5249029002964488510984a58a0589829a8a52610a489150aa8856212252451a51285a0246558a58526a9a9402a04891814582a150a88424a982aa8294896294556210a6529045148681828694555a596190a658424214a29898092161050129061440810902868822254182160245524916421845282a1641884204196165a962a9811992826966050848121884596254940a5a466552a98018418a291969a906aa149a2406a58112246602252566980a450a98aa6554261a4126a96155015026599a2555a284820690185546681a49a988a8940a15686449906950a101001219929a41a228202a06a1a9092491926a29585a1496
def b:Nat:=0x8952210a1148a660a19a9100a69021206459a9581a10210021a41628a000a449468082141a524661605a1404820229a664859804826518a02611019599155a40255a205844a2a290282151959a18809998584949a65450888048599569a45508864898a826409995129910606882106a00a645092245150594a269099a6182050a52a2141105a511682951688204225a100622a1a600094a62981a405a884805282488a561814248528802465258160688aa12a162a141a0921419521a2125922a029a466185112a1a59511468a14aa180a111192a9015692a52184850a0128419514660215528a614009218498900140556581946aa8a60a504614468919a4982611814a94696a2046516aa14528a195164059665a05042508111912a44129295044a949952981915a098102865955a0652a269a86658266680280192054519442188808a982991840484520589114698946211946110a9a82a280164a0998682504499662550584656000a185a918599a649512a15a0a482a5605645851aa55a92080041428a025195a10886551aa49aa48954990040158984585184649894001a88a9a8269148a15186961149485a506455699541528a400a44866249551060605a16859882299650649aa88a5442564a26a4915a20948a0aa211a625802020815a4242102922095006a98681192986955a94448200a2a95148894a04a91596621952a80091210a508600a0255a1a81168608264629a042446625401004542240a859a4a111986a46652516444164981a84241124249810a6420919294260408a24928aa46a999659190509920626654262aa6a91a118a8820161000a240914a584886155288595680a2624854905a54411a9558a19988100188220249a809001055aa82664054825a92a4589494629686928182a186484186015a2526a001251142601286249499151412951966a2a9614a5a6282422165a2405092a200a8414249609810014aa44155a50a055895666645a508648044215882a88555280482052596900519401900a24a8540169aa8085aa4005a54441515aa6459888160a248440a28a421652000a1248aa59805220a6081221942129892592169694288582180465a2002659500825586681585a062286420899086099265a110421596451455a48166666a828688651a6a800009680a526a89204940a224a28516941112a680198a050025114a9285915a51a508a04516a265521114661122a1906496524214046a6020295566458129029aa0191465a026569aa2a550a16a869285a9526a2a8a4204a1002a0519124065951a9602029405921210122a06256425184812241a8a6501188a889a6420a655214660506492a98aa4250825114286169109104422896408894668011a665864451a2a64965008152966854268160991018a9125524545a100948aa981106022459260644a8869a40aaa988618680102988641508a58a1a9668589a405805906189a5aa4a45654901940256615a4252940982881528525140446106642841815aa50125561542112126069181890a9822485859690a6a9a410590265051a826850956402006026a285866a4a6204412460a521599a6a5a2a4048a029052466a6a48a1988988252862145901012a10412a812409598a5a20101885125290529181a646220962454625084048006860182609982a42aa10a24090154295622a24a64a48012962542214412118598248226186466899080681085498255a05004a90a499a59888a8989829081459a692a200290aa2411681885a4461440562600402a249512a8012598666049252191a52084648a15465a1a205168a55a689459182a94419559612114540aa21261414698455660921a892248918645a85060a08581564195a6065401861a85166aa052a4aa42421689686416a16556488509566085868826012a6a584414406a6068a26a0528a20a565a05295960a86aa5166a804018861a921682124918aa6a98444445545aa1a06099806a0605549a64951a6a05156a08a95682a29a26000085a626626255461946658981159951200642254609a01461594aa28811a69011544048a4829216180596258819628a195841401299909545a25025886aa06200a904541050a82596a2455920aa01928629600512a6665298550488908a0450a202841064022a02605561081122420aa51200a545654616262824692451a66065a292022a25a9189105886a6918011aa4810805a641a10404454a181aaa642809260aa825a55118946665a0485a688a995a22804a9a565244062a9a9a246506685499909069a4422852241250a1152a5a219098885525218a6899158a20a15548826061a4422401059626a66905690a449a6a262842445216401aa18a06926265012908261a0a5900055a49a210916210a4106295125410945426a946a08210a292061a892988219111a19646a45a659a296521a4058a545108664a958a698989418992925291a909525159508990a28941aa610458a9291691168a148601824562101654a4501662058890858856514605829619006084a5081606206219418824658986501128519291280a4490156261425a60a4920a9989419418a9a868aa4449205811964a50151680a56485591819260a29111818262199291a12148a6618a16410409a11580201152011855210501aa95a605296615a52656245806a5250054089062561a2a9104251468699462508116525142664915855aa0210945618801a128a6600846158a00448615108a9658660666051811484905440954896454668686648820265441018915a1561099aa021a9615250412889285a920906225200659a1060108a5a541889955692991450909a818680a5251188540269200aa8150025420686215119146a294a22404a198a806606851101969405090601a8482954902495564121a405406454a4648a264019442560966a402024805552688496490828249181859841a22999440504a5116088a545014442642694900949012964a560585984845664185226a99185244a9828985846155a25542a92a66562aa4a1199594424a2092a26425a9842aa6a2901a209852598451a464129655460a8a699994125a1aaa089a5a15012949104558459a80652219666a89820144510069115552529025a649482549464aa09926862269a961144246144a64122042a4526845611521a2845a5505a4a81a8095a9885444412209059826a2096545912a8282065685185096852160826144a200010a11921a661468544a1495204a19099106565191428a81611084a51252222a9925691922186186525a6aa55600200561498180628426166a0a054a292a59580519086582406524626502285152140a668044601010891985a5862a929a9850625999aa402a5692a1a00596658404269121600a68608815195810690928a08a2461aa86229a2598180520128126955aa60a1020a12141692868020566a48a95661412a54648088a08a4289122296964a02891a5659616928a42250111555665699a124201814044296251501148814211821465082682a222695619a685a46616525a4920266a829aaa249241a90192a22928598569a8844154405460082a40594668882a86a5aaa4820056a9421a9a141560022a886514a52098264a42518690a0562206a2551404114a28661642509268519140290aa949161084482059908588a56944a5261428841906a64a08441a240910849599562899450a8546260a48a599495158a12426904a90a5811a5995046989646a955a618051454842aa29a4aa8905608511881129449805924496a81292065902018a6060862556125a1a51059088124425851842006059200a029a8442a6848619808259046441a82528a96a229196644402a2295860592a840121a41a488561268a9145592598612595a545210a064241219212a15a9a25989512592099924880a41a45a59a0a2242490041a141641615a4954a8998669012528a9aa5566264042894509520862904248680942949a6a529542210862480440a4a461896400496162466252a50489a40a94a004604150919284262a902829481a45446a554aa5a2aa4101609994055614812621a9940a89a90419aa5aa699496922aa125a9a20254a598a49560a1464121512a20a1012940a82a19405a18a01a0695a502556041411454082a128600952a6810164a112482186a118968021194a1261129496265aa6405196a88164a08558415605025a51111408026692a6422106159699091888a8658a58195846416a95002492880a6926666926aa622425a5aa2a6454192928925866062829a0590699501224a9096961a9092864984a8261521154284a1a62455952946261202864665aa848954056a56082108a6185a11a9859aa49966586a24a90155086240a89a528164a1949a4114688a856618a108158212a0866000985a09866298892524a04a86166040544058586a9aa8961561211182511180644a64292129a059890660a4169202968126842628698492a805041904944a8892a816180a108a955418a619094212a81944041290842550628a1699a220aa8280942222201944104888a51280998948909a96a68181a28061095a88a6a9a5485420568681124286484a2a026a5a21806581a09aa02564299111014a448884581644a52149405862444856120541181a49045a8144685696a1810910045a54a0055429992849068505a0a4094546151908561505421a51885128261481a904a911248220a642522485a8426149468a2140a985459910a8689a25254a9561a01848092800128826a55a42691900a945062128566982194151415a61a6860546a9a02258a0a940264a494290819004960a68592609165a001828688025190542a0616182641a800642a984105a8a4181168505a61486815681026a44058a5916949a95650652620465850518001081a401182110a248168005640058552048152aa992a119a5685220a498448490092822881a590400651018402606a90a18182015901a4429a8848185846882a2600a9469648559021896a162441a8186016401aa2694529a6900614a48401866466924a949966518054282210506410498a562aa200210a000948010854565a15486aa485145629084692204558a08991695020240515a24601512a6a615012019a61a5a02614a9448a4a250a5599a552862526409414852298a198019a291446448290692a1062a0809086699516286251901169298a26154a56686a59504654455014a6401816a2a561466242446a882081a54aa145281085980a9558012a884004918a615561a2261104101460416101a1602006265a45a1299064542064109424506229199992154a66658548050aa24562451518296528981548864008a865a5480565101a0241820900511586496a848629912a98a282940652249a2448414526624080246080109a54252a826816a892880980901945a492609a516a615506680052a05a142841a0860154aa048001690466944a8046066a02454506568969a605a495528119451980a019521a0549615865844150692a692400009a91a1a68882555812a882200221a6190524404509a20061948aaa88466a80821018aa1922425921a168828461a20426150a501548090996a89088465859919256058829198089464100a426955224998429109a6050a48848551a4585a05849a941882592564290598aa9860515214860a45a8412a64a96a5488940864a08988805520556129a0945042144491062a0a952218219168a450989285aa185a94858904a055291921226616049155019218429a6a850688180a85a604994549484998654045a6098022658025024044996196182695a59a0a21a292962a9514884558162649922a1115aa2a006a16028a46826425165489862a2086998222164a44911596506aa82485085298048214a992825998881955425888695846a858561422194a96421191651256219a1056200906245689a016a220a465619a4a219a2421505a465091588401a459960a98884490a2209246262655091028aa640525a95259256212180198442509a56022a45a80961aa5a502519062519164424601221409852994290a59466614851080955402419882a1a86549481558902a989805648611a8a15460060699559269a4554426a48818a2545026066641a614299829240548991591465a2554841912145a998a19856681296996846409941a04009a95026494515459891825192a89916652aa5682a610904aa6122a40a48096618a62516969a155189621aa8262a488a4220269800991919842448a96a4925486244212108a68a1958081622464aa51151616295966884905158060950122a6a19aa40401124220009480952a0a6498506a5281629944026199555428964689a5a92110154292126a06026a926062669824602055488525429691026524a199691812465518065880185962012a825aa4a0694058246a8690850a1885a229859a14aa504600020114540a95818525468a28250681109a6a480192010a29a554696a5148049a51661a052065a45016062189114168a294451066a09180246924556685066a0826256915205011860441aa8262a64000a410a16262965449616a500851a54954846092056865440a15042242152051900a0084a0128a54a514550259944884949a6289066aa9559a0a462911051451904652829120686459a25458840588854422a49a4a1a964086148498904a250064621566a20aaa99a694222591546602691a8a960186a146a40586a0a6aa4880611442a155424469616016682a2104a8a16494869864a09a2129a9480a90a206a111141410816240061a6891a6a186162849a0a66148544100064262525a596a94a55401262954a662a9858992810a9a240218a851196a26258226a44996a804aaa61506a548a9805151466555119529a999600826062025a5188880a9910924888a06494a959645215912a6008a62aa586a9156099586021588659608040521959849519a25165505915929a0829920608850a156828a420061a9190a940918a894652a10815018a4806528909698695508561262182a22165894266492a255582514415991910a9684922aa41a194a0aa480a10a6290568a6a254265510919158a180011945565566408899a602685401194a88601559902555226a8a21658480418291445019082821285918624858a8115099262555a949a104180662899011a01924620a16a122004222656a06069509a6a40062849926980159a4289241a40a040425840649428505154188558a90194954012868819aa8086099890208a10a248859a6996455112551658a155080459a5095052aa06504868201245420808a04221a820a21151a9821922598295aaa02424495081555a2801184405154921860545641280629255619064528215486461192154260a64019448659691865a0501484062516808450480600996145a64584501125501a42846085281488591a0014a221418090a020029a5816240156a8659411018952a190982195062a6981008561595626a14886045550601962688096a926020882821066652490556962189014a14294126a566010296819042122915516082620491511a01946149184220928521812965105520054661aa204a2681a954505054a688660218022551809812455108190a5a69514509889902969451450051818164805a001aa6456910896569881a12081041500425a95491909a4a565998189089850a2a92102a5aa51404865265251805aa48648144661a216429982514220841158652a56195a525892940a265155292a69852a49609904111949260881959918999a91a01812292599a22aa5521550168440aa562628800258a92921aa914a6a1a00580995918a2044558851000068859aa85624290554101101190250888084654a14a1856a0a80004a241a612a298099698251241416629840a89148240aa04a005a6a10511a15861864509a008968221a816982aa42149588885a46620a1886108045896198444196811061408960440a519429a89028051810499055a24208900281941a5856649618129a8126a45145a4494a2525aa6858940854999290082492a918812490080188a46518a5682162862a419525841621a4614821108a90925a2a490562a2648666029601a02aa41952482a9586845061288614a899629a18940150a84604246452481284406568aa52884291966196244a4a4195588a446a62aa9210a6552202998a089518449154aa04198a466881a48984aa50a96a26129422a110921a8410626086550244a6aa118121a00020160120486916a50aa82055160988115a590450688915529198594a11a82990960610400a9a6129a6158199aa56019a6518221a44a22aa4516aa64896245a14889aa609452265a92190928a45456482824820aa8a249a2404aa690a904906162a84a206224084441825806485a5651804284a11a044202965aa0150a214aa869949991268a48904
theorem top:digit 4 q 24566=1:=by decide +kernel
def a3K:Bool:=aj 49131 (W 49132 s*W 24567 q) (W 24566 u)
def a3L:Bool:=aj 49132 (W 24566 a*W 24567 q+W 24566 b*W 24566 u) 1
theorem remaining (count:aD 49132 1=s) (h0:a3K=true) (h3:a3L=true):(I fun i j:Fin 24566=>((step^[i.val+j.val] 1%8:ℕ):ZMod 3)).det≠0:=a6G s q u a b count top h0 h3
def a5F:Prop:=
 let an:=fun(w p n:ℕ)=>í w (fun k a=>a||| (a<<<(3*(p<<<k)))) n
 let span:=fun(s:ℕ)=>(1<<<(3*s))-1
 let mask:=fun(i:ℕ)=>let s:=1<<<i;an ((span s)<<<(3*s)) (2*s) (18-(i+1))
 let full:=span 262144
 let ones:=an 1 1 18
 let h9:=(E 17).reverse.map fun i=>
   let a:=mask i;let b:=mask (i+1)
   (full^^^(a^^^b),a&&&(full^^^b),b&&&(full^^^a),1<<<i)
 let h0:=[0,9].map fun i=>(full^^^mask i,mask i,1<<<i)
 let move:=fun i j=>(mask i&&&mask j,(1<<<i)+(1<<<j))
 let h3:=(E 8).map (fun i=>move (i+1) 9)++(E 8).map (fun i=>move (9+i+1) 0)
 let advance:=fun(w:ℕ)=>
   let u:=h9.foldl (fun z (a,b,c,s)=>
     (z&&&a)||| ((z&&&b)<<<(3*s))||| ((z&&&c)>>>(3*s))) w
   let v:=h0.foldl (fun z (a,b,s)=>((z&&&a)<<<(3*s))||| ((z&&&b)>>>(3*s))) u
   h3.foldl (fun z (m,s)=>let q:=z+((z&&&m)>>>(3*s))
            q-3*(((q+ones)&&&(ones<<<2))>>>2)) v
 (I fun i j:Fin 24566=>((advance^[i.val+j.val] 1%8:ℕ):ZMod 3)).det≠0
def check:Nat->Nat->Nat->Bool
| 0,_,s=>s==0
| n+1,w,s=>(w%8%3==s%4)&&check n (step w) (s/4)
theorem checked (n w code:Nat) (h:check n w code=true):aD n w=code:=by
 induction n generalizing w code with
 | zero=>
   simp only[check,beq_iff_eq]at h
   exact h.symm
 | succ n ih=>
   simp only[check,o,beq_iff_eq]at h
   rw[aD,ih (step w) (code/4) h.2,h.1]
   exact Ď code 4
theorem a6e (count:check 49132 1 s=true)
   (h0:a3K=true) (h3:a3L=true):a5F:=remaining (checked _ _ _ count) h0 h3
end aB
open aJ
namespace a3M
theorem sp (n m w:Nat):W (n+m) w=W m (w/4^n)*1048576^n+W n (w%4^n):=by
 induction n generalizing w with
 | zero=>simp[W]
 | succ n ih=>
   rw[ø,W,ih,W,è,À,È,r,Nat.pow_succ,Nat.add_mul,Ğ,ğ]
theorem ag (n m a b:Nat):aj (n+m) a b=(aj n (a%1048576^n) (b%1048576^n)&&
    aj m (a/1048576^n) (b/1048576^n)):=by
 induction n generalizing a b with
 | zero=>simp[aj]
 | succ n ih=>
   rw[ø,aj,ih,aj,è,À,À,È,È,r,r,Bool.and_assoc]
def fs:Nat->Nat->Nat->Nat
| 0,n,w=>W n w
| k+1,n,w=>
 let t:=n/2
 fs k (n-t) (w/4^t)*1048576^t+fs k t (w%4^t)
def fa:Nat->Nat->Nat->Nat->Bool
| 0,n,a,b=>aj n a b
| k+1,n,a,b=>
 let t:=n/2
 (fa k t (a%1048576^t) (b%1048576^t)&&
  fa k (n-t) (a/1048576^t) (b/1048576^t))
theorem a4x (k n w:Nat):fs k n w=W n w:=by
 induction k generalizing n w with
 | zero=>rfl
 | succ k ih=>
   simp only[fs,ih,←sp,ù (đ n 2)]
theorem a4w (k n a b:Nat):fa k n a b=aj n a b:=by
 induction k generalizing n a b with
 | zero=>rfl
 | succ k ih=>
   simp only[fa,ih,←ag,ù (đ n 2)]
end a3M
open aJ a3M
namespace aB
set_option maxRecDepth 180000 in
set_option maxHeartbeats 12000000 in
theorem aF4:fa 10 49131 (fs 10 49132 s*fs 10 24567 q) (fs 10 24566 u)=true:=by decide +kernel
theorem a6x:a3K=true:=by
 have h:=aF4
 simp only[a4w,a4x]at h
 exact h
end aB
open aJ a3M
namespace aB
set_option maxRecDepth 180000 in
set_option maxHeartbeats 12000000 in
theorem aF5:fa 10 49132 (fs 10 24566 a*fs 10 24567 q+fs 10 24566 b*fs 10 24566 u) 1=true:=by decide +kernel
theorem a6y:a3L=true:=by
 have h:=aF5
 simp only[a4w,a4x]at h
 exact h
end aB
namespace aB
def segment:Nat->Nat->Nat->Nat->Bool
| 0,w,_,v=>w==v
| n+1,w,s,v=>(w%8%3==s%4)&&segment n (step w) (s/4) v
theorem join (n m w s v:Nat) (h:segment n w s v=true)
   (g:check m v (s/4^n)=true):check (n+m) w s=true:=by
 induction n generalizing w s with
 | zero=>
   simp only[segment,beq_iff_eq]at h
   simpa[h]using g
 | succ n ih=>
   simp only[segment,o]at h
   rw[ø,check,o]
   refine⟨h.1,ih (step w) (s/4) h.2 ?_⟩
   rw[r,←è]
   exact g
def D (w:Nat):Nat:=í w (fun _ v=>a3x.step v) 16
def b0 (t:Nat):=s>>>(2*t)
theorem a6f (t n:Nat):b0 (t+n)=b0 t/4^n:=by
 unfold b0
 rw[Ĭ,Á,Á,r,Nat.pow_add,Nat.pow_mul 2 2 n]
def Chain (t w:Nat):Prop:=∀n,check n w (b0 t)=true->check (t+n) 1 s=true
theorem glue (t w v:Nat) (h:segment 16 w (b0 t) v=true)
   (g:Chain t w):Chain (t+16) v:=by
 intro n e
 rw[ğ]
 apply g
 rw[a6f]at e
 exact join 16 n _ _ _ h e
def w0:Nat:=1
theorem start:Chain 0 w0:=by intro n h;simpa[b0,w0]using h
def w1:Nat:=eval%D w0
theorem a1:Chain 16 w1:=glue 0 w0 w1 (by decide +kernel) start
def w2:Nat:=eval%D w1
theorem a2:Chain 32 w2:=glue 16 w1 w2 (by decide +kernel) a1
def w3:Nat:=eval%D w2
theorem a3:Chain 48 w3:=glue 32 w2 w3 (by decide +kernel) a2
def w4:Nat:=eval%D w3
theorem a4:Chain 64 w4:=glue 48 w3 w4 (by decide +kernel) a3
def w5:Nat:=eval%D w4
theorem a5:Chain 80 w5:=glue 64 w4 w5 (by decide +kernel) a4
def w6:Nat:=eval%D w5
theorem a6:Chain 96 w6:=glue 80 w5 w6 (by decide +kernel) a5
def w7:Nat:=eval%D w6
theorem a7:Chain 112 w7:=glue 96 w6 w7 (by decide +kernel) a6
def w8:Nat:=eval%D w7
theorem a8:Chain 128 w8:=glue 112 w7 w8 (by decide +kernel) a7
def w9:Nat:=eval%D w8
theorem a9:Chain 144 w9:=glue 128 w8 w9 (by decide +kernel) a8
def a1w:Nat:=eval%D w9
theorem aTE:Chain 160 a1w:=glue 144 w9 a1w (by decide +kernel) a9
def a1x:Nat:=eval%D a1w
theorem aTF:Chain 176 a1x:=glue 160 a1w a1x (by decide +kernel) aTE
def a1y:Nat:=eval%D a1x
theorem aTG:Chain 192 a1y:=glue 176 a1x a1y (by decide +kernel) aTF
def a1z:Nat:=eval%D a1y
theorem aTH:Chain 208 a1z:=glue 192 a1y a1z (by decide +kernel) aTG
def a1A:Nat:=eval%D a1z
theorem aTI:Chain 224 a1A:=glue 208 a1z a1A (by decide +kernel) aTH
def a1B:Nat:=eval%D a1A
theorem aTJ:Chain 240 a1B:=glue 224 a1A a1B (by decide +kernel) aTI
def a1C:Nat:=eval%D a1B
theorem aTK:Chain 256 a1C:=glue 240 a1B a1C (by decide +kernel) aTJ
def a1D:Nat:=eval%D a1C
theorem aTL:Chain 272 a1D:=glue 256 a1C a1D (by decide +kernel) aTK
def a1E:Nat:=eval%D a1D
theorem aTM:Chain 288 a1E:=glue 272 a1D a1E (by decide +kernel) aTL
def a1F:Nat:=eval%D a1E
theorem aTN:Chain 304 a1F:=glue 288 a1E a1F (by decide +kernel) aTM
def a1G:Nat:=eval%D a1F
theorem aTO:Chain 320 a1G:=glue 304 a1F a1G (by decide +kernel) aTN
def a1H:Nat:=eval%D a1G
theorem aTP:Chain 336 a1H:=glue 320 a1G a1H (by decide +kernel) aTO
def a1I:Nat:=eval%D a1H
theorem aTQ:Chain 352 a1I:=glue 336 a1H a1I (by decide +kernel) aTP
def a1J:Nat:=eval%D a1I
theorem aTR:Chain 368 a1J:=glue 352 a1I a1J (by decide +kernel) aTQ
def a1K:Nat:=eval%D a1J
theorem aTS:Chain 384 a1K:=glue 368 a1J a1K (by decide +kernel) aTR
def a1L:Nat:=eval%D a1K
theorem aTT:Chain 400 a1L:=glue 384 a1K a1L (by decide +kernel) aTS
def a1M:Nat:=eval%D a1L
theorem aTU:Chain 416 a1M:=glue 400 a1L a1M (by decide +kernel) aTT
def a1N:Nat:=eval%D a1M
theorem aTV:Chain 432 a1N:=glue 416 a1M a1N (by decide +kernel) aTU
def a1O:Nat:=eval%D a1N
theorem aTW:Chain 448 a1O:=glue 432 a1N a1O (by decide +kernel) aTV
def a1P:Nat:=eval%D a1O
theorem aTX:Chain 464 a1P:=glue 448 a1O a1P (by decide +kernel) aTW
def a1Q:Nat:=eval%D a1P
theorem aTY:Chain 480 a1Q:=glue 464 a1P a1Q (by decide +kernel) aTX
def a1R:Nat:=eval%D a1Q
theorem aTZ:Chain 496 a1R:=glue 480 a1Q a1R (by decide +kernel) aTY
def a1S:Nat:=eval%D a1R
theorem aU0:Chain 512 a1S:=glue 496 a1R a1S (by decide +kernel) aTZ
def a1T:Nat:=eval%D a1S
theorem aU1:Chain 528 a1T:=glue 512 a1S a1T (by decide +kernel) aU0
def a1U:Nat:=eval%D a1T
theorem aU2:Chain 544 a1U:=glue 528 a1T a1U (by decide +kernel) aU1
def a1V:Nat:=eval%D a1U
theorem aU3:Chain 560 a1V:=glue 544 a1U a1V (by decide +kernel) aU2
def a1W:Nat:=eval%D a1V
theorem aU4:Chain 576 a1W:=glue 560 a1V a1W (by decide +kernel) aU3
def a1X:Nat:=eval%D a1W
theorem aU5:Chain 592 a1X:=glue 576 a1W a1X (by decide +kernel) aU4
def a1Y:Nat:=eval%D a1X
theorem aU6:Chain 608 a1Y:=glue 592 a1X a1Y (by decide +kernel) aU5
def a1Z:Nat:=eval%D a1Y
theorem aU7:Chain 624 a1Z:=glue 608 a1Y a1Z (by decide +kernel) aU6
def a2a:Nat:=eval%D a1Z
theorem aU8:Chain 640 a2a:=glue 624 a1Z a2a (by decide +kernel) aU7
def a2b:Nat:=eval%D a2a
theorem aU9:Chain 656 a2b:=glue 640 a2a a2b (by decide +kernel) aU8
def a2c:Nat:=eval%D a2b
theorem aUa:Chain 672 a2c:=glue 656 a2b a2c (by decide +kernel) aU9
def a2d:Nat:=eval%D a2c
theorem aUb:Chain 688 a2d:=glue 672 a2c a2d (by decide +kernel) aUa
def a2e:Nat:=eval%D a2d
theorem aUc:Chain 704 a2e:=glue 688 a2d a2e (by decide +kernel) aUb
def a2f:Nat:=eval%D a2e
theorem aUd:Chain 720 a2f:=glue 704 a2e a2f (by decide +kernel) aUc
def a2g:Nat:=eval%D a2f
theorem aUe:Chain 736 a2g:=glue 720 a2f a2g (by decide +kernel) aUd
def a2h:Nat:=eval%D a2g
theorem aUf:Chain 752 a2h:=glue 736 a2g a2h (by decide +kernel) aUe
def a2i:Nat:=eval%D a2h
theorem aUg:Chain 768 a2i:=glue 752 a2h a2i (by decide +kernel) aUf
def a2j:Nat:=eval%D a2i
theorem aUh:Chain 784 a2j:=glue 768 a2i a2j (by decide +kernel) aUg
def a2k:Nat:=eval%D a2j
theorem aUi:Chain 800 a2k:=glue 784 a2j a2k (by decide +kernel) aUh
def a2l:Nat:=eval%D a2k
theorem aUj:Chain 816 a2l:=glue 800 a2k a2l (by decide +kernel) aUi
def a2m:Nat:=eval%D a2l
theorem aUk:Chain 832 a2m:=glue 816 a2l a2m (by decide +kernel) aUj
def a2n:Nat:=eval%D a2m
theorem aUl:Chain 848 a2n:=glue 832 a2m a2n (by decide +kernel) aUk
def a2o:Nat:=eval%D a2n
theorem aUm:Chain 864 a2o:=glue 848 a2n a2o (by decide +kernel) aUl
def a2p:Nat:=eval%D a2o
theorem aUn:Chain 880 a2p:=glue 864 a2o a2p (by decide +kernel) aUm
def a2q:Nat:=eval%D a2p
theorem aUo:Chain 896 a2q:=glue 880 a2p a2q (by decide +kernel) aUn
def a2r:Nat:=eval%D a2q
theorem aUp:Chain 912 a2r:=glue 896 a2q a2r (by decide +kernel) aUo
def a2s:Nat:=eval%D a2r
theorem aUq:Chain 928 a2s:=glue 912 a2r a2s (by decide +kernel) aUp
def a2t:Nat:=eval%D a2s
theorem aUr:Chain 944 a2t:=glue 928 a2s a2t (by decide +kernel) aUq
def a2u:Nat:=eval%D a2t
theorem aUs:Chain 960 a2u:=glue 944 a2t a2u (by decide +kernel) aUr
def a2v:Nat:=eval%D a2u
theorem aUt:Chain 976 a2v:=glue 960 a2u a2v (by decide +kernel) aUs
def a2w:Nat:=eval%D a2v
theorem aUu:Chain 992 a2w:=glue 976 a2v a2w (by decide +kernel) aUt
def a2x:Nat:=eval%D a2w
theorem aUv:Chain 1008 a2x:=glue 992 a2w a2x (by decide +kernel) aUu
def a2y:Nat:=eval%D a2x
theorem aUw:Chain 1024 a2y:=glue 1008 a2x a2y (by decide +kernel) aUv
def a2z:Nat:=eval%D a2y
theorem aUx:Chain 1040 a2z:=glue 1024 a2y a2z (by decide +kernel) aUw
def a2A:Nat:=eval%D a2z
theorem aUy:Chain 1056 a2A:=glue 1040 a2z a2A (by decide +kernel) aUx
def a2B:Nat:=eval%D a2A
theorem aUz:Chain 1072 a2B:=glue 1056 a2A a2B (by decide +kernel) aUy
def a2C:Nat:=eval%D a2B
theorem aUA:Chain 1088 a2C:=glue 1072 a2B a2C (by decide +kernel) aUz
def a2D:Nat:=eval%D a2C
theorem aUB:Chain 1104 a2D:=glue 1088 a2C a2D (by decide +kernel) aUA
def a2E:Nat:=eval%D a2D
theorem aUC:Chain 1120 a2E:=glue 1104 a2D a2E (by decide +kernel) aUB
def a2F:Nat:=eval%D a2E
theorem aUD:Chain 1136 a2F:=glue 1120 a2E a2F (by decide +kernel) aUC
def a2G:Nat:=eval%D a2F
theorem aUE:Chain 1152 a2G:=glue 1136 a2F a2G (by decide +kernel) aUD
def a2H:Nat:=eval%D a2G
theorem aUF:Chain 1168 a2H:=glue 1152 a2G a2H (by decide +kernel) aUE
def a2I:Nat:=eval%D a2H
theorem aUG:Chain 1184 a2I:=glue 1168 a2H a2I (by decide +kernel) aUF
def a2J:Nat:=eval%D a2I
theorem aUH:Chain 1200 a2J:=glue 1184 a2I a2J (by decide +kernel) aUG
def a2K:Nat:=eval%D a2J
theorem aUI:Chain 1216 a2K:=glue 1200 a2J a2K (by decide +kernel) aUH
def a2L:Nat:=eval%D a2K
theorem aUJ:Chain 1232 a2L:=glue 1216 a2K a2L (by decide +kernel) aUI
def a2M:Nat:=eval%D a2L
theorem aUK:Chain 1248 a2M:=glue 1232 a2L a2M (by decide +kernel) aUJ
def a2N:Nat:=eval%D a2M
theorem aUL:Chain 1264 a2N:=glue 1248 a2M a2N (by decide +kernel) aUK
def a2O:Nat:=eval%D a2N
theorem aUM:Chain 1280 a2O:=glue 1264 a2N a2O (by decide +kernel) aUL
def a2P:Nat:=eval%D a2O
theorem aUN:Chain 1296 a2P:=glue 1280 a2O a2P (by decide +kernel) aUM
def a2Q:Nat:=eval%D a2P
theorem aUO:Chain 1312 a2Q:=glue 1296 a2P a2Q (by decide +kernel) aUN
def a2R:Nat:=eval%D a2Q
theorem aUP:Chain 1328 a2R:=glue 1312 a2Q a2R (by decide +kernel) aUO
def a2S:Nat:=eval%D a2R
theorem aUQ:Chain 1344 a2S:=glue 1328 a2R a2S (by decide +kernel) aUP
def a2T:Nat:=eval%D a2S
theorem aUR:Chain 1360 a2T:=glue 1344 a2S a2T (by decide +kernel) aUQ
def a2U:Nat:=eval%D a2T
theorem aUS:Chain 1376 a2U:=glue 1360 a2T a2U (by decide +kernel) aUR
def a2V:Nat:=eval%D a2U
theorem aUT:Chain 1392 a2V:=glue 1376 a2U a2V (by decide +kernel) aUS
def a2W:Nat:=eval%D a2V
theorem aUU:Chain 1408 a2W:=glue 1392 a2V a2W (by decide +kernel) aUT
def a2X:Nat:=eval%D a2W
theorem aUV:Chain 1424 a2X:=glue 1408 a2W a2X (by decide +kernel) aUU
def a2Y:Nat:=eval%D a2X
theorem aUW:Chain 1440 a2Y:=glue 1424 a2X a2Y (by decide +kernel) aUV
def a2Z:Nat:=eval%D a2Y
theorem aUX:Chain 1456 a2Z:=glue 1440 a2Y a2Z (by decide +kernel) aUW
def a3a:Nat:=eval%D a2Z
theorem aUY:Chain 1472 a3a:=glue 1456 a2Z a3a (by decide +kernel) aUX
def a3b:Nat:=eval%D a3a
theorem aUZ:Chain 1488 a3b:=glue 1472 a3a a3b (by decide +kernel) aUY
def a3c:Nat:=eval%D a3b
theorem aV0:Chain 1504 a3c:=glue 1488 a3b a3c (by decide +kernel) aUZ
def a3d:Nat:=eval%D a3c
theorem aV1:Chain 1520 a3d:=glue 1504 a3c a3d (by decide +kernel) aV0
def a3e:Nat:=eval%D a3d
theorem aV2:Chain 1536 a3e:=glue 1520 a3d a3e (by decide +kernel) aV1
def a3f:Nat:=eval%D a3e
theorem aV3:Chain 1552 a3f:=glue 1536 a3e a3f (by decide +kernel) aV2
def a3g:Nat:=eval%D a3f
theorem aV4:Chain 1568 a3g:=glue 1552 a3f a3g (by decide +kernel) aV3
def a3h:Nat:=eval%D a3g
theorem aV5:Chain 1584 a3h:=glue 1568 a3g a3h (by decide +kernel) aV4
def Mv:Nat:=eval%D a3h
theorem aF6:Chain 1600 Mv:=glue 1584 a3h Mv (by decide +kernel) aV5
def Mw:Nat:=eval%D Mv
theorem aF7:Chain 1616 Mw:=glue 1600 Mv Mw (by decide +kernel) aF6
def Mx:Nat:=eval%D Mw
theorem aF8:Chain 1632 Mx:=glue 1616 Mw Mx (by decide +kernel) aF7
def My:Nat:=eval%D Mx
theorem aF9:Chain 1648 My:=glue 1632 Mx My (by decide +kernel) aF8
def Mz:Nat:=eval%D My
theorem aFa:Chain 1664 Mz:=glue 1648 My Mz (by decide +kernel) aF9
def MA:Nat:=eval%D Mz
theorem aFb:Chain 1680 MA:=glue 1664 Mz MA (by decide +kernel) aFa
def MB:Nat:=eval%D MA
theorem aFc:Chain 1696 MB:=glue 1680 MA MB (by decide +kernel) aFb
def MC:Nat:=eval%D MB
theorem aFd:Chain 1712 MC:=glue 1696 MB MC (by decide +kernel) aFc
def MD:Nat:=eval%D MC
theorem aFe:Chain 1728 MD:=glue 1712 MC MD (by decide +kernel) aFd
def ME:Nat:=eval%D MD
theorem aFf:Chain 1744 ME:=glue 1728 MD ME (by decide +kernel) aFe
def MF:Nat:=eval%D ME
theorem aFg:Chain 1760 MF:=glue 1744 ME MF (by decide +kernel) aFf
def MG:Nat:=eval%D MF
theorem aFh:Chain 1776 MG:=glue 1760 MF MG (by decide +kernel) aFg
def MH:Nat:=eval%D MG
theorem aFi:Chain 1792 MH:=glue 1776 MG MH (by decide +kernel) aFh
def MI:Nat:=eval%D MH
theorem aFj:Chain 1808 MI:=glue 1792 MH MI (by decide +kernel) aFi
def MJ:Nat:=eval%D MI
theorem aFk:Chain 1824 MJ:=glue 1808 MI MJ (by decide +kernel) aFj
def MK:Nat:=eval%D MJ
theorem aFl:Chain 1840 MK:=glue 1824 MJ MK (by decide +kernel) aFk
def ML:Nat:=eval%D MK
theorem aFm:Chain 1856 ML:=glue 1840 MK ML (by decide +kernel) aFl
def MM:Nat:=eval%D ML
theorem aFn:Chain 1872 MM:=glue 1856 ML MM (by decide +kernel) aFm
def MN:Nat:=eval%D MM
theorem aFo:Chain 1888 MN:=glue 1872 MM MN (by decide +kernel) aFn
def MO:Nat:=eval%D MN
theorem aFp:Chain 1904 MO:=glue 1888 MN MO (by decide +kernel) aFo
def MP:Nat:=eval%D MO
theorem aFq:Chain 1920 MP:=glue 1904 MO MP (by decide +kernel) aFp
def MQ:Nat:=eval%D MP
theorem aFr:Chain 1936 MQ:=glue 1920 MP MQ (by decide +kernel) aFq
def MR:Nat:=eval%D MQ
theorem aFs:Chain 1952 MR:=glue 1936 MQ MR (by decide +kernel) aFr
def MS:Nat:=eval%D MR
theorem aFt:Chain 1968 MS:=glue 1952 MR MS (by decide +kernel) aFs
def MT:Nat:=eval%D MS
theorem aFu:Chain 1984 MT:=glue 1968 MS MT (by decide +kernel) aFt
def MU:Nat:=eval%D MT
theorem aFv:Chain 2000 MU:=glue 1984 MT MU (by decide +kernel) aFu
def MV:Nat:=eval%D MU
theorem aFw:Chain 2016 MV:=glue 2000 MU MV (by decide +kernel) aFv
def MW:Nat:=eval%D MV
theorem aFx:Chain 2032 MW:=glue 2016 MV MW (by decide +kernel) aFw
def MX:Nat:=eval%D MW
theorem aFy:Chain 2048 MX:=glue 2032 MW MX (by decide +kernel) aFx
def MY:Nat:=eval%D MX
theorem aFz:Chain 2064 MY:=glue 2048 MX MY (by decide +kernel) aFy
def MZ:Nat:=eval%D MY
theorem aFA:Chain 2080 MZ:=glue 2064 MY MZ (by decide +kernel) aFz
def N0:Nat:=eval%D MZ
theorem aFB:Chain 2096 N0:=glue 2080 MZ N0 (by decide +kernel) aFA
def N1:Nat:=eval%D N0
theorem aFC:Chain 2112 N1:=glue 2096 N0 N1 (by decide +kernel) aFB
def N2:Nat:=eval%D N1
theorem aFD:Chain 2128 N2:=glue 2112 N1 N2 (by decide +kernel) aFC
def N3:Nat:=eval%D N2
theorem aFE:Chain 2144 N3:=glue 2128 N2 N3 (by decide +kernel) aFD
def N4:Nat:=eval%D N3
theorem aFF:Chain 2160 N4:=glue 2144 N3 N4 (by decide +kernel) aFE
def N5:Nat:=eval%D N4
theorem aFG:Chain 2176 N5:=glue 2160 N4 N5 (by decide +kernel) aFF
def N6:Nat:=eval%D N5
theorem aFH:Chain 2192 N6:=glue 2176 N5 N6 (by decide +kernel) aFG
def N7:Nat:=eval%D N6
theorem aFI:Chain 2208 N7:=glue 2192 N6 N7 (by decide +kernel) aFH
def N8:Nat:=eval%D N7
theorem aFJ:Chain 2224 N8:=glue 2208 N7 N8 (by decide +kernel) aFI
def N9:Nat:=eval%D N8
theorem aFK:Chain 2240 N9:=glue 2224 N8 N9 (by decide +kernel) aFJ
def Na:Nat:=eval%D N9
theorem aFL:Chain 2256 Na:=glue 2240 N9 Na (by decide +kernel) aFK
def Nb:Nat:=eval%D Na
theorem aFM:Chain 2272 Nb:=glue 2256 Na Nb (by decide +kernel) aFL
def Nc:Nat:=eval%D Nb
theorem aFN:Chain 2288 Nc:=glue 2272 Nb Nc (by decide +kernel) aFM
def Nd:Nat:=eval%D Nc
theorem aFO:Chain 2304 Nd:=glue 2288 Nc Nd (by decide +kernel) aFN
def Nf:Nat:=eval%D Nd
theorem aFP:Chain 2320 Nf:=glue 2304 Nd Nf (by decide +kernel) aFO
def Ng:Nat:=eval%D Nf
theorem aFQ:Chain 2336 Ng:=glue 2320 Nf Ng (by decide +kernel) aFP
def Nh:Nat:=eval%D Ng
theorem aFR:Chain 2352 Nh:=glue 2336 Ng Nh (by decide +kernel) aFQ
def Ni:Nat:=eval%D Nh
theorem aFS:Chain 2368 Ni:=glue 2352 Nh Ni (by decide +kernel) aFR
def Nj:Nat:=eval%D Ni
theorem aFT:Chain 2384 Nj:=glue 2368 Ni Nj (by decide +kernel) aFS
def Nk:Nat:=eval%D Nj
theorem aFU:Chain 2400 Nk:=glue 2384 Nj Nk (by decide +kernel) aFT
def Nl:Nat:=eval%D Nk
theorem aFV:Chain 2416 Nl:=glue 2400 Nk Nl (by decide +kernel) aFU
def Nm:Nat:=eval%D Nl
theorem aFW:Chain 2432 Nm:=glue 2416 Nl Nm (by decide +kernel) aFV
def Nn:Nat:=eval%D Nm
theorem aFX:Chain 2448 Nn:=glue 2432 Nm Nn (by decide +kernel) aFW
def No:Nat:=eval%D Nn
theorem aFY:Chain 2464 No:=glue 2448 Nn No (by decide +kernel) aFX
def Np:Nat:=eval%D No
theorem aFZ:Chain 2480 Np:=glue 2464 No Np (by decide +kernel) aFY
def Nq:Nat:=eval%D Np
theorem aG0:Chain 2496 Nq:=glue 2480 Np Nq (by decide +kernel) aFZ
def Nr:Nat:=eval%D Nq
theorem aG1:Chain 2512 Nr:=glue 2496 Nq Nr (by decide +kernel) aG0
def Ns:Nat:=eval%D Nr
theorem aG2:Chain 2528 Ns:=glue 2512 Nr Ns (by decide +kernel) aG1
def Nt:Nat:=eval%D Ns
theorem aG3:Chain 2544 Nt:=glue 2528 Ns Nt (by decide +kernel) aG2
def Nu:Nat:=eval%D Nt
theorem aG4:Chain 2560 Nu:=glue 2544 Nt Nu (by decide +kernel) aG3
def Nv:Nat:=eval%D Nu
theorem aG5:Chain 2576 Nv:=glue 2560 Nu Nv (by decide +kernel) aG4
def Nw:Nat:=eval%D Nv
theorem aG6:Chain 2592 Nw:=glue 2576 Nv Nw (by decide +kernel) aG5
def Nx:Nat:=eval%D Nw
theorem aG7:Chain 2608 Nx:=glue 2592 Nw Nx (by decide +kernel) aG6
def Ny:Nat:=eval%D Nx
theorem aG8:Chain 2624 Ny:=glue 2608 Nx Ny (by decide +kernel) aG7
def Nz:Nat:=eval%D Ny
theorem aG9:Chain 2640 Nz:=glue 2624 Ny Nz (by decide +kernel) aG8
def NA:Nat:=eval%D Nz
theorem aGa:Chain 2656 NA:=glue 2640 Nz NA (by decide +kernel) aG9
def NB:Nat:=eval%D NA
theorem aGb:Chain 2672 NB:=glue 2656 NA NB (by decide +kernel) aGa
def NC:Nat:=eval%D NB
theorem aGc:Chain 2688 NC:=glue 2672 NB NC (by decide +kernel) aGb
def ND:Nat:=eval%D NC
theorem aGd:Chain 2704 ND:=glue 2688 NC ND (by decide +kernel) aGc
def NH:Nat:=eval%D ND
theorem aGe:Chain 2720 NH:=glue 2704 ND NH (by decide +kernel) aGd
def NI:Nat:=eval%D NH
theorem aGf:Chain 2736 NI:=glue 2720 NH NI (by decide +kernel) aGe
def NJ:Nat:=eval%D NI
theorem aGg:Chain 2752 NJ:=glue 2736 NI NJ (by decide +kernel) aGf
def NK:Nat:=eval%D NJ
theorem aGh:Chain 2768 NK:=glue 2752 NJ NK (by decide +kernel) aGg
def NL:Nat:=eval%D NK
theorem aGi:Chain 2784 NL:=glue 2768 NK NL (by decide +kernel) aGh
def NM:Nat:=eval%D NL
theorem aGj:Chain 2800 NM:=glue 2784 NL NM (by decide +kernel) aGi
def NN:Nat:=eval%D NM
theorem aGk:Chain 2816 NN:=glue 2800 NM NN (by decide +kernel) aGj
def NO:Nat:=eval%D NN
theorem aGl:Chain 2832 NO:=glue 2816 NN NO (by decide +kernel) aGk
def NQ:Nat:=eval%D NO
theorem aGm:Chain 2848 NQ:=glue 2832 NO NQ (by decide +kernel) aGl
def NR:Nat:=eval%D NQ
theorem aGn:Chain 2864 NR:=glue 2848 NQ NR (by decide +kernel) aGm
def NS:Nat:=eval%D NR
theorem aGo:Chain 2880 NS:=glue 2864 NR NS (by decide +kernel) aGn
def NU:Nat:=eval%D NS
theorem aGp:Chain 2896 NU:=glue 2880 NS NU (by decide +kernel) aGo
def NV:Nat:=eval%D NU
theorem aGq:Chain 2912 NV:=glue 2896 NU NV (by decide +kernel) aGp
def NW:Nat:=eval%D NV
theorem aGr:Chain 2928 NW:=glue 2912 NV NW (by decide +kernel) aGq
def NX:Nat:=eval%D NW
theorem aGs:Chain 2944 NX:=glue 2928 NW NX (by decide +kernel) aGr
def NY:Nat:=eval%D NX
theorem aGt:Chain 2960 NY:=glue 2944 NX NY (by decide +kernel) aGs
def NZ:Nat:=eval%D NY
theorem aGu:Chain 2976 NZ:=glue 2960 NY NZ (by decide +kernel) aGt
def O0:Nat:=eval%D NZ
theorem aGv:Chain 2992 O0:=glue 2976 NZ O0 (by decide +kernel) aGu
def O1:Nat:=eval%D O0
theorem aGw:Chain 3008 O1:=glue 2992 O0 O1 (by decide +kernel) aGv
def O2:Nat:=eval%D O1
theorem aGx:Chain 3024 O2:=glue 3008 O1 O2 (by decide +kernel) aGw
def O3:Nat:=eval%D O2
theorem aGy:Chain 3040 O3:=glue 3024 O2 O3 (by decide +kernel) aGx
def O4:Nat:=eval%D O3
theorem aGz:Chain 3056 O4:=glue 3040 O3 O4 (by decide +kernel) aGy
def O5:Nat:=eval%D O4
theorem aGA:Chain 3072 O5:=glue 3056 O4 O5 (by decide +kernel) aGz
def O6:Nat:=eval%D O5
theorem aGB:Chain 3088 O6:=glue 3072 O5 O6 (by decide +kernel) aGA
def O7:Nat:=eval%D O6
theorem aGC:Chain 3104 O7:=glue 3088 O6 O7 (by decide +kernel) aGB
def O8:Nat:=eval%D O7
theorem aGD:Chain 3120 O8:=glue 3104 O7 O8 (by decide +kernel) aGC
def O9:Nat:=eval%D O8
theorem aGE:Chain 3136 O9:=glue 3120 O8 O9 (by decide +kernel) aGD
def Oa:Nat:=eval%D O9
theorem aGF:Chain 3152 Oa:=glue 3136 O9 Oa (by decide +kernel) aGE
def Ob:Nat:=eval%D Oa
theorem aGG:Chain 3168 Ob:=glue 3152 Oa Ob (by decide +kernel) aGF
def Oc:Nat:=eval%D Ob
theorem aGH:Chain 3184 Oc:=glue 3168 Ob Oc (by decide +kernel) aGG
def Od:Nat:=eval%D Oc
theorem aGI:Chain 3200 Od:=glue 3184 Oc Od (by decide +kernel) aGH
def Oe:Nat:=eval%D Od
theorem aGJ:Chain 3216 Oe:=glue 3200 Od Oe (by decide +kernel) aGI
def Of:Nat:=eval%D Oe
theorem aGK:Chain 3232 Of:=glue 3216 Oe Of (by decide +kernel) aGJ
def Og:Nat:=eval%D Of
theorem aGL:Chain 3248 Og:=glue 3232 Of Og (by decide +kernel) aGK
def Oh:Nat:=eval%D Og
theorem aGM:Chain 3264 Oh:=glue 3248 Og Oh (by decide +kernel) aGL
def Oi:Nat:=eval%D Oh
theorem aGN:Chain 3280 Oi:=glue 3264 Oh Oi (by decide +kernel) aGM
def Oj:Nat:=eval%D Oi
theorem aGO:Chain 3296 Oj:=glue 3280 Oi Oj (by decide +kernel) aGN
def Ol:Nat:=eval%D Oj
theorem aGP:Chain 3312 Ol:=glue 3296 Oj Ol (by decide +kernel) aGO
def Om:Nat:=eval%D Ol
theorem aGQ:Chain 3328 Om:=glue 3312 Ol Om (by decide +kernel) aGP
def On:Nat:=eval%D Om
theorem aGR:Chain 3344 On:=glue 3328 Om On (by decide +kernel) aGQ
def Oo:Nat:=eval%D On
theorem aGS:Chain 3360 Oo:=glue 3344 On Oo (by decide +kernel) aGR
def Oq:Nat:=eval%D Oo
theorem aGT:Chain 3376 Oq:=glue 3360 Oo Oq (by decide +kernel) aGS
def Os:Nat:=eval%D Oq
theorem aGU:Chain 3392 Os:=glue 3376 Oq Os (by decide +kernel) aGT
def Ot:Nat:=eval%D Os
theorem aGV:Chain 3408 Ot:=glue 3392 Os Ot (by decide +kernel) aGU
def Ou:Nat:=eval%D Ot
theorem aGW:Chain 3424 Ou:=glue 3408 Ot Ou (by decide +kernel) aGV
def Ov:Nat:=eval%D Ou
theorem aGX:Chain 3440 Ov:=glue 3424 Ou Ov (by decide +kernel) aGW
def Ow:Nat:=eval%D Ov
theorem aGY:Chain 3456 Ow:=glue 3440 Ov Ow (by decide +kernel) aGX
def Ox:Nat:=eval%D Ow
theorem aGZ:Chain 3472 Ox:=glue 3456 Ow Ox (by decide +kernel) aGY
def Oy:Nat:=eval%D Ox
theorem aH0:Chain 3488 Oy:=glue 3472 Ox Oy (by decide +kernel) aGZ
def Oz:Nat:=eval%D Oy
theorem aH1:Chain 3504 Oz:=glue 3488 Oy Oz (by decide +kernel) aH0
def OA:Nat:=eval%D Oz
theorem aH2:Chain 3520 OA:=glue 3504 Oz OA (by decide +kernel) aH1
def OB:Nat:=eval%D OA
theorem aH3:Chain 3536 OB:=glue 3520 OA OB (by decide +kernel) aH2
def OC:Nat:=eval%D OB
theorem aH4:Chain 3552 OC:=glue 3536 OB OC (by decide +kernel) aH3
def OD:Nat:=eval%D OC
theorem aH5:Chain 3568 OD:=glue 3552 OC OD (by decide +kernel) aH4
def OE:Nat:=eval%D OD
theorem aH6:Chain 3584 OE:=glue 3568 OD OE (by decide +kernel) aH5
def OF:Nat:=eval%D OE
theorem aH7:Chain 3600 OF:=glue 3584 OE OF (by decide +kernel) aH6
def OG:Nat:=eval%D OF
theorem aH8:Chain 3616 OG:=glue 3600 OF OG (by decide +kernel) aH7
def OH:Nat:=eval%D OG
theorem aH9:Chain 3632 OH:=glue 3616 OG OH (by decide +kernel) aH8
def OI:Nat:=eval%D OH
theorem aHa:Chain 3648 OI:=glue 3632 OH OI (by decide +kernel) aH9
def OJ:Nat:=eval%D OI
theorem aHb:Chain 3664 OJ:=glue 3648 OI OJ (by decide +kernel) aHa
def OK:Nat:=eval%D OJ
theorem aHc:Chain 3680 OK:=glue 3664 OJ OK (by decide +kernel) aHb
def OL:Nat:=eval%D OK
theorem aHd:Chain 3696 OL:=glue 3680 OK OL (by decide +kernel) aHc
def OM:Nat:=eval%D OL
theorem aHe:Chain 3712 OM:=glue 3696 OL OM (by decide +kernel) aHd
def ON:Nat:=eval%D OM
theorem aHf:Chain 3728 ON:=glue 3712 OM ON (by decide +kernel) aHe
def OO:Nat:=eval%D ON
theorem aHg:Chain 3744 OO:=glue 3728 ON OO (by decide +kernel) aHf
def OP:Nat:=eval%D OO
theorem aHh:Chain 3760 OP:=glue 3744 OO OP (by decide +kernel) aHg
def OQ:Nat:=eval%D OP
theorem aHi:Chain 3776 OQ:=glue 3760 OP OQ (by decide +kernel) aHh
def OR:Nat:=eval%D OQ
theorem aHj:Chain 3792 OR:=glue 3776 OQ OR (by decide +kernel) aHi
def OS:Nat:=eval%D OR
theorem aHk:Chain 3808 OS:=glue 3792 OR OS (by decide +kernel) aHj
def OT:Nat:=eval%D OS
theorem aHl:Chain 3824 OT:=glue 3808 OS OT (by decide +kernel) aHk
def OU:Nat:=eval%D OT
theorem aHm:Chain 3840 OU:=glue 3824 OT OU (by decide +kernel) aHl
def OV:Nat:=eval%D OU
theorem aHn:Chain 3856 OV:=glue 3840 OU OV (by decide +kernel) aHm
def OW:Nat:=eval%D OV
theorem aHo:Chain 3872 OW:=glue 3856 OV OW (by decide +kernel) aHn
def OX:Nat:=eval%D OW
theorem aHp:Chain 3888 OX:=glue 3872 OW OX (by decide +kernel) aHo
def OY:Nat:=eval%D OX
theorem aHq:Chain 3904 OY:=glue 3888 OX OY (by decide +kernel) aHp
def OZ:Nat:=eval%D OY
theorem aHr:Chain 3920 OZ:=glue 3904 OY OZ (by decide +kernel) aHq
def P1:Nat:=eval%D OZ
theorem aHs:Chain 3936 P1:=glue 3920 OZ P1 (by decide +kernel) aHr
def P2:Nat:=eval%D P1
theorem aHt:Chain 3952 P2:=glue 3936 P1 P2 (by decide +kernel) aHs
def P3:Nat:=eval%D P2
theorem aHu:Chain 3968 P3:=glue 3952 P2 P3 (by decide +kernel) aHt
def P4:Nat:=eval%D P3
theorem aHv:Chain 3984 P4:=glue 3968 P3 P4 (by decide +kernel) aHu
def P5:Nat:=eval%D P4
theorem aHw:Chain 4000 P5:=glue 3984 P4 P5 (by decide +kernel) aHv
def P6:Nat:=eval%D P5
theorem aHx:Chain 4016 P6:=glue 4000 P5 P6 (by decide +kernel) aHw
def P7:Nat:=eval%D P6
theorem aHy:Chain 4032 P7:=glue 4016 P6 P7 (by decide +kernel) aHx
def P8:Nat:=eval%D P7
theorem aHz:Chain 4048 P8:=glue 4032 P7 P8 (by decide +kernel) aHy
def P9:Nat:=eval%D P8
theorem aHA:Chain 4064 P9:=glue 4048 P8 P9 (by decide +kernel) aHz
def Pa:Nat:=eval%D P9
theorem aHB:Chain 4080 Pa:=glue 4064 P9 Pa (by decide +kernel) aHA
def Pb:Nat:=eval%D Pa
theorem aHC:Chain 4096 Pb:=glue 4080 Pa Pb (by decide +kernel) aHB
def Pc:Nat:=eval%D Pb
theorem aHD:Chain 4112 Pc:=glue 4096 Pb Pc (by decide +kernel) aHC
def Pd:Nat:=eval%D Pc
theorem aHE:Chain 4128 Pd:=glue 4112 Pc Pd (by decide +kernel) aHD
def Pe:Nat:=eval%D Pd
theorem aHF:Chain 4144 Pe:=glue 4128 Pd Pe (by decide +kernel) aHE
def Pf:Nat:=eval%D Pe
theorem aHG:Chain 4160 Pf:=glue 4144 Pe Pf (by decide +kernel) aHF
def Pg:Nat:=eval%D Pf
theorem aHH:Chain 4176 Pg:=glue 4160 Pf Pg (by decide +kernel) aHG
def Ph:Nat:=eval%D Pg
theorem aHI:Chain 4192 Ph:=glue 4176 Pg Ph (by decide +kernel) aHH
def Pj:Nat:=eval%D Ph
theorem aHJ:Chain 4208 Pj:=glue 4192 Ph Pj (by decide +kernel) aHI
def Pk:Nat:=eval%D Pj
theorem aHK:Chain 4224 Pk:=glue 4208 Pj Pk (by decide +kernel) aHJ
def Pl:Nat:=eval%D Pk
theorem aHL:Chain 4240 Pl:=glue 4224 Pk Pl (by decide +kernel) aHK
def Pm:Nat:=eval%D Pl
theorem aHM:Chain 4256 Pm:=glue 4240 Pl Pm (by decide +kernel) aHL
def Pn:Nat:=eval%D Pm
theorem aHN:Chain 4272 Pn:=glue 4256 Pm Pn (by decide +kernel) aHM
def Po:Nat:=eval%D Pn
theorem aHO:Chain 4288 Po:=glue 4272 Pn Po (by decide +kernel) aHN
def Pp:Nat:=eval%D Po
theorem aHP:Chain 4304 Pp:=glue 4288 Po Pp (by decide +kernel) aHO
def Pq:Nat:=eval%D Pp
theorem aHQ:Chain 4320 Pq:=glue 4304 Pp Pq (by decide +kernel) aHP
def Pr:Nat:=eval%D Pq
theorem aHR:Chain 4336 Pr:=glue 4320 Pq Pr (by decide +kernel) aHQ
def Ps:Nat:=eval%D Pr
theorem aHS:Chain 4352 Ps:=glue 4336 Pr Ps (by decide +kernel) aHR
def Pt:Nat:=eval%D Ps
theorem aHT:Chain 4368 Pt:=glue 4352 Ps Pt (by decide +kernel) aHS
def Pu:Nat:=eval%D Pt
theorem aHU:Chain 4384 Pu:=glue 4368 Pt Pu (by decide +kernel) aHT
def Pv:Nat:=eval%D Pu
theorem aHV:Chain 4400 Pv:=glue 4384 Pu Pv (by decide +kernel) aHU
def Pw:Nat:=eval%D Pv
theorem aHW:Chain 4416 Pw:=glue 4400 Pv Pw (by decide +kernel) aHV
def Px:Nat:=eval%D Pw
theorem aHX:Chain 4432 Px:=glue 4416 Pw Px (by decide +kernel) aHW
def Py:Nat:=eval%D Px
theorem aHY:Chain 4448 Py:=glue 4432 Px Py (by decide +kernel) aHX
def Pz:Nat:=eval%D Py
theorem aHZ:Chain 4464 Pz:=glue 4448 Py Pz (by decide +kernel) aHY
def PA:Nat:=eval%D Pz
theorem aI0:Chain 4480 PA:=glue 4464 Pz PA (by decide +kernel) aHZ
def PC:Nat:=eval%D PA
theorem aI1:Chain 4496 PC:=glue 4480 PA PC (by decide +kernel) aI0
def PE:Nat:=eval%D PC
theorem aI2:Chain 4512 PE:=glue 4496 PC PE (by decide +kernel) aI1
def PF:Nat:=eval%D PE
theorem aI3:Chain 4528 PF:=glue 4512 PE PF (by decide +kernel) aI2
def PG:Nat:=eval%D PF
theorem aI4:Chain 4544 PG:=glue 4528 PF PG (by decide +kernel) aI3
def PH:Nat:=eval%D PG
theorem aI5:Chain 4560 PH:=glue 4544 PG PH (by decide +kernel) aI4
def PI:Nat:=eval%D PH
theorem aI6:Chain 4576 PI:=glue 4560 PH PI (by decide +kernel) aI5
def PJ:Nat:=eval%D PI
theorem aI7:Chain 4592 PJ:=glue 4576 PI PJ (by decide +kernel) aI6
def PK:Nat:=eval%D PJ
theorem aI8:Chain 4608 PK:=glue 4592 PJ PK (by decide +kernel) aI7
def PL:Nat:=eval%D PK
theorem aI9:Chain 4624 PL:=glue 4608 PK PL (by decide +kernel) aI8
def PM:Nat:=eval%D PL
theorem aIa:Chain 4640 PM:=glue 4624 PL PM (by decide +kernel) aI9
def PN:Nat:=eval%D PM
theorem aIb:Chain 4656 PN:=glue 4640 PM PN (by decide +kernel) aIa
def PO:Nat:=eval%D PN
theorem aIc:Chain 4672 PO:=glue 4656 PN PO (by decide +kernel) aIb
def PP:Nat:=eval%D PO
theorem aId:Chain 4688 PP:=glue 4672 PO PP (by decide +kernel) aIc
def PQ:Nat:=eval%D PP
theorem aIe:Chain 4704 PQ:=glue 4688 PP PQ (by decide +kernel) aId
def PR:Nat:=eval%D PQ
theorem aIf:Chain 4720 PR:=glue 4704 PQ PR (by decide +kernel) aIe
def PS:Nat:=eval%D PR
theorem aIg:Chain 4736 PS:=glue 4720 PR PS (by decide +kernel) aIf
def PU:Nat:=eval%D PS
theorem aIh:Chain 4752 PU:=glue 4736 PS PU (by decide +kernel) aIg
def PV:Nat:=eval%D PU
theorem aIi:Chain 4768 PV:=glue 4752 PU PV (by decide +kernel) aIh
def PW:Nat:=eval%D PV
theorem aIj:Chain 4784 PW:=glue 4768 PV PW (by decide +kernel) aIi
def PX:Nat:=eval%D PW
theorem aIk:Chain 4800 PX:=glue 4784 PW PX (by decide +kernel) aIj
def PY:Nat:=eval%D PX
theorem aIl:Chain 4816 PY:=glue 4800 PX PY (by decide +kernel) aIk
def PZ:Nat:=eval%D PY
theorem aIm:Chain 4832 PZ:=glue 4816 PY PZ (by decide +kernel) aIl
def Q0:Nat:=eval%D PZ
theorem aIn:Chain 4848 Q0:=glue 4832 PZ Q0 (by decide +kernel) aIm
def Q1:Nat:=eval%D Q0
theorem aIo:Chain 4864 Q1:=glue 4848 Q0 Q1 (by decide +kernel) aIn
def Q2:Nat:=eval%D Q1
theorem aIp:Chain 4880 Q2:=glue 4864 Q1 Q2 (by decide +kernel) aIo
def Q3:Nat:=eval%D Q2
theorem aIq:Chain 4896 Q3:=glue 4880 Q2 Q3 (by decide +kernel) aIp
def Q4:Nat:=eval%D Q3
theorem aIr:Chain 4912 Q4:=glue 4896 Q3 Q4 (by decide +kernel) aIq
def Q5:Nat:=eval%D Q4
theorem aIs:Chain 4928 Q5:=glue 4912 Q4 Q5 (by decide +kernel) aIr
def Q6:Nat:=eval%D Q5
theorem aIt:Chain 4944 Q6:=glue 4928 Q5 Q6 (by decide +kernel) aIs
def Q7:Nat:=eval%D Q6
theorem aIu:Chain 4960 Q7:=glue 4944 Q6 Q7 (by decide +kernel) aIt
def Q8:Nat:=eval%D Q7
theorem aIv:Chain 4976 Q8:=glue 4960 Q7 Q8 (by decide +kernel) aIu
def Q9:Nat:=eval%D Q8
theorem aIw:Chain 4992 Q9:=glue 4976 Q8 Q9 (by decide +kernel) aIv
def Qa:Nat:=eval%D Q9
theorem aIx:Chain 5008 Qa:=glue 4992 Q9 Qa (by decide +kernel) aIw
def Qb:Nat:=eval%D Qa
theorem aIy:Chain 5024 Qb:=glue 5008 Qa Qb (by decide +kernel) aIx
def Qc:Nat:=eval%D Qb
theorem aIz:Chain 5040 Qc:=glue 5024 Qb Qc (by decide +kernel) aIy
def Qd:Nat:=eval%D Qc
theorem aIA:Chain 5056 Qd:=glue 5040 Qc Qd (by decide +kernel) aIz
def Qe:Nat:=eval%D Qd
theorem aIB:Chain 5072 Qe:=glue 5056 Qd Qe (by decide +kernel) aIA
def Qf:Nat:=eval%D Qe
theorem aIC:Chain 5088 Qf:=glue 5072 Qe Qf (by decide +kernel) aIB
def Qg:Nat:=eval%D Qf
theorem aID:Chain 5104 Qg:=glue 5088 Qf Qg (by decide +kernel) aIC
def Qi:Nat:=eval%D Qg
theorem aIE:Chain 5120 Qi:=glue 5104 Qg Qi (by decide +kernel) aID
def Qj:Nat:=eval%D Qi
theorem aIF:Chain 5136 Qj:=glue 5120 Qi Qj (by decide +kernel) aIE
def Qk:Nat:=eval%D Qj
theorem aIG:Chain 5152 Qk:=glue 5136 Qj Qk (by decide +kernel) aIF
def Ql:Nat:=eval%D Qk
theorem aIH:Chain 5168 Ql:=glue 5152 Qk Ql (by decide +kernel) aIG
def Qm:Nat:=eval%D Ql
theorem aII:Chain 5184 Qm:=glue 5168 Ql Qm (by decide +kernel) aIH
def Qn:Nat:=eval%D Qm
theorem aIJ:Chain 5200 Qn:=glue 5184 Qm Qn (by decide +kernel) aII
def Qo:Nat:=eval%D Qn
theorem aIK:Chain 5216 Qo:=glue 5200 Qn Qo (by decide +kernel) aIJ
def Qp:Nat:=eval%D Qo
theorem aIL:Chain 5232 Qp:=glue 5216 Qo Qp (by decide +kernel) aIK
def Qq:Nat:=eval%D Qp
theorem aIM:Chain 5248 Qq:=glue 5232 Qp Qq (by decide +kernel) aIL
def Qr:Nat:=eval%D Qq
theorem aIN:Chain 5264 Qr:=glue 5248 Qq Qr (by decide +kernel) aIM
def Qs:Nat:=eval%D Qr
theorem aIO:Chain 5280 Qs:=glue 5264 Qr Qs (by decide +kernel) aIN
def Qt:Nat:=eval%D Qs
theorem aIP:Chain 5296 Qt:=glue 5280 Qs Qt (by decide +kernel) aIO
def Qu:Nat:=eval%D Qt
theorem aIQ:Chain 5312 Qu:=glue 5296 Qt Qu (by decide +kernel) aIP
def Qv:Nat:=eval%D Qu
theorem aIR:Chain 5328 Qv:=glue 5312 Qu Qv (by decide +kernel) aIQ
def Qw:Nat:=eval%D Qv
theorem aIS:Chain 5344 Qw:=glue 5328 Qv Qw (by decide +kernel) aIR
def Qx:Nat:=eval%D Qw
theorem aIT:Chain 5360 Qx:=glue 5344 Qw Qx (by decide +kernel) aIS
def Qy:Nat:=eval%D Qx
theorem aIU:Chain 5376 Qy:=glue 5360 Qx Qy (by decide +kernel) aIT
def Qz:Nat:=eval%D Qy
theorem aIV:Chain 5392 Qz:=glue 5376 Qy Qz (by decide +kernel) aIU
def QA:Nat:=eval%D Qz
theorem aIW:Chain 5408 QA:=glue 5392 Qz QA (by decide +kernel) aIV
def QB:Nat:=eval%D QA
theorem aIX:Chain 5424 QB:=glue 5408 QA QB (by decide +kernel) aIW
def QC:Nat:=eval%D QB
theorem aIY:Chain 5440 QC:=glue 5424 QB QC (by decide +kernel) aIX
def QD:Nat:=eval%D QC
theorem aIZ:Chain 5456 QD:=glue 5440 QC QD (by decide +kernel) aIY
def QE:Nat:=eval%D QD
theorem aJ0:Chain 5472 QE:=glue 5456 QD QE (by decide +kernel) aIZ
def QF:Nat:=eval%D QE
theorem aJ1:Chain 5488 QF:=glue 5472 QE QF (by decide +kernel) aJ0
def QG:Nat:=eval%D QF
theorem aJ2:Chain 5504 QG:=glue 5488 QF QG (by decide +kernel) aJ1
def QH:Nat:=eval%D QG
theorem aJ3:Chain 5520 QH:=glue 5504 QG QH (by decide +kernel) aJ2
def QI:Nat:=eval%D QH
theorem aJ4:Chain 5536 QI:=glue 5520 QH QI (by decide +kernel) aJ3
def QJ:Nat:=eval%D QI
theorem aJ5:Chain 5552 QJ:=glue 5536 QI QJ (by decide +kernel) aJ4
def QK:Nat:=eval%D QJ
theorem aJ6:Chain 5568 QK:=glue 5552 QJ QK (by decide +kernel) aJ5
def QL:Nat:=eval%D QK
theorem aJ7:Chain 5584 QL:=glue 5568 QK QL (by decide +kernel) aJ6
def QM:Nat:=eval%D QL
theorem aJ8:Chain 5600 QM:=glue 5584 QL QM (by decide +kernel) aJ7
def QN:Nat:=eval%D QM
theorem aJ9:Chain 5616 QN:=glue 5600 QM QN (by decide +kernel) aJ8
def QO:Nat:=eval%D QN
theorem aJa:Chain 5632 QO:=glue 5616 QN QO (by decide +kernel) aJ9
def QP:Nat:=eval%D QO
theorem aJb:Chain 5648 QP:=glue 5632 QO QP (by decide +kernel) aJa
def QQ:Nat:=eval%D QP
theorem aJc:Chain 5664 QQ:=glue 5648 QP QQ (by decide +kernel) aJb
def QR:Nat:=eval%D QQ
theorem aJd:Chain 5680 QR:=glue 5664 QQ QR (by decide +kernel) aJc
def QS:Nat:=eval%D QR
theorem aJe:Chain 5696 QS:=glue 5680 QR QS (by decide +kernel) aJd
def QT:Nat:=eval%D QS
theorem aJf:Chain 5712 QT:=glue 5696 QS QT (by decide +kernel) aJe
def QU:Nat:=eval%D QT
theorem aJg:Chain 5728 QU:=glue 5712 QT QU (by decide +kernel) aJf
def QV:Nat:=eval%D QU
theorem aJh:Chain 5744 QV:=glue 5728 QU QV (by decide +kernel) aJg
def QW:Nat:=eval%D QV
theorem aJi:Chain 5760 QW:=glue 5744 QV QW (by decide +kernel) aJh
def QX:Nat:=eval%D QW
theorem aJj:Chain 5776 QX:=glue 5760 QW QX (by decide +kernel) aJi
def QY:Nat:=eval%D QX
theorem aJk:Chain 5792 QY:=glue 5776 QX QY (by decide +kernel) aJj
def QZ:Nat:=eval%D QY
theorem aJl:Chain 5808 QZ:=glue 5792 QY QZ (by decide +kernel) aJk
def R0:Nat:=eval%D QZ
theorem aJm:Chain 5824 R0:=glue 5808 QZ R0 (by decide +kernel) aJl
def R1:Nat:=eval%D R0
theorem aJn:Chain 5840 R1:=glue 5824 R0 R1 (by decide +kernel) aJm
def R2:Nat:=eval%D R1
theorem aJo:Chain 5856 R2:=glue 5840 R1 R2 (by decide +kernel) aJn
def R3:Nat:=eval%D R2
theorem aJp:Chain 5872 R3:=glue 5856 R2 R3 (by decide +kernel) aJo
def R4:Nat:=eval%D R3
theorem aJq:Chain 5888 R4:=glue 5872 R3 R4 (by decide +kernel) aJp
def R5:Nat:=eval%D R4
theorem aJr:Chain 5904 R5:=glue 5888 R4 R5 (by decide +kernel) aJq
def R6:Nat:=eval%D R5
theorem aJs:Chain 5920 R6:=glue 5904 R5 R6 (by decide +kernel) aJr
def R7:Nat:=eval%D R6
theorem aJt:Chain 5936 R7:=glue 5920 R6 R7 (by decide +kernel) aJs
def R8:Nat:=eval%D R7
theorem aJu:Chain 5952 R8:=glue 5936 R7 R8 (by decide +kernel) aJt
def R9:Nat:=eval%D R8
theorem aJv:Chain 5968 R9:=glue 5952 R8 R9 (by decide +kernel) aJu
def Ra:Nat:=eval%D R9
theorem aJw:Chain 5984 Ra:=glue 5968 R9 Ra (by decide +kernel) aJv
def Rb:Nat:=eval%D Ra
theorem aJx:Chain 6000 Rb:=glue 5984 Ra Rb (by decide +kernel) aJw
def Rc:Nat:=eval%D Rb
theorem aJy:Chain 6016 Rc:=glue 6000 Rb Rc (by decide +kernel) aJx
def Rd:Nat:=eval%D Rc
theorem aJz:Chain 6032 Rd:=glue 6016 Rc Rd (by decide +kernel) aJy
def Re:Nat:=eval%D Rd
theorem aJA:Chain 6048 Re:=glue 6032 Rd Re (by decide +kernel) aJz
def Rf:Nat:=eval%D Re
theorem aJB:Chain 6064 Rf:=glue 6048 Re Rf (by decide +kernel) aJA
def Rg:Nat:=eval%D Rf
theorem aJC:Chain 6080 Rg:=glue 6064 Rf Rg (by decide +kernel) aJB
def Rh:Nat:=eval%D Rg
theorem aJD:Chain 6096 Rh:=glue 6080 Rg Rh (by decide +kernel) aJC
def Ri:Nat:=eval%D Rh
theorem aJE:Chain 6112 Ri:=glue 6096 Rh Ri (by decide +kernel) aJD
def Rj:Nat:=eval%D Ri
theorem aJF:Chain 6128 Rj:=glue 6112 Ri Rj (by decide +kernel) aJE
def Rk:Nat:=eval%D Rj
theorem aJG:Chain 6144 Rk:=glue 6128 Rj Rk (by decide +kernel) aJF
def Rl:Nat:=eval%D Rk
theorem aJH:Chain 6160 Rl:=glue 6144 Rk Rl (by decide +kernel) aJG
def Rm:Nat:=eval%D Rl
theorem aJI:Chain 6176 Rm:=glue 6160 Rl Rm (by decide +kernel) aJH
def Rn:Nat:=eval%D Rm
theorem aJJ:Chain 6192 Rn:=glue 6176 Rm Rn (by decide +kernel) aJI
def Ro:Nat:=eval%D Rn
theorem aJK:Chain 6208 Ro:=glue 6192 Rn Ro (by decide +kernel) aJJ
def Rp:Nat:=eval%D Ro
theorem aJL:Chain 6224 Rp:=glue 6208 Ro Rp (by decide +kernel) aJK
def Rq:Nat:=eval%D Rp
theorem aJM:Chain 6240 Rq:=glue 6224 Rp Rq (by decide +kernel) aJL
def Rr:Nat:=eval%D Rq
theorem aJN:Chain 6256 Rr:=glue 6240 Rq Rr (by decide +kernel) aJM
def Rs:Nat:=eval%D Rr
theorem aJO:Chain 6272 Rs:=glue 6256 Rr Rs (by decide +kernel) aJN
def Rt:Nat:=eval%D Rs
theorem aJP:Chain 6288 Rt:=glue 6272 Rs Rt (by decide +kernel) aJO
def Ru:Nat:=eval%D Rt
theorem aJQ:Chain 6304 Ru:=glue 6288 Rt Ru (by decide +kernel) aJP
def Rv:Nat:=eval%D Ru
theorem aJR:Chain 6320 Rv:=glue 6304 Ru Rv (by decide +kernel) aJQ
def Rw:Nat:=eval%D Rv
theorem aJS:Chain 6336 Rw:=glue 6320 Rv Rw (by decide +kernel) aJR
def Rx:Nat:=eval%D Rw
theorem aJT:Chain 6352 Rx:=glue 6336 Rw Rx (by decide +kernel) aJS
def Ry:Nat:=eval%D Rx
theorem aJU:Chain 6368 Ry:=glue 6352 Rx Ry (by decide +kernel) aJT
def Rz:Nat:=eval%D Ry
theorem aJV:Chain 6384 Rz:=glue 6368 Ry Rz (by decide +kernel) aJU
def RA:Nat:=eval%D Rz
theorem aJW:Chain 6400 RA:=glue 6384 Rz RA (by decide +kernel) aJV
def RB:Nat:=eval%D RA
theorem aJX:Chain 6416 RB:=glue 6400 RA RB (by decide +kernel) aJW
def RD:Nat:=eval%D RB
theorem aJY:Chain 6432 RD:=glue 6416 RB RD (by decide +kernel) aJX
def RE:Nat:=eval%D RD
theorem aJZ:Chain 6448 RE:=glue 6432 RD RE (by decide +kernel) aJY
def RF:Nat:=eval%D RE
theorem aK0:Chain 6464 RF:=glue 6448 RE RF (by decide +kernel) aJZ
def RG:Nat:=eval%D RF
theorem aK1:Chain 6480 RG:=glue 6464 RF RG (by decide +kernel) aK0
def RH:Nat:=eval%D RG
theorem aK2:Chain 6496 RH:=glue 6480 RG RH (by decide +kernel) aK1
def RI:Nat:=eval%D RH
theorem aK3:Chain 6512 RI:=glue 6496 RH RI (by decide +kernel) aK2
def RJ:Nat:=eval%D RI
theorem aK4:Chain 6528 RJ:=glue 6512 RI RJ (by decide +kernel) aK3
def RK:Nat:=eval%D RJ
theorem aK5:Chain 6544 RK:=glue 6528 RJ RK (by decide +kernel) aK4
def RL:Nat:=eval%D RK
theorem aK6:Chain 6560 RL:=glue 6544 RK RL (by decide +kernel) aK5
def RM:Nat:=eval%D RL
theorem aK7:Chain 6576 RM:=glue 6560 RL RM (by decide +kernel) aK6
def RN:Nat:=eval%D RM
theorem aK8:Chain 6592 RN:=glue 6576 RM RN (by decide +kernel) aK7
def RO:Nat:=eval%D RN
theorem aK9:Chain 6608 RO:=glue 6592 RN RO (by decide +kernel) aK8
def RP:Nat:=eval%D RO
theorem aKa:Chain 6624 RP:=glue 6608 RO RP (by decide +kernel) aK9
def RQ:Nat:=eval%D RP
theorem aKb:Chain 6640 RQ:=glue 6624 RP RQ (by decide +kernel) aKa
def RR:Nat:=eval%D RQ
theorem aKc:Chain 6656 RR:=glue 6640 RQ RR (by decide +kernel) aKb
def RS:Nat:=eval%D RR
theorem aKd:Chain 6672 RS:=glue 6656 RR RS (by decide +kernel) aKc
def RT:Nat:=eval%D RS
theorem aKe:Chain 6688 RT:=glue 6672 RS RT (by decide +kernel) aKd
def RU:Nat:=eval%D RT
theorem aKf:Chain 6704 RU:=glue 6688 RT RU (by decide +kernel) aKe
def RV:Nat:=eval%D RU
theorem aKg:Chain 6720 RV:=glue 6704 RU RV (by decide +kernel) aKf
def RW:Nat:=eval%D RV
theorem aKh:Chain 6736 RW:=glue 6720 RV RW (by decide +kernel) aKg
def RX:Nat:=eval%D RW
theorem aKi:Chain 6752 RX:=glue 6736 RW RX (by decide +kernel) aKh
def RY:Nat:=eval%D RX
theorem aKj:Chain 6768 RY:=glue 6752 RX RY (by decide +kernel) aKi
def RZ:Nat:=eval%D RY
theorem aKk:Chain 6784 RZ:=glue 6768 RY RZ (by decide +kernel) aKj
def S0:Nat:=eval%D RZ
theorem aKl:Chain 6800 S0:=glue 6784 RZ S0 (by decide +kernel) aKk
def S2:Nat:=eval%D S0
theorem aKm:Chain 6816 S2:=glue 6800 S0 S2 (by decide +kernel) aKl
def S3:Nat:=eval%D S2
theorem aKn:Chain 6832 S3:=glue 6816 S2 S3 (by decide +kernel) aKm
def S4:Nat:=eval%D S3
theorem aKo:Chain 6848 S4:=glue 6832 S3 S4 (by decide +kernel) aKn
def S5:Nat:=eval%D S4
theorem aKp:Chain 6864 S5:=glue 6848 S4 S5 (by decide +kernel) aKo
def S6:Nat:=eval%D S5
theorem aKq:Chain 6880 S6:=glue 6864 S5 S6 (by decide +kernel) aKp
def S7:Nat:=eval%D S6
theorem aKr:Chain 6896 S7:=glue 6880 S6 S7 (by decide +kernel) aKq
def S8:Nat:=eval%D S7
theorem aKs:Chain 6912 S8:=glue 6896 S7 S8 (by decide +kernel) aKr
def S9:Nat:=eval%D S8
theorem aKt:Chain 6928 S9:=glue 6912 S8 S9 (by decide +kernel) aKs
def Sa:Nat:=eval%D S9
theorem aKu:Chain 6944 Sa:=glue 6928 S9 Sa (by decide +kernel) aKt
def Sb:Nat:=eval%D Sa
theorem aKv:Chain 6960 Sb:=glue 6944 Sa Sb (by decide +kernel) aKu
def Sc:Nat:=eval%D Sb
theorem aKw:Chain 6976 Sc:=glue 6960 Sb Sc (by decide +kernel) aKv
def Sd:Nat:=eval%D Sc
theorem aKx:Chain 6992 Sd:=glue 6976 Sc Sd (by decide +kernel) aKw
def Se:Nat:=eval%D Sd
theorem aKy:Chain 7008 Se:=glue 6992 Sd Se (by decide +kernel) aKx
def Sf:Nat:=eval%D Se
theorem aKz:Chain 7024 Sf:=glue 7008 Se Sf (by decide +kernel) aKy
def Sg:Nat:=eval%D Sf
theorem aKA:Chain 7040 Sg:=glue 7024 Sf Sg (by decide +kernel) aKz
def Sh:Nat:=eval%D Sg
theorem aKB:Chain 7056 Sh:=glue 7040 Sg Sh (by decide +kernel) aKA
def Si:Nat:=eval%D Sh
theorem aKC:Chain 7072 Si:=glue 7056 Sh Si (by decide +kernel) aKB
def Sj:Nat:=eval%D Si
theorem aKD:Chain 7088 Sj:=glue 7072 Si Sj (by decide +kernel) aKC
def Sk:Nat:=eval%D Sj
theorem aKE:Chain 7104 Sk:=glue 7088 Sj Sk (by decide +kernel) aKD
def Sl:Nat:=eval%D Sk
theorem aKF:Chain 7120 Sl:=glue 7104 Sk Sl (by decide +kernel) aKE
def Sm:Nat:=eval%D Sl
theorem aKG:Chain 7136 Sm:=glue 7120 Sl Sm (by decide +kernel) aKF
def Sn:Nat:=eval%D Sm
theorem aKH:Chain 7152 Sn:=glue 7136 Sm Sn (by decide +kernel) aKG
def So:Nat:=eval%D Sn
theorem aKI:Chain 7168 So:=glue 7152 Sn So (by decide +kernel) aKH
def Sp:Nat:=eval%D So
theorem aKJ:Chain 7184 Sp:=glue 7168 So Sp (by decide +kernel) aKI
def Sq:Nat:=eval%D Sp
theorem aKK:Chain 7200 Sq:=glue 7184 Sp Sq (by decide +kernel) aKJ
def Sr:Nat:=eval%D Sq
theorem aKL:Chain 7216 Sr:=glue 7200 Sq Sr (by decide +kernel) aKK
def Ss:Nat:=eval%D Sr
theorem aKM:Chain 7232 Ss:=glue 7216 Sr Ss (by decide +kernel) aKL
def St:Nat:=eval%D Ss
theorem aKN:Chain 7248 St:=glue 7232 Ss St (by decide +kernel) aKM
def Su:Nat:=eval%D St
theorem aKO:Chain 7264 Su:=glue 7248 St Su (by decide +kernel) aKN
def Sv:Nat:=eval%D Su
theorem aKP:Chain 7280 Sv:=glue 7264 Su Sv (by decide +kernel) aKO
def Sw:Nat:=eval%D Sv
theorem aKQ:Chain 7296 Sw:=glue 7280 Sv Sw (by decide +kernel) aKP
def Sx:Nat:=eval%D Sw
theorem aKR:Chain 7312 Sx:=glue 7296 Sw Sx (by decide +kernel) aKQ
def Sy:Nat:=eval%D Sx
theorem aKS:Chain 7328 Sy:=glue 7312 Sx Sy (by decide +kernel) aKR
def Sz:Nat:=eval%D Sy
theorem aKT:Chain 7344 Sz:=glue 7328 Sy Sz (by decide +kernel) aKS
def SA:Nat:=eval%D Sz
theorem aKU:Chain 7360 SA:=glue 7344 Sz SA (by decide +kernel) aKT
def SB:Nat:=eval%D SA
theorem aKV:Chain 7376 SB:=glue 7360 SA SB (by decide +kernel) aKU
def SC:Nat:=eval%D SB
theorem aKW:Chain 7392 SC:=glue 7376 SB SC (by decide +kernel) aKV
def SD:Nat:=eval%D SC
theorem aKX:Chain 7408 SD:=glue 7392 SC SD (by decide +kernel) aKW
def SE:Nat:=eval%D SD
theorem aKY:Chain 7424 SE:=glue 7408 SD SE (by decide +kernel) aKX
def SF:Nat:=eval%D SE
theorem aKZ:Chain 7440 SF:=glue 7424 SE SF (by decide +kernel) aKY
def SG:Nat:=eval%D SF
theorem aL0:Chain 7456 SG:=glue 7440 SF SG (by decide +kernel) aKZ
def SH:Nat:=eval%D SG
theorem aL1:Chain 7472 SH:=glue 7456 SG SH (by decide +kernel) aL0
def SI:Nat:=eval%D SH
theorem aL2:Chain 7488 SI:=glue 7472 SH SI (by decide +kernel) aL1
def SJ:Nat:=eval%D SI
theorem aL3:Chain 7504 SJ:=glue 7488 SI SJ (by decide +kernel) aL2
def SK:Nat:=eval%D SJ
theorem aL4:Chain 7520 SK:=glue 7504 SJ SK (by decide +kernel) aL3
def SL:Nat:=eval%D SK
theorem aL5:Chain 7536 SL:=glue 7520 SK SL (by decide +kernel) aL4
def SM:Nat:=eval%D SL
theorem aL6:Chain 7552 SM:=glue 7536 SL SM (by decide +kernel) aL5
def SN:Nat:=eval%D SM
theorem aL7:Chain 7568 SN:=glue 7552 SM SN (by decide +kernel) aL6
def SO:Nat:=eval%D SN
theorem aL8:Chain 7584 SO:=glue 7568 SN SO (by decide +kernel) aL7
def SP:Nat:=eval%D SO
theorem aL9:Chain 7600 SP:=glue 7584 SO SP (by decide +kernel) aL8
def SQ:Nat:=eval%D SP
theorem aLa:Chain 7616 SQ:=glue 7600 SP SQ (by decide +kernel) aL9
def SR:Nat:=eval%D SQ
theorem aLb:Chain 7632 SR:=glue 7616 SQ SR (by decide +kernel) aLa
def SS:Nat:=eval%D SR
theorem aLc:Chain 7648 SS:=glue 7632 SR SS (by decide +kernel) aLb
def SU:Nat:=eval%D SS
theorem aLd:Chain 7664 SU:=glue 7648 SS SU (by decide +kernel) aLc
def SV:Nat:=eval%D SU
theorem aLe:Chain 7680 SV:=glue 7664 SU SV (by decide +kernel) aLd
def SW:Nat:=eval%D SV
theorem aLf:Chain 7696 SW:=glue 7680 SV SW (by decide +kernel) aLe
def SX:Nat:=eval%D SW
theorem aLg:Chain 7712 SX:=glue 7696 SW SX (by decide +kernel) aLf
def SY:Nat:=eval%D SX
theorem aLh:Chain 7728 SY:=glue 7712 SX SY (by decide +kernel) aLg
def SZ:Nat:=eval%D SY
theorem aLi:Chain 7744 SZ:=glue 7728 SY SZ (by decide +kernel) aLh
def T0:Nat:=eval%D SZ
theorem aLj:Chain 7760 T0:=glue 7744 SZ T0 (by decide +kernel) aLi
def T2:Nat:=eval%D T0
theorem aLk:Chain 7776 T2:=glue 7760 T0 T2 (by decide +kernel) aLj
def T3:Nat:=eval%D T2
theorem aLl:Chain 7792 T3:=glue 7776 T2 T3 (by decide +kernel) aLk
def T4:Nat:=eval%D T3
theorem aLm:Chain 7808 T4:=glue 7792 T3 T4 (by decide +kernel) aLl
def T5:Nat:=eval%D T4
theorem aLn:Chain 7824 T5:=glue 7808 T4 T5 (by decide +kernel) aLm
def T6:Nat:=eval%D T5
theorem aLo:Chain 7840 T6:=glue 7824 T5 T6 (by decide +kernel) aLn
def T7:Nat:=eval%D T6
theorem aLp:Chain 7856 T7:=glue 7840 T6 T7 (by decide +kernel) aLo
def T8:Nat:=eval%D T7
theorem aLq:Chain 7872 T8:=glue 7856 T7 T8 (by decide +kernel) aLp
def T9:Nat:=eval%D T8
theorem aLr:Chain 7888 T9:=glue 7872 T8 T9 (by decide +kernel) aLq
def Ta:Nat:=eval%D T9
theorem aLs:Chain 7904 Ta:=glue 7888 T9 Ta (by decide +kernel) aLr
def Tb:Nat:=eval%D Ta
theorem aLt:Chain 7920 Tb:=glue 7904 Ta Tb (by decide +kernel) aLs
def Tc:Nat:=eval%D Tb
theorem aLu:Chain 7936 Tc:=glue 7920 Tb Tc (by decide +kernel) aLt
def Td:Nat:=eval%D Tc
theorem aLv:Chain 7952 Td:=glue 7936 Tc Td (by decide +kernel) aLu
def Te:Nat:=eval%D Td
theorem aLw:Chain 7968 Te:=glue 7952 Td Te (by decide +kernel) aLv
def Tf:Nat:=eval%D Te
theorem aLx:Chain 7984 Tf:=glue 7968 Te Tf (by decide +kernel) aLw
def Tg:Nat:=eval%D Tf
theorem aLy:Chain 8000 Tg:=glue 7984 Tf Tg (by decide +kernel) aLx
def Th:Nat:=eval%D Tg
theorem aLz:Chain 8016 Th:=glue 8000 Tg Th (by decide +kernel) aLy
def Ti:Nat:=eval%D Th
theorem aLA:Chain 8032 Ti:=glue 8016 Th Ti (by decide +kernel) aLz
def Tj:Nat:=eval%D Ti
theorem aLB:Chain 8048 Tj:=glue 8032 Ti Tj (by decide +kernel) aLA
def Tk:Nat:=eval%D Tj
theorem aLC:Chain 8064 Tk:=glue 8048 Tj Tk (by decide +kernel) aLB
def Tl:Nat:=eval%D Tk
theorem aLD:Chain 8080 Tl:=glue 8064 Tk Tl (by decide +kernel) aLC
def Tm:Nat:=eval%D Tl
theorem aLE:Chain 8096 Tm:=glue 8080 Tl Tm (by decide +kernel) aLD
def Tn:Nat:=eval%D Tm
theorem aLF:Chain 8112 Tn:=glue 8096 Tm Tn (by decide +kernel) aLE
def To:Nat:=eval%D Tn
theorem aLG:Chain 8128 To:=glue 8112 Tn To (by decide +kernel) aLF
def Tp:Nat:=eval%D To
theorem aLH:Chain 8144 Tp:=glue 8128 To Tp (by decide +kernel) aLG
def Tq:Nat:=eval%D Tp
theorem aLI:Chain 8160 Tq:=glue 8144 Tp Tq (by decide +kernel) aLH
def Tr:Nat:=eval%D Tq
theorem aLJ:Chain 8176 Tr:=glue 8160 Tq Tr (by decide +kernel) aLI
def Ts:Nat:=eval%D Tr
theorem aLK:Chain 8192 Ts:=glue 8176 Tr Ts (by decide +kernel) aLJ
def Tt:Nat:=eval%D Ts
theorem aLL:Chain 8208 Tt:=glue 8192 Ts Tt (by decide +kernel) aLK
def Tu:Nat:=eval%D Tt
theorem aLM:Chain 8224 Tu:=glue 8208 Tt Tu (by decide +kernel) aLL
def Tv:Nat:=eval%D Tu
theorem aLN:Chain 8240 Tv:=glue 8224 Tu Tv (by decide +kernel) aLM
def Tw:Nat:=eval%D Tv
theorem aLO:Chain 8256 Tw:=glue 8240 Tv Tw (by decide +kernel) aLN
def Tx:Nat:=eval%D Tw
theorem aLP:Chain 8272 Tx:=glue 8256 Tw Tx (by decide +kernel) aLO
def Ty:Nat:=eval%D Tx
theorem aLQ:Chain 8288 Ty:=glue 8272 Tx Ty (by decide +kernel) aLP
def Tz:Nat:=eval%D Ty
theorem aLR:Chain 8304 Tz:=glue 8288 Ty Tz (by decide +kernel) aLQ
def TA:Nat:=eval%D Tz
theorem aLS:Chain 8320 TA:=glue 8304 Tz TA (by decide +kernel) aLR
def TB:Nat:=eval%D TA
theorem aLT:Chain 8336 TB:=glue 8320 TA TB (by decide +kernel) aLS
def TC:Nat:=eval%D TB
theorem aLU:Chain 8352 TC:=glue 8336 TB TC (by decide +kernel) aLT
def TD:Nat:=eval%D TC
theorem aLV:Chain 8368 TD:=glue 8352 TC TD (by decide +kernel) aLU
def TE:Nat:=eval%D TD
theorem aLW:Chain 8384 TE:=glue 8368 TD TE (by decide +kernel) aLV
def TF:Nat:=eval%D TE
theorem aLX:Chain 8400 TF:=glue 8384 TE TF (by decide +kernel) aLW
def TG:Nat:=eval%D TF
theorem aLY:Chain 8416 TG:=glue 8400 TF TG (by decide +kernel) aLX
def TH:Nat:=eval%D TG
theorem aLZ:Chain 8432 TH:=glue 8416 TG TH (by decide +kernel) aLY
def TI:Nat:=eval%D TH
theorem aM0:Chain 8448 TI:=glue 8432 TH TI (by decide +kernel) aLZ
def TJ:Nat:=eval%D TI
theorem aM1:Chain 8464 TJ:=glue 8448 TI TJ (by decide +kernel) aM0
def TK:Nat:=eval%D TJ
theorem aM2:Chain 8480 TK:=glue 8464 TJ TK (by decide +kernel) aM1
def TL:Nat:=eval%D TK
theorem aM3:Chain 8496 TL:=glue 8480 TK TL (by decide +kernel) aM2
def TM:Nat:=eval%D TL
theorem aM4:Chain 8512 TM:=glue 8496 TL TM (by decide +kernel) aM3
def TN:Nat:=eval%D TM
theorem aM5:Chain 8528 TN:=glue 8512 TM TN (by decide +kernel) aM4
def TO:Nat:=eval%D TN
theorem aM6:Chain 8544 TO:=glue 8528 TN TO (by decide +kernel) aM5
def TP:Nat:=eval%D TO
theorem aM7:Chain 8560 TP:=glue 8544 TO TP (by decide +kernel) aM6
def TQ:Nat:=eval%D TP
theorem aM8:Chain 8576 TQ:=glue 8560 TP TQ (by decide +kernel) aM7
def TR:Nat:=eval%D TQ
theorem aM9:Chain 8592 TR:=glue 8576 TQ TR (by decide +kernel) aM8
def TS:Nat:=eval%D TR
theorem aMa:Chain 8608 TS:=glue 8592 TR TS (by decide +kernel) aM9
def TT:Nat:=eval%D TS
theorem aMb:Chain 8624 TT:=glue 8608 TS TT (by decide +kernel) aMa
def TU:Nat:=eval%D TT
theorem aMc:Chain 8640 TU:=glue 8624 TT TU (by decide +kernel) aMb
def TV:Nat:=eval%D TU
theorem aMd:Chain 8656 TV:=glue 8640 TU TV (by decide +kernel) aMc
def TW:Nat:=eval%D TV
theorem aMe:Chain 8672 TW:=glue 8656 TV TW (by decide +kernel) aMd
def TX:Nat:=eval%D TW
theorem aMf:Chain 8688 TX:=glue 8672 TW TX (by decide +kernel) aMe
def TY:Nat:=eval%D TX
theorem aMg:Chain 8704 TY:=glue 8688 TX TY (by decide +kernel) aMf
def TZ:Nat:=eval%D TY
theorem aMh:Chain 8720 TZ:=glue 8704 TY TZ (by decide +kernel) aMg
def U0:Nat:=eval%D TZ
theorem aMi:Chain 8736 U0:=glue 8720 TZ U0 (by decide +kernel) aMh
def U1:Nat:=eval%D U0
theorem aMj:Chain 8752 U1:=glue 8736 U0 U1 (by decide +kernel) aMi
def U2:Nat:=eval%D U1
theorem aMk:Chain 8768 U2:=glue 8752 U1 U2 (by decide +kernel) aMj
def U3:Nat:=eval%D U2
theorem aMl:Chain 8784 U3:=glue 8768 U2 U3 (by decide +kernel) aMk
def U4:Nat:=eval%D U3
theorem aMm:Chain 8800 U4:=glue 8784 U3 U4 (by decide +kernel) aMl
def U5:Nat:=eval%D U4
theorem aMn:Chain 8816 U5:=glue 8800 U4 U5 (by decide +kernel) aMm
def U6:Nat:=eval%D U5
theorem aMo:Chain 8832 U6:=glue 8816 U5 U6 (by decide +kernel) aMn
def U7:Nat:=eval%D U6
theorem aMp:Chain 8848 U7:=glue 8832 U6 U7 (by decide +kernel) aMo
def U8:Nat:=eval%D U7
theorem aMq:Chain 8864 U8:=glue 8848 U7 U8 (by decide +kernel) aMp
def U9:Nat:=eval%D U8
theorem aMr:Chain 8880 U9:=glue 8864 U8 U9 (by decide +kernel) aMq
def Ua:Nat:=eval%D U9
theorem aMs:Chain 8896 Ua:=glue 8880 U9 Ua (by decide +kernel) aMr
def Ub:Nat:=eval%D Ua
theorem aMt:Chain 8912 Ub:=glue 8896 Ua Ub (by decide +kernel) aMs
def Uc:Nat:=eval%D Ub
theorem aMu:Chain 8928 Uc:=glue 8912 Ub Uc (by decide +kernel) aMt
def Ud:Nat:=eval%D Uc
theorem aMv:Chain 8944 Ud:=glue 8928 Uc Ud (by decide +kernel) aMu
def Ue:Nat:=eval%D Ud
theorem aMw:Chain 8960 Ue:=glue 8944 Ud Ue (by decide +kernel) aMv
def Uf:Nat:=eval%D Ue
theorem aMx:Chain 8976 Uf:=glue 8960 Ue Uf (by decide +kernel) aMw
def Ug:Nat:=eval%D Uf
theorem aMy:Chain 8992 Ug:=glue 8976 Uf Ug (by decide +kernel) aMx
def Uh:Nat:=eval%D Ug
theorem aMz:Chain 9008 Uh:=glue 8992 Ug Uh (by decide +kernel) aMy
def Ui:Nat:=eval%D Uh
theorem aMA:Chain 9024 Ui:=glue 9008 Uh Ui (by decide +kernel) aMz
def Uj:Nat:=eval%D Ui
theorem aMB:Chain 9040 Uj:=glue 9024 Ui Uj (by decide +kernel) aMA
def Uk:Nat:=eval%D Uj
theorem aMC:Chain 9056 Uk:=glue 9040 Uj Uk (by decide +kernel) aMB
def Ul:Nat:=eval%D Uk
theorem aMD:Chain 9072 Ul:=glue 9056 Uk Ul (by decide +kernel) aMC
def Um:Nat:=eval%D Ul
theorem aME:Chain 9088 Um:=glue 9072 Ul Um (by decide +kernel) aMD
def Un:Nat:=eval%D Um
theorem aMF:Chain 9104 Un:=glue 9088 Um Un (by decide +kernel) aME
def Uo:Nat:=eval%D Un
theorem aMG:Chain 9120 Uo:=glue 9104 Un Uo (by decide +kernel) aMF
def Up:Nat:=eval%D Uo
theorem aMH:Chain 9136 Up:=glue 9120 Uo Up (by decide +kernel) aMG
def Uq:Nat:=eval%D Up
theorem aMI:Chain 9152 Uq:=glue 9136 Up Uq (by decide +kernel) aMH
def Ur:Nat:=eval%D Uq
theorem aMJ:Chain 9168 Ur:=glue 9152 Uq Ur (by decide +kernel) aMI
def Us:Nat:=eval%D Ur
theorem aMK:Chain 9184 Us:=glue 9168 Ur Us (by decide +kernel) aMJ
def Ut:Nat:=eval%D Us
theorem aML:Chain 9200 Ut:=glue 9184 Us Ut (by decide +kernel) aMK
def Uu:Nat:=eval%D Ut
theorem aMM:Chain 9216 Uu:=glue 9200 Ut Uu (by decide +kernel) aML
def Uv:Nat:=eval%D Uu
theorem aMN:Chain 9232 Uv:=glue 9216 Uu Uv (by decide +kernel) aMM
def Uw:Nat:=eval%D Uv
theorem aMO:Chain 9248 Uw:=glue 9232 Uv Uw (by decide +kernel) aMN
def Ux:Nat:=eval%D Uw
theorem aMP:Chain 9264 Ux:=glue 9248 Uw Ux (by decide +kernel) aMO
def Uy:Nat:=eval%D Ux
theorem aMQ:Chain 9280 Uy:=glue 9264 Ux Uy (by decide +kernel) aMP
def Uz:Nat:=eval%D Uy
theorem aMR:Chain 9296 Uz:=glue 9280 Uy Uz (by decide +kernel) aMQ
def UA:Nat:=eval%D Uz
theorem aMS:Chain 9312 UA:=glue 9296 Uz UA (by decide +kernel) aMR
def UB:Nat:=eval%D UA
theorem aMT:Chain 9328 UB:=glue 9312 UA UB (by decide +kernel) aMS
def UC:Nat:=eval%D UB
theorem aMU:Chain 9344 UC:=glue 9328 UB UC (by decide +kernel) aMT
def UD:Nat:=eval%D UC
theorem aMV:Chain 9360 UD:=glue 9344 UC UD (by decide +kernel) aMU
def UE:Nat:=eval%D UD
theorem aMW:Chain 9376 UE:=glue 9360 UD UE (by decide +kernel) aMV
def UF:Nat:=eval%D UE
theorem aMX:Chain 9392 UF:=glue 9376 UE UF (by decide +kernel) aMW
def UG:Nat:=eval%D UF
theorem aMY:Chain 9408 UG:=glue 9392 UF UG (by decide +kernel) aMX
def UH:Nat:=eval%D UG
theorem aMZ:Chain 9424 UH:=glue 9408 UG UH (by decide +kernel) aMY
def UI:Nat:=eval%D UH
theorem aN0:Chain 9440 UI:=glue 9424 UH UI (by decide +kernel) aMZ
def UJ:Nat:=eval%D UI
theorem aN1:Chain 9456 UJ:=glue 9440 UI UJ (by decide +kernel) aN0
def UK:Nat:=eval%D UJ
theorem aN2:Chain 9472 UK:=glue 9456 UJ UK (by decide +kernel) aN1
def UL:Nat:=eval%D UK
theorem aN3:Chain 9488 UL:=glue 9472 UK UL (by decide +kernel) aN2
def UM:Nat:=eval%D UL
theorem aN4:Chain 9504 UM:=glue 9488 UL UM (by decide +kernel) aN3
def UN:Nat:=eval%D UM
theorem aN5:Chain 9520 UN:=glue 9504 UM UN (by decide +kernel) aN4
def UO:Nat:=eval%D UN
theorem aN6:Chain 9536 UO:=glue 9520 UN UO (by decide +kernel) aN5
def UP:Nat:=eval%D UO
theorem aN7:Chain 9552 UP:=glue 9536 UO UP (by decide +kernel) aN6
def UQ:Nat:=eval%D UP
theorem aN8:Chain 9568 UQ:=glue 9552 UP UQ (by decide +kernel) aN7
def UR:Nat:=eval%D UQ
theorem aN9:Chain 9584 UR:=glue 9568 UQ UR (by decide +kernel) aN8
def US:Nat:=eval%D UR
theorem aNa:Chain 9600 US:=glue 9584 UR US (by decide +kernel) aN9
def UT:Nat:=eval%D US
theorem aNb:Chain 9616 UT:=glue 9600 US UT (by decide +kernel) aNa
def UU:Nat:=eval%D UT
theorem aNc:Chain 9632 UU:=glue 9616 UT UU (by decide +kernel) aNb
def UV:Nat:=eval%D UU
theorem aNd:Chain 9648 UV:=glue 9632 UU UV (by decide +kernel) aNc
def UW:Nat:=eval%D UV
theorem aNe:Chain 9664 UW:=glue 9648 UV UW (by decide +kernel) aNd
def UX:Nat:=eval%D UW
theorem aNf:Chain 9680 UX:=glue 9664 UW UX (by decide +kernel) aNe
def UY:Nat:=eval%D UX
theorem aNg:Chain 9696 UY:=glue 9680 UX UY (by decide +kernel) aNf
def UZ:Nat:=eval%D UY
theorem aNh:Chain 9712 UZ:=glue 9696 UY UZ (by decide +kernel) aNg
def V0:Nat:=eval%D UZ
theorem aNi:Chain 9728 V0:=glue 9712 UZ V0 (by decide +kernel) aNh
def V1:Nat:=eval%D V0
theorem aNj:Chain 9744 V1:=glue 9728 V0 V1 (by decide +kernel) aNi
def V2:Nat:=eval%D V1
theorem aNk:Chain 9760 V2:=glue 9744 V1 V2 (by decide +kernel) aNj
def V3:Nat:=eval%D V2
theorem aNl:Chain 9776 V3:=glue 9760 V2 V3 (by decide +kernel) aNk
def V4:Nat:=eval%D V3
theorem aNm:Chain 9792 V4:=glue 9776 V3 V4 (by decide +kernel) aNl
def V5:Nat:=eval%D V4
theorem aNn:Chain 9808 V5:=glue 9792 V4 V5 (by decide +kernel) aNm
def V6:Nat:=eval%D V5
theorem aNo:Chain 9824 V6:=glue 9808 V5 V6 (by decide +kernel) aNn
def V7:Nat:=eval%D V6
theorem aNp:Chain 9840 V7:=glue 9824 V6 V7 (by decide +kernel) aNo
def V8:Nat:=eval%D V7
theorem aNq:Chain 9856 V8:=glue 9840 V7 V8 (by decide +kernel) aNp
def V9:Nat:=eval%D V8
theorem aNr:Chain 9872 V9:=glue 9856 V8 V9 (by decide +kernel) aNq
def Va:Nat:=eval%D V9
theorem aNs:Chain 9888 Va:=glue 9872 V9 Va (by decide +kernel) aNr
def Vb:Nat:=eval%D Va
theorem aNt:Chain 9904 Vb:=glue 9888 Va Vb (by decide +kernel) aNs
def Vc:Nat:=eval%D Vb
theorem aNu:Chain 9920 Vc:=glue 9904 Vb Vc (by decide +kernel) aNt
def Vd:Nat:=eval%D Vc
theorem aNv:Chain 9936 Vd:=glue 9920 Vc Vd (by decide +kernel) aNu
def Ve:Nat:=eval%D Vd
theorem aNw:Chain 9952 Ve:=glue 9936 Vd Ve (by decide +kernel) aNv
def Vf:Nat:=eval%D Ve
theorem aNx:Chain 9968 Vf:=glue 9952 Ve Vf (by decide +kernel) aNw
def Vg:Nat:=eval%D Vf
theorem aNy:Chain 9984 Vg:=glue 9968 Vf Vg (by decide +kernel) aNx
def Vh:Nat:=eval%D Vg
theorem aNz:Chain 10000 Vh:=glue 9984 Vg Vh (by decide +kernel) aNy
def Vi:Nat:=eval%D Vh
theorem aNA:Chain 10016 Vi:=glue 10000 Vh Vi (by decide +kernel) aNz
def Vj:Nat:=eval%D Vi
theorem aNB:Chain 10032 Vj:=glue 10016 Vi Vj (by decide +kernel) aNA
def Vk:Nat:=eval%D Vj
theorem aNC:Chain 10048 Vk:=glue 10032 Vj Vk (by decide +kernel) aNB
def Vl:Nat:=eval%D Vk
theorem aND:Chain 10064 Vl:=glue 10048 Vk Vl (by decide +kernel) aNC
def Vm:Nat:=eval%D Vl
theorem aNE:Chain 10080 Vm:=glue 10064 Vl Vm (by decide +kernel) aND
def Vn:Nat:=eval%D Vm
theorem aNF:Chain 10096 Vn:=glue 10080 Vm Vn (by decide +kernel) aNE
def Vo:Nat:=eval%D Vn
theorem aNG:Chain 10112 Vo:=glue 10096 Vn Vo (by decide +kernel) aNF
def Vp:Nat:=eval%D Vo
theorem aNH:Chain 10128 Vp:=glue 10112 Vo Vp (by decide +kernel) aNG
def Vq:Nat:=eval%D Vp
theorem aNI:Chain 10144 Vq:=glue 10128 Vp Vq (by decide +kernel) aNH
def Vr:Nat:=eval%D Vq
theorem aNJ:Chain 10160 Vr:=glue 10144 Vq Vr (by decide +kernel) aNI
def Vs:Nat:=eval%D Vr
theorem aNK:Chain 10176 Vs:=glue 10160 Vr Vs (by decide +kernel) aNJ
def Vt:Nat:=eval%D Vs
theorem aNL:Chain 10192 Vt:=glue 10176 Vs Vt (by decide +kernel) aNK
def Vu:Nat:=eval%D Vt
theorem aNM:Chain 10208 Vu:=glue 10192 Vt Vu (by decide +kernel) aNL
def Vv:Nat:=eval%D Vu
theorem aNN:Chain 10224 Vv:=glue 10208 Vu Vv (by decide +kernel) aNM
def Vw:Nat:=eval%D Vv
theorem aNO:Chain 10240 Vw:=glue 10224 Vv Vw (by decide +kernel) aNN
def Vx:Nat:=eval%D Vw
theorem aNP:Chain 10256 Vx:=glue 10240 Vw Vx (by decide +kernel) aNO
def Vy:Nat:=eval%D Vx
theorem aNQ:Chain 10272 Vy:=glue 10256 Vx Vy (by decide +kernel) aNP
def Vz:Nat:=eval%D Vy
theorem aNR:Chain 10288 Vz:=glue 10272 Vy Vz (by decide +kernel) aNQ
def VA:Nat:=eval%D Vz
theorem aNS:Chain 10304 VA:=glue 10288 Vz VA (by decide +kernel) aNR
def VB:Nat:=eval%D VA
theorem aNT:Chain 10320 VB:=glue 10304 VA VB (by decide +kernel) aNS
def VC:Nat:=eval%D VB
theorem aNU:Chain 10336 VC:=glue 10320 VB VC (by decide +kernel) aNT
def VD:Nat:=eval%D VC
theorem aNV:Chain 10352 VD:=glue 10336 VC VD (by decide +kernel) aNU
def VE:Nat:=eval%D VD
theorem aNW:Chain 10368 VE:=glue 10352 VD VE (by decide +kernel) aNV
def VF:Nat:=eval%D VE
theorem aNX:Chain 10384 VF:=glue 10368 VE VF (by decide +kernel) aNW
def VG:Nat:=eval%D VF
theorem aNY:Chain 10400 VG:=glue 10384 VF VG (by decide +kernel) aNX
def VH:Nat:=eval%D VG
theorem aNZ:Chain 10416 VH:=glue 10400 VG VH (by decide +kernel) aNY
def VI:Nat:=eval%D VH
theorem aO0:Chain 10432 VI:=glue 10416 VH VI (by decide +kernel) aNZ
def VJ:Nat:=eval%D VI
theorem aO1:Chain 10448 VJ:=glue 10432 VI VJ (by decide +kernel) aO0
def VK:Nat:=eval%D VJ
theorem aO2:Chain 10464 VK:=glue 10448 VJ VK (by decide +kernel) aO1
def VL:Nat:=eval%D VK
theorem aO3:Chain 10480 VL:=glue 10464 VK VL (by decide +kernel) aO2
def VM:Nat:=eval%D VL
theorem aO4:Chain 10496 VM:=glue 10480 VL VM (by decide +kernel) aO3
def VN:Nat:=eval%D VM
theorem aO5:Chain 10512 VN:=glue 10496 VM VN (by decide +kernel) aO4
def VO:Nat:=eval%D VN
theorem aO6:Chain 10528 VO:=glue 10512 VN VO (by decide +kernel) aO5
def VP:Nat:=eval%D VO
theorem aO7:Chain 10544 VP:=glue 10528 VO VP (by decide +kernel) aO6
def VQ:Nat:=eval%D VP
theorem aO8:Chain 10560 VQ:=glue 10544 VP VQ (by decide +kernel) aO7
def VR:Nat:=eval%D VQ
theorem aO9:Chain 10576 VR:=glue 10560 VQ VR (by decide +kernel) aO8
def VS:Nat:=eval%D VR
theorem aOa:Chain 10592 VS:=glue 10576 VR VS (by decide +kernel) aO9
def VT:Nat:=eval%D VS
theorem aOb:Chain 10608 VT:=glue 10592 VS VT (by decide +kernel) aOa
def VU:Nat:=eval%D VT
theorem aOc:Chain 10624 VU:=glue 10608 VT VU (by decide +kernel) aOb
def VV:Nat:=eval%D VU
theorem aOd:Chain 10640 VV:=glue 10624 VU VV (by decide +kernel) aOc
def VW:Nat:=eval%D VV
theorem aOe:Chain 10656 VW:=glue 10640 VV VW (by decide +kernel) aOd
def VX:Nat:=eval%D VW
theorem aOf:Chain 10672 VX:=glue 10656 VW VX (by decide +kernel) aOe
def VY:Nat:=eval%D VX
theorem aOg:Chain 10688 VY:=glue 10672 VX VY (by decide +kernel) aOf
def VZ:Nat:=eval%D VY
theorem aOh:Chain 10704 VZ:=glue 10688 VY VZ (by decide +kernel) aOg
def W0:Nat:=eval%D VZ
theorem aOi:Chain 10720 W0:=glue 10704 VZ W0 (by decide +kernel) aOh
def W1:Nat:=eval%D W0
theorem aOj:Chain 10736 W1:=glue 10720 W0 W1 (by decide +kernel) aOi
def W2:Nat:=eval%D W1
theorem aOk:Chain 10752 W2:=glue 10736 W1 W2 (by decide +kernel) aOj
def W3:Nat:=eval%D W2
theorem aOl:Chain 10768 W3:=glue 10752 W2 W3 (by decide +kernel) aOk
def W4:Nat:=eval%D W3
theorem aOm:Chain 10784 W4:=glue 10768 W3 W4 (by decide +kernel) aOl
def W5:Nat:=eval%D W4
theorem aOn:Chain 10800 W5:=glue 10784 W4 W5 (by decide +kernel) aOm
def W6:Nat:=eval%D W5
theorem aOo:Chain 10816 W6:=glue 10800 W5 W6 (by decide +kernel) aOn
def W7:Nat:=eval%D W6
theorem aOp:Chain 10832 W7:=glue 10816 W6 W7 (by decide +kernel) aOo
def W8:Nat:=eval%D W7
theorem aOq:Chain 10848 W8:=glue 10832 W7 W8 (by decide +kernel) aOp
def W9:Nat:=eval%D W8
theorem aOr:Chain 10864 W9:=glue 10848 W8 W9 (by decide +kernel) aOq
def Wa:Nat:=eval%D W9
theorem aOs:Chain 10880 Wa:=glue 10864 W9 Wa (by decide +kernel) aOr
def Wb:Nat:=eval%D Wa
theorem aOt:Chain 10896 Wb:=glue 10880 Wa Wb (by decide +kernel) aOs
def Wc:Nat:=eval%D Wb
theorem aOu:Chain 10912 Wc:=glue 10896 Wb Wc (by decide +kernel) aOt
def Wd:Nat:=eval%D Wc
theorem aOv:Chain 10928 Wd:=glue 10912 Wc Wd (by decide +kernel) aOu
def We:Nat:=eval%D Wd
theorem aOw:Chain 10944 We:=glue 10928 Wd We (by decide +kernel) aOv
def Wf:Nat:=eval%D We
theorem aOx:Chain 10960 Wf:=glue 10944 We Wf (by decide +kernel) aOw
def Wg:Nat:=eval%D Wf
theorem aOy:Chain 10976 Wg:=glue 10960 Wf Wg (by decide +kernel) aOx
def Wh:Nat:=eval%D Wg
theorem aOz:Chain 10992 Wh:=glue 10976 Wg Wh (by decide +kernel) aOy
def Wi:Nat:=eval%D Wh
theorem aOA:Chain 11008 Wi:=glue 10992 Wh Wi (by decide +kernel) aOz
def Wj:Nat:=eval%D Wi
theorem aOB:Chain 11024 Wj:=glue 11008 Wi Wj (by decide +kernel) aOA
def Wk:Nat:=eval%D Wj
theorem aOC:Chain 11040 Wk:=glue 11024 Wj Wk (by decide +kernel) aOB
def Wl:Nat:=eval%D Wk
theorem aOD:Chain 11056 Wl:=glue 11040 Wk Wl (by decide +kernel) aOC
def Wm:Nat:=eval%D Wl
theorem aOE:Chain 11072 Wm:=glue 11056 Wl Wm (by decide +kernel) aOD
def Wn:Nat:=eval%D Wm
theorem aOF:Chain 11088 Wn:=glue 11072 Wm Wn (by decide +kernel) aOE
def Wo:Nat:=eval%D Wn
theorem aOG:Chain 11104 Wo:=glue 11088 Wn Wo (by decide +kernel) aOF
def Wp:Nat:=eval%D Wo
theorem aOH:Chain 11120 Wp:=glue 11104 Wo Wp (by decide +kernel) aOG
def Wq:Nat:=eval%D Wp
theorem aOI:Chain 11136 Wq:=glue 11120 Wp Wq (by decide +kernel) aOH
def Wr:Nat:=eval%D Wq
theorem aOJ:Chain 11152 Wr:=glue 11136 Wq Wr (by decide +kernel) aOI
def Ws:Nat:=eval%D Wr
theorem aOK:Chain 11168 Ws:=glue 11152 Wr Ws (by decide +kernel) aOJ
def Wt:Nat:=eval%D Ws
theorem aOL:Chain 11184 Wt:=glue 11168 Ws Wt (by decide +kernel) aOK
def Wu:Nat:=eval%D Wt
theorem aOM:Chain 11200 Wu:=glue 11184 Wt Wu (by decide +kernel) aOL
def Wv:Nat:=eval%D Wu
theorem aON:Chain 11216 Wv:=glue 11200 Wu Wv (by decide +kernel) aOM
def Ww:Nat:=eval%D Wv
theorem aOO:Chain 11232 Ww:=glue 11216 Wv Ww (by decide +kernel) aON
def Wx:Nat:=eval%D Ww
theorem aOP:Chain 11248 Wx:=glue 11232 Ww Wx (by decide +kernel) aOO
def Wy:Nat:=eval%D Wx
theorem aOQ:Chain 11264 Wy:=glue 11248 Wx Wy (by decide +kernel) aOP
def Wz:Nat:=eval%D Wy
theorem aOR:Chain 11280 Wz:=glue 11264 Wy Wz (by decide +kernel) aOQ
def WA:Nat:=eval%D Wz
theorem aOS:Chain 11296 WA:=glue 11280 Wz WA (by decide +kernel) aOR
def WB:Nat:=eval%D WA
theorem aOT:Chain 11312 WB:=glue 11296 WA WB (by decide +kernel) aOS
def WC:Nat:=eval%D WB
theorem aOU:Chain 11328 WC:=glue 11312 WB WC (by decide +kernel) aOT
def WD:Nat:=eval%D WC
theorem aOV:Chain 11344 WD:=glue 11328 WC WD (by decide +kernel) aOU
def WE:Nat:=eval%D WD
theorem aOW:Chain 11360 WE:=glue 11344 WD WE (by decide +kernel) aOV
def WG:Nat:=eval%D WE
theorem aOX:Chain 11376 WG:=glue 11360 WE WG (by decide +kernel) aOW
def WH:Nat:=eval%D WG
theorem aOY:Chain 11392 WH:=glue 11376 WG WH (by decide +kernel) aOX
def WI:Nat:=eval%D WH
theorem aOZ:Chain 11408 WI:=glue 11392 WH WI (by decide +kernel) aOY
def WJ:Nat:=eval%D WI
theorem aP0:Chain 11424 WJ:=glue 11408 WI WJ (by decide +kernel) aOZ
def WK:Nat:=eval%D WJ
theorem aP1:Chain 11440 WK:=glue 11424 WJ WK (by decide +kernel) aP0
def WL:Nat:=eval%D WK
theorem aP2:Chain 11456 WL:=glue 11440 WK WL (by decide +kernel) aP1
def WM:Nat:=eval%D WL
theorem aP3:Chain 11472 WM:=glue 11456 WL WM (by decide +kernel) aP2
def WN:Nat:=eval%D WM
theorem aP4:Chain 11488 WN:=glue 11472 WM WN (by decide +kernel) aP3
def WO:Nat:=eval%D WN
theorem aP5:Chain 11504 WO:=glue 11488 WN WO (by decide +kernel) aP4
def WQ:Nat:=eval%D WO
theorem aP6:Chain 11520 WQ:=glue 11504 WO WQ (by decide +kernel) aP5
def WR:Nat:=eval%D WQ
theorem aP7:Chain 11536 WR:=glue 11520 WQ WR (by decide +kernel) aP6
def WS:Nat:=eval%D WR
theorem aP8:Chain 11552 WS:=glue 11536 WR WS (by decide +kernel) aP7
def WT:Nat:=eval%D WS
theorem aP9:Chain 11568 WT:=glue 11552 WS WT (by decide +kernel) aP8
def WU:Nat:=eval%D WT
theorem aPa:Chain 11584 WU:=glue 11568 WT WU (by decide +kernel) aP9
def WV:Nat:=eval%D WU
theorem aPb:Chain 11600 WV:=glue 11584 WU WV (by decide +kernel) aPa
def WW:Nat:=eval%D WV
theorem aPc:Chain 11616 WW:=glue 11600 WV WW (by decide +kernel) aPb
def WX:Nat:=eval%D WW
theorem aPd:Chain 11632 WX:=glue 11616 WW WX (by decide +kernel) aPc
def WY:Nat:=eval%D WX
theorem aPe:Chain 11648 WY:=glue 11632 WX WY (by decide +kernel) aPd
def WZ:Nat:=eval%D WY
theorem aPf:Chain 11664 WZ:=glue 11648 WY WZ (by decide +kernel) aPe
def X0:Nat:=eval%D WZ
theorem aPg:Chain 11680 X0:=glue 11664 WZ X0 (by decide +kernel) aPf
def X1:Nat:=eval%D X0
theorem aPh:Chain 11696 X1:=glue 11680 X0 X1 (by decide +kernel) aPg
def X2:Nat:=eval%D X1
theorem aPi:Chain 11712 X2:=glue 11696 X1 X2 (by decide +kernel) aPh
def X3:Nat:=eval%D X2
theorem aPj:Chain 11728 X3:=glue 11712 X2 X3 (by decide +kernel) aPi
def X4:Nat:=eval%D X3
theorem aPk:Chain 11744 X4:=glue 11728 X3 X4 (by decide +kernel) aPj
def X5:Nat:=eval%D X4
theorem aPl:Chain 11760 X5:=glue 11744 X4 X5 (by decide +kernel) aPk
def X6:Nat:=eval%D X5
theorem aPm:Chain 11776 X6:=glue 11760 X5 X6 (by decide +kernel) aPl
def X7:Nat:=eval%D X6
theorem aPn:Chain 11792 X7:=glue 11776 X6 X7 (by decide +kernel) aPm
def X8:Nat:=eval%D X7
theorem aPo:Chain 11808 X8:=glue 11792 X7 X8 (by decide +kernel) aPn
def X9:Nat:=eval%D X8
theorem aPp:Chain 11824 X9:=glue 11808 X8 X9 (by decide +kernel) aPo
def Xa:Nat:=eval%D X9
theorem aPq:Chain 11840 Xa:=glue 11824 X9 Xa (by decide +kernel) aPp
def Xb:Nat:=eval%D Xa
theorem aPr:Chain 11856 Xb:=glue 11840 Xa Xb (by decide +kernel) aPq
def Xc:Nat:=eval%D Xb
theorem aPs:Chain 11872 Xc:=glue 11856 Xb Xc (by decide +kernel) aPr
def Xd:Nat:=eval%D Xc
theorem aPt:Chain 11888 Xd:=glue 11872 Xc Xd (by decide +kernel) aPs
def Xe:Nat:=eval%D Xd
theorem aPu:Chain 11904 Xe:=glue 11888 Xd Xe (by decide +kernel) aPt
def Xf:Nat:=eval%D Xe
theorem aPv:Chain 11920 Xf:=glue 11904 Xe Xf (by decide +kernel) aPu
def Xg:Nat:=eval%D Xf
theorem aPw:Chain 11936 Xg:=glue 11920 Xf Xg (by decide +kernel) aPv
def Xh:Nat:=eval%D Xg
theorem aPx:Chain 11952 Xh:=glue 11936 Xg Xh (by decide +kernel) aPw
def Xi:Nat:=eval%D Xh
theorem aPy:Chain 11968 Xi:=glue 11952 Xh Xi (by decide +kernel) aPx
def Xj:Nat:=eval%D Xi
theorem aPz:Chain 11984 Xj:=glue 11968 Xi Xj (by decide +kernel) aPy
def Xk:Nat:=eval%D Xj
theorem aPA:Chain 12000 Xk:=glue 11984 Xj Xk (by decide +kernel) aPz
def Xl:Nat:=eval%D Xk
theorem aPB:Chain 12016 Xl:=glue 12000 Xk Xl (by decide +kernel) aPA
def Xm:Nat:=eval%D Xl
theorem aPC:Chain 12032 Xm:=glue 12016 Xl Xm (by decide +kernel) aPB
def Xn:Nat:=eval%D Xm
theorem aPD:Chain 12048 Xn:=glue 12032 Xm Xn (by decide +kernel) aPC
def Xo:Nat:=eval%D Xn
theorem aPE:Chain 12064 Xo:=glue 12048 Xn Xo (by decide +kernel) aPD
def Xp:Nat:=eval%D Xo
theorem aPF:Chain 12080 Xp:=glue 12064 Xo Xp (by decide +kernel) aPE
def Xq:Nat:=eval%D Xp
theorem aPG:Chain 12096 Xq:=glue 12080 Xp Xq (by decide +kernel) aPF
def Xr:Nat:=eval%D Xq
theorem aPH:Chain 12112 Xr:=glue 12096 Xq Xr (by decide +kernel) aPG
def Xs:Nat:=eval%D Xr
theorem aPI:Chain 12128 Xs:=glue 12112 Xr Xs (by decide +kernel) aPH
def Xt:Nat:=eval%D Xs
theorem aPJ:Chain 12144 Xt:=glue 12128 Xs Xt (by decide +kernel) aPI
def Xu:Nat:=eval%D Xt
theorem aPK:Chain 12160 Xu:=glue 12144 Xt Xu (by decide +kernel) aPJ
def Xv:Nat:=eval%D Xu
theorem aPL:Chain 12176 Xv:=glue 12160 Xu Xv (by decide +kernel) aPK
def Xw:Nat:=eval%D Xv
theorem aPM:Chain 12192 Xw:=glue 12176 Xv Xw (by decide +kernel) aPL
def Xx:Nat:=eval%D Xw
theorem aPN:Chain 12208 Xx:=glue 12192 Xw Xx (by decide +kernel) aPM
def Xy:Nat:=eval%D Xx
theorem aPO:Chain 12224 Xy:=glue 12208 Xx Xy (by decide +kernel) aPN
def Xz:Nat:=eval%D Xy
theorem aPP:Chain 12240 Xz:=glue 12224 Xy Xz (by decide +kernel) aPO
def XA:Nat:=eval%D Xz
theorem aPQ:Chain 12256 XA:=glue 12240 Xz XA (by decide +kernel) aPP
def XB:Nat:=eval%D XA
theorem aPR:Chain 12272 XB:=glue 12256 XA XB (by decide +kernel) aPQ
def XC:Nat:=eval%D XB
theorem aPS:Chain 12288 XC:=glue 12272 XB XC (by decide +kernel) aPR
def XD:Nat:=eval%D XC
theorem aPT:Chain 12304 XD:=glue 12288 XC XD (by decide +kernel) aPS
def XE:Nat:=eval%D XD
theorem aPU:Chain 12320 XE:=glue 12304 XD XE (by decide +kernel) aPT
def XF:Nat:=eval%D XE
theorem aPV:Chain 12336 XF:=glue 12320 XE XF (by decide +kernel) aPU
def XG:Nat:=eval%D XF
theorem aPW:Chain 12352 XG:=glue 12336 XF XG (by decide +kernel) aPV
def XH:Nat:=eval%D XG
theorem aPX:Chain 12368 XH:=glue 12352 XG XH (by decide +kernel) aPW
def XI:Nat:=eval%D XH
theorem aPY:Chain 12384 XI:=glue 12368 XH XI (by decide +kernel) aPX
def XJ:Nat:=eval%D XI
theorem aPZ:Chain 12400 XJ:=glue 12384 XI XJ (by decide +kernel) aPY
def XK:Nat:=eval%D XJ
theorem aQ0:Chain 12416 XK:=glue 12400 XJ XK (by decide +kernel) aPZ
def XL:Nat:=eval%D XK
theorem aQ1:Chain 12432 XL:=glue 12416 XK XL (by decide +kernel) aQ0
def XM:Nat:=eval%D XL
theorem aQ2:Chain 12448 XM:=glue 12432 XL XM (by decide +kernel) aQ1
def XN:Nat:=eval%D XM
theorem aQ3:Chain 12464 XN:=glue 12448 XM XN (by decide +kernel) aQ2
def XO:Nat:=eval%D XN
theorem aQ4:Chain 12480 XO:=glue 12464 XN XO (by decide +kernel) aQ3
def XP:Nat:=eval%D XO
theorem aQ5:Chain 12496 XP:=glue 12480 XO XP (by decide +kernel) aQ4
def XQ:Nat:=eval%D XP
theorem aQ6:Chain 12512 XQ:=glue 12496 XP XQ (by decide +kernel) aQ5
def XR:Nat:=eval%D XQ
theorem aQ7:Chain 12528 XR:=glue 12512 XQ XR (by decide +kernel) aQ6
def XS:Nat:=eval%D XR
theorem aQ8:Chain 12544 XS:=glue 12528 XR XS (by decide +kernel) aQ7
def XT:Nat:=eval%D XS
theorem aQ9:Chain 12560 XT:=glue 12544 XS XT (by decide +kernel) aQ8
def XU:Nat:=eval%D XT
theorem aQa:Chain 12576 XU:=glue 12560 XT XU (by decide +kernel) aQ9
def XV:Nat:=eval%D XU
theorem aQb:Chain 12592 XV:=glue 12576 XU XV (by decide +kernel) aQa
def XW:Nat:=eval%D XV
theorem aQc:Chain 12608 XW:=glue 12592 XV XW (by decide +kernel) aQb
def XX:Nat:=eval%D XW
theorem aQd:Chain 12624 XX:=glue 12608 XW XX (by decide +kernel) aQc
def XY:Nat:=eval%D XX
theorem aQe:Chain 12640 XY:=glue 12624 XX XY (by decide +kernel) aQd
def XZ:Nat:=eval%D XY
theorem aQf:Chain 12656 XZ:=glue 12640 XY XZ (by decide +kernel) aQe
def Y0:Nat:=eval%D XZ
theorem aQg:Chain 12672 Y0:=glue 12656 XZ Y0 (by decide +kernel) aQf
def Y1:Nat:=eval%D Y0
theorem aQh:Chain 12688 Y1:=glue 12672 Y0 Y1 (by decide +kernel) aQg
def Y2:Nat:=eval%D Y1
theorem aQi:Chain 12704 Y2:=glue 12688 Y1 Y2 (by decide +kernel) aQh
def Y3:Nat:=eval%D Y2
theorem aQj:Chain 12720 Y3:=glue 12704 Y2 Y3 (by decide +kernel) aQi
def Y4:Nat:=eval%D Y3
theorem aQk:Chain 12736 Y4:=glue 12720 Y3 Y4 (by decide +kernel) aQj
def Y5:Nat:=eval%D Y4
theorem aQl:Chain 12752 Y5:=glue 12736 Y4 Y5 (by decide +kernel) aQk
def Y6:Nat:=eval%D Y5
theorem aQm:Chain 12768 Y6:=glue 12752 Y5 Y6 (by decide +kernel) aQl
def Y7:Nat:=eval%D Y6
theorem aQn:Chain 12784 Y7:=glue 12768 Y6 Y7 (by decide +kernel) aQm
def Y8:Nat:=eval%D Y7
theorem aQo:Chain 12800 Y8:=glue 12784 Y7 Y8 (by decide +kernel) aQn
def Y9:Nat:=eval%D Y8
theorem aQp:Chain 12816 Y9:=glue 12800 Y8 Y9 (by decide +kernel) aQo
def Ya:Nat:=eval%D Y9
theorem aQq:Chain 12832 Ya:=glue 12816 Y9 Ya (by decide +kernel) aQp
def Yb:Nat:=eval%D Ya
theorem aQr:Chain 12848 Yb:=glue 12832 Ya Yb (by decide +kernel) aQq
def Yc:Nat:=eval%D Yb
theorem aQs:Chain 12864 Yc:=glue 12848 Yb Yc (by decide +kernel) aQr
def Yd:Nat:=eval%D Yc
theorem aQt:Chain 12880 Yd:=glue 12864 Yc Yd (by decide +kernel) aQs
def Ye:Nat:=eval%D Yd
theorem aQu:Chain 12896 Ye:=glue 12880 Yd Ye (by decide +kernel) aQt
def Yf:Nat:=eval%D Ye
theorem aQv:Chain 12912 Yf:=glue 12896 Ye Yf (by decide +kernel) aQu
def Yg:Nat:=eval%D Yf
theorem aQw:Chain 12928 Yg:=glue 12912 Yf Yg (by decide +kernel) aQv
def Yh:Nat:=eval%D Yg
theorem aQx:Chain 12944 Yh:=glue 12928 Yg Yh (by decide +kernel) aQw
def Yi:Nat:=eval%D Yh
theorem aQy:Chain 12960 Yi:=glue 12944 Yh Yi (by decide +kernel) aQx
def Yj:Nat:=eval%D Yi
theorem aQz:Chain 12976 Yj:=glue 12960 Yi Yj (by decide +kernel) aQy
def Yk:Nat:=eval%D Yj
theorem aQA:Chain 12992 Yk:=glue 12976 Yj Yk (by decide +kernel) aQz
def Yl:Nat:=eval%D Yk
theorem aQB:Chain 13008 Yl:=glue 12992 Yk Yl (by decide +kernel) aQA
def Ym:Nat:=eval%D Yl
theorem aQC:Chain 13024 Ym:=glue 13008 Yl Ym (by decide +kernel) aQB
def Yn:Nat:=eval%D Ym
theorem aQD:Chain 13040 Yn:=glue 13024 Ym Yn (by decide +kernel) aQC
def Yo:Nat:=eval%D Yn
theorem aQE:Chain 13056 Yo:=glue 13040 Yn Yo (by decide +kernel) aQD
def Yp:Nat:=eval%D Yo
theorem aQF:Chain 13072 Yp:=glue 13056 Yo Yp (by decide +kernel) aQE
def Yq:Nat:=eval%D Yp
theorem aQG:Chain 13088 Yq:=glue 13072 Yp Yq (by decide +kernel) aQF
def Yr:Nat:=eval%D Yq
theorem aQH:Chain 13104 Yr:=glue 13088 Yq Yr (by decide +kernel) aQG
def Ys:Nat:=eval%D Yr
theorem aQI:Chain 13120 Ys:=glue 13104 Yr Ys (by decide +kernel) aQH
def Yt:Nat:=eval%D Ys
theorem aQJ:Chain 13136 Yt:=glue 13120 Ys Yt (by decide +kernel) aQI
def Yu:Nat:=eval%D Yt
theorem aQK:Chain 13152 Yu:=glue 13136 Yt Yu (by decide +kernel) aQJ
def Yv:Nat:=eval%D Yu
theorem aQL:Chain 13168 Yv:=glue 13152 Yu Yv (by decide +kernel) aQK
def Yw:Nat:=eval%D Yv
theorem aQM:Chain 13184 Yw:=glue 13168 Yv Yw (by decide +kernel) aQL
def Yx:Nat:=eval%D Yw
theorem aQN:Chain 13200 Yx:=glue 13184 Yw Yx (by decide +kernel) aQM
def Yy:Nat:=eval%D Yx
theorem aQO:Chain 13216 Yy:=glue 13200 Yx Yy (by decide +kernel) aQN
def Yz:Nat:=eval%D Yy
theorem aQP:Chain 13232 Yz:=glue 13216 Yy Yz (by decide +kernel) aQO
def YA:Nat:=eval%D Yz
theorem aQQ:Chain 13248 YA:=glue 13232 Yz YA (by decide +kernel) aQP
def YB:Nat:=eval%D YA
theorem aQR:Chain 13264 YB:=glue 13248 YA YB (by decide +kernel) aQQ
def YC:Nat:=eval%D YB
theorem aQS:Chain 13280 YC:=glue 13264 YB YC (by decide +kernel) aQR
def YD:Nat:=eval%D YC
theorem aQT:Chain 13296 YD:=glue 13280 YC YD (by decide +kernel) aQS
def YE:Nat:=eval%D YD
theorem aQU:Chain 13312 YE:=glue 13296 YD YE (by decide +kernel) aQT
def YF:Nat:=eval%D YE
theorem aQV:Chain 13328 YF:=glue 13312 YE YF (by decide +kernel) aQU
def YG:Nat:=eval%D YF
theorem aQW:Chain 13344 YG:=glue 13328 YF YG (by decide +kernel) aQV
def YH:Nat:=eval%D YG
theorem aQX:Chain 13360 YH:=glue 13344 YG YH (by decide +kernel) aQW
def YI:Nat:=eval%D YH
theorem aQY:Chain 13376 YI:=glue 13360 YH YI (by decide +kernel) aQX
def YJ:Nat:=eval%D YI
theorem aQZ:Chain 13392 YJ:=glue 13376 YI YJ (by decide +kernel) aQY
def YK:Nat:=eval%D YJ
theorem aR0:Chain 13408 YK:=glue 13392 YJ YK (by decide +kernel) aQZ
def YL:Nat:=eval%D YK
theorem aR1:Chain 13424 YL:=glue 13408 YK YL (by decide +kernel) aR0
def YM:Nat:=eval%D YL
theorem aR2:Chain 13440 YM:=glue 13424 YL YM (by decide +kernel) aR1
def YN:Nat:=eval%D YM
theorem aR3:Chain 13456 YN:=glue 13440 YM YN (by decide +kernel) aR2
def YO:Nat:=eval%D YN
theorem aR4:Chain 13472 YO:=glue 13456 YN YO (by decide +kernel) aR3
def YP:Nat:=eval%D YO
theorem aR5:Chain 13488 YP:=glue 13472 YO YP (by decide +kernel) aR4
def YQ:Nat:=eval%D YP
theorem aR6:Chain 13504 YQ:=glue 13488 YP YQ (by decide +kernel) aR5
def YR:Nat:=eval%D YQ
theorem aR7:Chain 13520 YR:=glue 13504 YQ YR (by decide +kernel) aR6
def YS:Nat:=eval%D YR
theorem aR8:Chain 13536 YS:=glue 13520 YR YS (by decide +kernel) aR7
def YT:Nat:=eval%D YS
theorem aR9:Chain 13552 YT:=glue 13536 YS YT (by decide +kernel) aR8
def YU:Nat:=eval%D YT
theorem aRa:Chain 13568 YU:=glue 13552 YT YU (by decide +kernel) aR9
def YV:Nat:=eval%D YU
theorem aRb:Chain 13584 YV:=glue 13568 YU YV (by decide +kernel) aRa
def YW:Nat:=eval%D YV
theorem aRc:Chain 13600 YW:=glue 13584 YV YW (by decide +kernel) aRb
def YX:Nat:=eval%D YW
theorem aRd:Chain 13616 YX:=glue 13600 YW YX (by decide +kernel) aRc
def YY:Nat:=eval%D YX
theorem aRe:Chain 13632 YY:=glue 13616 YX YY (by decide +kernel) aRd
def YZ:Nat:=eval%D YY
theorem aRf:Chain 13648 YZ:=glue 13632 YY YZ (by decide +kernel) aRe
def Z0:Nat:=eval%D YZ
theorem aRg:Chain 13664 Z0:=glue 13648 YZ Z0 (by decide +kernel) aRf
def Z1:Nat:=eval%D Z0
theorem aRh:Chain 13680 Z1:=glue 13664 Z0 Z1 (by decide +kernel) aRg
def Z2:Nat:=eval%D Z1
theorem aRi:Chain 13696 Z2:=glue 13680 Z1 Z2 (by decide +kernel) aRh
def Z3:Nat:=eval%D Z2
theorem aRj:Chain 13712 Z3:=glue 13696 Z2 Z3 (by decide +kernel) aRi
def Z4:Nat:=eval%D Z3
theorem aRk:Chain 13728 Z4:=glue 13712 Z3 Z4 (by decide +kernel) aRj
def Z5:Nat:=eval%D Z4
theorem aRl:Chain 13744 Z5:=glue 13728 Z4 Z5 (by decide +kernel) aRk
def Z6:Nat:=eval%D Z5
theorem aRm:Chain 13760 Z6:=glue 13744 Z5 Z6 (by decide +kernel) aRl
def Z7:Nat:=eval%D Z6
theorem aRn:Chain 13776 Z7:=glue 13760 Z6 Z7 (by decide +kernel) aRm
def Z8:Nat:=eval%D Z7
theorem aRo:Chain 13792 Z8:=glue 13776 Z7 Z8 (by decide +kernel) aRn
def Z9:Nat:=eval%D Z8
theorem aRp:Chain 13808 Z9:=glue 13792 Z8 Z9 (by decide +kernel) aRo
def Za:Nat:=eval%D Z9
theorem aRq:Chain 13824 Za:=glue 13808 Z9 Za (by decide +kernel) aRp
def Zb:Nat:=eval%D Za
theorem aRr:Chain 13840 Zb:=glue 13824 Za Zb (by decide +kernel) aRq
def Zc:Nat:=eval%D Zb
theorem aRs:Chain 13856 Zc:=glue 13840 Zb Zc (by decide +kernel) aRr
def Zd:Nat:=eval%D Zc
theorem aRt:Chain 13872 Zd:=glue 13856 Zc Zd (by decide +kernel) aRs
def Ze:Nat:=eval%D Zd
theorem aRu:Chain 13888 Ze:=glue 13872 Zd Ze (by decide +kernel) aRt
def Zf:Nat:=eval%D Ze
theorem aRv:Chain 13904 Zf:=glue 13888 Ze Zf (by decide +kernel) aRu
def Zg:Nat:=eval%D Zf
theorem aRw:Chain 13920 Zg:=glue 13904 Zf Zg (by decide +kernel) aRv
def Zh:Nat:=eval%D Zg
theorem aRx:Chain 13936 Zh:=glue 13920 Zg Zh (by decide +kernel) aRw
def Zi:Nat:=eval%D Zh
theorem aRy:Chain 13952 Zi:=glue 13936 Zh Zi (by decide +kernel) aRx
def Zj:Nat:=eval%D Zi
theorem aRz:Chain 13968 Zj:=glue 13952 Zi Zj (by decide +kernel) aRy
def Zk:Nat:=eval%D Zj
theorem aRA:Chain 13984 Zk:=glue 13968 Zj Zk (by decide +kernel) aRz
def Zl:Nat:=eval%D Zk
theorem aRB:Chain 14000 Zl:=glue 13984 Zk Zl (by decide +kernel) aRA
def Zm:Nat:=eval%D Zl
theorem aRC:Chain 14016 Zm:=glue 14000 Zl Zm (by decide +kernel) aRB
def Zn:Nat:=eval%D Zm
theorem aRD:Chain 14032 Zn:=glue 14016 Zm Zn (by decide +kernel) aRC
def Zo:Nat:=eval%D Zn
theorem aRE:Chain 14048 Zo:=glue 14032 Zn Zo (by decide +kernel) aRD
def Zp:Nat:=eval%D Zo
theorem aRF:Chain 14064 Zp:=glue 14048 Zo Zp (by decide +kernel) aRE
def Zq:Nat:=eval%D Zp
theorem aRG:Chain 14080 Zq:=glue 14064 Zp Zq (by decide +kernel) aRF
def Zr:Nat:=eval%D Zq
theorem aRH:Chain 14096 Zr:=glue 14080 Zq Zr (by decide +kernel) aRG
def Zs:Nat:=eval%D Zr
theorem aRI:Chain 14112 Zs:=glue 14096 Zr Zs (by decide +kernel) aRH
def Zt:Nat:=eval%D Zs
theorem aRJ:Chain 14128 Zt:=glue 14112 Zs Zt (by decide +kernel) aRI
def Zu:Nat:=eval%D Zt
theorem aRK:Chain 14144 Zu:=glue 14128 Zt Zu (by decide +kernel) aRJ
def Zv:Nat:=eval%D Zu
theorem aRL:Chain 14160 Zv:=glue 14144 Zu Zv (by decide +kernel) aRK
def Zw:Nat:=eval%D Zv
theorem aRM:Chain 14176 Zw:=glue 14160 Zv Zw (by decide +kernel) aRL
def Zx:Nat:=eval%D Zw
theorem aRN:Chain 14192 Zx:=glue 14176 Zw Zx (by decide +kernel) aRM
def Zy:Nat:=eval%D Zx
theorem aRO:Chain 14208 Zy:=glue 14192 Zx Zy (by decide +kernel) aRN
def Zz:Nat:=eval%D Zy
theorem aRP:Chain 14224 Zz:=glue 14208 Zy Zz (by decide +kernel) aRO
def ZA:Nat:=eval%D Zz
theorem aRQ:Chain 14240 ZA:=glue 14224 Zz ZA (by decide +kernel) aRP
def ZB:Nat:=eval%D ZA
theorem aRR:Chain 14256 ZB:=glue 14240 ZA ZB (by decide +kernel) aRQ
def ZC:Nat:=eval%D ZB
theorem aRS:Chain 14272 ZC:=glue 14256 ZB ZC (by decide +kernel) aRR
def ZD:Nat:=eval%D ZC
theorem aRT:Chain 14288 ZD:=glue 14272 ZC ZD (by decide +kernel) aRS
def ZE:Nat:=eval%D ZD
theorem aRU:Chain 14304 ZE:=glue 14288 ZD ZE (by decide +kernel) aRT
def ZF:Nat:=eval%D ZE
theorem aRV:Chain 14320 ZF:=glue 14304 ZE ZF (by decide +kernel) aRU
def ZG:Nat:=eval%D ZF
theorem aRW:Chain 14336 ZG:=glue 14320 ZF ZG (by decide +kernel) aRV
def ZH:Nat:=eval%D ZG
theorem aRX:Chain 14352 ZH:=glue 14336 ZG ZH (by decide +kernel) aRW
def ZI:Nat:=eval%D ZH
theorem aRY:Chain 14368 ZI:=glue 14352 ZH ZI (by decide +kernel) aRX
def ZJ:Nat:=eval%D ZI
theorem aRZ:Chain 14384 ZJ:=glue 14368 ZI ZJ (by decide +kernel) aRY
def ZK:Nat:=eval%D ZJ
theorem aS0:Chain 14400 ZK:=glue 14384 ZJ ZK (by decide +kernel) aRZ
def ZL:Nat:=eval%D ZK
theorem aS1:Chain 14416 ZL:=glue 14400 ZK ZL (by decide +kernel) aS0
def ZM:Nat:=eval%D ZL
theorem aS2:Chain 14432 ZM:=glue 14416 ZL ZM (by decide +kernel) aS1
def ZN:Nat:=eval%D ZM
theorem aS3:Chain 14448 ZN:=glue 14432 ZM ZN (by decide +kernel) aS2
def ZO:Nat:=eval%D ZN
theorem aS4:Chain 14464 ZO:=glue 14448 ZN ZO (by decide +kernel) aS3
def ZP:Nat:=eval%D ZO
theorem aS5:Chain 14480 ZP:=glue 14464 ZO ZP (by decide +kernel) aS4
def ZQ:Nat:=eval%D ZP
theorem aS6:Chain 14496 ZQ:=glue 14480 ZP ZQ (by decide +kernel) aS5
def ZR:Nat:=eval%D ZQ
theorem aS7:Chain 14512 ZR:=glue 14496 ZQ ZR (by decide +kernel) aS6
def ZS:Nat:=eval%D ZR
theorem aS8:Chain 14528 ZS:=glue 14512 ZR ZS (by decide +kernel) aS7
def ZT:Nat:=eval%D ZS
theorem aS9:Chain 14544 ZT:=glue 14528 ZS ZT (by decide +kernel) aS8
def ZU:Nat:=eval%D ZT
theorem aSa:Chain 14560 ZU:=glue 14544 ZT ZU (by decide +kernel) aS9
def ZV:Nat:=eval%D ZU
theorem aSb:Chain 14576 ZV:=glue 14560 ZU ZV (by decide +kernel) aSa
def ZW:Nat:=eval%D ZV
theorem aSc:Chain 14592 ZW:=glue 14576 ZV ZW (by decide +kernel) aSb
def ZX:Nat:=eval%D ZW
theorem aSd:Chain 14608 ZX:=glue 14592 ZW ZX (by decide +kernel) aSc
def ZY:Nat:=eval%D ZX
theorem aSe:Chain 14624 ZY:=glue 14608 ZX ZY (by decide +kernel) aSd
def ZZ:Nat:=eval%D ZY
theorem aSf:Chain 14640 ZZ:=glue 14624 ZY ZZ (by decide +kernel) aSe
def a00:Nat:=eval%D ZZ
theorem aSg:Chain 14656 a00:=glue 14640 ZZ a00 (by decide +kernel) aSf
def a01:Nat:=eval%D a00
theorem aSh:Chain 14672 a01:=glue 14656 a00 a01 (by decide +kernel) aSg
def a02:Nat:=eval%D a01
theorem aSi:Chain 14688 a02:=glue 14672 a01 a02 (by decide +kernel) aSh
def a03:Nat:=eval%D a02
theorem aSj:Chain 14704 a03:=glue 14688 a02 a03 (by decide +kernel) aSi
def a04:Nat:=eval%D a03
theorem aSk:Chain 14720 a04:=glue 14704 a03 a04 (by decide +kernel) aSj
def a05:Nat:=eval%D a04
theorem aSl:Chain 14736 a05:=glue 14720 a04 a05 (by decide +kernel) aSk
def a06:Nat:=eval%D a05
theorem aSm:Chain 14752 a06:=glue 14736 a05 a06 (by decide +kernel) aSl
def a07:Nat:=eval%D a06
theorem aSn:Chain 14768 a07:=glue 14752 a06 a07 (by decide +kernel) aSm
def a08:Nat:=eval%D a07
theorem aSo:Chain 14784 a08:=glue 14768 a07 a08 (by decide +kernel) aSn
def a09:Nat:=eval%D a08
theorem aSp:Chain 14800 a09:=glue 14784 a08 a09 (by decide +kernel) aSo
def a0a:Nat:=eval%D a09
theorem aSq:Chain 14816 a0a:=glue 14800 a09 a0a (by decide +kernel) aSp
def a0b:Nat:=eval%D a0a
theorem aSr:Chain 14832 a0b:=glue 14816 a0a a0b (by decide +kernel) aSq
def a0c:Nat:=eval%D a0b
theorem aSs:Chain 14848 a0c:=glue 14832 a0b a0c (by decide +kernel) aSr
def a0d:Nat:=eval%D a0c
theorem aSt:Chain 14864 a0d:=glue 14848 a0c a0d (by decide +kernel) aSs
def a0e:Nat:=eval%D a0d
theorem aSu:Chain 14880 a0e:=glue 14864 a0d a0e (by decide +kernel) aSt
def a0f:Nat:=eval%D a0e
theorem aSv:Chain 14896 a0f:=glue 14880 a0e a0f (by decide +kernel) aSu
def a0g:Nat:=eval%D a0f
theorem aSw:Chain 14912 a0g:=glue 14896 a0f a0g (by decide +kernel) aSv
def a0h:Nat:=eval%D a0g
theorem aSx:Chain 14928 a0h:=glue 14912 a0g a0h (by decide +kernel) aSw
def a0i:Nat:=eval%D a0h
theorem aSy:Chain 14944 a0i:=glue 14928 a0h a0i (by decide +kernel) aSx
def a0j:Nat:=eval%D a0i
theorem aSz:Chain 14960 a0j:=glue 14944 a0i a0j (by decide +kernel) aSy
def a0k:Nat:=eval%D a0j
theorem aSA:Chain 14976 a0k:=glue 14960 a0j a0k (by decide +kernel) aSz
def a0l:Nat:=eval%D a0k
theorem aSB:Chain 14992 a0l:=glue 14976 a0k a0l (by decide +kernel) aSA
def a0m:Nat:=eval%D a0l
theorem aSC:Chain 15008 a0m:=glue 14992 a0l a0m (by decide +kernel) aSB
def a0n:Nat:=eval%D a0m
theorem aSD:Chain 15024 a0n:=glue 15008 a0m a0n (by decide +kernel) aSC
def a0o:Nat:=eval%D a0n
theorem aSE:Chain 15040 a0o:=glue 15024 a0n a0o (by decide +kernel) aSD
def a0p:Nat:=eval%D a0o
theorem aSF:Chain 15056 a0p:=glue 15040 a0o a0p (by decide +kernel) aSE
def a0q:Nat:=eval%D a0p
theorem aSG:Chain 15072 a0q:=glue 15056 a0p a0q (by decide +kernel) aSF
def a0r:Nat:=eval%D a0q
theorem aSH:Chain 15088 a0r:=glue 15072 a0q a0r (by decide +kernel) aSG
def a0s:Nat:=eval%D a0r
theorem aSI:Chain 15104 a0s:=glue 15088 a0r a0s (by decide +kernel) aSH
def a0t:Nat:=eval%D a0s
theorem aSJ:Chain 15120 a0t:=glue 15104 a0s a0t (by decide +kernel) aSI
def a0u:Nat:=eval%D a0t
theorem aSK:Chain 15136 a0u:=glue 15120 a0t a0u (by decide +kernel) aSJ
def a0v:Nat:=eval%D a0u
theorem aSL:Chain 15152 a0v:=glue 15136 a0u a0v (by decide +kernel) aSK
def a0w:Nat:=eval%D a0v
theorem aSM:Chain 15168 a0w:=glue 15152 a0v a0w (by decide +kernel) aSL
def a0x:Nat:=eval%D a0w
theorem aSN:Chain 15184 a0x:=glue 15168 a0w a0x (by decide +kernel) aSM
def a0y:Nat:=eval%D a0x
theorem aSO:Chain 15200 a0y:=glue 15184 a0x a0y (by decide +kernel) aSN
def a0z:Nat:=eval%D a0y
theorem aSP:Chain 15216 a0z:=glue 15200 a0y a0z (by decide +kernel) aSO
def a0A:Nat:=eval%D a0z
theorem aSQ:Chain 15232 a0A:=glue 15216 a0z a0A (by decide +kernel) aSP
def a0B:Nat:=eval%D a0A
theorem aSR:Chain 15248 a0B:=glue 15232 a0A a0B (by decide +kernel) aSQ
def a0C:Nat:=eval%D a0B
theorem aSS:Chain 15264 a0C:=glue 15248 a0B a0C (by decide +kernel) aSR
def a0D:Nat:=eval%D a0C
theorem aST:Chain 15280 a0D:=glue 15264 a0C a0D (by decide +kernel) aSS
def a0E:Nat:=eval%D a0D
theorem aSU:Chain 15296 a0E:=glue 15280 a0D a0E (by decide +kernel) aST
def a0F:Nat:=eval%D a0E
theorem aSV:Chain 15312 a0F:=glue 15296 a0E a0F (by decide +kernel) aSU
def a0G:Nat:=eval%D a0F
theorem aSW:Chain 15328 a0G:=glue 15312 a0F a0G (by decide +kernel) aSV
def a0H:Nat:=eval%D a0G
theorem aSX:Chain 15344 a0H:=glue 15328 a0G a0H (by decide +kernel) aSW
def a0I:Nat:=eval%D a0H
theorem aSY:Chain 15360 a0I:=glue 15344 a0H a0I (by decide +kernel) aSX
def a0J:Nat:=eval%D a0I
theorem aSZ:Chain 15376 a0J:=glue 15360 a0I a0J (by decide +kernel) aSY
def a0K:Nat:=eval%D a0J
theorem aT0:Chain 15392 a0K:=glue 15376 a0J a0K (by decide +kernel) aSZ
def a0L:Nat:=eval%D a0K
theorem aT1:Chain 15408 a0L:=glue 15392 a0K a0L (by decide +kernel) aT0
def a0M:Nat:=eval%D a0L
theorem aT2:Chain 15424 a0M:=glue 15408 a0L a0M (by decide +kernel) aT1
def a0N:Nat:=eval%D a0M
theorem aT3:Chain 15440 a0N:=glue 15424 a0M a0N (by decide +kernel) aT2
def a0O:Nat:=eval%D a0N
theorem aT4:Chain 15456 a0O:=glue 15440 a0N a0O (by decide +kernel) aT3
def a0P:Nat:=eval%D a0O
theorem aT5:Chain 15472 a0P:=glue 15456 a0O a0P (by decide +kernel) aT4
def a0Q:Nat:=eval%D a0P
theorem aT6:Chain 15488 a0Q:=glue 15472 a0P a0Q (by decide +kernel) aT5
def a0R:Nat:=eval%D a0Q
theorem aT7:Chain 15504 a0R:=glue 15488 a0Q a0R (by decide +kernel) aT6
def a0S:Nat:=eval%D a0R
theorem aT8:Chain 15520 a0S:=glue 15504 a0R a0S (by decide +kernel) aT7
def a0T:Nat:=eval%D a0S
theorem aT9:Chain 15536 a0T:=glue 15520 a0S a0T (by decide +kernel) aT8
def a0U:Nat:=eval%D a0T
theorem aTa:Chain 15552 a0U:=glue 15536 a0T a0U (by decide +kernel) aT9
def a0V:Nat:=eval%D a0U
theorem aTb:Chain 15568 a0V:=glue 15552 a0U a0V (by decide +kernel) aTa
def a0W:Nat:=eval%D a0V
theorem aTc:Chain 15584 a0W:=glue 15568 a0V a0W (by decide +kernel) aTb
def a0X:Nat:=eval%D a0W
theorem aTd:Chain 15600 a0X:=glue 15584 a0W a0X (by decide +kernel) aTc
def a0Y:Nat:=eval%D a0X
theorem aTe:Chain 15616 a0Y:=glue 15600 a0X a0Y (by decide +kernel) aTd
def a0Z:Nat:=eval%D a0Y
theorem aTf:Chain 15632 a0Z:=glue 15616 a0Y a0Z (by decide +kernel) aTe
def a1a:Nat:=eval%D a0Z
theorem aTg:Chain 15648 a1a:=glue 15632 a0Z a1a (by decide +kernel) aTf
def a1b:Nat:=eval%D a1a
theorem aTh:Chain 15664 a1b:=glue 15648 a1a a1b (by decide +kernel) aTg
def a1c:Nat:=eval%D a1b
theorem aTi:Chain 15680 a1c:=glue 15664 a1b a1c (by decide +kernel) aTh
def a1d:Nat:=eval%D a1c
theorem aTj:Chain 15696 a1d:=glue 15680 a1c a1d (by decide +kernel) aTi
def a1e:Nat:=eval%D a1d
theorem aTk:Chain 15712 a1e:=glue 15696 a1d a1e (by decide +kernel) aTj
def a1f:Nat:=eval%D a1e
theorem aTl:Chain 15728 a1f:=glue 15712 a1e a1f (by decide +kernel) aTk
def a1g:Nat:=eval%D a1f
theorem aTm:Chain 15744 a1g:=glue 15728 a1f a1g (by decide +kernel) aTl
def a1h:Nat:=eval%D a1g
theorem aTn:Chain 15760 a1h:=glue 15744 a1g a1h (by decide +kernel) aTm
def a1i:Nat:=eval%D a1h
theorem aTo:Chain 15776 a1i:=glue 15760 a1h a1i (by decide +kernel) aTn
def a1j:Nat:=eval%D a1i
theorem aTp:Chain 15792 a1j:=glue 15776 a1i a1j (by decide +kernel) aTo
def a1k:Nat:=eval%D a1j
theorem aTq:Chain 15808 a1k:=glue 15792 a1j a1k (by decide +kernel) aTp
def a1l:Nat:=eval%D a1k
theorem aTr:Chain 15824 a1l:=glue 15808 a1k a1l (by decide +kernel) aTq
def a1m:Nat:=eval%D a1l
theorem aTs:Chain 15840 a1m:=glue 15824 a1l a1m (by decide +kernel) aTr
def a1n:Nat:=eval%D a1m
theorem aTt:Chain 15856 a1n:=glue 15840 a1m a1n (by decide +kernel) aTs
def a1o:Nat:=eval%D a1n
theorem aTu:Chain 15872 a1o:=glue 15856 a1n a1o (by decide +kernel) aTt
def a1p:Nat:=eval%D a1o
theorem aTv:Chain 15888 a1p:=glue 15872 a1o a1p (by decide +kernel) aTu
def a1q:Nat:=eval%D a1p
theorem aTw:Chain 15904 a1q:=glue 15888 a1p a1q (by decide +kernel) aTv
def a1r:Nat:=eval%D a1q
theorem aTx:Chain 15920 a1r:=glue 15904 a1q a1r (by decide +kernel) aTw
def a1s:Nat:=eval%D a1r
theorem aTy:Chain 15936 a1s:=glue 15920 a1r a1s (by decide +kernel) aTx
def a1t:Nat:=eval%D a1s
theorem aTz:Chain 15952 a1t:=glue 15936 a1s a1t (by decide +kernel) aTy
def a1u:Nat:=eval%D a1t
theorem aTA:Chain 15968 a1u:=glue 15952 a1t a1u (by decide +kernel) aTz
def a1v:Nat:=eval%D a1u
theorem aTB:Chain 15984 a1v:=glue 15968 a1u a1v (by decide +kernel) aTA
def bl:Nat:=eval%D a1v
theorem a6K:Chain 16000 bl:=glue 15984 a1v bl (by decide +kernel) aTB
def bm:Nat:=eval%D bl
theorem a6L:Chain 16016 bm:=glue 16000 bl bm (by decide +kernel) a6K
def bn:Nat:=eval%D bm
theorem a6M:Chain 16032 bn:=glue 16016 bm bn (by decide +kernel) a6L
def bo:Nat:=eval%D bn
theorem a6N:Chain 16048 bo:=glue 16032 bn bo (by decide +kernel) a6M
def bq:Nat:=eval%D bo
theorem a6O:Chain 16064 bq:=glue 16048 bo bq (by decide +kernel) a6N
def br:Nat:=eval%D bq
theorem a6P:Chain 16080 br:=glue 16064 bq br (by decide +kernel) a6O
def bs:Nat:=eval%D br
theorem a6Q:Chain 16096 bs:=glue 16080 br bs (by decide +kernel) a6P
def bt:Nat:=eval%D bs
theorem a6R:Chain 16112 bt:=glue 16096 bs bt (by decide +kernel) a6Q
def bu:Nat:=eval%D bt
theorem a6S:Chain 16128 bu:=glue 16112 bt bu (by decide +kernel) a6R
def bw:Nat:=eval%D bu
theorem a6T:Chain 16144 bw:=glue 16128 bu bw (by decide +kernel) a6S
def bx:Nat:=eval%D bw
theorem a6U:Chain 16160 bx:=glue 16144 bw bx (by decide +kernel) a6T
def bz:Nat:=eval%D bx
theorem a6V:Chain 16176 bz:=glue 16160 bx bz (by decide +kernel) a6U
def bA:Nat:=eval%D bz
theorem a6W:Chain 16192 bA:=glue 16176 bz bA (by decide +kernel) a6V
def bB:Nat:=eval%D bA
theorem a6X:Chain 16208 bB:=glue 16192 bA bB (by decide +kernel) a6W
def bC:Nat:=eval%D bB
theorem a6Y:Chain 16224 bC:=glue 16208 bB bC (by decide +kernel) a6X
def bD:Nat:=eval%D bC
theorem a6Z:Chain 16240 bD:=glue 16224 bC bD (by decide +kernel) a6Y
def bE:Nat:=eval%D bD
theorem a7a:Chain 16256 bE:=glue 16240 bD bE (by decide +kernel) a6Z
def bF:Nat:=eval%D bE
theorem a7b:Chain 16272 bF:=glue 16256 bE bF (by decide +kernel) a7a
def bG:Nat:=eval%D bF
theorem a7c:Chain 16288 bG:=glue 16272 bF bG (by decide +kernel) a7b
def bH:Nat:=eval%D bG
theorem a7d:Chain 16304 bH:=glue 16288 bG bH (by decide +kernel) a7c
def bI:Nat:=eval%D bH
theorem a7e:Chain 16320 bI:=glue 16304 bH bI (by decide +kernel) a7d
def bJ:Nat:=eval%D bI
theorem a7f:Chain 16336 bJ:=glue 16320 bI bJ (by decide +kernel) a7e
def bK:Nat:=eval%D bJ
theorem a7g:Chain 16352 bK:=glue 16336 bJ bK (by decide +kernel) a7f
def bL:Nat:=eval%D bK
theorem a7h:Chain 16368 bL:=glue 16352 bK bL (by decide +kernel) a7g
def bO:Nat:=eval%D bL
theorem a7i:Chain 16384 bO:=glue 16368 bL bO (by decide +kernel) a7h
def bP:Nat:=eval%D bO
theorem a7j:Chain 16400 bP:=glue 16384 bO bP (by decide +kernel) a7i
def bQ:Nat:=eval%D bP
theorem a7k:Chain 16416 bQ:=glue 16400 bP bQ (by decide +kernel) a7j
def bR:Nat:=eval%D bQ
theorem a7l:Chain 16432 bR:=glue 16416 bQ bR (by decide +kernel) a7k
def bS:Nat:=eval%D bR
theorem a7m:Chain 16448 bS:=glue 16432 bR bS (by decide +kernel) a7l
def bT:Nat:=eval%D bS
theorem a7n:Chain 16464 bT:=glue 16448 bS bT (by decide +kernel) a7m
def bU:Nat:=eval%D bT
theorem a7o:Chain 16480 bU:=glue 16464 bT bU (by decide +kernel) a7n
def bV:Nat:=eval%D bU
theorem a7p:Chain 16496 bV:=glue 16480 bU bV (by decide +kernel) a7o
def bW:Nat:=eval%D bV
theorem a7q:Chain 16512 bW:=glue 16496 bV bW (by decide +kernel) a7p
def bX:Nat:=eval%D bW
theorem a7r:Chain 16528 bX:=glue 16512 bW bX (by decide +kernel) a7q
def bY:Nat:=eval%D bX
theorem a7s:Chain 16544 bY:=glue 16528 bX bY (by decide +kernel) a7r
def bZ:Nat:=eval%D bY
theorem a7t:Chain 16560 bZ:=glue 16544 bY bZ (by decide +kernel) a7s
def c1:Nat:=eval%D bZ
theorem a7u:Chain 16576 c1:=glue 16560 bZ c1 (by decide +kernel) a7t
def c2:Nat:=eval%D c1
theorem a7v:Chain 16592 c2:=glue 16576 c1 c2 (by decide +kernel) a7u
def c3:Nat:=eval%D c2
theorem a7w:Chain 16608 c3:=glue 16592 c2 c3 (by decide +kernel) a7v
def c4:Nat:=eval%D c3
theorem a7x:Chain 16624 c4:=glue 16608 c3 c4 (by decide +kernel) a7w
def c5:Nat:=eval%D c4
theorem a7y:Chain 16640 c5:=glue 16624 c4 c5 (by decide +kernel) a7x
def c6:Nat:=eval%D c5
theorem a7z:Chain 16656 c6:=glue 16640 c5 c6 (by decide +kernel) a7y
def c7:Nat:=eval%D c6
theorem a7A:Chain 16672 c7:=glue 16656 c6 c7 (by decide +kernel) a7z
def c8:Nat:=eval%D c7
theorem a7B:Chain 16688 c8:=glue 16672 c7 c8 (by decide +kernel) a7A
def c9:Nat:=eval%D c8
theorem a7C:Chain 16704 c9:=glue 16688 c8 c9 (by decide +kernel) a7B
def ca:Nat:=eval%D c9
theorem a7D:Chain 16720 ca:=glue 16704 c9 ca (by decide +kernel) a7C
def cb:Nat:=eval%D ca
theorem a7E:Chain 16736 cb:=glue 16720 ca cb (by decide +kernel) a7D
def cd:Nat:=eval%D cb
theorem a7F:Chain 16752 cd:=glue 16736 cb cd (by decide +kernel) a7E
def cf:Nat:=eval%D cd
theorem a7G:Chain 16768 cf:=glue 16752 cd cf (by decide +kernel) a7F
def ch:Nat:=eval%D cf
theorem a7H:Chain 16784 ch:=glue 16768 cf ch (by decide +kernel) a7G
def cj:Nat:=eval%D ch
theorem a7I:Chain 16800 cj:=glue 16784 ch cj (by decide +kernel) a7H
def ck:Nat:=eval%D cj
theorem a7J:Chain 16816 ck:=glue 16800 cj ck (by decide +kernel) a7I
def cm:Nat:=eval%D ck
theorem a7K:Chain 16832 cm:=glue 16816 ck cm (by decide +kernel) a7J
def cn:Nat:=eval%D cm
theorem a7L:Chain 16848 cn:=glue 16832 cm cn (by decide +kernel) a7K
def cp:Nat:=eval%D cn
theorem a7M:Chain 16864 cp:=glue 16848 cn cp (by decide +kernel) a7L
def cq:Nat:=eval%D cp
theorem a7N:Chain 16880 cq:=glue 16864 cp cq (by decide +kernel) a7M
def cr:Nat:=eval%D cq
theorem a7O:Chain 16896 cr:=glue 16880 cq cr (by decide +kernel) a7N
def ct:Nat:=eval%D cr
theorem a7P:Chain 16912 ct:=glue 16896 cr ct (by decide +kernel) a7O
def cu:Nat:=eval%D ct
theorem a7Q:Chain 16928 cu:=glue 16912 ct cu (by decide +kernel) a7P
def cv:Nat:=eval%D cu
theorem a7R:Chain 16944 cv:=glue 16928 cu cv (by decide +kernel) a7Q
def cw:Nat:=eval%D cv
theorem a7S:Chain 16960 cw:=glue 16944 cv cw (by decide +kernel) a7R
def cx:Nat:=eval%D cw
theorem a7T:Chain 16976 cx:=glue 16960 cw cx (by decide +kernel) a7S
def cy:Nat:=eval%D cx
theorem a7U:Chain 16992 cy:=glue 16976 cx cy (by decide +kernel) a7T
def cz:Nat:=eval%D cy
theorem a7V:Chain 17008 cz:=glue 16992 cy cz (by decide +kernel) a7U
def cA:Nat:=eval%D cz
theorem a7W:Chain 17024 cA:=glue 17008 cz cA (by decide +kernel) a7V
def cB:Nat:=eval%D cA
theorem a7X:Chain 17040 cB:=glue 17024 cA cB (by decide +kernel) a7W
def cC:Nat:=eval%D cB
theorem a7Y:Chain 17056 cC:=glue 17040 cB cC (by decide +kernel) a7X
def cD:Nat:=eval%D cC
theorem a7Z:Chain 17072 cD:=glue 17056 cC cD (by decide +kernel) a7Y
def cE:Nat:=eval%D cD
theorem a8a:Chain 17088 cE:=glue 17072 cD cE (by decide +kernel) a7Z
def cF:Nat:=eval%D cE
theorem a8b:Chain 17104 cF:=glue 17088 cE cF (by decide +kernel) a8a
def cG:Nat:=eval%D cF
theorem a8c:Chain 17120 cG:=glue 17104 cF cG (by decide +kernel) a8b
def cH:Nat:=eval%D cG
theorem a8d:Chain 17136 cH:=glue 17120 cG cH (by decide +kernel) a8c
def cI:Nat:=eval%D cH
theorem a8e:Chain 17152 cI:=glue 17136 cH cI (by decide +kernel) a8d
def cJ:Nat:=eval%D cI
theorem a8f:Chain 17168 cJ:=glue 17152 cI cJ (by decide +kernel) a8e
def cK:Nat:=eval%D cJ
theorem a8g:Chain 17184 cK:=glue 17168 cJ cK (by decide +kernel) a8f
def cL:Nat:=eval%D cK
theorem a8h:Chain 17200 cL:=glue 17184 cK cL (by decide +kernel) a8g
def cM:Nat:=eval%D cL
theorem a8i:Chain 17216 cM:=glue 17200 cL cM (by decide +kernel) a8h
def cN:Nat:=eval%D cM
theorem a8j:Chain 17232 cN:=glue 17216 cM cN (by decide +kernel) a8i
def cO:Nat:=eval%D cN
theorem a8k:Chain 17248 cO:=glue 17232 cN cO (by decide +kernel) a8j
def cP:Nat:=eval%D cO
theorem a8l:Chain 17264 cP:=glue 17248 cO cP (by decide +kernel) a8k
def cQ:Nat:=eval%D cP
theorem a8m:Chain 17280 cQ:=glue 17264 cP cQ (by decide +kernel) a8l
def cR:Nat:=eval%D cQ
theorem a8n:Chain 17296 cR:=glue 17280 cQ cR (by decide +kernel) a8m
def cS:Nat:=eval%D cR
theorem a8o:Chain 17312 cS:=glue 17296 cR cS (by decide +kernel) a8n
def cT:Nat:=eval%D cS
theorem a8p:Chain 17328 cT:=glue 17312 cS cT (by decide +kernel) a8o
def cU:Nat:=eval%D cT
theorem a8q:Chain 17344 cU:=glue 17328 cT cU (by decide +kernel) a8p
def cV:Nat:=eval%D cU
theorem a8r:Chain 17360 cV:=glue 17344 cU cV (by decide +kernel) a8q
def cW:Nat:=eval%D cV
theorem a8s:Chain 17376 cW:=glue 17360 cV cW (by decide +kernel) a8r
def cX:Nat:=eval%D cW
theorem a8t:Chain 17392 cX:=glue 17376 cW cX (by decide +kernel) a8s
def cY:Nat:=eval%D cX
theorem a8u:Chain 17408 cY:=glue 17392 cX cY (by decide +kernel) a8t
def cZ:Nat:=eval%D cY
theorem a8v:Chain 17424 cZ:=glue 17408 cY cZ (by decide +kernel) a8u
def d0:Nat:=eval%D cZ
theorem a8w:Chain 17440 d0:=glue 17424 cZ d0 (by decide +kernel) a8v
def d1:Nat:=eval%D d0
theorem a8x:Chain 17456 d1:=glue 17440 d0 d1 (by decide +kernel) a8w
def d2:Nat:=eval%D d1
theorem a8y:Chain 17472 d2:=glue 17456 d1 d2 (by decide +kernel) a8x
def d3:Nat:=eval%D d2
theorem a8z:Chain 17488 d3:=glue 17472 d2 d3 (by decide +kernel) a8y
def d4:Nat:=eval%D d3
theorem a8A:Chain 17504 d4:=glue 17488 d3 d4 (by decide +kernel) a8z
def d5:Nat:=eval%D d4
theorem a8B:Chain 17520 d5:=glue 17504 d4 d5 (by decide +kernel) a8A
def d6:Nat:=eval%D d5
theorem a8C:Chain 17536 d6:=glue 17520 d5 d6 (by decide +kernel) a8B
def d7:Nat:=eval%D d6
theorem a8D:Chain 17552 d7:=glue 17536 d6 d7 (by decide +kernel) a8C
def d8:Nat:=eval%D d7
theorem a8E:Chain 17568 d8:=glue 17552 d7 d8 (by decide +kernel) a8D
def d9:Nat:=eval%D d8
theorem a8F:Chain 17584 d9:=glue 17568 d8 d9 (by decide +kernel) a8E
def da:Nat:=eval%D d9
theorem a8G:Chain 17600 da:=glue 17584 d9 da (by decide +kernel) a8F
def db:Nat:=eval%D da
theorem a8H:Chain 17616 db:=glue 17600 da db (by decide +kernel) a8G
def dc:Nat:=eval%D db
theorem a8I:Chain 17632 dc:=glue 17616 db dc (by decide +kernel) a8H
def dd:Nat:=eval%D dc
theorem a8J:Chain 17648 dd:=glue 17632 dc dd (by decide +kernel) a8I
def de:Nat:=eval%D dd
theorem a8K:Chain 17664 de:=glue 17648 dd de (by decide +kernel) a8J
def df:Nat:=eval%D de
theorem a8L:Chain 17680 df:=glue 17664 de df (by decide +kernel) a8K
def dg:Nat:=eval%D df
theorem a8M:Chain 17696 dg:=glue 17680 df dg (by decide +kernel) a8L
def dh:Nat:=eval%D dg
theorem a8N:Chain 17712 dh:=glue 17696 dg dh (by decide +kernel) a8M
def di:Nat:=eval%D dh
theorem a8O:Chain 17728 di:=glue 17712 dh di (by decide +kernel) a8N
def dj:Nat:=eval%D di
theorem a8P:Chain 17744 dj:=glue 17728 di dj (by decide +kernel) a8O
def dk:Nat:=eval%D dj
theorem a8Q:Chain 17760 dk:=glue 17744 dj dk (by decide +kernel) a8P
def dm:Nat:=eval%D dk
theorem a8R:Chain 17776 dm:=glue 17760 dk dm (by decide +kernel) a8Q
def dn:Nat:=eval%D dm
theorem a8S:Chain 17792 dn:=glue 17776 dm dn (by decide +kernel) a8R
def dq:Nat:=eval%D dn
theorem a8T:Chain 17808 dq:=glue 17792 dn dq (by decide +kernel) a8S
def dr:Nat:=eval%D dq
theorem a8U:Chain 17824 dr:=glue 17808 dq dr (by decide +kernel) a8T
def ds:Nat:=eval%D dr
theorem a8V:Chain 17840 ds:=glue 17824 dr ds (by decide +kernel) a8U
def dt:Nat:=eval%D ds
theorem a8W:Chain 17856 dt:=glue 17840 ds dt (by decide +kernel) a8V
def du:Nat:=eval%D dt
theorem a8X:Chain 17872 du:=glue 17856 dt du (by decide +kernel) a8W
def dv:Nat:=eval%D du
theorem a8Y:Chain 17888 dv:=glue 17872 du dv (by decide +kernel) a8X
def dw:Nat:=eval%D dv
theorem a8Z:Chain 17904 dw:=glue 17888 dv dw (by decide +kernel) a8Y
def dx:Nat:=eval%D dw
theorem a9a:Chain 17920 dx:=glue 17904 dw dx (by decide +kernel) a8Z
def dy:Nat:=eval%D dx
theorem a9b:Chain 17936 dy:=glue 17920 dx dy (by decide +kernel) a9a
def dz:Nat:=eval%D dy
theorem a9c:Chain 17952 dz:=glue 17936 dy dz (by decide +kernel) a9b
def dA:Nat:=eval%D dz
theorem a9d:Chain 17968 dA:=glue 17952 dz dA (by decide +kernel) a9c
def dB:Nat:=eval%D dA
theorem a9e:Chain 17984 dB:=glue 17968 dA dB (by decide +kernel) a9d
def dC:Nat:=eval%D dB
theorem a9f:Chain 18000 dC:=glue 17984 dB dC (by decide +kernel) a9e
def dD:Nat:=eval%D dC
theorem a9g:Chain 18016 dD:=glue 18000 dC dD (by decide +kernel) a9f
def dE:Nat:=eval%D dD
theorem a9h:Chain 18032 dE:=glue 18016 dD dE (by decide +kernel) a9g
def dF:Nat:=eval%D dE
theorem a9i:Chain 18048 dF:=glue 18032 dE dF (by decide +kernel) a9h
def dG:Nat:=eval%D dF
theorem a9j:Chain 18064 dG:=glue 18048 dF dG (by decide +kernel) a9i
def dH:Nat:=eval%D dG
theorem a9k:Chain 18080 dH:=glue 18064 dG dH (by decide +kernel) a9j
def dI:Nat:=eval%D dH
theorem a9l:Chain 18096 dI:=glue 18080 dH dI (by decide +kernel) a9k
def dJ:Nat:=eval%D dI
theorem a9m:Chain 18112 dJ:=glue 18096 dI dJ (by decide +kernel) a9l
def dK:Nat:=eval%D dJ
theorem a9n:Chain 18128 dK:=glue 18112 dJ dK (by decide +kernel) a9m
def dL:Nat:=eval%D dK
theorem a9o:Chain 18144 dL:=glue 18128 dK dL (by decide +kernel) a9n
def dM:Nat:=eval%D dL
theorem a9p:Chain 18160 dM:=glue 18144 dL dM (by decide +kernel) a9o
def dN:Nat:=eval%D dM
theorem a9q:Chain 18176 dN:=glue 18160 dM dN (by decide +kernel) a9p
def dO:Nat:=eval%D dN
theorem a9r:Chain 18192 dO:=glue 18176 dN dO (by decide +kernel) a9q
def dP:Nat:=eval%D dO
theorem a9s:Chain 18208 dP:=glue 18192 dO dP (by decide +kernel) a9r
def dQ:Nat:=eval%D dP
theorem a9t:Chain 18224 dQ:=glue 18208 dP dQ (by decide +kernel) a9s
def dR:Nat:=eval%D dQ
theorem a9u:Chain 18240 dR:=glue 18224 dQ dR (by decide +kernel) a9t
def dS:Nat:=eval%D dR
theorem a9v:Chain 18256 dS:=glue 18240 dR dS (by decide +kernel) a9u
def dT:Nat:=eval%D dS
theorem a9w:Chain 18272 dT:=glue 18256 dS dT (by decide +kernel) a9v
def dU:Nat:=eval%D dT
theorem a9x:Chain 18288 dU:=glue 18272 dT dU (by decide +kernel) a9w
def dV:Nat:=eval%D dU
theorem a9y:Chain 18304 dV:=glue 18288 dU dV (by decide +kernel) a9x
def dW:Nat:=eval%D dV
theorem a9z:Chain 18320 dW:=glue 18304 dV dW (by decide +kernel) a9y
def dX:Nat:=eval%D dW
theorem a9A:Chain 18336 dX:=glue 18320 dW dX (by decide +kernel) a9z
def dY:Nat:=eval%D dX
theorem a9B:Chain 18352 dY:=glue 18336 dX dY (by decide +kernel) a9A
def dZ:Nat:=eval%D dY
theorem a9C:Chain 18368 dZ:=glue 18352 dY dZ (by decide +kernel) a9B
def e3:Nat:=eval%D dZ
theorem a9D:Chain 18384 e3:=glue 18368 dZ e3 (by decide +kernel) a9C
def e4:Nat:=eval%D e3
theorem a9E:Chain 18400 e4:=glue 18384 e3 e4 (by decide +kernel) a9D
def e5:Nat:=eval%D e4
theorem a9F:Chain 18416 e5:=glue 18400 e4 e5 (by decide +kernel) a9E
def e6:Nat:=eval%D e5
theorem a9G:Chain 18432 e6:=glue 18416 e5 e6 (by decide +kernel) a9F
def e7:Nat:=eval%D e6
theorem a9H:Chain 18448 e7:=glue 18432 e6 e7 (by decide +kernel) a9G
def e8:Nat:=eval%D e7
theorem a9I:Chain 18464 e8:=glue 18448 e7 e8 (by decide +kernel) a9H
def e9:Nat:=eval%D e8
theorem a9J:Chain 18480 e9:=glue 18464 e8 e9 (by decide +kernel) a9I
def ea:Nat:=eval%D e9
theorem a9K:Chain 18496 ea:=glue 18480 e9 ea (by decide +kernel) a9J
def eb:Nat:=eval%D ea
theorem a9L:Chain 18512 eb:=glue 18496 ea eb (by decide +kernel) a9K
def ec:Nat:=eval%D eb
theorem a9M:Chain 18528 ec:=glue 18512 eb ec (by decide +kernel) a9L
def ed:Nat:=eval%D ec
theorem a9N:Chain 18544 ed:=glue 18528 ec ed (by decide +kernel) a9M
def ee:Nat:=eval%D ed
theorem a9O:Chain 18560 ee:=glue 18544 ed ee (by decide +kernel) a9N
def ef:Nat:=eval%D ee
theorem a9P:Chain 18576 ef:=glue 18560 ee ef (by decide +kernel) a9O
def eg:Nat:=eval%D ef
theorem a9Q:Chain 18592 eg:=glue 18576 ef eg (by decide +kernel) a9P
def eh:Nat:=eval%D eg
theorem a9R:Chain 18608 eh:=glue 18592 eg eh (by decide +kernel) a9Q
def ei:Nat:=eval%D eh
theorem a9S:Chain 18624 ei:=glue 18608 eh ei (by decide +kernel) a9R
def ej:Nat:=eval%D ei
theorem a9T:Chain 18640 ej:=glue 18624 ei ej (by decide +kernel) a9S
def ek:Nat:=eval%D ej
theorem a9U:Chain 18656 ek:=glue 18640 ej ek (by decide +kernel) a9T
def el:Nat:=eval%D ek
theorem a9V:Chain 18672 el:=glue 18656 ek el (by decide +kernel) a9U
def en:Nat:=eval%D el
theorem a9W:Chain 18688 en:=glue 18672 el en (by decide +kernel) a9V
def eo:Nat:=eval%D en
theorem a9X:Chain 18704 eo:=glue 18688 en eo (by decide +kernel) a9W
def ep:Nat:=eval%D eo
theorem a9Y:Chain 18720 ep:=glue 18704 eo ep (by decide +kernel) a9X
def er:Nat:=eval%D ep
theorem a9Z:Chain 18736 er:=glue 18720 ep er (by decide +kernel) a9Y
def es:Nat:=eval%D er
theorem aa0:Chain 18752 es:=glue 18736 er es (by decide +kernel) a9Z
def et:Nat:=eval%D es
theorem aa1:Chain 18768 et:=glue 18752 es et (by decide +kernel) aa0
def eu:Nat:=eval%D et
theorem aa2:Chain 18784 eu:=glue 18768 et eu (by decide +kernel) aa1
def ew:Nat:=eval%D eu
theorem aa3:Chain 18800 ew:=glue 18784 eu ew (by decide +kernel) aa2
def ey:Nat:=eval%D ew
theorem aa4:Chain 18816 ey:=glue 18800 ew ey (by decide +kernel) aa3
def ez:Nat:=eval%D ey
theorem aa5:Chain 18832 ez:=glue 18816 ey ez (by decide +kernel) aa4
def eA:Nat:=eval%D ez
theorem aa6:Chain 18848 eA:=glue 18832 ez eA (by decide +kernel) aa5
def eB:Nat:=eval%D eA
theorem aa7:Chain 18864 eB:=glue 18848 eA eB (by decide +kernel) aa6
def eC:Nat:=eval%D eB
theorem aa8:Chain 18880 eC:=glue 18864 eB eC (by decide +kernel) aa7
def eD:Nat:=eval%D eC
theorem aa9:Chain 18896 eD:=glue 18880 eC eD (by decide +kernel) aa8
def eE:Nat:=eval%D eD
theorem aaa:Chain 18912 eE:=glue 18896 eD eE (by decide +kernel) aa9
def eF:Nat:=eval%D eE
theorem aab:Chain 18928 eF:=glue 18912 eE eF (by decide +kernel) aaa
def eG:Nat:=eval%D eF
theorem aac:Chain 18944 eG:=glue 18928 eF eG (by decide +kernel) aab
def eH:Nat:=eval%D eG
theorem aad:Chain 18960 eH:=glue 18944 eG eH (by decide +kernel) aac
def eI:Nat:=eval%D eH
theorem aae:Chain 18976 eI:=glue 18960 eH eI (by decide +kernel) aad
def eJ:Nat:=eval%D eI
theorem aaf:Chain 18992 eJ:=glue 18976 eI eJ (by decide +kernel) aae
def eK:Nat:=eval%D eJ
theorem aag:Chain 19008 eK:=glue 18992 eJ eK (by decide +kernel) aaf
def eL:Nat:=eval%D eK
theorem aah:Chain 19024 eL:=glue 19008 eK eL (by decide +kernel) aag
def eM:Nat:=eval%D eL
theorem aai:Chain 19040 eM:=glue 19024 eL eM (by decide +kernel) aah
def eN:Nat:=eval%D eM
theorem aaj:Chain 19056 eN:=glue 19040 eM eN (by decide +kernel) aai
def eO:Nat:=eval%D eN
theorem aak:Chain 19072 eO:=glue 19056 eN eO (by decide +kernel) aaj
def eP:Nat:=eval%D eO
theorem aal:Chain 19088 eP:=glue 19072 eO eP (by decide +kernel) aak
def eQ:Nat:=eval%D eP
theorem aam:Chain 19104 eQ:=glue 19088 eP eQ (by decide +kernel) aal
def eR:Nat:=eval%D eQ
theorem aan:Chain 19120 eR:=glue 19104 eQ eR (by decide +kernel) aam
def eS:Nat:=eval%D eR
theorem aao:Chain 19136 eS:=glue 19120 eR eS (by decide +kernel) aan
def eT:Nat:=eval%D eS
theorem aap:Chain 19152 eT:=glue 19136 eS eT (by decide +kernel) aao
def eU:Nat:=eval%D eT
theorem aaq:Chain 19168 eU:=glue 19152 eT eU (by decide +kernel) aap
def eV:Nat:=eval%D eU
theorem aar:Chain 19184 eV:=glue 19168 eU eV (by decide +kernel) aaq
def eW:Nat:=eval%D eV
theorem aas:Chain 19200 eW:=glue 19184 eV eW (by decide +kernel) aar
def eX:Nat:=eval%D eW
theorem aat:Chain 19216 eX:=glue 19200 eW eX (by decide +kernel) aas
def eY:Nat:=eval%D eX
theorem aau:Chain 19232 eY:=glue 19216 eX eY (by decide +kernel) aat
def eZ:Nat:=eval%D eY
theorem aav:Chain 19248 eZ:=glue 19232 eY eZ (by decide +kernel) aau
def f0:Nat:=eval%D eZ
theorem aaw:Chain 19264 f0:=glue 19248 eZ f0 (by decide +kernel) aav
def f1:Nat:=eval%D f0
theorem aax:Chain 19280 f1:=glue 19264 f0 f1 (by decide +kernel) aaw
def f2:Nat:=eval%D f1
theorem aay:Chain 19296 f2:=glue 19280 f1 f2 (by decide +kernel) aax
def f3:Nat:=eval%D f2
theorem aaz:Chain 19312 f3:=glue 19296 f2 f3 (by decide +kernel) aay
def f4:Nat:=eval%D f3
theorem aaA:Chain 19328 f4:=glue 19312 f3 f4 (by decide +kernel) aaz
def f5:Nat:=eval%D f4
theorem aaB:Chain 19344 f5:=glue 19328 f4 f5 (by decide +kernel) aaA
def f6:Nat:=eval%D f5
theorem aaC:Chain 19360 f6:=glue 19344 f5 f6 (by decide +kernel) aaB
def f7:Nat:=eval%D f6
theorem aaD:Chain 19376 f7:=glue 19360 f6 f7 (by decide +kernel) aaC
def f8:Nat:=eval%D f7
theorem aaE:Chain 19392 f8:=glue 19376 f7 f8 (by decide +kernel) aaD
def f9:Nat:=eval%D f8
theorem aaF:Chain 19408 f9:=glue 19392 f8 f9 (by decide +kernel) aaE
def fb:Nat:=eval%D f9
theorem aaG:Chain 19424 fb:=glue 19408 f9 fb (by decide +kernel) aaF
def fc:Nat:=eval%D fb
theorem aaH:Chain 19440 fc:=glue 19424 fb fc (by decide +kernel) aaG
def fe:Nat:=eval%D fc
theorem aaI:Chain 19456 fe:=glue 19440 fc fe (by decide +kernel) aaH
def ff:Nat:=eval%D fe
theorem aaJ:Chain 19472 ff:=glue 19456 fe ff (by decide +kernel) aaI
def fh:Nat:=eval%D ff
theorem aaK:Chain 19488 fh:=glue 19472 ff fh (by decide +kernel) aaJ
def fi:Nat:=eval%D fh
theorem aaL:Chain 19504 fi:=glue 19488 fh fi (by decide +kernel) aaK
def fj:Nat:=eval%D fi
theorem aaM:Chain 19520 fj:=glue 19504 fi fj (by decide +kernel) aaL
def fk:Nat:=eval%D fj
theorem aaN:Chain 19536 fk:=glue 19520 fj fk (by decide +kernel) aaM
def fl:Nat:=eval%D fk
theorem aaO:Chain 19552 fl:=glue 19536 fk fl (by decide +kernel) aaN
def fm:Nat:=eval%D fl
theorem aaP:Chain 19568 fm:=glue 19552 fl fm (by decide +kernel) aaO
def fo:Nat:=eval%D fm
theorem aaQ:Chain 19584 fo:=glue 19568 fm fo (by decide +kernel) aaP
def fp:Nat:=eval%D fo
theorem aaR:Chain 19600 fp:=glue 19584 fo fp (by decide +kernel) aaQ
def fq:Nat:=eval%D fp
theorem aaS:Chain 19616 fq:=glue 19600 fp fq (by decide +kernel) aaR
def ft:Nat:=eval%D fq
theorem aaT:Chain 19632 ft:=glue 19616 fq ft (by decide +kernel) aaS
def fu:Nat:=eval%D ft
theorem aaU:Chain 19648 fu:=glue 19632 ft fu (by decide +kernel) aaT
def fv:Nat:=eval%D fu
theorem aaV:Chain 19664 fv:=glue 19648 fu fv (by decide +kernel) aaU
def fw:Nat:=eval%D fv
theorem aaW:Chain 19680 fw:=glue 19664 fv fw (by decide +kernel) aaV
def fx:Nat:=eval%D fw
theorem aaX:Chain 19696 fx:=glue 19680 fw fx (by decide +kernel) aaW
def fy:Nat:=eval%D fx
theorem aaY:Chain 19712 fy:=glue 19696 fx fy (by decide +kernel) aaX
def fA:Nat:=eval%D fy
theorem aaZ:Chain 19728 fA:=glue 19712 fy fA (by decide +kernel) aaY
def fB:Nat:=eval%D fA
theorem ab0:Chain 19744 fB:=glue 19728 fA fB (by decide +kernel) aaZ
def fC:Nat:=eval%D fB
theorem ab1:Chain 19760 fC:=glue 19744 fB fC (by decide +kernel) ab0
def fD:Nat:=eval%D fC
theorem ab2:Chain 19776 fD:=glue 19760 fC fD (by decide +kernel) ab1
def fE:Nat:=eval%D fD
theorem ab3:Chain 19792 fE:=glue 19776 fD fE (by decide +kernel) ab2
def fF:Nat:=eval%D fE
theorem ab4:Chain 19808 fF:=glue 19792 fE fF (by decide +kernel) ab3
def fG:Nat:=eval%D fF
theorem ab5:Chain 19824 fG:=glue 19808 fF fG (by decide +kernel) ab4
def fH:Nat:=eval%D fG
theorem ab6:Chain 19840 fH:=glue 19824 fG fH (by decide +kernel) ab5
def fI:Nat:=eval%D fH
theorem ab7:Chain 19856 fI:=glue 19840 fH fI (by decide +kernel) ab6
def fJ:Nat:=eval%D fI
theorem ab8:Chain 19872 fJ:=glue 19856 fI fJ (by decide +kernel) ab7
def fK:Nat:=eval%D fJ
theorem ab9:Chain 19888 fK:=glue 19872 fJ fK (by decide +kernel) ab8
def fL:Nat:=eval%D fK
theorem aba:Chain 19904 fL:=glue 19888 fK fL (by decide +kernel) ab9
def fM:Nat:=eval%D fL
theorem abb:Chain 19920 fM:=glue 19904 fL fM (by decide +kernel) aba
def fN:Nat:=eval%D fM
theorem abd:Chain 19936 fN:=glue 19920 fM fN (by decide +kernel) abb
def fO:Nat:=eval%D fN
theorem abe:Chain 19952 fO:=glue 19936 fN fO (by decide +kernel) abd
def fP:Nat:=eval%D fO
theorem abf:Chain 19968 fP:=glue 19952 fO fP (by decide +kernel) abe
def fQ:Nat:=eval%D fP
theorem abg:Chain 19984 fQ:=glue 19968 fP fQ (by decide +kernel) abf
def fR:Nat:=eval%D fQ
theorem abh:Chain 20000 fR:=glue 19984 fQ fR (by decide +kernel) abg
def fS:Nat:=eval%D fR
theorem abi:Chain 20016 fS:=glue 20000 fR fS (by decide +kernel) abh
def fT:Nat:=eval%D fS
theorem abj:Chain 20032 fT:=glue 20016 fS fT (by decide +kernel) abi
def fU:Nat:=eval%D fT
theorem abk:Chain 20048 fU:=glue 20032 fT fU (by decide +kernel) abj
def fW:Nat:=eval%D fU
theorem abl:Chain 20064 fW:=glue 20048 fU fW (by decide +kernel) abk
def fX:Nat:=eval%D fW
theorem abm:Chain 20080 fX:=glue 20064 fW fX (by decide +kernel) abl
def fY:Nat:=eval%D fX
theorem abn:Chain 20096 fY:=glue 20080 fX fY (by decide +kernel) abm
def fZ:Nat:=eval%D fY
theorem abo:Chain 20112 fZ:=glue 20096 fY fZ (by decide +kernel) abn
def g0:Nat:=eval%D fZ
theorem abp:Chain 20128 g0:=glue 20112 fZ g0 (by decide +kernel) abo
def g1:Nat:=eval%D g0
theorem abq:Chain 20144 g1:=glue 20128 g0 g1 (by decide +kernel) abp
def g2:Nat:=eval%D g1
theorem abr:Chain 20160 g2:=glue 20144 g1 g2 (by decide +kernel) abq
def g3:Nat:=eval%D g2
theorem abt:Chain 20176 g3:=glue 20160 g2 g3 (by decide +kernel) abr
def g4:Nat:=eval%D g3
theorem abu:Chain 20192 g4:=glue 20176 g3 g4 (by decide +kernel) abt
def g5:Nat:=eval%D g4
theorem abv:Chain 20208 g5:=glue 20192 g4 g5 (by decide +kernel) abu
def g6:Nat:=eval%D g5
theorem abw:Chain 20224 g6:=glue 20208 g5 g6 (by decide +kernel) abv
def g7:Nat:=eval%D g6
theorem abx:Chain 20240 g7:=glue 20224 g6 g7 (by decide +kernel) abw
def g8:Nat:=eval%D g7
theorem aby:Chain 20256 g8:=glue 20240 g7 g8 (by decide +kernel) abx
def g9:Nat:=eval%D g8
theorem abz:Chain 20272 g9:=glue 20256 g8 g9 (by decide +kernel) aby
def ga:Nat:=eval%D g9
theorem abA:Chain 20288 ga:=glue 20272 g9 ga (by decide +kernel) abz
def gb:Nat:=eval%D ga
theorem abB:Chain 20304 gb:=glue 20288 ga gb (by decide +kernel) abA
def gd:Nat:=eval%D gb
theorem abC:Chain 20320 gd:=glue 20304 gb gd (by decide +kernel) abB
def gf:Nat:=eval%D gd
theorem abD:Chain 20336 gf:=glue 20320 gd gf (by decide +kernel) abC
def gg:Nat:=eval%D gf
theorem abE:Chain 20352 gg:=glue 20336 gf gg (by decide +kernel) abD
def gh:Nat:=eval%D gg
theorem abF:Chain 20368 gh:=glue 20352 gg gh (by decide +kernel) abE
def gj:Nat:=eval%D gh
theorem abG:Chain 20384 gj:=glue 20368 gh gj (by decide +kernel) abF
def gk:Nat:=eval%D gj
theorem abH:Chain 20400 gk:=glue 20384 gj gk (by decide +kernel) abG
def gl:Nat:=eval%D gk
theorem abI:Chain 20416 gl:=glue 20400 gk gl (by decide +kernel) abH
def gm:Nat:=eval%D gl
theorem abJ:Chain 20432 gm:=glue 20416 gl gm (by decide +kernel) abI
def gn:Nat:=eval%D gm
theorem abK:Chain 20448 gn:=glue 20432 gm gn (by decide +kernel) abJ
def gp:Nat:=eval%D gn
theorem abL:Chain 20464 gp:=glue 20448 gn gp (by decide +kernel) abK
def gq:Nat:=eval%D gp
theorem abM:Chain 20480 gq:=glue 20464 gp gq (by decide +kernel) abL
def gr:Nat:=eval%D gq
theorem abN:Chain 20496 gr:=glue 20480 gq gr (by decide +kernel) abM
def gs:Nat:=eval%D gr
theorem abO:Chain 20512 gs:=glue 20496 gr gs (by decide +kernel) abN
def gu:Nat:=eval%D gs
theorem abP:Chain 20528 gu:=glue 20512 gs gu (by decide +kernel) abO
def gv:Nat:=eval%D gu
theorem abQ:Chain 20544 gv:=glue 20528 gu gv (by decide +kernel) abP
def gw:Nat:=eval%D gv
theorem abR:Chain 20560 gw:=glue 20544 gv gw (by decide +kernel) abQ
def gx:Nat:=eval%D gw
theorem abS:Chain 20576 gx:=glue 20560 gw gx (by decide +kernel) abR
def gy:Nat:=eval%D gx
theorem abT:Chain 20592 gy:=glue 20576 gx gy (by decide +kernel) abS
def gz:Nat:=eval%D gy
theorem abU:Chain 20608 gz:=glue 20592 gy gz (by decide +kernel) abT
def gA:Nat:=eval%D gz
theorem abV:Chain 20624 gA:=glue 20608 gz gA (by decide +kernel) abU
def gB:Nat:=eval%D gA
theorem abW:Chain 20640 gB:=glue 20624 gA gB (by decide +kernel) abV
def gC:Nat:=eval%D gB
theorem abX:Chain 20656 gC:=glue 20640 gB gC (by decide +kernel) abW
def gD:Nat:=eval%D gC
theorem abY:Chain 20672 gD:=glue 20656 gC gD (by decide +kernel) abX
def gE:Nat:=eval%D gD
theorem abZ:Chain 20688 gE:=glue 20672 gD gE (by decide +kernel) abY
def gF:Nat:=eval%D gE
theorem ac0:Chain 20704 gF:=glue 20688 gE gF (by decide +kernel) abZ
def gG:Nat:=eval%D gF
theorem ac1:Chain 20720 gG:=glue 20704 gF gG (by decide +kernel) ac0
def gH:Nat:=eval%D gG
theorem ac2:Chain 20736 gH:=glue 20720 gG gH (by decide +kernel) ac1
def gI:Nat:=eval%D gH
theorem ac3:Chain 20752 gI:=glue 20736 gH gI (by decide +kernel) ac2
def gJ:Nat:=eval%D gI
theorem ac4:Chain 20768 gJ:=glue 20752 gI gJ (by decide +kernel) ac3
def gK:Nat:=eval%D gJ
theorem ac5:Chain 20784 gK:=glue 20768 gJ gK (by decide +kernel) ac4
def gL:Nat:=eval%D gK
theorem ac6:Chain 20800 gL:=glue 20784 gK gL (by decide +kernel) ac5
def gM:Nat:=eval%D gL
theorem ac7:Chain 20816 gM:=glue 20800 gL gM (by decide +kernel) ac6
def gN:Nat:=eval%D gM
theorem ac8:Chain 20832 gN:=glue 20816 gM gN (by decide +kernel) ac7
def gO:Nat:=eval%D gN
theorem ac9:Chain 20848 gO:=glue 20832 gN gO (by decide +kernel) ac8
def gP:Nat:=eval%D gO
theorem aca:Chain 20864 gP:=glue 20848 gO gP (by decide +kernel) ac9
def gQ:Nat:=eval%D gP
theorem acb:Chain 20880 gQ:=glue 20864 gP gQ (by decide +kernel) aca
def gR:Nat:=eval%D gQ
theorem acd:Chain 20896 gR:=glue 20880 gQ gR (by decide +kernel) acb
def gS:Nat:=eval%D gR
theorem ace:Chain 20912 gS:=glue 20896 gR gS (by decide +kernel) acd
def gT:Nat:=eval%D gS
theorem acf:Chain 20928 gT:=glue 20912 gS gT (by decide +kernel) ace
def gU:Nat:=eval%D gT
theorem acg:Chain 20944 gU:=glue 20928 gT gU (by decide +kernel) acf
def gV:Nat:=eval%D gU
theorem ach:Chain 20960 gV:=glue 20944 gU gV (by decide +kernel) acg
def gW:Nat:=eval%D gV
theorem aci:Chain 20976 gW:=glue 20960 gV gW (by decide +kernel) ach
def gX:Nat:=eval%D gW
theorem acj:Chain 20992 gX:=glue 20976 gW gX (by decide +kernel) aci
def gY:Nat:=eval%D gX
theorem acn:Chain 21008 gY:=glue 20992 gX gY (by decide +kernel) acj
def gZ:Nat:=eval%D gY
theorem aco:Chain 21024 gZ:=glue 21008 gY gZ (by decide +kernel) acn
def h4:Nat:=eval%D gZ
theorem acp:Chain 21040 h4:=glue 21024 gZ h4 (by decide +kernel) aco
def h5:Nat:=eval%D h4
theorem acq:Chain 21056 h5:=glue 21040 h4 h5 (by decide +kernel) acp
def h6:Nat:=eval%D h5
theorem acr:Chain 21072 h6:=glue 21056 h5 h6 (by decide +kernel) acq
def h7:Nat:=eval%D h6
theorem acs:Chain 21088 h7:=glue 21072 h6 h7 (by decide +kernel) acr
def h8:Nat:=eval%D h7
theorem acu:Chain 21104 h8:=glue 21088 h7 h8 (by decide +kernel) acs
def hB:Nat:=eval%D h8
theorem acv:Chain 21120 hB:=glue 21104 h8 hB (by decide +kernel) acu
def hC:Nat:=eval%D hB
theorem acw:Chain 21136 hC:=glue 21120 hB hC (by decide +kernel) acv
def hF:Nat:=eval%D hC
theorem acx:Chain 21152 hF:=glue 21136 hC hF (by decide +kernel) acw
def hH:Nat:=eval%D hF
theorem acy:Chain 21168 hH:=glue 21152 hF hH (by decide +kernel) acx
def hJ:Nat:=eval%D hH
theorem acz:Chain 21184 hJ:=glue 21168 hH hJ (by decide +kernel) acy
def hM:Nat:=eval%D hJ
theorem acA:Chain 21200 hM:=glue 21184 hJ hM (by decide +kernel) acz
def hO:Nat:=eval%D hM
theorem acB:Chain 21216 hO:=glue 21200 hM hO (by decide +kernel) acA
def hQ:Nat:=eval%D hO
theorem acC:Chain 21232 hQ:=glue 21216 hO hQ (by decide +kernel) acB
def hS:Nat:=eval%D hQ
theorem acD:Chain 21248 hS:=glue 21232 hQ hS (by decide +kernel) acC
def hU:Nat:=eval%D hS
theorem acE:Chain 21264 hU:=glue 21248 hS hU (by decide +kernel) acD
def hV:Nat:=eval%D hU
theorem acF:Chain 21280 hV:=glue 21264 hU hV (by decide +kernel) acE
def hX:Nat:=eval%D hV
theorem acG:Chain 21296 hX:=glue 21280 hV hX (by decide +kernel) acF
def hY:Nat:=eval%D hX
theorem acH:Chain 21312 hY:=glue 21296 hX hY (by decide +kernel) acG
def hZ:Nat:=eval%D hY
theorem acI:Chain 21328 hZ:=glue 21312 hY hZ (by decide +kernel) acH
def i0:Nat:=eval%D hZ
theorem acJ:Chain 21344 i0:=glue 21328 hZ i0 (by decide +kernel) acI
def i1:Nat:=eval%D i0
theorem acK:Chain 21360 i1:=glue 21344 i0 i1 (by decide +kernel) acJ
def i2:Nat:=eval%D i1
theorem acL:Chain 21376 i2:=glue 21360 i1 i2 (by decide +kernel) acK
def i3:Nat:=eval%D i2
theorem acM:Chain 21392 i3:=glue 21376 i2 i3 (by decide +kernel) acL
def i4:Nat:=eval%D i3
theorem acN:Chain 21408 i4:=glue 21392 i3 i4 (by decide +kernel) acM
def i5:Nat:=eval%D i4
theorem acO:Chain 21424 i5:=glue 21408 i4 i5 (by decide +kernel) acN
def i6:Nat:=eval%D i5
theorem acP:Chain 21440 i6:=glue 21424 i5 i6 (by decide +kernel) acO
def i7:Nat:=eval%D i6
theorem acQ:Chain 21456 i7:=glue 21440 i6 i7 (by decide +kernel) acP
def i8:Nat:=eval%D i7
theorem acR:Chain 21472 i8:=glue 21456 i7 i8 (by decide +kernel) acQ
def i9:Nat:=eval%D i8
theorem acS:Chain 21488 i9:=glue 21472 i8 i9 (by decide +kernel) acR
def ia:Nat:=eval%D i9
theorem acT:Chain 21504 ia:=glue 21488 i9 ia (by decide +kernel) acS
def ib:Nat:=eval%D ia
theorem acU:Chain 21520 ib:=glue 21504 ia ib (by decide +kernel) acT
def ic:Nat:=eval%D ib
theorem acV:Chain 21536 ic:=glue 21520 ib ic (by decide +kernel) acU
def ie:Nat:=eval%D ic
theorem acW:Chain 21552 ie:=glue 21536 ic ie (by decide +kernel) acV
def ig:Nat:=eval%D ie
theorem acX:Chain 21568 ig:=glue 21552 ie ig (by decide +kernel) acW
def ij:Nat:=eval%D ig
theorem acY:Chain 21584 ij:=glue 21568 ig ij (by decide +kernel) acX
def ik:Nat:=eval%D ij
theorem acZ:Chain 21600 ik:=glue 21584 ij ik (by decide +kernel) acY
def il:Nat:=eval%D ik
theorem ad0:Chain 21616 il:=glue 21600 ik il (by decide +kernel) acZ
def ip:Nat:=eval%D il
theorem ad1:Chain 21632 ip:=glue 21616 il ip (by decide +kernel) ad0
def iq:Nat:=eval%D ip
theorem ad2:Chain 21648 iq:=glue 21632 ip iq (by decide +kernel) ad1
def ir:Nat:=eval%D iq
theorem ad3:Chain 21664 ir:=glue 21648 iq ir (by decide +kernel) ad2
def iu:Nat:=eval%D ir
theorem ad4:Chain 21680 iu:=glue 21664 ir iu (by decide +kernel) ad3
def iv:Nat:=eval%D iu
theorem ad5:Chain 21696 iv:=glue 21680 iu iv (by decide +kernel) ad4
def iw:Nat:=eval%D iv
theorem ad6:Chain 21712 iw:=glue 21696 iv iw (by decide +kernel) ad5
def ix:Nat:=eval%D iw
theorem ad7:Chain 21728 ix:=glue 21712 iw ix (by decide +kernel) ad6
def iy:Nat:=eval%D ix
theorem ad8:Chain 21744 iy:=glue 21728 ix iy (by decide +kernel) ad7
def iz:Nat:=eval%D iy
theorem ad9:Chain 21760 iz:=glue 21744 iy iz (by decide +kernel) ad8
def iA:Nat:=eval%D iz
theorem ada:Chain 21776 iA:=glue 21760 iz iA (by decide +kernel) ad9
def iB:Nat:=eval%D iA
theorem adb:Chain 21792 iB:=glue 21776 iA iB (by decide +kernel) ada
def iC:Nat:=eval%D iB
theorem ade:Chain 21808 iC:=glue 21792 iB iC (by decide +kernel) adb
def iD:Nat:=eval%D iC
theorem adf:Chain 21824 iD:=glue 21808 iC iD (by decide +kernel) ade
def iE:Nat:=eval%D iD
theorem adg:Chain 21840 iE:=glue 21824 iD iE (by decide +kernel) adf
def iF:Nat:=eval%D iE
theorem adh:Chain 21856 iF:=glue 21840 iE iF (by decide +kernel) adg
def iG:Nat:=eval%D iF
theorem adi:Chain 21872 iG:=glue 21856 iF iG (by decide +kernel) adh
def iH:Nat:=eval%D iG
theorem adk:Chain 21888 iH:=glue 21872 iG iH (by decide +kernel) adi
def iI:Nat:=eval%D iH
theorem adl:Chain 21904 iI:=glue 21888 iH iI (by decide +kernel) adk
def iJ:Nat:=eval%D iI
theorem adm:Chain 21920 iJ:=glue 21904 iI iJ (by decide +kernel) adl
def iK:Nat:=eval%D iJ
theorem adn:Chain 21936 iK:=glue 21920 iJ iK (by decide +kernel) adm
def iL:Nat:=eval%D iK
theorem ado:Chain 21952 iL:=glue 21936 iK iL (by decide +kernel) adn
def iM:Nat:=eval%D iL
theorem adp:Chain 21968 iM:=glue 21952 iL iM (by decide +kernel) ado
def iN:Nat:=eval%D iM
theorem adq:Chain 21984 iN:=glue 21968 iM iN (by decide +kernel) adp
def iO:Nat:=eval%D iN
theorem adr:Chain 22000 iO:=glue 21984 iN iO (by decide +kernel) adq
def iP:Nat:=eval%D iO
theorem ads:Chain 22016 iP:=glue 22000 iO iP (by decide +kernel) adr
def iQ:Nat:=eval%D iP
theorem adt:Chain 22032 iQ:=glue 22016 iP iQ (by decide +kernel) ads
def iR:Nat:=eval%D iQ
theorem adu:Chain 22048 iR:=glue 22032 iQ iR (by decide +kernel) adt
def iS:Nat:=eval%D iR
theorem adv:Chain 22064 iS:=glue 22048 iR iS (by decide +kernel) adu
def iT:Nat:=eval%D iS
theorem adw:Chain 22080 iT:=glue 22064 iS iT (by decide +kernel) adv
def iU:Nat:=eval%D iT
theorem adx:Chain 22096 iU:=glue 22080 iT iU (by decide +kernel) adw
def iV:Nat:=eval%D iU
theorem ady:Chain 22112 iV:=glue 22096 iU iV (by decide +kernel) adx
def iW:Nat:=eval%D iV
theorem adz:Chain 22128 iW:=glue 22112 iV iW (by decide +kernel) ady
def iX:Nat:=eval%D iW
theorem adA:Chain 22144 iX:=glue 22128 iW iX (by decide +kernel) adz
def iY:Nat:=eval%D iX
theorem adB:Chain 22160 iY:=glue 22144 iX iY (by decide +kernel) adA
def iZ:Nat:=eval%D iY
theorem adC:Chain 22176 iZ:=glue 22160 iY iZ (by decide +kernel) adB
def j0:Nat:=eval%D iZ
theorem adD:Chain 22192 j0:=glue 22176 iZ j0 (by decide +kernel) adC
def j1:Nat:=eval%D j0
theorem adG:Chain 22208 j1:=glue 22192 j0 j1 (by decide +kernel) adD
def j2:Nat:=eval%D j1
theorem adH:Chain 22224 j2:=glue 22208 j1 j2 (by decide +kernel) adG
def j3:Nat:=eval%D j2
theorem adI:Chain 22240 j3:=glue 22224 j2 j3 (by decide +kernel) adH
def j4:Nat:=eval%D j3
theorem adJ:Chain 22256 j4:=glue 22240 j3 j4 (by decide +kernel) adI
def j5:Nat:=eval%D j4
theorem adK:Chain 22272 j5:=glue 22256 j4 j5 (by decide +kernel) adJ
def j6:Nat:=eval%D j5
theorem adL:Chain 22288 j6:=glue 22272 j5 j6 (by decide +kernel) adK
def j7:Nat:=eval%D j6
theorem adM:Chain 22304 j7:=glue 22288 j6 j7 (by decide +kernel) adL
def j8:Nat:=eval%D j7
theorem adN:Chain 22320 j8:=glue 22304 j7 j8 (by decide +kernel) adM
def j9:Nat:=eval%D j8
theorem adO:Chain 22336 j9:=glue 22320 j8 j9 (by decide +kernel) adN
def ja:Nat:=eval%D j9
theorem adP:Chain 22352 ja:=glue 22336 j9 ja (by decide +kernel) adO
def jb:Nat:=eval%D ja
theorem adQ:Chain 22368 jb:=glue 22352 ja jb (by decide +kernel) adP
def jc:Nat:=eval%D jb
theorem adR:Chain 22384 jc:=glue 22368 jb jc (by decide +kernel) adQ
def jd:Nat:=eval%D jc
theorem adS:Chain 22400 jd:=glue 22384 jc jd (by decide +kernel) adR
def je:Nat:=eval%D jd
theorem adT:Chain 22416 je:=glue 22400 jd je (by decide +kernel) adS
def jf:Nat:=eval%D je
theorem adU:Chain 22432 jf:=glue 22416 je jf (by decide +kernel) adT
def jg:Nat:=eval%D jf
theorem adV:Chain 22448 jg:=glue 22432 jf jg (by decide +kernel) adU
def jh:Nat:=eval%D jg
theorem adW:Chain 22464 jh:=glue 22448 jg jh (by decide +kernel) adV
def ji:Nat:=eval%D jh
theorem adX:Chain 22480 ji:=glue 22464 jh ji (by decide +kernel) adW
def jj:Nat:=eval%D ji
theorem adY:Chain 22496 jj:=glue 22480 ji jj (by decide +kernel) adX
def jk:Nat:=eval%D jj
theorem adZ:Chain 22512 jk:=glue 22496 jj jk (by decide +kernel) adY
def jl:Nat:=eval%D jk
theorem ae0:Chain 22528 jl:=glue 22512 jk jl (by decide +kernel) adZ
def jm:Nat:=eval%D jl
theorem ae1:Chain 22544 jm:=glue 22528 jl jm (by decide +kernel) ae0
def jn:Nat:=eval%D jm
theorem ae2:Chain 22560 jn:=glue 22544 jm jn (by decide +kernel) ae1
def jo:Nat:=eval%D jn
theorem ae3:Chain 22576 jo:=glue 22560 jn jo (by decide +kernel) ae2
def jq:Nat:=eval%D jo
theorem ae4:Chain 22592 jq:=glue 22576 jo jq (by decide +kernel) ae3
def jr:Nat:=eval%D jq
theorem ae5:Chain 22608 jr:=glue 22592 jq jr (by decide +kernel) ae4
def js:Nat:=eval%D jr
theorem ae6:Chain 22624 js:=glue 22608 jr js (by decide +kernel) ae5
def jt:Nat:=eval%D js
theorem ae7:Chain 22640 jt:=glue 22624 js jt (by decide +kernel) ae6
def ju:Nat:=eval%D jt
theorem ae8:Chain 22656 ju:=glue 22640 jt ju (by decide +kernel) ae7
def jv:Nat:=eval%D ju
theorem ae9:Chain 22672 jv:=glue 22656 ju jv (by decide +kernel) ae8
def jw:Nat:=eval%D jv
theorem aea:Chain 22688 jw:=glue 22672 jv jw (by decide +kernel) ae9
def jx:Nat:=eval%D jw
theorem aeb:Chain 22704 jx:=glue 22688 jw jx (by decide +kernel) aea
def jy:Nat:=eval%D jx
theorem aec:Chain 22720 jy:=glue 22704 jx jy (by decide +kernel) aeb
def jz:Nat:=eval%D jy
theorem aed:Chain 22736 jz:=glue 22720 jy jz (by decide +kernel) aec
def jA:Nat:=eval%D jz
theorem aee:Chain 22752 jA:=glue 22736 jz jA (by decide +kernel) aed
def jB:Nat:=eval%D jA
theorem aef:Chain 22768 jB:=glue 22752 jA jB (by decide +kernel) aee
def jC:Nat:=eval%D jB
theorem aeg:Chain 22784 jC:=glue 22768 jB jC (by decide +kernel) aef
def jD:Nat:=eval%D jC
theorem aeh:Chain 22800 jD:=glue 22784 jC jD (by decide +kernel) aeg
def jE:Nat:=eval%D jD
theorem aei:Chain 22816 jE:=glue 22800 jD jE (by decide +kernel) aeh
def jF:Nat:=eval%D jE
theorem aej:Chain 22832 jF:=glue 22816 jE jF (by decide +kernel) aei
def jG:Nat:=eval%D jF
theorem aek:Chain 22848 jG:=glue 22832 jF jG (by decide +kernel) aej
def jH:Nat:=eval%D jG
theorem ael:Chain 22864 jH:=glue 22848 jG jH (by decide +kernel) aek
def jI:Nat:=eval%D jH
theorem aem:Chain 22880 jI:=glue 22864 jH jI (by decide +kernel) ael
def jJ:Nat:=eval%D jI
theorem aen:Chain 22896 jJ:=glue 22880 jI jJ (by decide +kernel) aem
def jK:Nat:=eval%D jJ
theorem aeo:Chain 22912 jK:=glue 22896 jJ jK (by decide +kernel) aen
def jL:Nat:=eval%D jK
theorem aep:Chain 22928 jL:=glue 22912 jK jL (by decide +kernel) aeo
def jM:Nat:=eval%D jL
theorem aeq:Chain 22944 jM:=glue 22928 jL jM (by decide +kernel) aep
def jN:Nat:=eval%D jM
theorem aer:Chain 22960 jN:=glue 22944 jM jN (by decide +kernel) aeq
def jO:Nat:=eval%D jN
theorem aes:Chain 22976 jO:=glue 22960 jN jO (by decide +kernel) aer
def jP:Nat:=eval%D jO
theorem aet:Chain 22992 jP:=glue 22976 jO jP (by decide +kernel) aes
def jQ:Nat:=eval%D jP
theorem aeu:Chain 23008 jQ:=glue 22992 jP jQ (by decide +kernel) aet
def jR:Nat:=eval%D jQ
theorem aev:Chain 23024 jR:=glue 23008 jQ jR (by decide +kernel) aeu
def jS:Nat:=eval%D jR
theorem aew:Chain 23040 jS:=glue 23024 jR jS (by decide +kernel) aev
def jT:Nat:=eval%D jS
theorem aex:Chain 23056 jT:=glue 23040 jS jT (by decide +kernel) aew
def jU:Nat:=eval%D jT
theorem aey:Chain 23072 jU:=glue 23056 jT jU (by decide +kernel) aex
def jV:Nat:=eval%D jU
theorem aez:Chain 23088 jV:=glue 23072 jU jV (by decide +kernel) aey
def jW:Nat:=eval%D jV
theorem aeA:Chain 23104 jW:=glue 23088 jV jW (by decide +kernel) aez
def jX:Nat:=eval%D jW
theorem aeB:Chain 23120 jX:=glue 23104 jW jX (by decide +kernel) aeA
def jY:Nat:=eval%D jX
theorem aeC:Chain 23136 jY:=glue 23120 jX jY (by decide +kernel) aeB
def jZ:Nat:=eval%D jY
theorem aeD:Chain 23152 jZ:=glue 23136 jY jZ (by decide +kernel) aeC
def k0:Nat:=eval%D jZ
theorem aeE:Chain 23168 k0:=glue 23152 jZ k0 (by decide +kernel) aeD
def k1:Nat:=eval%D k0
theorem aeF:Chain 23184 k1:=glue 23168 k0 k1 (by decide +kernel) aeE
def k2:Nat:=eval%D k1
theorem aeG:Chain 23200 k2:=glue 23184 k1 k2 (by decide +kernel) aeF
def k3:Nat:=eval%D k2
theorem aeH:Chain 23216 k3:=glue 23200 k2 k3 (by decide +kernel) aeG
def k4:Nat:=eval%D k3
theorem aeI:Chain 23232 k4:=glue 23216 k3 k4 (by decide +kernel) aeH
def k5:Nat:=eval%D k4
theorem aeJ:Chain 23248 k5:=glue 23232 k4 k5 (by decide +kernel) aeI
def k6:Nat:=eval%D k5
theorem aeK:Chain 23264 k6:=glue 23248 k5 k6 (by decide +kernel) aeJ
def k7:Nat:=eval%D k6
theorem aeL:Chain 23280 k7:=glue 23264 k6 k7 (by decide +kernel) aeK
def k8:Nat:=eval%D k7
theorem aeM:Chain 23296 k8:=glue 23280 k7 k8 (by decide +kernel) aeL
def k9:Nat:=eval%D k8
theorem aeN:Chain 23312 k9:=glue 23296 k8 k9 (by decide +kernel) aeM
def ka:Nat:=eval%D k9
theorem aeO:Chain 23328 ka:=glue 23312 k9 ka (by decide +kernel) aeN
def kb:Nat:=eval%D ka
theorem aeP:Chain 23344 kb:=glue 23328 ka kb (by decide +kernel) aeO
def kc:Nat:=eval%D kb
theorem aeQ:Chain 23360 kc:=glue 23344 kb kc (by decide +kernel) aeP
def kd:Nat:=eval%D kc
theorem aeR:Chain 23376 kd:=glue 23360 kc kd (by decide +kernel) aeQ
def ke:Nat:=eval%D kd
theorem aeS:Chain 23392 ke:=glue 23376 kd ke (by decide +kernel) aeR
def kg:Nat:=eval%D ke
theorem aeT:Chain 23408 kg:=glue 23392 ke kg (by decide +kernel) aeS
def kh:Nat:=eval%D kg
theorem aeU:Chain 23424 kh:=glue 23408 kg kh (by decide +kernel) aeT
def ki:Nat:=eval%D kh
theorem aeV:Chain 23440 ki:=glue 23424 kh ki (by decide +kernel) aeU
def kj:Nat:=eval%D ki
theorem aeW:Chain 23456 kj:=glue 23440 ki kj (by decide +kernel) aeV
def kk:Nat:=eval%D kj
theorem aeX:Chain 23472 kk:=glue 23456 kj kk (by decide +kernel) aeW
def kl:Nat:=eval%D kk
theorem aeY:Chain 23488 kl:=glue 23472 kk kl (by decide +kernel) aeX
def km:Nat:=eval%D kl
theorem aeZ:Chain 23504 km:=glue 23488 kl km (by decide +kernel) aeY
def kn:Nat:=eval%D km
theorem af0:Chain 23520 kn:=glue 23504 km kn (by decide +kernel) aeZ
def ko:Nat:=eval%D kn
theorem af1:Chain 23536 ko:=glue 23520 kn ko (by decide +kernel) af0
def kp:Nat:=eval%D ko
theorem af2:Chain 23552 kp:=glue 23536 ko kp (by decide +kernel) af1
def kq:Nat:=eval%D kp
theorem af3:Chain 23568 kq:=glue 23552 kp kq (by decide +kernel) af2
def kr:Nat:=eval%D kq
theorem af4:Chain 23584 kr:=glue 23568 kq kr (by decide +kernel) af3
def ks:Nat:=eval%D kr
theorem af5:Chain 23600 ks:=glue 23584 kr ks (by decide +kernel) af4
def kt:Nat:=eval%D ks
theorem af6:Chain 23616 kt:=glue 23600 ks kt (by decide +kernel) af5
def ku:Nat:=eval%D kt
theorem af7:Chain 23632 ku:=glue 23616 kt ku (by decide +kernel) af6
def kv:Nat:=eval%D ku
theorem af8:Chain 23648 kv:=glue 23632 ku kv (by decide +kernel) af7
def kx:Nat:=eval%D kv
theorem af9:Chain 23664 kx:=glue 23648 kv kx (by decide +kernel) af8
def ky:Nat:=eval%D kx
theorem afa:Chain 23680 ky:=glue 23664 kx ky (by decide +kernel) af9
def kz:Nat:=eval%D ky
theorem afb:Chain 23696 kz:=glue 23680 ky kz (by decide +kernel) afa
def kA:Nat:=eval%D kz
theorem afc:Chain 23712 kA:=glue 23696 kz kA (by decide +kernel) afb
def kB:Nat:=eval%D kA
theorem afd:Chain 23728 kB:=glue 23712 kA kB (by decide +kernel) afc
def kC:Nat:=eval%D kB
theorem afe:Chain 23744 kC:=glue 23728 kB kC (by decide +kernel) afd
def kD:Nat:=eval%D kC
theorem aff:Chain 23760 kD:=glue 23744 kC kD (by decide +kernel) afe
def kE:Nat:=eval%D kD
theorem afg:Chain 23776 kE:=glue 23760 kD kE (by decide +kernel) aff
def kF:Nat:=eval%D kE
theorem afh:Chain 23792 kF:=glue 23776 kE kF (by decide +kernel) afg
def kG:Nat:=eval%D kF
theorem afi:Chain 23808 kG:=glue 23792 kF kG (by decide +kernel) afh
def kH:Nat:=eval%D kG
theorem afj:Chain 23824 kH:=glue 23808 kG kH (by decide +kernel) afi
def kI:Nat:=eval%D kH
theorem afk:Chain 23840 kI:=glue 23824 kH kI (by decide +kernel) afj
def kJ:Nat:=eval%D kI
theorem afl:Chain 23856 kJ:=glue 23840 kI kJ (by decide +kernel) afk
def kK:Nat:=eval%D kJ
theorem afm:Chain 23872 kK:=glue 23856 kJ kK (by decide +kernel) afl
def kL:Nat:=eval%D kK
theorem afn:Chain 23888 kL:=glue 23872 kK kL (by decide +kernel) afm
def kM:Nat:=eval%D kL
theorem afo:Chain 23904 kM:=glue 23888 kL kM (by decide +kernel) afn
def kN:Nat:=eval%D kM
theorem afp:Chain 23920 kN:=glue 23904 kM kN (by decide +kernel) afo
def kO:Nat:=eval%D kN
theorem afq:Chain 23936 kO:=glue 23920 kN kO (by decide +kernel) afp
def kP:Nat:=eval%D kO
theorem afr:Chain 23952 kP:=glue 23936 kO kP (by decide +kernel) afq
def kQ:Nat:=eval%D kP
theorem afs:Chain 23968 kQ:=glue 23952 kP kQ (by decide +kernel) afr
def kR:Nat:=eval%D kQ
theorem aft:Chain 23984 kR:=glue 23968 kQ kR (by decide +kernel) afs
def kS:Nat:=eval%D kR
theorem afu:Chain 24000 kS:=glue 23984 kR kS (by decide +kernel) aft
def kT:Nat:=eval%D kS
theorem afv:Chain 24016 kT:=glue 24000 kS kT (by decide +kernel) afu
def kU:Nat:=eval%D kT
theorem afw:Chain 24032 kU:=glue 24016 kT kU (by decide +kernel) afv
def kV:Nat:=eval%D kU
theorem afx:Chain 24048 kV:=glue 24032 kU kV (by decide +kernel) afw
def kW:Nat:=eval%D kV
theorem afy:Chain 24064 kW:=glue 24048 kV kW (by decide +kernel) afx
def kX:Nat:=eval%D kW
theorem afz:Chain 24080 kX:=glue 24064 kW kX (by decide +kernel) afy
def kY:Nat:=eval%D kX
theorem afA:Chain 24096 kY:=glue 24080 kX kY (by decide +kernel) afz
def kZ:Nat:=eval%D kY
theorem afB:Chain 24112 kZ:=glue 24096 kY kZ (by decide +kernel) afA
def l0:Nat:=eval%D kZ
theorem afC:Chain 24128 l0:=glue 24112 kZ l0 (by decide +kernel) afB
def l1:Nat:=eval%D l0
theorem afD:Chain 24144 l1:=glue 24128 l0 l1 (by decide +kernel) afC
def l2:Nat:=eval%D l1
theorem afE:Chain 24160 l2:=glue 24144 l1 l2 (by decide +kernel) afD
def l3:Nat:=eval%D l2
theorem afF:Chain 24176 l3:=glue 24160 l2 l3 (by decide +kernel) afE
def l4:Nat:=eval%D l3
theorem afG:Chain 24192 l4:=glue 24176 l3 l4 (by decide +kernel) afF
def l5:Nat:=eval%D l4
theorem afH:Chain 24208 l5:=glue 24192 l4 l5 (by decide +kernel) afG
def l6:Nat:=eval%D l5
theorem afI:Chain 24224 l6:=glue 24208 l5 l6 (by decide +kernel) afH
def l7:Nat:=eval%D l6
theorem afJ:Chain 24240 l7:=glue 24224 l6 l7 (by decide +kernel) afI
def l8:Nat:=eval%D l7
theorem afK:Chain 24256 l8:=glue 24240 l7 l8 (by decide +kernel) afJ
def l9:Nat:=eval%D l8
theorem afL:Chain 24272 l9:=glue 24256 l8 l9 (by decide +kernel) afK
def la:Nat:=eval%D l9
theorem afM:Chain 24288 la:=glue 24272 l9 la (by decide +kernel) afL
def lb:Nat:=eval%D la
theorem afN:Chain 24304 lb:=glue 24288 la lb (by decide +kernel) afM
def ld:Nat:=eval%D lb
theorem afO:Chain 24320 ld:=glue 24304 lb ld (by decide +kernel) afN
def lf:Nat:=eval%D ld
theorem afP:Chain 24336 lf:=glue 24320 ld lf (by decide +kernel) afO
def lg:Nat:=eval%D lf
theorem afQ:Chain 24352 lg:=glue 24336 lf lg (by decide +kernel) afP
def lh:Nat:=eval%D lg
theorem afR:Chain 24368 lh:=glue 24352 lg lh (by decide +kernel) afQ
def lj:Nat:=eval%D lh
theorem afS:Chain 24384 lj:=glue 24368 lh lj (by decide +kernel) afR
def lk:Nat:=eval%D lj
theorem afT:Chain 24400 lk:=glue 24384 lj lk (by decide +kernel) afS
def ll:Nat:=eval%D lk
theorem afU:Chain 24416 ll:=glue 24400 lk ll (by decide +kernel) afT
def ln:Nat:=eval%D ll
theorem afV:Chain 24432 ln:=glue 24416 ll ln (by decide +kernel) afU
def lq:Nat:=eval%D ln
theorem afW:Chain 24448 lq:=glue 24432 ln lq (by decide +kernel) afV
def lr:Nat:=eval%D lq
theorem afX:Chain 24464 lr:=glue 24448 lq lr (by decide +kernel) afW
def lu:Nat:=eval%D lr
theorem afY:Chain 24480 lu:=glue 24464 lr lu (by decide +kernel) afX
def lv:Nat:=eval%D lu
theorem afZ:Chain 24496 lv:=glue 24480 lu lv (by decide +kernel) afY
def lx:Nat:=eval%D lv
theorem ag0:Chain 24512 lx:=glue 24496 lv lx (by decide +kernel) afZ
def ly:Nat:=eval%D lx
theorem ag1:Chain 24528 ly:=glue 24512 lx ly (by decide +kernel) ag0
def lz:Nat:=eval%D ly
theorem ag2:Chain 24544 lz:=glue 24528 ly lz (by decide +kernel) ag1
def lA:Nat:=eval%D lz
theorem ag3:Chain 24560 lA:=glue 24544 lz lA (by decide +kernel) ag2
def lB:Nat:=eval%D lA
theorem ag4:Chain 24576 lB:=glue 24560 lA lB (by decide +kernel) ag3
def lC:Nat:=eval%D lB
theorem ag5:Chain 24592 lC:=glue 24576 lB lC (by decide +kernel) ag4
def lD:Nat:=eval%D lC
theorem ag6:Chain 24608 lD:=glue 24592 lC lD (by decide +kernel) ag5
def lE:Nat:=eval%D lD
theorem ag7:Chain 24624 lE:=glue 24608 lD lE (by decide +kernel) ag6
def lF:Nat:=eval%D lE
theorem ag8:Chain 24640 lF:=glue 24624 lE lF (by decide +kernel) ag7
def lG:Nat:=eval%D lF
theorem ag9:Chain 24656 lG:=glue 24640 lF lG (by decide +kernel) ag8
def lH:Nat:=eval%D lG
theorem aga:Chain 24672 lH:=glue 24656 lG lH (by decide +kernel) ag9
def lI:Nat:=eval%D lH
theorem agb:Chain 24688 lI:=glue 24672 lH lI (by decide +kernel) aga
def lJ:Nat:=eval%D lI
theorem agc:Chain 24704 lJ:=glue 24688 lI lJ (by decide +kernel) agb
def lK:Nat:=eval%D lJ
theorem agd:Chain 24720 lK:=glue 24704 lJ lK (by decide +kernel) agc
def lL:Nat:=eval%D lK
theorem agf:Chain 24736 lL:=glue 24720 lK lL (by decide +kernel) agd
def lM:Nat:=eval%D lL
theorem agg:Chain 24752 lM:=glue 24736 lL lM (by decide +kernel) agf
def lN:Nat:=eval%D lM
theorem agh:Chain 24768 lN:=glue 24752 lM lN (by decide +kernel) agg
def lO:Nat:=eval%D lN
theorem agi:Chain 24784 lO:=glue 24768 lN lO (by decide +kernel) agh
def lP:Nat:=eval%D lO
theorem agj:Chain 24800 lP:=glue 24784 lO lP (by decide +kernel) agi
def lQ:Nat:=eval%D lP
theorem agk:Chain 24816 lQ:=glue 24800 lP lQ (by decide +kernel) agj
def lR:Nat:=eval%D lQ
theorem agl:Chain 24832 lR:=glue 24816 lQ lR (by decide +kernel) agk
def lS:Nat:=eval%D lR
theorem agn:Chain 24848 lS:=glue 24832 lR lS (by decide +kernel) agl
def lT:Nat:=eval%D lS
theorem ago:Chain 24864 lT:=glue 24848 lS lT (by decide +kernel) agn
def lU:Nat:=eval%D lT
theorem agp:Chain 24880 lU:=glue 24864 lT lU (by decide +kernel) ago
def lV:Nat:=eval%D lU
theorem agq:Chain 24896 lV:=glue 24880 lU lV (by decide +kernel) agp
def lW:Nat:=eval%D lV
theorem agr:Chain 24912 lW:=glue 24896 lV lW (by decide +kernel) agq
def lX:Nat:=eval%D lW
theorem ags:Chain 24928 lX:=glue 24912 lW lX (by decide +kernel) agr
def lY:Nat:=eval%D lX
theorem agt:Chain 24944 lY:=glue 24928 lX lY (by decide +kernel) ags
def lZ:Nat:=eval%D lY
theorem agu:Chain 24960 lZ:=glue 24944 lY lZ (by decide +kernel) agt
def m0:Nat:=eval%D lZ
theorem agv:Chain 24976 m0:=glue 24960 lZ m0 (by decide +kernel) agu
def m1:Nat:=eval%D m0
theorem agw:Chain 24992 m1:=glue 24976 m0 m1 (by decide +kernel) agv
def m2:Nat:=eval%D m1
theorem agx:Chain 25008 m2:=glue 24992 m1 m2 (by decide +kernel) agw
def m3:Nat:=eval%D m2
theorem agy:Chain 25024 m3:=glue 25008 m2 m3 (by decide +kernel) agx
def m4:Nat:=eval%D m3
theorem agz:Chain 25040 m4:=glue 25024 m3 m4 (by decide +kernel) agy
def m5:Nat:=eval%D m4
theorem agA:Chain 25056 m5:=glue 25040 m4 m5 (by decide +kernel) agz
def m6:Nat:=eval%D m5
theorem agB:Chain 25072 m6:=glue 25056 m5 m6 (by decide +kernel) agA
def m7:Nat:=eval%D m6
theorem agC:Chain 25088 m7:=glue 25072 m6 m7 (by decide +kernel) agB
def m8:Nat:=eval%D m7
theorem agD:Chain 25104 m8:=glue 25088 m7 m8 (by decide +kernel) agC
def m9:Nat:=eval%D m8
theorem agE:Chain 25120 m9:=glue 25104 m8 m9 (by decide +kernel) agD
def ma:Nat:=eval%D m9
theorem agF:Chain 25136 ma:=glue 25120 m9 ma (by decide +kernel) agE
def mb:Nat:=eval%D ma
theorem agG:Chain 25152 mb:=glue 25136 ma mb (by decide +kernel) agF
def mc:Nat:=eval%D mb
theorem agH:Chain 25168 mc:=glue 25152 mb mc (by decide +kernel) agG
def md:Nat:=eval%D mc
theorem agI:Chain 25184 md:=glue 25168 mc md (by decide +kernel) agH
def me:Nat:=eval%D md
theorem agJ:Chain 25200 me:=glue 25184 md me (by decide +kernel) agI
def mf:Nat:=eval%D me
theorem agK:Chain 25216 mf:=glue 25200 me mf (by decide +kernel) agJ
def mg:Nat:=eval%D mf
theorem agL:Chain 25232 mg:=glue 25216 mf mg (by decide +kernel) agK
def mh:Nat:=eval%D mg
theorem agM:Chain 25248 mh:=glue 25232 mg mh (by decide +kernel) agL
def mi:Nat:=eval%D mh
theorem agN:Chain 25264 mi:=glue 25248 mh mi (by decide +kernel) agM
def mj:Nat:=eval%D mi
theorem agO:Chain 25280 mj:=glue 25264 mi mj (by decide +kernel) agN
def ml:Nat:=eval%D mj
theorem agP:Chain 25296 ml:=glue 25280 mj ml (by decide +kernel) agO
def mm:Nat:=eval%D ml
theorem agQ:Chain 25312 mm:=glue 25296 ml mm (by decide +kernel) agP
def mn:Nat:=eval%D mm
theorem agR:Chain 25328 mn:=glue 25312 mm mn (by decide +kernel) agQ
def mo:Nat:=eval%D mn
theorem agS:Chain 25344 mo:=glue 25328 mn mo (by decide +kernel) agR
def mq:Nat:=eval%D mo
theorem agT:Chain 25360 mq:=glue 25344 mo mq (by decide +kernel) agS
def mr:Nat:=eval%D mq
theorem agU:Chain 25376 mr:=glue 25360 mq mr (by decide +kernel) agT
def mv:Nat:=eval%D mr
theorem agV:Chain 25392 mv:=glue 25376 mr mv (by decide +kernel) agU
def mw:Nat:=eval%D mv
theorem agW:Chain 25408 mw:=glue 25392 mv mw (by decide +kernel) agV
def mx:Nat:=eval%D mw
theorem agX:Chain 25424 mx:=glue 25408 mw mx (by decide +kernel) agW
def my:Nat:=eval%D mx
theorem agY:Chain 25440 my:=glue 25424 mx my (by decide +kernel) agX
def mz:Nat:=eval%D my
theorem agZ:Chain 25456 mz:=glue 25440 my mz (by decide +kernel) agY
def mA:Nat:=eval%D mz
theorem ah0:Chain 25472 mA:=glue 25456 mz mA (by decide +kernel) agZ
def mB:Nat:=eval%D mA
theorem ah1:Chain 25488 mB:=glue 25472 mA mB (by decide +kernel) ah0
def mC:Nat:=eval%D mB
theorem ah2:Chain 25504 mC:=glue 25488 mB mC (by decide +kernel) ah1
def mD:Nat:=eval%D mC
theorem ah3:Chain 25520 mD:=glue 25504 mC mD (by decide +kernel) ah2
def mE:Nat:=eval%D mD
theorem ah4:Chain 25536 mE:=glue 25520 mD mE (by decide +kernel) ah3
def mF:Nat:=eval%D mE
theorem ah5:Chain 25552 mF:=glue 25536 mE mF (by decide +kernel) ah4
def mG:Nat:=eval%D mF
theorem ah6:Chain 25568 mG:=glue 25552 mF mG (by decide +kernel) ah5
def mH:Nat:=eval%D mG
theorem ah7:Chain 25584 mH:=glue 25568 mG mH (by decide +kernel) ah6
def mI:Nat:=eval%D mH
theorem ah8:Chain 25600 mI:=glue 25584 mH mI (by decide +kernel) ah7
def mJ:Nat:=eval%D mI
theorem ah9:Chain 25616 mJ:=glue 25600 mI mJ (by decide +kernel) ah8
def mK:Nat:=eval%D mJ
theorem aha:Chain 25632 mK:=glue 25616 mJ mK (by decide +kernel) ah9
def mL:Nat:=eval%D mK
theorem ahb:Chain 25648 mL:=glue 25632 mK mL (by decide +kernel) aha
def mM:Nat:=eval%D mL
theorem ahc:Chain 25664 mM:=glue 25648 mL mM (by decide +kernel) ahb
def mN:Nat:=eval%D mM
theorem ahd:Chain 25680 mN:=glue 25664 mM mN (by decide +kernel) ahc
def mO:Nat:=eval%D mN
theorem ahe:Chain 25696 mO:=glue 25680 mN mO (by decide +kernel) ahd
def mP:Nat:=eval%D mO
theorem ahf:Chain 25712 mP:=glue 25696 mO mP (by decide +kernel) ahe
def mQ:Nat:=eval%D mP
theorem ahg:Chain 25728 mQ:=glue 25712 mP mQ (by decide +kernel) ahf
def mR:Nat:=eval%D mQ
theorem ahh:Chain 25744 mR:=glue 25728 mQ mR (by decide +kernel) ahg
def mS:Nat:=eval%D mR
theorem ahi:Chain 25760 mS:=glue 25744 mR mS (by decide +kernel) ahh
def mT:Nat:=eval%D mS
theorem ahj:Chain 25776 mT:=glue 25760 mS mT (by decide +kernel) ahi
def mU:Nat:=eval%D mT
theorem ahk:Chain 25792 mU:=glue 25776 mT mU (by decide +kernel) ahj
def mV:Nat:=eval%D mU
theorem ahl:Chain 25808 mV:=glue 25792 mU mV (by decide +kernel) ahk
def mW:Nat:=eval%D mV
theorem ahm:Chain 25824 mW:=glue 25808 mV mW (by decide +kernel) ahl
def mX:Nat:=eval%D mW
theorem ahn:Chain 25840 mX:=glue 25824 mW mX (by decide +kernel) ahm
def mY:Nat:=eval%D mX
theorem aho:Chain 25856 mY:=glue 25840 mX mY (by decide +kernel) ahn
def mZ:Nat:=eval%D mY
theorem ahp:Chain 25872 mZ:=glue 25856 mY mZ (by decide +kernel) aho
def n0:Nat:=eval%D mZ
theorem ahq:Chain 25888 n0:=glue 25872 mZ n0 (by decide +kernel) ahp
def n1:Nat:=eval%D n0
theorem ahr:Chain 25904 n1:=glue 25888 n0 n1 (by decide +kernel) ahq
def n2:Nat:=eval%D n1
theorem ahs:Chain 25920 n2:=glue 25904 n1 n2 (by decide +kernel) ahr
def n3:Nat:=eval%D n2
theorem aht:Chain 25936 n3:=glue 25920 n2 n3 (by decide +kernel) ahs
def n4:Nat:=eval%D n3
theorem ahu:Chain 25952 n4:=glue 25936 n3 n4 (by decide +kernel) aht
def n5:Nat:=eval%D n4
theorem ahv:Chain 25968 n5:=glue 25952 n4 n5 (by decide +kernel) ahu
def n6:Nat:=eval%D n5
theorem ahw:Chain 25984 n6:=glue 25968 n5 n6 (by decide +kernel) ahv
def n7:Nat:=eval%D n6
theorem ahx:Chain 26000 n7:=glue 25984 n6 n7 (by decide +kernel) ahw
def n8:Nat:=eval%D n7
theorem ahy:Chain 26016 n8:=glue 26000 n7 n8 (by decide +kernel) ahx
def n9:Nat:=eval%D n8
theorem ahz:Chain 26032 n9:=glue 26016 n8 n9 (by decide +kernel) ahy
def na:Nat:=eval%D n9
theorem ahA:Chain 26048 na:=glue 26032 n9 na (by decide +kernel) ahz
def nb:Nat:=eval%D na
theorem ahB:Chain 26064 nb:=glue 26048 na nb (by decide +kernel) ahA
def nc:Nat:=eval%D nb
theorem ahC:Chain 26080 nc:=glue 26064 nb nc (by decide +kernel) ahB
def nd:Nat:=eval%D nc
theorem ahD:Chain 26096 nd:=glue 26080 nc nd (by decide +kernel) ahC
def nf:Nat:=eval%D nd
theorem ahE:Chain 26112 nf:=glue 26096 nd nf (by decide +kernel) ahD
def ng:Nat:=eval%D nf
theorem ahF:Chain 26128 ng:=glue 26112 nf ng (by decide +kernel) ahE
def nh:Nat:=eval%D ng
theorem ahG:Chain 26144 nh:=glue 26128 ng nh (by decide +kernel) ahF
def ni:Nat:=eval%D nh
theorem ahH:Chain 26160 ni:=glue 26144 nh ni (by decide +kernel) ahG
def nj:Nat:=eval%D ni
theorem ahI:Chain 26176 nj:=glue 26160 ni nj (by decide +kernel) ahH
def nk:Nat:=eval%D nj
theorem ahJ:Chain 26192 nk:=glue 26176 nj nk (by decide +kernel) ahI
def nm:Nat:=eval%D nk
theorem ahK:Chain 26208 nm:=glue 26192 nk nm (by decide +kernel) ahJ
def nn:Nat:=eval%D nm
theorem ahL:Chain 26224 nn:=glue 26208 nm nn (by decide +kernel) ahK
def np:Nat:=eval%D nn
theorem ahM:Chain 26240 np:=glue 26224 nn np (by decide +kernel) ahL
def nq:Nat:=eval%D np
theorem ahN:Chain 26256 nq:=glue 26240 np nq (by decide +kernel) ahM
def nr:Nat:=eval%D nq
theorem ahO:Chain 26272 nr:=glue 26256 nq nr (by decide +kernel) ahN
def nt:Nat:=eval%D nr
theorem ahP:Chain 26288 nt:=glue 26272 nr nt (by decide +kernel) ahO
def nv:Nat:=eval%D nt
theorem ahQ:Chain 26304 nv:=glue 26288 nt nv (by decide +kernel) ahP
def nw:Nat:=eval%D nv
theorem ahR:Chain 26320 nw:=glue 26304 nv nw (by decide +kernel) ahQ
def nx:Nat:=eval%D nw
theorem ahS:Chain 26336 nx:=glue 26320 nw nx (by decide +kernel) ahR
def ny:Nat:=eval%D nx
theorem ahT:Chain 26352 ny:=glue 26336 nx ny (by decide +kernel) ahS
def nA:Nat:=eval%D ny
theorem ahU:Chain 26368 nA:=glue 26352 ny nA (by decide +kernel) ahT
def nB:Nat:=eval%D nA
theorem ahV:Chain 26384 nB:=glue 26368 nA nB (by decide +kernel) ahU
def nC:Nat:=eval%D nB
theorem ahW:Chain 26400 nC:=glue 26384 nB nC (by decide +kernel) ahV
def nD:Nat:=eval%D nC
theorem ahX:Chain 26416 nD:=glue 26400 nC nD (by decide +kernel) ahW
def nE:Nat:=eval%D nD
theorem ahY:Chain 26432 nE:=glue 26416 nD nE (by decide +kernel) ahX
def nF:Nat:=eval%D nE
theorem ahZ:Chain 26448 nF:=glue 26432 nE nF (by decide +kernel) ahY
def nG:Nat:=eval%D nF
theorem ai0:Chain 26464 nG:=glue 26448 nF nG (by decide +kernel) ahZ
def nH:Nat:=eval%D nG
theorem ai1:Chain 26480 nH:=glue 26464 nG nH (by decide +kernel) ai0
def nI:Nat:=eval%D nH
theorem ai2:Chain 26496 nI:=glue 26480 nH nI (by decide +kernel) ai1
def nJ:Nat:=eval%D nI
theorem ai3:Chain 26512 nJ:=glue 26496 nI nJ (by decide +kernel) ai2
def nK:Nat:=eval%D nJ
theorem ai4:Chain 26528 nK:=glue 26512 nJ nK (by decide +kernel) ai3
def nL:Nat:=eval%D nK
theorem ai5:Chain 26544 nL:=glue 26528 nK nL (by decide +kernel) ai4
def nM:Nat:=eval%D nL
theorem ai6:Chain 26560 nM:=glue 26544 nL nM (by decide +kernel) ai5
def nN:Nat:=eval%D nM
theorem ai7:Chain 26576 nN:=glue 26560 nM nN (by decide +kernel) ai6
def nO:Nat:=eval%D nN
theorem ai8:Chain 26592 nO:=glue 26576 nN nO (by decide +kernel) ai7
def nP:Nat:=eval%D nO
theorem ai9:Chain 26608 nP:=glue 26592 nO nP (by decide +kernel) ai8
def nQ:Nat:=eval%D nP
theorem aia:Chain 26624 nQ:=glue 26608 nP nQ (by decide +kernel) ai9
def nR:Nat:=eval%D nQ
theorem aib:Chain 26640 nR:=glue 26624 nQ nR (by decide +kernel) aia
def nS:Nat:=eval%D nR
theorem aic:Chain 26656 nS:=glue 26640 nR nS (by decide +kernel) aib
def nT:Nat:=eval%D nS
theorem aid:Chain 26672 nT:=glue 26656 nS nT (by decide +kernel) aic
def nU:Nat:=eval%D nT
theorem aie:Chain 26688 nU:=glue 26672 nT nU (by decide +kernel) aid
def nV:Nat:=eval%D nU
theorem aif:Chain 26704 nV:=glue 26688 nU nV (by decide +kernel) aie
def nW:Nat:=eval%D nV
theorem aih:Chain 26720 nW:=glue 26704 nV nW (by decide +kernel) aif
def nX:Nat:=eval%D nW
theorem aii:Chain 26736 nX:=glue 26720 nW nX (by decide +kernel) aih
def nY:Nat:=eval%D nX
theorem aij:Chain 26752 nY:=glue 26736 nX nY (by decide +kernel) aii
def nZ:Nat:=eval%D nY
theorem aik:Chain 26768 nZ:=glue 26752 nY nZ (by decide +kernel) aij
def o0:Nat:=eval%D nZ
theorem ail:Chain 26784 o0:=glue 26768 nZ o0 (by decide +kernel) aik
def o1:Nat:=eval%D o0
theorem aim:Chain 26800 o1:=glue 26784 o0 o1 (by decide +kernel) ail
def o2:Nat:=eval%D o1
theorem ain:Chain 26816 o2:=glue 26800 o1 o2 (by decide +kernel) aim
def o3:Nat:=eval%D o2
theorem aio:Chain 26832 o3:=glue 26816 o2 o3 (by decide +kernel) ain
def o4:Nat:=eval%D o3
theorem aip:Chain 26848 o4:=glue 26832 o3 o4 (by decide +kernel) aio
def o5:Nat:=eval%D o4
theorem aiq:Chain 26864 o5:=glue 26848 o4 o5 (by decide +kernel) aip
def o6:Nat:=eval%D o5
theorem air:Chain 26880 o6:=glue 26864 o5 o6 (by decide +kernel) aiq
def o7:Nat:=eval%D o6
theorem ais:Chain 26896 o7:=glue 26880 o6 o7 (by decide +kernel) air
def o8:Nat:=eval%D o7
theorem ait:Chain 26912 o8:=glue 26896 o7 o8 (by decide +kernel) ais
def o9:Nat:=eval%D o8
theorem aiu:Chain 26928 o9:=glue 26912 o8 o9 (by decide +kernel) ait
def oa:Nat:=eval%D o9
theorem aiv:Chain 26944 oa:=glue 26928 o9 oa (by decide +kernel) aiu
def ob:Nat:=eval%D oa
theorem aiw:Chain 26960 ob:=glue 26944 oa ob (by decide +kernel) aiv
def oc:Nat:=eval%D ob
theorem aix:Chain 26976 oc:=glue 26960 ob oc (by decide +kernel) aiw
def od:Nat:=eval%D oc
theorem aiy:Chain 26992 od:=glue 26976 oc od (by decide +kernel) aix
def oe:Nat:=eval%D od
theorem aiz:Chain 27008 oe:=glue 26992 od oe (by decide +kernel) aiy
def og:Nat:=eval%D oe
theorem aiA:Chain 27024 og:=glue 27008 oe og (by decide +kernel) aiz
def oh:Nat:=eval%D og
theorem aiB:Chain 27040 oh:=glue 27024 og oh (by decide +kernel) aiA
def oi:Nat:=eval%D oh
theorem aiC:Chain 27056 oi:=glue 27040 oh oi (by decide +kernel) aiB
def oj:Nat:=eval%D oi
theorem aiD:Chain 27072 oj:=glue 27056 oi oj (by decide +kernel) aiC
def om:Nat:=eval%D oj
theorem aiE:Chain 27088 om:=glue 27072 oj om (by decide +kernel) aiD
def oo:Nat:=eval%D om
theorem aiF:Chain 27104 oo:=glue 27088 om oo (by decide +kernel) aiE
def oq:Nat:=eval%D oo
theorem aiG:Chain 27120 oq:=glue 27104 oo oq (by decide +kernel) aiF
def os:Nat:=eval%D oq
theorem aiH:Chain 27136 os:=glue 27120 oq os (by decide +kernel) aiG
def ot:Nat:=eval%D os
theorem aiI:Chain 27152 ot:=glue 27136 os ot (by decide +kernel) aiH
def ou:Nat:=eval%D ot
theorem aiJ:Chain 27168 ou:=glue 27152 ot ou (by decide +kernel) aiI
def ov:Nat:=eval%D ou
theorem aiK:Chain 27184 ov:=glue 27168 ou ov (by decide +kernel) aiJ
def ow:Nat:=eval%D ov
theorem aiL:Chain 27200 ow:=glue 27184 ov ow (by decide +kernel) aiK
def ox:Nat:=eval%D ow
theorem aiM:Chain 27216 ox:=glue 27200 ow ox (by decide +kernel) aiL
def oy:Nat:=eval%D ox
theorem aiN:Chain 27232 oy:=glue 27216 ox oy (by decide +kernel) aiM
def oz:Nat:=eval%D oy
theorem aiO:Chain 27248 oz:=glue 27232 oy oz (by decide +kernel) aiN
def oA:Nat:=eval%D oz
theorem aiP:Chain 27264 oA:=glue 27248 oz oA (by decide +kernel) aiO
def oB:Nat:=eval%D oA
theorem aiQ:Chain 27280 oB:=glue 27264 oA oB (by decide +kernel) aiP
def oC:Nat:=eval%D oB
theorem aiR:Chain 27296 oC:=glue 27280 oB oC (by decide +kernel) aiQ
def oD:Nat:=eval%D oC
theorem aiS:Chain 27312 oD:=glue 27296 oC oD (by decide +kernel) aiR
def oE:Nat:=eval%D oD
theorem aiT:Chain 27328 oE:=glue 27312 oD oE (by decide +kernel) aiS
def oF:Nat:=eval%D oE
theorem aiU:Chain 27344 oF:=glue 27328 oE oF (by decide +kernel) aiT
def oG:Nat:=eval%D oF
theorem aiV:Chain 27360 oG:=glue 27344 oF oG (by decide +kernel) aiU
def oH:Nat:=eval%D oG
theorem aiW:Chain 27376 oH:=glue 27360 oG oH (by decide +kernel) aiV
def oI:Nat:=eval%D oH
theorem aiX:Chain 27392 oI:=glue 27376 oH oI (by decide +kernel) aiW
def oJ:Nat:=eval%D oI
theorem aiY:Chain 27408 oJ:=glue 27392 oI oJ (by decide +kernel) aiX
def oK:Nat:=eval%D oJ
theorem aiZ:Chain 27424 oK:=glue 27408 oJ oK (by decide +kernel) aiY
def oL:Nat:=eval%D oK
theorem aj0:Chain 27440 oL:=glue 27424 oK oL (by decide +kernel) aiZ
def oM:Nat:=eval%D oL
theorem aj1:Chain 27456 oM:=glue 27440 oL oM (by decide +kernel) aj0
def oN:Nat:=eval%D oM
theorem aj2:Chain 27472 oN:=glue 27456 oM oN (by decide +kernel) aj1
def oO:Nat:=eval%D oN
theorem aj3:Chain 27488 oO:=glue 27472 oN oO (by decide +kernel) aj2
def oP:Nat:=eval%D oO
theorem aj4:Chain 27504 oP:=glue 27488 oO oP (by decide +kernel) aj3
def oQ:Nat:=eval%D oP
theorem aj5:Chain 27520 oQ:=glue 27504 oP oQ (by decide +kernel) aj4
def oR:Nat:=eval%D oQ
theorem aj6:Chain 27536 oR:=glue 27520 oQ oR (by decide +kernel) aj5
def oS:Nat:=eval%D oR
theorem aj7:Chain 27552 oS:=glue 27536 oR oS (by decide +kernel) aj6
def oT:Nat:=eval%D oS
theorem aj8:Chain 27568 oT:=glue 27552 oS oT (by decide +kernel) aj7
def oU:Nat:=eval%D oT
theorem aj9:Chain 27584 oU:=glue 27568 oT oU (by decide +kernel) aj8
def oV:Nat:=eval%D oU
theorem aja:Chain 27600 oV:=glue 27584 oU oV (by decide +kernel) aj9
def oW:Nat:=eval%D oV
theorem ajb:Chain 27616 oW:=glue 27600 oV oW (by decide +kernel) aja
def oX:Nat:=eval%D oW
theorem ajc:Chain 27632 oX:=glue 27616 oW oX (by decide +kernel) ajb
def oY:Nat:=eval%D oX
theorem ajd:Chain 27648 oY:=glue 27632 oX oY (by decide +kernel) ajc
def oZ:Nat:=eval%D oY
theorem aje:Chain 27664 oZ:=glue 27648 oY oZ (by decide +kernel) ajd
def p0:Nat:=eval%D oZ
theorem ajf:Chain 27680 p0:=glue 27664 oZ p0 (by decide +kernel) aje
def p3:Nat:=eval%D p0
theorem ajg:Chain 27696 p3:=glue 27680 p0 p3 (by decide +kernel) ajf
def p4:Nat:=eval%D p3
theorem ajh:Chain 27712 p4:=glue 27696 p3 p4 (by decide +kernel) ajg
def p5:Nat:=eval%D p4
theorem aji:Chain 27728 p5:=glue 27712 p4 p5 (by decide +kernel) ajh
def p6:Nat:=eval%D p5
theorem ajj:Chain 27744 p6:=glue 27728 p5 p6 (by decide +kernel) aji
def p7:Nat:=eval%D p6
theorem ajk:Chain 27760 p7:=glue 27744 p6 p7 (by decide +kernel) ajj
def p8:Nat:=eval%D p7
theorem ajl:Chain 27776 p8:=glue 27760 p7 p8 (by decide +kernel) ajk
def p9:Nat:=eval%D p8
theorem ajm:Chain 27792 p9:=glue 27776 p8 p9 (by decide +kernel) ajl
def pa:Nat:=eval%D p9
theorem ajn:Chain 27808 pa:=glue 27792 p9 pa (by decide +kernel) ajm
def pb:Nat:=eval%D pa
theorem ajo:Chain 27824 pb:=glue 27808 pa pb (by decide +kernel) ajn
def pc:Nat:=eval%D pb
theorem ajp:Chain 27840 pc:=glue 27824 pb pc (by decide +kernel) ajo
def pd:Nat:=eval%D pc
theorem ajq:Chain 27856 pd:=glue 27840 pc pd (by decide +kernel) ajp
def pe:Nat:=eval%D pd
theorem ajr:Chain 27872 pe:=glue 27856 pd pe (by decide +kernel) ajq
def pg:Nat:=eval%D pe
theorem ajs:Chain 27888 pg:=glue 27872 pe pg (by decide +kernel) ajr
def ph:Nat:=eval%D pg
theorem ajt:Chain 27904 ph:=glue 27888 pg ph (by decide +kernel) ajs
def pj:Nat:=eval%D ph
theorem aju:Chain 27920 pj:=glue 27904 ph pj (by decide +kernel) ajt
def pk:Nat:=eval%D pj
theorem ajv:Chain 27936 pk:=glue 27920 pj pk (by decide +kernel) aju
def pl:Nat:=eval%D pk
theorem ajw:Chain 27952 pl:=glue 27936 pk pl (by decide +kernel) ajv
def pn:Nat:=eval%D pl
theorem ajx:Chain 27968 pn:=glue 27952 pl pn (by decide +kernel) ajw
def po:Nat:=eval%D pn
theorem ajy:Chain 27984 po:=glue 27968 pn po (by decide +kernel) ajx
def pq:Nat:=eval%D po
theorem ajz:Chain 28000 pq:=glue 27984 po pq (by decide +kernel) ajy
def pr:Nat:=eval%D pq
theorem ajA:Chain 28016 pr:=glue 28000 pq pr (by decide +kernel) ajz
def ps:Nat:=eval%D pr
theorem ajB:Chain 28032 ps:=glue 28016 pr ps (by decide +kernel) ajA
def pv:Nat:=eval%D ps
theorem ajC:Chain 28048 pv:=glue 28032 ps pv (by decide +kernel) ajB
def pw:Nat:=eval%D pv
theorem ajD:Chain 28064 pw:=glue 28048 pv pw (by decide +kernel) ajC
def px:Nat:=eval%D pw
theorem ajE:Chain 28080 px:=glue 28064 pw px (by decide +kernel) ajD
def py:Nat:=eval%D px
theorem ajF:Chain 28096 py:=glue 28080 px py (by decide +kernel) ajE
def pz:Nat:=eval%D py
theorem ajG:Chain 28112 pz:=glue 28096 py pz (by decide +kernel) ajF
def pA:Nat:=eval%D pz
theorem ajH:Chain 28128 pA:=glue 28112 pz pA (by decide +kernel) ajG
def pB:Nat:=eval%D pA
theorem ajI:Chain 28144 pB:=glue 28128 pA pB (by decide +kernel) ajH
def pC:Nat:=eval%D pB
theorem ajJ:Chain 28160 pC:=glue 28144 pB pC (by decide +kernel) ajI
def pD:Nat:=eval%D pC
theorem ajK:Chain 28176 pD:=glue 28160 pC pD (by decide +kernel) ajJ
def pE:Nat:=eval%D pD
theorem ajL:Chain 28192 pE:=glue 28176 pD pE (by decide +kernel) ajK
def pF:Nat:=eval%D pE
theorem ajM:Chain 28208 pF:=glue 28192 pE pF (by decide +kernel) ajL
def pG:Nat:=eval%D pF
theorem ajN:Chain 28224 pG:=glue 28208 pF pG (by decide +kernel) ajM
def pH:Nat:=eval%D pG
theorem ajO:Chain 28240 pH:=glue 28224 pG pH (by decide +kernel) ajN
def pI:Nat:=eval%D pH
theorem ajP:Chain 28256 pI:=glue 28240 pH pI (by decide +kernel) ajO
def pJ:Nat:=eval%D pI
theorem ajQ:Chain 28272 pJ:=glue 28256 pI pJ (by decide +kernel) ajP
def pK:Nat:=eval%D pJ
theorem ajR:Chain 28288 pK:=glue 28272 pJ pK (by decide +kernel) ajQ
def pL:Nat:=eval%D pK
theorem ajS:Chain 28304 pL:=glue 28288 pK pL (by decide +kernel) ajR
def pM:Nat:=eval%D pL
theorem ajT:Chain 28320 pM:=glue 28304 pL pM (by decide +kernel) ajS
def pN:Nat:=eval%D pM
theorem ajU:Chain 28336 pN:=glue 28320 pM pN (by decide +kernel) ajT
def pO:Nat:=eval%D pN
theorem ajV:Chain 28352 pO:=glue 28336 pN pO (by decide +kernel) ajU
def pP:Nat:=eval%D pO
theorem ajW:Chain 28368 pP:=glue 28352 pO pP (by decide +kernel) ajV
def pQ:Nat:=eval%D pP
theorem ajX:Chain 28384 pQ:=glue 28368 pP pQ (by decide +kernel) ajW
def pR:Nat:=eval%D pQ
theorem ajY:Chain 28400 pR:=glue 28384 pQ pR (by decide +kernel) ajX
def pS:Nat:=eval%D pR
theorem ajZ:Chain 28416 pS:=glue 28400 pR pS (by decide +kernel) ajY
def pT:Nat:=eval%D pS
theorem ak0:Chain 28432 pT:=glue 28416 pS pT (by decide +kernel) ajZ
def pU:Nat:=eval%D pT
theorem ak1:Chain 28448 pU:=glue 28432 pT pU (by decide +kernel) ak0
def pV:Nat:=eval%D pU
theorem ak2:Chain 28464 pV:=glue 28448 pU pV (by decide +kernel) ak1
def pW:Nat:=eval%D pV
theorem ak3:Chain 28480 pW:=glue 28464 pV pW (by decide +kernel) ak2
def pX:Nat:=eval%D pW
theorem ak4:Chain 28496 pX:=glue 28480 pW pX (by decide +kernel) ak3
def pY:Nat:=eval%D pX
theorem ak5:Chain 28512 pY:=glue 28496 pX pY (by decide +kernel) ak4
def pZ:Nat:=eval%D pY
theorem ak6:Chain 28528 pZ:=glue 28512 pY pZ (by decide +kernel) ak5
def q0:Nat:=eval%D pZ
theorem ak7:Chain 28544 q0:=glue 28528 pZ q0 (by decide +kernel) ak6
def q1:Nat:=eval%D q0
theorem ak8:Chain 28560 q1:=glue 28544 q0 q1 (by decide +kernel) ak7
def q2:Nat:=eval%D q1
theorem ak9:Chain 28576 q2:=glue 28560 q1 q2 (by decide +kernel) ak8
def q3:Nat:=eval%D q2
theorem aka:Chain 28592 q3:=glue 28576 q2 q3 (by decide +kernel) ak9
def q4:Nat:=eval%D q3
theorem akb:Chain 28608 q4:=glue 28592 q3 q4 (by decide +kernel) aka
def q5:Nat:=eval%D q4
theorem akc:Chain 28624 q5:=glue 28608 q4 q5 (by decide +kernel) akb
def q6:Nat:=eval%D q5
theorem akd:Chain 28640 q6:=glue 28624 q5 q6 (by decide +kernel) akc
def q7:Nat:=eval%D q6
theorem ake:Chain 28656 q7:=glue 28640 q6 q7 (by decide +kernel) akd
def q8:Nat:=eval%D q7
theorem akf:Chain 28672 q8:=glue 28656 q7 q8 (by decide +kernel) ake
def q9:Nat:=eval%D q8
theorem akg:Chain 28688 q9:=glue 28672 q8 q9 (by decide +kernel) akf
def qa:Nat:=eval%D q9
theorem akh:Chain 28704 qa:=glue 28688 q9 qa (by decide +kernel) akg
def qb:Nat:=eval%D qa
theorem aki:Chain 28720 qb:=glue 28704 qa qb (by decide +kernel) akh
def qc:Nat:=eval%D qb
theorem akj:Chain 28736 qc:=glue 28720 qb qc (by decide +kernel) aki
def qd:Nat:=eval%D qc
theorem akk:Chain 28752 qd:=glue 28736 qc qd (by decide +kernel) akj
def qe:Nat:=eval%D qd
theorem akl:Chain 28768 qe:=glue 28752 qd qe (by decide +kernel) akk
def qf:Nat:=eval%D qe
theorem akm:Chain 28784 qf:=glue 28768 qe qf (by decide +kernel) akl
def qg:Nat:=eval%D qf
theorem akn:Chain 28800 qg:=glue 28784 qf qg (by decide +kernel) akm
def qh:Nat:=eval%D qg
theorem ako:Chain 28816 qh:=glue 28800 qg qh (by decide +kernel) akn
def qi:Nat:=eval%D qh
theorem akp:Chain 28832 qi:=glue 28816 qh qi (by decide +kernel) ako
def qj:Nat:=eval%D qi
theorem akq:Chain 28848 qj:=glue 28832 qi qj (by decide +kernel) akp
def qk:Nat:=eval%D qj
theorem akr:Chain 28864 qk:=glue 28848 qj qk (by decide +kernel) akq
def ql:Nat:=eval%D qk
theorem aks:Chain 28880 ql:=glue 28864 qk ql (by decide +kernel) akr
def qm:Nat:=eval%D ql
theorem akt:Chain 28896 qm:=glue 28880 ql qm (by decide +kernel) aks
def qn:Nat:=eval%D qm
theorem aku:Chain 28912 qn:=glue 28896 qm qn (by decide +kernel) akt
def qo:Nat:=eval%D qn
theorem akv:Chain 28928 qo:=glue 28912 qn qo (by decide +kernel) aku
def qr:Nat:=eval%D qo
theorem akw:Chain 28944 qr:=glue 28928 qo qr (by decide +kernel) akv
def qs:Nat:=eval%D qr
theorem akx:Chain 28960 qs:=glue 28944 qr qs (by decide +kernel) akw
def qt:Nat:=eval%D qs
theorem aky:Chain 28976 qt:=glue 28960 qs qt (by decide +kernel) akx
def qu:Nat:=eval%D qt
theorem akz:Chain 28992 qu:=glue 28976 qt qu (by decide +kernel) aky
def qv:Nat:=eval%D qu
theorem akA:Chain 29008 qv:=glue 28992 qu qv (by decide +kernel) akz
def qw:Nat:=eval%D qv
theorem akB:Chain 29024 qw:=glue 29008 qv qw (by decide +kernel) akA
def qx:Nat:=eval%D qw
theorem akC:Chain 29040 qx:=glue 29024 qw qx (by decide +kernel) akB
def qy:Nat:=eval%D qx
theorem akD:Chain 29056 qy:=glue 29040 qx qy (by decide +kernel) akC
def qz:Nat:=eval%D qy
theorem akE:Chain 29072 qz:=glue 29056 qy qz (by decide +kernel) akD
def qA:Nat:=eval%D qz
theorem akF:Chain 29088 qA:=glue 29072 qz qA (by decide +kernel) akE
def qB:Nat:=eval%D qA
theorem akG:Chain 29104 qB:=glue 29088 qA qB (by decide +kernel) akF
def qC:Nat:=eval%D qB
theorem akH:Chain 29120 qC:=glue 29104 qB qC (by decide +kernel) akG
def qD:Nat:=eval%D qC
theorem akI:Chain 29136 qD:=glue 29120 qC qD (by decide +kernel) akH
def qE:Nat:=eval%D qD
theorem akJ:Chain 29152 qE:=glue 29136 qD qE (by decide +kernel) akI
def qF:Nat:=eval%D qE
theorem akK:Chain 29168 qF:=glue 29152 qE qF (by decide +kernel) akJ
def qG:Nat:=eval%D qF
theorem akL:Chain 29184 qG:=glue 29168 qF qG (by decide +kernel) akK
def qH:Nat:=eval%D qG
theorem akM:Chain 29200 qH:=glue 29184 qG qH (by decide +kernel) akL
def qI:Nat:=eval%D qH
theorem akN:Chain 29216 qI:=glue 29200 qH qI (by decide +kernel) akM
def qJ:Nat:=eval%D qI
theorem akO:Chain 29232 qJ:=glue 29216 qI qJ (by decide +kernel) akN
def qK:Nat:=eval%D qJ
theorem akP:Chain 29248 qK:=glue 29232 qJ qK (by decide +kernel) akO
def qL:Nat:=eval%D qK
theorem akQ:Chain 29264 qL:=glue 29248 qK qL (by decide +kernel) akP
def qM:Nat:=eval%D qL
theorem akR:Chain 29280 qM:=glue 29264 qL qM (by decide +kernel) akQ
def qN:Nat:=eval%D qM
theorem akS:Chain 29296 qN:=glue 29280 qM qN (by decide +kernel) akR
def qO:Nat:=eval%D qN
theorem akT:Chain 29312 qO:=glue 29296 qN qO (by decide +kernel) akS
def qP:Nat:=eval%D qO
theorem akU:Chain 29328 qP:=glue 29312 qO qP (by decide +kernel) akT
def qQ:Nat:=eval%D qP
theorem akV:Chain 29344 qQ:=glue 29328 qP qQ (by decide +kernel) akU
def qR:Nat:=eval%D qQ
theorem akW:Chain 29360 qR:=glue 29344 qQ qR (by decide +kernel) akV
def qS:Nat:=eval%D qR
theorem akX:Chain 29376 qS:=glue 29360 qR qS (by decide +kernel) akW
def qT:Nat:=eval%D qS
theorem akY:Chain 29392 qT:=glue 29376 qS qT (by decide +kernel) akX
def qU:Nat:=eval%D qT
theorem akZ:Chain 29408 qU:=glue 29392 qT qU (by decide +kernel) akY
def qV:Nat:=eval%D qU
theorem al0:Chain 29424 qV:=glue 29408 qU qV (by decide +kernel) akZ
def qW:Nat:=eval%D qV
theorem al1:Chain 29440 qW:=glue 29424 qV qW (by decide +kernel) al0
def qX:Nat:=eval%D qW
theorem al2:Chain 29456 qX:=glue 29440 qW qX (by decide +kernel) al1
def qY:Nat:=eval%D qX
theorem al3:Chain 29472 qY:=glue 29456 qX qY (by decide +kernel) al2
def qZ:Nat:=eval%D qY
theorem al4:Chain 29488 qZ:=glue 29472 qY qZ (by decide +kernel) al3
def r0:Nat:=eval%D qZ
theorem al5:Chain 29504 r0:=glue 29488 qZ r0 (by decide +kernel) al4
def r2:Nat:=eval%D r0
theorem al6:Chain 29520 r2:=glue 29504 r0 r2 (by decide +kernel) al5
def r3:Nat:=eval%D r2
theorem al7:Chain 29536 r3:=glue 29520 r2 r3 (by decide +kernel) al6
def r4:Nat:=eval%D r3
theorem al8:Chain 29552 r4:=glue 29536 r3 r4 (by decide +kernel) al7
def r5:Nat:=eval%D r4
theorem al9:Chain 29568 r5:=glue 29552 r4 r5 (by decide +kernel) al8
def r6:Nat:=eval%D r5
theorem ala:Chain 29584 r6:=glue 29568 r5 r6 (by decide +kernel) al9
def r7:Nat:=eval%D r6
theorem alb:Chain 29600 r7:=glue 29584 r6 r7 (by decide +kernel) ala
def r8:Nat:=eval%D r7
theorem alc:Chain 29616 r8:=glue 29600 r7 r8 (by decide +kernel) alb
def r9:Nat:=eval%D r8
theorem ald:Chain 29632 r9:=glue 29616 r8 r9 (by decide +kernel) alc
def ra:Nat:=eval%D r9
theorem ale:Chain 29648 ra:=glue 29632 r9 ra (by decide +kernel) ald
def rb:Nat:=eval%D ra
theorem alf:Chain 29664 rb:=glue 29648 ra rb (by decide +kernel) ale
def rd:Nat:=eval%D rb
theorem alg:Chain 29680 rd:=glue 29664 rb rd (by decide +kernel) alf
def rf:Nat:=eval%D rd
theorem alh:Chain 29696 rf:=glue 29680 rd rf (by decide +kernel) alg
def rg:Nat:=eval%D rf
theorem ali:Chain 29712 rg:=glue 29696 rf rg (by decide +kernel) alh
def rh:Nat:=eval%D rg
theorem alj:Chain 29728 rh:=glue 29712 rg rh (by decide +kernel) ali
def ri:Nat:=eval%D rh
theorem alk:Chain 29744 ri:=glue 29728 rh ri (by decide +kernel) alj
def rj:Nat:=eval%D ri
theorem alm:Chain 29760 rj:=glue 29744 ri rj (by decide +kernel) alk
def rk:Nat:=eval%D rj
theorem aln:Chain 29776 rk:=glue 29760 rj rk (by decide +kernel) alm
def rl:Nat:=eval%D rk
theorem alo:Chain 29792 rl:=glue 29776 rk rl (by decide +kernel) aln
def rm:Nat:=eval%D rl
theorem alp:Chain 29808 rm:=glue 29792 rl rm (by decide +kernel) alo
def rn:Nat:=eval%D rm
theorem alq:Chain 29824 rn:=glue 29808 rm rn (by decide +kernel) alp
def ro:Nat:=eval%D rn
theorem alr:Chain 29840 ro:=glue 29824 rn ro (by decide +kernel) alq
def rp:Nat:=eval%D ro
theorem als:Chain 29856 rp:=glue 29840 ro rp (by decide +kernel) alr
def rq:Nat:=eval%D rp
theorem alu:Chain 29872 rq:=glue 29856 rp rq (by decide +kernel) als
def rr:Nat:=eval%D rq
theorem alv:Chain 29888 rr:=glue 29872 rq rr (by decide +kernel) alu
def rt:Nat:=eval%D rr
theorem alw:Chain 29904 rt:=glue 29888 rr rt (by decide +kernel) alv
def ru:Nat:=eval%D rt
theorem alx:Chain 29920 ru:=glue 29904 rt ru (by decide +kernel) alw
def rv:Nat:=eval%D ru
theorem aly:Chain 29936 rv:=glue 29920 ru rv (by decide +kernel) alx
def rx:Nat:=eval%D rv
theorem alz:Chain 29952 rx:=glue 29936 rv rx (by decide +kernel) aly
def ry:Nat:=eval%D rx
theorem alA:Chain 29968 ry:=glue 29952 rx ry (by decide +kernel) alz
def rz:Nat:=eval%D ry
theorem alB:Chain 29984 rz:=glue 29968 ry rz (by decide +kernel) alA
def rA:Nat:=eval%D rz
theorem alC:Chain 30000 rA:=glue 29984 rz rA (by decide +kernel) alB
def rB:Nat:=eval%D rA
theorem alD:Chain 30016 rB:=glue 30000 rA rB (by decide +kernel) alC
def rC:Nat:=eval%D rB
theorem alE:Chain 30032 rC:=glue 30016 rB rC (by decide +kernel) alD
def rD:Nat:=eval%D rC
theorem alF:Chain 30048 rD:=glue 30032 rC rD (by decide +kernel) alE
def rE:Nat:=eval%D rD
theorem alG:Chain 30064 rE:=glue 30048 rD rE (by decide +kernel) alF
def rF:Nat:=eval%D rE
theorem alH:Chain 30080 rF:=glue 30064 rE rF (by decide +kernel) alG
def rG:Nat:=eval%D rF
theorem alI:Chain 30096 rG:=glue 30080 rF rG (by decide +kernel) alH
def rH:Nat:=eval%D rG
theorem alJ:Chain 30112 rH:=glue 30096 rG rH (by decide +kernel) alI
def rI:Nat:=eval%D rH
theorem alK:Chain 30128 rI:=glue 30112 rH rI (by decide +kernel) alJ
def rJ:Nat:=eval%D rI
theorem alL:Chain 30144 rJ:=glue 30128 rI rJ (by decide +kernel) alK
def rK:Nat:=eval%D rJ
theorem alM:Chain 30160 rK:=glue 30144 rJ rK (by decide +kernel) alL
def rL:Nat:=eval%D rK
theorem alN:Chain 30176 rL:=glue 30160 rK rL (by decide +kernel) alM
def rM:Nat:=eval%D rL
theorem alO:Chain 30192 rM:=glue 30176 rL rM (by decide +kernel) alN
def rN:Nat:=eval%D rM
theorem alP:Chain 30208 rN:=glue 30192 rM rN (by decide +kernel) alO
def rO:Nat:=eval%D rN
theorem alQ:Chain 30224 rO:=glue 30208 rN rO (by decide +kernel) alP
def rP:Nat:=eval%D rO
theorem alR:Chain 30240 rP:=glue 30224 rO rP (by decide +kernel) alQ
def rQ:Nat:=eval%D rP
theorem alS:Chain 30256 rQ:=glue 30240 rP rQ (by decide +kernel) alR
def rR:Nat:=eval%D rQ
theorem alT:Chain 30272 rR:=glue 30256 rQ rR (by decide +kernel) alS
def rS:Nat:=eval%D rR
theorem alU:Chain 30288 rS:=glue 30272 rR rS (by decide +kernel) alT
def rT:Nat:=eval%D rS
theorem alV:Chain 30304 rT:=glue 30288 rS rT (by decide +kernel) alU
def rU:Nat:=eval%D rT
theorem alW:Chain 30320 rU:=glue 30304 rT rU (by decide +kernel) alV
def rV:Nat:=eval%D rU
theorem alX:Chain 30336 rV:=glue 30320 rU rV (by decide +kernel) alW
def rW:Nat:=eval%D rV
theorem alY:Chain 30352 rW:=glue 30336 rV rW (by decide +kernel) alX
def rX:Nat:=eval%D rW
theorem alZ:Chain 30368 rX:=glue 30352 rW rX (by decide +kernel) alY
def rY:Nat:=eval%D rX
theorem am0:Chain 30384 rY:=glue 30368 rX rY (by decide +kernel) alZ
def rZ:Nat:=eval%D rY
theorem am1:Chain 30400 rZ:=glue 30384 rY rZ (by decide +kernel) am0
def s0:Nat:=eval%D rZ
theorem am2:Chain 30416 s0:=glue 30400 rZ s0 (by decide +kernel) am1
def s3:Nat:=eval%D s0
theorem am3:Chain 30432 s3:=glue 30416 s0 s3 (by decide +kernel) am2
def s4:Nat:=eval%D s3
theorem am4:Chain 30448 s4:=glue 30432 s3 s4 (by decide +kernel) am3
def s5:Nat:=eval%D s4
theorem am5:Chain 30464 s5:=glue 30448 s4 s5 (by decide +kernel) am4
def s6:Nat:=eval%D s5
theorem am6:Chain 30480 s6:=glue 30464 s5 s6 (by decide +kernel) am5
def s7:Nat:=eval%D s6
theorem am7:Chain 30496 s7:=glue 30480 s6 s7 (by decide +kernel) am6
def s8:Nat:=eval%D s7
theorem am8:Chain 30512 s8:=glue 30496 s7 s8 (by decide +kernel) am7
def s9:Nat:=eval%D s8
theorem am9:Chain 30528 s9:=glue 30512 s8 s9 (by decide +kernel) am8
def sa:Nat:=eval%D s9
theorem ama:Chain 30544 sa:=glue 30528 s9 sa (by decide +kernel) am9
def sb:Nat:=eval%D sa
theorem amb:Chain 30560 sb:=glue 30544 sa sb (by decide +kernel) ama
def se:Nat:=eval%D sb
theorem amc:Chain 30576 se:=glue 30560 sb se (by decide +kernel) amb
def sf:Nat:=eval%D se
theorem amd:Chain 30592 sf:=glue 30576 se sf (by decide +kernel) amc
def sg:Nat:=eval%D sf
theorem ame:Chain 30608 sg:=glue 30592 sf sg (by decide +kernel) amd
def sh:Nat:=eval%D sg
theorem amf:Chain 30624 sh:=glue 30608 sg sh (by decide +kernel) ame
def si:Nat:=eval%D sh
theorem amg:Chain 30640 si:=glue 30624 sh si (by decide +kernel) amf
def sj:Nat:=eval%D si
theorem amh:Chain 30656 sj:=glue 30640 si sj (by decide +kernel) amg
def sm:Nat:=eval%D sj
theorem ami:Chain 30672 sm:=glue 30656 sj sm (by decide +kernel) amh
def sn:Nat:=eval%D sm
theorem amj:Chain 30688 sn:=glue 30672 sm sn (by decide +kernel) ami
def ss:Nat:=eval%D sn
theorem amk:Chain 30704 ss:=glue 30688 sn ss (by decide +kernel) amj
def su:Nat:=eval%D ss
theorem aml:Chain 30720 su:=glue 30704 ss su (by decide +kernel) amk
def sv:Nat:=eval%D su
theorem amm:Chain 30736 sv:=glue 30720 su sv (by decide +kernel) aml
def sw:Nat:=eval%D sv
theorem amn:Chain 30752 sw:=glue 30736 sv sw (by decide +kernel) amm
def sx:Nat:=eval%D sw
theorem amo:Chain 30768 sx:=glue 30752 sw sx (by decide +kernel) amn
def sy:Nat:=eval%D sx
theorem amp:Chain 30784 sy:=glue 30768 sx sy (by decide +kernel) amo
def sA:Nat:=eval%D sy
theorem amq:Chain 30800 sA:=glue 30784 sy sA (by decide +kernel) amp
def sB:Nat:=eval%D sA
theorem amr:Chain 30816 sB:=glue 30800 sA sB (by decide +kernel) amq
def sC:Nat:=eval%D sB
theorem ams:Chain 30832 sC:=glue 30816 sB sC (by decide +kernel) amr
def sD:Nat:=eval%D sC
theorem amt:Chain 30848 sD:=glue 30832 sC sD (by decide +kernel) ams
def sE:Nat:=eval%D sD
theorem amu:Chain 30864 sE:=glue 30848 sD sE (by decide +kernel) amt
def sF:Nat:=eval%D sE
theorem amv:Chain 30880 sF:=glue 30864 sE sF (by decide +kernel) amu
def sG:Nat:=eval%D sF
theorem amw:Chain 30896 sG:=glue 30880 sF sG (by decide +kernel) amv
def sH:Nat:=eval%D sG
theorem amx:Chain 30912 sH:=glue 30896 sG sH (by decide +kernel) amw
def sI:Nat:=eval%D sH
theorem amy:Chain 30928 sI:=glue 30912 sH sI (by decide +kernel) amx
def sJ:Nat:=eval%D sI
theorem amz:Chain 30944 sJ:=glue 30928 sI sJ (by decide +kernel) amy
def sK:Nat:=eval%D sJ
theorem amA:Chain 30960 sK:=glue 30944 sJ sK (by decide +kernel) amz
def sL:Nat:=eval%D sK
theorem amB:Chain 30976 sL:=glue 30960 sK sL (by decide +kernel) amA
def sM:Nat:=eval%D sL
theorem amC:Chain 30992 sM:=glue 30976 sL sM (by decide +kernel) amB
def sN:Nat:=eval%D sM
theorem amD:Chain 31008 sN:=glue 30992 sM sN (by decide +kernel) amC
def sO:Nat:=eval%D sN
theorem amE:Chain 31024 sO:=glue 31008 sN sO (by decide +kernel) amD
def sP:Nat:=eval%D sO
theorem amF:Chain 31040 sP:=glue 31024 sO sP (by decide +kernel) amE
def sQ:Nat:=eval%D sP
theorem amG:Chain 31056 sQ:=glue 31040 sP sQ (by decide +kernel) amF
def sR:Nat:=eval%D sQ
theorem amH:Chain 31072 sR:=glue 31056 sQ sR (by decide +kernel) amG
def sS:Nat:=eval%D sR
theorem amI:Chain 31088 sS:=glue 31072 sR sS (by decide +kernel) amH
def sT:Nat:=eval%D sS
theorem amJ:Chain 31104 sT:=glue 31088 sS sT (by decide +kernel) amI
def sU:Nat:=eval%D sT
theorem amK:Chain 31120 sU:=glue 31104 sT sU (by decide +kernel) amJ
def sV:Nat:=eval%D sU
theorem amL:Chain 31136 sV:=glue 31120 sU sV (by decide +kernel) amK
def sW:Nat:=eval%D sV
theorem amM:Chain 31152 sW:=glue 31136 sV sW (by decide +kernel) amL
def sX:Nat:=eval%D sW
theorem amN:Chain 31168 sX:=glue 31152 sW sX (by decide +kernel) amM
def sY:Nat:=eval%D sX
theorem amO:Chain 31184 sY:=glue 31168 sX sY (by decide +kernel) amN
def sZ:Nat:=eval%D sY
theorem amP:Chain 31200 sZ:=glue 31184 sY sZ (by decide +kernel) amO
def t3:Nat:=eval%D sZ
theorem amQ:Chain 31216 t3:=glue 31200 sZ t3 (by decide +kernel) amP
def t4:Nat:=eval%D t3
theorem amR:Chain 31232 t4:=glue 31216 t3 t4 (by decide +kernel) amQ
def t5:Nat:=eval%D t4
theorem amS:Chain 31248 t5:=glue 31232 t4 t5 (by decide +kernel) amR
def t6:Nat:=eval%D t5
theorem amT:Chain 31264 t6:=glue 31248 t5 t6 (by decide +kernel) amS
def t7:Nat:=eval%D t6
theorem amU:Chain 31280 t7:=glue 31264 t6 t7 (by decide +kernel) amT
def t8:Nat:=eval%D t7
theorem amV:Chain 31296 t8:=glue 31280 t7 t8 (by decide +kernel) amU
def t9:Nat:=eval%D t8
theorem amW:Chain 31312 t9:=glue 31296 t8 t9 (by decide +kernel) amV
def ta:Nat:=eval%D t9
theorem amX:Chain 31328 ta:=glue 31312 t9 ta (by decide +kernel) amW
def tb:Nat:=eval%D ta
theorem amY:Chain 31344 tb:=glue 31328 ta tb (by decide +kernel) amX
def tc:Nat:=eval%D tb
theorem amZ:Chain 31360 tc:=glue 31344 tb tc (by decide +kernel) amY
def td:Nat:=eval%D tc
theorem an0:Chain 31376 td:=glue 31360 tc td (by decide +kernel) amZ
def te:Nat:=eval%D td
theorem an1:Chain 31392 te:=glue 31376 td te (by decide +kernel) an0
def tf:Nat:=eval%D te
theorem an2:Chain 31408 tf:=glue 31392 te tf (by decide +kernel) an1
def tg:Nat:=eval%D tf
theorem an3:Chain 31424 tg:=glue 31408 tf tg (by decide +kernel) an2
def th:Nat:=eval%D tg
theorem an4:Chain 31440 th:=glue 31424 tg th (by decide +kernel) an3
def ti:Nat:=eval%D th
theorem an5:Chain 31456 ti:=glue 31440 th ti (by decide +kernel) an4
def tj:Nat:=eval%D ti
theorem an6:Chain 31472 tj:=glue 31456 ti tj (by decide +kernel) an5
def tk:Nat:=eval%D tj
theorem an7:Chain 31488 tk:=glue 31472 tj tk (by decide +kernel) an6
def tn:Nat:=eval%D tk
theorem an8:Chain 31504 tn:=glue 31488 tk tn (by decide +kernel) an7
def tp:Nat:=eval%D tn
theorem an9:Chain 31520 tp:=glue 31504 tn tp (by decide +kernel) an8
def tq:Nat:=eval%D tp
theorem ana:Chain 31536 tq:=glue 31520 tp tq (by decide +kernel) an9
def ts:Nat:=eval%D tq
theorem anb:Chain 31552 ts:=glue 31536 tq ts (by decide +kernel) ana
def tu:Nat:=eval%D ts
theorem anc:Chain 31568 tu:=glue 31552 ts tu (by decide +kernel) anb
def tv:Nat:=eval%D tu
theorem ane:Chain 31584 tv:=glue 31568 tu tv (by decide +kernel) anc
def tw:Nat:=eval%D tv
theorem anf:Chain 31600 tw:=glue 31584 tv tw (by decide +kernel) ane
def tx:Nat:=eval%D tw
theorem ang:Chain 31616 tx:=glue 31600 tw tx (by decide +kernel) anf
def tz:Nat:=eval%D tx
theorem anh:Chain 31632 tz:=glue 31616 tx tz (by decide +kernel) ang
def tA:Nat:=eval%D tz
theorem ani:Chain 31648 tA:=glue 31632 tz tA (by decide +kernel) anh
def tB:Nat:=eval%D tA
theorem anj:Chain 31664 tB:=glue 31648 tA tB (by decide +kernel) ani
def tC:Nat:=eval%D tB
theorem ank:Chain 31680 tC:=glue 31664 tB tC (by decide +kernel) anj
def tD:Nat:=eval%D tC
theorem anl:Chain 31696 tD:=glue 31680 tC tD (by decide +kernel) ank
def tE:Nat:=eval%D tD
theorem anm:Chain 31712 tE:=glue 31696 tD tE (by decide +kernel) anl
def tF:Nat:=eval%D tE
theorem ann:Chain 31728 tF:=glue 31712 tE tF (by decide +kernel) anm
def tG:Nat:=eval%D tF
theorem ano:Chain 31744 tG:=glue 31728 tF tG (by decide +kernel) ann
def tH:Nat:=eval%D tG
theorem anp:Chain 31760 tH:=glue 31744 tG tH (by decide +kernel) ano
def tI:Nat:=eval%D tH
theorem anq:Chain 31776 tI:=glue 31760 tH tI (by decide +kernel) anp
def tJ:Nat:=eval%D tI
theorem anr:Chain 31792 tJ:=glue 31776 tI tJ (by decide +kernel) anq
def tK:Nat:=eval%D tJ
theorem ans:Chain 31808 tK:=glue 31792 tJ tK (by decide +kernel) anr
def tL:Nat:=eval%D tK
theorem ant:Chain 31824 tL:=glue 31808 tK tL (by decide +kernel) ans
def tM:Nat:=eval%D tL
theorem anu:Chain 31840 tM:=glue 31824 tL tM (by decide +kernel) ant
def tN:Nat:=eval%D tM
theorem anv:Chain 31856 tN:=glue 31840 tM tN (by decide +kernel) anu
def tO:Nat:=eval%D tN
theorem anw:Chain 31872 tO:=glue 31856 tN tO (by decide +kernel) anv
def tP:Nat:=eval%D tO
theorem anx:Chain 31888 tP:=glue 31872 tO tP (by decide +kernel) anw
def tQ:Nat:=eval%D tP
theorem anz:Chain 31904 tQ:=glue 31888 tP tQ (by decide +kernel) anx
def tR:Nat:=eval%D tQ
theorem anA:Chain 31920 tR:=glue 31904 tQ tR (by decide +kernel) anz
def tS:Nat:=eval%D tR
theorem anB:Chain 31936 tS:=glue 31920 tR tS (by decide +kernel) anA
def tT:Nat:=eval%D tS
theorem anC:Chain 31952 tT:=glue 31936 tS tT (by decide +kernel) anB
def tU:Nat:=eval%D tT
theorem anD:Chain 31968 tU:=glue 31952 tT tU (by decide +kernel) anC
def tV:Nat:=eval%D tU
theorem anE:Chain 31984 tV:=glue 31968 tU tV (by decide +kernel) anD
def tW:Nat:=eval%D tV
theorem anF:Chain 32000 tW:=glue 31984 tV tW (by decide +kernel) anE
def tX:Nat:=eval%D tW
theorem anG:Chain 32016 tX:=glue 32000 tW tX (by decide +kernel) anF
def tY:Nat:=eval%D tX
theorem anH:Chain 32032 tY:=glue 32016 tX tY (by decide +kernel) anG
def tZ:Nat:=eval%D tY
theorem anI:Chain 32048 tZ:=glue 32032 tY tZ (by decide +kernel) anH
def u0:Nat:=eval%D tZ
theorem anJ:Chain 32064 u0:=glue 32048 tZ u0 (by decide +kernel) anI
def u1:Nat:=eval%D u0
theorem anK:Chain 32080 u1:=glue 32064 u0 u1 (by decide +kernel) anJ
def u2:Nat:=eval%D u1
theorem anL:Chain 32096 u2:=glue 32080 u1 u2 (by decide +kernel) anK
def u3:Nat:=eval%D u2
theorem anM:Chain 32112 u3:=glue 32096 u2 u3 (by decide +kernel) anL
def u4:Nat:=eval%D u3
theorem anN:Chain 32128 u4:=glue 32112 u3 u4 (by decide +kernel) anM
def u5:Nat:=eval%D u4
theorem anO:Chain 32144 u5:=glue 32128 u4 u5 (by decide +kernel) anN
def u6:Nat:=eval%D u5
theorem anP:Chain 32160 u6:=glue 32144 u5 u6 (by decide +kernel) anO
def u7:Nat:=eval%D u6
theorem anQ:Chain 32176 u7:=glue 32160 u6 u7 (by decide +kernel) anP
def u8:Nat:=eval%D u7
theorem anR:Chain 32192 u8:=glue 32176 u7 u8 (by decide +kernel) anQ
def u9:Nat:=eval%D u8
theorem anS:Chain 32208 u9:=glue 32192 u8 u9 (by decide +kernel) anR
def ua:Nat:=eval%D u9
theorem anT:Chain 32224 ua:=glue 32208 u9 ua (by decide +kernel) anS
def ub:Nat:=eval%D ua
theorem anU:Chain 32240 ub:=glue 32224 ua ub (by decide +kernel) anT
def uc:Nat:=eval%D ub
theorem anV:Chain 32256 uc:=glue 32240 ub uc (by decide +kernel) anU
def ud:Nat:=eval%D uc
theorem anW:Chain 32272 ud:=glue 32256 uc ud (by decide +kernel) anV
def ue:Nat:=eval%D ud
theorem anX:Chain 32288 ue:=glue 32272 ud ue (by decide +kernel) anW
def uf:Nat:=eval%D ue
theorem anY:Chain 32304 uf:=glue 32288 ue uf (by decide +kernel) anX
def ug:Nat:=eval%D uf
theorem anZ:Chain 32320 ug:=glue 32304 uf ug (by decide +kernel) anY
def uh:Nat:=eval%D ug
theorem ao0:Chain 32336 uh:=glue 32320 ug uh (by decide +kernel) anZ
def ui:Nat:=eval%D uh
theorem ao1:Chain 32352 ui:=glue 32336 uh ui (by decide +kernel) ao0
def uj:Nat:=eval%D ui
theorem ao2:Chain 32368 uj:=glue 32352 ui uj (by decide +kernel) ao1
def uk:Nat:=eval%D uj
theorem ao3:Chain 32384 uk:=glue 32368 uj uk (by decide +kernel) ao2
def um:Nat:=eval%D uk
theorem ao4:Chain 32400 um:=glue 32384 uk um (by decide +kernel) ao3
def uo:Nat:=eval%D um
theorem ao5:Chain 32416 uo:=glue 32400 um uo (by decide +kernel) ao4
def uq:Nat:=eval%D uo
theorem ao6:Chain 32432 uq:=glue 32416 uo uq (by decide +kernel) ao5
def ur:Nat:=eval%D uq
theorem ao7:Chain 32448 ur:=glue 32432 uq ur (by decide +kernel) ao6
def uu:Nat:=eval%D ur
theorem ao8:Chain 32464 uu:=glue 32448 ur uu (by decide +kernel) ao7
def uv:Nat:=eval%D uu
theorem ao9:Chain 32480 uv:=glue 32464 uu uv (by decide +kernel) ao8
def uw:Nat:=eval%D uv
theorem aoa:Chain 32496 uw:=glue 32480 uv uw (by decide +kernel) ao9
def ux:Nat:=eval%D uw
theorem aob:Chain 32512 ux:=glue 32496 uw ux (by decide +kernel) aoa
def uy:Nat:=eval%D ux
theorem aoc:Chain 32528 uy:=glue 32512 ux uy (by decide +kernel) aob
def uz:Nat:=eval%D uy
theorem aod:Chain 32544 uz:=glue 32528 uy uz (by decide +kernel) aoc
def uA:Nat:=eval%D uz
theorem aoe:Chain 32560 uA:=glue 32544 uz uA (by decide +kernel) aod
def uB:Nat:=eval%D uA
theorem aof:Chain 32576 uB:=glue 32560 uA uB (by decide +kernel) aoe
def uC:Nat:=eval%D uB
theorem aog:Chain 32592 uC:=glue 32576 uB uC (by decide +kernel) aof
def uD:Nat:=eval%D uC
theorem aoh:Chain 32608 uD:=glue 32592 uC uD (by decide +kernel) aog
def uE:Nat:=eval%D uD
theorem aoi:Chain 32624 uE:=glue 32608 uD uE (by decide +kernel) aoh
def uF:Nat:=eval%D uE
theorem aoj:Chain 32640 uF:=glue 32624 uE uF (by decide +kernel) aoi
def uG:Nat:=eval%D uF
theorem aok:Chain 32656 uG:=glue 32640 uF uG (by decide +kernel) aoj
def uH:Nat:=eval%D uG
theorem aol:Chain 32672 uH:=glue 32656 uG uH (by decide +kernel) aok
def uI:Nat:=eval%D uH
theorem aom:Chain 32688 uI:=glue 32672 uH uI (by decide +kernel) aol
def uJ:Nat:=eval%D uI
theorem aon:Chain 32704 uJ:=glue 32688 uI uJ (by decide +kernel) aom
def uK:Nat:=eval%D uJ
theorem aoo:Chain 32720 uK:=glue 32704 uJ uK (by decide +kernel) aon
def uL:Nat:=eval%D uK
theorem aop:Chain 32736 uL:=glue 32720 uK uL (by decide +kernel) aoo
def uM:Nat:=eval%D uL
theorem aoq:Chain 32752 uM:=glue 32736 uL uM (by decide +kernel) aop
def uN:Nat:=eval%D uM
theorem aor:Chain 32768 uN:=glue 32752 uM uN (by decide +kernel) aoq
def uO:Nat:=eval%D uN
theorem aos:Chain 32784 uO:=glue 32768 uN uO (by decide +kernel) aor
def uP:Nat:=eval%D uO
theorem aot:Chain 32800 uP:=glue 32784 uO uP (by decide +kernel) aos
def uQ:Nat:=eval%D uP
theorem aou:Chain 32816 uQ:=glue 32800 uP uQ (by decide +kernel) aot
def uR:Nat:=eval%D uQ
theorem aov:Chain 32832 uR:=glue 32816 uQ uR (by decide +kernel) aou
def uS:Nat:=eval%D uR
theorem aow:Chain 32848 uS:=glue 32832 uR uS (by decide +kernel) aov
def uT:Nat:=eval%D uS
theorem aox:Chain 32864 uT:=glue 32848 uS uT (by decide +kernel) aow
def uU:Nat:=eval%D uT
theorem aoy:Chain 32880 uU:=glue 32864 uT uU (by decide +kernel) aox
def uV:Nat:=eval%D uU
theorem aoz:Chain 32896 uV:=glue 32880 uU uV (by decide +kernel) aoy
def uW:Nat:=eval%D uV
theorem aoA:Chain 32912 uW:=glue 32896 uV uW (by decide +kernel) aoz
def uX:Nat:=eval%D uW
theorem aoB:Chain 32928 uX:=glue 32912 uW uX (by decide +kernel) aoA
def uY:Nat:=eval%D uX
theorem aoC:Chain 32944 uY:=glue 32928 uX uY (by decide +kernel) aoB
def uZ:Nat:=eval%D uY
theorem aoD:Chain 32960 uZ:=glue 32944 uY uZ (by decide +kernel) aoC
def v3:Nat:=eval%D uZ
theorem aoE:Chain 32976 v3:=glue 32960 uZ v3 (by decide +kernel) aoD
def v5:Nat:=eval%D v3
theorem aoF:Chain 32992 v5:=glue 32976 v3 v5 (by decide +kernel) aoE
def v7:Nat:=eval%D v5
theorem aoG:Chain 33008 v7:=glue 32992 v5 v7 (by decide +kernel) aoF
def v8:Nat:=eval%D v7
theorem aoH:Chain 33024 v8:=glue 33008 v7 v8 (by decide +kernel) aoG
def v9:Nat:=eval%D v8
theorem aoI:Chain 33040 v9:=glue 33024 v8 v9 (by decide +kernel) aoH
def va:Nat:=eval%D v9
theorem aoJ:Chain 33056 va:=glue 33040 v9 va (by decide +kernel) aoI
def vb:Nat:=eval%D va
theorem aoK:Chain 33072 vb:=glue 33056 va vb (by decide +kernel) aoJ
def vc:Nat:=eval%D vb
theorem aoL:Chain 33088 vc:=glue 33072 vb vc (by decide +kernel) aoK
def vd:Nat:=eval%D vc
theorem aoM:Chain 33104 vd:=glue 33088 vc vd (by decide +kernel) aoL
def ve:Nat:=eval%D vd
theorem aoN:Chain 33120 ve:=glue 33104 vd ve (by decide +kernel) aoM
def vf:Nat:=eval%D ve
theorem aoO:Chain 33136 vf:=glue 33120 ve vf (by decide +kernel) aoN
def vg:Nat:=eval%D vf
theorem aoP:Chain 33152 vg:=glue 33136 vf vg (by decide +kernel) aoO
def vh:Nat:=eval%D vg
theorem aoQ:Chain 33168 vh:=glue 33152 vg vh (by decide +kernel) aoP
def vi:Nat:=eval%D vh
theorem aoR:Chain 33184 vi:=glue 33168 vh vi (by decide +kernel) aoQ
def vj:Nat:=eval%D vi
theorem aoS:Chain 33200 vj:=glue 33184 vi vj (by decide +kernel) aoR
def vk:Nat:=eval%D vj
theorem aoT:Chain 33216 vk:=glue 33200 vj vk (by decide +kernel) aoS
def vl:Nat:=eval%D vk
theorem aoU:Chain 33232 vl:=glue 33216 vk vl (by decide +kernel) aoT
def vm:Nat:=eval%D vl
theorem aoV:Chain 33248 vm:=glue 33232 vl vm (by decide +kernel) aoU
def vn:Nat:=eval%D vm
theorem aoW:Chain 33264 vn:=glue 33248 vm vn (by decide +kernel) aoV
def vo:Nat:=eval%D vn
theorem aoX:Chain 33280 vo:=glue 33264 vn vo (by decide +kernel) aoW
def vq:Nat:=eval%D vo
theorem aoY:Chain 33296 vq:=glue 33280 vo vq (by decide +kernel) aoX
def vr:Nat:=eval%D vq
theorem aoZ:Chain 33312 vr:=glue 33296 vq vr (by decide +kernel) aoY
def vs:Nat:=eval%D vr
theorem ap0:Chain 33328 vs:=glue 33312 vr vs (by decide +kernel) aoZ
def vt:Nat:=eval%D vs
theorem ap1:Chain 33344 vt:=glue 33328 vs vt (by decide +kernel) ap0
def vu:Nat:=eval%D vt
theorem ap2:Chain 33360 vu:=glue 33344 vt vu (by decide +kernel) ap1
def vv:Nat:=eval%D vu
theorem ap3:Chain 33376 vv:=glue 33360 vu vv (by decide +kernel) ap2
def vw:Nat:=eval%D vv
theorem ap4:Chain 33392 vw:=glue 33376 vv vw (by decide +kernel) ap3
def vx:Nat:=eval%D vw
theorem ap5:Chain 33408 vx:=glue 33392 vw vx (by decide +kernel) ap4
def vy:Nat:=eval%D vx
theorem ap6:Chain 33424 vy:=glue 33408 vx vy (by decide +kernel) ap5
def vz:Nat:=eval%D vy
theorem ap7:Chain 33440 vz:=glue 33424 vy vz (by decide +kernel) ap6
def vA:Nat:=eval%D vz
theorem ap8:Chain 33456 vA:=glue 33440 vz vA (by decide +kernel) ap7
def vB:Nat:=eval%D vA
theorem ap9:Chain 33472 vB:=glue 33456 vA vB (by decide +kernel) ap8
def vC:Nat:=eval%D vB
theorem apa:Chain 33488 vC:=glue 33472 vB vC (by decide +kernel) ap9
def vD:Nat:=eval%D vC
theorem apb:Chain 33504 vD:=glue 33488 vC vD (by decide +kernel) apa
def vE:Nat:=eval%D vD
theorem apc:Chain 33520 vE:=glue 33504 vD vE (by decide +kernel) apb
def vF:Nat:=eval%D vE
theorem apd:Chain 33536 vF:=glue 33520 vE vF (by decide +kernel) apc
def vG:Nat:=eval%D vF
theorem ape:Chain 33552 vG:=glue 33536 vF vG (by decide +kernel) apd
def vH:Nat:=eval%D vG
theorem apf:Chain 33568 vH:=glue 33552 vG vH (by decide +kernel) ape
def vI:Nat:=eval%D vH
theorem apg:Chain 33584 vI:=glue 33568 vH vI (by decide +kernel) apf
def vJ:Nat:=eval%D vI
theorem aph:Chain 33600 vJ:=glue 33584 vI vJ (by decide +kernel) apg
def vK:Nat:=eval%D vJ
theorem api:Chain 33616 vK:=glue 33600 vJ vK (by decide +kernel) aph
def vL:Nat:=eval%D vK
theorem apj:Chain 33632 vL:=glue 33616 vK vL (by decide +kernel) api
def vM:Nat:=eval%D vL
theorem apk:Chain 33648 vM:=glue 33632 vL vM (by decide +kernel) apj
def vN:Nat:=eval%D vM
theorem apl:Chain 33664 vN:=glue 33648 vM vN (by decide +kernel) apk
def vO:Nat:=eval%D vN
theorem apm:Chain 33680 vO:=glue 33664 vN vO (by decide +kernel) apl
def vP:Nat:=eval%D vO
theorem apn:Chain 33696 vP:=glue 33680 vO vP (by decide +kernel) apm
def vQ:Nat:=eval%D vP
theorem apo:Chain 33712 vQ:=glue 33696 vP vQ (by decide +kernel) apn
def vR:Nat:=eval%D vQ
theorem apq:Chain 33728 vR:=glue 33712 vQ vR (by decide +kernel) apo
def vS:Nat:=eval%D vR
theorem apr:Chain 33744 vS:=glue 33728 vR vS (by decide +kernel) apq
def vT:Nat:=eval%D vS
theorem aps:Chain 33760 vT:=glue 33744 vS vT (by decide +kernel) apr
def vU:Nat:=eval%D vT
theorem apt:Chain 33776 vU:=glue 33760 vT vU (by decide +kernel) aps
def vV:Nat:=eval%D vU
theorem apu:Chain 33792 vV:=glue 33776 vU vV (by decide +kernel) apt
def vW:Nat:=eval%D vV
theorem apv:Chain 33808 vW:=glue 33792 vV vW (by decide +kernel) apu
def vX:Nat:=eval%D vW
theorem apw:Chain 33824 vX:=glue 33808 vW vX (by decide +kernel) apv
def vY:Nat:=eval%D vX
theorem apx:Chain 33840 vY:=glue 33824 vX vY (by decide +kernel) apw
def vZ:Nat:=eval%D vY
theorem apy:Chain 33856 vZ:=glue 33840 vY vZ (by decide +kernel) apx
def wa:Nat:=eval%D vZ
theorem apz:Chain 33872 wa:=glue 33856 vZ wa (by decide +kernel) apy
def wb:Nat:=eval%D wa
theorem apA:Chain 33888 wb:=glue 33872 wa wb (by decide +kernel) apz
def wc:Nat:=eval%D wb
theorem apB:Chain 33904 wc:=glue 33888 wb wc (by decide +kernel) apA
def wd:Nat:=eval%D wc
theorem apC:Chain 33920 wd:=glue 33904 wc wd (by decide +kernel) apB
def we:Nat:=eval%D wd
theorem apD:Chain 33936 we:=glue 33920 wd we (by decide +kernel) apC
def wg:Nat:=eval%D we
theorem apE:Chain 33952 wg:=glue 33936 we wg (by decide +kernel) apD
def wh:Nat:=eval%D wg
theorem apF:Chain 33968 wh:=glue 33952 wg wh (by decide +kernel) apE
def wj:Nat:=eval%D wh
theorem apG:Chain 33984 wj:=glue 33968 wh wj (by decide +kernel) apF
def wk:Nat:=eval%D wj
theorem apH:Chain 34000 wk:=glue 33984 wj wk (by decide +kernel) apG
def wm:Nat:=eval%D wk
theorem apI:Chain 34016 wm:=glue 34000 wk wm (by decide +kernel) apH
def wq:Nat:=eval%D wm
theorem apJ:Chain 34032 wq:=glue 34016 wm wq (by decide +kernel) apI
def wt:Nat:=eval%D wq
theorem apK:Chain 34048 wt:=glue 34032 wq wt (by decide +kernel) apJ
def wu:Nat:=eval%D wt
theorem apL:Chain 34064 wu:=glue 34048 wt wu (by decide +kernel) apK
def wv:Nat:=eval%D wu
theorem apM:Chain 34080 wv:=glue 34064 wu wv (by decide +kernel) apL
def wx:Nat:=eval%D wv
theorem apN:Chain 34096 wx:=glue 34080 wv wx (by decide +kernel) apM
def wy:Nat:=eval%D wx
theorem apO:Chain 34112 wy:=glue 34096 wx wy (by decide +kernel) apN
def wz:Nat:=eval%D wy
theorem apP:Chain 34128 wz:=glue 34112 wy wz (by decide +kernel) apO
def wA:Nat:=eval%D wz
theorem apQ:Chain 34144 wA:=glue 34128 wz wA (by decide +kernel) apP
def wB:Nat:=eval%D wA
theorem apR:Chain 34160 wB:=glue 34144 wA wB (by decide +kernel) apQ
def wC:Nat:=eval%D wB
theorem apS:Chain 34176 wC:=glue 34160 wB wC (by decide +kernel) apR
def wD:Nat:=eval%D wC
theorem apT:Chain 34192 wD:=glue 34176 wC wD (by decide +kernel) apS
def wE:Nat:=eval%D wD
theorem apU:Chain 34208 wE:=glue 34192 wD wE (by decide +kernel) apT
def wF:Nat:=eval%D wE
theorem apV:Chain 34224 wF:=glue 34208 wE wF (by decide +kernel) apU
def wG:Nat:=eval%D wF
theorem apW:Chain 34240 wG:=glue 34224 wF wG (by decide +kernel) apV
def wH:Nat:=eval%D wG
theorem apX:Chain 34256 wH:=glue 34240 wG wH (by decide +kernel) apW
def wI:Nat:=eval%D wH
theorem apY:Chain 34272 wI:=glue 34256 wH wI (by decide +kernel) apX
def wJ:Nat:=eval%D wI
theorem apZ:Chain 34288 wJ:=glue 34272 wI wJ (by decide +kernel) apY
def wK:Nat:=eval%D wJ
theorem aq0:Chain 34304 wK:=glue 34288 wJ wK (by decide +kernel) apZ
def wL:Nat:=eval%D wK
theorem aq1:Chain 34320 wL:=glue 34304 wK wL (by decide +kernel) aq0
def wM:Nat:=eval%D wL
theorem aq2:Chain 34336 wM:=glue 34320 wL wM (by decide +kernel) aq1
def wN:Nat:=eval%D wM
theorem aq3:Chain 34352 wN:=glue 34336 wM wN (by decide +kernel) aq2
def wO:Nat:=eval%D wN
theorem aq4:Chain 34368 wO:=glue 34352 wN wO (by decide +kernel) aq3
def wP:Nat:=eval%D wO
theorem aq5:Chain 34384 wP:=glue 34368 wO wP (by decide +kernel) aq4
def wQ:Nat:=eval%D wP
theorem aq6:Chain 34400 wQ:=glue 34384 wP wQ (by decide +kernel) aq5
def wR:Nat:=eval%D wQ
theorem aq7:Chain 34416 wR:=glue 34400 wQ wR (by decide +kernel) aq6
def wS:Nat:=eval%D wR
theorem aq8:Chain 34432 wS:=glue 34416 wR wS (by decide +kernel) aq7
def wT:Nat:=eval%D wS
theorem aq9:Chain 34448 wT:=glue 34432 wS wT (by decide +kernel) aq8
def wU:Nat:=eval%D wT
theorem aqa:Chain 34464 wU:=glue 34448 wT wU (by decide +kernel) aq9
def wV:Nat:=eval%D wU
theorem aqb:Chain 34480 wV:=glue 34464 wU wV (by decide +kernel) aqa
def wW:Nat:=eval%D wV
theorem aqc:Chain 34496 wW:=glue 34480 wV wW (by decide +kernel) aqb
def wX:Nat:=eval%D wW
theorem aqd:Chain 34512 wX:=glue 34496 wW wX (by decide +kernel) aqc
def wY:Nat:=eval%D wX
theorem aqe:Chain 34528 wY:=glue 34512 wX wY (by decide +kernel) aqd
def wZ:Nat:=eval%D wY
theorem aqf:Chain 34544 wZ:=glue 34528 wY wZ (by decide +kernel) aqe
def x0:Nat:=eval%D wZ
theorem aqg:Chain 34560 x0:=glue 34544 wZ x0 (by decide +kernel) aqf
def x1:Nat:=eval%D x0
theorem aqh:Chain 34576 x1:=glue 34560 x0 x1 (by decide +kernel) aqg
def x2:Nat:=eval%D x1
theorem aqi:Chain 34592 x2:=glue 34576 x1 x2 (by decide +kernel) aqh
def x3:Nat:=eval%D x2
theorem aqj:Chain 34608 x3:=glue 34592 x2 x3 (by decide +kernel) aqi
def x4:Nat:=eval%D x3
theorem aqk:Chain 34624 x4:=glue 34608 x3 x4 (by decide +kernel) aqj
def x5:Nat:=eval%D x4
theorem aql:Chain 34640 x5:=glue 34624 x4 x5 (by decide +kernel) aqk
def x6:Nat:=eval%D x5
theorem aqm:Chain 34656 x6:=glue 34640 x5 x6 (by decide +kernel) aql
def x7:Nat:=eval%D x6
theorem aqn:Chain 34672 x7:=glue 34656 x6 x7 (by decide +kernel) aqm
def x8:Nat:=eval%D x7
theorem aqo:Chain 34688 x8:=glue 34672 x7 x8 (by decide +kernel) aqn
def x9:Nat:=eval%D x8
theorem aqp:Chain 34704 x9:=glue 34688 x8 x9 (by decide +kernel) aqo
def xb:Nat:=eval%D x9
theorem aqq:Chain 34720 xb:=glue 34704 x9 xb (by decide +kernel) aqp
def xc:Nat:=eval%D xb
theorem aqr:Chain 34736 xc:=glue 34720 xb xc (by decide +kernel) aqq
def xd:Nat:=eval%D xc
theorem aqs:Chain 34752 xd:=glue 34736 xc xd (by decide +kernel) aqr
def xe:Nat:=eval%D xd
theorem aqt:Chain 34768 xe:=glue 34752 xd xe (by decide +kernel) aqs
def xf:Nat:=eval%D xe
theorem aqu:Chain 34784 xf:=glue 34768 xe xf (by decide +kernel) aqt
def xg:Nat:=eval%D xf
theorem aqv:Chain 34800 xg:=glue 34784 xf xg (by decide +kernel) aqu
def xh:Nat:=eval%D xg
theorem aqw:Chain 34816 xh:=glue 34800 xg xh (by decide +kernel) aqv
def xi:Nat:=eval%D xh
theorem aqx:Chain 34832 xi:=glue 34816 xh xi (by decide +kernel) aqw
def xj:Nat:=eval%D xi
theorem aqy:Chain 34848 xj:=glue 34832 xi xj (by decide +kernel) aqx
def xk:Nat:=eval%D xj
theorem aqz:Chain 34864 xk:=glue 34848 xj xk (by decide +kernel) aqy
def xl:Nat:=eval%D xk
theorem aqA:Chain 34880 xl:=glue 34864 xk xl (by decide +kernel) aqz
def xm:Nat:=eval%D xl
theorem aqB:Chain 34896 xm:=glue 34880 xl xm (by decide +kernel) aqA
def xo:Nat:=eval%D xm
theorem aqC:Chain 34912 xo:=glue 34896 xm xo (by decide +kernel) aqB
def xp:Nat:=eval%D xo
theorem aqD:Chain 34928 xp:=glue 34912 xo xp (by decide +kernel) aqC
def xq:Nat:=eval%D xp
theorem aqE:Chain 34944 xq:=glue 34928 xp xq (by decide +kernel) aqD
def xr:Nat:=eval%D xq
theorem aqF:Chain 34960 xr:=glue 34944 xq xr (by decide +kernel) aqE
def xt:Nat:=eval%D xr
theorem aqG:Chain 34976 xt:=glue 34960 xr xt (by decide +kernel) aqF
def xu:Nat:=eval%D xt
theorem aqH:Chain 34992 xu:=glue 34976 xt xu (by decide +kernel) aqG
def xv:Nat:=eval%D xu
theorem aqI:Chain 35008 xv:=glue 34992 xu xv (by decide +kernel) aqH
def xw:Nat:=eval%D xv
theorem aqJ:Chain 35024 xw:=glue 35008 xv xw (by decide +kernel) aqI
def xx:Nat:=eval%D xw
theorem aqK:Chain 35040 xx:=glue 35024 xw xx (by decide +kernel) aqJ
def xy:Nat:=eval%D xx
theorem aqL:Chain 35056 xy:=glue 35040 xx xy (by decide +kernel) aqK
def xA:Nat:=eval%D xy
theorem aqM:Chain 35072 xA:=glue 35056 xy xA (by decide +kernel) aqL
def xB:Nat:=eval%D xA
theorem aqN:Chain 35088 xB:=glue 35072 xA xB (by decide +kernel) aqM
def xC:Nat:=eval%D xB
theorem aqO:Chain 35104 xC:=glue 35088 xB xC (by decide +kernel) aqN
def xD:Nat:=eval%D xC
theorem aqP:Chain 35120 xD:=glue 35104 xC xD (by decide +kernel) aqO
def xE:Nat:=eval%D xD
theorem aqQ:Chain 35136 xE:=glue 35120 xD xE (by decide +kernel) aqP
def xF:Nat:=eval%D xE
theorem aqR:Chain 35152 xF:=glue 35136 xE xF (by decide +kernel) aqQ
def xG:Nat:=eval%D xF
theorem aqS:Chain 35168 xG:=glue 35152 xF xG (by decide +kernel) aqR
def xH:Nat:=eval%D xG
theorem aqT:Chain 35184 xH:=glue 35168 xG xH (by decide +kernel) aqS
def xI:Nat:=eval%D xH
theorem aqU:Chain 35200 xI:=glue 35184 xH xI (by decide +kernel) aqT
def xJ:Nat:=eval%D xI
theorem aqV:Chain 35216 xJ:=glue 35200 xI xJ (by decide +kernel) aqU
def xK:Nat:=eval%D xJ
theorem aqW:Chain 35232 xK:=glue 35216 xJ xK (by decide +kernel) aqV
def xL:Nat:=eval%D xK
theorem aqX:Chain 35248 xL:=glue 35232 xK xL (by decide +kernel) aqW
def xM:Nat:=eval%D xL
theorem aqY:Chain 35264 xM:=glue 35248 xL xM (by decide +kernel) aqX
def xN:Nat:=eval%D xM
theorem aqZ:Chain 35280 xN:=glue 35264 xM xN (by decide +kernel) aqY
def xO:Nat:=eval%D xN
theorem ar0:Chain 35296 xO:=glue 35280 xN xO (by decide +kernel) aqZ
def xP:Nat:=eval%D xO
theorem ar1:Chain 35312 xP:=glue 35296 xO xP (by decide +kernel) ar0
def xQ:Nat:=eval%D xP
theorem ar2:Chain 35328 xQ:=glue 35312 xP xQ (by decide +kernel) ar1
def xR:Nat:=eval%D xQ
theorem ar3:Chain 35344 xR:=glue 35328 xQ xR (by decide +kernel) ar2
def xS:Nat:=eval%D xR
theorem ar4:Chain 35360 xS:=glue 35344 xR xS (by decide +kernel) ar3
def xT:Nat:=eval%D xS
theorem ar5:Chain 35376 xT:=glue 35360 xS xT (by decide +kernel) ar4
def xU:Nat:=eval%D xT
theorem ar6:Chain 35392 xU:=glue 35376 xT xU (by decide +kernel) ar5
def xV:Nat:=eval%D xU
theorem ar7:Chain 35408 xV:=glue 35392 xU xV (by decide +kernel) ar6
def xW:Nat:=eval%D xV
theorem ar8:Chain 35424 xW:=glue 35408 xV xW (by decide +kernel) ar7
def xX:Nat:=eval%D xW
theorem ar9:Chain 35440 xX:=glue 35424 xW xX (by decide +kernel) ar8
def xY:Nat:=eval%D xX
theorem ara:Chain 35456 xY:=glue 35440 xX xY (by decide +kernel) ar9
def xZ:Nat:=eval%D xY
theorem arb:Chain 35472 xZ:=glue 35456 xY xZ (by decide +kernel) ara
def y0:Nat:=eval%D xZ
theorem arc:Chain 35488 y0:=glue 35472 xZ y0 (by decide +kernel) arb
def y1:Nat:=eval%D y0
theorem ard:Chain 35504 y1:=glue 35488 y0 y1 (by decide +kernel) arc
def y2:Nat:=eval%D y1
theorem are:Chain 35520 y2:=glue 35504 y1 y2 (by decide +kernel) ard
def y3:Nat:=eval%D y2
theorem arf:Chain 35536 y3:=glue 35520 y2 y3 (by decide +kernel) are
def y4:Nat:=eval%D y3
theorem arh:Chain 35552 y4:=glue 35536 y3 y4 (by decide +kernel) arf
def y5:Nat:=eval%D y4
theorem ari:Chain 35568 y5:=glue 35552 y4 y5 (by decide +kernel) arh
def y6:Nat:=eval%D y5
theorem arj:Chain 35584 y6:=glue 35568 y5 y6 (by decide +kernel) ari
def y7:Nat:=eval%D y6
theorem ark:Chain 35600 y7:=glue 35584 y6 y7 (by decide +kernel) arj
def y8:Nat:=eval%D y7
theorem arl:Chain 35616 y8:=glue 35600 y7 y8 (by decide +kernel) ark
def y9:Nat:=eval%D y8
theorem arn:Chain 35632 y9:=glue 35616 y8 y9 (by decide +kernel) arl
def ya:Nat:=eval%D y9
theorem aro:Chain 35648 ya:=glue 35632 y9 ya (by decide +kernel) arn
def yb:Nat:=eval%D ya
theorem arp:Chain 35664 yb:=glue 35648 ya yb (by decide +kernel) aro
def yc:Nat:=eval%D yb
theorem arq:Chain 35680 yc:=glue 35664 yb yc (by decide +kernel) arp
def yd:Nat:=eval%D yc
theorem ars:Chain 35696 yd:=glue 35680 yc yd (by decide +kernel) arq
def ye:Nat:=eval%D yd
theorem art:Chain 35712 ye:=glue 35696 yd ye (by decide +kernel) ars
def yf:Nat:=eval%D ye
theorem aru:Chain 35728 yf:=glue 35712 ye yf (by decide +kernel) art
def yg:Nat:=eval%D yf
theorem arv:Chain 35744 yg:=glue 35728 yf yg (by decide +kernel) aru
def yh:Nat:=eval%D yg
theorem arw:Chain 35760 yh:=glue 35744 yg yh (by decide +kernel) arv
def yi:Nat:=eval%D yh
theorem arx:Chain 35776 yi:=glue 35760 yh yi (by decide +kernel) arw
def yj:Nat:=eval%D yi
theorem ary:Chain 35792 yj:=glue 35776 yi yj (by decide +kernel) arx
def yk:Nat:=eval%D yj
theorem arz:Chain 35808 yk:=glue 35792 yj yk (by decide +kernel) ary
def yl:Nat:=eval%D yk
theorem arA:Chain 35824 yl:=glue 35808 yk yl (by decide +kernel) arz
def ym:Nat:=eval%D yl
theorem arB:Chain 35840 ym:=glue 35824 yl ym (by decide +kernel) arA
def yo:Nat:=eval%D ym
theorem arC:Chain 35856 yo:=glue 35840 ym yo (by decide +kernel) arB
def yp:Nat:=eval%D yo
theorem arD:Chain 35872 yp:=glue 35856 yo yp (by decide +kernel) arC
def yq:Nat:=eval%D yp
theorem arE:Chain 35888 yq:=glue 35872 yp yq (by decide +kernel) arD
def yr:Nat:=eval%D yq
theorem arF:Chain 35904 yr:=glue 35888 yq yr (by decide +kernel) arE
def ys:Nat:=eval%D yr
theorem arG:Chain 35920 ys:=glue 35904 yr ys (by decide +kernel) arF
def yt:Nat:=eval%D ys
theorem arH:Chain 35936 yt:=glue 35920 ys yt (by decide +kernel) arG
def yu:Nat:=eval%D yt
theorem arI:Chain 35952 yu:=glue 35936 yt yu (by decide +kernel) arH
def yv:Nat:=eval%D yu
theorem arJ:Chain 35968 yv:=glue 35952 yu yv (by decide +kernel) arI
def yw:Nat:=eval%D yv
theorem arK:Chain 35984 yw:=glue 35968 yv yw (by decide +kernel) arJ
def yx:Nat:=eval%D yw
theorem arL:Chain 36000 yx:=glue 35984 yw yx (by decide +kernel) arK
def yy:Nat:=eval%D yx
theorem arM:Chain 36016 yy:=glue 36000 yx yy (by decide +kernel) arL
def yA:Nat:=eval%D yy
theorem arN:Chain 36032 yA:=glue 36016 yy yA (by decide +kernel) arM
def yB:Nat:=eval%D yA
theorem arO:Chain 36048 yB:=glue 36032 yA yB (by decide +kernel) arN
def yC:Nat:=eval%D yB
theorem arP:Chain 36064 yC:=glue 36048 yB yC (by decide +kernel) arO
def yD:Nat:=eval%D yC
theorem arQ:Chain 36080 yD:=glue 36064 yC yD (by decide +kernel) arP
def yE:Nat:=eval%D yD
theorem arR:Chain 36096 yE:=glue 36080 yD yE (by decide +kernel) arQ
def yF:Nat:=eval%D yE
theorem arS:Chain 36112 yF:=glue 36096 yE yF (by decide +kernel) arR
def yG:Nat:=eval%D yF
theorem arT:Chain 36128 yG:=glue 36112 yF yG (by decide +kernel) arS
def yH:Nat:=eval%D yG
theorem arU:Chain 36144 yH:=glue 36128 yG yH (by decide +kernel) arT
def yI:Nat:=eval%D yH
theorem arV:Chain 36160 yI:=glue 36144 yH yI (by decide +kernel) arU
def yJ:Nat:=eval%D yI
theorem arW:Chain 36176 yJ:=glue 36160 yI yJ (by decide +kernel) arV
def yK:Nat:=eval%D yJ
theorem arX:Chain 36192 yK:=glue 36176 yJ yK (by decide +kernel) arW
def yL:Nat:=eval%D yK
theorem arY:Chain 36208 yL:=glue 36192 yK yL (by decide +kernel) arX
def yM:Nat:=eval%D yL
theorem arZ:Chain 36224 yM:=glue 36208 yL yM (by decide +kernel) arY
def yN:Nat:=eval%D yM
theorem as0:Chain 36240 yN:=glue 36224 yM yN (by decide +kernel) arZ
def yO:Nat:=eval%D yN
theorem as1:Chain 36256 yO:=glue 36240 yN yO (by decide +kernel) as0
def yP:Nat:=eval%D yO
theorem as2:Chain 36272 yP:=glue 36256 yO yP (by decide +kernel) as1
def yQ:Nat:=eval%D yP
theorem as3:Chain 36288 yQ:=glue 36272 yP yQ (by decide +kernel) as2
def yR:Nat:=eval%D yQ
theorem as4:Chain 36304 yR:=glue 36288 yQ yR (by decide +kernel) as3
def yS:Nat:=eval%D yR
theorem as5:Chain 36320 yS:=glue 36304 yR yS (by decide +kernel) as4
def yT:Nat:=eval%D yS
theorem as6:Chain 36336 yT:=glue 36320 yS yT (by decide +kernel) as5
def yU:Nat:=eval%D yT
theorem as7:Chain 36352 yU:=glue 36336 yT yU (by decide +kernel) as6
def yV:Nat:=eval%D yU
theorem as8:Chain 36368 yV:=glue 36352 yU yV (by decide +kernel) as7
def yW:Nat:=eval%D yV
theorem as9:Chain 36384 yW:=glue 36368 yV yW (by decide +kernel) as8
def yX:Nat:=eval%D yW
theorem asa:Chain 36400 yX:=glue 36384 yW yX (by decide +kernel) as9
def yY:Nat:=eval%D yX
theorem asb:Chain 36416 yY:=glue 36400 yX yY (by decide +kernel) asa
def yZ:Nat:=eval%D yY
theorem asc:Chain 36432 yZ:=glue 36416 yY yZ (by decide +kernel) asb
def z0:Nat:=eval%D yZ
theorem asd:Chain 36448 z0:=glue 36432 yZ z0 (by decide +kernel) asc
def z1:Nat:=eval%D z0
theorem ase:Chain 36464 z1:=glue 36448 z0 z1 (by decide +kernel) asd
def z2:Nat:=eval%D z1
theorem asf:Chain 36480 z2:=glue 36464 z1 z2 (by decide +kernel) ase
def z3:Nat:=eval%D z2
theorem asg:Chain 36496 z3:=glue 36480 z2 z3 (by decide +kernel) asf
def z4:Nat:=eval%D z3
theorem ash:Chain 36512 z4:=glue 36496 z3 z4 (by decide +kernel) asg
def z5:Nat:=eval%D z4
theorem asi:Chain 36528 z5:=glue 36512 z4 z5 (by decide +kernel) ash
def z6:Nat:=eval%D z5
theorem asj:Chain 36544 z6:=glue 36528 z5 z6 (by decide +kernel) asi
def z7:Nat:=eval%D z6
theorem asl:Chain 36560 z7:=glue 36544 z6 z7 (by decide +kernel) asj
def z8:Nat:=eval%D z7
theorem asm:Chain 36576 z8:=glue 36560 z7 z8 (by decide +kernel) asl
def z9:Nat:=eval%D z8
theorem asn:Chain 36592 z9:=glue 36576 z8 z9 (by decide +kernel) asm
def za:Nat:=eval%D z9
theorem aso:Chain 36608 za:=glue 36592 z9 za (by decide +kernel) asn
def zb:Nat:=eval%D za
theorem asp:Chain 36624 zb:=glue 36608 za zb (by decide +kernel) aso
def zc:Nat:=eval%D zb
theorem asq:Chain 36640 zc:=glue 36624 zb zc (by decide +kernel) asp
def zd:Nat:=eval%D zc
theorem asr:Chain 36656 zd:=glue 36640 zc zd (by decide +kernel) asq
def ze:Nat:=eval%D zd
theorem ass:Chain 36672 ze:=glue 36656 zd ze (by decide +kernel) asr
def zf:Nat:=eval%D ze
theorem ast:Chain 36688 zf:=glue 36672 ze zf (by decide +kernel) ass
def zg:Nat:=eval%D zf
theorem asu:Chain 36704 zg:=glue 36688 zf zg (by decide +kernel) ast
def zh:Nat:=eval%D zg
theorem asv:Chain 36720 zh:=glue 36704 zg zh (by decide +kernel) asu
def zi:Nat:=eval%D zh
theorem asw:Chain 36736 zi:=glue 36720 zh zi (by decide +kernel) asv
def zj:Nat:=eval%D zi
theorem asx:Chain 36752 zj:=glue 36736 zi zj (by decide +kernel) asw
def zk:Nat:=eval%D zj
theorem asy:Chain 36768 zk:=glue 36752 zj zk (by decide +kernel) asx
def zl:Nat:=eval%D zk
theorem asz:Chain 36784 zl:=glue 36768 zk zl (by decide +kernel) asy
def zm:Nat:=eval%D zl
theorem asA:Chain 36800 zm:=glue 36784 zl zm (by decide +kernel) asz
def zn:Nat:=eval%D zm
theorem asB:Chain 36816 zn:=glue 36800 zm zn (by decide +kernel) asA
def zo:Nat:=eval%D zn
theorem asC:Chain 36832 zo:=glue 36816 zn zo (by decide +kernel) asB
def zq:Nat:=eval%D zo
theorem asD:Chain 36848 zq:=glue 36832 zo zq (by decide +kernel) asC
def zr:Nat:=eval%D zq
theorem asE:Chain 36864 zr:=glue 36848 zq zr (by decide +kernel) asD
def zs:Nat:=eval%D zr
theorem asF:Chain 36880 zs:=glue 36864 zr zs (by decide +kernel) asE
def zt:Nat:=eval%D zs
theorem asG:Chain 36896 zt:=glue 36880 zs zt (by decide +kernel) asF
def zu:Nat:=eval%D zt
theorem asH:Chain 36912 zu:=glue 36896 zt zu (by decide +kernel) asG
def zv:Nat:=eval%D zu
theorem asI:Chain 36928 zv:=glue 36912 zu zv (by decide +kernel) asH
def zw:Nat:=eval%D zv
theorem asJ:Chain 36944 zw:=glue 36928 zv zw (by decide +kernel) asI
def zx:Nat:=eval%D zw
theorem asK:Chain 36960 zx:=glue 36944 zw zx (by decide +kernel) asJ
def zy:Nat:=eval%D zx
theorem asL:Chain 36976 zy:=glue 36960 zx zy (by decide +kernel) asK
def zz:Nat:=eval%D zy
theorem asM:Chain 36992 zz:=glue 36976 zy zz (by decide +kernel) asL
def zA:Nat:=eval%D zz
theorem asN:Chain 37008 zA:=glue 36992 zz zA (by decide +kernel) asM
def zB:Nat:=eval%D zA
theorem asO:Chain 37024 zB:=glue 37008 zA zB (by decide +kernel) asN
def zC:Nat:=eval%D zB
theorem asP:Chain 37040 zC:=glue 37024 zB zC (by decide +kernel) asO
def zD:Nat:=eval%D zC
theorem asQ:Chain 37056 zD:=glue 37040 zC zD (by decide +kernel) asP
def zE:Nat:=eval%D zD
theorem asR:Chain 37072 zE:=glue 37056 zD zE (by decide +kernel) asQ
def zF:Nat:=eval%D zE
theorem asS:Chain 37088 zF:=glue 37072 zE zF (by decide +kernel) asR
def zG:Nat:=eval%D zF
theorem asT:Chain 37104 zG:=glue 37088 zF zG (by decide +kernel) asS
def zH:Nat:=eval%D zG
theorem asU:Chain 37120 zH:=glue 37104 zG zH (by decide +kernel) asT
def zI:Nat:=eval%D zH
theorem asV:Chain 37136 zI:=glue 37120 zH zI (by decide +kernel) asU
def zJ:Nat:=eval%D zI
theorem asW:Chain 37152 zJ:=glue 37136 zI zJ (by decide +kernel) asV
def zK:Nat:=eval%D zJ
theorem asX:Chain 37168 zK:=glue 37152 zJ zK (by decide +kernel) asW
def zL:Nat:=eval%D zK
theorem asY:Chain 37184 zL:=glue 37168 zK zL (by decide +kernel) asX
def zM:Nat:=eval%D zL
theorem asZ:Chain 37200 zM:=glue 37184 zL zM (by decide +kernel) asY
def zN:Nat:=eval%D zM
theorem at0:Chain 37216 zN:=glue 37200 zM zN (by decide +kernel) asZ
def zO:Nat:=eval%D zN
theorem at1:Chain 37232 zO:=glue 37216 zN zO (by decide +kernel) at0
def zP:Nat:=eval%D zO
theorem at2:Chain 37248 zP:=glue 37232 zO zP (by decide +kernel) at1
def zQ:Nat:=eval%D zP
theorem at3:Chain 37264 zQ:=glue 37248 zP zQ (by decide +kernel) at2
def zR:Nat:=eval%D zQ
theorem at4:Chain 37280 zR:=glue 37264 zQ zR (by decide +kernel) at3
def zS:Nat:=eval%D zR
theorem at5:Chain 37296 zS:=glue 37280 zR zS (by decide +kernel) at4
def zT:Nat:=eval%D zS
theorem at6:Chain 37312 zT:=glue 37296 zS zT (by decide +kernel) at5
def zU:Nat:=eval%D zT
theorem at7:Chain 37328 zU:=glue 37312 zT zU (by decide +kernel) at6
def zV:Nat:=eval%D zU
theorem at8:Chain 37344 zV:=glue 37328 zU zV (by decide +kernel) at7
def zW:Nat:=eval%D zV
theorem at9:Chain 37360 zW:=glue 37344 zV zW (by decide +kernel) at8
def zX:Nat:=eval%D zW
theorem ata:Chain 37376 zX:=glue 37360 zW zX (by decide +kernel) at9
def zY:Nat:=eval%D zX
theorem atb:Chain 37392 zY:=glue 37376 zX zY (by decide +kernel) ata
def zZ:Nat:=eval%D zY
theorem atc:Chain 37408 zZ:=glue 37392 zY zZ (by decide +kernel) atb
def A0:Nat:=eval%D zZ
theorem atd:Chain 37424 A0:=glue 37408 zZ A0 (by decide +kernel) atc
def A1:Nat:=eval%D A0
theorem ate:Chain 37440 A1:=glue 37424 A0 A1 (by decide +kernel) atd
def A2:Nat:=eval%D A1
theorem atf:Chain 37456 A2:=glue 37440 A1 A2 (by decide +kernel) ate
def A3:Nat:=eval%D A2
theorem atg:Chain 37472 A3:=glue 37456 A2 A3 (by decide +kernel) atf
def A4:Nat:=eval%D A3
theorem ath:Chain 37488 A4:=glue 37472 A3 A4 (by decide +kernel) atg
def A5:Nat:=eval%D A4
theorem ati:Chain 37504 A5:=glue 37488 A4 A5 (by decide +kernel) ath
def A6:Nat:=eval%D A5
theorem atj:Chain 37520 A6:=glue 37504 A5 A6 (by decide +kernel) ati
def A7:Nat:=eval%D A6
theorem atk:Chain 37536 A7:=glue 37520 A6 A7 (by decide +kernel) atj
def A8:Nat:=eval%D A7
theorem atl:Chain 37552 A8:=glue 37536 A7 A8 (by decide +kernel) atk
def A9:Nat:=eval%D A8
theorem atm:Chain 37568 A9:=glue 37552 A8 A9 (by decide +kernel) atl
def Aa:Nat:=eval%D A9
theorem atn:Chain 37584 Aa:=glue 37568 A9 Aa (by decide +kernel) atm
def Ac:Nat:=eval%D Aa
theorem ato:Chain 37600 Ac:=glue 37584 Aa Ac (by decide +kernel) atn
def Ad:Nat:=eval%D Ac
theorem atp:Chain 37616 Ad:=glue 37600 Ac Ad (by decide +kernel) ato
def Ae:Nat:=eval%D Ad
theorem atq:Chain 37632 Ae:=glue 37616 Ad Ae (by decide +kernel) atp
def Af:Nat:=eval%D Ae
theorem atr:Chain 37648 Af:=glue 37632 Ae Af (by decide +kernel) atq
def Ag:Nat:=eval%D Af
theorem ats:Chain 37664 Ag:=glue 37648 Af Ag (by decide +kernel) atr
def Ah:Nat:=eval%D Ag
theorem att:Chain 37680 Ah:=glue 37664 Ag Ah (by decide +kernel) ats
def Ai:Nat:=eval%D Ah
theorem atu:Chain 37696 Ai:=glue 37680 Ah Ai (by decide +kernel) att
def Aj:Nat:=eval%D Ai
theorem atv:Chain 37712 Aj:=glue 37696 Ai Aj (by decide +kernel) atu
def Ak:Nat:=eval%D Aj
theorem atw:Chain 37728 Ak:=glue 37712 Aj Ak (by decide +kernel) atv
def Al:Nat:=eval%D Ak
theorem atx:Chain 37744 Al:=glue 37728 Ak Al (by decide +kernel) atw
def Am:Nat:=eval%D Al
theorem aty:Chain 37760 Am:=glue 37744 Al Am (by decide +kernel) atx
def An:Nat:=eval%D Am
theorem atz:Chain 37776 An:=glue 37760 Am An (by decide +kernel) aty
def Ao:Nat:=eval%D An
theorem atA:Chain 37792 Ao:=glue 37776 An Ao (by decide +kernel) atz
def Ap:Nat:=eval%D Ao
theorem atB:Chain 37808 Ap:=glue 37792 Ao Ap (by decide +kernel) atA
def Aq:Nat:=eval%D Ap
theorem atC:Chain 37824 Aq:=glue 37808 Ap Aq (by decide +kernel) atB
def Ar:Nat:=eval%D Aq
theorem atD:Chain 37840 Ar:=glue 37824 Aq Ar (by decide +kernel) atC
def As:Nat:=eval%D Ar
theorem atE:Chain 37856 As:=glue 37840 Ar As (by decide +kernel) atD
def At:Nat:=eval%D As
theorem atF:Chain 37872 At:=glue 37856 As At (by decide +kernel) atE
def Au:Nat:=eval%D At
theorem atG:Chain 37888 Au:=glue 37872 At Au (by decide +kernel) atF
def Av:Nat:=eval%D Au
theorem atH:Chain 37904 Av:=glue 37888 Au Av (by decide +kernel) atG
def Aw:Nat:=eval%D Av
theorem atI:Chain 37920 Aw:=glue 37904 Av Aw (by decide +kernel) atH
def Ax:Nat:=eval%D Aw
theorem atJ:Chain 37936 Ax:=glue 37920 Aw Ax (by decide +kernel) atI
def Ay:Nat:=eval%D Ax
theorem atK:Chain 37952 Ay:=glue 37936 Ax Ay (by decide +kernel) atJ
def Az:Nat:=eval%D Ay
theorem atL:Chain 37968 Az:=glue 37952 Ay Az (by decide +kernel) atK
def AA:Nat:=eval%D Az
theorem atM:Chain 37984 AA:=glue 37968 Az AA (by decide +kernel) atL
def AB:Nat:=eval%D AA
theorem atN:Chain 38000 AB:=glue 37984 AA AB (by decide +kernel) atM
def AC:Nat:=eval%D AB
theorem atO:Chain 38016 AC:=glue 38000 AB AC (by decide +kernel) atN
def AD:Nat:=eval%D AC
theorem atP:Chain 38032 AD:=glue 38016 AC AD (by decide +kernel) atO
def AE:Nat:=eval%D AD
theorem atQ:Chain 38048 AE:=glue 38032 AD AE (by decide +kernel) atP
def AF:Nat:=eval%D AE
theorem atR:Chain 38064 AF:=glue 38048 AE AF (by decide +kernel) atQ
def AG:Nat:=eval%D AF
theorem atS:Chain 38080 AG:=glue 38064 AF AG (by decide +kernel) atR
def AH:Nat:=eval%D AG
theorem atT:Chain 38096 AH:=glue 38080 AG AH (by decide +kernel) atS
def AI:Nat:=eval%D AH
theorem atU:Chain 38112 AI:=glue 38096 AH AI (by decide +kernel) atT
def AJ:Nat:=eval%D AI
theorem atV:Chain 38128 AJ:=glue 38112 AI AJ (by decide +kernel) atU
def AK:Nat:=eval%D AJ
theorem atW:Chain 38144 AK:=glue 38128 AJ AK (by decide +kernel) atV
def AL:Nat:=eval%D AK
theorem atX:Chain 38160 AL:=glue 38144 AK AL (by decide +kernel) atW
def AM:Nat:=eval%D AL
theorem atY:Chain 38176 AM:=glue 38160 AL AM (by decide +kernel) atX
def AN:Nat:=eval%D AM
theorem atZ:Chain 38192 AN:=glue 38176 AM AN (by decide +kernel) atY
def AO:Nat:=eval%D AN
theorem au0:Chain 38208 AO:=glue 38192 AN AO (by decide +kernel) atZ
def AP:Nat:=eval%D AO
theorem au1:Chain 38224 AP:=glue 38208 AO AP (by decide +kernel) au0
def AQ:Nat:=eval%D AP
theorem au2:Chain 38240 AQ:=glue 38224 AP AQ (by decide +kernel) au1
def AR:Nat:=eval%D AQ
theorem au3:Chain 38256 AR:=glue 38240 AQ AR (by decide +kernel) au2
def AS:Nat:=eval%D AR
theorem au4:Chain 38272 AS:=glue 38256 AR AS (by decide +kernel) au3
def AT:Nat:=eval%D AS
theorem au5:Chain 38288 AT:=glue 38272 AS AT (by decide +kernel) au4
def AU:Nat:=eval%D AT
theorem au6:Chain 38304 AU:=glue 38288 AT AU (by decide +kernel) au5
def AV:Nat:=eval%D AU
theorem au7:Chain 38320 AV:=glue 38304 AU AV (by decide +kernel) au6
def AW:Nat:=eval%D AV
theorem au8:Chain 38336 AW:=glue 38320 AV AW (by decide +kernel) au7
def AX:Nat:=eval%D AW
theorem au9:Chain 38352 AX:=glue 38336 AW AX (by decide +kernel) au8
def AY:Nat:=eval%D AX
theorem aua:Chain 38368 AY:=glue 38352 AX AY (by decide +kernel) au9
def AZ:Nat:=eval%D AY
theorem aub:Chain 38384 AZ:=glue 38368 AY AZ (by decide +kernel) aua
def B0:Nat:=eval%D AZ
theorem auc:Chain 38400 B0:=glue 38384 AZ B0 (by decide +kernel) aub
def B1:Nat:=eval%D B0
theorem aud:Chain 38416 B1:=glue 38400 B0 B1 (by decide +kernel) auc
def B2:Nat:=eval%D B1
theorem aue:Chain 38432 B2:=glue 38416 B1 B2 (by decide +kernel) aud
def B3:Nat:=eval%D B2
theorem auf:Chain 38448 B3:=glue 38432 B2 B3 (by decide +kernel) aue
def B4:Nat:=eval%D B3
theorem aug:Chain 38464 B4:=glue 38448 B3 B4 (by decide +kernel) auf
def B5:Nat:=eval%D B4
theorem auh:Chain 38480 B5:=glue 38464 B4 B5 (by decide +kernel) aug
def B6:Nat:=eval%D B5
theorem aui:Chain 38496 B6:=glue 38480 B5 B6 (by decide +kernel) auh
def B7:Nat:=eval%D B6
theorem auj:Chain 38512 B7:=glue 38496 B6 B7 (by decide +kernel) aui
def B8:Nat:=eval%D B7
theorem auk:Chain 38528 B8:=glue 38512 B7 B8 (by decide +kernel) auj
def B9:Nat:=eval%D B8
theorem aul:Chain 38544 B9:=glue 38528 B8 B9 (by decide +kernel) auk
def Ba:Nat:=eval%D B9
theorem aum:Chain 38560 Ba:=glue 38544 B9 Ba (by decide +kernel) aul
def Bb:Nat:=eval%D Ba
theorem aun:Chain 38576 Bb:=glue 38560 Ba Bb (by decide +kernel) aum
def Bc:Nat:=eval%D Bb
theorem auo:Chain 38592 Bc:=glue 38576 Bb Bc (by decide +kernel) aun
def Bd:Nat:=eval%D Bc
theorem aup:Chain 38608 Bd:=glue 38592 Bc Bd (by decide +kernel) auo
def Be:Nat:=eval%D Bd
theorem auq:Chain 38624 Be:=glue 38608 Bd Be (by decide +kernel) aup
def Bf:Nat:=eval%D Be
theorem aur:Chain 38640 Bf:=glue 38624 Be Bf (by decide +kernel) auq
def Bg:Nat:=eval%D Bf
theorem aus:Chain 38656 Bg:=glue 38640 Bf Bg (by decide +kernel) aur
def Bh:Nat:=eval%D Bg
theorem auu:Chain 38672 Bh:=glue 38656 Bg Bh (by decide +kernel) aus
def Bi:Nat:=eval%D Bh
theorem auv:Chain 38688 Bi:=glue 38672 Bh Bi (by decide +kernel) auu
def Bj:Nat:=eval%D Bi
theorem auw:Chain 38704 Bj:=glue 38688 Bi Bj (by decide +kernel) auv
def Bk:Nat:=eval%D Bj
theorem auy:Chain 38720 Bk:=glue 38704 Bj Bk (by decide +kernel) auw
def Bl:Nat:=eval%D Bk
theorem auz:Chain 38736 Bl:=glue 38720 Bk Bl (by decide +kernel) auy
def Bm:Nat:=eval%D Bl
theorem auA:Chain 38752 Bm:=glue 38736 Bl Bm (by decide +kernel) auz
def Bn:Nat:=eval%D Bm
theorem auB:Chain 38768 Bn:=glue 38752 Bm Bn (by decide +kernel) auA
def Bo:Nat:=eval%D Bn
theorem auC:Chain 38784 Bo:=glue 38768 Bn Bo (by decide +kernel) auB
def Bp:Nat:=eval%D Bo
theorem auD:Chain 38800 Bp:=glue 38784 Bo Bp (by decide +kernel) auC
def Bq:Nat:=eval%D Bp
theorem auE:Chain 38816 Bq:=glue 38800 Bp Bq (by decide +kernel) auD
def Br:Nat:=eval%D Bq
theorem auF:Chain 38832 Br:=glue 38816 Bq Br (by decide +kernel) auE
def Bs:Nat:=eval%D Br
theorem auG:Chain 38848 Bs:=glue 38832 Br Bs (by decide +kernel) auF
def Bt:Nat:=eval%D Bs
theorem auH:Chain 38864 Bt:=glue 38848 Bs Bt (by decide +kernel) auG
def Bu:Nat:=eval%D Bt
theorem auI:Chain 38880 Bu:=glue 38864 Bt Bu (by decide +kernel) auH
def Bv:Nat:=eval%D Bu
theorem auJ:Chain 38896 Bv:=glue 38880 Bu Bv (by decide +kernel) auI
def Bw:Nat:=eval%D Bv
theorem auK:Chain 38912 Bw:=glue 38896 Bv Bw (by decide +kernel) auJ
def Bx:Nat:=eval%D Bw
theorem auL:Chain 38928 Bx:=glue 38912 Bw Bx (by decide +kernel) auK
def By:Nat:=eval%D Bx
theorem auM:Chain 38944 By:=glue 38928 Bx By (by decide +kernel) auL
def Bz:Nat:=eval%D By
theorem auN:Chain 38960 Bz:=glue 38944 By Bz (by decide +kernel) auM
def BA:Nat:=eval%D Bz
theorem auO:Chain 38976 BA:=glue 38960 Bz BA (by decide +kernel) auN
def BB:Nat:=eval%D BA
theorem auP:Chain 38992 BB:=glue 38976 BA BB (by decide +kernel) auO
def BC:Nat:=eval%D BB
theorem auQ:Chain 39008 BC:=glue 38992 BB BC (by decide +kernel) auP
def BD:Nat:=eval%D BC
theorem auR:Chain 39024 BD:=glue 39008 BC BD (by decide +kernel) auQ
def BE:Nat:=eval%D BD
theorem auS:Chain 39040 BE:=glue 39024 BD BE (by decide +kernel) auR
def BF:Nat:=eval%D BE
theorem auT:Chain 39056 BF:=glue 39040 BE BF (by decide +kernel) auS
def BG:Nat:=eval%D BF
theorem auU:Chain 39072 BG:=glue 39056 BF BG (by decide +kernel) auT
def BH:Nat:=eval%D BG
theorem auV:Chain 39088 BH:=glue 39072 BG BH (by decide +kernel) auU
def BI:Nat:=eval%D BH
theorem auW:Chain 39104 BI:=glue 39088 BH BI (by decide +kernel) auV
def BJ:Nat:=eval%D BI
theorem auX:Chain 39120 BJ:=glue 39104 BI BJ (by decide +kernel) auW
def BK:Nat:=eval%D BJ
theorem auY:Chain 39136 BK:=glue 39120 BJ BK (by decide +kernel) auX
def BL:Nat:=eval%D BK
theorem auZ:Chain 39152 BL:=glue 39136 BK BL (by decide +kernel) auY
def BM:Nat:=eval%D BL
theorem av0:Chain 39168 BM:=glue 39152 BL BM (by decide +kernel) auZ
def BN:Nat:=eval%D BM
theorem av1:Chain 39184 BN:=glue 39168 BM BN (by decide +kernel) av0
def BO:Nat:=eval%D BN
theorem av2:Chain 39200 BO:=glue 39184 BN BO (by decide +kernel) av1
def BP:Nat:=eval%D BO
theorem av3:Chain 39216 BP:=glue 39200 BO BP (by decide +kernel) av2
def BQ:Nat:=eval%D BP
theorem av4:Chain 39232 BQ:=glue 39216 BP BQ (by decide +kernel) av3
def BR:Nat:=eval%D BQ
theorem av5:Chain 39248 BR:=glue 39232 BQ BR (by decide +kernel) av4
def BS:Nat:=eval%D BR
theorem av6:Chain 39264 BS:=glue 39248 BR BS (by decide +kernel) av5
def BT:Nat:=eval%D BS
theorem av7:Chain 39280 BT:=glue 39264 BS BT (by decide +kernel) av6
def BU:Nat:=eval%D BT
theorem av8:Chain 39296 BU:=glue 39280 BT BU (by decide +kernel) av7
def BV:Nat:=eval%D BU
theorem av9:Chain 39312 BV:=glue 39296 BU BV (by decide +kernel) av8
def BW:Nat:=eval%D BV
theorem ava:Chain 39328 BW:=glue 39312 BV BW (by decide +kernel) av9
def BX:Nat:=eval%D BW
theorem avb:Chain 39344 BX:=glue 39328 BW BX (by decide +kernel) ava
def BY:Nat:=eval%D BX
theorem avc:Chain 39360 BY:=glue 39344 BX BY (by decide +kernel) avb
def BZ:Nat:=eval%D BY
theorem avd:Chain 39376 BZ:=glue 39360 BY BZ (by decide +kernel) avc
def C2:Nat:=eval%D BZ
theorem ave:Chain 39392 C2:=glue 39376 BZ C2 (by decide +kernel) avd
def C3:Nat:=eval%D C2
theorem avf:Chain 39408 C3:=glue 39392 C2 C3 (by decide +kernel) ave
def C4:Nat:=eval%D C3
theorem avh:Chain 39424 C4:=glue 39408 C3 C4 (by decide +kernel) avf
def C5:Nat:=eval%D C4
theorem avi:Chain 39440 C5:=glue 39424 C4 C5 (by decide +kernel) avh
def C6:Nat:=eval%D C5
theorem avj:Chain 39456 C6:=glue 39440 C5 C6 (by decide +kernel) avi
def C7:Nat:=eval%D C6
theorem avk:Chain 39472 C7:=glue 39456 C6 C7 (by decide +kernel) avj
def C8:Nat:=eval%D C7
theorem avl:Chain 39488 C8:=glue 39472 C7 C8 (by decide +kernel) avk
def C9:Nat:=eval%D C8
theorem avm:Chain 39504 C9:=glue 39488 C8 C9 (by decide +kernel) avl
def Ca:Nat:=eval%D C9
theorem avn:Chain 39520 Ca:=glue 39504 C9 Ca (by decide +kernel) avm
def Cc:Nat:=eval%D Ca
theorem avo:Chain 39536 Cc:=glue 39520 Ca Cc (by decide +kernel) avn
def Cd:Nat:=eval%D Cc
theorem avp:Chain 39552 Cd:=glue 39536 Cc Cd (by decide +kernel) avo
def Ce:Nat:=eval%D Cd
theorem avq:Chain 39568 Ce:=glue 39552 Cd Ce (by decide +kernel) avp
def Cf:Nat:=eval%D Ce
theorem avr:Chain 39584 Cf:=glue 39568 Ce Cf (by decide +kernel) avq
def Cg:Nat:=eval%D Cf
theorem avs:Chain 39600 Cg:=glue 39584 Cf Cg (by decide +kernel) avr
def Ch:Nat:=eval%D Cg
theorem avt:Chain 39616 Ch:=glue 39600 Cg Ch (by decide +kernel) avs
def Ci:Nat:=eval%D Ch
theorem avu:Chain 39632 Ci:=glue 39616 Ch Ci (by decide +kernel) avt
def Cj:Nat:=eval%D Ci
theorem avv:Chain 39648 Cj:=glue 39632 Ci Cj (by decide +kernel) avu
def Ck:Nat:=eval%D Cj
theorem avw:Chain 39664 Ck:=glue 39648 Cj Ck (by decide +kernel) avv
def Cl:Nat:=eval%D Ck
theorem avx:Chain 39680 Cl:=glue 39664 Ck Cl (by decide +kernel) avw
def Cm:Nat:=eval%D Cl
theorem avy:Chain 39696 Cm:=glue 39680 Cl Cm (by decide +kernel) avx
def Cn:Nat:=eval%D Cm
theorem avz:Chain 39712 Cn:=glue 39696 Cm Cn (by decide +kernel) avy
def Co:Nat:=eval%D Cn
theorem avA:Chain 39728 Co:=glue 39712 Cn Co (by decide +kernel) avz
def Cp:Nat:=eval%D Co
theorem avB:Chain 39744 Cp:=glue 39728 Co Cp (by decide +kernel) avA
def Cq:Nat:=eval%D Cp
theorem avC:Chain 39760 Cq:=glue 39744 Cp Cq (by decide +kernel) avB
def Cr:Nat:=eval%D Cq
theorem avD:Chain 39776 Cr:=glue 39760 Cq Cr (by decide +kernel) avC
def Cs:Nat:=eval%D Cr
theorem avE:Chain 39792 Cs:=glue 39776 Cr Cs (by decide +kernel) avD
def Ct:Nat:=eval%D Cs
theorem avF:Chain 39808 Ct:=glue 39792 Cs Ct (by decide +kernel) avE
def Cu:Nat:=eval%D Ct
theorem avG:Chain 39824 Cu:=glue 39808 Ct Cu (by decide +kernel) avF
def Cv:Nat:=eval%D Cu
theorem avH:Chain 39840 Cv:=glue 39824 Cu Cv (by decide +kernel) avG
def Cw:Nat:=eval%D Cv
theorem avI:Chain 39856 Cw:=glue 39840 Cv Cw (by decide +kernel) avH
def Cx:Nat:=eval%D Cw
theorem avJ:Chain 39872 Cx:=glue 39856 Cw Cx (by decide +kernel) avI
def Cy:Nat:=eval%D Cx
theorem avK:Chain 39888 Cy:=glue 39872 Cx Cy (by decide +kernel) avJ
def Cz:Nat:=eval%D Cy
theorem avL:Chain 39904 Cz:=glue 39888 Cy Cz (by decide +kernel) avK
def CA:Nat:=eval%D Cz
theorem avM:Chain 39920 CA:=glue 39904 Cz CA (by decide +kernel) avL
def CB:Nat:=eval%D CA
theorem avN:Chain 39936 CB:=glue 39920 CA CB (by decide +kernel) avM
def CD:Nat:=eval%D CB
theorem avO:Chain 39952 CD:=glue 39936 CB CD (by decide +kernel) avN
def CE:Nat:=eval%D CD
theorem avP:Chain 39968 CE:=glue 39952 CD CE (by decide +kernel) avO
def CF:Nat:=eval%D CE
theorem avQ:Chain 39984 CF:=glue 39968 CE CF (by decide +kernel) avP
def CI:Nat:=eval%D CF
theorem avR:Chain 40000 CI:=glue 39984 CF CI (by decide +kernel) avQ
def CJ:Nat:=eval%D CI
theorem avS:Chain 40016 CJ:=glue 40000 CI CJ (by decide +kernel) avR
def CK:Nat:=eval%D CJ
theorem avT:Chain 40032 CK:=glue 40016 CJ CK (by decide +kernel) avS
def CL:Nat:=eval%D CK
theorem avU:Chain 40048 CL:=glue 40032 CK CL (by decide +kernel) avT
def CM:Nat:=eval%D CL
theorem avV:Chain 40064 CM:=glue 40048 CL CM (by decide +kernel) avU
def CN:Nat:=eval%D CM
theorem avW:Chain 40080 CN:=glue 40064 CM CN (by decide +kernel) avV
def CO:Nat:=eval%D CN
theorem avX:Chain 40096 CO:=glue 40080 CN CO (by decide +kernel) avW
def CP:Nat:=eval%D CO
theorem avY:Chain 40112 CP:=glue 40096 CO CP (by decide +kernel) avX
def CQ:Nat:=eval%D CP
theorem avZ:Chain 40128 CQ:=glue 40112 CP CQ (by decide +kernel) avY
def CR:Nat:=eval%D CQ
theorem aw0:Chain 40144 CR:=glue 40128 CQ CR (by decide +kernel) avZ
def CS:Nat:=eval%D CR
theorem aw1:Chain 40160 CS:=glue 40144 CR CS (by decide +kernel) aw0
def CT:Nat:=eval%D CS
theorem aw2:Chain 40176 CT:=glue 40160 CS CT (by decide +kernel) aw1
def CV:Nat:=eval%D CT
theorem aw3:Chain 40192 CV:=glue 40176 CT CV (by decide +kernel) aw2
def CW:Nat:=eval%D CV
theorem aw4:Chain 40208 CW:=glue 40192 CV CW (by decide +kernel) aw3
def CX:Nat:=eval%D CW
theorem aw5:Chain 40224 CX:=glue 40208 CW CX (by decide +kernel) aw4
def CY:Nat:=eval%D CX
theorem aw6:Chain 40240 CY:=glue 40224 CX CY (by decide +kernel) aw5
def CZ:Nat:=eval%D CY
theorem aw7:Chain 40256 CZ:=glue 40240 CY CZ (by decide +kernel) aw6
def D0:Nat:=eval%D CZ
theorem aw8:Chain 40272 D0:=glue 40256 CZ D0 (by decide +kernel) aw7
def D1:Nat:=eval%D D0
theorem aw9:Chain 40288 D1:=glue 40272 D0 D1 (by decide +kernel) aw8
def D3:Nat:=eval%D D1
theorem awa:Chain 40304 D3:=glue 40288 D1 D3 (by decide +kernel) aw9
def D4:Nat:=eval%D D3
theorem awb:Chain 40320 D4:=glue 40304 D3 D4 (by decide +kernel) awa
def D5:Nat:=eval%D D4
theorem awc:Chain 40336 D5:=glue 40320 D4 D5 (by decide +kernel) awb
def D6:Nat:=eval%D D5
theorem awd:Chain 40352 D6:=glue 40336 D5 D6 (by decide +kernel) awc
def D7:Nat:=eval%D D6
theorem awe:Chain 40368 D7:=glue 40352 D6 D7 (by decide +kernel) awd
def D8:Nat:=eval%D D7
theorem awf:Chain 40384 D8:=glue 40368 D7 D8 (by decide +kernel) awe
def D9:Nat:=eval%D D8
theorem awg:Chain 40400 D9:=glue 40384 D8 D9 (by decide +kernel) awf
def Da:Nat:=eval%D D9
theorem awh:Chain 40416 Da:=glue 40400 D9 Da (by decide +kernel) awg
def Db:Nat:=eval%D Da
theorem awi:Chain 40432 Db:=glue 40416 Da Db (by decide +kernel) awh
def Dc:Nat:=eval%D Db
theorem awj:Chain 40448 Dc:=glue 40432 Db Dc (by decide +kernel) awi
def Dd:Nat:=eval%D Dc
theorem awk:Chain 40464 Dd:=glue 40448 Dc Dd (by decide +kernel) awj
def De:Nat:=eval%D Dd
theorem awl:Chain 40480 De:=glue 40464 Dd De (by decide +kernel) awk
def Df:Nat:=eval%D De
theorem awm:Chain 40496 Df:=glue 40480 De Df (by decide +kernel) awl
def Dg:Nat:=eval%D Df
theorem awn:Chain 40512 Dg:=glue 40496 Df Dg (by decide +kernel) awm
def Dh:Nat:=eval%D Dg
theorem awo:Chain 40528 Dh:=glue 40512 Dg Dh (by decide +kernel) awn
def Di:Nat:=eval%D Dh
theorem awp:Chain 40544 Di:=glue 40528 Dh Di (by decide +kernel) awo
def Dj:Nat:=eval%D Di
theorem awq:Chain 40560 Dj:=glue 40544 Di Dj (by decide +kernel) awp
def Dk:Nat:=eval%D Dj
theorem awr:Chain 40576 Dk:=glue 40560 Dj Dk (by decide +kernel) awq
def Dl:Nat:=eval%D Dk
theorem aws:Chain 40592 Dl:=glue 40576 Dk Dl (by decide +kernel) awr
def Dm:Nat:=eval%D Dl
theorem awt:Chain 40608 Dm:=glue 40592 Dl Dm (by decide +kernel) aws
def Dn:Nat:=eval%D Dm
theorem awu:Chain 40624 Dn:=glue 40608 Dm Dn (by decide +kernel) awt
def Do:Nat:=eval%D Dn
theorem awv:Chain 40640 Do:=glue 40624 Dn Do (by decide +kernel) awu
def Dp:Nat:=eval%D Do
theorem aww:Chain 40656 Dp:=glue 40640 Do Dp (by decide +kernel) awv
def Dq:Nat:=eval%D Dp
theorem awx:Chain 40672 Dq:=glue 40656 Dp Dq (by decide +kernel) aww
def Dr:Nat:=eval%D Dq
theorem awy:Chain 40688 Dr:=glue 40672 Dq Dr (by decide +kernel) awx
def Ds:Nat:=eval%D Dr
theorem awz:Chain 40704 Ds:=glue 40688 Dr Ds (by decide +kernel) awy
def Dt:Nat:=eval%D Ds
theorem awA:Chain 40720 Dt:=glue 40704 Ds Dt (by decide +kernel) awz
def Du:Nat:=eval%D Dt
theorem awB:Chain 40736 Du:=glue 40720 Dt Du (by decide +kernel) awA
def Dv:Nat:=eval%D Du
theorem awC:Chain 40752 Dv:=glue 40736 Du Dv (by decide +kernel) awB
def Dw:Nat:=eval%D Dv
theorem awD:Chain 40768 Dw:=glue 40752 Dv Dw (by decide +kernel) awC
def Dx:Nat:=eval%D Dw
theorem awE:Chain 40784 Dx:=glue 40768 Dw Dx (by decide +kernel) awD
def Dy:Nat:=eval%D Dx
theorem awF:Chain 40800 Dy:=glue 40784 Dx Dy (by decide +kernel) awE
def Dz:Nat:=eval%D Dy
theorem awG:Chain 40816 Dz:=glue 40800 Dy Dz (by decide +kernel) awF
def DA:Nat:=eval%D Dz
theorem awH:Chain 40832 DA:=glue 40816 Dz DA (by decide +kernel) awG
def DB:Nat:=eval%D DA
theorem awI:Chain 40848 DB:=glue 40832 DA DB (by decide +kernel) awH
def DC:Nat:=eval%D DB
theorem awJ:Chain 40864 DC:=glue 40848 DB DC (by decide +kernel) awI
def DD:Nat:=eval%D DC
theorem awK:Chain 40880 DD:=glue 40864 DC DD (by decide +kernel) awJ
def DE:Nat:=eval%D DD
theorem awL:Chain 40896 DE:=glue 40880 DD DE (by decide +kernel) awK
def DF:Nat:=eval%D DE
theorem awM:Chain 40912 DF:=glue 40896 DE DF (by decide +kernel) awL
def DG:Nat:=eval%D DF
theorem awN:Chain 40928 DG:=glue 40912 DF DG (by decide +kernel) awM
def DH:Nat:=eval%D DG
theorem awO:Chain 40944 DH:=glue 40928 DG DH (by decide +kernel) awN
def DI:Nat:=eval%D DH
theorem awP:Chain 40960 DI:=glue 40944 DH DI (by decide +kernel) awO
def DJ:Nat:=eval%D DI
theorem awQ:Chain 40976 DJ:=glue 40960 DI DJ (by decide +kernel) awP
def DK:Nat:=eval%D DJ
theorem awR:Chain 40992 DK:=glue 40976 DJ DK (by decide +kernel) awQ
def DL:Nat:=eval%D DK
theorem awS:Chain 41008 DL:=glue 40992 DK DL (by decide +kernel) awR
def DM:Nat:=eval%D DL
theorem awT:Chain 41024 DM:=glue 41008 DL DM (by decide +kernel) awS
def DN:Nat:=eval%D DM
theorem awU:Chain 41040 DN:=glue 41024 DM DN (by decide +kernel) awT
def DO:Nat:=eval%D DN
theorem awV:Chain 41056 DO:=glue 41040 DN DO (by decide +kernel) awU
def DP:Nat:=eval%D DO
theorem awW:Chain 41072 DP:=glue 41056 DO DP (by decide +kernel) awV
def DQ:Nat:=eval%D DP
theorem awX:Chain 41088 DQ:=glue 41072 DP DQ (by decide +kernel) awW
def DR:Nat:=eval%D DQ
theorem awY:Chain 41104 DR:=glue 41088 DQ DR (by decide +kernel) awX
def DS:Nat:=eval%D DR
theorem awZ:Chain 41120 DS:=glue 41104 DR DS (by decide +kernel) awY
def DT:Nat:=eval%D DS
theorem ax0:Chain 41136 DT:=glue 41120 DS DT (by decide +kernel) awZ
def DU:Nat:=eval%D DT
theorem ax1:Chain 41152 DU:=glue 41136 DT DU (by decide +kernel) ax0
def DV:Nat:=eval%D DU
theorem ax2:Chain 41168 DV:=glue 41152 DU DV (by decide +kernel) ax1
def DW:Nat:=eval%D DV
theorem ax3:Chain 41184 DW:=glue 41168 DV DW (by decide +kernel) ax2
def DX:Nat:=eval%D DW
theorem ax4:Chain 41200 DX:=glue 41184 DW DX (by decide +kernel) ax3
def DY:Nat:=eval%D DX
theorem ax5:Chain 41216 DY:=glue 41200 DX DY (by decide +kernel) ax4
def DZ:Nat:=eval%D DY
theorem ax6:Chain 41232 DZ:=glue 41216 DY DZ (by decide +kernel) ax5
def E0:Nat:=eval%D DZ
theorem ax7:Chain 41248 E0:=glue 41232 DZ E0 (by decide +kernel) ax6
def E1:Nat:=eval%D E0
theorem ax8:Chain 41264 E1:=glue 41248 E0 E1 (by decide +kernel) ax7
def E3:Nat:=eval%D E1
theorem ax9:Chain 41280 E3:=glue 41264 E1 E3 (by decide +kernel) ax8
def E4:Nat:=eval%D E3
theorem axa:Chain 41296 E4:=glue 41280 E3 E4 (by decide +kernel) ax9
def E5:Nat:=eval%D E4
theorem axb:Chain 41312 E5:=glue 41296 E4 E5 (by decide +kernel) axa
def E9:Nat:=eval%D E5
theorem axc:Chain 41328 E9:=glue 41312 E5 E9 (by decide +kernel) axb
def Ea:Nat:=eval%D E9
theorem axd:Chain 41344 Ea:=glue 41328 E9 Ea (by decide +kernel) axc
def Eb:Nat:=eval%D Ea
theorem axe:Chain 41360 Eb:=glue 41344 Ea Eb (by decide +kernel) axd
def Ec:Nat:=eval%D Eb
theorem axf:Chain 41376 Ec:=glue 41360 Eb Ec (by decide +kernel) axe
def Ed:Nat:=eval%D Ec
theorem axg:Chain 41392 Ed:=glue 41376 Ec Ed (by decide +kernel) axf
def Ee:Nat:=eval%D Ed
theorem axh:Chain 41408 Ee:=glue 41392 Ed Ee (by decide +kernel) axg
def Ef:Nat:=eval%D Ee
theorem axi:Chain 41424 Ef:=glue 41408 Ee Ef (by decide +kernel) axh
def Eg:Nat:=eval%D Ef
theorem axj:Chain 41440 Eg:=glue 41424 Ef Eg (by decide +kernel) axi
def Eh:Nat:=eval%D Eg
theorem axk:Chain 41456 Eh:=glue 41440 Eg Eh (by decide +kernel) axj
def Ei:Nat:=eval%D Eh
theorem axl:Chain 41472 Ei:=glue 41456 Eh Ei (by decide +kernel) axk
def Ej:Nat:=eval%D Ei
theorem axm:Chain 41488 Ej:=glue 41472 Ei Ej (by decide +kernel) axl
def Ek:Nat:=eval%D Ej
theorem axn:Chain 41504 Ek:=glue 41488 Ej Ek (by decide +kernel) axm
def El:Nat:=eval%D Ek
theorem axo:Chain 41520 El:=glue 41504 Ek El (by decide +kernel) axn
def Em:Nat:=eval%D El
theorem axp:Chain 41536 Em:=glue 41520 El Em (by decide +kernel) axo
def En:Nat:=eval%D Em
theorem axq:Chain 41552 En:=glue 41536 Em En (by decide +kernel) axp
def Eo:Nat:=eval%D En
theorem axr:Chain 41568 Eo:=glue 41552 En Eo (by decide +kernel) axq
def Ep:Nat:=eval%D Eo
theorem axs:Chain 41584 Ep:=glue 41568 Eo Ep (by decide +kernel) axr
def Er:Nat:=eval%D Ep
theorem axt:Chain 41600 Er:=glue 41584 Ep Er (by decide +kernel) axs
def Es:Nat:=eval%D Er
theorem axu:Chain 41616 Es:=glue 41600 Er Es (by decide +kernel) axt
def Et:Nat:=eval%D Es
theorem axv:Chain 41632 Et:=glue 41616 Es Et (by decide +kernel) axu
def Eu:Nat:=eval%D Et
theorem axw:Chain 41648 Eu:=glue 41632 Et Eu (by decide +kernel) axv
def Ev:Nat:=eval%D Eu
theorem axx:Chain 41664 Ev:=glue 41648 Eu Ev (by decide +kernel) axw
def Ew:Nat:=eval%D Ev
theorem axy:Chain 41680 Ew:=glue 41664 Ev Ew (by decide +kernel) axx
def Ex:Nat:=eval%D Ew
theorem axz:Chain 41696 Ex:=glue 41680 Ew Ex (by decide +kernel) axy
def Ey:Nat:=eval%D Ex
theorem axA:Chain 41712 Ey:=glue 41696 Ex Ey (by decide +kernel) axz
def Ez:Nat:=eval%D Ey
theorem axB:Chain 41728 Ez:=glue 41712 Ey Ez (by decide +kernel) axA
def EA:Nat:=eval%D Ez
theorem axC:Chain 41744 EA:=glue 41728 Ez EA (by decide +kernel) axB
def EB:Nat:=eval%D EA
theorem axD:Chain 41760 EB:=glue 41744 EA EB (by decide +kernel) axC
def EC:Nat:=eval%D EB
theorem axE:Chain 41776 EC:=glue 41760 EB EC (by decide +kernel) axD
def ED:Nat:=eval%D EC
theorem axF:Chain 41792 ED:=glue 41776 EC ED (by decide +kernel) axE
def EE:Nat:=eval%D ED
theorem axG:Chain 41808 EE:=glue 41792 ED EE (by decide +kernel) axF
def EG:Nat:=eval%D EE
theorem axH:Chain 41824 EG:=glue 41808 EE EG (by decide +kernel) axG
def EH:Nat:=eval%D EG
theorem axI:Chain 41840 EH:=glue 41824 EG EH (by decide +kernel) axH
def EI:Nat:=eval%D EH
theorem axJ:Chain 41856 EI:=glue 41840 EH EI (by decide +kernel) axI
def EJ:Nat:=eval%D EI
theorem axK:Chain 41872 EJ:=glue 41856 EI EJ (by decide +kernel) axJ
def EK:Nat:=eval%D EJ
theorem axL:Chain 41888 EK:=glue 41872 EJ EK (by decide +kernel) axK
def EL:Nat:=eval%D EK
theorem axM:Chain 41904 EL:=glue 41888 EK EL (by decide +kernel) axL
def EM:Nat:=eval%D EL
theorem axN:Chain 41920 EM:=glue 41904 EL EM (by decide +kernel) axM
def EN:Nat:=eval%D EM
theorem axO:Chain 41936 EN:=glue 41920 EM EN (by decide +kernel) axN
def EO:Nat:=eval%D EN
theorem axP:Chain 41952 EO:=glue 41936 EN EO (by decide +kernel) axO
def EP:Nat:=eval%D EO
theorem axQ:Chain 41968 EP:=glue 41952 EO EP (by decide +kernel) axP
def ER:Nat:=eval%D EP
theorem axR:Chain 41984 ER:=glue 41968 EP ER (by decide +kernel) axQ
def ES:Nat:=eval%D ER
theorem axS:Chain 42000 ES:=glue 41984 ER ES (by decide +kernel) axR
def ET:Nat:=eval%D ES
theorem axT:Chain 42016 ET:=glue 42000 ES ET (by decide +kernel) axS
def EU:Nat:=eval%D ET
theorem axU:Chain 42032 EU:=glue 42016 ET EU (by decide +kernel) axT
def EV:Nat:=eval%D EU
theorem axV:Chain 42048 EV:=glue 42032 EU EV (by decide +kernel) axU
def EW:Nat:=eval%D EV
theorem axW:Chain 42064 EW:=glue 42048 EV EW (by decide +kernel) axV
def EX:Nat:=eval%D EW
theorem axX:Chain 42080 EX:=glue 42064 EW EX (by decide +kernel) axW
def EY:Nat:=eval%D EX
theorem axY:Chain 42096 EY:=glue 42080 EX EY (by decide +kernel) axX
def EZ:Nat:=eval%D EY
theorem axZ:Chain 42112 EZ:=glue 42096 EY EZ (by decide +kernel) axY
def F0:Nat:=eval%D EZ
theorem ay0:Chain 42128 F0:=glue 42112 EZ F0 (by decide +kernel) axZ
def F1:Nat:=eval%D F0
theorem ay1:Chain 42144 F1:=glue 42128 F0 F1 (by decide +kernel) ay0
def F2:Nat:=eval%D F1
theorem ay2:Chain 42160 F2:=glue 42144 F1 F2 (by decide +kernel) ay1
def F3:Nat:=eval%D F2
theorem ay3:Chain 42176 F3:=glue 42160 F2 F3 (by decide +kernel) ay2
def F4:Nat:=eval%D F3
theorem ay4:Chain 42192 F4:=glue 42176 F3 F4 (by decide +kernel) ay3
def F5:Nat:=eval%D F4
theorem ay5:Chain 42208 F5:=glue 42192 F4 F5 (by decide +kernel) ay4
def F6:Nat:=eval%D F5
theorem ay6:Chain 42224 F6:=glue 42208 F5 F6 (by decide +kernel) ay5
def F7:Nat:=eval%D F6
theorem ay7:Chain 42240 F7:=glue 42224 F6 F7 (by decide +kernel) ay6
def F8:Nat:=eval%D F7
theorem ay8:Chain 42256 F8:=glue 42240 F7 F8 (by decide +kernel) ay7
def F9:Nat:=eval%D F8
theorem ay9:Chain 42272 F9:=glue 42256 F8 F9 (by decide +kernel) ay8
def Fa:Nat:=eval%D F9
theorem aya:Chain 42288 Fa:=glue 42272 F9 Fa (by decide +kernel) ay9
def Fb:Nat:=eval%D Fa
theorem ayb:Chain 42304 Fb:=glue 42288 Fa Fb (by decide +kernel) aya
def Fc:Nat:=eval%D Fb
theorem ayc:Chain 42320 Fc:=glue 42304 Fb Fc (by decide +kernel) ayb
def Fd:Nat:=eval%D Fc
theorem ayd:Chain 42336 Fd:=glue 42320 Fc Fd (by decide +kernel) ayc
def Fe:Nat:=eval%D Fd
theorem aye:Chain 42352 Fe:=glue 42336 Fd Fe (by decide +kernel) ayd
def Ff:Nat:=eval%D Fe
theorem ayf:Chain 42368 Ff:=glue 42352 Fe Ff (by decide +kernel) aye
def Fg:Nat:=eval%D Ff
theorem ayg:Chain 42384 Fg:=glue 42368 Ff Fg (by decide +kernel) ayf
def Fh:Nat:=eval%D Fg
theorem ayh:Chain 42400 Fh:=glue 42384 Fg Fh (by decide +kernel) ayg
def Fi:Nat:=eval%D Fh
theorem ayi:Chain 42416 Fi:=glue 42400 Fh Fi (by decide +kernel) ayh
def Fj:Nat:=eval%D Fi
theorem ayj:Chain 42432 Fj:=glue 42416 Fi Fj (by decide +kernel) ayi
def Fk:Nat:=eval%D Fj
theorem ayk:Chain 42448 Fk:=glue 42432 Fj Fk (by decide +kernel) ayj
def Fl:Nat:=eval%D Fk
theorem ayl:Chain 42464 Fl:=glue 42448 Fk Fl (by decide +kernel) ayk
def Fm:Nat:=eval%D Fl
theorem aym:Chain 42480 Fm:=glue 42464 Fl Fm (by decide +kernel) ayl
def Fn:Nat:=eval%D Fm
theorem ayn:Chain 42496 Fn:=glue 42480 Fm Fn (by decide +kernel) aym
def Fo:Nat:=eval%D Fn
theorem ayo:Chain 42512 Fo:=glue 42496 Fn Fo (by decide +kernel) ayn
def Fp:Nat:=eval%D Fo
theorem ayp:Chain 42528 Fp:=glue 42512 Fo Fp (by decide +kernel) ayo
def Fq:Nat:=eval%D Fp
theorem ayq:Chain 42544 Fq:=glue 42528 Fp Fq (by decide +kernel) ayp
def Fr:Nat:=eval%D Fq
theorem ayr:Chain 42560 Fr:=glue 42544 Fq Fr (by decide +kernel) ayq
def Fs:Nat:=eval%D Fr
theorem ays:Chain 42576 Fs:=glue 42560 Fr Fs (by decide +kernel) ayr
def Ft:Nat:=eval%D Fs
theorem ayt:Chain 42592 Ft:=glue 42576 Fs Ft (by decide +kernel) ays
def Fu:Nat:=eval%D Ft
theorem ayu:Chain 42608 Fu:=glue 42592 Ft Fu (by decide +kernel) ayt
def Fv:Nat:=eval%D Fu
theorem ayv:Chain 42624 Fv:=glue 42608 Fu Fv (by decide +kernel) ayu
def Fw:Nat:=eval%D Fv
theorem ayw:Chain 42640 Fw:=glue 42624 Fv Fw (by decide +kernel) ayv
def Fx:Nat:=eval%D Fw
theorem ayx:Chain 42656 Fx:=glue 42640 Fw Fx (by decide +kernel) ayw
def Fy:Nat:=eval%D Fx
theorem ayy:Chain 42672 Fy:=glue 42656 Fx Fy (by decide +kernel) ayx
def Fz:Nat:=eval%D Fy
theorem ayz:Chain 42688 Fz:=glue 42672 Fy Fz (by decide +kernel) ayy
def FA:Nat:=eval%D Fz
theorem ayA:Chain 42704 FA:=glue 42688 Fz FA (by decide +kernel) ayz
def FB:Nat:=eval%D FA
theorem ayB:Chain 42720 FB:=glue 42704 FA FB (by decide +kernel) ayA
def FC:Nat:=eval%D FB
theorem ayC:Chain 42736 FC:=glue 42720 FB FC (by decide +kernel) ayB
def FD:Nat:=eval%D FC
theorem ayD:Chain 42752 FD:=glue 42736 FC FD (by decide +kernel) ayC
def FE:Nat:=eval%D FD
theorem ayE:Chain 42768 FE:=glue 42752 FD FE (by decide +kernel) ayD
def FF:Nat:=eval%D FE
theorem ayF:Chain 42784 FF:=glue 42768 FE FF (by decide +kernel) ayE
def FH:Nat:=eval%D FF
theorem ayG:Chain 42800 FH:=glue 42784 FF FH (by decide +kernel) ayF
def FI:Nat:=eval%D FH
theorem ayH:Chain 42816 FI:=glue 42800 FH FI (by decide +kernel) ayG
def FJ:Nat:=eval%D FI
theorem ayI:Chain 42832 FJ:=glue 42816 FI FJ (by decide +kernel) ayH
def FK:Nat:=eval%D FJ
theorem ayJ:Chain 42848 FK:=glue 42832 FJ FK (by decide +kernel) ayI
def FL:Nat:=eval%D FK
theorem ayK:Chain 42864 FL:=glue 42848 FK FL (by decide +kernel) ayJ
def FM:Nat:=eval%D FL
theorem ayL:Chain 42880 FM:=glue 42864 FL FM (by decide +kernel) ayK
def FN:Nat:=eval%D FM
theorem ayM:Chain 42896 FN:=glue 42880 FM FN (by decide +kernel) ayL
def FO:Nat:=eval%D FN
theorem ayN:Chain 42912 FO:=glue 42896 FN FO (by decide +kernel) ayM
def FQ:Nat:=eval%D FO
theorem ayO:Chain 42928 FQ:=glue 42912 FO FQ (by decide +kernel) ayN
def FR:Nat:=eval%D FQ
theorem ayP:Chain 42944 FR:=glue 42928 FQ FR (by decide +kernel) ayO
def FT:Nat:=eval%D FR
theorem ayQ:Chain 42960 FT:=glue 42944 FR FT (by decide +kernel) ayP
def FU:Nat:=eval%D FT
theorem ayR:Chain 42976 FU:=glue 42960 FT FU (by decide +kernel) ayQ
def FV:Nat:=eval%D FU
theorem ayS:Chain 42992 FV:=glue 42976 FU FV (by decide +kernel) ayR
def FW:Nat:=eval%D FV
theorem ayT:Chain 43008 FW:=glue 42992 FV FW (by decide +kernel) ayS
def FX:Nat:=eval%D FW
theorem ayU:Chain 43024 FX:=glue 43008 FW FX (by decide +kernel) ayT
def FY:Nat:=eval%D FX
theorem ayV:Chain 43040 FY:=glue 43024 FX FY (by decide +kernel) ayU
def FZ:Nat:=eval%D FY
theorem ayW:Chain 43056 FZ:=glue 43040 FY FZ (by decide +kernel) ayV
def G0:Nat:=eval%D FZ
theorem ayX:Chain 43072 G0:=glue 43056 FZ G0 (by decide +kernel) ayW
def G1:Nat:=eval%D G0
theorem ayY:Chain 43088 G1:=glue 43072 G0 G1 (by decide +kernel) ayX
def G3:Nat:=eval%D G1
theorem ayZ:Chain 43104 G3:=glue 43088 G1 G3 (by decide +kernel) ayY
def G4:Nat:=eval%D G3
theorem az0:Chain 43120 G4:=glue 43104 G3 G4 (by decide +kernel) ayZ
def G5:Nat:=eval%D G4
theorem az1:Chain 43136 G5:=glue 43120 G4 G5 (by decide +kernel) az0
def G6:Nat:=eval%D G5
theorem az2:Chain 43152 G6:=glue 43136 G5 G6 (by decide +kernel) az1
def G7:Nat:=eval%D G6
theorem az3:Chain 43168 G7:=glue 43152 G6 G7 (by decide +kernel) az2
def G8:Nat:=eval%D G7
theorem az4:Chain 43184 G8:=glue 43168 G7 G8 (by decide +kernel) az3
def G9:Nat:=eval%D G8
theorem az5:Chain 43200 G9:=glue 43184 G8 G9 (by decide +kernel) az4
def Ga:Nat:=eval%D G9
theorem az6:Chain 43216 Ga:=glue 43200 G9 Ga (by decide +kernel) az5
def Gb:Nat:=eval%D Ga
theorem az7:Chain 43232 Gb:=glue 43216 Ga Gb (by decide +kernel) az6
def Gc:Nat:=eval%D Gb
theorem az8:Chain 43248 Gc:=glue 43232 Gb Gc (by decide +kernel) az7
def Gd:Nat:=eval%D Gc
theorem az9:Chain 43264 Gd:=glue 43248 Gc Gd (by decide +kernel) az8
def Ge:Nat:=eval%D Gd
theorem aza:Chain 43280 Ge:=glue 43264 Gd Ge (by decide +kernel) az9
def Gf:Nat:=eval%D Ge
theorem azb:Chain 43296 Gf:=glue 43280 Ge Gf (by decide +kernel) aza
def Gg:Nat:=eval%D Gf
theorem azc:Chain 43312 Gg:=glue 43296 Gf Gg (by decide +kernel) azb
def Gh:Nat:=eval%D Gg
theorem azd:Chain 43328 Gh:=glue 43312 Gg Gh (by decide +kernel) azc
def Gi:Nat:=eval%D Gh
theorem aze:Chain 43344 Gi:=glue 43328 Gh Gi (by decide +kernel) azd
def Gj:Nat:=eval%D Gi
theorem azf:Chain 43360 Gj:=glue 43344 Gi Gj (by decide +kernel) aze
def Gk:Nat:=eval%D Gj
theorem azg:Chain 43376 Gk:=glue 43360 Gj Gk (by decide +kernel) azf
def Gl:Nat:=eval%D Gk
theorem azh:Chain 43392 Gl:=glue 43376 Gk Gl (by decide +kernel) azg
def Gm:Nat:=eval%D Gl
theorem azi:Chain 43408 Gm:=glue 43392 Gl Gm (by decide +kernel) azh
def Gn:Nat:=eval%D Gm
theorem azj:Chain 43424 Gn:=glue 43408 Gm Gn (by decide +kernel) azi
def Go:Nat:=eval%D Gn
theorem azk:Chain 43440 Go:=glue 43424 Gn Go (by decide +kernel) azj
def Gp:Nat:=eval%D Go
theorem azl:Chain 43456 Gp:=glue 43440 Go Gp (by decide +kernel) azk
def Gq:Nat:=eval%D Gp
theorem azm:Chain 43472 Gq:=glue 43456 Gp Gq (by decide +kernel) azl
def Gr:Nat:=eval%D Gq
theorem azn:Chain 43488 Gr:=glue 43472 Gq Gr (by decide +kernel) azm
def Gs:Nat:=eval%D Gr
theorem azo:Chain 43504 Gs:=glue 43488 Gr Gs (by decide +kernel) azn
def Gt:Nat:=eval%D Gs
theorem azp:Chain 43520 Gt:=glue 43504 Gs Gt (by decide +kernel) azo
def Gu:Nat:=eval%D Gt
theorem azq:Chain 43536 Gu:=glue 43520 Gt Gu (by decide +kernel) azp
def Gv:Nat:=eval%D Gu
theorem azr:Chain 43552 Gv:=glue 43536 Gu Gv (by decide +kernel) azq
def Gw:Nat:=eval%D Gv
theorem azs:Chain 43568 Gw:=glue 43552 Gv Gw (by decide +kernel) azr
def Gx:Nat:=eval%D Gw
theorem azt:Chain 43584 Gx:=glue 43568 Gw Gx (by decide +kernel) azs
def Gy:Nat:=eval%D Gx
theorem azu:Chain 43600 Gy:=glue 43584 Gx Gy (by decide +kernel) azt
def Gz:Nat:=eval%D Gy
theorem azv:Chain 43616 Gz:=glue 43600 Gy Gz (by decide +kernel) azu
def GA:Nat:=eval%D Gz
theorem azw:Chain 43632 GA:=glue 43616 Gz GA (by decide +kernel) azv
def GB:Nat:=eval%D GA
theorem azx:Chain 43648 GB:=glue 43632 GA GB (by decide +kernel) azw
def GC:Nat:=eval%D GB
theorem azy:Chain 43664 GC:=glue 43648 GB GC (by decide +kernel) azx
def GD:Nat:=eval%D GC
theorem azz:Chain 43680 GD:=glue 43664 GC GD (by decide +kernel) azy
def GE:Nat:=eval%D GD
theorem azA:Chain 43696 GE:=glue 43680 GD GE (by decide +kernel) azz
def GF:Nat:=eval%D GE
theorem azB:Chain 43712 GF:=glue 43696 GE GF (by decide +kernel) azA
def GG:Nat:=eval%D GF
theorem azC:Chain 43728 GG:=glue 43712 GF GG (by decide +kernel) azB
def GH:Nat:=eval%D GG
theorem azD:Chain 43744 GH:=glue 43728 GG GH (by decide +kernel) azC
def GI:Nat:=eval%D GH
theorem azE:Chain 43760 GI:=glue 43744 GH GI (by decide +kernel) azD
def GJ:Nat:=eval%D GI
theorem azF:Chain 43776 GJ:=glue 43760 GI GJ (by decide +kernel) azE
def GK:Nat:=eval%D GJ
theorem azG:Chain 43792 GK:=glue 43776 GJ GK (by decide +kernel) azF
def GM:Nat:=eval%D GK
theorem azH:Chain 43808 GM:=glue 43792 GK GM (by decide +kernel) azG
def GN:Nat:=eval%D GM
theorem azI:Chain 43824 GN:=glue 43808 GM GN (by decide +kernel) azH
def GO:Nat:=eval%D GN
theorem azJ:Chain 43840 GO:=glue 43824 GN GO (by decide +kernel) azI
def GQ:Nat:=eval%D GO
theorem azK:Chain 43856 GQ:=glue 43840 GO GQ (by decide +kernel) azJ
def GR:Nat:=eval%D GQ
theorem azL:Chain 43872 GR:=glue 43856 GQ GR (by decide +kernel) azK
def GS:Nat:=eval%D GR
theorem azM:Chain 43888 GS:=glue 43872 GR GS (by decide +kernel) azL
def GU:Nat:=eval%D GS
theorem azN:Chain 43904 GU:=glue 43888 GS GU (by decide +kernel) azM
def GV:Nat:=eval%D GU
theorem azO:Chain 43920 GV:=glue 43904 GU GV (by decide +kernel) azN
def GW:Nat:=eval%D GV
theorem azP:Chain 43936 GW:=glue 43920 GV GW (by decide +kernel) azO
def GX:Nat:=eval%D GW
theorem azQ:Chain 43952 GX:=glue 43936 GW GX (by decide +kernel) azP
def GY:Nat:=eval%D GX
theorem azR:Chain 43968 GY:=glue 43952 GX GY (by decide +kernel) azQ
def GZ:Nat:=eval%D GY
theorem azS:Chain 43984 GZ:=glue 43968 GY GZ (by decide +kernel) azR
def H5:Nat:=eval%D GZ
theorem azT:Chain 44000 H5:=glue 43984 GZ H5 (by decide +kernel) azS
def H6:Nat:=eval%D H5
theorem azU:Chain 44016 H6:=glue 44000 H5 H6 (by decide +kernel) azT
def H7:Nat:=eval%D H6
theorem azV:Chain 44032 H7:=glue 44016 H6 H7 (by decide +kernel) azU
def H8:Nat:=eval%D H7
theorem azW:Chain 44048 H8:=glue 44032 H7 H8 (by decide +kernel) azV
def H9:Nat:=eval%D H8
theorem azX:Chain 44064 H9:=glue 44048 H8 H9 (by decide +kernel) azW
def Ha:Nat:=eval%D H9
theorem azY:Chain 44080 Ha:=glue 44064 H9 Ha (by decide +kernel) azX
def Hb:Nat:=eval%D Ha
theorem azZ:Chain 44096 Hb:=glue 44080 Ha Hb (by decide +kernel) azY
def Hc:Nat:=eval%D Hb
theorem aA0:Chain 44112 Hc:=glue 44096 Hb Hc (by decide +kernel) azZ
def Hd:Nat:=eval%D Hc
theorem aA1:Chain 44128 Hd:=glue 44112 Hc Hd (by decide +kernel) aA0
def He:Nat:=eval%D Hd
theorem aA2:Chain 44144 He:=glue 44128 Hd He (by decide +kernel) aA1
def Hf:Nat:=eval%D He
theorem aA3:Chain 44160 Hf:=glue 44144 He Hf (by decide +kernel) aA2
def Hg:Nat:=eval%D Hf
theorem aA4:Chain 44176 Hg:=glue 44160 Hf Hg (by decide +kernel) aA3
def Hh:Nat:=eval%D Hg
theorem aA5:Chain 44192 Hh:=glue 44176 Hg Hh (by decide +kernel) aA4
def Hi:Nat:=eval%D Hh
theorem aA6:Chain 44208 Hi:=glue 44192 Hh Hi (by decide +kernel) aA5
def Hj:Nat:=eval%D Hi
theorem aA7:Chain 44224 Hj:=glue 44208 Hi Hj (by decide +kernel) aA6
def Hk:Nat:=eval%D Hj
theorem aA8:Chain 44240 Hk:=glue 44224 Hj Hk (by decide +kernel) aA7
def Hl:Nat:=eval%D Hk
theorem aA9:Chain 44256 Hl:=glue 44240 Hk Hl (by decide +kernel) aA8
def Hm:Nat:=eval%D Hl
theorem aAa:Chain 44272 Hm:=glue 44256 Hl Hm (by decide +kernel) aA9
def Hn:Nat:=eval%D Hm
theorem aAb:Chain 44288 Hn:=glue 44272 Hm Hn (by decide +kernel) aAa
def Ho:Nat:=eval%D Hn
theorem aAc:Chain 44304 Ho:=glue 44288 Hn Ho (by decide +kernel) aAb
def Hp:Nat:=eval%D Ho
theorem aAd:Chain 44320 Hp:=glue 44304 Ho Hp (by decide +kernel) aAc
def Hq:Nat:=eval%D Hp
theorem aAe:Chain 44336 Hq:=glue 44320 Hp Hq (by decide +kernel) aAd
def Hr:Nat:=eval%D Hq
theorem aAf:Chain 44352 Hr:=glue 44336 Hq Hr (by decide +kernel) aAe
def Hs:Nat:=eval%D Hr
theorem aAg:Chain 44368 Hs:=glue 44352 Hr Hs (by decide +kernel) aAf
def Ht:Nat:=eval%D Hs
theorem aAh:Chain 44384 Ht:=glue 44368 Hs Ht (by decide +kernel) aAg
def Hu:Nat:=eval%D Ht
theorem aAi:Chain 44400 Hu:=glue 44384 Ht Hu (by decide +kernel) aAh
def Hv:Nat:=eval%D Hu
theorem aAj:Chain 44416 Hv:=glue 44400 Hu Hv (by decide +kernel) aAi
def Hw:Nat:=eval%D Hv
theorem aAk:Chain 44432 Hw:=glue 44416 Hv Hw (by decide +kernel) aAj
def Hx:Nat:=eval%D Hw
theorem aAl:Chain 44448 Hx:=glue 44432 Hw Hx (by decide +kernel) aAk
def Hy:Nat:=eval%D Hx
theorem aAm:Chain 44464 Hy:=glue 44448 Hx Hy (by decide +kernel) aAl
def Hz:Nat:=eval%D Hy
theorem aAn:Chain 44480 Hz:=glue 44464 Hy Hz (by decide +kernel) aAm
def HA:Nat:=eval%D Hz
theorem aAo:Chain 44496 HA:=glue 44480 Hz HA (by decide +kernel) aAn
def HB:Nat:=eval%D HA
theorem aAp:Chain 44512 HB:=glue 44496 HA HB (by decide +kernel) aAo
def HC:Nat:=eval%D HB
theorem aAq:Chain 44528 HC:=glue 44512 HB HC (by decide +kernel) aAp
def HG:Nat:=eval%D HC
theorem aAr:Chain 44544 HG:=glue 44528 HC HG (by decide +kernel) aAq
def HI:Nat:=eval%D HG
theorem aAs:Chain 44560 HI:=glue 44544 HG HI (by decide +kernel) aAr
def HJ:Nat:=eval%D HI
theorem aAt:Chain 44576 HJ:=glue 44560 HI HJ (by decide +kernel) aAs
def HK:Nat:=eval%D HJ
theorem aAu:Chain 44592 HK:=glue 44576 HJ HK (by decide +kernel) aAt
def HL:Nat:=eval%D HK
theorem aAv:Chain 44608 HL:=glue 44592 HK HL (by decide +kernel) aAu
def HM:Nat:=eval%D HL
theorem aAw:Chain 44624 HM:=glue 44608 HL HM (by decide +kernel) aAv
def HN:Nat:=eval%D HM
theorem aAx:Chain 44640 HN:=glue 44624 HM HN (by decide +kernel) aAw
def HO:Nat:=eval%D HN
theorem aAy:Chain 44656 HO:=glue 44640 HN HO (by decide +kernel) aAx
def HP:Nat:=eval%D HO
theorem aAz:Chain 44672 HP:=glue 44656 HO HP (by decide +kernel) aAy
def HQ:Nat:=eval%D HP
theorem aAA:Chain 44688 HQ:=glue 44672 HP HQ (by decide +kernel) aAz
def HR:Nat:=eval%D HQ
theorem aAB:Chain 44704 HR:=glue 44688 HQ HR (by decide +kernel) aAA
def HS:Nat:=eval%D HR
theorem aAC:Chain 44720 HS:=glue 44704 HR HS (by decide +kernel) aAB
def HT:Nat:=eval%D HS
theorem aAD:Chain 44736 HT:=glue 44720 HS HT (by decide +kernel) aAC
def HU:Nat:=eval%D HT
theorem aAE:Chain 44752 HU:=glue 44736 HT HU (by decide +kernel) aAD
def HV:Nat:=eval%D HU
theorem aAF:Chain 44768 HV:=glue 44752 HU HV (by decide +kernel) aAE
def HW:Nat:=eval%D HV
theorem aAG:Chain 44784 HW:=glue 44768 HV HW (by decide +kernel) aAF
def HX:Nat:=eval%D HW
theorem aAH:Chain 44800 HX:=glue 44784 HW HX (by decide +kernel) aAG
def HY:Nat:=eval%D HX
theorem aAI:Chain 44816 HY:=glue 44800 HX HY (by decide +kernel) aAH
def HZ:Nat:=eval%D HY
theorem aAJ:Chain 44832 HZ:=glue 44816 HY HZ (by decide +kernel) aAI
def I0:Nat:=eval%D HZ
theorem aAK:Chain 44848 I0:=glue 44832 HZ I0 (by decide +kernel) aAJ
def I1:Nat:=eval%D I0
theorem aAL:Chain 44864 I1:=glue 44848 I0 I1 (by decide +kernel) aAK
def I2:Nat:=eval%D I1
theorem aAM:Chain 44880 I2:=glue 44864 I1 I2 (by decide +kernel) aAL
def I3:Nat:=eval%D I2
theorem aAN:Chain 44896 I3:=glue 44880 I2 I3 (by decide +kernel) aAM
def I4:Nat:=eval%D I3
theorem aAO:Chain 44912 I4:=glue 44896 I3 I4 (by decide +kernel) aAN
def I5:Nat:=eval%D I4
theorem aAP:Chain 44928 I5:=glue 44912 I4 I5 (by decide +kernel) aAO
def I6:Nat:=eval%D I5
theorem aAQ:Chain 44944 I6:=glue 44928 I5 I6 (by decide +kernel) aAP
def I7:Nat:=eval%D I6
theorem aAR:Chain 44960 I7:=glue 44944 I6 I7 (by decide +kernel) aAQ
def I8:Nat:=eval%D I7
theorem aAS:Chain 44976 I8:=glue 44960 I7 I8 (by decide +kernel) aAR
def I9:Nat:=eval%D I8
theorem aAT:Chain 44992 I9:=glue 44976 I8 I9 (by decide +kernel) aAS
def Ia:Nat:=eval%D I9
theorem aAU:Chain 45008 Ia:=glue 44992 I9 Ia (by decide +kernel) aAT
def Ib:Nat:=eval%D Ia
theorem aAV:Chain 45024 Ib:=glue 45008 Ia Ib (by decide +kernel) aAU
def Ic:Nat:=eval%D Ib
theorem aAW:Chain 45040 Ic:=glue 45024 Ib Ic (by decide +kernel) aAV
def Ie:Nat:=eval%D Ic
theorem aAX:Chain 45056 Ie:=glue 45040 Ic Ie (by decide +kernel) aAW
def If:Nat:=eval%D Ie
theorem aAY:Chain 45072 If:=glue 45056 Ie If (by decide +kernel) aAX
def Ig:Nat:=eval%D If
theorem aAZ:Chain 45088 Ig:=glue 45072 If Ig (by decide +kernel) aAY
def Ih:Nat:=eval%D Ig
theorem aB0:Chain 45104 Ih:=glue 45088 Ig Ih (by decide +kernel) aAZ
def Ii:Nat:=eval%D Ih
theorem aB1:Chain 45120 Ii:=glue 45104 Ih Ii (by decide +kernel) aB0
def Ij:Nat:=eval%D Ii
theorem aB2:Chain 45136 Ij:=glue 45120 Ii Ij (by decide +kernel) aB1
def Ik:Nat:=eval%D Ij
theorem aB3:Chain 45152 Ik:=glue 45136 Ij Ik (by decide +kernel) aB2
def Il:Nat:=eval%D Ik
theorem aB4:Chain 45168 Il:=glue 45152 Ik Il (by decide +kernel) aB3
def Im:Nat:=eval%D Il
theorem aB5:Chain 45184 Im:=glue 45168 Il Im (by decide +kernel) aB4
def In:Nat:=eval%D Im
theorem aB6:Chain 45200 In:=glue 45184 Im In (by decide +kernel) aB5
def Io:Nat:=eval%D In
theorem aB7:Chain 45216 Io:=glue 45200 In Io (by decide +kernel) aB6
def Ip:Nat:=eval%D Io
theorem aB8:Chain 45232 Ip:=glue 45216 Io Ip (by decide +kernel) aB7
def Iq:Nat:=eval%D Ip
theorem aB9:Chain 45248 Iq:=glue 45232 Ip Iq (by decide +kernel) aB8
def Ir:Nat:=eval%D Iq
theorem aBa:Chain 45264 Ir:=glue 45248 Iq Ir (by decide +kernel) aB9
def It:Nat:=eval%D Ir
theorem aBb:Chain 45280 It:=glue 45264 Ir It (by decide +kernel) aBa
def Iu:Nat:=eval%D It
theorem aBc:Chain 45296 Iu:=glue 45280 It Iu (by decide +kernel) aBb
def Iv:Nat:=eval%D Iu
theorem aBd:Chain 45312 Iv:=glue 45296 Iu Iv (by decide +kernel) aBc
def Iw:Nat:=eval%D Iv
theorem aBe:Chain 45328 Iw:=glue 45312 Iv Iw (by decide +kernel) aBd
def Ix:Nat:=eval%D Iw
theorem aBf:Chain 45344 Ix:=glue 45328 Iw Ix (by decide +kernel) aBe
def Iy:Nat:=eval%D Ix
theorem aBg:Chain 45360 Iy:=glue 45344 Ix Iy (by decide +kernel) aBf
def Iz:Nat:=eval%D Iy
theorem aBh:Chain 45376 Iz:=glue 45360 Iy Iz (by decide +kernel) aBg
def IA:Nat:=eval%D Iz
theorem aBi:Chain 45392 IA:=glue 45376 Iz IA (by decide +kernel) aBh
def IB:Nat:=eval%D IA
theorem aBj:Chain 45408 IB:=glue 45392 IA IB (by decide +kernel) aBi
def IC:Nat:=eval%D IB
theorem aBk:Chain 45424 IC:=glue 45408 IB IC (by decide +kernel) aBj
def ID:Nat:=eval%D IC
theorem aBl:Chain 45440 ID:=glue 45424 IC ID (by decide +kernel) aBk
def IE:Nat:=eval%D ID
theorem aBm:Chain 45456 IE:=glue 45440 ID IE (by decide +kernel) aBl
def IF:Nat:=eval%D IE
theorem aBn:Chain 45472 IF:=glue 45456 IE IF (by decide +kernel) aBm
def IG:Nat:=eval%D IF
theorem aBo:Chain 45488 IG:=glue 45472 IF IG (by decide +kernel) aBn
def IH:Nat:=eval%D IG
theorem aBp:Chain 45504 IH:=glue 45488 IG IH (by decide +kernel) aBo
def IJ:Nat:=eval%D IH
theorem aBq:Chain 45520 IJ:=glue 45504 IH IJ (by decide +kernel) aBp
def IK:Nat:=eval%D IJ
theorem aBr:Chain 45536 IK:=glue 45520 IJ IK (by decide +kernel) aBq
def IL:Nat:=eval%D IK
theorem aBs:Chain 45552 IL:=glue 45536 IK IL (by decide +kernel) aBr
def IM:Nat:=eval%D IL
theorem aBt:Chain 45568 IM:=glue 45552 IL IM (by decide +kernel) aBs
def IN:Nat:=eval%D IM
theorem aBu:Chain 45584 IN:=glue 45568 IM IN (by decide +kernel) aBt
def IP:Nat:=eval%D IN
theorem aBv:Chain 45600 IP:=glue 45584 IN IP (by decide +kernel) aBu
def IQ:Nat:=eval%D IP
theorem aBw:Chain 45616 IQ:=glue 45600 IP IQ (by decide +kernel) aBv
def IR:Nat:=eval%D IQ
theorem aBx:Chain 45632 IR:=glue 45616 IQ IR (by decide +kernel) aBw
def IS:Nat:=eval%D IR
theorem aBy:Chain 45648 IS:=glue 45632 IR IS (by decide +kernel) aBx
def IT:Nat:=eval%D IS
theorem aBz:Chain 45664 IT:=glue 45648 IS IT (by decide +kernel) aBy
def IU:Nat:=eval%D IT
theorem aBA:Chain 45680 IU:=glue 45664 IT IU (by decide +kernel) aBz
def IV:Nat:=eval%D IU
theorem aBB:Chain 45696 IV:=glue 45680 IU IV (by decide +kernel) aBA
def IW:Nat:=eval%D IV
theorem aBC:Chain 45712 IW:=glue 45696 IV IW (by decide +kernel) aBB
def IX:Nat:=eval%D IW
theorem aBD:Chain 45728 IX:=glue 45712 IW IX (by decide +kernel) aBC
def IY:Nat:=eval%D IX
theorem aBE:Chain 45744 IY:=glue 45728 IX IY (by decide +kernel) aBD
def IZ:Nat:=eval%D IY
theorem aBF:Chain 45760 IZ:=glue 45744 IY IZ (by decide +kernel) aBE
def J0:Nat:=eval%D IZ
theorem aBG:Chain 45776 J0:=glue 45760 IZ J0 (by decide +kernel) aBF
def J1:Nat:=eval%D J0
theorem aBH:Chain 45792 J1:=glue 45776 J0 J1 (by decide +kernel) aBG
def J2:Nat:=eval%D J1
theorem aBI:Chain 45808 J2:=glue 45792 J1 J2 (by decide +kernel) aBH
def J3:Nat:=eval%D J2
theorem aBJ:Chain 45824 J3:=glue 45808 J2 J3 (by decide +kernel) aBI
def J4:Nat:=eval%D J3
theorem aBK:Chain 45840 J4:=glue 45824 J3 J4 (by decide +kernel) aBJ
def J5:Nat:=eval%D J4
theorem aBL:Chain 45856 J5:=glue 45840 J4 J5 (by decide +kernel) aBK
def J6:Nat:=eval%D J5
theorem aBM:Chain 45872 J6:=glue 45856 J5 J6 (by decide +kernel) aBL
def J7:Nat:=eval%D J6
theorem aBN:Chain 45888 J7:=glue 45872 J6 J7 (by decide +kernel) aBM
def J8:Nat:=eval%D J7
theorem aBO:Chain 45904 J8:=glue 45888 J7 J8 (by decide +kernel) aBN
def J9:Nat:=eval%D J8
theorem aBP:Chain 45920 J9:=glue 45904 J8 J9 (by decide +kernel) aBO
def Ja:Nat:=eval%D J9
theorem aBQ:Chain 45936 Ja:=glue 45920 J9 Ja (by decide +kernel) aBP
def Jb:Nat:=eval%D Ja
theorem aBR:Chain 45952 Jb:=glue 45936 Ja Jb (by decide +kernel) aBQ
def Jc:Nat:=eval%D Jb
theorem aBS:Chain 45968 Jc:=glue 45952 Jb Jc (by decide +kernel) aBR
def Jd:Nat:=eval%D Jc
theorem aBT:Chain 45984 Jd:=glue 45968 Jc Jd (by decide +kernel) aBS
def Je:Nat:=eval%D Jd
theorem aBU:Chain 46000 Je:=glue 45984 Jd Je (by decide +kernel) aBT
def Jf:Nat:=eval%D Je
theorem aBV:Chain 46016 Jf:=glue 46000 Je Jf (by decide +kernel) aBU
def Jg:Nat:=eval%D Jf
theorem aBW:Chain 46032 Jg:=glue 46016 Jf Jg (by decide +kernel) aBV
def Jh:Nat:=eval%D Jg
theorem aBX:Chain 46048 Jh:=glue 46032 Jg Jh (by decide +kernel) aBW
def Ji:Nat:=eval%D Jh
theorem aBY:Chain 46064 Ji:=glue 46048 Jh Ji (by decide +kernel) aBX
def Jj:Nat:=eval%D Ji
theorem aBZ:Chain 46080 Jj:=glue 46064 Ji Jj (by decide +kernel) aBY
def Jk:Nat:=eval%D Jj
theorem aC0:Chain 46096 Jk:=glue 46080 Jj Jk (by decide +kernel) aBZ
def Jl:Nat:=eval%D Jk
theorem aC1:Chain 46112 Jl:=glue 46096 Jk Jl (by decide +kernel) aC0
def Jm:Nat:=eval%D Jl
theorem aC2:Chain 46128 Jm:=glue 46112 Jl Jm (by decide +kernel) aC1
def Jn:Nat:=eval%D Jm
theorem aC3:Chain 46144 Jn:=glue 46128 Jm Jn (by decide +kernel) aC2
def Jo:Nat:=eval%D Jn
theorem aC4:Chain 46160 Jo:=glue 46144 Jn Jo (by decide +kernel) aC3
def Jp:Nat:=eval%D Jo
theorem aC5:Chain 46176 Jp:=glue 46160 Jo Jp (by decide +kernel) aC4
def Jq:Nat:=eval%D Jp
theorem aC6:Chain 46192 Jq:=glue 46176 Jp Jq (by decide +kernel) aC5
def Jr:Nat:=eval%D Jq
theorem aC7:Chain 46208 Jr:=glue 46192 Jq Jr (by decide +kernel) aC6
def Js:Nat:=eval%D Jr
theorem aC8:Chain 46224 Js:=glue 46208 Jr Js (by decide +kernel) aC7
def Jt:Nat:=eval%D Js
theorem aC9:Chain 46240 Jt:=glue 46224 Js Jt (by decide +kernel) aC8
def Ju:Nat:=eval%D Jt
theorem aCa:Chain 46256 Ju:=glue 46240 Jt Ju (by decide +kernel) aC9
def Jv:Nat:=eval%D Ju
theorem aCb:Chain 46272 Jv:=glue 46256 Ju Jv (by decide +kernel) aCa
def Jw:Nat:=eval%D Jv
theorem aCc:Chain 46288 Jw:=glue 46272 Jv Jw (by decide +kernel) aCb
def Jx:Nat:=eval%D Jw
theorem aCd:Chain 46304 Jx:=glue 46288 Jw Jx (by decide +kernel) aCc
def Jy:Nat:=eval%D Jx
theorem aCe:Chain 46320 Jy:=glue 46304 Jx Jy (by decide +kernel) aCd
def Jz:Nat:=eval%D Jy
theorem aCf:Chain 46336 Jz:=glue 46320 Jy Jz (by decide +kernel) aCe
def JA:Nat:=eval%D Jz
theorem aCg:Chain 46352 JA:=glue 46336 Jz JA (by decide +kernel) aCf
def JC:Nat:=eval%D JA
theorem aCh:Chain 46368 JC:=glue 46352 JA JC (by decide +kernel) aCg
def JE:Nat:=eval%D JC
theorem aCi:Chain 46384 JE:=glue 46368 JC JE (by decide +kernel) aCh
def JF:Nat:=eval%D JE
theorem aCj:Chain 46400 JF:=glue 46384 JE JF (by decide +kernel) aCi
def JG:Nat:=eval%D JF
theorem aCk:Chain 46416 JG:=glue 46400 JF JG (by decide +kernel) aCj
def JH:Nat:=eval%D JG
theorem aCl:Chain 46432 JH:=glue 46416 JG JH (by decide +kernel) aCk
def JI:Nat:=eval%D JH
theorem aCm:Chain 46448 JI:=glue 46432 JH JI (by decide +kernel) aCl
def JJ:Nat:=eval%D JI
theorem aCn:Chain 46464 JJ:=glue 46448 JI JJ (by decide +kernel) aCm
def JK:Nat:=eval%D JJ
theorem aCo:Chain 46480 JK:=glue 46464 JJ JK (by decide +kernel) aCn
def JL:Nat:=eval%D JK
theorem aCp:Chain 46496 JL:=glue 46480 JK JL (by decide +kernel) aCo
def JM:Nat:=eval%D JL
theorem aCq:Chain 46512 JM:=glue 46496 JL JM (by decide +kernel) aCp
def JN:Nat:=eval%D JM
theorem aCr:Chain 46528 JN:=glue 46512 JM JN (by decide +kernel) aCq
def JO:Nat:=eval%D JN
theorem aCs:Chain 46544 JO:=glue 46528 JN JO (by decide +kernel) aCr
def JP:Nat:=eval%D JO
theorem aCt:Chain 46560 JP:=glue 46544 JO JP (by decide +kernel) aCs
def JQ:Nat:=eval%D JP
theorem aCu:Chain 46576 JQ:=glue 46560 JP JQ (by decide +kernel) aCt
def JR:Nat:=eval%D JQ
theorem aCv:Chain 46592 JR:=glue 46576 JQ JR (by decide +kernel) aCu
def JS:Nat:=eval%D JR
theorem aCw:Chain 46608 JS:=glue 46592 JR JS (by decide +kernel) aCv
def JT:Nat:=eval%D JS
theorem aCx:Chain 46624 JT:=glue 46608 JS JT (by decide +kernel) aCw
def JU:Nat:=eval%D JT
theorem aCy:Chain 46640 JU:=glue 46624 JT JU (by decide +kernel) aCx
def JV:Nat:=eval%D JU
theorem aCz:Chain 46656 JV:=glue 46640 JU JV (by decide +kernel) aCy
def JW:Nat:=eval%D JV
theorem aCA:Chain 46672 JW:=glue 46656 JV JW (by decide +kernel) aCz
def JX:Nat:=eval%D JW
theorem aCB:Chain 46688 JX:=glue 46672 JW JX (by decide +kernel) aCA
def JY:Nat:=eval%D JX
theorem aCC:Chain 46704 JY:=glue 46688 JX JY (by decide +kernel) aCB
def JZ:Nat:=eval%D JY
theorem aCD:Chain 46720 JZ:=glue 46704 JY JZ (by decide +kernel) aCC
def K0:Nat:=eval%D JZ
theorem aCE:Chain 46736 K0:=glue 46720 JZ K0 (by decide +kernel) aCD
def K1:Nat:=eval%D K0
theorem aCF:Chain 46752 K1:=glue 46736 K0 K1 (by decide +kernel) aCE
def K2:Nat:=eval%D K1
theorem aCG:Chain 46768 K2:=glue 46752 K1 K2 (by decide +kernel) aCF
def K3:Nat:=eval%D K2
theorem aCH:Chain 46784 K3:=glue 46768 K2 K3 (by decide +kernel) aCG
def K4:Nat:=eval%D K3
theorem aCI:Chain 46800 K4:=glue 46784 K3 K4 (by decide +kernel) aCH
def K5:Nat:=eval%D K4
theorem aCJ:Chain 46816 K5:=glue 46800 K4 K5 (by decide +kernel) aCI
def K6:Nat:=eval%D K5
theorem aCK:Chain 46832 K6:=glue 46816 K5 K6 (by decide +kernel) aCJ
def K7:Nat:=eval%D K6
theorem aCL:Chain 46848 K7:=glue 46832 K6 K7 (by decide +kernel) aCK
def K8:Nat:=eval%D K7
theorem aCM:Chain 46864 K8:=glue 46848 K7 K8 (by decide +kernel) aCL
def K9:Nat:=eval%D K8
theorem aCN:Chain 46880 K9:=glue 46864 K8 K9 (by decide +kernel) aCM
def Ka:Nat:=eval%D K9
theorem aCO:Chain 46896 Ka:=glue 46880 K9 Ka (by decide +kernel) aCN
def Kb:Nat:=eval%D Ka
theorem aCP:Chain 46912 Kb:=glue 46896 Ka Kb (by decide +kernel) aCO
def Kc:Nat:=eval%D Kb
theorem aCQ:Chain 46928 Kc:=glue 46912 Kb Kc (by decide +kernel) aCP
def Kd:Nat:=eval%D Kc
theorem aCR:Chain 46944 Kd:=glue 46928 Kc Kd (by decide +kernel) aCQ
def Ke:Nat:=eval%D Kd
theorem aCS:Chain 46960 Ke:=glue 46944 Kd Ke (by decide +kernel) aCR
def Kf:Nat:=eval%D Ke
theorem aCT:Chain 46976 Kf:=glue 46960 Ke Kf (by decide +kernel) aCS
def Kg:Nat:=eval%D Kf
theorem aCU:Chain 46992 Kg:=glue 46976 Kf Kg (by decide +kernel) aCT
def Kh:Nat:=eval%D Kg
theorem aCV:Chain 47008 Kh:=glue 46992 Kg Kh (by decide +kernel) aCU
def Ki:Nat:=eval%D Kh
theorem aCW:Chain 47024 Ki:=glue 47008 Kh Ki (by decide +kernel) aCV
def Kj:Nat:=eval%D Ki
theorem aCX:Chain 47040 Kj:=glue 47024 Ki Kj (by decide +kernel) aCW
def Kk:Nat:=eval%D Kj
theorem aCY:Chain 47056 Kk:=glue 47040 Kj Kk (by decide +kernel) aCX
def Kl:Nat:=eval%D Kk
theorem aCZ:Chain 47072 Kl:=glue 47056 Kk Kl (by decide +kernel) aCY
def Km:Nat:=eval%D Kl
theorem aD0:Chain 47088 Km:=glue 47072 Kl Km (by decide +kernel) aCZ
def Kn:Nat:=eval%D Km
theorem aD1:Chain 47104 Kn:=glue 47088 Km Kn (by decide +kernel) aD0
def Ko:Nat:=eval%D Kn
theorem aD2:Chain 47120 Ko:=glue 47104 Kn Ko (by decide +kernel) aD1
def Kp:Nat:=eval%D Ko
theorem aD3:Chain 47136 Kp:=glue 47120 Ko Kp (by decide +kernel) aD2
def Kq:Nat:=eval%D Kp
theorem aD4:Chain 47152 Kq:=glue 47136 Kp Kq (by decide +kernel) aD3
def Kr:Nat:=eval%D Kq
theorem aD5:Chain 47168 Kr:=glue 47152 Kq Kr (by decide +kernel) aD4
def Ks:Nat:=eval%D Kr
theorem aD6:Chain 47184 Ks:=glue 47168 Kr Ks (by decide +kernel) aD5
def Kt:Nat:=eval%D Ks
theorem aD7:Chain 47200 Kt:=glue 47184 Ks Kt (by decide +kernel) aD6
def Ku:Nat:=eval%D Kt
theorem aD8:Chain 47216 Ku:=glue 47200 Kt Ku (by decide +kernel) aD7
def Kv:Nat:=eval%D Ku
theorem aD9:Chain 47232 Kv:=glue 47216 Ku Kv (by decide +kernel) aD8
def Kw:Nat:=eval%D Kv
theorem aDa:Chain 47248 Kw:=glue 47232 Kv Kw (by decide +kernel) aD9
def Kx:Nat:=eval%D Kw
theorem aDb:Chain 47264 Kx:=glue 47248 Kw Kx (by decide +kernel) aDa
def Ky:Nat:=eval%D Kx
theorem aDc:Chain 47280 Ky:=glue 47264 Kx Ky (by decide +kernel) aDb
def Kz:Nat:=eval%D Ky
theorem aDd:Chain 47296 Kz:=glue 47280 Ky Kz (by decide +kernel) aDc
def KA:Nat:=eval%D Kz
theorem aDe:Chain 47312 KA:=glue 47296 Kz KA (by decide +kernel) aDd
def KB:Nat:=eval%D KA
theorem aDf:Chain 47328 KB:=glue 47312 KA KB (by decide +kernel) aDe
def KC:Nat:=eval%D KB
theorem aDg:Chain 47344 KC:=glue 47328 KB KC (by decide +kernel) aDf
def KD:Nat:=eval%D KC
theorem aDh:Chain 47360 KD:=glue 47344 KC KD (by decide +kernel) aDg
def KE:Nat:=eval%D KD
theorem aDi:Chain 47376 KE:=glue 47360 KD KE (by decide +kernel) aDh
def KF:Nat:=eval%D KE
theorem aDj:Chain 47392 KF:=glue 47376 KE KF (by decide +kernel) aDi
def KG:Nat:=eval%D KF
theorem aDk:Chain 47408 KG:=glue 47392 KF KG (by decide +kernel) aDj
def KH:Nat:=eval%D KG
theorem aDl:Chain 47424 KH:=glue 47408 KG KH (by decide +kernel) aDk
def KI:Nat:=eval%D KH
theorem aDm:Chain 47440 KI:=glue 47424 KH KI (by decide +kernel) aDl
def KJ:Nat:=eval%D KI
theorem aDn:Chain 47456 KJ:=glue 47440 KI KJ (by decide +kernel) aDm
def KK:Nat:=eval%D KJ
theorem aDo:Chain 47472 KK:=glue 47456 KJ KK (by decide +kernel) aDn
def KL:Nat:=eval%D KK
theorem aDp:Chain 47488 KL:=glue 47472 KK KL (by decide +kernel) aDo
def KM:Nat:=eval%D KL
theorem aDq:Chain 47504 KM:=glue 47488 KL KM (by decide +kernel) aDp
def KN:Nat:=eval%D KM
theorem aDr:Chain 47520 KN:=glue 47504 KM KN (by decide +kernel) aDq
def KO:Nat:=eval%D KN
theorem aDs:Chain 47536 KO:=glue 47520 KN KO (by decide +kernel) aDr
def KP:Nat:=eval%D KO
theorem aDt:Chain 47552 KP:=glue 47536 KO KP (by decide +kernel) aDs
def KQ:Nat:=eval%D KP
theorem aDu:Chain 47568 KQ:=glue 47552 KP KQ (by decide +kernel) aDt
def KR:Nat:=eval%D KQ
theorem aDv:Chain 47584 KR:=glue 47568 KQ KR (by decide +kernel) aDu
def KS:Nat:=eval%D KR
theorem aDw:Chain 47600 KS:=glue 47584 KR KS (by decide +kernel) aDv
def KT:Nat:=eval%D KS
theorem aDx:Chain 47616 KT:=glue 47600 KS KT (by decide +kernel) aDw
def KU:Nat:=eval%D KT
theorem aDy:Chain 47632 KU:=glue 47616 KT KU (by decide +kernel) aDx
def KV:Nat:=eval%D KU
theorem aDz:Chain 47648 KV:=glue 47632 KU KV (by decide +kernel) aDy
def KW:Nat:=eval%D KV
theorem aDA:Chain 47664 KW:=glue 47648 KV KW (by decide +kernel) aDz
def KX:Nat:=eval%D KW
theorem aDB:Chain 47680 KX:=glue 47664 KW KX (by decide +kernel) aDA
def KY:Nat:=eval%D KX
theorem aDC:Chain 47696 KY:=glue 47680 KX KY (by decide +kernel) aDB
def KZ:Nat:=eval%D KY
theorem aDD:Chain 47712 KZ:=glue 47696 KY KZ (by decide +kernel) aDC
def L0:Nat:=eval%D KZ
theorem aDE:Chain 47728 L0:=glue 47712 KZ L0 (by decide +kernel) aDD
def L1:Nat:=eval%D L0
theorem aDF:Chain 47744 L1:=glue 47728 L0 L1 (by decide +kernel) aDE
def L2:Nat:=eval%D L1
theorem aDG:Chain 47760 L2:=glue 47744 L1 L2 (by decide +kernel) aDF
def L3:Nat:=eval%D L2
theorem aDH:Chain 47776 L3:=glue 47760 L2 L3 (by decide +kernel) aDG
def L4:Nat:=eval%D L3
theorem aDI:Chain 47792 L4:=glue 47776 L3 L4 (by decide +kernel) aDH
def L5:Nat:=eval%D L4
theorem aDJ:Chain 47808 L5:=glue 47792 L4 L5 (by decide +kernel) aDI
def L6:Nat:=eval%D L5
theorem aDK:Chain 47824 L6:=glue 47808 L5 L6 (by decide +kernel) aDJ
def L7:Nat:=eval%D L6
theorem aDL:Chain 47840 L7:=glue 47824 L6 L7 (by decide +kernel) aDK
def L8:Nat:=eval%D L7
theorem aDM:Chain 47856 L8:=glue 47840 L7 L8 (by decide +kernel) aDL
def L9:Nat:=eval%D L8
theorem aDN:Chain 47872 L9:=glue 47856 L8 L9 (by decide +kernel) aDM
def La:Nat:=eval%D L9
theorem aDO:Chain 47888 La:=glue 47872 L9 La (by decide +kernel) aDN
def Lb:Nat:=eval%D La
theorem aDP:Chain 47904 Lb:=glue 47888 La Lb (by decide +kernel) aDO
def Lc:Nat:=eval%D Lb
theorem aDQ:Chain 47920 Lc:=glue 47904 Lb Lc (by decide +kernel) aDP
def Ld:Nat:=eval%D Lc
theorem aDR:Chain 47936 Ld:=glue 47920 Lc Ld (by decide +kernel) aDQ
def Lf:Nat:=eval%D Ld
theorem aDS:Chain 47952 Lf:=glue 47936 Ld Lf (by decide +kernel) aDR
def Lg:Nat:=eval%D Lf
theorem aDT:Chain 47968 Lg:=glue 47952 Lf Lg (by decide +kernel) aDS
def Lh:Nat:=eval%D Lg
theorem aDU:Chain 47984 Lh:=glue 47968 Lg Lh (by decide +kernel) aDT
def Li:Nat:=eval%D Lh
theorem aDV:Chain 48000 Li:=glue 47984 Lh Li (by decide +kernel) aDU
def Lj:Nat:=eval%D Li
theorem aDW:Chain 48016 Lj:=glue 48000 Li Lj (by decide +kernel) aDV
def Lk:Nat:=eval%D Lj
theorem aDX:Chain 48032 Lk:=glue 48016 Lj Lk (by decide +kernel) aDW
def Ll:Nat:=eval%D Lk
theorem aDY:Chain 48048 Ll:=glue 48032 Lk Ll (by decide +kernel) aDX
def Lm:Nat:=eval%D Ll
theorem aDZ:Chain 48064 Lm:=glue 48048 Ll Lm (by decide +kernel) aDY
def Ln:Nat:=eval%D Lm
theorem aE0:Chain 48080 Ln:=glue 48064 Lm Ln (by decide +kernel) aDZ
def Lo:Nat:=eval%D Ln
theorem aE1:Chain 48096 Lo:=glue 48080 Ln Lo (by decide +kernel) aE0
def Lq:Nat:=eval%D Lo
theorem aE2:Chain 48112 Lq:=glue 48096 Lo Lq (by decide +kernel) aE1
def Lr:Nat:=eval%D Lq
theorem aE3:Chain 48128 Lr:=glue 48112 Lq Lr (by decide +kernel) aE2
def Lt:Nat:=eval%D Lr
theorem aE4:Chain 48144 Lt:=glue 48128 Lr Lt (by decide +kernel) aE3
def Lu:Nat:=eval%D Lt
theorem aE5:Chain 48160 Lu:=glue 48144 Lt Lu (by decide +kernel) aE4
def Lv:Nat:=eval%D Lu
theorem aE6:Chain 48176 Lv:=glue 48160 Lu Lv (by decide +kernel) aE5
def Lw:Nat:=eval%D Lv
theorem aE7:Chain 48192 Lw:=glue 48176 Lv Lw (by decide +kernel) aE6
def Lx:Nat:=eval%D Lw
theorem aE8:Chain 48208 Lx:=glue 48192 Lw Lx (by decide +kernel) aE7
def Ly:Nat:=eval%D Lx
theorem aE9:Chain 48224 Ly:=glue 48208 Lx Ly (by decide +kernel) aE8
def Lz:Nat:=eval%D Ly
theorem aEa:Chain 48240 Lz:=glue 48224 Ly Lz (by decide +kernel) aE9
def LA:Nat:=eval%D Lz
theorem aEb:Chain 48256 LA:=glue 48240 Lz LA (by decide +kernel) aEa
def LB:Nat:=eval%D LA
theorem aEc:Chain 48272 LB:=glue 48256 LA LB (by decide +kernel) aEb
def LC:Nat:=eval%D LB
theorem aEd:Chain 48288 LC:=glue 48272 LB LC (by decide +kernel) aEc
def LD:Nat:=eval%D LC
theorem aEe:Chain 48304 LD:=glue 48288 LC LD (by decide +kernel) aEd
def LF:Nat:=eval%D LD
theorem aEf:Chain 48320 LF:=glue 48304 LD LF (by decide +kernel) aEe
def LG:Nat:=eval%D LF
theorem aEg:Chain 48336 LG:=glue 48320 LF LG (by decide +kernel) aEf
def LH:Nat:=eval%D LG
theorem aEh:Chain 48352 LH:=glue 48336 LG LH (by decide +kernel) aEg
def LI:Nat:=eval%D LH
theorem aEi:Chain 48368 LI:=glue 48352 LH LI (by decide +kernel) aEh
def LJ:Nat:=eval%D LI
theorem aEj:Chain 48384 LJ:=glue 48368 LI LJ (by decide +kernel) aEi
def LK:Nat:=eval%D LJ
theorem aEk:Chain 48400 LK:=glue 48384 LJ LK (by decide +kernel) aEj
def LL:Nat:=eval%D LK
theorem aEl:Chain 48416 LL:=glue 48400 LK LL (by decide +kernel) aEk
def LM:Nat:=eval%D LL
theorem aEm:Chain 48432 LM:=glue 48416 LL LM (by decide +kernel) aEl
def LN:Nat:=eval%D LM
theorem aEn:Chain 48448 LN:=glue 48432 LM LN (by decide +kernel) aEm
def LO:Nat:=eval%D LN
theorem aEo:Chain 48464 LO:=glue 48448 LN LO (by decide +kernel) aEn
def LP:Nat:=eval%D LO
theorem aEp:Chain 48480 LP:=glue 48464 LO LP (by decide +kernel) aEo
def LQ:Nat:=eval%D LP
theorem aEq:Chain 48496 LQ:=glue 48480 LP LQ (by decide +kernel) aEp
def LR:Nat:=eval%D LQ
theorem aEr:Chain 48512 LR:=glue 48496 LQ LR (by decide +kernel) aEq
def LS:Nat:=eval%D LR
theorem aEs:Chain 48528 LS:=glue 48512 LR LS (by decide +kernel) aEr
def LU:Nat:=eval%D LS
theorem aEt:Chain 48544 LU:=glue 48528 LS LU (by decide +kernel) aEs
def LV:Nat:=eval%D LU
theorem aEu:Chain 48560 LV:=glue 48544 LU LV (by decide +kernel) aEt
def LW:Nat:=eval%D LV
theorem aEv:Chain 48576 LW:=glue 48560 LV LW (by decide +kernel) aEu
def LX:Nat:=eval%D LW
theorem aEw:Chain 48592 LX:=glue 48576 LW LX (by decide +kernel) aEv
def LY:Nat:=eval%D LX
theorem aEx:Chain 48608 LY:=glue 48592 LX LY (by decide +kernel) aEw
def LZ:Nat:=eval%D LY
theorem aEy:Chain 48624 LZ:=glue 48608 LY LZ (by decide +kernel) aEx
def M0:Nat:=eval%D LZ
theorem aEz:Chain 48640 M0:=glue 48624 LZ M0 (by decide +kernel) aEy
def M1:Nat:=eval%D M0
theorem aEA:Chain 48656 M1:=glue 48640 M0 M1 (by decide +kernel) aEz
def M3:Nat:=eval%D M1
theorem aEB:Chain 48672 M3:=glue 48656 M1 M3 (by decide +kernel) aEA
def M4:Nat:=eval%D M3
theorem aEC:Chain 48688 M4:=glue 48672 M3 M4 (by decide +kernel) aEB
def M5:Nat:=eval%D M4
theorem aED:Chain 48704 M5:=glue 48688 M4 M5 (by decide +kernel) aEC
def M6:Nat:=eval%D M5
theorem aEE:Chain 48720 M6:=glue 48704 M5 M6 (by decide +kernel) aED
def M7:Nat:=eval%D M6
theorem aEF:Chain 48736 M7:=glue 48720 M6 M7 (by decide +kernel) aEE
def M8:Nat:=eval%D M7
theorem aEG:Chain 48752 M8:=glue 48736 M7 M8 (by decide +kernel) aEF
def M9:Nat:=eval%D M8
theorem aEH:Chain 48768 M9:=glue 48752 M8 M9 (by decide +kernel) aEG
def Ma:Nat:=eval%D M9
theorem aEI:Chain 48784 Ma:=glue 48768 M9 Ma (by decide +kernel) aEH
def Mb:Nat:=eval%D Ma
theorem aEJ:Chain 48800 Mb:=glue 48784 Ma Mb (by decide +kernel) aEI
def Mc:Nat:=eval%D Mb
theorem aEK:Chain 48816 Mc:=glue 48800 Mb Mc (by decide +kernel) aEJ
def Md:Nat:=eval%D Mc
theorem aEL:Chain 48832 Md:=glue 48816 Mc Md (by decide +kernel) aEK
def Me:Nat:=eval%D Md
theorem aEM:Chain 48848 Me:=glue 48832 Md Me (by decide +kernel) aEL
def Mf:Nat:=eval%D Me
theorem aEN:Chain 48864 Mf:=glue 48848 Me Mf (by decide +kernel) aEM
def Mg:Nat:=eval%D Mf
theorem aEO:Chain 48880 Mg:=glue 48864 Mf Mg (by decide +kernel) aEN
def Mh:Nat:=eval%D Mg
theorem aEP:Chain 48896 Mh:=glue 48880 Mg Mh (by decide +kernel) aEO
def Mi:Nat:=eval%D Mh
theorem aEQ:Chain 48912 Mi:=glue 48896 Mh Mi (by decide +kernel) aEP
def Mj:Nat:=eval%D Mi
theorem aER:Chain 48928 Mj:=glue 48912 Mi Mj (by decide +kernel) aEQ
def Mk:Nat:=eval%D Mj
theorem aES:Chain 48944 Mk:=glue 48928 Mj Mk (by decide +kernel) aER
def Ml:Nat:=eval%D Mk
theorem aET:Chain 48960 Ml:=glue 48944 Mk Ml (by decide +kernel) aES
def Mm:Nat:=eval%D Ml
theorem aEU:Chain 48976 Mm:=glue 48960 Ml Mm (by decide +kernel) aET
def Mn:Nat:=eval%D Mm
theorem aEV:Chain 48992 Mn:=glue 48976 Mm Mn (by decide +kernel) aEU
def Mo:Nat:=eval%D Mn
theorem aEW:Chain 49008 Mo:=glue 48992 Mn Mo (by decide +kernel) aEV
def Mp:Nat:=eval%D Mo
theorem aEX:Chain 49024 Mp:=glue 49008 Mo Mp (by decide +kernel) aEW
def Mq:Nat:=eval%D Mp
theorem aEY:Chain 49040 Mq:=glue 49024 Mp Mq (by decide +kernel) aEX
def Mr:Nat:=eval%D Mq
theorem aEZ:Chain 49056 Mr:=glue 49040 Mq Mr (by decide +kernel) aEY
def Ms:Nat:=eval%D Mr
theorem aF0:Chain 49072 Ms:=glue 49056 Mr Ms (by decide +kernel) aEZ
def Mt:Nat:=eval%D Ms
theorem aF1:Chain 49088 Mt:=glue 49072 Ms Mt (by decide +kernel) aF0
def Mu:Nat:=eval%D Mt
theorem aF2:Chain 49104 Mu:=glue 49088 Mt Mu (by decide +kernel) aF1
def a4y:Nat:=eval%D Mu
theorem aF3:Chain 49120 a4y:=glue 49104 Mu a4y (by decide +kernel) aF2
theorem c0:check 49132 1 s=true:=aF3 12 (by decide +kernel)
end aB
theorem a6I:OMA.bc.H2:=by
 exact aB.a6e aB.c0 aB.a6x aB.a6y
end
theorem OMA.solution:type_of%@OMA.S_oeis_a259782.main:=OMA.bc.main a6H a6I
